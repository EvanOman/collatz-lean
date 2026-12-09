"""Two-stage reciprocal-weight bank census. Requires Python 3 and NumPy.

python3 -B scripts/wave9_9b.py
Outputs JSON lines. *_ppb endpoints are outward-rounded in billionths using
integer arithmetic. Counts are exact. There is no sampling or floating-point
arithmetic. The default cutoffs are inclusive. Use --histogram to print every
raw first-hit depth instead of just the cumulative profile.

For signed maps the first bank/clock replicate Wave 8B. Stage 2 measures the
same fresh survivor cohort twice, once with the old bank and once with a
larger bank. These are alternative experiments, not consecutive stages.
The toy rows reproduce Wave 8D's basin-aware clock with a singleton bank.
"""
import argparse
from array import array
from collections import Counter
from fractions import Fraction
import json
import sys

sys.dont_write_bytecode = True
import numpy as np

from wave6_6b import exact_syr_law
from wave7_7b import SCALE as MODEL_SCALE, advance, verify_model

SCALE = 1 << 58
PPB = 10**9
CHUNK = 131072
DEPTH_FACTORS = (1, 2, 4, 8, 16)
TRAPPED = -2
ESCAPE = -1


def ppb(lo, hi):
    return [lo.numerator * PPB // lo.denominator, -(-hi.numerator * PPB // hi.denominator)]


def mass_range(count, weight):
    """floor(SCALE/n) <= SCALE/n < floor(SCALE/n)+1 term by term."""
    return Fraction(weight, SCALE), Fraction(weight + count, SCALE)


def probability(count, weight, total_count, total_weight):
    if not count:
        return Fraction(0), Fraction(0)
    if count == total_count:
        return Fraction(1), Fraction(1)
    # Disjoint numerator/complement intervals avoid shared denominator error.
    return (Fraction(weight, total_weight + total_count - count),
            Fraction(weight + count, total_weight + count))


def signed_depths(cap, offset):
    """Root and exit reverse BFS. Unreached states end in an in-box nonroot cycle."""
    fate = np.full(cap + 1, TRAPPED, dtype=np.int32)

    def expand(front):
        even = front[front <= cap // 2] * 2
        shift = front - offset
        # Positive odd inverse iff shift = 3 mod 6.
        odd = shift[(shift > 0) & (shift % 6 == 3)] // 3
        new = np.concatenate((even, odd))
        return new[fate[new] == TRAPPED]

    front = np.array([1], dtype=np.int64)
    depth = 0
    while front.size:
        fate[front] = depth
        front = expand(front)
        depth += 1
    first = max(1, (cap - offset) // 3 + 1) | 1
    front = np.arange(first, cap + 1, 2, dtype=np.int64)
    # The root is absorbing for the first-hit experiment even if its raw image exits.
    front = front[fate[front] == TRAPPED]
    while front.size:
        fate[front] = ESCAPE
        front = expand(front)
    return fate


def toy_depths(cap):
    """For n>7 the toy step strictly decreases. Only 1,2,4 below 8 reach 1."""
    fate = np.full(cap + 1, TRAPPED, dtype=np.int32)
    fate[[1, 2, 4]] = [0, 1, 2]
    # y <= (n+7)/2. Start at 8 and double each block, allowing a vector lookup.
    lo = 8
    while lo <= cap:
        end = min(cap + 1, 2 * lo - 7)
        n = np.arange(lo, end, dtype=np.int64)
        prev = fate[(n + 7 * (n % 2)) // 2]
        fate[lo:end] = np.where(prev >= 0, prev + 1, prev)
        lo = end
    return fate


def endpoint_depth(y, cap, fate):
    """Already-above-cap endpoints count as immediate exits."""
    inside = y <= cap
    out = np.full(y.shape, ESCAPE, dtype=np.int32)
    out[inside] = fate[y[inside]]
    return out


class Profile:
    def __init__(self):
        self.count = Counter()
        self.weight = Counter()

    def add(self, depth, weights):
        if not depth.size:
            return
        # reduceat uses signed integer addition; the entire prefix is <2^63/SCALE.
        order = np.argsort(depth, kind="stable")
        keys, counts = np.unique(depth[order], return_counts=True)
        totals = np.add.reduceat(weights[order], np.cumsum(counts) - counts)
        self.count.update(dict(zip(map(int, keys), map(int, counts))))
        self.weight.update(dict(zip(map(int, keys), map(int, totals))))

    def summary(self, unit, full):
        n, h = sum(self.count.values()), sum(self.weight.values())
        root = sum(v for t, v in self.count.items() if t >= 0)
        running, median = 0, None
        for t in sorted(t for t in self.count if t >= 0):
            running += self.count[t]
            if 2 * running >= n:
                median = t
                break

        def part(c, w):
            return {"count": c, "prob_ppb": ppb(*probability(c, w, n, h)) if n else None}

        row = {"cohort": n, "weight_ppb": ppb(*mass_range(n, h)),
               "root": part(root, h - self.weight[ESCAPE] - self.weight[TRAPPED]),
               "exit": part(self.count[ESCAPE], self.weight[ESCAPE]),
               "trapped": part(self.count[TRAPPED], self.weight[TRAPPED]),
               "first_depth_for_half_by_count": median,
               "at_depth": {a * unit: sum(c for d, c in self.count.items() if 0 <= d <= a * unit)
                            for a in DEPTH_FACTORS}}
        if full:
            row["exact_first_hit_histogram"] = {t: self.count[t] for t in sorted(self.count) if t >= 0}
        return row


class Stage:
    def __init__(self, bank, models):
        self.bank = bank
        self.residues = {}
        self.model = {}
        self.hits = 0
        self.hit_weight = 0
        self.profile = Profile()
        self.alias = Counter()
        self.alias_weight = Counter()
        for k, (model, error) in models.items():
            raw_residues = np.unique(bank % (3**k))
            occupied = np.zeros(3**k, dtype=bool)
            occupied[raw_residues] = True
            self.residues[k] = occupied
            self.model[k] = model(raw_residues, error)

    def add(self, y, depth, weights, hit):
        self.profile.add(depth, weights)
        self.hits += int(hit.sum())
        self.hit_weight += int(weights[hit].sum())
        miss = y[~hit]
        wm = weights[~hit]
        for k, occupied in self.residues.items():
            alias = occupied[miss % len(occupied)]
            self.alias[k] += int(alias.sum())
            self.alias_weight[k] += int(wm[alias].sum())

    def report(self, unit, full):
        profile = self.profile.summary(unit, full)
        n, h = profile["cohort"], sum(self.profile.weight.values())
        if not n:
            return {**profile, "bank_size": len(self.bank), "hits": 0, "levels": {}}
        exact_hit = probability(self.hits, self.hit_weight, n, h)
        levels = {}
        for k, (mu0, mu1) in self.model.items():
            c, w = self.alias[k], self.alias_weight[k]
            p0, p1 = probability(self.hits + c, self.hit_weight + w, n, h)
            w0, w1 = probability(c, w, n, h)
            a, b = mu0 - p1, mu1 - p0
            abs0, abs1 = max(0, a, -b), max(b, -a)
            lo, hi = max(0, mu0 - abs1 - w1), max(0, mu1 - abs0 - w0)
            assert lo <= exact_hit[1] and lo <= hi
            levels[k] = {"occupied_units": int(np.count_nonzero(self.residues[k][1::3])
                                               + np.count_nonzero(self.residues[k][2::3])),
                         "mu_ppb": ppb(mu0, mu1), "P_ppb": ppb(p0, p1),
                         "signed_mu_minus_P_ppb": ppb(a, b), "alias_count": c,
                         "alias_prob_ppb": ppb(w0, w1), "certified_hit_ppb": ppb(lo, hi)}
        return {**profile, "bank_size": len(self.bank), "hits": self.hits,
                "hit_ppb": ppb(*exact_hit), "levels": levels}


def models_for_offset(grids, d):
    def make(k, grid):
        modulus = 3**k
        inverse = pow(d, -1, modulus)

        def model(residues, err):
            pulled = residues * inverse % modulus
            # An occupied residue can have zero model mass (nonunit).
            total = int(grid[pulled].sum())
            units = int((pulled % 3 != 0).sum())
            if units == 2 * (modulus // 3):
                return Fraction(1), Fraction(1)
            upper = total + err * units
            return Fraction(total, MODEL_SCALE), min(Fraction(1), Fraction(upper, MODEL_SCALE))
        return model

    return {k: (make(k, grid), 2 * k) for k, grid in grids.items()}


def odd_part(x):
    return x // (x & -x)


def in_bank(x, bank_mask):
    return bank_mask[np.minimum(x, len(bank_mask) - 1)] & (x < len(bank_mask))


def stopped(x, offset, bank, steps, include_start):
    """Record first eligible hit. Keep y in the bank once hit."""
    hit = in_bank(x, bank) if include_start else np.zeros(x.size, dtype=bool)
    y = x
    for _ in range(steps):
        y = np.where(hit, y, odd_part(3 * y + offset))
        hit |= in_bank(y, bank)
    return y, hit


def signed(cap, offset, grids, full):
    unit = (cap - 1).bit_length()
    fate = signed_depths(cap, offset)
    models = models_for_offset(grids, offset)
    masks = {}
    for factor in (2, 4):
        mask = (fate >= 0) & (fate <= factor * unit)
        mask[::2] = False
        masks[factor] = mask
    first = Stage(np.flatnonzero(masks[2]), models)
    second = {f: Stage(np.flatnonzero(b), models) for f, b in masks.items()}
    initial = Profile()
    for i in range(1, cap + 1, CHUNK):
        n = np.arange(i, min(i + CHUNK, cap + 1), dtype=np.int64)
        weights = SCALE // n
        initial.add(fate[n], weights)
        x, excluded = stopped(odd_part(n), offset, masks[2], 4, True)
        x, weights = x[~excluded], weights[~excluded]
        y, hit = stopped(x, offset, masks[2], 6, False)
        first.add(y, endpoint_depth(y, cap, fate), weights, hit)
        fresh, fresh_weight = y[~hit], weights[~hit]
        for f, stage in second.items():
            z, captured = stopped(fresh, offset, masks[f], 6, True)
            stage.add(z, endpoint_depth(z, cap, fate), fresh_weight, captured)
    s1 = first.report(unit, full)
    s2 = {f: stage.report(unit, full) for f, stage in second.items()}
    for f, summary in s2.items():
        assert summary["cohort"] == s1["cohort"] - s1["hits"]
        assert summary["hits"] == summary["at_depth"][f * unit]
        if summary["cohort"]:
            # Optimize each stage independently over the tested precisions.
            old, new = (max(s["levels"], key=lambda k: s["levels"][k]["certified_hit_ppb"][0])
                        for s in (s1, summary))
            a = Fraction(s1["levels"][old]["certified_hit_ppb"][0], PPB)
            b = Fraction(summary["levels"][new]["certified_hit_ppb"][0], PPB)
            remain = (1-a) * (1-b)
            summary["product_bound"] = {
                "k1": old, "k2": new,
                "remaining_fraction_upper_ppb": ppb(remain, remain)[1]}
            total = first.hits + second[f].hits
            weight = first.hit_weight + second[f].hit_weight
            actual = probability(total, weight, s1["cohort"], sum(first.profile.weight.values()))
            summary["cumulative_hit_ppb"] = ppb(*actual)
            assert 1 - remain <= actual[1]
    assert s1["hits"] == s1["at_depth"][2 * unit]
    if cap == 1_000_000 and offset == 1 and 6 in grids:
        assert s1["levels"][6]["certified_hit_ppb"][0] // 1000 == 138134
    return {"cap": cap, "map": offset, "unit": unit, "initial": initial.summary(unit, full),
            "stage1": s1, "stage2_by_bank_factor": s2}


def toy(cap, full):
    fate = toy_depths(cap)
    profile = Profile()
    for i in range(1, cap + 1, CHUNK):
        n = np.arange(i, min(i + CHUNK, cap + 1), dtype=np.int64)
        assert np.array_equal(fate[n] >= 0, np.isin(n % 7, (1, 2, 4)))
        profile.add(fate[n], SCALE // n)
    stats = profile.summary((cap - 1).bit_length(), full)
    c = stats["root"]["count"]
    n = stats["cohort"]
    lo, hi = probability(c, sum(w for t, w in profile.weight.items() if t >= 0),
                         n, sum(profile.weight.values()))
    mu = Fraction(3, 7)
    a, b = mu - hi, mu - lo
    return {"cap": cap, "map": "toy", "initial": stats,
            "stage1": {"cohort": n, "hits": c, "hit_ppb": ppb(lo, hi), "alias_count": 0,
                       "signed_mu_minus_P_ppb": ppb(a, b),
                       "certified_hit_ppb": ppb(mu - max(-a, b), mu - max(0, a, -b))},
            "stage2": {"cohort": n - c, "hits": 0, "alias_count": 0,
                       "hit_ppb": [0, 0], "signed_mu_minus_P_ppb": ppb(mu, mu),
                       "certified_hit_ppb": [0, 0]}}


def crosscheck():
    """Full small raw replay with exact Fraction weights, independent of dyadic sums and BFS."""
    cap, k = 200, 3
    grid = array('Q', [MODEL_SCALE])
    for _ in range(k):
        grid = advance(grid)
    nums, den = exact_syr_law(k)
    unit = (cap - 1).bit_length()

    def contains(interval, value):
        return interval[0] <= value * PPB <= interval[1]

    for d in (1, -1, 991):
        result = signed(cap, d, {k: np.asarray(grid)}, False)

        def depth(y):
            seen = set()
            while y <= cap and y not in seen:
                if y == 1:
                    return len(seen)
                seen.add(y)
                y = 3*y + d if y % 2 else y//2
            return ESCAPE if y > cap else TRAPPED

        bank = {f: {y for y in range(1, cap + 1, 2) if 0 <= depth(y) <= f * unit}
                for f in (2, 4)}
        for factor, stage_id in ((2, 1), (2, 2), (4, 2)):
            B = bank[factor]
            H = P = W = Fraction()
            hits = aliases = survivors = 0
            R = {b % (3**k) for b in B}
            for n in range(1, cap + 1):
                y = n
                orbit = []
                for step in range(17):
                    while y % 2 == 0:
                        y //= 2
                    orbit.append(y)
                    y = 3*y+d
                if any(v in bank[2] for v in orbit[:5]):
                    continue
                if stage_id == 2 and any(v in bank[2] for v in orbit[5:11]):
                    continue
                window = orbit[5:11] if stage_id == 1 else orbit[10:17]
                y = next((v for v in window if v in B), window[-1])
                w = Fraction(1, n)
                H += w
                survivors += 1
                if y % (3**k) in R:
                    P += w
                    if y in B:
                        hits += 1
                    else:
                        aliases += 1
                        W += w
            stage = result["stage1"] if stage_id == 1 else result["stage2_by_bank_factor"][factor]
            assert (survivors, hits) == (stage["cohort"], stage["hits"])
            row = stage["levels"][k]
            mu = sum((Fraction(nums[r * pow(d, -1, 3**k) % (3**k)], den) for r in R), Fraction())
            assert aliases == row["alias_count"]
            assert contains(row["signed_mu_minus_P_ppb"], mu - P/H)
            assert contains(row["certified_hit_ppb"], max(0, mu - abs(mu-P/H) - W/H))
        assert np.array_equal(signed_depths(cap, d)[1:], [depth(n) for n in range(1, cap + 1)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoffs", type=int, nargs="+", default=[10**e for e in (4, 5, 6, 7)])
    parser.add_argument("--levels", type=int, nargs="+", default=list(range(4, 13)))
    parser.add_argument("--maps", choices=("1", "-1", "991", "toy"), nargs="+",
                        default=("1", "-1", "991", "toy"))
    parser.add_argument("--histogram", action="store_true")
    args = parser.parse_args()
    if not all(8 <= x <= 10**7 for x in args.cutoffs):
        parser.error("cutoffs must be between 8 and 10^7 (the verified int64 range)")
    if not all(1 <= k <= 13 for k in args.levels):
        parser.error("precisions must be between 1 and 13")
    verify_model()
    crosscheck()
    current = array('Q', [MODEL_SCALE])
    grids = {}
    for k in range(1, max(args.levels) + 1):
        current = advance(current)
        if k in args.levels:
            grids[k] = np.asarray(current)
    for cap in sorted(set(args.cutoffs)):
        for d in dict.fromkeys(args.maps):
            row = toy(cap, args.histogram) if d == "toy" else signed(cap, int(d), grids, args.histogram)
            print(json.dumps(row, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
