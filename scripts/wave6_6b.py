"""Exhaustive odd-endpoint meeting census for three raw 3n+d maps.

Run python3 -B scripts/wave6_6b.py. Each start in [1,X] has weight one,
including even starts. Strip its initial twos. The bank consists of the odd
members of Wave 5B's raw backward bank of 1 with height X and depth
2 ceil(log2 X). Exclude starts meeting this bank at any odd observation from
time zero through warmup. For a survivor, record both the endpoint exactly k
odd steps later and the first subsequent odd bank hit, truncated at k. Also
record the fixed-clock endpoint of all starts as an unconditioned control.
All these endpoints are actual raw iterates, at integer-dependent raw times.

The comparison model is the exact k-step signed geometric-wait law mod 3^k.
TV and restricted L1 outputs are upper bounds rounded up to millionths of
the cohort size. All model comparisons, bounds, and checks use integers.
Wave 5B's independent bounded cycle classifier distinguishes certified
non-root-cycle aliases from aliases that eventually reach 1 or are unresolved.
"""
import argparse
from collections import Counter
import json
import sys

sys.dont_write_bytecode = True
from wave5_5b import UNKNOWN, ROOT, ceil_log2, classify, inverse_bank, raw


def odd_part(n):
    return n // (n & -n)


def odd_step(n, offset):
    return odd_part(3 * n + offset)


def exact_syr_law(k):
    """Lean syrLawQ, retaining a common denominator at each level."""
    numerators, denominator = [1], 1
    for level in range(1, k + 1):
        modulus = 3 ** level
        period = 2 * (modulus // 3)
        result = [0] * modulus
        for x, mass in enumerate(numerators):
            if not mass:
                continue
            y = 3 * x + 1
            for j in range(period):
                result[y] += mass << j
                y = 2 * y % modulus
            assert y == 3 * x + 1
        denominator *= (1 << period) - 1
        assert sum(result) == denominator
        if level == 2:
            assert [63 * weight for weight in result] == [
                denominator * w for w in (0, 8, 16, 0, 11, 4, 0, 2, 22)]
        numerators = result
    return numerators, denominator


def ceil_ratio(a, b):
    return -(-a // b)


class Endpoints:
    def __init__(self, modulus):
        self.hist = [0] * modulus
        self.hits = 0
        self.alias_fates = Counter()
        self.alias_above_height = 0

    def add(self, y, start_fate, X, bank, residues):
        r = y % len(self.hist)
        self.hist[r] += 1
        if y in bank:
            assert start_fate in (ROOT, UNKNOWN)
            self.hits += 1
        elif r in residues:
            self.alias_above_height += y > X
            self.alias_fates[start_fate] += 1

    def summarize(self, model, denominator, residues, include_hist):
        size = sum(self.hist)
        candidates = sum(self.hist[r] for r in residues)
        aliases = self.alias_fates.total()
        assert self.hits + aliases == candidates
        errors = [abs(h * denominator - size * w)
                  for h, w in zip(self.hist, model)]
        restricted = sum(errors[r] for r in residues)
        predicted = size * sum(model[r] for r in residues)
        # Signed version of residue_meeting_count's RHS identity: integer
        # hits = residue candidates - aliases. Thus this also bounds basin size.
        lower = max(0, ceil_ratio(predicted - restricted, denominator) - aliases)
        # Equal total masses give the same bank-event discrepancy on its
        # complement. A nearly saturated residue bank can exploit this bound.
        event_bound = min(restricted, sum(errors) - restricted)
        assert abs(predicted - candidates * denominator) <= event_bound
        balanced_lower = max(0, ceil_ratio(predicted - event_bound, denominator) - aliases)
        assert lower <= balanced_lower <= self.hits
        scale = size * denominator
        row = {
            "size": size,
            "TV_ppm_upper": ceil_ratio(10**6 * sum(errors), 2 * scale) if size else None,
            "bank_L1_ppm_upper": ceil_ratio(10**6 * restricted, scale) if size else None,
            "candidate": candidates,
            "hit": self.hits,
            "alias": aliases,
            "alias_above_X": self.alias_above_height,
            "alias_root": self.alias_fates[ROOT],
            "alias_unresolved": self.alias_fates[UNKNOWN],
            "alias_nonroot": aliases - self.alias_fates[ROOT] - self.alias_fates[UNKNOWN],
            "model_lower_hits": lower,
            "two_sided_model_lower_hits": balanced_lower,
            "bank_event_error_ppm_upper": (
                ceil_ratio(10**6 * abs(predicted - candidates * denominator), scale)
                if size else None),
        }
        if include_hist:
            row["histogram"] = self.hist
        return row


def reference(n, offset, warmup, k, bank):
    """Direct raw-step replay, checking membership only at odd observations."""
    x = n
    while not x & 1:
        x = raw(x, 3, offset)
    seen = x in bank
    first = None
    for j in range(1, warmup + k + 1):
        x = raw(x, 3, offset)
        while not x & 1:
            x = raw(x, 3, offset)
        if j <= warmup:
            seen |= x in bank
        elif first is None and x in bank:
            first = x
    return seen, x, x if first is None else first


def census(X, offset, warmup, k, law, include_hist):
    depth = 2 * ceil_log2(X)
    bank = {y for y in inverse_bank(X, depth, 3, offset) if y & 1}
    # First-hit shells count distinct odd integers; a root cycle contributes
    # each integer once. Replay every bank path under the height constraint.
    shells = [0] * (depth + 1)
    for y in bank:
        x = y
        for t in range(depth + 1):
            assert 1 <= x <= X
            if x == 1:
                shells[t] += 1
                break
            x = raw(x, 3, offset)
        else:
            raise AssertionError("bank member without a bounded path to 1")
    modulus = 3 ** k
    residues = {y % modulus for y in bank}
    numerators, denominator = law
    model = [0] * modulus
    for x, mass in enumerate(numerators):
        model[offset * x % modulus] += mass
    assert sum(model) == denominator
    fates, _ = classify(X, 3, offset)
    all_fixed, survivor_fixed, stopped = (Endpoints(modulus) for _ in range(3))
    survivor_fates = Counter()
    spotchecks = set(range(1, min(X, 64) + 1)) | set(range(1, X + 1, max(1, X // 128)))
    for n in range(1, X + 1):
        x = odd_part(n)
        seen = x in bank
        for _ in range(warmup):
            x = odd_step(x, offset)
            seen |= x in bank
        first = None
        for _ in range(k):
            x = odd_step(x, offset)
            if first is None and x in bank:
                first = x
        y = x if first is None else first
        if n in spotchecks:
            assert (seen, x, y) == reference(n, offset, warmup, k, bank)
            z = n
            for _ in range(depth + 1):
                if z > X or z == 1:
                    break
                z = raw(z, 3, offset)
            else:
                z = 0
            assert (n in bank) == (bool(n & 1) and z == 1)
        all_fixed.add(x, fates[n], X, bank, residues)
        if not seen:
            survivor_fates[fates[n]] += 1
            survivor_fixed.add(x, fates[n], X, bank, residues)
            stopped.add(y, fates[n], X, bank, residues)

    assert survivor_fates.total() == sum(survivor_fixed.hist) == sum(stopped.hist)
    assert survivor_fixed.hits <= stopped.hits
    assert stopped.hits <= survivor_fates[ROOT] + survivor_fates[UNKNOWN]
    assert sum(all_fixed.hist) == X
    return {
        "X": X, "offset": offset, "depth": depth, "warmup": warmup, "k": k,
        "odd_bank": len(bank), "odd_first_hit_shells": shells, "residues": len(residues),
        "basins": dict(sorted(Counter(fates[1:]).items())),
        "survivor_basins": dict(sorted(survivor_fates.items())),
        "all_fixed": all_fixed.summarize(model, denominator, residues, include_hist),
        "survivor_fixed": survivor_fixed.summarize(model, denominator, residues, include_hist),
        "survivor_stopped": stopped.summarize(model, denominator, residues, include_hist),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoffs", type=int, nargs="+", default=[10_000, 100_000, 1_000_000])
    parser.add_argument("--k", type=int, default=6)
    parser.add_argument("--warmup", type=int, default=4)
    parser.add_argument("--histograms", action="store_true")
    args = parser.parse_args()
    if min(args.cutoffs) < 1 or args.k < 1 or args.warmup < 0:
        parser.error("cutoffs and k must be positive, and warmup must be nonnegative")
    law = exact_syr_law(args.k)
    for X in sorted(set(args.cutoffs)):
        for offset in (1, -1, 991):
            print(json.dumps(census(X, offset, args.warmup, args.k, law, args.histograms)),
                  flush=True)


if __name__ == "__main__":
    main()
