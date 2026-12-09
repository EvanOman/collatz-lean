"""Exhaustive Wave 7B fixed-clock census with reciprocal weights. Standard library.

Run python3 -B scripts/wave8_8b.py. By default nine (X,d) cohort summaries
are followed by 72 (X,d,k) measurements, one JSON object per line.
Depth rows retest the same endpoints. A cap escape is tested from the endpoint
through its first subsequent hit of 1. Discrepancies and the hit lower bound
use the probability law conditional on warm-up survival. Weight fields are
unnormalized. Every field suffixed _ppb encloses its value in billionths.
--exact-weights also emits reduced numerator/denominator pairs in hexadecimal
for every wrong-level harmonic sum (large integers at the low moduli).
"""
import argparse
from array import array
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
import json
import sys

sys.dont_write_bytecode = True
from wave5_5b import ceil_log2, inverse_bank, raw
from wave6_6b import ceil_ratio, exact_syr_law, odd_step, reference
from wave7_7b import (
    SCALE as MODEL_SCALE, advance, point_mass, raw_bank_depths, verify_model,
)

LEVELS = (6, 9, 12, 13, 14, 15, 16, 17)
DEPTH_FACTORS = (1, 2, 3, 4, 6, 8, 16)
WEIGHT_SCALE = 1 << 80
PPB = 10**9


def enclosure(lo, hi):
    """Render an outward-rounded rational interval using integers."""
    assert lo <= hi
    return [lo.numerator * PPB // lo.denominator,
            ceil_ratio(hi.numerator * PPB, hi.denominator)]


def exact_group_sum(terms):
    """Balanced addition keeps the denominators of intermediate sums small."""
    while len(terms) > 1:
        following = [a + b for a, b in zip(terms[::2], terms[1::2])]
        if len(terms) % 2:
            following.append(terms[-1])
        terms = following
    return terms[0] if terms else Fraction()


def wrong_weights(groups, levels):
    """A false match at a finer modulus is also false at every coarser one."""
    by_level = {}
    total = Fraction()
    for k in reversed(levels):
        total += exact_group_sum(groups.pop(k, []))
        by_level[k] = total
    return by_level


def box_failure(y, X, d, memo):
    """For a non-bank endpoint, return 0 on exit, or its in-box cycle minimum."""
    seen = {}
    x = y
    while x <= X and x not in memo and x not in seen:
        assert x > 1
        seen[x] = len(seen)
        x = raw(x, 3, d)
    if x > X:
        outcome = 0
    elif x in memo:
        outcome = memo[x]
    else:
        cycle = list(seen)[seen[x]:]
        assert all(raw(v, 3, d) == cycle[(i + 1) % len(cycle)]
                   for i, v in enumerate(cycle))
        outcome = min(cycle)
    memo.update(dict.fromkeys(seen, outcome))
    return outcome


def depth_profile(hist, depths, X, d):
    """Exact root depths from reverse BFS; replay each other endpoint to exit/cycle."""
    u = ceil_log2(X)
    fates = Counter()
    shells = Counter()
    bank_shells = Counter(depths.values())
    abort_memo = {}
    quick = 0
    for y, (count, _) in hist.items():
        if y in depths:
            shells[depths[y]] += count
            continue
        cycle = box_failure(y, X, d, abort_memo)
        if cycle:
            fates[f'cycle_{cycle}'] += count
            continue
        fates['out_at_stop' if y > X else 'exit_later'] += count
        x = y
        for _ in range(2 * u):
            x = raw(x, 3, d)
            if x == 1:
                quick += count
                break
    survivors = sum(v[0] for v in hist.values())
    assert shells.total() + fates.total() == survivors
    reached = 0
    half = None
    for depth, count in sorted(shells.items()):
        reached += count
        if 2 * reached >= survivors:
            half = depth
            break
    profile = {}
    for a in DEPTH_FACTORS:
        D = a * u
        hits = sum(c for t, c in shells.items() if t <= D)
        profile[a] = dict(depth=D, hits=hits, deeper=shells.total() - hits,
                          odd_bank=sum(c for t, c in bank_shells.items() if t <= D))
    return dict(survivors=survivors, box_root=shells.total(), half_depth=half,
                failures=dict(fates), escaped_but_hit_one_by_base_depth=quick,
                depth_profile=profile)


@dataclass
class Cohort:
    X: int
    d: int
    hist: dict
    bank: set
    residues: dict
    aliases: dict
    stats: dict
    weight: int


def make_cohort(X, d, levels):
    depths = raw_bank_depths(X, d)
    bank = {y for y, t in depths.items() if t <= 2 * ceil_log2(X)}
    residues = {k: {b % 3**k for b in bank} for k in levels}
    reverse_moduli = [(k, 3**k) for k in reversed(levels)]
    hist = defaultdict(lambda: [0, 0])
    groups = defaultdict(list)
    for n in range(1, X + 1, 2):
        x = n
        excluded = x in bank
        for _ in range(4):
            x = odd_step(x, d)
            excluded |= x in bank
        if excluded:
            continue
        for _ in range(6):
            x = odd_step(x, d)
            if x in bank:
                break
        if n <= 63 or n % (2 * max(1, X // 128)) == 1:
            assert (False, x) == reference(n, d, 4, 6, bank)[::2]
        # The m starts n,2n,...,2^(m-1)n have this exact combined weight.
        m = (X // n).bit_length()
        num, den = (1 << m) - 1, n << (m - 1)
        hist[x][0] += m
        hist[x][1] += WEIGHT_SCALE * num // den
        if x not in bank:
            for k, M in reverse_moduli:
                if x % M in residues[k]:
                    groups[k].append(Fraction(num, den))
                    break
    weight = sum(v[1] for v in hist.values())
    if not weight:
        raise ValueError(f'empty survivor cohort for X={X}, d={d}')
    stats = depth_profile(hist, depths, X, d)
    stats['survivor_weight_ppb'] = enclosure(Fraction(weight, WEIGHT_SCALE),
                                             Fraction(weight + stats['survivors'], WEIGHT_SCALE))
    stats['bmax'] = max(bank)
    stats['ymax'] = max(hist)
    return Cohort(X, d, hist, bank, residues, wrong_weights(groups, levels), stats, weight)


def compare(cohort, k, model_bin):
    M = 3**k
    d_inv = pow(cohort.d, -1, M)
    R = {r * d_inv % M for r in cohort.residues[k]}
    # Pull back both laws by multiplication by the inverse signed offset.
    bins = defaultdict(lambda: [0, 0])
    moment = [0, 0]
    alias_count = alias_floor = candidate_weight = candidate_count = 0
    high_tail = high_count = odd_tail = odd_count = 0
    for y, (count, weight) in cohort.hist.items():
        r = y * d_inv % M
        bins[r][0] += count
        bins[r][1] += weight
        if r in R:
            candidate_count += count
            candidate_weight += weight
            if y not in cohort.bank:
                alias_count += count
                alias_floor += weight
        if y >= M:
            high_count += count
            high_tail += weight
        if y >= 2*M:
            odd_count += count
            odd_tail += weight
        moment[0] += (weight + count) * y
        moment[1] += (weight + count) * y*y
    wrong = cohort.aliases[k]
    # Independent aggregate comparison of the exact reciprocal weights.
    assert alias_floor <= wrong * WEIGHT_SCALE <= alias_floor + alias_count
    assert candidate_count - alias_count == cohort.stats['depth_profile'][2]['hits']
    size = cohort.stats['survivors']
    wl, wu = cohort.weight, cohort.weight + size
    p_lo = Fraction(candidate_weight, wu)
    p_hi = min(1, Fraction(candidate_weight + candidate_count, wl))
    model_sum = sum(model_bin(r) for r in R)
    unit_count = sum(r % 3 != 0 for r in R)
    mu_lo = Fraction(model_sum, MODEL_SCALE)
    mu_hi = min(1, Fraction(model_sum + 2*k*unit_count, MODEL_SCALE))
    diff_lo = max(0, mu_lo - p_hi, p_lo - mu_hi)
    diff_hi = max(mu_hi - p_lo, p_hi - mu_lo)

    # TV = 1 - sum min(P,mu); missing empirical bins have zero overlap.
    overlap_lo = overlap_hi = 0
    for r, (count, weight) in bins.items():
        mass = model_bin(r)
        upper = mass + (2*k if r % 3 else 0)
        overlap_lo += min(weight * MODEL_SCALE, mass * wu)
        overlap_hi += min((weight + count) * MODEL_SCALE, upper * wl)
    tv_lo = max(0, 1 - Fraction(overlap_hi, wl * MODEL_SCALE))
    tv_hi = min(1, 1 - Fraction(overlap_lo, wu * MODEL_SCALE))
    assert diff_lo <= tv_hi
    ali_prob_lo = wrong * WEIGHT_SCALE / wu
    ali_prob_hi = wrong * WEIGHT_SCALE / wl
    bound_lo = max(0, mu_lo - diff_hi - ali_prob_hi)
    bound_hi = max(0, mu_hi - diff_lo - ali_prob_lo)
    hit_lo = max(0, p_lo - ali_prob_hi)
    hit_hi = min(1, p_hi - ali_prob_lo)
    assert bound_lo <= hit_hi

    row = dict(X=cohort.X, d=cohort.d, k=k, survivors=size,
               bank_event_P_ppb=enclosure(p_lo, p_hi), bank_event_mu_ppb=enclosure(mu_lo, mu_hi),
               event_discrepancy_ppb=enclosure(diff_lo, diff_hi),
               TV_ppb=enclosure(tv_lo, tv_hi), full_L1_ppb=enclosure(2*tv_lo, 2*tv_hi),
               wrong_count=alias_count, wrong_weight_ppb=enclosure(wrong, wrong),
               hit_probability_ppb=enclosure(hit_lo, hit_hi),
               event_hit_lower_bound_ppb=enclosure(bound_lo, bound_hi),
               one_sided_hit_lower_bound_ppb=enclosure(
                   max(0, min(mu_lo, p_lo) - ali_prob_hi),
                   max(0, min(mu_hi, p_hi) - ali_prob_lo)))
    if cohort.stats['bmax'] < M:
        assert alias_count <= odd_count <= high_count
        row['odd_height_tail_weight_ppb'] = enclosure(Fraction(odd_tail, WEIGHT_SCALE),
                                                      Fraction(odd_tail + odd_count, WEIGHT_SCALE))
        row['odd_markov_weight_upper_ppb'] = [
            ceil_ratio(value * PPB, WEIGHT_SCALE * (2*M)**p)
            for p, value in enumerate(moment, 1)]
        assert wrong <= min(Fraction(v, PPB) for v in row['odd_markov_weight_upper_ppb'])
        row['height_tail_weight_ppb'] = enclosure(Fraction(high_tail, WEIGHT_SCALE),
                                                  Fraction(high_tail + high_count, WEIGHT_SCALE))
        row['markov_weight_upper_ppb'] = [
            ceil_ratio(value * PPB, WEIGHT_SCALE * M**p)
            for p, value in enumerate(moment, 1)]
        assert wrong <= min(Fraction(v, PPB) for v in row['markov_weight_upper_ppb'])
    return row


def verify_small_census():
    """Replay each integer without dyadic grouping and compare to exact rational laws."""
    X, k = 200, 3
    M = 3**k
    nums, den = exact_syr_law(k)
    for d in (1, -1, 991):
        cohort = make_cohort(X, d, [k])
        B = {b for b in inverse_bank(X, 2 * ceil_log2(X), 3, d) if b % 2}
        assert B == cohort.bank
        R = {b % M for b in B}
        bins = [Fraction() for _ in range(M)]
        wrong = Fraction()
        for n in range(1, X + 1):
            excluded, _, y = reference(n, d, 4, 6, B)
            if not excluded:
                bins[y % M] += Fraction(1, n)
                if y % M in R and y not in B:
                    wrong += Fraction(1, n)
        assert wrong == cohort.aliases[k]
        H = sum(bins)
        P = [w / H for w in bins]
        mu = [Fraction(nums[r * pow(d, -1, M) % M], den) for r in range(M)]
        q, u = sum(P[r] for r in R), sum(mu[r] for r in R)
        row = compare(cohort, k, lambda r: nums[r] * MODEL_SCALE // den)
        for key, exact in (
                ('bank_event_P_ppb', q), ('bank_event_mu_ppb', u),
                ('event_discrepancy_ppb', abs(q-u)),
                ('TV_ppb', sum(abs(p-v) for p, v in zip(P, mu)) / 2),
                ('hit_probability_ppb', q - wrong/H),
                ('event_hit_lower_bound_ppb', max(0, u - abs(q-u) - wrong/H)),
                ('one_sided_hit_lower_bound_ppb', max(0, min(u, q) - wrong/H))):
            lo, hi = row[key]
            assert lo <= exact * PPB <= hi, (d, key, exact)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cutoffs', nargs='+', type=int, default=(10_000, 100_000, 1_000_000))
    parser.add_argument('--offsets', nargs='+', type=int, choices=(1, -1, 991), default=(1, -1, 991))
    parser.add_argument('--levels', nargs='+', type=int, choices=LEVELS, default=LEVELS)
    parser.add_argument('--exact-weights', action='store_true')
    args = parser.parse_args()
    if min(args.cutoffs) < 2:
        parser.error('cutoffs must exceed one')
    levels = sorted(set(args.levels))
    verify_model()
    verify_small_census()
    cohorts = [make_cohort(X, d, levels) for X in sorted(set(args.cutoffs))
               for d in dict.fromkeys(args.offsets)]
    for cohort in cohorts:
        print(json.dumps(dict(X=cohort.X, d=cohort.d, **cohort.stats)), flush=True)
    grid = array('Q', [MODEL_SCALE])
    for k in range(1, levels[-1] + 1):
        if k < levels[-1]:
            grid = advance(grid)
            model_bin = grid.__getitem__
        else:
            # At the largest level only the empirical support and bank are needed.
            M = 3**k
            cache = {}
            def model_bin(r):
                if r not in cache:
                    cache[r] = point_mass(grid, M, r)
                return cache[r]
        if k in levels:
            for cohort in cohorts:
                row = compare(cohort, k, model_bin)
                if args.exact_weights:
                    w = cohort.aliases[k]
                    row['wrong_weight_exact_hex'] = [hex(w.numerator), hex(w.denominator)]
                print(json.dumps(row), flush=True)


if __name__ == '__main__':
    main()
