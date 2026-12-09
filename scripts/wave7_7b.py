"""Exhaustive height-matched bank census. Run python3 -B scripts/wave7_7b.py.

Use Wave 6B's survivor cohort and six-step stopping rule. Only the residue
precision changes between the baseline and height-matched measurements.
Depth sensitivity re-tests the same integer endpoints against nested banks.
A second experiment increases both the stopping budget and the precision
until all stopped endpoints and bank members fit strictly below 3^k.
The reference at precision k is the signed k-wait offset law, i.e. the
pushforward of syrLaw(k) by multiplication by d. For k>6 this is a
stationary modular benchmark, not a six-step prediction for the warm starts.
All counts and TV enclosures use integer arithmetic and the standard library.
"""
import argparse
from array import array
from collections import Counter
import json
import sys

sys.dont_write_bytecode = True
from wave5_5b import ROOT, UNKNOWN, ceil_log2, classify
from wave6_6b import ceil_ratio, exact_syr_law, odd_step, reference


SCALE = 1 << 60
TERMS = 64
PPM = 10**6


def raw_bank_depths(X, d):
    """Shortest raw depth to 1 along a path wholly inside [1,X]."""
    depths = {1: 0}
    frontier = [1]
    depth = 0
    while frontier:
        depth += 1
        following = []
        for y in frontier:
            odd, remainder = divmod(y - d, 3)
            if not remainder and odd & 1 and 1 <= odd <= X and odd not in depths:
                depths[odd] = depth
                following.append(odd)
            even = 2 * y
            if even <= X and even not in depths:
                depths[even] = depth
                following.append(even)
        frontier = following
    return {y: t for y, t in depths.items() if y & 1}


def cohort(X, d, bank, fates):
    hist = Counter()
    nonroot = Counter()
    warm = Counter()
    checked = 0
    # n,2n,4n,... give the same odd path with a known multiplicity.
    for n in range(1, X + 1, 2):
        x = n
        seen = x in bank
        for _ in range(4):
            x = odd_step(x, d)
            seen |= x in bank
        warm_x = x
        for _ in range(6):
            x = odd_step(x, d)
            if x in bank:
                break
        if n <= 63 or n % (2 * max(1, X // 128)) == 1:
            assert (seen, x) == reference(n, d, 4, 6, bank)[::2]
            checked += 1
        if not seen:
            weight = (X // n).bit_length()
            hist[x] += weight
            warm[warm_x] += weight
            if fates[n] not in (UNKNOWN, ROOT):
                nonroot[x] += weight
    return hist, nonroot, warm, checked


def aligned_cohort(warm, d, bank):
    """Stop on the first bank hit or at step k; choose the first fitting k>=1."""
    hist = warm
    bmax = max(bank)
    k = 0
    while True:
        following = Counter()
        for x, count in hist.items():
            y = x if x in bank else odd_step(x, d)
            following[y] += count
        k += 1
        hist = following
        if max(bmax, max(hist, default=0)) < 3**k:
            return hist, k


def bank_stats(hist, nonroot, bank, k):
    modulus = 3**k
    fibers = {}
    for b in bank:
        q, r = divmod(b, modulus)
        fibers.setdefault(r, set()).add(q)
    hits = aliases = permanent = alias_zero = alias_above = 0
    below_modulus = below_modulus_hits = 0
    for y, count in hist.items():
        q, r = divmod(y, modulus)
        fiber = fibers.get(r, ())
        if not q:
            below_modulus += count
            if 0 in fiber:
                below_modulus_hits += count
        assert (q in fiber) == (y in bank)
        if q in fiber:
            hits += count
        elif fiber:
            aliases += count
            alias_zero += count if q == 0 else 0
            alias_above += count if q > 0 else 0
            permanent += nonroot[y]
    assert aliases == alias_zero + alias_above
    return dict(k=k, modulus=modulus, bank_residues=len(fibers),
                max_bank_lifts=max(map(len, fibers.values())), hits=hits,
                candidates=hits + aliases, aliases=aliases, permanent=permanent,
                aliases_zero_quotient=alias_zero, aliases_positive_quotient=alias_above,
                below_modulus=below_modulus, below_modulus_hits=below_modulus_hits)


def depth_stats(hist, depths, unit):
    bank_shells = Counter(depths.values())
    hit_shells = Counter()
    for y, count in hist.items():
        if y in depths:
            hit_shells[depths[y]] += count
    size = hist.total()
    prefix = 0
    half = None
    for t, count in sorted(hit_shells.items()):
        prefix += count
        if 2 * prefix >= size:
            half = t
            break
    return dict(
        measurements=[
            dict(depth=D, odd_bank=sum(c for t, c in bank_shells.items() if t <= D),
                 exact_hits=sum(c for t, c in hit_shells.items() if t <= D))
            for D in (unit, 2 * unit, 3 * unit)
        ],
        depth_for_half=half,
        unlimited_depth_hits=hit_shells.total(),
        depth_to_recover_all_reachable=max(hit_shells, default=None),
    )


def census(X, d):
    unit = ceil_log2(X)
    depths = raw_bank_depths(X, d)
    bank = {y for y, t in depths.items() if t <= 2 * unit}
    fates, _ = classify(X, 3, d)
    hist, nonroot, warm, checked = cohort(X, d, bank, fates)
    height = max(max(hist, default=0), max(bank))
    k = 1
    while 3**k <= height:
        k += 1
    baseline = bank_stats(hist, nonroot, bank, 6)
    matched = bank_stats(hist, nonroot, bank, k)
    first_free = matched
    for level in range(1, k):
        measure = bank_stats(hist, nonroot, bank, level)
        if measure['aliases'] == 0:
            first_free = measure
            break
    assert matched['aliases'] == 0 and baseline['hits'] == matched['hits']
    assert matched['bank_residues'] == len(bank)
    aligned_hist, aligned_k = aligned_cohort(warm, d, bank)
    aligned = bank_stats(aligned_hist, Counter(), bank, aligned_k)
    assert aligned['aliases'] == 0 and aligned_hist.total() == hist.total()
    aligned['ymax'] = max(aligned_hist, default=None)
    aligned['clock'] = aligned_k
    return dict(X=X, d=d, warmup=4, clock=6, base_depth=2 * unit,
                survivors=hist.total(), ymax=max(hist, default=None), bmax=max(bank),
                raw_replay_checks=checked, baseline=baseline, matched=matched,
                first_observed_alias_free=first_free,
                aligned=aligned, depth_sensitivity=depth_stats(hist, depths, unit)), hist, aligned_hist


def point_mass(previous, modulus, y):
    """Lower dyadic grid value for one bin of the geometric-wait kernel."""
    if y % 3 == 0:
        return 0
    z = y
    total = 0
    for _ in range(TERMS):
        z = 2 * z % modulus
        total <<= 1
        if z % 3 == 1:
            total += previous[z // 3]
    return total >> TERMS


def advance(previous):
    """Compute all bins in linear time using 2*p(y)=p(2y)+F(2y).

    F(3x+1) = previous[x] and F vanishes elsewhere. All units form one
    doubling orbit mod 3^k. A truncated geometric sum at 1 seeds the orbit;
    backward substitution floors each halving in the dyadic grid. If the
    previous level is pointwise below the true scaled mass by at most E,
    the seed error is at most E + 1 + SCALE/2^TERMS < E + 2. Each subsequent
    error is at most ((E+2)+E)/2 + 1/2 <= E+2. Thus the error after level k is
    at most 2k grid units per bin. No approximation is used for support zeros.
    """
    modulus = 3 * len(previous)
    masses = array('Q', [0]) * modulus
    y = 1
    value = point_mass(previous, modulus, y)
    for _ in range(2 * len(previous)):
        masses[y] = value
        source = previous[y // 3] if y % 3 == 1 else 0
        value = (value + source) // 2
        y = (y + modulus) // 2 if y & 1 else y // 2
    assert y == 1
    return masses


def tv_ppm(hist, d, k, previous):
    """Outward-rounded interval for TV using TV = 1 - sum of overlapping mass."""
    size = hist.total()
    if not size:
        return None
    modulus = 3 ** k
    inverse = pow(d, -1, modulus)
    bins = Counter()
    for y, count in hist.items():
        bins[y * inverse % modulus] += count
    low_overlap = high_overlap = 0
    for r, count in bins.items():
        p = point_mass(previous, modulus, r)
        upper = p + 2 * k if r % 3 else 0
        low_overlap += min(count * SCALE, size * p)
        high_overlap += min(count * SCALE, size * upper)
    denom = size * SCALE
    return [(denom - high_overlap) * PPM // denom,
            ceil_ratio((denom - low_overlap) * PPM, denom)]


def verify_model():
    # Independent rational geometric-kernel implementation from Wave 6B.
    current = array('Q', [SCALE])
    for k in range(1, 7):
        numerators, denom = exact_syr_law(k)
        previous = current
        current = advance(previous)
        for r, numerator in enumerate(numerators):
            for m in (current[r], point_mass(previous, 3**k, r)):
                assert m * denom <= SCALE * numerator <= (m + 2*k) * denom


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cutoffs', nargs='+', type=int,
                        default=[10_000, 100_000, 1_000_000])
    args = parser.parse_args()
    if min(args.cutoffs) < 1:
        parser.error('cutoffs must be positive')
    verify_model()
    rows = [census(X, d) for X in sorted(set(args.cutoffs)) for d in (1, -1, 991)]
    by_level = {}
    for row, hist, aligned_hist in rows:
        for label in ('baseline', 'first_observed_alias_free', 'matched', 'aligned'):
            level = row[label]['k']
            # A projection to level 17 is enough to detect very large TV at
            # aligned precisions up to 21, without allocating billions of bins.
            j = min(level, 17) if label == 'aligned' else level
            source = aligned_hist if label == 'aligned' else hist
            by_level.setdefault(j, []).append((row[label], source, row['d']))
    previous = array('Q', [SCALE])
    largest = max(by_level)
    for k in range(1, largest + 1):
        for measure, hist, d in by_level.get(k, []):
            bounds = tv_ppm(hist, d, k, previous)
            if measure['k'] != k:
                # Signed syrLaw(k) is precisely the model's marginal at level k.
                # TV contracts under projection from the finer measured level.
                measure['projected_k'] = k
                measure['projected_TV_ppm_interval'] = bounds
                bounds = [bounds[0], PPM] if bounds else None
            measure['TV_ppm_interval'] = bounds
        if k < largest:
            previous = advance(previous)
    for row, _, _ in rows:
        print(json.dumps(row), flush=True)


if __name__ == '__main__':
    main()
