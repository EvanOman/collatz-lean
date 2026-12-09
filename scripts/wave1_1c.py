#!/usr/bin/env python3
"""Exact dyadic stopping and coalescence sieves for three shortcut Collatz maps.

Run with python3 scripts/wave1_1c.py --help. All times count shortcut steps.
No dependencies, generated certificates, cache files or randomness.
"""

import argparse
from array import array
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, localcontext


MAPS = ((3, 1), (3, -1), (5, 1))


def step(n, a, b):
    return (a * n + b) // 2 if n % 2 else n // 2


def drops(n, k, a, b):
    x = n
    for _ in range(k):
        x = step(x, a, b)
        if x < n:
            return True
    return False


@dataclass
class SieveLevel:
    k: int
    growth: int
    pure: int
    merged: int
    pure_residues: list
    merged_residues: list
    exceptions: list


def sieve(a, b, max_k, emit_levels):
    """Sieve every cylinder, including cylinders whose smallest n is 0 or 1.

    Label 0 certifies all n>1 drop. Label 1 means no contractive prefix.
    Label 2 means a contractive prefix exists but the smallest n>1 fails.
    Q*t+r at level k maps to a**s*t+endpoint after k steps, Q=2**k.
    """
    endpoints, odd_counts, labels = [0], bytearray([0]), bytearray([1])
    powers = [a**s for s in range(max_k + 1)]
    for k in range(1, max_k + 1):
        half, period = len(endpoints), 1 << k
        # Fixed-width storage is only used when a**k bounds every endpoint.
        next_endpoints = array("Q") if powers[k].bit_length() <= 64 else []
        next_counts, next_labels = bytearray(), bytearray()
        seen = [set() for _ in range(k + 1)]
        growth = pure = merged = 0
        pure_residues, merged_residues, exceptions = [], [], []
        for upper in (False, True):
            for low, old_endpoint in enumerate(endpoints):
                s = odd_counts[low]
                r = low + half if upper else low
                x = old_endpoint + powers[s] if upper else old_endpoint
                odd = x % 2
                end = (a * x + b) // 2 if odd else x // 2
                s += odd
                label = labels[low]
                smallest = r if r > 1 else r + period
                if label == 1 and powers[s] < period:
                    # Negative b always drops on a contractive prefix.
                    end_at_smallest = end if r > 1 else end + powers[s]
                    label = 0 if b < 0 or end_at_smallest < smallest else 2
                elif label == 2:
                    # A split can raise the minimum seed past an earlier
                    # contractive prefix's threshold. Test all prefixes.
                    label = 0 if drops(smallest, k, a, b) else 2
                next_endpoints.append(end)
                next_counts.append(s)
                next_labels.append(label)
                if label:
                    growth += label == 1
                    pure += 1
                    if label == 2:
                        exceptions.append(r)
                    if k in emit_levels:
                        pure_residues.append(r)
                    if end not in seen[s]:
                        merged += 1
                        if k in emit_levels:
                            merged_residues.append(r)
                seen[s].add(end)
        yield SieveLevel(k, growth, pure, merged, pure_residues, merged_residues,
                         exceptions)
        endpoints, odd_counts, labels = next_endpoints, next_counts, next_labels


def check_small_sieves():
    """Independent orbit tests of exact labels and affine equalities to k=8."""
    for a, b in MAPS:
        for row in sieve(a, b, 8, set(range(1, 9))):
            k, period = row.k, 1 << row.k
            pure, merged, growth = [], [], 0
            endpoint_pairs = set()
            for r in range(period):
                small = r if r > 1 else r + period
                # At n > a**k, every prefix's integer slope difference
                # dominates its additive numerator (absolute value ≤ a**k).
                big = period * (a**k + 1) + r
                growth += not drops(big, k, a, b)
                witness = small if b > 0 else big
                x, y = r, r + period
                for _ in range(k):
                    x, y = step(x, a, b), step(y, a, b)
                # Two evaluations identify the entire affine endpoint map.
                if not drops(witness, k, a, b):
                    pure.append(r)
                    if (x, y) not in endpoint_pairs:
                        merged.append(r)
                endpoint_pairs.add((x, y))
            assert (pure, merged, growth) == (
                row.pure_residues, row.merged_residues, row.growth
            ), (a, b, k)


def growth_count(a, depth):
    """Count words for which a**s_i > 2**i at every nonempty prefix.

    counts starts at the current minimum feasible odd count. Each step is
    Pascal addition followed by deletion of counts at/below the barrier.
    """
    counts = [1]
    barrier_power = 1
    for j in range(1, depth + 1):
        middle = [left + right for left, right in zip(counts, counts[1:])]
        counts = [counts[0], *middle, counts[-1]]
        if barrier_power <= 1 << j:
            barrier_power *= a
            counts = counts[1:]
    return sum(counts)


def inverse_cover(a, b, depth):
    """Cover residues mod a**depth by a contractive inverse word to a smaller seed.

    Each inverse word of length d has endpoint (2**d*n-b*c)/a**s.
    Divisibility at the endpoint implies integrality at all its prefixes:
    appending a letter doubles the numerator and adds a multiple of a**s.
    Positivity is preserved at every integral inverse step from positive n.
    """
    period = a**depth
    covered = bytearray(period)
    words = [(1, 0)]
    for d in range(1, depth + 1):
        scale = 1 << d
        new_words = []
        for denom, c in words:
            new_words.append((denom, 2 * c))  # inverse even
            new_words.append((a * denom, 2 * c + denom))  # inverse odd
        for denom, c in new_words:
            if scale >= denom:
                continue
            r0 = (b * c * pow(scale, -1, denom)) % denom
            for r in range(r0, period, denom):
                n = r if r > 1 else r + period
                if scale * n - b * c < denom * n:
                    covered[r] = 1
        words = new_words
    return covered


def has_ancestor_below(start, bound, a, b, depth):
    if start < bound:
        return True
    frontier = [start]
    for _ in range(depth):
        new = []
        for x in frontier:
            new.append(2 * x)
            y, remainder = divmod(2 * x - b, a)
            if remainder == 0 and y > 0 and y % 2:
                if y < bound:
                    return True
                new.append(y)
        frontier = new
    return False


def check_inverse_covers():
    for a, b in MAPS:
        for h in range(1, 5):
            covered = inverse_cover(a, b, h)
            period = a**h
            for r, good in enumerate(covered):
                low = r if r > 1 else r + period
                high = period * (a**h + 2**h) + r
                assert good == (has_ancestor_below(low, low, a, b, h)
                                and has_ancestor_below(high, high, a, b, h))


def check_two_sided(a, b, depth):
    """Test every pair of times i,j ≤ depth at the least positive CRT witness."""
    dyadic, odd = 2**depth, a**depth
    r = -b * pow((a - 2) * odd, -1, dyadic) % dyadic
    n = r * odd
    target = n
    for _ in range(depth + 1):
        assert not has_ancestor_below(target, n, a, b, depth), (a, b, n, target)
        target = step(target, a, b)
    return n


def merge_witness(a, b, k, r, smaller):
    """Verify the larger cylinder survives U and the affine endpoints coincide."""
    assert 1 < smaller < r < 1 << k
    x, y = r, smaller
    sx = sy = 0
    for j in range(1, k + 1):
        sx += x % 2
        sy += y % 2
        x, y = step(x, a, b), step(y, a, b)
        assert a**sx > 1 << j and x >= r
    assert (x, sx) == (y, sy)
    print(f"{a}n{b:+d} surviving cylinder r={r} merges with r'={smaller} at k={k}; "
          f"common endpoint={x}, odd count={sx}")


def check_first_minus_merge():
    """Exclude all ties on surviving words through k=28 without a 2**28 array.

    If 3**s * r - B and 3**s * (r-d) - B' coincide, then
    3**s * d = B - B' <= B. A shorter tie extends to depth 28 by
    appending all odd steps after the two orbits coincide.
    """
    k = 28
    visited = pairs = 0

    def visit(j, r, x, slope, period, offset, odds):
        nonlocal visited, pairs
        if j == k:
            visited += 1
            for gap in range(1, min(r, offset // slope) + 1):
                pairs += 1
                y, count = r - gap, 0
                for _ in range(k):
                    if y % 2:
                        y = (3 * y - 1) // 2
                        count += 1
                    else:
                        y //= 2
                assert (y, count) != (x, odds), (j, r, gap)
            return
        for odd in (0, 1):
            new_slope = 3 * slope if odd else slope
            if new_slope <= 2 * period:
                continue
            high = x % 2 != odd
            lifted = x + slope if high else x
            visit(j + 1, r + period if high else r,
                  (3 * lifted - 1) // 2 if odd else lifted // 2,
                  new_slope, 2 * period, 3 * offset + period if odd else offset,
                  odds + odd)

    visit(0, 0, 0, 1, 1, 0, 0)
    assert visited == growth_count(3, k)
    print(f"3n-1, k={k}: no ties into a smaller seed, {visited} surviving words, "
          f"{pairs} candidate pairs tested. First elimination is at k=29.")


def reverse_distances(a, b, depth):
    """Complete inverse BFS to depth, with no cutoff in the vertex value."""
    distance = {1: 0}
    frontier = [1]
    for d in range(1, depth + 1):
        new = []
        for m in frontier:
            parents = [2 * m]
            odd, remainder = divmod(2 * m - b, a)
            if remainder == 0 and odd > 0 and odd % 2:
                parents.append(odd)
            for n in parents:
                if n not in distance:
                    distance[n] = d
                    new.append(n)
        frontier = new
    return distance


def orbit(n, a, b, horizon):
    """Return first root time, first drop, and minimum in a detected other cycle."""
    seen = {}
    x, glide = n, None
    for t in range(horizon + 1):
        if x < n and glide is None:
            glide = t
        if x == 1:
            return t, glide, None
        if x in seen:
            entry = seen[x]
            cycle_min = min(v for v, i in seen.items() if i >= entry)
            return None, glide, cycle_min
        seen[x] = t
        if t < horizon:
            x = step(x, a, b)
    return None, glide, None


def cycle(n, a, b):
    path = [n]
    x = step(n, a, b)
    while x != n:
        assert x not in path
        path.append(x)
        x = step(x, a, b)
    return path


def orbit_report(a, b, limit, depth, horizon):
    reverse = reverse_distances(a, b, depth)
    root = censored = glide_censored = never_drop = 0
    cycles = Counter()
    depth_records, glide_records = [], []
    for n in range(1, limit + 1):
        time, glide, cycle_min = orbit(n, a, b, horizon)
        if horizon >= depth:
            assert reverse.get(n) == (time if time is not None and time <= depth else None)
        if time is not None:
            root += 1
            if n % 2 and (not depth_records or time > depth_records[-1][1]):
                depth_records.append((n, time))
        elif cycle_min is not None:
            cycles[cycle_min] += 1
        else:
            censored += 1
        if n == 1:
            continue
        if glide is not None:
            if n % 2 and (not glide_records or glide > glide_records[-1][1]):
                glide_records.append((n, glide))
        elif cycle_min is not None:
            never_drop += 1
        else:
            glide_censored += 1
    assert root + sum(cycles.values()) + censored == limit
    reached = sum(n <= limit for n in reverse)
    print(f"\n{a}n{b:+d}, N={limit}, BFS depth={depth}, forward horizon={horizon}")
    print(f"BFS reached={reached}/{limit}, all vertices={len(reverse)}, max vertex={max(reverse)}")
    print(f"root reached={root}/{limit}, proven other cycles={sum(cycles.values())}, unresolved={censored}")
    print(f"other cycle basins (cycle minimum: seeds)={dict(sorted(cycles.items()))}")
    print(f"first drop among n>1: finite={limit-1-never_drop-glide_censored}, "
          f"never (repetition)={never_drop}, unresolved={glide_censored}")
    print(f"odd root-depth records (n, steps)={depth_records}")
    print(f"odd finite-glide records (n, steps)={glide_records}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=22, help="enumerate all residues at each level")
    parser.add_argument("--show-residues", type=int, nargs="*", default=[4],
                        help="print the actual survivor lists for these levels")
    parser.add_argument("--limit", type=int, default=10000, help="positive seeds, inclusive")
    parser.add_argument("--bfs-depth", type=int, default=32)
    parser.add_argument("--horizon", type=int, default=1000)
    parser.add_argument("--inverse-depth", type=int, default=8,
                        help="maximum inverse-word length for the coprime CRT sieve")
    parser.add_argument("--growth-depth", type=int, default=4000,
                        help="depth for the exact 5n+1 coefficient-prefix dynamic program")
    parser.add_argument("--check-first-minus-merge", action="store_true",
                        help="exhaustively rule out 3n-1 same-block merges through k=28")
    args = parser.parse_args()
    if (not 1 <= args.max_k <= 255 or args.limit < 1
            or min(args.bfs_depth, args.horizon, args.inverse_depth, args.growth_depth) < 0):
        parser.error("require 1 <= max-k <= 255, limit >= 1, nonnegative depths")
    if args.horizon < args.bfs_depth:
        parser.error("horizon must cover the BFS depth for the cross-check")
    check_small_sieves()
    check_inverse_covers()
    selected = set(args.show_residues)
    rows = [list(sieve(a, b, args.max_k, selected)) for a, b in MAPS]
    print("G=no contractive prefix, U=pure survivors, C=survivors after same-block merging")
    print("k denominator   G3 U3+ C3+ U3- C3-   G5 U5+ C5+")
    for plus, minus, five in zip(*rows):
        assert plus.growth == minus.growth
        k = plus.k
        print(k, 1 << k, plus.growth, plus.pure, plus.merged,
              minus.pure, minus.merged, five.growth, five.pure, five.merged)
    for (a, b), levels in zip(MAPS, rows):
        assert growth_count(a, args.max_k) == levels[-1].growth
        for row in levels:
            if row.k in selected:
                print(f"{a}n{b:+d}, k={row.k}: U={row.pure_residues}, C={row.merged_residues}")
        print(f"{a}n{b:+d}, k={args.max_k}: exceptional residues in U with a contracting "
              f"prefix={levels[-1].exceptions}")
        witnesses = [check_two_sided(a, b, k) for k in range(1, 13)]
        print(f"No smaller seed joins within K steps on each side at its CRT witness, "
              f"K=1..12; K=8 seed={witnesses[7]}")
        print("h, inverse-uncovered, inverse-modulus, combined CRT-uncovered, CRT-modulus")
        for h in range(1, args.inverse_depth + 1):
            covered = inverse_cover(a, b, h)
            period = len(covered)
            residual = period - sum(covered)
            print(h, residual, period, residual * levels[-1].merged, period << args.max_k)
    for witness in [(3, 1, 6, 15, 14), (3, -1, 29, 282858841, 282858839),
                    (5, 1, 13, 1637, 1635)]:
        merge_witness(*witness)
    if args.check_first_minus_merge:
        check_first_minus_merge()
    count = growth_count(5, args.growth_depth)
    with localcontext() as context:
        context.prec = 54
        fraction = Decimal(count) / Decimal(1 << args.growth_depth)
        print(f"5n+1 fraction with no coefficient contraction through {args.growth_depth}: {fraction}")
    for a, b in MAPS:
        orbit_report(a, b, args.limit, args.bfs_depth, args.horizon)
    for n in (5, 17):
        print(f"3n-1 cycle of {n}: {cycle(n, 3, -1)}")


if __name__ == "__main__":
    main()
