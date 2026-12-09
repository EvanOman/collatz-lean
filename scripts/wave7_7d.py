#!/usr/bin/env python3
"""Wave 7D exact integer experiments. Run Python with -B."""
from fractions import Fraction
import sys

sys.dont_write_bytecode = True


def _periodic_mass(time, height):
    """A full period realizes every parity word once, with total weight 3^time."""
    periods, remainder = divmod(height, 1 << time)
    mass = periods * 3**time
    for x in range(1, remainder + 1):
        count = 0
        for _ in range(time):
            odd = x & 1
            count += odd
            x = (3*x + 1 if odd else x) // 2
        mass += 1 << count
    return mass


def _direct_moment_max(cap):
    """Exhaust every time and endpoint on a small cap, without block pruning."""
    states = list(range(1, cap + 1))
    weights = [1] * cap
    best = Fraction(1)
    root_time = 0 if cap <= 2 else None
    time = 0
    while root_time is None or time <= root_time:
        time += 1
        mass = 0
        for i, x in enumerate(states):
            odd = x & 1
            states[i] = (3*x + 1 if odd else x) // 2
            weights[i] <<= odd
            mass += weights[i]
            best = max(best, Fraction(mass << time, (i + 1) * 3**time))
        if root_time is None and max(states) <= 2:
            root_time = time
    return best, root_time


def moment_bands(height, ends, width=2048):
    """Return all-time band maxima, first root entries, and refined block counts."""
    import numpy as np
    from wave6_6d import _scan_kernel, _weight

    if not (1 <= height <= 2**24 and 1 <= width <= 2**15):
        raise ValueError("cap or limb block width outside audited range")
    if sorted(set(ends)) != list(ends) or not ends or ends[-1] != height:
        raise ValueError("strictly increasing positive band ends must terminate at cap")
    if min(ends) < 1 or any(h % width for h in ends[:-1]):
        raise ValueError("interior band boundaries must be positive block multiples")

    starts = [1] + [end + 1 for end in ends[:-1]]
    # Each tuple (numerator, denominator, mass, H, m) is an attained value.
    best = [(h, h, h, h, 0) for h in starts]
    root = [0 if hi <= 2 else None for hi in ends]
    refined = [0] * len(ends)
    states = np.arange(1, height + 1, dtype=np.int64)
    odds = np.zeros(height, dtype=np.int16)
    advance = _scan_kernel()  # checked int64 states, base-2^32 limb sums
    threes = 1
    time = 0
    while any(t is None for t in root) or time <= max(root):
        time += 1
        if time > 4096:
            raise ArithmeticError("root tail certification exceeded configured horizon")
        threes *= 3
        limbs, peaks, _, _ = advance(states, odds, width, time // 32 + 1)
        for band, (lo, hi) in enumerate(zip(starts, ends)):
            if root[band] is None and peaks[(lo - 1)//width:(hi + width - 1)//width].max() <= 2:
                root[band] = time

        mass = 0
        band = 0
        for j, row in enumerate(limbs.tolist()):
            lo, hi = j*width + 1, min((j + 1)*width, height)
            if lo > ends[band]:
                band += 1
            before = mass
            mass += _weight(row)
            bn, bd, *_ = best[band]
            if (mass * bd << time) <= bn * threes * lo:
                continue
            refined[band] += 1
            local = before
            rhs = bn * threes
            for h, count in enumerate(odds[lo - 1:hi].tolist(), lo):
                local += 1 << count
                if (local * bd << time) > rhs * h:
                    bn, bd = local << time, threes * h
                    rhs = bn * threes
                    best[band] = bn, bd, local, h, time
            if local != mass:
                raise ArithmeticError("limb sum mismatch")
    return best, root, refined


def moments(bits=24):
    """Sweep every H and m, with both phases of the common root cycle."""
    if not 0 <= bits <= 24:
        raise ValueError("height exponent must be between 0 and 24")
    for cap in (2, 17, 83, 257):
        records, root, _ = moment_bands(cap, [cap], width=13)
        assert (Fraction(*records[0][:2]), root[0]) == _direct_moment_max(cap)
    height = 1 << bits
    ends = [1 << i for i in (21, 22, 23) if (1 << i) < height] + [height]
    records, roots, refined = moment_bands(height, ends)
    for end, row, root, count in zip(ends, records, roots, refined):
        numerator, denominator, mass, h, time = row
        assert _periodic_mass(time, h) == mass
        print("band end, m, H, W, exact R, root entry, refined blocks",
              end, time, h, mass, Fraction(numerator, denominator), root, count, flush=True)
    winning = max(records, key=lambda row: Fraction(*row[:2]))
    if bits >= 7:
        assert winning[2:] == (42060480512, 83, 45)
    print("last shortcut time checked", max(roots) + 1, flush=True)


def bank_census():
    """Replay 7B's fixed-clock cohorts, with exact coverage of the full residue space."""
    from wave7_7b import census

    # Exact constants in the entropy bound for the depth-truncated banks.
    assert 5**1089 > 2**2525
    assert 25**2475 < 2**2450 * 11**1089 * 14**1386
    for cutoff in (10_000, 100_000, 1_000_000):
        for offset in (-1, 991):
            row, _, _ = census(cutoff, offset)
            matched, baseline = row["matched"], row["baseline"]
            height = max(row["ymax"], row["bmax"])
            modulus = matched["modulus"]
            size = matched["bank_residues"]
            n = cutoff - (cutoff + offset) % 2048
            assert 3*n + offset > cutoff and n % 2 == 1
            x = n
            for j in range(1, 11):
                x, rem = divmod(3*x + offset, 2)
                assert rem == 0 and x % 2 == 1 and x > cutoff
                assert (x + offset) * 2**j == 3**j * (n + offset)
            assert x <= height
            assert modulus // 3 <= height < modulus
            assert matched["hits"] == baseline["hits"] and matched["aliases"] == 0
            print("bank", cutoff, offset, height, matched["k"], size, modulus,
                  "coverage", Fraction(size, modulus), "aliases at 729", baseline["aliases"],
                  "exact hits", matched["hits"], "survivors", row["survivors"])


def scalar_sensitivity():
    """Certify the last contiguous exclusion AND an actual adjacent scalar solution."""
    from functools import cache
    from wave5_5d import _circuit_log_bounds

    F = 2**71
    grid = 2**512
    def ceil(x):
        return -(-x.numerator // x.denominator)

    def scaled_logs(n):
        lo, hi = _circuit_log_bounds(n, 320)
        return int(lo*grid), ceil(hi*grid)
    l2, u2 = scaled_logs(2)
    l3, u3 = scaled_logs(3)
    delta_lo = Fraction(1584962500, 10**9)
    delta_hi = Fraction(1584962501, 10**9)
    assert delta_lo < Fraction(l3, u2) < Fraction(u3, l2) < delta_hi

    @cache
    def first_gap(m, floor):
        # At termination the parents are unimodular. A positive log gap below
        # m/floor must have both parent coefficients positive (see report).
        a, b, c, d = 1, 1, 2, 1
        while True:
            assert c*b-a*d == 1 and a*u2-b*l3 < 0
            assert (c*l2-d*u3)*floor >= m*grid
            s, k = a+c, b+d
            low, high = s*l2-k*u3, s*u2-k*l3
            if high < 0:
                a, b = s, k
            elif low > 0 and high*floor < m*grid:
                return s, k, low, high
            else:
                assert low*floor >= m*grid, "log precision exhausted"
                c, d = s, k

    den = 10**12
    @cache
    def budget(m, h, slope, add, block, upper):
        delta = delta_hi if upper else delta_lo
        def multiply(x, factor):
            num = x*factor.numerator
            return (num+factor.denominator-1)//factor.denominator if upper else num//factor.denominator
        rows = [h*den]
        for j in range(1, m):
            y = multiply(rows[-1], delta)
            if j >= block:
                y = min(y, multiply(rows[-block], slope)+add*den)
            rows.append(y)
        return sum(rows)

    def probe(m, slopes, add, block, mu, prefactor):
        power = ceil(mu)
        for bits in range(71, 180):
            floor = 2**bits
            s, k, gap_lo, gap_hi = first_gap(m, floor)
            # In shell 2^j k <= K < 2^(j+1)k, H <= cap + (j+1)*power.
            # The budget scales at most linearly under dilation of its initial H.
            cap = (1+ceil(m/prefactor)*k**power).bit_length()
            if budget(m, cap+power, slopes[1], add, block, True) < k*den:
                assert power <= cap
                return True, (bits, cap, k)
            if budget(m, bits+1, slopes[1], add, block, True) < k*den:
                continue  # N < 2^(bits+1) gives H <= bits+1
            if (gap_hi*(floor+3) < m*grid
                    and (gap_lo*prefactor.denominator)**mu.denominator*k**mu.numerator
                    >= (prefactor.numerator*grid)**mu.denominator
                    and k+m <= s and k >= m
                    and budget(m, bits, slopes[0], add, block, False) >= k*den):
                return False, (floor+3, k, s)
            raise AssertionError(("unresolved bit interval", m, bits, slopes))
        raise AssertionError(("increase certified precision", m))

    def rational(x):
        q = Fraction(x)
        return q, q
    cases = [("BFT", rational("2.4589"), 68, 2)]
    for base in ("1.581", "1.567", "1.50", "1.30"):
        cases.append(("pair "+base, rational(Fraction(base)**2), 68, 2))
        for intercept in (68, 164, 319):
            cases.append((f"triple {base} +{intercept}", rational(Fraction(base)**3),
                          intercept, 3))
    for r in (2, 3, 6):
        cases.append((f"Subspace ideal r={r}", (delta_lo, delta_hi), 68, r))
    cases.append(("T8 effective pair", rational("2.4704"), 9, 2))
    pref = Fraction(1)
    exponents = tuple(map(Fraction, ("48", "30", "20", "18", "14.3", "10", "2.01", "2")))
    for name, slopes, add, block in cases:
        # The gap and budget used for exclusion tighten at every smaller m.
        # The adjacent survivor separately has K >= m and S >= K+m.
        m = 80
        while probe(m, slopes, add, block, exponents[0], pref)[0]:
            m += 1
        for mu in exponents:
            excluded, certificate = probe(m-1, slopes, add, block, mu, pref)
            next_excluded, witness = probe(m, slopes, add, block, mu, pref)
            assert excluded and not next_excluded
            print("scalar", name, "mu", mu, "last", m-1, "first", m,
                  "exclusion", certificate, "witness (N,K,S)", witness)
        if name == "T8 effective pair":
            for cutoff, expected in ((m-1, True), (m, False)):
                result, cert = probe(cutoff, slopes, add, block, Fraction(17), Fraction(1,10**69))
                assert result == expected
                print("scalar T8 prefactor 1e-69", cutoff, result, cert)


def _tile_seed(residues, alphabet):
    """Realize a prescribed list of one-tile keys, using the unique dyadic lift."""
    from wave5_5c import B, M

    start = center = 0
    coefficient = period = 1
    for residue in residues:
        digit = ((residue - center) * pow(coefficient, -1, B)) % B
        start += period * digit
        center, remainder = divmod(M * (center + coefficient * digit) + alphabet[residue][1], B)
        assert remainder == 0
        period *= B
        coefficient *= M
    return start


def tile_spacing():
    """Globally longest certificate-free increasing one-block keys, full alphabet."""
    from bisect import bisect_right
    from wave5_5c import B, tile_words
    from wave6_6c import replay

    alphabet = {r: (w, c) for r, w, c in tile_words()}
    residues = sorted(alphabet)
    for q in (1, 8, 64, 128, 256, 1024, 4096, 65536):
        width = (B//2 - 1) // q
        length, neg_start = max(
            (bisect_right(residues, r + width) - i, -i)
            for i, r in enumerate(residues)
        )
        i = -neg_start
        # Append the immediate successor to this extremal window.
        keys = residues[i:i + length + 1]
        assert len(keys) == length + 1
        assert q * (keys[-2] - keys[0]) < B//2 <= q * (keys[-1] - keys[0])
        denominator = (B//2 + keys[-1] - keys[0] - 1) // (keys[-1] - keys[0])
        error = B - denominator * (keys[-1] - keys[0])
        assert 1 <= denominator <= q and 0 <= error <= B//2
        seed = _tile_seed(keys, alphabet)
        # All prescribed tiles replay in order, including the first period crossing.
        path = replay(seed, len(keys))
        assert [row[0] for row in path] == keys
        print("spacing Q, free keys, sorted index, first, last free, trigger, q, d, seed bits",
              q, length, i, keys[0], keys[-2], keys[-1], denominator, error, seed.bit_length(),
              flush=True)
        if q == 64:
            print("spacing Q64 seed", seed, flush=True)


def _tile_join_79(entries):
    """32-list join on dyadic residues. Each solution is independently replayed."""
    from math import gcd
    from wave5_5c import B, M

    depth = 79
    width = 91
    chunk = 16
    size = 1 << chunk
    mask = size - 1
    period = B**depth
    shift = 27 * depth - width
    count = len(entries)
    terms = []
    for j in range(depth):
        factor = -B**j * pow(M, -j-1, period)
        choices = entries if j < 64 else entries[:1]
        terms.append([(factor*c) % period for _, _, c in choices])
    fixed = sum(row[0] for row in terms[64:])
    pair_count = count**2

    def leaf(j):
        # Enumerate 65536 distinct pairs in a reproducible permutation.
        stride = 2654435761 + 2*j
        while gcd(stride, pair_count) != 1:
            stride += 1
        add = fixed if j == 0 else 0
        rows = []
        for i in range(size):
            pair_id = (i * stride + 2246822519*j) % pair_count
            a, b = divmod(pair_id, count)
            residue = (terms[2*j][a] + terms[2*j + 1][b] + add) % period
            rows.append((residue >> shift, pair_id))
        return rows

    def join(j, leaves):
        if leaves == 1:
            return leaf(j)
        half = leaves//2
        left = join(j, half)
        right = join(j + half, half)
        index = {}
        for value, code in right:
            index.setdefault(value & mask, []).append((value, code))
        rows = []
        for value, code in left:
            for other, rest in index.get((-value) & mask, ()):
                rows.append(((value + other) >> chunk, (code << (23 * half)) | rest))
                if len(rows) == size:
                    return rows
        return rows

    # Four low-chunk matches leave 27 top bits at the final merge.
    left = join(0, 16)
    right = join(16, 16)
    top_mask = (1 << (width - 4*chunk)) - 1
    index = {}
    for value, code in right:
        index.setdefault(value & top_mask, []).append(code)
    seeds = []
    for value, code in left:
        for other in index.get((-value) & top_mask, ()):
            packed = (code << (23*16)) | other
            path = [0] * depth
            for j in reversed(range(32)):
                pair_id = packed & ((1 << 23) - 1)
                path[2*j], path[2*j + 1] = divmod(pair_id, count)
                packed >>= 23
            assert packed == 0
            seed = sum(terms[j][r] for j, r in enumerate(path)) % period
            # The 32 discarded low parts sum to less than 32 units of 2^shift.
            assert 2**71 < seed < (32 << shift) <= 2**2048
            seeds.append((seed, [entries[r][0] for r in path]))
    assert seeds and len({seed for seed, _ in seeds}) == len(seeds)
    return sorted(seeds)


def _tile_flight(seed, path, floor_table):
    """Directly record both first passages and check the floor by shortcut batching."""
    from wave6_6d import _first_floor

    floor = 2**71
    assert seed > floor
    x = seed
    raw = short = 0
    crossing = None
    while x != 1:
        if raw == 100000:
            raise RuntimeError(("unfinished raw orbit", seed, x, raw))
        if x & 1:
            x = 3*x + 1
        else:
            x //= 2
            short += 1
        raw += 1
        if crossing is None and x < floor:
            crossing = (short, raw, x)
    assert crossing == _first_floor(seed, floor_table, 12)
    assert raw >= 45*len(path)
    return (len(path), seed.bit_length(), *crossing, short, raw)


def _tile_matched_controls(alphabet, floor_table):
    """At a fixed 2047-bit height, vary just the prescribed prefix depth."""
    from wave5_5c import B
    from wave6_6c import replay
    from wave6_6d import _extend_tiles

    for depth in (40, 50, 60, 70, 75):
        flights = []
        for rank in (0, 1, 2, 3, 7, 15, 31, 63):
            residue, available = _extend_tiles(27*depth, rank, alphabet)
            assert available >= depth
            period = B**depth
            seed = 2**2046 + residue % period
            path = replay(seed, depth + 1)
            if len(path) > depth:
                # Change the first free base-B digit; every legal key is 8 mod 16
                # and M^depth is odd, so this change forces a grammar exit.
                seed += period
                path = replay(seed, depth + 1)
            assert len(path) == depth and 2**2046 <= seed < 2**2046 + 2*period
            flights.append(_tile_flight(seed, path, floor_table))
        print("matched 2047-bit controls: depth, count, min/max raw floor, min/max raw one",
              depth, len(flights), min(row[3] for row in flights), max(row[3] for row in flights),
              min(row[-1] for row in flights), max(row[-1] for row in flights), flush=True)


def tiles():
    """Greedy depth controls, delayed congruences, and the 79-tile residue join."""
    from hashlib import sha256
    from wave5_5c import B, M, tile_words
    from wave6_6c import replay
    from wave6_6d import _extend_tiles, _floor_jump_table

    entries = tile_words()
    alphabet = {r: (w, c) for r, w, c in entries}
    floor_table = _floor_jump_table(12)
    tile_spacing()
    _tile_matched_controls(alphabet, floor_table)
    for bits in (1024, 1350, 1620, 2048):
        flights = []
        for rank in (0, 1, 2, 3, 7, 15, 31, 63):
            seed, depth = _extend_tiles(bits, rank, alphabet)
            path = replay(seed, depth + 1)
            assert len(path) == depth and seed < 2**bits
            row = _tile_flight(seed, path, floor_table)
            flights.append(row)
            print("greedy cap, rank, tiles, seed bits, floor(short/raw/value), one(short/raw)",
                  bits, rank, *row, flush=True)
        print("cap, min/max tiles, min/max raw floor, min/max raw one", bits,
              min(r[0] for r in flights), max(r[0] for r in flights),
              min(r[3] for r in flights), max(r[3] for r in flights),
              min(r[-1] for r in flights), max(r[-1] for r in flights), flush=True)
    flights = []
    for seed, expected in _tile_join_79(entries):
        path = replay(seed, 256)
        assert len(path) < 256 and [row[0] for row in path[:79]] == expected
        row = _tile_flight(seed, path, floor_table)
        flights.append((seed, row))
        print("join seed, tiles, bits, floor(short/raw/value), one(short/raw)",
              seed, *row, flush=True)
    index, (seed, row) = max(enumerate(flights), key=lambda pair: (pair[1][1][0], pair[1][1][3]))
    seed_digest = sha256(seed.to_bytes((seed.bit_length() + 7)//8, "big")).hexdigest()
    print("deepest/latest-floor sorted zero-based index, seed SHA256(big-endian)", index, seed_digest)
    print("join count, deepest/latest-floor seed and flight", len(flights), seed, *row, flush=True)
    print("join min/max raw first floor, min/max raw one", min(r[3] for _, r in flights),
          max(r[3] for _, r in flights), min(r[-1] for _, r in flights),
          max(r[-1] for _, r in flights), flush=True)
    path = replay(seed, row[0])
    for k in (77, 78):
        centers = [seed] + [r[3] for r in path]
        keys = [center % B**k for center in centers[:len(path) - k + 1]]
        assert all(a < b for a, b in zip(keys, keys[1:]))
        spread = keys[-1] - keys[0]
        period = B**k
        least_q = (period//2 + spread - 1)//spread
        error = period - least_q*spread
        assert 0 <= error <= period//2 and (least_q - 1)*spread < period//2
        b = len(keys) - 1
        num = (period - error) * B**b
        den = least_q * M**b
        height_bound = (num + den - 1)//den - 59
        assert 0 < height_bound <= seed
        print("join block length, increasing keys, least q, lower-bound bits, fraction of seed (ppm)",
              k, len(keys), least_q, height_bound.bit_length(), 1000000*height_bound//seed)

def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("banks", "scalar", "spacing", "tiles", "moments", "all"))
    parser.add_argument("--bits", type=int, choices=range(25), default=24,
                        help="maximum moment height is two to this power (default 24)")
    args = parser.parse_args()
    if args.mode in ("banks", "all"):
        bank_census()
    if args.mode in ("scalar", "all"):
        scalar_sensitivity()
    if args.mode == "spacing":
        tile_spacing()
    if args.mode in ("tiles", "all"):
        tiles()
    if args.mode in ("moments", "all"):
        moments(args.bits)


if __name__ == "__main__":
    main()
