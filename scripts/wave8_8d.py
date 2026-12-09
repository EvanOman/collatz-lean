#!/usr/bin/env python3
"""Wave 8D numerical replays. Run with Python -B; moments uses NumPy and Numba."""

import argparse
from fractions import Fraction
import sys

sys.dont_write_bytecode = True


def moment_records(cap, ends, width=2048):
    """Maximize R_m(H) by exact base-2^32 block sums and integer cross-products."""
    import numpy as np
    from wave6_6d import _scan_kernel, _weight

    if not 1 <= cap <= 2**25 or not 1 <= width <= 2048:
        raise ValueError("cap must be in [1,2^25] and block width in [1,2048]")
    if (not ends or ends != sorted(set(ends)) or ends[-1] != cap or ends[0] <= 0
            or any(h % width for h in ends[:-1])):
        raise ValueError("interior band ends must be positive increasing block multiples")
    starts = [1] + [h + 1 for h in ends[:-1]]
    # An incumbent is (numerator, denominator, W, H, m), initially R_0=1.
    best = [(h, h, h, h, 0) for h in starts]
    root = [0 if end <= 2 else None for end in ends]
    states = np.arange(1, cap + 1, dtype=np.int64)
    counts = np.zeros(cap, dtype=np.int16)
    advance = _scan_kernel()
    threes = 1
    for m in range(1, 4097):
        threes *= 3
        limbs, peaks, _, _ = advance(states, counts, width, 1 + m//32)
        mass = 0
        for i, (start, end) in enumerate(zip(starts, ends)):
            first, stop = (start - 1)//width, (end + width - 1)//width
            if root[i] is None and peaks[first:stop].max() <= 2:
                root[i] = m
            num, den, *_ = best[i]
            for j, row in enumerate(limbs[first:stop].tolist(), first):
                left, right = j*width + 1, min((j + 1)*width, end)
                before = mass
                mass += _weight(row)
                # One full parity period adds 3^m to W. At fixed H mod 2^m,
                # R = 1 + const/H, so any value above 1 is largest in the first period.
                if m < 25 and left >= start + (1 << m):
                    continue
                # Every W_m(H) <= W_m(right), and every H >= left.
                if ((mass*den) << m) <= num*threes*left:
                    continue
                local = before
                for h, odd in enumerate(counts[left-1:right].tolist(), left):
                    local += 1 << odd
                    if ((local*den) << m) > (num*threes)*h:
                        num, den = local << m, threes*h
                        best[i] = num, den, local, h, m
                assert local == mass
        # After common root entry all R_{m+2} = (8/9)R_m.
        if all(t is not None for t in root) and m > max(root):
            return best, root
    raise ArithmeticError("common root entry and both tail phases not certified")


def last_root_seeds(cap, ends):
    """An independent per-seed stopping-time DP, with no moment weights or block pruning."""
    import numpy as np
    from numba import njit

    @njit
    def first_entries(cap):
        times = np.zeros(cap + 1, dtype=np.int16)
        for n in range(3, cap+1):
            x = n
            steps = 0
            while x >= n:
                if x > (2**63-2)//3 or steps >= 4096:
                    raise ArithmeticError("root-time DP exceeded its checked bounds")
                x = (3*x+1 if x & 1 else x)//2
                steps += 1
            total = steps + times[x]
            if total >= 2**15:
                raise OverflowError("root-time DP counter")
            times[n] = total
        return times

    times = first_entries(cap)
    return [(int(times[lo:hi+1].max()), lo + int(times[lo:hi+1].argmax()))
            for lo, hi in zip([1]+[end+1 for end in ends[:-1]], ends)]


def moments(bits):
    from wave7_7d import _direct_moment_max, _periodic_mass

    for cap in (2, 17, 83, 257):
        rows, root = moment_records(cap, [cap], 13)
        assert (Fraction(*rows[0][:2]), root[0]) == _direct_moment_max(cap)
    cap = 1 << bits
    ends = [1 << k for k in (21, 22, 23, 24) if 1 << k < cap] + [cap]
    rows, roots = moment_records(cap, ends)
    last = last_root_seeds(cap, ends)
    for end, (num, den, mass, h, m), root, (check, seed) in zip(ends, rows, roots, last):
        assert root == check
        assert _periodic_mass(m, h) == mass
        print("band_end m H W ratio last_root first_seed_at_last_root", end, m, h, mass,
              Fraction(num, den), root, seed, flush=True)
    winner = max(rows, key=lambda row: Fraction(*row[:2]))
    print("all-band winner (m, H, W)", *reversed(winner[2:]), "last checked m", max(roots)+1)


def crt_tile_seed(entries, alphabet, initial_odds, depth, past_length, variant):
    """CRT an independently prescribed Syracuse past with an odd run and a tile itinerary."""
    from wave5_5c import B
    from wave7_7d import _tile_seed

    # Select tile indices reproducibly with a fixed 32-bit generator.
    state = variant + 1
    path = []
    for _ in range(depth):
        state = (1664525*state + 1013904223) % 2**32
        path.append(entries[state % len(entries)][0])
    first_tile = _tile_seed(path, alphabet)
    tile_period = B**depth
    # From n = 2^L u - 1, L odd shortcuts lead to 3^L u - 1.
    u = (first_tile + 1)*pow(3, -initial_odds, tile_period) % tile_period
    dyadic_period = tile_period << initial_odds
    dyadic_seed = ((u << initial_odds) - 1) % dyadic_period
    three = 3**past_length
    exponents = [1 + int((j+variant) % 5 == 0) for j in range(past_length)]
    past_residue = 0
    for e in exponents:
        past_residue = (3*past_residue+1)*pow(2, -e, three) % three
    seed = dyadic_seed + dyadic_period * (
        (past_residue-dyadic_seed)*pow(dyadic_period, -1, three) % three)
    period = three*dyadic_period
    low = 1 << 4095
    assert period <= low
    seed += ((low - seed + period - 1)//period)*period
    assert low <= seed < 2*low
    # An odd endpoint has an odd preimage for every indicated valuation.
    # When L=0 the tile starts even, so the mixed CRT families all use L>0.
    x = seed
    for e in reversed(exponents):
        x, rem = divmod((x << e)-1, 3)
        assert rem == 0 and x > 0 and x & 1
    for e in exponents:
        x, rem = divmod(3*x+1, 1 << e)
        assert rem == 0 and x & 1
    assert x == seed
    for _ in range(initial_odds):
        assert x & 1
        x = (3*x + 1)//2
    assert x % tile_period == first_tile
    return seed, x, path


def raw_flight(seed, table):
    """Measure first passages directly, and independently check the floor by quotient jumps."""
    from wave6_6d import _first_floor

    floor = 1 << 71
    glide = crossing = None
    x = peak = seed
    peak_time = 0
    even_steps = 0  # completed shortcuts at an even-to-next transition
    for raw in range(100001):
        if glide is None and x < seed:
            glide = raw
        if crossing is None and x < floor:
            crossing = (even_steps, raw, x)
        if x == 1:
            assert crossing == _first_floor(seed, table, 12)
            # Store floor(log2(peak/seed)) with exact integer shifts.
            exponent = peak.bit_length() - seed.bit_length()
            exponent -= int(peak < (seed << exponent))
            assert (seed << exponent) <= peak < (seed << (exponent+1))
            return glide, crossing[1], crossing[2], raw, exponent, peak, peak_time
        if x & 1:
            x = 3*x+1
            if x > peak:
                peak, peak_time = x, raw + 1
        else:
            x //= 2
            even_steps += 1
    raise ArithmeticError(("unfinished raw orbit", seed, x))


def escape(all_seeds=False):
    from hashlib import sha256
    from wave5_5c import B, M, tile_words
    from wave6_6c import replay
    from wave6_6d import _extend_tiles, _floor_jump_table

    entries = tile_words()
    alphabet = {r: (word, c) for r, word, c in entries}
    table = _floor_jump_table(12)
    flights = []
    peaks = {}

    def record(variant, initial_odds, seed, tile_start, prescribed):
        x = tile_start
        depth = 0
        while x % B in alphabet:
            key = x % B
            if depth < len(prescribed):
                assert key == prescribed[depth]
            word, c = alphabet[key]
            before = x
            for digit in word:
                assert int(digit) == x % 2
                x = (3*x+1 if x & 1 else x)//2
            assert len(word) == 27 and word.count("1") == 18
            assert B*x == M*before + c and (B*x-c) % 243 == 0
            depth += 1
            if depth > 512:
                raise ArithmeticError("tile exit horizon exceeded")
        assert depth >= len(prescribed)
        glide, crossing, landing, one, exponent, peak, peak_time = raw_flight(seed, table)
        peaks[seed] = peak, peak_time
        flights.append((depth, glide, crossing, one, exponent, landing, initial_odds,
                        variant, seed, tile_start))

    for rank in (0, 1, 2, 3, 7, 15, 31, 63):
        seed, depth = _extend_tiles(4096, rank, alphabet)
        assert 0 < seed < 2**4096
        record(rank, 0, seed, seed, [])
        assert flights[-1][0] == depth
    for initial_odds, depth, past in ((32,149,20), (190,143,24), (1040,111,30), (1360,100,20)):
        for variant in range(32):
            seed, tile_start, path = crt_tile_seed(entries, alphabet, initial_odds, depth, past, variant)
            record(variant, initial_odds, seed, tile_start, path)
    assert len({row[-2] for row in flights}) == len(flights)
    if all_seeds:
        for row in flights:
            print("depth glide floor one peak_exponent landing initial_odds variant seed peak peak_time",
                  *row[:-1], *peaks[row[-2]])
    for l in sorted({row[6] for row in flights}):
        group = [row for row in flights if row[6] == l]
        print("initial_odds count min/max(depth,glide,floor,one,floor_log2(peak/seed))", l, len(group),
              *[(min(r[i] for r in group), max(r[i] for r in group)) for i in range(5)])
    for name, index in (("depth", 0), ("glide", 1), ("floor", 2), ("one", 3), ("peak", 4)):
        if name == "peak":
            row = max(flights, key=lambda r: Fraction(peaks[r[-2]][0], r[-2]))
        else:
            row = max(flights, key=lambda r: (r[index], r[2]))
        depth, *_, seed, tile_start = row
        assert len(replay(tile_start, depth+1)) == depth  # includes nested shadow windows
        digest = sha256(seed.to_bytes((seed.bit_length()+7)//8, "big")).hexdigest()
        print("winner depth glide floor one peak_exponent landing initial_odds variant bits sha256",
              name, *row[:-2], seed.bit_length(), digest)
        print("seed", seed)
        if name == "peak":
            peak, when = peaks[seed]
            print("peak time and exact peak/start", when, Fraction(peak, seed))


def bank_masses(cutoff, offset, levels):
    """Exact empirical law on every surviving integer, with raw-path cross-checks."""
    from wave5_5b import ceil_log2, inverse_bank
    from wave6_6b import odd_step, reference
    from wave7_7b import raw_bank_depths
    from wave8_8b import exact_group_sum

    depth = 2 * ceil_log2(cutoff)
    bank = {n for n, i in raw_bank_depths(cutoff, offset).items() if i <= depth}
    assert bank == {n for n in inverse_bank(cutoff, depth, 3, offset) if n % 2}
    residues = {k: {n % 3**k for n in bank} for k in levels}
    weights, hits, alias = [], [], {k: [] for k in levels}
    count, bad_count = 0, 0
    for n in range(1, cutoff+1, 2):
        x = n
        excluded = x in bank
        for _ in range(4):
            x = odd_step(x, offset)
            excluded |= x in bank
        for _ in range(6):
            x = odd_step(x, offset)
            if x in bank:
                break
        if n <= 101 or n % 1024 == 1:
            warm, _, end = reference(n, offset, 4, 6, bank)
            assert warm == excluded and (warm or end == x)
        if excluded:
            continue
        length = (cutoff // n).bit_length()
        w = Fraction((1 << length)-1, n << (length-1))
        weights.append(w)
        count += length
        if offset == 991 and n % 991 == 0:
            assert x % 991 == 0 and x not in bank
            bad_count += length
        if x in bank:
            hits.append(w)
        else:
            for k in reversed(levels):
                if x % 3**k in residues[k]:
                    alias[k].append(w)
                    break
    total, hit = exact_group_sum(weights), exact_group_sum(hits)
    if total == 0:
        raise ValueError("empty survivor cohort")
    if offset == 991:
        assert bad_count == cutoff//991
    wrong = Fraction()
    rows = {}
    for k in reversed(levels):
        wrong += exact_group_sum(alias[k])
        rows[k] = ((hit + wrong)/total, wrong, residues[k])
    return rows, count, len(bank)


def phase_index(y, k):
    """Discrete log to base 2 on the units modulo 3^k, by ternary lifting."""
    if y % 3 == 0:
        raise ValueError("a nonunit has no doubling phase")
    e = int(y % 3 == 2)
    period, modulus = 2, 3
    for _ in range(1, k):
        modulus *= 3
        e = next(i for i in (e, e+period, e+2*period) if pow(2, i, modulus) == y % modulus)
        period *= 3
    return e


def numerator_layer(prev, *, prime=None):
    """Integer numerators with common denominator product_j (2^ord_j-1).
    Evaluate exactly, or apply the integer circuit homomorphically modulo prime.
    A(2^-1 y) = (A(y) + (2^ord-1) F(y))/2; one periodic sum seeds the cycle.
    """
    from array import array
    m = 3*len(prev)
    t = 2*len(prev)
    y, v = 1, 0
    factor = (1 << t)-1 if prime is None else (pow(2, t, prime)-1) % prime
    for _ in range(t):
        y = 2*y % m
        v = 2*v + (prev[y//3] if y % 3 == 1 else 0)
        if prime is not None:
            v %= prime
    assert y == 1
    a = [0]*m if prime is None else array("I", [0])*m
    initial = v
    for _ in range(t):
        a[y] = v
        f = prev[y//3] if y % 3 == 1 else 0
        if prime is None:
            v += (f << t)-f
            assert v % 2 == 0
        else:
            v = (v + factor*f) % prime
            v += (v % 2)*prime
        v //= 2
        y = (y + (y % 2)*m)//2
    assert y == 1 and v == initial
    return a


def model_factors(k):
    """Exact integer-polynomial circuit. Each (stride, radix) is the operator
    sum_{i<radix} 2^(i*stride) T^(i*stride), where T f(z)=f(z^2).
    Each level starts by lifting G(z) to z G(z^3) modulo z^(3^level)-1.
    """
    return [[(1, 2)] + [(2*3**h, 3) for h in range(j-1)] for j in range(1, k+1)]


def expand_factors(k):
    """Independent direct expansion of the factored numerator in the cyclic group ring."""
    a = [1]
    for level in model_factors(k):
        m = 3*len(a)
        v = [0]*m
        v[1::3] = a
        for stride, radix in level:
            doubled = pow(2, stride, m)
            acc = v.copy()
            for x, mass in enumerate(v):
                y = x
                for i in range(1, radix):
                    y = y*doubled % m
                    acc[y] += mass << (i*stride)
            v = acc
        a = v
    return a


def expand_model(k, phases):
    """Expand an exact (level, doubling-phase mask) numeral into a reduced fraction.
    Dense expansion uses quadratic-in-3^k bits. High levels use its factored form.
    """
    a, den = [1], 1
    for level in range(1, k+1):
        den *= (1 << (2*len(a)))-1
        a = numerator_layer(a)
    return Fraction(sum(a[pow(2, j, len(a))] for j in phases), den)


def bank_experiment(cutoff=10000, exact=False):
    """Print bank data. --exact adds lossless hex fractions and model phase masks."""
    from array import array
    import json
    from wave6_6b import exact_syr_law
    from wave7_7b import advance, point_mass, SCALE
    from wave8_8b import enclosure

    if cutoff < 2:
        raise ValueError("cutoff must exceed one")
    levels = range(6, 18)
    if exact:
        print(json.dumps(dict(model_numerator_cyclic_factors=model_factors(17))), flush=True)
    cohorts = {}
    for d in (-1, 991):
        cohorts[d], survivors, size = bank_masses(cutoff, d, levels)
        print(json.dumps(dict(X=cutoff, d=d, survivors=survivors, odd_bank=size)), flush=True)
    # Independent images of the numerator over Z and a finite field, plus outward real bounds.
    prime = 1000000007
    modular, grid, big = [1], array("Q", [SCALE]), [1]
    denominator, den_mod = 1, 1
    for k in range(1, 18):
        modulus = 3**k
        period = 2*(modulus//3)
        if k <= 10:
            big = numerator_layer(big)
            denominator *= (1 << period)-1
        if k <= 6:
            oracle, den = exact_syr_law(k)
            assert denominator == den and big == oracle == expand_factors(k)
        modular = numerator_layer(modular, prime=prime)
        den_mod = den_mod * (pow(2, period, prime)-1) % prime
        old_grid = grid
        if k < 17:
            grid = advance(grid)
        if k not in levels:
            continue
        for d, cohort in cohorts.items():
            p, w, bank = cohort[k]
            inv = pow(d, -1, modulus)
            support = sorted({y*inv % modulus for y in bank if y % 3})
            phases = sorted(phase_index(y, k) for y in support)
            assert sorted(pow(2, e, modulus) for e in phases) == support
            lo_num = sum(point_mass(old_grid, modulus, y) for y in support)
            hi_num = lo_num + 2*k*len(support)
            lo, hi = Fraction(lo_num, SCALE), Fraction(hi_num, SCALE)
            num_mod = sum(modular[y] for y in support) % prime
            q = None
            if k <= 10:
                num = sum(big[y] for y in support)
                q = Fraction(num, denominator)
                assert num % prime == num_mod and denominator % prime == den_mod and lo <= q <= hi
            row = dict(d=d, k=k, model_ppb=enclosure(lo, hi), empirical_ppb=enclosure(p, p),
                       wrong_weight_ppb=enclosure(w, w), discrepancy_ppb=enclosure(
                           max(0, lo-p, p-hi), max(hi-p, p-lo)), numerator_mod_prime=num_mod)
            if exact:
                def pair(v):
                    return [hex(v.numerator), hex(v.denominator)]
                row.update(empirical=pair(p), wrong=pair(w), model_phases=phases,
                           model_denominator_periods=[2*3**j for j in range(k)])
                if q is not None:
                    row["model_expanded"] = pair(q)
            print(json.dumps(row), flush=True)
        if k == 10:
            del big


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    sweep = sub.add_parser("moments")
    sweep.add_argument("--bits", type=int, choices=range(0, 26), default=25)
    hunt = sub.add_parser("escape")
    hunt.add_argument("--all-seeds", action="store_true", help="print every integer seed and its passages")
    banks = sub.add_parser("banks")
    banks.add_argument("--cutoff", type=int, default=10000)
    banks.add_argument("--exact", action="store_true")
    args = p.parse_args()
    if args.command == "moments":
        moments(args.bits)
    elif args.command == "escape":
        escape(args.all_seeds)
    elif args.command == "banks":
        bank_experiment(args.cutoff, args.exact)


if __name__ == "__main__":
    main()
