"""Exact Wave 5D searches. Run with python3 -B scripts/wave5_5d.py MODE."""

import sys

sys.dont_write_bytecode = True


# Prime factors of the positive determinants at the first admissible step count.
# Large prime leaves are certified below from the factorization of p-1.
DETERMINANT_FACTORS = (
    (11, 13, 191, 251, 499, 9931, 36791, 392851),
    (5, 71, 14303, 52024479480558217),
    (7, 8423, 54448273735017386047),
    (963226723, 20039290957242383),
    (5, 31, 43, 53, 3413, 31042013, 513600499),
    (13, 23, 14939, 5065259, 5968353600551),
    (95622386615329600236050591,),
    (5, 1699, 60259, 39060001, 45303586897),
    (7, 541, 643, 39409, 44110909, 57082867),
    (37, 1367, 5652257293, 19856390434211),
    (5, 7, 7, 13, 19, 67, 499, 24917, 186793, 3911916433),
    (31282850202880064644204601069,),
    (103, 3787790879, 646699350001256767),
)

LUCAS_FACTORS = {
    52024479480558217: (2, 2, 2, 3, 3, 3, 3, 71, 1609, 702778303),
    31282850202880064644204601069: (2, 2, 31, 5179, 48712309330609447340383),
    20039290957242383: (2, 7, 29, 29, 682289, 2494537),
    19856390434211: (2, 5, 11, 4871, 37058641),
    5968353600551: (2, 5, 5, 11, 10851552001),
    95622386615329600236050591: (2, 5, 19, 443, 1136062571169414283427),
    646699350001256767: (2, 3, 3, 35927741666736487),
    45303586897: (2, 2, 2, 2, 3, 733, 743, 1733),
    54448273735017386047: (2, 3, 23, 223, 2117743, 835462403),
    48712309330609447340383: (2, 3, 3, 504194941, 5367446571139),
    35927741666736487: (2, 3, 3, 3, 3, 3, 7, 17, 11399, 54497921),
    10851552001: (2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 41, 919),
    5367446571139: (2, 3, 29, 30847394087),
    1136062571169414283427: (2, 499, 12799, 133673, 665352781),
    30847394087: (2, 15423697043),
    15423697043: (2, 13, 97, 6115661),
}


def certify_prime(p):
    from math import gcd, isqrt, prod

    if p <= 10**10:
        assert p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))
        return
    factors = LUCAS_FACTORS[p]
    assert prod(factors) == p - 1
    for q in set(factors):
        certify_prime(q)
    assert any(
        pow(a, p - 1, p) == 1
        and all(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q in set(factors))
        for a in range(2, 256)
    ), ("missing full-order Lucas witness", p)


def parity_blocks(bits, block_size=256):
    """For each block T^w(x)=(3^o*x+B*d)/2^w on its parity cylinder."""
    for j in range(0, len(bits), block_size):
        part = bits[j:j + block_size]
        offset = 0
        for i, bit in enumerate(part):
            if bit:
                offset = 3 * offset + (1 << i)
        yield part, 3**sum(part), offset


def affine_numerator(bits):
    numerator = position = 0
    for part, multiplier, offset in parity_blocks(bits):
        numerator = multiplier * numerator + (offset << position)
        position += len(part)
    return numerator


def replay_cycle(bits, p, d):
    """Verify each parity bit on a small residue, then jump exactly on the large state."""
    from math import gcd

    assert p > 0 and d > 0 and d % 2 and gcd(p, d) == 1
    x = p
    for part, multiplier, offset in parity_blocks(bits):
        modulus = 1 << len(part)
        r, v = x % modulus, d % modulus
        for bit in part:
            assert r % 2 == bit
            r = (3 * r + v if bit else r) // 2
        y = multiplier * x + offset * d
        assert y % modulus == 0
        x = y // modulus
    assert x == p


def cycles_with_minimum(k, s, d):
    """Enumerate every least phase p; keep its primitive period to detect repetitions."""
    from math import gcd
    from wave3_3d import cycle_minimum_cap

    cap = cycle_minimum_cap(k, s, d)
    found = []
    block = min(12, cap.bit_length(), s)
    modulus = 1 << block
    tables = []
    for r in range(modulus):
        limit, a, b, odds, x = cap, 1, 0, 0, r
        for i in range(block):
            if x % 2:
                x, a, b, odds = 3 * x + d, 3 * a, 3 * b + (d << i), odds + 1
            x //= 2
            if 2 << i > a:
                limit = min(limit, b // ((2 << i) - a))
        tables.append((a, b, odds, limit))
    for r in range(1, modulus, 2):
        for p in range(r, tables[r][3] + 1, modulus):
            if p % 3 == 0 or gcd(p, d) != 1:
                continue
            x, odds = p, 0
            for _ in range(s // block):
                a, b, count, _ = tables[x % modulus]
                x = (a * x + b) >> block
                odds += count
                if x < p or odds > k:
                    break
            else:
                for _ in range(s % block):
                    if x % 2:
                        x, odds = 3 * x + d, odds + 1
                    x //= 2
                if (x, odds) == (p, k):
                    phases = []
                    for _ in range(s):
                        phases.append(x)
                        x = (3 * x + d if x % 2 else x) // 2
                    if p == min(phases):
                        found.append((p, len(set(phases))))
    return found


def large_denominator_witness(k, s, d):
    """Construct a certified return. Orbit sampling can prove attainment only."""
    from math import gcd

    determinant = (1 << s) - 3**k
    if d == determinant:
        # Placing the kth-set-bit sequence at positions 0,...,k-1 minimizes
        # each positive summand 3^(k-i-1) 2^position in the affine numerator.
        bits = bytes([1]) * k + bytes(s - k)
        p = affine_numerator(bits)
        assert p == 3**k - 2**k
        replay_cycle(bits, p, d)
        x = p
        phases = []
        for bit in bits:
            phases.append(x)
            x = (3 * x + d if bit else x) // 2
        assert len(set(phases)) == s
        return min(phases), s
    for start in range(1, 65, 2):
        if gcd(start, d) != 1:
            continue
        seen, x = {}, start
        for _ in range(100_000):
            if x in seen:
                periodic = list(seen)[seen[x]:]
                if len(periodic) == s and sum(y % 2 for y in periodic) == k:
                    replay_cycle(bytes(y % 2 for y in periodic), x, d)
                    return min(periodic), s
                break
            seen[x] = len(seen)
            x = (3 * x + d if x % 2 else x) // 2
    raise AssertionError(("large-denominator attainment unresolved", k, s, d))


def denominator_minima():
    from math import comb, gcd, prod
    from wave2_2d import divisors
    from wave3_3d import cycle_minimum_cap

    for k, factors in enumerate(DETERMINANT_FACTORS, 50):
        s = (3**k).bit_length()
        assert prod(factors) == (1 << s) - 3**k
        for p in set(factors):
            certify_prime(p)
        unrestricted = None
        for d in divisors(factors):
            exhaustive = cycle_minimum_cap(k, s, d) <= 200_000_000
            hits = cycles_with_minimum(k, s, d) if exhaustive else [
                large_denominator_witness(k, s, d)
            ]
            counted = len(hits) if exhaustive else ">=1"
            primitive_count = sum(period == s for _, period in hits) if exhaustive else ">=1"
            if len(factors) == 1 and d == factors[0]:
                # Prime D and the preceding empty d=1 search leave every word
                # with denominator D. Coprime counts give s distinct rotations.
                assert unrestricted is None and gcd(k, s) == 1
                assert comb(s, k) % s == 0
                counted = primitive_count = comb(s, k) // s
            if hits and unrestricted is None:
                unrestricted = (d, min(hits), counted)
            primitive = [p for p, period in hits if period == s]
            if primitive:
                print("minimum (k,S)", (k, s), "all (d,(p,period),count)", unrestricted,
                      "primitive (d,p,count)", (d, min(primitive), primitive_count),
                      flush=True)
                break
        else:
            raise AssertionError(("no verified primitive return", k, s))


def cluster_mitm():
    """Exact 4^21 nonmechanical marked words at the 190537-odd convergent."""
    from collections import Counter
    from math import gcd

    k, s = 190537, 301994
    first, second = 15661, 714517
    modulus = first * second
    determinant = (1 << s) - 3**k
    assert gcd(first, second) == 1 and determinant > 0 and determinant % modulus == 0
    width, clusters, split = 48, 21, 10
    word = bytearray((i + 1) * k // s - i * k // s for i in range(s))
    locations, shapes, changes = [], [], []
    for i in range(clusters):
        j = (2 * i + 1) * s // (2 * clusters)
        weight = sum(word[j:j + width])
        assert not locations or locations[-1] + width <= j
        local = [bytes(shift) + bytes([1]) * weight + bytes(width - weight - shift)
                 for shift in (0, 4, 8, 12)]
        assert weight >= 29 and len(set(local)) == 4
        # The untouched blocks and every alternative have the same odd count.
        # All later B terms are fixed. All earlier B terms have the same multiplier.
        after = k - ((j + width) * k // s)
        scale = 3**after << j
        offsets = [affine_numerator(shape) for shape in local]
        changes.append([(b - offsets[0]) * scale for b in offsets])
        locations.append(j)
        shapes.append(local)
        word[j:j + width] = local[0]
    base = affine_numerator(word)
    assert sum(word) == k

    def half(rows):
        # Low-order base-four digits correspond to the earlier clusters.
        values = [0]
        for row in rows:
            values = [(a + b) % modulus for b in (z % modulus for z in row) for a in values]
        return values

    left = half(changes[:split])
    right = half(changes[split:])
    # Preserve all left indices even in a collision.
    index, duplicates = {}, {}
    for idx, r in enumerate(left):
        if r in index:
            duplicates.setdefault(r, []).append(idx)
        else:
            index[r] = idx
    counts = Counter(r % first for r in left)
    base_r = base % modulus
    first_hits = hits = integer_hits = 0
    best_g, best_mask = 0, None
    for j, b in enumerate(right):
        r = (-base_r - b) % modulus
        first_hits += counts[r % first]
        if r not in index:
            continue
        for i in (index[r], *duplicates.get(r, ())):
            mask = i + (j << (2 * split))
            n = base + sum(row[(mask >> (2 * h)) & 3] for h, row in enumerate(changes))
            g = gcd(n, determinant)
            assert g % modulus == 0 and n > 0
            hits += 1
            integer_hits += g == determinant
            if g > best_g:
                best_g, best_mask = g, mask
            if g == determinant:
                solution = word.copy()
                for h, pos in enumerate(locations):
                    solution[pos:pos + width] = shapes[h][(mask >> (2 * h)) & 3]
                replay_cycle(solution, n // g, 1)
                print("POSITIVE INTEGER RETURN", n // g, hex(mask))
    print("cluster MITM", (k, s), "marked", 4**clusters, "halves", (len(left), len(right)),
          "mod-first, mod-product, integral", (first_hits, hits, integer_hits))
    if best_mask is not None:
        for h, pos in enumerate(locations):
            word[pos:pos + width] = shapes[h][(best_mask >> (2 * h)) & 3]
        n = affine_numerator(word)
        assert gcd(n, determinant) == best_g
        replay_cycle(word, n // best_g, determinant // best_g)
        print("largest finalist gcd, reduced denominator bits, mask", best_g,
              (determinant // best_g).bit_length(), hex(best_mask))


def cycles():
    denominator_minima()
    cluster_mitm()


def moments():
    """Scan every prefix and both final cycle phases with integer mass comparisons."""
    from wave4_4d import peaks

    peaks(height=2**21, previous=2**19)


def _circuit_log_bounds(n, terms):
    """Enclose log(n) by the positive atanh series and a geometric remainder."""
    from fractions import Fraction

    u = Fraction(n - 1, n + 1)
    term = u
    lower = 0
    for j in range(terms):
        lower += 2 * term / (2*j + 1)
        term *= u*u
    return lower, lower + 2*term / ((2*terms + 1) * (1-u*u))


def _circuit_cylinder(shape):
    """Pull the terminal odd class back through the given maximal circuits."""
    x, modulus = 1, 2
    for k, ell in reversed(shape):
        modulus <<= ell
        cofactor = ((x << ell) + 1) * pow(3**k, -1, modulus) % modulus
        x = (cofactor << k) - 1
        modulus <<= k
    return x, modulus


def _follow_circuit(x):
    assert x > 0 and x % 2 == 1
    u = x + 1
    k = (u & -u).bit_length() - 1
    peak = 3**k * (u >> k) - 1
    ell = (peak & -peak).bit_length() - 1
    return k, ell, peak >> ell


def _fall_boundary():
    """Certify both sides of the height-only fall-loss inequality at 256 bits."""
    from fractions import Fraction

    l2, u2 = _circuit_log_bounds(2, 36)
    l3, u3 = _circuit_log_bounds(3, 36)
    # Small outward-rounded rationals for exponent arithmetic below.
    dl, du = Fraction(1584962500, 10**9), Fraction(1584962501, 10**9)
    assert dl < l3/u2 < u3/l2 < du
    B = 256
    Hmax = B + Fraction(1, 1024)
    for r, target in [(2, '9/4'), (3, 'delta^2'), (3, '9/4')]:
        al, au = (dl**2, du**2) if target == 'delta^2' else (Fraction(9, 4),)*2
        # Full first-fall bound for y>=5: H(z)<delta^2 H(x)-delta*ell.
        # Propagate through the third circuit by H(w)<delta H(z).
        # These comparisons test the envelope; actual endpoints are checked below.
        def residual(ell):
            lo = (dl**r-au)*B - du**(r-1)*ell
            hi = (du**r-al)*Hmax - dl**(r-1)*ell
            return lo, hi

        cut = next(ell for ell in range(2, B) if residual(ell)[1] < 0)
        assert residual(cut-1)[0] > 0
        for ell in (cut-1, cut):
            shape = [(B-ell-32, ell)] + [(5, 1)]*(r-1)
            seed, modulus = _circuit_cylinder(shape)
            seed += ((2**B - seed + modulus-1)//modulus) * modulus
            assert 2**B <= seed+1 and (seed+1)**1024 < 2**(1024*B+1)
            x = seed
            for step in shape:
                k, fall, x = _follow_circuit(x)
                assert (k, fall) == step
                assert x >= 5
            # Pin the true endpoint exponent to an interval of width 1/1000.
            low, high = 0, 4_000
            endpoint = (x+1)**1000
            while low+1 < high:
                mid = (low+high)//2
                if (seed+1)**mid <= endpoint:
                    low = mid
                else:
                    high = mid
            assert (seed+1)**low <= endpoint < (seed+1)**high
            print("fall boundary", r, target, "shape", shape, "seed", seed,
                  "fall-only certificate", ell == cut, "true exponent x1000 in", (low, high))

    # First cofactor one and an unbounded fall can still lie below this breakpoint.
    for t in (6, 10, 14):
        seed = 2**(2**t)-1
        k, ell, y = _follow_circuit(seed)
        assert (k, ell) == (2**t, t+2)
        k2, ell2, end = _follow_circuit(y)
        assert (end+1)**4 < (seed+1)**9
        print("Mersenne start 2^k-1", k, "first fall", ell, "next shape", (k2, ell2))


def _synchronized_ghost():
    """Compressed rational cycle, all rotations, actual finite integer shadows."""
    from fractions import Fraction

    r = b = e = 128
    l2, u2 = _circuit_log_bounds(2, 900)
    l3, u3 = _circuit_log_bounds(3, 900)
    approx = (l3+u3)/(l2+u2)
    a, c = approx.as_integer_ratio()
    s_prev, s0, k_prev, k0 = 0, 1, 1, 0
    while c:
        coef, remainder = divmod(a, c)
        s_prev, s0 = s0, s_prev+coef*s0
        k_prev, k0 = k0, k_prev+coef*k0
        lo, hi = 20*(s0*l2-k0*u3), 20*(s0*u2-k0*l3)
        if 0 < lo <= hi < Fraction(1, 3*2**770):
            break
        a, c = c, remainder
    else:
        raise ArithmeticError("no certified positive approximation")
    # Each odd rotated numerator includes 3^(K-1). exp(hi)-1 < hi/(1-hi).
    floor = (1-hi)//(3*hi)
    K, S = 20*k0, 20*s0
    ones, twos = 2*k0-s0, s0-k0
    assert ones+twos == k0 and ones+2*twos == s0
    assert 2*ones > 100*(b+r) and twos-ones > 100*(b+r)
    # The original block is repeated 20 times. The one swap moves the second
    # odd marker from shortcut position 1 to 2, a +2*3^(K-2) offset edit.
    g, h = pow(3, k0, 5), pow(2, s0, 5)
    assert sum(g**(19-i)*h**i for i in range(20)) % 5 == 0
    assert pow(2, S, 5) == pow(3, K, 5) and 2*pow(3, K-2, 5) % 5 != 0
    ternary = 3**b
    # Total rises <= 2r+1, all falls one, plus the odd terminal bit.
    period_cap = 2**(3*r+2)*ternary
    assert period_cap * 2**e < floor

    def gap(i):
        i %= K
        if i < 2:
            return 2-i
        j = i % k0
        return 1 if j < 2*ones and j % 2 == 0 else 2

    # A finite window either crosses a junction or lies wholly inside a
    # constant/alternating region. Only the first block has the exchanged pair.
    centers = {a0+j for a0 in [0, 2, 2*ones, k0, k0+2*ones]
               for j in range(-3*r-2, b+3)}
    centers.update((ones, ones+1, (k0+2*ones)//2))
    patterns = {bytes(gap(i+j) for j in range(-b, 3*r))  # pyward: ignore[PW042] -- generator eagerly consumed by bytes
                for i in centers if gap(i-1) == 2}
    checked = set()
    smallest, largest = None, 0
    inv2 = pow(2, -1, ternary)
    for pattern in patterns:
        pos, shape = b, []
        for _ in range(r):
            start = pos
            while pattern[pos] == 1:
                pos += 1
            pos += 1
            shape.append((pos-start, 1))
        key = pattern[:pos]
        if key in checked:
            continue
        checked.add(key)
        assert max(k for k, _ in shape) <= 3 and sum(k for k, _ in shape) <= 2*r+1
        # b consecutive odd gaps erase the unknown past value modulo 3^b.
        arrived = 0
        for v in pattern[:b]:
            arrived = (3*arrived+1)*inv2**v % ternary
        x, modulus = _circuit_cylinder(shape)
        x += modulus*((arrived-x)*pow(modulus, -1, ternary) % ternary)
        period = modulus*ternary
        assert 0 <= x < period <= period_cap
        # An explicit high integer witness (the closest representative below
        # the exact ghost height also gives the relative-width paper bound).
        x += ((2**700-x+period-1)//period)*period
        assert x % ternary == arrived and 2**700 <= x < floor
        for k, ell in shape:
            smallest = x if smallest is None else min(smallest, x)
            largest = max(largest, x)
            k_actual, fall_actual, x = _follow_circuit(x)
            assert (k_actual, fall_actual) == (k, ell)
            for v in [1]*(k-1)+[2]:
                arrived = (3*arrived+1)*inv2**v % ternary
            assert x % ternary == arrived
        smallest = min(smallest, x)
        largest = max(largest, x)
    assert 2**646 <= smallest <= largest < 2**725 < floor
    print("20-block ghost K/20,S/20", k0, s0, "minimum > 2^", floor.bit_length()-1,
          "synchronized circuits, ternary digits, relative bits", r, b, e,
          "distinct past+arc windows", len(checked), "CRT period cap bits", period_cap.bit_length(),
          "absolute witness bit lengths", (smallest.bit_length(), largest.bit_length()))


def circuits():
    _fall_boundary()
    _synchronized_ghost()


def spectral():
    """Compare lag-one autocorrelations under the exact independent-wait laws."""
    from fractions import Fraction

    offsets = (1, -1, 5, 7, 13, 29, 991)
    laws = {d: [Fraction(1)] for d in offsets}
    for k in range(1, 4):
        modulus = 3**k
        period = 2 * 3**(k - 1)
        denominator = 2**period - 1
        for d in offsets:
            following = [Fraction(0)] * modulus
            for x, mass in enumerate(laws[d]):
                for j in range(period):
                    # Waits congruent to period-j have total mass 2^j/(2^period-1).
                    y = (2**j * (3*x + d)) % modulus
                    following[y] += mass * Fraction(2**j, denominator)
            assert sum(following) == 1
            laws[d] = following

        if k >= 2:
            base = laws[1]
            for d in offsets:
                inverse = pow(d, -1, modulus)
                assert laws[d] == [base[inverse*x % modulus] for x in range(modulus)]
                lag_one = sum(mass * laws[d][x-1] for x, mass in enumerate(laws[d]))
                assert lag_one == sum(mass * base[(x-inverse) % modulus]
                                      for x, mass in enumerate(base))
                print("Fourier control, modulus, offset, lag-one autocorrelation", modulus, d, lag_one)


def tile_join_search(pairs=128):
    """Search selected disjoint first-two-tile cylinders below 2^128.

    NumPy and Numba accelerate the front-four/back-two join. A seventh
    tile is always validated with Python integers. Each selected prefix
    is searched over its full interval, including the wrapping residue.
    """
    import numpy as np
    from numba import njit
    from wave4_4c import tile_dictionary

    B, M = 2**27, 3**18
    mask, mask2 = B-1, B*B-1
    width = 2**128 // B**4
    offsets = tile_dictionary()
    residues = sorted(offsets)
    ends = [(M*r+offsets[r])//B for r in residues]
    n = len(residues)
    if not 1 <= pairs <= n:
        raise ValueError("prefix grid requires 1 through 2089 distinct pairs")
    ri = np.asarray(residues, dtype=np.int64)
    ep = np.asarray(ends, dtype=np.int64)
    inv, inv3, inv4 = pow(M, -1, B), pow(M**3, -1, B), pow(M**4, -1, B*B)
    # For a four-tile seed with endpoint y, suffixes 5,6 permit radix-B^4
    # lift t iff t + M^(-4)*y == M^(-4)*suffix_seed (mod B^2).
    keys = np.empty(n*n, dtype=np.int64)
    for i in range(n):
        digits = ((ri-ep[i])*inv) & mask
        keys[i*n:(i+1)*n] = ((ri[i]+B*digits)*inv4) & mask2
    keys.sort()
    assert keys[0] >= 0 and np.all(keys[1:] > keys[:-1])
    # Mark bins for all target intervals [key-width+1, key]. A false positive
    # costs one lower_bound, and the near-wrap cases are handled explicitly.
    bin_log = 25
    bits = np.zeros(1 << (54-bin_log-6), dtype=np.uint64)

    @njit
    def mark(values, occupied):
        for value in values:
            for endpoint in (value, (value-width+1)&mask2):
                index = endpoint >> bin_log
                occupied[index >> 6] |= np.uint64(1) << np.uint64(index & 63)
    mark(keys, bits)
    # Write digit_4 = (u-v) mod B. In normalized endpoint coordinates,
    # the carry contributes exactly one when u<v.
    u = [(r*inv3) % B for r in residues]
    part4 = np.array([(inv4*(end+M*((M**3*ui-r)//B))) & mask2
                      for r, ui, end in zip(residues, u, ends)], dtype=np.int64)
    us = np.asarray(u, dtype=np.int64)

    @njit
    def join(v3, part3, us, part4, keys, bits):
        hits = []
        for i in range(len(v3)):
            for j in range(len(us)):
                origin = (part3[i]+part4[j]+(us[j] < v3[i])) & mask2
                index = origin >> bin_log
                if (bits[index >> 6] >> np.uint64(index & 63)) & np.uint64(1):
                    p = np.searchsorted(keys, origin)
                    for ranges in range(2 if origin+width > mask2+1 else 1):
                        if ranges == 1:
                            p = 0
                        while p < len(keys):
                            t = (keys[p]-origin) & mask2
                            if t >= width:
                                break
                            hits.append((i, j, t))
                            p += 1
        return hits

    def extend(x0, end, j, idx):
        r = residues[idx]
        digit = ((r-end)*pow(M**j, -1, B)) & mask
        start = x0+B**j*digit
        lifted = end+M**j*digit
        assert lifted % B == r
        return start, (M*lifted+offsets[r])//B

    best, six, seven = None, 0, 0
    for h in range(pairs):
        # Distinct pairs on a deterministic grid.
        i1, i2 = h % n, (97*h+13) % n
        seed2, end2 = extend(residues[i1], ends[i1], 1, i2)
        front = [extend(seed2, end2, 2, i) for i in range(n)]
        vs = [(inv3*end) & mask for _, end in front]
        part3 = np.array([(inv4*M*((end-M**3*v)//B)) & mask2
                          for (_, end), v in zip(front, vs)], dtype=np.int64)
        hits = join(np.array(vs, dtype=np.int64), part3, us, part4, keys, bits)
        for i, j, t in hits:
            seed, x = extend(*front[i], 3, j)
            seed += B**4*t
            x += M**4*t
            assert seed < 2**128
            for _ in range(2):
                c = offsets[x & mask]
                x, rem = divmod(M*x+c, B)
                assert rem == 0
            six += 1
            if (x & mask) in offsets:
                seven += 1
                if best is None or seed < best:
                    best = seed
                    print("tile join new seven, zero-based pair", h, "seed", seed, flush=True)
    print("tile join <2^128, prefix pairs / four-tile prefixes / six / seven / minimum",
          pairs, pairs*n*n, six, seven, best)
    return best


def tilts():
    """Large-seed exact tilt and first-1 scan, including planted interrupted bursts."""
    from math import log2

    def planted(runs):
        # Alternating odd/even runs, starting odd. Its parity cylinder solves
        # 3^k*x+B = 0 mod 2^s, where B is the affine numerator of this word.
        bits = b"".join(bytes([1 - i % 2]) * length for i, length in enumerate(runs))
        modulus = 1 << len(bits)
        seed = -affine_numerator(bits) * pow(3**sum(bits), -1, modulus) % modulus
        x = seed
        for bit in bits:
            assert x % 2 == bit
            x = (3 * x + 1 if bit else x) // 2
        return seed

    intervals = [
        (f"2^{power}-1", (1 << power) - 1, 32)
        for power in (256, 512)
    ]
    for runs in ((96, 4, 144, 3, 64, 1, 128), (128, 32, 128, 32, 128),
                 (192, 1, 64, 5, 192, 1, 80), (32, 80, 192, 1, 128, 1, 64)):
        intervals.append((f"alternating run lengths {runs}", planted(runs), 16))
    horizon = 30_000
    for name, center, radius in intervals:
        winner = None
        max_state = latest_first_one = 0
        unresolved = []
        for n in range(center - radius, center + radius + 1):
            x, odds, p = n, 0, 1
            first_one = None
            for m in range(horizon + 2):
                max_state = max(max_state, x)
                num = 1 << (m + odds)
                if winner is None or num * winner[1] > winner[0] * p:
                    winner = (num, p, n, m, odds)
                if first_one is not None:
                    # After 1 and its other phase, successive pairs multiply tilt by 8/9.
                    break
                if x == 1:
                    first_one = m
                    latest_first_one = max(latest_first_one, m)
                elif m == horizon:
                    unresolved.append(n - center)
                    break
                odd = x % 2
                x = (3 * x + 1 if odd else x) // 2
                odds += odd
                p *= 3
        num, den, n, m, odds = winner
        print("extreme tilt", name, "radius", radius, "winning displacement,m,odds",
              (n - center, m, odds), "log2 tilt (display)", round(log2(num) - log2(den), 6),
              "last first 1, largest state bits", (latest_first_one, max_state.bit_length()),
              "unresolved displacements at", horizon, unresolved)


def tiles():
    """Replay the seventh-tile hits and exhaust one 2^128 prefix cylinder."""
    from fractions import Fraction
    from wave2_2d import _greedy_alphabet
    from wave3_3c import advance, tile_offset

    words = dict(entry for group in _greedy_alphabet() for entry in group)
    offsets = {r: tile_offset(w) for r, w in words.items()}
    B, M = 2**27, 3**18
    a = Fraction(min(offsets.values()), M-B)
    b = Fraction(max(offsets.values()), M-B)
    slope = Fraction(M, B)
    assert len(words) == 2089 and 16 < a < b < 59

    def replay(seed, length):
        x, states, path = seed, [seed], []
        for _ in range(length):
            r = x % B
            w, c = words[r], offsets[r]
            assert len(w) == 27 and w.count('1') == 18
            y = advance(w, x)
            assert B*y == M*x+c and (B*y-c) % 243 == 0
            path.append(r)
            states.append(y)
            x = y
        # The terminal interval is nested in all previous real windows.
        alpha = (x+(a+b)/2)/slope**length
        assert all(a <= alpha*slope**j-v <= b for j, v in enumerate(states))
        return path, x

    # Lowest seventh lift *of this six-tile cylinder*, by checking all digits
    # obtained from the 2089 possible seventh letters.
    least6 = 33792662557024021425765030872
    _, end6 = replay(least6, 6)
    lifts = [((r-end6)*pow(M**6, -1, B)) % B for r in offsets]
    assert len(set(lifts)) == 2089 and min(lifts) == 37978
    lifted = least6 + min(lifts)*B**6
    short = 278598949942534787244281217916627928376
    assert 2**104 < short < 2**128 < lifted
    for seed, raw_horizon in ((short, 1255), (lifted, 1700)):
        path, end = replay(seed, 7)
        assert end % B not in words
        raw = seed
        for _ in range(raw_horizon):
            assert raw != 1
            raw = 3*raw+1 if raw % 2 else raw//2
        assert raw == 1
        print("seven linked tiles", seed, "residues", path, "end", end,
              "first ineligible step", 8, "first raw visit to 1", raw_horizon)
    # Independent exhaustive check on all 2^20 lifts of the first four tiles
    # of the short witness below 2^128. Use increasing Python integers.
    first = short % B**4
    _, end4 = replay(first, 4)
    levels = [0, 0, 0]
    hits = []
    for t in range(2**20):
        x = end4+t*M**4
        for j in range(3):
            c = offsets.get(x % B)
            if c is None:
                break
            x, rem = divmod(M*x+c, B)
            assert rem == 0
            levels[j] += 1
        else:
            hits.append(first+t*B**4)
    assert short in hits
    print("witness four-tile cylinder below 2^128, levels 5,6,7", levels, "hits", hits)
    print("first seventh lift of least six-tile seed", min(lifts),
          "exact complete-period density", Fraction(len(words)**7, B**7))


# WAVE5 ENTRY POINT
if __name__ == "__main__":
    import argparse

    modes = ("cycles", "circuits", "moments", "tiles", "spectral", "tilts")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=(*modes, "tile_join_search", "all"))
    selected = parser.parse_args().mode
    for mode in modes if selected == "all" else (selected,):
        globals()[mode]()
