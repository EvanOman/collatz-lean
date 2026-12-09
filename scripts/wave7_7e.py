#!/usr/bin/env python3
"""Exact Wave 7E endpoint, carry and periodic-pulse experiments. Run with python3 -B."""
from fractions import Fraction
from collections import defaultdict
from math import gcd, lcm, prod

import wave6_6e as w6


END_PRIMES = (23, 563, 1907, 18661)


def directed_ln(reciprocal, bits):
    """Bound ln((d+1)/(d-1)) in units of 2^-bits, d >= 2."""
    scale = 1 << bits
    n = bits // 2 + 2
    power = reciprocal
    lower = 0
    for j in range(n):
        lower += (2 * scale) // ((2*j + 1) * power)
        power *= reciprocal**2
    # At most one unit per division, plus one for the remaining geometric tail.
    assert 2 * scale * reciprocal**2 < power * (reciprocal**2 - 1)
    return lower, lower + n + 1


def large_endpoint_signature():
    bits = 2400
    lo2, hi2 = directed_ln(3, bits)
    lo3, hi3 = directed_ln(2, bits)
    # Seek an upper convergent; then use Fermat's theorem on all four primes.
    a, b = lo3, hi2
    v0, v1, w0, w1 = 0, 1, 1, 0
    scale = lcm(*(p-1 for p in END_PRIMES))
    while b:
        quotient, rem = divmod(a, b)
        a, b = b, rem
        v0, v1 = v1, quotient*v1 + v0
        w0, w1 = w1, quotient*w1 + w0
        if w1.bit_length() < 1070 or v1*lo2 <= w1*hi3:
            continue
        k, s = scale*w1, scale*v1
        lower = Fraction(s*lo2-k*hi3, 1 << bits)
        upper = Fraction(s*hi2-k*lo3, 1 << bits)
        assert 0 < lower <= upper < 1 and k % scale == s % scale == 0
        return k, s, lower, upper
    raise AssertionError("log enclosure did not yield a sufficiently close upper convergent")


def screen_endpoint(start, width):
    """Discard on first breach and flag any nontrivial exact return immediately."""
    if start < w6.FLOOR:
        return None
    x, low, pos = start, start, []
    for i in range(width):
        if x & 1:
            pos.append(i)
            x = (3*x + 1) // 2
        else:
            x //= 2
        if x < w6.FLOOR:
            return None
        if x == start:
            raise RuntimeError(("exact above-floor integer return", start, i+1))
        low = min(low, x)
    return pos, low, x


def backward_endpoint(start, h):
    """Construct h odd predecessors. Each completing gap is at least two."""
    assert start >= w6.FLOOR and start % 3
    x, depth, gaps = start, 0, []
    for _ in range(h):
        m = 2
        while ((x << m)-1) % 9 not in (3, 6):
            m += 1
        x = ((x << m)-1)//3
        depth += m
        gaps.append(depth)
    positions = sorted(depth-t for t in gaps)
    replay = screen_endpoint(x, depth)
    assert replay is not None and replay == (positions, start, start)
    offset = sum((1 << e)*3**(h-i-1) for i, e in enumerate(positions))
    assert (start << depth) == 3**h*x + offset
    return depth, positions, x


def splice_endpoints(k, s, width, pos, depth, terminal):
    """Reconnect to the unedited mechanical ranks, maintaining strict order."""
    edits = dict(enumerate(pos))
    i, following = len(pos), width
    while i*s//k < following:
        edits[i] = following
        i += 1
        following += 1
    start_rank = k - len(terminal)
    edits.update((start_rank+i, s-depth+e) for i, e in enumerate(terminal))
    i, following = start_rank-1, s-depth
    while i*s//k >= following:
        following -= 1
        edits[i] = following
        i -= 1
    edits = {i: e for i, e in edits.items() if e != i*s//k}
    for i, e in edits.items():
        assert 0 <= e < s
        if i:
            assert edits.get(i-1, (i-1)*s//k) < e
        if i+1 < k:
            assert e < edits.get(i+1, (i+1)*s//k)
    return edits


def endpoint_numerator(k, s, changes, mod):
    """Collect nearby changes before taking a power with an astronomical exponent."""
    numerator = w6.scan_christoffel(k, s-k, mod)[2]
    groups = []
    for i, e in sorted(changes.items()):
        if not groups or i-groups[-1][-1][0] > 32:
            groups.append([])
        groups[-1].append((i, e))
    for group in groups:
        origin = min(min(e, i*s//k) for i, e in group)
        correction, prev = 0, group[0][0]
        for i, e in group:
            correction = (correction*pow(3, i-prev, mod) + pow(2, e-origin, mod)
                          - pow(2, i*s//k-origin, mod)) % mod
            prev = i
        numerator += correction*pow(2, origin, mod)*pow(3, k-prev-1, mod)
    return numerator % mod


def endpoint_middle_join(k, s, edits, stagger):
    """Generalized birthday join; return count and an independently replayed witness."""
    mod, p = prod(END_PRIMES), END_PRIMES[-1]
    assert pow(2, s, mod) == pow(3, k, mod)
    ranks = w6.suffix_ranks(k, s, 56)
    if stagger:
        # At the highly divisible signature, the uniformly spaced grid repeats
        # the same 19 residues three times. Stagger its central ranks locally.
        for j, i in enumerate(ranks):
            i += (j+1)**3
            while (i+1)*s//k-i*s//k < 2:
                i += 1
            ranks[j] = i
    assert all(i+d not in edits for i in ranks for d in (-1, 0, 1))
    weights = [pow(2, i*s//k, mod)*pow(3, k-i-1, mod) % mod for i in ranks]
    rows = [w6.subset_sums(weights[j:j+14], mod) for j in range(0, 56, 14)]
    target = -endpoint_numerator(k, s, edits, mod) % mod

    def pairs(left, right, residue):
        by_residue = defaultdict(list)
        for j, value in enumerate(right):
            by_residue[value % p].append((value, j))
        for i, a in enumerate(left):
            for b, j in by_residue.get((residue-a) % p, ()):
                yield (a+b) % mod, i | j << 14

    # Vary the intermediate residue if the zero bucket has no hit.
    for intermediate in range(p):
        lhs = defaultdict(list)
        for value, mask in pairs(rows[0], rows[1], intermediate):
            lhs[value].append(mask)
        hits = [left | right << 28
                for value, right in pairs(rows[2], rows[3], target-intermediate)
                for left in lhs.get((target-value) % mod, ())]
        if hits:
            mask = hits[0]
            joined = edits.copy()
            joined.update((i, i*s//k+1) for j, i in enumerate(ranks) if mask >> j & 1)
            assert endpoint_numerator(k, s, joined, mod) == 0
            return intermediate, len(hits), mask, joined
    raise ArithmeticError("no four-prime hit on the complete grid")


def endpoint_depths(k, s, joined, start, forward_width, h, tail_width):
    """Independent exact determinant-residual valuations, plus chronological backward replay."""
    dyadic_bits, ternary_digits = forward_width+48, h+48
    assert dyadic_bits < s and ternary_digits < k
    # Terms beyond dyadic_bits vanish. Divide the residual by the unit -3^(K-i).
    i, c = 0, 0
    while (e := joined.get(i, i*s//k)) < dyadic_bits:
        c = 3*c + (1 << e)
        i += 1
    residue = (pow(3, i, 1 << dyadic_bits)*start + c) % (1 << dyadic_bits)
    assert residue
    v2 = (residue & -residue).bit_length()-1
    # Only the last ternary_digits ranks contribute. Divide by the unit 2^origin.
    first = k-ternary_digits
    origin = joined.get(first, first*s//k)
    c = 0
    for i in range(first, k):
        c = 3*c + (1 << (joined.get(i, i*s//k)-origin))
    modulus = 3**ternary_digits
    residue = (pow(2, s-origin, modulus)*start-c) % modulus
    assert residue
    v3 = 0
    while residue % 3 == 0:
        v3 += 1
        residue //= 3
    assert v2 >= forward_width and v3 >= h
    x, odds, rank = start, 0, k-1
    for j in range(1, tail_width+256):
        if joined.get(rank, rank*s//k) == s-j:
            if (2*x-1) % 3:
                assert odds == v3
                return v2, v3, j-1
            x = (2*x-1)//3
            odds += 1
            rank -= 1
        else:
            x *= 2
        if x < w6.FLOOR:
            raise ArithmeticError(("backward floor cut", j, x))
    raise AssertionError("increase backward consistency range")


def complete_endpoint_case(k, s, lo, hi, start, width, replay, stagger=False):
    assert 0 < lo <= hi < 1
    cap = 2*k*(1+lo)//(3*lo)
    assert w6.FLOOR <= start <= cap
    pos, low, finish = replay
    # ln(2)>2/3 from its first atanh term. Check the product strip independently.
    assert hi * 3 * 10**25 < 2*k*2037
    h = 64
    depth, terminal, z = backward_endpoint(start, h)
    edits = splice_endpoints(k, s, width, pos, depth, terminal)
    subgroup, count, mask, joined = endpoint_middle_join(k, s, edits, stagger)
    # Every unchanged term has e_i <= i*S/K; upper-bound the *sum* of the
    # displacement multipliers by 2K to retain the old cap even for sparse right shifts.
    excess = sum((1 << max(0, e-i*s//k))-1 for i, e in joined.items())
    assert excess <= k
    # The base has s-k isolated even inputs. Changing one bit changes the
    # number of cyclic 0→1 transitions by at most one; one odd move flips two.
    assert k < s < 2*k and s-k-2*len(joined) >= 92
    right = max([0] + [e-i*s//k for i, e in joined.items()])
    rational_floor = (k-len(joined))*(1-hi)//(3*(1 << (right+1))*hi)
    assert rational_floor >= w6.FLOOR
    v2, v3, backward_bits = endpoint_depths(k, s, joined, start, width, h, depth)
    # Check the numerical valuation against the first different scheduled input bit.
    rank, x = len(pos), finish
    for j in range(width, v2+1):
        expected = joined.get(rank, rank*s//k) == j
        if (x & 1) != expected:
            assert j == v2
            break
        rank += int(expected)
        x = ((3*x+1) if x & 1 else x)//2
        assert x >= w6.FLOOR
    else:
        raise AssertionError("forward replay and dyadic valuation disagree")
    # Continue only after the two-ended modular join. Stop on first drop or return.
    x, steps = finish, width
    while x >= w6.FLOOR:
        x = ((3*x+1) if x & 1 else x)//2
        steps += 1
        if x == start:
            raise RuntimeError(("exact above-floor return", start, steps))
        assert steps < 100000
    def display(n):
        return n if n.bit_length() <= 256 else f"{n.bit_length()} bits"

    print("endpoint case k,s (hex)", hex(k), hex(s))
    print("cap, R, forward bits/odds, minimum, forward endpoint",
          display(cap), display(start), (width, len(pos)), display(low), display(finish))
    print("backward bits/odds, terminal mask, predecessor",
          (depth, h), hex(sum(1 << e for e in terminal)), display(z))
    print("four-prime bucket, hit count, 56-bit mask, right shift, floor lower bound",
          subgroup, count, mask, right, display(rational_floor))
    print("v2(DR-N), v3(DR-N), reverse steps, first floor drop (step,state)",
          v2, v3, backward_bits, (steps, x))
    return (start, steps, x, v2, v3, backward_bits, mask)


def attack1():
    k, s = w6.SIGNATURES[-1]
    l2, u2 = w6.scan_log_bounds(Fraction(1, 3))
    l3, u3 = w6.scan_log_bounds(Fraction(1, 2))
    lo, hi = s*l2-k*u3, s*u2-k*l3
    cap = 2*k*(1+lo)//(3*lo)
    # Search a specified dyadic family, stopping at its first 650-step admission.
    top = ((cap+1) >> 71)//2
    screens = 0
    for y in range(top, top-2048, -1):
        start = (y << 71)-1
        if start % 3 == 0:
            continue
        screens += 1
        replay = screen_endpoint(start, 650)
        if replay:
            break
    else:
        raise AssertionError("empty main endpoint family")
    print("main multipliers seen, eligible starts tested", top-y+1, screens)
    first = complete_endpoint_case(k, s, lo, hi, start, 650, replay)
    k, s, lo, hi = large_endpoint_signature()
    width = 2049
    start = (1 << width)-1
    replay = screen_endpoint(start, width)
    assert replay and replay[0] == list(range(width)) and replay[1] == start
    second = complete_endpoint_case(k, s, lo, hi, start, width, replay)
    # Independent fresh start. The enlarged signature budgets the later right
    # shifts while leaving the product-strip slope unchanged.
    factor = 1 << 980
    width = 16500
    start = (1 << 2051)-1
    replay = screen_endpoint(start, width)
    assert hi*factor < 1 and replay is not None
    third = complete_endpoint_case(k*factor, s*factor, lo*factor, hi*factor,
                                   start, width, replay, stagger=True)
    assert first[1:] == (655, 1257377215531335010448, 650, 64, 183, 55830653430915004)
    assert second[1:] == (17224, 1991429551659795492862, 2050, 64, 198, 35522246686603148)
    assert third[1:] == (17226, 1991429551659795492862, 16501, 64, 200, 30131044989671487)
    # Retrospective overlap audit, restricted to the already certified safe prefixes.
    x, y = second[0], screen_endpoint(third[0], 2)[2]
    for i in range(10177):
        if x == y:
            break
        x = ((3*x+1) if x & 1 else x)//2
        y = ((3*y+1) if y & 1 else y)//2
        assert min(x, y) >= w6.FLOOR
    assert i == 10176 and x == y
    print("first synchronized merge of large starts (shortcut indices)", i, i+2)
    return first, second, third


def carry_chunk_table(d, width):
    """T_d^width(x) = multiplier * (x >> width) + intercept for each residue."""
    table = []
    for residue in range(1 << width):
        value = residue
        weight = 0
        for _ in range(width):
            if value & 1:
                value = (3 * value + d) // 2
                weight += 1
            else:
                value //= 2
        table.append((3**weight, value, weight))
    return table


def prescribed_carry_graph(s, k, d, tables):
    """Exhaust all least boundary starts and all periods at this reduced d."""
    A, B = 1 << s, 3**k
    q = A - B
    b, remainder = divmod(q, d)
    assert b > 0 and remainder == 0
    # t = b*x is a convex average of block digits. These extreme digits put
    # all k ones first and last, respectively. This applies at every boundary.
    smallest = B - (1 << k)
    largest = smallest << (s - k)
    low, high = (smallest + b - 1) // b, largest // b
    if d == 1:
        assert high < 1 << 71
        return 0, 0, []
    whole, extra = divmod(s, 8)
    for width in (8, extra):
        if (d, width) not in tables:
            tables[d, width] = carry_chunk_table(d, width)
    chunk, tail = tables[d, 8], tables[d, extra]
    tail_mask = (1 << extra) - 1
    starts = admissions = 0
    cycles = []
    for x in range(max(1, low), high + 1):
        if gcd(x, d) != 1:
            continue
        starts += 1
        value = x
        boundaries = []
        digits = []
        while True:
            origin = value
            weight = 0
            for _ in range(whole):
                multiplier, intercept, count = chunk[value & 255]
                value = multiplier * (value >> 8) + intercept
                weight += count
            multiplier, intercept, count = tail[value & tail_mask]
            value = multiplier * (value >> extra) + intercept
            if weight + count != k or value < x or high < value:
                break
            digit, rem = divmod(A * value - B * origin, d)
            carry, rem_carry = divmod(value - x, d)
            assert rem == rem_carry == 0
            if origin == x:
                if carry == 0:
                    break
                assert digit - A * carry == b * x
                admissions += 1
            boundaries.append(origin)
            digits.append(digit)
            if value in boundaries:
                if value == x:
                    # Check the full shortcut period, including non-block rotations.
                    states = []
                    for _ in range(s * len(boundaries)):
                        states.append(value)
                        value = (3 * value + d) // 2 if value & 1 else value // 2
                    assert value == x
                    if len(set(states)) == len(states):
                        r = len(boundaries)
                        N = sum(A**i * B**(r-1-i) * c for i, c in enumerate(digits))
                        D = A**r - B**r
                        assert Fraction(N, D) == Fraction(x, d)
                        assert N == (D // q) * (b * x)
                        cycles.append((s, k, d, x, min(states), boundaries, digits))
                break
    return starts, admissions, cycles


def attack2():
    tables = {}
    cycles = []
    signatures = divisors = floor_intervals = starts = admissions = 0
    for s in range(18, 29):
        for k in range(1, s):
            q = (1 << s) - 3**k
            if q <= 0:
                break
            signatures += 1
            for d in range(1, 152, 2):
                if q % d or (d == 151 and (s, k) != (18, 10)):
                    continue
                divisors += 1
                floor_intervals += int(d == 1)
                count, admitted, found = prescribed_carry_graph(s, k, d, tables)
                starts += count
                admissions += admitted
                cycles.extend(found)
    records = [row for row in cycles if len(set(row[-1])) >= 3]
    assert (signatures, divisors, floor_intervals, starts, admissions) == (
        154, 403, 154, 2900121, 3227)
    assert [(s, k, d, x) for s, k, d, x, *_ in records] == [
        (18, 10, 151, 277), (25, 14, 119, 256)]
    print("carry search: signatures, prescribed divisors, all-below-floor d=1 intervals, "
          "coprime starts, rising first edges", signatures, divisors, floor_intervals,
          starts, admissions)
    print("3n+d controls with at least three different block digits", records)
    two_digit = [row for row in cycles if len(set(row[-1])) == 2]
    best = min(row[2] for row in two_digit)
    assert len(two_digit) == 16 and best == 79
    print("two-digit controls: count and smallest residual", len(two_digit), best)
    return cycles


def attack3():
    """Opposite displacements in primitive short-period channels, without huge powers."""
    k, s = 11571718688839, 18340740190704
    primes = (1009, 1013, 1019)
    r = 3 * prod(primes)
    assert gcd(s, k) == 1 and (2**77)*3072 <= k*2**46
    aa, bb = 32, 27  # bounded algebraic calibration with coprime bases
    calibrated_new = calibrated_control = Fraction(11, aa-bb)
    calibrated_gain = 1
    for j, p in enumerate(primes):
        h = 3*p
        # A prime shared by G_p and D_3 could only be p dividing A-B.
        residues = pow(2, s, p), pow(3, k, p)
        assert residues == ((576, 611), (256, 927), (871, 166))[j]
        assert (residues[0]**3-residues[1]**3) % p == (848, 815, 661)[j]
        assert gcd(3*p, p+3) == 1
        rank = 2*j + 1
        assert (rank+1)*s//k == rank*s//k + 2
        marks = [True if i == j else False if i == j+p
                 else i % 3 == (j+p) % 3 for i in range(h)]
        neighbors = [i for i in range(h) if marks[i] and marks[(i+1) % h]]
        assert neighbors == [(0, 0, 1)[j]]
        assert marks[j] and not marks[j+p] and j % 3 != (j+p) % 3
        # Small algebraic analog (no orbit interpreted as a 3n+1 candidate).
        actual = sum(aa**i * bb**(h-1-i) for i in range(h) if marks[i])
        normal = Fraction(aa**((j+p) % 3)*bb**(2-(j+p) % 3), aa**3-bb**3)
        ap, bp = aa**p, bb**p
        qp = ap**2 + ap*bp + bp**2
        pulse = Fraction(-aa**j * bb**(2*p-1-j), qp)
        assert Fraction(actual, aa**h-bb**h) == normal+pulse
        hh, rem = divmod(qp, aa**2+aa*bb+bb**2)
        gg = (ap-bp)//(aa-bb)
        assert rem == 0 and gg*hh == (aa**h-bb**h)//(aa**3-bb**3)
        # Move the deletion forward by three, retaining its background residue.
        control_marks = [True if i == j else False if i == j+p+3
                         else i % 3 == (j+p) % 3 for i in range(h)]
        assert [i for i in range(h) if control_marks[i] and control_marks[(i+1)%h]] == neighbors
        control = sum(aa**i * bb**(h-1-i) for i in range(h) if control_marks[i])
        den = aa**h-bb**h
        ff = gg*hh
        assert (aa**3-bb**3) % p and gcd(ff, aa**(p+3)-bb**(p+3)) == 1
        assert Fraction(actual-control, den) == Fraction(aa**(j+p)*bb**(2*p-4-j), ff)
        amplitude = 2**j * 3**(2-j)
        calibrated_new += amplitude*Fraction(actual, den)
        calibrated_control += amplitude*Fraction(control, den)
        calibrated_gain *= gg
    assert calibrated_control.denominator == calibrated_gain*calibrated_new.denominator
    assert gcd(calibrated_gain, calibrated_new.denominator) == 1

    # G_p / A^(p-1) is the sum of exp(-j*t), 0 <= j < p. After division by
    # p, AM-GM bounds its log below by -(p-1)t/2. For the upper bound use
    # exp(-x) <= 1-x+x^2/2 (x >= 0), then log(1+y) <= y.
    ln2_lo, ln2_hi = w6.scan_log_bounds(Fraction(1, 3))
    ln3_lo, ln3_hi = w6.scan_log_bounds(Fraction(1, 2))
    t_lo, t_hi = s*ln2_lo-k*ln3_hi, s*ln2_hi-k*ln3_lo
    pp = prod(primes)
    shift = pp.bit_length()-1
    lp, up = w6.scan_log_bounds(Fraction(pp-(1 << shift), pp+(1 << shift)))
    gain_degree = sum(p-1 for p in primes)
    low = lp-gain_degree*t_hi/2
    high = up-gain_degree*t_lo/2+sum((p-1)*(2*p-1) for p in primes)*t_hi**2/12
    assert 0 < t_lo <= t_hi and 0 < low <= high
    precision = 10**20
    integer_part = gain_degree*s+shift
    gain_lo = precision*integer_part + precision*low//ln2_hi
    gain_hi = precision*integer_part - ((-precision*high)//ln2_lo)
    assert gain_hi-gain_lo == 1
    print("matched control log2 exact gain, outward endpoints in units of 1e-20",
          gain_lo, gain_hi)

    # H_p = A^(2p-2) * (1+m^p+m^(2p))/(1+m+m^2), 0<m=B/A<1.
    # The normalized factor is between 1/3 and 1.  H=product H_p
    # divides d, and d divides (A^3-B^3)H (see research report).
    degree = sum(2*(p-1) for p in primes)
    lower, upper = s*degree-6, s*(degree+3)
    raw_upper = r*s
    # D_r >= A^(r-1), already enough for this rounding, uniformly in A>B.
    raw_lower = (r-1)*s
    scale = 10**10
    pct_low = ((scale*100)*(raw_lower-upper))//raw_lower
    pct_high = -((-(scale*100)*(raw_upper-lower))//raw_upper)
    old_lower = s*sum(3*(p-1) for p in primes)
    old_upper = old_lower+3*s+sum(p.bit_length() for p in primes)
    print("dual pulses (periods,primitive steps,log2 d interval,"
          "old-minus-new log2 d interval,percent interval in units 1e-10)",
          tuple(3*p for p in primes), raw_upper, (lower, upper),
          (old_lower-upper, old_upper-lower), (pct_low, pct_high))
    assert upper < old_lower and pct_low > 999997082000


if __name__ == "__main__":
    attack1()
    attack2()
    attack3()
