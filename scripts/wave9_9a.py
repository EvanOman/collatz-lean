#!/usr/bin/env python3
"""Exact arithmetic checks for the Wave 9A certificates."""

from collections import Counter
from pathlib import Path
from fractions import Fraction
from itertools import islice, product
from math import ceil, prod
import argparse
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

from wave8_8a import children, overlap_budget, prune_kind
from wave5_5a import log_interval

START = 1342185472


def sieve(depth, inverse):
    counts = Counter()

    def visit(left, a, m, b, s):
        reason = (
            prune_kind(a, m, b, s)
            if inverse
            else ("descent" if b < a and s <= m else None)
        )
        if reason is not None or left == 0:
            counts[reason or "live"] += 1 << left
        else:
            for child in children(a, m, b, s):
                visit(left - 1, *child)

    modulus = 3 if inverse else 1
    for c in range(modulus):
        visit(depth, START + c, modulus, START + c, modulus)
    assert sum(counts.values()) == modulus << depth
    return counts


def phase_weight(d):
    v = 3 ** abs(d)
    bit = 1 << (v.bit_length() - 1)
    return Fraction(bit, v) if d >= 0 else Fraction(v, 2 * bit)


def maximal_phase(n):
    total = sum(phase_weight(j) for j in range(n))
    best = (total, 0)
    for i in range(1, n):
        total += phase_weight(-i) - phase_weight(n - i)
        best = max(best, (total, i))
    return best[0] / n, best[1]


def threshold(n, s=125743, k=79335):
    c, anchor = maximal_phase(n)
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    low, high = s * lo2 - k * hi3, s * hi2 - k * lo3

    def coef(f):
        return c * k * (1 + Fraction(1, 3 * f)) ** (n - 1) / (3 * f)

    l, r = 1, 2**33
    while l + 1 < r:
        m = (l + r) // 2
        if coef(m) < low:
            r = m
        else:
            l = m
    assert coef(r) < low <= high < coef(l)
    return anchor, r


def phase_weights(n, scale):
    """Enclose 1/m_j and m_j/2 on an integer grid, for 1 <= m_j < 2."""
    lo = hi = scale
    for _ in range(n):
        yield scale**2 // hi, (scale**2 + lo - 1) // lo, lo // 2, (hi + 1) // 2
        divisor = 4 if 3 * lo >= 4 * scale else 2
        assert divisor == 4 or 3 * hi < 4 * scale
        lo = 3 * lo // divisor
        hi = (3 * hi + divisor - 1) // divisor


def phase_enclosure(n, bits=80):
    """Enclose every rotated row sum using fixed-point mantissas of powers of three."""
    scale = 1 << bits
    weights = list(phase_weights(n, scale))
    positive = [(p, q) for p, q, _, _ in weights]
    lower = sum(lo for lo, _ in positive)
    upper = sum(hi for _, hi in positive)
    maxima = [(lower, upper)]
    for i in range(1, n):
        _, _, lo, hi = weights[i]
        sub_lo, sub_hi = positive[n - i]
        lower += lo - sub_hi
        upper += hi - sub_lo
        maxima.append((lower, upper))
    anchor = max(range(n), key=lambda i: maxima[i][0])
    lo, hi = maxima[anchor]
    assert all(i == anchor or other_hi < lo for i, (_, other_hi) in enumerate(maxima))
    return Fraction(lo, n * scale), Fraction(hi, n * scale), anchor


def phase_binomial(n, f):
    """Enclose the binomial using its quadratic term and a geometric tail."""
    x = Fraction(1, 3 * f)
    deg = n - 1
    partial = 1 + deg * x
    term = (deg * (deg - 1) // 2) * x * x
    assert deg * x < 1
    return partial + term, partial + term / (1 - deg * x)


def enclosed_phase_cutoff(n, c_lo, c_hi):
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    gap_lo = 125743 * lo2 - 79335 * hi3
    gap_hi = 125743 * hi2 - 79335 * lo3

    def passes(f):
        lo, hi = phase_binomial(n, f)
        if c_hi * hi * 79335 < 3 * f * gap_lo:
            return True
        assert 3 * f * gap_hi < c_lo * lo * 79335
        return False

    left, right = 2**32, 2**33
    assert not passes(left) and passes(right)
    while left + 1 < right:
        mid = (left + right) // 2
        if passes(mid):
            right = mid
        else:
            left = mid
    return right


def phase_spacing(n):
    """Enclose 1/[2n(1-2^(-1/n))] by alternating exponential series."""
    lo2, hi2 = log_interval(2)
    a, b = lo2 / n, hi2 / n

    def odd_part(x):
        return x - x**2 / 2 + x**3 / 6 - x**4 / 24 + x**5 / 120

    return 1 / (2 * n * odd_part(b)), 1 / (2 * n * (odd_part(a) - a**6 / 720))


def phase_jensen_limit():
    """A uniform integer floor from Jensen's spacing bound and the first binomial term."""
    _, hi2 = log_interval(2)
    lo3, _ = log_interval(3)
    base = 1 / (2 * hi2)
    gap_hi = 125743 * hi2 - 79335 * lo3

    def insufficient(f):
        x = Fraction(1, 3 * f)
        # C_n >= base + 1/(4n). AM-GM: 1/(4n) + base*n*x >= sqrt(base*x).
        delta = gap_hi / (79335 * x) - base * (1 - x)
        return delta <= 0 or delta**2 <= base * x

    left, right = 2**32, 2**33
    assert insufficient(left) and not insufficient(right)
    while left + 1 < right:
        mid = (left + right) // 2
        if insufficient(mid):
            left = mid
        else:
            right = mid
    # The rational lower and upper certificates round to the same integer.
    upper = enclosed_phase_cutoff(73567, *phase_spacing(73567))
    return right, upper


def reject_smaller_phase_floor(f):
    """Give each width a row whose quadratic binomial bound already fails at f."""
    _, hi2 = log_interval(2)
    lo3, _ = log_interval(3)
    gap = Fraction(ceil((125743 * hi2 - 79335 * lo3) * 10**25), 10**25)
    d = 3 * f
    # All widths at or above stop fail using C_n >= 1/(2 log 2)
    # and (1+1/d)^(n-1) >= 1+(n-1)/d.
    stop = ceil(1 + d * (2 * hi2 * d * gap / 79335 - 1))
    scale = 1 << 80
    positive, negative = [0], [0]
    for i, (p, _, m, _) in enumerate(phase_weights(stop - 1, scale)):
        positive.append(positive[-1] + p)
        if i:
            negative.append(negative[-1] + m)

    # negative[i] + positive[n-i] is a lower bound for the i-th row.
    # Cross-multiply the first three terms of the binomial expansion.
    numerator = 2 * d**3 * gap.numerator * scale
    coefficient = gap.denominator * 79335
    live = {}
    for n in range(1, stop):
        den = coefficient * (2 * d**2 + 2 * (n - 1) * d + (n - 1) * (n - 2))
        live[n] = (n * numerator + den - 1) // den
    remaining = []
    for offset in (0, 1, 2, 3, 4, 5, 7, 11, 17, 53, 306, 665, 15601):
        live = {
            n: required for n, required in live.items()
            if n <= offset or (
                negative[offset] + positive[n - offset] < required
                and negative[n - 1 - offset] + positive[offset + 1] < required
            )
        }
        remaining.append(len(live))
    assert not live
    return stop, remaining


def phase_model_limit():
    """Floor of the raw cutoff for C=1/(2 log 2) and affine correction one."""
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    low = 79335 / (6 * hi2 * (125743 * hi2 - 79335 * lo3))
    high = 79335 / (6 * lo2 * (125743 * lo2 - 79335 * hi3))
    assert (
        low.numerator // low.denominator
        == high.numerator // high.denominator
        == 5205317640
    )
    return 5205317641


def candidate_clocks():
    """Enumerate the integer points in the proved strict S/K bracket."""
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    f9 = 9 * 1342185472
    assert 111202 * lo3 > 176251 * hi2
    assert 47468 * (f9 * hi3 + 1) < 75235 * (f9 * lo2 - 1)
    pairs = []
    for k in range(1, 190537):
        lower = 176251 * k // 111202 + 1
        upper = (75235 * k - 1) // 47468
        pairs.extend((s, k) for s in range(lower, upper + 1))
    assert pairs == [
        (125743, 79335),
        (200978, 126803),
        (251486, 158670),
        (276213, 174271),
    ]
    return pairs


def anchor_certificate(floor, target, width, bands):
    """Replay the same dyadic certificate and scalar completions as the kernel."""
    nodes = singletons = max_blocks = 0

    def descend(d, b, g, credit):
        nonlocal nodes, singletons, max_blocks
        nodes += 1
        if credit < 0:
            return
        if d == 0:
            singletons += 1
            v = b
            for blocks in range(129):
                if v < floor:
                    max_blocks = max(max_blocks, blocks)
                    return
                for _ in range(8):
                    v = (3 * v + 1) // 2 if v % 2 else v // 2
            raise AssertionError(f"no scalar completion at {b}")
        if b + g * ((1 << d) - 1) < floor:
            return
        for v in (b, b + g):
            if v % 2:
                e = credit + target * 16384 // max(v, floor) + 1 - 16384
                descend(d - 1, (3 * v + 1) // 2, 3 * g, e)
            else:
                descend(d - 1, v // 2, g, credit)

    assert target < floor + bands * (1 << width)
    for i in range(bands):
        descend(width, floor + (i << width), 1, 0)
    return nodes, singletons, max_blocks


def four_rates():
    """Enumerate all T8 alternatives with rational outward-rounded rates."""
    d, t = Fraction(1584963, 10**6), Fraction(584962, 10**6)
    for j, current, following, base, path_base in [
        (14, 152139458, 154318000, 1558383, 1552854),
        (9, 148823407, 151996723, 1543960, 1535838),
    ]:
        a, b, q = (
            Fraction(current, 10**8),
            Fraction(following, 10**8),
            Fraction(base, 10**6),
        )
        assert d * j / (j + t) <= a and d - t / j <= b
        rows = []
        for alternatives in product((0, 1), repeat=3):
            rates = [d] * 4
            for i, branch in enumerate(alternatives):
                rates[i + branch] = min(rates[i + branch], (a, b)[branch])
            cost = 0
            for rate in rates:
                cost = cost * rate + (rate != d)
            assert prod(rates) <= q**4 and cost <= 8
            rows.append(prod(rates))
        assert max(rows) > (q - Fraction(1, 10**6)) ** 4
        sustained = Fraction(path_base, 10**6)
        assert b <= sustained and d * a <= sustained**2
        assert (sustained - Fraction(1, 10**6)) ** 2 < d * a
        print(
            f"J={j}, four-edge base 1.{base % 10**6:06d}, sustained base 1.{path_base % 10**6:06d}, "
            f"worst fourth power {max(rows)}, max at "
            f"{[p for p, v in zip(product((0, 1), repeat=3), rows) if v == max(rows)]}"
        )


def strip_lifts():
    """Bound all real displacements for each sample and every common dilation in range."""
    from math import ceil, floor
    from wave7_7a import ghost_exponents

    k, s = ghost_exponents()
    tail = 2 * s - 3 * k
    N = 10000
    U = 8 * (k**18 + 1)
    assert k >= N and tail >= N and 9**4 * U < 3**N
    print(
        f"all positive quarter lifts: real ceiling {U.bit_length()} bits; "
        f"3-adic modulus {N}, output x=1 mod 3^{N - 8}"
    )
    assert tail >= 256
    from wave5_5d import _circuit_log_bounds

    lo2, hi2 = _circuit_log_bounds(2, 950)
    lo3, hi3 = _circuit_log_bounds(3, 950)
    assert (
        Fraction(1, 2**804)
        < s * lo2 - k * hi3
        <= s * hi2 - k * lo3
        < Fraction(1, 2**803)
    )
    # For q >= 2^806 the normalized slope r^q is < exp(-4) < 1/16,
    # since e > 2. Also h < 3/4 < r. Test the endpoint interval algebra.
    assert (7 + Fraction(2, 9)) * Fraction(1, 16) < 1
    assert (
        8 * (2**804 + 1) < 3**512
    )  # tighter real bracket suffices after 512 final threes
    # The exponent construction proved 0 < S log2-K log3 < 2^-800.
    # Bernoulli gives r^j >= 1-2^-100 simultaneously for 0<=j<=2^700.
    R = 1 - Fraction(1, 2**100)
    h = Fraction(3, 4) ** 256

    def strips(q, edits, ncut):
        n = sum(q)
        assert n <= 2**700
        high = [6 + Fraction(2 * e, 9) for e in edits]
        low = [1 + R * (c - 1) - 6 * h for c in high]
        ans = []
        for i in (ncut, ncut + 1):
            v = Fraction(sum(q[:i]), n)
            ans.append(
                (
                    3 * (R * sum(low[:i]) - v * sum(high) / R),
                    3 * (sum(high[:i]) - v * R**2 * sum(low)),
                )
            )
        return ans

    def cut_obstruction(q, edits, cut, prime):
        r = pow(3, k, prime) * pow(2, -s, prime) % prime
        h = pow(3 * pow(4, -1, prime), tail, prime)
        arcs = []
        for n, edit in zip(q, edits):
            a = pow(r, n, prime)
            b = 1 + (5 + 2 * edit * pow(9, -1, prime)) * a - 6 * pow(h, n, prime)
            arcs.append((a, b % prime))
        a, b = arcs[cut]
        c, d = 1, 0
        for u, v in arcs[cut + 1 :] + arcs[:cut]:
            c, d = u * c % prime, (u * d + v) % prime
        return (1 - a * c) % prime, ((1 - c) * b + (a - 1) * d) % prime

    for p, period, qs, edits, target, extra in [
        (19, 18, (1, 2, 1, 2), (1, 0, 1, 0), 2, (6, 9)),
        (23, 11, (14, 1, 1, 39), (1, 1, 0, 0), 1, (15, 18)),
    ]:
        (lo, hi), (lw, hw) = strips(qs, edits, target)
        assert -1 < lo <= hi < 1 and extra[0] < lw <= hw < extra[1]
        # These bounds depend only on prefix length / total length. Thus the
        # same enclosure holds for EVERY admissible t on either dilation ray.
        tmax = (2**700 // sum(qs) - 1) // period * period + 1
        assert strips([tmax * z for z in qs], edits, target) == [(lo, hi), (lw, hw)]
        counts = [0, 0, 0]
        odd_rows = []
        for shifts in product(range(4), repeat=4):
            q = [a + period * t for a, t in zip(qs, shifts)]
            assert cut_obstruction(q, edits, target, p) == (0, 4)
            (lo, hi), (lw, hw) = strips(q, edits, target)
            counts[0] += -1 < lo and hi < 1 and extra[0] < lw and hw < extra[1]
            odds_possible = any(
                d % 2 == 0 and (w - d) % 6 == 0
                for d in range(ceil(lo), floor(hi) + 1)
                for w in range(ceil(lw), floor(hw) + 1)
            )
            counts[1] += odds_possible
            if odds_possible:
                odd_rows.append(q)
            counts[2] += (
                sum(1 + 3 * e - pow(2, z, 5) for z, e in zip(q, edits)) % 5 != 0
            )
        print(
            f"mod {p}, four independent shifts 0..3: "
            f"both original strips {counts[0]}/256; integer odd triples in both "
            f"enclosures {counts[1]}/256; mod-5 closure exclusions {counts[2]}/256; "
            f"all common dilations t=1 mod {period}, t*sum(q)<=2^700 retain both strips"
        )

        assert counts == ([5, 0, 192] if p == 19 else [1, 3, 204])
        if p == 23:
            assert odd_rows == [[25, 1, 12, 72], [25, 1, 23, 61], [25, 1, 34, 50]]
        if odd_rows:
            print("odd lattice-compatible enclosures:", odd_rows)

    # Explicit 8D residues. Its closing denominator has precisely one power of 5,
    # and its numerator is a unit there. Every prefix mod 19*23 is defined.
    for p, expected in [(5, (0, 4)), (25, (15, 19)), (437, (336, 158))]:
        a, d, b, c = pow(3, k, p), pow(2, s, p), pow(3, tail, p), pow(4, tail, p)
        assert (
            (9 * (d - a) * c) % p,
            (9 * d * c + 47 * a * c - 54 * b * d) % p,
        ) == expected
    entry_mod_437 = 158 * pow(336, -1, 437) % 437
    assert entry_mod_437 == 284
    slope = Fraction(1)
    offset = Fraction(0)
    residues = []
    for step, gap in enumerate((2, 1, 1, 2)):
        slope *= Fraction(3, 2**gap)
        offset = (3 * offset + 1) / 2**gap
        if step:
            a, b = 3 * (slope - 1), 3 * offset
            assert a.numerator % 5 and a * 2**792 + b > 2**790
            residues.append(
                (
                    a.numerator * pow(a.denominator, -1, 437) * entry_mod_437
                    + b.numerator * pow(b.denominator, -1, 437)
                )
                % 437
            )
    assert residues == [273, 400, 197]
    print("8D displacements mod 437", residues, "nonintegral at 5, all >2^790")

    # Which complete four-quarter words have an obstruction modulo five?
    # Here each quarter is a translation over F_5. The count is exact modulo
    # four in every independent length and for all 16 possible edit masks.
    for edits in product((0, 1), repeat=4):
        rejected = sum(
            sum(1 + 3 * e - pow(2, q, 5) for q, e in zip(qs, edits)) % 5 != 0
            for qs in product(range(4), repeat=4)
        )
        assert rejected == (204 if sum(edits) == 2 else 205)
        if edits == tuple(sorted(edits)):
            print(f"mod 5, {sum(edits)} edits: {rejected}/256 length tuples rejected")


def prefix_budget_replay():
    """Trace the finite odd valleys, checking both endpoint height and rise budget."""
    # Includes the six previously proved Wave 8A transfer rows and its base case.
    memo = [
        (1, 53, 53),
        (1, 54, 54),
        (2, 53, 70),
        (3, 46, 89),
        (4, 39, 109),
        (5, 36, 130),
        (6, 34, 150),
        (2, 49, 61),
        (0, 84, 0),
    ]

    def verify(n, bits, budget):
        nodes = 0

        def inside(left, top, paid):
            return any(
                left == t and top < 1 << b and paid + rise <= budget
                for t, b, rise in memo
            )

        def scan(left, start, stride, depth, paid):
            nonlocal nodes
            nodes += 1
            stride = stride if depth else 0
            top = start + stride * ((1 << depth) - 1)
            if inside(left, top, paid):
                return
            assert left > 0, (n, start, top, paid)
            word = start + 1
            twos = stride & -stride
            q = (
                (-(word // twos) * pow(stride // twos, -1, 1 << depth)) % (1 << depth)
                if twos and word % twos == 0
                else 0
            )
            z = word + q * stride
            largest = (z & -z).bit_length() - 1
            if inside(
                left - 1, (3**largest * (top + 1) - 1) >> (largest + 1), paid + largest
            ):
                return
            k = (word & -word).bit_length() - 1
            peak = 3**k * (word >> k) - 1
            f = (peak & -peak).bit_length() - 1
            period = 1 << (k + f + 1)
            if stride % period == 0:
                scan(
                    left - 1, peak >> f, 2 * 3**k * (stride // period), depth, paid + k
                )
            else:
                assert depth > 0
                scan(left, start, 2 * stride, depth - 1, paid)
                scan(left, start + stride, 2 * stride, depth - 1, paid)

        scan(n, 1, 2, bits - 1, 0)
        print(
            f"{n} circuits, start <2^{bits}, endpoint <2^84, at most {budget} rises: {nodes} nodes"
        )
        memo.append((n, bits, budget))
        return nodes

    inherited = list(memo)
    for row in ((3, 49, 92), (4, 42, 108), (5, 38, 122), (6, 36, 135), (7, 35, 150)):
        verify(*row)
    assert verify(8, 34, 150) == 1_839_683
    memo[:] = inherited
    verify(5, 37, 125)


def circuit_thresholds():
    q = Fraction
    mix65 = q(2, 2**35) + q(3, 2**36) + q(60, 2**49)
    assert mix65 < q(1058434884316813, 10**25)
    lo2, _ = log_interval(2)
    _, hi3 = log_interval(3)
    gap = 630138897 * lo2 - 397573379 * hi3
    floor = 4_563_410_944
    # For a 66-circuit lap, each directed cutoff pays for the next count.
    lower = 10_781_274
    for h, rate, bound, cutoff in [
        (49, 219_000, q(12, 10**9), 64_497_107),
        (54, 1_000_000, q(87, 10**10), 118_212_940),
        (59, 1_750_000, q(525, 10**11), 171_928_773),
    ]:
        assert 66 * 36 + h * rate < lower
        assert q(66 - h - 1, floor) + q(h + 1, 2**36) < bound
        lower = cutoff
    assert max(66 * 49 + 55 * 3_120_000, 66 * 36 + 60 * 2_700_000) < lower
    gateway = q(5, floor) + q(5, 2**36) + q(56, 2**49)
    assert gateway < q(175, 10**11)
    for n, budget in [(3, 92), (4, 108), (5, 122), (6, 135), (7, 150)]:
        h = 57 + n
        rate = (394_550_000 + h - 1) // h
        assert rate >= 6_100_000 and 394_543_672 <= h * rate <= 397_000_000
        for j, upper in [(2, 259_000_000), (3, 394_510_905), (4, 618_135_191)]:
            assert 100_002_300 + budget + overlap_budget(j, 58_509_000) <= upper
    for j, upper in [(3, 396_000_000), (4, 620_000_000)]:
        assert 100_002_300 + 1_000_000 + overlap_budget(j, 58_509_000) <= upper
    mix66 = sum(q(1, 2**b) for b in (34, 35, 36, 38, 42)) + q(61, 2**49)
    assert mix66 == q(59_581, 2**49) < gap
    final_cap = 100_002_300 + 92 + overlap_budget(9, 58_509_000)
    assert final_cap == 5_804_788_234 < 6_586_818_670
    print("66-circuit gateway, six-band sum and final open cap", gateway, mix66, final_cap)
    # Sixty-one valleys are high at 2^39 and fifty-nine are high at 2^49.
    mix68 = q(7, 2**36) + q(2, 2**39) + q(59, 2**49)
    assert max(mix65, mix68) < gap
    assert 9809721694 * 397573379 - 630138897 * 6189245291 in (1, -1)
    print("65-circuit reciprocal window", mix65)
    print("68 circuits at valley floor 2^36, first discounted reciprocal sum", mix68)
    # Proposed 70-circuit band counts. Only the numerical inequalities are checked here.
    first70 = sum(
        q(count, 2**bits)
        for count, bits in [(2, 35), (1, 36), (1, 37), (1, 38), (5, 39), (60, 49)]
    )
    final70 = q(5, 2**39) + q(65, 2**49)
    assert first70 < q(10584348843, 10**20)
    assert final70 < q(10123125321, 10**21)
    print("70-circuit arithmetic targets (band counts assumed)", first70, final70)
    for m, bits in ((68, 37), (69, 38)):
        f = 1 << bits
        initial = q(m, f)
        middle = q(m - 55, f) + q(55, 2**49)
        final = q(m - 67, f) + q(1, 2**39) + q(1, 2**46) + q(65, 2**49)
        assert (
            initial <= q(175, 10**11)
            and middle <= q(1, 10**10)
            and final <= q(1, 10**11)
        )
        print(f"{m} circuits at valley floor 2^{bits}: {initial}, {middle}, {final}")


def replay_phases():
    print("Continuous-mean lower bound for the raw phase threshold", phase_model_limit())
    print("Clock candidates (S,K)", candidate_clocks())
    for row, expected in [
        ((1342185472, 2275907605, 26, 14), (124794, 33632, 22)),
        ((2**32, 7216102493, 27, 22), (194102, 44462, 22)),
    ]:
        result = anchor_certificate(*row)
        assert result == expected
        print(
            f"Anchor (floor,target,width,bands) {row}: nodes, singleton tests, longest tail {result}"
        )
    for width, expected in [
        (36, 5317305095),
        (53, 5244783413),
        (72, 5283243244),
        (108, 5255416598),
        (144, 5249881033),
        (306, 5213863096),
        (665, 5208144696),
    ]:
        anchor, bound = threshold(width)
        assert bound == expected
        print(
            f"{width} phases, maximizing anchor {anchor}, first sufficient floor {bound}"
        )

    for n, anchor, expected in [
        (36, 11, 5317305095),
        (665, 664, 5208144696),
        (15601, 0, 5205485820),
        (31867, 31866, 5205403784),
        (79335, 0, 5205376363),
        (111202, 111201, 5205380301),
    ]:
        lower, upper, best = phase_enclosure(n)
        assert best == anchor and enclosed_phase_cutoff(n, lower, upper) == expected
        if n in (36, 665):
            exact, exact_anchor = maximal_phase(n)
            assert lower <= exact <= upper and exact_anchor == best
        jensen = phase_spacing(n)
        assert 0 < jensen[0] < jensen[1] <= lower
        print(f"{n} fixed-point phases: maximizing anchor {best}, first sufficient floor {expected}")
    jensen_range = phase_jensen_limit()
    assert jensen_range == (5205366685, 5205366685)
    stop, survivors = reject_smaller_phase_floor(5205376362)
    assert stop == 176168
    assert survivors == [1626, 560, 330, 224, 172, 132, 101, 72, 56, 23, 4, 2, 0]
    print("Exact finite-spacing model optimum", jensen_range[0])
    print("Exact unweighted phase optimum", 5205376363, "finite width cutoff", stop)



def replay_sieves():
    for d, inverse_count in ((16, 2730), (18, 9228), (20, 32338)):
        plain, inverse = sieve(d, False), sieve(d, True)
        assert inverse["live"] == inverse_count
        if d in (18, 20):
            assert plain["live"] == {18: 7495, 20: 27328}[d]
        print(
            f"Depth {d}, mod 2^{d}: {dict(plain)}, with inverse sieve mod 3*2^{d}: {dict(inverse)}"
        )


def packed_tail_sample():
    """Check each selected flag using a scalar trajectory independent of the packed update."""

    def leaves(depth, a, m, b, stride):
        if prune_kind(a, m, b, stride):
            return
        if depth == 0:
            yield a, m, b, stride
        else:
            for row in children(a, m, b, stride):
                yield from leaves(depth - 1, *row)

    n, base, guard = 4096, 2**54, 2**53
    whole = base**n
    units = (whole - 1) // (base - 1)
    indices = (n * whole - base * units) // (base - 1)
    scalar_live = fixed_live = packets = 0
    for a, m, b, stride in islice(leaves(16, START, 3, START, 3), 16):
        mask, y = guard * units, b * units + stride * indices
        bias = guard * units - (a * units + m * indices)
        rounds = 0
        for _ in range(64):
            if y & ((2**52 - 1) * units) != y:
                break
            mask &= y + bias
            odds = y & units
            y = ((y + 2 * (y & ((base - 1) * odds)) + odds) >> 1) & (
                (guard - 1) * units
            )
            rounds += 1
        for j in (0, n // 5, n // 2, n - 1):
            v = b + stride * j
            alive = True
            for _ in range(rounds):
                alive &= v >= a + m * j
                v = (3 * v + 1) // 2 if v % 2 else v // 2
            assert alive == bool((mask >> (54 * j + 53)) & 1)
            assert v == (y >> (54 * j)) % base
        scalar_live += mask.bit_count()
        high = ((base - 1) ^ (2**30 - 1)) * units
        fixed_live += ((((y & high) + (guard - 1) * units) >> 53) & units).bit_count()
        packets += 1
    assert (packets * n, scalar_live, fixed_live) == (65536, 1015, 3467)
    print(
        f"Packed tail sample of {packets * n} starts: {scalar_live} own-start survivors, {fixed_live} fixed-cut survivors"
    )


def run_c_replays(endpoint, raw, exploratory_anchor):
    scriptdir = Path(__file__).resolve().parent
    flags = ["cc", "-O3", "-Wall", "-Wextra", "-Werror", "-std=c11"]
    with tempfile.TemporaryDirectory(prefix="wave9_9a_tmp_", dir=scriptdir) as work:
        prefix = Path(work) / "prefix"
        subprocess.run(
            [*flags, scriptdir / "wave9_9a_prefix.c", "-o", prefix], check=True
        )
        widths = [54, 53, 49, 45, 42, 40, 39, 38, 37, 36, 35, 35]
        assert sys.byteorder == "little", (
            "the prefix helper reads little-endian 128-bit words"
        )
        caps = bytearray((len(widths) + 1) * 128 * 128 * 16)
        for n, height in enumerate([84] + widths[:-1], 1):
            for k in range(128):
                pk = 3**k
                for f in range(128):
                    idx = ((n * 128 + k) * 128 + f) * 16
                    cap = min((1 << (height + k + f)) // pk, (1 << 128) - 1)
                    caps[idx : idx + 16] = cap.to_bytes(16, "little")
        log = subprocess.run(
            [prefix, "84", *map(str, widths)],
            input=caps,
            stdout=subprocess.PIPE,
            check=True,
        ).stdout.decode()
        print(log, end="")
        rows = re.findall(
            r"([0-9]+) circuits at ([0-9]+) bits, ([0-9]+) nodes, rise cap ([0-9]+), passed",
            log,
        )
        assert [(int(n), int(b)) for n, b, _, _ in rows] == list(enumerate(widths, 1))
        assert [int(x[3]) for x in rows] == [
            54,
            88,
            122,
            154,
            186,
            213,
            239,
            265,
            291,
            317,
            342,
            365,
        ]
        if raw or exploratory_anchor:
            exe = Path(work) / "raw"
            subprocess.run(
                [*flags, scriptdir / "wave9_9a_replay.c", "-o", exe], check=True
            )
            if exploratory_anchor:
                subprocess.run([exe, "--anchor"], check=True)
            if raw:
                print(
                    "Independent C convergence replay (exclusive endpoint)",
                    endpoint,
                    flush=True,
                )
                output = subprocess.run(
                    [exe, str(endpoint)], check=True, capture_output=True, text=True
                ).stdout
                print(output, end="")
                lines = output.splitlines()
                assert len(lines) == 4
                start, end, count = map(int, re.findall(r"\d+", lines[0]))
                done_classes, done, live_classes, live = map(
                    int, re.findall(r"\d+", lines[1])
                )
                # Read the jump counts and starting point, ignoring the fixed 20-step prelude.
                jumps, maximum, initial, worst = map(int, re.findall(r"\d+", lines[2]))
                wide, width = map(int, re.findall(r"\d+", lines[3]))
                assert (start, end, count) == (START, endpoint, endpoint - START)
                assert done + live == count
                assert done_classes + live_classes == min(2**20, count)
                if count >= 2**20:
                    assert (done_classes, live_classes) == (1021248, 27328)
                assert (initial, width) == (20, 64)
                reference = {
                    2**32: (2875826377, 76955447, 153648038, 38, 3136510111, 0),
                    4563410944: (3137273856, 83951616, 167618007, 38, 3136510111, 0),
                    2**35: (32157049033, 860503863, 1718198443, 45, 14500812391, 1),
                    2**38: (266406830281, 7128891191, 14234447184, 45, 14500812391, 451),
                }
                if endpoint in reference:
                    assert (done, live, jumps, maximum, worst, wide) == reference[endpoint]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    endpoints = parser.add_mutually_exclusive_group()
    endpoints.add_argument(
        "--raw-bits",
        type=int,
        choices=range(31, 39),
        default=32,
        help="exclusive raw replay endpoint 2^BITS (default 32; 38 replays the full historic threshold)",
    )
    endpoints.add_argument("--raw-limit", type=int, help="exact exclusive endpoint of the raw replay")
    parser.add_argument(
        "--skip-raw",
        action="store_true",
        help="skip the independent C raw interval replay",
    )
    parser.add_argument(
        "--exploratory-anchor",
        action="store_true",
        help="also replay the 36-step C anchor tree",
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("run Python without -O so the numerical assertions are checked")
    endpoint = (1 << args.raw_bits) if args.raw_limit is None else args.raw_limit
    if not START < endpoint <= 2**38:
        parser.error(f"the raw endpoint must be between {START + 1} and {2**38}")
    prefix_budget_replay()
    circuit_thresholds()
    replay_sieves()
    packed_tail_sample()
    replay_phases()
    four_rates()
    strip_lifts()
    run_c_replays(endpoint, not args.skip_raw, args.exploratory_anchor)


if __name__ == "__main__":
    main()
