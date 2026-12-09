#!/usr/bin/env python3
"""Replay the directed windows, synchronized ghost, signed controls and Padé constants.

All certificate decisions use integers or Fraction. A quarter has more than
10**22 odd inputs. Its whole orbit is represented by affine identities, never
by expanding the word. Depth 18 counts arriving odd gaps.
"""
from fractions import Fraction as Q

from wave1_1a import numerator
from wave3_3b import Orbit, word_crt
from wave4_4a import Valleys, arriving_residue, integer_arc, shortcut_arc, v2


K0 = 31_150_961_018_190_238_869_556
S0 = 49_373_105_075_258_054_570_781
DEPTH = 18
TERNARY = 3**DEPTH
U_LO = 11 * 10**24
U_HI = 2**84


def log_interval(n):
    t = Q(n - 1, n + 1)
    term, lower = t, Q(0)
    for j in range(100):
        lower += 2 * term / (2*j + 1)
        term *= t*t
    return lower, lower + 2 * term / (201 * (1 - t*t))


def reciprocal_boundary():
    """Compare the 33- and 34-position windows with the exact upper log gap."""
    floor = 9 * 2**19
    b = Q(65, 41)
    l2, u2 = log_interval(2)
    l3, u3 = log_interval(3)
    gap_lo, gap_hi = 125743*l2 - 79335*u3, 125743*u2 - 79335*l3

    def high_count(m, bits):
        weight = Q(0)
        high = 0
        while high < m and bits*(m + b*weight) < 79335:
            high += 1
            weight = 1 + b*weight
        return high

    for m in (33, 34):
        # 23 is the first valid exponent. The budget increases in B, so all
        # B >= 29 have at most 15 guaranteed high positions.
        assert high_count(m, 29) == 15
        windows = []
        for bits in range(23, 29):
            high = high_count(m, bits)
            windows.append((Q(m-high, floor) + Q(high, 2**bits), bits, high))
        best, bits, high = min(windows)
        assert (bits, high) == (28, 16) and best < Q(m-15, floor)
        if m == 33:
            assert best == Q(8848, 9*2**28) and best < gap_lo
        else:
            # Even removing the 16 high reciprocals entirely fails.
            assert gap_hi < Q(18, floor) < best
            # Smallest integer floor that repairs this particular comparison.
            assert Q(18, 4992905) + Q(16, 2**28) < gap_lo
            assert Q(18, 4992904) + Q(16, 2**28) > gap_hi
        print('reciprocal boundary: m, B, guaranteed high positions, window',
              m, bits, high, best)


def closing_rise_bounds():
    """Replay the two ends of the finite low-valley certificate independently."""
    # A node represents all starts seed + 2**depth * q with image
    # value + slope * q. Four parity changes cover three runs of odd steps.
    stack = [(1, 1, 2, 3, 1, 0, 1)]
    max_odd = 0
    while stack:
        depth, seed, value, slope, last, changes, odds = stack.pop()
        assert depth <= 44
        max_odd = max(max_odd, odds)
        for bit in (0, 1):
            next_changes = changes + (last != bit)
            digit = (value % 2 != bit)
            start = seed + (digit << depth)
            if start >= 2**29 or next_changes > 4:
                continue
            lift = value + digit*slope
            image = (3*lift+1)//2 if bit else lift//2
            stack.append((depth+1, start, image, slope*(3 if bit else 1),
                          bit, next_changes, odds+bit))
    assert max_odd == 36
    heights, rises, falls = trace(125687199, 3)
    assert rises == [5, 2, 29] and falls == [1, 1, 1]
    assert sum(rises) == max_odd and heights[-1] == 34315188682441
    modulus = 3**1024
    inverse = pow(2, -1536, modulus)
    residue = least = modulus-1
    for _ in range(7020):
        least = min(least, residue)
        residue = residue*inverse % modulus
    assert 10781274//1536 < 7020 and least >= 2**1565
    assert 189058 + 1023 == 190081 < 190537
    print('closing certificate: maximum prefix odds, least ternary residue bits',
          max_odd, least.bit_length())


def gap_word(rises):
    """Expand one-fall circuits on the odd-gap clock."""
    return [gap for k in rises for gap in [1]*(k - 1) + [2]]


def affine(gaps, sign):
    den = 1 << sum(gaps)
    return Q(3**len(gaps), den), Q(sign*numerator(gaps, 3), den)


def compressed_ghost():
    a, tail = 2*K0 - S0, 2*S0 - 3*K0
    assert a > 100 and tail > 20 and 2*a + tail == K0 and 3*a + 2*tail == S0
    slope, shift = affine([1, 2], 1)
    assert (slope, shift) == (Q(9, 8), Q(5, 8))
    assert affine([2, 1], 1) == (slope, Q(7, 8))
    assert (Q(7, 8) - shift) / slope == Q(2, 9)
    # The ordinary quarter sends X to C + lambda X, where C = 1+5 lambda-6 beta,
    # beta=(3/4)**tail, lambda=exp(-t). The swap adds e=2 lambda/9.
    # X0=C/(1-lambda)+lambda**3*e/(1-lambda**4), u=(3X0+1)/4.
    l2, h2 = log_interval(2)
    l3, h3 = log_interval(3)
    tlo, thi = S0*l2 - K0*h3, S0*h2 - K0*l3
    assert 0 < tlo <= thi < 1
    c_floor = 1 + 5*(1-thi) - 6*Q(3, 4)**20
    # 1-exp(-t) <= t and 1/(1-exp(-t)) <= (1+t)/t.
    xlo, xhi = c_floor/thi, (6 + Q(2, 9)) * (1 + 1/tlo)
    assert U_LO < (3*xlo + 1)/4 and (3*xhi + 1)/4 < U_HI
    # The original mod-5 check independently verifies a reduced denominator factor.
    g, h = pow(3, K0, 5), pow(2, S0, 5)
    assert (g**4 - h**4) % 5 == sum(g**(3-i)*h**i for i in range(4)) % 5 == 0
    assert 2*pow(3, 4*K0-2, 5) % 5 != 0
    print('ghost quarters 4, per-quarter odd/total steps', K0, S0,
          'marked-minimum enclosure', U_LO, U_HI)


def trace(x, r):
    heights, rises, falls = [x], [], []
    for _ in range(r):
        k = v2(x + 1)
        peak = 3**k * ((x + 1) >> k) - 1
        ell = v2(peak)
        x = peak >> ell
        heights.append(x)
        rises.append(k)
        falls.append(ell)
    return heights, rises, falls


def above(residue, modulus, floor):
    return floor + (residue - floor) % modulus


def marked_lift(r):
    # After the first (3,1) edge, y+5=9(3x+11)/16. Remaining
    # (2,1) edges multiply y+5 by 9/8, with an odd final endpoint.
    binary = 1 << (3*r + 2)
    binary_class = -11*pow(3, -1, binary) % binary
    x = 1 + TERNARY * ((binary_class - 1)*pow(TERNARY, -1, binary) % binary)
    assert word_crt(gap_word([3] + [2]*(r-1)), [2]*DEPTH, 3, 1) == (x, binary*TERNARY)
    return x


def short_windows():
    target = [3] + [2]*18
    # Lower bounding actual ghost heights also gives conservative caps for the
    # ablation witnesses. Each odd-gap update is increasing in its input.
    cap_floor = [Q(U_LO)]
    for k in target:
        slope, intercept = affine(gap_word([k]), 1)
        cap_floor.append(slope*cap_floor[-1] + intercept)

    # First infeasible exact chain, retaining *all* endpoint caps and the
    # requirement that the first valley be a minimum on the witnessed segment.
    for r in range(1, 19):
        x = marked_lift(r)
        ys, ks, fs = trace(x, r)
        assert x < U_LO and ks == target[:r] and fs == [1]*r
        assert min(ys) == x and all(y <= cap for y, cap in zip(ys, cap_floor))
    exact19 = marked_lift(19)
    assert exact19 > U_HI
    assert trace(exact19, 19)[1:] == (target, [1]*19)  # Drop the starting cap.
    binary = 1 << 59
    no_past = above(-11*pow(3, -1, binary) % binary, binary, 2**71)
    ys, ks, fs = trace(no_past, 19)
    assert ks == target and fs == [1]*19 and min(ys) == no_past  # Drop past.
    assert all(y <= cap for y, cap in zip(ys, cap_floor))
    print('least eligible lifts for 16,17,18,19 circuits', *(marked_lift(r) for r in range(16, 20)))

    for x, first_exact, last_exact in ((marked_lift(18), True, False),
                                        (3_345_545_367_360_661_036_216_735, False, True)):
        ys, ks, fs = trace(x, 19)
        assert x % TERNARY == 1 and (ys[12] + 5) % TERNARY == 0
        assert min(ys) == x and all(y <= cap for y, cap in zip(ys, cap_floor))
        assert (ks[:12] == target[:12] and fs[:12] == [1]*12) == first_exact
        assert (ks[12:] == target[12:] and fs[12:] == [1]*7) == last_exact
        sums = sum(ks[:12]), sum(ks[12:])
        if last_exact:
            assert sums == (26, 14) and fs == [1]*19
        print('12+7 ablation, start/exact flags/rise sums', x, first_exact, last_exact, sums)


def distant_windows():
    # u is the marked minimum, v starts the second quarter. Each has a tail of
    # eighteen gap-twos; all future edges here have a single fall.
    u_res, u_mod = word_crt(gap_word([3] + [2]*7), [2]*DEPTH, 3, 1)
    v_res, v_mod = word_crt(gap_word([2]*8), [2]*DEPTH, 3, 1)
    u = above(u_res, u_mod, 2**72)
    v_above = above(v_res, v_mod, (4*u-1)//3 + 1)
    for v, want_positive in ((v_above - v_mod, False), (v_above, True)):
        assert u < v and u % TERNARY == v % TERNARY == 1
        for x, shape in ((u, [3] + [2]*7), (v, [2]*8)):
            ys, ks, fs = trace(x, 8)
            assert ks == shape and fs == [1]*8 and u <= min(ys) <= max(ys) < 2**77
        difference = 3*v + 1 - 4*u
        assert (difference > 0) == want_positive
        assert (3*difference < 2) != want_positive
        print('quarter-strip ablation, shared u / comparison v / displacement', u, v, difference)
    # Closure forces 0 < 3v+1-4u < 2/3. The proof of this strip is in the
    # report; this experiment checks witnesses for each separate half-cap.


def signed_controls():
    # Independently recover u,v from the two affine maps, then test every
    # synchronized local interval along the signed trajectory itself.
    tests = 0
    for seed, gaps in ((5, [1, 2]), (17, [1, 1, 1, 2, 1, 1, 4])):
        o = Orbit(gaps, c=-1)
        assert o.den == 1 and o.least == seed
        valleys = Valleys.read(o)
        for i in valleys.phases:
            rotated = gaps[i:] + gaps[:i]
            for cut in range(1, len(gaps)+1):
                p, a = affine(rotated[:cut], -1)
                q, b = affine(rotated[cut:], -1)
                x = (q*a+b)/(1-p*q)
                y = p*x+a
                assert x == o.at(i) and y == o.at((i+cut) % len(gaps)) and min(x, y) >= seed
            for left, right in ((8, 8), (12, 7), (8, 11), (9, 10), (18, 1)):
                first, j = valleys.arc(i, left)
                last, h = valleys.arc(j, right)
                x, y, z = (o.at(phase) for phase in (i, j, h))
                for start, r, k, end in ((x, left, first, y), (y, right, last, z),
                                          (x, left+right, first+last, z)):
                    assert integer_arc(start, r, -1) == shortcut_arc(start, r, -1) == (k, end)
                for depth in range(1, DEPTH+1):
                    for phase, value in ((i, x), (j, y), (h, z)):
                        assert value % 3**depth == arriving_residue(o, phase, depth)
                    assert min(x, y, z) >= seed
                    tests += 1
    assert tests == 270
    print('signed 3n-1 synchronized checks passed', tests)


def bft_constants():
    """Check the rational roundings for BFT Theorem 2.4 and Proposition 5.1.

    The published gcd estimate and Padé identities are paper inputs. This
    replay checks the numerical bounds used to turn their moving-gap
    alternative into an affine height bound for every positive circuit pair.
    """
    # Reference powers 9 and 8, shift 1, c/d=2/1. The gcd table is for
    # both indices n=m and n=m-1 once m exceeds m0.
    c, d, m0 = 2, 1, 150
    L = Q(19377, 10000)
    z = Q(1, 9)
    # Q=max 27[u(1-u)^2 + z*u²(1-u)]. The two summands without z
    # have their maxima 4/27 at 1/3 and 2/3 respectively.
    a, b = Q(1, 3), Q(2, 3)
    assert a*(1-a)**2 == b**2*(1-b) == Q(4, 27)
    qlo, qhi = 27*a*(1-a)**2, 4*(1+z)
    # E=max 27u(1-u)(1-zu). Evaluate at 1/2, then use u(1-u)<=1/4.
    elo, ehi = Q(27, 4)*(1-z/2), Q(27, 4)
    assert (qlo, qhi, elo, ehi) == (4, Q(40, 9), Q(51, 8), Q(27, 4))
    omega3lo = 9*L/qhi
    omega4lo, omega4hi = 64*L/(9*ehi), 64*L/(9*elo)
    assert omega3lo > 2 and 2 < omega4lo <= omega4hi < 3
    # lambda=log(Omega4)/log(81*Omega4).
    assert omega4lo**7 > 81 and omega4hi**4 < 81
    lambda_lo, lambda_hi, eps = Q(1, 8), Q(1, 5), Q(1, 40)
    assert lambda_lo-eps == Q(1, 10)

    # For C1 and C2 the square-root factor is between 1/2 and 2.
    # The two C2 integrals are 1/6 and 17/18, all integrals are at most
    # one, and 3<pi<4. Use the conservative envelope 1/100<=C2<=54.
    c1hi = 54/(2*3*qlo)
    c2lo = Q(27, 2)*min(Q(1, 6), 1-z/2)/(2*4*ehi)
    c2hi = 54/(2*3*elo)
    assert c1hi <= 54 and Q(1, 100) < c2lo <= c2hi < 54
    # kappa1<=108D. Halving kappa2 covers the reversed order of the
    # two actual powered integers in BFT sections 7.6 and 7.7.
    assert 2*c1hi <= 108 < 2**7
    assert Q(1, 1000) < 1/(4*c2hi) and 9/(4*c2lo) < 1000
    assert (1+lambda_hi)/eps == 48
    assert 81000**48 < 81**m0 and 1000**48 < 81**m0
    # M <= 150 + log₂D. c/(1-lambda)*log₂9 < 8 by powering.
    assert c == 2 and d == 1 and 9**5 < 2**16
    assert 8*(m0+1) == 1208
    # The two alternatives yield H<=1208+11*(ell+u+v).
    # Here u,v are cofactor heights. Bound the affine cost via delta<8/5.
    assert 3**5 < 2**8
    assert Q(1208, 11)*(Q(8, 5)-1) + Q(8, 5) < 68
    print('BFT rational bounds passed: log2(x0)<=1208+8 log2(D),',
          'pair exponent delta^2-(delta-1)/11, additive cost 68')


if __name__ == '__main__':
    reciprocal_boundary()
    closing_rise_bounds()
    compressed_ghost()
    short_windows()
    distant_windows()
    signed_controls()
    bft_constants()
