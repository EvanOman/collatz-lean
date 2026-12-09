#!/usr/bin/env python3
"""Certificates and searches for Theory Track T14
(Collatz/Theory/SymmetricPadeAndThreeVarDet.lean).

Pure standard library, well under 1 GiB of RAM.

    python3 scripts/theory_t14.py            verify every numeric certificate used by the Lean file
    python3 scripts/theory_t14.py --emit     also print the checkpoint gap list (lcmGapsSharp)

Checks tagged [exact] use integers / rationals only.  Checks tagged [float] are double-precision
evaluations with a visible margin; they document why the Lean constants are what they are, the
Lean proofs do not depend on them.

Sections
  1. two-sided (5:4) moving shift: the sign-free block cap and the exponent-7 arithmetic
  2. unit-constant Sylvester-30030 at 57/20 and 1623/625: base range and induction margins
  3. degree-72 kernel at L = 2.85: exponent 8.84, prefactor 10^-174, all-height 8.89
  4. Kummer divisor growth 5.94^r, moving-shift exponent 34/5, circuit slope 2.4261
  5. asymmetric (p:q) row search: Archimedean bases, PNT ceiling, effective divisor schemes
  6. three-variable interpolation determinant: Schwarz exponent, Liouville, parameter budget
"""
import itertools
import math
import os
import random
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import exp, gcd, lgamma, log, log10, sqrt

sys.set_int_max_str_digits(10 ** 7)

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "Collatz", "Theory", "SymmetricPadeAndThreeVarDet.lean")
OK = []


def check(name, cond, kind="exact"):
    print("  [%s] [%s] %s" % ("ok" if cond else "FAIL", kind, name))
    if not cond:
        raise SystemExit("certificate failed: " + name)
    OK.append(name)


def info(msg):
    print("       " + msg)


# --------------------------------------------------------------------------------------
# 1. Two-sided moving shift
# --------------------------------------------------------------------------------------

A18, B27 = 3 ** 18, 2 ** 27          # the (5:4) blocks: 9^9 and 8^9
QB, EB = 76000000, 22800000          # T11 row bounds: G|Q| <= 4096 QB^r, G|E| <= 4096 EB^r


def section_shift():
    print("\n== 1. Two-sided (5:4) moving shift ==")
    check("blocks: 3^18 = 387420489, 2^27 = 134217728", A18 == 387420489 and B27 == 134217728)
    check("sign-free cap: 4096 * (2^27 + 2) <= 2^40  (sunit_block_cap)", 4096 * (2 ** 27 + 2) <= 2 ** 40)
    L, u = Fr(16, 3), 27
    check("u = 27 with L = 16/3: u*QB <= L*3^18, u*EB <= L*2^27, 3^18 <= u^6",
          u * QB <= L * A18 and u * EB <= L * B27 and A18 <= u ** 6)
    check("exponent of 2: 28 + (40 + 22) * 6 = 400, exponent of M: 6 + 1 = 7",
          28 + (40 + 22) * 6 == 400)
    # the key identity behind the sign-free proof, on random integers
    rnd = random.Random(14)
    ok = True
    for _ in range(2000):
        r = rnd.randrange(1, 6)
        a, b, P, Q = (rnd.randrange(1, 10 ** 6) for _ in range(4))
        E = A18 ** r * P - B27 ** r * Q
        Dz = B27 ** r * b - A18 ** r * a
        ok &= A18 ** r * (b * P - a * Q) == E * b + Dz * Q
    check("identity 3^18r (bP - aQ) = E b + (2^27r b - 3^18r a) Q on 2000 random rows", ok)
    # how far the truth is from the proven exponent
    worst = 0.0
    for k in range(3, 400):
        m = round(k * log(3) / log(2))
        for mm in (m - 1, m, m + 1):
            M = abs(3 ** k - 2 ** mm)
            if M > 1:
                worst = max(worst, k * log(3) / log(M))
    check("observed exponent log X / log M for d = e = 1, k < 400: %.3f (proved: 7, then 6.8)" % worst,
          worst < 6.8, "float")


# --------------------------------------------------------------------------------------
# 2. Sylvester-30030 with unit constants
# --------------------------------------------------------------------------------------

POS = [1, 6, 10, 14, 105]
NEG = [2, 3, 5, 7, 11, 13, 385, 1001]
UPS_GT = [17, 19, 23, 29, 41, 47, 59, 67, 79, 107, 210, 289, 419, 521, 629, 839]
DOWNS_G = [15, 21, 22, 26, 35, 45, 52, 65, 66, 78, 135, 275, 385, 418, 585, 795, 936, 1000]
UPS_HT = [17, 19, 29, 31, 43, 61, 73, 103, 229, 271, 323, 439, 493, 571, 1000]
DOWNS_H = [15, 21, 26, 33, 44, 63, 75, 242, 285, 385, 440, 494]
N0 = 101000
UA, UB, LA, LB = 57, 20, 1623, 625
A_LO, A_HI = Fr(1047318967, 10 ** 9), Fr(1047319040, 10 ** 9)   # log(57/20)
B_LO, B_HI = Fr(954279891, 10 ** 9), Fr(954279962, 10 ** 9)     # log(1623/625)


def ser_loop(a, b, n, D):
    """Mirror of T13's `serLoop a b n 0 (10^D) (10^D) 0 0`."""
    T = 10 ** D
    tlo = thi = T
    slo = shi = 0
    for i in range(n):
        tlo = tlo * a // b
        thi = (thi * a + (b - 1)) // b
        slo += tlo // (i + 1)
        shi += (thi + i) // (i + 1)
    return slo, shi, thi


def log_series(a, b, n, D):
    """Mirror of (`logSeriesLo`, `logSeriesHi`): integer enclosure of 10^D * (-log(1 - a/b))."""
    slo, shi, thi = ser_loop(a, b, n, D)
    tail = thi * a // (b - a) + 1
    return max(slo - tail, 0), shi + tail


def prime_power_base(N):
    """base[k] = p if k is a power of the prime p, else 1."""
    spf = list(range(N + 1))
    for p in range(2, int(N ** 0.5) + 1):
        if spf[p] == p:
            for q in range(p * p, N + 1, p):
                if spf[q] == q:
                    spf[q] = p
    base = [1] * (N + 1)
    for k in range(2, N + 1):
        p, m = spf[k], k
        while m % p == 0:
            m //= p
        if m == 1:
            base[k] = p
    return base


def design_gaps(base, start, stop, ua, ub, la, lb):
    """Greedy checkpoint gaps (floating-point design; verified exactly afterwards)."""
    N = stop + 10
    psi = [0.0] * (N + 1)
    for k in range(2, N + 1):
        psi[k] = psi[k - 1] + log(base[k])
    a, b = log(ua / ub), log(la / lb)
    gaps, n = [], start
    while n < stop:
        d = 0
        while n + d + 1 <= N and psi[n + d + 1] <= a * n - 1e-9 and b * (n + d + 1) <= psi[n] - 1e-9:
            d += 1
        assert d > 0, "checkpoint scheme stuck at %d" % n
        gaps.append(d)
        n += d
    return gaps


def section_sylvester(src):
    print("\n== 2. Unit-constant Sylvester-30030: 2.5968^n <= lcm(1..n) <= 2.85^n ==")
    for (a, b, lo_c, hi_c, val) in [(37, 57, A_LO, A_HI, log(57 / 20)),
                                    (998, 1623, B_LO, B_HI, log(1623 / 625))]:
        lo, hi = log_series(a, b, 60, 9)
        check("log(%d/%d) in [%d, %d] / 10^9 (logSeries %d %d 60 9)"
              % (b, b - a, lo_c * 10 ** 9, hi_c * 10 ** 9, a, b),
              lo_c * 10 ** 9 <= lo and hi <= hi_c * 10 ** 9 and lo / 1e9 <= val <= hi / 1e9)
    m = re.search(r"private noncomputable def lcmGapsSharp : List ℕ :=\s*\[([\d,\s]+)\]", src)
    gaps = [int(x) for x in m.group(1).replace("\n", " ").split(",")]
    top = 300 + sum(gaps)
    check("%d checkpoint gaps sum to 100710 and cover [300, %d) with %d >= %d"
          % (len(gaps), top, top, N0), sum(gaps) == 100710 and top >= N0)
    base = prime_power_base(top + 20)
    check("gap list equals the greedy design", gaps == design_gaps(base, 300, N0, UA, UB, LA, LB))
    # dense range n < 300: mirror of lcmTinyCheck2 57 20 1623 625 9 101 3 2 223
    l, ok, fails = 1, True, []
    for n in range(300):
        if n > 0:
            l *= base[n]
        ok &= UB ** n * l <= UA ** n and LA ** n <= 9 * LB ** n * l
        ok &= n < 101 or 2 * LA ** n <= 3 * LB ** n * l
        ok &= n < 223 or LA ** n <= LB ** n * l
        if 101 <= n < 223 and not LA ** n <= LB ** n * l:
            fails.append(n)
    check("dense check n < 300: 20^n L <= 57^n; 1623^n <= 9*625^n L; from 101 with 3/2; from 223 exact", ok)
    check("the only n in [101, 223) with 1623^n > 625^n lcm(1..n) is 222", fails == [222])
    # checkpoints: mirror of lcmCheckpointCheck 57 20 1623 625 gaps 300 (lcmRun 300 0 1)
    n, ok, l = 300, True, 1
    for k in range(2, 301):
        l *= base[k]
    for d in gaps:
        l2 = l
        for k in range(n + 1, n + d + 1):
            l2 *= base[k]
        ok &= UB ** n * l2 <= UA ** n and LA ** (n + d) <= LB ** (n + d) * l
        n, l = n + d, l2
    check("all %d checkpoints hold exactly (lcm(1..%d) has %d digits)" % (len(gaps), n, len(str(l))), ok)

    # Sylvester combination: sum of 1/d cancels, -1 <= F <= 4 on a full period
    sig = lambda xs: sum(Fr(1, s) for s in xs)
    check("sum_{POS} 1/d = sum_{NEG} 1/d", sig(POS) == sig(NEG))
    F = lambda n: sum(n // d for d in POS) - sum(n // d for d in NEG)
    vals = set(F(n) for n in range(30030))
    check("-1 <= F(n) <= 4 on a period of 30030 (values %s)" % sorted(vals), min(vals) == -1 and max(vals) == 4)
    # sharp Stirling: log m! = x(log x - 1) + (1/2 - {x}) log n +- (1/2) log d + [547/600, 201/200]
    rnd = random.Random(7)
    lo_gap, hi_gap = 1e9, 1e9
    for _ in range(20000):
        d = rnd.choice(POS + NEG + [1, 2, 3])
        n = rnd.randrange(100 * d, 100 * d + 10 ** rnd.randrange(2, 8))
        x, mfl = n / d, n // d
        mid = x * (log(n) - log(d) - 1) + (0.5 - x + mfl) * log(n)
        lf = lgamma(mfl + 1)
        lo_gap = min(lo_gap, lf - (mid - 0.5 * log(d) + 547 / 600))
        hi_gap = min(hi_gap, (mid + 0.5 * log(d) + 201 / 200) - lf)
    check("log_factorial_div_sharp on 20000 samples: slack %.4f below, %.4f above" % (lo_gap, hi_gap),
          lo_gap > 0 and hi_gap > 0, "float")
    half = 0.5 * sum(log(d) for d in POS + NEG)
    cu = 5 * 201 / 200 - 8 * 547 / 600 + half
    cl = 8 * 201 / 200 - 5 * 547 / 600 + half
    check("Stirling constants: %.4f <= 15.02 (upper), %.4f <= 20.77 (lower); log-coefficient 5/2 = "
          "max |F - 3/2|" % (cu, cl), cu <= 15.02 and cl <= 20.77, "float")
    C = sum(log(d) / d for d in NEG) - sum(log(d) / d for d in POS)
    lo_r, hi_r = 1e9, -1e9
    for n in list(range(N0, N0 + 30030, 7)) + list(range(10 ** 6, 10 ** 6 + 30030, 7)):
        T = sum(lgamma(n // d + 1) for d in POS) - sum(lgamma(n // d + 1) for d in NEG)
        lo_r = min(lo_r, T - C * n + 2.5 * log(n))
        hi_r = max(hi_r, T - C * n - 2.5 * log(n))
    check("|T(n) - C n| <= (5/2) log n + const: observed extremes %.2f >= -20.77, %.2f <= 15.02"
          % (lo_r, hi_r), lo_r >= -20.77 and hi_r <= 15.02, "float")

    # induction margins with the Lean rationals
    C_lo, C_hi = Fr(98859889, 100000000), Fr(49429947, 50000000)
    s1_hi, s2_lo = Fr(16632601, 50000000), Fr(118856, 390625)
    s3_lo, s4_hi = Fr(6237983, 25000000), Fr(259463, 1000000)
    check("T12's enclosures: sigma(downsG) <= s1, s2 <= sigma(upsGt), s3 <= sigma(downsH), "
          "sigma(upsHt) <= s4, C in [C_lo, C_hi]",
          sig(DOWNS_G) <= s1_hi and s2_lo <= sig(UPS_GT) and s3_lo <= sig(DOWNS_H)
          and sig(UPS_HT) <= s4_hi and C_lo <= C <= C_hi)
    logn = lambda n: Fr(n, 131072) + Fr(107836, 10000)       # log n <= n/2^17 + 17 log 2 - 1
    check("17 log 2 - 1 <= 10.7836", 17 * 0.6931471808 - 1 <= 10.7836, "float")
    c0, CU, CL = Fr(41, 100), Fr(1502, 100), Fr(2077, 100)
    check("log(3/2) <= 0.41 (loss on [101, 223))", log(1.5) <= 0.41, "float")
    check("step lists: 3 lossy up-steps {521, 629, 839}, 1 lossy down-step {494}; the others have "
          "n/s >= 223 at n >= %d; all have n/s >= 101" % N0,
          all(N0 // s >= 223 for s in UPS_GT[:13] + DOWNS_H[:11]) and UPS_GT[13:] == [521, 629, 839]
          and DOWNS_H[11:] == [494] and all(N0 // s >= 101 for s in UPS_GT + DOWNS_H)
          and all(2 <= s for s in DOWNS_G + UPS_HT))

    def upper(n):   # a n - (profile upper bound), worst case a = a_lo, b = b_lo
        return A_LO * n - (C_hi * n + Fr(5, 2) * logn(n) + CU + A_LO * n * s1_hi
                           - (B_LO * n * s2_lo - 16 * B_LO - 3 * c0))

    def lower(n):   # (profile lower bound) - b n, worst case a = a_hi, b = b_hi
        return (C_lo * n - Fr(5, 2) * logn(n) - CL + B_HI * n * s3_lo - 12 * B_HI - c0
                - A_HI * n * s4_hi) - B_HI * n

    su, sl = upper(N0 + 1) - upper(N0), lower(N0 + 1) - lower(N0)
    check("induction step closes at n = %d: slack %.3f (upper), %.3f (lower)" % (N0, upper(N0), lower(N0)),
          upper(N0) >= 0 and lower(N0) >= 0)
    check("per-n slopes %.6f, %.6f are positive" % (su, sl), su > 0 and sl > 0)
    fa = fb = 1.0
    s1, s2, s3, s4 = map(float, (sig(DOWNS_G), sig(UPS_GT), sig(DOWNS_H), sig(UPS_HT)))
    for _ in range(300):
        fa, fb = C + fa * s1 - fb * s2, C + fb * s3 - fa * s4
    info("fixed point of the profile pair: %.4f / %.4f; proved with unit constants: 2.8500 / 2.5968 "
         "(T13: 2.8600 / 2.5880)" % (exp(fa), exp(fb)))
    info("room left at base range %d: upper base could drop to about %.4f before the step fails"
         % (N0, exp(float(A_LO) - float(upper(N0)) / N0 / (1 - s1))))
    return gaps


# --------------------------------------------------------------------------------------
# 3. Kernel exponent
# --------------------------------------------------------------------------------------

RW_WEIGHT = 18 ** 14 * 19 ** 23 * 20 ** 5 * 62 ** 3 * 21 * 22 ** 26


def section_exponents():
    print("\n== 3. Degree-72 kernel at L = 2.85: exponent 8.84, all-height 8.89 ==")
    L = Fr(57, 20)
    Q, rho = 8594 * 10 ** 147, 1217 * 10 ** 14
    check("L^72 W^2 / 10^72 <= Q = 8594e147", L ** 72 * Fr(RW_WEIGHT ** 2, 10 ** 72) <= Q)
    check("L^72 (121/10^27)^2 <= 1/rho, rho = 1217e14", L ** 72 * Fr(121, 10 ** 27) ** 2 <= Fr(1, rho))
    mu = log(Q) / log(rho)
    check("Q^25 <= rho^221, i.e. log Q / log rho = %.5f <= 8.84" % mu, Q ** 25 <= rho ** 221)
    check("max(1, 18 L^2) <= 147", 18 * L ** 2 <= 147)
    lhs = (380 * L ** 2 * Q) ** 25 * 147 ** 221
    check("(380 L^2 Q)^25 * 147^221 <= 10^4350 (prefactor 10^-174; actual 10^%.1f)" % ((log10(lhs.numerator) - log10(lhs.denominator)) / 25),
          lhs <= 10 ** 4350)
    check("gluing at 10^3500: 174 * 20 <= 3500, so 10^174 K^8.84 <= K^8.89 beyond", 174 * 20 <= 3500)
    check("windows: 82 <= 2^7 and 12000 <= 14^4 (exponent-1 windows dominate 1/K^8)",
          82 <= 2 ** 7 and 12000 <= 14 ** 4)
    Qs, rs = Fr(2851, 1000) ** 72 * Fr(RW_WEIGHT ** 2, 10 ** 72), 1 / (Fr(2851, 1000) ** 72 * Fr(121, 10 ** 27) ** 2)
    flog = lambda x: log(x.numerator) - log(x.denominator)
    info("at L = 2.851 the same kernel gives %.4f > 8.84, at L = 2.85 it gives %.4f: 2.85 is needed"
         % (flog(Qs) / flog(rs), mu))
    info("all-height exponent e needs a window to 10^N with N >= 174 / (e - 8.84): "
         + ", ".join("e = %s: N >= %d" % (e, math.ceil(174 / (e - 8.84) - 1e-9)) for e in (8.89, 8.88, 8.86)))
    info("log10 of the certified lower bound on |S log 2 - K log 3| at K = 10^h:")
    info("  h        T13 floor     T14 floor (twoLogFloorSharp)")
    for h in (5, 100, 1000, 3500, 3501, 10 ** 4, 10 ** 6):
        t13 = -log10(82) - h if h <= 105 else (-log10(12000) - h if h <= 3500 else -174 - 8.9 * h)
        t14 = -log10(82) - h if h <= 105 else (-log10(12000) - h if h <= 3500 else -174 - 8.84 * h)
        info("  %-8d %-13.1f %.1f" % (h, t13, t14))


# --------------------------------------------------------------------------------------
# 4. Kummer divisor growth and the exponent 34/5
# --------------------------------------------------------------------------------------

def section_kummer():
    print("\n== 4. Kummer divisor growth 5.94^r and the moving-shift exponent 6.8 ==")
    l2 = (Fr(6931471803, 10 ** 10), Fr(6931471808, 10 ** 10))
    l3 = (Fr(10986122885, 10 ** 10), Fr(10986122888, 10 ** 10))
    l5 = (Fr(16094379123, 10 ** 10), Fr(16094379126, 10 ** 10))
    l7 = (Fr(1945910147, 10 ** 9), Fr(1945910151, 10 ** 9))
    l11 = (Fr(2397895271, 10 ** 9), Fr(2397895274, 10 ** 9))
    check("rational log enclosures used below contain log 2, 3, 5, 7, 11",
          all(lo <= log(p) <= hi for p, (lo, hi) in ((2, l2), (3, l3), (5, l5), (7, l7), (11, l11))), "float")
    stir = 7 * l7[0] - 6 * l2[1] - 5 * l5[1]          # (7r)!(2r)!/((5r)!(4r)!), per r
    rate = stir + (4 + Fr(14, 5)) * B_LO - (Fr(7, 2) + Fr(7, 3)) * A_HI
    target = 3 * l3[1] + l11[1] - l2[0] - 2 * l5[0]    # log(297/50)
    check("growth rate %.6f - 1/128 >= log(297/50) <= %.6f (per r)" % (rate, target),
          rate - Fr(1, 128) >= target)
    const = (Fr(1, 2) * l7[1] + Fr(3, 2) * l2[1] + Fr(1, 2) * l5[1] + Fr(1, 6)   # Stirling
             + 2 * B_HI + 4 * l3[1]                                             # two windows, 9 = 3^2
             + 16 * l2[1] - 2)                                                  # 2 log r <= r/128 + ...
    check("additive loss %.3f <= 27 log 2 = %.3f" % (const, 27 * l2[0]), const <= 27 * l2[0])
    info("divisor base e^%.5f = %.4f (T13: 5.3415 proved as 16/3; exponent 7 needs 5.2966, "
         "6.8 needs %.4f)" % (rate, exp(rate), Fr(121, 4) * QB / A18))
    # exact p-adic check of the divisibility for small r (T13's kummerDivisor, unchanged)
    ok = True
    for r in range(1, 9):
        num = math.factorial(7 * r - 1) * math.factorial(2 * r - 1)
        for (lo, hi) in ((7 * r // 2, 4 * r - 1), (7 * r // 3, (14 * r - 1) // 5)):
            num *= math.lcm(*range(1, hi + 1)) // math.lcm(*range(1, lo + 1))
        den = math.factorial(5 * r) * math.factorial(4 * r)
        G = num // gcd(num, den)
        ok &= Fr(297, 50) ** r <= 2 ** 27 * G
        for (n, b) in ((5 * r - 1, 4 * r), (5 * r, 4 * r - 1)):
            for j in range(n + 1):
                ok &= (math.comb(b + j, j) * math.comb(2 * n - j, n)) % G == 0
    check("kummerDivisor r divides every Q-coefficient of both rows and 5.94^r <= 2^27 G, r <= 8", ok)
    L, u = Fr(297, 50), Fr(121, 4)
    check("u = 121/4 with L = 297/50: u*QB <= L*3^18, u*EB <= L*2^27, (3^18)^5 <= u^29",
          u * QB <= L * A18 and u * EB <= L * B27 and A18 ** 5 <= u ** 29)
    check("(3^18)^4 > u^23 and (3^18)^6 > u^34: 29/5 is the best exponent with denominator <= 6 here",
          all(A18 ** q > u ** p for (p, q) in ((23, 4), (34, 6), (17, 3), (11, 2), (5, 1))))
    check("exponent of 2: 28*5 + (40 + 27)*29 = 2083, exponent of M: 29 + 5 = 34",
          28 * 5 + (40 + 27) * 29 == 2083)
    d_lo, d_hi = Fr(1584962, 10 ** 6), Fr(1584963, 10 ** 6)
    check("delta = log2(3) in (1.584962, 1.584963)", d_lo < log(3) / log(2) < d_hi, "float")
    check("slope delta^2 - (delta - 1) * 5/34 <= 2.4261", d_hi ** 2 - (d_lo - 1) * Fr(5, 34) <= Fr(24261, 10000))
    check("two-circuit constant: delta + (2083/34)(delta - 1) <= 38", d_hi + Fr(2083, 34) * (d_hi - 1) <= 38)
    check("multi-circuit constant: delta (1 + 38 / 1.4261) <= 44", d_hi * (1 + 38 / (Fr(24261, 10000) - 1)) <= 44)
    for J, name in ((8, "T11"), (7, "T13"), (6.8, "T14"), (6, "T11 weak PNT")):
        slope = 1.5849625 ** 2 - 0.5849625 / J
        info("M^%s (%s): slope %.4f, per-circuit base %.5f" % (J, name, slope, slope ** 0.5))


# --------------------------------------------------------------------------------------
# 5. Asymmetric (p:q) rows
# --------------------------------------------------------------------------------------
#
# Rows (n, b) ~ (p r, q r) of the Pade table of (1 - z)^(n+b+1) at z = s/t give
#     T^nu P' - S^nu Q' = E',   1 - z = S/T,  nu = (p + q) r,
# with |Q'| <~ Qb^r, |E'| <~ Eb^r.  A common divisor of growth L^r of the Q-coefficients gives
# the gap exponent 1 + log(3-block) / log u, where for T > S:  u = min(L T^(p+q)/Qb, L S^(p+q)/Eb),
# and for T < S:  u = L T^(p+q) / max(Qb, Eb)  (the coefficient of the larger block is bounded).

def grid_max(f, n=4000):
    best, bx = -1.0, 0.0
    for i in range(n + 1):
        v = f(i / n)
        if v > best:
            best, bx = v, i / n
    a, b = max(0.0, bx - 1 / n), min(1.0, bx + 1 / n)
    g = (5 ** 0.5 - 1) / 2
    c, d = b - g * (b - a), a + g * (b - a)
    for _ in range(100):
        if f(c) > f(d):
            b = d
        else:
            a = c
        c, d = b - g * (b - a), a + g * (b - a)
    return f((a + b) / 2)


def arch(p, q, znum, den):
    z = znum / den
    scale = (2 * p + q) ** (2 * p + q) / (p ** (2 * p) * q ** q)
    mQ = grid_max(lambda u: abs(u ** q * (1 - u) ** p * (1 - u + z * u) ** p))
    mE = grid_max(lambda u: abs(u ** p * (1 - u) ** p * (1 - z * u) ** q))
    return den ** p * scale * mQ, abs(znum) ** (2 * p) * den ** q * scale * mE


def row_exponent(p, q, lam, Qb, Eb, T=9.0, S=8.0, three=9.0):
    L = exp(lam)
    Tb, Sb = T ** (p + q), S ** (p + q)
    u = min(L * Tb / Qb, L * Sb / Eb) if T > S else L * Tb / max(Qb, Eb)
    return float("inf") if u <= 1 else 1 + (p + q) * log(three) / log(u)


def breakpoints(dens):
    s = set()
    for d in dens:
        for k in range(d):
            s.add(Fr(k, d))
    return sorted(s) + [Fr(1)]


def dc_ind(p, q, x):
    """double-carry indicator: floor((2p+q)x) - 2 floor(px) - floor(qx) >= 2."""
    f = lambda c: c * x.numerator // x.denominator
    return 1 if f(2 * p + q) - 2 * f(p) - f(q) >= 2 else 0


def dc_intervals(p, q):
    bp = breakpoints([p, q, 2 * p + q])
    out = []
    for i in range(len(bp) - 1):
        if dc_ind(p, q, (bp[i] + bp[i + 1]) / 2):
            if out and out[-1][1] == bp[i]:
                out[-1][1] = bp[i + 1]
            else:
                out.append([bp[i], bp[i + 1]])
    return out


def pnt_rate(p, q, K=600):
    """integral of the double-carry indicator against dx/x^2 over x = r/l in (0, oo)."""
    tot = 0.0
    for x1, x2 in dc_intervals(p, q):
        x1, x2 = float(x1), float(x2)
        for k in range(K):
            if x1 + k > 0:
                tot += 1 / (x1 + k) - 1 / (x2 + k)
        tot += (x2 - x1) / (K - 0.5 + (x1 + x2) / 2)
    return tot


def window_rate(ivs, a, b, kmax=1):
    """Chebyshev rate of the prime windows r/x2 < l <= r/x1: psi difference >= (b/x1 - a/x2) r."""
    tot, used = 0.0, []
    for k in range(kmax):
        for x1, x2 in ivs:
            y1, y2 = float(x1) + k, float(x2) + k
            if y1 > 0 and b / y1 - a / y2 > 0:
                tot += b / y1 - a / y2
                used.append((x1 + k, x2 + k))
    return tot, used


def best_scheme(p, q, a, b, maxsize):
    """Divisors prod (a_i r)! / prod (b_j r)! times lcm windows, with
    F(x) + W(x) <= double-carry indicator a.e.;  F = sum floor(a_i x) - sum floor(b_j x)."""
    T = 2 * p + q
    bp = breakpoints(range(1, T + 1))
    mids = [(bp[i] + bp[i + 1]) / 2 for i in range(len(bp) - 1)]
    n = len(mids)
    Uv = [dc_ind(p, q, m) for m in mids]
    fl = {c: [c * m.numerator // m.denominator for m in mids] for c in range(1, T + 1)}
    bysum = {}
    for size in range(1, maxsize + 1):
        for ms in itertools.combinations_with_replacement(range(1, T + 1), size):
            bysum.setdefault(sum(ms), []).append(ms)
    best = (window_rate(dc_intervals(p, q), a, b)[0], None, 0.0, None)
    for lst in bysum.values():
        vecs = [(ms, [sum(fl[c][i] for c in ms) for i in range(n)]) for ms in lst]
        for (ma, va) in vecs:
            for (mb, vb) in vecs:
                if set(ma) & set(mb):
                    continue
                if any(va[i] - vb[i] > Uv[i] for i in range(n)):
                    continue
                pure = sum(c * log(c) for c in ma) - sum(c * log(c) for c in mb)
                ivs = []
                for i in range(n):
                    if va[i] - vb[i] < Uv[i]:
                        if ivs and ivs[-1][1] == bp[i]:
                            ivs[-1][1] = bp[i + 1]
                        else:
                            ivs.append([bp[i], bp[i + 1]])
                w, used = window_rate(ivs, a, b)
                if pure + w > best[0] + 1e-12:
                    best = (pure + w, (ma, mb), pure, used)
    return best


def section_rows():
    print("\n== 5. Asymmetric (p:q) Pade rows: is any family better than (5:4)? ==")
    a, b = log(57 / 20), log(1623 / 625)
    Qb, Eb = arch(5, 4, 1, 9)
    check("(5:4) at 1/9: Archimedean bases %.4g <= 76000000, %.4g <= 22800000 (T11 row bounds)"
          % (Qb, Eb), Qb <= QB and Eb <= EB and Qb > 0.99 * QB and Eb > 0.99 * EB, "float")
    pts = [("z=1/9", 1, 9, 9.0, 8.0, 9.0), ("z=-1/8", -1, 8, 8.0, 9.0, 9.0),
           ("z=13/256", 13, 256, 256.0, 243.0, 243.0)]
    table, same = {}, True
    for p in range(1, 13):
        for q in range(1, p + 1):
            if gcd(p, q) != 1:
                continue
            lam = pnt_rate(p, q)
            w = window_rate(dc_intervals(p, q), a, b, 4)[0]
            for (nm, zn, den, T, S, th) in pts:
                qb, eb = arch(p, q, zn, den)
                table[(p, q, nm)] = (row_exponent(p, q, lam, qb, eb, T, S, th),
                                     row_exponent(p, q, w, qb, eb, T, S, th), lam, w)
            e1, e2 = table[(p, q, "z=1/9")][0], table[(p, q, "z=-1/8")][0]
            same &= (e1 == e2 == float("inf")) or abs(e1 - e2) < 2e-3
    check("mirrored point z = -1/8 gives the same exponents as z = 1/9 for all 46 coprime "
          "p:q with q <= p <= 12 (no separate mirrored rows are needed)", same, "float")
    check("z = 13/256 (blocks 3^5 / 2^8) gives no finite exponent for any p:q with q <= p <= 12",
          all(v[0] == float("inf") for k, v in table.items() if k[2] == "z=13/256"), "float")
    info("p:q    PNT rate  PNT-ceiling exponent   window-only effective exponent   (z = 1/9)")
    finite = sorted((v[0], k) for k, v in table.items() if k[2] == "z=1/9" and v[0] < 7.0)
    for e1, (p, q, _) in finite:
        v = table[(p, q, "z=1/9")]
        info("%2d:%-2d   %.4f    %.3f                  %.3f" % (p, q, v[2], e1, v[1]))
    check("window-only effective divisors never reach exponent 7 (best %.3f, at %d:%d)"
          % min((v[1], k[0], k[1]) for k, v in table.items()),
          min(v[1] for v in table.values()) > 7.0, "float")
    e54 = table[(5, 4, "z=1/9")]
    check("(5:4) full double-carry PNT ceiling is %.3f (T11's three-interval PNT divisor: 6)" % e54[0],
          5.4 < e54[0] < 5.5, "float")
    info("factorial-ratio schemes (<= 3 factors a side) + compensated Chebyshev windows, a = log 2.85, "
         "b = log 2.5968:")
    results = {}
    for (p, q) in [(3, 2), (4, 3), (5, 4), (6, 5), (7, 5), (7, 6), (8, 7), (9, 7), (9, 8)]:
        qb, eb = arch(p, q, 1, 9)
        tot, sch, pure, used = best_scheme(p, q, a, b, 3 if 2 * p + q <= 23 else 2)
        e = row_exponent(p, q, tot, qb, eb)
        results[(p, q)] = (e, tot, sch, pure, used)
        info("%d:%d  scheme %-22s pure %.4f  total %.4f  base %.3f  exponent %.3f  windows %s"
             % (p, q, sch or "none (windows only)", pure, tot, exp(tot), e,
                [(str(x1), str(x2)) for x1, x2 in used] if sch else "double-carry intervals"))
    e, tot, sch, pure, used = results[(5, 4)]
    check("(5:4): the search returns T13's kummerDivisor, (7r)!(2r)!/((5r)!(4r)!) with windows "
          "(1/4, 2/7), (5/14, 3/7); rate %.4f, exponent %.3f <= 6.8" % (tot, e),
          sch == ((2, 7), (4, 5)) and [tuple(map(str, w)) for w in used] == [("1/4", "2/7"), ("5/14", "3/7")]
          and abs(tot - 1.7950) < 1e-3 and e <= 6.8, "float")
    check("no other tested p:q family beats (5:4) in this scheme class (next best: %.3f)"
          % min(v[0] for k, v in results.items() if k != (5, 4)),
          all(v[0] > e for k, v in results.items() if k != (5, 4)), "float")
    lim = row_exponent(5, 4, pure + window_rate([[Fr(1, 4), Fr(2, 7)], [Fr(5, 14), Fr(3, 7)]], 1.0, 1.0)[0], Qb, Eb)
    info("(5:4) with the same divisor and a = b = 1 (PNT): exponent %.3f; so sharper Chebyshev constants "
         "can take 6.8 down to at most that" % lim)
    info("simultaneous (3-point) Pade families are not modelled by this search")


# --------------------------------------------------------------------------------------
# 6. Three-variable interpolation determinant
# --------------------------------------------------------------------------------------

def theta2_exact(n, W):
    return sum(max(0, n - math.comb(T + 1, 2)) for T in range(1, W + 1))


def theta2(N, W):       # closed form while (W + 1) W / 2 <= N
    return W * N - W * (W + 1) * (W + 2) / 6.0


def w_star(N):
    return max(int((sqrt(8 * N + 1) - 1) / 2) - 1, 1)


def budget(m, h, la2, K1, K2, L, R1, R2, R3, c):
    """Collatz form of `three_log_collatz_of_zero_estimate`: alpha = (3, e/d, 2), b = (-k, 1, m),
    q = 1/c.  Returns the least admissible W and the resulting bound on -log|Lambda|."""
    kk = m * log(2) / log(3)
    N = float(K1) * K2 * L
    Rad = max(R1 * m + R3 * kk, R2 * m + R3) * c
    row = log(2) + (K1 + K2) * log(Rad) + L * (log(3) + la2) * Rad / m + L * R2 * h
    need = (lgamma(N + 1) + N * row) / log(c)
    Ws = w_star(N)
    if theta2(N, Ws) <= need:
        return None
    lo, hi = 1, Ws
    while lo < hi:
        mid = (lo + hi) // 2
        if theta2(N, mid) > need:
            hi = mid
        else:
            lo = mid + 1
    return lo, lo * log(c) + log(2.0 * L * R3 / m)


def budget_search(m, h, large_grid):
    best = None
    g2 = [2 ** i for i in range(0, 24)]
    g4 = [4 ** i for i in range(0, 34)]
    for c in (2.0, math.e, 4.0, 8.0, 16.0):
        for L in g2:
            for R2 in g4:
                for R in g4:
                    if large_grid:      # threeLogZeroEstimate_of_large_grid: K1 L <= R1 + 1, K2 <= R2 + 1
                        K1, K2 = (R + 1) // L, R2 + 1
                    else:               # column count only: K1 K2 L <= (R1+1)(R2+1)(R3+1)
                        K1 = K2 = int(sqrt((R + 1.0) * (R2 + 1.0) * (R + 1.0) / L))
                    if K1 < 1 or K2 < 1:
                        continue
                    r = budget(m, h, h, K1, K2, L, R, R2, R, c)
                    if r and (best is None or r[1] < best[0]):
                        best = (r[1], r[0], c, L, K1, K2, R, R2)
    return best


def det_decimal(Mx):
    n, det = len(Mx), Decimal(1)
    Mx = [row[:] for row in Mx]
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(Mx[r][i]))
        if Mx[piv][i] == 0:
            return Decimal(0)
        if piv != i:
            Mx[i], Mx[piv] = Mx[piv], Mx[i]
            det = -det
        det *= Mx[i][i]
        for r in range(i + 1, n):
            f = Mx[r][i] / Mx[i][i]
            for cidx in range(i, n):
                Mx[r][cidx] -= f * Mx[i][cidx]
    return det


def det_fraction(Mx):
    n, det = len(Mx), Fr(1)
    Mx = [row[:] for row in Mx]
    for i in range(n):
        piv = next((r for r in range(i, n) if Mx[r][i] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != i:
            Mx[i], Mx[piv] = Mx[piv], Mx[i]
            det = -det
        det *= Mx[i][i]
        for r in range(i + 1, n):
            f = Mx[r][i] / Mx[i][i]
            for cidx in range(i, n):
                Mx[r][cidx] -= f * Mx[i][cidx]
    return det


def section_three():
    print("\n== 6. Three-variable interpolation determinant ==")
    check("bidegrees (a, b) with a + b < T number C(T+1, 2) for T <= 40 (card_bidegree_lt_le is sharp)",
          all(sum(1 for x in range(T) for y in range(T - x)) == math.comb(T + 1, 2) for T in range(41)))
    ok = True
    for n in range(1, 60):
        wts = sorted(x + y for x in range(n + 1) for y in range(n + 1))[:n]   # n cheapest distinct keys
        for W in range(0, 14):
            ok &= sum(min(w, W) for w in wts) == theta2_exact(n, W)
    check("schwarzExponent2 n W = least total weight (capped at W) of n distinct bidegrees, n < 60, W < 14", ok)
    ok = all(abs(theta2(N, W) - theta2_exact(N, W)) < 1e-6 for N in (10, 55, 1000) for W in range(1, w_star(N) + 1))
    N = 10 ** 6
    ratio = theta2_exact(N, w_star(N) + 1) / ((2 * sqrt(2) / 3) * N ** 1.5)
    check("closed form W N - W(W+1)(W+2)/6; at W ~ sqrt(2N), N = 10^6: ratio to (2 sqrt2/3) N^1.5 is %.4f"
          % ratio, ok and 0.99 < ratio <= 1.0, "float")

    # Schwarz bound det_exp_polynomial_two_var_add_error_le on random instances (E = 0), 60 digits
    getcontext().prec = 80
    rnd = random.Random(3)
    worst = Decimal(0)
    for trial in range(40):
        n, W = rnd.choice([(4, 2), (6, 3), (7, 3), (10, 4)])
        q = Decimal(rnd.choice([2, 3, 5])) ** -1
        R = Decimal(rnd.choice([1, 2]))
        aa = [rnd.randrange(0, 3) for _ in range(n)]
        bb = [rnd.randrange(0, 3) for _ in range(n)]
        lam = [Decimal(rnd.randrange(-20, 21)) / 10 for _ in range(n)]
        mu = [Decimal(rnd.randrange(-20, 21)) / 10 for _ in range(n)]
        xs = [Decimal(rnd.randrange(-10 ** 6, 10 ** 6)) / 10 ** 6 * q * R for _ in range(n)]
        ys = [Decimal(rnd.randrange(-10 ** 6, 10 ** 6)) / 10 ** 6 * q * R for _ in range(n)]
        Mx = [[xs[j] ** aa[i] * ys[j] ** bb[i] * (lam[i] * xs[j] + mu[i] * ys[j]).exp()
               for j in range(n)] for i in range(n)]
        bound = Decimal(math.factorial(n)) * q ** theta2_exact(n, W)
        for i in range(n):
            bound *= R ** (aa[i] + bb[i]) * ((abs(lam[i]) + abs(mu[i])) * R).exp()
        d = abs(det_decimal(Mx))
        worst = max(worst, d / bound)
        if d > bound:
            check("Schwarz bound violated on a random instance", False, "float")
    check("two-variable Schwarz bound on 40 random exponential-polynomial determinants "
          "(largest ratio |det| / bound = %.2e)" % worst, worst <= 1, "float")

    # threeLogMatrix: factorisation, integrality and Liouville on an exact example
    p1, d1, p2, d2, p3, d3 = 3, 1, 5, 7, 2, 1
    b1, b2, b3 = -5, 1, 8
    rows = [(k, m_, l) for k in range(2) for m_ in range(2) for l in range(2)]
    Lmax, R1, R2, R3 = 2, 2, 2, 2
    grid = [(r, s, t) for r in range(R1 + 1) for s in range(R2 + 1) for t in range(R3 + 1)]
    Lam = b1 * log(p1 / d1) + b2 * log(p2 / d2) + b3 * log(p3 / d3)
    ok = True
    for (r, s, t) in grid:
        for l in range(3):
            lhs = ((p1 / d1) ** r * (p2 / d2) ** s * (p3 / d3) ** t) ** l
            rhs = exp(l * log(p1 / d1) / b3 * (r * b3 - t * b1) + l * log(p2 / d2) / b3 * (s * b3 - t * b2)) \
                * exp(l * t * Lam / b3)
            ok &= abs(lhs - rhs) <= 1e-9 * lhs
    check("threeLog_factorization on the 27-point grid for alpha = (3, 5/7, 2), b = (-5, 1, 8)", ok, "float")
    entry = lambda row, col: (Fr(col[0] * b3 - col[2] * b1) ** row[0] * Fr(col[1] * b3 - col[2] * b2) ** row[1]
                              * (Fr(p1, d1) ** col[0] * Fr(p2, d2) ** col[1] * Fr(p3, d3) ** col[2]) ** row[2])
    rnd = random.Random(5)
    nonzero, ok = 0, True
    for trial in range(200):
        cols = rnd.sample(grid, len(rows))
        det = det_fraction([[entry(row, col) for col in cols] for row in rows])
        scale = 1
        for (r, s, t) in cols:
            scale *= (d1 ** r * d2 ** s * d3 ** t) ** Lmax
        ok &= (det * scale).denominator == 1
        if det != 0:
            nonzero += 1
            ok &= abs(det) * scale >= 1
            ok &= abs(det) * Fr(d1 ** R1 * d2 ** R2 * d3 ** R3) ** (Lmax * len(rows)) >= 1
    check("Liouville: 200 random 8x8 minors of threeLogMatrix, %d nonzero; det * prod (d^..)^L is an "
          "integer and threeLog_liouville holds" % nonzero, ok and nonzero > 0)
    # the proved zero estimate on a large grid: K1 L <= R1 + 1, K2 <= R2 + 1  (here 2*2 <= 4, 2 <= 2)
    big = [(r, s, 0) for r in range(4) for s in range(2)]
    rank_rows = [[entry(row, col) for col in big] for row in rows]
    check("threeLogZeroEstimate_of_large_grid, smallest case K1 = K2 = L = 2, R1 = 3, R2 = 1: the 8 "
          "monomials are independent on the slice t = 0", det_fraction(rank_rows) != 0)

    # parameter budget
    info("budget of three_log_collatz_of_zero_estimate, Lambda = m log 2 + log(e/d) - k log 3, "
         "h = log max(d, e):")
    none_large = all(budget_search(m, h, True) is None for (m, h) in ((1e6, 1.0), (1e12, 44.4), (1e30, 44.4)))
    check("with the proved large-grid zero estimate (K1 L <= R1 + 1) the budget is never met on the "
          "search grid: the unconditional estimate cannot feed the analytic side", none_large, "float")
    info("with a zero estimate at the column-count limit K1 K2 L <= (R1+1)(R2+1)(R3+1) (the T15 target):")
    info("  m        h      -log|Lambda| <=   W          q     L       K1=K2      R1=R3      R2        "
         "T14 unconditional (6/7) m log 2")
    feasible, cross = True, None
    for (m, h) in ((1e6, 44.4), (1e12, 44.4), (1e20, 44.4), (1e24, 44.4), (1e30, 44.4), (1e30, 1.0), (1e60, 100.0)):
        bst = budget_search(m, h, False)
        feasible &= bst is not None
        unc = 6 * m * log(2) / 7
        if bst:
            info("  %-8.0e %-6.1f %-17.3e %-10.2e 1/%-3.1f %-7d %-10.2e %-10.2e %-9.2e %.3e%s"
                 % (m, h, bst[0], bst[1], bst[2], bst[3], bst[4], bst[6], bst[7], unc,
                    "   <- conditional bound wins" if bst[0] < unc else ""))
            if h == 44.4 and bst[0] < unc and cross is None:
                cross = m
    check("the budget is satisfiable at the column-count limit for every sample (m, h); it beats the "
          "unconditional exponent-6.8 bound from m ~ %.0e on (h = 44.4)" % (cross or 0),
          feasible and cross is not None, "float")


def main():
    with open(LEAN, encoding="utf-8") as f:
        src = f.read()
    section_shift()
    gaps = section_sylvester(src)
    section_exponents()
    section_kummer()
    section_rows()
    section_three()
    if "--emit" in sys.argv:
        print("\nlcmGapsSharp:", gaps)
    n_exact = sum(1 for _ in OK)
    print("\nAll %d checks passed." % n_exact)
    print("Headline: max(3^k d, 2^m e) <= 2^400 M^7 and max(...)^5 <= 2^2083 M^34 (both signs, zero PNT);")
    print("          2.5968^n <= lcm(1..n) <= 2.85^n (n >= 223 / all n);")
    print("          |S log 2 - K log 3| >= 10^-174 / K^8.84 and >= log(4/3) / K^8.89 for all K >= 1;")
    print("          three-log lower bound conditional on ThreeLogZeroEstimate only.")


if __name__ == "__main__":
    main()
