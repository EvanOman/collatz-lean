#!/usr/bin/env python3
"""Exact certificates for Theory Track T13 (Collatz/Theory/EffectiveLinearFormsAndPade.lean).

Pure standard library, exact integer / rational arithmetic, well under 1 GiB of RAM.

    python3 scripts/theory_t13.py            verify every numeric certificate used by the Lean file
    python3 scripts/theory_t13.py --search   also re-run the Kummer-scheme search (pure schemes)
    python3 scripts/theory_t13.py --emit     print the certificate data (CF words, LCM gaps)

Sections
  1. kernel logarithm engine (`serLoop`) and the enclosures of log 2, log 3, log 2.86, log 2.588
  2. continued-fraction window certificates (`cfCheck`) for K <= 10^105 and K <= 10^3500
  3. unit-constant Sylvester-30030 bounds: base range n < 101000 and the induction margins
  4. degree-72 kernel exponent at L = 2.86, constants, and the exponent / prefactor Pareto table
  5. tailored Chebyshev scheme for the (5:4) Kummer divisor, growth rate, moving-shift exponents
"""
import math
import os
import re
import sys
from fractions import Fraction as Fr
from math import gcd, log, log10

sys.set_int_max_str_digits(10 ** 7)

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "Collatz", "Theory", "EffectiveLinearFormsAndPade.lean")
OK = []


def check(name, cond):
    print("  [%s] %s" % ("ok" if cond else "FAIL", name))
    if not cond:
        raise SystemExit("certificate failed: " + name)
    OK.append(name)


# --------------------------------------------------------------------------------------
# 1. The kernel logarithm engine, mirrored exactly
# --------------------------------------------------------------------------------------

def ser_loop(a, b, n, D):
    """Mirror of `serLoop a b n 0 (10^D) (10^D) 0 0`: returns (slo, shi, thi)."""
    T = 10 ** D
    tlo = thi = T
    slo = shi = 0
    for i in range(n):
        tlo = tlo * a // b
        thi = (thi * a + (b - 1)) // b
        slo += tlo // (i + 1)
        shi += (thi + i) // (i + 1)
        assert tlo <= thi and slo <= shi
    return slo, shi, thi


def log_series(a, b, n, D):
    """Mirror of (`logSeriesLo`, `logSeriesHi`): integer enclosure of 10^D * (-log(1 - a/b))."""
    slo, shi, thi = ser_loop(a, b, n, D)
    tail = thi * a // (b - a) + 1
    return max(slo - tail, 0), shi + tail


def log23(D, n1, n2):
    """Mirror of log2Lo/log2Hi/log3Lo/log3Hi via log(9/8), log(256/243)."""
    alo, ahi = log_series(1, 9, n1, D)
    blo, bhi = log_series(13, 256, n2, D)
    return 5 * alo + 2 * blo, 5 * ahi + 2 * bhi, 8 * alo + 3 * blo, 8 * ahi + 3 * bhi


def atanh_inv(q, D):
    """Independent evaluation: floor-ish 10^(D+30) * atanh(1/q)."""
    T = 10 ** (D + 30)
    s, t, k, q2 = 0, T // q, 0, q * q
    while t:
        s += t // (2 * k + 1)
        t //= q2
        k += 1
    return s


def independent_logs(D):
    l2 = 2 * atanh_inv(3, D)
    l3 = l2 + 2 * atanh_inv(5, D)
    return l2, l3  # scaled by 10^(D+30), error < 10^6 units


def section_logs():
    print("\n== 1. Kernel logarithm engine ==")
    for (a, b, lo_claim, hi_claim, val) in [
            (93, 143, 1050821598, 1050821672, log(143 / 50)),
            (397, 647, 950885354, 950885426, log(647 / 250))]:
        lo, hi = log_series(a, b, 60, 9)
        check("log(%d/%d) in [%d, %d] / 10^9 (60 terms, D = 9)" % (b, b - a, lo_claim, hi_claim),
              lo_claim <= lo and hi <= hi_claim and lo / 1e9 <= val <= hi / 1e9)
    D = 60
    u_lo, u_hi, v_lo, v_hi = log23(D, 70, 52)
    l2, l3 = independent_logs(D)
    check("log 2, log 3 enclosures agree with an independent atanh evaluation (60 digits)",
          u_lo * 10 ** 30 <= l2 <= u_hi * 10 ** 30 and v_lo * 10 ** 30 <= l3 <= v_hi * 10 ** 30)


# --------------------------------------------------------------------------------------
# 2. Continued-fraction windows
# --------------------------------------------------------------------------------------

def cf_partial_quotients(N):
    """Partial quotients of log 3 / log 2 until the denominator exceeds 10^N (independent)."""
    D = 2 * N + 80
    l2, l3 = independent_logs(D)
    e = 10 ** 12
    lo, hi = (l3 - e, l2 + e), (l3 + e, l2 - e)
    out = []
    q0, q1 = 1, 0
    while True:
        a1, a2 = lo[0] // lo[1], hi[0] // hi[1]
        assert a1 == a2, "precision exhausted"
        a = a1
        q0, q1 = q1, a * q1 + q0
        out.append(a)
        if q1 > 10 ** N:
            return out
        lo, hi = (hi[1], hi[0] - a * hi[1]), (lo[1], lo[0] - a * lo[1])


def word_of(pqs, B):
    w = 0
    for a in reversed(pqs):
        assert a < B
        w = w * B + a
    return w


def cf_check(c, D, n1, n2, B, Kmax, fuel, w):
    """Mirror of `cfCheck`.  Returns (ok, normalised constants, final denominator)."""
    T = 10 ** D
    u_lo, u_hi, v_lo, v_hi = log23(D, n1, n2)
    m0lo, m0hi = max(v_lo - u_hi, 0), max(v_hi - u_lo, 0)
    m1lo, m1hi = max(2 * u_lo - v_hi, 0), max(2 * u_hi - v_lo, 0)
    if not T <= c * 1 * m1lo:
        return False, [], 1
    need = [(-(-T // m1lo), 1)]
    q0, q1 = 1, 1
    for _ in range(fuel):
        a = w % B
        w //= B
        q2 = a * q1 + q0
        m2lo = max(m0lo - a * m1hi, 0)
        m2hi = max(m0hi - a * m1lo, 0)
        if not T <= c * q2 * m2lo:
            return False, need, q2
        need.append((-(-T // (q2 * m2lo)), q2))
        q0, q1, m0lo, m0hi, m1lo, m1hi = q1, q2, m1lo, m1hi, m2lo, m2hi
    return Kmax < q1, need, q1


def lean_source():
    with open(LEAN) as f:
        return f.read()


def section_cf(src):
    print("\n== 2. Continued-fraction windows for log 3 / log 2 ==")
    words = {}
    for name in ("cfWordSmall", "cfWordLarge"):
        m = re.search(r"private noncomputable def %s : ℕ :=\s*(\d+)" % name, src)
        words[name] = int(m.group(1))
    calls = re.findall(r"cfCheck (\d+) (\d+) (\d+) (\d+) (\d+) \(10 \^ (\d+)\) (\d+) (cfWord\w+)", src)
    check("found both cfCheck certificates in the Lean file", len(calls) == 2)
    results = {}
    for (c, D, n1, n2, B, N, fuel, wname) in calls:
        c, D, n1, n2, B, N, fuel = map(int, (c, D, n1, n2, B, N, fuel))
        pqs = cf_partial_quotients(N)
        rest = pqs[2:]  # the chain starts from the convergents 1/1 and 2/1
        check("%s: %d partial quotients match an independent expansion (max %d)"
              % (wname, len(rest), max(rest)), len(rest) == fuel and word_of(rest, B) == words[wname])
        ok, need, qlast = cf_check(c, D, n1, n2, B, 10 ** N, fuel, words[wname])
        worst = max(x for x, _ in need)
        check("cfCheck %d ... (10^%d) passes; minimal admissible constant is %d"
              % (c, N, worst), ok and worst <= c)
        check("final convergent denominator has %d digits (> 10^%d)" % (len(str(qlast)), N),
              qlast > 10 ** N)
        results[N] = (c, worst, need)
    # record constants along the long chain
    c, worst, need = results[3500]
    rec, run = [], 0
    for x, q in need:
        if x > run:
            run = x
            rec.append((x, len(str(q))))
    print("       running maxima of ceil(1 / (q |q log3 - p log2|)) (value, digits of q):")
    print("       " + ", ".join("%d@%d" % r for r in rec))
    return results


# --------------------------------------------------------------------------------------
# 3. Unit-constant Sylvester-30030
# --------------------------------------------------------------------------------------

POS = [1, 6, 10, 14, 105]
NEG = [2, 3, 5, 7, 11, 13, 385, 1001]
UPS_GT = [17, 19, 23, 29, 41, 47, 59, 67, 79, 107, 210, 289, 419, 521, 629, 839]
DOWNS_G = [15, 21, 22, 26, 35, 45, 52, 65, 66, 78, 135, 275, 385, 418, 585, 795, 936, 1000]
UPS_HT = [17, 19, 29, 31, 43, 61, 73, 103, 229, 271, 323, 439, 493, 571, 1000]
DOWNS_H = [15, 21, 26, 33, 44, 63, 75, 242, 285, 385, 440, 494]
N0 = 101000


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
    assert N <= len(base) - 1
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
    print("\n== 3. Unit-constant Sylvester-30030: 2.588^n <= lcm(1..n) <= 2.86^n ==")
    ua, ub, la, lb = 143, 50, 647, 250
    m = re.search(r"private noncomputable def lcmGaps : List ℕ :=\s*\[([\d,\s]+)\]", src)
    gaps = [int(x) for x in m.group(1).replace("\n", " ").split(",")]
    top = 300 + sum(gaps)
    check("checkpoint gaps cover [300, %d) with %d >= %d" % (top, top, N0), top >= N0)
    base = prime_power_base(top + 5)
    check("gap list equals the greedy design", gaps == design_gaps(base, 300, N0, ua, ub, la, lb))
    # dense range n < 300 (mirror of lcmTinyCheck)
    l, ok = 1, True
    for n in range(300):
        if n > 0:
            l *= base[n]
        ok &= ub ** n * l <= ua ** n and la ** n <= 8 * lb ** n * l
        ok &= n < 101 or la ** n <= lb ** n * l
    check("dense check n < 300: 50^n L <= 143^n, 647^n <= 8*250^n L, and unit from n = 101", ok)
    # checkpoints (mirror of lcmCheckpointCheck), exact big integers
    n, ok = 300, True
    l = 1
    for k in range(2, 301):
        l *= base[k]
    for d in gaps:
        l2 = l
        for k in range(n + 1, n + d + 1):
            l2 *= base[k]
        ok &= ub ** n * l2 <= ua ** n and la ** (n + d) <= lb ** (n + d) * l
        n, l = n + d, l2
    check("all %d checkpoints hold exactly (lcm(1..%d) has %d digits)" % (len(gaps), n, len(str(l))), ok)
    # induction margins with the Lean rationals
    C_lo, C_hi = Fr(98859889, 100000000), Fr(49429947, 50000000)
    s1_hi, s2_lo = Fr(16632601, 50000000), Fr(118856, 390625)
    s3_lo, s4_hi = Fr(6237983, 25000000), Fr(259463, 1000000)
    sig = lambda xs: sum(Fr(1, s) for s in xs)
    C = sum(log(d) / d for d in NEG) - sum(log(d) / d for d in POS)
    check("T12's rational enclosures: sigma(downsG) <= s1, s2 <= sigma(upsGt), s3 <= sigma(downsH), "
          "sigma(upsHt) <= s4, C in [C_lo, C_hi]",
          sig(DOWNS_G) <= s1_hi and s2_lo <= sig(UPS_GT) and s3_lo <= sig(DOWNS_H)
          and sig(UPS_HT) <= s4_hi and C_lo <= C <= C_hi)
    a_lo, a_hi = Fr(1050821598, 10 ** 9), Fr(1050821672, 10 ** 9)
    b_lo, b_hi = Fr(950885354, 10 ** 9), Fr(950885426, 10 ** 9)
    env = lambda n: Fr(n + 1, 131072) + Fr(117836, 10000)   # logEnv n <= (n+1)/2^17 + 17 log 2
    check("17 log 2 <= 11.7836", 17 * 0.6931471808 <= 11.7836)

    def upper_ok(n):  # worst case over the enclosures: a = a_lo, b = b_lo
        return (C_hi * n + 13 * env(n) + a_lo * n * s1_hi - (b_lo * n * s2_lo - 16 * b_lo)
                <= a_lo * n)

    def lower_ok(n):  # worst case: a = a_hi, b = b_hi
        return (b_hi * n <= C_lo * n - 13 * env(n) + (b_hi * n * s3_lo - 12 * b_hi)
                - a_hi * n * s4_hi)

    check("induction step closes at n = %d (and the slopes are positive)" % N0,
          upper_ok(N0) and lower_ok(N0) and upper_ok(10 ** 9) and lower_ok(10 ** 9))
    slack_u = a_lo * (1 - s1_hi) + b_lo * s2_lo - C_hi - Fr(13, 131072)
    slack_l = C_lo - b_hi * (1 - s3_lo) - a_hi * s4_hi - Fr(13, 131072)
    check("per-n slack: upper %.6f, lower %.6f (both > 0)" % (slack_u, slack_l),
          slack_u > 0 and slack_l > 0)
    check("every profile step s satisfies 2 <= s <= 1000, so n/s >= 101 for n >= %d" % N0,
          all(2 <= s <= 1000 for s in UPS_GT + DOWNS_G + UPS_HT + DOWNS_H) and N0 // 1000 >= 101)
    fx_a = fx_b = 1.0
    s1, s2, s3, s4 = map(float, (sig(DOWNS_G), sig(UPS_GT), sig(DOWNS_H), sig(UPS_HT)))
    for _ in range(200):
        fx_a, fx_b = C + fx_a * s1 - fx_b * s2, C + fx_b * s3 - fx_a * s4
    print("       fixed point of the profile pair: %.4f / %.4f; proved with unit constants: "
          "2.8600 / 2.5880" % (math.exp(fx_a), math.exp(fx_b)))
    return gaps


# --------------------------------------------------------------------------------------
# 4. Kernel exponent and the Pareto table
# --------------------------------------------------------------------------------------

RW_WEIGHT = 18 ** 14 * 19 ** 23 * 20 ** 5 * 62 ** 3 * 21 * 22 ** 26


def section_exponents():
    print("\n== 4. Degree-72 kernel at L = 2.86 and the exponent / prefactor frontier ==")
    L = Fr(143, 50)
    Q, rho = 1106 * 10 ** 148, 9464 * 10 ** 13
    check("L^72 W^2 / 10^72 <= Q = 1106e148", L ** 72 * Fr(RW_WEIGHT ** 2, 10 ** 72) <= Q)
    check("L^72 (121/10^27)^2 <= 1/rho, rho = 9464e13", L ** 72 * Fr(121, 10 ** 27) ** 2 <= Fr(1, rho))
    mu = log(Q) / log(rho)
    check("Q^10 <= rho^89, i.e. log Q / log rho = %.4f <= 8.9" % mu, Q ** 10 <= rho ** 89)
    check("max(1, 18 L^2) <= 148", 18 * L ** 2 <= 148)
    check("(380 L^2 Q)^10 * 148^89 <= 10^1740  (prefactor 10^-174)",
          (380 * L ** 2 * Q) ** 10 * 148 ** 89 <= 10 ** 1740)
    check("window to asymptotic: 174 <= 3500/20 (K^(1/20) >= 10^174 beyond 10^3500)", 174 * 20 <= 3500)
    check("82 <= 2^7 and 12000 <= 14^4 (window bounds dominate 1/K^8)", 82 <= 2 ** 7 and 12000 <= 14 ** 4)
    Bb = Fr(154812, 100000)
    check("closing inequality at X = 2^71: holds for m = 82, fails for m = 83",
          82 * (Bb ** 82 * 71) < Fr(2 ** 71, 82) and not 83 * (Bb ** 83 * 71) < Fr(2 ** 71, 82))
    check("heights in that closing argument stay below 10^18", Bb ** 82 * 71 < 10 ** 18)

    print("       all-height exponent e needs a window to 10^N with N >= 174 / (e - 8.9):")
    for e in (10, 9.5, 9, 8.95, 8.92):
        print("         e = %-5s N >= %d" % (e, math.ceil(174 / (e - 8.9))))

    print("       log10 of the certified lower bound on |S log 2 - K log 3| at height K = 10^h:")
    print("         h      T11 K^-11   T12 10^-176 K^-9.2   T12 e^-3e12 K^-8.84   T13 floor")
    for h in (5, 10, 20, 30, 100, 1000, 3500, 10000):
        t11 = log10(log(4 / 3)) - 11 * h
        t12a = -176 - 9.2 * h
        t12b = -3e12 / log(10) - 8.84 * h
        if h <= 105:
            t13 = -log10(82) - h
        elif h <= 3500:
            t13 = -log10(12000) - h
        else:
            t13 = -174 - 8.9 * h
        print("         %-6d %-11.1f %-20.1f %-21.4g %.1f" % (h, t11, t12a, t12b, t13))


# --------------------------------------------------------------------------------------
# 5. Tailored Chebyshev scheme for the (5:4) Kummer divisor
# --------------------------------------------------------------------------------------

def dc(n, b, q):
    return 2 * (n // q) + b // q + 2 <= (2 * n + b + 1) // q


def section_kummer(search):
    print("\n== 5. Tailored Chebyshev scheme for the (5:4) Kummer divisor ==")

    def table(a, d):
        lhs = a // 20 + a // 70 + (35 <= a and a + d < 40) + (50 <= a and a + d < 60)
        A = a + d
        return lhs <= A // 28 + A // 35 + (2 * (A // 28) + A // 35 + 2 <= a // 10)

    check("280-case table (kummer_table)", all(table(a, d) for a in range(140) for d in range(2)))
    ok = True
    for r in range(1, 161):
        for q in range(1, 15 * r + 2):
            lhs = ((7 * r - 1) // q + (2 * r - 1) // q + (7 * r // 2 < q <= 4 * r - 1)
                   + (7 * r // 3 < q <= (14 * r - 1) // 5))
            base = 5 * r // q + 4 * r // q
            for (n, b) in ((5 * r - 1, 4 * r), (5 * r, 4 * r - 1)):
                ok &= lhs <= base + dc(n, b, q)
    check("direct check of the pointwise inequality for both rows, r <= 160, all q", ok)

    # exact p-adic check of the divisibility for small r
    ok = True
    for r in range(1, 13):
        num = math.factorial(7 * r - 1) * math.factorial(2 * r - 1)
        for (lo, hi) in ((7 * r // 2, 4 * r - 1), (7 * r // 3, (14 * r - 1) // 5)):
            num *= math.lcm(*range(1, hi + 1)) // math.lcm(*range(1, lo + 1))
        den = math.factorial(5 * r) * math.factorial(4 * r)
        G = num // gcd(num, den)
        for (n, b) in ((5 * r - 1, 4 * r), (5 * r, 4 * r - 1)):
            for j in range(n + 1):
                ok &= (math.comb(b + j, j) * math.comb(2 * n - j, n)) % G == 0
    check("kummerDivisor r divides every Q-coefficient of both rows, r <= 12 (exact)", ok)

    # growth: exact rational enclosure of the linear rate
    l2 = (Fr(6931471803, 10 ** 10), Fr(6931471808, 10 ** 10))
    l3 = (Fr(10986122885, 10 ** 10), Fr(10986122888, 10 ** 10))
    l5 = (Fr(16094379123, 10 ** 10), Fr(16094379126, 10 ** 10))
    l7 = (Fr(1945910147, 10 ** 9), Fr(1945910151, 10 ** 9))
    a_hi, b_lo, b_hi = Fr(1050821672, 10 ** 9), Fr(950885354, 10 ** 9), Fr(950885426, 10 ** 9)
    c0 = 7 * l7[0] - 6 * l2[1] - 5 * l5[1]                      # Stirling rate of the factorials
    rate = c0 + (4 + Fr(14, 5)) * b_lo - (Fr(7, 2) + Fr(7, 3)) * a_hi
    target = 4 * l2[1] - l3[0]                                   # log(16/3)
    check("growth rate %.5f - 1/16 >= log(16/3) = %.5f (per r)" % (rate, target),
          rate - Fr(1, 16) >= target)
    const = (Fr(1, 2) * l7[1] + Fr(3, 2) * l2[1] + Fr(1, 2) * l5[1] + Fr(1, 6)   # Stirling
             + 2 * b_hi + 6 * l2[1]                                             # windows
             + 10 * l2[1] - 2)                                                  # 2 log r tangent
    check("additive loss %.3f <= 22 log 2 = %.3f" % (const, 22 * l2[0]), const <= 22 * l2[0])
    print("       divisor base: e^%.4f = %.4f (T11 effective 3.325, T12 4.18 with e^(2e11); "
          "M^7 needs 5.2966, M^6 needs 10.24)" % (rate, math.exp(rate)))
    L, u = Fr(16, 3), 27
    check("u = 27: u*76000000 <= L*387420489, u*22800000 <= L*134217728, 387420489 <= u^6",
          u * 76000000 <= L * 387420489 and u * 22800000 <= L * 134217728 and 387420489 <= u ** 6)
    check("exponent of 2: 27 + (40 + 22) * 6 = 399", 27 + (40 + 22) * 6 == 399)
    d_lo, d_hi = Fr(1584962, 10 ** 6), Fr(1584963, 10 ** 6)
    check("slope delta^2 - (delta - 1)/7 <= 2.4286 and delta + 57 (delta - 1) <= 35",
          d_hi ** 2 - (d_lo - 1) / 7 <= Fr(24286, 10000) and d_hi + 57 * (d_hi - 1) <= 35)
    check("delta (1 + 35 / 1.4286) <= 41", d_hi * (1 + 35 / (Fr(24286, 10000) - 1)) <= 41)
    for J, name in ((8, "T11 effective"), (7, "T13 effective"), (6, "T11 weak PNT")):
        slope = 1.5849625 ** 2 - 0.5849625 / J
        print("       M^%d (%s): slope %.4f, per-circuit base %.5f" % (J, name, slope, slope ** 0.5))
    if search:
        search_pure_schemes()


def search_pure_schemes():
    """Exhaustive search over floor combinations F = sum eps_d floor(a/d) with period Per | 140 P
    and F <= 1_U pointwise (U = double-carry set).  The reflection identity F(x) + F(1-x) = -sum eps
    forces sum eps = 0 and leaves exactly two schemes: zero and (7r)!(2r)!/((5r)!(4r)!)."""
    print("\n== Kummer-scheme search (pure schemes, F <= double-carry indicator) ==")
    sys.setrecursionlimit(100000)

    def mobius(n):
        r, p = 1, 2
        while p * p <= n:
            if n % p == 0:
                n //= p
                if n % p == 0:
                    return 0
                r = -r
            p += 1
        return -r if n > 1 else r

    for P in (1, 2, 3, 4, 6):
        Np, Per = 140, 140 * P
        in_u = lambda a: ((a % Np) // 10) - 2 * ((a % Np) // 28) - ((a % Np) // 35) == 2
        hi = [1 if in_u(a) else 0 for a in range(Per)]
        lo = [-1 if in_u(Per - 1 - a) else 0 for a in range(Per)]
        gc = [gcd(a, Per) for a in range(Per)]
        sols, g = [], {}

        def dfs(a, F):
            while a < Per:
                e = gc[a]
                if e in g:
                    F += g[e]
                    if F < lo[a] or F > hi[a]:
                        return
                    a += 1
                    continue
                break
            if a >= Per:
                if F == 0:
                    sols.append(dict(g))
                return
            for val in range(hi[a] - F, lo[a] - F - 1, -1):
                g[gc[a]] = val
                dfs(a, F)
                del g[gc[a]]

        dfs(1, 0)
        best = None
        for gg in sols:
            eps = {}
            for d in range(1, Per + 1):
                if Per % d == 0:
                    s = sum(mobius(d // x) * gg.get(x, 0) for x in range(1, d + 1) if d % x == 0)
                    if s:
                        eps[d] = s
            S = -Np * sum(v * log(d) / d for d, v in eps.items())
            if best is None or S > best[0]:
                best = (S, eps)
        print("       period %4d: %d feasible scheme(s); best rate %.5f with eps = %s"
              % (Per, len(sols), best[0], dict(sorted(best[1].items()))))
    check("pure-scheme rate 7 log 7 + 2 log 2 - 5 log 5 - 4 log 4 = 1.41530",
          abs(7 * log(7) + 2 * log(2) - 5 * log(5) - 4 * log(4) - 1.41530) < 1e-5)


def emit(src):
    print("\n== Certificate data ==")
    for N, c in ((105, 82), (3500, 12000)):
        pqs = cf_partial_quotients(N)[2:]
        D = 2 * N + 20
        n1, n2 = int((D + 5) / 0.9542) + 2, int((D + 5) / 1.2943) + 2
        w = word_of(pqs, 10 ** 5)
        ok, need, _ = cf_check(c, D, n1, n2, 10 ** 5, 10 ** N, len(pqs), w)
        print("cfCheck %d %d %d %d 100000 (10 ^ %d) %d  -- ok=%s" % (c, D, n1, n2, N, len(pqs), ok))
        print("word:", w)
    base = prime_power_base(N0 + 20)
    print("lcmGaps:", design_gaps(base, 300, N0, 143, 50, 647, 250))


def main():
    src = lean_source()
    section_logs()
    section_cf(src)
    section_sylvester(src)
    section_exponents()
    section_kummer("--search" in sys.argv)
    if "--emit" in sys.argv:
        emit(src)
    print("\nAll %d exact certificates verified." % len(OK))
    print("Headline: |S log 2 - K log 3| >= log(4/3) / K^8.95 for all K >= 1 (zero PNT);")
    print("          >= 1/(82 K) for K <= 10^105, >= 1/(12000 K) for K <= 10^3500, "
          ">= 10^-174 / K^8.9 always;")
    print("          lcm(1..n) <= 2.86^n; moving shift t <= 2^399 M^7 (per-circuit base 1.55840).")


if __name__ == "__main__":
    main()
