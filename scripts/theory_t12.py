#!/usr/bin/env python3
"""Theory Track T12 -- exact certificates for
`Collatz/Theory/RhinWuTwoLogAndHermitePade.lean`.

Everything that the Lean file relies on numerically is re-verified here in exact
integer / rational arithmetic (`fractions.Fraction`); floats are used only for
human-readable summaries.  Pure standard library, memory far below 1 GiB.

Sections
  1. Sylvester-30030 scheme: floor function range, minorant/majorant step profiles,
     period-210 tail certificates, Stirling constant enclosure, coupled iteration chain.
  2. Degree-72 Rhin-type kernel: endpoint rescalings, alternation, radius-10 weight,
     2001-cell sup-norm certificate, exact first approximant sanity check.
  3. Exponent bookkeeping (Q, rho) for the effective / T11-LCM / Weak-PNT measures.
  4. Kummer-Lucas (Frobenius) prime cancellation: exact criterion test + the proof that
     the cancellation set is empty for the balanced kernels.
  5. Moving-shift Pade (5:4): what the Sylvester-30030 bounds give and why `M^7` fails.

Run:  python3 scripts/theory_t12.py            (about 2 s, < 20 MB)
      python3 scripts/theory_t12.py --design   (also re-derives the step profiles by DP)
"""
from fractions import Fraction as Fr
from math import gcd, floor, ceil, log, exp, comb
import sys

OK = []


def check(name, cond):
    OK.append((name, bool(cond)))
    print(("  [ok]   " if cond else "  [FAIL] ") + name)
    if not cond:
        raise SystemExit("certificate failed: " + name)


# --------------------------------------------------------------------------------------
# exact logarithm enclosures (atanh series with explicit tail)
# --------------------------------------------------------------------------------------

def atanh_enclosure(x, terms):
    """Rational enclosure of atanh(x) = sum x^(2k+1)/(2k+1), 0 < x < 1."""
    s = Fr(0)
    for k in range(terms):
        s += x ** (2 * k + 1) / (2 * k + 1)
    tail = x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return s, s + tail


def log_enclosures(terms=40):
    """Rational enclosures of log p for p in {2,3,5,7,11,13}."""
    def a(q):
        return atanh_enclosure(Fr(1, q), terms)
    l2 = tuple(2 * t for t in a(3))                       # log 2 = 2 atanh(1/3)
    t5 = a(5)
    l3 = (l2[0] + 2 * t5[0], l2[1] + 2 * t5[1])          # log 3 = log 2 + 2 atanh(1/5)
    t9 = a(9)
    l5 = (2 * l2[0] + 2 * t9[0], 2 * l2[1] + 2 * t9[1])  # log 5 = 2 log 2 + 2 atanh(1/9)
    t15 = a(15)
    l7 = (3 * l2[0] - 2 * t15[1], 3 * l2[1] - 2 * t15[0])  # log 7 = 3 log 2 - 2 atanh(1/15)
    t23 = a(23)
    l11 = (2 * l2[0] + l3[0] - 2 * t23[1], 2 * l2[1] + l3[1] - 2 * t23[0])
    t25 = a(25)
    l13 = (2 * l2[0] + l3[0] + 2 * t25[0], 2 * l2[1] + l3[1] + 2 * t25[1])
    return {2: l2, 3: l3, 5: l5, 7: l7, 11: l11, 13: l13}


def log_rational(q, logs):
    """Enclosure of log(q) for a {2,3,5,7,11,13}-smooth positive rational q."""
    lo = hi = Fr(0)
    for sign, n in ((1, q.numerator), (-1, q.denominator)):
        for p in (2, 3, 5, 7, 11, 13):
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            if sign > 0:
                lo += e * logs[p][0]; hi += e * logs[p][1]
            else:
                lo -= e * logs[p][1]; hi -= e * logs[p][0]
        assert n == 1, "not 13-smooth"
    return lo, hi


# --------------------------------------------------------------------------------------
# 1. Sylvester-30030
# --------------------------------------------------------------------------------------
POS = [1, 6, 10, 14, 105]
NEG = [2, 3, 5, 7, 11, 13, 385, 1001]
UPS_G = [1, 17, 19, 23, 29, 41, 47, 59, 67, 79, 107, 210, 289, 419, 521, 629, 839]
DOWNS_G = [15, 21, 22, 26, 35, 45, 52, 65, 66, 78, 135, 275, 385, 418, 585, 795, 936, 1000]
UPS_H = [1, 17, 19, 29, 31, 43, 61, 73, 103, 229, 271, 323, 439, 493, 571, 1000]
DOWNS_H = [15, 21, 26, 33, 44, 63, 75, 242, 285, 385, 440, 494]


def F(k):
    return sum(k // d for d in POS) - sum(k // d for d in NEG)


def step(l, k):
    return sum(1 for s in l if s <= k)


def section_sylvester():
    print("\n== 1. Sylvester-30030 Chebyshev bounds ==")
    check("scheme identity  sum_pos 1/d = sum_neg 1/d",
          sum(Fr(1, d) for d in POS) == sum(Fr(1, d) for d in NEG))
    period = 30030
    vals = [F(k) for k in range(period)]
    check("period 30030 and range -1 <= F <= 4 (brute force, script only)",
          all(F(k + period) == F(k) for k in range(0, 2 * period, 97))
          and min(vals) == -1 and max(vals) == 4)
    # period-210 certificates used by Lean (`sylv_tail_lower`, `sylv_tail_upper`)
    c1 = all(36 * r + 210 * (r // 2 + r // 3 + r // 5 + r // 7)
             <= 210 * (r + r // 6 + r // 10 + r // 14 + r // 105) + 348 for r in range(210))
    c2 = all(210 * (r + r // 6 + r // 10 + r // 14 + r // 105)
             <= 36 * r + 210 * (r // 2 + r // 3 + r // 5 + r // 7) + 174 for r in range(210))
    check("period-210 residue certificates (348 / 174)", c1 and c2)
    # the linear-arithmetic step: 30030*(F+2) > 0 and 30030*(5-F) > 0
    check("tail arithmetic: 143*348 < 2*30030 and 143*174 + 114972 < 5*30030",
          143 * 348 < 2 * 30030 and 143 * 174 + (2730 * 10 + 2310 * 12 + 78 * 384 + 30 * 1000) < 5 * 30030
          and Fr(1, 11) + Fr(1, 13) + Fr(1, 385) + Fr(1, 1001) == Fr(36, 210))
    # minorant / majorant, all k (k < 1000 directly, k >= 1000 by the global range)
    check("minorant G <= F for k < 1000 and G = -1 beyond",
          all(step(UPS_G, k) - step(DOWNS_G, k) <= F(k) for k in range(1000))
          and len(UPS_G) - len(DOWNS_G) == -1 and max(UPS_G + DOWNS_G) <= 1000)
    check("majorant F <= H for k < 1000 and H = 4 beyond",
          all(F(k) <= step(UPS_H, k) - step(DOWNS_H, k) for k in range(1000))
          and len(UPS_H) - len(DOWNS_H) == 4 and max(UPS_H + DOWNS_H) <= 1000)
    check("profiles valid on two full periods (independent check)",
          all(step(UPS_G, k) - step(DOWNS_G, k) <= F(k) <= step(UPS_H, k) - step(DOWNS_H, k)
              for k in range(2 * period)))

    sg = lambda l: sum(Fr(1, s) for s in l)
    sdG, suG, sdH, suH = sg(DOWNS_G), sg(UPS_G[1:]), sg(DOWNS_H), sg(UPS_H[1:])
    SDG, SUG, SDH, SUH = Fr(16632601, 50000000), Fr(118856, 390625), Fr(6237983, 25000000), Fr(259463, 1000000)
    check("sigma bounds used in Lean (`sigma_bounds`)",
          sdG <= SDG and SUG <= suG and SDH <= sdH and suH <= SUH)

    logs = log_enclosures()
    coef = {2: Fr(17, 105), 3: Fr(11, 70), 5: Fr(43, 462), 7: Fr(281, 4290), 11: Fr(43, 455), 13: Fr(6, 77)}
    # coefficients really are  sum_neg log d / d - sum_pos log d / d  expanded over primes
    def expo(d, p):
        e = 0
        while d % p == 0:
            d //= p; e += 1
        return e
    check("prime expansion of the Stirling constant",
          all(coef[p] == sum(Fr(expo(d, p), d) for d in NEG) - sum(Fr(expo(d, p), d) for d in POS)
              for p in coef))
    Clo = sum(c * logs[p][0] for p, c in coef.items())
    Chi = sum(c * logs[p][1] for p, c in coef.items())
    CLO, CHI = Fr(98859889, 100000000), Fr(49429947, 50000000)
    check("Stirling constant enclosure 0.98859889 <= C <= 0.98859894", CLO <= Clo and Chi <= CHI)
    print("       C = %.12f" % float(Clo))
    # Mathlib d9 enclosures + the Lean `log_aux_enclosures`
    d9 = {2: (Fr(6931471803, 10**10), Fr(6931471808, 10**10)),
          3: (Fr(10986122885, 10**10), Fr(10986122888, 10**10)),
          5: (Fr(16094379123, 10**10), Fr(16094379126, 10**10))}
    check("Mathlib d9 enclosures of log 2, log 3, log 5 are consistent",
          all(d9[p][0] < logs[p][0] and logs[p][1] < d9[p][1] for p in d9))
    aux = {7: (Fr(1945910147, 10**9), Fr(1945910151, 10**9)),
           11: (Fr(2397895270, 10**9), Fr(2397895275, 10**9)),
           13: (Fr(2564949354, 10**9), Fr(2564949360, 10**9))}
    check("Lean enclosures of log 7, log 11, log 13", all(aux[p][0] <= logs[p][0] and logs[p][1] <= aux[p][1] for p in aux))
    # the six series certificates passed to `log_enclose_rational`
    def series_cert(u, n, lo, hi):
        t = sum(u ** (i + 1) / (i + 1) for i in range(n))
        err = u ** (n + 1) / (1 - u)
        return lo <= t - err and t + err <= hi
    certs = [(Fr(1, 8), 10, 133531392, 133531393), (Fr(1, 12), 8, 87011376, 87011378),
             (Fr(1, 27), 6, 37740327, 37740329), (Fr(1, 30), 6, 33901551, 33901552),
             (Fr(1, 128), 4, 7843177, 7843178), (Fr(1, 20), 7, 51293294, 51293295)]
    check("`log_enclose_rational` series certificates (u = 1/8, 1/12, 1/27, 1/30, 1/128, 1/20)",
          all(series_cert(u, n, Fr(lo, 10**9), Fr(hi, 10**9)) for u, n, lo, hi in certs))

    # coupled iteration chain exactly as in Lean (`sylv_iter6`)
    chain = [(Fr(1064714, 10**6), Fr(932162, 10**6), 2),
             (Fr(10591481, 10**7), Fr(4724687, 5 * 10**6), 113),
             (Fr(5267047, 5 * 10**6), Fr(2373923, 2500000), 3887),
             (Fr(1050091, 10**6), Fr(9522139, 10**7), 132203),
             (Fr(419273, 400000), Fr(2384337, 2500000), 4494947),
             (Fr(163607, 156250), Fr(1909219, 2000000), 152828243),
             (Fr(2092907, 2000000), Fr(4775563, 5000000), 5196160307)]
    good = True
    for (a, b, B), (a2, b2, B2) in zip(chain, chain[1:]):
        good &= CHI + a * SDG - b * SUG <= a2
        good &= b2 <= CLO + b * SDH - a * SUH
        good &= 34 * B + 45 <= B2 and 0 <= b <= 2
    check("six coupled iterations (a, b, B) -> (C + a s1 - b s2, C + b s3 - a s4, 34B + 45)", good)
    for i, (a, b, B) in enumerate(chain):
        print("       iter %d: psi <= %.7f n (base %.4f),  psi >= %.7f n (base %.4f),  B = %d"
              % (i, a, exp(a), b, exp(b), B))
    # fixed point of the truncated scheme (float, informational)
    a = b = 1.0
    for _ in range(200):
        a, b = float(CHI) + a * float(sdG) - b * float(suG), float(CLO) + b * float(sdH) - a * float(suH)
    print("       fixed point of this profile pair: %.4f / %.4f  (Sylvester 1892: 2.8412 / 2.6037)"
          % (exp(a), exp(b)))
    # start of the chain = T11
    l29 = (logs[3][0] - atanh_enclosure(Fr(1, 59), 30)[1] * 2, logs[3][1] - atanh_enclosure(Fr(1, 59), 30)[0] * 2)
    l127 = log_rational(Fr(64, 25), logs)
    t = atanh_enclosure(Fr(1, 255), 20)
    l127 = (l127[0] - 2 * t[1], l127[1] - 2 * t[0])
    check("T11 start: log(29/10) <= 1.064714 and 0.932162 <= log(127/50), log 5 <= 2",
          l29[1] <= Fr(1064714, 10**6) and Fr(932162, 10**6) <= l127[0] and logs[5][1] <= 2)
    # absorption into C * L^n   (t = 2^44)
    a6, b6, B6 = chain[-1]
    t19 = atanh_enclosure(Fr(1, 39), 30)
    l57 = (logs[3][0] - 2 * t19[1], logs[3][1] - 2 * t19[0])          # log(57/20) = log 3 + log(19/20)
    l324 = log_rational(Fr(324, 125), logs)
    # Lean `logEnv_le_linear`: 1 + log(n+1) <= 61/2 + (n+1)/2^44   (uses 44 log 2 <= 61/2)
    check("absorption (t = 2^44): 44 log 2 <= 61/2, a6 + B/2^44 <= log(57/20), "
          "log(324/125) <= b6 - B/2^44, B (61/2 + 2^-44) <= 2e11",
          44 * d9[2][1] <= Fr(61, 2)
          and a6 + Fr(B6, 2**44) <= Fr(1047318993, 10**9) and Fr(952429780, 10**9) <= b6 - Fr(B6, 2**44)
          and B6 * (Fr(61, 2) + Fr(1, 2**44)) <= 2 * 10**11)
    check("Lean bounds: 1.047318993 <= log(57/20), log(324/125) <= 0.952429780",
          Fr(1047318993, 10**9) <= l57[0] and l324[1] <= Fr(952429780, 10**9))
    return chain[-1]


# --------------------------------------------------------------------------------------
# 2. the kernel
# --------------------------------------------------------------------------------------
FACTORS = [((1, 8), 14), ((1, 9), 23), ((1, 10), 5), ((3, 32), 3), ((1, 11), 1), ((1, 12), 26)]
W = 18**14 * 19**23 * 20**5 * 62**3 * 21 * 22**26
M = Fr(121, 10**27)


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def ppow(p, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, p)
    return r


def numerator(scale=1):
    """coefficients (low -> high) of prod (b*scale*X - a)^alpha"""
    r = [1]
    for (b, a), e in FACTORS:
        r = pmul(r, ppow([-a, b * scale], e))
    return r


def section_kernel():
    print("\n== 2. Degree-72 kernel  (x-8)^14 (x-9)^23 (x-10)^5 (3x-32)^3 (x-11) (x-12)^26 / x^36 ==")
    N = numerator()
    check("degree 72, strictly alternating coefficients",
          len(N) == 73 and all((-1) ** (72 - j) * N[j] > 0 for j in range(73)))
    # endpoint rescalings  N(aX) = a^36 * R_a(X)
    resc = {8: (1, [((1, 1), 14), ((8, 9), 23), ((4, 5), 5), ((3, 4), 3), ((8, 11), 1), ((2, 3), 26)]),
            9: (1, [((9, 8), 14), ((1, 1), 23), ((9, 10), 5), ((27, 32), 3), ((9, 11), 1), ((3, 4), 26)]),
            12: (2**19 * 3**13, [((3, 2), 14), ((4, 3), 23), ((6, 5), 5), ((9, 8), 3), ((12, 11), 1), ((1, 1), 26)])}
    good = True
    for a, (c, fac) in resc.items():
        R = [c]
        for (b, r0), e in fac:
            R = pmul(R, ppow([-r0, b], e))
        good &= numerator(a) == [a**36 * x for x in R]
    check("endpoint rescalings N(aX) = a^36 R_a(X) for a = 8, 9, 12 (`rwNumerator_rescale`)", good)
    # weighted coefficient bound at radius 10
    check("radius-10 weight: sum |c_j| 10^j = W  (`rwWeight`)",
          sum(abs(c) * 10**j for j, c in enumerate(N)) == W)
    # 2001-cell certificate (identical integer inequality to Lean's `rwGridBound`)
    worst = Fr(0)
    good = True
    for z in range(2001):
        lhs = (10**27 * (z + 1)**14 * max(500 - z, z + 1 - 500)**23 * max(1000 - z, z + 1 - 1000)**5
               * max(4000 - 3 * z, 3 * z + 3 - 4000)**3 * max(1500 - z, z + 1 - 1500) * (2000 - z)**26)
        rhs = 121 * 500**36 * (4000 + z)**36
        good &= lhs <= rhs
        worst = max(worst, Fr(lhs, rhs))
    check("2001-cell sup-norm certificate |K| <= 121/10^27 on [8, 12] (`rwGridBound_cert`)", good)
    print("       tightest cell uses %.4f of the budget; log(121e-27) = %.4f" % (float(worst), log(121e-27)))
    # fine float scan (informational)
    best = (-1e9, 0)
    for i in range(1, 400000):
        x = 8 + 4 * i / 400000
        v = 0.0
        ok = True
        for (b, a), e in FACTORS:
            d = abs(b * x - a)
            if d < 1e-12:
                ok = False; break
            v += e * log(d)
        if ok:
            v -= 36 * log(x)
            if v > best[0]:
                best = (v, x)
    print("       float sup: log|K| = %.4f at x = %.4f" % best)

    # exact sanity check of the first approximant (n = 1)
    P = pmul(pmul(N, N), [-9, 1])                       # N^2 (X - 9), degree 145
    lcm = 1
    for i in range(1, 75):
        lcm = lcm * i // gcd(lcm, i)
    check("n = 1: opposite signs of coeff(72) and coeff(71)", P[72] < 0 < P[71])
    def rat_part(m, a, b):
        return sum(Fr(P[j]) * (Fr(b) ** (j - m) - Fr(a) ** (j - m)) / (j - m) for j in range(len(P)) if j != m)
    ints = True
    for m in (72, 71):
        for a, b in ((8, 9), (9, 12)):
            ints &= (lcm * rat_part(m, a, b)).denominator == 1
    check("n = 1: lcm(1..74) clears all four rational parts (`rw_two_row_approximants`)", ints)
    # smallness with rigorous logs
    l98 = tuple(2 * t for t in atanh_enclosure(Fr(1, 17), 140))
    l43 = tuple(2 * t for t in atanh_enclosure(Fr(1, 7), 140))
    bound = 9 * lcm * M * M
    small = True
    for m in (72, 71):
        for (a, b), lg in (((8, 9), l98), ((9, 12), l43)):
            q = lcm * P[m]
            r = lcm * rat_part(m, a, b)
            vals = [q * lg[0] + r, q * lg[1] + r]
            small &= max(abs(v) for v in vals) <= bound
    check("n = 1: |lcm * integral| <= 9 lcm (121/10^27)^2 for all four linear forms", small)
    print("       |q_1| ~ 10^%d,  remainder bound ~ 10^%d" % (len(str(abs(lcm * P[72]))) - 1,
                                                          floor(log(float(bound)) / log(10))))
    return N


# --------------------------------------------------------------------------------------
# 3. exponents
# --------------------------------------------------------------------------------------

def section_exponents():
    print("\n== 3. Exponent bookkeeping  mu = log Q / log rho ==")
    V = Fr(W * W, 10**72)
    rows = [("effective Sylvester-30030", Fr(57, 20), 8594 * 10**147, 1217 * 10**14, (221, 25)),
            ("T11 lcm <= 2.9^n", Fr(29, 10), 3007 * 10**148, 3481 * 10**13, (46, 5)),
            ("Weak PNT (L = 2.72)", Fr(272, 100), 2981 * 10**146, 3511 * 10**15, (81, 10))]
    for name, L, Q, rho, (a, b) in rows:
        check("%s: L^72 W^2/10^72 <= Q, L^72 M^2 <= 1/rho, Q^%d <= rho^%d" % (name, b, a),
              L**72 * V <= Q and L**72 * M * M <= Fr(1, rho) and Q**b <= rho**a)
        print("       mu = %.4f <= %d/%d = %.3f" % (log(Q) / log(rho), a, b, a / b))
    check("effective constant: 380 * 18^9 * (57/20)^20 * Q <= 16^150",
          380 * 18**9 * Fr(57, 20)**20 * 8594 * 10**147 <= 16**150)
    check("T11-lcm constant: (2*190*(29/10)^2*Q)^5 * 152^46 <= 10^880 and 18*(29/10)^2 <= 152",
          (2 * 190 * Fr(29, 10)**2 * 3007 * 10**148)**5 * 152**46 <= 10**880 and 18 * Fr(29, 10)**2 <= 152)
    check("exponent 9 from 8.84: 221/25 <= 9", Fr(221, 25) <= 9)
    # what the same kernel would give at other LCM bases (float, informational)
    lv = log(float(V)); lm = 2 * log(float(M))
    for L in (exp(1), 2.83, 2.8475, 2.85, 2.9, 3.0):
        print("       base %.4f -> mu = %.4f" % (L, (72 * log(L) + lv) / (-(72 * log(L) + lm))))


# --------------------------------------------------------------------------------------
# 4. Kummer-Lucas cancellation
# --------------------------------------------------------------------------------------

def omega_set(alphas, beta):
    """Exact set {w in [0,1): sum frac(alpha_i w) < frac(beta w)} as a list of intervals."""
    pts = {Fr(0), Fr(1)}
    for e in list(alphas) + [beta]:
        for k in range(e + 1):
            pts.add(Fr(k, e))
    pts = sorted(pts)
    out = []
    A = sum(alphas)
    for u, v in zip(pts, pts[1:]):
        mid = (u + v) / 2
        c1 = sum(floor(e * mid) for e in alphas)
        c2 = floor(beta * mid)
        d, k = A - beta, c1 - c2          # condition  d * w < k  on (u, v)
        if d > 0:
            lo, hi = u, min(v, Fr(k, d))
        elif d < 0:
            lo, hi = max(u, Fr(k, d)), v
        else:
            lo, hi = (u, v) if k > 0 else (u, u)
        if lo < hi:
            out.append((lo, hi))
    return out


def section_kummer(N):
    print("\n== 4. Kummer-Lucas (Frobenius) prime cancellation ==")
    # exact test of `FrobeniusSplit.coeff_dvd` on the n = 1 numerator N (exponents m_i, degrees 1)
    ms = [e for _, e in FACTORS]
    good = True
    count = 0
    tests = [N] + [pmul(pmul(ppow([-3, 1], m1), ppow([-4, 1], m2)), ppow([-11, 5], m3))
                   for m1 in range(0, 13, 3) for m2 in range(1, 12, 5) for m3 in range(0, 9, 4)]
    exps = [ms] + [[m1, m2, m3] for m1 in range(0, 13, 3) for m2 in range(1, 12, 5) for m3 in range(0, 9, 4)]
    for poly, mm in zip(tests, exps):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            s = sum(m % p for m in mm)
            for r in range(s + 1, p):                  # residues N mod p with  s < N mod p
                for j in range(r, len(poly), p):
                    good &= poly[j] % p == 0
                    count += 1
    check("criterion sum(m_i mod p) < N mod p  =>  p | coeff_j (j = N mod p): %d instances" % count,
          good and count >= 100)
    # two-factor instance of the Lean corollary
    P2 = pmul(ppow([-5, 1], 9), ppow([-7, 2], 8))
    check("two-factor instance p = 7, m = (9, 8), N = 6: p | coeff_6, coeff_13",
          9 % 7 + 8 % 7 < 6 % 7 and P2[6] % 7 == 0 and P2[13] % 7 == 0)
    for name, al, be in (("T11 kernel (3,4,6,5), exps (2,3,2,1), pole 4", [2, 3, 2, 1], 4),
                         ("T12 kernel, exps (14,23,5,3,1,26), pole 36", ms, 36),
                         ("T12 kernel doubled (the K^{2n} rows)", [2 * m for m in ms], 72)):
        om = omega_set(al, be)
        check("cancellation set is EMPTY for " + name, om == [])
    om = omega_set([2, 2, 2], 3)
    print("       (non-balanced toy exps (2,2,2), pole 3: Omega = %s -- but mu > 10 there)"
          % [(str(a), str(b)) for a, b in om])


# --------------------------------------------------------------------------------------
# 5. moving-shift Pade
# --------------------------------------------------------------------------------------

def section_pade():
    print("\n== 5. Asymmetric (5:4) Pade moving shift ==")
    check("(209/50) (57/20)^5 <= (324/125)^7  (`pade54_divisor_growth_sylvester30030`)",
          Fr(209, 50) * Fr(57, 20)**5 <= Fr(324, 125)**7 and Fr(324, 125) <= Fr(2718, 1000))
    # T11's `moving_shift_of_divisor_54`:  u*76e6 <= L*9^9, u*228e5 <= L*2^27, 9^9 <= u^J  ==> M^(J+1)
    cap = min(Fr(387420489, 76000000), Fr(134217728, 22800000))
    def best_J(L):
        u = L * cap
        J = 1
        while u**J < 387420489:
            J += 1
        return J, u
    for name, L in (("T11 effective 133/40", Fr(133, 40)), ("T12 Sylvester-30030 209/50", Fr(209, 50)),
                    ("psi-level rates 2.5989^7/2.8476^5", Fr(25989, 10000)**7 / Fr(28476, 10000)**5),
                    ("beyond Sylvester's limit 2.605^7/2.84^5", Fr(2605, 1000)**7 / Fr(284, 100)**5)):
        J, u = best_J(L)
        print("       %-42s L = %.4f  u = %.3f  -> t <= 2^A M^%d" % (name, float(L), float(u), J + 1))
    need = Fr(387420489)
    # smallest L with u^6 >= 9^9 :  L >= 9^(3/2) / cap  (27^6 = 9^9)
    check("M^7 needs divisor base L >= 27/cap = %.4f; every Sylvester-type base above is < 4.42" % float(27 / cap),
          (27 / cap) > Fr(529, 100) and best_J(Fr(2605, 1000)**7 / Fr(284, 100)**5)[0] == 7
          and (27 * cap / cap)**6 == need)
    # Weak PNT: three-interval divisor has logarithmic length 2.3833 r -> base < e^2.3834
    check("Weak-PNT M^5 needs u^4 >= 9^9, i.e. base >= 27.5 > 11 > e^2.3834 (three-interval limit)",
          (11 * cap)**4 < 387420489 and Fr(2718281829, 10**9)**23834 < Fr(11)**10000)


def kernel_mu(factors, beta, lo, hi, logL, degree_unit):
    """Float exponent of a kernel prod (b x - a)^alpha / x^beta on [lo, hi] (no slack)."""
    logC = min(sum(e * log(b * r + a) for (b, a), e in factors) - beta * log(r)
               for r in [lo * 0.5 + (2 * hi - lo * 0.5) * i / 4000 for i in range(1, 4000)])
    logR = -1e9
    for i in range(1, 200000):
        x = lo + (hi - lo) * i / 200000
        v = -beta * log(x)
        for (b, a), e in factors:
            d = abs(b * x - a)
            if d < 1e-12:
                v = -1e9; break
            v += e * log(d)
        logR = max(logR, v)
    D = degree_unit * logL
    return (logC + D) / (-logR - D)


def section_compare():
    print("\n== Kernel comparison (float, informational) ==")
    t11 = [((1, 3), 2), ((1, 4), 3), ((1, 6), 2), ((1, 5), 1)]
    for name, L in (("PNT e", 1.0), ("2.85", log(2.85)), ("2.9", log(2.9))):
        m11 = kernel_mu(t11, 4, 3, 6, L, 4)
        m12 = kernel_mu(FACTORS, 36, 8, 12, L, 36)
        print("       lcm base %-6s  T11 (3,4,6,5): mu = %.3f    T12 degree-72: mu = %.3f" % (name, m11, m12))


def design_profiles(Y=1000, rounds=40):
    """Re-derive the optimal minorant / majorant step profiles by dynamic programming
    (float costs; the resulting integer lists are what section 1 verifies exactly)."""
    C = sum(log(d) / d for d in NEG) - sum(log(d) / d for d in POS)

    def dp(a, b, minor, tail):
        cost = {1: 0.0}
        back = []
        for y in range(2, Y + 1):
            Fy = F(y) if y < Y else tail
            new, bk = {}, {}
            for g in range(-1, 5):
                if y == Y and g != tail:
                    continue
                if (minor and g > Fy) or ((not minor) and g < Fy):
                    continue
                best, arg = 1e18, None
                for g0, c0 in cost.items():
                    d = g - g0
                    c = c0 + ((a * (-d) / y if d < 0 else -b * d / y) if minor
                              else (a * d / y if d > 0 else -b * (-d) / y))
                    if c < best:
                        best, arg = c, g0
                new[g], bk[g] = best, arg
            cost = new
            back.append(bk)
        g, steps = tail, []
        for y in range(Y, 1, -1):
            g0 = back[y - 2][g]
            if g0 != g:
                steps.append((y, g - g0))
            g = g0
        ups = [y for y, d in steps[::-1] for _ in range(max(d, 0))]
        downs = [y for y, d in steps[::-1] for _ in range(max(-d, 0))]
        return ups, downs

    a, b = 1.05, 0.95
    for _ in range(rounds):
        uG, dG = dp(a, b, True, -1)
        uH, dH = dp(a, b, False, 4)
        sig = lambda l: sum(1 / s for s in l)
        a2, b2 = C + a * sig(dG) - b * sig(uG), C + b * sig(dH) - a * sig(uH)
        if abs(a2 - a) + abs(b2 - b) < 1e-13:
            break
        a, b = a2, b2
    print("\n== Profile design (dynamic programming, Y = %d) ==" % Y)
    print("       fixed point: %.5f / %.5f  (bases %.4f / %.4f)" % (a, b, exp(a), exp(b)))
    print("       minorant ups   ", [1] + uG)
    print("       minorant downs ", dG)
    print("       majorant ups   ", [1] + uH)
    print("       majorant downs ", dH)
    check("designed profiles coincide with the lists verified above",
          [1] + uG == UPS_G and dG == DOWNS_G and [1] + uH == UPS_H and dH == DOWNS_H)


def main():
    if "--design" in sys.argv:
        design_profiles()
    a6, b6, B6 = section_sylvester()
    N = section_kernel()
    section_exponents()
    section_kummer(N)
    section_pade()
    section_compare()
    print("\nAll %d exact certificates verified." % len(OK))
    print("Headline: |S log 2 - K log 3| >= exp(-3e12) / K^8.84  (zero PNT, explicit),")
    print("          lcm(1..n) <= exp(2e11) * 2.85^n,  (2.592)^n <= exp(2e11) * lcm(1..n).")


if __name__ == "__main__":
    main()
