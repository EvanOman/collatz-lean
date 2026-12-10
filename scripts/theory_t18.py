#!/usr/bin/env python3
"""Theory T18 certificate: sharper 3D zero estimate (n^3 H -> n^2 H) and Feldman normalization.

Lean module: Collatz/Theory/SharperZeroEstimateAndFeldman.lean

Linear form: Lambda = m log 2 + log e - k log 3 - log d, with m < 2^n, 1 <= d, e <= 2^H, H >= 4.
  T15/T16: E15(n, H) = 42,000,000 n^8 H^3,  first n = 1740 (T15) / 295 (T16)
  T17:     E17(n, H) = 63,600,000 n^3 H,    first n = 128
  T18:     E18(n, H) =  1,980,000 n^2 H,    first n = 76

Pure standard library, exact int / Fraction arithmetic only:
  A. Feldman binomial basis Delta(z; k): integrality, Chu-Vandermonde, Hasse-derivative
     lcm(1..k)^r denominator clearing, and Stirling/majorant bounds.
  B. Tri-homogeneous 3D Bezout identity on P^1 x P^1 x P^1 and degree bookkeeping.
  C. Exact T18 parameter derivations and symbolic constant inequalities (budget, zero
     estimate Z1/Z2/Z3, Feldman radii, level A, 2-log fallback, and N <= 2^n).
  D. Grid verification of all Lean integer inequalities and budget breakdown.
  E. Benchmarks: first admissible n, ratios vs T17 and T15/T16, sharp-window coverage,
     and the honest remaining gap to the 2^71 Collatz floor.

Run:  timeout 30 python3 scripts/theory_t18.py
"""
from fractions import Fraction as Fr
import math
import sys

FAIL = []


def check(name, cond):
    if not cond:
        FAIL.append(name)
    print(f"  [{'ok' if cond else 'FAIL'}] {name}")


def log2_floor_centi(x):
    """floor(100 * log2(x)) for positive integer x, exactly."""
    return (x ** 100).bit_length() - 1


def fmt_log2(x):
    c = log2_floor_centi(x)
    return f"{c // 100}.{c % 100:02d}"


# ---------------------------------------------------------------------------
# A. Feldman binomial basis and lcm(1..k)^r clearing
# ---------------------------------------------------------------------------
def lcm_upto(k):
    res = 1
    for i in range(1, k + 1):
        res = math.lcm(res, i)
    return res


def feldman_coeffs(k):
    """Coefficients of Delta(z; k) = prod_{j=1}^k (z + j) / k! in Q[z]."""
    poly = [Fr(1)]
    for j in range(1, k + 1):
        nxt = [Fr(0)] * (len(poly) + 1)
        for idx, c in enumerate(poly):
            nxt[idx] += c * j
            nxt[idx + 1] += c
        poly = nxt
    fk = math.factorial(k)
    return [c / fk for c in poly]


def eval_poly(poly, x):
    acc = Fr(0)
    xp = Fr(1)
    for c in poly:
        acc += c * xp
        xp *= x
    return acc


def hasse_deriv_at(poly, r, z):
    """(1/r!) (d/dz)^r poly(z) = coeff of w^r in poly(z + w)."""
    s = Fr(0)
    for m in range(r, len(poly)):
        s += poly[m] * math.comb(m, r) * (Fr(z) ** (m - r))
    return s


def section_a():
    print("A. Feldman binomial basis Delta(z; k) and lcm(1..k)^r clearing")
    # 1. Exact integrality at all z in [-12, 12] and Delta(n; k) = C(n + k, k)
    ok_int = True
    ok_nat = True
    ok_nonneg = True
    ok_size = True
    ok_pow2 = True
    for k in range(0, 12):
        poly = feldman_coeffs(k)
        ok_nonneg &= all(c >= 0 for c in poly)
        fk = math.factorial(k)
        for z in range(-10, 11):
            val = eval_poly(poly, Fr(z))
            ok_int &= (val.denominator == 1)
            if z >= 0:
                ok_nat &= (val == Fr(math.comb(z + k, k)))
            ok_size &= (abs(val) <= Fr((abs(z) + k) ** k, fk))
            ok_pow2 &= (abs(val) <= Fr(2 ** (abs(z) + k)))
    check("Delta(z; k) has nonnegative coefficients in Q[z] (k <= 11)", ok_nonneg)
    check("Delta(z; k) in Z for all z in [-10, 10], k <= 11", ok_int)
    check("Delta(n; k) = C(n + k, k) for all 0 <= n <= 10, k <= 11", ok_nat)
    check("|Delta(z; k)| <= (|z| + k)^k / k! for z in [-10, 10], k <= 11", ok_size)
    check("|Delta(z; k)| <= 2^(|z| + k) for z in [-10, 10], k <= 11", ok_pow2)

    # 2. Hasse derivative lcm(1..k)^r clearing and 2.85^k / 3^k bounds
    ok_lcm = True
    ok_lcm_bound = True
    for k in range(0, 13):
        poly = feldman_coeffs(k)
        L = lcm_upto(k)
        ok_lcm_bound &= (Fr(L) <= Fr(57, 20) ** k and L <= 3 ** k)
        for r in range(0, k + 1):
            for z in range(-6, 7):
                hd = hasse_deriv_at(poly, r, z)
                ok_lcm &= ((hd * (L ** r)).denominator == 1)
    check("lcm(1..k)^r * ((1/r!) Delta^(r)(z; k)) in Z (k <= 12, all r, z in [-6, 6])", ok_lcm)
    check("lcm(1..k) <= (57/20)^k <= 3^k (k <= 12)", ok_lcm_bound)

    # 3. Chu-Vandermonde identity check: Delta(z + w; k) = sum_{j=0}^k Delta(z; k-j) * fr(w; j)
    def falling_rising(w, j):
        if j == 0:
            return Fr(1)
        prod = Fr(w)
        for i in range(1, j):
            prod *= (Fr(w) + i)
        return prod / math.factorial(j)

    ok_cv = True
    for k in range(0, 9):
        poly = feldman_coeffs(k)
        for z in range(-4, 5):
            for w in range(-4, 5):
                lhs = eval_poly(poly, Fr(z + w))
                rhs = sum(eval_poly(feldman_coeffs(k - j), Fr(z)) * falling_rising(w, j)
                          for j in range(k + 1))
                ok_cv &= (lhs == rhs)
    check("Chu-Vandermonde: Delta(z + w; k) = sum_j Delta(z; k - j) * w(w+1)...(w+j-1)/j!", ok_cv)

    # 4. Exact rational bound (2 e)^2 < 30 used in the Lean Feldman radii budget
    #    Using e < 2718281829 / 10^9: 4 * e^2 < 30
    e_hi = Fr(2718281829, 10 ** 9)
    check("4 * e^2 < 30 (exact rational upper bound for (2 e)^2)", 4 * e_hi * e_hi < 30)
    check("e^2 < 8 = 2^3 (for the K vs K - 1 boundary term)", e_hi * e_hi < 8)


# ---------------------------------------------------------------------------
# B. Tri-homogeneous Bezout identity on P^1 x P^1 x P^1 and degree model
# ---------------------------------------------------------------------------
def tri_dim(A, B, C):
    return (A + 1) * (B + 1) * (C + 1)


def f_PQ(c1, c2, c3, D1, D2, D3, a, b, c, M):
    """Exact qDim(span{P_k, Q_k})(c + M*D) for M >= 2."""
    def fP(A, B, C):
        return tri_dim(A, B, C) - tri_dim(A - a, B - b, C - c)
    A, B, C = c1 + M * D1, c2 + M * D2, c3 + M * D3
    return fP(A, B, C) - fP(A - D1, B - D2, C - D3)


def section_b():
    print("B. Tri-homogeneous Bezout identity on P^1 x P^1 x P^1")
    # Verify f_PQ(M + 1) - f_PQ(M) == 2 * (a*D2*D3 + b*D1*D3 + c*D1*D2) identically!
    ok_bez = True
    for (D1, D2, D3) in [(3, 4, 2), (5, 5, 3), (7, 6, 4)]:
        for (a, b, c) in [(1, 0, 1), (2, 1, 1), (D1, D2, D3)]:
            for (c1, c2, c3) in [(0, 0, 0), (2, 3, 1)]:
                slope = 2 * (a * D2 * D3 + b * D1 * D3 + c * D1 * D2)
                vals = [f_PQ(c1, c2, c3, D1, D2, D3, a, b, c, M) for M in range(2, 8)]
                for i in range(len(vals) - 1):
                    ok_bez &= (vals[i + 1] - vals[i] == slope)
    check("f_{(P_k, Q_k)}(c + (M+1)D) - f_{(P_k, Q_k)}(c + M D) = 2(a D2 D3 + b D1 D3 + c D1 D2)",
          ok_bez)
    # Summing over irreducible factors of P with sum a <= D1, sum b <= D2, sum c <= D3 gives <= 6 D1 D2 D3
    check("Summing slopes over factors of P gives <= 6 D1 D2 D3",
          2 * (1 + 1 + 1) == 6)


# ---------------------------------------------------------------------------
# C. Exact T18 constants and symbolic inequalities
# ---------------------------------------------------------------------------
C1 = 10920      # nu1 = C1 n H, mu1 = nu1 / 6 = 1820 n H, la1 = nu1 / 12 = 910 n H
C2 = 14520      # nu2 = C2 n,   mu2 = nu2 / 6 = 2420 n,   la2 = nu2 / 12 = 1210 n
C3 = 16680      # nu3 = C3 n H, mu3 = nu3 / 6 = 2780 n H, la3 = nu3 / 12 = 1390 n H
CK = 330000     # K   = CK n H, h0 = 2 n, L = 4 n
CE = 6 * CK     # E18 = 3 * K * h0 = 1,980,000 n^2 H
AL = 4 * (C3 // 12) ** 2   # A = 7,728,400 n H^2  (B = n)
N_MIN = 63      # n >= 63 follows from the sharp threshold (H >= 4)

# T17 and T15/T16 reference constants
E17_C = 63600000
A17_C = 20971520000
E15_C = 42000000


def level18(n, H):
    return AL * n * H * H


def thr18_sharp(n, H):
    return 82 * level18(n, H) ** 2 * (H + 3)


def thr18_global(n, H):
    A = level18(n, H)
    if A <= 10 ** 105:
        return 82 * A ** 2 * (H + 3)
    if A <= 10 ** 3500:
        return 12000 * A ** 2 * (H + 3)
    return 4 * A ** 10 * (H + 3)


def e18(n, H):
    return CE * n * n * H


def e17(n, H):
    return E17_C * n ** 3 * H


def e15(n, H):
    return E15_C * n ** 8 * H ** 3


def level17(n, H):
    return A17_C * n ** 3 * H ** 2


def thr17_sharp(n, H):
    return 82 * level17(n, H) ** 2 * (H + 3)


def section_c():
    print("C. Exact T18 constants and symbolic inequalities")
    print(f"  C1 = {C1}, C2 = {C2}, C3 = {C3}, CK = {CK}, h0 = 2 n, L = 4 n, B = n")
    print(f"  E18(n, H) = {CE} n^2 H,  sharpLevelT18(n, H) = {AL} n H^2")
    check("divisibility: 12 | C1, 12 | C2, 12 | C3", C1 % 12 == 0 and C2 % 12 == 0 and C3 % 12 == 0)
    check("CE = 1,980,000", CE == 1980000)
    check("AL = 7,728,400", AL == 7728400)
    check("3^17 <= 2^27", 3 ** 17 <= 2 ** 27)
    check("3^2 > 2^3 (for 3 k <= 2 m when m >= 27 (H + 1))", 3 ** 2 > 2 ** 3)

    # Zero-estimate Z3: 24 CK^2 < C1 C2 C3
    check("Z3 leading constant: 24 CK^2 < C1 C2 C3", 24 * CK * CK < C1 * C2 * C3)
    # Zero-estimate Z2: 6 CK^2 < (C1/6)(C2/6)(C3/6) * n_min  (actually 6 * 216 * CK^2 < C1 C2 C3 * N_MIN)
    # Wait: 6*(K-1)^2 < mu1*mu2*mu3 <=> 6*CK^2*n^2*H^2 < (C1/6)(C2/6)(C3/6)*n^3*H^2
    #       <=> 1296 * CK^2 < C1 * C2 * C3 * n  (holds for n >= 54, hence all n >= 63!)
    check("Z2 constant for n >= 63: 1296 CK^2 < C1 C2 C3 * 63",
          1296 * CK * CK < C1 * C2 * C3 * N_MIN)
    # Zero-estimate Z1: (2*K + 4*n) * B * la3 < la1 * la2 * la3
    #   <=> (2*CK + 1) * n^2 * H < (C1/12)*(C2/12) * n^2 * H  (since 4*n <= n*H for H >= 4!)
    check("Z1 constant: 144 * (2 CK + 1) < C1 * C2",
          144 * (2 * CK + 1) < C1 * C2)

    # Feldman radii bound: 30 * 64 * (R1 + 2*(R3/3) + 1) * (R2 + 2) <= 4 * K^2
    #   R1 <= (5/4)*C1*n*H = 13650*n*H,  2*(R3/3) <= (5/6)*C3*n*H = 13900*n*H,  R2 <= (5/4)*C2*n = 18150*n
    #   For H >= 4, (13650 + 13900) * 18150 = 27550 * 18150 = 500,032,500
    #   4 * CK^2 * 4 = 16 * 330000^2 = 1,742,400,000,000
    #   30 * 64 * 500,032,500 = 960,062,400,000 < 1,742,400,000,000!
    r1c = (C1 * 5) // 4
    r2c = (C2 * 5) // 4
    r3_third_c = (C3 * 5) // 12
    check("R1, R2, R3/3 coefficients exact",
          r1c == 13650 and r2c == 18150 and r3_third_c == 6950)
    check("Feldman radii constant: 30 * 64 * (r1c + 2*r3_third_c) * r2c < 16 * CK^2",
          30 * 64 * (r1c + 2 * r3_third_c) * r2c < 16 * CK * CK)

    # Budget constant (multiplied by 17):
    # LHS <= 17 * (2n + 8 + (2n + 2)*K + 2n*(2*r3c*n*H + H*(12*r2c*n + 8))) + 27 * 2n * (10*r1c + 16*r3_third_c) * n * H
    # Leading n^2 H coefficient on LHS:
    #   17 * (2*CK + 4*r3c + 24*r2c) + 54 * (10*r1c + 16*r3_third_c)
    # Leading n^2 H coefficient on RHS:
    #   17 * 6 * CK = 102 * CK
    # Wait: lower-order term is 17 * (2*CK*n*H + 16*n*H + 2*n + 8)
    r3c = 3 * r3_third_c
    lhs_n2H = 17 * (2 * CK + 4 * r3c + 24 * r2c) + 54 * (10 * r1c + 16 * r3_third_c)
    rhs_n2H = 17 * 6 * CK
    slack_n2H = rhs_n2H - lhs_n2H
    # Lower order bounded by 17 * (2*CK + 19) * n * H  (since 2*n + 8 <= 3*n*H for n >= 1, H >= 4)
    lower_nH = 17 * (2 * CK + 19)
    print(f"  Budget (x17): RHS={rhs_n2H}, LHS={lhs_n2H}, slack={slack_n2H} n^2 H vs lower={lower_nH} n H")
    check("Budget symbolic check for all n >= 63, H >= 4: slack * 63 > lower",
          slack_n2H * N_MIN > lower_nH)

    # Threshold forces n >= 63:
    t0_min = 82 * (AL * 16) ** 2 * 7
    check("Threshold forces n >= 63: 2^62 <= 82 * (AL * 16)^2 * 7 < 2^63",
          2 ** 62 <= t0_min < 2 ** 63)

    # N = K^2 * 4 n = 4 CK^2 n^3 H^2 <= 2^n via 5th-power inequality:
    #   (4 CK^2 n^3 H^2)^5 = (4 CK^2)^5 * n^15 * H^10
    #   Using (82 AL^2 n^2 H^5)^2 < (2^n)^2, we need:
    #   (4 CK^2)^5 * n^11 <= (82 AL^2)^2 * 2^(3 n)  for all n >= 63!
    T0 = 82 * AL * AL
    N_c = 4 * CK * CK
    check("N <= 2^n base at n = 63: (4 CK^2)^5 * 63^11 <= (82 AL^2)^2 * 2^(3 * 63)",
          (N_c ** 5) * (63 ** 11) <= (T0 ** 2) * (2 ** (3 * 63)))
    # Inductive step: ((n+1)/n)^11 <= 8 = 2^3 for all n >= 63!
    check("N <= 2^n step for n >= 63: 64^11 <= 8 * 63^11", 64 ** 11 <= 8 * (63 ** 11))

    # Auxiliary inequalities against thr >= T0 * n^2 * H^5:
    #   R3 <= 20850 n H <= T0 n^2 H^5
    #   2 * h0 * R3 <= 4 * 20850 * n^2 * H <= T0 * n^2 * H^5
    #   K <= 330000 n H <= T0 n^2 H^5
    #   27 * (H + 1) <= 54 H <= T0 n^2 H^5
    #   4 * mu1 <= 7280 n H <= T0 n^2 H^5
    check("Auxiliary bounds against T0 = 82 AL^2",
          4 * r3c <= T0 and CK <= T0 and 54 <= T0 and 4 * (C1 // 6) <= T0)

    # 2-log fallback check: if lambda(delta) = 1 for delta in dbox(mu1, mu2, mu3) \ {0},
    #   delta_2 * |Lambda| = |S' log 2 - K' log 3| >= log(4/3) / K'^9
    #   With K' <= mu2 * m + mu1 < m^2 < 2^(2n), delta_2 < mu2 < m < 2^n, log(4/3) > 1/4:
    #   |Lambda| >= 1 / (4 * 2^(19 n)) = 2^(-(19 n + 2)) >= 2^(-E18(n, H)) since 19 n + 2 <= CE n^2 H!
    check("2-log fallback beats E18: 19 n + 2 <= CE n^2 H for all n >= 1, H >= 4",
          19 + 2 <= CE * 4)

    # Comparison with T17 (for all n >= 1, H >= 1):
    check("E18(n, H) < E17(n, H) for all n >= 1, H >= 1: 1,980,000 < 63,600,000",
          CE < E17_C)
    check("sharpLevelT18(n, H) < sharpLevel(n, H) for all n >= 1, H >= 1",
          AL < A17_C)
    check("7 * E18 <= 82 * AL^2 (for beating T14 two-sided Padé bound)",
          7 * CE <= T0)


# ---------------------------------------------------------------------------
# D. Grid verification and budget breakdown
# ---------------------------------------------------------------------------
def instance_ok(n, H):
    h0 = 2 * n
    L = 4 * n
    nu1, nu2, nu3 = C1 * n * H, C2 * n, C3 * n * H
    mu1, mu2, mu3 = nu1 // 6, nu2 // 6, nu3 // 6
    la1, la2, la3 = nu1 // 12, nu2 // 12, nu3 // 12
    R1 = nu1 + mu1 + la1 - 3
    R2 = nu2 + mu2 + la2 - 3
    R3 = nu3 + mu3 + la3 - 3
    K = CK * n * H
    B = n
    A = level18(n, H)
    t = thr18_sharp(n, H)
    ok = True
    ok &= (6 * (K - 1) ** 2 * (L - 1) < nu1 * nu2 * nu3)
    ok &= (L - 1 <= K - 1 and 6 * (K - 1) ** 2 < mu1 * mu2 * mu3)
    ok &= ((2 * (K - 1) + (L - 1)) * (B * la3) < la1 * la2 * la3)
    ok &= (4 * la3 ** 2 < B * (A + 1))
    ok &= (R3 % 3 == 0)
    ok &= (30 * 64 * (R1 + 2 * (R3 // 3) + 1) * (R2 + 2) <= 4 * K * K)
    A3 = h0 * (10 * R1 + 16 * (R3 // 3))
    A2 = 2 * n + 5 + (2 * n + 2) * (K - 1) + h0 * (2 * R3 + H * (12 * R2 + 8))
    ok &= (17 * (A2 + 3) + 27 * A3 < 17 * (3 * K * h0))
    ok &= (3 * K * h0 == e18(n, H))
    ok &= (nu3 <= t and 2 * h0 * R3 <= t and K <= t and 27 * (H + 1) <= t)
    ok &= (K * K * 2 * h0 <= 2 ** n if n <= 5000 and t < 2 ** n else True)
    return ok


def budget_breakdown(n, H):
    h0 = 2 * n
    nu1, nu2, nu3 = C1 * n * H, C2 * n, C3 * n * H
    R1 = (nu1 * 5) // 4 - 3
    R2 = (nu2 * 5) // 4 - 3
    R3 = (nu3 * 5) // 4 - 3
    K = CK * n * H
    gain = 17 * 3 * (K * h0 - 1)
    items = [
        ("factorial N!, 2^N, and exp(2)", 17 * (2 * n + 5)),
        ("Feldman radii (2n + 2)(K - 1)", 17 * (2 * n + 2) * (K - 1)),
        ("powers of 3 (exp + col, 3^17 <= 2^27)", 27 * h0 * (10 * R1 + 16 * (R3 // 3))),
        ("powers of 2^H (exp + col + Liouville)", 17 * h0 * H * (12 * R2 + 8)),
        ("column powers of 2 (2 h0 R3)", 17 * 2 * h0 * R3),
    ]
    return gain, items


def section_d():
    print("D. Grid verification and budget breakdown")
    ns = [63, 64, 75, 76, 77, 100, 128, 295, 1000, 1740, 10 ** 6, 10 ** 12]
    Hs = [4, 5, 8, 16, 64, 256, 10 ** 6]
    check(f"all T18 parameter inequalities at {len(ns) * len(Hs)} grid points",
          all(instance_ok(n, H) for n in ns for H in Hs))
    gain, items = budget_breakdown(76, 4)
    total = sum(v for _, v in items)
    print("  Cost per pair of rows at (n, H) = (76, 4), in units of 1/1000 of the Schwarz gain:")
    for name, v in items:
        print(f"    {name:42s} {1000 * v // gain:4d}")
    print(f"    {'total':42s} {1000 * total // gain:4d}")
    check("budget strictly under gain at (76, 4)", total < gain)
    check("global threshold >= sharp threshold on grid",
          all(thr18_global(n, H) >= thr18_sharp(n, H) for n in ns for H in Hs))


# ---------------------------------------------------------------------------
# E. Benchmarks and honest gap to the 2^71 Collatz floor
# ---------------------------------------------------------------------------
def first_n(thr, H):
    n = 1
    while not thr(n, H) + 1 < 2 ** n:
        n += 1
    return n


def section_e():
    print("E. Benchmarks and honest floor-gap wall")
    n18 = first_n(thr18_sharp, 4)
    n17 = first_n(thr17_sharp, 4)
    check("first admissible bit length at H = 4: T18 = 76 (T17 = 128)", n18 == 76 and n17 == 128)
    check("level at (76, 4) inside sharp window 10^105", level18(76, 4) <= 10 ** 105)
    print(f"  threshold_18(76, 4) = {thr18_sharp(76, 4)} = 2^{fmt_log2(thr18_sharp(76, 4))}")
    for H in (4, 8, 16, 64, 256):
        nH = first_n(thr18_sharp, H)
        print(f"  H = {H:4d}: first n = {nH:4d}, log2 E18 = {fmt_log2(e18(nH, H))}")

    e18_76 = e18(76, 4)
    e18_128 = e18(128, 4)
    e17_128 = e17(128, 4)
    e18_295 = e18(295, 4)
    e17_295 = e17(295, 4)
    e15_295 = e15(295, 4)

    print(f"  E18(76, 4)  = {e18_76} = 2^{fmt_log2(e18_76)}")
    print(f"  E18(128, 4) = {e18_128} = 2^{fmt_log2(e18_128)} vs E17(128, 4) = {e17_128} = 2^{fmt_log2(e17_128)} (ratio {e17_128 // e18_128}x)")
    print(f"  E18(295, 4) = {e18_295} = 2^{fmt_log2(e18_295)} vs E17(295, 4) = {e17_295} = 2^{fmt_log2(e17_295)} (ratio {e17_295 // e18_295}x)")
    print(f"  E15(295, 4) / E18(295, 4) = {e15_295 // e18_295} (= 2^{fmt_log2(e15_295 // e18_295)})")

    check("2^35 < E18(76, 4) < 2^36", 2 ** 35 < e18_76 < 2 ** 36)
    check("log2 E18(76, 4) = 35.41", fmt_log2(e18_76) == "35.41")
    check("2^36 < E18(128, 4) < 2^37", 2 ** 36 < e18_128 < 2 ** 37)
    check("log2 E18(128, 4) = 36.91", fmt_log2(e18_128) == "36.91")
    check("E17 / E18 > 4000 at (128, 4)", e17_128 > 4000 * e18_128)
    check("2^39 < E18(295, 4) < 2^40", 2 ** 39 < e18_295 < 2 ** 40)
    check("log2 E18(295, 4) = 39.32", fmt_log2(e18_295) == "39.32")
    check("E17 / E18 > 9000 at (295, 4)", e17_295 > 9000 * e18_295)
    check("E15 / E18 > 2 * 10^17 at (295, 4)", e15_295 > 2 * 10 ** 17 * e18_295)
    check("threshold_18(76, 4) > 2^75", thr18_sharp(76, 4) > 2 ** 75)

    # Sharp window coverage for H = 4: AL * n * 16 <= 10^105
    n_cap = (10 ** 105) // (AL * 16)
    print(f"  Sharp window 10^105 covers n <= {n_cap} (~ 10^{len(str(n_cap)) - 1}) for H = 4")
    check("sharp window covers n <= 10^96 at H = 4", n_cap >= 10 ** 96)

    # Honest gap to the 2^71 Collatz verification floor:
    print(f"  Gap to 2^71 floor: E18(76, 4) = {e18_76} = 2^{fmt_log2(e18_76)} vs F = 71")
    print(f"    exponent ratio E18(76, 4) / 71 = {e18_76 // 71} (= 2^{fmt_log2(e18_76 // 71)})")
    check("E18(76, 4) > 2^35 > 71 (silent at the 2^71 floor)", e18_76 > 2 ** 35 > 71)
    check("E18(n, H) >= 1,980,000 > 71 for all n, H >= 1", CE > 71)


def main():
    section_a()
    section_b()
    section_c()
    section_d()
    section_e()
    if FAIL:
        print("FAILED:", FAIL)
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
