#!/usr/bin/env python3
"""Theory T17 certificate: parameter optimisation for the sharper three-logarithm bound.

Lean module: Collatz/Theory/SharperThreeLogBaker.lean

The linear form is  Lambda = m log 2 + log e - k log 3 - log d  with m < 2^n, d, e <= 2^H.
T15/T16 prove |Lambda| >= 2^(-E15),  E15(n, H) = 42000000 n^8 H^3.
T17 proves    |Lambda| >= 2^(-E17),  E17(n, H) = 63600000 n^3 H.

This script (exact int / Fraction arithmetic only, standard library only):

  A. degree bookkeeping: which change removes which power of (n, H);
  B. derives the constants of the Lean proof from the two binding inequalities
     (analytic budget, zero-estimate count) and re-checks every constant inequality;
  C. re-checks the integer inequalities of the Lean proof on a grid of (n, H);
  D. the honest benchmarks: first admissible bit length, log2 of the exponent,
     comparison with T15/T16, and the distance to the Collatz floor 2^71.

Run:  timeout 30 python3 scripts/theory_t17.py
"""
from fractions import Fraction as Fr
import sys

FAIL = []


def check(name, cond):
    if not cond:
        FAIL.append(name)
    print(f"  [{'ok' if cond else 'FAIL'}] {name}")


def log2_floor_centi(x):
    """floor(100 * log2(x)) for a positive integer x, exactly."""
    return (x ** 100).bit_length() - 1


def fmt_log2(x):
    c = log2_floor_centi(x)
    return f"{c // 100}.{c % 100:02d}"


# ---------------------------------------------------------------------------
# A. Degree bookkeeping
# ---------------------------------------------------------------------------
# Leading-order model of the interpolation-determinant method.  All quantities are
# monomials n^a H^b, stored as pairs (a, b) of Fractions.
#   gain per row    : K sqrt(L)   (keyed Schwarz lemma, T14)   or  K L / 2  (rank-keyed, T17)
#   cost per row    : L (nu + H nu2) + K n
#   zero estimate   : Lfac * K * Theta < nu^2 nu2,   Theta = 2 nu sqrt(nu2)  (pair counting)
#   points >= unknowns (necessary for any zero estimate): nu^2 nu2 >= K^2 L
# This is bookkeeping, not a proof; the proved statement is the Lean theorem.

def mono(a, b):
    return (Fr(a), Fr(b))


def mul(*ms):
    return (sum(m[0] for m in ms), sum(m[1] for m in ms))


def powm(m, e):
    return (m[0] * Fr(e), m[1] * Fr(e))


def mmax(x, y):
    return (max(x[0], y[0]), max(x[1], y[1]))


def degrees(rank, short, no_L=False, theta_linear=False):
    L = mono(1, 0) if rank else mono(2, 0)
    # K = kfac * nu
    kfac = mono(0 if rank else 1, 0 if short else 1)
    s = 1 if short else 0
    lfac = mono(0, 0) if no_L else L
    if theta_linear:
        # lfac * kfac * nu * nu = nu^3 H^-s
        nu_count = mul(lfac, kfac, mono(0, s))
    else:
        # lfac * kfac * nu * nu^(3/2) H^(-s/2) = nu^3 H^-s
        nu_count = powm(mul(lfac, kfac, mono(0, Fr(s, 2))), 2)
    # nu^3 H^-s >= kfac^2 nu^2 L
    nu_need = mul(powm(kfac, 2), L, mono(0, s))
    nu = mmax(nu_count, nu_need)
    K = mul(kfac, nu)
    W = mul(K, L) if rank else mul(K, powm(L, Fr(1, 2)))
    return L, nu, K, W


def show(m):
    def f(x):
        return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    return f"n^{f(m[0])} H^{f(m[1])}"


def section_a():
    print("A. Degree bookkeeping (leading order; E = 3 W)")
    rows = [
        ("T15 baseline (keyed Schwarz, cubic box)", dict(rank=False, short=False)),
        ("short box only", dict(rank=False, short=True)),
        ("rank-keyed Schwarz only", dict(rank=True, short=False)),
        ("T17: rank-keyed Schwarz + short box", dict(rank=True, short=True)),
        ("hypothetical: T17 + Theta = O(nu)", dict(rank=True, short=True, theta_linear=True)),
        ("hypothetical: T17 + eliminant without the factor L", dict(rank=True, short=True, no_L=True)),
    ]
    out = {}
    for name, kw in rows:
        L, nu, K, W = degrees(**kw)
        out[name] = W
        print(f"  {name:52s} L={show(L):10s} nu={show(nu):10s} K={show(K):10s} E={show(W)}")
    check("model reproduces T15's (8, 3)", out[rows[0][0]] == mono(8, 3))
    check("model gives (3, 1) for the T17 design", out[rows[3][0]] == mono(3, 1))
    check("rank-keyed Schwarz alone gives (3, 3)", out[rows[2][0]] == mono(3, 3))
    check("short box alone gives (8, 1)", out[rows[1][0]] == mono(8, 1))
    check("both hypothetical zero-estimate upgrades give (2, 1)",
          out[rows[4][0]] == mono(2, 1) and out[rows[5][0]] == mono(2, 1))
    print("  -> (ii) the rank-keyed Schwarz lemma removes n^5; the short box removes H^2;")
    print("     (i) a sharper zero estimate would remove one more n; (iii) binomial")
    print("     normalisation only changes the K n term, i.e. the constant.")


# ---------------------------------------------------------------------------
# B. Constants
# ---------------------------------------------------------------------------
CS = 640            # sigma = CS n,  nu2 = sigma^2,  nu = H sigma^2
CB = 32             # line bound lam = B nu,  B = CB n
CK = 10600000       # K = CK n^2 H
AL = 4 * CS ** 4 // CB   # level A = AL n^3 H^2
CE = 6 * CK         # E17 = CE n^3 H   (h0 = 2 n, W = K h0, E = 3 W)
N1 = 85             # n >= N1 follows from the threshold


def schwarz_fib(J, n, W):
    return sum(max(n - J * T, 0) for T in range(1, W + 1))


def section_b():
    print("B. Constants")
    print(f"  sigma = {CS} n, nu2 = {CS**2} n^2, nu = {CS**2} n^2 H, K = {CK} n^2 H, h0 = 2 n")
    print(f"  B = {CB} n, level A = {AL} n^3 H^2, E17 = {CE} n^3 H")
    check("level constant is exact: CB | 4 CS^4", (4 * CS ** 4) % CB == 0 and AL == 20971520000)
    check("E17 constant = 63600000", CE == 63600000)
    # per double row, in bits (see the report):
    #   2n + 2 + (2n + p)(K - 1) + h0 (16 R1 + 15 R3) + h0 H (12 R2 + 8) + 4 <= 3 K h0
    # with R1 <= nu + 2 h0, R3 <= nu, H R2 <= nu, 3 p <= 2 n + 2 this follows from
    #   (10 CK - 258 CS^2) n >= 2 CK + 408        for n >= N1.
    check("3^10 <= 2^16 and 3^8 <= 2^13", 3 ** 10 <= 2 ** 16 and 3 ** 8 <= 2 ** 13)
    check("budget constant: (10 CK - 258 CS^2) N1 >= 2 CK + 408",
          (10 * CK - 258 * CS * CS) * N1 >= 2 * CK + 408)
    ck_min = -(-(258 * CS * CS * N1 + 408) // (10 * N1 - 2))
    print(f"    smallest CK for CS = {CS}, n >= {N1}: {ck_min}  (chosen {CK})")
    # zero estimate: 4n * 3K * (B nu + 1 + Theta) < nu^2 nu2, Theta = (2 nu + 1)(sigma + 1)
    c1 = 2 * CS ** 3 + (CB + 2) * CS ** 2 + CS + 2
    check("count constant: 12 CK (2 CS^3 + (CB+2) CS^2 + CS + 2) < CS^6", 12 * CK * c1 < CS ** 6)
    check("count constant c1 = 538215042", c1 == 538215042)
    cs_min = next(c for c in range(1, 4000)
                  if 12 * (-(-(258 * c * c * N1 + 408) // (10 * N1 - 2))) *
                  (2 * c ** 3 + (CB + 2) * c * c + c + 2) < c ** 6)
    print(f"    smallest CS with its minimal CK (CB = {CB}): {cs_min}  (chosen {CS})")
    # the same design when p is negligible against n (large n): 12 CK >= 258 CS^2
    cs_inf = next(c for c in range(1, 4000)
                  if 12 * (-(-(258 * c * c) // 12)) * (2 * c ** 3 + (CB + 2) * c * c + c + 2)
                  < c ** 6)
    ce_inf = 6 * (-(-(258 * cs_inf * cs_inf) // 12))
    print(f"    large-n limit of the design (p << n): CS = {cs_inf}, E constant = {ce_inf}")
    check("large-n constant is between 1/2 and 1 of the proved one", ce_inf < CE < 2 * ce_inf)
    # threshold facts, all against T0 = 82 AL^2 n^6 H^5 <= 82 A^2 (H + 3)
    t0 = 82 * AL ** 2
    cp = 64 * (2 * CS * CS + 4) * CS * CS
    check("nu < T0, 4 n nu <= T0, 6 H <= T0", CS * CS <= t0 and 4 * CS * CS <= t0 and 6 <= t0)
    check("N = 4 CK^2 n^5 H^2 <= T0", 4 * CK * CK <= t0)
    check("P^3 <= T0^2 (P = 64 (R1+R3)(R2+1) <= cP n^4 H)", cp ** 3 <= t0 ** 2 and cp == 21474941337600)
    check("n >= 85 from the threshold: 2^84 <= 82 AL^2 4^5", 2 ** 84 <= t0 * 4 ** 5)
    check("level: 4 nu^2 < B (A + 1)  (4 CS^4 = CB AL)", 4 * CS ** 4 == CB * AL)
    # the Schwarz exponent identity used in Lean
    ok = True
    for K in range(1, 7):
        for W in range(1, 9):
            ok &= schwarz_fib(2 * K, 2 * K * W, W) == K * W * (W - 1)
    check("schwarzExponentFib (2K) (2K W) W = K W (W - 1)", ok)
    ok = True
    for J in range(1, 6):
        for W in range(0, 7):
            for n in range(J * W, J * W + 9):
                ok &= 2 * schwarz_fib(J, n, W) + J * W * (W + 1) == 2 * W * n
    check("2 S + J W (W + 1) = 2 W n when J W <= n", ok)


# ---------------------------------------------------------------------------
# C. The integer inequalities of the Lean proof on a grid
# ---------------------------------------------------------------------------
def level(n, H):
    return AL * n ** 3 * H ** 2


def thr_sharp(n, H):
    return 82 * level(n, H) ** 2 * (H + 3)


def thr_global(n, H):
    A = level(n, H)
    if A <= 10 ** 105:
        return 82 * A ** 2 * (H + 3)
    if A <= 10 ** 3500:
        return 12000 * A ** 2 * (H + 3)
    return 4 * A ** 10 * (H + 3)


def e17(n, H):
    return CE * n ** 3 * H


def e15(n, H):
    return 42000000 * n ** 8 * H ** 3


def thr_t16(n, H):
    return 656 * 450 ** 8 * n ** 24 * H ** 9


def p_of(n):
    """The exponent p with 64 (R1 + R3)(R2 + 1) <= 2^p used in Lean: floor((2n + 2) / 3)."""
    return (2 * n + 2) // 3


def params(n, H):
    sigma = CS * n
    nu2 = sigma * sigma
    nu = H * nu2
    K = CK * n * n * H
    h0 = 2 * n
    return sigma, nu2, nu, K, h0


def budget_ok(n, H):
    sigma, nu2, nu, K, h0 = params(n, H)
    p = p_of(n)
    return (2 * n + 6 + (2 * n + p) * (K - 1) + h0 * (31 * nu + 32 * h0) + 12 * h0 * H * nu2
            <= 3 * K * h0)


def budget_breakdown(n, H):
    """Cost per pair of rows, in bits, against the Schwarz gain 3 (K h0 - 1)."""
    sigma, nu2, nu, K, h0 = params(n, H)
    p = p_of(n)
    R1, R2, R3 = nu + 2 * h0 - 2, nu2 - 1, nu - 1
    gain = 3 * (K * h0 - 1)
    items = [
        ("factorial N! and 2^N", 2 * n + 2),
        ("radii (Rad1 Rad2)^(K-1)", (2 * n + p) * (K - 1)),
        ("powers of 3 (exp and columns)", h0 * (16 * R1 + 13 * R3)),
        ("powers of 2^H (exp, columns, Liouville)", h0 * H * (12 * R2 + 8)),
        ("column powers of 2", 2 * h0 * R3),
    ]
    return gain, items


def instance_ok(n, H):
    sigma, nu2, nu, K, h0 = params(n, H)
    B = CB * n
    A = level(n, H)
    theta = (2 * nu + 1) * (sigma + 1)
    p = p_of(n)
    R1, R2, R3 = nu + 2 * h0 - 2, nu2 - 1, nu - 1
    t = thr_sharp(n, H)
    ok = True
    ok &= (2 * nu + 1) ** 2 * (2 * nu2 + 1) <= 2 * theta ** 2
    ok &= 4 * nu * nu < B * (A + 1)
    ok &= 2 * h0 * 3 * (K - 1) * (B * nu + 1 + theta) < nu * nu2 * nu
    ok &= budget_ok(n, H)
    ok &= (2 * n + 6 + (2 * n + p) * (K - 1) + h0 * (16 * R1 + 15 * R3) + h0 * H * (12 * R2 + 8)
           <= 3 * K * h0)
    ok &= 3 * K * h0 == e17(n, H)
    # threshold consequences (need t < m < 2^n; checked against t itself)
    ok &= nu <= t and 2 * h0 * nu <= t and 3 * (H + 1) <= t
    ok &= K * K * 2 * h0 <= t
    ok &= (64 * (2 * nu + 2 * h0) * nu2) ** 3 <= t * t
    ok &= 3 * p >= 2 * n
    return ok


def section_c():
    print("C. Lean arithmetic on a grid")
    ns = [85, 86, 100, 128, 129, 200, 295, 1000, 1740, 10 ** 6, 10 ** 12]
    Hs = [4, 5, 7, 16, 64, 1000, 10 ** 9]
    check(f"all parameter inequalities at {len(ns) * len(Hs)} grid points",
          all(instance_ok(n, H) for n in ns for H in Hs))
    last_fail = max(n for n in range(1, 400) for H in (4, 9, 100) if not budget_ok(n, H))
    print(f"    the budget inequality holds for every n > {last_fail} (it fails at n = {last_fail});")
    print(f"    the threshold forces n >= {N1}")
    check("budget holds for all n >= 66 (tested to 400) and fails at n = 65", last_fail == 65)
    gain, items = budget_breakdown(128, 4)
    total = sum(v for _, v in items)
    print("    cost per pair of rows at (n, H) = (128, 4), in units of 1/1000 of the gain:")
    for name, v in items:
        print(f"      {name:42s} {1000 * v // gain:4d}")
    print(f"      {'total':42s} {1000 * total // gain:4d}")
    check("total cost + 1 <= gain at (128, 4)", total + 1 <= gain)
    check("global threshold >= sharp threshold on the grid",
          all(thr_global(n, H) >= thr_sharp(n, H) for n in ns for H in Hs))
    check("T17 threshold <= T16 threshold, T17 level <= T16 level (constants)",
          82 * AL ** 2 * 4 <= 656 * 450 ** 8 and AL <= 2 * 450 ** 4)
    check("7 E17 <= 400 + 6 thr (constants): 7 CE <= 82 AL^2", 7 * CE <= 82 * AL ** 2)


# ---------------------------------------------------------------------------
# D. Benchmarks
# ---------------------------------------------------------------------------
def first_n(thr, H):
    n = 1
    while not thr(n, H) + 1 < 2 ** n:
        n += 1
    return n


def section_d():
    print("D. Benchmarks")
    n17 = first_n(thr_sharp, 4)
    n16 = first_n(thr_t16, 4)
    check("first admissible bit length, H = 4: T17 = 128", n17 == 128)
    check("first admissible bit length, H = 4: T16 = 295", n16 == 295)
    check("level at (128, 4) inside the sharp window 10^105", level(128, 4) <= 10 ** 105)
    print(f"    threshold(128, 4) = 2^{fmt_log2(thr_sharp(128, 4))}")
    for H in (4, 8, 16, 64, 256):
        nH = first_n(thr_sharp, H)
        print(f"    H = {H:4d}: first n = {nH:4d}, log2 E17 = {fmt_log2(e17(nH, H))}")
    a, b = e17(295, 4), e15(295, 4)
    print(f"    E17(295, 4) = {a} = 2^{fmt_log2(a)}")
    print(f"    E15(295, 4) = {b} = 2^{fmt_log2(b)}")
    print(f"    ratio E15 / E17 at (295, 4) = {b // a}  (= 2^{fmt_log2(b // a)}, > 10^13)")
    check("log2 E15(295, 4) = 96.96", fmt_log2(b) == "96.96")
    check("log2 E17(295, 4) = 52.53", fmt_log2(a) == "52.53")
    check("E15 / E17 > 10^13 at (295, 4)", b > 10 ** 13 * a)
    c = e17(128, 4)
    print(f"    E17(128, 4) = {c} = 2^{fmt_log2(c)}")
    check("log2 E17(128, 4) = 48.92", fmt_log2(c) == "48.92")
    check("2^48 < E17(128, 4) < 2^49", 2 ** 48 < c < 2 ** 49)
    check("2^52 < E17(295, 4) < 2^53", 2 ** 52 < a < 2 ** 53)
    check("threshold(128, 4) > 2^127", thr_sharp(128, 4) > 2 ** 127)
    check("E17 <= E15 for n >= 2, H >= 1 (constants)", CE <= 42000000 * 2 ** 5)
    # cap of the sharp window for H = 4
    lo, hi = 1, 10 ** 40
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if level(mid, 4) <= 10 ** 105:
            lo = mid
        else:
            hi = mid - 1
    print(f"    sharp window covers n <= {lo} for H = 4  (10^{len(str(lo)) - 1}-scale)")
    # the gap to the Collatz floor: the bound is 2^(-E17) with E17 >= 2^48.92; a cycle with
    # minimum >= 2^71 has a gap of size about m / 2^71.
    print("    gap to the floor: the bound 2^(-E17) is below 1 / 2^F for every F < E17;")
    print(f"    at the first admissible point E17 = 2^{fmt_log2(c)} against F = 71:")
    print(f"    the exponent is too large by a factor {c // 71} (= 2^{fmt_log2(c // 71)}).")
    check("E17(128, 4) > 71 (the bound is silent at the 2^71 floor)", c > 71)
    # what T17 would need: E17(n, H) < 71 has no solution with n >= 1
    check("E17(n, H) >= 63600000 > 71 for all n, H >= 1", CE > 71)


def main():
    section_a()
    section_b()
    section_c()
    section_d()
    if FAIL:
        print("FAILED:", FAIL)
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
