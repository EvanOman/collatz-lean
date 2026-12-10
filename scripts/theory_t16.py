#!/usr/bin/env python3
"""Certificates and searches for Theory Track T16
(Collatz/Theory/PrimeCancellationPadeAndPairWall.lean).

Pure standard library, well under 1 GiB of RAM, about 20 s.

    python3 scripts/theory_t16.py            verify every numeric certificate used by the Lean file
    python3 scripts/theory_t16.py --emit     also print the window certificates in Lean syntax

Checks tagged [exact] use integers / rationals only.  Checks tagged [float] are double-precision
evaluations with a visible margin; they document searches, the Lean proofs do not depend on them.

Sections
  1. the pair-factor walls 2.3958 / 2.1883 as conditions on the moving-shift exponent
  2. prime-cancellation Pade survey: (z; A, B, N) rows, Legendre/Kummer divisors, true gcds
  3. the overlapping-window game: potential inequality, tightness, budget constants
  4. chain ceilings: T13, T14 and T16 closing predicates at every floor
  5. one-sided continued-fraction windows and the exact ceilings 86 / 135
  6. T15's threshold with the exponent-one window as non-degeneracy input
  7. the all-height two-logarithm exponent (no change)
  8. the literal numerals of the Lean file, re-checked
"""
import random
import sys
from fractions import Fraction as Fr
from math import comb, gcd, log, log2

OK = []


def check(name, cond, kind="exact"):
    print("  [%s] [%s] %s" % ("ok" if cond else "FAIL", kind, name))
    if not cond:
        raise SystemExit("certificate failed: " + name)
    OK.append((name, kind))


def info(msg):
    print("       " + msg)


# --------------------------------------------------------------------------------------
# kernel logarithms (mirror of T13's serLoop / logSeriesLo / logSeriesHi / log2Lo ...)
# --------------------------------------------------------------------------------------

def ser_loop(a, b, n, D):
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
    slo, shi, thi = ser_loop(a, b, n, D)
    tail = thi * a // (b - a) + 1
    return max(slo - tail, 0), shi + tail


def log_enclosures(D, n1, n2):
    """(log2Lo, log2Hi, log3Lo, log3Hi) of T13: integer enclosures of 10^D log 2, 10^D log 3."""
    alo, ahi = log_series(1, 9, n1, D)
    blo, bhi = log_series(13, 256, n2, D)
    return 5 * alo + 2 * blo, 5 * ahi + 2 * bhi, 8 * alo + 3 * blo, 8 * ahi + 3 * bhi


DD, N1, N2 = 80, 90, 66
L2LO, L2HI, L3LO, L3HI = log_enclosures(DD, N1, N2)
TT = 10 ** DD
DELTA_LO, DELTA_HI = Fr(L3LO, L2HI), Fr(L3HI, L2LO)        # log 3 / log 2

# constants of the Lean file
DBAR = Fr(1584963, 1000000)      # upper bound for delta
EPS = Fr(584962, 1000000)        # lower bound for delta - 1
LAM = Fr(15414, 10000)           # per-circuit base
KAP = Fr(1541400, 1584963)       # LAM / DBAR
A_WIN = Fr(2083, 5)              # T14: X^5 <= 2^2083 M^34
L_WIN = Fr(34, 5)
SHIFT = 69


# --------------------------------------------------------------------------------------
# 1. walls
# --------------------------------------------------------------------------------------

def section_walls():
    print("\n== 1. The pair-factor walls as conditions on the moving-shift exponent mu ==")
    check("kernel enclosure: 1.584962 < log 3 / log 2 < 1.584963 (width %.1e)"
          % float(DELTA_HI - DELTA_LO),
          Fr(1584962, 10 ** 6) < DELTA_LO and DELTA_HI < DBAR and EPS < DELTA_LO - 1)
    old = lambda d, mu: d * d - (d - 1) / mu
    new = lambda d, mu: d * (d - (d - 1) / mu)
    lo, hi = DELTA_LO, DELTA_HI
    check("disjoint-pair factor delta^2 - (delta-1)/mu: mu = 7 -> 2.4286, mu = 6.8 -> 2.4261",
          Fr(24285, 10 ** 4) < old(lo, 7) and old(hi, 7) < Fr(24286, 10 ** 4)
          and Fr(24260, 10 ** 4) < old(lo, Fr(34, 5)) and old(hi, Fr(34, 5)) < Fr(24261, 10 ** 4))
    # old shape: need mu <= (delta-1)/(delta^2 - wall)
    w1, w2 = Fr(23958, 10 ** 4), Fr(21883, 10 ** 4)
    need1 = ((lo - 1) / (hi * hi - w1), (hi - 1) / (lo * lo - w1))
    need2 = ((lo - 1) / (hi * hi - w2), (hi - 1) / (lo * lo - w2))
    check("disjoint-pair shape: 2.3958 needs mu <= %.4f, 2.1883 needs mu <= %.4f"
          % (float(need1[1]), float(need2[1])),
          Fr(502, 100) < need1[0] and need1[1] < Fr(503, 100)
          and Fr(180, 100) < need2[0] and need2[1] < Fr(181, 100))
    check("overlapping-window factor delta (delta - (delta-1)/mu): mu = 6.8 -> (2.3757, 2.3758), "
          "mu = 7 -> (2.3796, 2.3797)",
          Fr(23757, 10 ** 4) < new(lo, Fr(34, 5)) and new(hi, Fr(34, 5)) < Fr(23758, 10 ** 4)
          and Fr(23796, 10 ** 4) < new(lo, 7) and new(hi, 7) < Fr(23797, 10 ** 4))
    check("Lean base 1.5414: DBAR (DBAR - EPS/L) = %.6f <= 1.5414^2 = %.8f < 2.3958"
          % (float(DBAR * (DBAR - EPS / L_WIN)), float(LAM ** 2)),
          DBAR * (DBAR - EPS / L_WIN) <= LAM ** 2 and LAM ** 2 < w1 and LAM ** 2 == Fr(237591396, 10 ** 8))
    check("1.5414^2 = 2.37591396 is below 2.4286, 2.4261 and 2.3958 and above 2.1883",
          w2 < LAM ** 2 < w1 < Fr(24261, 10 ** 4) < Fr(24286, 10 ** 4))
    # new shape: wall w needs mu <= delta (delta-1) / (delta^2 - w)
    n1 = (lo * (lo - 1) / (hi * hi - w1), hi * (hi - 1) / (lo * lo - w1))
    n2 = (lo * (lo - 1) / (hi * hi - w2), hi * (hi - 1) / (lo * lo - w2))
    check("overlapping shape: 2.3958 needs only mu <= %.3f; 2.1883 needs mu <= %.3f "
          "(the survey of section 2 finds nothing below 5.2)" % (float(n1[1]), float(n2[1])),
          Fr(797, 100) < n1[0] and n1[1] < Fr(798, 100) and Fr(286, 100) < n2[0] and n2[1] < Fr(287, 100))
    info("so T13's mu = 7 and T14's mu = 6.8 are both already below the 7.97 needed in the new shape")


# --------------------------------------------------------------------------------------
# 2. prime-cancellation Pade survey
# --------------------------------------------------------------------------------------
#
# Pade [A/B] of (1 - z)^N:   P(z) - (1 - z)^N Q(z) = O(z^(A+B+1)),
#     P = sum_{j<=A} (-1)^j C(N+B, j) C(A+B-j, B) z^j,   Q = sum_{j<=B} C(N-A-1+j, j) C(A+B-j, A) z^j.
# At z = s/t with 1 - z = S/T this gives  T^N P' - S^N Q' = E'  in integers.  For a pair
# T^N a, S^N b at distance <= M the identity  T^N (b P' - a Q') = E' b + (S^N b - T^N a) Q'  gives
# T^N <= |E'| b + M |Q'|.  The larger block carries the bounded cofactor, so with G | P', Q', E':
#     T > S:  1 <= const * M * max(|Q'| / T^N, |E'| / S^N) / G,
#     T < S:  1 <= const * M * max(|Q'|, |E'|) / (T^N G),
# i.e. u^N <= const * M, and the moving-shift exponent is mu = 1 + log(max(T,S)^N) / log(u^N).

def pade_row(A, B, N):
    P = [(-1) ** j * comb(N + B, j) * comb(A + B - j, B) for j in range(A + 1)]
    Q = [comb(N - A - 1 + j, j) * comb(A + B - j, A) for j in range(B + 1)]
    return P, Q


def row_data(A, B, N, zn, zd):
    P, Q = pade_row(A, B, N)
    m = max(A, B)
    Pv = sum(c * zn ** j * zd ** (m - j) for j, c in enumerate(P))
    Qv = sum(c * zn ** j * zd ** (m - j) for j, c in enumerate(Q))
    T, S = zd, zd - zn
    E = T ** N * Pv - S ** N * Qv
    gc = 0
    for c in Q:
        gc = gcd(gc, c)
    return Pv, Qv, E, T, S, gc, gcd(Pv, Qv)


def row_mu(A, B, N, zn, zd):
    """(mu without divisor, mu with the coefficient gcd, mu with the true gcd of the values)."""
    Pv, Qv, E, T, S, gc, g = row_data(A, B, N, zn, zd)
    big = max(T, S)
    out = []
    for G in (1, gc, g):
        q, e = max(abs(Qv) // G, 1), max(abs(E) // G, 1)
        if T > S:      # cofactor of T^N bounded, cofactor of S^N of size (T/S)^N
            lu = -max(log(q) - N * log(T), log(e) - N * log(S))
        else:          # cofactor of S^N bounded
            lu = N * log(T) - log(max(q, e))
        out.append(float("inf") if lu <= 0 else 1 + N * log(big) / lu)
    return out


def legendre(n, p):
    s = 0
    while n:
        n //= p
        s += n
    return s


def section_pade():
    print("\n== 2. Prime-cancellation Pade survey ==")
    # (a) the Pade identity itself, exactly
    ok = True
    for (A, B, N) in [(3, 5, 12), (5, 5, 9), (4, 2, 11), (6, 7, 10)]:
        P, Q = pade_row(A, B, N)
        one = [(-1) ** j * comb(N, j) for j in range(N + 1)]
        R = [0] * (len(one) + len(Q) - 1)
        for i, x in enumerate(one):
            for j, y in enumerate(Q):
                R[i + j] += x * y
        diff = [(P[i] if i < len(P) else 0) - R[i] for i in range(len(R))]
        ok &= all(v == 0 for v in diff[:A + B + 1]) and diff[A + B + 1] != 0
    check("P - (1-z)^N Q vanishes to order exactly A+B+1 for the closed-form [A/B] rows", ok)
    # (b) Legendre / Kummer: for the (5:4) rows the p-adic valuation of the coefficient gcd is the
    #     double-carry count, for every prime p > sqrt(14 r)
    ok, cnt = True, 0
    for r in (6, 11, 17, 24):
        for (n, b) in ((5 * r - 1, 4 * r), (5 * r, 4 * r - 1)):
            coeffs = [comb(b + j, j) * comb(2 * n - j, n) for j in range(n + 1)]
            g = 0
            for c in coeffs:
                g = gcd(g, c)
            for p in range(2, 14 * r):
                if any(p % q == 0 for q in range(2, int(p ** 0.5) + 1)) or p * p <= 2 * n + b + 1:
                    continue
                v = 0
                while g % p ** (v + 1) == 0:
                    v += 1
                dc = 1 if (2 * n + b + 1) // p - 2 * (n // p) - b // p >= 2 else 0
                ok &= (v == dc)
                cnt += 1
    check("(5:4) rows: v_p(gcd of Q-coefficients) = [double carry] for all %d primes p > sqrt(2n+b+1), "
          "r in {6, 11, 17, 24}" % cnt, ok)
    # (c) the true gcd of the evaluated pair (P', Q') against the coefficient gcd
    N = 360
    base = row_mu(200, 200, N, 1, 9)
    info("(5:4) at N = %d, z = 1/9: mu = %.2f (no divisor), %.3f (coefficient gcd), %.3f (true gcd)"
         % (N, base[0], base[1], base[2]))
    # (d) survey over z and asymmetric degrees
    pts = [("1/9", 1, 9), ("-1/8", -1, 8), ("1/3", 1, 3), ("1/4", 1, 4), ("-1/3", -1, 3),
           ("8/9", 8, 9), ("13/256", 13, 256)]
    best_all = {}
    for (nm, zn, zd) in pts:
        res = []
        Nz = 360 if abs(zd) < 100 else 180
        for a in range(40, 96, 5):
            for b in range(30, 100, 5):
                A, B = a * Nz // 100, b * Nz // 100
                if A > Nz - 1:
                    continue
                m0, mc, mg = row_mu(A, B, Nz, zn, zd)
                res.append((mg, mc, m0, a, b))
        res.sort()
        best_all[nm] = res[0]
        mg, mc, m0, a, b = res[0]
        if mg == float("inf"):
            info("z = %-7s no row with a finite exponent" % nm)
        else:
            info("z = %-7s best (A/N, B/N) = (%.2f, %.2f): mu = %.2f (no divisor), %.3f (coefficient gcd), "
                 "%.3f (true gcd)" % (nm, a / 100, b / 100, m0, mc, mg))
    # refinement around the diagonal optimum at z = 1/9, at twice the degree
    N2 = 720
    res = []
    for a in range(50, 61, 2):
        for b in range(50, 61, 2):
            m0, mc, mg = row_mu(a * N2 // 100, b * N2 // 100, N2, 1, 9)
            res.append((mg, mc, m0, a, b))
    res.sort()
    mg, mc, m0, a, b = res[0]
    info("z = 1/9 at N = %d: best (A/N, B/N) = (%.2f, %.2f): mu = %.3f (true gcd), %.3f (coefficient gcd)"
         % (N2, a / 100, b / 100, mg, mc))
    overall = min(min(v[0] for v in best_all.values()), mg, base[2])
    check("no surveyed row (7 evaluation points, asymmetric degrees, true gcd of the values) has "
          "mu <= 5.03: least finite-N value %.3f; the disjoint-pair wall 2.3958 is out of reach of "
          "this method" % overall, overall > 5.03, "float")
    check("the best rows are diagonal or next to it, at z = 1/9 and its mirror -1/8, near "
          "A = B = 0.55 N: the (5:4)/(11:9) family of T11-T14",
          best_all["1/9"][3] == best_all["1/9"][4] == 55 and best_all["-1/8"][:3] == best_all["1/9"][:3]
          and abs(a - b) <= 2 and 52 <= a <= 58, "float")
    check("z = 1/3, 1/4, -1/3, 8/9, 13/256 give no row with exponent below 7",
          all(best_all[k][0] > 7 for k in ("1/3", "1/4", "-1/3", "8/9", "13/256")), "float")
    d = float(DELTA_LO)
    info("at mu = %.2f: disjoint-pair factor %.4f (> 2.3958), overlapping factor %.4f"
         % (overall, d * d - (d - 1) / overall, d * (d - (d - 1) / overall)))
    info("these are finite-N values and are optimistic: small primes inflate the gcd by a factor "
         "exp(o(N)); T14's asymptotic double-carry ceilings are 5.44 at 11:9 and 5.48 at 5:4")


# --------------------------------------------------------------------------------------
# 3. the overlapping-window game
# --------------------------------------------------------------------------------------

def potR(h, c):
    u = DBAR * h - EPS * c
    return u if h <= A_WIN + L_WIN * c else KAP * u


def section_game():
    print("\n== 3. Overlapping moving-shift windows: potential and tightness ==")
    check("kappa = 1.5414 / 1.584963 = 1541400/1584963", KAP == LAM / DBAR and KAP < 1)
    # the five numeric facts behind potR_step
    cov = DBAR - EPS / L_WIN
    check("slope facts: D - eps/L <= lam*kappa, D - eps/(D L) <= lam, lam <= 2",
          cov <= LAM * KAP and DBAR - EPS / (DBAR * L_WIN) <= LAM and LAM <= 2)
    c0 = (LAM - 1) * SHIFT
    check("constant facts: eps A/L + (D - eps/L) = %.4f <= (lam - 1) * 69 = %.4f, "
          "lam ((D - lam) A + 1) = %.2f <= it"
          % (float(EPS * A_WIN / L_WIN + cov), float(c0), float(LAM * ((DBAR - LAM) * A_WIN + 1))),
          EPS * A_WIN / L_WIN + cov <= c0 and LAM * ((DBAR - LAM) * A_WIN + 1) <= c0)
    # randomized exact test of the single-step inequality
    rng = random.Random(16)
    worst = None
    n_ok = 0
    for _ in range(60000):
        h = Fr(rng.randint(1, 4000 * 64), 64)
        w = (h - A_WIN) / L_WIN
        c = rng.choice([Fr(0), Fr(rng.randint(0, 64 * 600), 64), max(w, 0), max(w, 0) + Fr(1, 64),
                        max(w - Fr(1, 64), 0)])
        kind = rng.choice("cfn")
        f = Fr(1)
        if kind == "c" and not h <= A_WIN + L_WIN * c:
            continue
        if kind == "f":
            f = max(Fr(1), w) + rng.choice([0, Fr(1, 3)])
        hmax = DBAR * h - EPS * c - (f - 1)
        if hmax < 0:
            continue
        hn = hmax * rng.choice([1, 1, Fr(9, 10), Fr(1, 2)])
        wn = (hn - A_WIN) / L_WIN
        cn = rng.choice([Fr(0), max(wn, 0), max(wn, 0) + Fr(1, 64), max(wn - Fr(1, 64), 0),
                         Fr(rng.randint(0, 64 * 600), 64), max(w, 0)])
        if kind == "n":
            cn = max(cn, w, 0)
        # window of the pair: h <= A + L f  or  h <= A + L max(c, c')
        if not (h <= A_WIN + L_WIN * f or h <= A_WIN + L_WIN * max(c, cn)):
            continue
        gap = LAM * (potR(h, c) + SHIFT) - (potR(hn, cn) + SHIFT)
        n_ok += 1
        if worst is None or gap < worst:
            worst = gap
    check("potR(h', c') + 69 <= 1.5414 (potR(h, c) + 69) on %d random rational states satisfying the "
          "edge and window constraints (least slack %.4f)" % (n_ok, float(worst)), worst >= 0)
    # tightness: the alternating strategy attains D (D - eps/L) per two circuits
    h = Fr(500)
    ok = True
    for _ in range(12):
        c1 = (DBAR * h - A_WIN) / L_WIN          # cofactor of the second circuit
        h1 = DBAR * h                            # edge with c = 0, f = 1, equality
        h2 = DBAR * h1 - EPS * c1                # edge with f = 1, equality
        ok &= h <= A_WIN + L_WIN * max(Fr(0), c1)            # window of the pair (0, 1)
        ok &= h1 <= A_WIN + L_WIN * max(c1, Fr(0))           # window of the pair (1, 2)
        ok &= h2 == DBAR * (DBAR - EPS / L_WIN) * h + EPS * A_WIN / L_WIN
        h = h2
    check("tightness: cofactor (D h - A)/L on every second circuit satisfies both windows and gives "
          "h'' = D (D - eps/L) h + eps A/L exactly; the factor cannot be improved from these "
          "inequalities", ok)
    # budget constants
    g = (1 / KAP) / (LAM * (LAM - 1))
    check("budget constants: D^2/(lam^2 (lam-1)) = %.6f <= 1.953, 69 D/(lam^2 (lam-1)) = %.4f <= 85.02"
          % (float(g * DBAR), float(g * SHIFT)), g * DBAR <= Fr(1953, 1000) and g * SHIFT <= Fr(8502, 100))


# --------------------------------------------------------------------------------------
# 4. chain ceilings
# --------------------------------------------------------------------------------------

def closes_lin(c, m, F):       # Wave13D.closesLin
    return (c * m * (41 * m * (F + 1))) ** 2 * 24286 ** m <= 4 ** F * 10000 ** m


def closes_lin14(c, m, F):     # Wave14D.closesLin14
    return (c * m * (44 * m * (F + 1))) ** 2 * 24261 ** m <= 4 ** F * 10000 ** m


def closes16(c, m, F):         # T16
    return c * m * (1953 * (F + 1) + 85020) * 15414 ** m <= 2 ** F * (1000 * 10000 ** m)


def budget16_le(m, F, K):
    return (1953 * (F + 1) + 85020) * 15414 ** m <= K * (1000 * 10000 ** m)


def budget16_lt(m, F, K):
    return (1953 * (F + 1) + 85020) * 15414 ** m < K * (1000 * 10000 ** m)


def ceiling(pred, F, top=600):
    m = 0
    while m < top and pred(m + 1, F):
        m += 1
    return m


def section_chain():
    print("\n== 4. Chain ceilings with the same window 1/(82 K) ==")
    c13 = {F: ceiling(lambda m, F: closes_lin(82, m, F), F) for F in range(0, 401)}
    c14 = {F: ceiling(lambda m, F: closes_lin14(82, m, F), F) for F in range(0, 401)}
    c16 = {F: ceiling(lambda m, F: closes16(82, m, F), F) for F in range(0, 401)}
    check("Wave 14D's counts reproduced: T13 = T14 = 64 at 2^71 and 106 at 2^100",
          c13[71] == c14[71] == 64 and c13[100] == c14[100] == 106)
    check("T16 chain: exactly 80 circuits at 2^71 (81 fails) and 125 at 2^100 (126 fails)",
          c16[71] == 80 and c16[100] == 125 and closes16(82, 80, 71) and not closes16(82, 81, 71)
          and closes16(82, 125, 100) and not closes16(82, 126, 100))
    check("budgets stay inside the 10^105 window: m = 81 at F = 71, m = 126 at F = 100",
          budget16_le(81, 71, 10 ** 105) and budget16_le(126, 100, 10 ** 105))
    check("floor form: closes16 is monotone in F and the budgets of m = 80 / 125 at height 10^80 are "
          "inside 10^105 (t16_window_ceiling_71, t16_window_ceiling_100)",
          all(closes16(82, 80, F) for F in range(71, 400)) and all(closes16(82, 125, F) for F in range(100, 400))
          and budget16_le(80, 10 ** 80, 10 ** 105) and budget16_le(125, 10 ** 80, 10 ** 105))
    # where the gain comes from: base only (T14 prefactor 44 m (F+1), base 1.5414) and prefactor only
    # (T16 prefactor, pair factor 2.4261)
    base_only = lambda m, F: 82 * m * (44 * m * (F + 1)) * 15414 ** m <= 2 ** F * 10000 ** m
    pref_only = lambda m, F: ((82 * m * (1953 * (F + 1) + 85020)) ** 2 * 24261 ** m
                              <= 4 ** F * 1000 ** 2 * 10000 ** m)
    check("decomposition of the gain: base 1.5414 with T14's prefactor closes 65 at 2^71 and 108 at "
          "2^100; T16's prefactor with T14's pair factor 2.4261 closes 79 and 122; both: 80 and 125",
          ceiling(base_only, 71) == 65 and ceiling(base_only, 100) == 108
          and ceiling(pref_only, 71) == 79 and ceiling(pref_only, 100) == 122)
    mono = all((not closes_lin(82, m, F) or closes16(82, m, F))
               and (not closes_lin14(82, m, F) or closes16(82, m, F))
               for F in range(0, 201) for m in range(0, 301))
    check("T16 closes everything T13 or T14 closes, for every floor exponent F <= 200 and m <= 300", mono)
    first = min(F for F in range(401) if c16[F] > max(c13[F], c14[F]))
    check("T16 is strictly ahead of both at every floor F >= %d (through F = 400)" % first,
          all(c16[F] > max(c13[F], c14[F]) for F in range(first, 401)))
    info("floor   T13   T14   T16")
    for F in (36, 44, 61, 68, 71, 84, 99, 100, 128, 163, 200, 364):
        info("2^%-4d  %4d  %4d  %4d" % (F, c13[F], c14[F], c16[F]))
    info("bits per circuit: T13 %.5f, T14 %.5f, T16 %.5f"
         % (log2(2.4286) / 2, log2(2.4261) / 2, log2(float(LAM))))
    return c16


# --------------------------------------------------------------------------------------
# 5. one-sided continued-fraction windows
# --------------------------------------------------------------------------------------

def convergents(n):
    lo, hi = DELTA_LO, DELTA_HI
    qs = []
    for _ in range(n):
        a = lo.numerator // lo.denominator
        if hi.numerator // hi.denominator != a:
            break
        qs.append(a)
        lo, hi = 1 / (hi - a), 1 / (lo - a)
    conv, p0, q0, p1, q1 = [], 1, 0, qs[0], 1
    conv.append((p1, q1))
    for a in qs[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        conv.append((p1, q1))
    return qs, conv


def one_sided_check(P1, Q1, P2, Q2, j, R):
    """Mirror of the Lean `oneSidedCheck 80 90 66 P1 Q1 P2 Q2 j R`."""
    det = (P1 * Q2 == P2 * Q1 + 1) or (P1 * Q2 + 1 == P2 * Q1)
    neg2 = P2 * L2HI <= Q2 * L3LO
    low = max((P1 + j * P2) * L2LO - (Q1 + j * Q2) * L3HI, 0)
    return det and 0 < Q2 and neg2 and TT <= R * low


def small_form_check(P, Q, R):
    """Mirror of the Lean `smallFormCheck 80 90 66 P Q R`: 0 < P log 2 - Q log 3 < 1/R."""
    return Q * L3HI < P * L2LO and R * max(P * L2HI - Q * L3LO, 0) < TT


def closes_local(Q1, Q2, j, R, m, F):
    return budget16_lt(m, F, Q1 + (j + 1) * Q2) and m * R <= 2 ** F


def best_local(conv, F, top=400):
    """Largest m such that every m' <= m is closed by some one-sided window."""
    best, cert = 0, None
    for m in range(1, top):
        found = None
        for i in range(len(conv) - 1):
            P1, Q1 = conv[i]
            P2, Q2 = conv[i + 1]
            if not P2 * L2HI <= Q2 * L3LO:        # need l1 > 0 >= l2
                continue
            for j in range(0, 60):
                low = (P1 + j * P2) * L2LO - (Q1 + j * Q2) * L3HI
                if low <= 0:
                    break
                R = -(-TT // low)
                if closes_local(Q1, Q2, j, R, m, F):
                    found = (P1, Q1, P2, Q2, j, R)
                    break
            if found:
                break
        if not found:
            break
        best, cert = m, found
    return best, cert


def section_local(emit):
    print("\n== 5. One-sided continued-fraction windows ==")
    qs, conv = convergents(70)
    check("partial quotients of log 3 / log 2 from the 80-digit kernel enclosure: %d certified, "
          "starting 1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55" % len(qs),
          qs[:15] == [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55] and len(qs) >= 60)
    out = {}
    for F, want in ((71, 86), (100, 135)):
        m, cert = best_local(conv, F)
        P1, Q1, P2, Q2, j, R = cert
        check("floor 2^%d: one-sided windows close every m <= %d" % (F, m), m == want)
        check("  certificate (index %d, j = %d): K < Q1 + %d Q2 = 2^%.2f gives a positive form >= 1/R, "
              "R = 2^%.2f; oneSidedCheck and closesLocal hold at m = %d"
              % (conv.index((P1, Q1)), j, j + 1, log2(Q1 + (j + 1) * Q2), log2(R), m),
              one_sided_check(P1, Q1, P2, Q2, j, R) and closes_local(Q1, Q2, j, R, m, F))
        # witness that m + 1 is not closable: a positive form below (m+1)/2^F inside the budget at h = F
        Pw, Qw = P1 + (j + 1) * P2, Q1 + (j + 1) * Q2
        Rw = 2 ** F // (m + 1) + 1
        inside = Qw * 1000 * 10000 ** (m + 1) <= (1953 * F + 85020) * 15414 ** (m + 1)
        check("  m = %d is not closable: K = Q1 + %d Q2 has 0 < S log 2 - K log 3 < %d / 2^%d and "
              "K <= budget(m = %d, h = %d)" % (m + 1, j + 1, m + 1, F, m + 1, F),
              small_form_check(Pw, Qw, Rw) and inside and Rw * (m + 1) > 2 ** F)
        out[F] = (cert, (Pw, Qw, Rw), m)
        if emit:
            print("-- floor 2^%d: oneSidedCheck 80 90 66 %d %d %d %d %d %d" % (F, P1, Q1, P2, Q2, j, R))
            print("--            smallFormCheck 80 90 66 %d %d %d" % (Pw, Qw, Rw))
    info("two-sided windows (K < Q2 only) give 86 and 133; the sign of the cycle form is worth 2 circuits "
         "at 2^100")
    return out


# --------------------------------------------------------------------------------------
# 6. T15's threshold
# --------------------------------------------------------------------------------------

def thr_old(n, H):
    return 8192 * 450 ** 40 * n ** 120 * H ** 41


def thr_new(n, H, c=82):
    return 8 * c * 450 ** 8 * n ** 24 * H ** 9


def first_n(thr, H):
    n = 1
    while not thr(n, H) + 1 < 2 ** n:
        n += 1
    return n


def section_threelog():
    print("\n== 6. T15's threshold with the exponent-one window as non-degeneracy input ==")
    # facts used by the Lean proof
    ok = True
    for n in (1, 7, 200, 300, 5000):
        for H in (4, 9, 1000):
            rho = 450 * n ** 3 * H
            A = 2 * (rho ** 2) ** 2
            K0, L = 7000000 * n ** 7 * H ** 3, 2 * n ** 2
            t = thr_new(n, H)
            ok &= 82 * A * A * (H + 3) <= t and (3 * rho ** 2) ** 4 <= t and K0 * (K0 * L) <= t
            ok &= 2 * L * rho ** 2 <= t and 3 * (H + 1) <= t and rho ** 2 <= t
    check("656 * 450^8 n^24 H^9 dominates 82 A^2 (H+3), (3 rho^2)^4, K0^2 L, 2 L rho^2 on sample (n, H)", ok)
    check("n >= 200 is forced: 2^96 <= 656 * 450^8 * 4^9 and 2^200 <= 656 * 450^8 * 97^24 * 4^9",
          2 ** 96 <= 656 * 450 ** 8 * 4 ** 9 and 2 ** 200 <= 656 * 450 ** 8 * 97 ** 24 * 4 ** 9)
    rows = []
    for H in (4, 8, 64, 1024, 10 ** 6):
        rows.append((H, first_n(thr_old, H), first_n(thr_new, H),
                     first_n(lambda n, H: thr_new(n, H, 12000), H)))
    check("first bit length with an admissible m, H = 4: 1740 (T15) -> 295 (window 82) / 303 (window 12000)",
          rows[0] == (4, 1740, 295, 303))
    info("H        T15    T16 (82)   T16 (12000)")
    for H, a, b, c in rows:
        info("%-8d %-6d %-10d %d" % (H, a, b, c))
    # range of validity of the level hypothesis
    nmax = 1
    while 2 * (450 * (2 * nmax) ** 3 * 4) ** 4 <= 10 ** 105:
        nmax *= 2
    lo, hi = nmax, 2 * nmax
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if 2 * (450 * mid ** 3 * 4) ** 4 <= 10 ** 105:
            lo = mid
        else:
            hi = mid
    check("level 2 (450 n^3 H)^4 <= 10^105 holds for H = 4 up to n = %d (m up to 2^%d)" % (lo, lo),
          lo >= 4 * 10 ** 7)
    info("exponents: 8192 * 450^40 n^120 H^41  ->  656 * 450^8 n^24 H^9 (window 82), "
         "96000 * 450^8 n^24 H^9 (window 12000)")


# --------------------------------------------------------------------------------------
# 7. the all-height two-log exponent
# --------------------------------------------------------------------------------------

def section_twolog():
    print("\n== 7. All-height two-logarithm exponent ==")
    need = lambda e: Fr(174) / (e - Fr(884, 100))
    check("gluing 10^-174 / K^8.84 to a window needs height 10^N with N >= 174/(e - 8.84): "
          "e = 8.89 -> 3480 (available: 3500), 8.88 -> 4350, 8.86 -> 8700",
          need(Fr(889, 100)) == 3480 and need(Fr(888, 100)) == 4350 and need(Fr(886, 100)) == 8700)
    info("T16 adds no two-log Pade input, so log(4/3) / K^8.89 is unchanged")


# --------------------------------------------------------------------------------------
# 8. the literal numerals of the Lean file
# --------------------------------------------------------------------------------------

LEAN_71 = (630118245525664765, 397560349370386783, 6724555128221608268, 4242721909926539673, 0,
           6592538796884170119)
LEAN_100 = (3864812267597295609689840565, 2438425051595107335801557824,
            4693379534815017050757210536, 2961192793318160248825795741, 1,
            7473217968876085168632088020)
LEAN_W71 = (7354673373747273033, 4640282259296926456, 27140037257871524217)
LEAN_W100 = (13251571337227329711204261637, 8360810638231427833453149306,
             9320960295795804422769876511)


def inside_budget16(K, m, F):   # Lean insideBudget16
    return K * (1000 * 10000 ** m) <= (1953 * F + 85020) * 15414 ** m


def section_lean(local):
    print("\n== 8. The literal numerals of the Lean file ==")
    check("the emitted certificates are the ones hard-coded in the Lean file",
          local[71][0] == LEAN_71 and local[100][0] == LEAN_100
          and local[71][1] == LEAN_W71 and local[100][1] == LEAN_W100)
    for F, m, cert, wit in ((71, 86, LEAN_71, LEAN_W71), (100, 135, LEAN_100, LEAN_W100)):
        P1, Q1, P2, Q2, j, R = cert
        Pw, Qw, Rw = wit
        check("floor 2^%d: oneSidedCheck, closesLocal at m = %d, window range Q1 + %d Q2 = %d"
              % (F, m, j + 1, Qw),
              one_sided_check(*cert) and closes_local(Q1, Q2, j, R, m, F) and Q1 + (j + 1) * Q2 == Qw)
        check("floor 2^%d: smallFormCheck, insideBudget16 and 2^%d <= %d R' for the witness at m = %d"
              % (F, F, m + 1, m + 1),
              small_form_check(*wit) and inside_budget16(Qw, m + 1, F) and 2 ** F <= (m + 1) * Rw)
    lo, hi = Fr(1584962, 10 ** 6), DBAR
    check("wall constants of Section 4: delta^2 - 2.3958 >= 0.116304, delta^2 - 2.1883 >= 0.323804, "
          "0.92714 <= delta^2 - delta <= 0.927146 on the six-digit enclosure",
          lo * lo - Fr(23958, 10 ** 4) >= Fr(116304, 10 ** 6)
          and lo * lo - Fr(21883, 10 ** 4) >= Fr(323804, 10 ** 6)
          and hi * hi - lo <= Fr(927146, 10 ** 6) and lo * lo - hi >= Fr(927140, 10 ** 6))
    check("wall bounds of Section 4: 0.584963/0.116304 <= 5.03, 0.584963/0.323804 <= 1.81, "
          "0.927146/0.116304 <= 7.98, 0.927146/0.323804 <= 2.87, 2.512104 - 0.92714/7.97 <= 2.3958",
          Fr(584963, 116304) <= Fr(503, 100) and Fr(584963, 323804) <= Fr(181, 100)
          and Fr(927146, 116304) <= Fr(798, 100) and Fr(927146, 323804) <= Fr(287, 100)
          and hi * hi - Fr(927140, 10 ** 6) / Fr(797, 100) <= Fr(23958, 10 ** 4))
    check("t16_game_rate_le and t14_disjoint_pair_factor_gt_wall on the six-digit enclosure",
          hi * hi * Fr(29, 34) + hi * Fr(5, 34) <= LAM ** 2
          and Fr(23958, 10 ** 4) < lo * lo - (hi - 1) / L_WIN)
    check("t16_first_bit_length: no n < 295 (resp. n < 1740) has thr(n, 4) + 1 < 2^n; n = 295 "
          "(resp. 1740) has; level at n = 295 is inside 10^105",
          all(2 ** n <= thr_new(n, 4) + 1 for n in range(295)) and thr_new(295, 4) + 1 < 2 ** 295
          and 2 * (450 * 295 ** 3 * 4) ** 4 <= 10 ** 105
          and all(2 ** n <= thr_old(n, 4) + 1 for n in range(1740)) and thr_old(1740, 4) + 1 < 2 ** 1740)
    check("thr_facts_window numerals: 656 = 8 * 82, 96000 = 8 * 12000, 81 <= 656, "
          "2 * 7000000^2 <= 656 * 450^8, 2^96 <= 656 * 450^8 * 4^9, 2^200 <= 656 * 450^8 * 97^24 * 4^9",
          656 == 8 * 82 and 96000 == 8 * 12000 and 2 * 7000000 ** 2 <= 656 * 450 ** 8
          and 2 ** 96 <= 656 * 450 ** 8 * 4 ** 9 and 2 ** 200 <= 656 * 450 ** 8 * 97 ** 24 * 4 ** 9)


def main():
    emit = "--emit" in sys.argv
    section_walls()
    section_pade()
    section_game()
    section_chain()
    local = section_local(emit)
    section_threelog()
    section_twolog()
    section_lean(local)
    ne = sum(1 for _, k in OK if k == "exact")
    print("\nall %d checks passed (%d exact, %d float)" % (len(OK), ne, len(OK) - ne))


if __name__ == "__main__":
    main()
