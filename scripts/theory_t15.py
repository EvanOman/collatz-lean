#!/usr/bin/env python3
"""Certificates, countermodels and crossover tables for Theory Track T15
(Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean).

Pure standard library, well under 1 GiB of RAM.

    python3 scripts/theory_t15.py

Checks tagged [exact] use integers / rationals / arithmetic modulo a prime only.  Checks tagged
[float] are double-precision evaluations with a visible margin; the Lean proofs do not depend
on them.

Sections
  1. parameter arithmetic behind `three_log_baker_unconditional`
  2. geometry of the Collatz point set (injectivity, lines, non-degeneracy)
  3. the zero estimate on small instances: full rank when the hypotheses hold
  4. countermodels: the non-degeneracy hypothesis cannot be dropped
  5. the eliminant and the planar estimate on small instances
  6. analytic budget in bits, real-constant inequalities
  7. crossover with T14's two-sided bound, range of validity
  8. consistency with the Lean source
"""
import itertools
import math
import os
import random
import re
import sys
import time
from fractions import Fraction as Fr

sys.set_int_max_str_digits(10 ** 6)

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "Collatz", "Theory", "ThreeLogZeroEstimateAndBaker.lean")
OK = []


def check(name, cond, kind="exact"):
    print("  [%s] [%s] %s" % ("ok" if cond else "FAIL", kind, name))
    OK.append((bool(cond), kind, name))


def log2i(x):
    """log2 of a huge positive integer as a float."""
    b = x.bit_length()
    if b <= 900:
        return math.log2(x)
    return (b - 900) + math.log2(x >> (b - 900))


# ---------------------------------------------------------------------------------------------
# 1. parameter arithmetic
# ---------------------------------------------------------------------------------------------

def params(n, H):
    K0p = 3500000 * n ** 7 * H ** 3
    K0 = 2 * K0p
    L = 2 * n ** 2
    rho = 450 * n ** 3 * H
    nu = rho ** 2
    Theta = 2 * rho ** 3 + 2 * rho
    R1 = nu + L - 2
    R2 = nu - 1
    Rs = R1 + R2
    W = 2 * n * K0
    N = K0 * (K0 * L)
    Thr = 8192 * 450 ** 40 * n ** 120 * H ** 41
    E = 42000000 * n ** 8 * H ** 3
    return dict(K0p=K0p, K0=K0, L=L, rho=rho, nu=nu, Theta=Theta, R1=R1, R2=R2, Rs=Rs, W=W, N=N,
                Thr=Thr, E=E)


def count_ok(p):
    K = p["K0"] - 1
    return p["L"] * (K + (K + K)) * (p["nu"] + 1 + p["Theta"]) < p["nu"] ** 3


def budget_ok(n, H, p):
    lhs = n + (1 + (5 * n + 12) * p["K0p"] + 3 * (4 * p["L"] * H * p["Rs"])) + H * p["R2"] * p["L"]
    return lhs < 2 * p["W"] - 6


def schwarz_exponent2(N, W):
    return sum(max(0, N - (T + 1) * T // 2) for T in range(1, W + 1))


def section1():
    print("1. parameter arithmetic (K0 = 7e6 n^7 H^3, L = 2 n^2, rho = 450 n^3 H, nu = rho^2)")
    ns = [1, 2, 3, 10, 199, 200, 201, 1000, 1760, 10 ** 4, 10 ** 6]
    Hs = [1, 2, 3, 4, 5, 16, 1000, 10 ** 6]
    grid = [(n, H, params(n, H)) for n in ns for H in Hs]
    check("count: L(3(K0-1))(nu+1+Theta) < nu^3 on %d grid points (n, H >= 1)" % len(grid),
          all(count_ok(p) for _, _, p in grid))
    check("Theta: (2 nu + 1)^3 <= 2 Theta^2 for rho = 1..3000 and on the grid",
          all((2 * r * r + 1) ** 3 <= 2 * (2 * r ** 3 + 2 * r) ** 2 for r in range(1, 3001))
          and all((2 * p["nu"] + 1) ** 3 <= 2 * p["Theta"] ** 2 for _, _, p in grid))
    check("W^2 = 2N and 42000000 n^8 H^3 = 3W on the grid",
          all(p["W"] ** 2 == 2 * p["N"] and p["E"] == 3 * p["W"] for _, _, p in grid))
    check("Rs + 3 = 2 nu + L, Rs <= 3 nu, L <= nu, R2 <= R1 on the grid",
          all(p["Rs"] + 3 == 2 * p["nu"] + p["L"] and p["Rs"] <= 3 * p["nu"]
              and p["L"] <= p["nu"] and p["R2"] <= p["R1"] for _, _, p in grid))
    check("budget exponents: n + E1 + E2 < 2W - 6 on all grid points with n >= 200",
          all(budget_ok(n, H, p) for n, H, p in grid if n >= 200))
    first = {}
    for H in (1, 4, 1000):
        ok = [budget_ok(n, H, params(n, H)) for n in range(1, 401)]
        first[H] = ok.index(True) + 1
        check("budget exponents, H = %d: fails for n < %d, holds for %d <= n <= 400"
              % (H, first[H], first[H]), all(ok[first[H] - 1:]) and not any(ok[:first[H] - 1]))
    # threshold consequences
    def thr_ok(n, H, p):
        T = p["Thr"]
        return (p["nu"] <= T and (3 * p["nu"]) ** 4 <= T and p["N"] <= T
                and 2 * p["L"] * p["nu"] <= T and 6 * H <= T and 2 ** 200 <= T
                and 4 * (2 * p["nu"] ** 2) ** 10 * (2 * H) == T
                and 294000000 * n ** 8 * H ** 3 <= T)
    check("threshold Thr = 8192*450^40*n^120*H^41 dominates nu, (3nu)^4, N, 2L nu, 6H, 2^200, 7E; "
          "Thr = 4(2nu^2)^10 (2H) exactly", all(thr_ok(n, H, p) for n, H, p in grid))
    check("4(2nu^2)^10 (H+3) <= Thr on grid points with H >= 3",
          all(4 * (2 * p["nu"] ** 2) ** 10 * (H + 3) <= p["Thr"] for n, H, p in grid if H >= 3))
    check("Thr < 2^n forces n >= 200 (Thr >= 2^200 > 2^n for n < 200)",
          all(params(n, 1)["Thr"] >= 2 ** 200 for n in range(1, 200)))
    # Schwarz exponent
    ok = True
    worst = None
    for W in range(2, 602, 2):
        N = W * W // 2
        se = schwarz_exponent2(N, W)
        ok &= N * max(0, 2 * W - 6) <= 3 * se
        if W == 600:
            worst = 3 * se / (N * (2 * W - 6))
    check("schwarzExponent2_ge: N(2W-6) <= 3*schwarzExponent2(N, W) for W^2 = 2N, W = 2..600 "
          "(ratio %.5f at W = 600)" % worst, ok)
    c_rho, c_K = 450, 7000000
    print("     leading-coefficient margin of the count inequality: 12 cK crho^3 / crho^6 = %.4f"
          % (12 * c_K * c_rho ** 3 / c_rho ** 6))
    a1, a2, a3 = 5 * 3500000 / 2.8e7, 48 * c_rho ** 2 / 2.8e7, 2 * c_rho ** 2 / 2.8e7
    print("     budget demand / supply -> %.4f + %.4f + %.4f = %.4f, plus 1.5/n (so n >= 113)"
          % (a1, a2, a3, a1 + a2 + a3))


# ---------------------------------------------------------------------------------------------
# 2. geometry of the point set
# ---------------------------------------------------------------------------------------------

def no_small_relation(k, m, A):
    """NoSmallRelation k m A: a k + b = c m with |a|,|b|,|c| <= A forces a = b = c = 0."""
    for a in range(-A, A + 1):
        for c in range(-A, A + 1):
            b = c * m - a * k
            if abs(b) <= A and (a, b, c) != (0, 0, 0):
                return (a, b, c)
    return None


def pt(k, m, nu, r, s, t):
    return (r + (k + m * nu) * s - nu * t, s * m - t)


def find_k(m, A):
    k = round(m * math.log(2) / math.log(3))
    while no_small_relation(k, m, A) is not None:
        k += 1
    return k


def max_line(points, dirs):
    best = 0
    for (a, b) in dirs:
        cnt = {}
        for (x, y) in points:
            key = x * b - y * a
            cnt[key] = cnt.get(key, 0) + 1
        best = max(best, max(cnt.values()))
    return best


def section2():
    print("2. geometry of the planar point set  pt(r,s,t) = (r + (k + m nu) s - nu t, s m - t)")
    for nu, m in ((5, 10007), (7, 100003)):
        A = 2 * nu * nu
        k = find_k(m, A)
        box = list(itertools.product(range(nu), repeat=3))
        P = [pt(k, m, nu, *z) for z in box]
        check("nu=%d, (k,m)=(%d,%d): NoSmallRelation at level 2nu^2 = %d" % (nu, k, m, A),
              no_small_relation(k, m, A) is None)
        check("nu=%d: first coordinate injective on the box (%d points)" % (nu, len(P)),
              len({x for x, _ in P}) == nu ** 3)
        check("nu=%d: m x - (k + m nu) y = r m + t k at every box point" % nu,
              all(m * x - (k + m * nu) * y == r * m + t * k
                  for (x, y), (r, s, t) in zip(P, box)))
        dirs = {pt(k, m, nu, *w) for w in itertools.product(range(-nu, nu + 1), repeat=3)}
        dirs.discard((0, 0))
        diffs = {(q[0] - p[0], q[1] - p[1]) for p in P for q in P if p != q}
        Theta = math.isqrt(((2 * nu + 1) ** 3 + 1) // 2) + 1
        check("nu=%d: all differences lie in the image of dbox, |Delta| = %d <= (2nu+1)^3 <= 2*%d^2"
              % (nu, len(dirs) + 1, Theta),
              diffs <= dirs and len(dirs) + 1 <= (2 * nu + 1) ** 3 <= 2 * Theta ** 2)
        ml = max_line(P, dirs)
        check("nu=%d: every line along a difference direction holds <= nu points (max %d)"
              % (nu, ml), ml <= nu)
    # a degenerate pair: k = m
    nu, m = 5, 10007
    P = [pt(m, m, nu, *z) for z in itertools.product(range(nu), repeat=3)]
    dirs = {pt(m, m, nu, *w) for w in itertools.product(range(-nu, nu + 1), repeat=3)}
    dirs.discard((0, 0))
    ml = max_line(P, dirs)
    check("degenerate k = m = %d, nu = 5: NoSmallRelation fails at level 1, a line with %d > nu "
          "points" % (m, ml), no_small_relation(m, m, 1) is not None and ml > nu)
    # non-degeneracy from the two-log measure, brute force at small level
    ok, tested = True, 0
    for A, H in ((1, 4), (2, 4), (2, 9)):
        m0 = 4 * A ** 10 * (H + 3) + 1
        for m in list(range(m0, m0 + 300)) + [m0 + 10 ** 6 + j for j in range(100)]:
            kc = round(m * math.log(2) / math.log(3))
            for k in range(max(0, kc - 2 * H), kc + 2 * H):
                if abs(m * math.log(2) - k * math.log(3)) < H + 1:
                    tested += 1
                    ok &= no_small_relation(k, m, A) is None
    check("noSmallRelation_of_form_bounded: %d pairs (k, m) with m > 4A^10(H+3), |form| < H+1, "
          "A in {1,2}" % tested, ok, "exact")


# ---------------------------------------------------------------------------------------------
# 3. zero estimate: rank tests
# ---------------------------------------------------------------------------------------------

PRIME = (1 << 61) - 1


def rank_mod_p(rows, ncols):
    """Rank over F_p by incremental elimination; a lower bound for the rank over Q."""
    basis = {}
    for row in rows:
        row = list(row)
        for piv, brow in basis.items():
            c = row[piv]
            if c:
                row = [(x - c * y) % PRIME for x, y in zip(row, brow)]
        piv = next((j for j, x in enumerate(row) if x), None)
        if piv is not None:
            inv = pow(row[piv], PRIME - 2, PRIME)
            row = [x * inv % PRIME for x in row]
            for pj in list(basis):
                c = basis[pj][piv]
                if c:
                    basis[pj] = [(x - c * y) % PRIME for x, y in zip(basis[pj], row)]
            basis[piv] = row
            if len(basis) == ncols:
                break
    return len(basis)


def t14_rows(k, m, e, d, K1, K2, L, R1, R2, R3):
    a2 = e * pow(d, PRIME - 2, PRIME) % PRIME
    for r in range(R1 + 1):
        for s in range(R2 + 1):
            for t in range(R3 + 1):
                u = (r * m + t * k) % PRIME
                v = (s * m - t) % PRIME
                Y = pow(3, r, PRIME) * pow(a2, s, PRIME) * pow(2, t, PRIME) % PRIME
                up = [pow(u, i, PRIME) for i in range(K1)]
                vp = [pow(v, j, PRIME) for j in range(K2)]
                Yp = [pow(Y, l, PRIME) for l in range(L)]
                yield [up[i] * vp[j] % PRIME * Yp[l] % PRIME
                       for i in range(K1) for j in range(K2) for l in range(L)]


def min_theta(nu):
    th = math.isqrt((2 * nu + 1) ** 3 // 2)
    while 2 * th * th < (2 * nu + 1) ** 3:
        th += 1
    return th


def core_hyps(k, m, nu, K1, K2, L, R1, R2, R3, check_nd=True):
    th = min_theta(nu)
    hyp = (nu <= m and nu + L <= R1 + 2 and nu <= R2 + 1 and nu <= R3 + 1
           and L * ((K1 - 1) + ((K1 - 1) + (K2 - 1))) * (nu + 1 + th) < nu ** 3)
    nd = no_small_relation(k, m, 2 * nu * nu) is None if check_nd else None
    return hyp, nd


def section3():
    print("3. zero_estimate_core on small instances (rank modulo 2^61 - 1, a lower bound over Q)")
    cases = [(2, 2, 2, 7), (3, 3, 1, 7), (2, 2, 3, 9), (4, 4, 2, 13)]
    for (K1, K2, L, nu) in cases:
        # NoSmallRelation at level A needs m well above A^2 (Dirichlet), A = 2 nu^2
        m = 100003 if nu <= 9 else 10000019
        k = find_k(m, 2 * nu * nu)
        R1, R2, R3 = nu + L - 2, nu - 1, nu - 1
        hyp, nd = core_hyps(k, m, nu, K1, K2, L, R1, R2, R3)
        ncols = K1 * K2 * L
        ranks = [rank_mod_p(t14_rows(k, m, e, d, K1, K2, L, R1, R2, R3), ncols)
                 for (e, d) in ((5, 7), (1, 1), (3, 2), (4, 9), (1, 1024))]
        check("(K1,K2,L,nu)=(%d,%d,%d,%d), (k,m)=(%d,%d): hypotheses hold, rank = %d = K1 K2 L for "
              "e/d in {5/7, 1, 3/2, 4/9, 1/1024}" % (K1, K2, L, nu, k, m, ncols),
              hyp and nd and all(r == ncols for r in ranks))


# ---------------------------------------------------------------------------------------------
# 4. countermodels
# ---------------------------------------------------------------------------------------------

def poly_from_roots(roots):
    c = [1]
    for r in roots:
        c = [0] + c
        for i in range(len(c) - 1):
            c[i] -= r * c[i + 1]
    return c


def horner(c, x):
    acc = 0
    for a in reversed(c):
        acc = acc * x + a
    return acc


def section4():
    print("4. countermodels: every hypothesis of zero_estimate_core except NoSmallRelation holds,")
    print("   and a nonzero g kills every row (K2 = L = 1, so the row sum is P(u), u = r m + t k)")
    for name, k, m, nu, coef, nvals, wit in (
            ("k = 0", 0, 5000, 30, lambda r, t: r, lambda nu: nu, (1, 0, 0)),
            ("k = m", 5000, 5000, 100, lambda r, t: r + t, lambda nu: 2 * nu - 1, (1, 0, 1)),
            ("m = 2k", 1000, 2000, 200, lambda r, t: 2 * r + t, lambda nu: 3 * nu - 2, (2, 0, 1))):
        L, K2 = 1, 1
        R1, R2, R3 = nu + L - 2, nu - 1, nu - 1
        unit = m if name != "m = 2k" else k
        vals = sorted({coef(r, t) for r in range(R1 + 1) for t in range(R3 + 1)})
        K1 = len(vals) + 1
        g = poly_from_roots([c * unit for c in vals])
        hyp, _ = core_hyps(k, m, nu, K1, K2, L, R1, R2, R3, check_nd=False)
        a, b, c = wit
        rel = a * k + b == c * m and max(abs(a), abs(b), abs(c)) <= 2 * nu * nu
        # a row depends on (r, t) only through u = r m + t k; evaluate P once per distinct u
        us = {r * m + t * k for r in range(R1 + 1) for t in range(R3 + 1)}
        kills = us == {c * unit for c in vals} and all(horner(g, u) == 0 for u in us)
        check("%s (m=%d, nu=%d, K1=%d): hypotheses hold, relation (a,b,c)=%s, g != 0 of degree %d "
              "annihilates all %d rows" % (name, m, nu, K1, wit, len(g) - 1,
                                           (R1 + 1) * (R2 + 1) * (R3 + 1)),
              hyp and rel and kills and len(vals) == nvals(nu) and g[-1] == 1 and len(g) == K1)
    # same shapes with a non-degenerate k: full rank
    nu, m = 30, 5003
    k = find_k(m, 8)
    K1 = nu + 1
    r = rank_mod_p(t14_rows(k, m, 5, 7, K1, 1, 1, nu - 1, nu - 1, nu - 1), K1)
    check("control: same shape (nu=30, K1=31, K2=L=1) with (k,m)=(%d,%d): rank %d = K1" % (k, m, r),
          r == K1)


# ---------------------------------------------------------------------------------------------
# 5. eliminant and planar estimate
# ---------------------------------------------------------------------------------------------

def padd(p, q):
    r = dict(p)
    for key, v in q.items():
        r[key] = r.get(key, 0) + v
        if r[key] == 0:
            del r[key]
    return r


def pmul(p, q):
    r = {}
    for (a, b), v in p.items():
        for (c, d), w in q.items():
            key = (a + c, b + d)
            r[key] = r.get(key, 0) + v * w
    return {key: v for key, v in r.items() if v != 0}


def pscale(p, c):
    return {key: v * c for key, v in p.items() if v * c != 0}


def pshift_x(p, h):
    """p(X + h, Y)."""
    r = {}
    for (a, b), v in p.items():
        for j in range(a + 1):
            key = (j, b)
            r[key] = r.get(key, 0) + v * math.comb(a, j) * Fr(h) ** (a - j)
    return {key: v for key, v in r.items() if v != 0}


def peval(p, x, y):
    return sum(v * Fr(x) ** a * Fr(y) ** b for (a, b), v in p.items())


def pdet(M):
    n = len(M)
    total = {}
    for perm in itertools.permutations(range(n)):
        sign = 1
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    sign = -sign
        term = {(0, 0): Fr(sign)}
        for i in range(n):
            term = pmul(term, M[i][perm[i]])
        total = padd(total, term)
    return total


def eliminant(F, y0):
    L = len(F)
    B = [f if f else {(0, 0): Fr(1)} for f in F]
    M = [[pscale(pshift_x(B[l], i), Fr(y0) ** (i * l)) for l in range(L)] for i in range(L)]
    return pdet(M)


def rand_poly(rng, A0, B0):
    p = {(a, b): Fr(rng.randint(-5, 5)) for a in range(A0 + 1) for b in range(B0 + 1)}
    return {key: v for key, v in p.items() if v != 0}


def section5():
    print("5. eliminant D = det[B_l(X + i, Y) y0^(i l)] and the planar estimate")
    rng = random.Random(15)
    ok_nz, ok_deg, trials = True, True, 0
    for L, A0, B0 in ((2, 2, 2), (2, 3, 1), (3, 2, 1), (3, 1, 2)):
        fams = [[rand_poly(rng, A0, B0) for _ in range(L)] for _ in range(12)]
        f = rand_poly(rng, A0, B0) or {(0, 0): Fr(1)}
        fams.append([f] * L)                                  # all equal
        fams.append([f] + [{} for _ in range(L - 1)])         # only one nonzero
        fams.append([{} for _ in range(L - 1)] + [f])
        fams.append([{(A0, B0): Fr(1)}] * L)                  # a pure monomial
        for F in fams:
            if not any(F):
                continue
            D = eliminant(F, 3)
            trials += 1
            ok_nz &= bool(D)
            ok_deg &= all(a <= L * A0 and b <= L * B0 for (a, b) in D)
    check("%d families (random, all equal, single nonzero, monomial): D != 0" % trials, ok_nz)
    check("same families: deg_X D <= L A0 and deg_Y D <= L B0", ok_deg)
    # vanishing: force a common zero of the L translates and check D(x, y) = 0
    ok = True
    for L, A0, B0 in ((2, 2, 1), (3, 2, 1), (3, 3, 2)):
        for _ in range(6):
            x, y, eta, y0 = Fr(rng.randint(-3, 3)), Fr(rng.randint(-3, 3)), Fr(rng.randint(1, 4), 3), 3
            F = [None] + [rand_poly(rng, A0, B0) or {(0, 0): Fr(1)} for _ in range(L - 1)]
            want = [-sum(peval(F[l], x + i, y) * (Fr(y0) ** i * eta) ** l for l in range(1, L))
                    for i in range(L)]
            f0 = {}
            for i in range(L):                                  # Lagrange in X at x, ..., x + L - 1
                term = {(0, 0): want[i]}
                for j in range(L):
                    if j != i:
                        term = pmul(term, {(1, 0): Fr(1, i - j), (0, 0): -(x + j) * Fr(1, i - j)})
                f0 = padd(f0, term)
            if not f0:
                continue
            F[0] = f0
            hyp = all(sum(peval(F[l], x + i, y) * (Fr(y0) ** i * eta) ** l for l in range(L)) == 0
                      for i in range(L))
            D = eliminant(F, y0)
            ok &= hyp and bool(D) and peval(D, x, y) == 0
    check("forced common zero along L translates (x + i, y, 3^i eta): D(x, y) = 0", ok)
    # planar estimate on line arrangements
    nu, m = 7, 100003
    k = find_k(m, 2 * nu * nu)
    th = min_theta(nu)
    P = [pt(k, m, nu, *z) for z in itertools.product(range(nu), repeat=3)]
    ok = True
    by_y = {}
    for (x, y) in P:
        by_y[y] = by_y.get(y, 0) + 1
    ys = sorted(by_y, key=lambda c: -by_y[c])
    by_u = {}
    for (x, y) in P:
        u = m * x - (k + m * nu) * y
        by_u[u] = by_u.get(u, 0) + 1
    us = sorted(by_u, key=lambda c: -by_u[c])
    worst = 0.0
    for c in (1, 3, 10, 40):
        zeros = sum(by_y[y] for y in ys[:c])                  # D = prod (Y - y_j): degX 0, degY c
        ok &= zeros <= (0 + c) * (nu + 1 + th)
        worst = max(worst, zeros / ((0 + c) * (nu + 1 + th)))
        zeros = sum(by_u[u] for u in us[:c])                  # D = prod (m X - (k + m nu) Y - u_j)
        ok &= zeros <= (c + c) * (nu + 1 + th)
    check("planar_zero_estimate on unions of horizontal / oblique lines, nu = 7: zeros <= "
          "(degX + degY)(nu + 1 + Theta); best ratio %.3f" % worst, ok)


# ---------------------------------------------------------------------------------------------
# 6. analytic budget
# ---------------------------------------------------------------------------------------------

def section6():
    print("6. analytic budget and real-constant inequalities")
    check("log 3 + |log(e/d)| <= H for H >= 4: 0.6932 + 1/2 <= 1.2 and 1.2 + 0.6932*4 <= 4",
          Fr(6932, 10000) + Fr(1, 2) <= Fr(12, 10) and Fr(12, 10) + Fr(6932, 10000) * 4 <= 4
          and Fr(6932, 10000) < 1)
    check("exp 2 <= 8 from exp 1 < 2.7182818286", Fr(27182818286, 10 ** 10) ** 2 <= 8)
    check("log 2 < 0.6932, 1/3 <= log(3/2) <= 1/2",
          math.log(2) < 0.6932 and 1 / 3 <= math.log(1.5) <= 0.5, "float")
    check("k <= m: k >= m + 1 and m >= 3(H+1) give k log 3 - m log 2 >= m/3 + 1 >= H + 2",
          all(3 * (H + 1) * Fr(1, 3) + 1 >= H + 2 for H in range(4, 200)))
    check("(8 m Rs)^4 = 4096 m^4 Rs^4 <= 2^(5n+12) when m, Rs^4 <= 2^n",
          all(4096 * (2 ** n) ** 4 * 2 ** n == 2 ** (5 * n + 12) for n in (1, 200, 1760)))
    # budget in bits, exact, for the Lean parameters: N! <= 2^(nN), q^SE <= 2^(-N w),
    # B^N <= 2^(E1 N), D^N <= 2^(E2 N), and n + E1 + E2 < w = 2W - 6.
    rows = []
    for n, H in ((200, 4), (1760, 4), (1760, 64), (10 ** 4, 1000)):
        p = params(n, H)
        E1 = 1 + (5 * n + 12) * p["K0p"] + 3 * (4 * p["L"] * H * p["Rs"])
        E2 = H * p["R2"] * p["L"]
        w = 2 * p["W"] - 6
        rows.append((n, H, n + E1 + E2 < w, (n + E1 + E2) / w))
    check("budget_of_exponents margin: (n + E1 + E2)/(2W - 6) = "
          + ", ".join("%.4f at (n,H)=(%d,%d)" % (r[3], r[0], r[1]) for r in rows),
          all(r[2] for r in rows))
    # the abstract bit bookkeeping on a small exact instance
    ok = True
    for W in (8, 12, 20):
        N = W * W // 2
        n = N.bit_length()
        se = schwarz_exponent2(N, W)
        w = 2 * W - 6
        for E1, E2 in ((0, 0), (1, 2), (w - n - 2, 1)):
            if E1 >= 0 and n + E1 + E2 < w:
                val = Fr(math.factorial(N)) * Fr(1, 8) ** se * Fr(2) ** (E1 * N) * Fr(2) ** (E2 * N)
                ok &= val < 1
    check("budget_of_exponents, exact rational instances with W = 8, 12, 20: product < 1", ok)
    # conclusion bookkeeping
    check("q^W m < 2 L R3 |Lambda| and 2 L R3 <= m give |Lambda| > (1/8)^W = (1/2)^(3W)",
          all(Fr(1, 8) ** W == Fr(1, 2) ** (3 * W) for W in (1, 5, 40)))


# ---------------------------------------------------------------------------------------------
# 7. crossover
# ---------------------------------------------------------------------------------------------

def section7():
    print("7. crossover with T14 (|Lambda|^7 >= 1/(2^400 X^6), X >= 2^m) and range of validity")
    print("   T15 bits: E = 42000000 n^8 H^3.   T14 bits: at least (400 + 6m)/7.")
    print("   %8s %14s %14s %16s %16s" % ("H", "n_formula", "n_valid", "log2 E(n_valid)",
                                         "log2 T14 bits"))
    ok = True
    table = {}
    for H in (4, 8, 64, 1024, 10 ** 6):
        # formula crossover: first n with 7E < 400 + 6*2^(n-1), i.e. for every m of bit length n
        n = 1
        while not 7 * params(n, H)["E"] < 400 + 6 * 2 ** (n - 1):
            n += 1
        nf = n
        ok &= all(7 * params(j, H)["E"] < 400 + 6 * 2 ** (j - 1) for j in range(nf, nf + 300))
        # range of validity: first n with Thr(n, H) + 1 <= 2^n - 1
        n = 200
        while not params(n, H)["Thr"] + 1 <= 2 ** n - 1:
            n += 1
        nv = n
        ok &= all(params(j, H)["Thr"] + 1 <= 2 ** j - 1 for j in range(nv, nv + 300))
        ok &= nf < nv
        p = params(nv, H)
        table[H] = (nf, nv)
        print("   %8d %14d %14d %16.1f %16.1f" % (H, nf, nv, log2i(p["E"]),
                                                log2i((400 + 6 * (p["Thr"] + 1)) // 7)))
    check("formula crossover n_formula lies strictly below the first valid n for H in "
          "{4, 8, 64, 1024, 10^6}; both persist for 300 further n", ok)
    check("H = 4: formulas cross at n = %d bits, theorem valid from n = %d bits"
          % table[4], 80 <= table[4][0] <= 90 and 1700 <= table[4][1] <= 1800)
    check("three_log_beats_two_sided arithmetic: 7E <= Thr < m <= 400 + 6m on a grid",
          all(7 * params(n, H)["E"] <= params(n, H)["Thr"]
              for n in (1, 2, 200, 1760, 10 ** 5) for H in (1, 4, 100, 10 ** 6)))
    n, H = table[4][1], 4
    p = params(n, H)
    print("   at the first valid point (H = 4, n = %d): Thr ~ 2^%.1f, T15 loses %.3g bits, "
          "T14 loses about 2^%.1f bits" % (n, log2i(p["Thr"]), float(p["E"]),
                                           log2i(6 * p["Thr"] // 7)))
    print("   Matveev shape would be C * n * H bits; the present exponents are (8, 3).")


# ---------------------------------------------------------------------------------------------
# 8. Lean source
# ---------------------------------------------------------------------------------------------

def section8():
    print("8. consistency with the Lean source")
    with open(LEAN, encoding="utf-8") as fh:
        src = fh.read()
    body = re.sub(r"/-.*?-/", "", src, flags=re.S)
    body = re.sub(r"--.*", "", body)
    check("no sorry / admit / native_decide / axiom / `import Mathlib` in the Lean file",
          not re.search(r"\b(sorry|admit|native_decide)\b", body)
          and not re.search(r"^\s*axiom\b", body, flags=re.M)
          and not re.search(r"^import Mathlib\s*$", body, flags=re.M))
    for s in ("8192 * 450 ^ 40 * n ^ 120 * H ^ 41 < m", "(1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3)",
              "K₀ = 7000000 * n ^ 7 * H ^ 3", "L = 2 * n ^ 2", "ρ = 450 * n ^ 3 * H",
              "2 * ρ ^ 3 + 2 * ρ", "x = 2 * n * K₀"):
        check("Lean file contains `%s`" % s, s in src)
    public = re.findall(r"^(?:noncomputable\s+)?theorem\s+(\S+)", body, flags=re.M)
    audited = re.findall(r"^#print axioms Collatz\.Theory\.ThreeLogZeroEstimateAndBaker\.(\S+)",
                         src, flags=re.M)
    check("every public theorem (%d) has an EOF `#print axioms` line" % len(public),
          sorted(public) == sorted(audited) and len(public) == len(set(public)))


def main():
    t0 = time.time()
    for sec in (section1, section2, section3, section4, section5, section6, section7, section8):
        sec()
        print("     (%.1f s elapsed)" % (time.time() - t0))
    bad = [name for good, _, name in OK if not good]
    ex = sum(1 for _, kind, _ in OK if kind == "exact")
    print()
    print("%d checks (%d exact, %d float), %d failed" % (len(OK), ex, len(OK) - ex, len(bad)))
    for name in bad:
        print("  FAILED: " + name)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
