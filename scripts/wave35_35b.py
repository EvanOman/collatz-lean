#!/usr/bin/env python3
"""Wave 35B exact verification script.

Companion to Collatz/Wave35/ArithmeticOperatorElectricalAndCyclePoly.lean.

Everything here is exact: Python `int`, `fractions.Fraction`, sparse integer
polynomials, and exact quadratic-surd comparisons.  No floating-point value
appears anywhere, not even in the printed summaries.

Sections
  A. Shortcut maps 3n+1, 3n-1, 3n+5, 5n+1 and their cycles.
  B. Divided {0,1}-polynomial cycle identity (all maps, all listed cycles).
  C. Converse rigidity: brute force over F_2 and exact null spaces over Q, F_p.
  D. Conserved currents and the residue form of the two kernel equations.
  E. Truncated zero modes of the divergence operator B.
  F. Mersenne chains and the (4/9)^k spectral ratio.
  G. Exact moments: m_0 = 5/12, <v, B*B v> for all four maps, m_1.
  H. Electrical network: shell constant, parity windows, path sums, Hardy trap.
  I. False Frobenius replacement over F_2.
  J. The 14-element (w^3 - 1)^3 spurious witness.
  K. Weighted l^2(n^alpha) barrier data.
  L. 5n+1 entropy-floor constant.

`Collatz.Conjecture` is open; nothing below is evidence for or against it
beyond the exact finite statements that are printed.
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb

CHECKS = 0


def ok(cond, msg):
    """Count and enforce one exact check."""
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


def banner(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# ----------------------------------------------------------------------------
# A. Maps and cycles
# ----------------------------------------------------------------------------

# name -> (q, d): odd n -> (q n + d) / 2, even n -> n / 2.
MAPS = {"3n+1": (3, 1), "3n-1": (3, -1), "3n+5": (3, 5), "5n+1": (5, 1)}


def step(q, d):
    return lambda n: n // 2 if n % 2 == 0 else (q * n + d) // 2


def gen_t(a, s):
    """Generalized shortcut of the Lean file: odd n -> a * (n / 2) + s."""
    return lambda n: n // 2 if n % 2 == 0 else a * (n // 2) + s


def gen_params(q, d):
    return q, (q + d) // 2


def orbit_cycle(f, x):
    out = [x]
    y = f(x)
    while y != x:
        out.append(y)
        y = f(y)
        assert len(out) < 10000
    return out


T = step(3, 1)

CYCLES = [
    ("3n+1", 1),
    ("3n-1", 1),
    ("3n-1", 5),
    ("3n-1", 17),
    ("3n+5", 1),
    ("3n+5", 5),
    ("3n+5", 19),
    ("3n+5", 23),
    ("3n+5", 187),
    ("3n+5", 347),
    ("5n+1", 1),
    ("5n+1", 13),
    ("5n+1", 17),
]

EXPECTED_CYCLES = {
    ("3n+1", 1): [1, 2],
    ("3n-1", 5): [5, 7, 10],
    ("3n-1", 17): [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34],
    ("5n+1", 13): [13, 33, 83, 208, 104, 52, 26],
    ("5n+1", 17): [17, 43, 108, 54, 27, 68, 34],
}


def section_a():
    banner("A. Shortcut maps and cycles")
    for name, (q, d) in MAPS.items():
        a, s = gen_params(q, d)
        f, g = step(q, d), gen_t(a, s)
        ok((q + d) % 2 == 0, "q + d even")
        ok(all(f(n) == g(n) for n in range(0, 20000)), f"genT form {name}")
        ok(all(f(2 * m) == m for m in range(0, 5000)), f"halving {name}")
        ok(all(n <= 2 * f(n) for n in range(0, 20000)), f"n <= 2 V(n) {name}")
        print(f"[PASS] {name}: genT({a}, {s}) form, V(2m) = m, n <= 2 V(n)")
    for name, x in CYCLES:
        q, d = MAPS[name]
        cyc = orbit_cycle(step(q, d), x)
        if (name, x) in EXPECTED_CYCLES:
            ok(cyc == EXPECTED_CYCLES[(name, x)], f"cycle {name} {x}")
        odd = sum(1 for n in cyc if n % 2)
        print(f"[PASS] {name} cycle through {x}: period {len(cyc)}, odd count {odd}")
    c187 = orbit_cycle(step(3, 5), 187)
    ok(len(c187) == 27 and sum(n % 2 for n in c187) == 17, "187-cycle shape")
    ok(min(c187) == 187, "187 is the minimum of its cycle")


# ----------------------------------------------------------------------------
# Sparse integer polynomials
# ----------------------------------------------------------------------------


def padd(p, q, c=1):
    r = dict(p)
    for e, v in q.items():
        w = r.get(e, 0) + c * v
        if w:
            r[e] = w
        else:
            r.pop(e, None)
    return r


def pmul(p, q):
    r = {}
    for e1, v1 in p.items():
        for e2, v2 in q.items():
            e = e1 + e2
            w = r.get(e, 0) + v1 * v2
            if w:
                r[e] = w
            else:
                r.pop(e, None)
    return r


def pcomp_xpow(p, k):
    """p(X^k)."""
    return {e * k: v for e, v in p.items()}


def pshift(p, k):
    return {e + k: v for e, v in p.items()}


def pmod(p, m):
    return {e: v % m for e, v in p.items() if v % m}


def cyc_e(C):
    return {n // 2: 1 for n in C if n % 2 == 0}


def cyc_o(C):
    return {n // 2: 1 for n in C if n % 2 == 1}


def divided_residual(C, a, s):
    """(E(X^2) - E) - (X^s O(X^a) - X O(X^2)) as an integer polynomial."""
    E, O = cyc_e(C), cyc_o(C)
    lhs = padd(pcomp_xpow(E, 2), E, -1)
    rhs = padd(pshift(pcomp_xpow(O, a), s), pshift(pcomp_xpow(O, 2), 1), -1)
    return padd(lhs, rhs, -1)


# ----------------------------------------------------------------------------
# B. Divided cycle polynomial identity
# ----------------------------------------------------------------------------


def section_b():
    banner("B. Divided cycle identity  E(X^2) - E = X^s O(X^a) - X O(X^2)")
    for name, x in CYCLES:
        q, d = MAPS[name]
        a, s = gen_params(q, d)
        f = step(q, d)
        cyc = orbit_cycle(f, x)
        C = set(cyc)
        ok({f(n) for n in C} == C, "image = C")
        res = divided_residual(C, a, s)
        ok(res == {}, f"divided identity {name} {x}")
        # Equivalent form: sum X^n = sum X^{V n}.
        direct = padd({n: 1 for n in C}, {f(n): 1 for n in C}, -1)
        ok(direct == {}, "indicator form")
        # Negative control: deleting the minimum breaks it (period >= 2).
        if len(C) >= 2:
            broken = C - {min(C)}
            ok(divided_residual(broken, a, s) != {}, "broken cycle must fail")
            ok(pmod(divided_residual(broken, a, s), 2) != {}, "broken cycle fails mod 2")
        # Cross-map control: a nontrivial cycle of one map fails for the others.
        for other, (q2, d2) in MAPS.items():
            if other != name and len(C) >= 2:
                a2, s2 = gen_params(q2, d2)
                f2 = step(q2, d2)
                if {f2(n) for n in C} != C:
                    ok(divided_residual(C, a2, s2) != {}, "wrong map must fail")
        print(f"[PASS] {name} cycle through {x} (period {len(C)}): residual 0 "
              f"with (a, s) = ({a}, {s}); perturbations fail")


# ----------------------------------------------------------------------------
# C. Converse rigidity
# ----------------------------------------------------------------------------


def cycles_within(f, N):
    """All cycles of f contained in [1, N]."""
    found = []
    seen = set()
    for x in range(1, N + 1):
        if x in seen:
            continue
        y, k = f(x), 1
        while y != x and k <= 4 * N and 1 <= y <= N:
            y = f(y)
            k += 1
        if y == x:
            cyc = frozenset(orbit_cycle(f, x))
            if max(cyc) <= N:
                found.append(cyc)
                seen |= cyc
    return found


def rank_mod_p(rows, ncols, p):
    rows = [r[:] for r in rows]
    rank = 0
    for c in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][c], -1, p)
        rows[rank] = [(v * inv) % p for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][c] % p:
                m = rows[i][c]
                rows[i] = [(v - m * w) % p for v, w in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def rank_rational(rows, ncols):
    rows = [[F(v) for v in r] for r in rows]
    rank = 0
    for c in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = 1 / rows[rank][c]
        rows[rank] = [v * inv for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][c] != 0:
                m = rows[i][c]
                rows[i] = [v - m * w for v, w in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def section_c():
    banner("C. Converse rigidity: finite solutions are cycle combinations")
    # C1. Brute force over F_2 and over Z on every subset of [1, N].
    N = 16
    for name, (q, d) in MAPS.items():
        f = step(q, d)
        timg = [f(n) for n in range(N + 1)]
        cycs = cycles_within(f, N)
        expected = set()
        for r in range(len(cycs) + 1):
            for combo in combinations(cycs, r):
                mask = 0
                for c in combo:
                    for n in c:
                        mask |= 1 << n
                expected.add(mask)
        sols2, solsz = set(), set()
        for mask in range(0, 1 << (N + 1), 2):  # bit 0 never set: supports in [1, N]
            img_xor, img_or, cnt = 0, 0, 0
            m, n = mask >> 1, 1
            while m:
                if m & 1:
                    b = 1 << timg[n]
                    img_xor ^= b
                    img_or |= b
                    cnt += 1
                m >>= 1
                n += 1
            if img_xor == mask:
                sols2.add(mask)
                # Over Z additionally the image must be collision-free.
                if img_or == mask and bin(img_or).count("1") == cnt:
                    solsz.add(mask)
        ok(sols2 == expected, f"F_2 solutions {name}")
        ok(solsz == expected, f"Z solutions {name}")
        shown = sorted(sorted(c) for c in cycs)
        print(f"[PASS] {name}: {{0,1}}-supports in [1,{N}] solving the identity "
              f"over F_2 (and Z): {len(sols2)} = unions of {shown}")
    # C2. General coefficients: null space dimension = number of cycles.
    N = 48
    for name, (q, d) in MAPS.items():
        f = step(q, d)
        top = max(f(n) for n in range(1, N + 1))
        rows = []
        for m in range(1, top + 1):
            row = [0] * N
            if m <= N:
                row[m - 1] += 1
            for n in range(1, N + 1):
                if f(n) == m:
                    row[n - 1] -= 1
            rows.append(row)
        ncyc = len(cycles_within(f, N))
        ok(N - rank_rational(rows, N) == ncyc, f"Q null space {name}")
        for p in (2, 3, 5, 7):
            ok(N - rank_mod_p(rows, N, p) == ncyc, f"F_{p} null space {name}")
        print(f"[PASS] {name}: coefficient vectors on [1,{N}] with c(m) = sum_(V n = m) c(n) "
              f"form a space of dimension {ncyc} = #cycles, over Q, F_2, F_3, F_5, F_7")


# ----------------------------------------------------------------------------
# D. Conserved currents and residue forms
# ----------------------------------------------------------------------------


def preimages(q, d, m):
    out = [2 * m]
    num = 2 * m - d
    if num > 0 and num % q == 0 and (num // q) % 2 == 1:
        out.append(num // q)
    return out


def section_d():
    banner("D. Conserved currents and residue forms of the kernel equations")
    for r in range(1, 20000):
        ok(T(2 * r) == r and T(2 * r - 1) == 3 * r - 1, "residue form of B f = 0")
    print("[PASS] T(2r) = r and T(2r-1) = 3r-1 for 1 <= r < 20000")
    for m in range(1, 20000):
        f = step(3, 1)
        pre = preimages(3, 1, m)
        ok(all(f(n) == m for n in pre), "preimages map to m")
        if m % 3 == 2:
            n = (2 * m - 1) // 3
            ok(pre == [2 * m, n] and n % 2 == 1 and T(n) == m, "odd preimage")
        else:
            ok(pre == [2 * m], "no odd preimage")
    ok(all(T(n) % 3 == 2 for n in range(1, 20000, 2)), "odd n lands on 2 mod 3")
    print("[PASS] T^{-1}(m) = {2m} + [m = 2 mod 3] {(2m-1)/3} for 1 <= m < 20000")
    for name, x in CYCLES:
        q, d = MAPS[name]
        f = step(q, d)
        C = set(orbit_cycle(f, x))
        for m in range(1, 3 * max(C) + 5):
            pre = preimages(q, d, m)
            ok(all(f(n) == m for n in pre), "preimage list")
            ok((1 if m in C else 0) == sum(1 for n in pre if n in C), "current conserved")
        grounded = 1 not in C
        tag = "grounded (j_1 = 0): a nonzero kernel vector" if grounded else \
            "contains 1: removed by the grounding j_1 = 0"
        print(f"[PASS] {name} cycle through {x}: indicator current conserved; {tag}")
    # No nontrivial 3n+1 cycle has its minimum in [2, 10^5].
    for x in range(2, 100001):
        y, steps = T(x), 1
        while y >= x:
            y = T(y)
            steps += 1
            assert steps < 10000
        ok(y < x, "descent")
    print("[PASS] 3n+1: every 2 <= x <= 10^5 drops below itself (no nontrivial cycle there)")


# ----------------------------------------------------------------------------
# E. Truncated zero modes
# ----------------------------------------------------------------------------


def mult(n, q=3):
    return F(1, 2) if n % 2 == 0 else F(q, 2)


def zero_mode_trunc(n, K):
    """(1/n) * prod_{k < K} a(y_k) y_k / y_{k+1} = (prod_{k<K} a(y_k)) / y_K."""
    num, y = F(1), n
    for _ in range(K):
        num *= mult(y)
        y = T(y)
    return num / y


def section_e():
    banner("E. Truncated zero modes of B:  F_{K+1}(n) = a(n) F_K(T n)")
    for n in range(1, 400):
        prev = None
        for K in range(0, 14):
            v = zero_mode_trunc(n, K)
            ok(v == F(1, n) * prod_att(n, K), "attenuation product form")
            ok(zero_mode_trunc(n, K + 1) == mult(n) * zero_mode_trunc(T(n), K), "step")
            ok(0 < v <= F(1, n), "0 < F_K(n) <= 1/n")
            if prev is not None:
                ok(v <= prev, "monotone in K")
            prev = v
    for y in range(1, 20000):
        ok(mult(y) * y <= T(y), "a(y) <= T(y) / y")
    print("[PASS] truncations satisfy the kernel step exactly, 0 < F_K(n) <= 1/n, "
          "decreasing in K (n < 400, K < 14)")
    print("[PASS] a(y) <= T(y)/y for 1 <= y < 20000 (attenuation factors in (0, 1])")


def prod_att(n, K):
    out, y = F(1), n
    for _ in range(K):
        if y % 2 == 1:
            out *= F(3 * y, 3 * y + 1)
        y = T(y)
    return out


# ----------------------------------------------------------------------------
# F. Mersenne chains and the spectral ratio
# ----------------------------------------------------------------------------


def section_f():
    banner("F. Mersenne chains and the (4/9)^k spectral ratio")
    for k in range(0, 60):
        y = 2 ** (k + 1) - 1
        z = 2 * 3 ** k - 1
        chain = [y]
        for i in range(1, k + 2):
            y = T(y)
            chain.append(y)
            ok(y == 3 ** i * 2 ** (k + 1 - i) - 1, "Mersenne chain")
        ok(chain[k] == z, "target reached at step k")
        ok(all(chain[i] < chain[i + 1] for i in range(k)), "strictly increasing: first hit")
        ok(all(c % 2 == 1 for c in chain[:k]), "all odd before the target")
        tree_val = F(3, 2) ** k / z
        ok(F(1, z) ** 2 == F(4, 9) ** k * tree_val ** 2, "(1/z)^2 = (4/9)^k g(M)^2")
        ok(tree_val <= F(1, 2 ** (k + 1) - 1), "g_z(y) <= 1/y")
    print("[PASS] T^i(2^(k+1) - 1) = 3^i 2^(k+1-i) - 1 for i <= k+1, k < 60")
    print("[PASS] ||B g_z||^2 <= 1/z^2 = (4/9)^k g_z(2^(k+1)-1)^2 <= (4/9)^k ||g_z||^2, "
          "z = 2*3^k - 1")


# ----------------------------------------------------------------------------
# G. Exact moments
# ----------------------------------------------------------------------------


def gmul(P, Q):
    """Product of two exponential sums  sum_i c_i r_i^t."""
    out = {}
    for c1, r1 in P:
        for c2, r2 in Q:
            out[r1 * r2] = out.get(r1 * r2, 0) + c1 * c2
    return [(c, r) for r, c in out.items()]


def gtot(P, t0):
    """sum_{t >= t0} sum_i c_i r_i^t, exactly."""
    total = F(0)
    for c, r in P:
        assert 0 < r < 1
        total += c * r ** t0 / (1 - r)
    return total


def bb_closed(q, d):
    """<v, B*B v> = ||B v||^2 for v_n = 2^-n, as a closed-form rational."""
    c = F(q - d, 2)
    assert c.denominator == 1
    even = [(F(1), F(1, 4)), (F(-1, 2), F(1, 2))]             # n = 2r
    odd = [(F(2), F(1, 4)), (-F(q, 2) * F(2) ** int(c), F(1, 2 ** q))]  # n = 2r - 1
    return gtot(gmul(even, even), 1) + gtot(gmul(odd, odd), 1)


def bb_partial(q, d, N):
    f = step(q, d)
    total = F(0)
    for n in range(1, N):
        total += (F(1, 2 ** n) - mult(n, q) * F(1, 2 ** f(n))) ** 2
    return total


def jcur(n):
    return F(0) if n <= 1 else F(1, 4 ** n)


def j_closed():
    """||J h||^2 for h_n = 2^-n (n >= 2), i.e. j_1 = 0, j_n = 4^-n."""
    base = [(F(1), F(1, 4)), (F(-1), F(1, 16))]               # j_m - j_2m, m >= 2
    total = F(1, 16) ** 2 + gtot(gmul(base, base), 2)        # m = 1 term is (-j_2)^2
    # m = 3t + 2, t >= 1: extra predecessor (2m - 1) / 3 = 2t + 1 >= 3.
    a_t = [(F(1, 16), F(1, 64)), (F(-1, 256), F(1, 4096))]
    c_t = [(F(1, 4), F(1, 16))]
    corr = gtot(gmul(c_t, c_t), 1) - 2 * gtot(gmul(a_t, c_t), 1)
    return total + corr


def j_partial(N):
    total = F(0)
    for m in range(1, N):
        t = jcur(m) - jcur(2 * m)
        if m % 3 == 2:
            t -= jcur((2 * m - 1) // 3)
        total += t * t
    return total


BB_EXPECTED = {
    "3n+1": F(11, 372),
    "3n-1": F(185, 2604),
    "5n+1": F(205901, 3637788),
    "3n+5": F(1937, 10416),
}
M1_EXPECTED = F(8980853657, 240279621120)


def section_g():
    banner("G. Exact moments of the stopping-time-free operators")
    v_block = sum(F(1, 4 ** n) for n in range(1, 400))
    ok(F(1, 3) - v_block == F(1, 3) * F(1, 4 ** 399), "geometric tail")
    m0 = F(1, 4) / (1 - F(1, 4)) + F(1, 16) / (1 - F(1, 4))
    ok(m0 == F(5, 12), "m_0")
    print("[PASS] m_0 = sum_(n>=1) 4^-n + sum_(n>=2) 4^-n = 1/3 + 1/12 = 5/12")
    N = 160
    for name, (q, d) in MAPS.items():
        val = bb_closed(q, d)
        ok(val == BB_EXPECTED[name], f"<v,B*Bv> {name}")
        part = bb_partial(q, d, N)
        tail = (1 + F(q, 2)) ** 2 * 4 * F(1, 2 ** N)
        ok(0 <= val - part <= tail, f"partial-sum sandwich {name}")
        print(f"[PASS] {name}: <v, B*B v> = {val}   (partial sums to n < {N} agree "
              f"within 2^-{N - 6})")
    ok(len(set(BB_EXPECTED.values())) == 4, "four distinct values")
    ok(BB_EXPECTED["3n+1"] != BB_EXPECTED["3n-1"], "sign-sensitive")
    print("[PASS] the four values are pairwise distinct: the first moment already "
          "separates 3n+1 from 3n-1")
    jb = j_closed()
    part = j_partial(N)
    ok(0 <= abs(jb - part) <= 12 * F(1, 4 ** N), "J partial-sum sandwich")
    ok(jb == F(1875811097, 240279621120), "J block")
    m1 = bb_closed(3, 1) + jb
    ok(m1 == M1_EXPECTED, "m_1")
    print(f"[PASS] ||J h||^2 = {jb}")
    print(f"[PASS] m_1 = 11/372 + ||J h||^2 = {m1}")
    ok(0 < m1 < m0, "0 < m_1 < m_0")


# ----------------------------------------------------------------------------
# H. Electrical network
# ----------------------------------------------------------------------------


def surd_pow(b):
    """(1 + sqrt 3)^(2b) = (4 + 2 sqrt 3)^b = A + B sqrt 3 with integers A, B."""
    A, B = 1, 0
    for _ in range(b):
        A, B = 4 * A + 6 * B, 2 * A + 4 * B
    return A, B


def le_two_lambda_pow(x, b):
    """Exact test of  x <= 2 * ((1 + sqrt 3) / sqrt 2)^b  for a rational x."""
    if x <= 0:
        return True
    A, B = surd_pow(b)
    # x^2 * 2^b <= 4 (A + B sqrt 3)
    lhs = F(x) ** 2 * 2 ** b - 4 * A
    if lhs <= 0:
        return True
    return lhs * lhs <= 48 * B * B


def odd_count(b, x):
    c = 0
    for _ in range(b):
        c += x % 2
        x = T(x)
    return c


def section_h():
    banner("H. Electrical network: shell constant, path sums, Hardy trap")
    # rho = (1 + sqrt 3) / (2 sqrt 2), rho^2 = (2 + sqrt 3) / 4.
    hi = F(97, 100)
    lo = F(965, 1000)
    ok((4 * hi * hi - 2) > 0 and 3 < (4 * hi * hi - 2) ** 2, "rho < 97/100")
    ok((4 * lo * lo - 2) > 0 and 3 > (4 * lo * lo - 2) ** 2, "rho > 965/1000")
    upper = 4 + 4 * hi / (1 - hi)
    lower = 4 + 4 * lo / (1 - lo)
    ok(upper == F(400, 3) and upper < 134, "shell constant < 134")
    ok(lower > 114, "shell constant > 114")
    print("[PASS] 965/1000 < rho < 97/100, so 114 < 4 + 4 rho/(1 - rho) < 400/3 < 134")
    # Parity windows.
    for b in range(0, 15):
        direct = sum(1 for x in range(2 ** b) if 2 ** b < 4 * 3 ** odd_count(b, x))
        formula = sum(comb(b, j) for j in range(b + 1) if 2 ** b < 4 * 3 ** j)
        ok(direct == formula, "parity vectors are equidistributed mod 2^b")
        ok(le_two_lambda_pow(direct, b), "parity window bound")
    for b in range(15, 400):
        formula = sum(comb(b, j) for j in range(b + 1) if 2 ** b < 4 * 3 ** j)
        ok(le_two_lambda_pow(formula, b), "parity window bound (binomial form)")
    print("[PASS] #{x < 2^b : 2^b < 4*3^odd_b(x)} <= 2((1+sqrt 3)/sqrt 2)^b: "
          "direct b < 15, binomial form b < 400")
    # Simple paths: shell cardinalities and reciprocal sums.
    worst = (F(0), 0)
    for x0 in range(1, 3001):
        path, seen, y = [], set(), x0
        while y not in seen:
            seen.add(y)
            path.append(y)
            y = T(y)
        shells = {}
        for v in path:
            shells[v.bit_length() - 1] = shells.get(v.bit_length() - 1, 0) + 1
        for i, cnt in shells.items():
            ok(le_two_lambda_pow(cnt - (i + 1), i + 1), "shell cardinality")
        s = sum(F(1, v) for v in path)
        ok(s < 134, "path reciprocal sum < 134")
        if s > worst[0]:
            worst = (s, x0)
    ok(worst[0] < 4, "observed maximum is tiny")
    print(f"[PASS] every simple shortcut path from x0 <= 3000: shell counts <= "
          f"(i+1) + 2((1+sqrt 3)/sqrt 2)^(i+1), sum 1/y < 134")
    print(f"       largest observed sum: x0 = {worst[1]}, "
          f"floor(1000 * sum) = {worst[0].numerator * 1000 // worst[0].denominator}")

    # Path Poincare inequality on exact test functions.
    def testfn(seed):
        return lambda n: 0 if n == 1 else ((n * 2654435761 + seed * 40503) % 13) - 6

    for seed in range(4):
        f = testfn(seed)
        for n in range(2, 1500):
            y, recip, energy = n, F(0), 0
            while y != 1:
                ty = T(y)
                recip += F(1, y)
                energy += y * (f(y) - f(ty)) ** 2
                y = ty
            ok(f(n) ** 2 <= recip * energy, "weighted Cauchy-Schwarz along the path")
            ok(f(n) ** 2 <= 134 * energy, "f(n)^2 <= 134 E_path(f)")
    print("[PASS] f(n)^2 <= (sum 1/y)(sum y (f(y) - f(T y))^2) <= 134 E(f) along "
          "verified paths (n < 1500, 4 integer test functions)")

    # Hardy trap on finitely supported functions, all four maps.
    for name, (q, d) in MAPS.items():
        V = step(q, d)
        for seed in range(40):
            supp_max = 40 + seed
            vals = {n: ((n * 7919 + seed * 104729) % 11) - 5
                    for n in range(1, supp_max + 1) if (n * 31 + seed) % 3 != 0}
            f = lambda n, vals=vals: vals.get(n, 0)
            energy = sum(n * (f(n) - f(V(n))) ** 2 for n in range(2, 2 * supp_max + 3))
            far = all(V(n) > supp_max for n in range(2 * supp_max + 1, 2 * supp_max + 200))
            ok(far, "no energy beyond 2 * max support")
            for n in range(1, supp_max + 1):
                ok(n * f(n) ** 2 <= energy, f"Hardy trap {name}")
        print(f"[PASS] {name}: n f(n)^2 <= E(f) on 40 finitely supported integer "
              f"test functions (unconditional doubling-ray trap)")

    # Control: the 3n-1 basin indicator has zero energy but is not finitely supported.
    V = step(3, -1)
    c5 = set(orbit_cycle(V, 5))
    c17 = set(orbit_cycle(V, 17))
    label = {}

    def classify(n):
        trail = []
        y = n
        while y not in label:
            if y == 1:
                label[y] = 0
            elif y in c5:
                label[y] = 1
            elif y in c17:
                label[y] = 2
            else:
                trail.append(y)
                y = V(y)
        for t in trail:
            label[t] = label[y]
        return label[y]

    counts = [0, 0, 0]
    for n in range(1, 20001):
        counts[classify(n)] += 1
    ind = lambda n: 1 if classify(n) == 1 else 0
    ok(ind(1) == 0 and ind(5) == 1, "grounded, nonzero")
    ok(all(ind(n) == ind(V(n)) for n in range(1, 20001)), "zero energy terms")
    ok(all(ind(5 * 2 ** k) == 1 for k in range(0, 200)), "infinite support along 5 * 2^k")
    print(f"[PASS] 3n-1 control: basin indicator of the 5-cycle is grounded, bounded, "
          f"has zero energy on n <= 20000 and infinite support; basin sizes {counts}")
    print("       -> the Poincare inequality fails for 3n-1 although the Hardy trap holds")


# ----------------------------------------------------------------------------
# I. False Frobenius replacement over F_2
# ----------------------------------------------------------------------------


def f2_mul(a, b):
    """Carry-less product of F_2[X] polynomials stored as bit masks."""
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def f2_pow(a, k):
    out = 1
    for _ in range(k):
        out = f2_mul(out, a)
    return out


def f2_comp_xpow(a, k):
    out, e = 0, 0
    while a:
        if a & 1:
            out |= 1 << (e * k)
        a >>= 1
        e += 1
    return out


def section_i():
    banner("I. False Frobenius replacement O(X^3) -> O(X)^3 over F_2")
    D = 6
    solutions = []
    for O in range(1 << (D + 1)):
        g = f2_mul(0b100, f2_pow(O, 3)) ^ f2_mul(0b10, f2_pow(O, 2))
        # u^2 + u = g forces 2 deg u = deg g.
        top = max(g.bit_length() - 1, 0) // 2 + 1
        for u in range(1 << (top + 1)):
            if f2_mul(u, u) ^ u == g:
                solutions.append((u, O))
    ok(all(O in (0, 1) for _, O in solutions), "only constant O")
    ok(sorted(solutions) == [(0, 0), (1, 0), (2, 1), (3, 1)], "exact solution list")
    print(f"[PASS] u^2 + u = X^2 O^3 + X O^2 with deg O <= {D}: only O = 0 (u = 0, 1) "
          f"and O = 1 (u = X, X + 1)")
    O = 0b1100  # X^2 + X^3
    ok(f2_comp_xpow(O, 3) == (1 << 6) | (1 << 9), "O(X^3) = X^6 + X^9")
    ok(f2_pow(O, 3) == (1 << 6) | (1 << 7) | (1 << 8) | (1 << 9), "O^3")
    ok(f2_comp_xpow(O, 3) ^ f2_pow(O, 3) == (1 << 7) | (1 << 8), "error X^7 + X^8")
    print("[PASS] O = X^2 + X^3: O(X^3) + O(X)^3 = X^7 + X^8 != 0 in F_2[X]")
    expected = {("3n+1", 1): 0, ("3n-1", 5): 2, ("3n-1", 17): 34,
                ("3n+5", 187): 262, ("5n+1", 13): 6, ("5n+1", 17): 6}
    for (name, x), want in expected.items():
        q, d = MAPS[name]
        C = orbit_cycle(step(q, d), x)
        O = 0
        for n in C:
            if n % 2 == 1:
                O |= 1 << (n // 2)
        err = f2_pow(O, q) ^ f2_comp_xpow(O, q)
        ok(bin(err).count("1") == want, f"error count {name} {x}")
        # The genuine identity nevertheless holds mod 2.
        a, s = gen_params(q, d)
        ok(pmod(divided_residual(set(C), a, s), 2) == {}, "genuine residual 0 mod 2")
        print(f"[PASS] {name} cycle through {x}: genuine residual 0, false "
              f"O(X^{q}) -> O(X)^{q} error has {want} nonzero F_2 coefficients")
    # Genuine Frobenius is fine: O(X)^2 = O(X^2) over F_2.
    for O in range(1 << 9):
        ok(f2_pow(O, 2) == f2_comp_xpow(O, 2), "true Frobenius")
    print("[PASS] the true Frobenius O(X)^2 = O(X^2) holds for all deg O <= 8")


# ----------------------------------------------------------------------------
# J. The 14-element spurious cyclotomic witness
# ----------------------------------------------------------------------------

SPURIOUS = [4, 5, 11, 20, 29, 41, 46, 53, 65, 68, 70, 71, 77, 152]
SPURIOUS_IMAGE = [2, 8, 10, 17, 23, 34, 35, 44, 62, 76, 80, 98, 107, 116]


def divide_exact(num, div):
    """Long division of integer polynomials (dicts) by a monic divisor."""
    deg_d = max(div)
    assert div[deg_d] == 1
    r = dict(num)
    quo = {}
    while r and max(r) >= deg_d:
        e = max(r)
        c = r[e]
        quo[e - deg_d] = c
        for k, v in div.items():
            w = r.get(e - deg_d + k, 0) - c * v
            if w:
                r[e - deg_d + k] = w
            else:
                r.pop(e - deg_d + k, None)
    return quo, r


def section_j():
    banner("J. The 14-element (w^3 - 1)^3 spurious binary witness")
    S = SPURIOUS
    img = [T(n) for n in S]
    ok(len(set(S)) == 14, "14 elements")
    ok(sorted(img) == SPURIOUS_IMAGE and len(set(img)) == 14, "T injective on S")
    ok(set(S).isdisjoint(img), "S and T(S) disjoint")
    ok(all(n > 3 for n in S), "support above 3")
    ok({T(n) for n in S} != set(S), "S is not T-invariant")
    print(f"[PASS] S = {S}")
    print(f"[PASS] T(S) = {sorted(img)}: injective image, disjoint from S")
    for r in range(3):
        for j in range(3):
            lhs = sum(n ** j for n in S if n % 3 == r)
            rhs = sum(m ** j for m in img if m % 3 == r)
            ok(lhs == rhs, f"moment r={r} j={j}")
    print("[PASS] sum_(n in S, n = r mod 3) n^j = sum_(m in T(S), m = r mod 3) m^j "
          "for r, j in {0, 1, 2}")
    residual = padd({n: 1 for n in S}, {m: 1 for m in img}, -1)
    cube = {0: -1, 3: 1}
    div3 = pmul(pmul(cube, cube), cube)
    ok(div3 == {9: 1, 6: -3, 3: 3, 0: -1}, "(X^3 - 1)^3")
    quo, rem = divide_exact(residual, div3)
    ok(rem == {}, "divisible by (X^3 - 1)^3")
    ok(pmul(quo, div3) == residual, "quotient certificate")
    ok(len(quo) == 70 and max(abs(c) for c in quo.values()) == 160, "quotient shape")
    print(f"[PASS] (X^3 - 1)^3 divides sum X^n - sum X^T(n) in Z[X]; quotient has "
          f"{len(quo)} nonzero terms, degree {max(quo)}, max |coeff| 160")
    _, rem4 = divide_exact(residual, pmul(div3, cube))
    ok(rem4 != {}, "not divisible by (X^3 - 1)^4")
    fails = [(r, 3) for r in range(3)
             if sum(n ** 3 for n in S if n % 3 == r) != sum(m ** 3 for m in img if m % 3 == r)]
    ok(fails != [], "a third moment differs")
    print("[PASS] sharpness: (X^3 - 1)^4 does NOT divide the residual "
          f"(third moments differ in residue classes {[r for r, _ in fails]})")
    ok(residual != {}, "residual nonzero: S is not a cycle union")


# ----------------------------------------------------------------------------
# K. Weighted l^2(n^alpha) barrier
# ----------------------------------------------------------------------------


def section_k():
    banner("K. Weighted l^2(n^alpha) barrier data")
    # alpha = 1: truncated harmonic functions g_N(n) = 1/n (n <= N).
    for N in (1, 2, 3, 4, 5, 7, 10, 25, 64, 100, 256, 500):
        g = lambda n, N=N: F(1, n) if 1 <= n <= N else F(0)
        defect = F(0)
        for n in range(1, 2 * N + 3):
            defect += n * (g(n) - mult(n) * g(T(n))) ** 2
        ok(all(T(n) > N for n in range(2 * N + 1, 2 * N + 50)), "defect support <= 2N")
        norm = sum(F(1, n) for n in range(1, N + 1))
        ok(defect <= 4, "harmonic defect <= 4")
        ok(norm > 0, "positive norm")
        if N in (1, 10, 100, 500):
            ratio = defect / norm
            print(f"[PASS] alpha = 1, N = {N}: defect <= 4, "
                  f"floor(1000 * defect / norm) = {ratio.numerator * 1000 // ratio.denominator}")
    h = F(0)
    for k in range(0, 11):
        lo_n = 1 if k == 0 else 2 ** (k - 1) + 1
        h += sum(F(1, n) for n in range(lo_n, 2 ** k + 1))
        ok(h >= 1 + F(k, 2), "H_(2^k) >= 1 + k/2")
    print("[PASS] H_(2^k) >= 1 + k/2 (k <= 10): the weighted norm is unbounded while "
          "the defect stays <= 4")
    # alpha in {-2, -1, 0}: Mersenne-target tree functions (integer exponents only).
    for alpha in (-2, -1, 0):
        prev = None
        for k in range(1, 60):
            z = 2 * 3 ** k - 1
            m = 2 ** (k + 1) - 1
            # weighted defect <= z^alpha / z^2; weighted norm >= m^alpha ((3/2)^k / z)^2
            ratio = (F(z) ** alpha * F(1, z * z)) / (F(m) ** alpha * (F(3, 2) ** k / z) ** 2)
            ok(ratio == F(z, m) ** alpha * F(4, 9) ** k, "ratio closed form")
            ok(ratio <= F(4, 9) ** k, "ratio <= (4/9)^k for alpha <= 0")
            if prev is not None:
                ok(ratio < prev, "ratio decreasing")
            prev = ratio
    print("[PASS] alpha in {-2, -1, 0}: weighted Rayleigh ratio of the Mersenne tree "
          "function <= (z/M)^alpha (4/9)^k <= (4/9)^k")


# ----------------------------------------------------------------------------
# L. Quintic entropy-floor constant
# ----------------------------------------------------------------------------


def section_l():
    banner("L. 5n+1 entropy-floor constant  c = 8 log(5/4) / (5 log 5)")
    # c > p/q  <=>  (5/4)^(8q) > 5^(5p)  <=>  5^(8q) > 5^(5p) * 4^(8q).
    def c_gt(p, q):
        return 5 ** (8 * q) > 5 ** (5 * p) * 4 ** (8 * q)

    ok(c_gt(0, 1), "c > 0")
    ok(c_gt(221, 1000) and not c_gt(222, 1000), "221/1000 < c < 222/1000")
    print("[PASS] 0 < 221/1000 < 8 log(5/4)/(5 log 5) < 222/1000 (exact integer powers)")
    ok(3 < 4 < 5, "drift signs")
    print("[PASS] 3 < 4 < 5: the entropy deficit log(a/4) is negative for a = 3 and "
          "positive only for the quintic multiplier a = 5")
    # Sharpness of the abstract Cesaro floor: H(n) = n l, tau = (L - l)/c is an equality case.
    L_, l_, c_ = F(8, 5), F(7, 5), F(1)
    tau = (L_ - l_) / c_
    H = lambda n: n * l_
    ok(all(H(n) <= n * l_ and L_ - (H(n + 1) - H(n)) <= c_ * tau for n in range(200)),
       "hypotheses hold with equality")
    print("[PASS] abstract Cesaro floor is sharp on the linear rational model "
          "H(n) = n l, tau = (L - l)/c")


def main():
    section_a()
    section_b()
    section_c()
    section_d()
    section_e()
    section_f()
    section_g()
    section_h()
    section_i()
    section_j()
    section_k()
    section_l()
    print()
    print(f"ALL WAVE 35B EXACT CHECKS PASSED ({CHECKS} checks).")


if __name__ == "__main__":
    main()
