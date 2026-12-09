#!/usr/bin/env python3
"""Wave 10A: 2-adic conjugacy Phi_d, Bernstein inverse Psi_d, Mahler coefficients,
Mahler-basis transfer operator, and the rational-point census of Psi_1.

All arithmetic is exact (Python int / fractions.Fraction).  No floats anywhere:
decimal renderings are produced by integer division.

Usage:  python3 scripts/wave10_10a.py [--mahler N] [--op N] [--smax S] [--selfn n]
Defaults: --mahler 128 --op 24 --smax 24 --selfn 16
(the census at S = 24 holds ~17M integers in RAM; the whole run takes about 2 minutes).
"""
import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import repeat
from math import comb, gcd


# --------------------------------------------------------------------------- basics

def v2(q):
    """2-adic valuation of a nonzero rational; None for 0."""
    q = Fraction(q)
    if q == 0:
        return None
    n, d, v = q.numerator, q.denominator, 0
    while n % 2 == 0:
        n //= 2
        v += 1
    while d % 2 == 0:
        d //= 2
        v -= 1
    return v


def dec(q, digits=6):
    """Decimal rendering of a rational by integer arithmetic (truncated)."""
    q = Fraction(q)
    sign = "-" if q < 0 else ""
    q = abs(q)
    whole = q.numerator // q.denominator
    frac = (q - whole) * 10 ** digits
    return f"{sign}{whole}.{frac.numerator // frac.denominator:0{digits}d}"


def T(d, x):
    """3x+d shortcut map on rationals with odd denominator (= on Q cap Z_2)."""
    x = Fraction(x)
    assert x.denominator % 2 == 1
    return x / 2 if x.numerator % 2 == 0 else (3 * x + d) / 2


def popc_num(bits):
    """(K, num) of a binary word given as a list of bits, lowest position first.
    num = sum_j 3^(K-1-j) 2^(a_j)  (same recursion as `num` in the Lean file)."""
    K, num = 0, 0
    for pos, b in enumerate(bits):  # appending a top bit: num -> 3 num + 2^pos
        if b:
            num = 3 * num + (1 << pos)
            K += 1
    return K, num


def phi(d, x, limit=10 ** 6):
    """Phi_d(x) for rational x whose T_d-orbit is eventually periodic (exact Fraction)."""
    x = Fraction(x)
    seen, bits = {}, []
    while x not in seen:
        if len(bits) > limit:
            raise RuntimeError("orbit not seen to be eventually periodic")
        seen[x] = len(bits)
        bits.append(x.numerator % 2)
        x = T(d, x)
    t = seen[x]
    S = len(bits) - t
    P = sum(b << k for k, b in enumerate(bits[:t]))
    w = sum(b << k for k, b in enumerate(bits[t:]))
    return Fraction(P) + (1 << t) * Fraction(-w, (1 << S) - 1)


def psi(d, y):
    """Psi_d(y) = Phi_d^{-1}(y) for rational y with odd denominator (exact Fraction).
    Periodic part: d*num/(2^S-3^K); prefix: Psi(b+2y') = (2 Psi(y') - d b)/3^b."""
    y = Fraction(y)
    assert y.denominator % 2 == 1
    seen, bits = {}, []
    while y not in seen:
        seen[y] = len(bits)
        b = y.numerator % 2
        bits.append(b)
        y = (y - b) / 2
    t = seen[y]
    K, num = popc_num(bits[t:])
    S = len(bits) - t
    val = Fraction(d * num, (1 << S) - 3 ** K)
    for b in reversed(bits[:t]):
        val = (2 * val - d * b) / (3 ** b)
    return val


def mahler(vals):
    """Mahler coefficients a_k = (Delta^k f)(0) from the values f(0), ..., f(N)."""
    table, out = list(vals), []
    while table:
        out.append(table[0])
        table = [table[i + 1] - table[i] for i in range(len(table) - 1)]
    return out


def fbinom(q, k):
    """Binomial coefficient C(q, k) for rational q."""
    out = Fraction(1)
    for i in range(k):
        out = out * (q - i) / (i + 1)
    return out


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m) if A[i][k] != 0) for j in range(p)]
            for i in range(n)]


def charpoly(A):
    """Faddeev-LeVerrier: coefficients c[0..n] of det(xI - A) = sum c[i] x^i (exact)."""
    n = len(A)
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    M = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AM = matmul(A, M)
        c[n - k] = -sum(AM[i][i] for i in range(n)) / k
        M = [[AM[i][j] + (c[n - k] if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def poly_from_roots(roots):
    p = [Fraction(1)]
    for r in roots:
        q = [Fraction(0)] * (len(p) + 1)
        for i, a in enumerate(p):
            q[i + 1] += a
            q[i] -= r * a
        p = q
    return p


# --------------------------------------------------------------------------- section 1

def section_conjugacy():
    print("=" * 78)
    print("SECTION 1. Exact checks of the conjugacy, the inverse, and the scaling law")
    print("=" * 78)
    tests = [Fraction(a, b) for b in (1, 3, 5, 7, 11, 13, 17, 19, 23, 31, 127)
             for a in range(-40, 41)]
    ok_inv = all(phi(1, psi(1, y)) == y for y in tests)
    print(f"Phi_1(Psi_1(y)) = y on {len(tests)} rationals y in Q cap Z_2 : {ok_inv}")
    for d in (-1, 5, 7, -5, 11):
        ok1 = all(psi(d, y) == d * psi(1, y) for y in tests)
        ok2 = all(phi(d, psi(d, y)) == y for y in tests)
        ok3 = all(T(d, psi(d, y)) == psi(d, (y - y.numerator % 2) / 2) for y in tests)
        print(f"d={d:>3}: Psi_d = d*Psi_1 {ok1};  Phi_d o Psi_d = id {ok2};"
              f"  T_d o Psi_d = Psi_d o shift {ok3}")
        assert ok1 and ok2 and ok3
    assert ok_inv
    # the scaling law on integers: Phi_d(d x) = Phi_1(x) whenever the 3x+1 orbit of x is
    # eventually periodic (true for every integer tested).
    ok = all(phi(d, d * x) == phi(1, x) for d in (-1, 5, 7, -5, 11) for x in range(-200, 201))
    print(f"Phi_d(d x) = Phi_1(x) for d in (-1,5,7,-5,11), x in [-200,200] : {ok}")
    assert ok
    print(f"Phi_1(1) = {phi(1, 1)},  Phi_1(2) = {phi(1, 2)}   (the shift 2-cycle is"
          " {-1/3, -2/3}, not {1/3, 2/3})")
    print("Named rational points of the single function Psi_1:")
    for y in (Fraction(0), Fraction(-1, 3), Fraction(-2, 3), Fraction(-1), Fraction(-3, 7),
              Fraction(-239, 2047), Fraction(-7, 31), Fraction(-3, 15), Fraction(-1, 7)):
        print(f"   Psi_1({str(y):>10}) = {psi(1, y)}")
    sd = psi(1, 1) - 2 * psi(1, 2) + psi(1, 3)
    print(f"Second difference Psi_1(1) - 2 Psi_1(2) + Psi_1(3) = {sd}  (v2 = {v2(sd)};"
          " this is the obstruction to differentiability)")
    assert sd == Fraction(4, 9)
    print()


# --------------------------------------------------------------------------- section 2

def section_mahler(N):
    print("=" * 78)
    print(f"SECTION 2. Mahler coefficients a_k = (Delta^k f)(0), k <= {N}")
    print("=" * 78)
    L = [0] + [k.bit_length() - 1 for k in range(1, N + 1)]  # floor(log2 k)
    funcs = {
        "Phi_1": [phi(1, j) for j in range(N + 1)],
        "Phi_-1": [phi(-1, j) for j in range(N + 1)],
        "Phi_5": [phi(5, j) for j in range(N + 1)],
        "Psi_1": [psi(1, j) for j in range(N + 1)],
    }
    coeffs = {name: mahler(vals) for name, vals in funcs.items()}
    print("Psi_d = d Psi_1, so v2(a_k(Psi_d)) = v2(a_k(Psi_1)) for every odd d.")
    print("Excess e_k = v2(a_k) - floor(log2 k).  1-Lipschitz <=> e_k >= 0 (k >= 1).")
    print("Anashin: 1-Lipschitz f is an isometry of Z_2 <=> v2(a_1) = 0 and e_k >= 1 (k >= 2).")
    print()
    print(f"{'k':>4} {'flog':>4} | " + " ".join(f"{n:>7}" for n in coeffs))
    for k in range(0, min(N, 40) + 1):
        row = " ".join(f"{str(v2(coeffs[n][k])):>7}" for n in coeffs)
        print(f"{k:>4} {L[k]:>4} | {row}")
    print("   ... (rows continue to k = N; statistics below use all k)")
    print()
    for name, a in coeffs.items():
        ex = [v2(a[k]) - L[k] for k in range(2, N + 1) if a[k] != 0]
        zeros = [k for k in range(N + 1) if a[k] == 0]
        anashin = v2(a[1]) == 0 and min(ex) >= 1
        sharp = [k for k in range(2, N + 1) if a[k] != 0 and v2(a[k]) - L[k] == 1]
        print(f"{name:>7}: v2(a_0)={v2(a[0])}, v2(a_1)={v2(a[1])}, zero coeffs at k={zeros};"
              f" min excess (k>=2) = {min(ex)}, max = {max(ex)}; Anashin criterion holds: {anashin}")
        print(f"         #k in [2,{N}] with e_k = 1 (bound sharp): {len(sharp)};"
              f" last five: {sharp[-5:]}")
        blocks = []
        m = 1
        while (1 << (m + 1)) <= N + 1:
            blk = [v2(a[k]) - L[k] for k in range(1 << m, 1 << (m + 1)) if a[k] != 0]
            blocks.append((m, min(blk), max(blk), Counter(blk).most_common(1)[0]))
            m += 1
        print("         per dyadic block [2^m,2^(m+1)): (m, min e, max e, (mode, count)) = "
              + ", ".join(str(b) for b in blocks))
    a = coeffs["Psi_1"]
    sharp_psi = [k for k in range(2, N + 1) if a[k] != 0 and v2(a[k]) - L[k] == 1]
    pattern = [3 * 2 ** m for m in range(N) if 3 * 2 ** m <= N]
    print(f"  Psi_1: full list of k with e_k = 1: {sharp_psi};  equals {{3*2^m <= N}}:"
          f" {sharp_psi == pattern}")
    second = [k for k in range(2, N + 1) if a[k] != 0 and v2(a[k]) - L[k] == 2]
    odd_parts = sorted({k >> ((k & -k).bit_length() - 1) for k in second})
    print(f"  Psi_1: k with e_k = 2: {second}")
    print(f"         odd parts of those k: {odd_parts}")
    print()
    print("Reading: the excess does not tend to infinity (min excess stays 1 in every dyadic")
    print("block), i.e. k*|a_k| does not tend to 0: Phi_d and Psi_d are Lipschitz-1 isometries")
    print("that are not C^1 (Lean: nowhere differentiable).  Phi_1, Phi_-1, Phi_5 show the same")
    print("generic isometry profile.  Psi_1 is more rigid: in this range the Anashin bound is")
    print("attained exactly at k = 3*2^m (empirical; a_3 = Psi(3)-3Psi(2)+3Psi(1) = 4/9).")
    print()


# --------------------------------------------------------------------------- section 3

def transfer_matrix(d, N):
    """Mahler-basis matrix of (L_d f)(x) = (f(2x) + f((2x-d)/3))/2 on degree <= N.
    Column k = Mahler coefficients of L_d C(x,k)."""
    cols = []
    for k in range(N + 1):
        vals = [(fbinom(Fraction(2 * i), k) + fbinom(Fraction(2 * i - d, 3), k)) / 2
                for i in range(2 * N + 2)]
        a = mahler(vals)
        assert all(c == 0 for c in a[k + 1:]), "L_d must preserve polynomials of degree <= k"
        cols.append(a[:N + 1])
    return [[cols[k][j] for k in range(N + 1)] for j in range(N + 1)]


def dilation_matrix(d, N):
    """Mahler-basis matrix of (D f)(x) = f(d x) on degree <= N."""
    cols = []
    for k in range(N + 1):
        a = mahler([fbinom(Fraction(d * i), k) for i in range(2 * N + 2)])
        assert all(c == 0 for c in a[k + 1:])
        cols.append(a[:N + 1])
    return [[cols[k][j] for k in range(N + 1)] for j in range(N + 1)]


def koopman_matrix(d, N):
    """Truncated Mahler-basis matrix of (U_d f)(x) = f(T_d x): rows/cols 0..N."""
    cols = []
    for k in range(N + 1):
        vals = [fbinom(T(d, i), k) for i in range(N + 1)]
        cols.append(mahler(vals))
    return [[cols[k][j] for k in range(N + 1)] for j in range(N + 1)]


def cycles_inside(d, n):
    """All cycles of the integer map T_d that lie inside {0, ..., n}."""
    out, seen = [], set()
    for start in range(n + 1):
        if start in seen:
            continue
        path, x = [], start
        while 0 <= x <= n and x not in seen and x not in path:
            path.append(x)
            x = int(T(d, x))
        if x in path:
            out.append(path[path.index(x):])
        seen.update(path)
    return out


def koopman_nullity_mod(d, n, P):
    """Nullity of U_{d,n} - I modulo the prime P (Mahler basis, exact modular arithmetic)."""
    Tv = [int(T(d, i)) for i in range(n + 1)]
    cols = []
    for k in range(n + 1):
        vals = [int(fbinom(Fraction(t), k)) % P for t in Tv]
        col = []
        table = vals
        while table:
            col.append(table[0])
            table = [(table[i + 1] - table[i]) % P for i in range(len(table) - 1)]
        cols.append(col)
    A = [[(cols[k][j] - (1 if j == k else 0)) % P for k in range(n + 1)] for j in range(n + 1)]
    rank, m = 0, n + 1
    for c in range(m):
        piv = next((r for r in range(rank, m) if A[r][c]), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][c], P - 2, P)
        rowp = [(x * inv) % P for x in A[rank]]
        A[rank] = rowp
        for r in range(rank + 1, m):
            f = A[r][c]
            if f:
                A[r] = [(x - f * y) % P for x, y in zip(A[r], rowp)]
        rank += 1
    return m - rank


def section_operator(N):
    print("=" * 78)
    print(f"SECTION 3. Transfer operator L_d f(x) = (f(2x) + f((2x-d)/3))/2, Mahler basis,"
          f" degree <= {N}")
    print("=" * 78)
    lam = [Fraction(2 ** k, 2) * (1 + Fraction(1, 3 ** k)) for k in range(N + 1)]
    mats = {}
    for d in (1, -1, 5):
        M = transfer_matrix(d, N)
        mats[d] = M
        tri = all(M[j][k] == 0 for j in range(N + 1) for k in range(j))
        diag = all(M[k][k] == lam[k] for k in range(N + 1))
        cp = charpoly(M)
        cp_ok = cp == poly_from_roots(lam)
        print(f"d={d:>2}: upper triangular {tri}; diagonal = 2^(k-1)(1+3^-k) {diag};"
              f" charpoly = prod (x - lambda_k) {cp_ok}")
        assert tri and diag and cp_ok
    print("Spectrum (independent of d):")
    print("   k        : " + " ".join(f"{k:>3}" for k in range(min(N, 16) + 1)))
    print("   v2(lam_k): " + " ".join(f"{v2(lam[k]):>3}" for k in range(min(N, 16) + 1)))
    print("   lambda_k : " + ", ".join(str(lam[k]) for k in range(min(N, 6) + 1)) + ", ...")
    print("   2-adic Newton slopes: 0, then k+1 (k odd), k (k even >= 2); real |lambda_k| -> oo.")
    for d in (-1, 5):
        D = dilation_matrix(d, N)
        conj = matmul(mats[1], D) == matmul(D, mats[d])
        print(f"Dilation intertwiner (D f)(x)=f({d}x):  L_1 D = D L_{d} : {conj}")
        assert conj
    offdiag = {d: sum(1 for j in range(N + 1) for k in range(j + 1, N + 1)
                      if mats[d][j][k] != mats[1][j][k]) for d in (-1, 5)}
    print(f"Off-diagonal entries differing from d=1: {offdiag}  (a change of basis, nothing else)")
    # invariant functional: left eigenvector for lambda_0 = 1
    print("Formal invariant functional ell_d (ell L_d = ell, ell(1) = 1) on the Mahler basis:")
    for d in (1, -1, 5):
        M = mats[d]
        ell = [Fraction(1)]
        for k in range(1, N + 1):
            ell.append(sum(ell[j] * M[j][k] for j in range(k)) / (1 - M[k][k]))
        mom = [Fraction(1)]
        for k in range(1, N + 1):
            rhs = sum(comb(k, j) * 2 ** j * (-d) ** (k - j) * mom[j] for j in range(k))
            mom.append(Fraction(rhs, 2 * 3 ** k) / (1 - lam[k]))
        assert mom[1] == ell[1] and mom[2] == 2 * ell[2] + ell[1]
        print(f"   d={d:>2}: ell(C(x,k)), k=0..5 = {[str(x) for x in ell[:6]]}")
        print(f"         power moments ell(x^k), k=0..5 = {[str(x) for x in mom[:6]]}")
        print(f"         v2(ell(C(x,k))), k=0..{min(N, 20)} = {[v2(x) for x in ell[:21]]}")
        if d != 1:
            assert all(mom[k] == d ** k * mom1[k] for k in range(N + 1))
        else:
            mom1 = mom
    print("   Verified: ell_d(x^k) = d^k ell_1(x^k).  The sign of d is visible only through")
    print("   odd moments flipping sign; 3n+5 differs from 3n+1 by the dilation x -> 5x.")
    # eigenpolynomials
    print("Eigenpolynomials P_k (monomial coefficients, lowest first), d = 1:")
    for k in range(0, min(N, 4) + 1):
        # solve L P = lambda_k P with P monic of degree k, in the monomial basis
        # L x^m = (2^m x^m + ((2x-d)/3)^m)/2
        def L_mono(d, m):
            out = [Fraction(0)] * (m + 1)
            out[m] += Fraction(2 ** m, 2)
            for j in range(m + 1):
                out[j] += Fraction(comb(m, j) * 2 ** j * (-d) ** (m - j), 2 * 3 ** m)
            return out
        polys = {}
        for d in (1, -1, 5):
            P = [Fraction(0)] * (k + 1)
            P[k] = Fraction(1)
            for m in range(k - 1, -1, -1):
                # coefficient of x^m in (L - lambda_k) P must vanish
                acc = Fraction(0)
                for mm in range(m + 1, k + 1):
                    acc += P[mm] * L_mono(d, mm)[m]
                P[m] = acc / (lam[k] - lam[m])
            polys[d] = P
        print(f"   k={k}: lambda={lam[k]}: P = {[str(c) for c in polys[1]]}")
        for d in (-1, 5):
            assert all(polys[d][m] == d ** (k - m) * polys[1][m] for m in range(k + 1))
    print("   Verified: P_k^{(d)}(x) = d^k P_k^{(1)}(x/d) for d = -1, 5.")
    print()
    print("Truncated Koopman matrices U_d f = f o T_d (Mahler basis; NOT an invariant")
    print("truncation, so these numbers are basis-dependent diagnostics only):")
    for n in sorted({min(N, 8), min(N, 16), min(N, 24)}):
        for d in (1, -1, 5):
            U = koopman_matrix(d, n)
            assert all(x.denominator == 1 for row in U for x in row)
            cp = charpoly(U)
            tr = -cp[n]
            det = cp[0] * (-1) ** (n + 1)
            at1 = sum(cp)
            mult1 = 0
            q = cp[:]
            while len(q) > 1 and sum(q) == 0:  # divide by (x - 1)
                nq, carry = [], Fraction(0)
                for coef in reversed(q):
                    carry = carry + coef
                    nq.append(carry)
                q = list(reversed(nq[:-1]))
                mult1 += 1
            print(f"   size {n + 1:>2}, d={d:>2}: trace={tr}, det={det},"
                  f" charpoly(1)={at1}, mult of eigenvalue 1 = {mult1}")
    print()
    print("Koopman cycle counter.  U_{d,n} = (f -> interpolation of f o T_d on {0..n}) on")
    print("polynomials of degree <= n.  Each T_d-cycle C inside [0,n] gives the invariant")
    print("functional f -> sum_{c in C} f(c), so nullity_Q(U - I) >= #cycles in [0,n]; and")
    print("nullity_Q <= nullity mod p.  Equality of the two outer numbers pins nullity_Q exactly.")
    P = (1 << 61) - 1
    for d in (1, -1, 5):
        for n in (7, 15, 31, 63, 127, 136, 199):
            cyc = cycles_inside(d, n)
            nul = koopman_nullity_mod(d, n, P)
            flag = "exact" if nul == len(cyc) else "GAP"
            mins = sorted(min(c) for c in cyc)
            print(f"   d={d:>2}, n={n:>3}: #cycles in [0,n] = {len(cyc)} (minima {mins}),"
                  f" nullity mod 2^61-1 = {nul}  [{flag}]")
    print()


# --------------------------------------------------------------------------- section 4

def section_census(SMAX):
    print("=" * 78)
    print(f"SECTION 4. Census of Psi_1 at all periodic points r = -w/(2^S-1), S <= {SMAX}")
    print("=" * 78)
    print("Psi_1(r) = num(S,w)/(2^S-3^K); K = popcount(w); words counted with multiplicity")
    print("(non-primitive words repeat shorter periods).  w = 0 (r = 0, Psi = 0) excluded.")
    print()
    # lists[K] = numerators of all words of the current length with K ones
    lists = {0: [0]}
    pos_int_vals, neg_int_vals = set(), set()
    by_den = {}                       # reduced denominator q -> set of signed numerators
    exp_pos = exp_neg = Fraction(0)   # sum over words with num >= |D| of 1/|D|, D != +-1
    cyc_pos = cyc_neg = Fraction(0)   # the same, divided by S (per cycle rather than per word)
    print(f"{'S':>3} {'words':>9} {'pos side':>9} {'neg side':>9} {'int>0':>6} {'int<0':>6}"
          f" {'min den>1 (pos)':>16} {'min den>1 (neg)':>16}  E[int>0]  E[int<0]")
    for S in range(1, SMAX + 1):
        new = {}
        top = 1 << (S - 1)
        for K in range(0, S + 1):
            a = lists.get(K, []) if K <= S - 1 else []
            b = [3 * x + top for x in lists.get(K - 1, [])] if K >= 1 else []
            new[K] = a + b
        lists = new
        n_pos = n_neg = hit_pos = hit_neg = 0
        minden_pos = minden_neg = None
        e_pos = e_neg = Fraction(0)
        for K in range(1, S + 1):
            lst = lists[K]
            D = (1 << S) - 3 ** K
            aD = abs(D)
            if D > 0:
                n_pos += len(lst)
            else:
                n_neg += len(lst)
            cnt = Counter(map(gcd, lst, repeat(aD)))
            ints = cnt.get(aD, 0)
            big = sum(1 for x in lst if x >= aD)   # words with |Psi_1| >= 1
            if D > 0:
                hit_pos += ints
                if aD != 1:
                    e_pos += Fraction(big, aD)
            else:
                hit_neg += ints
                if aD != 1:
                    e_neg += Fraction(big, aD)
            for g in cnt:
                q = aD // g
                if q > 1:
                    if D > 0:
                        minden_pos = q if minden_pos is None else min(minden_pos, q)
                    else:
                        minden_neg = q if minden_neg is None else min(minden_neg, q)
            # record values with small reduced denominator
            small = [g for g in cnt if aD // g <= 31]
            if small:
                sg = 1 if D > 0 else -1
                for x in lst:
                    g = gcd(x, aD)
                    q = aD // g
                    if q <= 31:
                        m = sg * (x // g)
                        by_den.setdefault(q, set()).add(m)
                        if q == 1:
                            (pos_int_vals if m > 0 else neg_int_vals).add(m)
        exp_pos += e_pos
        exp_neg += e_neg
        cyc_pos += e_pos / S
        cyc_neg += e_neg / S
        print(f"{S:>3} {(1 << S) - 1:>9} {n_pos:>9} {n_neg:>9} {hit_pos:>6} {hit_neg:>6}"
              f" {str(minden_pos):>16} {str(minden_neg):>16}  {dec(e_pos, 4):>8}  {dec(e_neg, 4):>8}")
    print()
    print(f"Distinct positive integer values of Psi_1 at periodic points, S <= {SMAX}:"
          f" {sorted(pos_int_vals)}")
    print(f"Distinct negative integer values: {sorted(neg_int_vals, reverse=True)}")
    print("Heuristic expected number of integer hits E = sum of 1/|2^S-3^K| over words with")
    print("num >= |2^S-3^K| (i.e. |Psi_1| >= 1) and |2^S-3^K| != 1  [columns E[int>0], E[int<0]]:")
    print(f"   per word : positive side {dec(exp_pos, 4)}   negative side {dec(exp_neg, 4)}")
    print(f"   per cycle: positive side {dec(cyc_pos, 4)}   negative side {dec(cyc_neg, 4)}")
    print("   Actual sporadic integer hits (|D| != 1, not repetitions of the |D| = 1 words):")
    print("   positive side none; negative side the eleven points of the -17 cycle (S = 11, 22).")
    print()
    print("Values with reduced denominator q <= 31 (Psi_1 = m/q <=> m lies on a cycle of 3n+q;")
    print("m < 0 <=> |m| on a cycle of 3n-q).  Showing sorted m, up to 14 of each sign:")
    for q in sorted(by_den):
        vals = by_den[q]
        pos = sorted(m for m in vals if m > 0)
        neg = sorted((m for m in vals if m < 0), reverse=True)
        print(f"   q={q:>2}: #pos={len(pos):>4} {pos[:14]}{' ...' if len(pos) > 14 else ''}")
        print(f"         #neg={len(neg):>4} {neg[:14]}{' ...' if len(neg) > 14 else ''}")
    assert pos_int_vals == {1, 2}
    print()
    print("Smallest |2^S - 3^K| on each side (the denominators available to Psi_1):")
    rows = []
    for S in range(1, 60):
        for K in range(1, S + 1):
            D = (1 << S) - 3 ** K
            rows.append((abs(D), S, K, "pos" if D > 0 else "neg"))
    for side in ("pos", "neg"):
        best = sorted(r for r in rows if r[3] == side)[:8]
        print(f"   {side}: " + ", ".join(f"|D|={a} (S={S},K={K})" for a, S, K, _ in best))
    print("   |D| = 1 occurs at (S,K) = (2,1) [pos: the cycle {1,2}], (1,1) and (3,2) [neg:")
    print("   -1 and {-5,-7,-10}].  By Mihailescu these are the only ones; every other integer")
    print("   point needs a genuine divisibility coincidence (2^S-3^K) | num, such as")
    print("   139 | 2363 for the -17 cycle.")
    print()


# --------------------------------------------------------------------------- section 5

def section_self_iteration(NMAX):
    print("=" * 78)
    print(f"SECTION 5. Phi_d iterated as a self-map: cycle type of Phi_d mod 2^n, n <= {NMAX}")
    print("=" * 78)
    print("The scaling law gives Phi_d(x) = Phi_1(x/d): composing with a dilation changes the")
    print("conjugacy class of Phi_d as a permutation of Z/2^n.  This is the one 2-adic object in")
    print("this file that is NOT d-equivariant (studied for ax+b by Bernstein-Lagarias 1996).")
    print("Every cycle length is a power of two (Phi_d is an isometry).")
    print()
    for d in (1, -1, 5, 7):
        print(f"d={d:>2}:  n: (#cycles, #fixed classes, max cycle length)")
        cells = []
        for n in range(1, NMAX + 1):
            N = 1 << n
            perm = [0] * N
            for x in range(N):
                y, v = x, 0
                for k in range(n):
                    if y & 1:
                        v |= 1 << k
                        y = (3 * y + d) // 2      # exact: 3y+d is even
                    else:
                        y //= 2
                perm[x] = v
            assert sorted(perm) == list(range(N)), "Phi_d must permute Z/2^n"
            seen = bytearray(N)
            cyc = Counter()
            for x in range(N):
                if not seen[x]:
                    length, y = 0, x
                    while not seen[y]:
                        seen[y] = 1
                        y = perm[y]
                        length += 1
                    cyc[length] += 1
            assert all(length & (length - 1) == 0 for length in cyc)
            cells.append(f"{n}:({sum(cyc.values())},{cyc[1]},{max(cyc)})")
        for i in range(0, len(cells), 8):
            print("      " + "  ".join(cells[i:i + 8]))
    print()
    print("Reading: d=1 has a slowly growing number of fixed classes (true fixed points 0,")
    print("-2^j, 2^j/3 plus non-lifting classes) and maximal cycle length 2^(n-4); d=-1 and d=7")
    print("have exactly 2 fixed classes at every level; d=7 has only 2n-2 cycles.  No link from")
    print("these invariants to cycles of T_d is known.")
    print()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mahler", type=int, default=128)
    ap.add_argument("--op", type=int, default=24)
    ap.add_argument("--smax", type=int, default=24)
    ap.add_argument("--selfn", type=int, default=16)
    args = ap.parse_args()
    section_conjugacy()
    section_mahler(args.mahler)
    section_operator(args.op)
    section_census(args.smax)
    section_self_iteration(args.selfn)
    print("ALL EXACT CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
