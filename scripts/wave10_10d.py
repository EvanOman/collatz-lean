#!/usr/bin/env python3
"""Wave 10D replay: 3n-1 against the ergodic routes, and the sign barriers of the
2-adic and base-six pictures.  Exact integer / Fraction arithmetic only.

    python3 -B scripts/wave10_10d.py                 # every section, default sizes
    python3 -B scripts/wave10_10d.py irreducible     # residue graphs of 3n+1, 3n-1, 3n+5, 3n+7
    python3 -B scripts/wave10_10d.py kl              # T9 certificate mirrored to the 3n-1 tree
    python3 -B scripts/wave10_10d.py census          # basins of the three 3n-1 cycles
    python3 -B scripts/wave10_10d.py twoadic         # dilation / sign conjugacy on Z_2
    python3 -B scripts/wave10_10d.py base6           # bulk rule, blind observables, cores

Options: --modmax N (irreducible), --census N (census cutoff), --cores N (largest core
exponent).  Every check is an assertion; a failed check aborts with a nonzero exit code.
"""
import argparse
import math
import sys
from fractions import Fraction

# --------------------------------------------------------------------------- maps


def plus(n):  # the frozen step
    return n // 2 if n % 2 == 0 else 3 * n + 1


def minus(n):
    return n // 2 if n % 2 == 0 else 3 * n - 1


def offset_map(d):
    return lambda n: n // 2 if n % 2 == 0 else 3 * n + d


def short(d):
    """Shortcut 3x+d map on all of Z (exact for odd d)."""
    return lambda x: x // 2 if x % 2 == 0 else (3 * x + d) // 2


# --------------------------------------------------------------------------- 1. residue graphs


def residue_graph(T, M):
    """Edges r -> T(n) mod M over positive n = r mod M.  T(n) mod M depends on n mod 2M."""
    adj = [set() for _ in range(M)]
    for n in range(1, 2 * M + 1):
        adj[n % M].add(T(n) % M)
    return adj


def reach(adj, s):
    seen = {s}
    stack = [s]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def closed_sets_summary(adj, M):
    """Return (root_irreducible, strongly_connected, minimal closed set through class 1)."""
    rev = [set() for _ in range(M)]
    for x in range(M):
        for y in adj[x]:
            rev[y].add(x)
    to_one = reach(rev, 1 % M)          # classes from which class 1 is reachable
    from_one = reach(adj, 1 % M)        # closure of class 1 = the minimal closed set
    root_irr = len(to_one) == M
    strong = root_irr and len(from_one) == M
    return root_irr, strong, from_one


def section_irreducible(modmax):
    print("== 1. Residue graphs: root irreducibility and strong connectivity ==")
    fam = {"3n+1": plus, "3n-1": minus, "3n+5": offset_map(5), "3n+7": offset_map(7)}
    bad = {k: [] for k in fam}
    not_strong = {k: [] for k in fam}
    for M in range(1, modmax + 1):
        graphs = {k: residue_graph(T, M) for k, T in fam.items()}
        for k, adj in graphs.items():
            root, strong, from_one = closed_sets_summary(adj, M)
            if not root:
                bad[k].append(M)
            if not strong:
                not_strong[k].append(M)
            if k in ("3n+1", "3n-1"):
                assert root, (k, M)
                assert strong == (M % 3 != 0), (k, M, strong)
                if M % 3 == 0:  # minimal closed set = classes prime to three
                    assert from_one == {r for r in range(M) if r % 3 != 0}, (k, M)
        # sign blindness: the 3n-1 graph is the negated 3n+1 graph
        gp, gm = graphs["3n+1"], graphs["3n-1"]
        for r in range(M):
            assert gm[r] == {(-y) % M for y in gp[(-r) % M]}, M
    print(f"  moduli 1..{modmax}")
    for k in fam:
        fails = bad[k]
        print(f"  {k}: root irreducible at {modmax - len(fails)}/{modmax} moduli"
              + (f"; fails at multiples of {fails[0]} (first {fails[:6]})" if fails else ""))
    for k in ("3n+1", "3n-1"):
        ns = not_strong[k]
        assert ns == [M for M in range(1, modmax + 1) if M % 3 == 0]
        print(f"  {k}: strongly connected exactly when 3 does not divide M "
              f"({modmax - len(ns)} moduli); for 3 | M the classes prime to 3 are the "
              f"minimal closed set")
    assert all(M % 5 == 0 for M in bad["3n+5"]) and bad["3n+5"][0] == 5
    assert all(M % 7 == 0 for M in bad["3n+7"]) and bad["3n+7"][0] == 7
    print("  3n-1 residue graph == negation of 3n+1 residue graph at every modulus: OK")
    print("  => irreducibility separates 3n+1 from toy/twin/3n+5/3n+7, not from 3n-1")


# --------------------------------------------------------------------------- 2. KL transfer

Q = 19683           # 3^9
PERIOD = 3 * Q      # 59049 = 3^10 weights, indexed by a // 3 for a = 2 (mod 3)
P11 = 177147        # 3^11
MIRROR = 3 * P11 - 1  # 531440 = 3^12 - 1


def t9_weights():
    """Replicate KrasikovLagariasLP.candidatePages: integer power iteration, 86 rounds."""
    n = PERIOD
    v = [65535] * n
    for _ in range(86):
        avg = [0] * n
        peak = 0
        for i in range(n):
            r = i % 3
            if r == 1:
                side = 0
            else:
                t = ((4 * i // 3) if r == 0 else ((2 * i - 1) // 3)) % Q
                side = (7853 if r == 0 else 14057) * min(v[t], v[t + Q], v[t + 2 * Q])
            x = v[i] + (3120 * v[(4 * i + 2) % n] + side) // 10000
            avg[i] = x
            if x > peak:
                peak = x
        v = [65535 * x // peak for x in avg]
    # Lean packs v[i]-1 as a 16-bit digit and reads rowWeight = digit + 1
    assert all(1 <= x <= 65536 for x in v)
    return v


def kl_divided_child(a):
    return 2 * ((2 * a - 1) // 3) if a % 9 == 2 else (2 * a - 1) // 3


def signed_side(a):
    return 2 * ((2 * a + 1) // 3) if a % 9 == 7 else (2 * a + 1) // 3


def section_kl():
    print("== 2. T9's level-11 certificate, read at -a, on the 3n-1 tree ==")
    v = t9_weights()

    def W(x):  # T9 rowWeight at a natural x = 2 (mod 3)
        return v[(x // 3) % PERIOD]

    def Wm(a):  # mirrored weight at a = 1 (mod 3)
        return W(MIRROR * a)

    # (a) T9's own rows, all residues modulo 3^12 (the child needs one extra level)
    worst_plus = None
    for a in range(2, 3 * P11, 3):
        lhs = 10000 * W(a)
        rhs = 3120 * W(4 * a)
        if a % 9 != 5:
            rhs += (7853 if a % 9 == 2 else 14057) * W(kl_divided_child(a))
        assert lhs <= rhs, a
        ratio = Fraction(rhs, lhs)
        if worst_plus is None or ratio < worst_plus:
            worst_plus = ratio
    print(f"  T9 rows (3n+1 tree): {3 * P11 // 3} rows mod 3^12 hold; least rhs/lhs = "
          f"{float(worst_plus):.9f}")
    # (b) the mirrored rows on the 3n-1 tree, all residues modulo 3^12
    worst_minus = None
    for a in range(1, 3 * P11, 3):
        lhs = 10000 * Wm(a)
        rhs = 3120 * Wm(4 * a)
        if a % 9 != 4:
            rhs += (7853 if a % 9 == 7 else 14057) * Wm(signed_side(a))
        assert lhs <= rhs, a
        ratio = Fraction(rhs, lhs)
        if worst_minus is None or ratio < worst_minus:
            worst_minus = ratio
        # the arithmetic behind the mirror (Lean: mirror_arith)
        astar = MIRROR * a
        assert astar % 3 == 2
        assert (astar % 9 == 5) == (a % 9 == 4) and (astar % 9 == 2) == (a % 9 == 7)
        if a % 9 != 4:
            assert (kl_divided_child(astar) // 3) % PERIOD == (MIRROR * signed_side(a) // 3) % PERIOD
    print(f"  mirrored rows (3n-1 tree): {3 * P11 // 3} rows mod 3^12 hold with the same "
          f"coefficients 3120/7853/14057; least rhs/lhs = {float(worst_minus):.9f}")
    assert worst_minus == worst_plus
    # (c) weights are periodic modulo 3^11 by construction; tree arithmetic on actual numbers
    for a in range(1, 200000, 3):
        four, side = 4 * a, signed_side(a)
        assert signed_parent(four) == a
        if a % 9 != 4:
            assert side % 3 == 1 and signed_parent(side) == a and side != four and side <= 4 * a
    # (d) coefficient slack and the threshold
    g_num, g_den = 21, 25
    assert Fraction(3120, 10000) ** g_den <= Fraction(1, 4) ** g_num
    assert Fraction(7853, 10000) ** g_den <= Fraction(3, 4) ** g_num
    A0 = 100000
    d0 = Fraction(3 * A0 + 6, 2 * A0 + 7)
    assert d0 == Fraction(300006, 200007)
    assert Fraction(14057, 10000) ** g_den <= d0 ** g_num
    least = None
    for A in range(1, 200000):
        if Fraction(14057, 10000) ** g_den <= Fraction(3 * A + 6, 2 * A + 7) ** g_num:
            least = A
            break
    print(f"  slack of 14057/10000 below (3/2)^(21/25): {1.5 ** 0.84 / 1.4057 - 1:.3e}; "
          f"offset absorbed for a >= {least} (Lean uses the threshold {A0})")
    # (e) the height inequalities used in Lean (edge_four, edge_double, edge_single)
    for a in list(range(1, 3000, 3)) + list(range(99991, 100300, 3)):
        lam = Fraction(2 * a + 7, 2 * a + 4)
        small = a < A0
        # potentials: pot(child) = pot(a) * (lam if small else 1); take pot(a) = 1
        potc = lam if small else Fraction(1)
        assert Fraction(1, 4) * Fraction(4 * a + 2) / potc <= a + 2
        if a % 9 == 7:
            assert Fraction(3, 4) * (signed_side(a) + 2) / potc <= a + 2
        if a % 9 == 1:
            assert d0 * (signed_side(a) + 2) / potc <= a + 2
    log_cap = sum(math.log((2 * s + 7) / (2 * s + 4)) for s in range(A0))
    print(f"  potential cap prod_(s<{A0}) (2s+7)/(2s+4) = e^{log_cap:.3f} ~ {math.exp(log_cap):.3e}; "
          f"prefactor 65536*(4*cap)^0.84 ~ {65536 * (4 * math.exp(log_cap)) ** 0.84:.3e}")
    print("  => exponent 21/25 transfers verbatim; the constant does not")


def signed_parent(n):
    if n % 4 == 0:
        return n // 4
    if n % 2 == 0:
        return (3 * (n // 2) - 1) // 2
    return (3 * n - 1) // 2


# --------------------------------------------------------------------------- 3. census

CYCLES = {1: (1, 2), 5: (5, 14, 7, 20, 10),
          17: (17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34)}


def section_census(X):
    print(f"== 3. 3n-1 on [1, {X}]: basins of the three cycles ==")
    for root, cyc in CYCLES.items():
        x = root
        for c in cyc:
            assert x == c
            x = minus(x)
        assert x == root
    label = bytearray(X + 1)   # 0 unknown, else index 1,2,3 of cycle
    ids = {1: 1, 5: 2, 17: 3}
    member = {}
    for root, cyc in CYCLES.items():
        for c in cyc:
            member[c] = ids[root]
    for n in range(1, X + 1):
        path = []
        x = n
        while True:
            if x <= X and label[x]:
                lab = label[x]
                break
            if x in member:
                lab = member[x]
                break
            path.append(x)
            x = minus(x)
            assert len(path) < 100000, "possible new cycle or divergence"
        for y in path:
            if y <= X:
                label[y] = lab
    cuts = [10 ** k for k in range(2, 10) if 10 ** k <= X]
    counts = {c: [0, 0, 0] for c in cuts}
    run = [0, 0, 0]
    ci = 0
    for n in range(1, X + 1):
        run[label[n] - 1] += 1
        if ci < len(cuts) and n == cuts[ci]:
            counts[cuts[ci]] = list(run)
            ci += 1
    print("  every start enters one of the cycles through 1, 5, 17 (min of orbit <= 17)")
    print("       X      ->1      ->5     ->17   share->1   log(count->5)/log X   X^0.84")
    for c in cuts:
        a, b, d = counts[c]
        print(f"  {c:>7} {a:>8} {b:>8} {d:>8}   {a / c:.4f}      {math.log(b) / math.log(c):.4f}"
              f"            {c ** 0.84:>10.0f}")
    a, b, d = counts[cuts[-1]]
    assert min(a, b, d) > cuts[-1] ** 0.84
    print("  => Tao's conclusion holds trivially on this range, the KL floor is far below the "
          "truth,\n     and about two thirds of all starts never reach 1")


# --------------------------------------------------------------------------- 4. 2-adic


def parity_word(d, x, k):
    T = short(d)
    w = 0
    for i in range(k):
        w |= (x & 1) << i
        x = T(x)
    return w


def transfer_matrix(d, k):
    """L_d on functions on Z/2^k: (L f)(x) = f(2x) + f((2x-d)/3)."""
    N = 1 << k
    inv3 = pow(3, -1, N)
    L = [[0] * N for _ in range(N)]
    for x in range(N):
        L[x][(2 * x) % N] += 1
        L[x][((2 * x - d) * inv3) % N] += 1
    return L


def charpoly(Mx):
    """Faddeev-LeVerrier, exact."""
    n = len(Mx)
    A = [[Fraction(v) for v in row] for row in Mx]
    Mk = [[Fraction(0)] * n for _ in range(n)]
    coeffs = [Fraction(1)]
    for k in range(1, n + 1):
        for i in range(n):
            Mk[i][i] += coeffs[-1]
        Mk = [[sum(A[i][t] * Mk[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        c = -sum(Mk[i][i] for i in range(n)) / k
        coeffs.append(c)
    return coeffs


def section_twoadic():
    print("== 4. Z_2: dilations conjugate every 3x+d (d odd) to 3x+1 ==")
    T1 = short(1)
    for d in (-1, 5, 7, -17, 11):
        Td = short(d)
        for x in range(-3000, 3001):
            assert Td(d * x) == d * T1(x)                       # T_d(d x) = d T_1(x) on Z
            assert parity_word(d, d * x, 64) == parity_word(1, x, 64)  # Phi_d(d x) = Phi_1(x)
    Tm = short(-1)
    for x in range(-5000, 5001):
        assert Tm(-x) == -T1(x)
    print("  T_d(d x) = d T_1(x) and equal 64-bit parity words, d in {-1,5,7,-17,11}: OK")
    # periodic points up to period 12 correspond under negation
    def periodic(d, lim, per):
        T = short(d)
        out = set()
        for x in range(-lim, lim + 1):
            y = x
            for _ in range(per):
                y = T(y)
            if y == x:
                out.add(x)
        return out
    for per in (1, 2, 3, 11):
        p1, pm = periodic(1, 300, per), periodic(-1, 300, per)
        assert pm == {-x for x in p1}
    print("  integer cycles: 3x+1 has {0}, {1,2}, {-1}, {-5,-7,-10}, {-17,...} and 3x-1 has their "
          "negatives")
    assert periodic(1, 300, 3) == {0, -1, -5, -7, -10} and periodic(-1, 300, 3) == {0, 1, 5, 7, 10}
    # transfer operators on locally constant functions
    for k in (3, 4, 5, 6):
        N = 1 << k
        L1 = transfer_matrix(1, k)
        for d in (-1, 5, 7):
            Ld = transfer_matrix(d, k)
            dinv = pow(d, -1, N)
            # (L_d g)(d x) = (L_1 f)(x) with g(y) = f(y/d): L_d[d x][d y] = L_1[x][y]
            for x in range(N):
                for y in range(N):
                    assert Ld[(d * x) % N][(d * y) % N] == L1[x][y]
            _ = dinv
        if k <= 5:
            c1 = charpoly(L1)
            for d in (-1, 5):
                assert charpoly(transfer_matrix(d, k)) == c1
    print("  transfer matrices on Z/2^k (k=3..6): L_d = P_d L_1 P_d^-1 with P_d the dilation "
          "permutation; equal characteristic polynomials (k<=5): OK")
    # Mahler basis under negation: binom(-x, n) = (-1)^n sum_j C(n-1, n-j) binom(x, j)
    for n in range(0, 9):
        for x in range(0, 12):
            lhs = Fraction(1)
            for i in range(n):
                lhs *= Fraction(-x - i, i + 1)
            rhs = sum((-1) ** n * math.comb(n - 1, n - j) * math.comb(x, j)
                      for j in range(0, n + 1) if n - 1 >= n - j >= 0) if n else 1
            assert lhs == rhs, (n, x)
    print("  negation acts on the Mahler basis by an integral unitriangular matrix (up to sign): "
          "the basis moves, sup norms and spectra do not")
    print("  => only the position of N inside Z_2 separates 3x+1 from 3x-1")


# --------------------------------------------------------------------------- 5. base six


def digits6(n):
    out = []
    while n:
        out.append(n % 6)
        n //= 6
    return out or [0]


def str6(n):
    return "".join(str(d) for d in reversed(digits6(n)))


def plus_short(n):
    return n // 2 if n % 2 == 0 else 3 * (n // 2) + 2


def minus_short(n):
    return n // 2 if n % 2 == 0 else 3 * (n // 2) + 1


def triple_cell(left, right):
    return 3 * (left % 2) + right // 2


def flight(T, n, stop):
    """steps until the orbit enters `stop`, glide (first time below start), log2 of peak ratio."""
    start = n
    steps = 0
    glide = None
    peak = n
    while n not in stop:
        n = T(n)
        steps += 1
        if n > peak:
            peak = n
        if glide is None and n < start:
            glide = steps
    return steps, glide, math.log2(peak) - math.log2(start)


def section_base6(cores):
    print("== 5. Base six: one carry-free bulk rule, two boundary cells ==")
    for n in range(0, 6 ** 5):
        d = digits6(n) + [0, 0]
        t = digits6(3 * n) + [0] * 8
        assert t[0] == 3 * (n % 2)
        for i in range(len(d) - 1):
            assert t[i + 1] == triple_cell(d[i + 1], d[i])
        assert plus(n) == (3 * n // 6 if n % 2 == 0 else 6 * (3 * n // 6) + 4)
        assert minus(n) == (3 * n // 6 if n % 2 == 0 else 6 * (3 * n // 6) + 2) or n == 0
        assert plus(n) // 6 == minus(n) // 6 or n == 0
        assert plus_short(n) // 6 == minus_short(n) // 6
        assert plus_short(n) == minus_short(n) + n % 2
    for l in range(6):
        for r in range(6):
            assert triple_cell(5 - l, 5 - r) == 5 - triple_cell(l, r)
    print("  digit rule of 3n, boundary forms (units 3->4 vs 3->2), bulk agreement, complement "
          "symmetry: OK for n < 6^5")
    # boundary-blind observables fail on the 5-cycle of 3n-1
    blind = {
        "n // 6": lambda n: n // 6,
        "number of base-6 cells": lambda n: len(digits6(n // 6)),
        "digit sum above units": lambda n: sum(digits6(n // 6)),
        "weighted sum d_i 2^i (i>=1)": lambda n: sum(d << i for i, d in enumerate(digits6(n // 6))),
        "leading cell": lambda n: digits6(n // 6)[-1],
    }
    for name, E in blind.items():
        fails5 = [n for n in CYCLES[5] if not E(plus(n)) < E(n)]
        fails17 = [n for n in CYCLES[17] if not E(plus(n)) < E(n)]
        assert fails5 and fails17
        print(f"    blind observable '{name}': no descent under 3n+1 at {fails5} and at "
              f"{len(fails17)} points of the 17-cycle")
    # right windows are sign blind
    for k in (1, 2, 3):
        M = 6 ** k
        for n in range(1, 4 * M):
            n2 = 2 * M * n - n
            assert (n2 + n) % M == 0 and (plus(n2) + minus(n)) % M == 0
    print("  low k cells of a 3n-1 step = negated low k cells of a 3n+1 step (k=1..3): OK")
    # cores
    for m in range(1, 40):
        x = 6 ** m - 1
        for _ in range(m):
            x = plus_short(x)
        assert x == 9 ** m - 1
        y = 6 ** m + 1
        for _ in range(m):
            y = minus_short(y)
        assert y == 9 ** m + 1
        for q in (1, 3, 5, 7):
            x = 2 ** m * q - 1
            for _ in range(m):
                x = plus_short(x)
            assert x == 3 ** m * q - 1
    print("  T+^m(2^m q - 1) = 3^m q - 1, T+^m(6^m - 1) = 9^m - 1, T-^m(6^m + 1) = 9^m + 1: OK")
    print("  base-6 strings, m = 4:")
    x = 6 ** 4 - 1
    row = []
    for _ in range(9):
        row.append(str6(x))
        x = plus_short(x)
    print("    3n+1 from 5555 :", " -> ".join(row))
    y = 6 ** 4 + 1
    row = []
    for _ in range(9):
        row.append(str6(y))
        y = minus_short(y)
    print("    3n-1 from 10001:", " -> ".join(row))
    print("  slow cores under the 3n+1 shortcut map (steps to 1, glide, both per bit of the start):")
    print("      m   2^m-1         6^m-1         2*6^m-1       3*2^m-1       9*2^m-1")
    fams = [lambda m: 2 ** m - 1, lambda m: 6 ** m - 1, lambda m: 2 * 6 ** m - 1,
            lambda m: 3 * 2 ** m - 1, lambda m: 9 * 2 ** m - 1]
    best = [(0.0, 0)] * len(fams)
    sums = [0.0] * len(fams)
    ms = [m for m in (8, 16, 32, 64, 128, 256, 512, 1024) if m <= cores]
    for m in range(4, cores + 1):
        cells = []
        for j, f in enumerate(fams):
            n = f(m)
            steps, glide, _ = flight(plus_short, n, {1})
            bits = math.log2(n)
            sums[j] += steps / bits
            if glide / bits > best[j][0]:
                best[j] = (glide / bits, m)
            cells.append(f"{steps / bits:5.2f} {glide / bits:5.2f}")
        if m in ms:
            print(f"   {m:>4}   " + "   ".join(cells))
    cnt = cores - 3
    print("   mean steps/bit: " + "  ".join(f"{s / cnt:.3f}" for s in sums)
          + "   (random starts: 1/log2(4/3)/... ~ 4.82 shortcut steps per bit)")
    print("   best glide/bit: " + "  ".join(f"{b:.3f}@m={m}" for b, m in best))
    # the same table for 3n-1 and the mirrored cores
    print("  mirrored cores under the 3n-1 shortcut map (steps to a cycle per bit, cycle reached):")
    cyc_members = set()
    for cyc in CYCLES.values():
        cyc_members.update(cyc)
    which = {}
    for root, cyc in CYCLES.items():
        for c in cyc:
            which[c] = root
    tally = {"2^m+1": {1: 0, 5: 0, 17: 0}, "6^m+1": {1: 0, 5: 0, 17: 0}}
    for m in range(4, cores + 1):
        for name, n in (("2^m+1", 2 ** m + 1), ("6^m+1", 6 ** m + 1)):
            x = n
            while x not in cyc_members:
                x = minus_short(x)
            tally[name][which[x]] += 1
    for name, t in tally.items():
        print(f"    {name}: m = 4..{cores} end in the cycles through 1/5/17: "
              f"{t[1]}/{t[5]}/{t[17]}")
    print("  => no family beats the all-ones core per bit; the all-fives block is its midpoint")


# --------------------------------------------------------------------------- main


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("section", nargs="?", default="all",
                    choices=["all", "irreducible", "kl", "census", "twoadic", "base6"])
    ap.add_argument("--modmax", type=int, default=360)
    ap.add_argument("--census", type=int, default=10 ** 6)
    ap.add_argument("--cores", type=int, default=256)
    args = ap.parse_args()
    if args.section in ("all", "irreducible"):
        section_irreducible(args.modmax)
    if args.section in ("all", "kl"):
        section_kl()
    if args.section in ("all", "census"):
        section_census(args.census)
    if args.section in ("all", "twoadic"):
        section_twoadic()
    if args.section in ("all", "base6"):
        section_base6(args.cores)
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
