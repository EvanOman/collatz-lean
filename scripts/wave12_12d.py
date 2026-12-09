#!/usr/bin/env python3
"""Wave 12D (Red-Team) exact replay.

Exact integer / Fraction arithmetic only (no floats in any check; floats appear only in
printed summaries).  Standard library only.  Peak memory is a few tens of MiB.

Sections mirror Collatz/Wave12/Wave12RedTeam.lean:
  1. carry gap, Ideal Waring, 3n+d circuits, countermodels, scaling wall
  2. 3n+d basins: gcd invariant, residue-graph isomorphism, class census, d = 23 filter
  3. shadow chaining law, bit cost, multi-switch collisions
"""
import random
import sys
from fractions import Fraction as F
from itertools import combinations
from math import gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAILED:", msg)
        sys.exit(1)


# --------------------------------------------------------------------------- Strike 1
def ceil_exp(K):
    s = K * 485 // 306 + 1
    return s if 3**K < 2**s else s + 1


def ideal_waring(K):
    return 3**K % 2**K + 3**K // 2**K <= 2**K


def strike1_carry_gap():
    print("== Strike 1a: carry gap and Ideal Waring ==")
    exc = []
    for K in range(1, 4001):
        S = (3**K).bit_length()          # least S with 3^K < 2^S
        check(2 ** (S - 1) <= 3**K < 2**S, "least S")
        if K < 256:
            check(ceil_exp(K) == S, f"ceilExp {K}")
        if 2**S - 3**K < 2**K:
            exc.append(K)
        else:
            # then every S' >= S works too
            check(3**K + 2**K <= 2**S, "gap")
        # the consequence Ideal Waring would give, unconditionally
        check(3**K + 3**K // 2**K <= 2**S, f"IW denominator {K}")
    check(exc == [1, 3, 5], "exceptions")
    print("  K <= 4000 with 2^S - 3^K < 2^K :", exc)
    check(4 * 256**18 * 2**256 <= 3**256, "exp_beats_poly base")
    check(2 * 257**18 <= 3 * 256**18, "exp_beats_poly step")
    bad = [K for K in range(1, 2001) if not ideal_waring(K)]
    check(bad == [], "Ideal Waring K <= 2000")
    print("  Ideal Waring holds for all K <= 2000; exp_beats_poly base/step verified")


def short_step(n, d):
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def short_cycles(d, lim):
    seen, out = {}, []
    for s in range(1, lim):
        path, n = [], s
        while n not in seen:
            seen[n] = s
            path.append(n)
            n = short_step(n, d)
        if seen[n] == s:
            out.append(path[path.index(n):])
    return out


def circuits_of(c):
    """Rotate a shortcut cycle to a valley and split into (valley, rise, fall)."""
    L = len(c)
    if all(x % 2 for x in c):
        return None
    i = next(i for i in range(L) if c[i] % 2 == 1 and c[i - 1] % 2 == 0)
    c = c[i:] + c[:i]
    out, j = [], 0
    while j < L:
        x, k, l = c[j], 0, 0
        while j < L and c[j] % 2 == 1:
            k += 1
            j += 1
        while j < L and c[j] % 2 == 0:
            l += 1
            j += 1
        out.append((x, k, l))
    return out


def fall_sum(cs):
    """circuitFallSum of a list of (rise, fall)."""
    if not cs:
        return 0
    (k, l), rest = cs[0], cs[1:]
    return 3 ** sum(r for r, _ in rest) * 2**k * (2**l - 1) + 2 ** (k + l) * fall_sum(rest)


def strike1_circuits():
    print("== Strike 1b/1c: circuits of 3n+d, ceilings, countermodels ==")
    total = 0
    max_ratio = F(0)
    for d in [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47]:
        for cyc in short_cycles(d, 30000):
            cir = circuits_of(cyc)
            if cir is None:
                continue
            total += 1
            m = len(cir)
            cs = [(k, l) for _, k, l in cir]
            K, S = sum(k for k, _ in cs), sum(k + l for k, l in cs)
            Fs = fall_sum(cs)
            q = 3**K // 2**K
            for r in range(m):                       # every rotation
                x = cir[r][0]
                rot = cs[r:] + cs[:r]
                Fr = fall_sum(rot)
                check((2**S - 3**K) * (x + d) == d * Fr, "cycle identity")
                check(q * (x + d) <= d * Fr, "Waring ceiling (unconditional)")
                if K not in (1, 3, 5):
                    check(2**K * (x + d) <= d * Fr, "strong ceiling")
                check(q < 2 ** (S - K), "carry gap sign")
                # each circuit: x + d = 2^k a, 2^l y + d = 3^k a
                k, l = rot[0]
                a, rem = divmod(x + d, 2**k)
                check(rem == 0 and a % 2 == 1, "cofactor")
                y = cir[(r + 1) % m][0]
                check(2**l * y + d == 3**k * a, "interface")
                if m == 1:
                    check(ideal_waring(k) and a <= d, "one-circuit cofactor <= d")
                else:
                    max_ratio = max(max_ratio, F(a, d))
            del Fs
    print(f"  {total} cycles of 3n+d (16 offsets) replayed over all rotations")
    print(f"  largest multi-circuit cofactor ratio a/d seen: {max_ratio} ~ {float(max_ratio):.2f}")
    check(max_ratio > 1, "multi-circuit cofactor exceeds d")

    # exhaustive one-circuit check: (2^(k+l) - 3^k) a = d (2^l - 1)  ==>  a <= d
    cnt = 0
    for k in range(1, 40):
        if not ideal_waring(k):
            continue
        for l in range(1, 80):
            D = 2 ** (k + l) - 3**k
            if D <= 0:
                continue
            # a/d = (2^l - 1)/D in lowest terms; cofactor ratio must be <= 1
            check(2**l - 1 <= D, f"one-circuit ratio k={k} l={l}")
            cnt += 1
    print(f"  one-circuit rational cofactor (2^l - 1)/(2^(k+l) - 3^k) <= 1 on {cnt} pairs (k,l)")

    # the Lean witnesses
    wit = [
        (5, 23, [(2, 1), (1, 1)], [7, 17]),
        (13, 251, [(3, 1), (2, 2)], [33, 113]),
        (13, 341, [(1, 1), (4, 2)], [177, 17]),
        (13, 283, [(3, 1), (1, 1), (1, 1)], [37, 253, 193]),
        (5, 187, [(6, 1), (3, 1), (2, 1), (1, 2), (1, 1), (4, 4)], [3, 137, 463, 1043, 393, 37]),
    ]
    for d, x0, cs, cof in wit:
        x = x0
        for (k, l), a in zip(cs, cof):
            check(x + d == 2**k * a, "witness cofactor")
            y, rem = divmod(3**k * a - d, 2**l)
            check(rem == 0 and y % 2 == 1, "witness interface")
            x = y
        check(x == x0, "witness closes")
        K = sum(k for k, _ in cs)
        check(ideal_waring(K), "IW at witness")
    fr = {K: F(3**K % 2**K, 2**K) for K in (1, 2, 3, 4, 5, 6, 17)}
    check(fr[3] == F(3, 8) and fr[5] == F(19, 32) and fr[17] == F(34243, 131072), "fract totals")
    check(fr[1] == F(1, 2) and fr[2] == F(1, 4) and fr[4] == F(1, 16) and fr[6] == F(25, 64), "fract rises")
    check(max(fr.values()) == F(19, 32), "all fractional parts <= 19/32")
    check(2 ** (1 + 1) - 3**3 // 2**3 == 1 and 2 ** (1 + 2) - 3**5 // 2**5 == 1, "shared sign")
    print("  five Lean witnesses replayed; fractional parts:",
          ", ".join(f"K={K}: {v}" for K, v in sorted(fr.items())))


def closes(nu, c, B, bits, m):
    """m * (B^m * bits)^nu < c * 2^bits, exactly, for rational nu = p/q."""
    p, q = nu.numerator, nu.denominator
    lhs = F(m) ** q * (B**m * bits) ** p
    rhs = (c * 2**bits) ** q
    return lhs < rhs


def strike1_wall():
    print("== Strike 1d: scaling wall of fixed-base exclusions ==")
    B12 = F(154812, 100000)
    check(closes(F(1), F(1), B12, 71, 92) and not closes(F(1), F(1), B12, 71, 93), "Roth wall 92/93")
    check(closes(F(221, 25), F(1), B12, 71, 2) and not closes(F(221, 25), F(1), B12, 71, 3), "T12 wall 2/3")
    # the integer facts used in Lean
    check(92 * 154812**92 * 71 < 2**71 * 100000**92, "Lean 92")
    check(2**71 * 100000**93 <= 93 * 154812**93 * 71, "Lean 93")
    check((154812**2 * 71) ** 221 < (2**70) ** 25 * (100000**2) ** 221, "Lean T12 m=2")
    check((2**71) ** 25 * (100000**3) ** 221 <= 3**25 * (154812**3 * 71) ** 221, "Lean T12 m=3")
    print("  closing threshold m_max(nu, B) at floor 2^71, unit constant (exact):")
    print("    nu \\ B      1.2589   1.54812    1.585")
    for nu in (F(1), F(2), F(221, 25), F(11), F(18)):
        row = []
        for B in (F(12589, 10000), B12, F(1585, 1000)):
            m = 0
            while closes(nu, F(1), B, 71, m + 1):
                m += 1
            # initial segment
            check(all(closes(nu, F(1), B, 71, j) for j in range(1, m + 1)), "segment")
            check(not any(closes(nu, F(1), B, 71, j) for j in range(m + 1, m + 40)), "segment")
            row.append(m)
        print(f"    {float(nu):6.2f}    {row[0]:6d}   {row[1]:6d}   {row[2]:6d}")
    print("  floors needed for m circuits grow like B^(nu m): bits needed, nu = 1 / 8.84, B = 1.54812:")
    for m in (69, 112, 200, 1000):
        out = []
        for nu in (F(1), F(221, 25)):
            lo, hi = 2, 2
            while not closes(nu, F(1), B12, hi, m):
                hi *= 2
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if closes(nu, F(1), B12, mid, m):
                    hi = mid
                else:
                    lo = mid
            out.append(hi)
        print(f"    m = {m:5d}: floor 2^{out[0]} (nu = 1), 2^{out[1]} (nu = 8.84)")
    # pseudo-cycle signature: K = 2m, S = bitlen(3^K), m >= X
    for m in (2, 5, 17, 100, 1000):
        K = 2 * m
        S = (3**K).bit_length()
        check(m <= K and K + m <= S and 3**K < 2**S and 2 ** (S - 1) <= 3**K, "pseudo-cycle")
    print("  pseudo-cycle signatures (K, S) = (2m, bitlen 3^(2m)) verified")


# --------------------------------------------------------------------------- Strike 2
def step_d(n, d):
    return n // 2 if n % 2 == 0 else 3 * n + d


def frozen_cycle(t, d):
    L, n = [t], step_d(t, d)
    while n != t:
        L.append(n)
        n = step_d(n, d)
    return L


def census(d, targets, X):
    """Label each start <= X by the index of the cycle (given by targets) it reaches."""
    cyc_id = {}
    for i, t in enumerate(targets):
        for v in frozen_cycle(t, d):
            cyc_id[v] = i
    lab = bytearray(X + 1)          # 0 = unknown, i+1 = cycle i, 255 = unresolved
    for v, i in cyc_id.items():
        if v <= X:
            lab[v] = i + 1
    for s in range(1, X + 1):
        if lab[s]:
            continue
        path, n, steps, res = [], s, 0, None
        while True:
            if n <= X and lab[n]:
                res = lab[n]
                break
            if n in cyc_id:
                res = cyc_id[n] + 1
                break
            if n <= X:
                path.append(n)
            n = step_d(n, d)
            steps += 1
            if steps > 100000:
                res = 255
                break
        for v in path:
            lab[v] = res
    return lab


def strike2():
    print("== Strike 2: 3n+d basins and residue filters ==")
    # gcd invariant, root copy
    for d in (5, 7, 11, 13, 23, 25, 35):
        for n in range(1, 3000):
            check(gcd(step_d(n, d), d) == gcd(n, d), "gcd invariant")
            check(step_d(d * n, d) == d * step_d(n, 1), "root copy")
    print("  gcd(n, d) invariant and stepD d (d n) = d step n: d in {5,7,11,13,23,25,35}, n < 3000")
    # residue graph isomorphism at moduli prime to d
    for d in (5, 7, 11, 13, 23):
        for M in range(1, 41):
            if gcd(d, M) != 1:
                continue
            e1 = {(n % M, step_d(n, 1) % M) for n in range(1, 4 * M * 3 + 1)}
            ed = {(n % M, step_d(n, d) % M) for n in range(1, 4 * M * 3 * d + 1)}
            check({((d * r) % M, (d * r2) % M) for r, r2 in e1} == ed, f"residue graph d={d} M={M}")
    print("  residue graph of 3n+d = d * residue graph of 3n+1 at every modulus M <= 40 prime to d")

    X = 10**6
    for d, targets, mods in [
        (5, [1, 19, 23, 187, 347, 5], (8, 9, 12, 16, 27, 7)),
        (13, [1, 131, 211, 227, 251, 259, 283, 287, 319, 13], (8, 9, 12, 16, 27, 7)),
        (11, [1, 13, 11], (8, 9, 12, 16, 27, 7)),
        (7, [5, 7], (8, 9, 12, 16, 27, 5)),
    ]:
        lab = census(d, targets, X)
        check(255 not in lab[1:] and 0 not in lab[1:], "all starts resolved")
        nb = len(targets)
        tot = [0] * nb
        for s in range(1, X + 1):
            tot[lab[s] - 1] += 1
        print(f"  3n+{d}: basin sizes to 10^6:",
              ", ".join(f"{t}: {c}" for t, c in zip(targets, tot)))
        root = targets.index(d)
        # root basin = multiples of d exactly
        for s in range(1, X + 1):
            check((lab[s] - 1 == root) == (s % d == 0), "root basin is the class 0 mod d")
        for M in mods:
            cnt = [[0] * M for _ in range(nb)]
            for s in range(1, X + 1):
                cnt[lab[s] - 1][s % M] += 1
            for i in range(nb):
                if i == root:
                    continue
                check(min(cnt[i]) > 0, f"3n+{d}: basin {targets[i]} meets every class mod {M}")
            lo = min(min(cnt[i]) for i in range(nb) if i != root)
            print(f"    mod {M:2d}: every non-root basin meets every class; thinnest cell {lo}")
        # classes modulo d: non-root basins live exactly on the nonzero classes
        cnt = [[0] * d for _ in range(nb)]
        for s in range(1, X + 1):
            cnt[lab[s] - 1][s % d] += 1
        for i in range(nb):
            if i != root:
                check(cnt[i][0] == 0 and min(cnt[i][1:]) > 0, "mod d profile")
        del lab

    # tree growth: 2^k members prime to 3 below (2^(log2 d + 6))^k t
    for d, t in [(1, 1), (5, 19), (5, 23), (13, 211), (13, 251), (11, 13), (7, 5)]:
        E = d.bit_length()                      # Nat.log 2 d + 1
        level = {t}
        for k in range(1, 9):
            nxt = set()
            for n in level:
                kids = []
                for a in range(E + 1, E + 7):
                    m = 2**a * n - d
                    if m > 0 and m % 3 == 0 and (m // 3) % 3 != 0:
                        kids.append(m // 3)
                check(len(kids) == 2, "two children")
                nxt.update(kids)
            check(len(nxt) == 2 * len(level), "children distinct")
            level = nxt
            check(all(w % 2 == 1 and w % 3 != 0 and w <= (2 ** (E + 5)) ** k * t for w in level),
                  "level bounds")
        check(len(level) == 2**8, "2^k growth")
    print("  backward tree: exactly 2^k odd members prime to 3 below (2^(log2 d + 6))^k t, k <= 8")

    # d = 23: quadratic character invariant
    QR = {(y * y) % 23 for y in range(23)}
    for n in range(1, 100000):
        check((step_d(n, 23) % 23 in QR) == (n % 23 in QR), "square invariant mod 23")
    check(41 % 23 in QR and 5 not in QR and 7 not in QR, "41 square; 5, 7 non-squares")
    check(len(frozen_cycle(41, 23)) == 69 and len(frozen_cycle(5, 23)) == 7
          and len(frozen_cycle(7, 23)) == 7, "3n+23 cycle lengths")
    lab = census(23, [41, 5, 7, 23], 10**6)
    check(255 not in lab[1:] and 0 not in lab[1:], "3n+23 resolved")
    c = [0, 0, 0, 0]
    for s in range(1, 10**6 + 1):
        i = lab[s] - 1
        c[i] += 1
        if s % 23 == 0:
            check(i == 3, "root class")
        elif s % 23 in QR:
            check(i == 0, "squares reach 41")
        else:
            check(i in (1, 2), "non-squares reach 5 or 7")
    print(f"  3n+23 to 10^6: basin of 41 = nonzero squares mod 23 ({c[0]}), "
          f"basins of 5 / 7 = non-squares ({c[1]} / {c[2]}), root {c[3]}")
    # which prime offsets have a proper subgroup <2,3> mod d
    proper = []
    for d in range(5, 200):
        if gcd(d, 6) != 1 or any(d % p == 0 for p in range(2, int(d**0.5) + 1)):
            continue
        g, frontier = {1}, [1]
        while frontier:
            x = frontier.pop()
            for mlt in (2, 3):
                y = x * mlt % d
                if y not in g:
                    g.add(y)
                    frontier.append(y)
        if len(g) < d - 1:
            proper.append((d, (d - 1) // len(g)))
    print("  primes d < 200 with <2,3> a proper subgroup of (Z/d)^* (d, index):", proper)
    check(all(d not in dict(proper) for d in (5, 7, 11, 13)), "5,7,11,13 have full <2,3>")
    check(23 in dict(proper), "23 has proper <2,3>")


# --------------------------------------------------------------------------- Strike 3
def ghost_sum(w):
    if not w:
        return 0
    t = w[1:]
    return (3 ** sum(t) if w[0] else 0) + 2 * ghost_sum(t)


def ghost_step(x, q):
    return x // 2 if x % 2 == 0 else (3 * x + q) // 2


def follows(w, x, q):
    for b in w:
        if x % 2 != b:
            return None
        x = ghost_step(x, q)
    return x


def strike3():
    print("== Strike 3: shadow chaining and multi-switch rigidity ==")
    rng = random.Random(12)
    # one residue class per word; lifts; fair coin
    for q in (1, 5, 13):
        for L in range(1, 11):
            seen = {}
            for x in range(2**L):
                w = []
                y = x
                for _ in range(L):
                    w.append(y % 2)
                    y = ghost_step(y, q)
                w = tuple(w)
                check(w not in seen, "chain_start_unique")
                seen[w] = x
                K = sum(w)
                check(2**L * y == 3**K * x + ghost_sum(w) * q, "trace equation")
                check(2**L * (y + q) <= 3**L * (x + q), "growth cap")
                for m in (1, 2, 5):
                    check(follows(w, x + 2**L * m, q) == y + 3**K * m, "shadow_lift")
                    check((y + 3**K * m) % 2 == (y + m) % 2, "fair coin")
            check(len(seen) == 2**L, "Terras bijection")
    print("  word <-> residue class mod 2^L bijection, lift law, fair post-horizon parity: L <= 10")

    # periodic shadow law, bit cost, poly cap
    worst = F(0)
    trials = 0
    while trials < 4000:
        L = rng.randint(1, 9)
        w = [rng.randint(0, 1) for _ in range(L)]
        K = sum(w)
        if not 2**L < 3**K:
            continue
        q = rng.choice((1, 5, 7, 13))
        j = rng.randint(1, 8)
        Cw = ghost_sum(w)
        Cj = ghost_sum(w * j)
        check(Cj * 3**K + Cw * 2 ** (j * L) == Cj * 2**L + Cw * 3 ** (j * K), "ghostSum_replicate")
        # the start: n = -q C / (3^K - 2^L) mod 2^(jL), plus a random lift
        D = 3**K - 2**L
        mod = 2 ** (j * L)
        n = (-q * Cw * pow(D, -1, mod)) % mod
        n += mod * rng.randint(0, 3)
        if n == 0:
            n = mod
        y = follows(w * j, n, q)
        check(y is not None, "start follows w^j")
        Qn, Qy = D * n + q * Cw, D * y + q * Cw
        check(mod * Qy == 3 ** (j * K) * Qn, "periodic_shadow_law")
        check(Qn % mod == 0 and mod <= Qn, "bit cost")
        check(j * L <= Qn.bit_length() - 1, "horizon")
        check(Qy**5 <= Qn**8, "poly cap")
        trials += 1
        if Qn > 1:
            # exponent log Qy / log Qn compared exactly against 8/5 above; record a float
            from math import log
            worst = max(worst, F(log(Qy) / log(Qn)).limit_denominator(10**6))
    print(f"  4000 random climbing shadows: law, 2^(jL) | Q(n), Q(y)^5 <= Q(n)^8; "
          f"largest log Q(y)/log Q(n) = {float(worst):.4f} (log2 3 = 1.5850)")
    for N in range(1, 200):
        check(follows([1] * N, 2**N - 1, 1) == 3**N - 1, "Mersenne shadow")
    for j in range(1, 60):
        check(follows([1, 1, 0] * j, 2 ** (3 * j) - 5, 1) == 3 ** (2 * j) - 5, "-5 shadow")
    w17 = [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]          # the cycle through -17
    check(sum(w17) == 7 and len(w17) == 11 and ghost_sum(w17) == 17 * (3**7 - 2**11), "-17 word")
    for j in range(1, 30):
        n = 2 ** (11 * j) - 17
        y = follows(w17 * j, n, 1)
        check(y == 3 ** (7 * j) - 17, "-17 shadow")
        check(139 * n + ghost_sum(w17) == 139 * 2 ** (11 * j), "-17 bit cost")
    print("  equality cases: 2^N - 1 (N < 200), 2^(3j) - 5 (j < 60), 2^(11j) - 17 (j < 30)")

    # ghostSum injective on each signature
    for S in range(1, 15):
        for K in range(0, S + 1):
            vals = set()
            for pos in combinations(range(S), K):
                w = [0] * S
                for p in pos:
                    w[p] = 1
                vals.add(ghost_sum(w))
            from math import comb
            check(len(vals) == comb(S, K), "ghostSum injective")
    print("  ghostSum injective on every signature (K, S), S <= 14")

    # two-site identity
    def rw(n):
        return [rng.randint(0, 1) for _ in range(n)]
    for _ in range(3000):
        p, m, t = rw(rng.randint(0, 5)), rw(rng.randint(0, 5)), rw(rng.randint(0, 5))
        a, b = rw(rng.randint(1, 4)), rw(rng.randint(1, 4))
        a2, b2 = a[:], b[:]
        rng.shuffle(a2)
        rng.shuffle(b2)
        lhs = ghost_sum(p + a2 + m + b2 + t) - ghost_sum(p + a + m + b + t)
        red = 3 ** (sum(m) + sum(b)) * (ghost_sum(a2) - ghost_sum(a)) + \
            2 ** (len(a) + len(m)) * (ghost_sum(b2) - ghost_sum(b))
        check(lhs == 2 ** len(p) * 3 ** sum(t) * red, "two_site_identity")
    print("  two-site perturbation identity: 3000 random instances")

    # double switch collisions and the Lean witnesses
    for _ in range(500):
        u, v = rw(rng.randint(1, 5)), rw(rng.randint(1, 5))
        Mv = 2 ** (len(u) + len(v)) + 3 ** (sum(u) + sum(v))
        check(ghost_sum(u + v + u + v) % Mv == 0 and ghost_sum(v + u + v + u) % Mv == 0,
              "double switch collision")
    check(ghost_sum([1, 0, 1, 0]) == 7 and ghost_sum([0, 1, 0, 1]) == 14, "1010 / 0101")
    check(ghost_sum([0, 1]) - ghost_sum([1, 0]) == 1, "commutator 1")
    check(ghost_sum([1, 1, 0, 1, 0, 0, 1, 0]) == 19 * 7, "3n+25 cycle through 19")
    check(ghost_sum([1, 0, 1, 0, 1, 0, 1, 0]) == 25 * 7 == 7 * 25, "root word")
    check(ghost_sum([1, 1, 0, 0, 1, 1, 0, 0]) == 5 * 25, "3n+7 cycle through 5, twice")
    check(follows([1, 1, 0, 1, 0, 0, 1, 0], 19, 25) == 19, "19 is a cycle of 3n+25")
    check(follows([1, 1, 0, 0], 5, 7) == 5 and follows([1, 0], 7, 7) == 7, "cycles of 3n+7")
    check(3**1 * 1 + 2**2 * 1 == 7 and 3**2 * 1 + 2**4 * 1 == 25, "reduced differences")

    # exhaustive: single switch never collides, two switches do
    single, double, nonrot = 0, 0, 0
    for S in range(4, 13):
        for K in range(1, S):
            D = 2**S - 3**K
            if D <= 1:
                continue
            ws = []
            for pos in combinations(range(S), K):
                w = [0] * S
                for p in pos:
                    w[p] = 1
                ws.append(tuple(w))
            Cs = {w: ghost_sum(list(w)) for w in ws}
            divs = [M for M in range(5, D + 1) if D % M == 0]
            for M in divs:
                good = {w for w in ws if Cs[w] % M == 0}
                for w in good:
                    sites = [i for i in range(S - 1) if w[i] != w[i + 1]]
                    for i in sites:
                        v = list(w)
                        v[i], v[i + 1] = v[i + 1], v[i]
                        if tuple(v) in good:
                            single += 1
                    for i, j2 in combinations(sites, 2):
                        if j2 <= i + 1:
                            continue
                        v = list(w)
                        v[i], v[i + 1] = v[i + 1], v[i]
                        v[j2], v[j2 + 1] = v[j2 + 1], v[j2]
                        v = tuple(v)
                        if v in good:
                            double += 1
                            # collision criterion: M | 3^a e1 + 2^b e2
                            e1 = 1 if w[i] == 1 else -1
                            e2 = 1 if w[j2] == 1 else -1
                            a_ = sum(w[i + 2:j2 + 2])
                            b_ = j2 - i
                            check((3**a_ * e1 + 2**b_ * e2) % M == 0, "collision criterion")
                            check(M <= abs(3**a_ * e1 + 2**b_ * e2), "rigidity window")
                            if v not in {w[r:] + w[:r] for r in range(S)}:
                                nonrot += 1
    check(single == 0, "no single-switch collision for M >= 5")
    check(double > 0 and nonrot > 0, "two-switch collisions exist")
    print(f"  S <= 12, all M | 2^S - 3^K with M >= 5: single-switch collisions {single}, "
          f"two-switch collisions {double} (ordered), of which non-rotations {nonrot}")


def main():
    strike1_carry_gap()
    strike1_circuits()
    strike1_wall()
    strike2()
    strike3()
    print(f"ALL EXACT CHECKS PASSED ({CHECKS} checks)")


if __name__ == "__main__":
    main()
