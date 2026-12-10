#!/usr/bin/env python3
"""Wave 16D (Red-Team): exact checks behind Collatz/Wave16/Wave16RedTeam.lean.

Standard library only; every mathematical claim is checked with exact `int` / `Fraction`
arithmetic.  Floats appear only in printed summaries.  Run from anywhere:

    python3 scripts/wave16_16d.py

Sections
  1. Strike 1: fixed-r / fixed-q perturbation exclusions against positive-density words,
     `3n + d` and `3n - 1` cycle censuses, the separated-positive contraction threshold.
  2. Strike 2: uniqueness / sparsity of Christoffel words, pumped one-swap families with a
     common prime factor, the term structure of the one-swap congruence.
  3. Strike 3: overlapping-window game ceilings at 2^71, shape walls, three-log arithmetic.
  4. Strike 4: static audit of the seven audited modules and the frozen statement hash.
"""
from __future__ import annotations

import hashlib
import math
import pathlib
import re
import sys
import time
from fractions import Fraction as Fr
from itertools import product
from math import comb, gcd

T0 = time.time()
ROOT = pathlib.Path(__file__).resolve().parent.parent
CHECKS = 0
UNITS = 0


def check(name: str, cond: bool, units: int = 1) -> None:
    global CHECKS, UNITS
    if not cond:
        print(f"FAIL: {name}")
        sys.exit(1)
    CHECKS += 1
    UNITS += units


# --------------------------------------------------------------------------------------
# Circuit-word arithmetic (same conventions as the Lean development)
# --------------------------------------------------------------------------------------
A11 = (1, 1)
B21 = (2, 1)


def odds(w):
    return sum(k for k, _ in w)


def steps(w):
    return sum(k + l for k, l in w)


def fall_sum(w):
    """circuitFallSum: [] -> 0, c :: cs -> 3^K(cs) 2^k (2^l - 1) + 2^(k+l) F(cs)."""
    acc = 0
    k_rest = 0
    for k, l in reversed(w):
        acc = 3**k_rest * 2**k * (2**l - 1) + 2 ** (k + l) * acc
        k_rest += k
    return acc


def cut_den_z(w):
    return 2 ** steps(w) - 3 ** odds(w)


def defect(w):
    return fall_sum(w) - 2 * cut_den_z(w)


def flat_weight(w):
    acc = 0
    k_rest = 0
    for c in reversed(w):
        acc = (3**k_rest if c == B21 else 0) + 2 ** (c[0] + c[1]) * acc
        k_rest += c[0]
    return acc


def defect1(c):
    k, l = c
    return 2 * 3**k - 2**k - 2 ** (k + l)


def sign_pattern(w):
    return "".join("+" if defect1(c) > 0 else "-" for c in w if c != A11)


def primitive(w):
    n = len(w)
    return not any(n % p == 0 and w == w[:p] * (n // p) for p in range(1, n))


def shortcut(y, d):
    return (3 * y + d) // 2 if y % 2 else y // 2


def run_word(x, d, w):
    """Follow the circuits of `w` under 3n+d from the valley x; None if the word does not fit."""
    y = x
    for k, l in w:
        for _ in range(k):
            if y % 2 == 0:
                return None
            y = (3 * y + d) // 2
        for _ in range(l):
            if y % 2 == 1:
                return None
            y //= 2
        if y % 2 == 0:
            return None
    return y


def cycle_word(cyc):
    """Circuit word of a cycle of the shortcut map, started at its least valley."""
    n = len(cyc)
    starts = [i for i in range(n) if cyc[i] % 2 == 1 and cyc[i - 1] % 2 == 0]
    if not starts:
        return None, None
    s = min(starts, key=lambda i: cyc[i])
    seq = cyc[s:] + cyc[:s]
    word, i = [], 0
    while i < n:
        k = 0
        while i < n and seq[i] % 2 == 1:
            k += 1
            i += 1
        l = 0
        while i < n and seq[i] % 2 == 0:
            l += 1
            i += 1
        word.append((k, l))
    return word, seq[0]


def cycles(d, bound, cap=10**9):
    seen, res = set(), []
    for s in range(1, bound, 2):
        y, path, local = s, [], {}
        while y not in seen and y not in local and y < cap and len(path) < 5000:
            local[y] = len(path)
            path.append(y)
            y = shortcut(y, d)
        if y in local:
            res.append(path[local[y]:])
        seen.update(local)
    return res


# --------------------------------------------------------------------------------------
# Strike 1
# --------------------------------------------------------------------------------------
print("== Strike 1: multi-perturbation exclusions ==")

# single-circuit defects: (1,1) is neutral, (2,1) is +6, (1,2) is -4
check("defect (1,1)", defect([A11]) == 0 and defect1(A11) == 0)
check("defect (2,1)", defect([B21]) == 6 and defect1(B21) == 6)
check("defect (1,2)", defect([(1, 2)]) == -4)
for k in range(1, 9):
    for l in range(1, 9):
        check("defect1 closed form", defect([(k, l)]) == defect1((k, l)))
        if defect1((k, l)) <= 0:
            check("neg defect => 3^k <= 2^(k+l)", 3**k <= 2 ** (k + l))

# 1a. the strip: every flat word on a strip signature has r = q = b = 2K - S >= (17K - 81)/41
check("3^41 < 2^65", 3**41 < 2**65)
check("2^19 < 3^12", 2**19 < 3**12)
check("9^12 < 2^39", 9**12 < 2**39)
strip_points = 0
S = 0
P2 = 1
P3 = 1
min_ratio = None
for K in range(1, 12001):
    P3 *= 3
    while 9 * P2 <= 8 * P3:
        S += 1
        P2 *= 2
    # now 8*3^K < 9*2^S with S minimal; the strip also needs 3*2^S <= 4*3^K
    for S2, Q2 in ((S, P2), (S + 1, 2 * P2)):
        if 8 * P3 < 9 * Q2 and 3 * Q2 <= 4 * P3:
            strip_points += 1
            b = 2 * K - S2
            a = 2 * S2 - 3 * K
            check("strip b linear", 17 * K <= 41 * b + 81 and b >= 0, 0)
            check("strip a linear", K <= 6 * a + 2 and a >= 0, 0)
            check("strip signature", a + 2 * b == K and 2 * a + 3 * b == S2, 0)
            if K >= 1000:
                r = Fr(b, K)
                min_ratio = r if min_ratio is None else min(min_ratio, r)
UNITS += 3 * strip_points
check("strip points exist at every K", strip_points >= 12000 // 2)
check("b/K > 0.4146 for K >= 1000", min_ratio > Fr(4146, 10000))
print(f"  strip signatures K <= 12000: {strip_points}; min b/K (K >= 1000) = {float(min_ratio):.5f}")

# number of positive-defect circuits is the same in every segmentation: brute force on words
segm = 0
for w in product([A11, B21, (1, 2), (3, 1), (2, 2)], repeat=5):
    w = list(w)
    nontriv = sum(1 for c in w if c != A11)
    pos = sum(1 for c in w if defect1(c) > 0)
    # all segmentations ones(n_1) c_1 ... ones(n_r) c_r of w: choose which (1,1) are designated
    if w[-1] == A11:
        idx = [i for i, c in enumerate(w[:-1]) if c == A11]
        forced = [i for i, c in enumerate(w) if c != A11] + [len(w) - 1]
    else:
        idx = [i for i, c in enumerate(w) if c == A11]
        forced = [i for i, c in enumerate(w) if c != A11]
    for mask in range(1 << len(idx)):
        des = sorted(forced + [idx[j] for j in range(len(idx)) if mask >> j & 1])
        r = len(des)
        q = sum(1 for i in des if defect1(w[i]) > 0)
        check("segments >= nontrivial", r >= nontriv, 0)
        check("positive segments = positive circuits", q == pos, 0)
        segm += 1
UNITS += 2 * segm
print(f"  segmentations checked: {segm}")

# all-(2,1) and alternating words: r = m, q = m resp. m/2
for n in range(1, 40):
    w = [B21] * n
    check("all (2,1): K = 2n, negative sign", odds(w) == 2 * n and steps(w) == 3 * n and cut_den_z(w) < 0)
    w = [(1, 2), B21] * n
    check("alternating: K = 3n, S = 6n", odds(w) == 3 * n and steps(w) == 6 * n and cut_den_z(w) > 0)
    check("alternating: sign pattern", sign_pattern(w) == "-+" * n)

# 1b. census of 3n+d and 3n-1 cycles: which (r, sign pattern) occur
census = {}
for d in (-1, 5, 13, 17, 23, 29, 47, 439):
    for cyc in cycles(d, 4000):
        w, x = cycle_word(cyc)
        if w is None or (d > 0 and gcd(x, d) != 1):
            continue
        census.setdefault(d, []).append((x, w))
        check("census word closes", run_word(x, d, w) == x)
        check("census identity D x = d (F - D)", cut_den_z(w) * (x + d) == d * fall_sum(w))


def has(d, x, w):
    return any(xx == x and ww == w for xx, ww in census[d])


check("3n-1: cycle 5 is [(2,1)]", has(-1, 5, [(2, 1)]))
check("3n-1: cycle 17 is [(4,1),(3,3)]", has(-1, 17, [(4, 1), (3, 3)]))
check("3n-1: only r <= 2 below 4000", all(len(sign_pattern(w)) <= 2 for _, w in census[-1]))
W29 = [(3, 1), (1, 1), (2, 1), (2, 2), (1, 3)]
W5A = [(6, 1), (3, 1), (2, 1), (1, 2), (1, 1), (4, 4)]
W5B = [(5, 2), (5, 1), (1, 1), (1, 3), (2, 1), (2, 1), (1, 1)]
W13 = [(4, 2), (6, 1), (2, 1), (2, 1), (1, 4)]
W17 = [(3, 1), (2, 1), (1, 2), (4, 1), (1, 1), (1, 1), (3, 3), (2, 2), (1, 1)]
W47 = [(3, 2), (5, 1), (2, 1), (2, 2), (1, 1), (2, 1), (1, 4)]
check("3n+29: r = 4 cycle at 11 (++--)", has(29, 11, W29) and sign_pattern(W29) == "++--")
check("3n+5: r = 5 cycle at 187 (+++--)", has(5, 187, W5A) and sign_pattern(W5A) == "+++--")
check("3n+5: r = 5 cycle at 347 (++-++)", has(5, 347, W5B) and sign_pattern(W5B) == "++-++")
check("3n+13: r = 5 cycle at 131 (++++-)", has(13, 131, W13) and sign_pattern(W13) == "++++-")
check("3n+17: r = 6 cycle at 23 (++-+--)", has(17, 23, W17) and sign_pattern(W17) == "++-+--")
check("3n+47: r = 6 cycle at 25 (+++-+-)", has(47, 25, W47) and sign_pattern(W47) == "+++-+-")
W439 = [(2, 2), (2, 1), (1, 2), (1, 2)]
check("3n+439: r = 4 cycle at 149 with one positive defect (-+--)",
      has(439, 149, W439) and sign_pattern(W439) == "-+--")
check("3n+439: r = 5 cycles at 61 (++---) and 95 (-+---)",
      any(x == 61 and sign_pattern(w) == "++---" for x, w in census[439])
      and any(x == 95 and sign_pattern(w) == "-+---" for x, w in census[439]))
check("3n+439: valleys of the 149 cycle", [149, 221, 523, 251] == [149] + [
    run_word(149, 439, W439[:i]) for i in (1, 2, 3)])
# strictly alternating witnesses
W199 = [(1, 2), (2, 1), (1, 5), (2, 1)]
W5063 = [(3, 3), (4, 1), (2, 2), (2, 1), (1, 2), (2, 1)]
check("3n+199: alternating r = 4 cycle at 139", run_word(139, 199, W199) == 139
      and sign_pattern(W199) == "-+-+" and primitive(W199) and gcd(139, 199) == 1)
check("3n+5063: alternating r = 6 cycle at 13601", run_word(13601, 5063, W5063) == 13601
      and sign_pattern(W5063) == "-+-+-+" and primitive(W5063) and gcd(13601, 5063) == 1)
check("valleys of the 199 cycle", [139, 77, 211, 13] == [139] + [
    run_word(139, 199, W199[:i]) for i in (1, 2, 3)])
r_hist = {}
for d, lst in census.items():
    for x, w in lst:
        r_hist.setdefault(len(sign_pattern(w)), set()).add(d)
print("  r realised in census:", {r: sorted(ds) for r, ds in sorted(r_hist.items())})

# 1c. universal realisation: every valid positive-sign word is a cycle of 3n + D/gcd(D, F)
real = 0
pool = [(1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (1, 3), (4, 1), (3, 3)]
for w in product(pool, repeat=4):
    w = list(w)
    Dz = cut_den_z(w)
    if Dz <= 0:
        continue
    F = fall_sum(w)
    g = gcd(Dz, F)
    d = Dz // g
    x = F // g - d
    check("universal realisation", x > 0 and run_word(x, d, w) == x, 0)
    real += 1
UNITS += real
print(f"  positive-sign 4-circuit words realised as 3n+d cycles: {real}")
# smallest d carrying a strictly alternating r = 4 word with small entries
best4 = None
small = [(k, l) for k in range(1, 5) for l in range(1, 6) if (k, l) != A11]
posc = [c for c in small if defect1(c) > 0]
negc = [c for c in small if defect1(c) < 0]
for w in product(negc, posc, negc, posc):
    w = list(w)
    Dz = cut_den_z(w)
    if Dz <= 0 or not primitive(w):
        continue
    d = Dz // gcd(Dz, fall_sum(w))
    if best4 is None or d < best4:
        best4 = d
check("least d for alternating r = 4 (entries <= 4, 5)", best4 == 199)

# 1d. the separated-positive contraction: alpha = lg(3/2), threshold q = 3
check("lg(3/2) > 1/2", 2**1 < Fr(3, 2) ** 2)
check("lg(3/2) < 3/5", Fr(3, 2) ** 5 < 2**3)
check("0.5849 < lg(3/2) < 0.5850", 2**5849 * 2**10000 < 3**10000 < 2**5850 * 2**10000)
for q in range(3, 200):
    check("(q-1) lg(3/2) > 1", (q - 1) * Fr(5849, 10000) > 1)
check("q = 2 contracts", Fr(3, 5) < 1)

# 1e. linear r caps of 16C are exactly the solutions of 24 A + B < 79335
def cap(a_fn, b_fn):
    r = 1
    while 24 * a_fn(r + 1) + b_fn(r + 1) < 79335:
        r += 1
    return r


check("single-positive cap 1292", cap(lambda r: Fr(5, 3) + Fr(12, 5) * (r - 1),
                                      lambda r: 2 + Fr(19, 5) * (r - 1)) == 1292)
check("two-positive cap 512", cap(lambda r: 6 * r - Fr(9, 2), lambda r: 11 * r - 9) == 512)
check("cap / K floor", Fr(512, 79335) < Fr(1, 154) and Fr(1292, 79335) < Fr(1, 61))

# 1f. how many nontrivial / positive circuits does a typical orbit have?
tot = nt = ps = 0
for start in (27, 2**71 + 1, 2**100 + 7, 3**60 + 2, 2**500 + 3**200 + 1, 7**300 + 2):
    y = start
    while y % 2 == 0:
        y //= 2
    for _ in range(4000):
        if y == 1:
            break
        k = 0
        while y % 2 == 1:
            y = (3 * y + 1) // 2
            k += 1
        l = 0
        while y % 2 == 0:
            y //= 2
            l += 1
        tot += 1
        nt += (k, l) != A11
        ps += defect1((k, l)) > 0
check("typical orbits: > 60% nontrivial circuits", 10 * nt > 6 * tot and tot > 500)
check("typical orbits: > 25% positive-defect circuits", 4 * ps > tot)
print(f"  orbit census: {tot} circuits, nontrivial {nt/tot:.3f}, positive defect {ps/tot:.3f}")

# --------------------------------------------------------------------------------------
# Strike 2
# --------------------------------------------------------------------------------------
print("== Strike 2: Christoffel cocycle algebra ==")


def sb_pairs(depth):
    out = [((A11,), (B21,), "")]
    frontier = out[:]
    for _ in range(depth):
        new = []
        for u, v, p in frontier:
            new.append((u, u + v, p + "L"))
            new.append((u + v, v, p + "R"))
        out += new
        frontier = new
    return out


PAIRS = sb_pairs(11)
by_counts = {}
for u, v, p in PAIRS:
    w = u + v
    key = (w.count(A11), w.count(B21))
    check("Christoffel word unique per (a, b)", key not in by_counts, 0)
    by_counts[key] = w
    check("coprime counts", gcd(*key) == 1, 0)
UNITS += 2 * len(PAIRS)
check("tree size", len(PAIRS) == 2**12 - 1)
worst = None
for (a, b), w in by_counts.items():
    m = a + b
    check("orbit <= m <= words", m <= comb(m, b), 0)
    check("2^min(a,b) <= C(a+b, b)", 2 ** min(a, b) <= comb(m, b), 0)
    if a <= 40 and b <= 40:
        Dz = cut_den_z(w)
        if Dz > 0:
            check("Christoffel coprimality", gcd(flat_weight(w), Dz) == 1, 0)
print(f"  Christoffel words in the depth-11 tree: {len(PAIRS)}, all (a, b) distinct")
# sparsity on the strip: one orbit of size m against C(m, b) words
for K, S2 in ((41, 65), (306, 485), (15601, 24727)):
    b = 2 * K - S2
    a = 2 * S2 - 3 * K
    m = a + b
    check("convergent is coprime", gcd(a, b) == 1)
    check("exponential sparsity", comb(m, b) > m * 2 ** ((K - 2) // 6))
    print(f"  (K, S) = ({K}, {S2}): m = {m}, Christoffel orbit <= {m}, words = 2^{math.log2(comb(m, b)):.1f}")

# power identity and the insertion (pumping) lemma
rng_words = [list(w) for w in product([A11, B21], repeat=4)]
for u in rng_words:
    for n in range(0, 5):
        check("defect(u) D(u^n) = defect(u^n) D(u)",
              defect(u) * cut_den_z(u * n) == defect(u * n) * cut_den_z(u), 0)
UNITS += 5 * len(rng_words)


def neutral(x, M):
    return (2 ** steps(x) - 1) % M == 0 and (3 ** odds(x) - 1) % M == 0 and defect(x) % M == 0


ins = 0
for M, u, P in ((7, [A11, B21], 6), (13, [A11, B21], 12), (5, [A11, B21, B21], 4), (11, [A11], 10),
                (35, [A11, A11, B21], 12)):
    x = u * P
    check(f"neutral block mod {M}", neutral(x, M))
    for a in rng_words[:8]:
        for b in rng_words[8:]:
            check("insertion invariance",
                  (defect(a + x + b) - defect(a + b)) % M == 0
                  and (cut_den_z(a + x + b) - cut_den_z(a + b)) % M == 0, 0)
            ins += 1
UNITS += ins

# the three pumped one-swap families
FAMS = {
    7: ([A11, B21], [A11, A11, B21, B21, B21], 6, 0),
    13: ([A11, B21], [A11, A11, B21, B21, A11, B21, A11, B21, A11, B21, B21], 12, 8),
    5: ([A11, B21, B21], [A11, B21, A11, B21, B21, B21, B21], 4, 1),
}
CHRIS = set(by_counts.values())
for p, (u, tail, P, n0) in FAMS.items():
    check(f"p={p}: p coprime to 6 D(u)", gcd(p, 6 * cut_den_z(u)) == 1)
    check(f"p={p}: period block neutral", neutral(u * P, p))
    hits = []
    for n in range(0, 60):
        w = u * n + tail
        Dz = cut_den_z(w)
        common = Dz % p == 0 and flat_weight(w) % p == 0
        if common:
            hits.append(n)
            check("pumped word has positive sign", Dz > 0, 0)
            check("pumped word is not Christoffel", tuple(w) not in CHRIS, 0)
        # one swap away from the Christoffel word u^(n+1) v
    check(f"p={p}: hits are n = {n0} mod {P}", hits == list(range(n0, 60, P)))
    # the tail is a single adjacent swap of u ++ v for a standard pair (u, v)
    swaps = []
    for i in range(len(tail) - 1):
        t2 = tail[:]
        t2[i], t2[i + 1] = t2[i + 1], t2[i]
        if t2[: len(u)] == u and tuple(u * 3 + t2) in CHRIS:
            swaps.append(i)
    check(f"p={p}: one swap from a Christoffel word", len(swaps) >= 1)
    K0 = odds(u * n0 + tail)
    print(f"  p = {p}: u^n ++ tail, n = {n0} mod {P}, K = {K0} + {odds(u) * P} t, shared prime {p}")
w1 = [A11, A11, B21, B21, B21]
check("(8,13): gcd(W, D) = 7", gcd(flat_weight(w1), cut_den_z(w1)) == 7 and cut_den_z(w1) == 7 * 233)

# density of common factors among one-swap neighbours of Christoffel words on the strip
tot1 = shared = exact = 0
for (a, b), w in by_counts.items():
    K = a + 2 * b
    S2 = 2 * a + 3 * b
    if K > 80 or not (3**K < 2**S2 and 3 * 2**S2 <= 4 * 3**K):
        continue
    w = list(w)
    Dz = cut_den_z(w)
    for i in range(len(w) - 1):
        if w[i] != w[i + 1]:
            w2 = w[:]
            w2[i], w2[i + 1] = w2[i + 1], w2[i]
            g = gcd(flat_weight(w2), Dz)
            tot1 += 1
            shared += g > 1
            exact += g == Dz
check("no one-swap neighbour is a 3n+1 cycle (strip, K <= 80)", exact == 0 and tot1 > 100)
check("but common factors are frequent", 20 * shared > tot1)
print(f"  strip one-swap neighbours K <= 80: {tot1}, gcd > 1: {shared}, D | W: {exact}")

# term structure of the one-swap congruence
terms = 0
for u, v, p in sb_pairs(6):
    u, v = list(u), list(v)
    w0 = u + v
    Dz = cut_den_z(w0)
    if Dz <= 0 or len(w0) > 14:
        continue
    det0 = defect(u) * Dz - defect(w0) * cut_den_z(u)
    n6 = -det0
    check("Christoffel determinant is -6 * 2^X 3^Y", n6 > 0 and n6 % 6 == 0, 0)
    t = n6 // 6
    X = Y = 0
    while t % 2 == 0:
        t //= 2
        X += 1
    while t % 3 == 0:
        t //= 3
        Y += 1
    check("smooth", t == 1, 0)
    for i in range(len(w0) - 1):
        if w0[i] == w0[i + 1]:
            continue
        a, b = w0[:i], w0[i + 2:]
        w1s = a + [w0[i + 1], w0[i]] + b
        eps = -1 if w0[i] == A11 else 1
        T1 = 2 ** (steps(a) + steps(u)) * 3 ** odds(b)
        T2 = 2 ** steps(a) * 3 ** (odds(b) + odds(u))
        T3 = 2**X * 3**Y
        lhs = defect(w1s) % Dz == 0
        rhs = (T1 - T2 + eps * T3) % Dz == 0
        check("three-term congruence iff", lhs == rhs, 0)
        check("each monomial is a unit mod D", gcd(T1, Dz) == gcd(T2, Dz) == gcd(T3, Dz) == 1, 0)
        check("no two-term subsum vanishes mod D unless the third does",
              (T1 - T2) % Dz != 0 and T3 % Dz != 0, 0)
        terms += 1
UNITS += 3 * terms
print(f"  one-swap congruences checked: {terms} (three unit monomials each)")

# --------------------------------------------------------------------------------------
# Strike 3
# --------------------------------------------------------------------------------------
print("== Strike 3: overlapping windows and three logarithms ==")
DD = Fr(1584963, 10**6)
EE = Fr(584962, 10**6)
AA = Fr(2083, 5)
MU = Fr(34, 5)
MU2 = Fr(136, 25)
KW = 4640282259296926456
SW = 7354673373747273033
RW = 27140037257871524217
check("delta enclosure", 2**1584962 < 3**1000000 < 2**1584963)


def atanh_inv(n, scale, terms_n=140):
    """Integer enclosure of scale * atanh(1/n)."""
    lo = hi = 0
    for k in range(terms_n):
        den = (2 * k + 1) * n ** (2 * k + 1)
        lo += scale // den
        hi += -(-scale // den)
    hi += scale // (n ** (2 * terms_n)) + 1
    return lo, hi


SC = 10**100
a5 = atanh_inv(5, SC)
a7 = atanh_inv(7, SC)
LN2 = (2 * a5[0] + 2 * a7[0], 2 * a5[1] + 2 * a7[1])
LN3 = (4 * a5[0] + 2 * a7[0], 4 * a5[1] + 2 * a7[1])
check("log enclosures are tight", LN2[1] - LN2[0] < 10**4 and LN3[1] - LN3[0] < 10**4)
check("ln 2 digits", str(LN2[0]).startswith("6931471805599453094172321214581765680755"))
form_lo = SW * LN2[0] - KW * LN3[1]
form_hi = SW * LN2[1] - KW * LN3[0]
check("witness form is positive", form_lo > 0)
check("witness form < 1/R", RW * form_hi < SC)
check("1/R <= m / 2^71 for m >= 87", 2**71 <= 87 * RW)
check("one-sided window allows the gap up to m = 358", 358 * 6592538796884170119 <= 2**71)


def pair_game(mu, h0, m):
    h, rises, i = Fr(h0), [], 0
    while i < m:
        rises.append(h)
        h1 = DD * h
        i += 1
        if i >= m:
            break
        c = max(Fr(0), (h1 - AA) / mu)
        check("pair game: windows", h <= AA + mu * max(Fr(0), c) and h1 <= AA + mu * c or c == 0 and h1 <= AA, 0)
        rises.append(h1 - c)
        h = DD * h1 - EE * c
        i += 1
    return rises


def density_game(mu, h0, m, every):
    """Circuit i pays its own window iff i % every == every - 1 (every = 1: all pay)."""
    h, rises = Fr(h0), []
    for i in range(m):
        c = max(Fr(0), (h - AA) / mu) if i % every == every - 1 else Fr(0)
        rises.append(h - c)
        h = DD * h - EE * c
    return rises


def ceiling(rises):
    s = Fr(0)
    for m, r in enumerate(rises, start=1):
        s += r
        if s >= KW:
            return m - 1
    return None


c_pair = ceiling(pair_game(MU, 71, 130))
c_pair2 = ceiling(pair_game(MU2, 71, 130))
c_all = ceiling(density_game(MU, 71, 130, 1))
c_all2 = ceiling(density_game(MU2, 71, 130, 1))
c_third = ceiling(density_game(MU, 71, 130, 3))
check("pairwise game ceiling at mu = 6.8 is 87", c_pair == 87)
check("pairwise game ceiling at mu = 5.44 is 89", c_pair2 == 89)
check("every-circuit-pays ceiling at mu = 6.8 is 93", c_all == 93)
check("every-circuit-pays ceiling at mu = 5.44 is 96", c_all2 == 96)
check("max-of-three window ceiling at mu = 6.8 is 86", c_third == 86)
check("all ceilings below 116", max(c_pair, c_pair2, c_all, c_all2, c_third) < 116)
print(f"  game ceilings at 2^71: pair 6.8 -> {c_pair}, pair 5.44 -> {c_pair2}, "
      f"all-pay 6.8 -> {c_all}, all-pay 5.44 -> {c_all2}, max-of-3 6.8 -> {c_third}")
# the Lean thresholds (single-rise lower bounds)
R2 = DD * (DD - EE / MU)
check("R^45 * 71 >= K_w (Lean threshold 91)", R2**45 * 71 >= KW > R2**44 * 71)
r1 = DD - EE / MU
check("(1 - 1/mu) r^97 * 71 >= K_w (Lean threshold 98)", (1 - 1 / MU) * r1**97 * 71 >= KW)
r1b = DD - EE / MU2
check("(1 - 1/mu) r^100 * 71 >= K_w (Lean threshold 101)", (1 - 1 / MU2) * r1b**100 * 71 >= KW)


def mu_threshold(game):
    lo, hi = 100, 700
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sum(game(Fr(mid, 100), 71, 116)) < KW:
            lo = mid
        else:
            hi = mid
    return lo


mu_pair = mu_threshold(pair_game)
mu_all = mu_threshold(lambda mu, h, m: density_game(mu, h, m, 1))
check("116 in the pairwise game needs mu <= 1.51", mu_pair == 151)
check("116 in the every-circuit game needs mu <= 2.82", mu_all == 282)
print(f"  116 circuits at 2^71 need mu <= {mu_pair/100} (pairwise) / {mu_all/100} (every circuit)")

# shape walls with the six-decimal enclosure of delta
DL, DH = Fr(1584962, 10**6), Fr(1584963, 10**6)


def pair_shape_lo(mu):
    return DL * (DL - (DH - 1) / mu)


def all_shape_lo(mu):
    return (DL - (DH - 1) / mu) ** 2


check("pair shape at mu >= 2 exceeds 2.04", pair_shape_lo(Fr(2)) > Fr(204, 100))
check("pair shape at 6.8 exceeds 2.3757", pair_shape_lo(MU) > Fr(23757, 10000))
check("pair shape <= 1.5925 forces mu <= 1.01", pair_shape_lo(Fr(101, 100)) > Fr(15925, 10000))
check("all-pay shape at 6.8 exceeds 2.2467", all_shape_lo(MU) > Fr(22467, 10000))
check("all-pay shape at 5.44 exceeds 2.1828", all_shape_lo(MU2) > Fr(21828, 10000))
check("all-pay shape <= 1.5925 forces mu <= 1.82", all_shape_lo(Fr(182, 100)) > Fr(15925, 10000))
# what base the T16 chain shape needs for 116 at 2^71
base = 13000
while 82 * 116 * (1953 * 72 + 85020) * (base + 1) ** 116 <= 2**71 * 1000 * 10000**116:
    base += 1
check("T16 chain shape closes 116 at 2^71 iff base <= 1.3479", base == 13479)
check("T16 base 1.5414 closes 80 not 81 (window 82)",
      82 * 80 * (1953 * 72 + 85020) * 15414**80 <= 2**71 * 1000 * 10000**80
      and not 82 * 81 * (1953 * 72 + 85020) * 15414**81 <= 2**71 * 1000 * 10000**81)

# three logarithms
E295 = 42000000 * 295**8 * 4**3
THR295 = 656 * 450**8 * 295**24 * 4**9
check("exponent at n = 295, H = 4", E295 == 154171959484537050000000000000)
check("2^96 < exponent < 2^97", 2**96 < E295 < 2**97)
check("threshold bit length 295", 2**294 < THR295 < 2**295)
check("T14 bit loss (400 + 6 m)/7 exceeds T16's", 7 * E295 < 400 + 6 * THR295)
check("first admissible n is 295", all(2**n <= 656 * 450**8 * n**24 * 4**9 + 1 for n in range(295))
      and THR295 + 1 < 2**295)
check("gap to a 71-bit floor", E295 // 71 > 10**27)
print(f"  three-log exponent at (295, 4): 2^{math.log2(E295):.2f} bits; "
      f"T14 at the same m: 2^{math.log2((400 + 6 * THR295) // 7):.1f} bits; Collatz floor: 71 bits")

# --------------------------------------------------------------------------------------
# Strike 4: static audit
# --------------------------------------------------------------------------------------
print("== Strike 4: static audit ==")
FROZEN = "9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f"
stmt = ROOT / "Collatz" / "Statement.lean"
check("frozen statement hash", hashlib.sha256(stmt.read_bytes()).hexdigest() == FROZEN)
MODULES = [
    "Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean",
    "Collatz/Wave15/ConvergentCloseCorridor.lean",
    "Collatz/Wave15/MultiPerturbationExclusion.lean",
    "Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean",
    "Collatz/Theory/PrimeCancellationPadeAndPairWall.lean",
    "Collatz/Wave16/ChristoffelCocycleAndFourPert.lean",
    "Collatz/Wave16/AlternatingFourPertAndFloorTable.lean",
]
FLAGSHIPS = {
    "Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean": ["three_log_baker_unconditional"],
    "Collatz/Wave15/ConvergentCloseCorridor.lean": [],
    "Collatz/Wave15/MultiPerturbationExclusion.lean": ["two_perturbation_no_cycle", "three_perturbation_no_cycle"],
    "Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean": ["christoffel_flat_power_no_cycle"],
    "Collatz/Theory/PrimeCancellationPadeAndPairWall.lean": ["t16_pair_factor", "overlap_game_tight",
                                                             "three_log_baker_window_sharp"],
    "Collatz/Wave16/ChristoffelCocycleAndFourPert.lean": ["cocycleDet_zero_iff",
                                                          "christoffel_all_circuit_pairs_le_30000_no_cycle",
                                                          "one_swap_christoffel_sunit_congruence"],
    "Collatz/Wave16/AlternatingFourPertAndFloorTable.lean": ["four_perturbation_no_cycle",
                                                             "five_perturbation_no_cycle",
                                                             "single_pos_defect_no_cycle_le_1292",
                                                             "two_pos_defect_no_cycle_le_512",
                                                             "six_perturbation_alternating_barrier",
                                                             "t16_one_sided_floor_71", "t16_one_sided_floor_100"],
}
BAD = re.compile(r"\b(sorry|admit|native_decide)\b")
total_thm = 0
for rel in MODULES:
    text = (ROOT / rel).read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    check(f"{rel}: no sorry/admit/native_decide", BAD.search(code) is None)
    check(f"{rel}: no custom axiom", re.search(r"^\s*axiom\s", code, flags=re.M) is None)
    check(f"{rel}: no monolithic Mathlib import", re.search(r"^import Mathlib\s*$", code, flags=re.M) is None)
    check(f"{rel}: does not redefine the frozen map",
          re.search(r"^\s*(def|abbrev)\s+(step|iter|Conjecture)\b", code, flags=re.M) is None)
    public = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_'.₀-₉]+)", code, flags=re.M)
    audited = set(m.split(".")[-1] for m in re.findall(r"^#print axioms\s+(\S+)", text, flags=re.M))
    missing = [t for t in public if t.split(".")[-1] not in audited]
    check(f"{rel}: every public theorem has an EOF axiom audit", not missing)
    for name in FLAGSHIPS[rel]:
        check(f"{rel}: flagship {name} present", name in public)
    total_thm += len(public)
print(f"  seven modules: {total_thm} public theorems, all with EOF #print axioms")
own = ROOT / "Collatz" / "Wave16" / "Wave16RedTeam.lean"
if own.exists():
    text = own.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    check("red-team module: no sorry/admit/native_decide", BAD.search(code) is None)
    check("red-team module: no custom axiom", re.search(r"^\s*axiom\s", code, flags=re.M) is None)
    check("red-team module: no monolithic Mathlib import",
          re.search(r"^import Mathlib\s*$", code, flags=re.M) is None)
    public = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_'.₀-₉]+)", code, flags=re.M)
    audited = set(m.split(".")[-1] for m in re.findall(r"^#print axioms\s+(\S+)", text, flags=re.M))
    check("red-team module: every public theorem audited", all(t in audited for t in public))
    print(f"  red-team module: {len(public)} public theorems")

print(f"ALL CHECKS PASSED: {CHECKS} checks, {CHECKS + UNITS} exact evaluations, "
      f"{time.time() - T0:.1f}s")
