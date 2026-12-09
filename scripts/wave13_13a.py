#!/usr/bin/env python3
"""Wave 13A exact replay: coupled cyclic cuts of 3n+d, and the 71-circuit certificates.

Everything is integer or Fraction arithmetic; logarithms enter only through rational
enclosures. Peak memory stays far below 1 GiB.

    python3 -B scripts/wave13_13a.py                 # all checks, rows 0-11 replayed
    python3 -B scripts/wave13_13a.py --rows 14       # replay rows 0-13 (slower)
    python3 -B scripts/wave13_13a.py --emit-generator /tmp/gen13a.lean
        # writes the Lean program that searched the cell parameters; run it with
        #   lake env lean /tmp/gen13a.lean > cells.txt   (about 45 s)

Part A replays Pillar 1 (cut identity, rotation, the cycle <-> divisibility theorem,
signature tables, order sensitivity, boxes, the valley-window bridge). Part B replays
Pillar 2 (row arithmetic, budgets, every numeric inequality the Lean proof uses, and the
chained-inverse cell test on the rows that pure Python can multiply).
"""
import argparse
import os
import re
import sys
import time
from fractions import Fraction as Fr
from itertools import permutations, product
from math import gcd

CHECKS = 0


def check(cond, label):
    global CHECKS
    if not cond:
        print("FAILED:", label)
        sys.exit(1)
    CHECKS += 1


# ---------------------------------------------------------------- logarithms
def atanh_bounds(x, n):
    s = Fr(0)
    for i in range(n):
        s += x ** (2 * i + 1) / (2 * i + 1)
    return s, s + x ** (2 * n + 1) / (2 * n + 1) / (1 - x * x)


_a = atanh_bounds(Fr(1, 3), 150)          # ln 2 = 2 atanh(1/3)
_c = atanh_bounds(Fr(1, 5), 110)          # ln(3/2) = 2 atanh(1/5)
L2 = (2 * _a[0], 2 * _a[1])
L3 = (L2[0] + 2 * _c[0], L2[1] + 2 * _c[1])
check(L2[1] - L2[0] < Fr(1, 10 ** 140) and L3[1] - L3[0] < Fr(1, 10 ** 140), "log enclosures")


def gap(S, K):
    """Enclosure of S log 2 - K log 3."""
    return S * L2[0] - K * L3[1], S * L2[1] - K * L3[0]


def pow3_le_pow2(t, r):
    """Certified 3^t <= 2^r from the enclosures (strict margin required)."""
    return t * L3[1] < r * L2[0]


# ================================================================ Part A: Pillar 1
def odds(w):
    return sum(k for k, _ in w)


def steps(w):
    return sum(k + l for k, l in w)


def fall_sum(w):
    """circuitFallSum: sum of 3^(later rises) 2^(earlier steps + k) (2^l - 1)."""
    if not w:
        return 0
    (k, l), rest = w[0], w[1:]
    return 3 ** odds(rest) * 2 ** k * (2 ** l - 1) + 2 ** (k + l) * fall_sum(rest)


def cut_den(w):
    return 2 ** steps(w) - 3 ** odds(w)


def stepd(d, n):
    return n // 2 if n % 2 == 0 else 3 * n + d


def valley_word(d, x):
    """Run the 3n+d map from the odd start x until it returns; give valleys and circuits."""
    valleys, word, n = [], [], x
    while True:
        valleys.append(n)
        k = 0
        while n % 2 == 1:
            n = (3 * n + d) // 2
            k += 1
        l = 0
        while n % 2 == 0:
            n //= 2
            l += 1
        word.append((k, l))
        if n == x:
            return valleys, word
        if len(word) > 400:
            return None


def find_cycles(d, limit):
    """All cycles of 3n+d met from starts below `limit`, as (valleys, word) from the
    least valley. Valleys are the odd terms followed by an odd shortcut step chain start."""
    seen, out = set(), []
    for s in range(1, limit, 2):
        n, path = s, {}
        for i in range(20000):
            if n in path or n in seen:
                break
            path[n] = i
            n = stepd(d, n)
        if n in path and n not in seen:
            cyc, m = [], n
            while True:
                cyc.append(m)
                m = stepd(d, m)
                if m == n:
                    break
            # a valley is an odd term whose predecessor in the cycle is even
            vs = [cyc[i] for i in range(len(cyc)) if cyc[i] % 2 == 1 and cyc[i - 1] % 2 == 0]
            if vs:
                res = valley_word(d, min(vs))
                if res is not None:
                    out.append(res)
        seen.update(path)
    return out


def part_a():
    t0 = time.time()
    # A1. valuation locking, interface equations and the all-cuts identity on real cycles
    total = 0
    cycles_by_d = {}
    for d in (1, 5, 7, 11, 13, 17, 19, 23, 25, 29):
        cycles = find_cycles(d, 3000)
        cycles_by_d[d] = cycles
        for valleys, w in cycles:
            m = len(w)
            D, total = cut_den(w), total + 1
            check(D > 0, "sign of the determinant")
            for i, (k, l) in enumerate(w):
                x, y = valleys[i], valleys[(i + 1) % m]
                k2 = w[(i + 1) % m][0]
                a0, a1 = (x + d) >> k, (y + d) >> k2
                check((x + d) % 2 ** k == 0 and (x + d) % 2 ** (k + 1) != 0, "rise locking")
                num = 3 ** k * x + d * (3 ** k - 2 ** k)
                check(num == 2 ** (k + l) * y, "affine transition")
                check(num % 2 ** k == 0 and (num >> k) % 2 ** l == 0
                      and (num >> k) % 2 ** (l + 1) != 0, "fall locking")
                check(3 ** k * a0 + d * (2 ** l - 1) == 2 ** (l + k2) * a1, "interface")
                check((num + d * 2 ** (k + l)) % 2 ** (k + l + k2) == 0, "cross locking")
                rot = w[i:] + w[:i]
                check(D * (x + d) == d * fall_sum(rot), "all-cuts identity")
            g = gcd(D, fall_sum(w))
            check(d % (D // g) == 0, "reduced denominator divides d")
            if m == 2:
                (k0, l0), (k1, l1) = w
                a0, a1 = (valleys[0] + d) >> k0, (valleys[1] + d) >> k1
                check(D * a0 == d * (2 ** (l0 + k1) * (2 ** l1 - 1) + 3 ** k1 * (2 ** l0 - 1)),
                      "two-circuit elimination a0")
                check(D * a1 == d * (2 ** (l1 + k0) * (2 ** l0 - 1) + 3 ** k0 * (2 ** l1 - 1)),
                      "two-circuit elimination a1")
            if m == 3:
                (k0, l0), (k1, l1), (k2_, l2) = w
                a0 = (valleys[0] + d) >> k0
                check(D * a0 == d * (2 ** (l0 + k1) * 2 ** (l1 + k2_) * (2 ** l2 - 1)
                                     + 3 ** k2_ * 2 ** (l0 + k1) * (2 ** l1 - 1)
                                     + 3 ** k1 * 3 ** k2_ * (2 ** l0 - 1)),
                      "three-circuit elimination")
    check(total >= 30, "enough cycles replayed")
    print(f"A1  {total} cycles of 3n+d (10 values of d): locking, interface, all cuts")

    # A2. append and rotation identities on a deterministic family of words
    seed, words = 12345, []
    for _ in range(400):
        w = []
        for _ in range(1 + seed % 6):
            seed = (seed * 6364136223846793005 + 1442695040888963407) % 2 ** 64
            w.append((1 + (seed >> 33) % 7, 1 + (seed >> 40) % 7))
        words.append(w)
    for w in words:
        for cut in range(len(w) + 1):
            a, b = w[:cut], w[cut:]
            check(fall_sum(a + b) == 3 ** odds(b) * fall_sum(a) + 2 ** steps(a) * fall_sum(b),
                  "fallSum_append")
        (k, l), cs = w[0], w[1:]
        T = 2 ** k * (2 ** l - 1)
        check(2 ** (k + l) * fall_sum(cs + [w[0]]) + 3 ** odds(w) * T
              == 3 ** k * fall_sum(w) + 2 ** steps(w) * T, "fallSum_rotate")
    print("A2  fallSum_append / fallSum_rotate on 400 words")

    # A3. cycle <-> divisibility, both directions, by running the map
    def realised(d, w):
        D = cut_den(w)
        if D <= 0 or (d * fall_sum(w)) % D:
            return None
        return d * fall_sum(w) // D - d

    tested = hits = 0
    for d in (1, 5, 7, 11, 13):
        box = list(product(range(1, 7), repeat=4))
        for t in box:
            w = [(t[0], t[1]), (t[2], t[3])]
            if cut_den(w) <= 0:
                continue
            tested += 1
            x = realised(d, w)
            if x is None:
                continue
            res = valley_word(d, x)
            check(x > 0 and x % 2 == 1 and res is not None, "constructed valley is odd, positive")
            valleys, got = res
            # the word read off the orbit is w, or w repeated cut short at the first return
            reps = len(w) // len(got)
            check(got * reps == w, "constructed valley has signature w")
            hits += 1
        for t in product(range(1, 4), repeat=6):
            w = [(t[0], t[1]), (t[2], t[3]), (t[4], t[5])]
            if cut_den(w) <= 0:
                continue
            tested += 1
            x = realised(d, w)
            if x is None:
                continue
            res = valley_word(d, x)
            check(res is not None and res[1] * (3 // len(res[1])) == w, "three-circuit construction")
            hits += 1
        # the converse on the cycles found by iteration
        for valleys, w in cycles_by_d[d]:
            check(realised(d, w) == valleys[0], "found cycle satisfies the divisibility")
    print(f"A3  dpath_cycle_iff_cut_dvd: {tested} signatures, {hits} realised, all consistent")

    # A4. every cut carries the same congruence; the determinant is rotation invariant
    for w in words:
        if cut_den(w) <= 0:
            continue
        D = cut_den(w)
        for d in (1, 5, 13):
            base = (d * fall_sum(w)) % D == 0
            for i in range(len(w)):
                rot = w[i:] + w[:i]
                check(cut_den(rot) == D and ((d * fall_sum(rot)) % D == 0) == base, "cut_dvd_rotate")
                check(gcd(D, fall_sum(rot)) == gcd(D, fall_sum(w)), "gcd is cut invariant")
    print("A4  one congruence at every cut")

    # A5. the countermodel signatures of Wave 12D
    table = [("3n+5 / 23", 5, [(2, 1), (1, 1)], 5, 28, 5),
             ("3n+13 / 251", 13, [(3, 1), (2, 2)], 13, 264, 13),
             ("3n+13 / 341", 13, [(1, 1), (4, 2)], 13, 354, 13),
             ("3n+13 / 283", 13, [(3, 1), (1, 1), (1, 1)], 13, 296, 13),
             ("3n+5 / 187", 5, [(6, 1), (3, 1), (2, 1), (1, 2), (1, 1), (4, 4)],
              5 * 1015513, 192 * 1015513, 5)]
    for name, d, w, D, F, q in table:
        check(cut_den(w) == D and fall_sum(w) == F and D // gcd(D, F) == q, name)
        check(F % D != 0, name + " closed to 3n+1")
        x = d * F // D - d
        check(valley_word(d, x)[1] == w, name + " realised")
    w6 = table[4][2]
    sw = [w6[1], w6[0]] + w6[2:]
    check(cut_den(sw) == cut_den(w6) == 1015513 * 5 and fall_sum(sw) == 44380968 * 5
          and gcd(1015513, 44380968) == 1, "order_matters constants")
    good = [p for p in permutations(w6) if (5 * fall_sum(list(p))) % cut_den(w6) == 0]
    check(len(good) == 6 and all(list(p) in [w6[i:] + w6[:i] for i in range(6)] for p in good),
          "only the six rotations of the 187 word carry a 3n+5 cycle")
    check(2 ** 11 < 3 ** 7, "the 3n-1 signature (4,1),(3,3) has the other sign")
    print("A5  signature table, order sensitivity (6 of 720 orders), sign")

    # A6. boxes and census
    def census(N, ds):
        adm, counts, heur = 0, {d: [] for d in ds}, Fr(0)
        for t in product(range(1, N + 1), repeat=4):
            w = [(t[0], t[1]), (t[2], t[3])]
            D = cut_den(w)
            if D <= 0:
                continue
            adm += 1
            F = fall_sum(w)
            if t != (1, 1, 1, 1):
                heur += Fr(1, D)
            for d in ds:
                if (d * F) % D == 0:
                    counts[d].append(w)
        return adm, counts, heur

    adm8, c8, h8 = census(8, (1, 5, 13))
    check(adm8 == 3391 and len(c8[1]) == 1 and len(c8[5]) == 5 and len(c8[13]) == 11,
          "two_circuit_census (box 8)")
    adm12, c12, h12 = census(12, (1, 5, 13))
    check(c12[1] == [[(1, 1), (1, 1)]], "boxSieve2 12")
    adm16, c16, h16 = census(16, (1, 5, 13))
    check(adm16 == 53450 and len(c16[1]) == 1 and len(c16[5]) == 5 and len(c16[13]) == 11,
          "box 16 census")
    sur3 = []
    for t in product(range(1, 6), repeat=6):
        w = [(t[0], t[1]), (t[2], t[3]), (t[4], t[5])]
        D = cut_den(w)
        if D > 0 and fall_sum(w) % D == 0:
            sur3.append(w)
    check(sur3 == [[(1, 1)] * 3], "boxSieve3 5")
    # scalar classes: how many (K, S) classes of the box hold a word, and a realised word
    classes, realised13 = set(), set()
    for t in product(range(1, 17), repeat=4):
        w = [(t[0], t[1]), (t[2], t[3])]
        if cut_den(w) > 0:
            classes.add((odds(w), steps(w)))
    for w in c16[13]:
        realised13.add((odds(w), steps(w)))
    print(f"A6  boxes: 16^4 -> {adm16} with 3^K<2^S in {len(classes)} scalar classes; "
          f"d=1: {len(c16[1])}, d=5: {len(c16[5])}, d=13: {len(c16[13])} "
          f"(in {len(realised13)} classes)")
    print(f"    heuristic count sum 1/D over nontrivial words: box 16 = {float(h16):.3f}")

    # A7. the valley-window bridge
    for e in range(3, 400):
        check(2 ** e * (2 ** e * 100 * e) ** 11 <= 2 ** (50 * e), "closesWindow_family")
    # fixed-base ceiling of Wave 12D at the same floors (nu = 11, c = 1, B = 1.54812)
    Bq = Fr(154812, 100000)
    rows = []
    for e in (3, 6, 10, 20):
        X = 2 ** (50 * e)
        m = 1
        while m * (Bq ** m * 50 * e) ** 11 < X:
            m += 1
        rows.append((e, m - 1, 2 ** e))
        check(m - 1 < 2 ** e or e < 6, "window beats the fixed base from e = 6 on")
    print("A7  window family e=3..399; scalar ceiling vs window ceiling at floor 2^(50e):",
          ", ".join(f"e={e}: {a} vs {b}" for e, a, b in rows))
    print(f"    part A: {time.time() - t0:.1f} s")


# ================================================================ Part B: Pillar 2
# (start bits B, stride s, cells n, e with 3^(s-1) <= 2^(s-1+e), evidence zone m0)
ROWS = [
    (24527, 132, 186, 77, 600), (39348, 211, 187, 123, 600), (62912, 337, 187, 197, 600),
    (100378, 616, 163, 360, 600), (160020, 982, 163, 574, 2100), (255770, 1802, 142, 1054, 2100),
    (408294, 3293, 124, 1926, 2100), (651427, 6032, 108, 3528, 2100),
    (1039332, 11057, 94, 6468, 2100), (1658821, 23040, 72, 13477, 2100),
    (2651822, 42093, 63, 24623, 2100), (4243395, 88405, 48, 51714, 2100),
    (6808978, 184027, 37, 107649, 2100), (10964088, 378072, 29, 221158, 2100),
    (17729857, 770864, 23, 450926, 2100), (28817798, 1600989, 18, 936518, 2100),
    (47161879, 3627837, 13, 2122149, 2100), (78116548, 7811655, 10, 4569525, 2100),
    (131058947, 18722707, 7, 10952081, 2100),
]
INHERITED = [93, 149, 238, 378, 615, 976, 1548, 2455, 3892, 6170, 9781, 15504]  # 84 -> 24527
FLOOR = 4563410944


def row_data():
    out, B = [], 24527
    for (b, s, n, e, m0) in ROWS:
        check(b == B, "rows chain")
        t = s - 1
        check(pow3_le_pow2(t, t + e) and not pow3_le_pow2(t, t + e - 1), "grow exponent e")
        if t <= 4000:
            check(3 ** t <= 2 ** (t + e), "grow exact")
        check(B <= s * n and s * (n - 1) < B, "cover")
        Bp, Mp = B + e, B + e + m0
        M, J = Mp + t, Mp + t - 1
        r = 0
        while 3 ** (J % 1000) > 2 ** r:
            r += 1
        check(3 ** 1000 <= 2 ** 1585, "3^1000 <= 2^1585")
        H = 1585 * (J // 1000) + r + B - J           # least H with the transfer inequality
        check(1585 * (J // 1000) + r + B <= J + H, "transferBits room")
        out.append(dict(B=B, s=s, n=n, e=e, m0=m0, t=t, Bp=Bp, Mp=Mp, M=M, J=J, r=r, H=H,
                        Hh=Mp - s - 1, ktop=s * (n - 1) + 1))
        B = H
    return out, B


def single(u):
    return 1584963 * u // 1000000 + 1


def pair11(u):
    return 2404122 * u // 1000000 + 26


def triple11(u):
    return 3710342 * u // 1000000 + 63


def rise_budget11(m, bits):
    """effectiveRiseBudget11 of Wave 12A."""
    a, b, c = bits, single(bits), min(single(single(bits)), pair11(bits))
    tot = 0
    for _ in range(m):
        tot += a
        a, b, c = b, c, min(single(c), min(pair11(b), triple11(a)))
    return tot


def rise_budget8(m, bits):
    """effectiveRiseBudget of Wave 8A: pair slope 2.448595 (+10), triple 3.822049 (+22)."""
    def p8(u):
        return 2448595 * u // 1000000 + 10

    def t8(u):
        return 3822049 * u // 1000000 + 22
    a, b, c = bits, single(bits), min(single(single(bits)), p8(bits))
    tot = 0
    for _ in range(m):
        tot += a
        a, b, c = b, c, min(single(c), min(p8(b), t8(a)))
    return tot


def part_b(R, H19):
    cost = [r["J"] for r in R]

    def T(nrows):
        return sum(INHERITED) + sum(cost[:nrows])

    check(sum(INHERITED) == 41799, "inherited 24 circuits")
    T36, T56, T60, T62 = T(6), T(16), T(18), T(19)
    B16, B18 = R[16]["B"], R[18]["B"]
    T57, T61, T63 = T56 + B16, T60 + B18, T62 + H19
    check((T36, T56, T57, T60, T61, T62, T63, H19) ==
          (697807, 80618458, 127780337, 224032247, 355091194, 384768080, 609857490, 225089410),
          "budget constants of the Lean file")
    lossless = 24527 * (Fr(1584963, 1000000) ** 19 - 1) / Fr(584963, 1000000)
    print(f"B1  rows: T(62)={T62:,}  T(63)={T63:,}  height after 62 circuits {H19:,} bits")
    print(f"    loss against lossless pair rows from 24,527 bits: {float((T62 - 41799) / lossless):.4f}")

    # closing13, count13, the 84-bit band
    check(13200 + T62 + 32767 < 397573379, "closing13 front")
    check(3 * (13200 + T63) <= 4 * 553000000, "closing13 full")
    PAY = 13200 + T62 + 32767
    check(PAY == 384814047, "pay constant")
    for h, E in ((69, 5761000), (68, 5846000), (67, 5933000), (66, 6023000), (65, 6116000)):
        check(5700000 <= E and PAY <= h * E <= 397569000, "count13 parameters")
        check(71 * 49 + h * E < 397573379, "count13 charge")
        check(71 * 49 + h * 10000000 < 737333334, "count13 big-K charge")
        for j in range(1, h + 1):                      # FrontCharge, worst case B = 34
            if j <= 54:
                ub = 49 + (j - 1) * 3120000
            elif j <= h - 2:
                ub = 13200 + T60
            elif j == h - 1:
                ub = 13200 + T61
            else:
                ub = 13200 + T62
            check(ub + 32767 <= 34 + j * E, "FrontCharge")
        for j in range(1, h + 2):                      # countHigh arc
            if j <= 1:
                ub = 49
            elif j <= 54:
                ub = 49 + (j - 1) * 3120000
            elif j <= h:
                ub = 13200 + T62
            else:
                ub = 13200 + T63
            check(ub <= 34 + (j - 1) * 10000000 or j == 1, "countHigh arc")
    check(71 * 84 + 61 * 6517496 < 397573379, "84-bit band charge")
    for j in range(1, 63):
        ub = 84 if j <= 1 else T36 if j <= 36 else T60 if j <= 60 else T61 if j == 61 else T62
        check(ub <= 84 + (j - 1) * 6517496, "84-bit band arc")

    # the seven bands
    units = 32768 * 71 - 16384 * 70 - 8192 * 69 - 6144 * 68 - 1920 * 67 - 127 * 66 - Fr(62, 2)
    check(units == 59555, "seven-band sum in units of 2^-49")
    g = gap(630138897, 397573379)
    check(Fr(units, 2 ** 49) < g[0], "seven bands below the gap at 630138897/397573379")
    exact = 2 ** 15 + 2 ** 14 + 2 ** 13 + 2 ** 11 + 2 ** 7 + 4 + Fr(62, 2 ** 35)
    check(Fr(exact, 2 ** 49) < g[0], "sharp seven-band sum")
    margin = float(g[0] * 2 ** 49)
    check(630138897 * 6189245291 == 9809721694 * 397573379 + 1, "determinant of the cutoff")
    check(gap(9809721694, 6189245291)[1] < 0, "lower convergent sign")
    six69 = 2 ** 15 + 2 ** 14 + 2 ** 13 + 2 ** 11 + 2 ** 7 + 64
    check(Fr(six69, 2 ** 49) < g[0] < Fr(six69 + 1, 2 ** 49), "Wave 12A margin at 69")
    # why 72 stops: a valley may sit between the raw floor and 2^34
    check(Fr(2 ** 49, FLOOR) > g[1] * 2 ** 49, "one valley at the raw floor exceeds the gap")
    print(f"B2  seven bands: 59,555 (Lean) / {float(exact):.1f} (sharp) against gap {margin:.3f} units of 2^-49")

    # gateway71
    check(71 * 36 + 49 * 219000 < 10781274, "gate 1 charge")
    check(Fr(71 - 50, FLOOR) + Fr(50, 2 ** 36) < Fr(12, 10 ** 9), "gate 1")
    check(71 * 36 + 54 * 1000000 < 64497107, "gate 2 charge")
    check(Fr(71 - 55, FLOOR) + Fr(55, 2 ** 36) < Fr(87, 10 ** 10), "gate 2")
    check(71 * 36 + 59 * 1750000 < 118212940, "gate 3 charge")
    check(Fr(71 - 60, FLOOR) + Fr(60, 2 ** 36) < Fr(525, 10 ** 11), "gate 3")
    check(71 * 49 + 55 * 3120000 < 171928773 and 71 * 36 + 63 * 2728900 < 171928773, "gate 4 charge")
    check(Fr(71 - 64, FLOOR) + Fr(64 - 56, 2 ** 36) + Fr(56, 2 ** 49) < Fr(175, 10 ** 11), "gate 4")
    check(not Fr(71 - 62, FLOOR) + Fr(6, 2 ** 36) + Fr(56, 2 ** 49) < Fr(175, 10 ** 11),
          "gate 4 needs 64 valleys above 2^36 at size 71")
    for j in range(1, 64):
        ub = 36 + (j - 1) * 820000 if j <= 51 else 13200 + T56 if j <= 62 else 13200 + T57
        check(ub + 32767 <= 36 + j * 2728900, "gate 4 FrontCharge")

    # exit and finish71
    far = 13200 + T62 + rise_budget8(6, H19)
    check(far < 6586818670, "all valleys reach 2^49")
    check(381158360 + rise_budget8(6, 222974937) == 5779353730, "rise budget matches Wave 12A's table")

    def cutoff(p, q, M, F, bound):
        d = (-gap(p, q)[1], -gap(p, q)[0])              # q log 3 - p log 2
        return d[0] > 0 and q * Fr(M, F) + bound * d[1] <= L2[0]

    check(cutoff(1193652440098, 753110839881, 71, 2 ** 49, 10 ** 12), "finish71 first cutoff")
    check(30602300 + rise_budget8(21, 17909000) < 10 ** 12, "finish71 floor lift")
    check(cutoff(12261796429850908150604, 7736332199829210068325, 71, 2 ** 84, 13 * 10 ** 21),
          "finish71 second cutoff")
    check(13 * 10 ** 21 > 4351452849961374434704, "above the T8 cap for 100 circuits")
    print(f"B3  gateway71, exit budget {far:,} < 6,586,818,670, finish71")

    # the conditional 2^71 ceiling
    b84 = T62 + rise_budget11(52, H19)
    b138 = T62 - 93 + rise_budget11(54, H19)
    check(b84 < 39 * 10 ** 17 and b138 < 29 * 10 ** 21, "114-circuit budgets")
    check(cutoff(6724555128221608268, 4242721909926539673, 114, 2 ** 71, 39 * 10 ** 17),
          "114: first lift")
    check(cutoff(12261796429850908150604, 7736332199829210068325, 114, 2 ** 84, 29 * 10 ** 21),
          "114: second lift")
    check(cutoff(2156746803310104260960438025216078994304,
                 1360755729128472664464206788894048264735, 114, 2 ** 138, 10 ** 39), "114: third lift")
    check(10 ** 39 > 29318556700738394087332971661840, "above the T8 cap for 150 circuits")
    # 115 fails at the first lift with the same convergent
    d1 = -gap(6724555128221608268, 4242721909926539673)[0]
    best115 = (L2[1] - 4242721909926539673 * Fr(115, 2 ** 71)) / d1
    check(T62 + rise_budget11(53, H19) > best115, "115 circuits fail the first lift")
    old = 10492284 + 370652876 + rise_budget11(52, 222974937)
    print(f"B4  conditional 2^71: budget for 114 circuits {b84:.4e} (Wave 12A rows: 112 at {old:.4e}); 115 fails")
    return T62


# ---------------------------------------------------------------- cell replay
def and_tree(Y, bs):
    for b in bs:
        Y &= Y >> b
    return Y


def cell_test(B, M, k, U, gp, p0, bs):
    """The Lean `cellTest`, literally."""
    if not (k <= B and B < M and B - k < gp and gp < p0 and p0 < M - k):
        return False
    if not (U >> gp) & 1:
        return False
    L = min(max(1585 * (k // 1000 + 1) + B - M, 0), p0)
    a = p0 - L
    X = and_tree((U >> a) & ((1 << (M - k - a)) - 1), bs)
    return X & ((1 << (L + 1)) - 1) == 1 << L


def inv_pow3(k, H):
    full = (1 << H) - 1
    a = pow(3, k) & full
    bits, x = 1, 1
    while bits < H:
        bits = min(H, 2 * bits)
        mask = (1 << bits) - 1
        x = (x * (2 - (a & mask) * x)) & mask
    check((a * x) & full == 1, "Newton inverse")
    return x


def replay_rows(R, lean_path, nrows):
    text = open(lean_path).read()
    pat = re.compile(r"private theorem rowC(\d+) : rowCheck (\d+) (\d+) (\d+) (\d+) (\d+) "
                     r"rowR\d+ rowM\d+ rowU\d+\s+(\[.*?\]) = true := by decide \+kernel", re.S)
    found = {int(m.group(1)): m for m in pat.finditer(text)}
    check(sorted(found) == list(range(19)), "nineteen rowCheck statements in the Lean file")
    total_cells = 0
    for i, r in enumerate(R):
        m = found[i]
        Bp, Mp, s, n, Hh = (int(m.group(j)) for j in range(2, 7))
        check((Bp, Mp, s, n, Hh) == (r["Bp"], r["Mp"], r["s"], r["n"], r["Hh"]), "row header")
        cells = [(int(a), int(b), [int(v) for v in c.split(",")])
                 for a, b, c in re.findall(r"\((\d+),(\d+),\[([\d, ]+)\]\)", m.group(7))]
        check(len(cells) == n - 1, "cell count")
        total_cells += len(cells)
        check(Mp <= Hh + s + 1 and 1 <= Bp and Bp + 2 <= Mp, "rowCheck guards")
        check(f"rowSound (s:={s}) (t:={r['t']}) (n:={n}) (e:={r['e']}) (B':={Bp}) (M':={Mp})" in text
              and f"private theorem row{i} : PairCeil {r['B']} {r['M']} :=" in text
              and f"Open₁₃ {r['B']} (m+2) ({r['J']}+A)" in text
              and f"(r:={r['r']}) (H:={r['H']})" in text, "row statement in the Lean file")
        # static part of every cell: guards and range of the evidence
        k = r["ktop"]
        for gp, p0, bs in cells:
            check(k <= Bp and Bp - k < gp < p0 < Mp - k and s < k, "cell guards")
            check(len(bs) == 5 and p0 + sum(bs) < Mp - k, "evidence inside the modulus")
            k -= s
        check(k == 1, "chain ends at first rise one")
        if i >= nrows:
            continue
        t0 = time.time()
        U, mask, Rp, k = inv_pow3(r["ktop"], Hh), (1 << Hh) - 1, 3 ** s, r["ktop"]
        for gp, p0, bs in cells:
            check((pow(3, k, 1 << 64) * U) % (1 << 64) == 1, "running inverse (low 64 bits)")
            check(cell_test(Bp, Mp, k, U, gp, p0, bs), f"cellTest row {i} k={k}")
            U = (U * Rp) & mask
            k -= s
        check((3 * U) & mask == 1, "chain closes on the inverse of 3")
        print(f"    row {i:2d}: {r['B']:>11,} bits, {len(cells):3d} cells replayed in {time.time() - t0:5.1f} s")
    check(total_cells == 1655, "1,655 cells")
    print(f"B5  19 rows parsed from the Lean file ({total_cells} cells); rows 0-{nrows - 1} replayed exactly")


GENERATOR = r'''
/- Wave 13A cell-parameter search. Run: lake env lean thisfile.lean
   Each ROW line is `ROW B s n e m0 [(gp,p0,[b1,..,b5]), ...]`, cells from the largest
   first rise down. The Lean module checks every cell again in the kernel. -/
def andTree (Y : Nat) (bs : List Nat) : Nat := bs.foldl (fun X b => X &&& (X >>> b)) Y
def fallRange (B M k : Nat) : Nat := 1585*(k/1000+1) + B - M
def cellTest (B M k U gp p0 : Nat) (bs : List Nat) : Bool :=
  decide (k ≤ B ∧ B < M ∧ B - k < gp ∧ gp < p0 ∧ p0 < M - k) && U.testBit gp &&
  (andTree ((U >>> (p0 - min (fallRange B M k) p0)) &&&
      ((1 <<< (M - k - (p0 - min (fallRange B M k) p0))) - 1)) bs &&&
    ((1 <<< (min (fallRange B M k) p0 + 1)) - 1) == 1 <<< min (fallRange B M k) p0)

def invPow3 (k H : Nat) : Nat := Id.run do
  let full := ((1:Nat) <<< H) - 1
  let a := (3:Nat)^k &&& full
  let mut bits := 1
  let mut x := 1
  for _ in [0:H.log2+1] do
    bits := min H (2*bits)
    let mask := ((1:Nat) <<< bits) - 1
    let r := ((a &&& mask)*x) &&& mask
    x := (x*(2+(mask+1)-r)) &&& mask
  return x

def positions (N : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut m := N
  for _ in [0:4000] do
    if m == 0 then break
    let p := m.log2
    out := out.push p
    m := m - (1 <<< p)
  return out.reverse

def ctz (z : Nat) : Nat := Id.run do
  let mut c := 0
  for _ in [0:200] do
    if z.testBit c then break
    c := c+1
  return c

def findCell (Bp Mp k U m0 seed : Nat) : Option (Nat × Nat × List Nat) := Id.run do
  let h := Mp - k
  let zb := Bp - k + 1
  let Z := (U >>> zb) &&& (((1:Nat) <<< (h - zb)) - 1)
  let c := ctz Z
  let gp := zb + c
  let Z2 := Z >>> (c+1)
  let len2 := m0 - 2 - c
  let span := len2 / 6
  let mut st := seed
  for _ in [0:200000] do
    st := (st * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    let b1 := 1 + (st >>> 33) % span
    st := (st * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    let b2 := 1 + (st >>> 33) % span
    st := (st * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    let b3 := 1 + (st >>> 33) % span
    if b1 == b2 || b2 == b3 || b1 == b3 then continue
    let N3 := andTree Z2 [b1,b2,b3]
    if N3 == 0 then continue
    let P := positions N3
    if P.size < 4 then continue
    for i in [0:P.size] do
      for j in [i+1:P.size] do
        let b4 := P[j]! - P[i]!
        let N4 := N3 &&& (N3 >>> b4)
        let P4 := positions N4
        if P4.size ≥ 2 then
          for a in [0:P4.size] do
            for b in [a+1:P4.size] do
              let b5 := P4[b]! - P4[a]!
              let p0 := gp + 1 + P4[a]!
              let bs := [b1,b2,b3,b4,b5]
              if cellTest Bp Mp k U gp p0 bs then
                return some (gp, p0, bs)
  return none

def genRow (B s n e m0 : Nat) : IO Unit := do
  let Bp := B+e
  let Mp := Bp+m0
  let H := Mp - s - 1
  let ktop := s*(n-1)+1
  let mut U := invPow3 ktop H
  let R := (3:Nat)^s
  let mask := ((1:Nat) <<< H) - 1
  let mut out : Array String := #[]
  for ii in [0:n-1] do
    let i := n-1-ii
    let k := s*i+1
    match findCell Bp Mp k U m0 (k+12345) with
    | some (gp, p0, bs) => out := out.push s!"({gp},{p0},{bs})"
    | none => throw (IO.userError s!"no cell at k={k}")
    U := (U*R) &&& mask
  if (3*U) &&& mask != 1 then throw (IO.userError "chain end mismatch")
  IO.println s!"ROW {B} {s} {n} {e} {m0} [{", ".intercalate out.toList}]"

'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rows", type=int, default=12, help="replay the cells of rows 0..ROWS-1")
    ap.add_argument("--emit-generator", metavar="PATH")
    ap.add_argument("--lean", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                    "..", "Collatz", "Wave13", "GlobalCutCouplingAndSignAsymmetry.lean"))
    args = ap.parse_args()
    if args.emit_generator:
        with open(args.emit_generator, "w") as f:
            f.write(GENERATOR)
            for (b, s, n, e, m0) in ROWS:
                f.write(f"#eval genRow {b} {s} {n} {e} {m0}\n")
        print("generator written to", args.emit_generator)
        return
    t0 = time.time()
    part_a()
    R, H19 = row_data()
    part_b(R, H19)
    replay_rows(R, args.lean, max(0, min(19, args.rows)))
    import resource
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
    print(f"ALL EXACT CHECKS PASSED ({CHECKS} checks), {time.time() - t0:.0f} s, peak RSS {rss} MiB")


if __name__ == "__main__":
    main()
