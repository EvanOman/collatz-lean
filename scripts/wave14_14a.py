#!/usr/bin/env python3
"""Wave 14A: exact arithmetic behind Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean.

Part A  Pillar 1: three logarithms on one circuit, the two-circuit trade-off, the exact
        numerators F(w) against D = 2^S - 3^K (trivial-block identity, single-perturbation
        and periodic families), and the residues F(w) mod D for m = 3, 4, 5 circuits
        on the maps 3n+d, d in {1, 5, 13, 439}.
Part B  Pillar 2: every constant of the 72-circuit argument (gate, seven counts, eight
        bands, the lattice of exponent pairs, the exits), and of the conditional 2^71
        ceiling of 116 circuits (two new pair-ceiling rows).
Part C  The Lean file is parsed and its row parameters are compared with the derivation.

Run:  python3 -B scripts/wave14_14a.py            (about 45 s, < 100 MiB)
      python3 -B scripts/wave14_14a.py --scan     (also compiles and runs the exact C scan
                                                   of the 9-circuit prefix from 2^35)
Integers and Fractions only; logarithms are rational enclosures.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from itertools import product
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
    """Certified 3^t <= 2^r from the enclosures."""
    return t * L3[1] < r * L2[0]


# ---------------------------------------------------------------- words
def odds(w):
    return sum(k for k, _ in w)


def steps(w):
    return sum(k + l for k, l in w)


def fall_sum(w):
    """circuitFallSum of the Lean development."""
    if not w:
        return 0
    (k, l), rest = w[0], w[1:]
    return 3 ** odds(rest) * 2 ** k * (2 ** l - 1) + 2 ** (k + l) * fall_sum(rest)


def cut_den(w):
    return 2 ** steps(w) - 3 ** odds(w)


def replay(d, x, w):
    """Follow the word w on 3n+d from x by the DFits relations; None if it does not fit."""
    for (k, l) in w:
        if x <= 0 or (x + d) % 2 ** k:
            return None
        a = (x + d) >> k
        top = 3 ** k * a - d
        if top <= 0 or top % 2 ** l:
            return None
        x = top >> l
        if x % 2 == 0:
            return None
    return x


def valley_word(d, x, cap=400):
    """Run 3n+d from the odd start x until it returns; give valleys and circuits."""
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
        if len(word) > cap:
            return None


# ================================================================ Part A: Pillar 1
def part_a():
    # --- A1: one circuit is a linear form in three logarithms of size < d / y
    cnt = 0
    for d in (1, 5, 13, 439):
        for x in range(1, 4001, 2):
            if gcd(x, d) != 1:
                continue
            n, seq = x, []
            for _ in range(6):                      # six consecutive circuits from x
                k, a = 0, n + d
                while a % 2 == 0:
                    a //= 2
                    k += 1
                if k == 0:
                    break
                top = 3 ** k * a - d
                l, y = 0, top
                while y % 2 == 0:
                    y //= 2
                    l += 1
                seq.append((k, l, n, y, a))
                n = y
            for i in range(len(seq) - 1):
                k, l, x0, y, a = seq[i]
                j, e = seq[i + 1][0], seq[i + 1][4]
                check(x0 + d == 2 ** k * a and 2 ** l * y + d == 3 ** k * a and y + d == 2 ** j * e,
                      "circuit relations")
                # exp(Lambda) = 2^(l+j) e / (3^k a) = 1 + d (2^l - 1) / (3^k a)
                check(2 ** (l + j) * e == 3 ** k * a + d * (2 ** l - 1), "three-log identity")
                t = Fr(d * (2 ** l - 1), 3 ** k * a)
                check(0 < t < Fr(d, y), "0 < exp(Lambda) - 1 < d / y, hence 0 < Lambda < d / y")
                cnt += 1
    print(f"A1  three-log window 0 < (l+j) log 2 - k log 3 + log(e/a) < d/y: {cnt} circuit pairs, "
          "d in {1,5,13,439} (d-blind)")

    # --- A2: the two-circuit trade-off factor (1+g)(1+g-g*delta), g = log_2 3 - 1
    check(2 ** 15849 < 3 ** 10000 and 3 ** 1000 < 2 ** 1585, "15849/10000 < log_2 3 < 1585/1000")
    glo, ghi = Fr(5849, 10000), Fr(585, 1000)
    T13 = Fr(24286, 10000)

    def factor(g, dl):
        return (1 + g) * (1 + g - g * dl)

    check(factor(ghi, Fr(1, 11)) < T13, "kappa = 11 beats the T13 pair factor (worst gamma)")
    check(factor(glo, Fr(89, 1000)) >= T13, "delta <= 0.089 does not (best gamma)")
    check(all(factor(Fr(g, 10 ** 4), Fr(1, 11)) < T13 for g in range(0, 5851)), "monotone in gamma")
    check(factor(glo, Fr(1, 12)) >= T13, "Matveev shape with C L >= 12: no gain")
    kstar = [1 / ((1 + g - T13 / (1 + g)) / g) for g in (glo, ghi)]
    check(11 < kstar[1] <= kstar[0] < Fr(1125, 100), "threshold exponent between 11 and 11.25")
    check(factor(ghi, 1) == Fr(1585, 1000) ** 1 * 1 and factor(glo, 1) == 1 + glo, "kappa = 1 factor")
    check(Fr(12589, 10000) ** 2 < 1 + glo and 1 + ghi < Fr(1259, 1000) ** 2, "sqrt(1.585) = 1.2589..")
    print(f"A2  trade-off factor < 2.4286 iff kappa < {float(kstar[1]):.3f}..{float(kstar[0]):.3f}; "
          "kappa = 1 (ABC shape) gives pair factor 1.585, base 1.2589 per circuit")
    # sharpness profile of tradeoff_sharp
    for g, dl, H0 in ((glo, Fr(1, 11), 100), (ghi, Fr(1, 3), 7), (Fr(1, 2), 1, 1), (Fr(1, 2), 0, 5)):
        k1, H1 = H0, (1 + g) * H0
        k2 = (1 - dl) * H1
        H2 = H1 + g * k2
        check(k1 <= H0 and k2 <= H1 and H1 <= H0 + g * k1 and H2 == factor(g, dl) * H0, "sharp profile")

    # --- A3: exact numerators
    ones = lambda n: [(1, 1)] * n
    for n in range(0, 9):
        check(fall_sum(ones(n)) + 2 * 3 ** n == 2 * 4 ** n, "F((1,1)^n) = 2 (4^n - 3^n)")
        for v in ([], [(2, 1)], [(1, 3), (2, 2)], [(3, 1), (1, 1), (2, 5)], [(5, 4)]):
            lhs = fall_sum(ones(n) + v) - 2 * cut_den(ones(n) + v)
            check(lhs == 4 ** n * (fall_sum(v) - 2 * cut_den(v)), "trivial-block identity")
    fam = between = positive = 0
    for n in range(0, 13):
        for k in range(1, 15):
            for l in range(1, 17):
                w = ones(n) + [(k, l)]
                D, F = cut_den(w), fall_sum(w)
                c = 2 * 3 ** k - 2 ** k * (2 ** l + 1)
                check(F - 2 * D == 4 ** n * c, "almost-constant defect")
                if D <= 0:
                    continue
                fam += 1
                check(F > D, "D < F")
                if c < 0:
                    check(D < F < 2 * D, "negative defect: D < F < 2 D")
                    between += 1
                elif c > 0:
                    positive += 1
                check((F % D == 0) == ((k, l) == (1, 1)), "D | F only for the trivial word")
                # any position of the perturbation: rotation
                for a in range(0, n + 1, max(1, n // 3)):
                    wr = ones(a) + [(k, l)] + ones(n - a)
                    check((fall_sum(wr) % D == 0) == ((k, l) == (1, 1)), "rotated perturbation")
    check((2 * 3 ** 1 - 2 * 3, 2 * 3 ** 2 - 4 * 3, 2 * 3 ** 3 - 8 * 3) == (0, 6, 30), "defect signs")
    print(f"A3  single-perturbation family (1,1)^n (k,l): {fam} words with D > 0, "
          f"{between} have D < F < 2D, {positive} have positive defect; D | F only for (1,1)^m")
    # the tail estimate used in Lean: 2048 j^9 < 2^j from j = 71
    check(2048 * 71 ** 9 < 2 ** 71, "2048 j^9 < 2^j at j = 71")
    check(all(2 * j ** 9 >= (j + 1) ** 9 for j in range(13, 400)), "(j+1)^9 <= 2 j^9 from j = 13")
    # periodic words
    for u in ([(1, 1)], [(2, 1), (1, 2)], [(1, 2), (3, 1), (1, 1)], [(2, 3)]):
        Du, Fu = cut_den(u), fall_sum(u)
        for r in range(1, 6):
            w = u * r
            check(fall_sum(w) * Du == Fu * cut_den(w), "F(u^r) D(u) = F(u) D(u^r)")
            G = sum(2 ** (steps(u) * i) * 3 ** (odds(u) * (r - 1 - i)) for i in range(r))
            check(fall_sum(w) == Fu * G and cut_den(w) == Du * G, "geometric factor")
    # every word carries a cycle of 3n + D(w)
    for w in ([(1, 2), (2, 2)], [(3, 2), (1, 1), (1, 3)], [(2, 3), (2, 2), (1, 1), (1, 2)]):
        D, F = cut_den(w), fall_sum(w)
        check(D > 0 and replay(D, F - D, w) == F - D, "3n + D(w) carries w at x = F - D")
    print("    periodic words: F(u^r) = F(u) * (D(u^r)/D(u)); every valid word closes on 3n + D(w)")


def part_residues():
    """F(w) mod D over boxes of words with m = 3, 4, 5 circuits."""
    boxes = {3: (9, 9), 4: (5, 5), 5: (3, 4)}
    ds = (1, 5, 13, 439)
    for m, (R, Lmax) in boxes.items():
        letters = [(k, l) for k in range(1, R + 1) for l in range(1, Lmax + 1)]
        pk = {c: (3 ** c[0], 2 ** c[0] * (2 ** c[1] - 1), 2 ** (c[0] + c[1])) for c in letters}
        tot = 0
        hits = {d: 0 for d in ds}
        model = {d: Fr(0) for d in ds}
        bins = [0] * 10
        quot = [0] * 4                                  # floor(F/D) = 1, 2, 3, >= 4
        maxq = Fr(0)
        cyc = {d: set() for d in ds}
        trivial = tuple([(1, 1)] * m)
        for w in product(letters, repeat=m):
            F, P3, P2 = 0, 1, 1                         # F and 3^K from the right
            for c in reversed(w):
                a3, mid, a2 = pk[c]
                F = P3 * mid + a2 * F
                P3 *= a3
                P2 *= a2
            D = P2 - P3
            if D <= 0:
                continue
            tot += 1
            q, r = divmod(F, D)
            check(q >= 1 and F % 2 == 0 and D % 2 == 1, "D <= F, F even, D odd")
            bins[10 * r // D] += 1
            quot[min(q, 4) - 1] += 1
            if Fr(F, D) > maxq:
                maxq = Fr(F, D)
            for d in ds:
                if w != trivial:
                    model[d] += Fr(gcd(D, d), D)
                if (d * r) % D == 0:
                    x = d * F // D - d
                    check(x > 0 and replay(d, x, w) == x, "a hit is a cycle of 3n+d on this word")
                    cyc[d].add(min(valley_word(d, x)[0]))
                    if w != trivial:
                        hits[d] += 1
                else:
                    check(w != trivial, "the trivial word always closes (at x = d)")
        check(hits[1] == 0 and cyc[1] == {1}, "d = 1: the only word with D | F is the trivial one")
        check(maxq < 4563410945, "no word of the box reaches the quotient floor F >= 4563410945 D")
        print(f"A4  m={m}, rises<={R}, falls<={Lmax}: {tot} words with D>0; max F/D = {float(maxq):.1f}; "
              f"floor(F/D) = 1,2,3,>=4 for {[round(100 * c / tot, 1) for c in quot]} %")
        print(f"      deciles of (F mod D)/D in %: {[round(100 * b / tot, 1) for b in bins]}")
        for d in ds:
            print(f"      d={d:>3}: nontrivial words with D | d F: {hits[d]:>3}   uniform model "
                  f"sum gcd(D,d)/D = {float(model[d]):7.3f}   cycles met (least valley): {sorted(cyc[d])}")
    print("    F mod D is far from equidistributed: F/D is Archimedean-concentrated just above 1. The hit "
          "counts at")
    print("    d = 5, 13 are of the size of the uniform model; d = 439 swings between 0 and 18. At d = 1 "
          "there is no hit")
    print("    beyond the trivial word, against a model mass of 0.5 to 1.7 per box: these boxes alone do "
          "not separate")
    print("    d = 1 from d > 1.")


# ================================================================ Part B: Pillar 2
ROWS13 = [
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
ROWS14 = [(225089410, 28136177, 8, 16458608, 2100), (382855892, 76571179, 5, 44791268, 2100)]
INHERITED = [93, 149, 238, 378, 615, 976, 1548, 2455, 3892, 6170, 9781, 15504]  # 84 -> 24527
FLOOR = 4563410944
KS, SS = 397573379, 630138897


def row_data(rows, B):
    out = []
    for (b, s, n, e, m0) in rows:
        check(b == B, "rows chain")
        t = s - 1
        check(pow3_le_pow2(t, t + e) and not pow3_le_pow2(t, t + e - 1), "grow exponent e")
        check(B <= s * n and s * (n - 1) < B, "cover")
        Bp, Mp = B + e, B + e + m0
        M, J = Mp + t, Mp + t - 1
        r = 0
        while 3 ** (J % 1000) > 2 ** r:
            r += 1
        H = 1585 * (J // 1000) + r + B - J
        check(1585 * (J // 1000) + r + B <= J + H, "transferBits room")
        check(Mp <= (Mp - s - 1) + s + 1 and Bp + 2 <= Mp, "rowCheck side conditions")
        out.append(dict(B=B, s=s, n=n, e=e, m0=m0, t=t, Bp=Bp, Mp=Mp, M=M, J=J, r=r, H=H,
                        Hh=Mp - s - 1, ktop=s * (n - 1) + 1))
        B = H
    return out, B


def single(u):
    return 1584963 * u // 1000000 + 1


def rise_budget11(m, bits):
    """effectiveRiseBudget11 of Wave 12A."""
    pair = lambda u: 2404122 * u // 1000000 + 26
    triple = lambda u: 3710342 * u // 1000000 + 63
    a, b, c = bits, single(bits), min(single(single(bits)), pair(bits))
    tot = 0
    for _ in range(m):
        tot += a
        a, b, c = b, c, min(single(c), min(pair(b), triple(a)))
    return tot


def rise_budget8(m, bits):
    """effectiveRiseBudget of Wave 8A."""
    pair = lambda u: 2448595 * u // 1000000 + 10
    triple = lambda u: 3822049 * u // 1000000 + 22
    a, b, c = bits, single(bits), min(single(single(bits)), pair(bits))
    tot = 0
    for _ in range(m):
        tot += a
        a, b, c = b, c, min(single(c), min(pair(b), triple(a)))
    return tot


def cutoff(p, q, G, bound):
    """Hypotheses of linear_gap_cutoff: q G + bound (q log 3 - p log 2) <= log 2."""
    d = (-gap(p, q)[1], -gap(p, q)[0])
    return d[0] > 0 and q * G + bound * d[1] <= L2[0]


def convergents(n):
    lo, hi = L3[0] / L2[1], L3[1] / L2[0]
    out, h0, h1, k0, k1 = [], 0, 1, 1, 0
    for _ in range(n):
        a = lo.numerator // lo.denominator
        check(a == hi.numerator // hi.denominator, "continued fraction digit")
        h0, h1 = h1, a * h1 + h0
        k0, k1 = k1, a * k1 + k0
        out.append((h1, k1))
        lo, hi = 1 / (hi - a), 1 / (lo - a)
    return out


def part_b():
    R, H19 = row_data(ROWS13, 24527)
    cost = [r["J"] for r in R]
    T = lambda n: sum(INHERITED) + sum(cost[:n])
    T36, T56, T58, T60, T62 = T(6), T(16), T(17), T(18), T(19)
    T57, T61, T63 = T56 + R[16]["B"], T60 + R[18]["B"], T62 + H19
    check((T36, T56, T57, T58, T60, T61, T62, T63, H19) ==
          (697807, 80618458, 127780337, 133532421, 224032247, 355091194, 384768080, 609857490,
           225089410), "budget constants")
    check(cost[16] == 52913963, "step16 cost")
    rb2, rb6, rb7 = (rise_budget8(j, H19) for j in (2, 6, 7))
    print(f"B1  budgets from 84 bits: T58={T58:,} T62={T62:,} T63={T63:,} "
          f"T64<={T62 + rb2:,} T68<={T62 + rb6:,} T69<={T62 + rb7:,}")

    # --- convergents
    cv = convergents(34)
    check((SS, KS) in cv and (9809721694, 6189245291) in cv and (10439860591, 6586818670) in cv,
          "three consecutive convergents")
    g = gap(SS, KS)
    lam = gap(9809721694, 6189245291)
    check(g[0] > 0 and lam[1] < 0 and gap(10439860591, 6586818670)[0] > 0, "signs of the convergents")
    check(SS * 6189245291 - 9809721694 * KS == 1, "determinant one")
    check(KS + 6189245291 == 6586818670 and SS + 9809721694 == 10439860591, "next convergent")
    check(15 * KS < 6189245291 < 16 * KS, "a >= 16 when b <= -1")
    U = lambda x: float(x * 2 ** 49)
    print(f"B2  gap of {SS}/{KS}: {U(g[0]):.3f} units of 2^-49;  -gap of the lower neighbour = "
          f"{float(-lam[0] / g[0]):.4f} g")
    # the classification, replayed on a box of the lattice
    survivors = set()
    for a in range(-40, 60):
        for b in range(-6, 7):
            S, K = a * SS + b * 9809721694, a * KS + b * 6189245291
            if 0 < K < 6586818670:
                lo, hi = gap(S, K)
                check(lo > 0 or hi < 0, "sign resolved")
                if lo > 0 and hi < 4 * g[0]:
                    survivors.add((a, b))
    check(survivors == {(1, 0), (2, 0), (3, 0)}, "exponent_pair_classification on the lattice box")

    # --- gateway72
    check(72 * 36 + 49 * 219000 < 10781274, "gate 1 charge")
    check(Fr(72 - 50, FLOOR) + Fr(50, 2 ** 36) < Fr(12, 10 ** 9), "gate 1")
    check(72 * 36 + 54 * 1000000 < 64497107, "gate 2 charge")
    check(Fr(72 - 55, FLOOR) + Fr(55, 2 ** 36) < Fr(87, 10 ** 10), "gate 2")
    check(72 * 36 + 59 * 1750000 < 118212940, "gate 3 charge")
    check(Fr(72 - 60, FLOOR) + Fr(60, 2 ** 36) < Fr(525, 10 ** 11), "gate 3")
    check(72 * 49 + 55 * 3120000 < 171928773 and 72 * 36 + 64 * 2686344 < 171928773, "gate 4 charge")
    check(Fr(72 - 65, FLOOR) + Fr(65 - 56, 2 ** 36) + Fr(56, 2 ** 49) < Fr(175, 10 ** 11), "gate 4")
    check(not Fr(72 - 64, FLOOR) + Fr(64 - 56, 2 ** 36) + Fr(56, 2 ** 49) < Fr(175, 10 ** 11),
          "gate 4 needs 65 valleys above 2^36 at size 72")
    for j in range(1, 65):
        ub = (36 + (j - 1) * 820000 if j <= 51 else 13200 + T56 if j <= 62
              else 13200 + T57 if j == 63 else 13200 + T58)
        check(ub + 32767 <= 36 + j * 2686344, "gate 4 FrontCharge")
    # 73 would need 66 valleys above 2^36, hence 59 circuits from 84 bits
    check(Fr(73 - 65, FLOOR) + Fr(9, 2 ** 36) + Fr(56, 2 ** 49) > Fr(175, 10 ** 11), "73: 65 not enough")
    E73 = (171928773 - 73 * 36 - 1) // 65
    check(13200 + T58 + R[17]["B"] + 32767 > 36 + 65 * E73, "73: the gate fails with these rows")
    print("B3  gateway72: K >= 397,573,379 (65 valleys above 2^36 from the 58-circuit budget); "
          "the same gate fails at 73")

    # --- count72
    PAY = 13200 + T62 + 32767
    check(PAY == 384814047, "pay constant")
    for B, h, E in ((34, 70, 5600000), (35, 69, 5761000), (36, 68, 5846000), (38, 67, 5933000),
                    (42, 66, 6023000), (49, 65, 6116000)):
        check(5000000 <= E <= 7000000 and PAY <= h * E <= 397569000 and 65 <= h <= 70, "count72 parameters")
        check(72 * 49 + h * E < KS, "count72 charge")
        check(72 * 49 + h * 10000000 < 737333334, "count72 big-K charge")
        for j in range(1, h + 1):
            ub = (49 + (j - 1) * 3120000 if j <= 54 else 13200 + T60 if j <= h - 2
                  else 13200 + T61 if j == h - 1 else 13200 + T62)
            check(ub + 32767 <= 34 + j * E, "count72 FrontCharge")
        for j in range(2, h + 2):
            ub = 49 + (j - 1) * 3120000 if j <= 54 else 13200 + T62 if j <= h else 13200 + T63
            check(ub <= 34 + (j - 1) * 10000000, "count72 countHigh arc")
    check(72 * 84 + 61 * 6517496 < KS, "84-bit band charge")
    check(KS - (72 * 84 + 61 * 6517496) == 75, "84-bit band margin")
    for j in range(2, 63):
        ub = T36 if j <= 36 else T60 if j <= 60 else T61 if j == 61 else T62
        check(ub <= 84 + (j - 1) * 6517496, "84-bit band arc")

    # --- eight bands
    check(2 ** 49 <= 123362 * FLOOR and 2 ** 49 > 123361 * FLOOR, "raw-floor band: 123362 units")
    coef = [90594, 16384, 8192, 6144, 1920, 127]
    tops = [2 ** 15, 2 ** 14, 2 ** 13, 2 ** 11, 2 ** 7, 1]
    for i in range(6):
        check(tops[i] + sum(coef[:i + 1]) == 123362, "band coefficient")
    check(Fr(1, 2 ** 35) + sum(coef) + Fr(1, 2) <= 123362, "top band")
    full = 123362 * 72 - 90594 * 71 - 16384 * 70 - 8192 * 69 - 6144 * 68 - 1920 * 67 - 127 * 66 - 31
    no34 = 123362 * 72 - 90594 * 72 - 16384 * 70 - 8192 * 69 - 6144 * 68 - 1920 * 67 - 127 * 66 - 31
    no35 = 123362 * 72 - (90594 + 16384) * 72 - 8192 * 69 - 6144 * 68 - 1920 * 67 - 127 * 66 - 31
    check((full, no34, no35) == (182917, 92323, 59555), "band sums")
    check(Fr(full, 2 ** 49) < 4 * g[0], "all K >= K*: reciprocal sum < 4 g")
    check(Fr(full, 2 ** 49) > 3 * g[1], "... but not < 3 g: 3 K* needs its own floor")
    check(Fr(no34, 2 ** 49) < 2 * g[0], "no valley below 2^34: sum < 2 g")
    check(Fr(no34, 2 ** 49) > g[1], "... but not < g")
    check(Fr(no35, 2 ** 49) < g[0], "no valley below 2^35: sum < g")
    one35 = 123362 * 72 - 90594 * 72 - 16384 * 71 - 8192 * 69 - 6144 * 68 - 1920 * 67 - 127 * 66 - 31
    check(Fr(one35, 2 ** 49) > g[1], "one valley in [2^34, 2^35) is not excluded by counting")
    print(f"B4  eight bands: {full:,} (< 4g = {U(4 * g[0]):,.0f});  no valley < 2^34: {no34:,} "
          f"(< 2g);  no valley < 2^35: {no35:,} (< g = {U(g[0]):,.3f})")

    # --- the three exits
    check(13200 + T63 + 32767 < 2 * KS and 2 * SS - 2 * KS <= 553000000, "2 K*: closingDouble")
    check(13200 + T62 + rb2 < 3 * KS, "3 K*: floorOfBudget at 34 bits")
    check(13200 + T62 + rb6 < 6586818670, "K >= 6586818670: floor 2^42")
    check(72 * 128 - 66 * 127 == 834, "834 units above a 42-bit floor")
    check(cutoff(103768467013, 65470613321, Fr(834, 2 ** 49), 10 ** 11), "lift to 10^11")
    check(13200 + T62 + rb7 < 10 ** 11, "floor 2^49")
    check(cutoff(1193652440098, 753110839881, Fr(72, 2 ** 49), 10 ** 12), "finish72 first cutoff")
    check(30602300 + rise_budget8(22, 17909000) < 10 ** 12, "finish72 floor lift")
    check(cutoff(12261796429850908150604, 7736332199829210068325, Fr(72, 2 ** 84), 13 * 10 ** 21),
          "finish72 second cutoff")
    check(13 * 10 ** 21 > 4351452849961374434704, "above the T8 cap for 100 circuits")
    print("B5  exits: 2K* (no valley < 2^34, sum < 2g), 3K* (same), K >= 6,586,818,670 (floors 42, 49, 84)")

    # --- why 72 stays open, and what closes it
    print("B6  open case: (K, S) = (397573379, 630138897) with a valley in [4563410944, 2^35). "
          "Closing it needs one of:")
    print("      (a) a 9-circuit prefix certificate from 2^35 (C scan: 11,716,264 tree nodes);")
    print("      (b) raw convergence below 2^35 (7.53 x the kernel floor);")
    lossless = 84 * (Fr(1584963, 1000000) ** 31 - 1) / Fr(584963, 1000000) + 84 * Fr(1584963, 1000000) ** 31
    print(f"      (c) T(63) < {KS - 13200 - 32767 - 72 * 49:,}: now {T63:,}; ideal pair rows from "
          f"84 bits would give about {float(lossless):,.0f}")
    check(lossless < KS < T63, "T63 target lies between ideal and current")
    check(Fr(2 ** 35, FLOOR) < Fr(754, 100), "2^35 / floor")

    # --- the conditional 2^71 ceiling
    R14, H21 = row_data(ROWS14, H19)
    J19, J20 = R14[0]["J"], R14[1]["J"]
    check((J19, R14[0]["H"], J20, H21) == (269686293, 382855892, 504220437, 677824848), "new rows")
    b84 = T62 + J19 + J20 + rise_budget11(50, H21)
    b138 = T62 - 93 + rise_budget11(56, H19)
    check(b84 < 385 * 10 ** 16 and b138 < 29 * 10 ** 21, "116-circuit budgets")
    check(cutoff(6724555128221608268, 4242721909926539673, Fr(116, 2 ** 71), 385 * 10 ** 16),
          "116: first lift")
    check(cutoff(12261796429850908150604, 7736332199829210068325, Fr(116, 2 ** 84), 29 * 10 ** 21),
          "116: second lift")
    check(cutoff(2156746803310104260960438025216078994304,
                 1360755729128472664464206788894048264735, Fr(116, 2 ** 138), 10 ** 39), "116: third lift")
    check(10 ** 39 > 29318556700738394087332971661840, "above the T8 cap for 150 circuits")
    d1 = -gap(6724555128221608268, 4242721909926539673)[0]
    best = lambda M: (L2[1] - 4242721909926539673 * Fr(M, 2 ** 71)) / d1
    check(T62 + rise_budget11(53, H19) > best(115), "Wave 13A rows stop at 114")
    check(T62 + J19 + rise_budget11(52, R14[0]["H"]) > best(116), "row 19 alone stops at 115")
    check(T62 + J19 + J20 + rise_budget11(51, H21) > best(117), "rows 19 and 20 stop at 116")
    print(f"B7  conditional 2^71: budget for 116 circuits {b84:.5e} < 3.85e18 < {float(best(116)):.5e}; "
          "117 fails")
    return R14


# ================================================================ Part C: the Lean file
def part_c(R14, lean_path):
    src = open(lean_path).read()
    check("native_decide" not in src.replace("no `native_decide`", ""), "no native_decide")
    check(not re.search(r"\bsorry\b|\badmit\b|^\s*axiom\b", src, re.M), "no sorry/admit/axiom")
    check(not re.search(r"^import Mathlib\s*$", src, re.M), "no monolithic import")
    total = 0
    for i, r in zip((19, 20), R14):
        m = re.search(rf"rowU{i} : ℕ := inv3% (\d+) (\d+)\n.*?rowR{i} : ℕ := pow3% (\d+)\n.*?"
                      rf"rowM{i} : ℕ := mask% (\d+)\n.*?rowCheck (\d+) (\d+) (\d+) (\d+) (\d+) "
                      rf"rowR{i} rowM{i} rowU{i}\s*\n\s*(\[.*?\]) = true", src, re.S)
        check(m is not None, f"row {i} found")
        ktop, Hh, s, Hh2, Bp, Mp, s2, n, Hh3 = (int(m.group(j)) for j in range(1, 10))
        check((ktop, Hh, s, Hh2, Bp, Mp, s2, n, Hh3) ==
              (r["ktop"], r["Hh"], r["s"], r["Hh"], r["Bp"], r["Mp"], r["s"], r["n"], r["Hh"]),
              f"row {i} parameters")
        cells = eval(m.group(10))
        check(len(cells) == r["n"] - 1, "cell count")
        k = r["ktop"]
        for gp, p0, bs in cells:                       # the decidable side conditions of cellTest
            check(k <= r["Bp"] < r["Mp"] and r["Bp"] - k < gp < p0 < r["Mp"] - k and len(bs) == 5,
                  "cell layout")
            k -= r["s"]
        check(k == 1, "chain ends at first rise one")
        total += len(cells)
        m2 = re.search(rf"row{i} : PairCeil (\d+) (\d+) :=\s*rowSound \(s:=(\d+)\) \(t:=(\d+)\) "
                       rf"\(n:=(\d+)\) \(e:=(\d+)\) \(B':=(\d+)\) \(M':=(\d+)\)", src)
        check(m2 is not None and tuple(int(x) for x in m2.groups()) ==
              (r["B"], r["M"], r["s"], r["t"], r["n"], r["e"], r["Bp"], r["Mp"]), f"row {i} soundness call")
        m3 = re.search(rf"step{i} .*?Open₁₄ (\d+) m A\) :\s*Open₁₄ (\d+) \(m\+2\) \((\d+)\+A\).*?"
                       rf"transferBits\) \(r:=(\d+)\) \(H:=(\d+)\)", src, re.S)
        check(m3 is not None and tuple(int(x) for x in m3.groups()) ==
              (r["H"], r["B"], r["J"], r["r"], r["H"]), f"row {i} transfer")
    names = re.findall(r"^theorem (\S+)", src, re.M)
    printed = re.findall(r"^#print axioms (\S+)", src, re.M)
    check(sorted(names) == sorted(printed) and len(set(names)) == len(names),
          "every public theorem has its #print axioms line")
    big = re.findall(r"^(private noncomputable def|def|noncomputable def|private def) (row[URM]\d+)", src, re.M)
    check(len(big) == 6 and all(b[0] == "private noncomputable def" for b in big),
          "certificate tables are private noncomputable defs")
    print(f"C1  Lean file: rows 19 and 20 match the derivation ({total} kernel cells); "
          f"{len(names)} public theorems, each with an axiom report")


# ================================================================ optional exact C scan
C_SCAN = r'''
/* Exact unsigned dyadic prefix replay, with overflow checks.  The driver supplies
   the saturated quotients floor(2^(H+k+f)/3^k) as little-endian words. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef unsigned __int128 U;
static U cutoff[16][128][128], power3[81];
static unsigned memo[16], charges[16], largest_charge;
static uint64_t nodes;
static int fail;
static unsigned val(U x) {
  assert(x);
  uint64_t lo = x;
  return lo ? (unsigned)__builtin_ctzll(lo) : 64U+(unsigned)__builtin_ctzll((uint64_t)(x>>64));
}
static U mul(U x,U y) {
  U z;
  if (__builtin_mul_overflow(x,y,&z)) {fprintf(stderr,"exact product too wide\n");exit(3);}
  return z;
}
static void save_charge(unsigned k) { if(k>largest_charge)largest_charge=k; }
static void scan(unsigned n,U v,U d,unsigned e,unsigned paid) {
  if(fail)return;
  ++nodes;
  if(!e)d=0;
  U t = 1ULL<<e, top = v+mul(d,t-1);
  assert(top>=v && top+1);
  if (top<((U)1<<memo[n])) { save_charge(paid+charges[n]); return; }
  if (!n) { fail=1;return; }
  U z=v+1;
  unsigned k=val(z),K=k;
  unsigned fd=1;
  U peak=0;
  if(d) {
    unsigned u=val(d);
    if(k>=u) {
      uint64_t a=d>>u, inv=1;
      for(unsigned i=0;i<6;i++)inv*=2-a*inv;
      uint64_t q=(-(uint64_t)(z>>u)*inv)&((1ULL<<e)-1);
      K=val(z+mul(d,q));
    } else {
      assert(k<=80);
      peak=mul(power3[k],z>>k)-1;
      unsigned f=val(peak);
      fd=f<u-k?f:u-k;
    }
  } else {
    assert(k<=80);
    peak=mul(power3[k],z>>k)-1;
    fd=val(peak);
  }
  if (top+1<=cutoff[n][K][fd]) { save_charge(paid+K+charges[n-1]); return; }
  if(!peak) {
    assert(k<=80);
    peak=mul(power3[k],z>>k)-1;
  }
  unsigned f=val(peak), shift=k+f+1;
  if (!d || (shift<128 && val(d)>=shift)) {
    U stride=d?mul(2*power3[k],d>>shift):0;
    scan(n-1,peak>>f,stride,e,paid+k);
  } else {
    assert(e && d<=((U)-1)/2);
    scan(n,v,2*d,e-1,paid);
    scan(n,v+d,2*d,e-1,paid);
  }
}
int main(int argc,char **argv) {
  unsigned len=argc-2;
  assert(len<16 && len);
  assert(fread(cutoff,sizeof(U), (len+1)*128*128,stdin)==(len+1)*128*128);
  power3[0]=1;
  for(unsigned i=1;i<=80;++i)power3[i]=mul(3,power3[i-1]);
  memo[0]=strtoul(argv[1],0,10);
  for(unsigned n=1;n<=len;++n) {
    unsigned B=strtoul(argv[n+1],0,10);
    nodes=0;
    largest_charge=0;
    scan(n,1,2,B-1,0);
    printf("%u %u %" PRIu64 " %u %s\n",n,B,nodes,largest_charge,fail?"counterexample":"passed");
    fflush(stdout);
    if(fail)return 1;
    memo[n]=B;
    charges[n]=largest_charge;
  }
  return 0;
}
'''


def part_scan():
    """n circuits from every odd x < 2^B end below 2^84 (B = widths[n-1]); exact 128-bit scan."""
    widths = [54, 53, 49, 42, 38, 36, 35, 35, 35]
    caps = bytearray((len(widths) + 1) * 128 * 128 * 16)
    for n, height in enumerate([84] + widths[:-1], 1):
        for k in range(128):
            pk = 3 ** k
            for f in range(128):
                idx = ((n * 128 + k) * 128 + f) * 16
                cap = min((1 << (height + k + f)) // pk, (1 << 128) - 1)
                caps[idx: idx + 16] = cap.to_bytes(16, "little")
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = os.path.join(tmp, "scan.c"), os.path.join(tmp, "scan")
        with open(src, "w") as f:
            f.write(C_SCAN)
        subprocess.run(["cc", "-O2", "-o", exe, src], check=True)
        out = subprocess.run([exe, "84", *map(str, widths)], input=bytes(caps),
                             stdout=subprocess.PIPE, check=True).stdout.decode().split("\n")
    rows = [l.split() for l in out if l.strip()]
    check(len(rows) == 9 and all(r[4] == "passed" for r in rows), "C scan passed")
    for n, B, nodes, cap, _ in rows:
        print(f"      {n} circuits from below 2^{B}: end below 2^84 within {cap} odd steps; {int(nodes):,} nodes")
    check(int(rows[8][2]) == 11716264 and int(rows[8][3]) == 278, "9 circuits from 2^35: 11,716,264 nodes")
    print("S1  the 9-circuit prefix from 2^35 holds in exact C arithmetic (not a kernel proof)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scan", action="store_true", help="compile and run the exact C prefix scan")
    ap.add_argument("--lean", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..",
                    "Collatz", "Wave14", "ThreeCircuitCouplingAndSeventyTwo.lean"))
    args = ap.parse_args()
    t0 = time.time()
    part_a()
    part_residues()
    R14 = part_b()
    part_c(R14, args.lean)
    if args.scan:
        part_scan()
    import resource
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
    print(f"ALL EXACT CHECKS PASSED ({CHECKS} checks), {time.time() - t0:.0f} s, peak RSS {rss} MiB")


if __name__ == "__main__":
    main()
