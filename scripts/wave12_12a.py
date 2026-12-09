#!/usr/bin/env python3
"""Wave 12A exact replay: 67-69 circuits, T11-wired budgets, the conditional 2^71
ceiling, and two-circuit carry gaps for 3n+1 against 3n-1.

Everything is integer or Fraction arithmetic. Logarithms enter only through
rational enclosures. Peak memory stays far below 1 GiB.

    python3 -B scripts/wave12_12a.py            # all checks, about a minute
    python3 -B scripts/wave12_12a.py --cells 3  # also replay 3 modular rows of row 7
"""
import argparse
import sys
from fractions import Fraction as Fr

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


def convergents(limit):
    x = L3[0] / L2[0]
    h0, h1, k0, k1 = 1, 0, 0, 1
    out = []
    while True:
        a = x.numerator // x.denominator
        h0, h1 = a * h0 + h1, h0
        k0, k1 = a * k0 + k1, k0
        if k0 > limit:
            return out
        out.append((h0, k0))
        x = 1 / (x - a)


CV = convergents(10 ** 45)
LOWER = [(p, q) for p, q in CV if q * L3[0] - p * L2[1] > 0]   # p/q below log2(3)


def cutoff(G, pq=None):
    """Largest bound with q*G + bound*(q log 3 - p log 2) <= log 2 (linear_gap_cutoff)."""
    best = (0, None)
    for p, q in ([pq] if pq else LOWER):
        num = L2[0] - q * G
        if num <= 0:
            continue
        b = int(num / (q * L3[1] - p * L2[0]))
        if b > best[0]:
            best = (b, (p, q))
    return best


# ------------------------------------------------------------- rise budgets
def n1(u): return 1584963 * u // 1000000 + 1
def n2_t8(u): return 2448595 * u // 1000000 + 10
def n3_t8(u): return 3822049 * u // 1000000 + 22
def n2_t11(u): return 2404122 * u // 1000000 + 26
def n3_t11(u): return 3710342 * u // 1000000 + 63


def rise_sum(m, a, b, c, N2, N3):
    tot = 0
    for _ in range(m):
        tot += a
        a, b, c = b, c, min(n1(c), min(N2(b), N3(a)))
    return tot


def eRB(m, bits):      # Wave 8A effectiveRiseBudget (T8 window)
    return rise_sum(m, bits, n1(bits), min(n1(n1(bits)), n2_t8(bits)), n2_t8, n3_t8)


def eRB11(m, bits):    # Wave 12A effectiveRiseBudget11 (T11 window)
    return rise_sum(m, bits, n1(bits), min(n1(n1(bits)), n2_t11(bits)), n2_t11, n3_t11)


# ------------------------------------------------------- new pair-ceiling rows
W, GUARD = 40, 20
STRIDES = [200000, 380000, 870000, 1900000, 4900000, 10500000, 25000000]
B_START = 6143000


def make_row(B, s):
    t = s - 1
    e = (3 ** t).bit_length() - t          # 3^t < 2^(t+e)
    Bp, Mp = B + e, B + e + W + GUARD
    M = Mp + t
    J = M - 1
    r = (3 ** (J % 1000)).bit_length()
    H = 1585 * (J // 1000) + r + B - J
    return dict(B=B, s=s, t=t, e=e, Bp=Bp, Mp=Mp, M=M, J=J, r=r, H=H, n=-(-B // s))


def rows():
    out, B = [], B_START
    for s in STRIDES:
        R = make_row(B, s)
        out.append(R)
        B = R["H"]
    return out


def fast_cell(Bp, Mp, k, g=GUARD):
    """Exact replay of the Lean predicate `fastCell B' M' k u g` with u = 3^-k mod 2^h."""
    if Bp + 2 * k < Mp:
        return True
    h = Mp - k
    u = pow(pow(3, k, 1 << h), -1, 1 << h)
    t = Bp - k + g
    w = h - t
    T = 1 << t
    if not (t <= h and (1 << (Bp - k)) <= u % T):
        return False
    word, needle, full = u << w, u >> t, (1 << h) - 1
    mask = full
    for j in range(w):
        mask &= (word >> j) ^ (0 if (needle >> j) & 1 else full)
    return mask == 0


def section_rows(cells):
    print("== New pair-ceiling rows from 6,143,000 bits ==")
    R = rows()
    S = 0
    for i, r in enumerate(R):
        S += r["J"]
        check((3 ** r["t"]).bit_length() <= r["t"] + r["e"], "group growth 3^t <= 2^(t+e)")
        check(r["Bp"] < r["Mp"] and r["Mp"] + r["t"] <= r["M"] and r["B"] <= r["s"] * r["n"], "row shape")
        check(3 ** (r["J"] % 1000) <= 2 ** r["r"], "transfer remainder")
        check(1585 * (r["J"] // 1000) + r["r"] + r["B"] <= r["J"] + r["H"], "transfer room")
        check(r["Bp"] + 2 * 1 < r["Mp"], "first group is the trivial cell")
        print(f"  row {i+7}: B={r['B']:>10} stride={r['s']:>9} rises<= {r['J']:>10} "
              f"next B={r['H']:>10} cells={r['n']:>2} (ratio {r['J']/r['B']:.4f})")
    check(3 ** 1000 <= 2 ** 1585, "3^1000 <= 2^1585")
    check([r["J"] for r in R] == [6460050, 10524474, 17457923, 29303320, 51200650, 90028821, 165677638], "row costs")
    check([r["H"] for r in R] == [9922130, 16078948, 26291833, 43434276, 73386657, 126053518, 222974937], "row heights")
    check(sum(r["n"] for r in R) == 113, "113 modular rows")
    print(f"  seven rows: {S:,} odd steps for 14 circuits; endpoint below 2^{R[-1]['H']:,}")
    for i in range(1, cells + 1):
        r = R[0]
        ok = fast_cell(r["Bp"], r["Mp"], r["s"] * i + 1)
        check(ok, f"row 7 cell {i}")
        print(f"  replayed row 7 cell {i} (k={r['s']*i+1}): pass")
    return R


# --------------------------------------------------------------- 67-69 circuits
F = 4563410944
Q, P = 397573379, 630138897


def section_circuits(R):
    print("== Circuit exclusions 67, 68, 69 ==")
    c8 = sum(r["J"] for r in R[:4])
    c12 = sum(r["J"] for r in R[:6])
    c14 = sum(r["J"] for r in R)
    H10, H12, H13 = R[3]["H"], R[5]["H"], R[6]["H"]
    base = 10492284 + 9800 + 3400
    check(base == 10505484 and 6382284 + 4110000 == 10492284, "46 inherited circuits from 84 bits")
    o58, o59, o60, o61 = base + c12, base + c12 + H12, base + c14, base + c14 + H13
    check((o58, o59, o60, o61) == (215480722, 341534240, 381158360, 604133297), "four budgets")
    o66 = o60 + eRB(6, H13)
    check(o66 == 5779353730 and o66 < 6586818670, "Open 49 69 below 6,586,818,670")
    check(o60 <= 394510905 and o61 <= 618135191, "closing budgets")
    # gate 397,573,379: Wave 9A steps with size 69, and the new 62-count above 2^36
    g = {K: gap(S, K)[0] for S, K in
         [(17087915, 10781274), (102225496, 64497107), (187363077, 118212940),
          (272500658, 171928773), (P, Q), (10439860591, 6586818670)]}
    check(Fr(12, 10 ** 9) <= g[10781274] and Fr(87, 10 ** 10) <= g[64497107]
          and Fr(525, 10 ** 11) <= g[118212940] and Fr(175, 10 ** 11) <= g[171928773], "cut thresholds")
    for m in (67, 68, 69):
        check(Fr(m - 50, F) + Fr(50, 2 ** 36) < Fr(12, 10 ** 9), "gate 64,497,107")
        check(Fr(m - 55, F) + Fr(55, 2 ** 36) < Fr(87, 10 ** 10), "gate 118,212,940")
        check(Fr(m - 60, F) + Fr(60, 2 ** 36) < Fr(525, 10 ** 11), "gate 171,928,773")
        check(Fr(m - 62, F) + Fr(6, 2 ** 36) + Fr(56, 2 ** 49) < Fr(175, 10 ** 11), "gate 397,573,379")
    check(Fr(70 - 62, F) + Fr(6, 2 ** 36) + Fr(56, 2 ** 49) > g[171928773] + Fr(1, 10 ** 12), "70 fails this gate with 62")
    # at size 70 the same gate would need 63 valleys above 2^36; the row-11 budget allows it
    o36_62 = base + sum(r["J"] for r in R[:5])
    check(o36_62 == 125451901 and 70 * 36 + 62 * 2772000 < 171928773
          and o36_62 + 32767 <= 36 + 62 * 2772000 and base + c8 + H10 + 32767 <= 36 + 61 * 2772000
          and base + c8 + 32767 <= 36 + 52 * 2772000, "63-count at size 70")
    check(Fr(70 - 63, F) + Fr(7, 2 ** 36) + Fr(56, 2 ** 49) < Fr(175, 10 ** 11), "entry gate at size 70")
    o36_60, o36_61 = base + c8, base + c8 + H10
    check((o36_60, o36_61) == (74251251, 117685527), "36-bit budgets for the 62-count")
    check(69 * 36 + 61 * 2800000 < 171928773, "charge for the 62-count")
    check(o36_60 + 32767 <= 36 + 52 * 2800000 and o36_61 + 32767 <= 36 + 61 * 2800000
          and 36 + 50 * 820000 + 32767 <= 36 + 51 * 2800000, "front charge for the 62-count")
    # counts above the gate
    for h, E in [(67, 5933865), (66, 6023772), (65, 6116446), (64, 6212015), (63, 6310619)]:
        check(5800000 <= E and 381191127 <= h * E <= 397569000, "count rates")
        check(69 * 49 + h * E < Q, "capped charge")
        check(49 + 53 * 3120000 + 32767 <= 54 * E, "linear arcs")
        check(o58 + 32767 <= 55 * 5800000 and o59 + 32767 <= 59 * 5800000 and o60 + 32767 <= h * E, "front charge")
        check(69 * 49 + h * 10800000 < 737333334, "uncapped charge")
        check(o60 <= 54 * 10800000 and o61 <= 60 * 10800000, "uncapped arcs")
    gu = gap(P, Q)
    units = gu[0] * 2 ** 49
    s68 = 16384 * 68 - 8192 * 67 - 6144 * 66 - 1920 * 65 - 127 * 64
    s69 = 32768 * 69 - 16384 * 68 - 8192 * 67 - 6144 * 66 - 1920 * 65 - 127 * 64
    check(s68 == 26816 and s69 == 59584, "band sums")
    check(s68 < units and s69 < units, "band sums below the gap at 630138897/397573379")
    check(Fr(59585) > gu[1] * 2 ** 49, "one more unit would fail")
    print(f"  gap at 630138897/397573379 = {float(units):.4f} / 2^49")
    print(f"  reciprocal sums: 68 circuits <= {s68}/2^49, 69 circuits <= {s69}/2^49 "
          f"(margin {float(units - s69):.4f} units)")
    print(f"  budgets: 58/59/60/61 tail circuits {o58:,} / {o59:,} / {o60:,} / {o61:,}")
    # frontier at 70
    limit = Q - 32767 - base
    need = c14 + H13
    tot, g_ = Fr(0), Fr(1)
    for _ in range(7):
        tot += g_
        g_ *= Fr(1584962, 10 ** 6)
    perfect_cost = B_START * (tot + g_)
    check(need > limit and perfect_cost > limit, "70 needs lower rows below 6,143,000 bits")
    print(f"  frontier: 70 circuits need rows 7-13 plus one rise <= {limit:,}; "
          f"current {need:,}; lossless rows from 6,143,000 bits would still cost {float(perfect_cost):,.0f}")
    old = 100002300 + 92 + eRB(3, 58509000)
    check(old == 394510847 and old < Q, "Wave 9A three-tail budget")
    print(f"  Wave 9A budget for 60 circuits from below 2^49: {old:,}; new: {o60:,} for 63")


# ------------------------------------------------------------------ T11 wiring
T8_ROWS = [  # (size, T8 cap, bits, Q) from Wave 8A t8_rotation_ceilings
    (100, 4351452849961374434704, 89, 1721039188200292347893905),
    (150, 29318556700738394087332971661840, 120, 2391121987886415887128773352409848),
    (200, 189117696086951022772085742347560159461496, 154, 31319827079776296150692564373472726097745399),
    (300, 6785336481938489794829998677486926035597969959233935297972355, 218,
     523886938468985857873941286095792852119092176957705856203363869),
]


def section_t11():
    print("== T11 wiring ==")
    d_lo, d_hi = Fr(1584962, 10 ** 6), Fr(1584963, 10 ** 6)
    L = Fr(5417, 1000)
    check(8 + (d_lo - 1) <= d_lo * L and 335 <= d_lo * 212, "window 212, 5.417 from 2^335 M^8")
    check(d_hi ** 2 - (d_lo - 1) / L <= Fr(2404122, 10 ** 6), "pair slope")
    check(d_hi + (d_hi - 1) * 212 / L <= 25, "pair constant")
    check(d_hi ** 2 * (d_hi - (d_hi - 1) / L) <= Fr(154812, 10 ** 5) ** 3, "triple slope")
    check(Fr(154812, 10 ** 5) ** 3 <= Fr(3710342, 10 ** 6), "triple rounding")
    check((d_hi + 1) * (1 + (d_hi - 1) / L * 212) <= 62, "triple constant")
    check(Fr(154812, 10 ** 5) ** 2 < Fr(24390, 10 ** 4), "base below sqrt(2.4390)")
    print("  per-circuit base: T8 1.563503, T8-PNT 1.552056, Wave 9A four-edge 1.558383, "
          "T11 pair 1.56173, T11 window 1.54812")
    for m, old, bits, Qd in T8_ROWS:
        check(eRB(m, bits) + 1 == old, "T8 cap reproduced")
        check(old <= Qd and 2 * m * Qd <= 2 ** bits, "determinant pair")
        new = eRB11(m, bits) + 1
        print(f"  size <= {m}: T8 cap {old:.4e} -> T11 cap {new:.4e} (x{new/old:.4f})")
    check(eRB11(100, 89) + 1 == 1790636070048001378073, "T11 cap at 100")
    # exponent 11 against 18 in the purely exponent-driven contraction at size 100
    U = 4351452849961374434704
    b18 = (100 * U ** 18).bit_length()
    b11 = (100 * U ** 11).bit_length()
    print(f"  exponent-only contraction at size 100 from the T8 cap: bits {b18} -> {b11}; "
          f"caps {eRB(100, b18):.3e} (K^18, T8) and {eRB11(100, b11):.3e} (K^11, T11); "
          f"both are above the determinant cap")
    check(eRB11(100, b11) > 1790636070048001378073, "determinant cap is the binding one")


# ------------------------------------------------------- conditional 2^71 floor
def section_cond(R):
    print("== Conditional ceiling under a 2^71 valley floor ==")
    c14, H13 = sum(r["J"] for r in R), R[6]["H"]
    pq1 = (6724555128221608268, 4242721909926539673)
    pq2 = (12261796429850908150604, 7736332199829210068325)
    pq3 = (2156746803310104260960438025216078994304, 1360755729128472664464206788894048264735)
    for p, q in (pq1, pq2, pq3):
        check(q * L3[0] - p * L2[1] > 0, "lower approximant")
    M = 112
    x1 = cutoff(Fr(M, 2 ** 71), pq1)[0]
    x2 = cutoff(Fr(M, 2 ** 84), pq2)[0]
    x3 = cutoff(Fr(M, 2 ** 138), pq3)[0]
    o84 = 10492284 + c14 + eRB11(M - 60, H13)
    o138 = 10492191 + c14 + eRB11(M - 58, H13)
    check(x1 >= 39 * 10 ** 17 > o84, "floor 2^71 -> 2^84")
    check(x2 >= 29 * 10 ** 21 > o138, "floor 2^84 -> 2^138")
    check(x3 >= 10 ** 39 > 29318556700738394087332971661840, "above the cap for 150 circuits")
    print(f"  112 circuits: K > {x1:.3e} > budget {o84:.3e}; K > {x2:.3e} > budget {o138:.3e}; "
          f"K > {x3:.3e} > cap 2.93e31")
    x1b = cutoff(Fr(113, 2 ** 71))[0]
    check(10492284 + c14 + eRB11(53, H13) > x1b, "113 fails the first lift")
    t8_112 = 10492284 + c14 + eRB(52, H13)
    t8_111 = 10492284 + c14 + eRB(51, H13)
    check(t8_112 > cutoff(Fr(112, 2 ** 71))[0] and t8_111 < cutoff(Fr(111, 2 ** 71))[0], "T8 budget stops at 111")
    print("  first lift: T8 rise budget reaches 111 circuits, T11 budget reaches 112; 113 fails")


# -------------------------------------------------- two-circuit carry gaps
def section_waring():
    print("== Two-circuit carry gaps: 3n+1 against 3n-1 ==")
    ideal = all(pow(3, K, 2 ** K) + 3 ** K // 2 ** K <= 2 ** K for K in range(1, 400))
    check(ideal, "Ideal Waring for K < 400")
    BOUND = 14
    pos, neg = [], []
    ghosts_zero_gap = 0
    for k1 in range(1, BOUND + 1):
        for k2 in range(1, BOUND + 1):
            K = k1 + k2
            q, r = divmod(3 ** K, 2 ** K)
            for l1 in range(1, BOUND + 1):
                for l2 in range(1, BOUND + 1):
                    Lf = l1 + l2
                    N1 = 2 ** (l1 + k2) * (2 ** l2 - 1) + 3 ** k2 * (2 ** l1 - 1)
                    N2 = 2 ** (l2 + k1) * (2 ** l1 - 1) + 3 ** k1 * (2 ** l2 - 1)
                    D = 2 ** (K + Lf) - 3 ** K
                    if D > 0:
                        g = 2 ** Lf - q
                        check(g >= 1 and D == 2 ** K * g - r, "positive carry form")
                        if g == 1:
                            ghosts_zero_gap += 1
                            # Waring ceiling is implied, hence never excludes
                            check(q * Fr(N1, D) <= N1, "ceiling follows from Ideal Waring")
                        if N1 % D == 0 and N2 % D == 0:
                            a1, a2 = N1 // D, N2 // D
                            x, y = 2 ** k1 * a1 - 1, 2 ** k2 * a2 - 1
                            if a1 % 2 == 1 and a2 % 2 == 1:
                                check(3 ** k1 * a1 + 2 ** l1 - 1 == 2 ** (l1 + k2) * a2, "I1")
                                check(3 ** k2 * a2 + 2 ** l2 - 1 == 2 ** (l2 + k1) * a1, "I2")
                                pos.append((k1, l1, k2, l2, x, y, g, r))
                    else:
                        D = -D
                        g = q - 2 ** Lf
                        check(g >= 0 and D == 2 ** K * g + r, "negative carry form")
                        if N1 % D == 0 and N2 % D == 0:
                            a1, a2 = N1 // D, N2 // D
                            x, y = 2 ** k1 * a1 + 1, 2 ** k2 * a2 + 1
                            if a1 % 2 == 1 and a2 % 2 == 1:
                                check(3 ** k1 * a1 == 2 ** (l1 + k2) * a2 + 2 ** l1 - 1, "I1-")
                                check(3 ** k2 * a2 == 2 ** (l2 + k1) * a1 + 2 ** l2 - 1, "I2-")
                                neg.append((k1, l1, k2, l2, x, y, g, r))
    check(pos == [(1, 1, 1, 1, 1, 1, 2, 1)], "only the doubled trivial loop on the positive side")
    check(sorted(v[4] for v in neg) == [5, 17, 41], "negative side: doubled 5-cycle and the 17-cycle")
    print(f"  rises, falls <= {BOUND}: positive two-circuit solutions {pos}")
    for v in sorted(neg, key=lambda v: v[4]):
        print(f"  negative: rises/falls (k1,l1,k2,l2)={v[:4]} valleys {v[4]},{v[5]} gap g-={v[6]} r={v[7]}")
    print(f"  positive exponent tuples with zero carry gap (2^L = floor+1): {ghosts_zero_gap}; "
          f"the Waring ceiling holds for all of them, so integrality is the only filter")
    # the 17-cycle of 3n-1
    orbit, n = [], 17
    for _ in range(11):
        orbit.append(n)
        n = (3 * n - 1) // 2 if n % 2 else n // 2
    check(n == 17 and orbit == [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34], "3n-1 orbit of 17")
    q7, r7 = divmod(3 ** 7, 2 ** 7)
    check((q7, r7) == (17, 11) and q7 - 2 ** 4 == 1 and r7 + q7 <= 2 ** 7, "K=7 data")
    check((2 ** 7 * 1 + 11) * 1 == 2 ** 4 * 7 + 27 * 1 == 139 == 3 ** 7 - 2 ** 11, "carry identity at 17")
    check(Fr(3, 2) ** 7 - q7 == Fr(11, 128), "fract (3/2)^7")
    check((1 + Fr(11, 128)) == Fr(2 ** 1 * 7 + Fr(27, 8) * 1, 16), "real form at 17")
    # positive doubled trivial loop
    check(2 ** 2 - 9 // 4 == 2 and Fr(9, 4) - 2 == Fr(1, 4) and (4 * 2 - 1) * 1 == 4 * 1 + 3 * 1, "doubled trivial loop")
    # per-circuit fractional coupling on the doubled trivial loop: a{3/2} + (2^l-1)/2^k + floor*a = 2^(l+k2) a2 / 2^k
    check(Fr(1, 2) + Fr(1, 2) + 1 == Fr(4, 2), "per-circuit coupling")
    print("  3n-1 cycle 17 -> 41 -> 17: floor (3/2)^7 = 17, 2^(l1+l2) = 16, gap one unit below; "
          "fract = 11/128; (128*1 + 11)*1 = 139")
    print("  3n+1 doubled trivial loop: floor (3/2)^2 = 2, 2^(l1+l2) = 4, gap two units above; fract = 1/4")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cells", type=int, default=1, help="modular rows of row 7 to replay exactly")
    args = ap.parse_args()
    R = section_rows(args.cells)
    section_circuits(R)
    section_t11()
    section_cond(R)
    section_waring()
    print(f"ALL EXACT CHECKS PASSED ({CHECKS} checks)")


if __name__ == "__main__":
    main()
