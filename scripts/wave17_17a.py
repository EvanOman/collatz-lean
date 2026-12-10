#!/usr/bin/env python3
"""Exact arithmetic verification and certificate generator for Wave 17A
(Collatz/Wave17/ThreeCircuitWindowAndSixPert.lean).

Pure Python standard library; finishes in < 5s and < 50 MiB RAM.

    timeout 30 python3 scripts/wave17_17a.py

Sections:
  1. Pillar 1a: Tightened T17 2-state potential (D17, E17, lam17 = 1.54136, S0 = 67),
     warmup-5 universal budget, 1/(82K) ceilings (81 @ 2^71, 126 @ 2^100),
     and unbounded full-floor upgrades (87 @ 2^71, 136 @ 2^100, all heights to infinity).
  2. Pillar 1b: Exact 3-circuit overlapping game tightness and 2-step composed shift
     asymptotic vacuity (T16 Section 5.3).
  3. Pillar 2: Complete r = 6 closure of all 47/64 closed sign classes (including ++++++
     via lg(3/2) < 10/17), plus all-r three-adjacent-positive (+++---...---, r <= 262)
     and four-adjacent-positive (++++---...---, r <= 48) linear exclusions.
  4. Pillar 3: Universal smooth-pair 1-swap S-unit reductions (u-form and dual v-form),
     three infinite all-m 1-swap almost-Christoffel exclusions (0 < |E_red| < D),
     and exact 3n + d 1-swap divisor structure.
"""
from fractions import Fraction as Fr
import math
import time

OK = []


def check(name, cond, kind="exact"):
    tag = "ok" if cond else "FAIL"
    print(f"  [{tag}] [{kind}] {name}")
    if not cond:
        raise SystemExit(f"Verification failed: {name}")
    OK.append((name, kind))


def info(msg):
    print(f"       {msg}")


# ==============================================================================
# Kernel log2 / log3 enclosures (exact mirror of T13/T16)
# ==============================================================================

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
    alo, ahi = log_series(1, 9, n1, D)
    blo, bhi = log_series(13, 256, n2, D)
    return 5 * alo + 2 * blo, 5 * ahi + 2 * bhi, 8 * alo + 3 * blo, 8 * ahi + 3 * bhi


DD, N1, N2 = 80, 90, 66
L2LO, L2HI, L3LO, L3HI = log_enclosures(DD, N1, N2)
TT = 10 ** DD


def one_sided_check(P1, Q1, P2, Q2, j, R):
    det = (P1 * Q2 == P2 * Q1 + 1) or (P1 * Q2 + 1 == P2 * Q1)
    neg2 = P2 * L2HI <= Q2 * L3LO
    low = max((P1 + j * P2) * L2LO - (Q1 + j * Q2) * L3HI, 0)
    return det and 0 < Q2 and neg2 and TT <= R * low


# ==============================================================================
# 1. Pillar 1a: Tightened T17 potential, warmup-5 budget, and 87 / 136 floors
# ==============================================================================

D17 = Fr(15849626, 10 ** 7)
E17 = Fr(5849624, 10 ** 7)
LAM17 = Fr(154136, 10 ** 5)
KAP17 = LAM17 / D17  # 15413600 / 15849626
A_WIN = Fr(2083, 5)
L_WIN = Fr(34, 5)
S0 = Fr(67, 1)


def budget17_num(m, F):
    """Exact rational value of T17 universal budget at shell F (h <= F + 1):
    16 * (F + 1) + (2124 * (F + 1) + 14180) / 1000 * (154136 / 100000) ^ m."""
    h = Fr(F + 1)
    return 16 * h + (Fr(2124, 1000) * h + Fr(14180, 1000)) * (LAM17 ** m)


def closes17(c, m, F):
    h = F + 1
    return (
        c * m * (16000 * h * (100000 ** m) + (2124 * h + 14180) * (154136 ** m))
        <= (2 ** F) * (1000 * (100000 ** m))
    )


def budget17_lt(m, F, Kmax):
    h = F + 1
    return (
        16000 * h * (100000 ** m) + (2124 * h + 14180) * (154136 ** m)
        < Kmax * (1000 * (100000 ** m))
    )


def budget17_le(m, F, Kmax):
    h = F + 1
    return (
        16000 * h * (100000 ** m) + (2124 * h + 14180) * (154136 ** m)
        <= Kmax * (1000 * (100000 ** m))
    )


def section_pillar1a():
    print("\n== 1. Pillar 1a: T17 Potential, Warmup-5 Budget, and 87 / 136 Full Floors ==")
    # Mathlib 9-digit bounds on log 2 and log 3:
    l2_lo, l2_hi = Fr(6931471803, 10 ** 10), Fr(6931471808, 10 ** 10)
    l3_lo, l3_hi = Fr(10986122884, 10 ** 10), Fr(10986122890, 10 ** 10)
    check("7-digit delta enclosure from Mathlib d9: 1.5849624 < delta < 1.5849626",
          Fr(15849624, 10 ** 7) < l3_lo / l2_hi and l3_hi / l2_lo < D17)
    check("E17 = 0.5849624 < delta - 1", E17 < l3_lo / l2_hi - 1)
    check("T17 rate: D17 * (D17 - E17 / L_WIN) <= LAM17^2 = 2.3757906496 < 1.5414^2",
          D17 * (D17 - E17 / L_WIN) <= LAM17 ** 2 < Fr(15414, 10000) ** 2)

    # Verify all 4 potR17_step cases with S0 = 67:
    c1 = E17 * A_WIN / L_WIN
    sl4a = LAM17 * KAP17 - LAM17 * (1 - 1 / (D17 * L_WIN))
    sl4b = LAM17 * KAP17 - (LAM17 - KAP17 * E17 / (D17 * L_WIN))
    d4a = sl4a * (D17 * A_WIN) + (LAM17 - 1) * S0 - LAM17 * (A_WIN / L_WIN + 1)
    d4b = sl4b * (D17 * A_WIN) + (LAM17 - 1) * S0 - KAP17 * E17 * A_WIN / L_WIN
    check(f"potR17_step shift S0 = 67: eps*A/L = {float(c1):.4f} <= (lam-1)*67 = {float((LAM17-1)*S0):.4f}, "
          f"d4a = {float(d4a):.4f} > 0, d4b = {float(d4b):.4f} > 0",
          c1 <= (LAM17 - 1) * S0 and sl4a > 0 and sl4b > 0 and d4a >= 0 and d4b >= 0)

    # Verify warmup-5 algebraic constants for t17_budget:
    # For m < 5: sum_{j=0}^{m-1} D17^j <= (D17^5 - 1)/(D17 - 1) <= 16
    warm_coeff = (D17 ** 5 - 1) / (D17 - 1)
    # For m >= 5: pot_5 <= LAM17 * D17^5 * h + E17 * A_WIN / L_WIN
    # Tail <= (pot_5 + 67) / (LAM17 * (LAM17 - 1)) * LAM17^(m - 5)
    #       = (D17^5 / (LAM17^5 * (LAM17 - 1)) * h + (67 + E17*A_WIN/L_WIN) / (LAM17^6 * (LAM17 - 1))) * LAM17^m
    c1_exact = (D17 ** 5) / ((LAM17 ** 5) * (LAM17 - 1))
    c2_exact = (S0 + E17 * A_WIN / L_WIN) / ((LAM17 ** 6) * (LAM17 - 1))
    check(f"warmup-5 constants: warm_coeff = {float(warm_coeff):.4f} <= 16, "
          f"C1 = {float(c1_exact):.6f} <= 2.124, C2 = {float(c2_exact):.4f} <= 14.18",
          warm_coeff <= 16 and c1_exact <= Fr(2124, 1000) and c2_exact <= Fr(14180, 1000))
    # Also verify potR17_le_lam_add: (D17 - LAM17) * A_WIN <= E17 * A_WIN / L_WIN
    check("potR17_le_lam_add: (D17 - LAM17) * A_WIN <= E17 * A_WIN / L_WIN",
          (D17 - LAM17) * A_WIN <= E17 * A_WIN / L_WIN)

    # 1/(82K) ceilings alone: 81 at 2^71 (up from T16's 80) and 126 at 2^100 (up from T16's 125)
    check("1/(82K) ceiling at 2^71: m = 81 closes (82 fails)",
          closes17(82, 81, 71) and not closes17(82, 82, 71))
    check("1/(82K) ceiling at 2^100: m = 126 closes (127 fails)",
          closes17(82, 126, 100) and not closes17(82, 127, 100))

    # Full-floor upgrade at 2^71: m = 87!
    Qlim_71 = 4640282259296926456
    R_71 = 6592538796884170119
    check("m=87 at 2^71: one_sided_window_71 closes F in [71, 74]",
          budget17_lt(87, 74, Qlim_71) and 87 * R_71 <= 2 ** 71)
    check("m=87 at 2^71: closes17 82 87 75 = true and budget17Le 87 700 (10^105) = true",
          closes17(82, 87, 75) and budget17_le(87, 700, 10 ** 105))

    # Full-floor upgrade at 2^100: m = 136!
    Qlim_100 = 8360810638231427833453149306
    R_100 = 7473217968876085168632088020
    # Second one-sided window for F in [101, 106]:
    P1_101, Q1_101 = 3864812267597295609689840565, 2438425051595107335801557824
    P2_101, Q2_101 = 4693379534815017050757210536, 2961192793318160248825795741
    j_101 = 2
    R_101 = 12686397495170207228883199689
    Qlim_101 = Q1_101 + (j_101 + 1) * Q2_101
    check("one_sided_window_101 kernel check passes (idx=53, j=2)",
          one_sided_check(P1_101, Q1_101, P2_101, Q2_101, j_101, R_101)
          and Qlim_101 == 11322003431549588082278945047)
    check("m=136 at 2^100: one_sided_window_100 closes F = 100",
          budget17_lt(136, 100, Qlim_100) and 136 * R_100 <= 2 ** 100)
    check("m=136 at 2^101..106: one_sided_window_101 closes F in [101, 106]",
          budget17_lt(136, 106, Qlim_101) and 136 * R_101 <= 2 ** 101)
    check("m=136 at 2^107..999: closes17 82 136 107 = true and budget17Le 136 1000 (10^105) = true",
          closes17(82, 136, 107) and budget17_le(136, 1000, 10 ** 105))

    # All-height Padé K^9 tail checks for m = 87 (F >= 700) and m = 136 (F >= 1000):
    # Note: for all F >= 0 and m >= 0:
    #   16*(F+1) + (2.124*(F+1) + 14.18) * LAM17^m <= (19 * (F + 1) + 15) * LAM17^m <= 20 * (F + 2) * LAM17^m
    # Better: for m >= 10 (or simply for ALL m >= 0, since LAM17^m >= 1):
    #   (16 + 2.124)*(F+1) + 14.18 = 18.124*(F+1) + 14.18 <= 19*(F + 2) for all F >= 0!
    # Wait: even tighter for m >= 5: 16*(F+1) <= 2*(F+1)*LAM17^5, so total <= 5*(F+4)*LAM17^m!
    # Check simple universal bound: 16*(F+1) + (2.124*(F+1) + 14.18)*LAM17^m <= 19*(F + 2) * LAM17^m
    check("Padé prefactor bound: 16 + 2.124 <= 19 and 16 + 2.124 + 14.18 <= 38",
          Fr(16) + Fr(2124, 1000) <= 19 and Fr(16) + Fr(2124, 1000) + Fr(14180, 1000) <= 38)
    # Power bounds: LAM17^8 < 2^5, LAM17^7 < 2^5, so LAM17^87 < 2^55 and LAM17^136 < 2^85!
    check("LAM17^8 < 2^5 (gives LAM17^87 <= 2^55 and LAM17^136 <= 2^85!)",
          154136 ** 8 < 32 * (100000 ** 8) and 154136 ** 7 < 32 * (100000 ** 7))
    # For m = 87, q = 55: 9 * 55 = 495 <= 700, check 87 * (19 * 702)^9 <= 2^(700 - 495)
    check("m=87 Padé tail base F=700: 87 * (19 * 702)^9 <= 2^(700 - 495)",
          87 * ((19 * 702) ** 9) <= 2 ** (700 - 495))
    # For m = 136, q = 85: 9 * 85 = 765 <= 1000, check 136 * (19 * 1002)^9 <= 2^(1000 - 765)
    check("m=136 Padé tail base F=1000: 136 * (19 * 1002)^9 <= 2^(1000 - 765)",
          136 * ((19 * 1002) ** 9) <= 2 ** (1000 - 765))
    # Step ratio for F >= 700: 14*(F + 3) <= 15*(F + 2) for all F >= 12, and 15^9 <= 2 * 14^9
    check("Padé step ratio for F >= 700: 14*(700+3) <= 15*(700+2) and 15^9 <= 2 * 14^9",
          14 * 703 <= 15 * 702 and 15 ** 9 <= 2 * (14 ** 9))
    info(f"T17 full-floor upgrades: 87 circuits @ 2^71 (was 86), 136 circuits @ 2^100 (was 135), ALL x to infinity!")


# ==============================================================================
# 2. Pillar 1b: 3-Circuit Overlapping Game & 2-Step Composed Shift Analysis
# ==============================================================================

def section_pillar1b():
    print("\n== 2. Pillar 1b: 3-Circuit Overlapping Game & 2-Step Composed Shift (T16 §5.3) ==")
    # 3-circuit period-2 witness: h0 -> h1 -> h2 -> h3 with c0=0, c1=(D*h0-A)/L, c2=0, c3=(D*h2-A)/L, all f=1
    h0 = Fr(500)
    c1 = (D17 * h0 - A_WIN) / L_WIN
    h1 = D17 * h0
    h2 = D17 * h1 - E17 * c1
    c3 = (D17 * h2 - A_WIN) / L_WIN
    h3 = D17 * h2
    rate2 = D17 * (D17 - E17 / L_WIN)
    check("3-circuit overlapping window tightness: all 3 edges + all 3 pairwise windows hold with h2 >= rate2*h0 and h3 >= rate2*h1",
          c1 >= 0 and c3 >= 0
          and h0 <= A_WIN + L_WIN * max(Fr(0), c1)
          and h1 <= A_WIN + L_WIN * max(c1, Fr(0))
          and h2 <= A_WIN + L_WIN * max(Fr(0), c3)
          and h2 == rate2 * h0 + E17 * A_WIN / L_WIN
          and h3 == rate2 * h1 + D17 * E17 * A_WIN / L_WIN)
    # 2-step composed shift vacuity: (1 + D17) / D17 < 2 < 34/5 = 6.8
    check("2-step composed shift vacuity: 1 + D17 < 2 * D17 < (34/5) * D17 (any mu >= 2 is vacuous on a++b!)",
          1 + D17 < 2 * D17 < L_WIN * D17)


# ==============================================================================
# 3. Pillar 2: r = 6 (47/64 sign classes including +++++) + all-r q=3 & q=4 adj
# ==============================================================================

ALPHA = Fr(3, 5)
ALPHA_TIGHT = Fr(10, 17)  # 3^17 < 2^27
BETA = Fr(5, 12)
LG3_LO = Fr(3, 2)


def verify_split_weights_r6(pat, u_n, u_k, a_val, splits_n, splits_k):
    """Exact verification of Collatz-Wielandt certificate for r = 6 matching our Lean cut lemmas."""
    r = 6
    max_rho = Fr(0)
    max_ML = Fr(0)
    max_MC = Fr(0)
    for i in range(r):
        if pat[i] == "-":
            B_pos = [t for t in range(r) if t != i and pat[t] == "+"]
            rn = (Fr(1, 2) * a_val * sum(u_k[t] for t in B_pos)) / u_n[i]
            rk = (a_val * sum(u_k[t] for t in B_pos)) / u_k[i]
            assert rn < 1 and rk < 1, f"neg fail at {i}: {rn}, {rk}"
            max_rho = max(max_rho, rn, rk)
            max_ML = max(max_ML, Fr(1, 2) / (u_n[i] * (1 - rn)), Fr(1) / (u_k[i] * (1 - rk)))
            max_MC = max(max_MC, Fr(1, 2) / (u_n[i] * (1 - rn)), Fr(3) / (u_k[i] * (1 - rk)))
        else:
            # n_i split:
            sn = splits_n[i]
            An = [(i + t) % r for t in range(1, sn + 1)]
            assert all(pat[t] == "+" for t in An)
            Bn = [(i + t) % r for t in range(sn + 1, r)]
            Bn_pos = [t for t in Bn if pat[t] == "+"]
            rnA = (BETA / LG3_LO) * sum(u_n[t] for t in An) / u_n[i]
            if not Bn_pos:
                rn = rnA
                cLn, cCn = Fr(1) / LG3_LO, Fr(sn + 2) / LG3_LO
            else:
                rnB = (Fr(1, 2) * a_val * sum(u_k[t] for t in Bn_pos)) / u_n[i]
                rn = max(rnA, rnB)
                cLn = max(Fr(1) / LG3_LO, Fr(1, 2))
                cCn = max(Fr(sn + 2) / LG3_LO, Fr(1))
            assert rn < 1, f"pos n fail at {i}: {rn}"
            # k_i split:
            sk = splits_k[i]
            Ak = [(i + t) % r for t in range(1, sk + 1)]
            assert all(pat[t] == "+" for t in Ak)
            Bk = [(i + t) % r for t in range(sk + 1, r)]
            Bk_pos = [t for t in Bk if pat[t] == "+"]
            rkA = BETA * sum(u_n[t] for t in Ak) / u_k[i]
            if not Bk_pos:
                rk = rkA
                cLk, cCk = Fr(1), Fr(sk + 3)
            else:
                rkB = a_val * sum(u_k[t] for t in Bk_pos) / u_k[i]
                rk = max(rkA, rkB)
                cLk, cCk = Fr(1), max(Fr(sk + 4), Fr(4))
            assert rk < 1, f"pos k fail at {i}: {rk}"
            max_rho = max(max_rho, rn, rk)
            max_ML = max(max_ML, cLn / (u_n[i] * (1 - rn)), cLk / (u_k[i] * (1 - rk)))
            max_MC = max(max_MC, cCn / (u_n[i] * (1 - rn)), cCk / (u_k[i] * (1 - rk)))
    A_tot = (sum(u_n) + sum(u_k)) * max_ML
    B_tot = (sum(u_n) + sum(u_k)) * max_MC
    return max_rho, max_ML, max_MC, A_tot, B_tot


def section_pillar2():
    print("\n== 3. Pillar 2: r = 6 (All 47/64 Closed Sign Classes) & All-r q = 3, 4 Adjacent ==")
    check("tight lg(3/2) < 10/17: 3^17 = 129140163 < 134217728 = 2^27", 3 ** 17 < 2 ** 27)

    # 1. r = 6 all-positive ++++++ (uses 10/17, un = 29, uk = 49, split s_n = 3, s_k = 4)
    rho_p6, ML_p6, MC_p6, A_p6, B_p6 = verify_split_weights_r6(
        "++++++", [29] * 6, [49] * 6, ALPHA_TIGHT, [3] * 6, [4] * 6
    )
    check(f"r=6 ++++++ (10/17, un=29, uk=49): rho={rho_p6} ({float(rho_p6):.5f}) < 1, "
          f"M_L={ML_p6}, M_C={MC_p6}, 24A+B={float(24*A_p6+B_p6):.1f} < 79335",
          rho_p6 < 1 and 24 * A_p6 + B_p6 < 79335)

    # 2. r = 6 ++-+-- (6 tuples, uses 3/5, un=[15,25,40,25,40,40], uk=[31,49,80,49,80,80])
    # Cuts: 0: s=1 (A=[1], B=[2,3,4,5], B+=[3]); 1: s=0 (A=[], B=[2,3,4,5,0], B+=[3,0]);
    #       2: neg (B+=[3,0,1]); 3: s=0 (A=[], B=[4,5,0,1,2], B+=[0,1]); 4,5: neg (B+=[0,1,3])
    rho_21a, ML_21a, MC_21a, A_21a, B_21a = verify_split_weights_r6(
        "++-+--", [15, 25, 40, 25, 40, 40], [31, 49, 80, 49, 80, 80], ALPHA,
        [1, 0, None, 0, None, None], [1, 0, None, 0, None, None]
    )
    check(f"r=6 ++-+-- (3/5): rho={rho_21a} ({float(rho_21a):.5f}) < 1, "
          f"M_L={ML_21a}, M_C={MC_21a}, 24A+B={float(24*A_21a+B_21a):.1f} < 79335",
          rho_21a < 1 and 24 * A_21a + B_21a < 79335)

    # 3. r = 6 ++--+- (6 tuples, exact mirror of ++-+--)
    rho_21b, ML_21b, MC_21b, A_21b, B_21b = verify_split_weights_r6(
        "++--+-", [15, 25, 40, 40, 25, 40], [31, 49, 80, 80, 49, 80], ALPHA,
        [1, 0, None, None, 0, None], [1, 0, None, None, 0, None]
    )
    check(f"r=6 ++--+- (3/5): rho={rho_21b} ({float(rho_21b):.5f}) < 1, "
          f"M_L={ML_21b}, M_C={MC_21b}, 24A+B={float(24*A_21b+B_21b):.1f} < 79335",
          rho_21b < 1 and 24 * A_21b + B_21b < 79335)

    # 4. All-r three-adjacent-positive +++---...--- (subsumes r=6 +++---!)
    # 4-var coupled core (n1, n2, k0, k1) with weights w = [4, 7, 7, 7]:
    #   n1 < max((2/3)*(3 + (5/12)*n2 + L), (1/2)*(2 + L + (3/5)*k0))
    #   n2 < max((2/3)*(2 + L),             (1/2)*(2 + L + (3/5)*(k0 + k1)))
    #   k0 < 5 + (5/12)*(n1 + n2) + L
    #   k1 < max(5 + (5/12)*n2 + L,         4 + L + (3/5)*k0)
    w3 = [4, 7, 7, 7]
    r3 = [
        max(Fr(5, 18) * w3[1], Fr(3, 10) * w3[2]) / w3[0],
        Fr(3, 10) * (w3[2] + w3[3]) / w3[1],
        Fr(5, 12) * (w3[0] + w3[1]) / w3[2],
        max(Fr(5, 12) * w3[1], Fr(3, 5) * w3[2]) / w3[3],
    ]
    cL3 = [Fr(2, 3), Fr(2, 3), Fr(1), Fr(1)]
    cC3 = [Fr(2), Fr(4, 3), Fr(5), Fr(5)]
    ML3 = max(cL3[i] / (w3[i] * (1 - r3[i])) for i in range(4))
    MC3 = max(cC3[i] / (w3[i] * (1 - r3[i])) for i in range(4))
    # Clean rational upper bounds on M: M < (1/2)*L + 5/2? Let's check exact ML3, MC3!
    info(f"all-r +++---... core w={w3}: max_rho={max(r3)} ({float(max(r3)):.5f}), ML3={ML3} ({float(ML3):.5f}), MC3={MC3} ({float(MC3):.5f})")
    # Use exact ML3 = 12/29 (check!) and MC3 = 60/29!
    # Wait: let's compute exact linear bound on K(M):
    # n0 < (2/3)*(4 + (5/12)*(n1+n2) + L) <= (2/3)*L + 8/3 + (5/18)*(4+7)*M
    # n1 + n2 <= 11 * M
    # k0 + k1 <= 14 * M
    # k2 < 4 + L + (3/5)*(k0 + k1) <= L + 4 + (42/5)*M
    # K_pos = k0 + k1 + k2 < L + 4 + (112/5)*M
    # Base (3 pos segs) = n0 + n1 + n2 + k0 + k1 + k2 < (5/3)*L + 20/3 + (5/18*11 + 11 + 112/5)*M
    # Each neg seg i in M: n_i + k_i < (3/2)*L + 7/2 + (9/10)*K_pos = (12/5)*L + 71/10 + (504/25)*M
    base3_L = Fr(5, 3) + (Fr(55, 18) + 11 + Fr(112, 5)) * ML3
    base3_C = Fr(20, 3) + (Fr(55, 18) + 11 + Fr(112, 5)) * MC3
    neg3_L = Fr(12, 5) + Fr(504, 25) * ML3
    neg3_C = Fr(71, 10) + Fr(504, 25) * MC3
    R3 = 3
    while 24 * (base3_L + (R3 + 1 - 3) * neg3_L) + (base3_C + (R3 + 1 - 3) * neg3_C) < 79335:
        R3 += 1
    check(f"all-r +++---... (q=3 adj): R3 = {R3} (per-neg: {float(neg3_L):.3f} L + {float(neg3_C):.3f}, "
          f"24A+B at r={R3} is {float(24*(base3_L+(R3-3)*neg3_L)+(base3_C+(R3-3)*neg3_C)):.1f} < 79335)",
          R3 >= 250 and 24 * (base3_L + (R3 - 3) * neg3_L) + (base3_C + (R3 - 3) * neg3_C) < 79335)

    # 5. All-r four-adjacent-positive ++++---...--- (subsumes r=6 ++++--!)
    # 6-var coupled core (n1, n2, n3, k0, k1, k2) with weights w4 = [18, 21, 35, 35, 27, 42]:
    w4 = [18, 21, 35, 35, 27, 42]
    r4 = [
        max(Fr(5, 18) * (w4[1] + w4[2]), Fr(3, 10) * w4[3]) / w4[0],
        max(Fr(5, 18) * w4[2], Fr(3, 10) * (w4[3] + w4[4])) / w4[1],
        Fr(3, 10) * (w4[3] + w4[4] + w4[5]) / w4[2],
        Fr(5, 12) * (w4[0] + w4[1] + w4[2]) / w4[3],
        max(Fr(5, 12) * (w4[1] + w4[2]), Fr(3, 5) * w4[3]) / w4[4],
        max(Fr(5, 12) * w4[2], Fr(3, 5) * (w4[3] + w4[4])) / w4[5],
    ]
    cL4 = [Fr(2, 3), Fr(2, 3), Fr(2, 3), Fr(1), Fr(1), Fr(1)]
    cC4 = [Fr(8, 3), Fr(2), Fr(4, 3), Fr(6), Fr(6), Fr(5)]
    ML4 = max(cL4[i] / (w4[i] * (1 - r4[i])) for i in range(6))
    MC4 = max(cC4[i] / (w4[i] * (1 - r4[i])) for i in range(6))
    Kpos4_L = 1 + Fr(8, 5) * (w4[3] + w4[4] + w4[5]) * ML4
    Kpos4_C = 4 + Fr(8, 5) * (w4[3] + w4[4] + w4[5]) * MC4
    base4_L = Fr(2, 3) + (Fr(23, 18) * (w4[0] + w4[1] + w4[2])) * ML4 + Kpos4_L
    base4_C = Fr(10, 3) + (Fr(23, 18) * (w4[0] + w4[1] + w4[2])) * MC4 + Kpos4_C
    neg4_L = Fr(3, 2) + Fr(9, 10) * Kpos4_L
    neg4_C = Fr(7, 2) + Fr(9, 10) * Kpos4_C
    R4 = 4
    while 24 * (base4_L + (R4 + 1 - 4) * neg4_L) + (base4_C + (R4 + 1 - 4) * neg4_C) < 79335:
        R4 += 1
    info(f"all-r ++++---... core w={w4}: max_rho={max(r4)} ({float(max(r4)):.5f}), ML4={ML4} ({float(ML4):.5f}), MC4={MC4} ({float(MC4):.5f})")
    check(f"all-r ++++---... (q=4 adj): R4 = {R4} (per-neg: {float(neg4_L):.2f} L + {float(neg4_C):.2f}, "
          f"24A+B at r={R4} is {float(24*(base4_L+(R4-4)*neg4_L)+(base4_C+(R4-4)*neg4_C)):.1f} < 79335)",
          max(r4) < 1 and R4 >= 40 and 24 * (base4_L + (R4 - 4) * neg4_L) + (base4_C + (R4 - 4) * neg4_C) < 79335)

    # Verify exact 47/64 partition of r = 6 sign tuples!
    open_orbits = {"+-+-+-", "-+-+-+",
                   "+++-+-", "++-+-+", "+-+-++", "-+-+++", "+-+++-", "-+++-+",
                   "++-++-", "+-++-+", "-++-++",
                   "+++++-", "++++-+", "+++-++", "++-+++", "+-++++", "-+++++"}
    closed_cnt = 0
    for mask in range(64):
        s = "".join("+" if (mask >> i) & 1 else "-" for i in range(6))
        if s not in open_orbits:
            closed_cnt += 1
    check(f"r = 6 sign-tuple count: {closed_cnt} closed + {len(open_orbits)} open = 64",
          closed_cnt == 47 and len(open_orbits) == 17)


# ==============================================================================
# 4. Pillar 3: 1-Swap Almost-Christoffel Families & 3n + d Structure
# ==============================================================================

def section_pillar3():
    print("\n== 4. Pillar 3: 1-Swap Almost-Christoffel All-m Exclusions & 3n + d Structure ==")

    # Algebraic size inequalities proving 0 < |E_red| < D for ALL m >= 0 (or m >= 1):
    # Family A: w0(m) = [(1,1),(2,1)]^(m+1) ++ [(2,1)], S = 5m+8, K = 3m+5, D = 2^S - 3^K, X = 5m+5, Y = 2, Du = 5.
    # For m >= 1: 3^K / 2^S <= (3^8)/(2^13) = 6561/8192 => 1631 * 2^S <= 8192 * D!
    # Check bound on |E_red| for ALL swap positions (Sa <= S - 5, Kb <= K - 3):
    #   Case 1 (Kb >= 2): p2 = Sa <= X, p3 = 2 => |E_red| <= 5 * 3^{K-5} + 2^{S-3}
    #     = (5/243)*3^K + (1/8)*2^S <= ((5/243)*(6561/8192) + 1/8) * 2^S = (135/8192 + 1024/8192) * 2^S
    #     = (1159 / 8192) * 2^S < (1631 / 8192) * 2^S <= D!
    #   Case 2 (Kb < 2): Wait: in w0(m) = [(1,1),(2,1)]^(m+1) ++ [(2,1)], the LAST two elements are (2,1),(2,1) (NOT a swap!),
    #     so EVERY real swap has at least [(2,1)] in b, hence Kb >= 2 ALWAYS!!
    check("Family A (m >= 1): (5/243)*(3^8/2^13) + 1/8 = 1159/8192 < 1631/8192 = 1 - 3^8/2^13",
          Fr(5, 243) * Fr(3 ** 8, 2 ** 13) + Fr(1, 8) < 1 - Fr(3 ** 8, 2 ** 13))
    # And for m = 0: w0(0) = [(1,1),(2,1),(2,1)], only swap is pos=0: w1 = [(2,1),(1,1),(2,1)], D = 13, E_red = 5 - 32 = -27, 13 nmid 27!
    check("Family A (m = 0): D = 2^8 - 3^5 = 13 does not divide -27", (2 ** 8 - 3 ** 5) == 13 and 27 % 13 != 0)

    # Family B: w0(m) = [(1,1)] ++ [(1,1),(2,1)]^(m+1), S = 5m+7, K = 3m+4, D = 2^S - 3^K, X = 2, Y = 3m+3, Dv = 5.
    # Notice w0[0] = w0[1] = (1,1), so EVERY real swap has Sa >= 2 = X and Kb <= K - 4 < Y = K - 1!
    # Thus p2 = 2, p3 = Kb, and |E_red| = |5 * 2^{Sa - 2} +- 3^{Y - Kb}| <= 5 * 2^{S - 7} + 3^{K - 1}
    #   = (5/128)*2^S + (1/3)*3^K.
    # For ALL m >= 0: 3^K / 2^S <= 81/128 => D >= (47/128)*2^S!
    # Check: (5/128) + (1/3)*(81/128) = (5 + 27)/128 = 32/128 < 47/128!
    check("Family B (ALL m >= 0): 5/128 + (1/3)*(81/128) = 32/128 < 47/128 = 1 - 3^4/2^7",
          Fr(5, 128) + Fr(1, 3) * Fr(3 ** 4, 2 ** 7) < 1 - Fr(3 ** 4, 2 ** 7))

    # Family C: w0(m) = [(1,1),(1,1),(2,1)]^(m+1) ++ [(1,1),(2,1)], S = 7m+12, K = 4m+7, D = 2^S - 3^K, X = 7m+9, Y = 3, Du = 47.
    # Check swap positions: Sa <= S - 5 = 7m + 7 < X = 7m + 9;
    #   If Kb >= 3 (= Y): p2 = Sa, p3 = 3 => |E_red| <= 47 * 3^{K - 6} + 2^{S - 3}
    #     = (47/729)*3^K + (1/8)*2^S.
    #   If Kb < 3 (last swap pos = len - 2, where b = [], Kb = 0, Sa = S - 5 = 7m + 7):
    #     p2 = Sa = 7m + 7, p3 = 0 => E_red = 47 - 2^2 * 3^3 = 47 - 108 = -61!
    #     And for ALL m >= 0, D >= 2^12 - 3^7 = 4096 - 2187 = 1909 > 61!!
    # For ALL m >= 0: 3^K / 2^S <= 2187 / 4096 => D >= (1909 / 4096) * 2^S!
    # Check: (47/729)*(2187/4096) + 1/8 = (141 + 512)/4096 = 653/4096 < 1909/4096!
    check("Family C (ALL m >= 0, Kb >= 3): (47/729)*(3^7/2^12) + 1/8 = 653/4096 < 1909/4096 = 1 - 3^7/2^12",
          Fr(47, 729) * Fr(3 ** 7, 2 ** 12) + Fr(1, 8) < 1 - Fr(3 ** 7, 2 ** 12))
    check("Family C (ALL m >= 0, Kb = 0): |47 - 4*27| = 61 < 1909 = 2^12 - 3^7",
          abs(47 - 4 * 27) == 61 < 2 ** 12 - 3 ** 7)

    # Certify exact 3n + d divisor witnesses in Family A at m = 1 (d = 7) and m = 7 (d = 7, 17):
    D_m1 = 2 ** 13 - 3 ** 8
    E_m1 = 5 * (3 ** 3) - (2 ** 10)  # pos=0: Sa=0, Kb=5, X=10, Y=2 -> 5*3^3 - 2^10 = 135 - 1024 = -889 = -7 * 127
    D_m7 = 2 ** 43 - 3 ** 26
    E_m7_p0 = 5 * (3 ** 21) - (2 ** 40)
    E_m7_p3 = 5 * (3 ** 16) + (2 ** 32)  # pos=3: a=[(1,1),(2,1),(1,1)] Sa=7? Wait: let's check exact Sa, Kb for pos=3!
    w7 = [(1, 1), (2, 1)] * 8 + [(2, 1)]
    a3, b3 = w7[:3], w7[5:]
    Sa3, Kb3 = sum(k + l for k, l in a3), sum(k for k, l in b3)
    E_m7_p3 = 5 * (3 ** (Kb3 - 2)) + (2 ** (40 - Sa3))
    check(f"3n+d 1-swap divisor witnesses: m=1 D={D_m1}=7*233, gcd(|E|,D)={math.gcd(abs(E_m1), D_m1)}; "
          f"m=7 D={D_m7}, gcd(E_p0,D)={math.gcd(abs(E_m7_p0), D_m7)}, gcd(E_p3,D)={math.gcd(abs(E_m7_p3), D_m7)}",
          D_m1 == 7 * 233 and math.gcd(abs(E_m1), D_m1) == 7
          and math.gcd(abs(E_m7_p0), D_m7) == 7 and math.gcd(abs(E_m7_p3), D_m7) == 17)


def main():
    t0 = time.monotonic()
    section_pillar1a()
    section_pillar1b()
    section_pillar2()
    section_pillar3()
    dt = time.monotonic() - t0
    n_exact = sum(1 for _, k in OK if k == "exact")
    print(f"\nAll {len(OK)} checks passed ({n_exact} exact, {len(OK) - n_exact} float) in {dt:.3f}s.")


if __name__ == "__main__":
    main()
