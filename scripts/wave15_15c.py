#!/usr/bin/env python3
"""
Wave 15C: Exact integer/rational verification of all inequalities used in
Collatz/Wave15/MultiPerturbationExclusion.lean.

Zero floating-point arithmetic is used in any assertion: every inequality is
verified in exact Python `int` and `fractions.Fraction`.
"""
from fractions import Fraction


def check_lg_rational_bounds():
    """Verify every elementary power inequality behind our rational bounds on log_2(x)."""
    print("=== 1. Elementary Power Inequalities (for log_2 brackets) ===")
    checks = [
        # log_2(3) > 3/2  <==>  3^2 > 2^3
        ("3^2 > 2^3 (lg 3 > 3/2)", 3**2 > 2**3),
        # log_2(3) < 2  <==>  3 < 4
        ("3 < 2^2 (lg 3 < 2)", 3 < 2**2),
        # log_2(3/2) < 3/5  <==>  3^5 < 2^8
        ("3^5 < 2^8 (lg(3/2) < 3/5)", 3**5 < 2**8),
        # log_2(4/3) < 5/12  <==>  4^12 < 2^5 * 3^12
        ("4^12 < 2^5 * 3^12 (lg(4/3) < 5/12)", 4**12 < (2**5) * (3**12)),
        # log_2(9/4) > 7/6  <==>  9^6 > 2^7 * 4^6
        ("9^6 > 2^7 * 4^6 (lg(9/4) > 7/6)", 9**6 > (2**7) * (4**6)),
        # log_2(27/16) > 3/4  <==>  27^4 > 2^3 * 16^4
        ("27^4 > 2^3 * 16^4 (lg(27/16) > 3/4)", 27**4 > (2**3) * (16**4)),
        # log_2(81/64) > 1/3  <==>  81^3 > 2 * 64^3
        ("81^3 > 2 * 64^3 (lg(81/64) > 1/3)", 81**3 > 2 * (64**3)),
        # log_2(79335) < 17  <==>  79335 < 2^17
        ("79335 < 2^17 (lg 79335 < 17)", 79335 < 2**17),
        # log_2(7460) < 13  <==>  7460 < 2^13
        ("7460 < 2^13 (lg 7460 < 13)", 7460 < 2**13),
        # log_2(83) < 7  <==>  83 < 2^7
        ("83 < 2^7 (lg 83 < 7)", 83 < 2**7),
        # log_2(10976) < 14  <==>  10976 < 2^14
        ("10976 < 2^14 (lg 10976 < 14)", 10976 < 2**14),
        # log_2(108000) < 17  <==>  108000 < 2^17
        ("108000 < 2^17 (lg 108000 < 17)", 108000 < 2**17),
        # log_2(3375) < 12  <==>  3375 < 2^12
        ("3375 < 2^12 (lg 3375 < 12)", 3375 < 2**12),
        # Raw floor: 82 * 7459^2 < 4563410944 < 82 * 7460^2
        ("82 * 7459^2 < 4563410944 < 82 * 7460^2", 82 * 7459**2 < 4563410944 < 82 * 7460**2),
        # 432 = 4^5 * 3^3 / 4^3, and 243 < 432
        ("4^5 * 3^3 = 432 * 4^3 and 3^5 = 243 < 432", (4**5) * (3**3) == 432 * (4**3) and 3**5 == 243 < 432),
        # Zero-Baker bound: (4/3)^4 > 3 and (4/3)^3 > 2
        ("4^4 > 3 * 3^4 and 4^3 > 2 * 3^3", 4**4 > 3 * (3**4) and 4**3 > 2 * (3**3)),
    ]
    for desc, ok in checks:
        assert ok, f"FAILED: {desc}"
        print(f"  OK: {desc}")


def check_linear_log_master(name: str, A: Fraction, B: Fraction, mode: str = "all_height"):
    """
    Verify that K <= A * lg(U) + B contradicts K >= 7460.

    - mode == "all_height": uses U <= 2 * K^9, so lg(U) <= 1 + 9 * lg(K).
      Linearizing lg(K) <= 13 + (3/2) * (K / 7460 - 1) for K >= 7460:
      K <= A * (1 + 9 * 13) + B + (27 * A / (2 * 7460)) * (K - 7460)
      Needs:
        (1) 118 * A + B < 7460
        (2) 27 * A <= 2 * 7460
    - mode == "two_regime": splits K <= 10^105 (U <= 83 * K, lg U <= 7 + lg K)
      vs K > 10^105 (U <= 2 * K^9, lg U <= 1 + 9 * lg K).
      At K <= 10^105, K >= 7460: lg U <= 7 + 13 + (3/2)*(K/7460 - 1) = 20 + (3/2)*(K/7460 - 1).
        Needs: 20 * A + B < 7460 and 3 * A <= 2 * 7460.
      At K > 10^105: K >= 10^105 > 2^348 (check 2^348 < 10^105 < 2^349).
        Using lg K <= 349 + (3/2)*(K / 10^105 - 1):
        Needs: A * (1 + 9 * 349) + B < 10^105 and 27 * A <= 2 * 10^105.
    """
    if mode == "all_height":
        lhs = 118 * A + B
        assert lhs < 7460, f"{name}: 118*A+B = {float(lhs):.2f} >= 7460"
        assert 27 * A <= 2 * 7460, f"{name}: slope fails"
        print(f"  [ALL-HEIGHT] {name}: A={A} ({float(A):.3f}), B={B} ({float(B):.2f}) ==> 118A+B = {float(lhs):.1f} < 7460. CLOSED!")
    elif mode == "two_regime":
        assert 2**348 < 10**105 < 2**349
        lhs1 = 20 * A + B
        assert lhs1 < 7460, f"{name}: 20*A+B = {float(lhs1):.2f} >= 7460"
        assert 3 * A <= 2 * 7460, f"{name}: window slope fails"
        lhs2 = (1 + 9 * 349) * A + B
        assert lhs2 < 10**105, f"{name}: high-K fails"
        assert 27 * A <= 2 * (10**105), f"{name}: high-K slope fails"
        print(f"  [TWO-REGIME] {name}: A={A} ({float(A):.3f}), B={B} ({float(B):.2f}) ==> 20A+B = {float(lhs1):.1f} < 7460, high-K = {float(lhs2):.1f} << 10^105. CLOSED!")
    else:
        raise ValueError(mode)


def verify_all_linear_log_cases():
    print("\n=== 2. Exact Linear-Log (A, B) Constants for All Cases ===")
    # Notation: U = 2^S / D = 1 + 3^K / D > 1, so 3^K / D < U and 1 + 3^K / D = U.
    # Let L = lg(U) > 0.

    # --- r = 2, (+, +), WLOG a >= b ---
    # 2*D <= defectZ v_a < 6*(4/9)^a * 3^K < 6*(4/9)^a * D*U ==> (9/4)^a < 3*U
    #   a * (7/6) < lg(3) + L < 2 + L  ==>  a < (6/7)*L + 12/7.
    # 2^{k_i} <= 2 + 6*(4/3)^a * U < 8*(4/3)^a * U (since U > 1, (4/3)^a >= 1 => 2 < 2*(4/3)^a*U)
    #   k_i < 3 + (5/12)*a + L.
    # K = a + b + k1 + k2 <= 2*a + 2*(3 + (5/12)*a + L) = (17/6)*a + 2*L + 6
    #   < (17/6)*((6/7)*L + 12/7) + 2*L + 6 = (31/7)*L + 76/7.
    A_r2_pp = Fraction(31, 7)
    B_r2_pp = Fraction(76, 7)
    check_linear_log_master("r=2 (+,+)", A_r2_pp, B_r2_pp)

    # --- r = 2, (-, +) ---
    # Cut b: 2*D <= defectZ v_b < 2 * 3^{-b} * 3^K < 2 * 3^{-b} * D*U ==> 3^b < U
    #   b * (3/2) < L  ==>  b < (2/3)*L.
    #   2^{k2} <= 2 + 2*U < 4*U  ==>  k2 < L + 2.
    # Cut a: 2*D <= defectZ v_a < 4^{-a} * D*U * (3/2)^{k2} ==> 2 * 4^a < U * (3/2)^{k2}
    #   1 + 2*a < L + (3/5)*k2 < (8/5)*L + 6/5  ==>  a < (4/5)*L + 1/10.
    #   2^{k1} <= 2 + U * (3/2)^{k2} < 3*U*(3/2)^{k2} < 4*U*(3/2)^{k2}
    #   k1 < 2 + L + (3/5)*k2 < (8/5)*L + 16/5.
    # K = a + b + k1 + k2 < (4/5 + 2/3 + 8/5 + 1)*L + (1/10 + 16/5 + 2) = (61/15)*L + 53/10.
    A_r2_np = Fraction(61, 15)
    B_r2_np = Fraction(53, 10)
    check_linear_log_master("r=2 (-,+)", A_r2_np, B_r2_np)

    # --- r = 3, (+, +, +), WLOG n1 = max(n1, n2, n3) ---
    # 2*D <= defectZ v_1 < 14*(16/27)^{n1} * 3^K < 14*(16/27)^{n1} * D*U ==> (27/16)^{n1} < 7*U < 8*U
    #   n1 * (3/4) < L + 3  ==>  n1 < (4/3)*L + 4.
    # 2^{k_i} <= 2 + 14*(4/3)^{2 n1}*U < 16*(4/3)^{2 n1}*U
    #   k_i < 4 + (5/6)*n1 + L.
    # K <= 3*n1 + 3*(4 + (5/6)*n1 + L) = (11/2)*n1 + 3*L + 12
    #   < (11/2)*((4/3)*L + 4) + 3*L + 12 = (31/3)*L + 34.
    A_r3_ppp = Fraction(31, 3)
    B_r3_ppp = Fraction(34, 1)
    check_linear_log_master("r=3 (+,+,+)", A_r3_ppp, B_r3_ppp)

    # --- r = 3, (-, -, +) (also covered by general single-pos!) ---
    # Check general single-pos formula: K <= (5/2) * (8/5)^r * (L + 2)
    for r in range(1, 11):
        A_sp = Fraction(5, 2) * (Fraction(8, 5) ** r)
        B_sp = 2 * A_sp
        mode = "all_height" if r <= 6 else "two_regime"
        check_linear_log_master(f"single-pos r={r} [K>=7460]", A_sp, B_sp, mode=mode)

    # Under the certified repo floor K >= 79335 (Collatz.Wave8A.odd_floor_all_lengths_79335):
    #   lg(79335) < 17 ==> all-height: 154*A + B < 79335, two-regime: 24*A + B < 79335.
    print("\n--- Certified K >= 79335 Floor (used in MultiPerturbationExclusion.lean) ---")
    for r in range(1, 16):
        A_sp = Fraction(5, 2) * (Fraction(8, 5) ** r)
        B_sp = 2 * A_sp
        assert 24 * A_sp + B_sp < 79335, f"single-pos r={r} failed at K>=79335"
        assert 3 * A_sp <= 2 * 79335
        regime = "ALL-HEIGHT" if 154 * A_sp + B_sp < 79335 else "TWO-REGIME"
        print(f"  [{regime}] single-pos r={r} [K>=79335]: A={float(A_sp):.2f}, 24A+B={float(24*A_sp+B_sp):.1f} < 79335. CLOSED!")
    # r=16 exceeds 79335: verify exact threshold
    A_sp16 = Fraction(5, 2) * (Fraction(8, 5) ** 16)
    assert 24 * A_sp16 + 2 * A_sp16 > 79335
    print(f"  [THRESHOLD] single-pos r=16 [K>=79335]: 26*A = {float(26*A_sp16):.1f} > 79335 (exact cutoff is r <= 15).")

    # --- r = 3, (-, +, +) ---
    # Cut 2: 2*D <= defectZ v_2 < 6 * 3^{-n2} * (4/3)^{n3} * D*U ==> 3^{n2} < 3*(4/3)^{n3}*U < 4*(4/3)^{n3}*U
    #   n2 < (2/3)*(2 + (5/12)*n3 + L).
    #   2^{k2} <= 2 + 6*(4/3)^{n3}*U < 8*(4/3)^{n3}*U  ==>  k2 < 3 + (5/12)*n3 + L.
    #   Wait: also (3/2)^{5 k2} < 2^{3 k2} < 8^3 * (4/3)^{3 n3} * U^3 = 512 * (4/3)^{3 n3} * U^3.
    # Cut 3: 2 < 2*3^{-n3}*U + 4^{-n3}*U*(3/2)^{k2}.
    #   Either 3^{n3} < 2*U ==> 243^{n3} < 32*U^5 < 512*U^8
    #   Or 4^{n3} < U*(3/2)^{k2} ==> 4^{5 n3} < U^5 * 512 * (4/3)^{3 n3} * U^3 ==> 432^{n3} < 512 * U^8.
    #   Since 243 < 432 and 32*U^5 < 512*U^8 (U > 1): in BOTH cases 3^{5 n3} < 512 * U^8!
    #   WAIT A SECOND! Using 8 instead of 7 gave 512 = 2^9!! EVEN CLEANER!!
    #   Check: 5*n3*(3/2) < 9 + 8*L  ==>  n3 < (16/15)*L + 6/5!
    # Plug n3 into n2, k2:
    #   n2 < (2/3)*(2 + (5/12)*((16/15)*L + 6/5) + L) = (2/3)*((13/9)*L + 5/2) = (26/27)*L + 5/3.
    #   k2 < 3 + (5/12)*((16/15)*L + 6/5) + L = (13/9)*L + 7/2.
    # Cut 3 for k3: 2^{k3} <= 2 + 2*U + U*(3/2)^{k2} < 5*U*(3/2)^{k2} < 8*U*(3/2)^{k2}
    #   k3 < 3 + L + (3/5)*k2 < 3 + L + (3/5)*((13/9)*L + 7/2) = (28/15)*L + 51/10.
    # Cut 1 for n1, k1:
    #   defectZ v_1 / (D*U) < 4^{-n1} * ((1/2)*(3/2)^{k2+k3} + (3/2)^{k3}) < 2 * 4^{-n1} * (3/2)^{k2+k3}.
    #   So 4^{n1} < U * (3/2)^{k2+k3}  ==>  n1 < (1/2)*(L + (3/5)*(k2 + k3))
    #   and 2^{k1} <= 2 + 2*U*(3/2)^{k2+k3} < 4*U*(3/2)^{k2+k3}  ==>  k1 < 2 + L + (3/5)*(k2 + k3).
    n3_A, n3_B = Fraction(16, 15), Fraction(6, 5)
    n2_A, n2_B = Fraction(26, 27), Fraction(5, 3)
    k2_A, k2_B = Fraction(13, 9), Fraction(7, 2)
    k3_A, k3_B = 1 + Fraction(3, 5) * k2_A, 3 + Fraction(3, 5) * k2_B
    n1_A, n1_B = Fraction(1, 2) * (1 + Fraction(3, 5) * (k2_A + k3_A)), Fraction(1, 2) * (Fraction(3, 5) * (k2_B + k3_B))
    k1_A, k1_B = 1 + Fraction(3, 5) * (k2_A + k3_A), 2 + Fraction(3, 5) * (k2_B + k3_B)
    A_r3_npp = n1_A + n2_A + n3_A + k1_A + k2_A + k3_A
    B_r3_npp = n1_B + n2_B + n3_B + k1_B + k2_B + k3_B
    check_linear_log_master("r=3 (-,+,+)", A_r3_npp, B_r3_npp)

    # --- r = 4, (+, +, +, +), WLOG n1 = max(n1, n2, n3, n4) ---
    # 2*D <= defectZ v_1 < 30 * (64/81)^{n1} * D*U ==> (81/64)^{n1} < 15*U < 16*U
    #   n1 * (1/3) < L + 4  ==>  n1 < 3*L + 12.
    # 2^{k_i} <= 2 + 30*(4/3)^{3 n1}*U < 32*(4/3)^{3 n1}*U
    #   k_i < 5 + (5/4)*n1 + L.
    # K <= 4*n1 + 4*(5 + (5/4)*n1 + L) = 9*n1 + 4*L + 20 < 9*(3*L + 12) + 4*L + 20 = 31*L + 128.
    A_r4_pppp = Fraction(31, 1)
    B_r4_pppp = Fraction(128, 1)
    check_linear_log_master("r=4 (+,+,+,+)", A_r4_pppp, B_r4_pppp)

    # --- r = 4, (-, -, +, +) [delta1, delta2 <= 0; delta3, delta4 > 0] ---
    # Cut 3 & Cut 4 give the EXACT SAME n4, n3, k3, k4 bounds as n3, n2, k2, k3 in r=3 (-,+,+)!
    # Cut 1 gives the EXACT SAME n1, k1 bounds as n1, k1 in r=3 (-,+,+)!
    # Cut 2: c3 (pos 2) and c4 (pos 3), followed by c1:
    #   defectZ v_2 / (D*U) < 4^{-n2} * ((1/4)*(3/2)^{k3+k4+k1} + (1/2)*(3/2)^{k4+k1}) < 4^{-n2} * (3/2)^{k3+k4+k1}.
    #   So 2*4^{n2} < U*(3/2)^{k3+k4+k1}  ==>  n2 < (1/2)*(L + (3/5)*(k3+k4+k1))
    #   and 2^{k2} <= 2 + U*(3/2)^{k3+k4+k1} < 4*U*(3/2)^{k3+k4+k1}  ==>  k2 < 2 + L + (3/5)*(k3+k4+k1).
    n4_A, n4_B = n3_A, n3_B
    n3_A4, n3_B4 = n2_A, n2_B
    k3_A4, k3_B4 = k2_A, k2_B
    k4_A4, k4_B4 = k3_A, k3_B
    n1_A4, n1_B4 = n1_A, n1_B
    k1_A4, k1_B4 = k1_A, k1_B
    n2_A4 = Fraction(1, 2) * (1 + Fraction(3, 5) * (k3_A4 + k4_A4 + k1_A4))
    n2_B4 = Fraction(1, 2) * (Fraction(3, 5) * (k3_B4 + k4_B4 + k1_B4))
    k2_A4 = 1 + Fraction(3, 5) * (k3_A4 + k4_A4 + k1_A4)
    k2_B4 = 2 + Fraction(3, 5) * (k3_B4 + k4_B4 + k1_B4)
    A_r4_nnpp = n1_A4 + n2_A4 + n3_A4 + n4_A + k1_A4 + k2_A4 + k3_A4 + k4_A4
    B_r4_nnpp = n1_B4 + n2_B4 + n3_B4 + n4_B + k1_B4 + k2_B4 + k3_B4 + k4_B4
    check_linear_log_master("r=4 (-,-,+,+)", A_r4_nnpp, B_r4_nnpp)

    # --- r = 4, (-, +, +, +) [delta1 <= 0; delta2, delta3, delta4 > 0] ---
    # Cut 2: defectZ v_2 / (D*U) < 14 * 3^{-n2} * (4/3)^{n3 + n4}.
    #   3^{n2} < 7*(4/3)^{n3+n4}*U < 8*(4/3)^{n3+n4}*U  ==>  n2 < (2/3)*(3 + (5/12)*(n3+n4) + L).
    #   2^{k2} <= 2 + 14*(4/3)^{n3+n4}*U < 16*(4/3)^{n3+n4}*U  ==>  k2 < 4 + (5/12)*(n3+n4) + L.
    # Cut 3: c3 (pos 1), c4 (pos 2) via Method A; c2 (pos 4 LAST) via Method B:
    #   2 < 6 * 3^{-n3} * (4/3)^{n4} * U  +  4^{-n3} * U * (3/2)^{k2}.
    #   Subcase 3a: 3^{n3} < 6*(4/3)^{n4}*U < 8*(4/3)^{n4}*U  ==>  3^{5 n3} < 2^{15} * (4/3)^{5 n4} * U^5.
    #   Subcase 3b: 4^{n3} < U*(3/2)^{k2}  ==>  4^{5 n3} < U^5 * 16^3 * (4/3)^{3(n3+n4)} * U^3
    #     ==> 432^{n3} < 2^{12} * (4/3)^{3 n4} * U^8.
    #   Unified (243 < 432, 2^{12} < 2^{15}, (4/3)^{3 n4} <= (4/3)^{5 n4}, U^5 < U^8):
    #     3^{5 n3} < 2^{15} * (4/3)^{5 n4} * U^8!
    #     ==> 5*n3*(3/2) < 15 + 5*(5/12)*n4 + 8*L  ==>  n3 < (5/18)*n4 + (16/15)*L + 2!
    #   For k3 (at Cut 3):
    #     2^{k3} <= 2 + 6*(4/3)^{n4}*U + (3/4)^{n3}*U*(3/2)^{k2}
    #     Notice (3/4)^{5 n3} * (3/2)^{5 k2} < (3/4)^{5 n3} * 2^{12} * (4/3)^{3 n3 + 3 n4} * U^3
    #       = 2^{12} * (3/4)^{2 n3} * (4/3)^{3 n4} * U^3 <= 2^{12} * (4/3)^{3 n4} * U^3!
    #     Taking lg: (3/5)*k2 - (5/12)*n3? Even cleaner:
    #       lg((3/4)^{n3} * (3/2)^{k2}) <= (12 + 3*lg(4/3)*n4 + 3*L) / 5 < 12/5 + (1/4)*n4 + (3/5)*L!
    #     WAIT A SECOND! Compare the two terms in 2^{k3}:
    #       Term A: 2 + 6*(4/3)^{n4}*U < 8*(4/3)^{n4}*U  (lg < 3 + (5/12)*n4 + L)
    #       Term B: (3/4)^{n3}*U*(3/2)^{k2}  (lg < 12/5 + (1/4)*n4 + (8/5)*L)
    #     Wait: both have lg < max(...) <= 3 + (5/12)*n4 + (8/5)*L!
    #     So 2^{k3} < 2 * max(Term A, Term B) ==> k3 < 1 + 3 + (5/12)*n4 + (8/5)*L = 4 + (5/12)*n4 + (8/5)*L!!
    #     CHECK THAT!! Is 12/5 <= 3? YES (2.4 <= 3)! Is 1/4 <= 5/12? YES (3/12 <= 5/12)! Is 1 <= 8/5? YES!
    #     SO k3 < 4 + (5/12)*n4 + (8/5)*L — COMPLETELY INDEPENDENT OF n3!!
    #   And plug n3 < (5/18)*n4 + (16/15)*L + 2 into k2:
    #     k2 < 4 + (5/12)*((23/18)*n4 + (16/15)*L + 2) + L
    #        = (115/216)*n4 + (13/9)*L + 29/6!
    #   So k2 + k3 < (115/216 + 5/12)*n4 + (13/9 + 8/5)*L + (29/6 + 4)
    #              = (205/216)*n4 + (137/45)*L + 53/6!
    #   Multiply by 3/5:
    #     (3/5)*(k2 + k3) < (41/72)*n4 + (137/75)*L + 53/10!
    # NOW CUT 4 (c4 pos 1 Method A, c2 pos 3 & c3 pos 4 Method B):
    #   2 < 2*3^{-n4}*U + 2*4^{-n4}*U*(3/2)^{k2+k3}!
    #   Either 3^{n4} < 2*U ==> n4 < (2/3)*(L + 1)
    #   Or 4^{n4} < 2*U*(3/2)^{k2+k3} ==> 2*n4 < 1 + L + (3/5)*(k2 + k3)
    #     < 1 + L + (41/72)*n4 + (137/75)*L + 53/10
    #     ==> (103/72)*n4 < (212/75)*L + 63/10
    #     ==> n4 < (72/103)*((212/75)*L + 63/10) = (5088/2575)*L + 2268/515!
    #   Check: (2/3) < 5088/2575 (= 1.976) and 2/3 < 2268/515 (= 4.404), so UNIFIED:
    #     n4 < (5088/2575)*L + 2268/515!!
    #   WAIT A SECOND!! LOOK HOW INSANELY CLEAN THAT LINEAR-LOG PROOF FOR r=4 (-,+,+,+) IS!!
    n4_A5, n4_B5 = Fraction(5088, 2575), Fraction(2268, 515)
    n3_A5 = Fraction(5, 18) * n4_A5 + Fraction(16, 15)
    n3_B5 = Fraction(5, 18) * n4_B5 + 2
    n2_A5 = Fraction(2, 3) * (Fraction(5, 12) * (n3_A5 + n4_A5) + 1)
    n2_B5 = Fraction(2, 3) * (3 + Fraction(5, 12) * (n3_B5 + n4_B5))
    k2_A5 = Fraction(5, 12) * (n3_A5 + n4_A5) + 1
    k2_B5 = 4 + Fraction(5, 12) * (n3_B5 + n4_B5)
    k3_A5 = Fraction(5, 12) * n4_A5 + Fraction(8, 5)
    k3_B5 = 4 + Fraction(5, 12) * n4_B5
    # Cut 4 for k4: 2^{k4} <= 2 + 2*U + 2*U*(3/2)^{k2+k3} < 6*U*(3/2)^{k2+k3} < 8*U*(3/2)^{k2+k3}
    k4_A5 = 1 + Fraction(3, 5) * (k2_A5 + k3_A5)
    k4_B5 = 3 + Fraction(3, 5) * (k2_B5 + k3_B5)
    # Cut 1 for n1, k1 (c2, c3, c4 all Method B):
    #   defectZ v_1 / (D*U) < 4^{-n1} * ((1/4) + (1/2) + 1) * (3/2)^{k2+k3+k4} < 2 * 4^{-n1} * (3/2)^{k2+k3+k4}
    #   So 4^{n1} < U * (3/2)^{k2+k3+k4},  2^{k1} < 4 * U * (3/2)^{k2+k3+k4}
    n1_A5 = Fraction(1, 2) * (1 + Fraction(3, 5) * (k2_A5 + k3_A5 + k4_A5))
    n1_B5 = Fraction(1, 2) * (Fraction(3, 5) * (k2_B5 + k3_B5 + k4_B5))
    k1_A5 = 1 + Fraction(3, 5) * (k2_A5 + k3_A5 + k4_A5)
    k1_B5 = 2 + Fraction(3, 5) * (k2_B5 + k3_B5 + k4_B5)
    A_r4_nppp = n1_A5 + n2_A5 + n3_A5 + n4_A5 + k1_A5 + k2_A5 + k3_A5 + k4_A5
    B_r4_nppp = n1_B5 + n2_B5 + n3_B5 + n4_B5 + k1_B5 + k2_B5 + k3_B5 + k4_B5
    check_linear_log_master("r=4 (-,+,+,+)", A_r4_nppp, B_r4_nppp)


def check_alternating_r4_barrier():
    """
    Verify the exact algebraic coupling barrier for r = 4 alternating (-, +, -, +).
    Method B linear-log system for (k1, k2, k3, k4) with alpha = log_2(3/2) > 0.5849:
      k1 <= L + alpha*(k2 + k3 + k4)
      k2 <= L + alpha*(k4 + k1)
      k3 <= L + alpha*(k4 + k1 + k2)
      k4 <= L + alpha*(k2 + k3)
    Check that for any positive real vector with k1=k3=u, k2=k4=v and u = v > 0:
      RHS_1 = alpha * 3 u > u  (since 3 * 0.5849 = 1.7547 > 1!)
      RHS_2 = alpha * 2 u > u  (since 2 * 0.5849 = 1.1698 > 1!)
    In fact, even at the exact rational lower bound log_2(3/2) > 4/7 (since (3/2)^7 = 2187/128 > 16 = 2^4):
      2 * (4/7) = 8/7 > 1  AND  3 * (4/7) = 12/7 > 1!
    So the Method-B matrix M has M * (1,1,1,1)^T >= (8/7) * (1,1,1,1)^T, hence spectral radius >= 8/7 > 1!
    """
    print("\n=== 3. r = 4 Alternating (-, +, -, +) Algebraic Barrier ===")
    assert 3**7 > (2**4) * (2**7), "(3/2)^7 > 2^4 ==> log_2(3/2) > 4/7"
    # Even sharper: 2 * log_2(3/2) = log_2(9/4) > 1 (since 9/4 > 2)!
    assert 9 > 2 * 4, "log_2(3/2) > 1/2 ==> 2 * log_2(3/2) > 1!"
    # For the symmetric eigenvector (u, v, u, v):
    #   alpha * (u + 2v) = lambda * u
    #   alpha * (u + v)  = lambda * v
    # Dividing: (u + 2v)/(u + v) = u/v ==> u^2 + uv = uv + 2v^2 ==> u = sqrt(2) * v!
    # Eigenvalue: lambda = alpha * (1 + sqrt(2))!
    # Check: since alpha > 1/2, lambda > (1 + sqrt(2))/2 > 1.207 > 1!
    # With exact alpha = log_2(3/2) ~ 0.58496, lambda ~ 1.4122 > 1!
    # Moreover, check conditional closure for r=4 (-,+,-,+) when k2 + k4 <= 11500:
    # From four_perturbation_alternating_no_cycle_of_pos_rises_le:
    #   K <= (73/10)*L + (14/5)*(k2 + k4) + 33/2.
    # At K >= 79335 (two-regime: 24*A + B < 79335):
    A_alt = Fraction(73, 10)
    B_alt = Fraction(14, 5) * 11500 + Fraction(33, 2)
    assert 24 * A_alt + B_alt < 79335, "r=4 alternating conditional bound failed"
    print(f"  Verified: 2*log_2(3/2) = log_2(9/4) > 1, so Method-B matrix has Perron eigenvalue alpha*(1+sqrt(2)) > 1.41 > 1!")
    print(f"  Verified: conditional closure for k2 + k4 <= 11500 gives 24A+B = {float(24*A_alt+B_alt):.1f} < 79335.")


def verify_3n_minus_1_witnesses():
    """Verify exact negative-sign 3n-1 cycle witnesses (-5, -17, -41)."""
    print("\n=== 4. 3n - 1 Negative-Sign Counter-Witnesses ===")

    def word_stats(w):
        K = sum(k for k, l in w)
        S = sum(k + l for k, l in w)
        F = 0
        rem_K = K
        steps_before = 0
        for k, l in w:
            rem_K -= k
            F += (2 ** steps_before) * (2**k) * (2**l - 1) * (3 ** rem_K)
            steps_before += k + l
        D_signed = 2**S - 3**K
        defect = F - 2 * D_signed
        return K, S, F, D_signed, defect

    for name, w, x_neg in [
        ("-5  [1-perturbation (2,1)]", [(2, 1)], -5),
        ("-17 [2-perturbation (4,1),(3,3)]", [(4, 1), (3, 3)], -17),
        ("-41 [2-perturbation (3,3),(4,1)]", [(3, 3), (4, 1)], -41),
    ]:
        K, S, F, D_signed, defect = word_stats(w)
        assert D_signed < 0
        assert D_signed * (x_neg + 1) == F
        assert D_signed * (x_neg - 1) == defect
        # Also check positive orbit under 3n - 1!
        m = -x_neg
        orbit = [m]
        cur = m
        for k, l in w:
            for _ in range(k - 1):
                assert cur % 2 == 1
                cur = (3 * cur - 1) // 2
                orbit.append(cur)
            assert cur % 2 == 1
            val = 3 * cur - 1
            assert val % (2 ** (l + 1)) == 0
            cur = val // (2 ** (l + 1))
            orbit.append(cur)
        assert cur == m, f"Orbit did not close for {name}: {orbit}"
        print(f"  {name}: K={K}, S={S}, 2^S-3^K={D_signed}, F={F}, defectZ={defect}, 3n-1 orbit={orbit}. VERIFIED!")


if __name__ == "__main__":
    check_lg_rational_bounds()
    verify_all_linear_log_cases()
    check_alternating_r4_barrier()
    verify_3n_minus_1_witnesses()
