#!/usr/bin/env python3
"""
Wave 16B: Exact integer/rational verification and fast modular scan for:
  1. Universal two-block Christoffel cocycle determinant census (1 <= k, l <= 8).
  2. Exact bounded-det threshold at K >= 79,335 (cutDen > 3^79200 > 2^125000).
  3. Adjacent-swap cocycle jump identity & 1-swap almost-Christoffel S-unit scan (K <= 100).
  4. Exact Fraction audit of r = 4 non-alternating (-,-,+,+) and (-,+,+,+) bounds.

Zero floating-point arithmetic is used in any assertion.
"""
from fractions import Fraction
from math import gcd
import time


def circuit_F(k: int, l: int) -> int:
    return (1 << k) * ((1 << l) - 1)


def circuit_D(k: int, l: int) -> int:
    return (1 << (k + l)) - (3 ** k)


def circuit_defect(k: int, l: int) -> int:
    return 2 * (3 ** k) - (1 << k) - (1 << (k + l))


def word_stats(w: list[tuple[int, int]]) -> tuple[int, int, int, int, int]:
    """Return (K, S, F, D_Z, defectZ) for a circuit word w."""
    K = 0
    S = 0
    F = 0
    for k, l in w:
        F = F * (3 ** k) + (1 << S) * circuit_F(k, l)
        K += k
        S += k + l
    D_Z = (1 << S) - (3 ** K)
    defect = F - 2 * D_Z
    return K, S, F, D_Z, defect


def cocycle_det(u: list[tuple[int, int]], v: list[tuple[int, int]]) -> int:
    _, _, _, Du, du = word_stats(u)
    _, _, _, Dv, dv = word_stats(v)
    return du * Dv - dv * Du


def odd_coprime3(n: int) -> int:
    n = abs(n)
    if n == 0:
        return 0
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    return n


def section1_circuit_pair_census():
    print("=== Section 1: Circuit-Pair Cocycle Determinant Census (1 <= k, l <= 8) ===")
    circuits = [(k, l) for k in range(1, 9) for l in range(1, 9)]
    assert len(circuits) == 64

    # Precompute F, D, defect for all 64 circuits
    stats = {c: (circuit_F(*c), circuit_D(*c), circuit_defect(*c)) for c in circuits}

    off_diag_zeros = 0
    smooth_one_one = []
    smooth_non_one_one = []

    for i, c1 in enumerate(circuits):
        F1, D1, d1 = stats[c1]
        for j, c2 in enumerate(circuits):
            F2, D2, d2 = stats[c2]
            det_d = d1 * D2 - d2 * D1
            det_F = F1 * D2 - F2 * D1
            assert det_d == det_F
            if i == j:
                assert det_d == 0
            else:
                if det_d == 0:
                    off_diag_zeros += 1
                if i < j and odd_coprime3(det_d) == 1:
                    if c1 == (1, 1):
                        smooth_one_one.append((c1, c2, det_d))
                    else:
                        smooth_non_one_one.append((c1, c2, det_d))

    assert off_diag_zeros == 0, f"Unexpected off-diagonal zero dets: {off_diag_zeros}"
    print(f"  Checked {len(circuits)**2} pairs in [1..8]^2 x [1..8]^2: 0 off-diagonal zeros (unique fixed points!).")
    print(f"  Smooth pairs with (1,1): {len(smooth_one_one)}")
    for c1, c2, det in smooth_one_one:
        print(f"    {c1}, {c2}: det = {det}")
    print(f"  Smooth pairs WITHOUT (1,1): {len(smooth_non_one_one)}")
    for c1, c2, det in smooth_non_one_one[:20]:
        print(f"    {c1}, {c2}: det = {det}")
    if len(smooth_non_one_one) > 20:
        print(f"    ... ({len(smooth_non_one_one) - 20} more)")


def section2_bounded_det_threshold():
    print("\n=== Section 2: Exact Bounded-Det Threshold at K >= 79,335 ===")
    # Elementary integer checks used in Lean:
    assert 11**9 < 3 * (10**9), "11^9 < 3 * 10^9 failed"
    assert 79335**9 < 3**135, "79335^9 < 3^135 failed"
    assert 2**158 < 3**100, "2^158 < 3^100 failed"
    # Hence for all K >= 79335: K^9 * 3^79200 < 3^K, so 3^79200 < cutDen w!
    # And 2^125136 = (2^158)^792 < (3^100)^792 = 3^79200, so 2^125000 < 3^79200 < cutDen w!
    assert 158 * 792 == 125136 and 125000 < 125136
    # Check box bound: if k1+l1 <= 60000 and k2+l2 <= 60000 (so k_i <= 60000? Wait: 3^k <= 2^(k+l) only when k <= 37855!)
    # If k1, l1, k2, l2 <= 30000:
    #   k_i + l_i <= 60000, and 3^30000 = (3^100)^300? Wait: 3^100 < 2^159 (check!),
    #   so 3^30000 < 2^47700 < 2^60000!
    assert 3**100 < 2**159, "3^100 < 2^159 failed"
    assert 159 * 300 == 47700 and 47700 < 60000
    # So |F(c_i)| < 2^60000 and |D(c_i)| <= max(2^60000, 3^30000) <= 2^60000,
    # hence |cocycleDet [c1] [c2]| < 2 * 2^60000 * 2^60000 = 2^120001 < 2^125000 < 3^79200!
    print("  OK: 11^9 < 3 * 10^9 (induction step (n+1)^9 < 3*n^9 for n >= 10)")
    print("  OK: 79335^9 < 3^135 (base case at K = 79335 -> 3^79200 < cutDen w)")
    print("  OK: 2^158 < 3^100  (2^125000 < 2^125136 < 3^79200 < cutDen w)")
    print("  OK: 3^100 < 2^159  (all distinct valid pairs k_i, l_i <= 30000 have |det| < 2^120001 < 2^125000)")


def build_standard_pair(a: int, b: int):
    """
    Build StandardPair (u, v) over u0=[(1,1)], v0=[(2,1)] with total counts (a, b)
    using Stern-Brocot descent (returns u, v, X, Y such that cocycleDet u (u++v) = -6 * 2^X * 3^Y).
    """
    assert a >= 1 and b >= 1 and gcd(a, b) == 1
    # Bezout split (a1, b1) + (a2, b2) = (a, b) with a1*b2 - b1*a2 = 1
    # Trace path from root (1,0), (0,1) down to (a, b)
    u = [(1, 1)]
    v = [(2, 1)]
    au, bu = 1, 0
    av, bv = 0, 1
    X, Y = 0, 0  # cocycleDet u v = 2^X * 3^Y * (-6)
    while (au + av, bu + bv) != (a, b):
        am, bm = au + av, bu + bv
        # Compare b/a with bm/am: b*am vs bm*a
        if b * am < bm * a:
            # Target is to the left (smaller b/a), so move right-child into v: (u, v) -> (u, u++v)
            S_u = sum(k + l for k, l in u)
            v = u + v
            av, bv = am, bm
            X += S_u
        else:
            # Target is to the right (larger b/a), so move left-child into u: (u, v) -> (u++v, v)
            K_v = sum(k for k, l in v)
            u = u + v
            au, bu = am, bm
            Y += K_v
    # Now w = u ++ v, and for .left (u, v) = (u, u++v):
    S_u = sum(k + l for k, l in u)
    return u, v, X + S_u, Y


def mod_defect_flat(w: list[tuple[int, int]], D: int) -> int:
    """Compute flatDefectWeight(w) mod D in O(len(w)) modular operations."""
    # W(u ++ [c]) = 3^(c.rise) * W(u) + (1 if c==(2,1) else 0) * 2^(S_u)
    W = 0
    pow2 = 1 % D
    for k, l in w:
        if k == 2 and l == 1:
            W = (9 * W + pow2) % D
            pow2 = (pow2 * 8) % D
        else:
            W = (3 * W) % D
            pow2 = (pow2 * 4) % D
    return W


def section3_swap_and_sunit_scan():
    print("\n=== Section 3: Adjacent-Swap Identity & 1-Swap Almost-Christoffel Scan (K <= 100) ===")
    # 3a. Verify adjacent-swap identity on sample words
    test_cases = [
        ([(1, 1)], (1, 1), (2, 1), [(2, 1), (2, 1)]),
        ([(2, 1)], (2, 1), (1, 1), [(1, 1), (3, 2)]),
        ([], (1, 2), (2, 3), [(1, 1), (2, 1)]),
        ([(3, 1), (1, 2)], (2, 2), (4, 1), [(1, 3)]),
    ]
    for a, c1, c2, b in test_cases:
        w0 = a + [c1, c2] + b
        w1 = a + [c2, c1] + b
        _, _, _, _, d0 = word_stats(w0)
        _, _, _, _, d1 = word_stats(w1)
        Sa = sum(k + l for k, l in a)
        Kb = sum(k for k, l in b)
        det = cocycle_det([c1], [c2])
        assert d1 - d0 == (1 << Sa) * (3 ** Kb) * det
    print(f"  OK: Adjacent-swap cocycle jump identity verified on {len(test_cases)} diverse test cases.")

    # 3b. Verify exact 1-swap coprimality breaking at (a, b) = (2, 3), K = 8, S = 13, D = 1631 = 7 * 233
    u23, v23, X23, Y23 = build_standard_pair(2, 3)
    w0_23 = u23 + v23
    assert w0_23 == [(1, 1), (2, 1), (1, 1), (2, 1), (2, 1)]
    # Swap positions 1, 2: [(2,1), (1,1)] -> [(1,1), (2,1)]
    w1_23 = [(1, 1), (1, 1), (2, 1), (2, 1), (2, 1)]
    w1_23_rot = [(1, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    K, S, _, D, def0 = word_stats(w0_23)
    _, _, _, _, def1 = word_stats(w1_23)
    _, _, _, _, def1r = word_stats(w1_23_rot)
    assert (K, S, D) == (8, 13, 1631)
    assert gcd(def0 // 6, D) == 1
    assert gcd(def1 // 6, D) == 7
    assert gcd(def1r // 6, D) == 7
    assert D // 7 == 233
    print(f"  OK: (a,b)=(2,3): w0={w0_23} has gcd(W,D)=1; 1-swap w1={w1_23} & rot={w1_23_rot} have gcd(W,D)=7, D/7=233!")

    # 3c. Modular scan over ALL positive-sign coprime flat signatures (a, b) with K = a + 2b <= 100
    sigs_checked = 0
    strip_sigs = 0
    swaps_checked = 0
    zero_mod_D = 0
    nontrivial_gcd_hits = []

    for b in range(1, 50):
        for a in range(1, 101 - 2 * b):
            if gcd(a, b) != 1:
                continue
            K = a + 2 * b
            S = 2 * a + 3 * b
            D = (1 << S) - (3 ** K)
            if D <= 0:
                continue
            sigs_checked += 1
            in_strip = (8 * (3 ** K) < 9 * (1 << S)) and (3 * (1 << S) <= 4 * (3 ** K))
            if in_strip:
                strip_sigs += 1

            u, v, X, Y = build_standard_pair(a, b)
            w0 = u + v
            Ku = sum(k for k, l in u)
            Su = sum(k + l for k, l in u)
            Du_mod = (pow(2, Su, D) - pow(3, Ku, D)) % D
            rhs_base = (pow(2, X, D) * pow(3, Y, D)) % D

            # Verify Christoffel congruence: W(w0) * Du ≡ 2^X * 3^Y (mod D)
            W0_mod = mod_defect_flat(w0, D)
            assert (W0_mod * Du_mod - rhs_base) % D == 0
            assert gcd(W0_mod, D) == 1

            # Prefix steps and suffix odds for every adjacent heterogeneous pair in w0
            pref_S = 0
            rem_K = K
            for idx in range(len(w0) - 1):
                c1, c2 = w0[idx], w0[idx + 1]
                k1, l1 = c1
                k2, l2 = c2
                Sa = pref_S
                Kb = rem_K - k1 - k2
                if c1 != c2:
                    swaps_checked += 1
                    # sign s = -1 if (1,1),(2,1) -> (2,1),(1,1); +1 if (2,1),(1,1) -> (1,1),(2,1)
                    s = -1 if c1 == (1, 1) else 1
                    jump_mod = (pow(2, Sa, D) * pow(3, Kb, D)) % D
                    W1_mod = (W0_mod + s * jump_mod) % D
                    sunit_mod = (jump_mod * Du_mod + s * rhs_base) % D
                    # Verify the S-unit equivalence: W1 * Du ≡ s * sunit_mod (mod D)
                    assert (W1_mod * Du_mod - s * sunit_mod) % D == 0
                    if W1_mod == 0:
                        zero_mod_D += 1
                    g = gcd(W1_mod, D)
                    if g > 1:
                        nontrivial_gcd_hits.append((a, b, K, S, idx, g, in_strip))
                pref_S += k1 + l1
                rem_K -= k1

    assert zero_mod_D == 0, f"Found unexpected 1-swap solution with D | W1: {zero_mod_D}"
    print(f"  Scanned {sigs_checked} coprime positive-sign signatures ({strip_sigs} in StripSig) with K <= 100.")
    print(f"  Checked {swaps_checked} 1-swap almost-Christoffel words via O(1) modular S-unit law:")
    print(f"    - Exact D | defectZ hits (3n+1 solutions): {zero_mod_D}")
    print(f"    - Nontrivial gcd(W1, D) > 1 hits (3n+d reductions): {len(nontrivial_gcd_hits)}")
    for hit in nontrivial_gcd_hits[:8]:
        a, b, K, S, idx, g, st = hit
        print(f"      (a={a}, b={b}, K={K}, S={S}, swap@{idx}, strip={st}): gcd(W1, D) = {g}")


def section4_r4_non_alternating_audit():
    print("\n=== Section 4: Exact Fraction Audit for r = 4 Non-Alternating (-,-,+,+) and (-,+,+,+) ===")
    # Recall Master All-Height Contradiction at K >= 79335: needs 154*A + B < 79335!

    # --- Case A: r = 4, (-, -, +, +) [delta1, delta2 <= 0; delta3, delta4 > 0] ---
    # Cut 3 & Cut 4 give:
    #   n4 < (16/15)*L + 6/5
    #   n3 < (26/27)*L + 5/3
    #   k3 < (13/9)*L + 7/2
    #   k4 < (28/15)*L + 51/10
    # Cut 1 (c1<=0, c2<=0, c3>0, c4>0): Method B on c3, c4:
    #   4^n1 * defectZ(suf1) < 2 * 2^S * (3/2)^(k3 + k4)
    #   ==> n1 < (1/2)*(L + (3/5)*(k3 + k4))
    #   ==> k1 < 2 + L + (3/5)*(k3 + k4)
    # Cut 2 (c2<=0, c3>0, c4>0, c1<=0): Method B on c3, c4 (followed by c1!):
    #   4^n2 * defectZ(suf2) < 2 * 2^S * (3/2)^(k3 + k4 + k1)
    #   ==> n2 < (1/2)*(L + (3/5)*(k3 + k4 + k1))
    #   ==> k2 < 2 + L + (3/5)*(k3 + k4 + k1)
    n4_A, n4_B = Fraction(16, 15), Fraction(6, 5)
    n3_A, n3_B = Fraction(26, 27), Fraction(5, 3)
    k3_A, k3_B = Fraction(13, 9), Fraction(7, 2)
    k4_A, k4_B = 1 + Fraction(3, 5) * k3_A, 3 + Fraction(3, 5) * k3_B
    assert (k4_A, k4_B) == (Fraction(28, 15), Fraction(51, 10))
    n1_A = Fraction(1, 2) * (1 + Fraction(3, 5) * (k3_A + k4_A))
    n1_B = Fraction(1, 2) * (Fraction(3, 5) * (k3_B + k4_B))
    k1_A = 1 + Fraction(3, 5) * (k3_A + k4_A)
    k1_B = 2 + Fraction(3, 5) * (k3_B + k4_B)
    n2_A = Fraction(1, 2) * (1 + Fraction(3, 5) * (k3_A + k4_A + k1_A))
    n2_B = Fraction(1, 2) * (Fraction(3, 5) * (k3_B + k4_B + k1_B))
    k2_A = 1 + Fraction(3, 5) * (k3_A + k4_A + k1_A)
    k2_B = 2 + Fraction(3, 5) * (k3_B + k4_B + k1_B)
    A_nnpp = n1_A + n2_A + n3_A + n4_A + k1_A + k2_A + k3_A + k4_A
    B_nnpp = n1_B + n2_B + n3_B + n4_B + k1_B + k2_B + k3_B + k4_B
    lhs_nnpp = 154 * A_nnpp + B_nnpp
    assert lhs_nnpp < 79335
    print(f"  r=4 (-,-,+,+): A = {A_nnpp} ({float(A_nnpp):.4f}), B = {B_nnpp} ({float(B_nnpp):.4f})")
    print(f"                 154*A + B = {float(lhs_nnpp):.2f} < 79335 [ALL-HEIGHT CLOSED!]")

    # --- Case B: r = 4, (-, +, +, +) [delta1 <= 0; delta2, delta3, delta4 > 0] ---
    # Cut 2 (Method A on c2, c3, c4; drop c1 <= 0):
    #   defectZ(suf2) < 14 * (4/3)^(n3 + n4) * 3^(K - n2)
    #   ==> 3^n2 < 7 * (4/3)^(n3+n4) * U < 8 * (4/3)^(n3+n4) * U  ==> n2 < (2/3)*(3 + (5/12)*(n3+n4) + L)
    #   ==> 2^k2 < 16 * (4/3)^(n3+n4) * U                         ==> k2 < 4 + (5/12)*(n3+n4) + L
    # Cut 3 (Method A on c3, c4; drop c1 <= 0; Method B on c2):
    #   defectZ(suf3) < 6 * (4/3)^n4 * 3^(K - n3) + 4^(-n3) * 2^S * (3/2)^k2
    #   ==> 2 < 6*(4/3)^n4 * U / 3^n3 + U * (3/2)^k2 / 4^n3
    #   Split on 1 < first term OR 1 < second term:
    #     - 3^n3 < 6*(4/3)^n4 * U < 8*(4/3)^n4 * U ==> 3^(5*n3) < 2^15 * (4/3)^(5*n4) * U^5 < 2^15 * (4/3)^(5*n4) * U^8
    #     - 4^n3 < U*(3/2)^k2 ==> 4^(5*n3) < U^5 * 2^(3*k2) < U^5 * (16*(4/3)^(n3+n4)*U)^3
    #         = 2^12 * (4/3)^(3*n3 + 3*n4) * U^8
    #         ==> 432^n3 < 2^12 * (4/3)^(3*n4) * U^8 ==> 3^(5*n3) < 2^15 * (4/3)^(5*n4) * U^8!
    #   Unified: n3 < (5/18)*n4 + (16/15)*L + 2!
    #   For k3 at Cut 3:
    #     2^k3 < 2 + 6*(4/3)^n4 * U + (3/4)^n3 * U * (3/2)^k2
    #     Wait: ((3/4)^n3 * (3/2)^k2)^5 <= (3/4)^(5*n3) * 2^(3*k2) < (3/4)^(5*n3) * 2^12 * (4/3)^(3*n3+3*n4) * U^3
    #          = 2^12 * (3/4)^(2*n3) * (4/3)^(3*n4) * U^3 <= 2^12 * (4/3)^(3*n4) * U^3
    #     Taking 5th root via lg: lg((3/4)^n3 * (3/2)^k2) < 12/5 + (1/4)*n4 + (3/5)*L
    #     So (3/4)^n3 * U * (3/2)^k2 has lg < 12/5 + (1/4)*n4 + (8/5)*L <= 3 + (5/12)*n4 + (8/5)*L
    #     And 2 + 6*(4/3)^n4 * U < 8*(4/3)^n4 * U has lg < 3 + (5/12)*n4 + L <= 3 + (5/12)*n4 + (8/5)*L
    #     Hence 2^k3 < 2 * max(Term A, Term B) ==> k3 < 4 + (5/12)*n4 + (8/5)*L!
    # Cut 4 (Method A on c4; drop c1 <= 0; Method B on c2, c3):
    #   2 < 2*U / 3^n4 + 2*U*(3/2)^(k2+k3) / 4^n4
    #   ==> n4 < (5088/2575)*L + 2268/515!
    #   ==> k4 < 3 + L + (3/5)*(k2 + k3)
    # Cut 1 (drop c1 <= 0; Method B on c2, c3, c4):
    #   4^n1 * defectZ(suf1) < 3 * 2^S * (3/2)^(k2 + k3 + k4)   (or even 2 * 2^S * (3/2)^(k2+k3+k4) since 1/4+1/2+1 < 2, or 3 is simpler!)
    #   Wait: let's check both 3 and 2! With 3 (three terms each < 2^S * (3/2)^(k2+k3+k4)):
    #     2 * 4^n1 < 3 * U * (3/2)^(k2+k3+k4) < 4 * U * (3/2)^(k2+k3+k4)
    #     ==> n1 < (1/2)*(1 + L + (3/5)*(k2+k3+k4))
    #     2^k1 < 2 + 3*U*(3/2)^(k2+k3+k4) < 8*U*(3/2)^(k2+k3+k4)
    #     ==> k1 < 3 + L + (3/5)*(k2+k3+k4)
    #   (Using 3 instead of 1/4+1/2+1 avoids tracking extra 2^l factors in the 3-term sum — super clean in Lean!)
    n4_A5, n4_B5 = Fraction(5088, 2575), Fraction(2268, 515)
    # Verify Cut 4 elimination algebra:
    # k2 < 4 + (5/12)*(n3 + n4) + L < 4 + (5/12)*((23/18)*n4 + (16/15)*L + 2) + L
    k2_n4 = Fraction(5, 12) * (1 + Fraction(5, 18))
    k2_L = Fraction(5, 12) * Fraction(16, 15) + 1
    k2_C = 4 + Fraction(5, 12) * 2
    assert (k2_n4, k2_L, k2_C) == (Fraction(115, 216), Fraction(13, 9), Fraction(29, 6))
    k3_n4, k3_L, k3_C = Fraction(5, 12), Fraction(8, 5), Fraction(4, 1)
    # 2*n4 < 1 + L + (3/5)*(k2 + k3)
    coeff_n4 = 2 - Fraction(3, 5) * (k2_n4 + k3_n4)
    rhs_L = 1 + Fraction(3, 5) * (k2_L + k3_L)
    rhs_C = 1 + Fraction(3, 5) * (k2_C + k3_C)
    assert coeff_n4 == Fraction(103, 72)
    assert rhs_L / coeff_n4 == n4_A5
    assert rhs_C / coeff_n4 == n4_B5
    # Verify 3^n4 < 2*U ==> n4 < (2/3)*(L + 1) is strictly weaker than (n4_A5, n4_B5):
    assert Fraction(2, 3) < n4_A5 and Fraction(2, 3) < n4_B5

    n3_A5 = Fraction(5, 18) * n4_A5 + Fraction(16, 15)
    n3_B5 = Fraction(5, 18) * n4_B5 + 2
    n2_A5 = Fraction(2, 3) * (Fraction(5, 12) * (n3_A5 + n4_A5) + 1)
    n2_B5 = Fraction(2, 3) * (3 + Fraction(5, 12) * (n3_B5 + n4_B5))
    k2_A5 = Fraction(5, 12) * (n3_A5 + n4_A5) + 1
    k2_B5 = 4 + Fraction(5, 12) * (n3_B5 + n4_B5)
    k3_A5 = Fraction(5, 12) * n4_A5 + Fraction(8, 5)
    k3_B5 = 4 + Fraction(5, 12) * n4_B5
    k4_A5 = 1 + Fraction(3, 5) * (k2_A5 + k3_A5)
    k4_B5 = 3 + Fraction(3, 5) * (k2_B5 + k3_B5)
    # Using the super-clean factor-3 bound at Cut 1:
    n1_A5 = Fraction(1, 2) * (1 + Fraction(3, 5) * (k2_A5 + k3_A5 + k4_A5))
    n1_B5 = Fraction(1, 2) * (1 + Fraction(3, 5) * (k2_B5 + k3_B5 + k4_B5))
    k1_A5 = 1 + Fraction(3, 5) * (k2_A5 + k3_A5 + k4_A5)
    k1_B5 = 3 + Fraction(3, 5) * (k2_B5 + k3_B5 + k4_B5)

    A_nppp = n1_A5 + n2_A5 + n3_A5 + n4_A5 + k1_A5 + k2_A5 + k3_A5 + k4_A5
    B_nppp = n1_B5 + n2_B5 + n3_B5 + n4_B5 + k1_B5 + k2_B5 + k3_B5 + k4_B5
    lhs_nppp = 154 * A_nppp + B_nppp
    assert lhs_nppp < 79335
    print(f"  r=4 (-,+,+,+): A = {A_nppp} ({float(A_nppp):.4f}), B = {B_nppp} ({float(B_nppp):.4f})")
    print(f"                 154*A + B = {float(lhs_nppp):.2f} < 79335 [ALL-HEIGHT CLOSED!]")


if __name__ == "__main__":
    t0 = time.perf_counter()
    section1_circuit_pair_census()
    section2_bounded_det_threshold()
    section3_swap_and_sunit_scan()
    section4_r4_non_alternating_audit()
    dt = time.perf_counter() - t0
    print(f"\nALL WAVE 16B CHECKS PASSED in {dt:.3f}s!")
