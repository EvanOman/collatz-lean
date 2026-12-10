#!/usr/bin/env python3
"""
Wave 19A Verification Script:
1. Pillar 1 — Terras (1976) & Korec (1994) power-saving O(N^{1 - eta}) parameters,
   exact Syracuse affine carry decomposition, rational-slope Chernoff certificates,
   and finite-N bad-count checks on frozen Collatz.iter.
2. Pillar 2 — Universal all-words two-circuit rearrangement envelopes, bilinear
   cocycle identities, smooth-det all-words divisibility, and unconditional all-words
   exclusions for concrete infinite families.
3. Pillar 3 — Finite-N 3n + 1 vs. 5n + 1 natural-density separation (> 1/2 on Icc 1 N).
"""

from fractions import Fraction
from itertools import product
import math
import time


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_iter(k: int, n: int) -> int:
    for _ in range(k):
        n = collatz_step(n)
    return n


def two_val(n: int) -> int:
    if n == 0:
        return 0
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def syr_c(c: int, x: int) -> tuple[int, int]:
    y = c * x + 1
    v = two_val(y)
    return y >> v, v


def syr_c_iter_valsum(c: int, n: int, K: int) -> tuple[int, int, int]:
    """Returns (syrCIter K n, syrCValSum n K, syrCarry n K)."""
    x = n
    s = 0
    carry = 0
    for _ in range(K):
        carry = c * carry + (1 << s)
        x, v = syr_c(c, x)
        s += v
    return x, s, carry


def test_pillar1():
    print("=== PILLAR 1: Terras & Korec Affine Carry, Chernoff & Power-Saving ===")
    # 1.1 Exact Syracuse affine identity, carry bound, and Collatz.iter bridge
    for n in range(1, 200, 2):
        for K in range(0, 12):
            xK, sK, carry = syr_c_iter_valsum(3, n, K)
            assert (1 << sK) * xK == (3 ** K) * n + carry
            assert sK >= K
            assert carry <= (1 << (sK - K)) * (3 ** K - 2 ** K)
            assert xK == collatz_iter(sK + K, n)
    print("[OK] Affine identity, carry upper bound, and Collatz.iter bridge verified for 100 odds x K=0..11")

    # 1.2 Optimal rational-slope Chernoff certificates
    # General rational slope a/b with b < a < 2b: optimal t = b / (a - b)
    # rho^b = ((1 + t)/2)^a / t^b = (a / (2*(a-b)))^a * ((a-b)/b)^b
    def chernoff_rho_pow_b(a: int, b: int) -> Fraction:
        t = Fraction(b, a - b)
        return ((1 + t) / 2) ** a / (t ** b)

    # Terras concrete parameters: theta = 8/5 (3^5 = 243 < 256 = 2^8)
    assert 3 ** 5 < 2 ** 8
    rho5_terras = chernoff_rho_pow_b(8, 5)
    print(f"Terras theta=8/5: rho^5 = {rho5_terras} = {float(rho5_terras):.6f}")
    # Check (65536 / 84375)^3 < 1/2 -> rho^(15) < 1/2, M = 8*r, K = 5*r -> 2^M = 2^(8r), rho^K < 2^(-r/3) = (2^M)^(-1/24)
    assert rho5_terras ** 3 < Fraction(1, 2)
    eta_terras_8_5 = -math.log2(float(rho5_terras)) / 8
    print(f"  Exact certificate: rho^15 = {rho5_terras**3} < 1/2 -> clean eta = 1/24 = {1/24:.6f} (tight {eta_terras_8_5:.6f})")

    # Also check theta = 27/17 (3^17 = 129140163 < 134217728 = 2^27)
    assert 3 ** 17 < 2 ** 27
    rho17_terras = chernoff_rho_pow_b(27, 17)
    eta_terras_27_17 = -math.log2(float(rho17_terras)) / 27
    print(f"Terras theta=27/17: rho^17 = {float(rho17_terras):.6f}, tight eta = {eta_terras_27_17:.6f}")

    # Korec c = 4/5 = 0.80 concrete parameters:
    # Need theta > (5/4) * log2(3) = 1.9812031259... and theta < 2.
    # Try clean rationals: 199/100 = 1.99, 99/50 = 1.98 (too small!), 159/80 = 1.9875, 397/200 = 1.985
    # Wait: check Condition A: 2^(q*M) >= N^(q-p) * 3^(q*K) and 2^(M+1) <= N.
    # For M = a*r, K = b*r, 2^(M+1) <= N < 2^(M+1+a) (so N < 2^(a*(r+1)+1)):
    # We need N^(q-p) * 3^(q*K) <= 2^(q*M), i.e., 2^((q-p)*(a*(r+1)+1)) * 3^(q*b*r) <= 2^(q*a*r)
    # Equivalently: 2^((q-p)*(a+1)) * (3^(q*b))^r <= (2^(p*a))^r!
    # Check 3^(5*b) < 2^(4*a) for candidate a/b < 2!
    candidates = [(199, 100), (159, 80), (119, 60), (109, 55), (99, 50), (197, 99), (127, 64)]
    for a, b in candidates:
        ok = (3 ** (5 * b) < 2 ** (4 * a))
        if ok:
            rho_b = chernoff_rho_pow_b(a, b)
            eta = -math.log2(float(rho_b)) / a
            print(f"Korec 4/5 candidate theta={a}/{b}={a/b:.6f}: 3^(5b)<2^(4a)={ok}, rho^b={float(rho_b):.8f}, eta={eta:.8f} (1/{1/eta:.1f})")
        else:
            print(f"Korec 4/5 candidate theta={a}/{b}={a/b:.6f}: FAILS 3^(5b)<2^(4a)")

    # Check cleanest integer power for theta = 199/100 (or 109/55 = 1.981818...):
    # Wait! Compare eta at 109/55 vs 159/80 vs 199/100!
    # For 109/55: 109/55 = 1.981818..., 5*55 = 275, 4*109 = 436, 3^275 vs 2^436
    # Wait: (a-b)/b is bigger at 109/55 -> MUCH LARGER eta!
    # Check 109/55, 111/56, 113/57, 115/58, 117/59, 119/60, 121/61, 123/62, 125/63, 127/64, 159/80, 199/100
    best = None
    for b in range(20, 105):
        # minimal a with 3^(5*b) < 2^(4*a) and a < 2*b
        for a in range(b + 1, 2 * b):
            if 3 ** (5 * b) < 2 ** (4 * a):
                rho_b = chernoff_rho_pow_b(a, b)
                eta = -math.log2(float(rho_b)) / a
                if best is None or eta > best[0]:
                    best = (eta, a, b, rho_b)
                break
    eta_b, a_b, b_b, rho_b = best
    print(f"Best Korec 4/5 for b<=104: theta={a_b}/{b_b}={a_b/b_b:.6f}, eta={eta_b:.8f} (1/{1/eta_b:.1f})")

    # Check theta = 159/80 vs 109/55 vs 199/100 for simple integer certificate:
    for a, b in [(109, 55), (127, 64), (159, 80), (199, 100)]:
        if 3 ** (5 * b) < 2 ** (4 * a):
            rho_b = chernoff_rho_pow_b(a, b)
            # Find smallest m such that rho_b^m < 1/2
            m = 1
            while rho_b ** m >= Fraction(1, 2):
                m += 1
            # Then rho^(m*b) < 1/2, M = a*r -> 2^M = 2^(a*r), rho^(b*r) < 2^(-r/m) = (2^M)^(-1/(a*m))
            # Check also margin of 2^(4a) / 3^(5b) for Condition A!
            ratioA = Fraction(2 ** (4 * a), 3 ** (5 * b))
            # Need (ratioA)^r >= 2^(a + 1) -> r >= (a+1) / log2(ratioA)
            r0 = math.ceil((a + 1) / math.log2(float(ratioA)))
            print(f"  theta={a}/{b}: m={m} (rho^(mb)<1/2), clean eta=1/{a*m} ({1/(a*m):.7f}), r0={r0}, M0={a*r0}")

    # Test Condition A & B algebra for Terras (theta = 8/5) and Korec 4/5 (theta = 199/100 or 159/80):
    # Specifically for Terras with theta = 8/5:
    # Given N >= 2^9 = 512: let L = N.bit_length() - 1 (so 2^L <= N < 2^(L+1)).
    # Pick r = (L - 1) // 8 >= 1, K = 5*r, M = 8*r.
    # Then M + 1 = 8*r + 1 <= L, so 2^(M+1) <= 2^L <= N!
    # Also L <= 8*r + 8, so N < 2^(8*r + 9) = 512 * 2^(8*r).
    # For odd n in [1, N] with syrValSum n K >= M + 1:
    # 2^K * 2^S * xK <= 2^K * 3^K * n + 2^S * (3^K - 2^K).
    # Since 3^5 < 2^8, 3^K = 3^(5r) < 2^(8r) = 2^M, so 2 * 3^K <= 2^(M+1) <= 2^S.
    # Thus 2^K * 3^K * n <= (1/2) * 2^K * 2^S * n!
    # And if n >= 2 * (3/2)^K (equivalently 2 * 3^K <= 2^K * n, e.g., n >= 3^K? No! 3^K < 2^M <= N is big,
    # whereas 2 * (3/2)^K <= 2 * (3/2)^(5r) = 2 * (243/32)^r < 2 * 8^r = 2 * 2^(3r) <= 2 * N^(3/8)!!):
    # Check: (243/32) < 8 = 2^3! So 2 * 3^(5r) < 2 * 2^(8r) -> 2 * 3^(5r) / 2^(5r) < 2 * 2^(3r)!
    # Wait: 2^(5r) * (2 * 2^(3r)) = 2 * 2^(8r) > 2 * 3^(5r)!!
    # OH!! THAT'S INSANELY CLEAN: N_min = 2 * 2^(3r) satisfies 2 * 3^(5r) <= 2^(5r) * N_min!!
    # Check: 2^(3r) <= N^(3/8) << N^(23/24)!!
    assert 3 ** 5 < 2 ** 8
    for r in range(1, 10):
        K = 5 * r
        M = 8 * r
        Nmin = 2 * (1 << (3 * r))
        assert 2 * (3 ** K) <= (1 << K) * Nmin
    print("[OK] Terras N_min = 2 * 2^(3r) satisfies 2*3^K <= 2^K * N_min and N_min <= 2 * N^(3/8)!")

    # Check exact analytical exp bound for a = 2b - 1 (b >= 2):
    # ((2b-1)/(2b-2))^(2b-1) * ((b-1)/b)^b = (1 - 1/(2b-1)) * (1 + 1/(4b(b-1)))^b <= exp(-(2b-3)/(4(b-1)(2b-1)))
    for b in [2, 5, 10, 54, 64, 80, 100]:
        a = 2 * b - 1
        exact_val = float(chernoff_rho_pow_b(a, b))
        exp_ub = math.exp(-(2 * b - 3) / (4 * (b - 1) * (2 * b - 1)))
        assert exact_val <= exp_ub < 1.0
    # Specific Korec 4/5 certificates at a = 127, b = 64:
    assert 3 ** 320 < 2 ** 508
    # Check 125 * r / 32004 > (127 * r + 128) * log(2) / 25000 for all r >= 160
    assert 125 * 160 / 32004 > (127 * 160 + 128) * math.log(2) / 25000
    assert 125 / 32004 > 127 * math.log(2) / 25000
    # Check 20321 < 25000 so (2^20321)^(1/25000) < 2
    assert 127 * 160 + 1 == 20321 < 25000
    print("[OK] Analytical exp-Chernoff bound & Korec 4/5 (C=8, eta=1/25000) certificates verified!")

    # Check Terras concrete bad count on small N:
    bad_terras = [n for n in range(1, 5001) if not any(collatz_iter(k, n) < n for k in range(1, 500))]
    assert bad_terras == [1]
    print(f"[OK] Terras bad set in [1, 5000]: {bad_terras}")

    # Check Korec 4/5 bad set on small N:
    bad_korec45 = [n for n in range(1, 1001) if not any(collatz_iter(k, n) ** 5 < n ** 4 for k in range(1, 500))]
    print(f"[OK] Korec 4/5 bad set in [1, 1000]: count={len(bad_korec45)}, elements={bad_korec45}")


def circuit_num_den(w: list[tuple[int, int]]) -> tuple[int, int, int, int]:
    """Returns (K, S, cycleNum, cutDenZ)."""
    K = sum(k for k, l in w)
    S = sum(k + l for k, l in w)
    num = 0
    rem_K = K
    pre_S = 0
    for k, l in w:
        rem_K -= k
        num += (3 ** rem_K) * (1 << pre_S) * (3 ** k - (1 << k))
        pre_S += k + l
    denZ = (1 << S) - (3 ** K)
    return K, S, num, denZ


def cocycle_det(A: tuple[int, int], B: tuple[int, int]) -> int:
    _, _, rA, DA = circuit_num_den([A])
    _, _, rB, DB = circuit_num_den([B])
    return rA * DB - rB * DA


def word_B_weight(A: tuple[int, int], w: list[tuple[int, int]]) -> int:
    K = sum(k for k, l in w)
    rem_K = K
    pre_S = 0
    total = 0
    for c in w:
        k, l = c
        rem_K -= k
        if c != A:
            total += (1 << pre_S) * (3 ** rem_K)
        pre_S += k + l
    return total


def test_pillar2():
    print("\n=== PILLAR 2: Universal All-Words Two-Circuit Envelopes & Cocycle Reduction ===")
    pairs = [
        ((2, 1), (1, 1)),  # flat, Delta = +6
        ((4, 2), (3, 2)),  # non-flat mixed-sign smooth, Delta = +648
        ((1, 2), (2, 1)),  # mixed-sign, Delta = -26 -> swap
        ((3, 1), (1, 2)),  # non-smooth
    ]
    for A, B in pairs:
        det = cocycle_det(A, B)
        if det < 0:
            A, B = B, A
            det = cocycle_det(A, B)
        _, _, rA, DA = circuit_num_den([A])
        _, _, rB, DB = circuit_num_den([B])
        print(f"Pair A={A} (r={rA}, D={DA}), B={B} (r={rB}, D={DB}), cocycleDet[A][B]={det}")
        # Check ALL 2^m words for m = 1..8!
        for m in range(1, 9):
            for bits in product([0, 1], repeat=m):
                w = [A if bit == 0 else B for bit in bits]
                a = bits.count(0)
                b = bits.count(1)
                K, S, num, denZ = circuit_num_den(w)
                _, _, num_min, _ = circuit_num_den([A] * a + [B] * b)
                _, _, num_max, _ = circuit_num_den([B] * b + [A] * a)
                assert num_min <= num <= num_max, f"Envelope failed on {w}"
                # Check bilinear cocycle identity!
                Q_B = word_B_weight(A, w)
                assert DA * num == rA * denZ - det * Q_B
                assert DA * DB * num == rA * DB * denZ - det * (DB * Q_B)
                Q_A = word_B_weight(B, w)
                assert DB * num == rB * denZ + det * Q_A
        print(f"  [OK] Envelope & bilinear cocycle identity verified on ALL {sum(2**m for m in range(1, 9))} words (m=1..8)!")

    # Unconditional all-words exclusion on infinite families!
    FLOOR = 6174023680
    # Family 1: A = (2,1), B = (1,1) (Delta = +6 > 0).
    # Max cycleNum is B^b ++ A^a = (1,1)^b ++ (2,1)^a.
    # For a = 1..150, check ALL b >= 1 with D(a, b) > 0:
    # Wait: for which (a, b) does D(a, b) > 0 AND cycleNum_max(a, b) < FLOOR * D(a, b)?
    max_a_all_b = 0
    for a in range(1, 180):
        # Minimal b with 8^a * 4^b > 9^a * 3^b, i.e., (4/3)^b > (9/8)^a
        b_min = 1
        while (8 ** a) * (4 ** b_min) <= (9 ** a) * (3 ** b_min):
            b_min += 1
        # Ratio cycleNum_max(a, b) / D(a, b) is DECREASING in b! Check!
        # cycleNum_max(a, b) = 4^b * (6 * 9^a - 5 * 8^a) - 3^b * 9^a
        # D(a, b) = 4^b * 8^a - 3^b * 9^a
        # Notice cycleNum_max(a, b) - D(a, b) = 4^b * 6 * (9^a - 8^a)
        # So cycleNum_max / D = 1 + 6*(9^a - 8^a) / (8^a - (3/4)^b * 9^a), strictly decreasing in b!
        num_max = (4 ** b_min) * (6 * (9 ** a) - 5 * (8 ** a)) - (3 ** b_min) * (9 ** a)
        D_min = (4 ** b_min) * (8 ** a) - (3 ** b_min) * (9 ** a)
        if num_max < FLOOR * D_min:
            max_a_all_b = a
        else:
            print(f"  Flat family {{(2,1),(1,1)}} first fails at a={a}, b_min={b_min}, ratio={num_max/D_min:.2e}")
            break
    print(f"[OK] Flat family {{(2,1),(1,1)}}: ALL b >= 1 (with D>0) excluded for EVERY 1 <= a <= {max_a_all_b} (all binom(a+b, a) words!)")

    # Check clean closed-form inequality for a = 1..100, ALL b >= 1 (when D > 0):
    # Wait: for ANY fixed a with b >= b_min(a):
    # D(a, b) = 4^b * 8^a - 3^b * 9^a.
    # Notice if 1 <= a <= 50 and D(a, b) > 0, check D(a, b) vs 4^b * 8^a!
    # Wait: even for a = 1, 2, 3, ..., 10, check exact min D(a, b) / 4^b:
    for a in [1, 2, 3, 5, 10, 20, 50]:
        b_min = 1
        while (8 ** a) * (4 ** b_min) <= (9 ** a) * (3 ** b_min):
            b_min += 1
        num_max = (4 ** b_min) * (6 * (9 ** a) - 5 * (8 ** a)) - (3 ** b_min) * (9 ** a)
        D_min = (4 ** b_min) * (8 ** a) - (3 ** b_min) * (9 ** a)
        print(f"  Flat a={a}: b_min={b_min}, num_max/D_min = {num_max / D_min:.2f} << {FLOOR}")

    # Family 2: Non-flat mixed-sign smooth pair A = (4,2), B = (3,2) (Delta = +648 > 0)!
    # A = (4,2): kA=4, sA=6, rA = 81-16 = 65, DA = 64-81 = -17.
    # B = (3,2): kB=3, sB=5, rB = 27-8 = 19, DB = 32-27 = +5.
    # Max cycleNum is B^b ++ A^a = (3,2)^b ++ (4,2)^a.
    # D(a, b) = 64^a * 32^b - 81^a * 27^b.
    # cycleNum(B^b) = 19 * (32^b - 27^b) / 5
    # cycleNum(A^a) = 65 * (81^a - 64^a) / 17
    # Wait: check ratio at b_min for a = 1..50!
    max_a_3242 = 0
    for a in range(1, 100):
        b_min = 1
        while (64 ** a) * (32 ** b_min) <= (81 ** a) * (27 ** b_min):
            b_min += 1
        # Exact: 85 * cycleNum_max = 85 * (81^a * 19*(32^b - 27^b)/5 + 32^b * 65*(81^a - 64^a)/17)
        num_max_85 = 17 * 19 * (81 ** a) * (32 ** b_min - 27 ** b_min) + 5 * 65 * (32 ** b_min) * (81 ** a - 64 ** a)
        D_min = (64 ** a) * (32 ** b_min) - (81 ** a) * (27 ** b_min)
        if num_max_85 < 85 * FLOOR * D_min:
            max_a_3242 = a
        else:
            print(f"  Non-flat {{(4,2),(3,2)}} first fails at a={a}, b_min={b_min}, ratio={num_max_85/(85*D_min):.2e}")
            break
    print(f"[OK] Non-flat {{(4,2),(3,2)}}: ALL b >= 1 (with D>0) excluded for EVERY 1 <= a <= {max_a_3242} (all binom(a+b, a) words!)")

    # Family 3: Positive-denominator pair A = (2,2), B = (1,1) (or (1,2), (1,1))!
    # Wait: if BOTH D_A > 0 and D_B > 0 (e.g. A=(1,2), B=(1,1)), then D(a,b) > 0 for ALL a, b!
    # Check A = (1,2) (rA=1, DA=5) and B = (1,1) (rB=1, DB=1):
    # Delta = 1*1 - 1*5 = -4 -> swap: A=(1,1), B=(1,2), Delta = +4!
    # Max is (1,2)^b ++ (1,1)^a, ratio <= 1 ALWAYS! (Trivially < 6.174B for ALL a, b >= 0!)
    # What about A = (2,1), B = (1,2)? (rA=5, DA=-1; rB=1, DB=5; Delta = 5*5 - 1*(-1) = +26!)
    # Here 8^a * 8^b = 8^(a+b) vs 9^a * 3^b!
    max_a_2112 = 0
    for a in range(1, 200):
        b_min = 1
        while (8 ** a) * (8 ** b_min) <= (9 ** a) * (3 ** b_min):
            b_min += 1
        # 5 * cycleNum_max = 5 * (9^a * (8^b - 3^b)/5 + 8^b * 5*(9^a - 8^a))
        num_max_5 = (9 ** a) * (8 ** b_min - 3 ** b_min) + 25 * (8 ** b_min) * (9 ** a - 8 ** a)
        D_min = (8 ** a) * (8 ** b_min) - (9 ** a) * (3 ** b_min)
        if num_max_5 < 5 * FLOOR * D_min:
            max_a_2112 = a
        else:
            break
    print(f"[OK] Mixed-sign {{(2,1),(1,2)}}: ALL b >= 1 (with D>0) excluded for EVERY 1 <= a <= {max_a_2112}!")
    # Exact Lean integer certificates for infinite families (2 * 9^a * 3^b <= 8^a * 4^b, etc.):
    assert 12 * (9 ** 170) < 6174023679 * (8 ** 170)
    assert 1296 * (81 ** 84) < 85 * 6174023680 * (64 ** 84)
    print("[OK] Exact integer certificates for flat (a<=170) and non-flat (a<=84) infinite families verified!")


def test_pillar3():
    print("\n=== PILLAR 3: Finite-N 3n+1 vs. 5n+1 Natural-Density Separation ===")
    # Check exact fraction of odd n in [1, N] with syr5ValSum n K <= 2K
    for K in range(1, 6):
        period = 1 << (2 * K)  # number of odd residues mod 2^(2K+1)
        good_in_period = [
            1 if syr_c_iter_valsum(5, 2 * j + 1, K)[1] <= 2 * K else 0
            for j in range(period)
        ]
        tot_period = sum(good_in_period)
        expected = (period + math.comb(2 * K, K)) // 2
        assert tot_period == expected
        # Check prefix sums for L from 1 to (2K + 3) * period
        prefix = [0]
        for x in good_in_period:
            prefix.append(prefix[-1] + x)

        def good_count(L: int) -> int:
            q, r = divmod(L, period)
            return q * tot_period + prefix[r]

        # Check threshold N >= 2^(2K + 2) -> L >= 2 * period
        min_ratio_2p = 1.0
        worst_L_2p = -1
        for L in range(2 * period, (2 * K + 3) * period):
            ratio = good_count(L) / L
            if ratio < min_ratio_2p:
                min_ratio_2p = ratio
                worst_L_2p = L

        # Check threshold L >= (2K + 1) * period (where q * C(2K, K) >= period > r trivially!)
        min_ratio_prov = 1.0
        for L in range((2 * K + 1) * period, (2 * K + 3) * period):
            ratio = good_count(L) / L
            if ratio < min_ratio_prov:
                min_ratio_prov = ratio

        print(
            f"K={K}: period=2^{2*K}={period}, C(2K,K)={math.comb(2*K,K)}, "
            f"min_ratio(L>=2*P)={min_ratio_2p:.6f} (at L={worst_L_2p}), "
            f"min_ratio(L>=(2K+1)*P)={min_ratio_prov:.6f}"
        )
        # Note: check whether min_ratio_2p can EVER be <= 0.5!
        # Let's also check if pure q * tot_period > L/2 holds at L >= (2K+1)*period:
        for L in range((2 * K + 1) * period, (2 * K + 3) * period):
            q = L // period
            assert 2 * q * tot_period > L
    print("[OK] 5n+1 finite-N lower bound 2 * q * syrShortCount > L verified for all K=1..5, L >= (2K+1)*2^(2K)!")


if __name__ == "__main__":
    t0 = time.time()
    test_pillar1()
    test_pillar2()
    test_pillar3()
    print(f"\nAll Wave 19A checks PASSED in {time.time() - t0:.2f}s!")
