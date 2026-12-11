#!/usr/bin/env python3
"""Wave 24C numerical & exact-arithmetic explorer:
Coupled Archimedean + 2-adic c_infty / Mahler-3/2 theory of divergent orbits,
exact 3n - 1 shadow recurrence 2^{a_K} T_{K+1} = 3 T_K - 1, rational c_infty
2-adic denominator trap, and 3n + 1 vs 5n + 1 vs 3n - 1 quantitative separation.
"""

from fractions import Fraction
import math
import time


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def syr_step(n: int, c: int = 3, sign: int = 1) -> tuple[int, int]:
    """Odd Syracuse step for c*n + sign (sign in {+1, -1}). Returns (next_odd, a)."""
    val = c * n + sign
    a = v2(val)
    return val >> a, a


def test_pillar1_identities() -> None:
    print("=== Pillar 1: Exact Product-Sum Identity & 3n+1 vs 3n-1 vs 5n+1 ===")
    # 1a. 3n + 1 product-sum identity and strict monotonicity
    for x0 in [7, 27, 31, 703, 9663]:
        x = x0
        S = 0
        carry = 0
        prod = Fraction(x0, 1)
        psum = Fraction(x0, 1)
        prev_c = Fraction(x0, 1)
        steps = 40
        for k in range(steps):
            c_k = Fraction((1 << S) * x, 3**k)
            assert c_k == prod, f"Product mismatch at x0={x0}, k={k}"
            assert c_k == psum, f"Sum mismatch at x0={x0}, k={k}"
            assert c_k == Fraction(x0, 1) + Fraction(carry, 3**k), "Carry mismatch"
            assert (1 << S) * x == (3**k) * x0 + carry, "Affine identity mismatch"
            assert ((3**k) * x0 + carry) % (1 << S) == 0, "2-adic lock mismatch"
            if k > 0:
                assert c_k > prev_c, "Strict monotonicity failed on 3n+1"
                assert c_k - prev_c == Fraction(1 << prev_S, 3**k)
            prev_c = c_k
            prev_S = S
            # Advance
            prod *= Fraction(3 * x + 1, 3 * x)
            psum += Fraction(1 << S, 3 ** (k + 1))
            carry = 3 * carry + (1 << S)
            x, a = syr_step(x, 3, +1)
            S += a
        print(
            f"  [3n+1] x0={x0:5d}: 40 steps verified exact; "
            f"c_40={float(prev_c):.6f} > x0, S_40={S}, x_40={x}"
        )

    # 1b. 3n - 1 sign-asymmetry reversal (strictly decreasing!)
    for y0 in [1, 5, 7, 17, 27]:
        y = y0
        S = 0
        prod = Fraction(y0, 1)
        psum = Fraction(y0, 1)
        prev_c = Fraction(y0, 1)
        for k in range(30):
            c_k = Fraction((1 << S) * y, 3**k)
            assert c_k == prod, f"3n-1 product mismatch at y0={y0}, k={k}"
            assert c_k == psum, f"3n-1 sum mismatch at y0={y0}, k={k}"
            if k > 0:
                assert c_k < prev_c, "Strict anti-monotonicity failed on 3n-1"
                assert prev_c - c_k == Fraction(1 << prev_S, 3**k)
            prev_c = c_k
            prev_S = S
            prod *= Fraction(3 * y - 1, 3 * y)
            psum -= Fraction(1 << S, 3 ** (k + 1))
            y, a = syr_step(y, 3, -1)
            S += a
        print(
            f"  [3n-1] y0={y0:5d}: 30 steps verified strictly decreasing; "
            f"c_30^{{(-)}}={float(prev_c):.8f} < y0, y_30={y}"
        )

    # 1c. 5n + 1 product-sum identity on empirically growing orbits
    for x0 in [7, 11, 27]:
        x = x0
        S = 0
        prod = Fraction(x0, 1)
        psum = Fraction(x0, 1)
        for k in range(40):
            c_k = Fraction((1 << S) * x, 5**k)
            assert c_k == prod and c_k == psum
            prod *= Fraction(5 * x + 1, 5 * x)
            psum += Fraction(1 << S, 5 ** (k + 1))
            x, a = syr_step(x, 5, +1)
            S += a
        print(
            f"  [5n+1] x0={x0:5d}: 40 steps exact; S_40/40={S/40:.3f} < log2(5)=2.322, "
            f"c_40^(5)={float(c_k):.6f}, bitlen(x_40)={x.bit_length()}"
        )


def test_pillar2_mahler_tail_and_shadow() -> None:
    print("\n=== Pillar 2: Mahler-3/2 Tail T_K, 3n-1 Shadow Recurrence & Rational Trap ===")

    # 2a. Exact 3n-1 shadow recurrence & rational c_infty 2-adic denominator explosion
    # Construct a greedy sub-log2(3) sequence a_k >= 1 starting from rational T_0 = p/q > 1
    # so that T_{k+1} = (3 T_k - 1) / 2^{a_k} > 1 stays bounded in (1, 2].
    for label, x0_hint, c_inf in [
        ("integer odd c_inf = 9 (v2=0)", 7, Fraction(9, 1)),
        ("integer even c_inf = 12 (v2=2)", 7, Fraction(12, 1)),
        ("rational odd den c_inf = 37/3 (v2=0)", 7, Fraction(37, 3)),
        ("dyadic c_inf = 57/4 (v2(p)=0, v2(q)=2)", 7, Fraction(57, 4)),
    ]:
        p, q = c_inf.numerator, c_inf.denominator
        vp = v2(p)
        vq = v2(q)
        T = c_inf - x0_hint
        assert T > 1
        S = 0
        a_seq = []
        escaped_at = None
        prev_v2_den = v2(T.denominator)
        for k in range(25):
            # Pick largest a >= 1 such that (3*T - 1) / 2^a > 1 (keeps T in (1, 2])
            num_val = 3 * T - 1
            a = 1
            while num_val > (1 << (a + 1)):
                a += 1
            a_seq.append(a)
            T_next = (3 * T - 1) / (1 << a)
            assert T_next > 1
            assert (1 << a) * T_next == 3 * T - 1
            cur_v2_den = v2(T_next.denominator)
            # One-way Q_2 trap: once 2 | den(T_k), den grows by EXACTLY 2^{a_k} every step!
            if prev_v2_den >= 1:
                assert cur_v2_den == prev_v2_den + a, (
                    f"One-way trap mismatch at k={k}: {cur_v2_den} != {prev_v2_den} + {a}"
                )
            if cur_v2_den >= 1 and escaped_at is None:
                escaped_at = k + 1
            prev_v2_den = cur_v2_den
            S += a
            T = T_next

        # Now verify the exact theorem on genuine odd integer x_K (using unique odd residue x0 mod 2^{S+1}):
        # Find exact x0 in [1, 2^{S+1}) realizing a_seq so that x_K is an actual odd natural number!
        carry = 0
        S_acc = 0
        for a in a_seq:
            carry = 3 * carry + (1 << S_acc)
            S_acc += a
        mod_val = 1 << (S_acc + 1)
        # Solve 3^25 * x0 + carry ≡ 2^S_acc (mod 2^{S_acc+1}) so x_25 is odd
        inv3 = pow(3**25, -1, mod_val)
        x0_real = ((1 << S_acc) - carry) * inv3 % mod_val
        assert x0_real % 2 == 1
        # Run genuine Syracuse orbit from x0_real for 25 steps and verify exact valuations & rational c_inf theorem
        x = x0_real
        S_chk = 0
        c_inf_real = Fraction(x0_real, 1) + (c_inf - x0_hint)
        pr, qr = c_inf_real.numerator, c_inf_real.denominator
        vpr, vqr = v2(pr), v2(qr)
        for k, a in enumerate(a_seq):
            x_next, a_got = syr_step(x, 3, +1)
            assert a_got == a
            x = x_next
            S_chk += a
            T_real = Fraction((3 ** (k + 1)) * pr - qr * (1 << S_chk) * x, qr * (1 << S_chk))
            if S_chk + vqr > vpr:
                assert v2(T_real.denominator) == S_chk + vqr - vpr
        print(
            f"  [{label}] one-way trap escaped at k={escaped_at}; "
            f"S_25/25={S/25:.3f}, T_25={float(T):.4f}; "
            f"genuine odd x_K lock verified: v2(T_real.den)={v2(T_real.denominator)} == {S_chk+vqr-vpr}"
        )

    # 2b. Verify T_K lower bounds on an aperiodic valuation sequence (density of 2's = 1/2 < log2(3)-1)
    # Use a_k = 2 if (k is even and k not in {2^m}) else 1 (aperiodic, lim S_K/K = 3/2 < 1.58496)
    N = 120
    powers_of_2 = {1 << m for m in range(20)}
    a_aper = [2 if (k % 2 == 0 and k not in powers_of_2) else 1 for k in range(N + 350)]
    S_arr = [0]
    for a in a_aper:
        S_arr.append(S_arr[-1] + a)

    # Approximate T_K with high precision (truncating after 300 terms has error < (2^{3/2}/3)^300 < 3e-8)
    T_approx = []
    for K in range(40):
        s = 0.0
        for r in range(300):
            s += (2.0 ** (S_arr[K + r] - S_arr[K])) / (3.0 ** (r + 1))
        T_approx.append(s)
        # Check exact recurrence to floating precision and lower bound T_K > (2^{a_K} + 1)/3
        assert s > 1.0
        assert s > ((1 << a_aper[K]) + 1) / 3.0
    for K in range(39):
        lhs = (1 << a_aper[K]) * T_approx[K + 1]
        rhs = 3.0 * T_approx[K] - 1.0
        assert abs(lhs - rhs) < 1e-6

    # Check the bounce-back phenomenon when a_K has a long run of 1s
    # Suppose L = 6: a_0=a_1=a_2=a_3=a_4=1, a_5=2, then alternating 1,2,...
    run_seq = [1, 1, 1, 1, 1, 2] + [1 if k % 2 == 0 else 2 for k in range(350)]
    S_run = [0]
    for a in run_seq:
        S_run.append(S_run[-1] + a)
    T_run = []
    for K in range(7):
        s = sum((2.0 ** (S_run[K + r] - S_run[K])) / (3.0 ** (r + 1)) for r in range(300))
        T_run.append(s)
    # Check T_0 - 1 > (2/3)^6 and T_5 > 5/3!
    assert T_run[0] - 1.0 > (2.0 / 3.0) ** 6
    assert T_run[5] > 5.0 / 3.0
    print(
        f"  [Aperiodic Mahler-3/2 witness] S_40/40={S_arr[40]/40:.3f} < log2(3); "
        f"T_K in [{min(T_approx):.4f}, {max(T_approx):.4f}] > 1"
    )
    print(
        f"  [Long 1-run bounce-back (L=6)] T_0={T_run[0]:.6f} (> 1+(2/3)^6={1+(2/3)**6:.6f}), "
        f"climbs to T_5={T_run[5]:.6f} (> 5/3={5/3:.6f}) before a_5=2 drop!"
    )


def test_pillar3_large_deviation_and_separation() -> None:
    print("\n=== Pillar 3: Exact 2-Adic Box-Counting Dimension (< 1) & 3n+1 vs 5n+1 ===")
    # Exact binomial tail: syrShortCount c K M = sum_{j=K}^M C(M, j) for 1 <= K <= M
    # Check 3n+1 at slope M = floor(1.5849625008 * K) vs 5n+1 at M = 2*K
    for K in [5, 10, 17, 29, 41, 60]:
        M3 = (15849625008 * K) // 10000000000
        cnt3 = sum(math.comb(M3, j) for j in range(K, M3 + 1))
        frac3 = Fraction(cnt3, 1 << M3)
        bound3 = Fraction(19, 20) ** K
        assert frac3 <= bound3, f"Chernoff bound failed at K={K}"
        # Effective box-counting exponent delta = log2(cnt3) / M3
        delta = math.log2(cnt3) / M3 if cnt3 > 0 else 0.0

        # 5n+1 at M5 = 2*K
        M5 = 2 * K
        cnt5 = sum(math.comb(M5, j) for j in range(K, M5 + 1))
        frac5 = Fraction(cnt5, 1 << M5)
        exact5 = Fraction(1, 2) + Fraction(math.comb(2 * K, K), 1 << (2 * K + 1))
        assert frac5 == exact5 and frac5 > Fraction(1, 2)
        print(
            f"  K={K:2d} | 3n+1 (M={M3:2d}): frac={float(frac3):.6f} <= (19/20)^K={float(bound3):.6f}, "
            f"box-dim={delta:.5f} < 1 | 5n+1 (M={M5:3d}): frac={float(frac5):.6f} > 1/2"
        )

    # Check exact box-counting exponent bound at M = floor(1.5849625008 * K):
    # (19/20)^K = 2^{K * log2(19/20)}, so cnt3 <= 2^{M + K * log2(19/20)}
    # Since K >= M / 1.5849625008, M + K * log2(19/20) <= M * (1 + log2(19/20) / 1.5849625008)
    alpha = 1.0 + math.log2(19 / 20) / 1.5849625008
    print(f"  Explicit uniform 2-adic box-counting exponent ceiling: delta <= {alpha:.6f} < 21/22 ({21/22:.6f}) < 1")
    for e in range(10, 16):
        lhs = 2 * (19**e)
        rhs = 20**e
        if lhs < rhs:
            print(f"  Exact integer check: 2 * 19^{e} < 20^{e} ({lhs} < {rhs}) => (19/20)^{e} < 1/2!")
            break
    # Exact box-counting exponent <= 21/22 < 1 check:
    # Since 5*M <= 8*K, 2^(5*M) <= 256^K; thus (syrShortCount 3 K M)^22 <= (2^M)^21
    # follows directly from 256 * 19^110 < 20^110!
    assert 256 * (19**110) < 20**110
    print(
        f"  Exact integer box-dim <= 21/22 certificate: 256 * 19^110 < 20^110 "
        f"(ratio={256 * (19**110) / (20**110):.6f} < 1)"
    )


if __name__ == "__main__":
    t0 = time.perf_counter()
    test_pillar1_identities()
    test_pillar2_mahler_tail_and_shadow()
    test_pillar3_large_deviation_and_separation()
    print(f"\nAll Wave 24C exact-arithmetic checks passed in {time.perf_counter() - t0:.3f}s.")
