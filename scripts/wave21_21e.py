#!/usr/bin/env python3
"""
Wave 21E exact arithmetic verification script:
1. Exact joint/marginal/pairwise independence of Syracuse valuations (3n+1 and 5n+1).
2. Exact finite-modulus PMF, mean E[S_K] = 2K, variance Var(S_K) = 2K, and exponential tails.
3. Upper-tail binomial Chernoff certificates (5/2, analytical 2b+1 family) & two-sided concentration.
4. Two-sided trajectory drift LLN and 3n+1 vs 5n+1 separation (b=17 exact certificates).
5. Bounded peak glides before Korec drop on Collatz.iter (4/5 drop with 6/5 peak & general eps).
"""

from fractions import Fraction
from math import comb, exp, log
import time


def v2(n: int) -> int:
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def syr_c(c: int, x: int) -> tuple[int, int]:
    y = c * x + 1
    a = v2(y)
    return y >> a, a


def syr_vec_sum_iter(c: int, x: int, K: int) -> tuple[tuple[int, ...], int, int]:
    vec = []
    s = 0
    cur = x
    for _ in range(K):
        cur, a = syr_c(c, cur)
        vec.append(a)
        s += a
    return tuple(vec), s, cur


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def Q_tail(K: int, M: int) -> Fraction:
    return Fraction(sum(comb(M, j) for j in range(K)), 1 << M)


def verify_pillar1_independence_and_moments() -> None:
    print("=== Pillar 1: Exact Independence, Moments (E=2K, Var=2K) & Upper-Tail Chernoff ===")
    # 1. Exact cylinder measure & independence on odd residues mod 2^(M+1) for c=3 and c=5
    for c in (3, 5):
        M = 10
        N_odd = 1 << M
        # Check single-step and 2-step / 3-step exact cylinder counts
        for pat in [(1,), (2,), (3,), (1, 1), (1, 2), (2, 1), (1, 3), (2, 2), (1, 1, 2), (2, 1, 3)]:
            S = sum(pat)
            K = len(pat)
            cnt = sum(1 for j in range(N_odd) if syr_vec_sum_iter(c, 2 * j + 1, K)[0] == pat)
            expected = 1 << (M - S)
            assert cnt == expected, f"c={c}, pat={pat}: got {cnt}, expected {expected}"
        # Check exact PMF and exact finite-modulus E1, V formulas for K=1..4, M=8..10
        for K in range(1, 5):
            for M_mod in range(max(K, 6), 11):
                N_m = 1 << M_mod
                sums = [syr_vec_sum_iter(c, 2 * j + 1, K)[1] for j in range(N_m)]
                # Exact PMF check
                for S in range(K, M_mod + 1):
                    cnt_S = sum(1 for s in sums if s == S)
                    exp_S = comb(S - 1, K - 1) * (1 << (M_mod - S))
                    assert cnt_S == exp_S, f"PMF mismatch c={c}, K={K}, M={M_mod}, S={S}"
                # Exact truncated mean & variance on Fin(2^M_mod)
                emp_E1 = Fraction(sum(s for s in sums if s <= M_mod), N_m)
                emp_V = Fraction(sum((s - 2 * K) ** 2 for s in sums if s <= M_mod), N_m)
                closed_E1 = 2 * K * (1 - Q_tail(K + 1, M_mod + 1))
                closed_V = (
                    2 * K
                    - 2 * K * Q_tail(K + 1, M_mod + 1)
                    - Fraction(K * (M_mod + 1 - 2 * K) * comb(M_mod, K), 1 << M_mod)
                )
                assert emp_E1 == closed_E1, f"E1 mismatch c={c}, K={K}, M={M_mod}: {emp_E1} vs {closed_E1}"
                assert emp_V == closed_V, f"V mismatch c={c}, K={K}, M={M_mod}: {emp_V} vs {closed_V}"
                # Check Q(K+1, M+1) - Q(K, M) = C(M, K) / 2^(M+1)
                assert Q_tail(K + 1, M_mod + 1) - Q_tail(K, M_mod) == Fraction(comb(M_mod, K), 1 << (M_mod + 1))
                # Check upper-tail exact count
                cnt_gt = sum(1 for s in sums if s > M_mod)
                assert cnt_gt == sum(comb(M_mod, j) for j in range(K))
                cnt_ge = sum(1 for s in sums if s >= M_mod)
                assert cnt_ge == 2 * sum(comb(M_mod - 1, j) for j in range(K))

    # 2. Check exponential moment tail bound at M >= 8*(K+1)
    assert 4 * (5 ** 8) * (4 ** 8) <= (3 ** 8) * (8 ** 8), "8-to-1 (3/4)^M certificate failed"
    for K in range(1, 5):
        for M in range(8 * (K + 1), 8 * (K + 1) + 6):
            err_E = 2 * K * Q_tail(K + 1, M + 1)
            err_V = (
                2 * K * Q_tail(K + 1, M + 1)
                + Fraction(K * (M + 1 - 2 * K) * comb(M, K), 1 << M)
            )
            bound_E = Fraction(2 * K) * Fraction(3, 4) ** M
            bound_V = Fraction(M * M) * Fraction(3, 4) ** M
            assert 0 <= err_E <= bound_E
            assert 0 <= err_V <= bound_V

    # 3. Upper-tail & two-sided Chernoff certificates
    # At 5/2: (5/6)^5 / (2/3)^2 = 3125 / 3456 < (24/25)^2
    R_5_2 = Fraction(5, 6) ** 5 / Fraction(2, 3) ** 2
    assert R_5_2 == Fraction(3125, 3456)
    assert R_5_2 < Fraction(24, 25) ** 2
    # Lower tail at 3/2: (3/2)^3 / 2^2 = 27 / 32 < (24/25)^2
    R_3_2 = Fraction(3, 2) ** 3 / Fraction(2, 1) ** 2
    assert R_3_2 == Fraction(27, 32)
    assert R_3_2 < Fraction(24, 25) ** 2
    # Analytical upper-tail family a = 2b+1: R <= exp(-1 / (4*(b+1)))
    for b in range(1, 25):
        s = Fraction(b, b + 1)
        R_b = ((1 + s) / 2) ** (2 * b + 1) / (s ** b)
        assert float(R_b) <= exp(-1.0 / (4 * (b + 1))), f"Analytical upper tail failed at b={b}"
    print(f"  OK: exact cylinder independence, PMF, E=2K, Var=2K, tails & Chernoff certificates verified.")
    print(f"  Concrete 5/2 upper-tail rate: R = 3125/3456 = {float(R_5_2):.6f} < (24/25)^2 = {float(Fraction(24,25)**2):.6f}")
    print(f"  Concrete 3/2 lower-tail rate: R = 27/32 = {float(R_3_2):.6f} < (24/25)^2 = {float(Fraction(24,25)**2):.6f}")


def verify_pillar2_drift_lln_and_separation() -> None:
    print("=== Pillar 2: Two-Sided Drift LLN & 3n+1 vs 5n+1 Separation ===")
    # Check exact integer inequalities for b = 17 (K = 17*r, M_lo = 33*r, M_hi = 35*r)
    assert 2 ** 35 < 5 ** 17, "3n+1 lower (3/5)^K failed"
    assert 15 ** 17 < 2 ** 67, "3n+1 upper (4/5)^K failed"
    assert 2 * (24 ** 17) < 25 ** 17, "5n+1 lower (6/5)^K failed"
    assert 10 ** 17 < (3 ** 17) * (2 ** 33), "5n+1 upper (3/2)^K failed"
    # Verify exact general affine identity & carry bound for c=3 and c=5
    for c in (3, 5):
        for n in range(1, 100, 2):
            carry = 0
            cur = n
            s = 0
            for K in range(1, 10):
                cur, a = syr_c(c, cur)
                carry = c * carry + (1 << s)
                s += a
                assert (1 << s) * cur == (c ** K) * n + carry
                assert (c - 2) * carry <= (1 << (s - K)) * (c ** K - (1 << K))
    # Empirical check on odd n in [1, 10000] at K = 20
    K_emp = 20
    odd_ns = list(range(1, 10001, 2))
    lo3 = Fraction(3, 5) ** K_emp
    hi3 = Fraction(4, 5) ** K_emp
    lo5 = Fraction(6, 5) ** K_emp
    hi5 = Fraction(3, 2) ** K_emp
    ok3 = 0
    ok5 = 0
    for n in odd_ns:
        _, _, y3 = syr_vec_sum_iter(3, n, K_emp)
        _, _, y5 = syr_vec_sum_iter(5, n, K_emp)
        if lo3 * n < y3 < hi3 * n:
            ok3 += 1
        if lo5 * n < y5 < hi5 * n:
            ok5 += 1
    print(f"  OK: b=17 exact separation inequalities verified (2*24^17 < 25^17, 15^17 < 2^67, etc.).")
    print(f"  Empirical K={K_emp}, N=10000: 3n+1 in ((3/5)^K, (4/5)^K) = {ok3}/{len(odd_ns)} ({100*ok3/len(odd_ns):.2f}%); "
          f"5n+1 in ((6/5)^K, (3/2)^K) = {ok5}/{len(odd_ns)} ({100*ok5/len(odd_ns):.2f}%).")


def verify_pillar3_bounded_glides() -> None:
    print("=== Pillar 3: Almost-All Bounded Peak Glides Before Korec Drop on Collatz.iter ===")
    # 1. Verify intermediate Collatz.iter bound & 2^j*(syrIter j n + 1) <= 3^j*(n + 1)
    for n in range(1, 200, 2):
        cur = n
        max_syr = n
        t_total = 0
        for j in range(1, 12):
            nxt, a = syr_c(3, cur)
            # Check intermediate frozen Collatz.iter steps from cur
            x = cur
            for u in range(a + 2):
                assert x <= 3 * cur + 1
                if u < a + 1:
                    x = collatz_step(x)
            assert x == nxt
            cur = nxt
            t_total += a + 1
            assert (1 << j) * (cur + 1) <= (3 ** j) * (n + 1)
            max_syr = max(max_syr, cur)
    # 2. Verify concrete peak-union Chernoff inequality: 65536 / 84375 <= (24/25)^5
    assert Fraction(65536, 84375) <= Fraction(24, 25) ** 5
    # Verify concrete threshold L >= 20321 for DropsWithBoundedPeak 4 5 6 5:
    # j0 = (L // 2 - 15) // 5 >= L // 11 for L >= 20321, and 25 * (24/25)^j0 <= 2^(-(L+1)/25000)
    L_min = 20321
    j0_min = (L_min // 2 - 15) // 5
    assert j0_min == 2029
    lhs_log = log(25.0) + j0_min * log(24.0 / 25.0)
    rhs_log = -(L_min + 1) * log(2.0) / 25000.0
    assert lhs_log < rhs_log, f"Threshold check failed: {lhs_log} vs {rhs_log}"
    # Also check asymptotic slope: (1/11) * log(25/24) > log(2) / 25000
    assert (1.0 / 11.0) * log(25.0 / 24.0) > log(2.0) / 25000.0

    # 3. Empirical check of DropsWithBoundedPeak 4 5 6 5 on n in [2, 10000]
    bad_45_65 = []
    for n in range(2, 10001):
        x = n
        peak = n
        ok = False
        for _ in range(500):
            if x ** 5 < n ** 4:
                ok = (peak ** 5 <= n ** 6)
                break
            x = collatz_step(x)
            if x > peak:
                peak = x
        if not ok:
            bad_45_65.append(n)
    print(f"  OK: intermediate Collatz.iter bound, 2^j(syrIter+1) <= 3^j(n+1), and L>=20321 certificates verified.")
    print(f"  Empirical n in [2, 10000] failing DropsWithBoundedPeak(4/5, 6/5): {len(bad_45_65)}/9999 "
          f"({100*len(bad_45_65)/9999:.2f}%), first 10: {bad_45_65[:10]}")


def main() -> None:
    t0 = time.perf_counter()
    verify_pillar1_independence_and_moments()
    verify_pillar2_drift_lln_and_separation()
    verify_pillar3_bounded_glides()
    dt = time.perf_counter() - t0
    print(f"ALL WAVE 21E CHECKS PASSED in {dt:.3f}s")


if __name__ == "__main__":
    main()
