#!/usr/bin/env python3
"""Wave 19E exact rational/integer verification script.

Verifies:
1. Pillar 1 — Tao (2022)'s Exact 3-Adic Syracuse Markov Chain on Z / 3^m Z:
   - Exact 3-adic forgetfulness: 2^(syrValSum n K) * syrIter K n == syrCarry n K (mod 3^m)
     for all K >= m, and 3 does not divide syrIter K n for K >= 1.
   - Exact multiplicative order L = ord3(m) = 2 * 3^(m - 1) of 2 mod 3^m.
   - Exact finite-sum Syracuse Markov transition matrix P_m on Z / 3^m Z (m = 1, 2, 3),
     stochasticity, zero mass on multiples of 3.
   - Exact m-step nilpotent mixing: P_m^m has identical rows equal to taoMu_m
     (rank 1 in exactly m steps, while P_m^(m-1) is NOT rank 1 for m >= 2).
   - Closed-form exact stationary measures:
     * m = 1 (mod 3): (0, 1/3, 2/3)
     * m = 2 (mod 9): exact rational distribution on {0..8}, strictly non-uniform on (Z/9Z)^x
     * m = 3 (mod 27): exact rational distribution on {0..26}
   - Empirical finite-N odd-integer distribution convergence to taoMu_1 and taoMu_2.
   - Exact 5n + 1 comparison mod 5: 1-step mixing to (0, 1/15, 2/15, 8/15, 4/15)
     and empirical finite-N odd-integer convergence.
2. Pillar 2 — Exact Logarithmic-Density Calculus & Scaling Invariance:
   - Harmonic-number dyadic lower bound 1 + k/2 <= H_{2^k} and multiplicative shift
     H_{c*N} - H_N <= H_{c-1} <= H_c.
   - Exact finite Abel summation identity for logWeight P N.
   - Exact multiplicative dilation identity logWeight(c | m and P(m/c), c*N) = (1/c) * logWeight(P, N).
   - Exact Collatz.step preimage bound:
     logWeight(P o step, N) <= (1/2) * logWeight(P, N/2) + 4 * logWeight(P, 3*N + 1).
"""

from __future__ import annotations

import time
from fractions import Fraction
from typing import Callable, Dict, List, Tuple


# ============================================================================
# Core Syracuse & Collatz arithmetic (exact integers)
# ============================================================================

def two_val(n: int) -> int:
    if n == 0:
        return 0
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def syr_c_val(c: int, x: int) -> int:
    return two_val(c * x + 1)


def syr_c(c: int, x: int) -> int:
    v = syr_c_val(c, x)
    return (c * x + 1) >> v


def syr_c_iter(c: int, k: int, x: int) -> int:
    for _ in range(k):
        x = syr_c(c, x)
    return x


def syr_c_val_vec(c: int, x: int, k: int) -> Tuple[int, ...]:
    out: List[int] = []
    cur = x
    for _ in range(k):
        v = syr_c_val(c, cur)
        out.append(v)
        cur = (c * cur + 1) >> v
    return tuple(out)


def syr_carry(n: int, k: int) -> int:
    carry = 0
    val_sum = 0
    cur = n
    for _ in range(k):
        carry = 3 * carry + (1 << val_sum)
        v = syr_c_val(3, cur)
        val_sum += v
        cur = (3 * cur + 1) >> v
    return carry


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


# ============================================================================
# Pillar 1: Tao (2022) Exact 3-Adic Syracuse Markov Chain
# ============================================================================

def ord3(m: int) -> int:
    assert m >= 1
    return 2 * (3 ** (m - 1))


def syr_trans_matrix(m: int) -> List[List[Fraction]]:
    mod = 3 ** m
    L = ord3(m)
    denom = (1 << L) - 1
    P: List[List[Fraction]] = [[Fraction(0) for _ in range(mod)] for _ in range(mod)]
    for x in range(mod):
        rhs = (3 * x + 1) % mod
        for y in range(mod):
            num = 0
            for a in range(1, L + 1):
                if ((1 << a) * y) % mod == rhs:
                    num += 1 << (L - a)
            P[x][y] = Fraction(num, denom)
    return P


def vec_mat_mul(v: List[Fraction], P: List[List[Fraction]]) -> List[Fraction]:
    n = len(v)
    out = [Fraction(0) for _ in range(n)]
    for x in range(n):
        vx = v[x]
        if vx != 0:
            row = P[x]
            for y in range(n):
                if row[y] != 0:
                    out[y] += vx * row[y]
    return out


def mat_pow(P: List[List[Fraction]], k: int) -> List[List[Fraction]]:
    n = len(P)
    res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = [vec_mat_mul(row, P) for row in res]
    return res


def verify_pillar1() -> None:
    print("=== Pillar 1: Tao (2022) Exact 3-Adic Syracuse Markov Chain ===")

    # 1. Multiplicative order of 2 mod 3^m
    for m in range(1, 7):
        mod = 3 ** m
        L = ord3(m)
        assert pow(2, L, mod) == 1, f"2^ord3({m}) != 1 mod 3^{m}"
        # Check L is the exact multiplicative order
        for d in (2, 3):
            if L % d == 0:
                assert pow(2, L // d, mod) != 1, f"order smaller than ord3({m})"
    print("[PASS] 2^ord3(m) == 1 (mod 3^m) and exact order verified for m = 1..6")

    # 2. Exact 3-adic forgetfulness on odd n
    for m in (1, 2, 3):
        mod = 3 ** m
        seen: Dict[Tuple[int, ...], int] = {}
        for j in range(500):
            n = 2 * j + 1
            for K in (m, m + 1):
                vec = syr_c_val_vec(3, n, K)
                S = sum(vec)
                y = syr_c_iter(3, K, n)
                C = syr_carry(n, K)
                assert ((1 << S) * y) % mod == C % mod
                assert y % 3 != 0
                if K == m:
                    if vec in seen:
                        assert seen[vec] == y % mod
                    else:
                        seen[vec] = y % mod
    print("[PASS] 3-adic forgetfulness & non-divisibility by 3 verified for m = 1, 2, 3")

    # 3. Exact Markov matrices P_m, stochasticity, m-step nilpotent mixing
    for m in (1, 2, 3):
        mod = 3 ** m
        P = syr_trans_matrix(m)
        for x in range(mod):
            assert all(p >= 0 for p in P[x])
            assert sum(P[x]) == Fraction(1)
            for y in range(mod):
                if y % 3 == 0:
                    assert P[x][y] == 0

        Pm = mat_pow(P, m)
        mu = Pm[1 % mod]
        for x in range(mod):
            assert Pm[x] == mu, f"P_{m}^{m} row {x} != mu"

        # Verify stationarity mu * P = mu
        assert vec_mat_mul(mu, P) == mu

        # Verify m steps is minimal for m >= 2 (P_m^(m-1) has distinct rows)
        if m >= 2:
            Pm_prev = mat_pow(P, m - 1)
            assert any(Pm_prev[x] != Pm_prev[0] for x in range(mod))

        if m == 1:
            assert mu == [Fraction(0), Fraction(1, 3), Fraction(2, 3)]
            print(f"[PASS] m = 1 (mod 3): mu_1 = {[str(x) for x in mu]}")
        elif m == 2:
            # Check strict non-uniformity on (Z/9Z)^x
            units = [r for r in range(9) if r % 3 != 0]
            vals = {mu[r] for r in units}
            assert len(vals) > 1, "mu_2 should be non-uniform on units"
            print(f"[PASS] m = 2 (mod 9): mu_2 = {[str(x) for x in mu]}")
            print(f"       mu_2 distinct unit values: {sorted(vals)}")
            print(f"       sum(mu_2) = {sum(mu)}, common denom = {max(x.denominator for x in mu)}")
        elif m == 3:
            units = [r for r in range(27) if r % 3 != 0]
            print(
                f"[PASS] m = 3 (mod 27): m-step nilpotent mixing verified "
                f"(min unit = {float(min(mu[r] for r in units)):.6f}, "
                f"max unit = {float(max(mu[r] for r in units)):.6f}, "
                f"sum = {sum(mu)})"
            )

    # 4. Empirical finite-N odd-integer convergence to mu_1 and mu_2
    N = 100_000
    odd_total = (N + 1) // 2
    for m in (1, 2):
        mod = 3 ** m
        mu = mat_pow(syr_trans_matrix(m), m)[1 % mod]
        counts = [0] * mod
        for n in range(1, N + 1, 2):
            counts[syr_c_iter(3, m, n) % mod] += 1
        max_err = max(abs(counts[r] / odd_total - float(mu[r])) for r in range(mod))
        assert max_err < 0.005, f"Empirical error too large for m={m}: {max_err}"
        print(f"[PASS] Empirical odd density (N={N}, m={m}): max |emp - mu_{m}| = {max_err:.6f}")

    # 5. Exact 5n + 1 comparison mod 5
    mu5_expected = [Fraction(0), Fraction(1, 15), Fraction(2, 15), Fraction(8, 15), Fraction(4, 15)]
    assert sum(mu5_expected) == Fraction(1)
    # Verify exact 1-step Markov matrix mod 5 (L = 4, 2^4 - 1 = 15)
    for x in range(5):
        row = [Fraction(0) for _ in range(5)]
        for y in range(5):
            num = 0
            for a in range(1, 5):
                if ((1 << a) * y) % 5 == (5 * x + 1) % 5:
                    num += 1 << (4 - a)
            row[y] = Fraction(num, 15)
        assert row == mu5_expected
    counts5 = [0] * 5
    for n in range(1, N + 1, 2):
        counts5[syr_c(5, n) % 5] += 1
    assert counts5[0] == 0
    max_err5 = max(abs(counts5[r] / odd_total - float(mu5_expected[r])) for r in range(5))
    assert max_err5 < 0.005
    print(f"[PASS] 5n+1 mod 5 exact stationary mu5 = {[str(x) for x in mu5_expected]}, "
          f"empirical max err (N={N}) = {max_err5:.6f}")


# ============================================================================
# Pillar 2: Exact Logarithmic-Density Calculus & Scaling Invariance
# ============================================================================

def harmonic(N: int) -> Fraction:
    return sum((Fraction(1, n) for n in range(1, N + 1)), Fraction(0))


def log_weight(pred: Callable[[int], bool], N: int) -> Fraction:
    return sum((Fraction(1, n) for n in range(1, N + 1) if pred(n)), Fraction(0))


def verify_pillar2() -> None:
    print("\n=== Pillar 2: Logarithmic-Density Calculus & Scaling Invariance ===")

    # 1. Harmonic growth bounds
    for k in range(0, 11):
        H = harmonic(1 << k)
        assert Fraction(1) + Fraction(k, 2) <= H
    for c in range(1, 7):
        Hc_prev = harmonic(c - 1)
        Hc = harmonic(c)
        for N in range(1, 60):
            diff = harmonic(c * N) - harmonic(N)
            assert diff <= Hc_prev <= Hc
    print("[PASS] Harmonic dyadic lower bound (k=0..10) & shift bound H_{cN}-H_N <= H_{c-1} <= H_c")

    # 2. Exact finite Abel summation identity
    preds: List[Tuple[str, Callable[[int], bool]]] = [
        ("n % 3 == 1", lambda n: n % 3 == 1),
        ("is_square", lambda n: int(n ** 0.5) ** 2 == n),
        ("n % 2 == 1", lambda n: n % 2 == 1),
    ]
    for name, P in preds:
        for N in range(1, 80):
            lhs = log_weight(P, N)
            A = [sum(1 for k in range(1, n + 1) if P(k)) for n in range(N + 1)]
            rhs = Fraction(A[N], N) + sum(
                (Fraction(A[n], n * (n + 1)) for n in range(1, N)),
                Fraction(0),
            )
            assert lhs == rhs, f"Abel failed for {name} at N={N}"
    print("[PASS] Exact finite Abel partial summation verified for N = 1..79")

    # 3. Exact multiplicative dilation identity
    for name, P in preds:
        for c in (1, 2, 3, 5):
            Q = lambda m, c=c, P=P: (m % c == 0) and P(m // c)
            for N in range(0, 50):
                lhs = log_weight(Q, c * N)
                rhs = Fraction(1, c) * log_weight(P, N)
                assert lhs == rhs, f"Dilation failed for {name}, c={c}, N={N}"
    print("[PASS] Exact multiplicative dilation identity verified for c in {1,2,3,5}, N = 0..49")

    # 4. Exact Collatz.step preimage bound
    for name, P in preds:
        P_step = lambda n, P=P: P(collatz_step(n))
        for N in range(1, 100):
            lhs = log_weight(P_step, N)
            even_part = log_weight(lambda n, P=P: n % 2 == 0 and P(n // 2), N)
            odd_part = log_weight(lambda n, P=P: n % 2 == 1 and P(3 * n + 1), N)
            assert lhs == even_part + odd_part
            assert even_part == Fraction(1, 2) * log_weight(P, N // 2)
            assert odd_part <= 4 * log_weight(P, 3 * N + 1)
            assert lhs <= Fraction(1, 2) * log_weight(P, N // 2) + 4 * log_weight(P, 3 * N + 1)
    print("[PASS] Exact Collatz.step preimage log-weight bound verified for N = 1..99")


def main() -> None:
    t0 = time.perf_counter()
    verify_pillar1()
    verify_pillar2()
    dt = time.perf_counter() - t0
    print(f"\nALL WAVE 19E CHECKS PASSED in {dt:.3f}s")


if __name__ == "__main__":
    main()
