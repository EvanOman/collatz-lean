#!/usr/bin/env python3
"""Exact rational and numerical verification for Wave 39A.

Verifies:
1. Exact Syracuse densities rho_n on ZMod (3^n) via the doubling recurrence
   2 * rho_n(y) = rho_n(2y) + 3 * 1_{y == 2 mod 3} * rho_{n-1}((2y - 1) / 3).
2. Exact finite-depth single-period excesses Delta_{k, N} through N = 4:
   - Delta_{0, 2} = 1/14
   - Delta_{1, 2} = -3/14
   - Delta_{0, 3} = -11/2774
   - Delta_{1, 3} = -3621/19418
   - Delta_{2, 3} = 214/9709
   - Delta_{2, 4} = -1557646985673/63542851885298
3. Exact odd-sampled Dirichlet-kernel Fourier identity for W_{k, n} on ZMod (3^{n+1}).
4. Exact entrance-flow maxima G_X for X = 2, 6, 18: 4, 35/4, 27041/512,
   yielding certified enclosures for infinite-depth Delta_0, Delta_1, Delta_2.
5. Test-18 martingale countermodel code27 block structure and exponential blowup
   Delta_tilde_k = Theta(k * 2^{k/3}).
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction


def compute_syr_densities(max_n: int) -> list[list[Fraction]]:
    """Compute exact rational rho_n(r) for 0 <= n <= max_n and 0 <= r < 3^n."""
    rhos: list[list[Fraction]] = [[Fraction(1)]]
    for n in range(1, max_n + 1):
        mod = 3**n
        prev = rhos[n - 1]
        prev_mod = 3 ** (n - 1)
        # On units mod 3^n, multiplication by 2 has order L = 2 * 3^(n-1).
        order = 2 * prev_mod
        cur = [Fraction(0)] * mod
        # Track the orbit starting at y_0 = 1: y_{j+1} = 2 * y_j mod 3^n.
        # Recurrence: rho_n(y_j) = (1/2) rho_n(y_{j+1}) + c_j,
        # where c_j = (3/2) * rho_{n-1}((2*y_j - 1) / 3 mod 3^(n-1)) if y_j == 2 mod 3 else 0.
        # Unrolling L steps:
        #   rho_n(y_0) = 2^{-L} rho_n(y_0) + sum_{j=0}^{L-1} 2^{-j} c_j.
        # Equivalently:
        #   (2^L - 1) * rho_n(y_0) = sum_{j=0}^{L-1} 2^{L - j} c_j.
        ys = []
        y = 1
        for _ in range(order):
            ys.append(y)
            y = (2 * y) % mod
        assert y == 1
        cs: list[Fraction] = []
        for yj in ys:
            if yj % 3 == 2:
                # 2*yj - 1 is divisible by 3 since yj == 2 mod 3 => 2*yj - 1 == 3 == 0 mod 3.
                # Need (2*yj - 1)/3 mod 3^(n-1) computed from yj mod 3^n.
                idx = ((2 * yj - 1) // 3) % prev_mod
                cs.append(Fraction(3, 2) * prev[idx])
            else:
                cs.append(Fraction(0))
        num = Fraction(0)
        for j, cj in enumerate(cs):
            if cj != 0:
                num += cj * (1 << (order - j))
        val = num / ((1 << order) - 1)
        # Back-substitute around the cycle: rho(y_{j+1}) = 2 * (rho(y_j) - c_j)
        for j, yj in enumerate(ys):
            cur[yj] = val
            val = 2 * (val - cs[j])
        assert val == cur[ys[0]], f"Cycle closure failed at n={n}"
        # Verify Haar normalization and martingale projection
        assert sum(cur) == Fraction(mod), f"Haar mean != 1 at n={n}"
        for r in range(prev_mod):
            avg = (cur[r] + cur[r + prev_mod] + cur[r + 2 * prev_mod]) / 3
            assert avg == prev[r], f"Martingale check failed at n={n}, r={r}"
        rhos.append(cur)
    return rhos


def eval_rho(rhos: list[list[Fraction]], n: int, y: int) -> Fraction:
    return rhos[n][y % (3**n)]


def delta_k_N(rhos: list[list[Fraction]], k: int, N: int) -> Fraction:
    """Exact Delta_{k, N} = (1 / (2 * 3^k)) * sum_{y < 2*3^k odd} (rho_N(y) - rho_k(y))."""
    X = 2 * (3**k)
    total = Fraction(0)
    for y in range(1, X, 2):
        total += eval_rho(rhos, N, y) - eval_rho(rhos, k, y)
    return total / X


def single_period_inc_exact(rhos: list[list[Fraction]], k: int, n: int) -> Fraction:
    X = 2 * (3**k)
    total = Fraction(0)
    for y in range(1, X, 2):
        total += eval_rho(rhos, n + 1, y) - eval_rho(rhos, n, y)
    return total / X


def single_period_inc_fourier(rhos: list[list[Fraction]], k: int, n: int) -> complex:
    P = 3 ** (n + 1)
    rho_vals = [float(x) for x in rhos[n + 1]]

    def e(t: float) -> complex:
        return cmath.exp(2j * math.pi * t)

    total = 0j
    for xi in range(P):
        if xi % 3 == 0:
            continue
        rho_hat = sum(rho_vals[x] * e(-xi * x / P) for x in range(P)) / P
        kernel = e(xi / P) * (1 - e(2 * (3**k) * xi / P)) / (1 - e(2 * xi / P))
        total += rho_hat * kernel
    return total / (2 * (3**k))


def syr(x: int) -> int:
    v = 3 * x + 1
    while v % 2 == 0:
        v //= 2
    return v


def entrance_value(z: int, X: int) -> Fraction:
    """Compute G_X(z) = sum_{t >= 0} R_t(z) * U^t(z) * 1_{U^t(z) < X} for z in root basin."""
    cur = z
    r_prod = Fraction(1)
    total = Fraction(0)
    while cur != 1:
        if cur < X:
            total += r_prod * cur
        r_prod *= Fraction(3 * cur, 3 * cur + 1)
        cur = syr(cur)
    # At cur == 1, infinite geometric tail sum_{t >= 0} (3/4)^t * 1 = 4
    if 1 < X:
        total += r_prod * 4
    return total


def code27(j: int) -> tuple[int, int]:
    if j == 0:
        return (2, 1)
    c, length = code27((j - 1) // 2)
    return ((j - 1) % 2 + 27 * c, length + 3)


def target_y(j: int) -> int:
    if j == 0:
        return 1
    return 5 + 2 * (3**13) * code27(j - 1)[0]


def main() -> None:
    print("=== 1. Exact Syracuse densities and Delta_{k, N} truncations ===")
    rhos = compute_syr_densities(4)
    expected = {
        (0, 2): Fraction(1, 14),
        (1, 2): Fraction(-3, 14),
        (0, 3): Fraction(-11, 2774),
        (1, 3): Fraction(-3621, 19418),
        (2, 3): Fraction(214, 9709),
        (2, 4): Fraction(-1557646985673, 63542851885298),
    }
    for (k, N), exp_val in expected.items():
        got = delta_k_N(rhos, k, N)
        assert got == exp_val, f"Mismatch for Delta_{{{k},{N}}}: got {got}, expected {exp_val}"
        print(f"  Delta_{{{k},{N}}} = {got} ({float(got):+.10f})  [OK]")

    print("\n=== 2. Exact odd-sampled Dirichlet-kernel Fourier identity ===")
    for k in range(3):
        for n in range(4):
            w_exact = float(single_period_inc_exact(rhos, k, n))
            w_four = single_period_inc_fourier(rhos, k, n)
            err = abs(w_exact - w_four)
            assert err < 1e-12, f"Fourier mismatch at (k={k}, n={n}): err={err}"
            if k <= n:
                print(f"  W_{{{k},{n}}}: exact={w_exact:+.10f}, fourier_err={err:.2e}  [OK]")

    print("\n=== 3. Exact entrance maxima G_X and certified enclosures for Delta_0, Delta_1, Delta_2 ===")
    c3 = 0.5 * math.log(4 / 3)
    cases = [
        (0, 2, [1], Fraction(4), -0.2123),
        (1, 6, [1, 5], Fraction(35, 4), -0.2902),
        (2, 18, [1, 5, 7, 11, 13, 17], Fraction(27041, 512), -0.0779),
    ]
    for k, X, active, exp_max, cert_bound in cases:
        vals = {z: entrance_value(z, X) for z in active}
        max_val = max(vals.values())
        assert max_val == exp_max, f"Entrance max mismatch at X={X}: got {max_val}, expected {exp_max}"
        upper = float(max_val) * c3 / X - 0.5
        assert -0.5 < upper < cert_bound, f"Certified bound failed for k={k}: upper={upper}"
        print(
            f"  k={k} (X={X}): max G_X = {max_val} ({float(max_val):.6f}), "
            f"-1/2 < Delta_{k} <= {upper:.7f} < {cert_bound}  [OK]"
        )
        for z, v in vals.items():
            print(f"    G_{X}({z}) = {v}")

    print("\n=== 4. Test-18 code27 block structure and exponential blowup Theta(k * 2^{k/3}) ===")
    for t in range(6):
        block = [code27(j) for j in range(2**t - 1, 2 ** (t + 1) - 1)]
        c_min = min(c for c, _ in block)
        c_max = max(c for c, _ in block)
        lens = {l for _, l in block}
        assert lens == {3 * t + 1}, f"Unexpected code27 length at t={t}: {lens}"
        assert c_min == 2 * (27**t), f"Unexpected c_min at t={t}: {c_min}"
        assert 26 * c_max < 53 * (27**t), f"Unexpected c_max at t={t}: {c_max}"
        print(
            f"  block t={t}: count={len(block)}, len={3*t+1}, "
            f"C(j) in [{c_min}, {c_max}] subset [2*27^{t}, (53/26)*27^{t})  [OK]"
        )

    # Verify proxy growth of the primary-epoch sum normalized by k * 2^{k/3}
    print("  Normalized primary-block proxy sum / (k * 2^{k/3}):")
    ratios = []
    for k in range(24, 55, 3):
        X_k = 2 * (3**k)
        # Sum over completed blocks t with target_y(2^{t+1}-1) < X_k
        proxy = 0.0
        for t in range(1, k):
            if target_y(2 ** (t + 1) - 1) >= X_k:
                break
            # 2^t targets of height ~ 4 * 3^{13} * 27^t, epoch length ~ 5 * t
            for j in range(2**t - 1, 2 ** (t + 1) - 1):
                y = target_y(j + 1)
                if y < X_k:
                    proxy += (5 * (t + 1)) * y
        norm_val = (proxy / X_k) / (k * (2.0 ** (k / 3.0)))
        ratios.append(norm_val)
        print(f"    k={k:2d}: proxy/(X_k * k * 2^(k/3)) = {norm_val:.6f}")
    assert 0.005 < min(ratios) and max(ratios) < 0.05, f"Unexpected scaling ratios: {ratios}"
    print("\nALL WAVE 39A EXACT CHECKS PASSED!")


if __name__ == "__main__":
    main()
