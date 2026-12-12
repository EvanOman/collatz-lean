#!/usr/bin/env python3
"""
Wave 41A numerical verification script:
  1. Exact geometric boundary B_3(ell) decay ||B_3(ell)|| <= 1 / |tau_ell|
     and zero-oscillation identity omega_ell^n * (2 * 3^n)^{i tau_ell} = 1.
  2. Exact factorization C_3(ell) = (1 - omega_ell) * Z_{rho_1}(ell) for ell != 0,
     Cesaro mean (1/(2L+1)) sum_{|ell|<=L} C_3(ell) -> 1, and prime-product
     P_P(ell) growth for both C_3(ell) and I_0(ell) (hence W_ell).
  3. Resonant frequency set R = {ell >= 2 : ||ell log_2 3|| < 1/(log(2+ell))^2},
     decay ||C_3(ell)|| <= C * ||ell log_2 3|| * log(2+ell) -> 0 along R.
  4. Fejer kernel algebraic identity K_M(theta) * |1 - e^{-2 pi i theta}|^2 <= 4/M
     and Fejer weight sum W_L = (1/L) sum_{|ell|<L} (1 - |ell|/L) K_M(ell log_2 3) -> 1.
"""

import cmath
import math
import sys

LOG2 = math.log(2.0)
LOG3 = math.log(3.0)
ALPHA = LOG3 / LOG2  # log_2(3)


def dist_to_int(x: float) -> float:
    return abs(x - round(x))


def tau(ell: int) -> float:
    return 2.0 * math.pi * ell / LOG2


def omega(ell: int) -> complex:
    return cmath.exp(-1j * tau(ell) * LOG3)


def B3(ell: int) -> complex:
    if ell == 0:
        return 0.5 * math.log(4.0 / 3.0)
    return (omega(ell) - 1.0) / (2j * tau(ell))


def zeta_residue_lim(r: int, ell: int, N: int = 2000) -> complex:
    """Euler-Maclaurin regularized sum_{y = r mod 6} y^{-(1 - i tau_ell)}."""
    t = tau(ell)
    s = complex(1.0, -t)
    # Sum k = 0 .. N-1 for y = 6k + r
    tot = sum((6 * k + r) ** (-s) for k in range(N))
    # Subtract (1/6) * (6N)^{i t} / (i t)
    X = 6.0 * N
    tot -= (1.0 / 6.0) * cmath.exp(1j * t * math.log(X)) / (1j * t)
    return tot


def Z_rho1(ell: int, N: int = 2000) -> complex:
    return zeta_residue_lim(1, ell, N) + 2.0 * zeta_residue_lim(5, ell, N)


def C3_factorized(ell: int, N: int = 2000) -> complex:
    if ell == 0:
        return complex(0.5 * math.log(4.0 / 3.0), 0.0)
    return (1.0 - omega(ell)) * Z_rho1(ell, N)


def C3_direct(ell: int, N: int = 4000) -> complex:
    """Direct period-6 sum_{k<N} sum_{r in {1,3,5}} (rho_1(x) x^{-s} - (x+1/3)^{-s})."""
    t = tau(ell)
    s = complex(1.0, -t)
    tot = 0j
    for k in range(N):
        x1 = 6 * k + 1
        x3 = 6 * k + 3
        x5 = 6 * k + 5
        tot += (x1 ** (-s) - (x1 + 1.0 / 3.0) ** (-s))
        tot += (0.0 - (x3 + 1.0 / 3.0) ** (-s))
        tot += (2.0 * (x5 ** (-s)) - (x5 + 1.0 / 3.0) ** (-s))
    return tot


def I0_direct(ell: int, N: int = 4000) -> complex:
    """Direct period-6 sum of fullDyadicMellin 0 ell = sum chi_3(x) x^{-(1 - i tau)}."""
    t = tau(ell)
    s = complex(1.0, -t)
    tot = 0j
    for k in range(N):
        x3 = 6 * k + 3
        x5 = 6 * k + 5
        tot += -(x3 ** (-s)) + (x5 ** (-s))
    return tot


def prime_product_poly(primes: list[int], ell: int) -> float:
    t = tau(ell)
    prod = 1.0
    for p in primes:
        prod *= 1.0 + math.cos(t * math.log(p))
    return prod


def fejer_kernel(M: int, theta: float) -> float:
    z = cmath.exp(2j * math.pi * theta)
    if abs(1.0 - z) < 1e-13:
        return float(M)
    s = (1.0 - z ** M) / (1.0 - z)
    return (abs(s) ** 2) / M


def main() -> int:
    print("=== Wave 41A Numerical Verification ===")

    # 1. Geometric boundary B_3(ell)
    print("\n[1] Geometric boundary B_3(ell) & zero-oscillation identity:")
    for ell in [1, 2, 5, 12, 41, 53]:
        b = B3(ell)
        bound = 1.0 / abs(tau(ell))
        assert abs(b) <= bound + 1e-12, f"B3 bound failed at ell={ell}"
        for n in [0, 1, 5, 17]:
            osc = (omega(ell) ** n) * cmath.exp(1j * tau(ell) * math.log(2.0 * (3 ** n)))
            assert abs(osc - 1.0) < 1e-10, f"zero-oscillation failed at ell={ell}, n={n}"
        print(f"  ell={ell:2d}: |B_3(ell)|={abs(b):.6e} <= 1/|tau_ell|={bound:.6e}")

    # 2. Exact factorization C_3(ell) = (1 - omega_ell) * Z_{rho_1}(ell)
    print("\n[2] Exact factorization C_3(ell) = (1 - omega_ell) * Z_{rho_1}(ell):")
    for ell in [1, 2, 3, 5, 12, 41, 53]:
        c_dir = C3_direct(ell, N=5000)
        c_fac = C3_factorized(ell, N=2000)
        diff = abs(c_dir - c_fac)
        assert diff < 5e-3, f"C3 factorization mismatch at ell={ell}: {diff}"
        print(
            f"  ell={ell:2d}: direct={c_dir.real:+.6f}{c_dir.imag:+.6f}j, "
            f"factored={c_fac.real:+.6f}{c_fac.imag:+.6f}j, diff={diff:.2e}"
        )

    # 3. Cesaro mean of C_3(ell) -> 1 and prime-product P_P(ell) growth
    print("\n[3] Cesaro mean of C_3(ell) -> 1 & prime-product P_P(ell) lower bounds:")
    L = 250
    c3_vals = {0: C3_factorized(0)}
    for ell in range(1, L + 1):
        v = C3_factorized(ell, N=800)
        c3_vals[ell] = v
        c3_vals[-ell] = v.conjugate()

    cesaro_c3 = sum(c3_vals[ell] for ell in range(-L, L + 1)) / (2 * L + 1)
    print(f"  Cesaro mean of C_3(ell) (|ell|<={L}): {cesaro_c3.real:.6f} (target: 1.0)")
    assert abs(cesaro_c3.real - 1.0) < 0.05

    primes = [5, 7, 11, 13]
    mean_P = sum(prime_product_poly(primes, ell) for ell in range(-L, L + 1)) / (2 * L + 1)
    mean_C3_P = (
        sum(c3_vals[ell] * prime_product_poly(primes, ell) for ell in range(-L, L + 1))
        / (2 * L + 1)
    )
    euler_lb = 1.0
    for p in primes:
        euler_lb *= 1.0 + 1.0 / (2.0 * p)
    print(
        f"  P={primes}: mean(P_P)={mean_P:.5f} (target 1), "
        f"Re mean(C_3*P_P)={mean_C3_P.real:.5f} >= prod(1+1/(2p))={euler_lb:.5f}"
    )
    assert abs(mean_P - 1.0) < 0.05
    assert mean_C3_P.real > euler_lb - 0.1

    # Also verify I_0(ell) * omega_ell * P_P(ell) -> -(1/3) * prod(1 + 1/(2p))
    i0_vals = {0: I0_direct(0, N=600)}
    for ell in range(1, L + 1):
        v = I0_direct(ell, N=600)
        i0_vals[ell] = v
        i0_vals[-ell] = v.conjugate()
    mean_I0_wP = (
        sum(
            i0_vals[ell] * omega(ell) * prime_product_poly(primes, ell)
            for ell in range(-L, L + 1)
        )
        / (2 * L + 1)
    )
    target_i0 = -(1.0 / 3.0) * euler_lb
    print(
        f"  Re mean(I_0*omega*P_P)={mean_I0_wP.real:.5f} (target -(1/3)*prod(1+1/(2p))={target_i0:.5f})"
    )
    assert abs(mean_I0_wP.real - target_i0) < 0.1

    # 4. Resonant set R and decay of C_3(ell) along R
    print("\n[4] Resonant set R and C_3(ell) -> 0 along R:")
    convergents = [12, 41, 53, 306, 665, 15601]
    for ell in convergents:
        d = dist_to_int(ell * ALPHA)
        thresh = 1.0 / (math.log(2.0 + ell) ** 2)
        in_R = d < thresh
        c_val = C3_factorized(ell, N=min(max(2000, ell), 20000))
        ratio = abs(c_val) / (d * math.log(2.0 + ell)) if d > 0 else 0.0
        print(
            f"  ell={ell:5d}: ||ell*log2(3)||={d:.3e}, thresh={thresh:.3e}, "
            f"in_R={in_R}, |C_3(ell)|={abs(c_val):.3e}, |C_3|/(d*log(2+ell))={ratio:.3f}"
        )
        if in_R:
            assert abs(c_val) < 0.25

    # 5. Fejer kernel identity and weight sum W_L -> 1
    print("\n[5] Fejer kernel algebraic identity & weight sum W_L -> 1:")
    for M in [5, 12, 25]:
        max_prod = 0.0
        for k in range(1, 200):
            th = k * ALPHA
            val = fejer_kernel(M, th) * (abs(1.0 - cmath.exp(-2j * math.pi * th)) ** 2)
            assert val <= 4.0 / M + 1e-12
            if val > max_prod:
                max_prod = val
        print(f"  M={M:2d}: max K_M(theta)|1 - e^(-2pi i theta)|^2 = {max_prod:.6f} <= 4/M = {4.0/M:.6f}")

    for L_test in [200, 1000, 5000]:
        M_test = max(1, int(L_test ** 0.1))
        # Exact dual formula: W_L = sum_{|j|<M} (1 - |j|/M) * (1/L) * K_L(j * ALPHA)
        W_L = 0.0
        for j in range(-(M_test - 1), M_test):
            W_L += (1.0 - abs(j) / M_test) * (fejer_kernel(L_test, j * ALPHA) / L_test)
        print(f"  L={L_test:4d}, M={M_test}: W_L = {W_L:.8f} (target: 1.0)")
        assert abs(W_L - 1.0) < 0.05

    print("\nALL WAVE 41A NUMERICAL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
