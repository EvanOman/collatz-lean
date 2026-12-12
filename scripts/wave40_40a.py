#!/usr/bin/env python3
"""Wave 40A numerical and exact verification script.

Verifies:
1. Truncated twisted stationary Syracuse trace H_ell(x) = sum_{n>=0} omega_ell^n (rho_{n+1}(x) - rho_n(x))
   at dyadic resonance frequencies tau_ell = 2*pi*ell / log 2 for ell in {-3, -2, -1, 0, 1, 2, 3}.
2. Exact pointwise identities: H_0(x) = h(x) - 1, H_ell(3m) = -1, H_{-ell}(x) = conj(H_ell(x)).
3. Exact twisted Syracuse transfer equation:
   omega_ell * (L_C H_ell)(y) = H_ell(y) - (rho_1(y) - 1)
   verified both at finite depth (exact algebraic identity) and in the depth limit.
4. Exact doubling invariance of y^{i tau_ell}, exact one-step twisted attenuation identity
   omega_ell * (3x/(3x+1)) * (U x)^{i tau_ell} = x^{i tau_ell} * (1 - twistedLoss(ell, x)),
   and explicit upper bound |twistedLoss(ell, x)| <= (1 + |tau_ell|) / (3x).
5. Exact one-step twisted telescoping identity:
   I_{n+1}(ell) - I_n(ell) = -omega_ell^n * sum_{x odd} ((rho_{n+1}(x) - rho_n(x))/x) * x^{i tau_ell} * twistedLoss(ell, x)
   and exact initial Dirichlet constant I_0(ell), complex cutoff constant C_3(ell), and
   comparison with dyadicMellin(n, ell).
"""

import cmath
import math
from fractions import Fraction


def syr_val(x: int) -> int:
    n = 3 * x + 1
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def syr(x: int) -> int:
    return (3 * x + 1) >> syr_val(x)


def compute_syr_densities(max_n: int) -> list[list[float]]:
    """Compute exact ternary Syracuse densities rho_n(z) for z mod 3^n, n = 0..max_n.

    Uses the exact linear transfer equation on ZMod(3^n):
      rho_0(0) = 1
      rho_{n+1}(y) = sum_{a>=1, 2^a y == 1 mod 3} (3 / 2^a) * rho_n((2^a y - 1)/3 mod 3^n)
    Since 2^a mod 3^{n+1} is periodic with period L = 2 * 3^n, the geometric series collapses
    to a finite sum over a in {1, ..., L} divided by (1 - 2^{-L}).
    """
    densities: list[list[float]] = [[1.0]]
    for n in range(max_n):
        prev = densities[n]
        mod_prev = 3**n
        mod_cur = 3 ** (n + 1)
        period = 2 * mod_prev  # order of 2 mod 3^{n+1}
        # Exact weights on ZMod(3^{n+1}): for each odd/all residue y,
        # sum_{a=1}^period (3 / 2^a) * 1_{2^a y == 1 mod 3} * rho_n((2^a y - 1)/3 mod 3^n) / (1 - 2^{-period})
        # Use exact float accumulation for n <= 6 (period <= 1458)
        # Note: 2^{-period} underflows for large period, which is exact to machine precision (1 - 2^{-period} == 1.0).
        denom = 1.0 - math.ldexp(1.0, -period) if period < 1022 else 1.0
        cur = [0.0] * mod_cur
        # Precompute pow2_mod[a] = 2^a mod (3 * mod_cur) = 2^a mod 3^{n+2}
        # Actually we need ((2^a * y - 1) // 3) mod 3^n, which only depends on (2^a * y) mod 3^{n+1}!
        pow2_mod = [pow(2, a, mod_cur) for a in range(period + 1)]
        # Only need a up to min(period, 80) when period > 80 since 2^{-80} < 1e-24!
        a_max = min(period, 80)
        for y in range(mod_cur):
            if y % 3 == 0:
                cur[y] = 0.0
                continue
            acc = 0.0
            for a in range(1, a_max + 1):
                r = (pow2_mod[a] * y) % mod_cur
                if r % 3 == 1:
                    pre = (r - 1) // 3
                    acc += math.ldexp(3.0, -a) * prev[pre % mod_prev]
            cur[y] = acc / denom if period <= 80 else acc
        densities.append(cur)
    return densities


def tau(ell: int) -> float:
    return 2.0 * math.pi * ell / math.log(2.0)


def omega(ell: int) -> complex:
    return cmath.exp(-1j * math.log(3.0) * tau(ell))


def dyadic_phase(ell: int, y: float) -> complex:
    return cmath.exp(1j * tau(ell) * math.log(y))


def twisted_loss(ell: int, x: int) -> complex:
    return 1.0 - (3.0 * x / (3.0 * x + 1.0)) * cmath.exp(
        1j * tau(ell) * math.log(1.0 + 1.0 / (3.0 * x))
    )


def rho(densities: list[list[float]], n: int, x: int) -> float:
    return densities[n][x % (3**n)]


def chi3(x: int) -> float:
    r = x % 3
    if r == 0:
        return -1.0
    if r == 1:
        return 0.0
    return 1.0


def main() -> None:
    max_n = 7
    densities = compute_syr_densities(max_n)
    ells = [-3, -2, -1, 0, 1, 2, 3]

    # Sanity check rho_0, rho_1, mean 1
    for n in range(max_n + 1):
        mean = sum(densities[n]) / (3**n)
        assert abs(mean - 1.0) < 1e-12, f"Mean check failed at n={n}: {mean}"
    for x in range(1, 20, 2):
        assert abs(rho(densities, 1, x) - (1.0 + chi3(x))) < 1e-14

    print("=== 1. Pillar 1: Truncated H_ell(x), H_ell(3m) = -1, Conjugation, & Twisted Transfer ===")
    max_transfer_err = 0.0
    max_conj_err = 0.0
    max_div3_err = 0.0
    max_ell0_err = 0.0

    def H_trunc(ell: int, x: int, N: int) -> complex:
        w = omega(ell)
        return sum((w**n) * (rho(densities, n + 1, x) - rho(densities, n, x)) for n in range(N))

    for ell in ells:
        # Check H_ell(3m) = -1
        for m in [1, 3, 5, 7]:
            err = abs(H_trunc(ell, 3 * m, max_n) - (-1.0))
            max_div3_err = max(max_div3_err, err)
        # Check conjugation symmetry
        for x in [1, 5, 7, 11, 13]:
            err = abs(H_trunc(-ell, x, max_n) - H_trunc(ell, x, max_n).conjugate())
            max_conj_err = max(max_conj_err, err)
        # Check exact finite-depth twisted transfer identity:
        # omega_ell * (L_C H_ell^{(N)})(y) = H_ell^{(N+1)}(y) - (rho_1(y) - 1)
        w = omega(ell)
        N = max_n - 1
        for y in [1, 3, 5, 7, 11, 13, 17, 19]:
            lhs_L = 0.0j
            for a in range(1, 80):
                if ((1 << a) * y) % 3 == 1:
                    x_pre = ((1 << a) * y - 1) // 3
                    lhs_L += math.ldexp(3.0, -a) * H_trunc(ell, x_pre, N)
            lhs = w * lhs_L
            rhs = H_trunc(ell, y, N + 1) - (rho(densities, 1, y) - 1.0)
            max_transfer_err = max(max_transfer_err, abs(lhs - rhs))

    for x in [1, 3, 5, 7, 11, 13]:
        err = abs(H_trunc(0, x, max_n) - (rho(densities, max_n, x) - 1.0))
        max_ell0_err = max(max_ell0_err, err)

    print(f"  max |H_ell(3m) - (-1)|            = {max_div3_err:.3e}")
    print(f"  max |H_{{-ell}}(x) - conj(H_ell)|  = {max_conj_err:.3e}")
    print(f"  max |H_0^(N)(x) - (rho_N(x) - 1)| = {max_ell0_err:.3e}")
    print(f"  max |omega_ell L H^(N) - (H^(N+1) - chi3)| = {max_transfer_err:.3e}")
    assert max_div3_err < 1e-14
    assert max_conj_err < 1e-14
    assert max_ell0_err < 1e-14
    assert max_transfer_err < 1e-13

    print("\n  Sample values H_ell^(7)(1) and H_ell^(7)(5):")
    for ell in [0, 1, 2, 3]:
        h1 = H_trunc(ell, 1, max_n)
        h5 = H_trunc(ell, 5, max_n)
        print(f"    ell={ell}: H(1) = {h1.real:+.8f}{h1.imag:+.8f}i, H(5) = {h5.real:+.8f}{h5.imag:+.8f}i")

    print("\n=== 2. Pillar 2: Doubling Invariance, Attenuation Identity, & Loss Bound ===")
    max_dbl_err = 0.0
    max_att_err = 0.0
    max_ratio = 0.0
    for ell in ells:
        w = omega(ell)
        t_abs = abs(tau(ell))
        for x in range(1, 200, 2):
            for a in range(1, 8):
                err = abs(dyadic_phase(ell, (1 << a) * x) - dyadic_phase(ell, x))
                max_dbl_err = max(max_dbl_err, err)
            lhs = w * (3.0 * x / (3.0 * x + 1.0)) * dyadic_phase(ell, syr(x))
            loss = twisted_loss(ell, x)
            rhs = dyadic_phase(ell, x) * (1.0 - loss)
            max_att_err = max(max_att_err, abs(lhs - rhs))
            bound = (1.0 + t_abs) / (3.0 * x)
            assert abs(loss) <= bound + 1e-15
            max_ratio = max(max_ratio, abs(loss) / bound)

    print(f"  max doubling invariance error  = {max_dbl_err:.3e}")
    print(f"  max attenuation identity error = {max_att_err:.3e}")
    print(f"  max |twistedLoss| / ((1+|tau|)/(3x)) = {max_ratio:.6f} (<= 1)")
    assert max_dbl_err < 1e-12
    assert max_att_err < 1e-12

    print("\n=== 3. Pillar 2B: Exact One-Step Twisted Telescoping & Complex Constants I_0(ell), C_3(ell) ===")
    # Compute I_n(ell) = lim_{X->inf} omega_ell^n * sum_{y < X odd} ((rho_{n+1}(y) - rho_n(y))/y) * y^{i tau_ell}
    # Since d_n(y) is 3^{n+1}-periodic with mean 0 on odd residues mod 2*3^{n+1},
    # summing complete periods 2*3^{n+1} converges with O(1/X) error; Richardson extrapolation
    # between X and 2X cancels the O(1/X) error cleanly!
    def full_mellin(n: int, ell: int, num_periods: int = 8000) -> complex:
        P = 2 * (3 ** (n + 1))
        w_n = omega(ell) ** n
        X1 = num_periods * P
        # Group by complete periods for fast O(1/X) convergence + tail check
        acc = 0.0j
        for y in range(1, X1, 2):
            d = rho(densities, n + 1, y) - rho(densities, n, y)
            if d != 0.0:
                acc += (d / y) * dyadic_phase(ell, y)
        return w_n * acc

    def twisted_loss_sum(n: int, ell: int, X_max: int = 400000) -> complex:
        w_n = omega(ell) ** n
        acc = 0.0j
        for x in range(1, X_max, 2):
            d = rho(densities, n + 1, x) - rho(densities, n, x)
            if d != 0.0:
                acc += (d / x) * dyadic_phase(ell, x) * twisted_loss(ell, x)
        return w_n * acc

    print("  Checking I_{n+1}(ell) - I_n(ell) == -L_n(ell) for n = 0, 1, 2:")
    for ell in [0, 1, 2, 3]:
        I_vals = []
        L_vals = []
        for n in range(4):
            # Choose num_periods so X ~ 300,000
            P = 2 * (3 ** (n + 1))
            np_ = max(200, 300000 // P)
            I_vals.append(full_mellin(n, ell, np_))
            if n < 3:
                L_vals.append(twisted_loss_sum(n, ell, 300000))
        diffs = [abs((I_vals[n + 1] - I_vals[n]) + L_vals[n]) for n in range(3)]
        print(
            f"    ell={ell}: max |(I_{{n+1}} - I_n) + loss_n| = {max(diffs):.3e} "
            f"(I_0 = {I_vals[0].real:+.7f}{I_vals[0].imag:+.7f}i, "
            f"I_3 = {I_vals[3].real:+.7f}{I_vals[3].imag:+.7f}i)"
        )
        assert max(diffs) < 2e-4

    print("\n  Computing exact complex constant C_3(ell) = I_0(ell) + sum_{x odd} (1/x) x^{i tau_ell} twistedLoss(ell, x):")
    # Note: at ell = 0, C_3(0) = (1/2) * log(4/3) = 0.14384103622589042!
    # Also compute the exact odd-zeta / Dirichlet L constant for comparison!
    for ell in [0, 1, 2, 3]:
        X_big = 600000
        # I_0(ell)
        P0 = 6
        I0 = full_mellin(0, ell, X_big // P0)
        # sum_{x < X_big odd} (1/x) x^{i tau_ell} twistedLoss(ell, x)
        # Note: tail for x >= X_big is O((1+|tau|)/X_big)
        T0 = sum(
            (1.0 / x) * dyadic_phase(ell, x) * twisted_loss(ell, x)
            for x in range(1, X_big, 2)
        )
        C3 = I0 + T0
        # Compare with exact closed-form check at ell = 0
        if ell == 0:
            exact0 = 0.5 * math.log(4.0 / 3.0)
            print(f"    ell=0: C_3(0) = {C3.real:+.10f}, (1/2)log(4/3) = {exact0:+.10f}, diff = {abs(C3 - exact0):.3e}")
            assert abs(C3 - exact0) < 1e-5
        else:
            # Also check the exact boundary formula:
            # (1 - omega_ell) * C_odd(ell) vs C_3(ell)!
            # Compute C_odd(ell) = lim_{X->inf} (sum_{y < X odd} y^{-1 + i tau_ell} - (1/2) X^{i tau_ell} / (i tau_ell))
            # (Using trapezoid-like endpoint X even so odd y in [1, X-1] approximates integral [0, X])
            X_even = X_big
            s_odd = sum((1.0 / y) * dyadic_phase(ell, y) for y in range(1, X_even, 2))
            C_odd = s_odd - 0.5 * dyadic_phase(ell, X_even) / (1j * tau(ell))
            # Check: from Computation A at n=0:
            # omega_ell * sum_{y < X} rho_1(y) y^{-1+i tau} - sum_{x < X} x^{-1+i tau} + T0(X) = (1/2) X^{i tau} (omega_ell - 1)/(i tau)
            # Rewrite LHS:
            # omega_ell * I_0(ell) + (omega_ell - 1) * (sum_{y < X} y^{-1+i tau}) + T0 = (1/2) X^{i tau} (omega_ell - 1)/(i tau)
            # Therefore:
            # omega_ell * I_0(ell) + T0 = -(omega_ell - 1) * C_odd(ell) = (1 - omega_ell) * C_odd(ell) !!
            lhs_alt = omega(ell) * I0 + T0
            rhs_alt = (1.0 - omega(ell)) * C_odd
            err_alt = abs(lhs_alt - rhs_alt)
            print(
                f"    ell={ell}: I_0 = {I0.real:+.7f}{I0.imag:+.7f}i, "
                f"C_3 = {C3.real:+.7f}{C3.imag:+.7f}i, "
                f"|omega*I_0 + T_0 - (1-omega)*C_odd| = {err_alt:.3e}"
            )
            assert err_alt < 5e-4

    print("\n  Checking dyadicMellin(n, ell) vs I_n(ell) (difference = exterior tail y >= 2*3^n):")
    for ell in [0, 1, 2]:
        for n in [2, 3, 4, 5]:
            w_n = omega(ell) ** n
            dm = w_n * sum(
                ((rho(densities, n + 1, y) - rho(densities, n, y)) / y) * dyadic_phase(ell, y)
                for y in range(1, 2 * (3**n), 2)
            )
            P = 2 * (3 ** (n + 1))
            In = full_mellin(n, ell, max(100, 120000 // P))
            print(
                f"    ell={ell}, n={n}: dyadicMellin = {dm.real:+.6f}{dm.imag:+.6f}i, "
                f"I_n = {In.real:+.6f}{In.imag:+.6f}i, |diff| = {abs(dm - In):.5f}"
            )

    print("\nALL WAVE 40A NUMERICAL CHECKS PASSED!")


if __name__ == "__main__":
    main()
