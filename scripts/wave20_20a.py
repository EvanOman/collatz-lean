#!/usr/bin/env python3
"""Wave 20A exact arithmetic verification script.

Verifies using exact Python int / Fraction arithmetic (plus high-precision complex
checks for Fourier Eq. 6.1 and Parseval where transcendental e^{2 pi i k / 3^m}
appears):
1. Exact 3-adic Syracuse Markov transition kernel P_m and stationary measure taoMu m
   for m = 1, 2, 3 (mod 3, mod 9, mod 27).
2. Equivalence between m-step Markov iteration and the exact pullback law (liftMap).
3. Projective consistency on Z_3, non-negativity, unit mass, L^inf <= (2/3)^m,
   and exact L^2 values vs (5/9)^m at m = 1, 2, 3.
4. Exact Fourier transform hat(mu)_m(xi), projection compatibility, Tao (2022) Eq. (6.1)
   recursion, Parseval identity, m = 1 exact |hat(mu)_1(1)|^2 = |hat(mu)_1(2)|^2 = 1/3,
   and strict spectral gap max_{3^m \nmid xi} |hat(mu)_m(xi)| < 1 for m = 1, 2, 3.
5. Exact 5n + 1 stationary measure taoMu5 m on Z / 5^m Z for m = 1, 2:
   projective consistency, L^inf <= (8/15)^m, L^2 <= (17/45)^m, and comparison
   17/45 < 5/9, 8/15 < 2/3.
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction


def ord3(m: int) -> int:
    assert m >= 1
    return 2 * (3 ** (m - 1))


def ord5(m: int) -> int:
    assert m >= 1
    return 4 * (5 ** (m - 1))


def syr_trans_prob_3(m: int) -> list[list[Fraction]]:
    mod = 3**m
    L = ord3(m)
    denom = Fraction((1 << L) - 1)
    P = [[Fraction(0) for _ in range(mod)] for _ in range(mod)]
    for x in range(mod):
        rhs = (3 * x + 1) % mod
        for a in range(1, L + 1):
            # 2^a * y == rhs (mod 3^m)  <=>  y == 2^(L-a) * rhs (mod 3^m)
            y = (pow(2, L - a, mod) * rhs) % mod
            P[x][y] += Fraction(1 << (L - a), (1 << L) - 1)
    assert denom == (1 << L) - 1
    return P


def markov_step(P: list[list[Fraction]], nu: list[Fraction]) -> list[Fraction]:
    n = len(nu)
    out = [Fraction(0) for _ in range(n)]
    for x in range(n):
        vx = nu[x]
        if vx == 0:
            continue
        row = P[x]
        for y in range(n):
            if row[y] != 0:
                out[y] += vx * row[y]
    return out


def tao_mu_markov(m: int) -> list[Fraction]:
    mod = 3**m
    P = syr_trans_prob_3(m)
    nu = [Fraction(1 if x == 1 % mod else 0) for x in range(mod)]
    for _ in range(m):
        nu = markov_step(P, nu)
    return nu


def lift_map_3(m: int, mu_prev: list[Fraction]) -> list[Fraction]:
    assert len(mu_prev) == 3**m
    mod_next = 3 ** (m + 1)
    L = ord3(m + 1)
    denom = (1 << L) - 1
    out = [Fraction(0) for _ in range(mod_next)]
    for y in range(mod_next):
        if y % 3 == 0:
            continue
        acc = Fraction(0)
        for a in range(1, L + 1):
            z = (pow(2, a, mod_next) * y) % mod_next
            if z % 3 == 1:
                x = (z - 1) // 3
                acc += Fraction(1 << (L - a)) * mu_prev[x]
        out[y] = acc / denom
    return out


def proj_3(m: int, mu_next: list[Fraction]) -> list[Fraction]:
    mod = 3**m
    assert len(mu_next) == 3 * mod
    return [mu_next[r] + mu_next[r + mod] + mu_next[r + 2 * mod] for r in range(mod)]


def syr_trans_prob_5(m: int) -> list[list[Fraction]]:
    mod = 5**m
    L = ord5(m)
    P = [[Fraction(0) for _ in range(mod)] for _ in range(mod)]
    for x in range(mod):
        rhs = (5 * x + 1) % mod
        for a in range(1, L + 1):
            y = (pow(2, L - a, mod) * rhs) % mod
            P[x][y] += Fraction(1 << (L - a), (1 << L) - 1)
    return P


def tao_mu_5_markov(m: int) -> list[Fraction]:
    mod = 5**m
    P = syr_trans_prob_5(m)
    nu = [Fraction(1 if x == 1 % mod else 0) for x in range(mod)]
    for _ in range(m):
        nu = markov_step(P, nu)
    return nu


def lift_map_5(m: int, mu_prev: list[Fraction]) -> list[Fraction]:
    assert len(mu_prev) == 5**m
    mod_next = 5 ** (m + 1)
    L = ord5(m + 1)
    denom = (1 << L) - 1
    out = [Fraction(0) for _ in range(mod_next)]
    for y in range(mod_next):
        if y % 5 == 0:
            continue
        acc = Fraction(0)
        for a in range(1, L + 1):
            z = (pow(2, a, mod_next) * y) % mod_next
            if z % 5 == 1:
                x = (z - 1) // 5
                acc += Fraction(1 << (L - a)) * mu_prev[x]
        out[y] = acc / denom
    return out


def proj_5(m: int, mu_next: list[Fraction]) -> list[Fraction]:
    mod = 5**m
    assert len(mu_next) == 5 * mod
    return [sum(mu_next[r + q * mod] for q in range(5)) for r in range(mod)]


def e3(m: int, k: int) -> complex:
    mod = 3**m
    return cmath.exp(2j * math.pi * (k % mod) / mod)


def fourier_mu_3(m: int, mu: list[Fraction], xi: int) -> complex:
    return sum(float(mu[y]) * e3(m, xi * y) for y in range(3**m))


def verify_all() -> None:
    # 1. Exact orders
    for m in range(1, 7):
        assert pow(2, ord3(m), 3**m) == 1
    for m in range(1, 6):
        assert pow(2, ord5(m), 5**m) == 1

    # 2. Exact 3-adic measures for m = 1, 2, 3
    mu1 = tao_mu_markov(1)
    expected_mu1 = [Fraction(0), Fraction(1, 3), Fraction(2, 3)]
    assert mu1 == expected_mu1, f"mu1 mismatch: {mu1}"

    mu2 = tao_mu_markov(2)
    expected_mu2 = [
        Fraction(0),
        Fraction(8, 63),
        Fraction(16, 63),
        Fraction(0),
        Fraction(11, 63),
        Fraction(4, 63),
        Fraction(0),
        Fraction(2, 63),
        Fraction(22, 63),
    ]
    assert mu2 == expected_mu2, f"mu2 mismatch: {mu2}"
    assert lift_map_3(1, mu1) == mu2
    assert proj_3(1, mu2) == mu1

    mu3 = tao_mu_markov(3)
    assert lift_map_3(2, mu2) == mu3
    assert proj_3(2, mu3) == mu2

    mus = {1: mu1, 2: mu2, 3: mu3}
    print("=== Pillar 1: 3-adic Stationary Measures ===")
    for m, mu in mus.items():
        assert sum(mu) == 1
        assert all(v >= 0 for v in mu)
        assert all(mu[y] == 0 for y in range(3**m) if y % 3 == 0)
        assert mu[1] > 0 and mu[2] > 0
        linf = max(mu)
        linf_bound = Fraction(2, 3) ** m
        assert linf <= linf_bound
        for y, val in enumerate(mu):
            if y % 3 == 1:
                assert val <= Fraction(1, 3) * (Fraction(2, 3) ** (m - 1))
            elif y % 3 == 2:
                assert val <= Fraction(2, 3) ** m
        l2 = sum(v * v for v in mu)
        l2_bound = Fraction(5, 9) ** m
        assert l2 <= l2_bound
        print(
            f"m={m} (mod {3**m}): sum={sum(mu)}, "
            f"L^inf={linf} ({float(linf):.6f}) <= {linf_bound} ({float(linf_bound):.6f}), "
            f"L^2={l2} ({float(l2):.6f}) <= {l2_bound} ({float(l2_bound):.6f})"
        )

    assert sum(v * v for v in mu1) == Fraction(5, 9)
    assert sum(v * v for v in mu2) == Fraction(5, 21)
    assert Fraction(5, 21) < Fraction(25, 81)
    print(f"mu3 exact fractions (nonzero residues mod 27):")
    for y, val in enumerate(mu3):
        if y % 3 != 0:
            print(f"  mu3({y:2d}) = {val}")

    # Verify contraction ratio L^2(m+1) / L^2(m) <= 5/9
    for m in (1, 2):
        l2_m = sum(v * v for v in mus[m])
        l2_next = sum(v * v for v in mus[m + 1])
        assert l2_next <= Fraction(5, 9) * l2_m
        print(f"  L^2({m+1}) / L^2({m}) = {l2_next / l2_m} ({float(l2_next / l2_m):.6f}) <= 5/9")

    # 3. Pillar 2: Fourier transform, Eq. (6.1) recursion, Parseval, spectral gap
    print("\n=== Pillar 2: 3-adic Fourier Transform & Tao Eq. (6.1) ===")
    for m in (1, 2, 3):
        mu = mus[m]
        mod = 3**m
        # Check hat(mu)_m(0) = 1
        assert abs(fourier_mu_3(m, mu, 0) - 1.0) < 1e-12
        # Check Parseval
        lhs = sum(abs(fourier_mu_3(m, mu, xi)) ** 2 for xi in range(mod))
        rhs = mod * float(sum(v * v for v in mu))
        assert abs(lhs - rhs) < 1e-11, f"Parseval mismatch at m={m}: {lhs} vs {rhs}"
        assert lhs <= (5 / 3) ** m + 1e-12
        # Spectral gap
        max_nontriv = max(abs(fourier_mu_3(m, mu, xi)) for xi in range(1, mod))
        assert max_nontriv < 1.0
        print(
            f"m={m}: Parseval={lhs:.8f} (bound {(5/3)**m:.8f}), "
            f"max_{{xi != 0}} |hat(mu)_m(xi)| = {max_nontriv:.8f} < 1"
        )

    # Exact m=1 squared norms = 1/3
    for xi in (1, 2):
        sq = abs(fourier_mu_3(1, mu1, xi)) ** 2
        assert abs(sq - 1 / 3) < 1e-12
    print("m=1 exact: |hat(mu)_1(1)|^2 = |hat(mu)_1(2)|^2 = 1/3 verified.")

    # Projection compatibility & Tao Eq. (6.1) recursion for m=1->2 and m=2->3
    for m in (1, 2):
        mu_m = mus[m]
        mu_next = mus[m + 1]
        mod_next = 3 ** (m + 1)
        L = ord3(m + 1)
        inv2_base = (mod_next + 1) // 2
        assert (2 * inv2_base) % mod_next == 1
        # Projection compatibility: hat(mu)_{m+1}(3*xi) == hat(mu)_m(xi)
        for xi in range(3**m):
            f_next = fourier_mu_3(m + 1, mu_next, 3 * xi)
            f_curr = fourier_mu_3(m, mu_m, xi)
            assert abs(f_next - f_curr) < 1e-11
        # Tao Eq. (6.1) recursion for ALL xi in range(3^(m+1))
        max_err = 0.0
        for xi in range(mod_next):
            lhs = fourier_mu_3(m + 1, mu_next, xi)
            acc = 0j
            for a in range(1, L + 1):
                inv2_a = pow(inv2_base, a, mod_next)
                eta = (inv2_a * xi) % mod_next
                acc += (1 << (L - a)) * e3(m + 1, eta) * fourier_mu_3(m, mu_m, eta)
            rhs = acc / ((1 << L) - 1)
            err = abs(lhs - rhs)
            max_err = max(max_err, err)
            assert err < 1e-11, f"Eq 6.1 mismatch at m={m}, xi={xi}: err={err}"
        print(f"m={m}->{m+1}: projection & Tao Eq. (6.1) max error = {max_err:.3e}")

    # 4. Pillar 3: 5n + 1 on Z_5
    print("\n=== Pillar 3: 5n + 1 Analogue on Z_5 ===")
    mu5_1 = tao_mu_5_markov(1)
    expected_mu5_1 = [
        Fraction(0),
        Fraction(1, 15),
        Fraction(2, 15),
        Fraction(8, 15),
        Fraction(4, 15),
    ]
    assert mu5_1 == expected_mu5_1, f"mu5_1 mismatch: {mu5_1}"
    mu5_2 = tao_mu_5_markov(2)
    assert lift_map_5(1, mu5_1) == mu5_2
    assert proj_5(1, mu5_2) == mu5_1

    for m, mu in ((1, mu5_1), (2, mu5_2)):
        assert sum(mu) == 1
        assert all(v >= 0 for v in mu)
        assert all(mu[y] == 0 for y in range(5**m) if y % 5 == 0)
        linf = max(mu)
        linf_bound = Fraction(8, 15) ** m
        assert linf <= linf_bound
        l2 = sum(v * v for v in mu)
        l2_bound = Fraction(17, 45) ** m
        assert l2 <= l2_bound
        print(
            f"5n+1 m={m} (mod {5**m}): sum={sum(mu)}, "
            f"L^inf={linf} ({float(linf):.6f}) <= {linf_bound} ({float(linf_bound):.6f}), "
            f"L^2={l2} ({float(l2):.6f}) <= {l2_bound} ({float(l2_bound):.6f})"
        )

    assert Fraction(8, 15) < Fraction(2, 3)
    assert Fraction(17, 45) < Fraction(5, 9)
    print("Parity check: 8/15 < 2/3 and 17/45 < 5/9 (5n+1 decays FASTER p-adically than 3n+1!).")
    print("\nALL WAVE 20A VERIFICATIONS PASSED.")


if __name__ == "__main__":
    verify_all()
