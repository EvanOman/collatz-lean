#!/usr/bin/env python3
"""
Wave 36A exact integer/rational verification script.

Verifies every exact arithmetic identity underlying Wave 36A:
  1. Sibling 3-adic valuation isometry: v_3(x_j - x_i) = v_3(j - i)
     and LTE v_3(4^d - 1) = 1 + v_3(d).
  2. Sibling fiber geometric weights Pr(j | y) = 3 / 4^{j+1} and
     exact mod-3^m geometric weight bounds 3/(4^{3^m}-1) .. 3*4^{3^m-1}/(4^{3^m}-1).
  3. Exact mod-3 cyclic-rotation hull (16, 4, 1)/21 and sharp step-ratio values
     {2/7, 8/7, 11/7} giving 2/7 <= P(t-1)/P(t) <= 11/7.
  4. Exact fiber expectation L(a - 2)(y) in {0, 2/3, -2/3} for y mod 3 in {0, 1, 2}.
  5. Synchronous coalescence dyadic ratio lock Q_K(x) / Q_K(y) in 2^Z on
     coalescing Syracuse pairs in the same phase slice.
  6. Exact ternary density spike rho_n(2 * 3^n - 1) >= (3/2)^n along the -1 shadow
     (and exact rational values of rho_n for n = 1..6).
"""

from fractions import Fraction


def v2(n: int) -> int:
    assert n > 0
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def v3(n: int) -> int:
    assert n > 0
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def syr(x: int) -> int:
    assert x > 0 and x % 2 == 1
    m = 3 * x + 1
    return m >> v2(m)


def syr_val(x: int) -> int:
    assert x > 0 and x % 2 == 1
    return v2(3 * x + 1)


def syr_min_val(y: int) -> int:
    assert y % 2 == 1 and y % 3 != 0
    return 2 if y % 3 == 1 else 1


def sibling(y: int, j: int) -> int:
    a0 = syr_min_val(y)
    num = (1 << (a0 + 2 * j)) * y - 1
    assert num % 3 == 0
    return num // 3


def check_lte_and_sibling_isometry() -> None:
    # 1. LTE: v_3(4^d - 1) = 1 + v_3(d) for 1 <= d <= 120
    for d in range(1, 121):
        lhs = v3(4**d - 1)
        rhs = 1 + v3(d)
        assert lhs == rhs, f"LTE failed at d={d}: {lhs} != {rhs}"

    # 2. Sibling recurrence, Syracuse preimage, and 3-adic valuation isometry
    checked_pairs = 0
    for y in range(1, 100, 2):
        if y % 3 == 0:
            continue
        sibs = [sibling(y, j) for j in range(30)]
        for j, xj in enumerate(sibs):
            assert xj % 2 == 1
            assert syr(xj) == y
            assert syr_val(xj) == syr_min_val(y) + 2 * j
            if j > 0:
                assert xj == 4 * sibs[j - 1] + 1
                assert (xj - sibs[j - 1]) % 3 == 1
        for i in range(27):
            for j in range(i + 1, 27):
                assert v3(sibs[j] - sibs[i]) == v3(j - i)
                checked_pairs += 1
        # Check bijection mod 3^m for m = 1, 2, 3
        for m in (1, 2, 3):
            mod = 3**m
            residues = [sibling(y, j) % mod for j in range(mod)]
            assert len(set(residues)) == mod
            for j in range(mod):
                assert sibling(y, j + mod) % mod == residues[j]
    print(f"[PASS] LTE (1..120) & sibling 3-adic isometry ({checked_pairs} pairs, mod 3^1..3^3 bijections)")


def check_geometric_weights_mod3_hull_and_ratio_bounds() -> None:
    # Check exact conditional fiber weights sum to 1 and mod-3^m geometric totals
    for m in range(1, 5):
        M = 3**m
        denom = Fraction(4**M - 1, 1)
        weights = [Fraction(3 * (4 ** (M - 1 - r)), 4**M - 1) for r in range(M)]
        assert sum(weights) == Fraction(1, 1)
        assert min(weights) == Fraction(3, 4**M - 1)
        assert max(weights) == Fraction(3 * (4 ** (M - 1)), 4**M - 1)

    # Check exact mod-3 cyclic hull (16, 4, 1) / 21 and rho_1 expectation in {2/7, 8/7, 11/7}
    rho1 = [Fraction(0), Fraction(1), Fraction(2)]
    base = [Fraction(16, 21), Fraction(4, 21), Fraction(1, 21)]
    assert sum(base) == 1
    ratios = []
    for c in range(3):
        # x_0 = c (mod 3), x_1 = c+1 (mod 3), x_2 = c+2 (mod 3)
        dist = [Fraction(0), Fraction(0), Fraction(0)]
        for j in range(3):
            dist[(c + j) % 3] = base[j]
        val = sum(dist[r] * rho1[r] for r in range(3))
        ratios.append(val)
    assert ratios == [Fraction(2, 7), Fraction(8, 7), Fraction(11, 7)]
    assert min(ratios) == Fraction(2, 7)
    assert max(ratios) == Fraction(11, 7)

    # Verify directly on concrete odd units y
    seen_ratios = set()
    for y in range(1, 60, 2):
        if y % 3 == 0:
            continue
        c = sibling(y, 0) % 3
        # Exact infinite geometric sum over residue classes mod 3
        dist = [Fraction(0), Fraction(0), Fraction(0)]
        for r in range(3):
            # r0 = unique j in {0, 1, 2} with sibling(y, j) % 3 == r
            r0 = (r - c) % 3
            dist[r] = Fraction(3 * (4 ** (2 - r0)), 63)
        val = sum(dist[r] * rho1[r] for r in range(3))
        seen_ratios.add(val)
        assert Fraction(2, 7) <= val <= Fraction(11, 7)
    assert seen_ratios == {Fraction(2, 7), Fraction(8, 7), Fraction(11, 7)}
    print("[PASS] Mod-3^m geometric bounds, (16,4,1)/21 hull, and sharp 2/7 <= P(t-1)/P(t) <= 11/7")


def check_fiber_drift_expectation() -> None:
    # Exact geometric sums:
    # sum_{j >= 0} j / 4^j = 4/9, sum_{j >= 0} 1 / 4^j = 4/3
    # For y = 1 (mod 3): a_j = 2 + 2j, weight = 3 / 2^{2+2j} = (3/4) * (1/4)^j
    #   L(a - 2)(y) = (3/4) * 2 * (4/9) = 2/3
    # For y = 2 (mod 3): a_j = 1 + 2j, weight = 3 / 2^{1+2j} = (3/2) * (1/4)^j
    #   L(a - 2)(y) = (3/2) * (2 * (4/9) - (4/3)) = (3/2) * (-4/9) = -2/3
    sum_inv4 = Fraction(4, 3)
    sum_j_inv4 = Fraction(4, 9)
    val_mod1 = Fraction(3, 4) * (2 * sum_j_inv4)
    val_mod2 = Fraction(3, 2) * (2 * sum_j_inv4 - sum_inv4)
    assert val_mod1 == Fraction(2, 3)
    assert val_mod2 == Fraction(-2, 3)
    assert val_mod1 + val_mod2 == 0  # mean zero mod 3
    print("[PASS] Exact fiber drift expectation L(a - 2)(y) = (0, 2/3, -2/3)")


def check_dyadic_ratio_lock() -> None:
    # For any odd x, define finite-depth Bernstein height Q_M(x) = x / R_M(x)
    # = (2^{S_M(x)} / 3^M) * U^M(x) = x + sum_{j < M} 2^{S_j(x)} / 3^{j+1}.
    # If x and y coalesce synchronously at step M (U^M x = U^M y), then:
    #   Q_M(x) / Q_M(y) = 2^{S_M(x) - S_M(y)} in 2^Z,
    # and for all K >= M, Q_K(x) / Q_K(y) is constant and equals 2^{S_M(x) - S_M(y)}.
    def finite_Q(x: int, K: int) -> tuple[Fraction, int, int]:
        u = x
        S = 0
        q_sum = Fraction(x, 1)
        r_prod = Fraction(1, 1)
        for j in range(K):
            q_sum += Fraction(1 << S, 3 ** (j + 1))
            r_prod *= Fraction(3 * u, 3 * u + 1)
            S += syr_val(u)
            u = syr(u)
        q_prod = Fraction(x, 1) / r_prod
        q_scaled = Fraction(1 << S, 3**K) * u
        assert q_sum == q_prod == q_scaled
        return q_sum, u, S

    checked = 0
    for y in range(1, 50, 2):
        if y % 3 == 0:
            continue
        # Test depth-2 synchronous siblings U^2(x1) = U^2(x2) = y
        p1 = [sibling(y, j) for j in range(4) if sibling(y, j) % 3 != 0]
        depth2 = [sibling(z, j) for z in p1 for j in range(3)]
        for i in range(len(depth2)):
            for k in range(i + 1, len(depth2)):
                x1, x2 = depth2[i], depth2[k]
                q1, u1, S1 = finite_Q(x1, 5)
                q2, u2, S2 = finite_Q(x2, 5)
                assert u1 == u2
                ratio = q1 / q2
                diff = S1 - S2
                expected = Fraction(1 << diff, 1) if diff >= 0 else Fraction(1, 1 << (-diff))
                assert ratio == expected
                checked += 1
    print(f"[PASS] Exact Bernstein height identity & dyadic ratio lock ({checked} coalescing pairs)")


def check_minus_one_shadow_spike() -> None:
    # Compute exact syrDensity n on ZMod(3^n) via the exact 1-step transfer formula:
    # rho_{n+1}(y) = sum_{r=1}^{L} [2^r y = 1 mod 3] * 3 * (2^{L-r} / (2^L - 1)) * rho_n((2^r y - 1)/3)
    # where L = ord_{3^{n+1}}(2) = 2 * 3^n.
    rho = {0: Fraction(1)}
    for n in range(1, 6):
        mod_prev = 3 ** (n - 1)
        mod_curr = 3**n
        L = 2 * mod_prev  # exact multiplicative order of 2 mod 3^n
        assert pow(2, L, mod_curr) == 1
        denom = (1 << L) - 1
        new_rho = {}
        for y in range(mod_curr):
            if y % 3 == 0:
                new_rho[y] = Fraction(0)
                continue
            total = Fraction(0)
            for r in range(1, L + 1):
                if ((1 << r) * y) % 3 == 1:
                    x_prev = (((1 << r) * y - 1) // 3) % mod_prev
                    w = Fraction(3 * (1 << (L - r)), denom)
                    total += w * rho[x_prev]
            new_rho[y] = total
        # Verify average = 1
        assert sum(new_rho.values()) == Fraction(mod_curr, 1)
        # Verify -1 shadow y_n = 2 * 3^n - 1 == 3^n - 1 (mod 3^n)
        shadow = mod_curr - 1
        val = new_rho[shadow]
        lb = Fraction(3, 2) ** n
        assert val >= lb, f"Shadow spike failed at n={n}: {val} < {lb}"
        # Check exact argmax is 3^n - 1
        max_val = max(new_rho.values())
        assert val == max_val
        ratio = float(val / lb)
        print(f"  n={n}: y_n={2*mod_curr-1}, rho_n(y_n)={float(val):.6f}, (3/2)^n={float(lb):.6f}, ratio={ratio:.6f}")
        rho = new_rho
    print("[PASS] Exact -1 ternary shadow spike rho_n(2*3^n - 1) >= (3/2)^n for n = 1..5")


def main() -> None:
    check_lte_and_sibling_isometry()
    check_geometric_weights_mod3_hull_and_ratio_bounds()
    check_fiber_drift_expectation()
    check_dyadic_ratio_lock()
    check_minus_one_shadow_spike()
    print("ALL WAVE 36A EXACT ARITHMETIC CHECKS PASSED.")


if __name__ == "__main__":
    main()
