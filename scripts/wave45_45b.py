#!/usr/bin/env python3
"""Wave 45B verification script:
1. Pillar 1: Exponential-modulus covering constants, almost-primality threshold,
   and exact dispersed coprime witness K=41, S=65, b=29 with all 40 cyclic lags.
2. Pillar 2: Exact ternary Syracuse moments M_0, M_1, M_2, M_3 (5/3, 15/7, 177005/67963)
   and exact increment identity vs quintic 5x+1 moments (17/9, 37247/11439).
3. Pillar 3: Twin basin-of-1 family v_r = 2^(6r+3), u_r, w_r and exact Collatz orbits.
"""

from fractions import Fraction
import math


def cyc_q(a):
    """Exact Collatz cycle numerator Q(a) = sum_{j < K} 3^(K-1-j) 2^(sum_{i < j} a_i)."""
    k = len(a)
    total = 0
    prefix = 0
    for j, aj in enumerate(a):
        total += (3 ** (k - 1 - j)) * (2 ** prefix)
        prefix += aj
    return total


def collatz_step(n):
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_iter(steps, n):
    for _ in range(steps):
        n = collatz_step(n)
    return n


def shortcut_T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def verify_pillar1():
    print("=== Pillar 1: Exponential-Modulus Covering & K=41, S=65, b=29 Witness ===")
    # Covering exponent and almost-primality threshold
    log2_3 = math.log2(3)
    log3_2 = 1.0 / log2_3
    cov_exp = (2.0 / 3.0) * (log2_3 - 1.0)
    ap_theta_max = (2.0 / 3.0) * (1.0 - log3_2)
    assert cov_exp > 0.3899 and cov_exp < 0.3900
    assert ap_theta_max > 0.2 and ap_theta_max < 0.25
    print(f"  Covering exponent (2/3)(log2(3)-1) = {cov_exp:.6f}")
    print(f"  Almost-primality threshold (2/3)(1 - log3(2)) = {ap_theta_max:.6f} > 1/5 = 0.2")

    # Stage 1 expectation ratio (1 + sqrt(3)) / (2 * sqrt(2)) < 1
    rho = (1.0 + math.sqrt(3.0)) / (2.0 * math.sqrt(2.0))
    assert rho < 1.0
    print(f"  Stage 1 geometric ratio (1+sqrt(3))/(2*sqrt(2)) = {rho:.6f} < 1")

    # Stage 3 switch attenuation cos(pi / 17) < 1
    c17 = math.cos(math.pi / 17.0)
    assert 0.0 < c17 < 1.0
    print(f"  Stage 3 switch factor cos(pi/17) = {c17:.6f} < 1")

    # Exact K=41, S=65, b=29 witness
    w = [
        1, 1, 1, 1, 1, 1, 1, 2, 3, 1,
        1, 1, 2, 1, 1, 2, 1, 1, 1, 1,
        1, 1, 2, 1, 1, 1, 3, 1, 1, 5,
        1, 2, 2, 1, 1, 1, 1, 6, 2, 3, 3,
    ]
    K = 41
    S = 65
    assert len(w) == K
    assert sum(w) == S
    assert all(x >= 1 for x in w)
    assert math.gcd(K, S) == 1
    assert 3**K < 2**S < 2 * 3**K

    D = 2**S - 3**K
    Q = cyc_q(w)
    assert D == 420491770248316829
    assert Q == 55258418497115015011
    assert 29 * Q == 3811 * D
    g = math.gcd(D, Q)
    b = D // g
    assert b == 29
    assert 29**12 < D

    # Strict Raney gaps
    raney_gaps = [j * S - K * sum(w[:j]) for j in range(1, K)]
    min_raney = min(raney_gaps)
    assert min_raney == 24

    # Cyclic lag exceptions (exact letter mismatches) across all 40 nonzero lags
    lag_excs = [sum(1 for j in range(K) if w[j] != w[(j + r) % K]) for r in range(1, K)]
    min_lag_exc = min(lag_excs)
    assert min_lag_exc == 17 and min_lag_exc >= 13

    # Also binary indicator (= 1 vs > 1) lag exceptions
    bin_excs = [
        sum(1 for j in range(K) if (w[j] == 1) != (w[(j + r) % K] == 1))
        for r in range(1, K)
    ]
    assert min(bin_excs) == 14 and min(bin_excs) >= 13

    print(f"  K={K}, S={S}, gcd(K,S)=1, D={D}")
    print(f"  Q={Q}, 29*Q == 3811*D verified, b={b}, 29^12 < D verified")
    print(f"  min Raney gap = {min_raney}, min lag exceptions = {min_lag_exc} (>= 13), min binary lag exceptions = {min(bin_excs)}")


def compute_shortcut_density_exact(q, k_max):
    """Solve the exact mod-q^k shortcut density recurrence:
    rho_0(0) = 1
    rho_k(y) = (1/2) rho_k(2y) + (q/2) 1_{2y = 1 mod q} rho_{k-1}((2y-1)/q)
    for odd multiplier q (q=3 for 3x+1, q=5 for 5x+1).
    """
    rhos = [[Fraction(1)]]
    moments = [Fraction(1)]
    for k in range(1, k_max + 1):
        mod = q**k
        prev = rhos[-1]
        # On Z/q^k, y -> 2y decomposes into cycles of orbits of multiplication by 2.
        # On each orbit y_0 -> 2 y_0 -> ... -> 2^(L-1) y_0 -> y_0:
        # rho(y_i) = (1/2) rho(y_{i+1}) + c(y_i)
        # => (1 - 2^(-L)) rho(y_0) = sum_{j=0}^{L-1} 2^(-j) c(y_j).
        inv2_mod_q = (q + 1) // 2  # 2 * inv2 = 1 mod q
        rho = [None] * mod
        for y in range(mod):
            if rho[y] is not None:
                continue
            orbit = []
            cur = y
            while cur not in orbit:
                orbit.append(cur)
                cur = (2 * cur) % mod
            L = len(orbit)
            c = []
            for z in orbit:
                if (2 * z) % q == 1:
                    pre = ((2 * z - 1) // q) % (q ** (k - 1))
                    c.append(Fraction(q, 2) * prev[pre])
                else:
                    c.append(Fraction(0))
            if y % q == 0:
                for z in orbit:
                    rho[z] = Fraction(0)
            else:
                denom = Fraction(1) - Fraction(1, 2**L)
                for idx in range(L):
                    val = sum(Fraction(1, 2**j) * c[(idx + j) % L] for j in range(L)) / denom
                    rho[orbit[idx]] = val
        # Verify the exact shortcut recurrence at EVERY y in Z/q^k
        for y in range(mod):
            rhs = Fraction(1, 2) * rho[(2 * y) % mod]
            if (2 * y) % q == 1:
                rhs += Fraction(q, 2) * prev[((2 * y - 1) // q) % (q ** (k - 1))]
            assert rho[y] == rhs, f"Recurrence failed at q={q}, k={k}, y={y}"
        # Verify mean = 1
        mean = sum(rho) / mod
        assert mean == Fraction(1), f"Mean != 1 at q={q}, k={k}: {mean}"
        mk = sum(val * val for val in rho) / mod
        rhos.append(rho)
        moments.append(mk)
    return rhos, moments


def verify_pillar2():
    print("\n=== Pillar 2: Exact Ternary (3x+1) vs Quintic (5x+1) Second Moments ===")
    rhos3, M3 = compute_shortcut_density_exact(3, 3)
    assert M3[0] == Fraction(1)
    assert M3[1] == Fraction(5, 3)
    assert M3[2] == Fraction(15, 7)
    assert M3[3] == Fraction(177005, 67963)
    for k in range(1, 4):
        mod = 3**k
        cross = Fraction(2, mod) * sum(
            rhos3[k][(2 * y) % mod] * rhos3[k - 1][((2 * y - 1) // 3) % (3 ** (k - 1))]
            for y in range(mod)
            if y % 3 == 2
        )
        assert M3[k] - M3[k - 1] == cross
        print(f"  3x+1: M_{k} = {M3[k]} (~ {float(M3[k]):.6f}), M_{k}-M_{k-1} = {cross} (~ {float(cross):.6f})")

    rhos5, M5 = compute_shortcut_density_exact(5, 2)
    assert M5[0] == Fraction(1)
    assert M5[1] == Fraction(17, 9)
    assert M5[2] == Fraction(37247, 11439)
    for k in range(1, 3):
        mod = 5**k
        # (3/4) M_k - (5/4) M_{k-1} = (5/2) * 5^{-k} * sum_{2y=1 mod 5} rho_k(2y) rho_{k-1}((2y-1)/5)
        cross5 = Fraction(5, 2 * mod) * sum(
            rhos5[k][(2 * y) % mod] * rhos5[k - 1][((2 * y - 1) // 5) % (5 ** (k - 1))]
            for y in range(mod)
            if (2 * y) % 5 == 1
        )
        assert Fraction(3, 4) * M5[k] - Fraction(5, 4) * M5[k - 1] == cross5
        assert M5[k] >= Fraction(5, 3) * M5[k - 1]
        print(f"  5x+1: M_{k}^(5) = {M5[k]} (~ {float(M5[k]):.6f}) >= (5/3)*M_{k-1}^(5)")


def verify_pillar3():
    print("\n=== Pillar 3: Twin Basin-of-1 Vertices v_r = 2^(6r+3), u_r, w_r ===")
    seen_bridges = set()
    for r in range(11):
        v = 2 ** (6 * r + 3)
        assert (2 * v - 1) % 3 == 0
        assert (32 * v - 1) % 3 == 0
        u = (2 * v - 1) // 3
        w = (32 * v - 1) // 3
        assert u % 2 == 1 and w % 2 == 1
        assert u % 3 != 0 and w % 3 != 0
        assert shortcut_T(u) == v
        assert shortcut_T(w) == 16 * v
        assert collatz_iter(6 * r + 5, u) == 1
        assert collatz_iter(6 * r + 9, w) == 1
        bridge = {2 * v, 4 * v, 8 * v, 16 * v}
        assert seen_bridges.isdisjoint(bridge)
        seen_bridges |= bridge
        if r < 4:
            print(f"  r={r}: v={v}, u={u} (iter {6*r+5} -> 1), w={w} (iter {6*r+9} -> 1)")
    print("  All r=0..10 twins verified: odd, coprime to 3, exact shortcut & frozen Collatz.iter to 1, disjoint bridges.")


if __name__ == "__main__":
    verify_pillar1()
    verify_pillar2()
    verify_pillar3()
    print("\nALL WAVE 45B PYTHON VERIFICATIONS PASSED.")
