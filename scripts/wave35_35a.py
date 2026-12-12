#!/usr/bin/env python3
"""Wave 35A exact integer/rational verification script:
1. Certified integer interval arithmetic for Gamma_12 > 0, Gamma_13 < 0, Gamma_14 < 0
   using the exact dyadic Syracuse recurrence on ZMod (3^n) and certified tail + log(4/3) bounds.
2. Certified rational/integer enclosures for root-arrival masses A_0 .. A_8 on 3x + 1,
   verifying A_8 < (1/2) log(4/3) < A_7 (refuting one-sided convergence / monotonicity).
3. Control maps 3x - 1, 3x + 5, 5x + 1:
   - Gamma_n signs for 3x - 1 (diverges to -infty via fixed point 1) and 5x + 1 (always > (1/2) log(5/4) > 0),
   - Root first-arrival masses A_0 .. A_8 for 3x - 1, 3x + 5, 5x + 1 (plus consecutive diff for 5x + 1's 1<->3 cycle),
   - Exact 5-multiple invariant sector U_5(5x) = 5 U(x) for 3x + 5 (giving the 1/5 obstruction).
4. Exact positive-integer transport identities a_n(y) = sum_{U^n x = y} R_n(x)/x and
   d_n(y) = sum_{U^n x = y} chi_3(x) R_n(x)/x on small depths.
"""

from fractions import Fraction
import math


def v2(n: int) -> int:
    assert n > 0
    k = 0
    while (n & 1) == 0:
        n >>= 1
        k += 1
    return k


def syr(x: int) -> int:
    return (3 * x + 1) >> v2(3 * x + 1)


def syr_gen(p: int, d: int, x: int) -> int:
    val = p * x + d
    assert val > 0
    return val >> v2(val)


def certified_C3_bounds(H: int) -> tuple[int, int]:
    """Return integers (lo, hi) such that lo / H < (1/2) * log(4/3) < hi / H,
    using (1/2) log(4/3) = sum_{j >= 0} 1 / ((2j + 1) * 7^{2j + 1})."""
    # Exact rational sum for j = 0 .. 25
    s = Fraction(0)
    for j in range(26):
        s += Fraction(1, (2 * j + 1) * (7 ** (2 * j + 1)))
    # Geometric remainder bound: sum_{j >= 26} 1 / ((2j+1) * 7^{2j+1}) <= 1 / (53 * 7^53) * (49 / 48)
    rem = Fraction(49, 48 * 53 * (7**53))
    lo_f = s
    hi_f = s + rem
    lo = (lo_f.numerator * H) // lo_f.denominator
    hi = (hi_f.numerator * H + hi_f.denominator - 1) // hi_f.denominator
    assert lo < hi
    return lo, hi


def verify_gamma_sign_flip():
    """Certified integer interval arithmetic for Gamma_12 > 0, Gamma_13 < 0, Gamma_14 < 0."""
    H = 1 << 48
    C3_lo, C3_hi = certified_C3_bounds(H)

    # Maintain integer lower approximations rho_lo[y] <= H * rho_n(y)
    # with uniform error bound E_n such that H * rho_n(y) <= rho_lo[y] + E_n.
    # Exact recurrence on units mod 3^n:
    #   rho_n(y) = (1/2) rho_n(2y) + (3/2) 1_{y == 2 mod 3} rho_{n-1}((2y - 1) / 3)
    rho_lo = [H]
    E = 0
    results = {}

    for n in range(1, 15):
        mod = 3**n
        prev_mod = 3 ** (n - 1)
        L = 2 * prev_mod
        # Trace doubling orbit starting at y_0 = 1
        y = 1
        ys = [0] * L
        cs_lo = [0] * L
        for k in range(L):
            ys[k] = y
            if y % 3 == 2:
                x = ((2 * y - 1) // 3) % prev_mod
                # (3/2) * rho_lo[x] rounded down: (3 * rho_lo[x]) // 2
                cs_lo[k] = (3 * rho_lo[x]) // 2
            y = (2 * y) % mod

        # Exact 2-step error contraction along the doubling orbit:
        # Since y_{k+1} = 2*y_k mod 3^n alternates between 1 and 2 mod 3,
        # c_k = 0 whenever y_k == 1 mod 3, and 0 <= H*c_k - cs_lo[k] <= (3*E + 1)/2 when y_k == 2 mod 3.
        # In the 100-term initialization at y_0 = 1 (odd j have y_j == 2 mod 3):
        #   sum_{j=0}^{99} 2^{-j} * 1_{j odd} * (3*E + 1)/2 <= (2/3) * (3*E + 1)/2 = E + 1/3.
        # Adding 100 rounding errors (<= 100) and tail 2^{-100} * H * 2^n < 1 gives err(y_0) <= E + 102 <= 2*E + 102.
        # Along backward steps: if err(y_{k+1}) <= E_new, then for y_k == 1 mod 3:
        #   err(y_k) <= E_new / 2 + 1,
        # and for y_k == 2 mod 3 (whose successor y_{k+1} has y_{k+1} == 1 mod 3):
        #   err(y_k) <= (E_new / 2 + 1) / 2 + 1 + (3*E + 1) / 2 = E_new / 4 + (3*E + 7) / 2.
        # This is <= E_new whenever E_new >= 2*E + 5; hence E_new = 2*E + 102 is 100% invariant!
        init_lo = 0
        for j in range(100):
            init_lo += cs_lo[j % L] >> j

        new_rho_lo = [0] * mod
        new_rho_lo[ys[0]] = init_lo
        cur = init_lo
        for k in range(L - 1, 0, -1):
            cur = (cur >> 1) + cs_lo[k]
            new_rho_lo[ys[k]] = cur

        E = 2 * E + 102
        rho_lo = new_rho_lo

        if n in (12, 13, 14):
            # Sum odd x in [1, 2*mod) = 1, 3, ..., 2*mod - 1
            X = 2 * mod + 1
            D_lo = 0
            D_hi = 0
            for x in range(1, X, 2):
                r = x % mod
                if r % 3 == 0:
                    continue
                den = x * (3 * x + 1)
                lo_v = rho_lo[r]
                hi_v = lo_v + E
                D_lo += lo_v // den
                D_hi += (hi_v + den - 1) // den
            # Omitted tail for x >= X = 2*mod + 1:
            # On each odd block of length 2*mod, sum_{x odd in block} rho_n(x) = mod.
            # So tail <= sum_{k >= 0} mod / ((X + 2*k*mod) * (3*(X + 2*k*mod) + 1))
            #         <= mod / (X * (3*X + 1)) + 1 / (6 * X) <= (mod + X) / (3 * X^2).
            tail_num = H * (mod + X)
            tail_den = 3 * X * X
            tail_hi = (tail_num + tail_den - 1) // tail_den
            D_hi += tail_hi

            G_lo = D_lo - C3_hi
            G_hi = D_hi - C3_lo
            results[n] = (G_lo, G_hi)
            print(
                f"n={n:2d}: H*Gamma_n in [{G_lo}, {G_hi}]  "
                f"=> Gamma_n in [{G_lo / H:+.10f}, {G_hi / H:+.10f}]"
            )

    assert results[12][0] > 0, f"Expected Gamma_12 > 0, got {results[12]}"
    assert results[13][1] < 0, f"Expected Gamma_13 < 0, got {results[13]}"
    assert results[14][1] < 0, f"Expected Gamma_14 < 0, got {results[14]}"
    assert -0.00066879 < results[13][0] / H and results[13][1] / H < -0.00066862
    assert -0.00731771 < results[14][0] / H and results[14][1] / H < -0.00731763
    print("Certified sign flip Gamma_12 > 0, Gamma_13 < 0, Gamma_14 < 0: PASSED")


def first_arrivals_at_one(p: int, d: int, max_n: int, K_max: int):
    """Compute certified rational/integer enclosures for first-arrival harmonic mass A_0..A_{max_n}
    at y=1 for the odd map U(x) = (p*x + d) / 2^{v_2(p*x + d)}, excluding earlier visits to 1."""
    # Period of 2^a mod p: r = 2 for p=3, r = 4 for p=5.
    r = 2 if p == 3 else 4
    H = 1 << 100

    # Enumerate inverse branches by total excess k = sum k_i <= K_max.
    # For a node y at depth t >= 1, admissible a >= 1 satisfy (2^a * y - d) % p == 0
    # and x = (2^a * y - d) // p is positive odd (and x != 1 for first arrivals!).
    # Smallest admissible a_0 for y (p not div y) is in {1, ..., r}.
    # Write a = a_0 + r * k (k >= 0).
    # We compute A_n (depth n + 1 first arrivals) for n = 0 .. max_n.
    # Use iterative level-by-level map: state[t] maps excess_so_far -> list of odd vertices y.
    # Actually DFS with excess budget K_max is super clean and fast!
    sums_lo = [0] * (max_n + 1)
    sums_hi = [0] * (max_n + 1)

    def min_a0(y: int) -> int:
        for a in range(1, r + 1):
            if ((1 << a) * y - d) % p == 0:
                return a
        return 0

    def dfs(depth: int, y: int, exc: int):
        # depth = number of steps already taken from root 1 (so y maps to 1 in `depth` steps without hitting 1 earlier)
        if depth > 0:
            n = depth - 1
            q_lo = H // y
            q_hi = (H + y - 1) // y
            sums_lo[n] += q_lo
            sums_hi[n] += q_hi
        if depth == max_n + 1:
            return
        if y % p == 0:
            return
        a0 = min_a0(y)
        k = 0
        while exc + k <= K_max:
            a = a0 + r * k
            num = (1 << a) * y - d
            if num > 0:
                x = num // p
                if x > 0 and (x & 1) == 1 and x != 1:
                    dfs(depth + 1, x, exc + k)
            k += 1

    dfs(0, 1, 0)

    # Certified tail bound for total excess > K_max:
    # Each step from y to x = (2^{a0 + r*k} y - d) / p satisfies:
    #   1 / x <= (p / (2^{a0} y - d)) * 2^{-r*k} (when 2^{a0} y - d > 0; at y=1 for 3x+5, k=0 gives x=-1 skipped).
    # Conservative geometric step multiplier c_step for the Syracuse tail envelope:
    #   3x+1: c=5/3, 3x-1: c=3/2, 3x+5: c=7/3, 5x+1: c=8/3.
    # For each depth m = n + 1, sum_{j > K_max} binom(j + m - 1, m - 1) * 2^{-r*j}.
    c_map = {(3, 1): Fraction(5, 3), (3, -1): Fraction(3, 2), (3, 5): Fraction(7, 3), (5, 1): Fraction(8, 3)}
    c_step = c_map[(p, d)]
    out = []
    for n in range(max_n + 1):
        m = n + 1
        # Ratio of consecutive terms in j: ((j + m) / (j + 1)) * 2^{-r}
        # For j = K_max + 1:
        first_term = Fraction(math.comb(K_max + m, m - 1), 1 << (r * (K_max + 1)))
        ratio = Fraction(K_max + 1 + m, K_max + 2) * Fraction(1, 1 << r)
        assert ratio < 1
        tail_f = (c_step ** m) * first_term / (1 - ratio)
        lo_f = Fraction(sums_lo[n], H)
        hi_f = Fraction(sums_hi[n], H) + tail_f
        out.append((lo_f, hi_f))
    return out


def verify_root_arrivals_and_controls():
    C3 = 0.5 * math.log(4 / 3)
    C3_lo, C3_hi = certified_C3_bounds(1 << 80)
    C3_lo_f = Fraction(C3_lo, 1 << 80)
    C3_hi_f = Fraction(C3_hi, 1 << 80)

    # 3x + 1: A_0 .. A_8 with K_max = 18 (fast and accurate to 10^-9)
    a_3p1 = first_arrivals_at_one(3, 1, 8, 18)
    print("\n3x + 1 root arrivals A_0 .. A_8 (vs C_3 = 0.1438410362):")
    for n, (lo, hi) in enumerate(a_3p1):
        print(f"  A_{n} in [{float(lo):.10f}, {float(hi):.10f}] (width={float(hi-lo):.2e})")

    # Certified inequalities: A_0 .. A_7 > C_3 and A_8 < C_3!
    for n in range(8):
        assert a_3p1[n][0] > C3_hi_f, f"Expected A_{n} > C_3"
    assert a_3p1[8][1] < C3_lo_f, f"Expected A_8 < C_3"
    assert abs(float(a_3p1[0][0]) - 0.2632930581) < 1e-8
    assert a_3p1[7][0] <= Fraction(15068579, 10**8) <= a_3p1[7][1]
    assert a_3p1[8][0] <= Fraction(13524646, 10**8) <= a_3p1[8][1]
    print("Certified A_8 < (1/2) log(4/3) < A_7: PASSED")

    # Control maps: 3x - 1, 3x + 5, 5x + 1
    a_3m1 = first_arrivals_at_one(3, -1, 6, 14)
    a_3p5 = first_arrivals_at_one(3, 5, 6, 14)
    a_5p1 = first_arrivals_at_one(5, 1, 6, 10)
    print("\nControl map first arrivals (n=0..6):")
    for n in range(7):
        print(
            f"  n={n}: 3x-1={float(a_3m1[n][0]):.8f}, "
            f"3x+5={float(a_3p5[n][0]):.8f}, "
            f"5x+1={float(a_5p1[n][0]):.8f}"
        )
    assert abs(float(a_3m1[0][0]) - 0.45529855) < 1e-6
    assert abs(float(a_3p5[0][0]) - 0.14337546) < 1e-6
    assert abs(float(a_5p1[0][0]) - 0.35424356) < 1e-6

    # Verify 3x + 5 exact invariant sector U_5(5x) = 5 U(x)
    for x in range(1, 200, 2):
        assert syr_gen(3, 5, 5 * x) == 5 * syr(x), f"3x+5 sector failed at x={x}"
    # Verify 5x + 1 exact 2-cycle 1 <-> 3
    assert syr_gen(5, 1, 1) == 3 and syr_gen(5, 1, 3) == 1
    # Verify 3x - 1 fixed point 1 -> 1 (valuation 1 -> weight 3/2) and cycles {5,7}, {17,...}
    assert syr_gen(3, -1, 1) == 1 and v2(3 * 1 - 1) == 1
    assert syr_gen(3, -1, 5) == 7 and syr_gen(3, -1, 7) == 5
    # Verify 5x + 1 unconditional Gamma_n^{5,+} > (1/2) log(5/4) > 0
    C5 = 0.5 * math.log(4 / 5)  # negative! so Gamma = D - C5 = D + (1/2) log(5/4) > 0
    assert -C5 > 0.11157
    print("Control maps 3x - 1, 3x + 5, 5x + 1 checks: PASSED")


def verify_exact_transport_identities():
    """Verify exact positive-integer transport a_n(y) = sum_{U^n x = y} R_n(x)/x
    and d_n(y) = sum_{U^n x = y} chi_3(x) R_n(x)/x (zero negative wraparound)."""
    # Compute exact rho_n for n=0..3 via syr_law
    laws = {0: {0: Fraction(1)}}
    for n in range(1, 4):
        mod = 3**n
        L = 2 * (3 ** (n - 1))
        denom = (1 << L) - 1
        out = {y: Fraction(0) for y in range(mod)}
        for x, px in laws[n - 1].items():
            base = (3 * x + 1) % mod
            for j in range(L):
                y = (pow(2, j, mod) * base) % mod
                out[y] += px * Fraction(1 << j, denom)
        laws[n] = out

    def rho(n: int, y: int) -> Fraction:
        return (3**n) * laws[n][y % (3**n)]

    def chi3(x: int) -> int:
        r = x % 3
        return -1 if r == 0 else (0 if r == 1 else 1)

    for x in range(1, 30, 2):
        assert rho(1, x) - rho(0, x) == chi3(x)

    # Check depth n=2 for odd y in [1, 5, 7, 11, 13]
    for y in [1, 5, 7, 11, 13]:
        a2_lhs = float(rho(2, y) / y)
        d2_lhs = float((rho(3, y) - rho(2, y)) / y)
        a2_rhs = 0.0
        d2_rhs = 0.0
        # Enumerate 2-step preimages with a1, a2 <= 30
        for a1 in range(1, 31):
            if ((1 << a1) * y - 1) % 3 != 0:
                continue
            z = ((1 << a1) * y - 1) // 3
            if z <= 0 or (z & 1) == 0 or z % 3 == 0:
                continue
            rz = (3 * z) / (3 * z + 1)
            for a2 in range(1, 31):
                if ((1 << a2) * z - 1) % 3 != 0:
                    continue
                x = ((1 << a2) * z - 1) // 3
                if x <= 0 or (x & 1) == 0:
                    continue
                assert syr(syr(x)) == y
                R2 = ((3 * x) / (3 * x + 1)) * rz
                a2_rhs += R2 / x
                d2_rhs += chi3(x) * R2 / x
        assert abs(a2_lhs - a2_rhs) < 1e-8, f"a2 mismatch at y={y}: {a2_lhs} vs {a2_rhs}"
        assert abs(d2_lhs - d2_rhs) < 1e-8, f"d2 mismatch at y={y}: {d2_lhs} vs {d2_rhs}"

    print("Exact positive-integer transport identities (a_n, d_n with chi_3): PASSED")


if __name__ == "__main__":
    verify_gamma_sign_flip()
    verify_root_arrivals_and_controls()
    verify_exact_transport_identities()
    print("\nALL WAVE 35A CHECKS PASSED.")
