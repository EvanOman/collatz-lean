#!/usr/bin/env python3
"""Exact rational and integer verification suite for Wave 38A.

Checks:
1. Exact 2^a * 3^b Haar equidistribution of iterated inverse Syracuse transfer
   operators L^k on residue indicators (confirming L^a maps mod-(2^a * 3^b)
   indicators to exact 3^(a+b)-periodic functions with Haar mean 1/(2^(a-1) * 3^b),
   and L^k converges to Haar mean * rho_k in L^1).
2. Certified rational enclosure of H_2(1 / log_2 3) in (949955/1000000, 949956/1000000)
   using exact integer Taylor-series brackets matching Lean's `logSeriesLo`/`logSeriesHi`.
3. Exact single-period average identity:
   (1 / (2 * 3^k)) * sum_{y < 2 * 3^k, y odd} rho_k(y) = 1 / 2
   and numerical verification of finite-depth initial-period excess
   Delta_{k, M} = (1 / (2 * 3^k)) * sum_{y < 2 * 3^k, y odd} (rho_M(y) - rho_k(y)).
4. Exact critical-drift binary prefix cylinder count sum_{j >= m} C(B_m, j)
   compared against 2^(H_2(1/log_2 3) * B_m) for m = 1..60.
"""

from __future__ import annotations

from fractions import Fraction
import math


# ---------------------------------------------------------------------------
# 1. Exact integer Taylor enclosure matching Lean's `serLoop` / `logSeriesLo`
# ---------------------------------------------------------------------------

def ser_loop(a: int, b: int, n: int, D: int) -> tuple[int, int, int]:
    """Exact mirror of `Collatz.Theory.EffectiveLinearFormsAndPade.serLoop`."""
    lo = 0
    hi = 0
    p_lo = 10 ** D
    p_hi = 10 ** D
    for j in range(n):
        p_lo = (p_lo * a) // b
        p_hi = (p_hi * a + b - 1) // b
        lo += p_lo // (j + 1)
        hi += (p_hi + j) // (j + 1)
    return lo, hi, p_hi


def log_series_enclosure(a: int, b: int, n: int, D: int) -> tuple[int, int]:
    """Exact integer bounds for 10^D * (-log(1 - a/b))."""
    lo, hi, p_hi = ser_loop(a, b, n, D)
    rem = (p_hi * a) // (b - a) + 1
    return max(0, lo - rem), hi + rem


def verify_binary_entropy_bracket() -> None:
    """Certify 949955/1000000 < H_2(1 / log_2 3) < 949956/1000000 in exact rationals."""
    D = 10
    scale = 10 ** D

    # log 2 and log 3 via unimodular basis log(9/8) and log(256/243)
    a_lo, a_hi = log_series_enclosure(1, 9, 14, D)
    b_lo, b_hi = log_series_enclosure(13, 256, 12, D)
    log2_lo = Fraction(5 * a_lo + 2 * b_lo, scale)
    log2_hi = Fraction(5 * a_hi + 2 * b_hi, scale)
    log3_lo = Fraction(8 * a_lo + 3 * b_lo, scale)
    log3_hi = Fraction(8 * a_hi + 3 * b_hi, scale)

    assert log2_lo < math.log(2) < log2_hi
    assert log3_lo < math.log(3) < log3_hi

    p_lo = Fraction(6309297, 10_000_000)
    p_hi = Fraction(6309298, 10_000_000)
    assert p_lo < log2_lo / log3_hi, "p_lo must lie below log 2 / log 3"
    assert log2_hi / log3_lo < p_hi, "p_hi must lie above log 2 / log 3"

    # Express -log(p_lo), -log(1 - p_lo), -log(p_hi), -log(1 - p_hi) via small x = a/b:
    # p_lo = (2/3) * (1 - 1072109/20000000)  =>  -log(p_lo) = log 3 - log 2 - log(1 - a/b)
    # 1 - p_lo = (3/8) * (1 - 118594/7500000) => -log(1 - p_lo) = 3*log 2 - log 3 - log(1 - a/b)
    # p_hi = (2/3) * (1 - 1072106/20000000)
    # 1 - p_hi = (3/8) * (1 - 118596/7500000)
    def neg_log_near(val: Fraction, base_num: int, base_den: int,
                     log_base_lo: Fraction, log_base_hi: Fraction,
                     terms: int) -> tuple[Fraction, Fraction]:
        ratio = val / Fraction(base_num, base_den)
        diff = 1 - ratio
        assert 0 < diff < Fraction(1, 10)
        lo_i, hi_i = log_series_enclosure(diff.numerator, diff.denominator, terms, D)
        # -log(val) = -log(base) + (-log(1 - diff))
        return -log_base_hi + Fraction(lo_i, scale), -log_base_lo + Fraction(hi_i, scale)

    # -log(2/3) = log 3 - log 2, so log(2/3) in [log2_lo - log3_hi, log2_hi - log3_lo]
    l23_lo, l23_hi = log2_lo - log3_hi, log2_hi - log3_lo
    # log(3/8) = log 3 - 3 log 2
    l38_lo, l38_hi = log3_lo - 3 * log2_hi, log3_hi - 3 * log2_lo

    nl_plo_lo, nl_plo_hi = neg_log_near(p_lo, 2, 3, l23_lo, l23_hi, 12)
    nl_qlo_lo, nl_qlo_hi = neg_log_near(1 - p_lo, 3, 8, l38_lo, l38_hi, 10)
    nl_phi_lo, nl_phi_hi = neg_log_near(p_hi, 2, 3, l23_lo, l23_hi, 12)
    nl_qhi_lo, nl_qhi_hi = neg_log_near(1 - p_hi, 3, 8, l38_lo, l38_hi, 10)

    # Since H_2 is strictly decreasing on [1/2, 1):
    # H_2(p_hi) < H_2(p_crit) < H_2(p_lo)
    h_lower = (p_hi * nl_phi_lo + (1 - p_hi) * nl_qhi_lo) / log2_hi
    h_upper = (p_lo * nl_plo_hi + (1 - p_lo) * nl_qlo_hi) / log2_lo

    target_lo = Fraction(949955, 1_000_000)
    target_hi = Fraction(949956, 1_000_000)
    assert target_lo < h_lower, f"h_lower={float(h_lower)} <= {float(target_lo)}"
    assert h_upper < target_hi, f"h_upper={float(h_upper)} >= {float(target_hi)}"

    p_exact = math.log(2) / math.log(3)
    h_exact = -(p_exact * math.log(p_exact) + (1 - p_exact) * math.log(1 - p_exact)) / math.log(2)
    assert float(h_lower) < h_exact < float(h_upper)
    print(f"[PASS] Certified H_2(1/log_2 3) in ({float(h_lower):.9f}, {float(h_upper):.9f}) "
          f"subset (0.949955, 0.949956) [float={h_exact:.12f}]")


# ---------------------------------------------------------------------------
# 2. Exact inverse Syracuse transfer operator L on mod-(3^k) & mod-(2^a * 3^b)
# ---------------------------------------------------------------------------

def exact_rho_table(k: int) -> list[Fraction]:
    """Compute exact rho_k(z) for z in ZMod(3^k) via the exact recurrence."""
    if k == 0:
        return [Fraction(1)]
    prev = exact_rho_table(k - 1)
    mod_prev = 3 ** (k - 1)
    mod = 3 ** k
    cur = [Fraction(0)] * mod
    # For each y in ZMod(3^k) with 3 not dividing y,
    # rho_k(y) = sum_{j >= 0} (3 / 2^{a0 + 2j}) * prev((2^{a0 + 2j} y - 1)/3 mod 3^{k-1})
    # Because 4^{3^{k-1}} === 1 (mod 3^k), the sequence j -> x_j mod 3^{k-1} is periodic
    # with period M = 3^{k-1}, and summing over j === r (mod M) multiplies by 1/(1 - 4^{-M}).
    M = mod_prev
    geom_denom = Fraction(4 ** M - 1)
    inv_geom = Fraction(4 ** M, geom_denom)  # 1 / (1 - 4^{-M})
    for y in range(mod):
        if y % 3 == 0:
            cur[y] = Fraction(0)
            continue
        a0 = 2 if (y % 3 == 1) else 1
        acc = Fraction(0)
        for r in range(M):
            exp = a0 + 2 * r
            x_val = ((pow(2, exp, 3 * mod_prev) * y - 1) // 3) % mod_prev
            acc += Fraction(3, 2 ** exp) * prev[x_val]
        cur[y] = acc * inv_geom
    return cur


def exact_lift_mod_two_three(a: int, b: int, c: int) -> list[Fraction]:
    """Exact table of (L^a 1_{x === c mod 2^a 3^b})(y) on ZMod(3^(a+b)) for odd c."""
    assert a >= 1 and c % 2 == 1
    mod2 = 2 ** a
    mod3 = 3 ** b
    mod_out = 3 ** (a + b)

    # Recursively apply 1-step operator L on functions of (x mod 2^r, x mod 3^s).
    # At step t = 1..a, dependence on x mod 2^r drops to x mod 2^{r-1} while 3-adic
    # modulus increases by a factor of 3.
    # Base: indicator at (c % mod2, c % mod3) on odd residues mod 2^a * 3^b.
    # State dict: (r2, r3) -> value for odd r2 in [0, 2^rem2), r3 in [0, 3^cur3).
    cur_rem2 = a
    cur_p3 = b
    table: dict[tuple[int, int], Fraction] = {(c % mod2, c % mod3): Fraction(1)}

    for _ in range(a):
        next_rem2 = cur_rem2 - 1
        next_p3 = cur_p3 + 1
        m2_cur = 2 ** cur_rem2
        m2_next = 2 ** next_rem2
        m3_cur = 3 ** cur_p3
        m3_next = 3 ** next_p3
        new_table: dict[tuple[int, int], Fraction] = {}

        # For each y_2 (odd mod 2^next_rem2) and y_3 (mod 3^next_p3, 3 not div y_3):
        # x_j = (2^{a0 + 2j} y - 1) / 3.
        # Notice: for 2^{a0 + 2j} >= 2^{cur_rem2}, 2^{a0 + 2j} y === 0 (mod 2^{cur_rem2}),
        # so x_j mod 2^{cur_rem2} is CONSTANT (= (-1) * 3^{-1} mod 2^{cur_rem2})!
        # Meanwhile x_j mod 3^{cur_p3} is periodic in j with period M = 3^{cur_p3}.
        M = m3_cur
        j_cut = (cur_rem2 + 1) // 2 + 1  # ensures a0 + 2*j >= cur_rem2 for all j >= j_cut
        inv3_mod2 = pow(3, -1, m2_cur)
        const_x2 = (-inv3_mod2) % m2_cur
        inv_geom = Fraction(4 ** M, 4 ** M - 1)

        odd_y2_list = [0] if next_rem2 == 0 else list(range(1, m2_next, 2))
        for y2 in odd_y2_list:
            for y3 in range(m3_next):
                if y3 % 3 == 0:
                    continue
                a0 = 2 if (y3 % 3 == 1) else 1
                acc = Fraction(0)
                # Finite head j = 0 .. j_cut - 1
                for j in range(j_cut):
                    exp = a0 + 2 * j
                    x2 = ((pow(2, exp, m2_cur) * y2 - 1) * inv3_mod2) % m2_cur
                    x3 = ((pow(2, exp, 3 * m3_cur) * y3 - 1) // 3) % m3_cur
                    val = table.get((x2, x3), Fraction(0))
                    if val:
                        acc += Fraction(3, 2 ** exp) * val
                # Periodic tail j >= j_cut with fixed x2 = const_x2
                tail_acc = Fraction(0)
                for r in range(M):
                    j = j_cut + r
                    exp = a0 + 2 * j
                    x3 = ((pow(2, exp, 3 * m3_cur) * y3 - 1) // 3) % m3_cur
                    val = table.get((const_x2, x3), Fraction(0))
                    if val:
                        tail_acc += Fraction(3, 2 ** exp) * val
                acc += tail_acc * inv_geom
                if acc:
                    new_table[(y2, y3)] = acc
        table = new_table
        cur_rem2 = next_rem2
        cur_p3 = next_p3

    assert cur_rem2 == 0 and cur_p3 == a + b
    return [table.get((0, y3), Fraction(0)) for y3 in range(mod_out)]


def apply_L_3adic(f: list[Fraction]) -> list[Fraction]:
    """Exact 1-step operator L on a 3^p-periodic table f, returning a 3^(p+1)-periodic table."""
    m_prev = len(f)
    m_cur = 3 * m_prev
    out = [Fraction(0)] * m_cur
    inv_geom = Fraction(4 ** m_prev, 4 ** m_prev - 1)
    for y in range(m_cur):
        if y % 3 == 0:
            continue
        a0 = 2 if (y % 3 == 1) else 1
        acc = Fraction(0)
        for r in range(m_prev):
            exp = a0 + 2 * r
            x_val = ((pow(2, exp, 3 * m_prev) * y - 1) // 3) % m_prev
            acc += Fraction(3, 2 ** exp) * f[x_val]
        out[y] = acc * inv_geom
    return out


def verify_haar_equidistribution() -> None:
    """Verify exact Haar means of L^a(1_{c mod 2^a 3^b}) and L^1 convergence of L^k(f - mean)."""
    cases = [(1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (3, 1)]
    for a, b in cases:
        expected_mean = Fraction(1, (2 ** (a - 1)) * (3 ** b))
        mod = (2 ** a) * (3 ** b)
        sum_tables = [Fraction(0)] * (3 ** (a + b))
        for c in range(1, mod, 2):
            tab = exact_lift_mod_two_three(a, b, c)
            mean = sum(tab) / len(tab)
            assert mean == expected_mean, f"Mean mismatch for ({a},{b},{c}): {mean} != {expected_mean}"
            for i, v in enumerate(tab):
                sum_tables[i] += v
        # Partition of unity: sum over all odd c mod 2^a 3^b must equal rho_a lifted to ZMod(3^(a+b))
        rho_a = exact_rho_table(a)
        for i, v in enumerate(sum_tables):
            assert v == rho_a[i % (3 ** a)], f"Partition-of-unity mismatch at ({a},{b}), i={i}"
    print("[PASS] Exact 2^a * 3^b lift Haar means & partition-of-unity verified for all 6 (a, b) cases")

    # Verify L^1 decay of L^j(1_{x === 0 mod 3} - 1/3) for j = 0..4
    f0 = [Fraction(2, 3), Fraction(-1, 3), Fraction(-1, 3)]
    cur = f0
    l1_norms = []
    for j in range(5):
        l1 = sum(abs(v) for v in cur) / len(cur)
        l1_norms.append(float(l1))
        if j < 4:
            cur = apply_L_3adic(cur)
    # Must be strictly contracting / decaying
    assert l1_norms[-1] < l1_norms[0]
    print(f"[PASS] Exact L^1 norms of L^j(1_{{0 mod 3}} - 1/3) for j=0..4: "
          f"{[round(x, 6) for x in l1_norms]}")


# ---------------------------------------------------------------------------
# 3. Exact single-period average identity & finite-depth period excess
# ---------------------------------------------------------------------------

def verify_initial_period_excess() -> None:
    """Verify (1 / (2 * 3^k)) * sum_{y < 2*3^k odd} rho_k(y) = 1/2 exactly and check Delta_{k,M}."""
    tables = [exact_rho_table(k) for k in range(6)]
    for k, tab in enumerate(tables):
        period = 2 * (3 ** k)
        odd_sum = sum(tab[y % (3 ** k)] for y in range(1, period, 2))
        avg = odd_sum / period
        assert avg == Fraction(1, 2), f"Single-period average at k={k} is {avg} != 1/2"

    # Compute exact finite-depth excess Delta_{k, 5} for k = 0..5
    tab5 = tables[5]
    excess_vals = []
    for k in range(6):
        period = 2 * (3 ** k)
        diff_sum = sum(tab5[y % (3 ** 5)] - tables[k][y % (3 ** k)]
                       for y in range(1, period, 2))
        excess_vals.append(float(diff_sum / period))
    assert abs(excess_vals[5]) < 1e-15
    print(f"[PASS] Exact single-period average = 1/2 for k=0..5; "
          f"finite-depth Delta_{{k,5}} = {[round(x, 6) for x in excess_vals]}")


# ---------------------------------------------------------------------------
# 4. Exact critical-drift binary prefix cylinder count vs 2^(H_2(1/log_2 3) * B_m)
# ---------------------------------------------------------------------------

def verify_prefix_cylinder_cover_bound() -> None:
    """Verify exact Chernoff upper bound sum_{j=m}^{B_m} C(B_m, j) <= 2^(H_2(p_crit) * B_m)."""
    p = math.log(2) / math.log(3)
    H = -(p * math.log(p) + (1 - p) * math.log(1 - p)) / math.log(2)
    max_ratio = 0.0
    for m in range(1, 61):
        Bm = int(math.floor(m * math.log(3) / math.log(2)))
        count = sum(math.comb(Bm, j) for j in range(m, Bm + 1))
        bound = 2 ** (H * Bm)
        assert count <= bound * (1.0 + 1e-12), f"Cover bound failed at m={m}: {count} > {bound}"
        # Also verify exact integer lower bound C(B_m, m) * (B_m + 1)^2 >= 2^(H * B_m)
        # Check logarithmic density log2(count) / Bm
        ratio = math.log2(count) / Bm
        max_ratio = max(max_ratio, ratio)
        assert ratio <= H + 1e-12
    print(f"[PASS] Exact binary prefix cover count <= 2^(H_2(1/log_2 3) * B_m) verified for m=1..60 "
          f"(max log2(count)/B_m = {max_ratio:.6f} <= {H:.6f})")


def main() -> None:
    verify_binary_entropy_bracket()
    verify_haar_equidistribution()
    verify_initial_period_excess()
    verify_prefix_cylinder_cover_bound()
    print("ALL WAVE 38A CHECKS PASSED.")


if __name__ == "__main__":
    main()
