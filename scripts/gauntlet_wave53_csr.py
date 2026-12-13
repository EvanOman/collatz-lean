#!/usr/bin/env python3
"""Wave 53 Track 2: Pure-stdlib Gate-0 Gauntlet for CSR (Critical-Slope Renewal + Ridout).

Verifies all five pre-registered Gate-0 criteria plus Gap G1/G2/G3 empirical diagnostics
and control maps (3n-1, 3n+5, 5n+1) using exact integer modular arithmetic and exact DP.
Pure Python standard library only; zero Lean code; target runtime < 20s.
"""

from __future__ import annotations

import cmath
import math
import sys
import time
from typing import Dict, List, Sequence, Tuple

TWO_PI = 2.0 * math.pi
LOG2_3 = math.log2(3.0)
LOG2_5 = math.log2(5.0)
SCALE_BITS = 60
INV_SCALE = 2.0 ** (-SCALE_BITS)


def k_star(L: int, base: int = 3) -> int:
    """Smallest K with base^K > 2^L."""
    target = 1 << L
    k = 0
    p = 1
    while p <= target:
        k += 1
        p *= base
    return k


def boundary_B(K: int, base: int = 3) -> List[int]:
    """Exact admissibility ceiling B[j] = max{n >= 0 : 2^n < base^j} (with B[0] = 0)."""
    B = [0] * K
    p = 1
    n = 0
    for j in range(1, K):
        p *= base
        while (1 << (n + 1)) < p:
            n += 1
        B[j] = n
    return B


def frac_from_mod(r: int, M: int) -> float:
    """Overflow-safe float in [0, 1) for r / M with full IEEE-754 precision."""
    if M.bit_length() < 900:
        return r / M
    return ((r << SCALE_BITS) // M) * INV_SCALE


def phase_table(L: int, K: int, xi: int, base: int = 3) -> List[List[complex]]:
    """Compute f[j][i] = e(xi * inv(2^(L-i), base^(j+1)) / base^(j+1)) for 0 <= j < K, 0 <= i < L."""
    table: List[List[complex]] = []
    M = 1
    for j in range(K):
        M *= base
        xi_mod = xi % M
        # cur = xi * 2^(-L) mod M; advancing i -> i+1 doubles cur mod M
        cur = (xi_mod * pow(2, -L, M)) % M
        row = [0j] * L
        use_div = M.bit_length() < 900
        if use_div:
            inv_M = TWO_PI / M
            for i in range(L):
                theta = cur * inv_M
                row[i] = complex(math.cos(theta), math.sin(theta))
                cur <<= 1
                if cur >= M:
                    cur -= M
        else:
            for i in range(L):
                theta = TWO_PI * (((cur << SCALE_BITS) // M) * INV_SCALE)
                row[i] = complex(math.cos(theta), math.sin(theta))
                cur <<= 1
                if cur >= M:
                    cur -= M
        table.append(row)
    return table


def exact_count_E_K(L: int, K: int, base: int = 3) -> int:
    """Exact integer cardinality |E_K| via DP over fixed even indices."""
    if base ** K <= (1 << L):
        return 0
    B = boundary_B(K, base)
    even_js = list(range(0, K, 2))
    # dp[a] = number of partial admissible assignments up to even index j with i_j = a
    dp: Dict[int, int] = {0: 1}
    for idx in range(len(even_js) - 1):
        j_free = even_js[idx] + 1
        j_next = even_js[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        ndp: Dict[int, int] = {}
        for a, cnt in dp.items():
            # i_{j_next} >= a + 2
            b_lo = max(j_next, a + 2)
            for b in range(b_lo, b_next_max + 1):
                hi = b - 1 if (b - 1) < b_free else b_free
                wlen = hi - a
                if wlen > 0:
                    ndp[b] = ndp.get(b, 0) + cnt * wlen
        dp = ndp
    if K % 2 == 0:
        # Last index K-1 is free
        j_free = K - 1
        hi_lim = min(L - 1, B[j_free])
        total = 0
        for a, cnt in dp.items():
            wlen = hi_lim - a
            if wlen > 0:
                total += cnt * wlen
        return total
    return sum(dp.values())


def dp_phi_and_U(
    L: int,
    K: int,
    xi: int,
    base: int = 3,
    ek_count: int | None = None,
) -> Tuple[int, complex, float, float]:
    """Exact DP returning (|E_K|, Phi_K(xi), |Phi_K(xi)|/|E_K|, U_K(xi))."""
    if ek_count is None:
        ek_count = exact_count_E_K(L, K, base)
    if ek_count == 0:
        return 0, 0j, 0.0, 0.0
    B = boundary_B(K, base)
    f = phase_table(L, K, xi, base)
    even_js = list(range(0, K, 2))

    # Prefix sums for free rows j_free = 1, 3, 5, ...
    # pref[j][k] = sum_{i=0}^{k-1} f[j][i]
    prefs: Dict[int, List[complex]] = {}
    for j in range(1, K, 2):
        row = f[j]
        p = [0j] * (L + 1)
        acc = 0j
        for i in range(L):
            acc += row[i]
            p[i + 1] = acc
        prefs[j] = p

    # State arrays indexed by position a in [0, L-1]
    dp_phi = [0j] * L
    dp_u = [0.0] * L
    dp_phi[0] = f[0][0]
    dp_u[0] = 1.0
    active_lo, active_hi = 0, 0

    for idx in range(len(even_js) - 1):
        j_free = even_js[idx] + 1
        j_next = even_js[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        p_free = prefs[j_free]
        f_next = f[j_next]

        ndp_phi = [0j] * L
        ndp_u = [0.0] * L
        nlo = L
        nhi = -1
        for a in range(active_lo, active_hi + 1):
            ua = dp_u[a]
            if ua == 0.0 and dp_phi[a] == 0j:
                continue
            pa = dp_phi[a]
            base_pref = p_free[a + 1]
            b_lo = j_next if j_next > a + 2 else a + 2
            if b_lo <= b_next_max:
                if b_lo < nlo:
                    nlo = b_lo
                if b_next_max > nhi:
                    nhi = b_next_max
            for b in range(b_lo, b_next_max + 1):
                hi = b - 1 if (b - 1) < b_free else b_free
                if hi > a:
                    g = p_free[hi + 1] - base_pref
                    ndp_phi[b] += pa * g * f_next[b]
                    ndp_u[b] += ua * abs(g)
        dp_phi = ndp_phi
        dp_u = ndp_u
        active_lo, active_hi = nlo, nhi

    if K % 2 == 0:
        j_free = K - 1
        hi_lim = min(L - 1, B[j_free])
        p_free = prefs[j_free]
        p_top = p_free[hi_lim + 1]
        phi_tot = 0j
        u_tot = 0.0
        for a in range(active_lo, active_hi + 1):
            if a < hi_lim:
                g = p_top - p_free[a + 1]
                phi_tot += dp_phi[a] * g
                u_tot += dp_u[a] * abs(g)
    else:
        phi_tot = sum(dp_phi[active_lo : active_hi + 1], 0j)
        u_tot = sum(dp_u[active_lo : active_hi + 1])

    inv_ek = 1.0 / float(ek_count)
    return ek_count, phi_tot, abs(phi_tot) * inv_ek, u_tot * inv_ek


def dp_U_free_even(
    L: int, K: int, xi: int, base: int = 3, ek_count: int | None = None
) -> float:
    """Exact Tao majorant freeing even indices j = 2, 4, ... (fixing i_0=0, i_1=1, i_3, i_5, ...)."""
    if ek_count is None:
        ek_count = exact_count_E_K(L, K, base)
    B = boundary_B(K, base)
    f = phase_table(L, K, xi, base)
    # Fixed indices: 0, 1, 3, 5, ... (note i_0=0, i_1=1 forced for base=3)
    fixed_odd = list(range(1, K, 2))
    prefs: Dict[int, List[complex]] = {}
    for j in range(2, K, 2):
        row = f[j]
        p = [0j] * (L + 1)
        acc = 0j
        for i in range(L):
            acc += row[i]
            p[i + 1] = acc
        prefs[j] = p

    # Start at j = 1: i_1 in [1, min(B[1], L - (K - 1))]
    dp_u = [0.0] * L
    lo1 = 1
    hi1 = min(B[1], L - (K - 1))
    for i1 in range(lo1, hi1 + 1):
        dp_u[i1] = 1.0
    active_lo, active_hi = lo1, hi1

    for idx in range(len(fixed_odd) - 1):
        j_free = fixed_odd[idx] + 1
        j_next = fixed_odd[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        p_free = prefs[j_free]
        ndp_u = [0.0] * L
        nlo, nhi = L, -1
        for a in range(active_lo, active_hi + 1):
            ua = dp_u[a]
            if ua == 0.0:
                continue
            base_pref = p_free[a + 1]
            b_lo = j_next if j_next > a + 2 else a + 2
            if b_lo <= b_next_max:
                if b_lo < nlo:
                    nlo = b_lo
                if b_next_max > nhi:
                    nhi = b_next_max
            for b in range(b_lo, b_next_max + 1):
                hi = b - 1 if (b - 1) < b_free else b_free
                if hi > a:
                    ndp_u[b] += ua * abs(p_free[hi + 1] - base_pref)
        dp_u = ndp_u
        active_lo, active_hi = nlo, nhi

    if K % 2 == 1:
        # Last index K-1 is even (free)
        j_free = K - 1
        hi_lim = min(L - 1, B[j_free])
        p_free = prefs[j_free]
        p_top = p_free[hi_lim + 1]
        u_tot = 0.0
        for a in range(active_lo, active_hi + 1):
            if a < hi_lim:
                u_tot += dp_u[a] * abs(p_top - p_free[a + 1])
    else:
        u_tot = sum(dp_u[active_lo : active_hi + 1])
    return u_tot / float(ek_count)


def enumerate_admissible_words(L: int, K: int, base: int = 3) -> List[Tuple[int, ...]]:
    """Brute-force enumerate all admissible 1-position tuples (i_0, ..., i_{K-1}) in E_K."""
    B = boundary_B(K, base)
    res: List[Tuple[int, ...]] = []
    cur = [0] * K

    def rec(j: int, lo: int) -> None:
        if j == K:
            res.append(tuple(cur))
            return
        hi = min(B[j], L - (K - j))
        for pos in range(lo, hi + 1):
            cur[j] = pos
            rec(j + 1, pos + 1)

    rec(1, 1)
    return res


def direct_y0_from_positions(
    L: int, positions: Tuple[int, ...], q: int = 3, d: int = 1
) -> Tuple[int, int]:
    """Compute exact (x_0(w), y_0(w) = T^L(x_0(w))) directly by iterating T_{q,d} L times."""
    K = len(positions)
    C = 0
    for j, pos in enumerate(positions):
        C += d * (1 << pos) * (q ** (K - 1 - j))
    mod2L = 1 << L
    inv_qK = pow(q ** K, -1, mod2L)
    x0 = (-C * inv_qK) % mod2L
    # Verify literally by running compressed map L times
    pos_set = set(positions)
    x = x0
    for s in range(L):
        bit = x & 1
        assert (s in pos_set) == (bit == 1), f"Parity mismatch at step {s}"
        if bit == 1:
            x = (q * x + d) >> 1
        else:
            x >>= 1
    return x0, x


def torus_dist(a: float, b: float) -> float:
    diff = abs((a - b) % 1.0)
    return diff if diff <= 0.5 else 1.0 - diff


def run_gate1() -> Dict[str, object]:
    """Gate 1: Exact congruence & DP factorization verification at L = 16, 18 (plus controls)."""
    print("=" * 78)
    print("GATE 1: Exact Congruence & DP Factorization Verification (L = 16, 18)")
    print("=" * 78)
    results = {}
    all_pass = True

    for L, K in [(16, 11), (18, 12)]:
        M = 3 ** K
        xi0 = (M - 1) // 2
        words = enumerate_admissible_words(L, K, base=3)
        ek_bf = len(words)
        ek_dp = exact_count_E_K(L, K, base=3)
        assert ek_bf == ek_dp, f"Count mismatch at L={L}: {ek_bf} vs {ek_dp}"

        # Direct y0 for 3n+1, 3n-1, 3n+5
        y0_plus = []
        y0_minus = []
        y0_plus5 = []
        max_phase_err = 0.0
        exact_mod_failures = 0

        # Precompute 2^{-(L-i)} mod 3^{j+1} for exact mod check
        inv_2_table = []
        Mj = 1
        for j in range(K):
            Mj *= 3
            row = [pow(2, -(L - i), Mj) for i in range(L)]
            inv_2_table.append(row)

        test_xis = [1, xi0, xi0 + 1, xi0 - 3, 1 << (L - 2)]

        for w in words:
            _, yp = direct_y0_from_positions(L, w, q=3, d=1)
            _, ym = direct_y0_from_positions(L, w, q=3, d=-1)
            _, y5 = direct_y0_from_positions(L, w, q=3, d=5)
            assert ym == M - yp, "3n-1 y0 duality failed"
            assert (y5 - 5 * yp) % M == 0, "3n+5 congruence failed"
            y0_plus.append(yp)
            y0_minus.append(ym)
            y0_plus5.append(y5)

            # Exact integer check of sum_{j=0}^{K-1} inv(2^{L-i_j}, 3^{j+1}) * 3^{K-1-j} == yp (mod 3^K)
            rhs_mod = 0
            p3 = M // 3
            for j, pos in enumerate(w):
                rhs_mod = (rhs_mod + inv_2_table[j][pos] * p3) % M
                p3 //= 3
            if rhs_mod != (yp % M):
                exact_mod_failures += 1

            # Float congruence check for xi0 and xi0+1
            for xi in (xi0, xi0 + 1):
                lhs = ((xi * yp) % M) / M
                rhs = 0.0
                Mj = 1
                for j, pos in enumerate(w):
                    Mj *= 3
                    rhs += ((xi * inv_2_table[j][pos]) % Mj) / Mj
                err = torus_dist(lhs, rhs)
                if err > max_phase_err:
                    max_phase_err = err

        # Compare brute-force Phi_K(xi) and brute-force U_K(xi) against DP
        max_phi_err = 0.0
        max_u_err = 0.0
        max_sign_blind_err = 0.0
        B = boundary_B(K, 3)

        # Group words by fixed even positions for brute-force U_K check
        even_groups: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
        for w in words:
            key = tuple(w[j] for j in range(0, K, 2))
            even_groups.setdefault(key, []).append(w)

        for xi in test_xis:
            # Brute force Phi_K
            phi_bf = 0j
            phi_bf_minus = 0j
            for yp, ym in zip(y0_plus, y0_minus):
                ang_p = TWO_PI * (((xi * yp) % M) / M)
                ang_m = TWO_PI * (((xi * ym) % M) / M)
                phi_bf += complex(math.cos(ang_p), math.sin(ang_p))
                phi_bf_minus += complex(math.cos(ang_m), math.sin(ang_m))
            sb_err = abs(abs(phi_bf) - abs(phi_bf_minus))
            if sb_err > max_sign_blind_err:
                max_sign_blind_err = sb_err

            # Brute force U_K via fixed even groups
            f = phase_table(L, K, xi, base=3)
            u_sum_bf = 0.0
            for key in even_groups:
                prod_g = 1.0
                for idx_e in range(len(key)):
                    j_free = 2 * idx_e + 1
                    if j_free >= K:
                        break
                    a = key[idx_e]
                    if j_free + 1 < K:
                        b = key[idx_e + 1]
                        hi = min(b - 1, B[j_free])
                    else:
                        hi = min(L - 1, B[j_free])
                    g = sum(f[j_free][i] for i in range(a + 1, hi + 1))
                    prod_g *= abs(g)
                u_sum_bf += prod_g
            u_bf = u_sum_bf / ek_bf

            ek2, phi_dp, _, u_dp = dp_phi_and_U(L, K, xi, base=3, ek_count=ek_dp)
            assert ek2 == ek_bf
            phi_err = abs(phi_dp - phi_bf)
            u_err = abs(u_dp - u_bf)
            if phi_err > max_phi_err:
                max_phi_err = phi_err
            if u_err > max_u_err:
                max_u_err = u_err

        # Also check S_+(L) vs S_-(L)
        s_plus = sum(1 if (yp % 2 == 0) else -1 for yp in y0_plus)
        s_minus = sum(1 if (ym % 2 == 0) else -1 for ym in y0_minus)
        assert s_minus == -s_plus, "S_-(L) != -S_+(L)"

        passed = (
            exact_mod_failures == 0
            and max_phase_err < 1e-12
            and (max_phi_err / ek_bf) < 1e-12
            and max_phi_err < 1e-11
            and max_u_err < 1e-12
            and max_sign_blind_err < 1e-12
        )
        all_pass = all_pass and passed
        results[(L, K)] = {
            "ek": ek_bf,
            "exact_mod_failures": exact_mod_failures,
            "max_phase_err": max_phase_err,
            "max_phi_err": max_phi_err,
            "max_phi_rel_err": max_phi_err / ek_bf,
            "max_u_err": max_u_err,
            "max_sign_blind_err": max_sign_blind_err,
            "S_plus": s_plus,
            "S_minus": s_minus,
            "pass": passed,
        }
        print(
            f"L={L:2d}, K={K:2d}: |E_K|={ek_bf:4d} (DP exact), mod3^K_fail={exact_mod_failures}, "
            f"phase_err={max_phase_err:.2e}, phi_err={max_phi_err:.2e} (norm={max_phi_err/ek_bf:.2e}), "
            f"U_err={max_u_err:.2e}, |Phi_+-Phi_-|={max_sign_blind_err:.2e}, "
            f"S+={s_plus:+d}, S-={s_minus:+d} -> {'PASS' if passed else 'FAIL'}"
        )

    # Control: 5n+1 exact verification at L = 16 (K=7) and L = 18 (K=8)
    for L in (16, 18):
        K5 = k_star(L, base=5)
        M5 = 5 ** K5
        xi0_5 = (M5 - 1) // 2
        words5 = enumerate_admissible_words(L, K5, base=5)
        ek5_dp = exact_count_E_K(L, K5, base=5)
        assert len(words5) == ek5_dp
        phi5_bf = 0j
        for w in words5:
            _, y5 = direct_y0_from_positions(L, w, q=5, d=1)
            ang = TWO_PI * (((xi0_5 * y5) % M5) / M5)
            phi5_bf += complex(math.cos(ang), math.sin(ang))
        _, phi5_dp, _, u5_dp = dp_phi_and_U(L, K5, xi0_5, base=5, ek_count=ek5_dp)
        err5 = abs(phi5_dp - phi5_bf)
        assert err5 < 1e-12, f"5n+1 DP mismatch: {err5}"
        print(
            f"Control 5n+1 L={L:2d}, K={K5:2d}: |E_K|={ek5_dp:4d} (DP exact), "
            f"phi_err={err5:.2e}, U(xi0)={u5_dp:.5f} -> PASS"
        )

    assert all_pass, "Gate 1 failed!"
    return {"pass": all_pass, "details": results}


def run_gate2_gate3() -> Dict[str, object]:
    """Gate 2 & Gate 3: Exponential decay of U_K(xi_0+t), Gap G2 K-shifts, and dyadic resonance."""
    print("\n" + "=" * 78)
    print("GATE 2 & GATE 3: Decay of U_K(xi_0 + t), Shifted K (Gap G2), & U_K(2^{L-2})")
    print("=" * 78)
    Ls = [24, 36, 48, 64, 80, 96]
    ts = list(range(-8, 9))
    gate2_pass = True
    gate3_pass = True
    gate2_min_rate_L48 = float("inf")
    gate3_min_dyadic = float("inf")

    print("\n[2A] Critical K = K*(L): t in [-8, 8], worst-case U, |Phi|/N, rate, and dyadic resonance:")
    print(
        f"{'L':>3s} {'K*':>3s} {'U(xi0)':>11s} {'|Phi0|/N':>11s} {'max_t U':>11s} {'worst_t':>7s} "
        f"{'min_rate':>9s} {'U(2^{L-2})':>11s} {'max_t<=8 U(t)':>13s}"
    )

    per_L_summary = {}
    for L in Ls:
        K = k_star(L, 3)
        M = 3 ** K
        xi0 = (M - 1) // 2
        ek = exact_count_E_K(L, K, 3)

        u0 = 0.0
        p0 = 0.0
        max_u = -1.0
        worst_t = 0
        t_rows = {}
        for t in ts:
            _, _, pnorm, uval = dp_phi_and_U(L, K, xi0 + t, 3, ek)
            t_rows[t] = (uval, pnorm)
            if t == 0:
                u0, p0 = uval, pnorm
            if uval > max_u:
                max_u = uval
                worst_t = t

        min_rate = -math.log2(max_u) / L
        if L >= 48:
            if min_rate < gate2_min_rate_L48:
                gate2_min_rate_L48 = min_rate
            if min_rate < 0.10:
                gate2_pass = False

        _, _, p_dyad, u_dyad = dp_phi_and_U(L, K, 1 << (L - 2), 3, ek)
        if u_dyad < gate3_min_dyadic:
            gate3_min_dyadic = u_dyad
        if u_dyad <= 0.90:
            gate3_pass = False

        # Small frequencies U(t) for t = 1..8 (needed by smoothed boundary excision)
        max_u_small_t = max(dp_phi_and_U(L, K, t, 3, ek)[3] for t in range(1, 9))

        per_L_summary[L] = {
            "K": K,
            "ek": ek,
            "u0": u0,
            "p0": p0,
            "max_u": max_u,
            "worst_t": worst_t,
            "min_rate": min_rate,
            "u_dyad": u_dyad,
            "p_dyad": p_dyad,
            "max_u_small_t": max_u_small_t,
            "t_rows": t_rows,
        }
        print(
            f"{L:3d} {K:3d} {u0:11.3e} {p0:11.3e} {max_u:11.3e} {worst_t:7d} "
            f"{min_rate:9.4f} {u_dyad:11.5f} {max_u_small_t:13.3e}"
        )

    # Wave 52 cross-check at L = 128, K = 81 (t = 0 and dyadic) + even-vs-odd free parity check
    L128 = 128
    K128 = k_star(L128, 3)
    M128 = 3 ** K128
    ek128 = exact_count_E_K(L128, K128, 3)
    _, _, p128, u128 = dp_phi_and_U(L128, K128, (M128 - 1) // 2, 3, ek128)
    _, _, _, u128_dyad = dp_phi_and_U(L128, K128, 1 << (L128 - 2), 3, ek128)
    print(
        f"Wave 52 cross-check L=128, K={K128}: U(xi0)={u128:.3e}, |Phi|/N={p128:.3e}, "
        f"rate={-math.log2(u128)/L128:.4f}, U(2^126)={u128_dyad:.5f}"
    )
    # Also check freeing EVEN indices j = 2, 4, ..., K-1 at L=48, 96, 128 (odd K)
    print("  Parity-of-free-set check (freeing j=2,4,.. vs j=1,3,.. at L=48, 96, 128):")
    for L_chk in (48, 96, 128):
        K_chk = k_star(L_chk, 3)
        M_chk = 3 ** K_chk
        xi0_chk = (M_chk - 1) // 2
        ek_chk = exact_count_E_K(L_chk, K_chk, 3)
        u_even_free = dp_U_free_even(L_chk, K_chk, xi0_chk, 3, ek_chk)
        u_odd_free = per_L_summary[L_chk]["u0"] if L_chk in per_L_summary else u128
        print(
            f"    L={L_chk:3d} (K={K_chk}): U_odd_free={u_odd_free:.3e} (rate={-math.log2(u_odd_free)/L_chk:.4f}), "
            f"U_even_free={u_even_free:.3e} (rate={-math.log2(u_even_free)/L_chk:.4f})"
        )

    # Detailed t-profile at L = 64 and L = 96 (showing non-primitive 3 | (xi0+t) at t in {-7,-4,-1,2,5,8})
    print("\n[2B] Full t in [-8, 8] profile at L = 64 (K=41) and L = 96 (K=61):")
    print(f"{'t':>4s} {'v3(xi0+t)':>9s} {'U_64':>11s} {'rate_64':>8s} {'U_96':>11s} {'rate_96':>8s} {'|Phi_96|/N':>11s}")
    for t in ts:
        # Compute 3-adic valuation of xi0 + t (same for all K >= 5 since 2*(xi0+t) = 3^K + 2t - 1)
        c0 = abs(2 * t - 1)
        v3 = 0
        tmp = c0
        while tmp > 0 and tmp % 3 == 0:
            v3 += 1
            tmp //= 3
        u64, _ = per_L_summary[64]["t_rows"][t]
        u96, p96 = per_L_summary[96]["t_rows"][t]
        print(
            f"{t:4d} {v3:9d} {u64:11.3e} {-math.log2(u64)/64:8.4f} "
            f"{u96:11.3e} {-math.log2(u96)/96:8.4f} {p96:11.3e}"
        )

    # Deep non-primitive stress test: 3^r | (xi0 + t) for r = 1, 2, 3, 4, 5 at L = 64, 96
    print("\n[2C] Deep non-primitive 3^r | (xi0 + t) probe (Gap G2) at L = 64, 96:")
    for L in (64, 96):
        K = k_star(L, 3)
        M = 3 ** K
        xi0 = (M - 1) // 2
        ek = per_L_summary[L]["ek"]
        parts = []
        for r in (0, 1, 2, 3, 4, 5):
            # Pick smallest |t| with 3^r | (xi0 + t), i.e., 2t - 1 = 3^r -> t = (3^r + 1)//2
            t_np = 0 if r == 0 else (3 ** r + 1) // 2
            _, _, _, u_np = dp_phi_and_U(L, K, xi0 + t_np, 3, ek)
            parts.append(f"r={r}(t={t_np}): U={u_np:.2e}(rate={-math.log2(u_np)/L:.3f})")
        print(f"  L={L}: " + " | ".join(parts[:3]))
        print(f"        " + " | ".join(parts[3:]))

    # Shifted K = K* + dK (Gap G2 uniformity over K) + exact weight share |E_K|/|E_1|
    print("\n[2D] Shifted K = K*(L) + dK (Gap G2 uniformity, worst over t in [-8, 8], & |E_K|/|E_1|):")
    print(
        f"{'L':>3s} {'dK':>3s} {'K':>3s} {'|EK|/|E1|':>10s} {'U(xi0)':>11s} {'max_t U':>11s} "
        f"{'worst_t':>7s} {'min_rate':>9s} {'U(2^{L-2})':>11s}"
    )
    shift_results = {}
    for L in (48, 64, 80, 96):
        K0 = k_star(L, 3)
        e1_L = sum(exact_count_E_K(L, kk, 3) for kk in range(K0, L + 1))
        for dK in (0, 1, 2, 4, max(6, L // 10)):
            K = K0 + dK
            if K >= L:
                continue
            M = 3 ** K
            xi0 = (M - 1) // 2
            ek = exact_count_E_K(L, K, 3)
            max_u = -1.0
            worst_t = 0
            u0 = 0.0
            for t in ts:
                _, _, _, uval = dp_phi_and_U(L, K, xi0 + t, 3, ek)
                if t == 0:
                    u0 = uval
                if uval > max_u:
                    max_u = uval
                    worst_t = t
            _, _, _, u_dyad = dp_phi_and_U(L, K, 1 << (L - 2), 3, ek)
            rate = -math.log2(max_u) / L
            share = ek / e1_L
            shift_results[(L, dK)] = (share, u0, max_u, rate, u_dyad)
            print(
                f"{L:3d} {dK:3d} {K:3d} {share:10.3e} {u0:11.3e} {max_u:11.3e} "
                f"{worst_t:7d} {rate:9.4f} {u_dyad:11.5f}"
            )

    print(
        f"\nGATE 2 VERDICT (min rate at L>=48, K=K*, |t|<=8 >= 0.10): "
        f"min_rate = {gate2_min_rate_L48:.4f} -> {'PASS' if gate2_pass else 'FAIL'}"
    )
    print(
        f"GATE 3 VERDICT (U(2^{{L-2}}) > 0.90 at every L): "
        f"min_U_dyad = {gate3_min_dyadic:.5f} -> {'PASS' if gate3_pass else 'FAIL'}"
    )
    return {
        "gate2_pass": gate2_pass,
        "gate2_min_rate": gate2_min_rate_L48,
        "gate3_pass": gate3_pass,
        "gate3_min_dyadic": gate3_min_dyadic,
        "per_L": per_L_summary,
        "shifts": shift_results,
    }


def scan_black_segments_and_white_walls(
    K_list: Sequence[int],
    c0_list: Sequence[int],
    eps_inv: int = 12,
    check_walls: bool = True,
) -> Dict[Tuple[int, int], Dict[str, float]]:
    """Exact modular scan of v(n, J) = {c0 * 2^{-n} / 3^J} for n in [1, L(K)], J in [1, K].

    Simultaneously measures:
    - s_horiz: max consecutive-J black run at fixed n >= 1 (on full [1, L(K)] and on admissible lattice),
    - s_slope: max consecutive-J black run with step Delta n in {1, 2} (slope ~ log2 3),
    - s_path:  max consecutive-J black run with any admissible decreasing step n_{r+1} <= n_r - 1,
    - 1-column and 2-column White-Wall checks (exact integer arithmetic, fixed n AND shifted n-Delta),
    - black-site density in the critical-slope corridor |n - J log2 3| <= 3 sqrt(L)
      and in the Collatz corridor |(L - n) - J log2 3| <= 3 sqrt(L).
    """
    K_max = max(K_list)
    L_by_K = {K: int(K * LOG2_3) for K in K_list}
    L_max = L_by_K[K_max]
    # Exact white-wall fractions: 1/3 - 1/(3*eps_inv) = (eps_inv - 1) / (3 * eps_inv)
    # and 1/9 - 1/(9*eps_inv) = (eps_inv - 1) / (9 * eps_inv)
    ww1_num = eps_inv - 1
    ww1_den = 3 * eps_inv
    ww2_num = eps_inv - 1
    ww2_den = 9 * eps_inv

    K_set = set(K_list)
    B_max = boundary_B(K_max + 3, 3)
    out: Dict[Tuple[int, int], Dict[str, float]] = {}

    for c0 in c0_list:
        # Per-n state across J = 1 .. K_max + 2
        cur_horiz = [0] * (L_max + 1)
        max_horiz_by_n = [0] * (L_max + 1)
        prev_slope = [0] * (L_max + 1)
        max_slope_by_n = [0] * (L_max + 1)
        prev_any = [0] * (L_max + 1)
        max_any_by_n = [0] * (L_max + 1)

        # Track white wall stats per K
        # pending_col2[n] = True if (n, J-2) ended a maximal black run (and we check J now)
        pending_col2 = [False] * (L_max + 1)
        ww1_total = 0
        ww1_viol = 0
        ww1_min_v = 1.0
        ww2_total = 0
        ww2_viol = 0
        ww2_min_v = 1.0
        # Also shifted white wall along Delta in {1, 2} at J+1 and {2, 3} at J+2
        ww1_shift_total = 0
        ww1_shift_viol = 0
        ww2_shift_total = 0
        ww2_shift_viol = 0

        # Corridor counts per target K
        corr_black = {K: 0 for K in K_list}
        corr_total = {K: 0 for K in K_list}
        anti_black = {K: 0 for K in K_list}
        anti_total = {K: 0 for K in K_list}
        # Admissible-lattice max horiz per K
        adm_max_horiz = {K: 0 for K in K_list}

        M = 1
        for J in range(1, K_max + 3):
            M *= 3
            lo_thr = M // eps_inv
            hi_thr = M - lo_thr
            half_M = M >> 1

            # Compute exact r[n] = (c0 * 2^{-n}) mod M for n = 1 .. L_max
            r_col = [0] * (L_max + 1)
            r = ((c0 % M) * pow(2, -L_max, M)) % M
            for n in range(L_max, 0, -1):
                r_col[n] = r
                r <<= 1
                if r >= M:
                    r -= M

            # Precompute suffix max of prev_any for O(L) DP
            if J <= K_max:
                suf_any = [0] * (L_max + 2)
                best = 0
                for n in range(L_max, 0, -1):
                    suf_any[n] = best
                    if prev_any[n] > best:
                        best = prev_any[n]

            new_slope = [0] * (L_max + 1)
            new_any = [0] * (L_max + 1)
            next_pending_col2 = [False] * (L_max + 1)

            for n in range(1, L_max + 1):
                rv = r_col[n]
                is_black = (rv <= lo_thr) or (rv >= hi_thr)
                dist_int = rv if rv <= half_M else (M - rv)

                # Check col+2 white wall for runs that ended at J-2 (only count if J-2 <= K_max)
                if check_walls and pending_col2[n]:
                    ww2_total += 1
                    v_float = frac_from_mod(dist_int, M)
                    if v_float < ww2_min_v:
                        ww2_min_v = v_float
                    if dist_int * ww2_den < ww2_num * M:
                        ww2_viol += 1
                    # Shifted n - Delta for Delta in (2, 3)
                    for d_sh in (2, 3):
                        n2 = n - d_sh
                        if n2 >= 1:
                            rv2 = r_col[n2]
                            d2 = rv2 if rv2 <= half_M else (M - rv2)
                            ww2_shift_total += 1
                            if d2 * (9 * eps_inv) < (eps_inv - (1 << d_sh)) * M:
                                ww2_shift_viol += 1

                if is_black:
                    if J <= K_max:
                        cur_horiz[n] += 1
                        if cur_horiz[n] > max_horiz_by_n[n]:
                            max_horiz_by_n[n] = cur_horiz[n]
                        # Slope step: n_prev in {n+1, n+2}
                        s_prev = 0
                        if n + 1 <= L_max and prev_slope[n + 1] > s_prev:
                            s_prev = prev_slope[n + 1]
                        if n + 2 <= L_max and prev_slope[n + 2] > s_prev:
                            s_prev = prev_slope[n + 2]
                        ns = s_prev + 1
                        new_slope[n] = ns
                        if ns > max_slope_by_n[n]:
                            max_slope_by_n[n] = ns
                        na = suf_any[n] + 1
                        new_any[n] = na
                        if na > max_any_by_n[n]:
                            max_any_by_n[n] = na
                else:
                    if cur_horiz[n] > 0:
                        # Maximal horizontal black segment ended at (n, J-1)!
                        if check_walls and (J - 1) <= K_max:
                            ww1_total += 1
                            v_float = frac_from_mod(dist_int, M)
                            if v_float < ww1_min_v:
                                ww1_min_v = v_float
                            if dist_int * ww1_den < ww1_num * M:
                                ww1_viol += 1
                            next_pending_col2[n] = True
                            # Shifted n - Delta for Delta in (1, 2)
                            for d_sh in (1, 2):
                                n1 = n - d_sh
                                if n1 >= 1:
                                    rv1 = r_col[n1]
                                    d1 = rv1 if rv1 <= half_M else (M - rv1)
                                    ww1_shift_total += 1
                                    if d1 * (3 * eps_inv) < (eps_inv - (1 << d_sh)) * M:
                                        ww1_shift_viol += 1
                        cur_horiz[n] = 0

            prev_slope = new_slope
            prev_any = new_any
            pending_col2 = next_pending_col2

            # Corridor & admissible-lattice tracking for each K >= J
            if J <= K_max:
                j_log = J * LOG2_3
                b_jm1 = B_max[J - 1]
                for K in K_list:
                    if J > K:
                        continue
                    Lk = L_by_K[K]
                    rad = 3.0 * math.sqrt(Lk)
                    # Critical-slope corridor |n - J log2 3| <= 3 sqrt(L)
                    n_lo = max(1, int(math.ceil(j_log - rad)))
                    n_hi = min(Lk, int(math.floor(j_log + rad)))
                    if n_lo <= n_hi:
                        corr_total[K] += n_hi - n_lo + 1
                        for n in range(n_lo, n_hi + 1):
                            rv = r_col[n]
                            if rv <= lo_thr or rv >= hi_thr:
                                corr_black[K] += 1
                    # Collatz anti-diagonal corridor |(L - n) - J log2 3| <= 3 sqrt(L)
                    an_lo = max(1, int(math.ceil(Lk - j_log - rad)))
                    an_hi = min(Lk, int(math.floor(Lk - j_log + rad)))
                    if an_lo <= an_hi:
                        anti_total[K] += an_hi - an_lo + 1
                        for n in range(an_lo, an_hi + 1):
                            rv = r_col[n]
                            if rv <= lo_thr or rv >= hi_thr:
                                anti_black[K] += 1
                    # Admissible range for (n = L - i_{J-1}, J): max(K-J+1, L - B[J-1]) <= n <= L - J + 1
                    adm_lo = max(1, K - J + 1, Lk - b_jm1)
                    adm_hi = min(Lk, Lk - J + 1)
                    for n in range(adm_lo, adm_hi + 1):
                        if cur_horiz[n] > adm_max_horiz[K]:
                            adm_max_horiz[K] = cur_horiz[n]

            if J in K_set:
                Lk = L_by_K[J]
                s_h = max(max_horiz_by_n[1 : Lk + 1])
                s_s = max(max_slope_by_n[1 : Lk + 1])
                s_a = max(max_any_by_n[1 : Lk + 1])
                out[(J, c0)] = {
                    "s_horiz": s_h,
                    "s_horiz_adm": adm_max_horiz[J],
                    "s_slope": s_s,
                    "s_any": s_a,
                    "corr_frac": corr_black[J] / corr_total[J] if corr_total[J] else 0.0,
                    "anti_frac": anti_black[J] / anti_total[J] if anti_total[J] else 0.0,
                }

        # Attach final white-wall audit to (K_max, c0)
        out[(K_max, c0)]["ww1_total"] = ww1_total
        out[(K_max, c0)]["ww1_viol"] = ww1_viol
        out[(K_max, c0)]["ww1_min_v"] = ww1_min_v
        out[(K_max, c0)]["ww2_total"] = ww2_total
        out[(K_max, c0)]["ww2_viol"] = ww2_viol
        out[(K_max, c0)]["ww2_min_v"] = ww2_min_v
        out[(K_max, c0)]["ww1_shift_total"] = ww1_shift_total
        out[(K_max, c0)]["ww1_shift_viol"] = ww1_shift_viol
        out[(K_max, c0)]["ww2_shift_total"] = ww2_shift_total
        out[(K_max, c0)]["ww2_shift_viol"] = ww2_shift_viol

    return out


def run_gate4_gate5_and_g3() -> Dict[str, object]:
    """Gate 4 (s_max), Gate 5 (1-col & 2-col White-Wall), and Gap G3 (j-bit scaling)."""
    print("\n" + "=" * 78)
    print("GATE 4 & GATE 5: Exact Black-Segment Depth s_max(K, c0) & 1/2-Col White-Wall")
    print("=" * 78)

    K_list = [32, 64, 128, 256, 512]
    c0_list = [1, 3, 5, 7, 9, 11, 13, 15]

    gate4_pass = True
    gate5_pass = True
    summary_by_eps = {}

    for eps_inv in (12, 24):
        print(f"\n[4/5] Exact Modular Lattice Scan at eps = 1/{eps_inv} (K = 32..512, c0 in {{1,3,..,15}}):")
        res = scan_black_segments_and_white_walls(K_list, c0_list, eps_inv=eps_inv, check_walls=True)
        summary_by_eps[eps_inv] = res

        print(
            f"{'K':>4s} {'3log2K':>6s} | "
            + " ".join(f"c={c:<2d}" for c in c0_list)
            + " | max_h  max_slp  max_any  corr_f"
        )
        for K in K_list:
            bound = 3.0 * math.log2(K)
            sh_vals = [res[(K, c)]["s_horiz"] for c in c0_list]
            ss_vals = [res[(K, c)]["s_slope"] for c in c0_list]
            sa_vals = [res[(K, c)]["s_any"] for c in c0_list]
            cf_mean = sum(res[(K, c)]["corr_frac"] for c in c0_list) / len(c0_list)
            max_h = max(sh_vals)
            max_s = max(ss_vals)
            max_a = max(sa_vals)
            if max_h > bound or max_s > bound:
                gate4_pass = False
            row_str = " ".join(f"{v:4d}" for v in sh_vals)
            print(f"{K:4d} {bound:6.2f} | {row_str} | {max_h:5d}  {max_s:7d}  {max_a:7d}  {cf_mean:6.4f}")

        # White-wall summary across all c0 at K = 512
        ww1_tot = sum(res[(512, c)]["ww1_total"] for c in c0_list)
        ww1_vio = sum(res[(512, c)]["ww1_viol"] for c in c0_list)
        ww1_min = min(res[(512, c)]["ww1_min_v"] for c in c0_list)
        ww2_tot = sum(res[(512, c)]["ww2_total"] for c in c0_list)
        ww2_vio = sum(res[(512, c)]["ww2_viol"] for c in c0_list)
        ww2_min = min(res[(512, c)]["ww2_min_v"] for c in c0_list)
        ww1_sh_tot = sum(res[(512, c)]["ww1_shift_total"] for c in c0_list)
        ww1_sh_vio = sum(res[(512, c)]["ww1_shift_viol"] for c in c0_list)
        ww2_sh_tot = sum(res[(512, c)]["ww2_shift_total"] for c in c0_list)
        ww2_sh_vio = sum(res[(512, c)]["ww2_shift_viol"] for c in c0_list)

        if ww1_vio > 0 or ww2_vio > 0:
            gate5_pass = False
        print(
            f"  White-Wall (eps=1/{eps_inv}, K<=512, all 8 c0): "
            f"Col+1: {ww1_vio}/{ww1_tot} viol (min ||v||={ww1_min:.5f} vs thr={(eps_inv-1)/(3*eps_inv):.5f}); "
            f"Col+2: {ww2_vio}/{ww2_tot} viol (min ||v||={ww2_min:.5f} vs thr={(eps_inv-1)/(9*eps_inv):.5f})"
        )
        print(
            f"  Shifted White-Wall (Delta in {{1,2}} / {{2,3}}): "
            f"Col+1: {ww1_sh_vio}/{ww1_sh_tot} viol; Col+2: {ww2_sh_vio}/{ww2_sh_tot} viol"
        )

    # Gap G3 scaling probe: c0 = 2^j * r +/- 1 for j = 1, 2, 4, 8, 12, 16, 20
    print("\n" + "=" * 78)
    print("GAP G3 SCALING PROBE: j-Bit Continuation (c0 = 2^j * r +/- 1, U_K(xi_j))")
    print("=" * 78)
    j_vals = [1, 2, 4, 8, 12, 16, 20]
    g3_c0s = []
    g3_map: Dict[int, List[int]] = {}
    for j in j_vals:
        # Three representative c0 per j: 2^j + 1, 2^j - 1 (or 3 if j=1), 3*2^j + 1
        cands = [((1 << j) + 1), max(1, (1 << j) - 1), (3 << j) + 1]
        # Ensure distinct positive odd integers (including any divisible by 3 so we see primitive & non-primitive!)
        g3_map[j] = cands
        for c in cands:
            if c not in g3_c0s:
                g3_c0s.append(c)

    g3_scan = scan_black_segments_and_white_walls([128, 256], g3_c0s, eps_inv=12, check_walls=False)
    print("\n[G3-A] Black-segment depth & corridor density vs j (K = 128, 256, eps = 1/12; theory random = 0.1667):")
    print(
        f"{'j':>3s} {'c0 samples (v3)':>28s} | {'K=128 s_h':>9s} {'s_slp':>5s} {'corr':>7s} {'anti':>7s} | "
        f"{'K=256 s_h':>9s} {'s_slp':>5s} {'corr':>7s} {'anti':>7s}"
    )
    for j in j_vals:
        cs = g3_map[j]
        v3s = []
        for c in cs:
            v3 = 0
            t = c
            while t % 3 == 0:
                v3 += 1
                t //= 3
            v3s.append(v3)
        sh128 = max(g3_scan[(128, c)]["s_horiz"] for c in cs)
        ss128 = max(g3_scan[(128, c)]["s_slope"] for c in cs)
        cf128 = sum(g3_scan[(128, c)]["corr_frac"] for c in cs) / len(cs)
        af128 = sum(g3_scan[(128, c)]["anti_frac"] for c in cs) / len(cs)
        sh256 = max(g3_scan[(256, c)]["s_horiz"] for c in cs)
        ss256 = max(g3_scan[(256, c)]["s_slope"] for c in cs)
        cf256 = sum(g3_scan[(256, c)]["corr_frac"] for c in cs) / len(cs)
        af256 = sum(g3_scan[(256, c)]["anti_frac"] for c in cs) / len(cs)
        label = f"2^{j}+/-1,3*2^{j}+1 (v3={v3s})"
        print(
            f"{j:3d} {label:>28s} | {sh128:9d} {ss128:5d} {cf128:7.4f} {af128:7.4f} | "
            f"{sh256:9d} {ss256:5d} {cf256:7.4f} {af256:7.4f}"
        )

    # U_K(xi_j) for j = 1, 2, 3, 4, 6, 8 continuation bits at L = 48, 64, 80
    print("\n[G3-B] Exact U_K(xi_j) for j-bit continuation frequencies xi_j = round(3^K * a / 2^j):")
    print(f"{'j':>3s} {'a':>4s} | {'L=48 U':>11s} {'rate':>7s} | {'L=64 U':>11s} {'rate':>7s} | {'L=80 U':>11s} {'rate':>7s} {'|Phi80|/N':>11s}")
    g3_dp_rows = []
    eks = {L: exact_count_E_K(L, k_star(L, 3), 3) for L in (48, 64, 80)}
    for j in (1, 2, 3, 4, 6, 8, 12, 16):
        # Test odd numerators a = 1 and a = (2^(j-1) - 1) or 3 when distinct
        a_list = [1] if j == 1 else [1, 3] if j == 2 else [1, (1 << (j - 1)) - 1]
        for a in a_list:
            vals = {}
            for L in (48, 64, 80):
                K = k_star(L, 3)
                M = 3 ** K
                # Exact nearest integer to M * a / 2^j
                xi_j = (M * a + (1 << (j - 1))) >> j
                _, _, pnorm, uval = dp_phi_and_U(L, K, xi_j, 3, eks[L])
                vals[L] = (uval, -math.log2(uval) / L, pnorm)
            g3_dp_rows.append((j, a, vals))
            print(
                f"{j:3d} {a:4d} | {vals[48][0]:11.3e} {vals[48][1]:7.4f} | "
                f"{vals[64][0]:11.3e} {vals[64][1]:7.4f} | "
                f"{vals[80][0]:11.3e} {vals[80][1]:7.4f} {vals[80][2]:11.3e}"
            )

    print(
        f"\nGATE 4 VERDICT (s_max <= 3 log2 K for K=32..512, c0 in {{1..15}}, eps=1/12 & 1/24): "
        f"{'PASS' if gate4_pass else 'FAIL'}"
    )
    print(
        f"GATE 5 VERDICT (0 violations on 1-col & 2-col White-Wall Lemmas): "
        f"{'PASS' if gate5_pass else 'FAIL'}"
    )
    return {
        "gate4_pass": gate4_pass,
        "gate5_pass": gate5_pass,
        "by_eps": summary_by_eps,
        "g3_dp": g3_dp_rows,
    }


def ballot_height_exact(L: int, K: int) -> Dict[str, float]:
    """Exact distribution of ballot height h_s = k_s - s/log2(3) at s = L/2 on E_K and at s = L on E_1."""
    # Exact forward DP: fwd[s][k] = number of admissible length-s prefixes with weight k
    fwd = [[0] * (L + 1) for _ in range(L + 1)]
    fwd[0][0] = 1
    kmin = [0] * (L + 1)
    for s in range(1, L + 1):
        kmin[s] = k_star(s, 3)
        for k in range(kmin[s], s + 1):
            # Previous step s-1 had weight k (bit 0) or k-1 (bit 1)
            tot = 0
            if k <= s - 1:
                tot += fwd[s - 1][k]
            if k - 1 >= 0:
                tot += fwd[s - 1][k - 1]
            fwd[s][k] = tot

    # Exact distribution of h_L on E_1
    e1_tot = sum(fwd[L][k] for k in range(kmin[L], L + 1))
    mean_hL_E1 = sum(fwd[L][k] * (k - L / LOG2_3) for k in range(kmin[L], L + 1)) / e1_tot
    var_hL_E1 = (
        sum(fwd[L][k] * ((k - L / LOG2_3) - mean_hL_E1) ** 2 for k in range(kmin[L], L + 1)) / e1_tot
    )

    # Exact backward DP to (L, K) for E_K
    bwd = [[0] * (K + 1) for _ in range(L + 1)]
    bwd[L][K] = 1
    for s in range(L - 1, -1, -1):
        lo_k = kmin[s]
        hi_k = min(s, K)
        for k in range(lo_k, hi_k + 1):
            tot = 0
            if k >= kmin[s + 1]:
                tot += bwd[s + 1][k]
            if k + 1 <= K and k + 1 >= kmin[s + 1]:
                tot += bwd[s + 1][k + 1]
            bwd[s][k] = tot

    ek = fwd[L][K]
    assert bwd[0][0] == ek
    mid = L // 2
    dist_mid = {}
    for k in range(kmin[mid], min(mid, K) + 1):
        c = fwd[mid][k] * bwd[mid][k]
        if c > 0:
            dist_mid[k] = c / ek

    mean_hmid = sum(p * (k - mid / LOG2_3) for k, p in dist_mid.items())
    std_hmid = math.sqrt(sum(p * ((k - mid / LOG2_3) - mean_hmid) ** 2 for k, p in dist_mid.items()))
    # Quantiles of h_mid
    cdf = 0.0
    p10 = p50 = p90 = 0.0
    for k in sorted(dist_mid):
        cdf += dist_mid[k]
        h = k - mid / LOG2_3
        if p10 == 0.0 and cdf >= 0.10:
            p10 = h
        if p50 == 0.0 and cdf >= 0.50:
            p50 = h
        if p90 == 0.0 and cdf >= 0.90:
            p90 = h

    return {
        "ek": ek,
        "e1": e1_tot,
        "ek_share_e1": ek / e1_tot,
        "hL_EK": K - L / LOG2_3,
        "mean_hL_E1": mean_hL_E1,
        "std_hL_E1": math.sqrt(var_hL_E1),
        "mean_hmid_EK": mean_hmid,
        "std_hmid_EK": std_hmid,
        "p10_hmid": p10,
        "p50_hmid": p50,
        "p90_hmid": p90,
    }


def g1_free_window_and_exit_dp(L: int, K: int, gamma: float = 0.90) -> Dict[str, float]:
    """Exact DP under uniform measure on E_K for free-window & cancelling-exit statistics at xi_0."""
    M = 3 ** K
    xi0 = (M - 1) // 2
    B = boundary_B(K, 3)
    f = phase_table(L, K, xi0, 3)
    even_js = list(range(0, K, 2))
    n_free = K // 2

    prefs: Dict[int, List[complex]] = {}
    for j in range(1, K, 2):
        row = f[j]
        p = [0j] * (L + 1)
        acc = 0j
        for i in range(L):
            acc += row[i]
            p[i + 1] = acc
        prefs[j] = p

    # Exact forward & backward count DPs on even positions to get exact edge probabilities under Unif(E_K)
    fwd: List[Dict[int, int]] = [{0: 1}]
    for idx in range(len(even_js) - 1):
        j_free = even_js[idx] + 1
        j_next = even_js[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        ndp: Dict[int, int] = {}
        for a, cnt in fwd[-1].items():
            for b in range(max(j_next, a + 2), b_next_max + 1):
                wlen = min(b - 1, b_free) - a
                if wlen > 0:
                    ndp[b] = ndp.get(b, 0) + cnt * wlen
        fwd.append(ndp)

    # Backward counts from each even index
    bwd: List[Dict[int, int]] = [{} for _ in range(len(even_js))]
    if K % 2 == 0:
        hi_lim = min(L - 1, B[K - 1])
        for a in fwd[-1]:
            if hi_lim > a:
                bwd[-1][a] = hi_lim - a
    else:
        for a in fwd[-1]:
            bwd[-1][a] = 1

    for idx in range(len(even_js) - 2, -1, -1):
        j_free = even_js[idx] + 1
        j_next = even_js[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        cur_b: Dict[int, int] = {}
        nxt_b = bwd[idx + 1]
        for a in fwd[idx]:
            tot = 0
            for b in range(max(j_next, a + 2), b_next_max + 1):
                nb = nxt_b.get(b, 0)
                if nb:
                    wlen = min(b - 1, b_free) - a
                    if wlen > 0:
                        tot += wlen * nb
            if tot:
                cur_b[a] = tot
        bwd[idx] = cur_b

    ek = bwd[0][0]
    inv_ek = 1.0 / float(ek)

    # Exact expectations of window stats across all free indices
    exp_untrunc = 0.0
    exp_ge2 = 0.0
    exp_untrunc_ge2 = 0.0
    exp_canc_90 = 0.0
    exp_canc_75 = 0.0
    exp_mean_wlen = 0.0
    exp_log_gain = 0.0

    # Also exact full distribution of C = #{free m : |G_m|/|W_m| <= gamma}
    # dist[a] is a list of length (step + 1) of probabilities (normalized at end by ek)
    dist: Dict[int, List[float]] = {0: [1.0]}

    for idx in range(len(even_js) - 1):
        j_free = even_js[idx] + 1
        j_next = even_js[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        p_free = prefs[j_free]
        nxt_b = bwd[idx + 1]

        ndist: Dict[int, List[float]] = {}
        new_len = idx + 2
        for a, cnt_a in fwd[idx].items():
            vec_a = dist[a]
            base_p = p_free[a + 1]
            for b in range(max(j_next, a + 2), b_next_max + 1):
                nb = nxt_b.get(b, 0)
                if not nb:
                    continue
                hi = b - 1 if (b - 1) < b_free else b_free
                wlen = hi - a
                if wlen <= 0:
                    continue
                prob = (cnt_a * wlen * nb) * inv_ek
                untrunc = (b - 1) <= b_free
                ge2 = wlen >= 2
                g_abs = abs(p_free[hi + 1] - base_p)
                ratio = g_abs / wlen
                is_c90 = ratio <= gamma
                is_c75 = ratio <= 0.75

                if untrunc:
                    exp_untrunc += prob
                if ge2:
                    exp_ge2 += prob
                if untrunc and ge2:
                    exp_untrunc_ge2 += prob
                if is_c90:
                    exp_canc_90 += prob
                if is_c75:
                    exp_canc_75 += prob
                exp_mean_wlen += prob * wlen
                if ratio > 0.0:
                    exp_log_gain += prob * (-math.log2(ratio))

                # Update exact count distribution (unnormalized counts as float)
                vec_b = ndist.get(b)
                if vec_b is None:
                    vec_b = [0.0] * new_len
                    ndist[b] = vec_b
                shift = 1 if is_c90 else 0
                wf = float(wlen)
                for c_idx, val in enumerate(vec_a):
                    if val != 0.0:
                        vec_b[c_idx + shift] += val * wf
        dist = ndist

    # Handle final free index if K is even
    final_counts = [0.0] * (n_free + 1)
    if K % 2 == 0:
        j_free = K - 1
        b_free = B[j_free]
        hi_lim = min(L - 1, b_free)
        p_free = prefs[j_free]
        p_top = p_free[hi_lim + 1]
        for a, cnt_a in fwd[-1].items():
            wlen = hi_lim - a
            if wlen <= 0:
                continue
            prob = (cnt_a * wlen) * inv_ek
            untrunc = (L - 1) <= b_free
            ge2 = wlen >= 2
            g_abs = abs(p_top - p_free[a + 1])
            ratio = g_abs / wlen
            is_c90 = ratio <= gamma
            is_c75 = ratio <= 0.75
            if untrunc:
                exp_untrunc += prob
            if ge2:
                exp_ge2 += prob
            if untrunc and ge2:
                exp_untrunc_ge2 += prob
            if is_c90:
                exp_canc_90 += prob
            if is_c75:
                exp_canc_75 += prob
            exp_mean_wlen += prob * wlen
            if ratio > 0.0:
                exp_log_gain += prob * (-math.log2(ratio))
            shift = 1 if is_c90 else 0
            wf = float(wlen)
            for c_idx, val in enumerate(dist[a]):
                if val != 0.0:
                    final_counts[c_idx + shift] += val * wf
    else:
        for vec in dist.values():
            for c_idx, val in enumerate(vec):
                final_counts[c_idx] += val

    probs = [v * inv_ek for v in final_counts]
    # Exact quantiles and tail probabilities
    mean_c = sum(i * p for i, p in enumerate(probs))
    std_c = math.sqrt(sum(((i - mean_c) ** 2) * p for i, p in enumerate(probs)))
    cdf = 0.0
    q01 = q05 = q50 = q95 = 0
    for i, p in enumerate(probs):
        cdf += p
        if q01 == 0 and cdf >= 0.01:
            q01 = i
        if q05 == 0 and cdf >= 0.05:
            q05 = i
        if q50 == 0 and cdf >= 0.50:
            q50 = i
        if q95 == 0 and cdf >= 0.95:
            q95 = i
    p_zero = probs[0]
    p_le_quarter = sum(probs[: (n_free // 4) + 1])

    return {
        "n_free": n_free,
        "frac_untrunc": exp_untrunc / n_free,
        "frac_ge2": exp_ge2 / n_free,
        "frac_untrunc_ge2": exp_untrunc_ge2 / n_free,
        "mean_wlen": exp_mean_wlen / n_free,
        "frac_canc_90": exp_canc_90 / n_free,
        "frac_canc_75": exp_canc_75 / n_free,
        "mean_canc_90": mean_c,
        "std_canc_90": std_c,
        "q01_canc_90": q01,
        "q05_canc_90": q05,
        "q50_canc_90": q50,
        "q95_canc_90": q95,
        "p_zero_canc": p_zero,
        "p_le_nfree_div4": p_le_quarter,
        "mean_log2_gain_per_L": exp_log_gain / L,
    }


def run_g1_and_controls() -> None:
    """Gap G1 empirical diagnostics (L=48, 64, 96) + controls (3n-1, 3n+5, 5n+1)."""
    print("\n" + "=" * 78)
    print("GAP G1 DIAGNOSTIC: Ballot Height, Free-Window Stats, & Cancelling Exits (Exact DP)")
    print("=" * 78)

    print("\n[G1-A] Exact Ballot Height h_s = k_s - s/log2(3) on E_{K*} and E_1:")
    print(
        f"{'L':>3s} {'K*':>3s} {'h_L(EK)':>8s} {'E[h_L|E1]':>10s} {'sd[h_L|E1]':>10s} "
        f"{'E[h_mid|EK]':>11s} {'sd[h_mid]':>9s} {'P10/P50/P90(mid)':>20s} {'|EK|/|E1|':>10s}"
    )
    for L in (48, 64, 96):
        K = k_star(L, 3)
        bh = ballot_height_exact(L, K)
        qstr = f"{bh['p10_hmid']:.2f}/{bh['p50_hmid']:.2f}/{bh['p90_hmid']:.2f}"
        print(
            f"{L:3d} {K:3d} {bh['hL_EK']:8.3f} {bh['mean_hL_E1']:10.3f} {bh['std_hL_E1']:10.3f} "
            f"{bh['mean_hmid_EK']:11.3f} {bh['std_hmid_EK']:9.3f} {qstr:>20s} {bh['ek_share_e1']:10.4f}"
        )

    print("\n[G1-B] Exact Free-Window & Cancelling-Exit Distribution on E_{K*} (at xi_0):")
    print(
        f"{'L':>3s} {'n_fr':>4s} {'untrunc':>8s} {'|W|>=2':>8s} {'both':>8s} {'E|W|':>6s} "
        f"{'c90_fr':>7s} {'c75_fr':>7s} {'E[C90]':>7s} {'sd':>5s} {'P01/05/50/95':>14s} "
        f"{'P(C<=n/4)':>10s} {'E[gain]/L':>10s}"
    )
    for L in (48, 64, 96):
        K = k_star(L, 3)
        st = g1_free_window_and_exit_dp(L, K, gamma=0.90)
        qstr = f"{st['q01_canc_90']}/{st['q05_canc_90']}/{st['q50_canc_90']}/{st['q95_canc_90']}"
        print(
            f"{L:3d} {st['n_free']:4d} {st['frac_untrunc']:8.4f} {st['frac_ge2']:8.4f} "
            f"{st['frac_untrunc_ge2']:8.4f} {st['mean_wlen']:6.3f} "
            f"{st['frac_canc_90']:7.4f} {st['frac_canc_75']:7.4f} "
            f"{st['mean_canc_90']:7.2f} {st['std_canc_90']:5.2f} {qstr:>14s} "
            f"{st['p_le_nfree_div4']:10.2e} {st['mean_log2_gain_per_L']:10.4f}"
        )

    print("\n" + "=" * 78)
    print("CONTROLS: 3n-1 (Exact Sign-Blindness), 3n+5, and 5n+1 (Critical Slope log2 5)")
    print("=" * 78)
    print(
        f"{'L':>3s} | {'3n+1 U(xi0)':>11s} {'3n-1 diff':>10s} | "
        f"{'3n+5 U(xi0)':>11s} {'rate':>7s} | "
        f"{'5n+1 K5':>7s} {'5n+1 U(xi0)':>11s} {'rate5':>7s} {'U5(2^L-2)':>9s} {'U5(2^L-1)':>9s}"
    )
    for L in (24, 36, 48, 64, 80, 96):
        K = k_star(L, 3)
        M = 3 ** K
        xi0 = (M - 1) // 2
        ek = exact_count_E_K(L, K, 3)
        _, _, p_p, u_p = dp_phi_and_U(L, K, xi0, 3, ek)
        _, _, p_m, u_m = dp_phi_and_U(L, K, -xi0, 3, ek)
        diff_pm = abs(p_p - p_m) + abs(u_p - u_m)
        assert diff_pm < 1e-12, f"3n-1 sign blindness mismatch: {diff_pm}"

        # 3n+5 at xi0 equals 3n+1 at 5*xi0 === xi0 - 2 (mod 3^K)
        _, _, _, u_p5 = dp_phi_and_U(L, K, 5 * xi0, 3, ek)
        _, _, _, u_p5_check = dp_phi_and_U(L, K, xi0 - 2, 3, ek)
        assert abs(u_p5 - u_p5_check) < 1e-12

        # 5n+1 at critical slope log2 5
        K5 = k_star(L, 5)
        M5 = 5 ** K5
        xi0_5 = (M5 - 1) // 2
        ek5 = exact_count_E_K(L, K5, 5)
        _, _, _, u_5 = dp_phi_and_U(L, K5, xi0_5, 5, ek5)
        _, _, _, u_5_dyad2 = dp_phi_and_U(L, K5, 1 << (L - 2), 5, ek5)
        _, _, _, u_5_dyad1 = dp_phi_and_U(L, K5, 1 << (L - 1), 5, ek5)
        print(
            f"{L:3d} | {u_p:11.3e} {diff_pm:10.2e} | "
            f"{u_p5:11.3e} {-math.log2(u_p5)/L:7.4f} | "
            f"{K5:7d} {u_5:11.3e} {-math.log2(u_5)/L:7.4f} {u_5_dyad2:9.5f} {u_5_dyad1:9.5f}"
        )


def main() -> int:
    t0 = time.perf_counter()
    g1 = run_gate1()
    g23 = run_gate2_gate3()
    g45 = run_gate4_gate5_and_g3()
    run_g1_and_controls()
    dt = time.perf_counter() - t0

    print("\n" + "=" * 78)
    print(f"FINAL GATE-0 SCOREBOARD (total runtime: {dt:.2f}s)")
    print("=" * 78)
    verdicts = [
        ("Gate 1 (Exact congruence + DP at L=16,18)", g1["pass"]),
        (f"Gate 2 (-log2 U(xi0+t)/L >= 0.10, L>=48, |t|<=8; min={g23['gate2_min_rate']:.4f})", g23["gate2_pass"]),
        (f"Gate 3 (Dyadic resonance U(2^{{L-2}}) > 0.90; min={g23['gate3_min_dyadic']:.5f})", g23["gate3_pass"]),
        ("Gate 4 (Black-segment depth s_max <= 3 log2 K, K=32..512)", g45["gate4_pass"]),
        ("Gate 5 (1-col & 2-col White-Wall Lemma, 0 violations)", g45["gate5_pass"]),
    ]
    all_ok = True
    for name, ok in verdicts:
        print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
        all_ok = all_ok and ok

    if not all_ok:
        print("OVERALL VERDICT: ONE OR MORE GATES FAILED")
        return 1
    print("OVERALL VERDICT: ALL 5 PRE-REGISTERED GATE-0 CRITERIA PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
