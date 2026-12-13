#!/usr/bin/env python3
"""Wave 54 Track 2: CSR Stage-2 Support Checks + Wild Axiom-A1 Asymmetry Hunt.

Pure Python standard library only; zero Lean code; target runtime < 25s.

Part A (CSR Stage-2 Numerical Support Checks):
  A1. Exact max Q(w)/3^K vs K/3 and exact count #{w : y_0(w) >= 3^K} across all w in E_{K*}
      and E_1(L) for L = 10..18.
  A2. Exact reconciliation of U_K(xi_0) under odd-free vs even-free conventions at
      L = 24, 48, 96, 128 (K = K*(L)).
  A3. Exact-DP uniform sampling (N = 500 paths at L = 128, 256, 512, eps = 2^-6,
      c in {-1, 3, 7}) verifying Lemma D1 (0 violations), Lemma D2 (unclean-exit rate
      vs eps_J = (M_eps + 2) q^{M_eps}), and min_state P(G_m >= 3 | past).

Part B (Wild Axiom-A1 Asymmetry Hunt — breaking n -> -n AND L8 particle-hole duality):
  B1. True Archimedean stopping-time excess Delta_sigma(L, p) for L = 12..20, p in {1,2,3,4,6}
      (3n+1 vs 3n-1 with/without {5,17} cycles & basins, plus 3n+5, 5n+1, F_2[t] controls).
  B2. Bit-carry avalanche, popcount, and bit-run asymmetry across all odd x < 2^18 and
      along E_1(L) (L = 12..18), including MSB overflow boundary 3x +/- 1 >= 2^{L+1}.
  B3. Peak-excursion & first-passage barrier asymmetry P(max_orbit(x) > M*x) and
      extreme-value quantiles (99%, 99.9%, max) on 2 <= x < 2^18 and [2^16, 2^18).
  B4. Exact Q(a)/|D| rational-cycle spectrum asymmetry at opposite-sign pairs (K, S_+) vs
      (K, S_-) for K = 2..16 (exact enumeration K <= 12 + exact meet-in-the-middle K = 13..16).
  B5. Exact signed preimage-tree branching asymmetry |T^{-d}| for d = 1..28 (3n+1 root 1
      vs 3n-1 roots 1, 5, 17 individually and summed, plus controls).
"""

from __future__ import annotations

import math
import random
import time
from typing import Dict, List, Sequence, Tuple

TWO_PI = 2.0 * math.pi
LOG2_3 = math.log2(3.0)
ALPHA = 1.0 / LOG2_3
Q_CRIT = 1.0 - ALPHA
SCALE_BITS = 60
INV_SCALE = 2.0 ** (-SCALE_BITS)


# =============================================================================
# Shared Exact CSR Helpers
# =============================================================================


def k_star(L: int, base: int = 3) -> int:
    target = 1 << L
    k = 0
    p = 1
    while p <= target:
        k += 1
        p *= base
    return k


def boundary_B(K: int, base: int = 3) -> List[int]:
    """Exact admissibility ceiling B[j] = max{n >= 0 : 2^n < base^j} (B[0] = 0)."""
    B = [0] * K
    p = 1
    n = 0
    for j in range(1, K):
        p *= base
        while (1 << (n + 1)) < p:
            n += 1
        B[j] = n
    return B


def phase_table(L: int, K: int, xi: int, base: int = 3) -> List[List[complex]]:
    table: List[List[complex]] = []
    M = 1
    for _ in range(K):
        M *= base
        xi_mod = xi % M
        cur = (xi_mod * pow(2, -L, M)) % M
        row = [0j] * L
        if M.bit_length() < 900:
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
    if base ** K <= (1 << L):
        return 0
    B = boundary_B(K, base)
    even_js = list(range(0, K, 2))
    dp: Dict[int, int] = {0: 1}
    for idx in range(len(even_js) - 1):
        j_free = even_js[idx] + 1
        j_next = even_js[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        ndp: Dict[int, int] = {}
        for a, cnt in dp.items():
            b_lo = max(j_next, a + 2)
            for b in range(b_lo, b_next_max + 1):
                hi = b - 1 if (b - 1) < b_free else b_free
                wlen = hi - a
                if wlen > 0:
                    ndp[b] = ndp.get(b, 0) + cnt * wlen
        dp = ndp
    if K % 2 == 0:
        hi_lim = min(L - 1, B[K - 1])
        return sum(cnt * (hi_lim - a) for a, cnt in dp.items() if hi_lim > a)
    return sum(dp.values())


def dp_U_odd_free(
    L: int, K: int, xi: int, ek_count: int | None = None
) -> Tuple[float, float]:
    """Return (|Phi_K(xi)|/|E_K|, U_odd_free(xi)) freeing j = 1, 3, 5, ..."""
    if ek_count is None:
        ek_count = exact_count_E_K(L, K, 3)
    B = boundary_B(K, 3)
    f = phase_table(L, K, xi, 3)
    even_js = list(range(0, K, 2))
    prefs: Dict[int, List[complex]] = {}
    for j in range(1, K, 2):
        row = f[j]
        p = [0j] * (L + 1)
        acc = 0j
        for i in range(L):
            acc += row[i]
            p[i + 1] = acc
        prefs[j] = p

    dp_phi = [0j] * L
    dp_u = [0.0] * L
    dp_phi[0] = f[0][0]
    dp_u[0] = 1.0
    alo, ahi = 0, 0

    for idx in range(len(even_js) - 1):
        j_free = even_js[idx] + 1
        j_next = even_js[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        p_free = prefs[j_free]
        f_next = f[j_next]
        ndp_phi = [0j] * L
        ndp_u = [0.0] * L
        nlo, nhi = L, -1
        for a in range(alo, ahi + 1):
            ua = dp_u[a]
            if ua == 0.0 and dp_phi[a] == 0j:
                continue
            pa = dp_phi[a]
            bp = p_free[a + 1]
            b_lo = j_next if j_next > a + 2 else a + 2
            if b_lo <= b_next_max:
                if b_lo < nlo:
                    nlo = b_lo
                if b_next_max > nhi:
                    nhi = b_next_max
            for b in range(b_lo, b_next_max + 1):
                hi = b - 1 if (b - 1) < b_free else b_free
                if hi > a:
                    g = p_free[hi + 1] - bp
                    ndp_phi[b] += pa * g * f_next[b]
                    ndp_u[b] += ua * abs(g)
        dp_phi, dp_u, alo, ahi = ndp_phi, ndp_u, nlo, nhi

    if K % 2 == 0:
        j_free = K - 1
        hi_lim = min(L - 1, B[j_free])
        p_free = prefs[j_free]
        p_top = p_free[hi_lim + 1]
        phi_tot = 0j
        u_tot = 0.0
        for a in range(alo, ahi + 1):
            if a < hi_lim:
                g = p_top - p_free[a + 1]
                phi_tot += dp_phi[a] * g
                u_tot += dp_u[a] * abs(g)
    else:
        phi_tot = sum(dp_phi[alo : ahi + 1], 0j)
        u_tot = sum(dp_u[alo : ahi + 1])

    inv_ek = 1.0 / float(ek_count)
    return abs(phi_tot) * inv_ek, u_tot * inv_ek


def dp_U_even_free(L: int, K: int, xi: int, ek_count: int | None = None) -> float:
    """Return U_even_free(xi) freeing j = 2, 4, 6, ... (with i_0=0, i_1=1 fixed)."""
    if ek_count is None:
        ek_count = exact_count_E_K(L, K, 3)
    B = boundary_B(K, 3)
    f = phase_table(L, K, xi, 3)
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

    dp_u = [0.0] * L
    lo1 = 1
    hi1 = min(B[1], L - (K - 1))
    for i1 in range(lo1, hi1 + 1):
        dp_u[i1] = 1.0
    alo, ahi = lo1, hi1

    for idx in range(len(fixed_odd) - 1):
        j_free = fixed_odd[idx] + 1
        j_next = fixed_odd[idx + 1]
        b_free = B[j_free]
        b_next_max = min(B[j_next], L - (K - j_next))
        p_free = prefs[j_free]
        ndp_u = [0.0] * L
        nlo, nhi = L, -1
        for a in range(alo, ahi + 1):
            ua = dp_u[a]
            if ua == 0.0:
                continue
            bp = p_free[a + 1]
            b_lo = j_next if j_next > a + 2 else a + 2
            if b_lo <= b_next_max:
                if b_lo < nlo:
                    nlo = b_lo
                if b_next_max > nhi:
                    nhi = b_next_max
            for b in range(b_lo, b_next_max + 1):
                hi = b - 1 if (b - 1) < b_free else b_free
                if hi > a:
                    ndp_u[b] += ua * abs(p_free[hi + 1] - bp)
        dp_u, alo, ahi = ndp_u, nlo, nhi

    if K % 2 == 1:
        j_free = K - 1
        hi_lim = min(L - 1, B[j_free])
        p_free = prefs[j_free]
        p_top = p_free[hi_lim + 1]
        u_tot = 0.0
        for a in range(alo, ahi + 1):
            if a < hi_lim:
                u_tot += dp_u[a] * abs(p_top - p_free[a + 1])
    else:
        u_tot = sum(dp_u[alo : ahi + 1])
    return u_tot / float(ek_count)


# =============================================================================
# PART A — CSR Stage-2 Numerical Support Checks
# =============================================================================


def part_a1_Q_and_y0_edge() -> None:
    print("=" * 78)
    print("PART A1: Exact max Q(w)/3^K vs K/3 and #{w : y_0(w) >= 3^K} (L = 10..18)")
    print("=" * 78)
    print(
        f"{'L':>2s} {'K*':>3s} {'|E_K*|':>7s} {'max Q/3^K*':>11s} {'K*/3':>8s} {'ratio':>7s} "
        f"{'y0>=3^K*':>9s} {'|E_1(L)|':>8s} {'E1_y0>=3^K':>11s} {'max_E1 (Q/3^K)/(K/3)':>20s}"
    )

    for L in range(10, 19):
        K0 = k_star(L, 3)
        mod2L = 1 << L
        ek_star_cnt = 0
        max_q_star = 0.0
        y0_ge_star = 0
        e1_cnt = 0
        e1_y0_ge = 0
        max_ratio_e1 = 0.0
        witnesses: List[Tuple[int, int, int]] = []

        # Exact direct scan of all x in [0, 2^L) with coefficient stopping time > L
        # (equivalently all w in E_1(L))
        # Precompute 3^k for k = 0..L
        pow3 = [1] * (L + 1)
        for k in range(1, L + 1):
            pow3[k] = pow3[k - 1] * 3

        for x0 in range(1, mod2L, 2):  # x0 must be odd since i_0 = 0
            x = x0
            k = 0
            Q = 0
            admissible = True
            for s in range(L):
                if x & 1:
                    k += 1
                    Q = 3 * Q + (1 << s)
                    x = (3 * x + 1) >> 1
                else:
                    x >>= 1
                if pow3[k] <= (1 << (s + 1)):
                    admissible = False
                    break
            if not admissible:
                continue
            y0 = x
            M = pow3[k]
            assert (1 << L) * y0 == M * x0 + Q
            q_over_M = Q / M
            assert Q * 3 <= k * M, f"Q/3^K > K/3 violation at L={L}, K={k}, x0={x0}"
            ratio = q_over_M / (k / 3.0)
            e1_cnt += 1
            if ratio > max_ratio_e1:
                max_ratio_e1 = ratio
            if y0 >= M:
                e1_y0_ge += 1
                witnesses.append((k, mod2L - x0, y0 - M))
            if k == K0:
                ek_star_cnt += 1
                if q_over_M > max_q_star:
                    max_q_star = q_over_M
                if y0 >= M:
                    y0_ge_star += 1

        assert ek_star_cnt == exact_count_E_K(L, K0, 3)
        print(
            f"{L:2d} {K0:3d} {ek_star_cnt:7d} {max_q_star:11.6f} {K0/3.0:8.4f} "
            f"{max_q_star/(K0/3.0):7.4f} {y0_ge_star:9d} {e1_cnt:8d} {e1_y0_ge:11d} "
            f"{max_ratio_e1:20.6f}"
        )
        if L in (10, 14, 18):
            print(f"   L={L} witnesses (K, 2^L - x_0, y_0 - 3^K): {witnesses}")


def part_a2_free_index_reconciliation() -> None:
    print("\n" + "=" * 78)
    print("PART A2: Exact U_K(xi_0) Reconciliation — Odd-Free vs Even-Free (L=24,48,96,128)")
    print("=" * 78)
    print(
        f"{'L':>3s} {'K*':>3s} {'par':>4s} {'#act_odd':>8s} {'#act_evn':>8s} "
        f"{'|Phi|/N':>11s} {'U_odd':>11s} {'r_odd':>7s} {'U_even':>11s} {'r_evn':>7s} {'U_odd/U_evn':>11s}"
    )
    for L in (24, 48, 96, 128):
        K = k_star(L, 3)
        M = 3 ** K
        xi0 = (M - 1) // 2
        ek = exact_count_E_K(L, K, 3)
        pnorm, u_odd = dp_U_odd_free(L, K, xi0, ek)
        u_evn = dp_U_even_free(L, K, xi0, ek)
        # Non-singleton active free windows (excluding forced i_0=0, i_1=1):
        # odd-free frees j in {3, 5, ..., <= K-1}; even-free frees j in {2, 4, ..., <= K-1}
        n_act_odd = len(range(3, K, 2))
        n_act_evn = len(range(2, K, 2))
        par = "even" if K % 2 == 0 else "odd"
        print(
            f"{L:3d} {K:3d} {par:>4s} {n_act_odd:8d} {n_act_evn:8d} "
            f"{pnorm:11.3e} {u_odd:11.3e} {-math.log2(u_odd)/L:7.4f} "
            f"{u_evn:11.3e} {-math.log2(u_evn)/L:7.4f} {u_odd/u_evn:11.3f}"
        )


def build_exact_backward_dp(L: int, K: int) -> Tuple[List[int], List[List[int]], int]:
    """O(K * L) exact backward DP over even-indexed skeleton states (m, a = i_{2m}) of E_K."""
    B = boundary_B(K, 3)
    even_js = list(range(0, K, 2))
    M_steps = len(even_js)  # m = 0 .. M_steps - 1
    cnt = [[0] * L for _ in range(M_steps)]

    # Base case at last even index j_last = even_js[-1]
    j_last = even_js[-1]
    a_max_last = min(B[j_last], L - (K - j_last))
    if K % 2 == 0:
        hi_lim = min(L - 1, B[K - 1])
        for a in range(j_last, a_max_last + 1):
            if hi_lim > a:
                cnt[M_steps - 1][a] = hi_lim - a
    else:
        for a in range(j_last, a_max_last + 1):
            cnt[M_steps - 1][a] = 1

    # Backward transitions in O(L) per step using suffix sums
    for m in range(M_steps - 2, -1, -1):
        j_cur = even_js[m]
        j_free = j_cur + 1
        j_next = even_js[m + 1]
        b_free = B[j_free]
        b_max = min(B[j_next], L - (K - j_next))
        a_max = min(B[j_cur], L - (K - j_cur))
        nxt = cnt[m + 1]

        # Suffix sums of nxt[b] and (b - 1) * nxt[b]
        suf0 = [0] * (L + 2)
        suf1 = [0] * (L + 2)
        s0 = 0
        s1 = 0
        for b in range(b_max, j_next - 1, -1):
            v = nxt[b]
            s0 += v
            s1 += (b - 1) * v
            suf0[b] = s0
            suf1[b] = s1

        row = cnt[m]
        split = b_free + 1  # for b <= split, min(b-1, b_free) = b - 1; for b > split, = b_free
        for a in range(j_cur, a_max + 1):
            b_lo = j_next if j_next > a + 2 else a + 2
            if b_lo > b_max:
                continue
            if b_lo <= split:
                top1 = split if split < b_max else b_max
                # sum_{b=b_lo}^{top1} ((b - 1) - a) * nxt[b]
                c_part1 = (suf1[b_lo] - suf1[top1 + 1]) - a * (suf0[b_lo] - suf0[top1 + 1])
                if top1 < b_max and b_free > a:
                    c_part2 = (b_free - a) * suf0[top1 + 1]
                else:
                    c_part2 = 0
                row[a] = c_part1 + c_part2
            else:
                if b_free > a:
                    row[a] = (b_free - a) * suf0[b_lo]

    return B, cnt, cnt[0][0]


def part_a3_d1_d2_and_gap_prob() -> None:
    print("\n" + "=" * 78)
    print("PART A3: Exact-DP Sampling Verification of Lemma D1, D2 & min P(G_m >= 3 | past)")
    print("         (N = 500 paths, L in {128, 256, 512}, eps = 2^-6, c in {-1, 3, 7})")
    print("=" * 78)

    rng = random.Random(5402026)
    N_paths = 500
    eps_num = 1
    eps_den = 64  # eps = 2^-6
    eps = eps_num / eps_den
    # Lemma D1 guarantees clean exit when kappa != 0 for 2^G <= eps^-1 - 9 = 55 => G <= 5 (M_eps = 4 or 5)
    # Wait: for M_0 = floor(log2(1/eps)) - 3 = 3, eps <= 2^{-M_0 - 3}; for sharp M_eps = 5 (2^5=32 <= 55):
    M_eps_sharp = 5  # largest G with 1/9 - 2^G * eps / 9 >= eps is G = 5
    M_eps_4 = 4
    eps_J_5 = (M_eps_5 := M_eps_sharp) and (M_eps_5 + 2) * (Q_CRIT ** M_eps_5)
    eps_J_4 = (M_eps_4 + 2) * (Q_CRIT ** M_eps_4)
    # Under i.i.d. critical law P(G = g) = (g-1) alpha^2 q^{g-2}:
    p_g_ge6_iid = (5 * ALPHA + Q_CRIT) * (Q_CRIT ** 4)
    p_g_ge3_iid = 1.0 - ALPHA * ALPHA
    print(
        f"Reference constants: alpha={ALPHA:.6f}, q={Q_CRIT:.6f}, "
        f"iid P(G>=3)={p_g_ge3_iid:.6f}, iid P(G>=6)={p_g_ge6_iid:.6f}"
    )
    print(
        f"Lemma D2 bound eps_J = (M+2) q^M: M=4 -> {eps_J_4:.6f}, M=5 -> {eps_J_5:.6f}, "
        f"M=6 -> {8*(Q_CRIT**6):.6f}"
    )

    cs = (-1, 3, 7)

    for L in (128, 256, 512):
        K = k_star(L, 3)
        B, cnt, total_ek = build_exact_backward_dp(L, K)
        if L == 128:
            assert total_ek == exact_count_E_K(L, K, 3)
        even_js = list(range(0, K, 2))
        M_steps = len(even_js)
        # Bulk range from csr-p1-wall-crossing.md: 2m in [K/4, K/2]
        m_bulk_lo = (K // 4 + 1) // 2
        m_bulk_hi = (K // 2) // 2

        # Exact global DP min of P(G_m >= 3 | i_{2m}=a) over reachable bulk states & all interior states
        dp_min_p_g3_bulk = 1.0
        dp_min_p_g3_bulk_state = (-1, -1)
        dp_min_p_g3_all = 1.0
        dp_min_p_w2_bulk_nonbdry = 1.0

        # Precompute exact P(G_m >= 3 | m, a) lookup for visited states
        p_g3_table: List[Dict[int, float]] = [{} for _ in range(M_steps - 1)]
        for m in range(M_steps - 1):
            j_cur = even_js[m]
            j_free = j_cur + 1
            j_next = even_js[m + 1]
            b_free = B[j_free]
            b_max = min(B[j_next], L - (K - j_next))
            a_max = min(B[j_cur], L - (K - j_cur))
            for a in range(j_cur, a_max + 1):
                tot = cnt[m][a]
                if tot == 0:
                    continue
                # Probability G_m == 2 (i.e. b = a + 2)
                b2 = a + 2
                if b2 <= b_max and b2 >= j_next and (min(b2 - 1, b_free) - a) > 0:
                    p_g2 = (min(b2 - 1, b_free) - a) * cnt[m + 1][b2] / tot
                else:
                    p_g2 = 0.0
                p_g3 = 1.0 - p_g2
                p_g3_table[m][a] = p_g3
                if m >= 1 and p_g3 < dp_min_p_g3_all:
                    dp_min_p_g3_all = p_g3
                if m_bulk_lo <= m <= m_bulk_hi:
                    if p_g3 < dp_min_p_g3_bulk:
                        dp_min_p_g3_bulk = p_g3
                        dp_min_p_g3_bulk_state = (m, a)
                    if a <= b_free - 2 and p_g3 < dp_min_p_w2_bulk_nonbdry:
                        dp_min_p_w2_bulk_nonbdry = p_g3

        # Sample N_paths exact uniform paths from E_K
        paths: List[List[int]] = []
        vis_min_p_g3_all = 1.0
        vis_min_p_g3_bulk = 1.0
        vis_min_p_g3_bulk_state = (-1, -1)
        vis_p_g3_sum = 0.0
        vis_p_g3_cnt = 0

        for _ in range(N_paths):
            path = [0] * M_steps
            a = 0
            for m in range(M_steps - 1):
                j_free = even_js[m] + 1
                j_next = even_js[m + 1]
                b_free = B[j_free]
                b_max = min(B[j_next], L - (K - j_next))
                p_g3 = p_g3_table[m][a]
                if m >= 1:
                    if p_g3 < vis_min_p_g3_all:
                        vis_min_p_g3_all = p_g3
                    if m_bulk_lo <= m <= m_bulk_hi:
                        vis_p_g3_sum += p_g3
                        vis_p_g3_cnt += 1
                        if p_g3 < vis_min_p_g3_bulk:
                            vis_min_p_g3_bulk = p_g3
                            vis_min_p_g3_bulk_state = (m, a)

                r = rng.randrange(cnt[m][a])
                b_lo = j_next if j_next > a + 2 else a + 2
                acc = 0
                chosen_b = b_lo
                nxt_row = cnt[m + 1]
                for b in range(b_lo, b_max + 1):
                    wlen = (b - 1 if (b - 1) < b_free else b_free) - a
                    if wlen > 0:
                        acc += wlen * nxt_row[b]
                        if acc > r:
                            chosen_b = b
                            break
                a = chosen_b
                path[m + 1] = a
            paths.append(path)

        print(
            f"\nL={L:3d} (K*={K:3d}, M_even={M_steps:3d}, bulk m in [{m_bulk_lo},{m_bulk_hi}]): "
            f"mean_bulk P(G>=3)={vis_p_g3_sum/vis_p_g3_cnt:.4f}, "
            f"vis_min_bulk={vis_min_p_g3_bulk:.4f} (at m={vis_min_p_g3_bulk_state[0]}, a={vis_min_p_g3_bulk_state[1]}), "
            f"dp_min_bulk={dp_min_p_g3_bulk:.4f}, vis_min_all(m>=1)={vis_min_p_g3_all:.4f}, "
            f"dp_min_all(m>=1)={dp_min_p_g3_all:.4f}"
        )

        # Now verify Lemma D1 and D2 for each c in {-1, 3, 7}
        # Precompute r_table[m][n] = (c * 2^{-n}) mod 3^{J_m + 2} where J_m = 2m + 2
        # Only need m in 0 .. M_steps - 2 (since transition is A_m -> A_{m+1}, J_{m+1} = J_m + 2)
        for c in cs:
            d1_checked = 0
            d1_viol_formula = 0
            d1_viol_wall = 0
            d1_viol_clean_smallG = 0
            black_visits = 0
            exits_total = 0
            exits_kneq0 = 0
            exits_k0 = 0
            unclean_black = 0
            unclean_black_kneq0 = 0
            unclean_black_k0 = 0
            unclean_largeG_kneq0 = 0

            # Precompute powers of 3 incrementally: M_J = 3^{2m+2}, M_J2 = 3^{2m+4}
            M_J = 1
            for m in range(M_steps - 1):
                M_J *= 9  # 3^{2m+2}
                M_J2 = M_J * 9  # 3^{2m+4}
                # Only compute the specific n_m values visited at step m across the 500 paths!
                # Even faster: cache per unique (a_m, a_{m+1}) at step m
                half_MJ = M_J >> 1
                half_MJ2 = M_J2 >> 1
                # Compute r_base = c * 2^{-L} mod M_J2; then c * 2^{-(L - a)} = r_base * 2^a mod M_J2!
                r_base = ((c % M_J2) * pow(2, -L, M_J2)) % M_J2

                # Collect unique a values at step m to avoid redundant pow() calls
                cache_a: Dict[int, Tuple[int, int, int]] = {}
                for path in paths:
                    a = path[m]
                    if a not in cache_a:
                        val = (r_base * pow(2, a, M_J2)) % M_J2
                        # Centered residue r mod M_J in [-(M_J-1)/2, (M_J-1)/2]
                        rmod = val % M_J
                        r_cent = rmod if rmod <= half_MJ else rmod - M_J
                        # Exact kappa in {0..8} such that val == r_cent + kappa * M_J (mod M_J2)
                        kappa = ((val - r_cent) // M_J) % 9
                        cache_a[a] = (val, r_cent, kappa)

                    val, r_cent, kappa = cache_a[a]
                    abs_r = -r_cent if r_cent < 0 else r_cent
                    # Check if A_m is black: |r_cent| / M_J < eps = 1/64
                    if abs_r * eps_den >= eps_num * M_J:
                        continue
                    black_visits += 1
                    b = path[m + 1]
                    G = b - a
                    d1_checked += 1

                    # Exact phase at A_{m+1}: val_next = (val * 2^G) mod M_J2
                    val_next = (val << G) % M_J2
                    dist_next = val_next if val_next <= half_MJ2 else M_J2 - val_next
                    next_is_black = (dist_next * eps_den < eps_num * M_J2)

                    # Lemma D1 exact identity & wall bounds:
                    if kappa != 0:
                        exits_total += 1
                        exits_kneq0 += 1
                        # Exact wall lower bound:
                        # kappa in (Z/9Z)* => dist_next / M_J2 >= 1/9 - 2^G * |rho| / 9
                        # kappa in {3, 6}  => dist_next / M_J2 >= 1/3 - 2^G * |rho| / 9
                        # In exact integers (multiply by 9 * M_J = M_J2):
                        # dist_next >= M_J - 2^G * abs_r   (for kappa not div by 3)
                        # dist_next >= 3*M_J - 2^G * abs_r (for kappa in {3, 6})
                        rhs_exact = (3 * M_J if (kappa % 3 == 0) else M_J) - (abs_r << G)
                        if rhs_exact > 0 and dist_next < rhs_exact:
                            d1_viol_wall += 1
                        if G <= M_eps_sharp and next_is_black:
                            d1_viol_clean_smallG += 1
                        if G > M_eps_sharp:
                            unclean_largeG_kneq0 += 1
                        if next_is_black:
                            unclean_black += 1
                            unclean_black_kneq0 += 1
                    else:
                        # kappa == 0: check val_next == (2^G * r_cent) mod M_J2
                        if ((r_cent << G) % M_J2) != val_next:
                            d1_viol_formula += 1
                        # Exit from same black triangle iff 2^G * |r_cent| / M_J2 >= eps
                        if ((abs_r << G) * eps_den) >= eps_num * M_J2:
                            exits_total += 1
                            exits_k0 += 1
                            if next_is_black:
                                unclean_black += 1
                                unclean_black_k0 += 1

            assert d1_viol_formula == 0 and d1_viol_wall == 0 and d1_viol_clean_smallG == 0
            rate_black = unclean_black / exits_total if exits_total else 0.0
            rate_largeG = unclean_largeG_kneq0 / exits_kneq0 if exits_kneq0 else 0.0
            print(
                f"  c={c:+2d}: black={black_visits:5d}, exits={exits_total:5d} "
                f"(k!=0:{exits_kneq0:4d}, k=0:{exits_k0:3d}), "
                f"D1_viol=0/{d1_checked}, "
                f"unclean_black={unclean_black:3d}/{exits_total} ({rate_black:.5f}), "
                f"k!=0&G>5={unclean_largeG_kneq0:3d}/{exits_kneq0} ({rate_largeG:.5f}) "
                f"[vs eps_J(M=5)={eps_J_5:.5f}, iid P(G>=6)={p_g_ge6_iid:.5f}]"
            )


# =============================================================================
# PART B — Wild Axiom-A1 Asymmetry Hunt
# =============================================================================


def bit_runs(n: int) -> int:
    """Number of maximal contiguous runs of 0s and 1s in positive integer n's binary form."""
    if n <= 0:
        return 0
    # Number of bit transitions between adjacent bits + 1
    transitions = (n ^ (n >> 1)).bit_count()
    # Note: n ^ (n >> 1) always sets the top bit of n (transition from leading 0), so
    # popcount(n ^ (n >> 1)) equals the exact number of bit runs!
    return transitions


def carry_stats_add(a: int, b: int, c0: int) -> Tuple[int, int, int]:
    """Return (total_carries, max_carry_chain, top_carry_chain) for ripple addition a + b + c0.

    Note: for bit positions k = 0, 1, ..., carry c_{k+1} is generated out of bit k.
    We track the binary word of carries `carry_mask` where bit k is c_{k+1}.
    """
    # Exact bit-parallel carry propagation:
    # a + b + c0 = (a ^ b) ^ carry_in, so carry_in = (a + b + c0) ^ a ^ b!
    # Wait: bit 0 of carry_in is c0; bit k >= 1 of carry_in is c_k (carry INTO bit k)!
    s = a + b + c0
    carries = s ^ a ^ b  # bit k is carry INTO bit k (c_k)
    # Exclude initial c0 at bit 0 if we want generated carries c_1, c_2, ...;
    # keep c_1, c_2, ... = carries >> 1
    gen = carries >> 1
    if gen == 0:
        return 0, 0, 0
    total = gen.bit_count()
    # Max consecutive 1s in gen:
    tmp = gen
    max_run = 0
    while tmp:
        tmp &= tmp >> 1
        max_run += 1
    # Top carry chain reaching the highest set bit of gen (or MSB overflow):
    top_bit = gen.bit_length() - 1
    top_run = 0
    k = top_bit
    while k >= 0 and ((gen >> k) & 1):
        top_run += 1
        k -= 1
    return total, max_run, top_run


def stopping_time_cap(x: int, q: int, d: int, cap: int) -> int:
    """Terras stopping time inf{n >= 1 : T_{q,d}^n(x) < x}, capped at cap + 1."""
    cur = x
    for step in range(1, cap + 1):
        if cur & 1:
            cur = (q * cur + d) >> 1
        else:
            cur >>= 1
        if cur < x:
            return step
    return cap + 1


def stopping_time_f2t(x: int, b_poly: int, cap: int) -> int:
    """Carry-free F_2[t] Terras map: odd -> ((x << 1) ^ x ^ b_poly) >> 1, even -> x >> 1.

    Stopping criterion: degree(cur) < degree(x) (strictly smaller bit-length, Archimedean analog
    for F_2[t] where |f| = 2^{deg f}), AND also exact integer cur < x.
    """
    cur = x
    for step in range(1, cap + 1):
        if cur & 1:
            cur = ((cur << 1) ^ cur ^ b_poly) >> 1
        else:
            cur >>= 1
        if cur < x:
            return step
    return cap + 1


def part_b1_stopping_time_excess() -> None:
    print("\n" + "=" * 78)
    print("PART B1 (Obs 1): True Archimedean Stopping-Time Excess Delta_sigma(L, p)")
    print("                 3n+1 vs 3n-1 (L = 12..20, p in {1, 2, 3, 4, 6}) + Controls")
    print("=" * 78)

    ps = (1, 2, 3, 4, 6)
    max_L = 20
    N_max = 1 << max_L
    cap_max = 6 * max_L  # 120

    # Fast exact computation of sigma_+(x), sigma_-(x), and exact coefficient stopping times
    # sigma_coeff^+(x), sigma_coeff^-(x) (capped at 121) for all 2 <= x < 2^20!
    cyc1 = {1}
    cyc5 = {5, 7, 10}
    cyc17 = {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}
    basin_minus = bytearray(N_max)  # 1, 5, 17
    for v in cyc1:
        basin_minus[v] = 1
    for v in cyc5:
        basin_minus[v] = 5
    for v in cyc17:
        basin_minus[v] = 17

    # Precompute integer threshold k_min(s) = smallest k with 3^k > 2^s for s = 1..cap_max
    k_need = [0] * (cap_max + 2)
    p3 = 1
    kk = 0
    for s in range(1, cap_max + 2):
        lim2 = 1 << s
        while p3 <= lim2:
            kk += 1
            p3 *= 3
        k_need[s] = kk

    # Store sigma in bytearray (1..121)
    sig_plus = bytearray(N_max)
    sig_minus = bytearray(N_max)
    csig_plus = bytearray(N_max)
    csig_minus = bytearray(N_max)
    for x in range(2, N_max, 2):
        sig_plus[x] = 1
        sig_minus[x] = 1
        csig_plus[x] = 1
        csig_minus[x] = 1

    for x in range(3, N_max, 2):
        # 3n+1 (track both true sigma_+ and coefficient sigma_coeff^+)
        cur = (3 * x + 1) >> 1
        st = 1
        k_odd = 1
        s_true = 0
        s_coeff = 0
        while st <= cap_max and (s_true == 0 or s_coeff == 0):
            if s_true == 0 and cur < x:
                s_true = st
            if s_coeff == 0 and k_odd < k_need[st]:
                s_coeff = st
            if s_true and s_coeff:
                break
            if cur & 1:
                cur = (3 * cur + 1) >> 1
                k_odd += 1
            else:
                cur >>= 1
            st += 1
        sig_plus[x] = s_true if s_true else cap_max + 1
        csig_plus[x] = s_coeff if s_coeff else cap_max + 1

        # 3n-1 (track both true sigma_- and coefficient sigma_coeff^-)
        cur = (3 * x - 1) >> 1
        st = 1
        k_odd = 1
        s_true = 0
        s_coeff = 0
        while st <= cap_max and (s_true == 0 or s_coeff == 0):
            if s_true == 0 and cur < x:
                s_true = st
            if s_coeff == 0 and k_odd < k_need[st]:
                s_coeff = st
            if s_true and s_coeff:
                break
            if cur & 1:
                cur = (3 * cur - 1) >> 1
                k_odd += 1
            else:
                cur >>= 1
            st += 1
        sig_minus[x] = s_true if s_true else cap_max + 1
        csig_minus[x] = s_coeff if s_coeff else cap_max + 1

    # Basin classification for 3n-1 up to N_max (fast memoized sweep)
    for x in range(2, N_max):
        if basin_minus[x]:
            continue
        cur = x
        trail = []
        while cur >= N_max or basin_minus[cur] == 0:
            if cur < N_max:
                trail.append(cur)
            if cur & 1:
                cur = (3 * cur - 1) >> 1
            else:
                cur >>= 1
        b = basin_minus[cur]
        for node in trail:
            basin_minus[node] = b

    b_cnt = {1: 0, 5: 0, 17: 0}
    for x in range(2, N_max):
        b_cnt[basin_minus[x]] += 1
    print(
        f"3n-1 basins on [2, 2^20): basin(1)={b_cnt[1]} ({b_cnt[1]/(N_max-2):.4f}), "
        f"basin(5)={b_cnt[5]} ({b_cnt[5]/(N_max-2):.4f}), "
        f"basin(17)={b_cnt[17]} ({b_cnt[17]/(N_max-2):.4f})"
    )

    print(
        f"\n{'L':>2s} {'p':>2s} {'thr':>4s} {'obs_+':>7s} {'obs_-':>7s} {'obs_-(-{5,17})':>14s} "
        f"{'Delta(exc)':>10s} {'z(exc)':>8s} | {'coeff_+':>7s} {'coeff_-':>7s} {'arch_+':>7s} {'arch_-':>7s}"
    )
    for L in (12, 14, 16, 18, 20):
        lim = 1 << L
        for p in ps:
            thr = p * L
            c_plus = 0
            c_minus_inc = 0
            k_plus = 0
            k_minus = 0
            for x in range(3, lim, 2):
                if sig_plus[x] > thr:
                    c_plus += 1
                if sig_minus[x] > thr:
                    c_minus_inc += 1
                if csig_plus[x] > thr:
                    k_plus += 1
                if csig_minus[x] > thr:
                    k_minus += 1
            # Excluding {5, 17} cycle elements (the only x with sigma_- = inf)
            c_minus_exc = c_minus_inc - 2
            d_exc = c_plus - c_minus_exc
            z_exc = d_exc / math.sqrt(c_plus) if c_plus > 0 else 0.0
            # Pure Archimedean shift (true minus coefficient stopping-time count):
            arch_p = c_plus - k_plus
            arch_m = c_minus_exc - (k_minus - 2)  # note x=5,17 also have csig_minus = inf
            print(
                f"{L:2d} {p:2d} {thr:4d} {c_plus:7d} {c_minus_inc:7d} {c_minus_exc:14d} "
                f"{d_exc:+10d} {z_exc:+8.3f} | {k_plus:7d} {k_minus:7d} {arch_p:+7d} {arch_m:+7d}"
            )

    # Also compute exact p=1 decomposition: compare obs_+ and obs_- directly against |E_1(L)|!
    print("\nExact p=1 decomposition vs coefficient set |E_1(L)| (finite-x +Q vs -Q shift):")
    print(f"{'L':>2s} {'|E_1(L)|':>8s} {'obs_+':>8s} {'obs_+ - |E1|':>12s} {'obs_-(exc)':>10s} {'obs_-(exc)-|E1|':>15s}")
    for L in (12, 14, 16, 18, 20):
        K0 = k_star(L, 3)
        e1_exact = sum(exact_count_E_K(L, kk, 3) for kk in range(K0, L + 1))
        lim = 1 << L
        c_plus = sum(1 for x in range(3, lim, 2) if sig_plus[x] > L)
        c_minus_exc = sum(1 for x in range(3, lim, 2) if sig_minus[x] > L) - 2
        print(
            f"{L:2d} {e1_exact:8d} {c_plus:8d} {c_plus - e1_exact:+12d} "
            f"{c_minus_exc:10d} {c_minus_exc - e1_exact:+15d}"
        )

    # Controls at L = 12, 14, 16 (3n+5, 5n+1, F_2[t] b=1 and b=13)
    print("\nControls (3n+5, 5n+1, F_2[t] b=1, F_2[t] b=13) at L = 12, 14, 16:")
    print(f"{'L':>2s} {'p':>2s} {'3n+1':>7s} {'3n-1(exc)':>9s} {'3n+5':>7s} {'5n+1':>7s} {'F2t(b=1)':>9s} {'F2t(b=13)':>9s}")
    for L in (12, 14, 16):
        lim = 1 << L
        cap = 6 * L
        s_3p5 = [0] * len(ps)
        s_5p1 = [0] * len(ps)
        s_f1 = [0] * len(ps)
        s_f13 = [0] * len(ps)
        for x in range(3, lim, 2):
            t35 = stopping_time_cap(x, 3, 5, cap)
            t51 = stopping_time_cap(x, 5, 1, cap)
            tf1 = stopping_time_f2t(x, 1, cap)
            tf13 = stopping_time_f2t(x, 13, cap)
            for idx, p in enumerate(ps):
                thr = p * L
                if t35 > thr:
                    s_3p5[idx] += 1
                if t51 > thr:
                    s_5p1[idx] += 1
                if tf1 > thr:
                    s_f1[idx] += 1
                if tf13 > thr:
                    s_f13[idx] += 1
        for idx, p in enumerate(ps):
            thr = p * L
            cp = sum(1 for x in range(3, lim, 2) if sig_plus[x] > thr)
            cm = sum(1 for x in range(3, lim, 2) if sig_minus[x] > thr) - 2
            print(
                f"{L:2d} {p:2d} {cp:7d} {cm:9d} {s_3p5[idx]:7d} {s_5p1[idx]:7d} "
                f"{s_f1[idx]:9d} {s_f13[idx]:9d}"
            )


def part_b2_bit_carry_and_l8() -> None:
    print("\n" + "=" * 78)
    print("PART B2 (Obs 2): Bit-Carry Avalanche, Popcount & Run-Count Asymmetry under L8")
    print("=" * 78)

    L_all = 18
    lim = 1 << L_all
    half_lim = 1 << (L_all - 1)
    # 1. All odd x < 2^18 (and separately fixed-width odd x in [2^17, 2^18) for MSB overflow!)
    stats = {}
    for label, x_lo, x_hi in [("all odd < 2^18", 1, lim), ("L=18 MSB [2^17, 2^18)", half_lim + 1, lim)]:
        n = 0
        # Syracuse & 1-step compressed popcount diff, run diff
        sp_sum_p = sp_sq_p = sp_sum_m = sp_sq_m = 0
        tp_sum_p = tp_sq_p = tp_sum_m = tp_sq_m = 0
        sr_sum_p = sr_sum_m = 0
        tr_sum_p = tr_sum_m = 0
        # Carry-chain stats: (2x) + x + 1 vs (2x) + (x - 1)
        ctot_p = ctot_m = 0
        cmax_sum_p = cmax_sum_m = 0
        cmax_glob_p = cmax_glob_m = 0
        # MSB overflow boundary: 3x +/- 1 >= 2^{L_all+1} (i.e. >= 2^19)
        msb_thr = 1 << (L_all + 1)
        ovf_n_p = ovf_n_m = 0
        ovf_cmax_sum_p = ovf_cmax_sum_m = 0
        ovf_ctop_sum_p = ovf_ctop_sum_m = 0
        ovf_cmax_glob_p = ovf_cmax_glob_m = 0
        # Controls: 3n+5, 5n+1, F_2[t] b=1
        sp_3p5 = sp_5p1 = sp_f2t = 0
        sr_3p5 = sr_5p1 = sr_f2t = 0

        for x in range(x_lo, x_hi, 2):
            n += 1
            px = x.bit_count()
            rx = bit_runs(x)

            # 3x + 1
            u_p = 3 * x + 1
            t_p = u_p >> 1
            s_p = u_p // (u_p & -u_p)
            dp_s = s_p.bit_count() - px
            dp_t = t_p.bit_count() - px
            sp_sum_p += dp_s
            sp_sq_p += dp_s * dp_s
            tp_sum_p += dp_t
            tp_sq_p += dp_t * dp_t
            sr_sum_p += bit_runs(s_p) - rx
            tr_sum_p += bit_runs(t_p) - rx

            ct_p, cm_p, ctop_p = carry_stats_add(x << 1, x, 1)
            ctot_p += ct_p
            cmax_sum_p += cm_p
            if cm_p > cmax_glob_p:
                cmax_glob_p = cm_p
            if u_p >= msb_thr:
                ovf_n_p += 1
                ovf_cmax_sum_p += cm_p
                ovf_ctop_sum_p += ctop_p
                if cm_p > ovf_cmax_glob_p:
                    ovf_cmax_glob_p = cm_p

            # 3x - 1
            u_m = 3 * x - 1
            t_m = u_m >> 1
            s_m = u_m // (u_m & -u_m)
            dm_s = s_m.bit_count() - px
            dm_t = t_m.bit_count() - px
            sp_sum_m += dm_s
            sp_sq_m += dm_s * dm_s
            tp_sum_m += dm_t
            tp_sq_m += dm_t * dm_t
            sr_sum_m += bit_runs(s_m) - rx
            tr_sum_m += bit_runs(t_m) - rx

            ct_m, cm_m, ctop_m = carry_stats_add(x << 1, x - 1, 0)
            ctot_m += ct_m
            cmax_sum_m += cm_m
            if cm_m > cmax_glob_m:
                cmax_glob_m = cm_m
            if u_m >= msb_thr:
                ovf_n_m += 1
                ovf_cmax_sum_m += cm_m
                ovf_ctop_sum_m += ctop_m
                if cm_m > ovf_cmax_glob_m:
                    ovf_cmax_glob_m = cm_m

            # Controls
            u35 = 3 * x + 5
            s35 = u35 // (u35 & -u35)
            sp_3p5 += s35.bit_count() - px
            sr_3p5 += bit_runs(s35) - rx

            u51 = 5 * x + 1
            s51 = u51 // (u51 & -u51)
            sp_5p1 += s51.bit_count() - px
            sr_5p1 += bit_runs(s51) - rx

            uf = (x << 1) ^ x ^ 1
            sf = uf // (uf & -uf)
            sp_f2t += sf.bit_count() - px
            sr_f2t += bit_runs(sf) - rx

        def mv(s: int, sq: int, cnt_n: int) -> Tuple[float, float]:
            m = s / cnt_n
            return m, sq / cnt_n - m * m

        mp_s, vp_s = mv(sp_sum_p, sp_sq_p, n)
        mm_s, vm_s = mv(sp_sum_m, sp_sq_m, n)
        mp_t, vp_t = mv(tp_sum_p, tp_sq_p, n)
        mm_t, vm_t = mv(tp_sum_m, tp_sq_m, n)
        print(f"\n[{label}] (N = {n}):")
        print(
            f"  Syr Delta-popcount: 3n+1 mean={mp_s:+.5f} (var={vp_s:.4f}) | "
            f"3n-1 mean={mm_s:+.5f} (var={vm_s:.4f}) | diff={mp_s-mm_s:+.6f}"
        )
        print(
            f"  1-step T Delta-pop: 3n+1 mean={mp_t:+.5f} (var={vp_t:.4f}) | "
            f"3n-1 mean={mm_t:+.5f} (var={vm_t:.4f}) | diff={mp_t-mm_t:+.6f}"
        )
        print(
            f"  Syr Delta-runs:     3n+1 mean={sr_sum_p/n:+.5f} | 3n-1 mean={sr_sum_m/n:+.5f} | "
            f"diff={(sr_sum_p-sr_sum_m)/n:+.6f}"
        )
        print(
            f"  1-step T Delta-run: 3n+1 mean={tr_sum_p/n:+.5f} | 3n-1 mean={tr_sum_m/n:+.5f} | "
            f"diff={(tr_sum_p-tr_sum_m)/n:+.6f}"
        )
        print(
            f"  Carry-chains:       3n+1 mean_tot={ctot_p/n:.4f}, mean_max={cmax_sum_p/n:.4f} (glob={cmax_glob_p}) | "
            f"3n-1 mean_tot={ctot_m/n:.4f}, mean_max={cmax_sum_m/n:.4f} (glob={cmax_glob_m})"
        )
        print(
            f"  MSB ovf (>=2^19):   3n+1 n={ovf_n_p}, mean_max={ovf_cmax_sum_p/ovf_n_p:.4f}, "
            f"mean_top={ovf_ctop_sum_p/ovf_n_p:.4f} (glob={ovf_cmax_glob_p}) | "
            f"3n-1 n={ovf_n_m}, mean_max={ovf_cmax_sum_m/ovf_n_m:.4f}, "
            f"mean_top={ovf_ctop_sum_m/ovf_n_m:.4f} (glob={ovf_cmax_glob_m})"
        )
        print(
            f"  Controls (Syr dPop / dRuns): 3n+5={sp_3p5/n:+.4f}/{sr_3p5/n:+.4f} | "
            f"5n+1={sp_5p1/n:+.4f}/{sr_5p1/n:+.4f} | F2[t]={sp_f2t/n:+.4f}/{sr_f2t/n:+.4f}"
        )
        stats[label] = (mp_s, mm_s)

    # 2. Along E_1(L) for L = 12..18 (comparing E_1^+(L) under 3n+1 vs E_1^-(L) under 3n-1!)
    # Note: x in E_1^+(L) <=> 2^L - x in E_1^-(L)!
    print("\nAlong coefficient-admissible E_1(L) (L = 12..18):")
    print(
        f"{'L':>2s} {'|E1|':>6s} {'E[pop_x+]':>9s} {'E[pop_x-]':>9s} "
        f"{'dPop_S+':>8s} {'dPop_S-':>8s} {'dRun_S+':>8s} {'dRun_S-':>8s} "
        f"{'cMax+':>6s} {'cMax-':>6s} {'cTot+':>6s} {'cTot-':>6s}"
    )
    for L in range(12, 19):
        mod2L = 1 << L
        pow3 = [1] * (L + 1)
        for k in range(1, L + 1):
            pow3[k] = pow3[k - 1] * 3
        cnt_e1 = 0
        pxp = pxm = 0
        dps_p = dps_m = 0
        drs_p = drs_m = 0
        cm_p = cm_m = 0
        ct_p = ct_m = 0
        for x in range(1, mod2L, 2):
            cur = x
            k = 0
            adm = True
            for s in range(L):
                if cur & 1:
                    k += 1
                    cur = (3 * cur + 1) >> 1
                else:
                    cur >>= 1
                if pow3[k] <= (1 << (s + 1)):
                    adm = False
                    break
            if not adm:
                continue
            cnt_e1 += 1
            xm = mod2L - x  # exact image in E_1^-(L)!
            p_xp = x.bit_count()
            p_xm = xm.bit_count()
            r_xp = bit_runs(x)
            r_xm = bit_runs(xm)
            pxp += p_xp
            pxm += p_xm

            up = 3 * x + 1
            sp = up // (up & -up)
            dps_p += sp.bit_count() - p_xp
            drs_p += bit_runs(sp) - r_xp
            a1, a2, _ = carry_stats_add(x << 1, x, 1)
            ct_p += a1
            cm_p += a2

            um = 3 * xm - 1
            sm = um // (um & -um)
            dps_m += sm.bit_count() - p_xm
            drs_m += bit_runs(sm) - r_xm
            b1, b2, _ = carry_stats_add(xm << 1, xm - 1, 0)
            ct_m += b1
            cm_m += b2

        print(
            f"{L:2d} {cnt_e1:6d} {pxp/cnt_e1:9.4f} {pxm/cnt_e1:9.4f} "
            f"{dps_p/cnt_e1:+8.4f} {dps_m/cnt_e1:+8.4f} "
            f"{drs_p/cnt_e1:+8.4f} {drs_m/cnt_e1:+8.4f} "
            f"{cm_p/cnt_e1:6.3f} {cm_m/cnt_e1:6.3f} {ct_p/cnt_e1:6.3f} {ct_m/cnt_e1:6.3f}"
        )


def part_b3_peak_excursion() -> None:
    print("\n" + "=" * 78)
    print("PART B3 (Obs 3): Exact Peak-Excursion & First-Passage Barrier Asymmetry (x < 2^18)")
    print("=" * 78)

    N = 1 << 18  # 262,144
    Ms = (2, 10, 100, 1000)

    # Memoized exact compressed-Terras orbit peak for 3n+1
    peak_p = [0] * N
    peak_p[1] = 1
    for x in range(2, N):
        if peak_p[x]:
            continue
        cur = x
        trail = []
        while cur >= N or peak_p[cur] == 0:
            trail.append(cur)
            if cur & 1:
                cur = (3 * cur + 1) >> 1
            else:
                cur >>= 1
        pk = peak_p[cur]
        for node in reversed(trail):
            if node > pk:
                pk = node
            if node < N:
                peak_p[node] = pk

    # Memoized exact compressed-Terras orbit peak & basin for 3n-1
    cyc1 = {1}
    cyc5 = {5, 7, 10}
    cyc17 = {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}
    cyc_all = cyc1 | cyc5 | cyc17
    peak_m = [0] * N
    basin_m = bytearray(N)
    peak_m[1] = 1
    basin_m[1] = 1
    for v in cyc5:
        peak_m[v] = 10
        basin_m[v] = 5
    for v in cyc17:
        peak_m[v] = 136
        basin_m[v] = 17

    for x in range(2, N):
        if basin_m[x]:
            continue
        cur = x
        trail = []
        while cur >= N or basin_m[cur] == 0:
            trail.append(cur)
            if cur & 1:
                cur = (3 * cur - 1) >> 1
            else:
                cur >>= 1
        pk = peak_m[cur]
        b = basin_m[cur]
        for node in reversed(trail):
            if node > pk:
                pk = node
            if node < N:
                peak_m[node] = pk
                basin_m[node] = b

    # Also F_2[t] (b = 1) peak control (always reaches 1 since (t+1)n+1 on F_2[t] shrinks degree!)
    # Check if any cycles exist in F_2[t] b=1 for x < 2^18:
    peak_f2 = [0] * N
    peak_f2[1] = 1
    for x in range(2, N):
        if peak_f2[x]:
            continue
        cur = x
        trail = []
        seen = set()
        while cur >= N or peak_f2[cur] == 0:
            if cur in seen:
                # Cycle hit: mark cycle max
                cyc_start = trail.index(cur)
                cyc_pk = max(trail[cyc_start:])
                for node in trail[cyc_start:]:
                    if node < N:
                        peak_f2[node] = cyc_pk
                trail = trail[:cyc_start]
                pk = cyc_pk
                break
            seen.add(cur)
            trail.append(cur)
            if cur & 1:
                cur = ((cur << 1) ^ cur ^ 1) >> 1
            else:
                cur >>= 1
        else:
            pk = peak_f2[cur]
        for node in reversed(trail):
            if node > pk:
                pk = node
            if node < N:
                peak_f2[node] = pk

    def summarize_ratios(name: str, ratios: List[float]) -> None:
        ratios.sort()
        m = len(ratios)
        probs = [sum(1 for r in ratios if r > M) / m for M in Ms]
        q99 = ratios[int(0.99 * (m - 1))]
        q999 = ratios[int(0.999 * (m - 1))]
        rmax = ratios[-1]
        print(
            f"  {name:<26s} (n={m:6d}): "
            f"P(>2)={probs[0]:.5f} P(>10)={probs[1]:.5f} P(>100)={probs[2]:.5f} P(>1000)={probs[3]:.6f} | "
            f"Q99={q99:8.2f} Q99.9={q999:9.2f} max={rmax:11.2f}"
        )

    for label, lo in [("ALL 2 <= x < 2^18", 2), ("HIGH SHELL [2^16, 2^18)", 1 << 16)]:
        print(f"\n[{label}]:")
        r_plus = [peak_p[x] / x for x in range(lo, N)]
        r_m_nocyc = [peak_m[x] / x for x in range(lo, N) if x not in cyc_all]
        r_m_b1 = [peak_m[x] / x for x in range(lo, N) if basin_m[x] == 1]
        r_m_b5 = [peak_m[x] / x for x in range(lo, N) if basin_m[x] == 5 and x not in cyc5]
        r_m_b17 = [peak_m[x] / x for x in range(lo, N) if basin_m[x] == 17 and x not in cyc17]
        r_f2 = [peak_f2[x] / x for x in range(lo, N)]
        summarize_ratios("3n+1", r_plus)
        summarize_ratios("3n-1 (excl {5,17} cyc)", r_m_nocyc)
        summarize_ratios("3n-1 (basin 1 only)", r_m_b1)
        summarize_ratios("3n-1 (basin 5 only)", r_m_b5)
        summarize_ratios("3n-1 (basin 17 only)", r_m_b17)
        summarize_ratios("F_2[t] (b=1)", r_f2)

    # Coalesced-highway diagnostic on [2^16, 2^18): top peak values shared by >100x excursions
    lo_hi = 1 << 16
    for name, pk_arr, mask in [
        ("3n+1", peak_p, None),
        ("3n-1(all)", peak_m, None),
        ("3n-1(basin5)", peak_m, 5),
    ]:
        freq: Dict[int, int] = {}
        tot_gt100 = 0
        for x in range(lo_hi, N):
            if mask is not None and basin_m[x] != mask:
                continue
            if pk_arr[x] > 100 * x:
                tot_gt100 += 1
                v = pk_arr[x]
                freq[v] = freq.get(v, 0) + 1
        top3 = sorted(freq.items(), key=lambda kv: -kv[1])[:3]
        top3_share = sum(c for _, c in top3) / tot_gt100 if tot_gt100 else 0.0
        print(
            f"  Highway concentration on [2^16,2^18) {name:<12s}: "
            f"#{ '{>100x}' }={tot_gt100:4d}, top-3 shared peaks={top3} (share={top3_share:.1%})"
        )


def exact_Q_spectrum_enum(K: int, S: int, D: int) -> Tuple[int, int, float, int, float, int]:
    """Exact enumeration over all C(S-1, K-1) words with a_0 = 0.

    Returns (n_words, div_count, tv_dist, small_lt100, min_non1cyc_ratio, max_mod_hit).
    """
    pow3 = [3 ** (K - 1 - j) for j in range(K)]
    pow2 = [1 << a for a in range(S)]
    counts: Dict[int, int] = {}
    n_words = 0
    div_count = 0
    small_lt100 = 0
    min_non1 = float("inf")
    thr100 = 100 * D

    # Recursive enumeration of a_1 < ... < a_{K-1} in [1, S-1]
    def rec(j: int, lo: int, q_acc: int) -> None:
        nonlocal n_words, div_count, small_lt100, min_non1
        if j == K:
            n_words += 1
            r = q_acc % D
            counts[r] = counts.get(r, 0) + 1
            if r == 0:
                div_count += 1
            if q_acc < thr100:
                small_lt100 += 1
            return
        w3 = pow3[j]
        hi = S - (K - j)
        for pos in range(lo, hi + 1):
            rec(j + 1, pos + 1, q_acc + w3 * pow2[pos])

    # Run recursion and track 2nd-smallest Q (which is a=(0,1,...,K-2,K) if S > K)
    rec(1, 1, pow3[0])
    # Exact 2nd smallest Q is achieved at (0, 1, ..., K-2, K) whenever S > K
    q_min = (3 ** K) - (2 ** K)
    q_2nd = q_min + (1 << (K - 1)) if S > K else q_min
    min_non1 = q_2nd / D

    # TV distance of Q mod D from uniform on Z/DZ
    unif = n_words / D
    # Residues with count > 0 plus (D - len(counts)) zeros
    l1 = (D - len(counts)) * unif
    max_hit = 0
    for c in counts.values():
        l1 += abs(c - unif)
        if c > max_hit:
            max_hit = c
    tv = 0.5 * l1 / n_words
    return n_words, div_count, tv, small_lt100, min_non1, max_hit


def exact_Q_div_mitm(K: int, S: int, D: int) -> Tuple[int, int]:
    """Exact meet-in-the-middle count of words with a_0 = 0 and D | Q(a)."""
    n_words = math.comb(S - 1, K - 1)
    m = K // 2  # split index a_m = s
    pow3_mod = [pow(3, K - 1 - j, D) for j in range(K)]
    pow2_mod = [pow(2, a, D) for a in range(S)]

    total_div = 0
    s_lo = m
    s_hi = S - (K - m)

    for s in range(s_lo, s_hi + 1):
        # Left half: j = 1 .. m-1 in [1, s-1], plus j=0 (a_0=0) and j=m (a_m=s)
        base_left = (pow3_mod[0] + pow3_mod[m] * pow2_mod[s]) % D
        left_counts: Dict[int, int] = {}

        def rec_left(j: int, lo: int, acc: int) -> None:
            if j == m:
                left_counts[acc] = left_counts.get(acc, 0) + 1
                return
            w3 = pow3_mod[j]
            hi = s - (m - j)
            for pos in range(lo, hi + 1):
                rec_left(j + 1, pos + 1, (acc + w3 * pow2_mod[pos]) % D)

        rec_left(1, 1, base_left)

        # Right half: j = m+1 .. K-1 in [s+1, S-1]
        def rec_right(j: int, lo: int, acc: int) -> None:
            nonlocal total_div
            if j == K:
                need = (D - acc) if acc else 0
                c = left_counts.get(need)
                if c:
                    total_div += c
                return
            w3 = pow3_mod[j]
            hi = S - (K - j)
            for pos in range(lo, hi + 1):
                rec_right(j + 1, pos + 1, (acc + w3 * pow2_mod[pos]) % D)

        rec_right(m + 1, s + 1, 0)

    return n_words, total_div


def part_b4_rational_cycle_spectrum() -> None:
    print("\n" + "=" * 78)
    print("PART B4 (Obs 4): Exact Q(a)/|D| Rational-Cycle Spectrum Asymmetry (K = 2..16)")
    print("=" * 78)
    print(
        f"{'K':>2s} {'S-':>2s} {'D-':>9s} {'Qmin/D-':>8s} {'div-/N-':>11s} {'exp-':>7s} {'TV-':>6s} | "
        f"{'S+':>2s} {'D+':>9s} {'Qmin/D+':>8s} {'div+/N+':>11s} {'exp+':>7s} {'TV+':>6s}"
    )

    sum_exp_m = sum_exp_p = 0.0
    sum_div_m = sum_div_p = 0
    for K in range(2, 17):
        p3 = 3 ** K
        S_m = int(math.floor(K * LOG2_3))
        while (1 << (S_m + 1)) < p3:
            S_m += 1
        while (1 << S_m) >= p3:
            S_m -= 1
        S_p = S_m + 1
        D_m = p3 - (1 << S_m)
        D_p = (1 << S_p) - p3
        assert D_m > 0 and D_p > 0 and D_p + 2 * D_m == p3
        q_min = p3 - (1 << K)

        if K <= 12:
            n_m, div_m, tv_m, _, _, _ = exact_Q_spectrum_enum(K, S_m, D_m)
            n_p, div_p, tv_p, _, _, _ = exact_Q_spectrum_enum(K, S_p, D_p)
            tv_m_s = f"{tv_m:6.3f}"
            tv_p_s = f"{tv_p:6.3f}"
        else:
            n_m, div_m = exact_Q_div_mitm(K, S_m, D_m)
            n_p, div_p = exact_Q_div_mitm(K, S_p, D_p)
            tv_m_s = "  MITM"
            tv_p_s = "  MITM"

        exp_m = n_m / D_m
        exp_p = n_p / D_p
        sum_exp_m += exp_m
        sum_exp_p += exp_p
        sum_div_m += div_m
        sum_div_p += div_p
        print(
            f"{K:2d} {S_m:2d} {D_m:9d} {q_min/D_m:8.2f} {div_m:4d}/{n_m:<6d} {exp_m:7.2f} {tv_m_s} | "
            f"{S_p:2d} {D_p:9d} {q_min/D_p:8.2f} {div_p:4d}/{n_p:<6d} {exp_p:7.2f} {tv_p_s}"
        )

    print(
        f"Totals K=2..16: 3n-1 exact div={sum_div_m} vs heuristic sum(N/D)={sum_exp_m:.2f} | "
        f"3n+1 exact div={sum_div_p} vs heuristic sum(N/D)={sum_exp_p:.2f}"
    )
    print(
        "  (Primitive decomposition: 3n+1 has 1 = 2x repeat of trivial {1} at K=2; "
        "3n-1 has 24 = {5}x{1,2,3,4,5} [10] + {17}x{1,2} [14]; ZERO new primitive cycles on either side!)"
    )

    # Highlight convergent-close pairs (small D / 3^K) and small-x_min clustering
    print("\nConvergent-close pairs & small-height rational-cycle clustering (K <= 12):")
    for K, S, sign, D in [
        (2, 3, "-", 1),
        (5, 8, "+", 13),
        (7, 11, "-", 139),
        (8, 13, "+", 1631),
        (10, 16, "+", 6487),
        (12, 19, "-", 7153),
    ]:
        n_w, div_c, tv, sm100, _, max_hit = exact_Q_spectrum_enum(K, S, D)
        print(
            f"  3n{sign}1 (K={K:2d}, S={S:2d}, D={D:5d}): N={n_w:5d}, D|Q={div_c:2d} "
            f"(exp={n_w/D:6.2f}), TV={tv:.4f}, #{ '{Q/D<100}' }={sm100:5d} ({sm100/n_w:.4f}), max_res_hit={max_hit}"
        )


def backward_tree_sizes(
    cycle_nodes: Sequence[int], q: int, d: int, max_depth: int, strict_tree: bool = True
) -> List[int]:
    """Compute exact |T^{-depth}| up to max_depth for T_{q,d}.

    If strict_tree=True, starts from cycle_nodes at depth 0 and never re-enters cycle_nodes
    (so depth >= 1 counts exact first-entry preimages at distance `depth` from the cycle).
    If strict_tree=False, computes literal |{x >= 1 : T^depth(x) in cycle_nodes}|.
    """
    cyc_set = set(cycle_nodes)
    cur = set(cycle_nodes)
    sizes = [len(cur)]
    for _ in range(max_depth):
        nxt = set()
        for y in cur:
            e = y << 1
            if not (strict_tree and e in cyc_set):
                nxt.add(e)
            num = (y << 1) - d
            if num > 0 and (num % q == 0):
                o = num // q
                if (o & 1) == 1 and not (strict_tree and o in cyc_set):
                    nxt.add(o)
        cur = nxt
        sizes.append(len(cur))
    return sizes


def backward_tree_f2t(root: int, b_poly: int, max_depth: int) -> List[int]:
    """Strict backward tree sizes for F_2[t] map: odd x -> ((x<<1)^x^b)>>1, even -> x>>1."""
    # Preimage of y:
    # 1. even x = y << 1
    # 2. odd x: (x << 1) ^ x ^ b_poly = (y << 1) | 0 (wait: LSB of (x<<1)^x^b must be 0 so >>1 is exact!)
    # Since x is odd, bit 0 of (x<<1)^x is 1; for b_poly odd, bit 0 of (x<<1)^x^b is 0 ALWAYS!
    # Solve (x << 1) ^ x = (y << 1) ^ b_poly uniquely bit-by-bit from LSB upward!
    # Wait: that requires the MSB to terminate (finite degree), i.e., popcount((y<<1)^b_poly) must be EVEN!
    # Let's verify: (x << 1) ^ x has even popcount ALWAYS!
    cyc = {root}
    cur = {root}
    sizes = [1]
    for _ in range(max_depth):
        nxt = set()
        for y in cur:
            e = y << 1
            if e not in cyc:
                nxt.add(e)
            target = (y << 1) ^ b_poly
            if (target & 1) == 0 and (target.bit_count() & 1) == 0:
                # Solve (x << 1) ^ x = target with x_0 = 1:
                # x_0 = 1, x_k = target_k ^ x_{k-1}
                # Wait: bit 0 of (x<<1)^x is x_0, so target_0 MUST equal 1!
                pass
            # Correct check: (x << 1) ^ x = (2y) ^ b_poly? Wait:
            # ((x << 1) ^ x ^ b_poly) >> 1 == y  iff  (x << 1) ^ x ^ b_poly in {2y, 2y + 1}.
            # Since x is odd and b_poly is odd, LSB of (x<<1)^x^b_poly is 1^1 = 0, so it MUST equal 2y.
            # Thus (x << 1) ^ x = (2y) ^ b_poly, whose bit 0 is b_poly & 1 = 1 = x_0!
            rhs = (y << 1) ^ b_poly
            if (rhs & 1) == 1 and (rhs.bit_count() & 1) == 0:
                # Recover unique x: bit k of x is prefix XOR of rhs[0..k]
                x = 0
                bit = 0
                bl = rhs.bit_length()
                for k in range(bl - 1):  # top bit of rhs is x_{bl-2}, so x has length bl-1
                    bit ^= (rhs >> k) & 1
                    if bit:
                        x |= 1 << k
                assert ((x << 1) ^ x) == rhs and (x & 1) == 1
                if x > 0 and x not in cyc:
                    nxt.add(x)
        cur = nxt
        sizes.append(len(cur))
    return sizes


def part_b5_preimage_tree_asymmetry() -> None:
    print("\n" + "=" * 78)
    print("PART B5 (Obs 5): Signed Preimage-Tree Branching Asymmetry (d = 1..28)")
    print("=" * 78)

    D_max = 28
    # Strict non-cyclic rooted trees (distance d to cycle)
    t_p1 = backward_tree_sizes([1, 2], 3, 1, D_max, strict_tree=True)
    t_m1 = backward_tree_sizes([1], 3, -1, D_max, strict_tree=True)
    t_m5 = backward_tree_sizes([5, 7, 10], 3, -1, D_max, strict_tree=True)
    t_m17 = backward_tree_sizes([17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34], 3, -1, D_max, strict_tree=True)

    # Literal |T^{-d}(r)| (with cycle returns)
    lit_p1 = backward_tree_sizes([1], 3, 1, D_max, strict_tree=False)
    lit_m1 = backward_tree_sizes([1], 3, -1, D_max, strict_tree=False)
    lit_m5 = backward_tree_sizes([5], 3, -1, D_max, strict_tree=False)
    lit_m17 = backward_tree_sizes([17], 3, -1, D_max, strict_tree=False)

    # Controls: 3n+5 (root {1,4,2}), 5n+1 (root {1,3,8,4,2}), F_2[t] b=1 (root {1})
    t_3p5 = backward_tree_sizes([1, 4, 2], 3, 5, D_max, strict_tree=True)
    t_5p1 = backward_tree_sizes([1, 3, 8, 4, 2], 5, 1, D_max, strict_tree=True)
    t_f2t = backward_tree_f2t(1, 1, D_max)

    print("[Strict non-cyclic preimage trees |Tree_d(C)| and normalized prefactor / (4/3)^d]:")
    print(
        f"{'d':>2s} {'3n+1(1)':>8s} {'3n-1(1)':>8s} {'3n-1(5)':>8s} {'3n-1(17)':>8s} {'sum3n-1':>8s} "
        f"{'ratio+/-':>8s} {'c+(4/3)':>8s} {'c-(sum)':>8s} | {'3n+5':>6s} {'5n+1':>6s} {'F2[t]':>6s}"
    )
    for d in [1, 2, 4, 6, 8, 10, 12, 16, 20, 24, 26, 28]:
        s_m = t_m1[d] + t_m5[d] + t_m17[d]
        sc = (4.0 / 3.0) ** d
        ratio = t_p1[d] / s_m if s_m else 0.0
        print(
            f"{d:2d} {t_p1[d]:8d} {t_m1[d]:8d} {t_m5[d]:8d} {t_m17[d]:8d} {s_m:8d} "
            f"{ratio:8.4f} {t_p1[d]/sc:8.4f} {s_m/sc:8.4f} | "
            f"{t_3p5[d]:6d} {t_5p1[d]:6d} {t_f2t[d]:6d}"
        )

    # Also print literal |T^{-d}(r)| at selected depths
    print("\n[Literal |T^{-d}(r)| (including cycle returns) and prefactor / (4/3)^d]:")
    print(
        f"{'d':>2s} {'|T_+^-d(1)|':>11s} {'|T_-^-d(1)|':>11s} {'|T_-^-d(5)|':>11s} "
        f"{'|T_-^-d(17)|':>12s} {'sum_lit-':>10s} {'lit_+/lit_-':>11s} {'c_lit+':>8s} {'c_lit-':>8s}"
    )
    for d in [4, 8, 12, 16, 20, 24, 27, 28]:
        sm = lit_m1[d] + lit_m5[d] + lit_m17[d]
        sc = (4.0 / 3.0) ** d
        print(
            f"{d:2d} {lit_p1[d]:11d} {lit_m1[d]:11d} {lit_m5[d]:11d} "
            f"{lit_m17[d]:12d} {sm:10d} {lit_p1[d]/sm:11.4f} {lit_p1[d]/sc:8.4f} {sm/sc:8.4f}"
        )

    # Estimate empirical per-step growth ratio over d = 20..28
    g_p1 = (t_p1[28] / t_p1[20]) ** (1.0 / 8.0)
    g_m1 = (t_m1[28] / t_m1[20]) ** (1.0 / 8.0)
    g_m5 = (t_m5[28] / t_m5[20]) ** (1.0 / 8.0)
    g_m17 = (t_m17[28] / t_m17[20]) ** (1.0 / 8.0)
    g_msum = ((t_m1[28] + t_m5[28] + t_m17[28]) / (t_m1[20] + t_m5[20] + t_m17[20])) ** (1.0 / 8.0)
    g_f2t = (t_f2t[28] / t_f2t[20]) ** (1.0 / 8.0)
    g_5p1 = (t_5p1[28] / t_5p1[20]) ** (1.0 / 8.0)
    print(
        f"\nEmpirical growth rate (d=20->28, exact theory 4/3 = 1.33333):\n"
        f"  3n+1(1)={g_p1:.5f} | 3n-1(1)={g_m1:.5f}, (5)={g_m5:.5f}, (17)={g_m17:.5f}, "
        f"sum={g_msum:.5f} | 5n+1={g_5p1:.5f} | F2[t]={g_f2t:.5f} (theory 3/2=1.50000)"
    )


def main() -> None:
    t0 = time.perf_counter()
    part_a1_Q_and_y0_edge()
    t1 = time.perf_counter()
    part_a2_free_index_reconciliation()
    t2 = time.perf_counter()
    part_a3_d1_d2_and_gap_prob()
    t3 = time.perf_counter()
    part_b1_stopping_time_excess()
    t4 = time.perf_counter()
    part_b2_bit_carry_and_l8()
    t5 = time.perf_counter()
    part_b3_peak_excursion()
    t6 = time.perf_counter()
    part_b4_rational_cycle_spectrum()
    t7 = time.perf_counter()
    part_b5_preimage_tree_asymmetry()
    t8 = time.perf_counter()

    print("\n" + "=" * 78)
    print(
        f"TIMING SUMMARY (total {t8 - t0:.2f}s): "
        f"A1={t1-t0:.2f}s, A2={t2-t1:.2f}s, A3={t3-t2:.2f}s | "
        f"B1={t4-t3:.2f}s, B2={t5-t4:.2f}s, B3={t6-t5:.2f}s, B4={t7-t6:.2f}s, B5={t8-t7:.2f}s"
    )
    print("=" * 78)


if __name__ == "__main__":
    main()
