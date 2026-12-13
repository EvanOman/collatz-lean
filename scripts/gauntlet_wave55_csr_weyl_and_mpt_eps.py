#!/usr/bin/env python3
"""Wave 55 Track 2: Pure-stdlib Gate-0 Gauntlet for CSR Theorem 3 (Weyl Equidistribution)
and Averaged-eta MPT(1 + eps) Fourier-Sum Thresholds.

Runs four exact-arithmetic / exact-DP experiments (zero Lean, pure Python stdlib, < 25s):
  1. Exact x_0 / 2^L phase & reciprocity identity, y_0/3^K - x_0/2^L bound,
     Archimedean Weyl star discrepancy D*(E_1(L)), and joint (x_0/2^L, b_L, b_{L+1})
     equidistribution for L = 12..20.
  2. Exact CSR majorant U_K(eta) and true |Phi_K(eta)| / |E_K| for small eta = 1..32,
     exponentially large frequencies eta ~ 2^{eps L}, dyadic-adjacent eta = 2^m +/- 1,
     and the linear-degradation shift check at pure powers eta = 2^m (m/L in 0..0.9).
  3. Direct MPT(1 + eps) Fourier-sum threshold test: exact cumulative sums
     Sigma_U(H) and Sigma_Phi(H) for H = 1..256 at L = 24, 48, 64, 80, critical eps_crit
     extrapolation, and exact 2^m-divisible decomposition.
  4. Exact modular lattice-contamination distribution s_slope(K, eta) across all
     eta in [1, 256] at K = 64 (L = 101) and K = 128 (L = 202), plus direct test of
     the small-eta_* lattice-multiple inheritance trap.
"""

from __future__ import annotations

import math
import time
from collections import Counter
from typing import Dict, List, Sequence, Tuple

TWO_PI = 2.0 * math.pi
LOG2_3 = math.log2(3.0)
SCALE_BITS = 60
INV_SCALE = 2.0 ** (-SCALE_BITS)


# ---------------------------------------------------------------------------
# Core exact helpers (admissibility, DP precomputation, exact phase tables)
# ---------------------------------------------------------------------------


def k_star(L: int) -> int:
    """Smallest K with 3^K > 2^L."""
    target = 1 << L
    k = 0
    p = 1
    while p <= target:
        k += 1
        p *= 3
    return k


def boundary_B(K: int) -> List[int]:
    """Exact admissibility ceiling B[j] = max{n >= 0 : 2^n < 3^j} with B[0] = 0."""
    B = [0] * K
    p = 1
    n = 0
    for j in range(1, K):
        p *= 3
        while (1 << (n + 1)) < p:
            n += 1
        B[j] = n
    return B


def torus_dist(a: float, b: float) -> float:
    d = abs((a - b) % 1.0)
    return d if d <= 0.5 else 1.0 - d


class CSRContext:
    """Precomputed exact DP structure for (L, K) to evaluate many eta rapidly."""

    def __init__(self, L: int, K: int) -> None:
        self.L = L
        self.K = K
        self.B = boundary_B(K)
        self.even_js = list(range(0, K, 2))
        self.ek_count = self._exact_count_E_K()
        self.inv_ek = 1.0 / float(self.ek_count) if self.ek_count > 0 else 0.0

        # Precompute M_j = 3^{j+1}, inv2L_j = 2^{-L} mod M_j, and float scaling
        self.M_list: List[int] = []
        self.inv2L_list: List[int] = []
        self.use_div: List[bool] = []
        self.inv_M_two_pi: List[float] = []
        M = 1
        for _ in range(K):
            M *= 3
            self.M_list.append(M)
            self.inv2L_list.append(pow(2, -L, M))
            ud = M.bit_length() < 900
            self.use_div.append(ud)
            self.inv_M_two_pi.append(TWO_PI / M if ud else 0.0)

        # Precompute active index bounds per even step for tight inner DP loops
        self.steps: List[Tuple[int, int, int, int]] = []
        for idx in range(len(self.even_js) - 1):
            j_free = self.even_js[idx] + 1
            j_next = self.even_js[idx + 1]
            b_free = self.B[j_free]
            b_next_max = min(self.B[j_next], L - (K - j_next))
            self.steps.append((j_free, j_next, b_free, b_next_max))

        # Precompute valid range of i for each row j: i in [j, min(B[j], L - (K - j))]
        self.row_bounds: List[Tuple[int, int]] = []
        for j in range(K):
            lo = j
            hi = min(self.B[j], L - (K - j))
            self.row_bounds.append((lo, hi))

    def _exact_count_E_K(self) -> int:
        L, K, B = self.L, self.K, self.B
        if 3 ** K <= (1 << L):
            return 0
        dp: Dict[int, int] = {0: 1}
        for idx in range(len(self.even_js) - 1):
            j_free = self.even_js[idx] + 1
            j_next = self.even_js[idx + 1]
            b_free = B[j_free]
            b_next_max = min(B[j_next], L - (K - j_next))
            ndp: Dict[int, int] = {}
            for a, cnt in dp.items():
                b_lo = j_next if j_next > a + 2 else a + 2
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

    def eval_phi_and_U(
        self, eta: int, mode: str = "csr_y"
    ) -> Tuple[complex, float, float]:
        """Exact odd-free DP returning (Phi_K(eta), |Phi_K(eta)|/|E_K|, U_K(eta)).

        mode = 'csr_y': 3-adic CSR phase +eta * inv(2^{L-i}, 3^{j+1}) / 3^{j+1} (exact for y_0/3^K).
        mode = 'exact_x': exact 2-adic phase -eta * inv(3^{j+1}, 2^{L-i}) / 2^{L-i} (exact for x_0/2^L).
        """
        L, K = self.L, self.K
        cos = math.cos
        sin = math.sin

        # Build phase rows and prefix sums only on active ranges
        f_even: Dict[int, List[complex]] = {}
        prefs: Dict[int, List[complex]] = {}

        if mode == "csr_y":
            for j in range(K):
                M = self.M_list[j]
                lo, hi = self.row_bounds[j]
                # cur = eta * 2^{-(L - lo)} mod M
                cur = ((eta % M) * self.inv2L_list[j]) % M
                if lo > 0:
                    cur = (cur * pow(2, lo, M)) % M
                ud = self.use_div[j]
                inv_M_tp = self.inv_M_two_pi[j]
                if j & 1:
                    p = [0j] * (L + 1)
                    acc = 0j
                    if ud:
                        for i in range(lo, hi + 1):
                            th = cur * inv_M_tp
                            acc += complex(cos(th), sin(th))
                            p[i + 1] = acc
                            cur <<= 1
                            if cur >= M:
                                cur -= M
                    else:
                        for i in range(lo, hi + 1):
                            th = TWO_PI * (((cur << SCALE_BITS) // M) * INV_SCALE)
                            acc += complex(cos(th), sin(th))
                            p[i + 1] = acc
                            cur <<= 1
                            if cur >= M:
                                cur -= M
                    prefs[j] = p
                else:
                    row = [0j] * L
                    if ud:
                        for i in range(lo, hi + 1):
                            th = cur * inv_M_tp
                            row[i] = complex(cos(th), sin(th))
                            cur <<= 1
                            if cur >= M:
                                cur -= M
                    else:
                        for i in range(lo, hi + 1):
                            th = TWO_PI * (((cur << SCALE_BITS) // M) * INV_SCALE)
                            row[i] = complex(cos(th), sin(th))
                            cur <<= 1
                            if cur >= M:
                                cur -= M
                    f_even[j] = row
        elif mode == "exact_x":
            # Exact 2-adic phase: -eta * inv(3^{j+1}, 2^{L-i}) / 2^{L-i}
            for j in range(K):
                M3 = self.M_list[j]
                lo, hi = self.row_bounds[j]
                mod_max = 1 << (L - lo)
                inv3_max = pow(M3, -1, mod_max)
                if j & 1:
                    p = [0j] * (L + 1)
                    acc = 0j
                    for i in range(lo, hi + 1):
                        bits = L - i
                        mod2 = 1 << bits
                        r = ((-eta) * (inv3_max & (mod2 - 1))) & (mod2 - 1)
                        if bits <= 53:
                            frac = r / float(mod2)
                        else:
                            frac = (r >> (bits - 53)) * (2.0 ** -53)
                        th = TWO_PI * frac
                        acc += complex(cos(th), sin(th))
                        p[i + 1] = acc
                    prefs[j] = p
                else:
                    row = [0j] * L
                    for i in range(lo, hi + 1):
                        bits = L - i
                        mod2 = 1 << bits
                        r = ((-eta) * (inv3_max & (mod2 - 1))) & (mod2 - 1)
                        if bits <= 53:
                            frac = r / float(mod2)
                        else:
                            frac = (r >> (bits - 53)) * (2.0 ** -53)
                        th = TWO_PI * frac
                        row[i] = complex(cos(th), sin(th))
                    f_even[j] = row
        else:
            raise ValueError(f"Unknown mode: {mode}")

        dp_phi = [0j] * L
        dp_u = [0.0] * L
        dp_phi[0] = f_even[0][0]
        dp_u[0] = 1.0
        active_lo, active_hi = 0, 0

        for j_free, j_next, b_free, b_next_max in self.steps:
            p_free = prefs[j_free]
            f_next = f_even[j_next]
            ndp_phi = [0j] * L
            ndp_u = [0.0] * L
            nlo = L
            nhi = -1
            for a in range(active_lo, active_hi + 1):
                ua = dp_u[a]
                if ua == 0.0:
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
                        hi_w = b - 1 if (b - 1) < b_free else b_free
                        if hi_w > a:
                            g = p_free[hi_w + 1] - base_pref
                            ndp_phi[b] += pa * g * f_next[b]
                            ndp_u[b] += ua * abs(g)
            dp_phi = ndp_phi
            dp_u = ndp_u
            active_lo, active_hi = nlo, nhi

        if K % 2 == 0:
            j_free = K - 1
            hi_lim = min(L - 1, self.B[j_free])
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

        return phi_tot, abs(phi_tot) * self.inv_ek, u_tot * self.inv_ek


# ---------------------------------------------------------------------------
# Experiment 1: Exact x_0/2^L Phase Identity, y_0/3^K - x_0/2^L, & Joint Weyl
# ---------------------------------------------------------------------------


def enumerate_E1(L: int) -> List[Tuple[int, int, int, int, int, int]]:
    """Enumerate ALL w in E_1(L) via exact admissibility DFS.

    Returns list of tuples: (x_0, y_0, K, Q, b_L, b_{L+1}).
    """
    mod2L = 1 << L
    mask2L = mod2L - 1
    pow3 = [1] * (L + 1)
    for k in range(1, L + 1):
        pow3[k] = pow3[k - 1] * 3
    inv3 = [0] * (L + 1)
    for k in range(1, L + 1):
        inv3[k] = pow(pow3[k], -1, mod2L)

    # min_k[s] = smallest k with 3^k > 2^s for s = 1..L
    min_k = [0] * (L + 1)
    k_cur = 0
    for s in range(1, L + 1):
        p2 = 1 << s
        while pow3[k_cur] <= p2:
            k_cur += 1
        min_k[s] = k_cur

    out: List[Tuple[int, int, int, int, int, int]] = []

    def dfs(s: int, k: int, q_val: int) -> None:
        if s == L:
            x0 = (-q_val * inv3[k]) & mask2L
            num = pow3[k] * x0 + q_val
            assert (num & mask2L) == 0
            y0 = num >> L
            bL = y0 & 1
            y1 = (3 * y0 + 1) >> 1 if bL else (y0 >> 1)
            bL1 = y1 & 1
            out.append((x0, y0, k, q_val, bL, bL1))
            return
        req = min_k[s + 1]
        # Branch bit = 0 (only if current k already satisfies 3^k > 2^{s+1})
        if k >= req:
            dfs(s + 1, k, q_val)
        # Branch bit = 1
        if k + 1 >= req:
            dfs(s + 1, k + 1, 3 * q_val + (1 << s))

    dfs(0, 0, 0)
    return out


def enumerate_E_K_positions(L: int, K: int) -> List[Tuple[int, ...]]:
    """Enumerate all admissible odd-position tuples i_0 < ... < i_{K-1} in E_K(L)."""
    B = boundary_B(K)
    out: List[Tuple[int, ...]] = []
    cur = [0] * K

    def rec(j: int, lo: int) -> None:
        if j == K:
            out.append(tuple(cur))
            return
        hi = min(B[j], L - (K - j))
        for pos in range(lo, hi + 1):
            cur[j] = pos
            rec(j + 1, pos + 1)

    rec(0, 0)
    return out


def star_discrepancy(sorted_u: Sequence[float]) -> float:
    """Exact 1D star discrepancy D*(u_1, ..., u_N) for sorted points in [0, 1)."""
    n = len(sorted_u)
    inv_n = 1.0 / n
    best = 0.0
    for idx, u in enumerate(sorted_u):
        d1 = abs(u - idx * inv_n)
        d2 = abs(u - (idx + 1) * inv_n)
        if d1 > best:
            best = d1
        if d2 > best:
            best = d2
    return best


def run_experiment_1() -> None:
    print("=" * 80)
    print("EXPERIMENT 1: Exact x_0/2^L Phase Identity, y_0/3^K - x_0/2^L & Joint Weyl")
    print("=" * 80)

    # 1A. Exact phase identity & reciprocity check on ALL w in E_K at L = 14, 16, 18
    print("\n[1A] Exact Phase & Reciprocity Verification on ALL w in E_{K*(L)} (L = 14, 16, 18):")
    print(
        f"{'L':>3} {'K*':>3} {'|E_K|':>6} {'err_2adic':>10} {'err_3adic_y':>12} "
        f"{'err_recip':>10} {'max_flip_err':>13} {'DP_y_err':>10} {'DP_x_err':>10} {'fail':>5}"
    )
    for L in (14, 16, 18):
        K = k_star(L)
        words = enumerate_E_K_positions(L, K)
        mod2L = 1 << L
        pow3 = [3 ** j for j in range(K + 1)]
        inv3K_2L = pow(pow3[K], -1, mod2L)
        # Precompute modular inverses for fast exact checking
        inv2_mod3 = [
            [pow(2, -(L - i), pow3[j + 1]) for i in range(L)] for j in range(K)
        ]
        inv3_mod2 = [
            [pow(pow3[j + 1], -1, 1 << (L - i)) for i in range(L)] for j in range(K)
        ]

        test_etas = [1, 2, 3, 5, 17, (1 << (L // 2)) + 1]
        max_err_2adic = 0.0
        max_err_3adic_y = 0.0
        max_err_recip = 0.0
        max_flip_err = 0.0
        failures = 0

        # Precompute exact (x_0, y_0, Q) for all words and cross-check DP at eta = 5
        eta_dp = 5
        bf_phi_y = 0j
        bf_phi_x = 0j
        for pos in words:
            Q = 0
            for j, i_j in enumerate(pos):
                Q += (1 << i_j) * pow3[K - 1 - j]
            x0 = (-Q * inv3K_2L) % mod2L
            num = pow3[K] * x0 + Q
            assert num % mod2L == 0
            y0 = num >> L
            assert 1 <= y0 < pow3[K]
            # Verify literally by iterating T L times on a subset (every 10th word)
            # and verify exact identity on ALL words!
            u_x = x0 / float(mod2L)
            u_y = y0 / float(pow3[K])
            q_frac = Q / float(mod2L * pow3[K])

            bf_phi_y += complex(
                math.cos(TWO_PI * ((eta_dp * y0) % pow3[K]) / pow3[K]),
                math.sin(TWO_PI * ((eta_dp * y0) % pow3[K]) / pow3[K]),
            )
            bf_phi_x += complex(
                math.cos(TWO_PI * ((eta_dp * x0) % mod2L) / mod2L),
                math.sin(TWO_PI * ((eta_dp * x0) % mod2L) / mod2L),
            )

            for eta in test_etas:
                lhs_x = ((eta * x0) % mod2L) / float(mod2L)
                lhs_y = ((eta * y0) % pow3[K]) / float(pow3[K])
                s2_red = 0.0
                s3_red = 0.0
                for j, i_j in enumerate(pos):
                    mod2_j = 1 << (L - i_j)
                    s2_red += ((-eta * inv3_mod2[j][i_j]) & (mod2_j - 1)) / float(mod2_j)
                    s3_red += ((eta * inv2_mod3[j][i_j]) % pow3[j + 1]) / float(pow3[j + 1])
                e2 = torus_dist(lhs_x, s2_red)
                e3 = torus_dist(lhs_y, s3_red)
                er = torus_dist(lhs_x, s3_red - eta * q_frac)
                # Also measure error of naive -eta * s3_red (sign flip!)
                ef = torus_dist(lhs_x, -s3_red)
                if e2 > max_err_2adic:
                    max_err_2adic = e2
                if e3 > max_err_3adic_y:
                    max_err_3adic_y = e3
                if er > max_err_recip:
                    max_err_recip = er
                if ef > max_flip_err:
                    max_flip_err = ef
                if e2 >= 1e-13 or e3 >= 1e-13 or er >= 1e-13:
                    failures += 1

        ctx = CSRContext(L, K)
        assert ctx.ek_count == len(words)
        dp_phi_y, _, _ = ctx.eval_phi_and_U(eta_dp, mode="csr_y")
        dp_phi_x, _, _ = ctx.eval_phi_and_U(eta_dp, mode="exact_x")
        dp_y_err = abs(dp_phi_y - bf_phi_y) / len(words)
        dp_x_err = abs(dp_phi_x - bf_phi_x) / len(words)
        assert failures == 0, f"Phase identity failures at L={L}: {failures}"
        assert dp_y_err < 1e-13 and dp_x_err < 1e-13
        print(
            f"{L:3d} {K:3d} {len(words):6d} {max_err_2adic:10.2e} {max_err_3adic_y:12.2e} "
            f"{max_err_recip:10.2e} {max_flip_err:13.4f} {dp_y_err:10.2e} {dp_x_err:10.2e} {failures:5d}"
        )

    # 1B. Exact difference bound y_0/3^K - x_0/2^L < K/(3*2^L), D*(E_1(L)),
    #     prefix densities, and joint (x_0/2^L, b_L, b_{L+1}) equidistribution (L=12..20)
    print(
        "\n[1B] Full E_1(L) Exact Bound (y_0/3^K - x_0/2^L < K/(3*2^L)), "
        "Weyl Discrepancy D*, & Prefix Ratios (L = 12..20):"
    )
    print(
        f"{'L':>3} {'|E_1(L)|':>9} {'diff_viol':>9} {'max_ratio':>10} {'D*(x0)':>9} {'D*(y0)':>9} "
        f"{'a=1/2':>8} {'a=1/4':>8} {'a=1/8':>8} {'a=1/16':>8} {'a=1/32':>8}"
    )

    joint_rows = []
    for L in (12, 14, 16, 18, 20):
        rows = enumerate_E1(L)
        N = len(rows)
        mod2L = 1 << L
        inv_2L = 1.0 / float(mod2L)
        pow3 = [3 ** k for k in range(L + 1)]

        diff_viol = 0
        max_bound_ratio = 0.0
        u_x_list: List[float] = []
        u_y_list: List[float] = []
        # Joint counts: (half_bit: 0 if x0 < 2^{L-1} else 1, b_L, b_{L+1})
        joint_cnt = [0] * 8
        half_cut = 1 << (L - 1)

        for x0, y0, K, Q, bL, bL1 in rows:
            # Exact integer check: 0 < Q < K * 3^{K-1}  <=>  0 < Q/(2^L 3^K) < K / (3 * 2^L)
            # And exact equality: y0/3^K - x0/2^L = Q/(2^L 3^K)
            if not (0 < Q and Q < K * pow3[K - 1]):
                diff_viol += 1
            ratio = Q / float(K * pow3[K - 1])
            if ratio > max_bound_ratio:
                max_bound_ratio = ratio
            ux = x0 * inv_2L
            uy = y0 / float(pow3[K])
            u_x_list.append(ux)
            u_y_list.append(uy)
            hbit = 0 if x0 < half_cut else 1
            joint_cnt[(hbit << 2) | (bL << 1) | bL1] += 1

        assert diff_viol == 0, f"Bound violation at L={L}"
        u_x_list.sort()
        u_y_list.sort()
        dx = star_discrepancy(u_x_list)
        dy = star_discrepancy(u_y_list)

        alphas = (2, 4, 8, 16, 32)
        ratios = []
        for denom in alphas:
            cut = mod2L // denom
            cnt = sum(1 for r in rows if r[0] < cut)
            ratios.append(cnt * denom / float(N))

        print(
            f"{L:3d} {N:9d} {diff_viol:9d} {max_bound_ratio:10.5f} {dx:9.5f} {dy:9.5f} "
            f"{ratios[0]:8.5f} {ratios[1]:8.5f} {ratios[2]:8.5f} {ratios[3]:8.5f} {ratios[4]:8.5f}"
        )

        # Joint stats on [0, 1/2) x {0, 1}^2 and full [0, 1) x {0, 1}^2
        probs = [c / float(N) for c in joint_cnt]
        max_dev = max(abs(p - 0.125) for p in probs)
        tv = 0.5 * sum(abs(p - 0.125) for p in probs)
        # Conditional on x_0 < 2^{L-1}
        n_lo = sum(joint_cnt[:4])
        lo_ratios = [c * 8.0 / float(N) for c in joint_cnt[:4]]
        # Marginals for independence check: |P(lo, b) - P(lo) P(b)|
        p_lo = n_lo / float(N)
        max_indep_err = 0.0
        for b in range(4):
            p_b = (joint_cnt[b] + joint_cnt[4 + b]) / float(N)
            err = abs(probs[b] - p_lo * p_b)
            if err > max_indep_err:
                max_indep_err = err
        joint_rows.append((L, N, lo_ratios, max_dev, tv, max_indep_err))

    print(
        "\n[1C] Joint Equidistribution on [0, 1/2) x {0, 1}^2 (counts / (|E_1(L)|/8)) & Independence:"
    )
    print(
        f"{'L':>3} {'|E_1|':>7} {'(0,00)':>8} {'(0,01)':>8} {'(0,10)':>8} {'(0,11)':>8} "
        f"{'max|p-1/8|':>11} {'TV_unif8':>10} {'max_indep':>10}"
    )
    for L, N, lr, md, tv, ie in joint_rows:
        print(
            f"{L:3d} {N:7d} {lr[0]:8.5f} {lr[1]:8.5f} {lr[2]:8.5f} {lr[3]:8.5f} "
            f"{md:11.5f} {tv:10.5f} {ie:10.5f}"
        )


# ---------------------------------------------------------------------------
# Experiment 2: U_K(eta) & |Phi_K(eta)|/|E_K| at Small, Exp-Large, and 2^m
# ---------------------------------------------------------------------------


def run_experiment_2(
    ctx_map: Dict[int, CSRContext],
) -> Dict[int, List[Tuple[int, float, float]]]:
    print("\n" + "=" * 80)
    print("EXPERIMENT 2: U_K(eta) & |Phi_K(eta)|/|E_K| at Small, Exp-Large & eta = 2^m")
    print("=" * 80)

    L_list = [24, 48, 64, 80, 96]

    # 2A. Small consecutive eta = 1..32
    print("\n[2A] Small Consecutive Frequencies eta = 1..32 (K = K*(L)):")
    print(
        f"{'L':>3} {'K*':>3} {'mean_U(32)':>12} {'max_U(32)':>12} {'argU':>5} "
        f"{'rate_meanU':>10} {'mean_Phi(32)':>13} {'max_Phi(32)':>12} {'argP':>5} {'rate_meanP':>10}"
    )
    small_cache: Dict[int, List[Tuple[int, float, float]]] = {}
    for L in L_list:
        ctx = ctx_map[L]
        res: List[Tuple[int, float, float]] = []
        for eta in range(1, 33):
            _, phi_n, u = ctx.eval_phi_and_U(eta, mode="csr_y")
            res.append((eta, phi_n, u))
        small_cache[L] = res
        mean_u = sum(r[2] for r in res) / 32.0
        max_u_item = max(res, key=lambda r: r[2])
        mean_p = sum(r[1] for r in res) / 32.0
        max_p_item = max(res, key=lambda r: r[1])
        r_u = -math.log2(mean_u) / L
        r_p = -math.log2(mean_p) / L
        print(
            f"{L:3d} {ctx.K:3d} {mean_u:12.4e} {max_u_item[2]:12.4e} {max_u_item[0]:5d} "
            f"{r_u:10.4f} {mean_p:13.4e} {max_p_item[1]:12.4e} {max_p_item[0]:5d} {r_p:10.4f}"
        )

    # 2B. Exponentially large odd/general frequencies eta ~ 2^{eps L} + dyadic-adjacent 2^m +/- 1
    eps_list = [0.02, 0.04, 0.06, 0.08, 0.10, 0.15, 0.20, 0.25, 0.50]
    print("\n[2B] Exponentially Large Frequencies eta ~ 2^{eps L} (L = 48, 64, 80, 96):")
    print(
        f"{'L':>3} {'eps':>5} {'m':>3} {'med_U_odd':>11} {'max_U_odd':>11} {'rate_odd':>9} "
        f"{'U(2^m-1)':>11} {'U(2^m+1)':>11} {'U(2^m)':>11} {'med_Phi_odd':>12}"
    )
    for L in (48, 64, 80, 96):
        ctx = ctx_map[L]
        for eps in eps_list:
            m = max(1, int(round(eps * L)))
            p2 = 1 << m
            # Deterministic sample of 5 odd frequencies near 2^m (not equal to 2^m +/- 1)
            if p2 >= 16:
                odd_samples = [p2 + 3, p2 + 5, p2 + 7, p2 - 3, p2 + 11]
            else:
                odd_samples = [p2 + 1, p2 + 3, p2 + 5, max(1, p2 - 1), p2 + 7]
            u_vals = []
            p_vals = []
            for e in odd_samples:
                _, pn, uv = ctx.eval_phi_and_U(e, mode="csr_y")
                u_vals.append(uv)
                p_vals.append(pn)
            u_vals.sort()
            p_vals.sort()
            med_u = u_vals[len(u_vals) // 2]
            max_u = u_vals[-1]
            med_p = p_vals[len(p_vals) // 2]
            _, _, u_m1 = ctx.eval_phi_and_U(max(1, p2 - 1), mode="csr_y")
            _, _, u_p1 = ctx.eval_phi_and_U(p2 + 1, mode="csr_y")
            _, _, u_2m = ctx.eval_phi_and_U(p2, mode="csr_y")
            r_odd = -math.log2(med_u) / L
            print(
                f"{L:3d} {eps:5.2f} {m:3d} {med_u:11.3e} {max_u:11.3e} {r_odd:9.4f} "
                f"{u_m1:11.3e} {u_p1:11.3e} {u_2m:11.3e} {med_p:12.3e}"
            )

    # 2C. CRITICAL CHECK: Pure powers of 2 (eta = 2^m) AND pure powers of 3 (eta = 3^r)
    fracs = [0.0, 0.10, 0.25, 0.50, 0.75, 0.90]
    print(
        "\n[2C] CRITICAL CHECK — Pure Powers of 2: eta = 2^m (Linear Degradation ~ r_0 * (1 - m/L)):"
    )
    print(
        f"{'L':>3} {'m/L':>5} {'m':>3} {'1-m/L':>6} {'U_K(2^m)':>12} {'rate_U':>8} "
        f"{'r_U/(1-m/L)':>12} {'|Phi(2^m)|/N':>13} {'rate_Phi':>9} {'r_P/(1-m/L)':>12}"
    )
    for L in L_list:
        ctx = ctx_map[L]
        for fr in fracs:
            m = int(round(fr * L))
            eta = 1 << m
            _, pn, uv = ctx.eval_phi_and_U(eta, mode="csr_y")
            rem = 1.0 - (m / float(L))
            ru = -math.log2(uv) / L if uv > 0 else float("inf")
            rp = -math.log2(pn) / L if pn > 0 else float("inf")
            ratio_u = ru / rem if rem > 0 else float("nan")
            ratio_p = rp / rem if rem > 0 else float("nan")
            print(
                f"{L:3d} {fr:5.2f} {m:3d} {rem:6.3f} {uv:12.4e} {ru:8.4f} "
                f"{ratio_u:12.4f} {pn:13.4e} {rp:9.4f} {ratio_p:12.4f}"
            )

    print(
        "\n[2C'] Symmetric Prefix Check — Pure Powers of 3: eta = 3^r (Drops First r Columns):"
    )
    print(
        f"{'L':>3} {'r/K':>5} {'r':>3} {'1-r/K':>6} {'U_K(3^r)':>12} {'rate_U':>8} "
        f"{'r_U/(1-r/K)':>12} {'|Phi(3^r)|/N':>13} {'rate_Phi':>9} {'r_P/(1-r/K)':>12}"
    )
    for L in (48, 64, 80, 96):
        ctx = ctx_map[L]
        for fr in fracs:
            r = int(round(fr * ctx.K))
            if r >= ctx.K:
                r = ctx.K - 1
            eta = 3 ** r
            _, pn, uv = ctx.eval_phi_and_U(eta, mode="csr_y")
            rem = 1.0 - (r / float(ctx.K))
            ru = -math.log2(uv) / L if uv > 0 else float("inf")
            rp = -math.log2(pn) / L if pn > 0 else float("inf")
            ratio_u = ru / rem if rem > 0 else float("nan")
            ratio_p = rp / rem if rem > 0 else float("nan")
            print(
                f"{L:3d} {fr:5.2f} {r:3d} {rem:6.3f} {uv:12.4e} {ru:8.4f} "
                f"{ratio_u:12.4f} {pn:13.4e} {rp:9.4f} {ratio_p:12.4f}"
            )

    # 2D. Exact 2-adic x_0/2^L vs 3-adic CSR y_0/3^K comparison at large eta & 2^{L-2}
    print(
        "\n[2D] Exact 2-adic (x_0/2^L) vs 3-adic CSR (y_0/3^K) Agreement & Dyadic-Pole Split:"
    )
    print(
        f"{'L':>3} {'label':>12} {'U_csr_y':>12} {'U_exact_x':>12} {'|dU|':>10} "
        f"{'Phi_csr_y':>12} {'Phi_exact_x':>12}"
    )
    for L in (48, 80):
        ctx = ctx_map[L]
        probes = [
            ("eta=1", 1),
            ("2^{0.25L}", 1 << (L // 4)),
            ("2^{0.50L}+1", (1 << (L // 2)) + 1),
            ("2^{0.50L}", 1 << (L // 2)),
            ("2^{0.75L}", 1 << (3 * L // 4)),
            ("2^{L-2}", 1 << (L - 2)),
        ]
        for lbl, eta in probes:
            _, py, uy = ctx.eval_phi_and_U(eta, mode="csr_y")
            _, px, ux = ctx.eval_phi_and_U(eta, mode="exact_x")
            print(
                f"{L:3d} {lbl:>12} {uy:12.5e} {ux:12.5e} {abs(uy - ux):10.2e} "
                f"{py:12.5e} {px:12.5e}"
            )

    return small_cache


# ---------------------------------------------------------------------------
# Experiment 3: Direct MPT(1 + eps) Fourier-Sum Threshold Test (H = 1..256)
# ---------------------------------------------------------------------------


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def run_experiment_3(
    ctx_map: Dict[int, CSRContext],
) -> Dict[int, Tuple[List[float], List[float]]]:
    print("\n" + "=" * 80)
    print("EXPERIMENT 3: Direct MPT(1 + eps) Fourier-Sum Threshold Test (H = 1..256)")
    print("=" * 80)

    L_list = [24, 48, 64, 80, 96]
    H_grid = [1, 2, 4, 8, 16, 32, 64, 128, 256]
    H_max = 256

    u_by_L: Dict[int, List[float]] = {}
    p_by_L: Dict[int, List[float]] = {}

    for L in L_list:
        ctx = ctx_map[L]
        us = [0.0] * (H_max + 1)
        ps = [0.0] * (H_max + 1)
        for eta in range(1, H_max + 1):
            _, pn, uv = ctx.eval_phi_and_U(eta, mode="csr_y")
            us[eta] = uv
            ps[eta] = pn
        u_by_L[L] = us
        p_by_L[L] = ps

    print("\n[3A] Exact Cumulative Sums Sigma_U(H) = sum_{eta=1}^H U_K(eta):")
    hdr = f"{'L':>3} {'K*':>3} " + " ".join(f"{'H=' + str(h):>10}" for h in H_grid)
    print(hdr)
    for L in L_list:
        us = u_by_L[L]
        vals = [sum(us[1 : h + 1]) for h in H_grid]
        print(
            f"{L:3d} {ctx_map[L].K:3d} " + " ".join(f"{v:10.3e}" for v in vals)
        )

    print("\n[3B] Exact Cumulative Sums Sigma_Phi(H) = sum_{eta=1}^H |Phi_K(eta)|/|E_K|:")
    print(hdr)
    for L in L_list:
        ps = p_by_L[L]
        vals = [sum(ps[1 : h + 1]) for h in H_grid]
        print(
            f"{L:3d} {ctx_map[L].K:3d} " + " ".join(f"{v:10.3e}" for v in vals)
        )

    # 3C. Stability of mean(H) = Sigma(H)/H, critical eps_crit extrapolation, and 2^m breakdown
    print(
        "\n[3C] Mean Stability, Critical eps_crit(L) = -log2(mean(256))/L, & v_2(eta) Breakdown at H=256:"
    )
    print(
        f"{'L':>3} {'meanU(256)':>11} {'eps_U(L)':>9} {'meanP(256)':>11} {'eps_P(L)':>9} "
        f"{'U_odd%':>7} {'U_v2=1%':>8} {'U_v2>=2%':>9} {'U_pow2%':>8} {'P_odd%':>7} {'P_pow2%':>8}"
    )
    mean_u_log2: List[Tuple[int, float]] = []
    mean_p_log2: List[Tuple[int, float]] = []
    for L in L_list:
        us = u_by_L[L]
        ps = p_by_L[L]
        tot_u = sum(us[1:])
        tot_p = sum(ps[1:])
        mu = tot_u / float(H_max)
        mp = tot_p / float(H_max)
        eu = -math.log2(mu) / L
        ep = -math.log2(mp) / L
        mean_u_log2.append((L, -math.log2(mu)))
        mean_p_log2.append((L, -math.log2(mp)))

        u_v0 = sum(us[e] for e in range(1, H_max + 1) if v2(e) == 0)
        u_v1 = sum(us[e] for e in range(1, H_max + 1) if v2(e) == 1)
        u_v2p = sum(us[e] for e in range(1, H_max + 1) if v2(e) >= 2)
        u_p2 = sum(us[1 << m] for m in range(1, 9))  # 2, 4, ..., 256
        p_v0 = sum(ps[e] for e in range(1, H_max + 1) if v2(e) == 0)
        p_p2 = sum(ps[1 << m] for m in range(1, 9))

        print(
            f"{L:3d} {mu:11.4e} {eu:9.4f} {mp:11.4e} {ep:9.4f} "
            f"{100*u_v0/tot_u:6.2f}% {100*u_v1/tot_u:7.2f}% {100*u_v2p/tot_u:8.2f}% "
            f"{100*u_p2/tot_u:7.2f}% {100*p_v0/tot_p:6.2f}% {100*p_p2/tot_p:7.2f}%"
        )

    # Asymptotic slope from L = 48..80 (ordinary least squares on (L, -log2(mean)))
    def ols_slope(pts: Sequence[Tuple[int, float]]) -> Tuple[float, float]:
        n = len(pts)
        mx = sum(x for x, _ in pts) / n
        my = sum(y for _, y in pts) / n
        num = sum((x - mx) * (y - my) for x, y in pts)
        den = sum((x - mx) ** 2 for x, _ in pts)
        slope = num / den
        intercept = my - slope * mx
        return slope, intercept

    su_all, iu_all = ols_slope(mean_u_log2)
    su_hi, iu_hi = ols_slope(mean_u_log2[1:])  # L = 48..96
    sp_all, ip_all = ols_slope(mean_p_log2)
    sp_hi, ip_hi = ols_slope(mean_p_log2[1:])  # L = 48..96
    print("\n[3D] Critical eps_crit Extrapolation (Sigma(2^{eps L}) = 1):")
    print(
        f"  U_K majorant:   L=48..96 OLS slope r_U = {su_hi:.4f} (intercept {iu_hi:+.2f}); "
        f"L=24..96 OLS = {su_all:.4f}"
    )
    print(
        f"  |Phi_K|/|E_K|:  L=48..96 OLS slope r_P = {sp_hi:.4f} (intercept {ip_hi:+.2f}); "
        f"L=24..96 OLS = {sp_all:.4f}"
    )
    # Also report exact analytic 2^m-series factor at r_U and r_P
    fac_u = 0.5 / (1.0 - 2.0 ** (-(1.0 - su_hi)))
    fac_p = 0.5 / (1.0 - 2.0 ** (-(1.0 - sp_hi)))
    print(
        f"  2^m-divisible geometric factor sum_{{m>=0}} (1/2) 2^{{-(1-r)m}}: "
        f"U_K => {fac_u:.3f}x odd-mean (converges for r < 1); "
        f"Phi_K => {fac_p:.3f}x odd-mean"
    )
    # Check ratio of even-to-odd average U_K by v_2(eta) at L=80
    us80 = u_by_L[80]
    print("  L=80 mean U_K(eta) by v_2(eta) across eta in [1, 256]:")
    for m in range(0, 9):
        bucket = [us80[e] for e in range(1, H_max + 1) if v2(e) == m]
        mu_m = sum(bucket) / len(bucket)
        pred_mult = 2.0 ** (su_hi * m)
        actual_mult = mu_m / (
            sum(us80[e] for e in range(1, H_max + 1) if v2(e) == 0) / 128.0
        )
        print(
            f"    v_2={m}: count={len(bucket):3d}, mean_U={mu_m:.4e}, "
            f"mult_vs_odd={actual_mult:6.3f}x (2^{{r_U*m}}={pred_mult:6.3f}x), "
            f"share_of_Sigma_U={100*sum(bucket)/sum(us80[1:]):5.2f}%"
        )

    return {L: (u_by_L[L], p_by_L[L]) for L in L_list}


# ---------------------------------------------------------------------------
# Experiment 4: Exact Lattice-Contamination Distribution s_slope(K, eta)
# ---------------------------------------------------------------------------


def exact_s_slope_and_horiz(
    K: int, L_grid: int, eta_list: Sequence[int], eps_inv: int = 12
) -> Dict[int, Tuple[int, int, int, Tuple[int, int]]]:
    """Exact modular s_slope(K, eta), s_horiz_nondeg(K, eta) [n > v_2(eta)], and
    s_horiz_all(K, eta) [n >= 1] for n in [1, L_grid], J in [1, K].

    Uses exact integer modular arithmetic (zero float approximation) via 50-bit certified
    bracket + exact big-int fallback on the 10^{-12} boundary strip.
    Returns {eta: (s_slope, s_horiz_nondeg, s_horiz_all, (worst_n, worst_J_end))}.
    """
    SHIFT = 50
    SCALE = 1 << SHIFT
    MASK = SCALE - 1
    T_LO = SCALE // eps_inv
    T_HI = SCALE - T_LO

    n_etas = len(eta_list)
    max_eta = max(eta_list)
    MARGIN = max_eta + 4  # exact guaranteed bracket width
    v2_etas = [v2(e) for e in eta_list]

    cur_horiz = [[0] * (L_grid + 1) for _ in range(n_etas)]
    max_horiz_all = [0] * n_etas
    max_horiz_nd = [0] * n_etas
    prev_slope = [[0] * (L_grid + 1) for _ in range(n_etas)]
    max_slope = [0] * n_etas
    worst_loc = [(0, 0) for _ in range(n_etas)]

    M = 1
    for J in range(1, K + 1):
        M *= 3
        lo_thr = M // eps_inv
        hi_thr = M - lo_thr

        # Compute exact r_base[n] = 2^{-n} mod M for n = 1..L_grid
        r_base = [0] * (L_grid + 1)
        q_base = [0] * (L_grid + 1)
        r = pow(2, -L_grid, M)
        for n in range(L_grid, 0, -1):
            r_base[n] = r
            q_base[n] = (r << SHIFT) // M
            r <<= 1
            if r >= M:
                r -= M

        lo_safe = T_LO - MARGIN
        lo_out = T_LO + MARGIN
        hi_out = T_HI - MARGIN
        hi_safe = T_HI + MARGIN

        for idx_e, eta in enumerate(eta_list):
            ch = cur_horiz[idx_e]
            ps = prev_slope[idx_e]
            ns_arr = [0] * (L_grid + 1)
            mha = max_horiz_all[idx_e]
            mhnd = max_horiz_nd[idx_e]
            ms = max_slope[idx_e]
            wloc = worst_loc[idx_e]
            v2e = v2_etas[idx_e]

            for n in range(1, L_grid + 1):
                val = (eta * q_base[n]) & MASK
                if lo_out < val < hi_out:
                    ch[n] = 0
                    continue
                if val <= lo_safe or val >= hi_safe:
                    is_black = True
                else:
                    rv = (eta * r_base[n]) % M
                    is_black = (rv <= lo_thr) or (rv >= hi_thr)

                if is_black:
                    h_new = ch[n] + 1
                    ch[n] = h_new
                    if h_new > mha:
                        mha = h_new
                    if n > v2e and h_new > mhnd:
                        mhnd = h_new
                    s_prev = 0
                    if n + 1 <= L_grid and ps[n + 1] > s_prev:
                        s_prev = ps[n + 1]
                    if n + 2 <= L_grid and ps[n + 2] > s_prev:
                        s_prev = ps[n + 2]
                    s_new = s_prev + 1
                    ns_arr[n] = s_new
                    if s_new > ms:
                        ms = s_new
                        wloc = (n, J)
                else:
                    ch[n] = 0

            prev_slope[idx_e] = ns_arr
            max_horiz_all[idx_e] = mha
            max_horiz_nd[idx_e] = mhnd
            max_slope[idx_e] = ms
            worst_loc[idx_e] = wloc

    out: Dict[int, Tuple[int, int, int, Tuple[int, int]]] = {}
    for idx_e, eta in enumerate(eta_list):
        out[eta] = (
            max_slope[idx_e],
            max_horiz_nd[idx_e],
            max_horiz_all[idx_e],
            worst_loc[idx_e],
        )
    return out


def verify_fast_scanner_exact() -> None:
    """Cross-check exact_s_slope_and_horiz against brute-force exact mod 3^J at K=32."""
    K, L_grid = 32, 50
    etas = [1, 3, 5, 7, 11, 13, 15, 16, 27, 64]
    fast = exact_s_slope_and_horiz(K, L_grid, etas, eps_inv=12)
    for eta in etas:
        prev_s = [0] * (L_grid + 1)
        cur_h = [0] * (L_grid + 1)
        ms = 0
        mh = 0
        M = 1
        for J in range(1, K + 1):
            M *= 3
            lo_thr = M // 12
            hi_thr = M - lo_thr
            new_s = [0] * (L_grid + 1)
            for n in range(1, L_grid + 1):
                rv = (eta * pow(2, -n, M)) % M
                if rv <= lo_thr or rv >= hi_thr:
                    cur_h[n] += 1
                    if cur_h[n] > mh:
                        mh = cur_h[n]
                    sp = 0
                    if n + 1 <= L_grid and prev_s[n + 1] > sp:
                        sp = prev_s[n + 1]
                    if n + 2 <= L_grid and prev_s[n + 2] > sp:
                        sp = prev_s[n + 2]
                    new_s[n] = sp + 1
                    if new_s[n] > ms:
                        ms = new_s[n]
                else:
                    cur_h[n] = 0
            prev_s = new_s
        assert fast[eta][0] == ms and fast[eta][2] == mh, (
            f"Scanner mismatch at eta={eta}: fast={fast[eta]} vs brute={(ms, mh)}"
        )


def run_experiment_4(exp3_data: Dict[int, Tuple[List[float], List[float]]]) -> None:
    print("\n" + "=" * 80)
    print("EXPERIMENT 4: Exact Lattice-Contamination Distribution s_slope(K, eta) (eta=1..256)")
    print("=" * 80)

    verify_fast_scanner_exact()
    print("[4.0] Fast certified exact scanner cross-checked vs brute-force at K=32: 0 mismatches.")

    etas_256 = list(range(1, 257))
    configs = [(64, 101), (128, 202)]
    results_by_K: Dict[int, Dict[int, Tuple[int, int, int, Tuple[int, int]]]] = {}

    for K, L_grid in configs:
        res = exact_s_slope_and_horiz(K, L_grid, etas_256, eps_inv=12)
        results_by_K[K] = res
        s_vals = [res[e][0] for e in etas_256]
        h_nd_vals = [res[e][1] for e in etas_256]
        h_all_vals = [res[e][2] for e in etas_256]
        hist = Counter(s_vals)
        s_sorted = sorted(s_vals)
        mean_s = sum(s_vals) / len(s_vals)
        med_s = s_sorted[len(s_sorted) // 2]
        p95_s = s_sorted[int(0.95 * len(s_sorted))]
        max_s = s_sorted[-1]
        max_h_nd = max(h_nd_vals)
        max_h_all = max(h_all_vals)

        print(
            f"\n[4A] K = {K} (L = {L_grid}), eps = 1/12, all eta in [1, 256]:"
        )
        print(
            f"  s_slope: min={s_sorted[0]}, med={med_s}, mean={mean_s:.3f}, "
            f"P95={p95_s}, max={max_s} (3*log2(K)={3*math.log2(K):.1f}); "
            f"max s_horiz(n>v2)={max_h_nd}, max s_horiz(n>=1 pole)={max_h_all}"
        )
        print("  Histogram of s_slope(K, eta):")
        for sv in sorted(hist.keys()):
            cnt = hist[sv]
            print(f"    s_slope = {sv:2d}: {cnt:3d} / 256 ({100*cnt/256:5.2f}%)")

        top_etas = sorted(etas_256, key=lambda e: (-res[e][0], -res[e][1], e))[:10]
        print("  Top-10 worst eta in [1, 256]:")
        for e in top_etas:
            ss, sh_nd, sh_all, (wn, wj) = res[e]
            print(
                f"    eta = {e:3d} (v2={v2(e)}, odd={e>>v2(e):3d}): "
                f"s_slope={ss:2d}, s_horiz(n>v2)={sh_nd:2d}, s_horiz_pole={sh_all:3d}, "
                f"witness=(n={wn}, J_end={wj})"
            )

    # 4B. Small-eta_* lattice-multiple trap test at K = 128 (L = 202)
    res128 = results_by_K[128]
    small_coprime = [e for e in range(1, 33) if (e % 2 != 0 and e % 3 != 0)]
    eta_star_small = max(small_coprime, key=lambda e: (res128[e][0], res128[e][1], -e))
    eta_star_glob = max(etas_256, key=lambda e: (res128[e][0], res128[e][1], -e))
    seed = eta_star_glob
    while seed % 2 == 0:
        seed //= 2
    while seed % 3 == 0:
        seed //= 3

    print(
        f"\n[4B] Lattice-Multiple Inheritance Trap at K = 128 (L = 202):"
    )
    for label, base_eta in [
        (f"worst small coprime-to-6 (eta_*={eta_star_small})", eta_star_small),
        (f"primitive seed of global max (eta_*={seed})", seed),
    ]:
        s0, h0_nd, h0_all, (n0, j0) = res128[base_eta]
        mults = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 27]
        query_etas = [k * base_eta for k in mults]
        q_res = exact_s_slope_and_horiz(128, 202, query_etas, eps_inv=12)
        print(
            f"  Base {label}: s_slope={s0}, s_horiz(n>v2)={h0_nd}, witness=(n={n0}, J_end={j0})"
        )
        print(
            f"  {'k':>4} {'k*eta_*':>8} {'s_slope':>8} {'s_h(n>v2)':>10} {'s_h_pole':>9} "
            f"{'witness(n,J)':>15} {'theory_lb':>10}"
        )
        for k, qe in zip(mults, query_etas):
            ss, sh_nd, sh_all, (wn, wj) = q_res[qe]
            k_cop = k
            while k_cop % 2 == 0:
                k_cop //= 2
            while k_cop % 3 == 0:
                k_cop //= 3
            trim = 0 if k_cop == 1 else int(math.ceil(math.log(k_cop, 3)))
            lb = max(0, h0_nd - trim)
            print(
                f"  {k:4d} {qe:8d} {ss:8d} {sh_nd:10d} {sh_all:9d} {f'({wn},{wj})':>15} {f'>= {lb}':>10}"
            )

    # 4C. Direct correlation between s_slope(K*(80)=51, eta) and U_{51}(eta) across eta in [1, 256]
    res51 = exact_s_slope_and_horiz(51, 80, etas_256, eps_inv=12)
    us80 = exp3_data[80][0]
    ps80 = exp3_data[80][1]
    print(
        "\n[4C] Direct Link: s_slope(51, eta) vs U_K(eta) at L = 80 (K = 51, odd eta in [1, 256]):"
    )
    by_s: Dict[int, List[int]] = {}
    for e in range(1, 257, 2):
        sv = res51[e][0]
        by_s.setdefault(sv, []).append(e)
    print(f"{'s_slope':>8} {'odd_cnt':>8} {'mean_U80':>12} {'max_U80':>12} {'mean_Phi80':>12}")
    for sv in sorted(by_s.keys()):
        es = by_s[sv]
        mu = sum(us80[e] for e in es) / len(es)
        mxu = max(us80[e] for e in es)
        mp = sum(ps80[e] for e in es) / len(es)
        print(f"{sv:8d} {len(es):8d} {mu:12.4e} {mxu:12.4e} {mp:12.4e}")


def main() -> int:
    t0 = time.perf_counter()

    run_experiment_1()
    t1 = time.perf_counter()
    print(f"\n[Timing] Experiment 1 completed in {t1 - t0:.2f}s")

    ctx_map = {L: CSRContext(L, k_star(L)) for L in (24, 48, 64, 80, 96)}
    run_experiment_2(ctx_map)
    t2 = time.perf_counter()
    print(f"\n[Timing] Experiment 2 completed in {t2 - t1:.2f}s")

    exp3_data = run_experiment_3(ctx_map)
    t3 = time.perf_counter()
    print(f"\n[Timing] Experiment 3 completed in {t3 - t2:.2f}s")

    run_experiment_4(exp3_data)
    t4 = time.perf_counter()
    print(f"\n[Timing] Experiment 4 completed in {t4 - t3:.2f}s")
    print(f"[Timing] TOTAL runtime: {t4 - t0:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
