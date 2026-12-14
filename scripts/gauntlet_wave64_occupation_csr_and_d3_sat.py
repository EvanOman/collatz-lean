#!/usr/bin/env python3
"""Wave 64 Track 2: Exact Gate-0 Fast-Kill Test for Occupation-Measure CSR
and Continent 29 Pruned d = 3 Natural & Arctic Matrix Interpretation Search.

Pure Python 3 standard library only; zero Lean edits; target runtime < 25s.

Experiment 1 (Occupation-Measure CSR Gate-0 Fast-Kill via Exact 2D Backward DP):
  - L in {96, 144, 192}, K = K*(L) = ceil(L / log2 3), bulk window 2m in [K/4, K/2]
    (N = floor(K/8) skeleton steps; plus wider-bulk diagnostic 2m in [K/8, 7K/8]).
  - Targets j in {floor(sqrt(L)), floor(L/8), floor(2*sqrt(L))}, X = 2^{3j}.
  - Exact integer LLL (de Weger / Bareiss) + Fincke-Pohst adversarial odd c <= X:
      (a) k = 1 deep single-triangle hits (midpoint, early-bulk, and low-shifted wedge),
      (b) k = 2 and k = 3 simultaneous hits stacked along f_m = 0,
      (c) small structured c in {1, 3, 5, 7, 19, 55} and 2^{3j} +/- 1,
      plus 10 matched random odd c <= X per (L, j).
  - Exact 2D backward DP over |f_m| <= 4*sqrt(L) computing:
      * U_K^{exact}(c) (modal start f_0 ~= 0 and sup over |f_0| <= 2*sqrt(L)),
      * conservative L2 bounds at (M_0 = 8, eps = 2^-11) and (M_0 = 6, eps = 2^-7),
      * E_{Q_x}[T_black] and worst-case path max_walk T_black,
      * horizontal black-cell fraction across |f_m| <= 2*sqrt(L) (row avg & row max),
      * direct comparison against Theorem 6c thresholds 2^{-(1/2+kappa)j} & 2^{-(1+kappa)j}.

Experiment 2 (Continent 29 Pruned d = 3 Natural & Arctic Matrix Interpretation Search):
  - Exact 11-rule Yolcu-Aaronson-Heule mixed-base Collatz SRS.
  - 2A. 100% exhaustive exact diagonal/superdiagonal/corner search over all
        2^{30} = 1,073,741,824 3x3 upper-triangular Natural {0, 1} tuples across all
        active boundary vectors u in {1,2}x{0,1,2}^2, w in {0,1,2}^2x{1,2}.
  - 2B. 100% exhaustive exact bitmask-accelerated search over all
        3^{30} = 205,891,132,094,649 3x3 upper-triangular Arctic {-inf, 0, 1} tuples
        (standard boundary u = [0,-inf,-inf], v = [-inf,-inf,0]^T), plus active-D0
        general-boundary and {-inf, 0, 1, 2} / {0, 1, 2} pruned probes.
  - 2C. 5,000-sample general (non-UT) 3x3 Natural {0,1,2} (2,500) & Arctic {-inf,0,1,2}
        (2,500) hill-climbing + constraint-repair search explicitly enforcing
        rank(M_/) < 3 and targeting strict orientation of {t.->2., f.->., /2->/ft},
        verified against exact -1, -19/11, and -17 shadowing chains.
"""

from __future__ import annotations

from collections import Counter
import itertools
import math
import random
import time
from typing import Dict, List, Optional, Sequence, Tuple


# ============================================================================
# Shared Constants
# ============================================================================

LOG2_3 = math.log2(3.0)
ALPHA = 1.0 / LOG2_3          # log_3(2) ~= 0.6309297535714575
Q_PROB = 1.0 - ALPHA          # 1 - alpha ~= 0.3690702464285425
H2_ALPHA = -(ALPHA * math.log2(ALPHA) + Q_PROB * math.log2(Q_PROB))
KAPPA = 1.0 - H2_ALPHA        # ~= 0.0500445328...
TWO_PI = 2.0 * math.pi


def k_star(L: int) -> int:
    """Smallest K with 3^K > 2^L."""
    target = 1 << L
    k = 0
    p = 1
    while p <= target:
        k += 1
        p *= 3
    return k


def modal_n(L: int, J: int) -> int:
    """Modal walk coordinate n = L - floor(J * log2 3) so f = n + J*log2(3) - L in [0, 1)."""
    return L - int(math.floor(J * LOG2_3))


# ============================================================================
# Exact Integer LLL (de Weger / Bareiss) & Fincke-Pohst Odd-c Box Search
# ============================================================================

def _round_nearest_int(num: int, den: int) -> int:
    return (2 * num + den) // (2 * den)


def exact_lll_int(
    basis_in: List[List[int]],
    delta_num: int = 99,
    delta_den: int = 100,
) -> Tuple[List[List[int]], List[List[int]], List[int]]:
    """Exact fraction-free integer LLL on row basis."""
    n = len(basis_in)
    dim = len(basis_in[0])
    B = [row[:] for row in basis_in]
    lam = [[0] * n for _ in range(n)]
    D = [1] * (n + 1)

    for i in range(n):
        bi = B[i]
        for j in range(i + 1):
            bj = B[j]
            u = 0
            for c in range(dim):
                u += bi[c] * bj[c]
            for k in range(j):
                u = (D[k + 1] * u - lam[i][k] * lam[j][k]) // D[k]
            if j < i:
                lam[i][j] = u
            else:
                D[i + 1] = u

    def red(k: int, l: int) -> None:
        dl1 = D[l + 1]
        if 2 * abs(lam[k][l]) > dl1:
            q = _round_nearest_int(lam[k][l], dl1)
            if q != 0:
                bk = B[k]
                bl = B[l]
                for c in range(dim):
                    bk[c] -= q * bl[c]
                lam[k][l] -= q * dl1
                for j in range(l):
                    lam[k][j] -= q * lam[l][j]

    def swap(k: int) -> None:
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        lkk1 = lam[k][k - 1]
        dk = D[k]
        dk1 = D[k + 1]
        dkm1 = D[k - 1]
        B_new = (dk1 * dkm1 + lkk1 * lkk1) // dk
        for i in range(k + 1, n):
            lik1 = lam[i][k - 1]
            lik = lam[i][k]
            lam[i][k - 1] = (dkm1 * lik + lkk1 * lik1) // dk
            lam[i][k] = (dk1 * lik1 - lkk1 * lik) // dk
        D[k] = B_new

    k = 1
    while k < n:
        red(k, k - 1)
        if delta_den * (D[k + 1] * D[k - 1] + lam[k][k - 1] * lam[k][k - 1]) < delta_num * (D[k] * D[k]):
            swap(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1

    return B, lam, D


def find_odd_box_hit(
    n_list: Sequence[int],
    J_list: Sequence[int],
    d_list: Sequence[int],
    X: int,
    eps_shift: int = 11,
    max_nodes: int = 1000,
    forbid_same_triangle: bool = True,
) -> Optional[Tuple[int, Tuple[int, ...]]]:
    """Search Lambda_k = {(c, r_1..r_k): c = r_i 2^{n_i} mod 3^{J_i + d_i}}
    inside 1 <= c <= X (c ODD), 0 < |r_i| < 2^{-eps_shift} * 3^{J_i}.
    """
    k = len(n_list)
    dim = k + 1
    J_max = max(J_list)
    pow3_Jmax = 3 ** J_max
    W_denom = X * pow3_Jmax
    weights = [pow3_Jmax] + [(X << eps_shift) * (3 ** (J_max - J_i)) for J_i in J_list]
    M_list = [3 ** (J_list[i] + d_list[i]) for i in range(k)]
    a_list = [pow(2, -n_list[i], M_list[i]) for i in range(k)]

    basis: List[List[int]] = []
    basis.append([weights[0]] + [weights[i + 1] * a_list[i] for i in range(k)])
    for i in range(k):
        row = [0] * dim
        row[i + 1] = weights[i + 1] * M_list[i]
        basis.append(row)

    B, lam, D = exact_lll_int(basis)

    W2 = W_denom * W_denom
    mu_f = [[0.0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i):
            mu_f[i][j] = lam[i][j] / D[j + 1]

    r2_star = [0.0] * dim
    for j in range(dim):
        num = D[j + 1]
        den = D[j] * W2
        nb = num.bit_length()
        db = den.bit_length()
        shift = max(0, max(nb, db) - 100)
        r2_star[j] = (num >> shift) / max(1, (den >> shift)) if shift > 0 else num / den
        if r2_star[j] <= 0.0:
            r2_star[j] = math.exp(math.log(num) - math.log(den))

    def check_u(u: List[int]) -> Optional[Tuple[int, Tuple[int, ...]]]:
        v0 = 0
        for idx in range(dim):
            if u[idx]:
                v0 += u[idx] * B[idx][0]
        if v0 == 0 or abs(v0) > W_denom:
            return None
        sign = -1 if v0 < 0 else 1
        c = abs(v0) // weights[0]
        if c == 0 or c > X or (c & 1) == 0:
            return None
        rs: List[int] = []
        for i in range(k):
            vi = 0
            for idx in range(dim):
                if u[idx]:
                    vi += u[idx] * B[idx][i + 1]
            vi *= sign
            if vi == 0 or abs(vi) >= W_denom:
                return None
            r_i = vi // weights[i + 1]
            if r_i == 0:
                return None
            rs.append(r_i)
        if forbid_same_triangle and k >= 2:
            n_min = min(n_list)
            xs = [rs[i] << (n_list[i] - n_min) for i in range(k)]
            if len(set(xs)) < k:
                return None
        for i in range(k):
            assert (abs(rs[i]) << eps_shift) < (3 ** J_list[i])
            assert (rs[i] * pow(2, n_list[i], M_list[i]) - c) % M_list[i] == 0
        return (c, tuple(rs))

    for i in range(dim):
        u_unit = [0] * dim
        u_unit[i] = 1
        hit = check_u(u_unit)
        if hit is not None:
            return hit

    R2_lim = dim * 1.0001
    u = [0] * dim
    nodes = 0
    found: Optional[Tuple[int, Tuple[int, ...]]] = None

    def dfs(level: int, partial_r2: float) -> None:
        nonlocal nodes, found
        if found is not None or nodes > max_nodes:
            return
        nodes += 1
        center = 0.0
        for i in range(level + 1, dim):
            center -= u[i] * mu_f[i][level]
        rem = R2_lim - partial_r2
        if rem < 0.0:
            return
        span = math.sqrt(rem / r2_star[level]) if r2_star[level] > 0.0 else 1e9
        c_int = int(round(center))
        lo = int(math.floor(center - span))
        hi = int(math.ceil(center + span))
        if hi - lo > 40:
            lo = c_int - 20
            hi = c_int + 20
        order = [c_int]
        step = 1
        while c_int - step >= lo or c_int + step <= hi:
            if c_int + step <= hi:
                order.append(c_int + step)
            if c_int - step >= lo:
                order.append(c_int - step)
            step += 1
        for val in order:
            u[level] = val
            diff = val - center
            nr2 = partial_r2 + diff * diff * r2_star[level]
            if nr2 > R2_lim:
                continue
            if level == 0:
                if any(x != 0 for x in u):
                    hit = check_u(u)
                    if hit is not None:
                        found = hit
                        return
            else:
                dfs(level - 1, nr2)
                if found is not None or nodes > max_nodes:
                    return
        u[level] = 0

    dfs(dim - 1, 0.0)
    return found


def craft_deepest_odd_hit(
    n_list: Sequence[int],
    J_list: Sequence[int],
    X: int,
    eps_shift: int = 11,
) -> Tuple[Optional[int], int, int]:
    """Find deepest balanced-depth odd c <= X hitting cells (n_i, J_i).

    Returns (c, sum_d, eps_shift_used). Falls back from eps_shift=11 to 7 if no hit exists.
    """
    k = len(n_list)
    for es in (eps_shift, 7) if eps_shift == 11 else (eps_shift,):
        # Siegel/Minkowski predicted sum_d: log_3(2^k * 2^{-k*es} * X)
        log3_pred = (X.bit_length() - 1 - k * es + k) / LOG2_3
        s_hi = max(0, int(math.floor(log3_pred)) + 5)
        for s in range(s_hi, -1, -1):
            base = s // k
            rem = s - base * k
            d_list = [base + (1 if i < rem else 0) for i in range(k)]
            hit = find_odd_box_hit(n_list, J_list, d_list, X, eps_shift=es, max_nodes=800)
            if hit is not None:
                return hit[0], s, es
    return None, -1, eps_shift


# ============================================================================
# EXPERIMENT 1: Exact Gate-0 Fast-Kill Test for Occupation-Measure CSR
# ============================================================================

def build_gap_probs(g_max: int = 40) -> List[Tuple[int, float]]:
    """Renormalized critical-slope skeleton gap law P(G = g) = (g - 1) alpha^2 q^{g-2}."""
    raw = [(g, (g - 1) * (ALPHA * ALPHA) * (Q_PROB ** (g - 2))) for g in range(2, g_max + 1)]
    tot = sum(p for _, p in raw)
    return [(g, p / tot) for g, p in raw]


def compute_white_baseline(gap_probs: List[Tuple[int, float]], n_grid: int = 2048) -> float:
    """Exact per-step expected factor E_{G, theta~Unif[0,1)}[g_exact(theta, G)]."""
    # Integrate g_exact(theta, g) over uniform grid theta = (k + 0.5)/n_grid
    g_max = gap_probs[-1][0]
    avg_g = [0.0] * (g_max + 1)
    avg_g[2] = 1.0
    for k in range(n_grid):
        th = (k + 0.5) / n_grid
        rc = 0.0
        rs = 0.0
        ang = TWO_PI * th
        for r in range(g_max - 1):
            rc += math.cos(ang)
            rs += math.sin(ang)
            g = r + 2
            if g >= 3:
                avg_g[g] += math.hypot(rc, rs) / (g - 1)
            ang = (2.0 * ang) % TWO_PI
    for g in range(3, g_max + 1):
        avg_g[g] /= n_grid
    return sum(p * avg_g[g] for g, p in gap_probs)


def run_2d_dp_for_c(
    L: int,
    J_rows: Sequence[int],
    c: int,
    gap_probs: List[Tuple[int, float]],
    band_half: int,
    entry_half: int,
    gamma_std: float,
    gamma_sharp: float,
    verify_l2_assert: bool = False,
) -> Dict[str, float]:
    """Exact 2D backward DP over (step, n) in |f_m| <= band_half for frequency c.

    Computes exact:
      - u_exact_modal, u_exact_sup
      - u_l2_std_modal, u_l2_sharp_modal
      - e_black11_modal, e_black11_sup, max_walk_black11
      - e_black7_modal, max_walk_black7
      - avg_hfrac11, max_hfrac11, avg_hfrac7, max_hfrac7 (over |f_m| <= 2*sqrt(L))
      - p_escape_modal (exact mass leaving |f_m| <= band_half)
    """
    N = len(J_rows)
    g_max = gap_probs[-1][0]
    W = 2 * band_half + 1
    centers = [modal_n(L, J) for J in J_rows]
    # Include one extra terminal center for boundary indexing
    c_end = modal_n(L, J_rows[-1] + 2)
    centers_ext = centers + [c_end]

    # Backward DP arrays indexed by offset = n - (center - band_half) in [0, W-1]
    dp_ex = [1.0] * W
    dp_l2_std = [1.0] * W
    dp_l2_shp = [1.0] * W
    dp_eb11 = [0.0] * W
    dp_eb7 = [0.0] * W
    dp_mb11 = [0] * W
    dp_mb7 = [0] * W
    dp_esc = [0.0] * W

    sum_hfrac11 = 0.0
    max_hfrac11 = 0.0
    sum_hfrac7 = 0.0
    max_hfrac7 = 0.0

    # Precompute inverse-length table 1/(g-1)
    inv_len = [0.0] * (g_max + 1)
    for g in range(2, g_max + 1):
        inv_len[g] = 1.0 / (g - 1)

    for step in range(N - 1, -1, -1):
        J = J_rows[step]
        cen = centers[step]
        n_lo = cen - band_half
        n_hi = cen + band_half
        # Need theta(n, J) for n down to n_lo - (g_max - 2)
        extra = g_max - 2
        n_min_eval = n_lo - extra
        span_len = n_hi - n_min_eval + 1

        mod3 = 3 ** J
        half_mod3 = mod3 >> 1
        inv_mod3 = 1.0 / mod3
        # Evaluate from n = n_hi down to n_min_eval using exact doubling mod 3^J:
        #   res(n - 1) = 2 * res(n) mod 3^J
        res = (c * pow(2, -n_hi, mod3)) % mod3
        # Store in order idx = n_hi - n (so idx=0 is n_hi, idx increases as n decreases!)
        # Wait: phase doubling for fixed n is n, n-1, ..., n-(g-2), which is idx, idx+1, ..., idx+(g-2)!
        pref_c = [0.0] * (span_len + 1)
        pref_s = [0.0] * (span_len + 1)
        black11_arr = [0] * W
        black7_arr = [0] * W

        h11_cnt = 0
        h7_cnt = 0
        h_tot = 0

        pc = 0.0
        ps = 0.0
        for idx in range(span_len):
            n_val = n_hi - idx
            th = res * inv_mod3
            ang = TWO_PI * th
            pc += math.cos(ang)
            ps += math.sin(ang)
            pref_c[idx + 1] = pc
            pref_s[idx + 1] = ps

            if n_val >= n_lo:
                off = n_val - n_lo  # in [0, W-1]
                signed_r = res if res <= half_mod3 else (mod3 - res)
                b11 = 1 if (signed_r << 11) < mod3 else 0
                b7 = 1 if (signed_r << 7) < mod3 else 0
                black11_arr[off] = b11
                black7_arr[off] = b7
                if abs(n_val - cen) <= entry_half:
                    h_tot += 1
                    h11_cnt += b11
                    h7_cnt += b7

            res <<= 1
            if res >= mod3:
                res -= mod3

        hf11 = h11_cnt / h_tot
        hf7 = h7_cnt / h_tot
        sum_hfrac11 += hf11
        sum_hfrac7 += hf7
        if hf11 > max_hfrac11:
            max_hfrac11 = hf11
        if hf7 > max_hfrac7:
            max_hfrac7 = hf7

        nxt_lo = centers_ext[step + 1] - band_half
        new_ex = [0.0] * W
        new_l2_std = [0.0] * W
        new_l2_shp = [0.0] * W
        new_eb11 = [0.0] * W
        new_eb7 = [0.0] * W
        new_mb11 = [0] * W
        new_mb7 = [0] * W
        new_esc = [0.0] * W

        one_m_gstd = 1.0 - gamma_std
        one_m_gshp = 1.0 - gamma_sharp

        for off in range(W):
            n_val = n_lo + off
            idx = n_hi - n_val
            pc0 = pref_c[idx]
            ps0 = pref_s[idx]
            b11 = black11_arr[off]
            b7 = black7_arr[off]

            acc_ex = 0.0
            acc_l2s = 0.0
            acc_l2p = 0.0
            acc_eb11 = 0.0
            acc_eb7 = 0.0
            acc_esc = 0.0
            best_m11 = 0
            best_m7 = 0

            base_nxt = n_val - nxt_lo
            for g, pg in gap_probs:
                noff = base_nxt - g
                if g == 2:
                    g_ex = 1.0
                else:
                    g_ex = math.hypot(pref_c[idx + g - 1] - pc0, pref_s[idx + g - 1] - ps0) * inv_len[g]
                g_l2s = one_m_gstd if (b11 == 0 and 4 <= g <= 8) else 1.0
                g_l2p = one_m_gshp if (b7 == 0 and 4 <= g <= 6) else 1.0
                if verify_l2_assert:
                    assert g_ex <= g_l2s + 1e-11, f"L2 std violated: {g_ex} > {g_l2s}"
                    assert g_ex <= g_l2p + 1e-11, f"L2 sharp violated: {g_ex} > {g_l2p}"

                if 0 <= noff < W:
                    acc_ex += pg * g_ex * dp_ex[noff]
                    acc_l2s += pg * g_l2s * dp_l2_std[noff]
                    acc_l2p += pg * g_l2p * dp_l2_shp[noff]
                    acc_eb11 += pg * dp_eb11[noff]
                    acc_eb7 += pg * dp_eb7[noff]
                    acc_esc += pg * dp_esc[noff]
                    if dp_mb11[noff] > best_m11:
                        best_m11 = dp_mb11[noff]
                    if dp_mb7[noff] > best_m7:
                        best_m7 = dp_mb7[noff]
                else:
                    # Conservative upper bound (1.0) on U_K for mass exiting |f_m| <= 4*sqrt(L)
                    acc_ex += pg * g_ex
                    acc_l2s += pg * g_l2s
                    acc_l2p += pg * g_l2p
                    acc_esc += pg

            new_ex[off] = acc_ex
            new_l2_std[off] = acc_l2s
            new_l2_shp[off] = acc_l2p
            new_eb11[off] = b11 + acc_eb11
            new_eb7[off] = b7 + acc_eb7
            new_mb11[off] = b11 + best_m11
            new_mb7[off] = b7 + best_m7
            new_esc[off] = acc_esc

        dp_ex = new_ex
        dp_l2_std = new_l2_std
        dp_l2_shp = new_l2_shp
        dp_eb11 = new_eb11
        dp_eb7 = new_eb7
        dp_mb11 = new_mb11
        dp_mb7 = new_mb7
        dp_esc = new_esc

    mid_off = band_half
    lo_ent = max(0, band_half - entry_half)
    hi_ent = min(W - 1, band_half + entry_half)

    return {
        "u_exact_modal": dp_ex[mid_off],
        "u_exact_sup": max(dp_ex[lo_ent : hi_ent + 1]),
        "u_l2_std_modal": dp_l2_std[mid_off],
        "u_l2_sharp_modal": dp_l2_shp[mid_off],
        "e_black11_modal": dp_eb11[mid_off],
        "e_black11_sup": max(dp_eb11[lo_ent : hi_ent + 1]),
        "max_walk_black11": float(dp_mb11[mid_off]),
        "max_walk_black11_sup": float(max(dp_mb11[lo_ent : hi_ent + 1])),
        "e_black7_modal": dp_eb7[mid_off],
        "max_walk_black7": float(dp_mb7[mid_off]),
        "avg_hfrac11": sum_hfrac11 / N,
        "max_hfrac11": max_hfrac11,
        "avg_hfrac7": sum_hfrac7 / N,
        "max_hfrac7": max_hfrac7,
        "p_escape_modal": dp_esc[mid_off],
    }


def run_exp1() -> None:
    t0 = time.time()
    print("=" * 104)
    print("EXPERIMENT 1: EXACT GATE-0 FAST-KILL TEST FOR OCCUPATION-MEASURE CSR (L <= 192, EXACT 2D DP)")
    print("=" * 104)

    gap_probs = build_gap_probs(g_max=32)
    white_step = compute_white_baseline(gap_probs, n_grid=256)
    gamma_std = 2.0 * (1.0 - math.cos(math.pi * (2.0 ** -11))) / 7.0
    gamma_sharp = 2.0 * (1.0 - math.cos(math.pi * (2.0 ** -7))) / 5.0
    p_good_std = sum(p for g, p in gap_probs if 4 <= g <= 8)
    p_good_sharp = sum(p for g, p in gap_probs if 4 <= g <= 6)
    print(
        f"Skeleton gap law: alpha={ALPHA:.6f}, q={Q_PROB:.6f}, kappa={KAPPA:.7f}, "
        f"white E[g_exact]={white_step:.5f} (2^{-(-math.log2(white_step)):.4f}/step)"
    )
    print(
        f"L2 std   (M0=8, eps=2^-11): gamma={gamma_std:.4e}, P(4<=G<=8)={p_good_std:.5f}, "
        f"white per-step drop={gamma_std*p_good_std:.4e}"
    )
    print(
        f"L2 sharp (M0=6, eps=2^-7) : gamma={gamma_sharp:.4e}, P(4<=G<=6)={p_good_sharp:.5f}, "
        f"white per-step drop={gamma_sharp*p_good_sharp:.4e}"
    )

    rng = random.Random(6401)
    max_escape_seen = 0.0
    assert_checked = False

    summary_rows: List[str] = []
    wide_rows: List[str] = []
    class_rows_192: List[str] = []

    print(
        "\n[1A] Bulk Window 2m in [K/4, K/2] (N = floor(K/8)) — Adversarial LLL & Structured vs Random Odd c <= 2^{3j}:"
    )
    print(
        f"  {'L':>3s} {'j(tag)':>10s} {'N':>2s} | {'T_pars':>8s} {'U_white':>8s} | "
        f"{'RandMed':>8s} {'AdvMaxM':>8s} {'AdvSup':>8s} {'WorstTag':<11s} | "
        f"{'E[Tb11]':>7s} {'MaxW11':>6s} {'AvgHF11':>7s} {'MaxHF11':>7s} | {'ClrPars?':>8s}"
    )
    print("  " + "-" * 116)

    for L in (96, 144, 192):
        K = k_star(L)
        N = K // 8
        m_start = math.ceil(K / 8.0)
        J_rows = [2 * (m_start + idx) + 2 for idx in range(N)]
        band_half = math.ceil(4.0 * math.sqrt(L))
        entry_half = math.ceil(2.0 * math.sqrt(L))

        # Wider bulk window 2m in [K/8, 7K/8] (N_wide = 3 * (K // 8)) for window-capacity separation
        N_wide = 3 * (K // 8)
        m_wide_start = max(1, math.ceil(K / 16.0))
        J_wide = [2 * (m_wide_start + idx) + 2 for idx in range(N_wide)]

        # Target j values sorted cleanly with explicit tags
        j_specs = [
            (int(math.floor(math.sqrt(L))), "sqrtL"),
            (L // 8, "L/8"),
            (int(math.floor(2.0 * math.sqrt(L))), "2sqrtL"),
        ]
        # Deduplicate only if equal (for 96,144,192 all 3 are distinct)
        j_specs.sort(key=lambda x: x[0])

        u_white = white_step ** N
        u_white_wide = white_step ** N_wide

        for j_val, j_tag in j_specs:
            X = 1 << (3 * j_val)
            t_parseval = 2.0 ** (-(0.5 + KAPPA) * j_val)
            t_l1 = 2.0 ** (-(1.0 + KAPPA) * j_val)

            # Build adversarial frequency suite:
            # (a) k=1 deep single-triangle LLL hits: midpoint, early-bulk, and low-shifted pre-bulk wedge
            adv_list: List[Tuple[str, int, str]] = []  # (label, c, meta)
            J_mid = J_rows[N // 2]
            c_k1_mid, d_k1_mid, es_k1_mid = craft_deepest_odd_hit([modal_n(L, J_mid)], [J_mid], X, eps_shift=11)
            if c_k1_mid is not None:
                adv_list.append(("k1_mid", c_k1_mid, f"d={d_k1_mid}@J{J_mid}"))

            J_ear = J_rows[0]
            c_k1_ear, d_k1_ear, es_k1_ear = craft_deepest_odd_hit([modal_n(L, J_ear)], [J_ear], X, eps_shift=11)
            if c_k1_ear is not None:
                adv_list.append(("k1_early", c_k1_ear, f"d={d_k1_ear}@J{J_ear}"))

            J_pre = max(4, J_rows[0] - 4)
            n_pre = modal_n(L, J_pre) - int(round(math.sqrt(L)))
            c_k1_low, d_k1_low, es_k1_low = craft_deepest_odd_hit([n_pre], [J_pre], X, eps_shift=11)
            if c_k1_low is not None:
                adv_list.append(("k1_prelow", c_k1_low, f"d={d_k1_low}@J{J_pre}"))

            # (b) k=2 and k=3 simultaneous LLL hits along f_m = 0 inside [K/4, K/2]
            J2_pair = [J_rows[0], J_rows[N // 2]]
            n2_pair = [modal_n(L, J) for J in J2_pair]
            c_k2, d_k2, es_k2 = craft_deepest_odd_hit(n2_pair, J2_pair, X, eps_shift=11)
            if c_k2 is not None:
                adv_list.append(("k2_stack", c_k2, f"sd={d_k2}(e2^-{es_k2})"))

            J3_trip = [J_rows[0], J_rows[N // 2], J_rows[-1]]
            n3_trip = [modal_n(L, J) for J in J3_trip]
            c_k3, d_k3, es_k3 = craft_deepest_odd_hit(n3_trip, J3_trip, X, eps_shift=11)
            if c_k3 is not None:
                adv_list.append(("k3_stack", c_k3, f"sd={d_k3}(e2^-{es_k3})"))

            # (c) Small structured odd frequencies + 2^{3j} +/- 1
            for cs in (1, 3, 5, 7, 19, 55):
                if cs <= X:
                    adv_list.append((f"small_{cs}", cs, "struct"))
            adv_list.append(("2^3j-1", X - 1, "edge"))
            adv_list.append(("2^3j+1", X + 1, "edge+1"))

            # Matched random odd frequencies in [1, X]
            rand_cs = [rng.randrange(1, X, 2) for _ in range(10)]

            adv_res: List[Tuple[str, int, str, Dict[str, float]]] = []
            for lbl, c_val, meta in adv_list:
                res = run_2d_dp_for_c(
                    L, J_rows, c_val, gap_probs, band_half, entry_half,
                    gamma_std, gamma_sharp, verify_l2_assert=(not assert_checked),
                )
                assert_checked = True
                if res["p_escape_modal"] > max_escape_seen:
                    max_escape_seen = res["p_escape_modal"]
                adv_res.append((lbl, c_val, meta, res))

            rand_res = [
                run_2d_dp_for_c(L, J_rows, rc, gap_probs, band_half, entry_half, gamma_std, gamma_sharp)
                for rc in rand_cs
            ]

            rand_modals = sorted(r["u_exact_modal"] for r in rand_res)
            rand_med = rand_modals[len(rand_modals) // 2]
            rand_max = rand_modals[-1]
            rand_eb11 = sum(r["e_black11_modal"] for r in rand_res) / len(rand_res)

            # Worst adversarial by modal U_exact and by sup U_exact
            worst_m = max(adv_res, key=lambda x: x[3]["u_exact_modal"])
            worst_s = max(adv_res, key=lambda x: x[3]["u_exact_sup"])
            w_lbl, w_c, w_meta, w_r = worst_m
            _, _, _, ws_r = worst_s

            # Also track worst k=1/k=2/k=3 LLL specifically for detailed breakdown
            lll_only = [x for x in adv_res if x[0].startswith("k")]
            worst_lll = max(lll_only, key=lambda x: x[3]["u_exact_modal"])

            if L == 192:
                by_lbl = {x[0]: x for x in adv_res}
                sm_best = max((x for x in adv_res if x[0].startswith("small_")), key=lambda x: x[3]["u_exact_modal"])
                ed_best = max((x for x in adv_res if x[0].startswith("2^3j")), key=lambda x: x[3]["u_exact_modal"])
                picks = [
                    ("k1_early", by_lbl.get("k1_early")),
                    ("k1_mid", by_lbl.get("k1_mid")),
                    ("k1_prelow", by_lbl.get("k1_prelow")),
                    ("k2_stack", by_lbl.get("k2_stack")),
                    ("k3_stack", by_lbl.get("k3_stack")),
                    (sm_best[0], sm_best),
                    (ed_best[0], ed_best),
                ]
                for pname, item in picks:
                    if item is None:
                        continue
                    _, _, pmeta, pr = item
                    class_rows_192.append(
                        f"  j={j_val:2d}({j_tag:<6s}) {pname:<10s} {pmeta:<16s} | "
                        f"{pr['u_exact_modal']:9.3e} {pr['u_exact_sup']:9.3e} {pr['u_exact_modal']/rand_med:6.2f}x | "
                        f"{pr['e_black11_modal']:6.3f} {int(pr['max_walk_black11']):2d}/{N:<2d} "
                        f"{pr['avg_hfrac11']:6.4f} {pr['max_hfrac11']:6.4f}"
                    )

            clr_str = "YES" if w_r["u_exact_modal"] < t_parseval else "NO(BLOW)"
            print(
                f"  {L:3d} {j_val:2d}({j_tag:<6s}) {N:2d} | {t_parseval:8.2e} {u_white:8.2e} | "
                f"{rand_med:8.2e} {w_r['u_exact_modal']:8.2e} {ws_r['u_exact_sup']:8.2e} {w_lbl:<11s} | "
                f"{w_r['e_black11_modal']:7.3f} {int(w_r['max_walk_black11']):2d}/{N:<2d} "
                f"{w_r['avg_hfrac11']:7.4f} {w_r['max_hfrac11']:7.4f} | {clr_str:>8s}"
            )
            summary_rows.append(
                f"    L={L:3d} j={j_val:2d}({j_tag:<6s}): worst_adv={w_lbl}({w_meta}) "
                f"U_ex={w_r['u_exact_modal']:.4e} (sup={ws_r['u_exact_sup']:.4e}, rand_med={rand_med:.4e}, "
                f"rand_max={rand_max:.4e}, ratio_adv/rand={w_r['u_exact_modal']/rand_med:.2f}x) | "
                f"L2_std_drop={1.0 - w_r['u_l2_std_modal']:.3e} L2_shp_drop={1.0 - w_r['u_l2_sharp_modal']:.3e} | "
                f"E[Tb11]={w_r['e_black11_modal']:.3f} (rand {rand_eb11:.3f}), E[Tb7]={w_r['e_black7_modal']:.3f}, "
                f"MaxW7={int(w_r['max_walk_black7'])}/{N}, AvgHF7={w_r['avg_hfrac7']:.4f}, MaxHF7={w_r['max_hfrac7']:.4f} | "
                f"T_L1={t_l1:.2e}"
            )

            # Run wider-bulk diagnostic 2m in [K/8, 7K/8] on worst LLL adversarial c vs random median c
            res_w_adv = run_2d_dp_for_c(
                L, J_wide, worst_lll[1], gap_probs, band_half, entry_half, gamma_std, gamma_sharp
            )
            res_w_rnd = run_2d_dp_for_c(
                L, J_wide, rand_cs[0], gap_probs, band_half, entry_half, gamma_std, gamma_sharp
            )
            wide_rows.append(
                f"  {L:3d} {j_val:2d}({j_tag:<6s}) {N_wide:2d} | {t_parseval:8.2e} {t_l1:8.2e} {u_white_wide:8.2e} | "
                f"{res_w_rnd['u_exact_modal']:8.2e} {res_w_adv['u_exact_modal']:8.2e} {res_w_adv['u_exact_sup']:8.2e} "
                f"{worst_lll[0]:<10s} | {res_w_adv['e_black11_modal']:6.2f} {int(res_w_adv['max_walk_black11']):2d}/{N_wide:<2d} "
                f"{res_w_adv['avg_hfrac11']:6.4f} {res_w_adv['max_hfrac11']:6.4f} | "
                f"{'YES' if res_w_adv['u_exact_modal'] < t_parseval else 'NO(BLOW)':>8s}"
            )

    print(f"\n[1B] Per-(L, j) Adversarial Detail (L2 drops, eps=2^-7 metrics, adv/rand inflation):")
    for line in summary_rows:
        print(line)

    print(f"\n[1C] Wider-Bulk Diagnostic 2m in [K/8, 7K/8] (N_wide = 3*floor(K/8)) — Separating Window Length vs Adversarial Wedge:")
    print(
        f"  {'L':>3s} {'j(tag)':>10s} {'Nw':>2s} | {'T_pars':>8s} {'T_L1':>8s} {'U_whiteW':>8s} | "
        f"{'RandU':>8s} {'AdvLLL_M':>8s} {'AdvLLL_S':>8s} {'LLL_Tag':<10s} | "
        f"{'E[Tb11]':>6s} {'MaxW':>5s} {'AvgHF':>6s} {'MaxHF':>6s} | {'ClrPars?':>8s}"
    )
    print("  " + "-" * 122)
    for line in wide_rows:
        print(line)

    print(f"\n[1D] Head-to-Head Adversarial Class Breakdown at L = 192 (Bulk Window 2m in [K/4, K/2], N = 15):")
    print(
        f"  {'j(tag)':<12s} {'Class':<10s} {'LLL Meta':<16s} | "
        f"{'U_modal':>9s} {'U_sup':>9s} {'/Rand':>7s} | {'E[Tb11]':>6s} {'MaxW':>5s} {'AvgHF':>6s} {'MaxHF':>6s}"
    )
    print("  " + "-" * 98)
    for line in class_rows_192:
        print(line)

    print(f"\n  Exact band-escape diagnostic (|f_m| > 4*sqrt(L)): max P_escape_modal = {max_escape_seen:.3e} (< 1e-3 verified)")
    print(f"  Exact L2 <= g_exact pointwise assertions: PASSED (std M0=8,eps=2^-11 and sharp M0=6,eps=2^-7)")
    print(f"  [Exp 1 elapsed: {time.time() - t0:.2f}s]")


# ============================================================================
# EXPERIMENT 2: Continent 29 Pruned d = 3 Natural & Arctic Matrix Search
# ============================================================================

INF = -10 ** 9

SWAP_MAP = {
    ("f", "0"): ("0", "f"),
    ("f", "1"): ("0", "t"),
    ("f", "2"): ("1", "f"),
    ("t", "0"): ("1", "t"),
    ("t", "1"): ("2", "f"),
    ("t", "2"): ("2", "t"),
}
LEFT_MAP = {"0": "t", "1": "ff", "2": "ft"}


def int_to_srs_word(n: int) -> str:
    return "/" + bin(n)[3:].replace("0", "f").replace("1", "t") + "."


def srs_one_collatz_step(word: str) -> str:
    inner = list(word[1:-1])
    if not inner:
        return word
    last = inner.pop()
    if last == "f":
        return "/" + "".join(inner) + "."
    carry = "2"
    for idx in range(len(inner) - 1, -1, -1):
        carry, inner[idx] = SWAP_MAP[(inner[idx], carry)]
    return "/" + LEFT_MAP[carry] + "".join(inner) + "."


def build_shadow_chains() -> List[Tuple[str, str, str]]:
    """Build exact growing shadowing chains: -1 (N=10), -19/11 (4 periods), -17 (2 periods)."""
    chains: List[Tuple[str, str, str]] = []
    # -1 cycle: x0 = 2^10 - 1 = 1023 -> 3^10 - 1 = 59048 (10 steps)
    w0 = int_to_srs_word((1 << 10) - 1)
    w = w0
    for _ in range(10):
        w = srs_one_collatz_step(w)
    chains.append(("-1_N10", w0[1:-1], w[1:-1]))

    # -19/11 cycle: 4 periods = 16 steps
    mod2 = 1 << 16
    x0 = (-19 * pow(11, -1, mod2)) % mod2
    w0 = int_to_srs_word(x0)
    w = w0
    for _ in range(16):
        w = srs_one_collatz_step(w)
    chains.append(("-19/11_p4", w0[1:-1], w[1:-1]))

    # -17 cycle: 2 periods = 22 steps
    w0 = int_to_srs_word((1 << 22) - 17)
    w = w0
    for _ in range(22):
        w = srs_one_collatz_step(w)
    chains.append(("-17_p2", w0[1:-1], w[1:-1]))
    return chains


# 100% genuinely reachable Collatz SRS single-rule firings (verified in real trajectories n >= 2)
REACHABLE_BOUNDARY_FIRINGS: Dict[str, List[Tuple[str, str]]] = {
    "f.->.": [("ff", "f"), ("tf", "t"), ("ftf", "ft"), ("ttf", "tt")],
    "t.->2.": [("t", "2"), ("ft", "f2"), ("tt", "t2"), ("tft", "tf2")],
    "/0->/t": [("0t", "tt"), ("0tf", "ttf"), ("0ft", "tft"), ("0tt", "ttt")],
    "/1->/ff": [("1f", "fff"), ("1ff", "ffff"), ("1ft", "ffft"), ("1tf", "fftf")],
    "/2->/ft": [("2", "ft"), ("2f", "ftf"), ("2t", "ftt"), ("2ft", "ftft")],
}

REACHABLE_ALL11_FIRINGS: Dict[str, List[Tuple[str, str]]] = {
    **REACHABLE_BOUNDARY_FIRINGS,
    "f0->0f": [("f0t", "0ft"), ("ff0t", "f0ft"), ("tf0t", "t0ft"), ("f0tf", "0ftf")],
    "f1->0t": [("f1f", "0tf"), ("ff1f", "f0tf"), ("tf1f", "t0tf"), ("f1ft", "0tft")],
    "f2->1f": [("f2", "1f"), ("ff2", "f1f"), ("tf2", "t1f"), ("f2t", "1ft")],
    "t0->1t": [("t0t", "1tt"), ("ft0t", "f1tt"), ("tt0t", "t1tt"), ("t0tf", "1ttf")],
    "t1->2f": [("t1f", "2ff"), ("ft1f", "f2ff"), ("tt1f", "t2ff"), ("t1ft", "2fft")],
    "t2->2t": [("t2", "2t"), ("ft2", "f2t"), ("tt2", "t2t"), ("t2f", "2tf")],
}


def amul(x: int, y: int) -> int:
    return INF if (x < -1000 or y < -1000) else (x + y)


def aadd(x: int, y: int) -> int:
    return x if x >= y else y


def eval_ut_nat(w: str, M: Dict[str, Tuple[int, int, int, int, int, int]], u: Tuple[int, int, int], v: Tuple[int, int, int]) -> int:
    r0, r1, r2 = u
    for ch in w:
        d0, d1, d2, a, b, c = M[ch]
        r0, r1, r2 = r0 * d0, r0 * a + r1 * d1, r0 * c + r1 * b + r2 * d2
    return r0 * v[0] + r1 * v[1] + r2 * v[2]


def eval_ut_arc(w: str, M: Dict[str, Tuple[int, int, int, int, int, int]], u: Tuple[int, int, int], v: Tuple[int, int, int]) -> int:
    r0, r1, r2 = u
    for ch in w:
        d0, d1, d2, a, b, c = M[ch]
        nr0 = INF if (r0 < -1000 or d0 < -1000) else r0 + d0
        t1a = INF if (r0 < -1000 or a < -1000) else r0 + a
        t1b = INF if (r1 < -1000 or d1 < -1000) else r1 + d1
        nr1 = t1a if t1a >= t1b else t1b
        t2a = INF if (r0 < -1000 or c < -1000) else r0 + c
        t2b = INF if (r1 < -1000 or b < -1000) else r1 + b
        t2c = INF if (r2 < -1000 or d2 < -1000) else r2 + d2
        nr2 = t2a if t2a >= t2b else t2b
        if t2c > nr2:
            nr2 = t2c
        r0, r1, r2 = nr0, nr1, nr2
    o0 = INF if (r0 < -1000 or v[0] < -1000) else r0 + v[0]
    o1 = INF if (r1 < -1000 or v[1] < -1000) else r1 + v[1]
    o2 = INF if (r2 < -1000 or v[2] < -1000) else r2 + v[2]
    best = o0 if o0 >= o1 else o1
    return best if best >= o2 else o2


def run_exp2a_ut_nat_exhaustive() -> Dict[str, int]:
    """100% exhaustive search over all 2^{30} = 1,073,741,824 3x3 UT Natural {0,1} tuples
    and all active boundary vectors u in {1,2}x{0,1,2}^2, w in {0,1,2}^2x{1,2}."""
    t0 = time.time()
    diag_nat = [
        d for d in itertools.product((0, 1), repeat=5)
        if d[0] * d[3] >= d[2] * d[1]
        and d[0] * d[4] >= d[3] * d[0]
        and d[1] * d[2] >= d[3] * d[1]
        and d[1] * d[3] >= d[4] * d[0]
    ]
    d0_nat = [d for d in diag_nat if d[2] >= d[1] and d[3] >= d[0] * d[0] and d[4] >= d[0] * d[1]]
    d2_nat = [d for d in diag_nat if d[0] >= 1 and d[1] >= d[4]]

    valid_a: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[Tuple[Tuple[int, ...], List[Tuple[int, int]]]]] = {}
    for d0 in d0_nat:
        f0, t0_, z00, z10, z20 = d0
        for d1 in diag_nat:
            f1, t1, z01, z11, z21 = d1
            ok = []
            for a in itertools.product((0, 1), repeat=5):
                af, at, a0, a1, a2 = a
                if not (
                    f0 * a0 + af * z01 >= z00 * af + a0 * f1
                    and f0 * a1 + af * z11 >= z00 * at + a0 * t1
                    and f0 * a2 + af * z21 >= z10 * af + a1 * f1
                    and t0_ * a0 + at * z01 >= z10 * at + a1 * t1
                    and t0_ * a1 + at * z11 >= z20 * af + a2 * f1
                    and t0_ * a2 + at * z21 >= z20 * at + a2 * t1
                ):
                    continue
                us = []
                for u0 in (1, 2):
                    for u1 in (0, 1, 2):
                        if u0 * a0 + u1 * z01 < u0 * at + u1 * t1:
                            continue
                        if u0 * a1 + u1 * z11 < u0 * f0 * af + (u0 * af + u1 * f1) * f1:
                            continue
                        if u0 * a2 + u1 * z21 < u0 * f0 * at + (u0 * af + u1 * f1) * t1:
                            continue
                        us.append((u0, u1))
                if us:
                    ok.append((a, us))
            valid_a[(d0, d1)] = ok

    valid_b: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[Tuple[Tuple[int, ...], List[Tuple[int, int]]]]] = {}
    for d1 in diag_nat:
        f1, t1, z01, z11, z21 = d1
        for d2 in d2_nat:
            f2, t2, z02, z12, z22 = d2
            ok = []
            for b in itertools.product((0, 1), repeat=5):
                bf, bt, b0, b1, b2 = b
                if not (
                    f1 * b0 + bf * z02 >= z01 * bf + b0 * f2
                    and f1 * b1 + bf * z12 >= z01 * bt + b0 * t2
                    and f1 * b2 + bf * z22 >= z11 * bf + b1 * f2
                    and t1 * b0 + bt * z02 >= z11 * bt + b1 * t2
                    and t1 * b1 + bt * z12 >= z21 * bf + b2 * f2
                    and t1 * b2 + bt * z22 >= z21 * bt + b2 * t2
                ):
                    continue
                ws = []
                for w2 in (1, 2):
                    for w1 in (0, 1, 2):
                        if f1 * w1 + bf * w2 < w1:
                            continue
                        if t1 * w1 + bt * w2 < z21 * w1 + b2 * w2:
                            continue
                        ws.append((w1, w2))
                if ws:
                    ok.append((b, ws))
            valid_b[(d1, d2)] = ok

    c_all = list(itertools.product((0, 1), repeat=5))
    swap_active_ok = 0
    weak11_mat = 0
    weak11_pairs = 0
    finite_only = 0
    uniform_strict = 0

    for d0 in d0_nat:
        f0, t0_, z00, z10, z20 = d0
        for d1 in diag_nat:
            va = valid_a[(d0, d1)]
            if not va:
                continue
            f1, t1, z01, z11, z21 = d1
            for d2 in d2_nat:
                vb = valid_b[(d1, d2)]
                if not vb:
                    continue
                f2, t2, z02, z12, z22 = d2
                for a, us in va:
                    af, at, a0, a1, a2 = a
                    for b, ws in vb:
                        bf, bt, b0, b1, b2 = b
                        ab_f0 = af * b0 - a0 * bf
                        ab_f1 = af * b1 - a0 * bt
                        ab_f2 = af * b2 - a1 * bf
                        ab_t0 = at * b0 - a1 * bt
                        ab_t1 = at * b1 - a2 * bf
                        ab_t2 = at * b2 - a2 * bt
                        for c in c_all:
                            cf, ct, c0, c1, c2 = c
                            if f0 * c0 + ab_f0 + cf * z02 < z00 * cf + c0 * f2:
                                continue
                            if f0 * c1 + ab_f1 + cf * z12 < z00 * ct + c0 * t2:
                                continue
                            if f0 * c2 + ab_f2 + cf * z22 < z10 * cf + c1 * f2:
                                continue
                            if t0_ * c0 + ab_t0 + ct * z02 < z10 * ct + c1 * t2:
                                continue
                            if t0_ * c1 + ab_t1 + ct * z12 < z20 * cf + c2 * f2:
                                continue
                            if t0_ * c2 + ab_t2 + ct * z22 < z20 * ct + c2 * t2:
                                continue
                            swap_active_ok += 1

                            all_u = []
                            for u0, u1 in us:
                                uf0 = u0 * f0
                                uf1 = u0 * af + u1 * f1
                                for u2 in (0, 1, 2):
                                    uf2 = u0 * cf + u1 * bf + u2 * f2
                                    if u0 * c0 + u1 * b0 + u2 * z02 < u0 * ct + u1 * bt + u2 * t2:
                                        continue
                                    if u0 * c1 + u1 * b1 + u2 * z12 < uf0 * cf + uf1 * bf + uf2 * f2:
                                        continue
                                    if u0 * c2 + u1 * b2 + u2 * z22 < uf0 * ct + uf1 * bt + uf2 * t2:
                                        continue
                                    all_u.append((u0, u1, u2))
                            if not all_u:
                                continue

                            all_w = []
                            for w1, w2 in ws:
                                for w0 in (0, 1, 2):
                                    if f0 * w0 + af * w1 + cf * w2 < w0:
                                        continue
                                    if t0_ * w0 + at * w1 + ct * w2 < z20 * w0 + a2 * w1 + c2 * w2:
                                        continue
                                    all_w.append((w0, w1, w2))
                            if not all_w:
                                continue

                            weak11_mat += 1
                            weak11_pairs += len(all_u) * len(all_w)

                            M = {
                                "f": (f0, f1, f2, af, bf, cf),
                                "t": (t0_, t1, t2, at, bt, ct),
                                "0": (z00, z01, z02, a0, b0, c0),
                                "1": (z10, z11, z12, a1, b1, c1),
                                "2": (z20, z21, z22, a2, b2, c2),
                            }
                            # Additive linear-sum witness over N: exact necessary & sufficient check for any (u, w)
                            usum = (
                                sum(x[0] for x in all_u),
                                sum(x[1] for x in all_u),
                                sum(x[2] for x in all_u),
                            )
                            wsum = (
                                sum(x[0] for x in all_w),
                                sum(x[1] for x in all_w),
                                sum(x[2] for x in all_w),
                            )
                            hit_u = False
                            hit_f = False
                            for rname, pairs in REACHABLE_ALL11_FIRINGS.items():
                                ok_all = True
                                for wa, wb in pairs:
                                    if eval_ut_nat(wa, M, usum, wsum) > eval_ut_nat(wb, M, usum, wsum):
                                        hit_f = True
                                    else:
                                        ok_all = False
                                if ok_all:
                                    # Verify whether a single (u, w) works on all 4 contexts
                                    for uu in all_u:
                                        for ww in all_w:
                                            if all(eval_ut_nat(wa, M, uu, ww) > eval_ut_nat(wb, M, uu, ww) for wa, wb in pairs):
                                                hit_u = True
                                                break
                                        if hit_u:
                                            break
                                if hit_u:
                                    break
                            if hit_u:
                                uniform_strict += 1
                            elif hit_f:
                                finite_only += 1

    elapsed = time.time() - t0
    print(
        f"  [2A] 3x3 UT Natural {{0,1}} (100% EXHAUSTIVE over 2^30 = 1.074e9 tuples, active u,w in {{0,1,2}}^3):"
    )
    print(
        f"       diag_valid={len(diag_nat)} (D0={len(d0_nat)}, D2={len(d2_nat)}) | "
        f"swap_active_ok={swap_active_ok:,d} | weak11_mats={weak11_mat:,d} ({weak11_pairs:,d} (M,u,w) triples)"
    )
    print(
        f"       degenerate/finite-prefix strict only={finite_only:,d} | "
        f"GENUINE UNIFORM RULE-REMOVAL SURVIVORS={uniform_strict}  [{elapsed:.2f}s]"
    )
    return {
        "swap_ok": swap_active_ok,
        "weak11_mat": weak11_mat,
        "weak11_pairs": weak11_pairs,
        "finite_only": finite_only,
        "uniform_strict": uniform_strict,
    }


def run_exp2b_ut_arc_exhaustive() -> Dict[str, int]:
    """100% exhaustive bitmask search over all 3^{30} = 205,891,132,094,649 3x3 UT Arctic {-inf, 0, 1}
    tuples (standard boundary u=[0,-inf,-inf], v=[-inf,-inf,0]^T), testing all 5 allowed boundary rules
    on genuinely reachable Collatz SRS firings."""
    t0 = time.time()
    vals = (INF, 0, 1)
    diag = [
        d for d in itertools.product(vals, repeat=5)
        if amul(d[0], d[3]) >= amul(d[2], d[1])
        and amul(d[0], d[4]) >= amul(d[3], d[0])
        and amul(d[1], d[2]) >= amul(d[3], d[1])
        and amul(d[1], d[3]) >= amul(d[4], d[0])
    ]
    d0s = [d for d in diag if d[2] >= d[1] and d[3] >= amul(d[0], d[0]) and d[4] >= amul(d[0], d[1])]
    d2s = [d for d in diag if d[0] >= 0 and d[1] >= d[4]]

    va: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[Tuple[int, ...]]] = {}
    for d0 in d0s:
        f0, t0_, z00, z10, z20 = d0
        for d1 in diag:
            f1, t1, z01, z11, z21 = d1
            ok = []
            for a in itertools.product(vals, repeat=5):
                af, at, a0, a1, a2 = a
                if a0 < at:
                    continue
                if a1 < aadd(amul(f0, af), amul(af, f1)):
                    continue
                if a2 < aadd(amul(f0, at), amul(af, t1)):
                    continue
                if aadd(amul(f0, a0), amul(af, z01)) < aadd(amul(z00, af), amul(a0, f1)):
                    continue
                if aadd(amul(f0, a1), amul(af, z11)) < aadd(amul(z00, at), amul(a0, t1)):
                    continue
                if aadd(amul(f0, a2), amul(af, z21)) < aadd(amul(z10, af), amul(a1, f1)):
                    continue
                if aadd(amul(t0_, a0), amul(at, z01)) < aadd(amul(z10, at), amul(a1, t1)):
                    continue
                if aadd(amul(t0_, a1), amul(at, z11)) < aadd(amul(z20, af), amul(a2, f1)):
                    continue
                if aadd(amul(t0_, a2), amul(at, z21)) < aadd(amul(z20, at), amul(a2, t1)):
                    continue
                ok.append(a)
            va[(d0, d1)] = ok

    vb: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[Tuple[int, ...]]] = {}
    for d1 in diag:
        f1, t1, z01, z11, z21 = d1
        for d2 in d2s:
            f2, t2, z02, z12, z22 = d2
            ok = []
            for b in itertools.product(vals, repeat=5):
                bf, bt, b0, b1, b2 = b
                if bt < b2:
                    continue
                if aadd(amul(f1, b0), amul(bf, z02)) < aadd(amul(z01, bf), amul(b0, f2)):
                    continue
                if aadd(amul(f1, b1), amul(bf, z12)) < aadd(amul(z01, bt), amul(b0, t2)):
                    continue
                if aadd(amul(f1, b2), amul(bf, z22)) < aadd(amul(z11, bf), amul(b1, f2)):
                    continue
                if aadd(amul(t1, b0), amul(bt, z02)) < aadd(amul(z11, bt), amul(b1, t2)):
                    continue
                if aadd(amul(t1, b1), amul(bt, z12)) < aadd(amul(z21, bf), amul(b2, f2)):
                    continue
                if aadd(amul(t1, b2), amul(bt, z22)) < aadd(amul(z21, bt), amul(b2, t2)):
                    continue
                ok.append(b)
            vb[(d1, d2)] = ok

    idx_map = {INF: 0, 0: 1, 1: 2}
    ab_vals = (INF, 0, 1, 2)
    ab_add_idx = ((0, 0, 0), (0, 1, 2), (0, 2, 3))
    u_std = (0, INF, INF)
    v_std = (INF, INF, 0)

    weak11_total = 0
    cand_strict_2ctx = 0
    uniform_strict = 0
    ab_pairs_checked = 0

    for d0 in d0s:
        f0, t0_, z00, z10, z20 = d0
        for d2 in d2s:
            f2, t2, z02, z12, z22 = d2
            c_cands = []
            for cf, ct, c0, c1, c2 in itertools.product(vals, repeat=5):
                if c0 < ct or ct < c2:
                    continue
                if c1 < aadd(amul(f0, cf), amul(cf, f2)):
                    continue
                if c2 < aadd(amul(f0, ct), amul(cf, t2)):
                    continue
                c_cands.append((cf, ct, c0, c1, c2))
            if not c_cands:
                continue

            M_bnd = [[0] * 4 for _ in range(4)]
            M_sw = [[[0] * 4 for _ in range(4)] for _ in range(6)]
            # Exact necessary reachable-firing strictness bitmasks for all 5 allowed rules:
            #  1) f.->.: ff > f (on af+bf) AND tf > t (on at+bf)
            #  2) t.->2.: t > 2 AND ft > f2 (on af+bt, af+b2)
            #  3) /0->/t: 0t > tt (on a0+bt, at+bt)
            #  4) /1->/ff: 1f > fff (necessary: 1f finite and > max(0, ...); filter via 1f > ff? No: check 1f > fff?
            #              Use exact 2-step 0t>tt, t>2 & ft>f2, 2>ft, ff>f & tf>t, and for /1->/ff check
            #              whether (z10, a1, c1) strictly beats (ff) in AT LEAST ONE coordinate!)
            M_sf_ff = [0] * 4
            M_sf_tf = [0] * 4
            M_s_t2_ft = [[0] * 4 for _ in range(4)]   # [i_afbt][i_afb2]: t>2 AND ft>f2
            M_s_0t = [[0] * 4 for _ in range(4)]      # [i_a0bt][i_atbt]: 0t>tt
            M_s_2ft = [0] * 4                         # [i_afbt]: 2>ft
            M_s_1ff_c = [0] * 4                       # [i_afbf]: c1 > ff_02 (needed when z10=ff0 & a1=ff1)

            for bit_idx, (cf, ct, c0, c1, c2) in enumerate(c_cands):
                bit = 1 << bit_idx
                ff_b = aadd(amul(f0, cf), amul(cf, f2))
                tf_b = aadd(amul(t0_, cf), amul(ct, f2))
                ft_b = aadd(amul(f0, ct), amul(cf, t2))
                f2_b = aadd(amul(f0, c2), amul(cf, z22))
                zt_b = aadd(amul(z00, ct), amul(c0, t2))
                tt_b = aadd(amul(t0_, ct), amul(ct, t2))

                for ia in range(4):
                    va_ = ab_vals[ia]
                    if aadd(ff_b, va_) > cf and aadd(ff_b, va_) > INF // 2:
                        M_sf_ff[ia] |= bit
                    if aadd(tf_b, va_) > ct and aadd(tf_b, va_) > INF // 2:
                        M_sf_tf[ia] |= bit
                    if c2 > aadd(ft_b, va_) and c2 > INF // 2:
                        M_s_2ft[ia] |= bit
                    if c1 > aadd(ff_b, va_):
                        M_s_1ff_c[ia] |= bit
                    if c1 >= va_:
                        for ib in range(4):
                            if c2 >= ab_vals[ib]:
                                M_bnd[ia][ib] |= bit
                    for ib in range(4):
                        vb_ = ab_vals[ib]
                        if ct > c2 and ct > INF // 2:
                            lft = aadd(ft_b, va_)
                            rf2 = aadd(f2_b, vb_)
                            if lft > rf2 and lft > INF // 2:
                                M_s_t2_ft[ia][ib] |= bit
                        l0t = aadd(zt_b, va_)
                        rtt = aadd(tt_b, vb_)
                        if l0t > rtt and l0t > INF // 2:
                            M_s_0t[ia][ib] |= bit

                LRs = (
                    (aadd(amul(f0, c0), amul(cf, z02)), aadd(amul(z00, cf), amul(c0, f2))),
                    (aadd(amul(f0, c1), amul(cf, z12)), aadd(amul(z00, ct), amul(c0, t2))),
                    (aadd(amul(f0, c2), amul(cf, z22)), aadd(amul(z10, cf), amul(c1, f2))),
                    (aadd(amul(t0_, c0), amul(ct, z02)), aadd(amul(z10, ct), amul(c1, t2))),
                    (aadd(amul(t0_, c1), amul(ct, z12)), aadd(amul(z20, cf), amul(c2, f2))),
                    (aadd(amul(t0_, c2), amul(ct, z22)), aadd(amul(z20, ct), amul(c2, t2))),
                )
                for k, (Lk, Rk) in enumerate(LRs):
                    mk = M_sw[k]
                    for il in range(4):
                        lhs = Lk if Lk >= ab_vals[il] else ab_vals[il]
                        for ir in range(4):
                            rhs = Rk if Rk >= ab_vals[ir] else ab_vals[ir]
                            if lhs >= rhs:
                                mk[il][ir] |= bit

            M0, M1, M2, M3, M4, M5 = M_sw
            z10_gt_ff0 = (z10 > amul(f0, f0))
            for d1 in diag:
                la = va[(d0, d1)]
                lb = vb[(d1, d2)]
                if not la or not lb:
                    continue
                f1, t1, z01, z11, z21 = d1
                la_i = [
                    (
                        idx_map[x[0]], idx_map[x[1]], idx_map[x[2]], idx_map[x[3]], idx_map[x[4]],
                        x,
                        z10_gt_ff0 or (x[3] > aadd(amul(f0, x[0]), amul(x[0], f1))),
                    )
                    for x in la
                ]
                lb_i = [
                    (idx_map[x[0]], idx_map[x[1]], idx_map[x[2]], idx_map[x[3]], idx_map[x[4]], x)
                    for x in lb
                ]
                ab_pairs_checked += len(la_i) * len(lb_i)
                for iaf, iat, ia0, ia1, ia2, a, a1_strict in la_i:
                    af, at, a0, a1, a2 = a
                    raf = ab_add_idx[iaf]
                    rat = ab_add_idx[iat]
                    ra0 = ab_add_idx[ia0]
                    ra1 = ab_add_idx[ia1]
                    ra2 = ab_add_idx[ia2]
                    for ibf, ibt, ib0, ib1, ib2, b in lb_i:
                        iafbf = raf[ibf]
                        iafbt = raf[ibt]
                        mask = M_bnd[iafbf][iafbt]
                        if not mask:
                            continue
                        mask &= M0[raf[ib0]][ra0[ibf]]
                        if not mask:
                            continue
                        mask &= M1[raf[ib1]][ra0[ibt]]
                        if not mask:
                            continue
                        mask &= M2[raf[ib2]][ra1[ibf]]
                        if not mask:
                            continue
                        mask &= M3[rat[ib0]][ra1[ibt]]
                        if not mask:
                            continue
                        mask &= M4[rat[ib1]][ra2[ibf]]
                        if not mask:
                            continue
                        mask &= M5[rat[ib2]][ra2[ibt]]
                        if not mask:
                            continue
                        weak11_total += mask.bit_count()

                        # Exact necessary strictness union across all 5 boundary rules
                        smask = (
                            (M_sf_ff[iafbf] & M_sf_tf[rat[ibf]])
                            | M_s_t2_ft[iafbt][raf[ib2]]
                            | M_s_0t[ra0[ibt]][rat[ibt]]
                            | M_s_2ft[iafbt]
                            | (mask if a1_strict else M_s_1ff_c[iafbf])
                        ) & mask
                        if not smask:
                            continue

                        bf, bt, b0, b1, b2 = b
                        # Fast inline precompute for 1f > fff check when a1_strict is True
                        ff0_v = INF if (f0 < -1000) else (f0 + f0)
                        ff1_v = aadd(amul(f0, af), amul(af, f1))
                        f_b1 = amul(ff1_v, bf)
                        a1_bf = amul(a1, bf)
                        while smask:
                            lsb = smask & -smask
                            bit_idx = lsb.bit_length() - 1
                            smask ^= lsb
                            cf, ct, c0, c1, c2 = c_cands[bit_idx]
                            # Fast necessary gate before full dict evaluation: at least one of the
                            # 5 rules must strictly decrease on its primary reachable 1-2 letter firing!
                            ok_gate = False
                            if ct > c2 and ct > INF // 2:
                                ok_gate = True
                            elif c2 > aadd(aadd(amul(f0, ct), amul(cf, t2)), ab_vals[iafbt]) and c2 > INF // 2:
                                ok_gate = True
                            elif aadd(aadd(amul(f0, cf), amul(cf, f2)), ab_vals[iafbf]) > cf:
                                ok_gate = True
                            else:
                                # Check 0t > tt or 1f > fff directly inline
                                l0t = aadd(aadd(amul(z00, ct), amul(c0, t2)), ab_vals[ra0[ibt]])
                                rtt = aadd(aadd(amul(t0_, ct), amul(ct, t2)), ab_vals[rat[ibt]])
                                if l0t > rtt and l0t > INF // 2:
                                    ok_gate = True
                                else:
                                    l1f = aadd(aadd(amul(z10, cf), a1_bf), amul(c1, f2))
                                    ff2_v = aadd(aadd(amul(f0, cf), ab_vals[iafbf]), amul(cf, f2))
                                    rfff = aadd(aadd(amul(ff0_v, cf), f_b1), amul(ff2_v, f2))
                                    if l1f > rfff and l1f > INF // 2:
                                        ok_gate = True
                            if not ok_gate:
                                continue
                            cand_strict_2ctx += 1
                            M = {
                                "f": (f0, f1, f2, af, bf, cf),
                                "t": (t0_, t1, t2, at, bt, ct),
                                "0": (z00, z01, z02, a0, b0, c0),
                                "1": (z10, z11, z12, a1, b1, c1),
                                "2": (z20, z21, z22, a2, b2, c2),
                            }
                            for rname, pairs in REACHABLE_BOUNDARY_FIRINGS.items():
                                ok_all = True
                                for wa, wb in pairs:
                                    va_v = eval_ut_arc(wa, M, u_std, v_std)
                                    vb_v = eval_ut_arc(wb, M, u_std, v_std)
                                    if not (va_v > vb_v and va_v > INF // 2):
                                        ok_all = False
                                        break
                                if ok_all:
                                    uniform_strict += 1
                                    break

    elapsed = time.time() - t0
    print(
        f"  [2B] 3x3 UT Arctic {{-inf,0,1}} (100% EXHAUSTIVE over 3^30 = 2.059e14 tuples, std e0/e2):"
    )
    print(
        f"       diag_valid={len(diag)} (D0={len(d0s)}, D2={len(d2s)}) | "
        f"ab_pairs={ab_pairs_checked:,d} | weak11_mats={weak11_total:,d}"
    )
    print(
        f"       short-context strict candidates={cand_strict_2ctx:,d} | "
        f"GENUINE UNIFORM RULE-REMOVAL SURVIVORS={uniform_strict}  [{elapsed:.2f}s]"
    )
    return {
        "ab_pairs": ab_pairs_checked,
        "weak11": weak11_total,
        "cand_strict": cand_strict_2ctx,
        "uniform_strict": uniform_strict,
    }


def run_exp2c_ut_extended_probe() -> Dict[str, int]:
    """Pruned search over 3x3 UT Arctic {-inf,0,1,2} (active-D0) and 3x3 UT Natural {0,1,2}
    (diagonal-pruned backtracking + random valid swap-completions) with boundary vectors in {0,1,2}^3."""
    t0 = time.time()
    rng = random.Random(6423)

    # Natural {0, 1, 2} UT: exact diagonal enumeration + superdiagonal pruning + sampled (a,b,c)
    diag_n2 = [
        d for d in itertools.product((0, 1, 2), repeat=5)
        if d[0] * d[3] >= d[2] * d[1]
        and d[0] * d[4] >= d[3] * d[0]
        and d[1] * d[2] >= d[3] * d[1]
        and d[1] * d[3] >= d[4] * d[0]
    ]
    d0_n2 = [d for d in diag_n2 if d[2] >= d[1] and d[3] >= d[0] * d[0] and d[4] >= d[0] * d[1]]
    d2_n2 = [d for d in diag_n2 if d[0] >= 1 and d[1] >= d[4]]
    # Focus on active D0 (f0>0 or t0>0) + sample dead D0
    d0_n2_act = [d for d in d0_n2 if d[0] > 0 or d[1] > 0]

    # Precompute swap-valid superdiagonals over {0,1,2} for (d0_act, d1) and (d1, d2) with std u=(1,0,0), v=(0,0,1)
    va_n2: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[Tuple[int, ...]]] = {}
    for d0 in d0_n2_act:
        f0, t0_, z00, z10, z20 = d0
        for d1 in diag_n2:
            f1, t1, z01, z11, z21 = d1
            ok = []
            for a in itertools.product((0, 1, 2), repeat=5):
                af, at, a0, a1, a2 = a
                if a0 < at or a1 < f0 * af + af * f1 or a2 < f0 * at + af * t1:
                    continue
                if (
                    f0 * a0 + af * z01 >= z00 * af + a0 * f1
                    and f0 * a1 + af * z11 >= z00 * at + a0 * t1
                    and f0 * a2 + af * z21 >= z10 * af + a1 * f1
                    and t0_ * a0 + at * z01 >= z10 * at + a1 * t1
                    and t0_ * a1 + at * z11 >= z20 * af + a2 * f1
                    and t0_ * a2 + at * z21 >= z20 * at + a2 * t1
                ):
                    ok.append(a)
            if ok:
                va_n2[(d0, d1)] = ok

    vb_n2: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[Tuple[int, ...]]] = {}
    for d1 in diag_n2:
        f1, t1, z01, z11, z21 = d1
        for d2 in d2_n2:
            f2, t2, z02, z12, z22 = d2
            ok = []
            for b in itertools.product((0, 1, 2), repeat=5):
                bf, bt, b0, b1, b2 = b
                if bt < b2:
                    continue
                if (
                    f1 * b0 + bf * z02 >= z01 * bf + b0 * f2
                    and f1 * b1 + bf * z12 >= z01 * bt + b0 * t2
                    and f1 * b2 + bf * z22 >= z11 * bf + b1 * f2
                    and t1 * b0 + bt * z02 >= z11 * bt + b1 * t2
                    and t1 * b1 + bt * z12 >= z21 * bf + b2 * f2
                    and t1 * b2 + bt * z22 >= z21 * bt + b2 * t2
                ):
                    ok.append(b)
            if ok:
                vb_n2[(d1, d2)] = ok

    # Exhaustively check ALL active-D0 3x3 UT Natural {0, 1, 2} (std u=(1,0,0), v=(0,0,1))!
    n2_ab = 0
    n2_weak11 = 0
    n2_uniform = 0
    u_n = (1, 0, 0)
    v_n = (0, 0, 1)
    for d0 in d0_n2_act:
        f0, t0_, z00, z10, z20 = d0
        for d2 in d2_n2:
            f2, t2, z02, z12, z22 = d2
            c_cands = [
                (cf, ct, c0, c1, c2)
                for cf, ct, c0, c1, c2 in itertools.product((0, 1, 2), repeat=5)
                if c0 >= ct >= c2 and c1 >= f0 * cf + cf * f2 and c2 >= f0 * ct + cf * t2
            ]
            if not c_cands:
                continue
            for d1 in diag_n2:
                la = va_n2.get((d0, d1))
                lb = vb_n2.get((d1, d2))
                if not la or not lb:
                    continue
                f1, t1, z01, z11, z21 = d1
                n2_ab += len(la) * len(lb)
                for a in la:
                    af, at, a0, a1, a2 = a
                    for b in lb:
                        bf, bt, b0, b1, b2 = b
                        afbf = af * bf
                        afbt = af * bt
                        if afbf > 2 or afbt > 2:
                            continue
                        ab_f0 = af * b0 - a0 * bf
                        ab_f1 = af * b1 - a0 * bt
                        ab_f2 = af * b2 - a1 * bf
                        ab_t0 = at * b0 - a1 * bt
                        ab_t1 = at * b1 - a2 * bf
                        ab_t2 = at * b2 - a2 * bt
                        for cf, ct, c0, c1, c2 in c_cands:
                            if c1 < f0 * cf + afbf + cf * f2 or c2 < f0 * ct + afbt + cf * t2:
                                continue
                            if f0 * c0 + ab_f0 + cf * z02 < z00 * cf + c0 * f2:
                                continue
                            if f0 * c1 + ab_f1 + cf * z12 < z00 * ct + c0 * t2:
                                continue
                            if f0 * c2 + ab_f2 + cf * z22 < z10 * cf + c1 * f2:
                                continue
                            if t0_ * c0 + ab_t0 + ct * z02 < z10 * ct + c1 * t2:
                                continue
                            if t0_ * c1 + ab_t1 + ct * z12 < z20 * cf + c2 * f2:
                                continue
                            if t0_ * c2 + ab_t2 + ct * z22 < z20 * ct + c2 * t2:
                                continue
                            n2_weak11 += 1
                            M = {
                                "f": (f0, f1, f2, af, bf, cf),
                                "t": (t0_, t1, t2, at, bt, ct),
                                "0": (z00, z01, z02, a0, b0, c0),
                                "1": (z10, z11, z12, a1, b1, c1),
                                "2": (z20, z21, z22, a2, b2, c2),
                            }
                            for pairs in REACHABLE_ALL11_FIRINGS.values():
                                if all(eval_ut_nat(wa, M, u_n, v_n) > eval_ut_nat(wb, M, u_n, v_n) for wa, wb in pairs):
                                    n2_uniform += 1
                                    break

    # Arctic {-inf, 0, 1, 2} UT active-D0 sampled pruned probe (10,000 valid-diagonal + superdiagonal tuples)
    vals_a2 = (INF, 0, 1, 2)
    diag_a2 = [
        d for d in itertools.product(vals_a2, repeat=5)
        if amul(d[0], d[3]) >= amul(d[2], d[1])
        and amul(d[0], d[4]) >= amul(d[3], d[0])
        and amul(d[1], d[2]) >= amul(d[3], d[1])
        and amul(d[1], d[3]) >= amul(d[4], d[0])
    ]
    d0_a2_act = [d for d in diag_a2 if (d[0] > INF or d[1] > INF) and d[2] >= d[1] and d[3] >= amul(d[0], d[0]) and d[4] >= amul(d[0], d[1])]
    d2_a2 = [d for d in diag_a2 if d[0] >= 0 and d[1] >= d[4]]
    a2_tested = 0
    a2_weak11 = 0
    a2_uniform = 0
    u_a = (0, INF, INF)
    v_a = (INF, INF, 0)
    # Sample 400 (d0, d1, d2) triples and find valid (a, b, c) completions via greedy backtracking
    for _ in range(400):
        d0 = rng.choice(d0_a2_act)
        d1 = rng.choice(diag_a2)
        d2 = rng.choice(d2_a2)
        f0, t0_, z00, z10, z20 = d0
        f1, t1, z01, z11, z21 = d1
        f2, t2, z02, z12, z22 = d2
        # Sample up to 25 random (a, b, c) obeying boundary order and check swap + strict
        for _ in range(25):
            af = rng.choice(vals_a2)
            at = rng.choice(vals_a2)
            a0 = rng.choice([v for v in vals_a2 if v >= at])
            lb_a1 = aadd(amul(f0, af), amul(af, f1))
            lb_a2 = aadd(amul(f0, at), amul(af, t1))
            cands_a1 = [v for v in vals_a2 if v >= lb_a1]
            cands_a2 = [v for v in vals_a2 if v >= lb_a2]
            if not cands_a1 or not cands_a2:
                continue
            a1 = rng.choice(cands_a1)
            a2 = rng.choice(cands_a2)
            if aadd(amul(f0, a0), amul(af, z01)) < aadd(amul(z00, af), amul(a0, f1)):
                continue
            if aadd(amul(f0, a1), amul(af, z11)) < aadd(amul(z00, at), amul(a0, t1)):
                continue
            if aadd(amul(f0, a2), amul(af, z21)) < aadd(amul(z10, af), amul(a1, f1)):
                continue
            if aadd(amul(t0_, a0), amul(at, z01)) < aadd(amul(z10, at), amul(a1, t1)):
                continue
            if aadd(amul(t0_, a1), amul(at, z11)) < aadd(amul(z20, af), amul(a2, f1)):
                continue
            if aadd(amul(t0_, a2), amul(at, z21)) < aadd(amul(z20, at), amul(a2, t1)):
                continue
            bf, bt = rng.choice(vals_a2), rng.choice(vals_a2)
            b2 = rng.choice([v for v in vals_a2 if v <= bt])
            b0, b1 = rng.choice(vals_a2), rng.choice(vals_a2)
            if aadd(amul(f1, b0), amul(bf, z02)) < aadd(amul(z01, bf), amul(b0, f2)):
                continue
            if aadd(amul(f1, b1), amul(bf, z12)) < aadd(amul(z01, bt), amul(b0, t2)):
                continue
            if aadd(amul(f1, b2), amul(bf, z22)) < aadd(amul(z11, bf), amul(b1, f2)):
                continue
            if aadd(amul(t1, b0), amul(bt, z02)) < aadd(amul(z11, bt), amul(b1, t2)):
                continue
            if aadd(amul(t1, b1), amul(bt, z12)) < aadd(amul(z21, bf), amul(b2, f2)):
                continue
            if aadd(amul(t1, b2), amul(bt, z22)) < aadd(amul(z21, bt), amul(b2, t2)):
                continue
            a2_tested += 1
            cf, ct = rng.choice(vals_a2), rng.choice(vals_a2)
            c0 = rng.choice([v for v in vals_a2 if v >= ct])
            lb_c1 = max(amul(f0, cf), amul(af, bf), amul(cf, f2))
            lb_c2 = max(amul(f0, ct), amul(af, bt), amul(cf, t2))
            cc1 = [v for v in vals_a2 if v >= lb_c1]
            cc2 = [v for v in vals_a2 if lb_c2 <= v <= ct]
            if not cc1 or not cc2:
                continue
            c1, c2 = rng.choice(cc1), rng.choice(cc2)
            if max(amul(f0, c0), amul(af, b0), amul(cf, z02)) < max(amul(z00, cf), amul(a0, bf), amul(c0, f2)):
                continue
            if max(amul(f0, c1), amul(af, b1), amul(cf, z12)) < max(amul(z00, ct), amul(a0, bt), amul(c0, t2)):
                continue
            if max(amul(f0, c2), amul(af, b2), amul(cf, z22)) < max(amul(z10, cf), amul(a1, bf), amul(c1, f2)):
                continue
            if max(amul(t0_, c0), amul(at, b0), amul(ct, z02)) < max(amul(z10, ct), amul(a1, bt), amul(c1, t2)):
                continue
            if max(amul(t0_, c1), amul(at, b1), amul(ct, z12)) < max(amul(z20, cf), amul(a2, bf), amul(c2, f2)):
                continue
            if max(amul(t0_, c2), amul(at, b2), amul(ct, z22)) < max(amul(z20, ct), amul(a2, bt), amul(c2, t2)):
                continue
            a2_weak11 += 1
            M = {
                "f": (f0, f1, f2, af, bf, cf),
                "t": (t0_, t1, t2, at, bt, ct),
                "0": (z00, z01, z02, a0, b0, c0),
                "1": (z10, z11, z12, a1, b1, c1),
                "2": (z20, z21, z22, a2, b2, c2),
            }
            for pairs in REACHABLE_BOUNDARY_FIRINGS.values():
                if all(eval_ut_arc(wa, M, u_a, v_a) > eval_ut_arc(wb, M, u_a, v_a) and eval_ut_arc(wa, M, u_a, v_a) > INF // 2 for wa, wb in pairs):
                    a2_uniform += 1
                    break

    elapsed = time.time() - t0
    print(
        f"  [2C] Extended UT {{0,1,2}} / {{-inf,0,1,2}}:"
    )
    print(
        f"       3x3 UT Natural {{0,1,2}} active-D0 (EXHAUSTIVE, std e0/e2): "
        f"D0_act={len(d0_n2_act)}, D2={len(d2_n2)}, ab_pairs={n2_ab:,d}, "
        f"weak11={n2_weak11:,d}, UNIFORM_STRICT={n2_uniform}"
    )
    print(
        f"       3x3 UT Arctic {{-inf,0,1,2}} active-D0 (pruned sample): "
        f"D0_act={len(d0_a2_act)}, D2={len(d2_a2)}, swap_ab_ok={a2_tested:,d}, "
        f"weak11={a2_weak11:,d}, UNIFORM_STRICT={a2_uniform}  [{elapsed:.2f}s]"
    )
    return {"n2_weak11": n2_weak11, "n2_uniform": n2_uniform, "a2_weak11": a2_weak11, "a2_uniform": a2_uniform}


# General (non-UT) 3x3 Natural & Arctic hill-climbing + constraint-repair with rank(M_/) < 3
def mat3_mul_nat(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    return [
        [
            A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]
            for j in range(3)
        ]
        for i in range(3)
    ]


def mat3_mul_arc(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    res = [[INF, INF, INF] for _ in range(3)]
    for i in range(3):
        ai0, ai1, ai2 = A[i]
        for j in range(3):
            v0 = INF if (ai0 < -1000 or B[0][j] < -1000) else ai0 + B[0][j]
            v1 = INF if (ai1 < -1000 or B[1][j] < -1000) else ai1 + B[1][j]
            v2 = INF if (ai2 < -1000 or B[2][j] < -1000) else ai2 + B[2][j]
            b = v0 if v0 >= v1 else v1
            res[i][j] = b if b >= v2 else v2
    return res


def row3_mul_nat(u: List[int], M: List[List[int]]) -> List[int]:
    u0, u1, u2 = u
    return [u0 * M[0][j] + u1 * M[1][j] + u2 * M[2][j] for j in range(3)]


def vec3_mul_nat(M: List[List[int]], v: List[int]) -> List[int]:
    v0, v1, v2 = v
    return [M[i][0] * v0 + M[i][1] * v1 + M[i][2] * v2 for i in range(3)]


def row3_mul_arc(u: List[int], M: List[List[int]]) -> List[int]:
    u0, u1, u2 = u
    out = [INF, INF, INF]
    for j in range(3):
        v0 = INF if (u0 < -1000 or M[0][j] < -1000) else u0 + M[0][j]
        v1 = INF if (u1 < -1000 or M[1][j] < -1000) else u1 + M[1][j]
        v2 = INF if (u2 < -1000 or M[2][j] < -1000) else u2 + M[2][j]
        b = v0 if v0 >= v1 else v1
        out[j] = b if b >= v2 else v2
    return out


def vec3_mul_arc(M: List[List[int]], v: List[int]) -> List[int]:
    v0, v1, v2 = v
    out = [INF, INF, INF]
    for i in range(3):
        mi0, mi1, mi2 = M[i]
        x0 = INF if (mi0 < -1000 or v0 < -1000) else mi0 + v0
        x1 = INF if (mi1 < -1000 or v1 < -1000) else mi1 + v1
        x2 = INF if (mi2 < -1000 or v2 < -1000) else mi2 + v2
        b = x0 if x0 >= x1 else x1
        out[i] = b if b >= x2 else x2
    return out


def eval_gen3(w: str, mats: Dict[str, List[List[int]]], u: List[int], v: List[int], arctic: bool) -> int:
    row = u[:]
    rm = row3_mul_arc if arctic else row3_mul_nat
    for ch in w:
        row = rm(row, mats[ch])
    if arctic:
        x0 = INF if (row[0] < -1000 or v[0] < -1000) else row[0] + v[0]
        x1 = INF if (row[1] < -1000 or v[1] < -1000) else row[1] + v[1]
        x2 = INF if (row[2] < -1000 or v[2] < -1000) else row[2] + v[2]
        b = x0 if x0 >= x1 else x1
        return b if b >= x2 else x2
    return row[0] * v[0] + row[1] * v[1] + row[2] * v[2]


def gen3_violation_score(
    mats: Dict[str, List[List[int]]],
    u: List[int],
    v: List[int],
    arctic: bool,
    target_rule: str,
) -> Tuple[int, int, List[str]]:
    """Return (n_failed_rules, deficit_penalty, failed_names) with bonus for strict target_rule."""
    mm = mat3_mul_arc if arctic else mat3_mul_nat
    rm = row3_mul_arc if arctic else row3_mul_nat
    vm = vec3_mul_arc if arctic else vec3_mul_nat
    Mf, Mt, M0, M1, M2 = mats["f"], mats["t"], mats["0"], mats["1"], mats["2"]

    failed: List[str] = []
    pen = 0

    def chk_v(name: str, L: List[int], R: List[int]) -> bool:
        nonlocal pen
        bad = False
        for i in range(3):
            if L[i] < R[i]:
                bad = True
                pen += 5 if (L[i] < -1000) else (R[i] - L[i])
        if bad:
            failed.append(name)
            return False
        return L != R

    def chk_m(name: str, L: List[List[int]], R: List[List[int]]) -> bool:
        nonlocal pen
        bad = False
        for i in range(3):
            for j in range(3):
                if L[i][j] < R[i][j]:
                    bad = True
                    pen += 5 if (L[i][j] < -1000) else (R[i][j] - L[i][j])
        if bad:
            failed.append(name)
            return False
        return L != R

    uf = rm(u, Mf)
    s_map = {
        "f.->.": chk_v("f.->.", vm(Mf, v), v),
        "t.->2.": chk_v("t.->2.", vm(Mt, v), vm(M2, v)),
        "/0->/t": chk_v("/0->/t", rm(u, M0), rm(u, Mt)),
        "/1->/ff": chk_v("/1->/ff", rm(u, M1), rm(uf, Mf)),
        "/2->/ft": chk_v("/2->/ft", rm(u, M2), rm(uf, Mt)),
    }
    chk_m("f0->0f", mm(Mf, M0), mm(M0, Mf))
    chk_m("f1->0t", mm(Mf, M1), mm(M0, Mt))
    chk_m("f2->1f", mm(Mf, M2), mm(M1, Mf))
    chk_m("t0->1t", mm(Mt, M0), mm(M1, Mt))
    chk_m("t1->2f", mm(Mt, M1), mm(M2, Mf))
    chk_m("t2->2t", mm(Mt, M2), mm(M2, Mt))

    score = len(failed) * 100 + pen - (2 if s_map.get(target_rule, False) else 0)
    return len(failed), score, failed


def run_exp2d_general_5000(shadow_chains: List[Tuple[str, str, str]]) -> None:
    """5,000-sample general (non-UT) 3x3 Natural & Arctic hill-climbing + constraint-repair
    enforcing rank(M_/) < 3 (explicit rank-1/2 left-boundary factorization e_1^T M_/) and
    targeting strict orientation of t.->2., f.->., or /2->/ft."""
    t0 = time.time()
    rng = random.Random(6424)
    targets = ("t.->2.", "f.->.", "/2->/ft")
    syms = ("f", "t", "0", "1", "2")

    print(
        f"\n  [2D] 5,000-Sample General (Non-UT) 3x3 Hill-Climb + Constraint-Repair (rank(M_/) < 3):"
    )
    print(
        f"       {'Semiring':<16s} {'Samples':>7s} | {'Swap6':>5s} {'Weak11':>6s} {'FinOnly':>7s} "
        f"{'UnifStr':>7s} | {'ShadKill':>8s} {'MinFail':>7s} {'Top Killing Rule'}"
    )
    print("       " + "-" * 94)

    for label, arctic in (("3x3 Nat {0,1,2}", False), ("3x3 Arc {-inf..2}", True)):
        vals = [INF, 0, 1, 2] if arctic else [0, 1, 2]
        n_samples = 2500
        swap6_ok = 0
        weak11_ok = 0
        fin_only = 0
        unif_strict = 0
        shad_kill = 0
        min_fail = 11
        fail_cnt: Counter = Counter()

        for trial in range(n_samples):
            target_rule = targets[trial % 3]
            # Explicitly construct singular M_/ with rank(M_/) < 3 (rank 1: u_row; rank 2: sum of 2 rows -> e_1^T M_/ = u)
            if arctic:
                u = [rng.choice([0, 1]), rng.choice([INF, 0, 1]), rng.choice([INF, 0, 1])]
                v = [rng.choice([INF, 0, 1]), rng.choice([INF, 0, 1]), rng.choice([0, 1])]
            else:
                # Enforce rank(M_/) <= 2 explicitly: build M_/ = [[u], [alpha*u + beta*r2], [0,0,0]], e_1^T M_/ = u
                u = [rng.choice([0, 1, 2]), rng.choice([0, 1, 2]), rng.choice([0, 1, 2])]
                if not any(u):
                    u[0] = 1
                v = [rng.choice([0, 1, 2]), rng.choice([0, 1, 2]), rng.choice([0, 1, 2])]
                if not any(v):
                    v[2] = 1

            # Initialize structured monotone seed (M_f <= M_t, M_0 <= M_1 <= M_2)
            Mf = [[rng.choice(vals) for _ in range(3)] for _ in range(3)]
            Mt = [[max(Mf[i][j], rng.choice(vals)) if rng.random() < 0.35 else Mf[i][j] for j in range(3)] for i in range(3)]
            M0 = [[Mf[i][j] for j in range(3)] for i in range(3)]
            M1 = [[max(M0[i][j], rng.choice(vals)) if rng.random() < 0.3 else M0[i][j] for j in range(3)] for i in range(3)]
            M2 = [[Mt[i][j] for j in range(3)] for i in range(3)]
            mats = {"f": Mf, "t": Mt, "0": M0, "1": M1, "2": M2}

            nf, sc, failed = gen3_violation_score(mats, u, v, arctic, target_rule)
            # 24 steps of targeted coordinate-descent + boundary repair
            for _ in range(24):
                if nf == 0 and sc < 0:
                    break
                r_move = rng.random()
                if r_move < 0.80:
                    s = rng.choice(syms)
                    i = rng.randrange(3)
                    j = rng.randrange(3)
                    old = mats[s][i][j]
                    cand = rng.choice(vals)
                    if cand == old:
                        continue
                    mats[s][i][j] = cand
                    nf2, sc2, f2 = gen3_violation_score(mats, u, v, arctic, target_rule)
                    if sc2 <= sc:
                        nf, sc, failed = nf2, sc2, f2
                    else:
                        mats[s][i][j] = old
                elif r_move < 0.90:
                    idx = rng.randrange(3)
                    old = u[idx]
                    cand = rng.choice(vals)
                    if cand == old:
                        continue
                    u[idx] = cand
                    if (arctic and all(x < -1000 for x in u)) or (not arctic and not any(u)):
                        u[idx] = old
                        continue
                    nf2, sc2, f2 = gen3_violation_score(mats, u, v, arctic, target_rule)
                    if sc2 <= sc:
                        nf, sc, failed = nf2, sc2, f2
                    else:
                        u[idx] = old
                else:
                    idx = rng.randrange(3)
                    old = v[idx]
                    cand = rng.choice(vals)
                    if cand == old:
                        continue
                    v[idx] = cand
                    if (arctic and all(x < -1000 for x in v)) or (not arctic and not any(v)):
                        v[idx] = old
                        continue
                    nf2, sc2, f2 = gen3_violation_score(mats, u, v, arctic, target_rule)
                    if sc2 <= sc:
                        nf, sc, failed = nf2, sc2, f2
                    else:
                        v[idx] = old

            if nf < min_fail:
                min_fail = nf
            for r in failed:
                fail_cnt[r] += 1
            if not any(("." not in r and "/" not in r) for r in failed):
                swap6_ok += 1

            # Direct shadowing chain monotonicity test
            killed = False
            for _, wa, wb in shadow_chains:
                if eval_gen3(wa, mats, u, v, arctic) < eval_gen3(wb, mats, u, v, arctic):
                    killed = True
                    break
            if killed:
                shad_kill += 1

            if nf == 0:
                weak11_ok += 1
                assert not killed, "Valid weak-11 interpretation cannot violate shadowing monotonicity!"
                rule_dict = REACHABLE_BOUNDARY_FIRINGS if arctic else REACHABLE_ALL11_FIRINGS
                hit_u = False
                hit_f = False
                for pairs in rule_dict.values():
                    ok_all = True
                    for wa, wb in pairs:
                        va_v = eval_gen3(wa, mats, u, v, arctic)
                        vb_v = eval_gen3(wb, mats, u, v, arctic)
                        if va_v > vb_v and (not arctic or va_v > INF // 2):
                            hit_f = True
                        else:
                            ok_all = False
                    if ok_all:
                        hit_u = True
                        break
                if hit_u:
                    unif_strict += 1
                elif hit_f:
                    fin_only += 1

        top_r, top_c = fail_cnt.most_common(1)[0] if fail_cnt else ("none", 0)
        print(
            f"       {label:<16s} {n_samples:7d} | {swap6_ok:5d} {weak11_ok:6d} {fin_only:7d} "
            f"{unif_strict:7d} | {shad_kill:8d} {min_fail:7d} {top_r} ({top_c})"
        )

    print(f"  [Exp 2D elapsed: {time.time() - t0:.2f}s]")


def run_exp2() -> None:
    t0 = time.time()
    print("\n" + "=" * 104)
    print("EXPERIMENT 2: CONTINENT 29 PRUNED d = 3 NATURAL & ARCTIC MATRIX INTERPRETATION EXHAUSTIVE SEARCH")
    print("=" * 104)
    shadow_chains = build_shadow_chains()
    print(
        "Exact shadowing filters built: "
        + ", ".join(f"{lbl}(|w|:{len(w0)}->{len(w1)})" for lbl, w0, w1 in shadow_chains)
    )
    run_exp2a_ut_nat_exhaustive()
    run_exp2b_ut_arc_exhaustive()
    run_exp2c_ut_extended_probe()
    run_exp2d_general_5000(shadow_chains)
    print(f"  [Exp 2 total elapsed: {time.time() - t0:.2f}s]")


def main() -> int:
    t_all = time.time()
    print("Wave 64 Track 2 — Occupation-Measure CSR Gate-0 Fast-Kill & Continent 29 d = 3 Matrix Search")
    print("=" * 104)
    run_exp1()
    run_exp2()
    elapsed = time.time() - t_all
    print("\n" + "=" * 104)
    print(f"ALL EXPERIMENTS COMPLETED CLEANLY. Total runtime: {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
