#!/usr/bin/env python3
"""Wave 65A: Rank-(k+1) Chain-Aligned Falsification of Deep-Chain Budget W(c, L; t_0)
and Exploratory Probe of Prime-Factorization & Multiplicative Dynamics Along Orbits.

Pure Python 3 standard library only; zero Lean edits; target runtime < 22s.

Experiment 1 (Rank-(k+1) Chain-Aligned & Stacked-Column LLL Falsification of W, k = 4, 5, 6):
  - Exact fraction-free integer LLL (de Weger / Bareiss) + Fincke-Pohst / Schnorr-Euchner
    box search on Lambda_k = {(c, r_1, ..., r_k) : c = r_i * 2^{n_i} (mod 3^{J_i + d_i})}.
  - 1A: 15 chain-aligned CSR meander paths per (k, X) across k in {4, 5, 6},
        X in {2^40, 2^56, 2^72}, L in {192, 256, 384}, Delta J >= 14,
        n_i = L - floor(J_i * log2 3), eps = 2^-10.
        Strictly filtered to genuine distinct-triangle nonzero hits
        (c != 0, r_i != 0, |c| <= X, |r_i| < eps * 3^{J_i}, X_i = r_i * 2^{n_i} pairwise distinct).
        Compares exact max(sum d_i) and max(sum d_wedge) against Minkowski pays-once
        log_3(2^{k+1} eps^k X), Minkowski guaranteed log_3(eps^k X), log_3(X), and log_3(|c|).
  - 1B: Real-arithmetic stacked columns (b_X constant, vertical gap g = 7 rows) at k = 4, 5, 6
        tested via BOTH optimal rank-(k+1) LLL and explicit bottom-up CRT construction.

Experiment 2 (Prime-Factorization & Multiplicative-Structure Dynamics Along Orbits & Cycles):
  - 2A: Exact prime factorization (trial division + deterministic Miller-Rabin + batched Brent
        Pollard-rho) on 100 matched odd starts x_0 in [2^26, 2^27], up to 60 Syracuse steps
        (stopping on cycle detection), comparing 3n+1, 3n-1, 3n+5, and 5n+1 against matched
        coprime random controls for:
          * distinct prime count omega(x_t) vs Erdos-Kac log log x_t + 0.2615 (+ coprime shifts),
          * radical ratio log(rad(x_t)) / log(x_t),
          * largest prime factor ratio log(P^+(x_t)) / log(x_t) vs Dickman-Golomb 0.6243,
          * 1-step & 2-step prime inheritance P(p | x_{t+1} | p | x_t), mean gcd(x_t, x_{t+1}),
            and pairwise radical ratio log(rad(x_t x_{t+1})) / log(x_t x_{t+1}).
  - 2B: Exact cycle-radical (ABC-style) signatures rad(prod x_i), log(rad(prod x_i))/log(prod x_i),
        and q_cyc = log(2^S) / log(rad(6 * |D| * prod x_i)) across all known real integer cycles
        (3n+1: {1}; 3n-1: {1},{5},{17}; 3n+5: {1},{5},{19},{23},{187}; 5n+1: {1},{13},{17}),
        matched random non-cycle integer lists, and rational cycles Q(A)/D at (5,8), (7,11), (12,19).
"""

from __future__ import annotations

import math
import random
import time
from typing import Dict, List, Optional, Sequence, Tuple


LOG2_3 = math.log2(3.0)
LOG3_2 = 1.0 / LOG2_3
EPS_SHIFT = 10  # eps = 2^-10
EPS = 1.0 / (1 << EPS_SHIFT)
MEISSEL_MERTENS = 0.2614972128476428
DICKMAN_GOLOMB = 0.6243299885435508


# ============================================================================
# Shared Exact Integer LLL (de Weger / Bareiss) & Fincke-Pohst Box Enumeration
# ============================================================================

def _round_nearest_int(num: int, den: int) -> int:
    """Exact nearest integer to num / den for den > 0."""
    return (2 * num + den) // (2 * den)


def exact_lll_int(
    basis_in: List[List[int]],
    delta_num: int = 99,
    delta_den: int = 100,
) -> Tuple[List[List[int]], List[List[int]], List[int]]:
    """Exact fraction-free integer LLL (de Weger / Bareiss) on row basis."""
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
                num = D[k + 1] * u - lam[i][k] * lam[j][k]
                u = num // D[k]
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


def v3(n: int) -> int:
    """Exact 3-adic valuation of nonzero integer n."""
    n = abs(n)
    if n == 0:
        raise ValueError("v3(0) is infinite")
    cnt = 0
    while n % 3 == 0:
        n //= 3
        cnt += 1
    return cnt


def find_genuine_box_hit(
    n_list: Sequence[int],
    J_list: Sequence[int],
    d_list: Sequence[int],
    X: int,
    max_nodes: int = 1200,
    forbid_same_triangle: bool = True,
) -> Tuple[Optional[Tuple[int, Tuple[int, ...]]], bool]:
    """Search Lambda_k = {(c, r_1,...,r_k): c = r_i 2^{n_i} mod 3^{J_i + d_i}}
    inside 0 < |c| <= X, 0 < |r_i| < eps * 3^{J_i}, X_i = r_i * 2^{n_i} pairwise distinct,
    using exact fraction-free LLL + Schnorr-Euchner / Fincke-Pohst enumeration.

    Returns (hit, certified_exhaustive) where hit is (c, (r_1,...,r_k)) with c > 0, or None.
    """
    k = len(n_list)
    dim = k + 1
    J_max = max(J_list)

    pow3_Jmax = 3 ** J_max
    W_denom = X * pow3_Jmax
    weights = [pow3_Jmax] + [(X << EPS_SHIFT) * (3 ** (J_max - J_i)) for J_i in J_list]

    M_list = [3 ** (J_list[i] + d_list[i]) for i in range(k)]
    a_list = [pow(2, -n_list[i], M_list[i]) for i in range(k)]

    basis: List[List[int]] = []
    row0 = [weights[0]] + [weights[i + 1] * a_list[i] for i in range(k)]
    basis.append(row0)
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
        val = (num >> shift) / max(1, (den >> shift)) if shift > 0 else num / den
        if val == 0.0:
            val = math.exp(math.log(num) - math.log(den))
        r2_star[j] = val

    n_min = min(n_list)
    pow3_J = [3 ** J_i for J_i in J_list]

    def check_u(u: List[int]) -> Optional[Tuple[int, Tuple[int, ...]]]:
        v0 = 0
        for idx in range(dim):
            ui = u[idx]
            if ui:
                v0 += ui * B[idx][0]
        if v0 == 0 or abs(v0) > W_denom:
            return None
        if v0 < 0:
            sign = -1
            v0 = -v0
        else:
            sign = 1
        c = v0 // weights[0]
        if c == 0 or c > X:
            return None

        rs: List[int] = []
        for i in range(k):
            vi = 0
            for idx in range(dim):
                ui = u[idx]
                if ui:
                    vi += ui * B[idx][i + 1]
            vi *= sign
            if vi == 0 or abs(vi) >= W_denom:
                return None
            r_i = vi // weights[i + 1]
            if r_i == 0:
                return None
            rs.append(r_i)

        # Remove any common factor coprime to 3 (preserves all congruences & tightens box)
        g = c
        for r_i in rs:
            g = math.gcd(g, abs(r_i))
        while g % 3 == 0:
            g //= 3
        if g > 1:
            c //= g
            rs = [r_i // g for r_i in rs]

        if forbid_same_triangle and k >= 2:
            xs = [rs[i] << (n_list[i] - n_min) for i in range(k)]
            if len(set(xs)) < k:
                return None

        # Independent exact box + congruence assertions
        for i in range(k):
            assert abs(rs[i]) * (1 << EPS_SHIFT) < pow3_J[i]
            assert (rs[i] * pow(2, n_list[i], M_list[i]) - c) % M_list[i] == 0
        return (c, tuple(rs))

    # Fast check of basis vectors and pairwise sum/diff combinations first
    for i in range(dim):
        u_unit = [0] * dim
        u_unit[i] = 1
        hit = check_u(u_unit)
        if hit is not None:
            return hit, True

    R2_lim = dim * 1.0001
    u = [0] * dim
    nodes = 0
    exhausted = True
    found: Optional[Tuple[int, Tuple[int, ...]]] = None

    def dfs(level: int, partial_r2: float) -> None:
        nonlocal nodes, exhausted, found
        if found is not None:
            return
        nodes += 1
        if nodes > max_nodes:
            exhausted = False
            return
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
            exhausted = False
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
    return found, exhausted


def compute_exact_hit_metrics(
    n_list: Sequence[int],
    J_list: Sequence[int],
    c: int,
    rs: Sequence[int],
    L: int,
) -> Tuple[int, float, float, List[float]]:
    """Compute (sum_d_true, sum_d_wedge, log3_c, b_list) for a verified box hit.

    - d_true_i = v_3(r_i * 2^{n_i} - c) - J_i
    - d_wedge_i = v_3(r_i * 2^{n_i} - c) - log_3(|r_i| / eps)
    - b_i = n_i + log_2(|r_i|) - L + EPS_SHIFT  (wedge left-wall coordinate in meander space)
    """
    sum_d_true = 0
    sum_d_wedge = 0.0
    b_list: List[float] = []
    for n_i, J_i, r_i in zip(n_list, J_list, rs):
        X_i = r_i << n_i
        D_i = v3(X_i - c)
        d_true_i = D_i - J_i
        J_min_i = math.log(abs(r_i), 3.0) + EPS_SHIFT * LOG3_2
        d_wedge_i = D_i - J_min_i
        b_i = n_i + math.log2(abs(r_i)) - L + EPS_SHIFT
        sum_d_true += d_true_i
        sum_d_wedge += d_wedge_i
        b_list.append(b_i)
    log3_c = math.log(c, 3.0)
    return sum_d_true, sum_d_wedge, log3_c, b_list


# ============================================================================
# EXPERIMENT 1: Rank-(k+1) Chain-Aligned & Stacked-Column Falsification of W
# ============================================================================

def build_aligned_chains(k: int) -> List[Tuple[int, int, int, List[int], List[int]]]:
    """Build 15 strictly admissible CSR meander-aligned chains (5 each at L in {192, 256, 384})
    with J_{i+1} - J_i = dJ >= 14 and n_i = L - floor(J_i * log2 3).
    """
    specs_by_k: Dict[int, List[Tuple[int, int, int]]] = {
        4: [
            # L = 192 (K* = 122): J_4 <= 108 -> n_4 >= 20
            (192, 20, 14), (192, 26, 16), (192, 32, 18), (192, 22, 22), (192, 28, 24),
            # L = 256 (K* = 162): J_4 <= 146 -> n_4 >= 24
            (256, 28, 14), (256, 36, 18), (256, 44, 22), (256, 32, 28), (256, 40, 32),
            # L = 384 (K* = 243): J_4 <= 220 -> n_4 >= 35
            (384, 36, 14), (384, 48, 20), (384, 56, 26), (384, 44, 34), (384, 60, 40),
        ],
        5: [
            # L = 192: span = 4*dJ
            (192, 20, 14), (192, 28, 14), (192, 22, 16), (192, 30, 16), (192, 24, 18),
            # L = 256: span = 4*dJ
            (256, 28, 14), (256, 36, 16), (256, 42, 18), (256, 32, 22), (256, 40, 24),
            # L = 384: span = 4*dJ
            (384, 36, 14), (384, 44, 18), (384, 52, 22), (384, 40, 28), (384, 56, 32),
        ],
        6: [
            # L = 192: span = 5*dJ
            (192, 18, 14), (192, 24, 14), (192, 30, 14), (192, 20, 15), (192, 26, 15),
            # L = 256: span = 5*dJ
            (256, 24, 14), (256, 32, 16), (256, 40, 18), (256, 28, 20), (256, 36, 20),
            # L = 384: span = 5*dJ
            (384, 32, 14), (384, 44, 18), (384, 52, 22), (384, 40, 24), (384, 56, 26),
        ],
    }
    chains: List[Tuple[int, int, int, List[int], List[int]]] = []
    for L, J1, dJ in specs_by_k[k]:
        assert dJ >= 14
        J_list = [J1 + i * dJ for i in range(k)]
        n_list = [L - int(math.floor(J_i * LOG2_3)) for J_i in J_list]
        # Verify strict CSR meander admissibility: n_i decreases by >= dJ and stays >= 16
        assert n_list[-1] >= 16 and n_list[0] < L
        for i in range(k - 1):
            assert n_list[i] - n_list[i + 1] >= dJ
            f_i = n_list[i] + LOG2_3 * J_list[i] - L
            assert 0.0 <= f_i < 1.0
        chains.append((L, J1, dJ, n_list, J_list))
    assert len(chains) == 15
    return chains


def balanced_split(total: int, k: int) -> List[int]:
    q, r = divmod(total, k)
    return [q + (1 if i < r else 0) for i in range(k)]


def run_exp1() -> None:
    t0 = time.time()
    print("=" * 100)
    print("EXPERIMENT 1: RANK-(k+1) CHAIN-ALIGNED & STACKED-COLUMN FALSIFICATION OF DEEP-CHAIN BUDGET W")
    print("=" * 100)

    # Self-test exact LLL determinant invariance on a 5D lattice
    B_t, _, D_t = exact_lll_int(
        [[1, 13, 29, 41, 53], [0, 81, 0, 0, 0], [0, 0, 81, 0, 0], [0, 0, 0, 81, 0], [0, 0, 0, 0, 81]]
    )
    assert D_t[5] == (81 ** 4) ** 2

    X_list = [1 << 40, 1 << 56, 1 << 72]

    # --- 1A: Chain-Aligned Planted Wedges at k = 4, 5, 6 ---
    print("\n[1A] Chain-Aligned CSR Meander Paths (15 chains per (k, X), L in {192,256,384}, dJ>=14, eps=2^-10):")
    print(
        f"  {'k':>2s} {'X':>5s} {'lg3X':>6s} {'MinkG':>7s} {'Pays1':>7s} | "
        f"{'hits':>5s} {'medS':>5s} {'maxS':>5s} {'maxTr':>5s} {'maxWdg':>7s} | "
        f"{'maxS-P1':>7s} {'maxS/X':>6s} {'max(T-lgc)':>10s} {'max(W-lgc)':>10s} {'cert':>5s}"
    )
    print("  " + "-" * 116)

    overall_max_true_minus_logc = -1e9
    overall_max_wedge_minus_logc = -1e9
    overall_max_sum_minus_pays1 = -1e9
    overall_total_hits = 0
    witnesses_1a: List[str] = []

    for k in (4, 5, 6):
        chains = build_aligned_chains(k)
        for X in X_list:
            lg3_X = math.log(X, 3.0)
            mink_guar = lg3_X - k * EPS_SHIFT * LOG3_2
            pays_once = mink_guar + (k + 1) * LOG3_2  # log_3(2^{k+1} eps^k X)

            hit_count = 0
            cert_count = 0
            sums_planted: List[int] = []
            max_true = -1
            max_wedge = -1.0
            max_t_minus_c = -1e9
            max_w_minus_c = -1e9
            best_wit_info: Optional[Tuple[int, int, int, int, int, float, float, int]] = None

            # Search window centered around pays_once (using quick descending/ascending probe)
            s_probe = max(0, int(math.floor(pays_once)) - 1)
            s_hi_cap = max(3, int(math.ceil(pays_once)) + 5)

            for L_val, J1, dJ, n_list, J_list in chains:
                best_s = -1
                best_hit = None
                all_cert = True

                # First check if s_probe hits; if not, descend to 0
                d_vec = balanced_split(s_probe, k)
                hit0, cert0 = find_genuine_box_hit(n_list, J_list, d_vec, X, max_nodes=2000)
                if not cert0:
                    all_cert = False
                if hit0 is not None:
                    best_s = s_probe
                    best_hit = hit0
                    # Climb upward until miss
                    for s in range(s_probe + 1, s_hi_cap + 1):
                        hit_u, cert_u = find_genuine_box_hit(
                            n_list, J_list, balanced_split(s, k), X, max_nodes=2500
                        )
                        if not cert_u:
                            all_cert = False
                        if hit_u is not None:
                            best_s = s
                            best_hit = hit_u
                        else:
                            break
                else:
                    # Descend to 0
                    for s in range(s_probe - 1, -1, -1):
                        hit_d, cert_d = find_genuine_box_hit(
                            n_list, J_list, balanced_split(s, k), X, max_nodes=2000
                        )
                        if not cert_d:
                            all_cert = False
                        if hit_d is not None:
                            best_s = s
                            best_hit = hit_d
                            break

                # Extra adversarial skewed-split check at best_s + 1 (if best_s >= 0) or s = 0
                s_skew = (best_s + 1) if best_s >= 0 else 0
                if s_skew >= 1:
                    d_skew = [s_skew] + [0] * (k - 1)
                    hit_sk, cert_sk = find_genuine_box_hit(n_list, J_list, d_skew, X, max_nodes=2000)
                    if not cert_sk:
                        all_cert = False
                    if hit_sk is not None:
                        best_s = s_skew
                        best_hit = hit_sk

                if all_cert:
                    cert_count += 1

                if best_hit is not None:
                    hit_count += 1
                    overall_total_hits += 1
                    sums_planted.append(best_s)
                    c_h, rs_h = best_hit
                    s_true, s_wedge, lg3_c, _ = compute_exact_hit_metrics(n_list, J_list, c_h, rs_h, L_val)
                    if s_true > max_true:
                        max_true = s_true
                    if s_wedge > max_wedge:
                        max_wedge = s_wedge
                    dt = s_true - lg3_c
                    dw = s_wedge - lg3_c
                    if dt > max_t_minus_c:
                        max_t_minus_c = dt
                    if dw > max_w_minus_c:
                        max_w_minus_c = dw
                    if dt > overall_max_true_minus_logc:
                        overall_max_true_minus_logc = dt
                    if dw > overall_max_wedge_minus_logc:
                        overall_max_wedge_minus_logc = dw
                    if best_s - pays_once > overall_max_sum_minus_pays1:
                        overall_max_sum_minus_pays1 = best_s - pays_once
                    if best_wit_info is None or s_true > best_wit_info[4]:
                        best_wit_info = (L_val, J1, dJ, best_s, s_true, s_wedge, lg3_c, v3(c_h))

            if sums_planted:
                sums_sorted = sorted(sums_planted)
                med_s = sums_sorted[len(sums_sorted) // 2]
                mx_s = max(sums_planted)
                med_str = f"{med_s:5d}"
                mx_str = f"{mx_s:5d}"
                tr_str = f"{max_true:5d}"
                wd_str = f"{max_wedge:7.2f}"
                dp1_str = f"{mx_s - pays_once:+7.2f}"
                rat_str = f"{mx_s / lg3_X:6.3f}"
                tc_str = f"{max_t_minus_c:+10.2f}"
                wc_str = f"{max_w_minus_c:+10.2f}"
                if best_wit_info is not None:
                    L_v, J1_v, dJ_v, bs_v, st_v, sw_v, lc_v, v3c_v = best_wit_info
                    witnesses_1a.append(
                        f"k={k}, X=2^{X.bit_length()-1}: L={L_v} J1={J1_v} dJ={dJ_v} | "
                        f"sum_d={bs_v}, sum_d_true={st_v}, sum_d_wedge={sw_v:.2f}, "
                        f"log3|c|={lc_v:.2f}, v3(c)={v3c_v} (pays1={pays_once:.2f})"
                    )
            else:
                med_str = " none"
                mx_str = " none"
                tr_str = " none"
                wd_str = "   none"
                dp1_str = "    n/a"
                rat_str = "   n/a"
                tc_str = "       n/a"
                wc_str = "       n/a"

            print(
                f"  {k:2d} 2^{X.bit_length()-1:2d} {lg3_X:6.2f} {mink_guar:+7.2f} {pays_once:+7.2f} | "
                f"{hit_count:2d}/15 {med_str} {mx_str} {tr_str} {wd_str} | "
                f"{dp1_str} {rat_str} {tc_str} {wc_str} {cert_count:2d}/15"
            )

    print("\n  Deepest genuine chain-aligned witnesses per (k, X):")
    for line in witnesses_1a:
        print(f"    {line}")

    # --- 1B: Real-Arithmetic Stacked Columns (b_X constant, vertical gap g = 7 rows) ---
    t1b = time.time()
    print("\n[1B-i] LLL Search on Stacked Columns (J_{i+1} = J_i + d_i + 7, n_i = L - floor(J_i log2 3), g = 7):")
    print(
        f"  {'k':>2s} {'X':>5s} {'Pays1':>7s} | {'cols':>4s} {'hits':>4s} "
        f"{'maxS':>5s} {'maxTr':>5s} {'maxWdg':>7s} {'maxS-P1':>7s} {'max(T-lgc)':>10s} {'b_span':>7s}"
    )
    print("  " + "-" * 78)

    col_max_true_minus_logc = -1e9
    col_max_sum_minus_pays1 = -1e9

    col_configs = [
        (192, 20), (192, 28), (256, 28), (256, 40), (384, 36), (384, 52),
    ]
    for k in (4, 5, 6):
        for X in X_list:
            lg3_X = math.log(X, 3.0)
            pays_once = lg3_X - k * EPS_SHIFT * LOG3_2 + (k + 1) * LOG3_2
            s_probe = max(0, int(math.floor(pays_once)) - 1)
            s_hi_cap = max(3, int(math.ceil(pays_once)) + 5)

            hits_c = 0
            best_s_all = -1
            best_tr_all = -1
            best_wd_all = -1.0
            best_tc_all = -1e9
            best_b_span = -1.0

            for L_val, J1 in col_configs:
                def build_col_cells(s_tot: int) -> Tuple[List[int], List[int], List[int]]:
                    d_vec = balanced_split(s_tot, k)
                    Js = [J1]
                    for i in range(k - 1):
                        Js.append(Js[-1] + d_vec[i] + 7)
                    ns = [L_val - int(math.floor(j * LOG2_3)) for j in Js]
                    return ns, Js, d_vec

                best_s = -1
                best_hit_data = None
                ns0, Js0, dv0 = build_col_cells(s_probe)
                if ns0[-1] < 16:
                    continue
                h0, _ = find_genuine_box_hit(ns0, Js0, dv0, X, max_nodes=900)
                if h0 is not None:
                    best_s = s_probe
                    best_hit_data = (ns0, Js0, h0)
                    for s in range(s_probe + 1, s_hi_cap + 1):
                        ns_u, Js_u, dv_u = build_col_cells(s)
                        if ns_u[-1] < 16:
                            break
                        hu, _ = find_genuine_box_hit(ns_u, Js_u, dv_u, X, max_nodes=1200)
                        if hu is not None:
                            best_s = s
                            best_hit_data = (ns_u, Js_u, hu)
                        else:
                            break
                else:
                    for s in range(s_probe - 1, -1, -1):
                        ns_d, Js_d, dv_d = build_col_cells(s)
                        if ns_d[-1] < 16:
                            continue
                        hd, _ = find_genuine_box_hit(ns_d, Js_d, dv_d, X, max_nodes=900)
                        if hd is not None:
                            best_s = s
                            best_hit_data = (ns_d, Js_d, hd)
                            break

                if best_hit_data is not None:
                    hits_c += 1
                    ns_b, Js_b, (c_h, rs_h) = best_hit_data
                    s_tr, s_wd, lg3_c, b_ls = compute_exact_hit_metrics(ns_b, Js_b, c_h, rs_h, L_val)
                    b_span = max(b_ls) - min(b_ls)
                    if best_s > best_s_all:
                        best_s_all = best_s
                        best_b_span = b_span
                    if s_tr > best_tr_all:
                        best_tr_all = s_tr
                    if s_wd > best_wd_all:
                        best_wd_all = s_wd
                    tc = s_tr - lg3_c
                    if tc > best_tc_all:
                        best_tc_all = tc
                    if tc > col_max_true_minus_logc:
                        col_max_true_minus_logc = tc
                    if best_s - pays_once > col_max_sum_minus_pays1:
                        col_max_sum_minus_pays1 = best_s - pays_once

            if hits_c > 0:
                print(
                    f"  {k:2d} 2^{X.bit_length()-1:2d} {pays_once:+7.2f} | "
                    f"6    {hits_c:2d}/6 {best_s_all:5d} {best_tr_all:5d} {best_wd_all:7.2f} "
                    f"{best_s_all - pays_once:+7.2f} {best_tc_all:+10.2f} {best_b_span:7.2f}"
                )
            else:
                print(
                    f"  {k:2d} 2^{X.bit_length()-1:2d} {pays_once:+7.2f} | "
                    f"6     0/6  none  none    none     n/a        n/a     n/a"
                )

    # --- 1B-ii: Explicit Bottom-Up Real-Arithmetic Stacked Column Construction (exact b_X in [-1, 1]) ---
    print("\n[1B-ii] Explicit Bottom-Up Real-Arithmetic Stacked Column Construction (constant b_X, gap g = 7):")
    print(
        f"  {'k':>2s} {'d':>3s} {'sum_d':>5s} {'J1':>3s} {'D_k':>4s} | "
        f"{'log3|c|':>8s} {'sum_d/lg3c':>10s} {'b_span':>7s} {'verified':>8s}"
    )
    print("  " + "-" * 64)
    for k in (4, 5, 6):
        for d_each in (4, 8, 12):
            L_val = 384
            J1 = 20
            g_gap = 7
            Js = [J1 + i * (d_each + g_gap) for i in range(k)]
            ns = [L_val - int(math.floor(j * LOG2_3)) for j in Js]
            Ds = [j + d_each for j in Js]
            # Bottom-up construction: start with r_1 near +0.75 * eps * 3^{J_1} so b_X ~ -0.4
            target_r1 = max(1, (3 * (3 ** Js[0])) >> (EPS_SHIFT + 2))
            if target_r1 % 2 == 0:
                target_r1 += 1
            rs_bu: List[int] = [target_r1]
            c_cur = (target_r1 * pow(2, ns[0], 3 ** Ds[0])) % (3 ** Ds[0])
            for i in range(1, k):
                M_prev = 3 ** Ds[i - 1]
                lim = (3 ** Js[i]) >> EPS_SHIFT  # eps * 3^{J_i} ~= 2.136 * M_prev
                # Solve r_i = c_cur * 2^{-n_i} (mod M_prev) with 0 < |r_i| < lim and X_i != all prior X_j
                r_base = (c_cur * pow(2, -ns[i], M_prev)) % M_prev
                cands_r: List[int] = []
                # Enumerate all residues congruent to r_base mod M_prev in (-lim, lim)
                k_lo = -((lim - 1 + r_base) // M_prev)
                k_hi = (lim - 1 - r_base) // M_prev
                prev_xs = {rs_bu[j] << (ns[j] - ns[i]) for j in range(i)}
                for q_k in range(k_lo, k_hi + 1):
                    rc = r_base + q_k * M_prev
                    if rc != 0 and abs(rc) < lim and rc not in prev_xs:
                        cands_r.append(rc)
                assert cands_r, f"No distinct triangle rep at k={k}, d={d_each}, i={i}"
                # Pick positive (or largest |r|) representative to keep b_{X_i} locked near 0
                cands_r.sort(key=lambda v: (v > 0, abs(v)), reverse=True)
                r_i = cands_r[0]
                rs_bu.append(r_i)
                M_cur = 3 ** Ds[i]
                c_cur = (r_i * pow(2, ns[i], M_cur)) % M_cur
            assert c_cur > 0
            # Independent exact check of all k wedges
            b_vals: List[float] = []
            for i in range(k):
                X_i = rs_bu[i] << ns[i]
                assert (X_i - c_cur) % (3 ** Ds[i]) == 0
                assert abs(rs_bu[i]) * (1 << EPS_SHIFT) < (3 ** Js[i])
                b_vals.append(ns[i] + math.log2(abs(rs_bu[i])) - L_val + EPS_SHIFT)
            # Pairwise distinct X_i check
            n_m = min(ns)
            assert len({rs_bu[i] << (ns[i] - n_m) for i in range(k)}) == k
            lg3_c = math.log(c_cur, 3.0)
            sum_d = k * d_each
            print(
                f"  {k:2d} {d_each:3d} {sum_d:5d} {J1:3d} {Ds[-1]:4d} | "
                f"{lg3_c:8.2f} {sum_d / lg3_c:10.4f} {max(b_vals) - min(b_vals):7.3f} {'EXACT OK':>8s}"
            )

    print(
        f"\n  [Exp 1 Summary] total genuine chain hits = {overall_total_hits}, "
        f"chain max(sum_d - Pays1) = {overall_max_sum_minus_pays1:+.2f}, "
        f"chain max(sum_d_true - log3|c|) = {overall_max_true_minus_logc:+.2f}, "
        f"chain max(sum_d_wedge - log3|c|) = {overall_max_wedge_minus_logc:+.2f}, "
        f"column max(sum_d - Pays1) = {col_max_sum_minus_pays1:+.2f}, "
        f"column max(sum_d_true - log3|c|) = {col_max_true_minus_logc:+.2f}"
    )
    print(f"  [Exp 1 elapsed: {time.time() - t0:.2f}s (1B: {time.time() - t1b:.2f}s)]")


# ============================================================================
# Exact Integer Factorization (Trial Division + Det. Miller-Rabin + Brent Rho)
# ============================================================================

def _build_small_primes(limit: int = 1000) -> List[int]:
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i in range(2, limit + 1) if sieve[i]]


SMALL_PRIMES = _build_small_primes(1000)
MR_BASES_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
MR_BASES_BIG = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    if n < 1369:
        return True
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    bases = MR_BASES_64 if n < (1 << 64) else MR_BASES_BIG
    for a in bases:
        a_mod = a % n
        if a_mod == 0:
            continue
        x = pow(a_mod, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_brent(n: int) -> int:
    if (n & 1) == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 200):
        y = 2
        r = 1
        q = 1
        g = 1
        ys = 2
        x = 2
        m = 128
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = min(m, r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    raise RuntimeError(f"Pollard-Brent failed on {n}")


_FACTOR_CACHE: Dict[int, Dict[int, int]] = {1: {}}


def factorize(n: int) -> Dict[int, int]:
    """Exact prime factorization of positive integer n as {prime: exponent}."""
    n = abs(n)
    if n <= 1:
        return {}
    cached = _FACTOR_CACHE.get(n)
    if cached is not None:
        return cached
    orig = n
    facs: Dict[int, int] = {}
    for p in SMALL_PRIMES:
        if p * p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            facs[p] = e
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            facs[m] = facs.get(m, 0) + 1
            continue
        d = _pollard_brent(m)
        stack.append(d)
        stack.append(m // d)
    if len(_FACTOR_CACHE) < 60000:
        _FACTOR_CACHE[orig] = facs
    return facs


def rad_of_factors(facs: Dict[int, int]) -> int:
    r = 1
    for p in facs:
        r *= p
    return r


def log_rad_of_factors(facs: Dict[int, int]) -> float:
    return sum(math.log(p) for p in facs)


# ============================================================================
# EXPERIMENT 2: Prime-Factorization & Multiplicative Dynamics Along Orbits
# ============================================================================

def syracuse_step(x: int, a: int, b: int) -> Tuple[int, int]:
    """Return (next_odd, v2) for T_{a,b}(x) = (a*x + b) / 2^{v_2(a*x + b)}."""
    y = a * x + b
    v = (y & -y).bit_length() - 1
    return y >> v, v


def trace_real_cycle(seed: int, a: int, b: int) -> Tuple[List[int], int, int]:
    """Trace exact real odd cycle starting at seed. Returns (cycle_xs, K, S)."""
    xs: List[int] = []
    S = 0
    cur = seed
    while True:
        xs.append(cur)
        nxt, v = syracuse_step(cur, a, b)
        S += v
        if nxt == seed:
            break
        cur = nxt
        assert len(xs) < 200, f"Seed {seed} did not close under {a}n+{b}"
    return xs, len(xs), S


def generate_necklaces(K: int, S: int, limit: Optional[int] = None, rng: Optional[random.Random] = None) -> List[Tuple[int, ...]]:
    """Generate distinct cyclic equivalence classes (necklaces) of compositions of S into K positive ints."""
    def canonical(comp: Tuple[int, ...]) -> Tuple[int, ...]:
        return min(comp[i:] + comp[:i] for i in range(K))

    if limit is None:
        # Exhaustive generation via stars-and-bars
        seen = set()
        out: List[Tuple[int, ...]] = []

        def rec(idx: int, rem: int, cur: List[int]) -> None:
            if idx == K - 1:
                tup = tuple(cur + [rem])
                can = canonical(tup)
                if can not in seen:
                    seen.add(can)
                    out.append(can)
                return
            max_v = rem - (K - 1 - idx)
            for v in range(1, max_v + 1):
                cur.append(v)
                rec(idx + 1, rem - v, cur)
                cur.pop()

        rec(0, S, [])
        return out

    # Uniform random necklace sampling for larger (K, S)
    assert rng is not None
    seen = set()
    out = []
    # Always include the Sturmian (most balanced) composition first
    sturm = tuple((int(((j + 1) * S) // K) - int((j * S) // K)) for j in range(K))
    can_s = canonical(sturm)
    seen.add(can_s)
    out.append(can_s)
    while len(out) < limit:
        cuts = sorted(rng.sample(range(1, S), K - 1))
        pts = [0] + cuts + [S]
        comp = tuple(pts[i + 1] - pts[i] for i in range(K))
        can = canonical(comp)
        if can not in seen:
            seen.add(can)
            out.append(can)
    return out


def rational_cycle_numerators(comp: Tuple[int, ...]) -> Tuple[List[int], int, int]:
    """For composition comp = (a_0, ..., a_{K-1}) summing to S, return
    (reduced_numerators, reduced_denom, raw_abs_D) for the rational 3n+1 cycle Q(A)/D.
    """
    K = len(comp)
    S = sum(comp)
    D_abs = abs((1 << S) - (3 ** K))
    Qs: List[int] = []
    for shift in range(K):
        s_acc = 0
        q_val = 0
        for j in range(K):
            q_val += (3 ** (K - 1 - j)) << s_acc
            s_acc += comp[(shift + j) % K]
        Qs.append(q_val)
    g_common = math.gcd(Qs[0], D_abs)
    for qv in Qs:
        assert math.gcd(qv, D_abs) == g_common
    red_nums = [qv // g_common for qv in Qs]
    red_den = D_abs // g_common
    return red_nums, red_den, D_abs


def run_exp2() -> None:
    t0 = time.time()
    print("\n" + "=" * 100)
    print("EXPERIMENT 2: PRIME-FACTORIZATION & MULTIPLICATIVE-STRUCTURE DYNAMICS ALONG ORBITS & CYCLES")
    print("=" * 100)

    rng = random.Random(6502)
    # 100 matched odd starts in [2^26, 2^27]
    lo_x = (1 << 26) | 1
    hi_x = (1 << 27) - 1
    starts_set = set()
    starts: List[int] = []
    while len(starts) < 100:
        cand = rng.randrange(lo_x, hi_x + 1, 2)
        if cand not in starts_set:
            starts_set.add(cand)
            starts.append(cand)

    maps = [
        ("3n+1", 3, 1),
        ("3n-1", 3, -1),
        ("3n+5", 3, 5),
        ("5n+1", 5, 1),
    ]
    probe_primes = (5, 7, 11, 13)

    print("\n[2A-i] Exact Prime-Factorization Orbit Dynamics (100 matched odd starts in [2^26, 2^27], <=60 pre-cycle steps):")
    print("       (Computed on active post-start odd states t >= 1 with x_t > 1, where map coprimality holds)")
    print(
        f"  {'Map':<10s} {'steps':>5s} {'cyc':>3s} {'mean_lgx':>8s} {'max_b':>5s} | "
        f"{'omega':>6s} {'EK_raw':>6s} {'EK_cop':>6s} {'d_cop':>6s} | "
        f"{'rad_rat':>7s} {'P+_rat':>7s} | {'gcd1':>6s} {'rad2_rat':>8s}"
    )
    print("  " + "-" * 106)

    inh1_table: Dict[str, Dict[int, Tuple[int, int]]] = {}
    inh2_table: Dict[str, Dict[int, Tuple[int, int]]] = {}
    map_active_xs: Dict[str, List[int]] = {}

    for name, a, b in maps:
        n_steps_tot = 0
        n_cycled = 0
        sum_logx = 0.0
        sum_omega = 0
        sum_ek_raw = 0.0
        sum_rad_rat = 0.0
        sum_pmax_rat = 0.0
        max_bits = 0
        active_xs: List[int] = []

        # Pairwise consecutive-step stats (t -> t+1) and 2-step stats (t -> t+2)
        n_pairs1 = 0
        sum_gcd1 = 0
        sum_rad2_rat = 0.0
        inh1_hit = {p: 0 for p in probe_primes}
        inh1_den = {p: 0 for p in probe_primes}
        inh2_hit = {p: 0 for p in probe_primes}
        inh2_den = {p: 0 for p in probe_primes}

        coprime_shift = (0.5 + 1.0 / 3.0) if a == 3 else (0.5 + 1.0 / 5.0)

        for x0 in starts:
            orbit: List[int] = [x0]
            seen = {x0}
            cur = x0
            cycled = False
            for _ in range(60):
                nxt, _ = syracuse_step(cur, a, b)
                if nxt in seen:
                    cycled = True
                    break
                seen.add(nxt)
                orbit.append(nxt)
                cur = nxt
            if cycled:
                n_cycled += 1

            # Factorize active states t >= 1
            facs_list: List[Tuple[int, Dict[int, int]]] = []
            for x in orbit[1:]:
                if x <= 1:
                    continue
                active_xs.append(x)
                facs = factorize(x)
                facs_list.append((x, facs))
                lx = math.log(x)
                n_steps_tot += 1
                sum_logx += lx
                if x.bit_length() > max_bits:
                    max_bits = x.bit_length()
                sum_omega += len(facs)
                sum_ek_raw += math.log(lx) + MEISSEL_MERTENS
                sum_rad_rat += log_rad_of_factors(facs) / lx
                sum_pmax_rat += math.log(max(facs)) / lx

            for idx in range(len(facs_list) - 1):
                x1, f1 = facs_list[idx]
                x2, f2 = facs_list[idx + 1]
                n_pairs1 += 1
                sum_gcd1 += math.gcd(x1, x2)
                union_primes = set(f1.keys()) | set(f2.keys())
                lr12 = sum(math.log(p) for p in union_primes)
                sum_rad2_rat += lr12 / (math.log(x1) + math.log(x2))
                for p in probe_primes:
                    if p in f1:
                        inh1_den[p] += 1
                        if p in f2:
                            inh1_hit[p] += 1

            for idx in range(len(facs_list) - 2):
                _, f1 = facs_list[idx]
                _, f3 = facs_list[idx + 2]
                for p in probe_primes:
                    if p in f1:
                        inh2_den[p] += 1
                        if p in f3:
                            inh2_hit[p] += 1

        mean_lgx = sum_logx / n_steps_tot
        mean_om = sum_omega / n_steps_tot
        mean_ek_raw = sum_ek_raw / n_steps_tot
        mean_ek_cop = mean_ek_raw - coprime_shift
        mean_rad = sum_rad_rat / n_steps_tot
        mean_pmax = sum_pmax_rat / n_steps_tot
        mean_gcd1 = sum_gcd1 / n_pairs1
        mean_rad2 = sum_rad2_rat / n_pairs1
        map_active_xs[name] = active_xs

        inh1_table[name] = {p: (inh1_hit[p], inh1_den[p]) for p in probe_primes}
        inh2_table[name] = {p: (inh2_hit[p], inh2_den[p]) for p in probe_primes}

        print(
            f"  {name:<10s} {n_steps_tot:5d} {n_cycled:3d} {mean_lgx:8.3f} {max_bits:5d} | "
            f"{mean_om:6.3f} {mean_ek_raw:6.3f} {mean_ek_cop:6.3f} {mean_om - mean_ek_cop:+6.3f} | "
            f"{mean_rad:7.4f} {mean_pmax:7.4f} | {mean_gcd1:6.3f} {mean_rad2:8.4f}"
        )

    # Exact scale-distribution-matched random coprime controls (matching empirical x_t scales of 3n+1 and 5n+1)
    for ctrl_name, mod_excl, ref_xs in [
        ("Rand(6)*", 6, map_active_xs["3n+1"]),
        ("Rand(10)*", 10, map_active_xs["5n+1"]),
    ]:
        cop_shift = (0.5 + 1.0 / 3.0) if mod_excl == 6 else (0.5 + 1.0 / 5.0)
        sample_xs: List[Tuple[int, Dict[int, int]]] = []
        max_b_c = 0
        for x_ref in ref_xs[::2]:  # ~2500-3000 exact scale-matched samples
            lo_c = max(5, (2 * x_ref) // 3)
            hi_c = max(lo_c + 20, (3 * x_ref) // 2)
            while True:
                v = rng.randint(lo_c, hi_c)
                if math.gcd(v, mod_excl) == 1:
                    sample_xs.append((v, factorize(v)))
                    if v.bit_length() > max_b_c:
                        max_b_c = v.bit_length()
                    break
        n_c = len(sample_xs)
        m_lgx = sum(math.log(x) for x, _ in sample_xs) / n_c
        m_om = sum(len(f) for _, f in sample_xs) / n_c
        m_ek = sum(math.log(math.log(x)) + MEISSEL_MERTENS for x, _ in sample_xs) / n_c
        m_ekc = m_ek - cop_shift
        m_rad = sum(log_rad_of_factors(f) / math.log(x) for x, f in sample_xs) / n_c
        m_pm = sum(math.log(max(f)) / math.log(x) for x, f in sample_xs) / n_c
        g1_s = 0
        r2_s = 0.0
        for idx in range(n_c - 1):
            x1, f1 = sample_xs[idx]
            x2, f2 = sample_xs[idx + 1]
            g1_s += math.gcd(x1, x2)
            r2_s += sum(math.log(p) for p in (set(f1) | set(f2))) / (math.log(x1) + math.log(x2))
        print(
            f"  {ctrl_name:<10s} {n_c:5d}   - {m_lgx:8.3f} {max_b_c:5d} | "
            f"{m_om:6.3f} {m_ek:6.3f} {m_ekc:6.3f} {m_om - m_ekc:+6.3f} | "
            f"{m_rad:7.4f} {m_pm:7.4f} | {g1_s / (n_c - 1):6.3f} {r2_s / (n_c - 1):8.4f}"
        )

    print("\n[2A-ii] 1-Step & 2-Step Prime Inheritance P(p | x_{t+1} | p | x_t) and P(p | x_{t+2} | p | x_t):")
    print(
        f"  {'Map':<8s} | {'1-step p=5':>10s} {'p=7':>8s} {'p=11':>8s} {'p=13':>8s} | "
        f"{'2-step p=5':>10s} {'p=7':>8s} {'p=11':>8s} {'p=13':>8s}"
    )
    print("  " + "-" * 86)
    for name, _, _ in maps:
        s1 = [
            f"{inh1_table[name][p][0] / max(1, inh1_table[name][p][1]):.4f}"
            for p in probe_primes
        ]
        s2 = [
            f"{inh2_table[name][p][0] / max(1, inh2_table[name][p][1]):.4f}"
            for p in probe_primes
        ]
        print(
            f"  {name:<8s} | {s1[0]:>10s} {s1[1]:>8s} {s1[2]:>8s} {s1[3]:>8s} | "
            f"{s2[0]:>10s} {s2[1]:>8s} {s2[2]:>8s} {s2[3]:>8s}"
        )
    print(
        f"  {'Indep':<8s} | {1/5:10.4f} {1/7:8.4f} {1/11:8.4f} {1/13:8.4f} | "
        f"{1/5:10.4f} {1/7:8.4f} {1/11:8.4f} {1/13:8.4f}"
    )

    # --- 2B: Exact Cycle-Radical (ABC-Style) Signature on Real & Rational Cycles ---
    print("\n[2B-i] Exact Cycle-Radical (ABC-Style) Signatures on All Known Real Integer Cycles vs Random Matched Lists:")
    real_cycles_spec = [
        ("3n+1", 3, 1, [1]),
        ("3n-1", 3, -1, [1, 5, 17]),
        ("3n+5", 3, 5, [1, 5, 19, 23, 187]),
        ("5n+1", 5, 1, [1, 13, 17]),
    ]
    print(
        f"  {'Map':<5s} {'Seed':>4s} {'K':>2s} {'S':>2s} {'|D|':>9s} | "
        f"{'lg(P)':>7s} {'lg(radP)':>8s} {'rad/P':>7s} {'Rand_r/P':>8s} | "
        f"{'q_cyc(6)':>8s} {'Rand_q6':>8s} {'q_ABC':>6s}"
    )
    print("  " + "-" * 100)

    for name, a, b, seeds in real_cycles_spec:
        for seed in seeds:
            xs, K, S = trace_real_cycle(seed, a, b)
            D_abs = abs((1 << S) - (a ** K))
            # Verify exact cycle identity: |D| * x_0 == Q_b(A) where Q_b = b * Q(A)
            # Factorize product P = prod x_i and 6 * |D| * P
            P_facs: Dict[int, int] = {}
            log_P = 0.0
            for x in xs:
                log_P += math.log(x)
                for p, e in factorize(x).items():
                    P_facs[p] = P_facs.get(p, 0) + e
            log_rad_P = log_rad_of_factors(P_facs)
            rad_ratio_str = f"{log_rad_P / log_P:7.4f}" if log_P > 0.0 else "    n/a"

            D_facs = factorize(D_abs)
            # rad(6 * |D| * P) and standard ABC rad(2*a * |D|)
            rad6_primes = set(P_facs.keys()) | set(D_facs.keys()) | {2, 3}
            log_rad6_DP = sum(math.log(p) for p in rad6_primes)
            q_cyc6 = (S * math.log(2.0)) / log_rad6_DP

            rad_abc_primes = set(D_facs.keys()) | {2, a}
            q_abc = (S * math.log(2.0)) / sum(math.log(p) for p in rad_abc_primes)

            # Matched random non-cycle integer lists (200 trials, same K & element scale, gcd(x, 2a)=1)
            if log_P > 0.0:
                mod_ex = 2 * a
                rr_acc = 0.0
                rq_acc = 0.0
                n_mc = 200
                for _ in range(n_mc):
                    rp: Dict[int, int] = {}
                    lp = 0.0
                    for x in xs:
                        if x <= 3:
                            rx = x
                        else:
                            lo_r = max(5, x // 2)
                            hi_r = max(lo_r + 20, 2 * x)
                            while True:
                                cand = rng.randint(lo_r, hi_r)
                                if math.gcd(cand, mod_ex) == 1:
                                    rx = cand
                                    break
                        lp += math.log(rx)
                        for p, e in factorize(rx).items():
                            rp[p] = rp.get(p, 0) + e
                    rr_acc += log_rad_of_factors(rp) / lp
                    r6 = set(rp.keys()) | set(D_facs.keys()) | {2, 3}
                    rq_acc += (S * math.log(2.0)) / sum(math.log(p) for p in r6)
                rand_rr_str = f"{rr_acc / n_mc:8.4f}"
                rand_q6_str = f"{rq_acc / n_mc:8.4f}"
            else:
                rand_rr_str = "     n/a"
                rand_q6_str = "     n/a"

            print(
                f"  {name:<5s} {seed:4d} {K:2d} {S:2d} {D_abs:9d} | "
                f"{log_P:7.2f} {log_rad_P:8.2f} {rad_ratio_str} {rand_rr_str} | "
                f"{q_cyc6:8.4f} {rand_q6_str} {q_abc:6.3f}"
            )

    # --- 2B-ii: Rational Cycles Q(A)/D at (5, 8), (7, 11), (12, 19) ---
    print("\n[2B-ii] Exact Rational-Cycle Radical Signatures Q(A)/D at (K, S) in {(5,8), (7,11), (12,19)}:")
    print(
        f"  {'(K,S)':<7s} {'|D|':>6s} {'cycs':>6s} {'int_c':>5s} | "
        f"{'med_r/P':>7s} {'min_r/P':>7s} {'max_r/P':>7s} {'Rand_r/P':>8s} | "
        f"{'med_q6':>7s} {'max_q6':>7s} {'Rand_q6':>7s}"
    )
    print("  " + "-" * 96)

    for K, S, lim in [(5, 8, None), (7, 11, None), (12, 19, 60)]:
        necks = generate_necklaces(K, S, limit=lim, rng=rng)
        D_abs = abs((1 << S) - (3 ** K))
        D_facs = factorize(D_abs)
        rad_rats: List[float] = []
        q6_vals: List[float] = []
        q6_fullD_vals: List[float] = []
        int_cycles = 0
        sample_scales: List[int] = []

        for comp in necks:
            red_nums, red_den, _ = rational_cycle_numerators(comp)
            if red_den == 1:
                int_cycles += 1
            P_facs: Dict[int, int] = {}
            log_P = 0.0
            for p_num in red_nums:
                log_P += math.log(p_num)
                for p, e in factorize(p_num).items():
                    P_facs[p] = P_facs.get(p, 0) + e
            rad_rats.append(log_rad_of_factors(P_facs) / log_P)
            den_facs = factorize(red_den)
            r6_red = set(P_facs.keys()) | set(den_facs.keys()) | {2, 3}
            q6_vals.append((S * math.log(2.0)) / sum(math.log(p) for p in r6_red))
            r6_full = set(P_facs.keys()) | set(D_facs.keys()) | {2, 3}
            q6_fullD_vals.append((S * math.log(2.0)) / sum(math.log(p) for p in r6_full))
            if not sample_scales and red_den > 1:
                sample_scales = red_nums

        # Matched random integer lists of length K at same scale (gcd(x, 6) = 1)
        rand_rr = 0.0
        rand_q6 = 0.0
        n_mc = 100
        for _ in range(n_mc):
            rp: Dict[int, int] = {}
            lp = 0.0
            for x_ref in sample_scales:
                lo_r = max(5, x_ref // 2)
                hi_r = max(lo_r + 20, 2 * x_ref)
                while True:
                    cand = rng.randint(lo_r, hi_r)
                    if math.gcd(cand, 6) == 1:
                        break
                lp += math.log(cand)
                for p, e in factorize(cand).items():
                    rp[p] = rp.get(p, 0) + e
            rand_rr += log_rad_of_factors(rp) / lp
            r6 = set(rp.keys()) | set(D_facs.keys()) | {2, 3}
            rand_q6 += (S * math.log(2.0)) / sum(math.log(p) for p in r6)

        rad_sorted = sorted(rad_rats)
        q6_sorted = sorted(q6_fullD_vals)
        tag = f"all({len(necks)})" if lim is None else f"smp({len(necks)})"
        print(
            f"  ({K:2d},{S:2d}) {D_abs:6d} {tag:>6s} {int_cycles:5d} | "
            f"{rad_sorted[len(rad_sorted)//2]:7.4f} {rad_sorted[0]:7.4f} {rad_sorted[-1]:7.4f} {rand_rr/n_mc:8.4f} | "
            f"{q6_sorted[len(q6_sorted)//2]:7.4f} {q6_sorted[-1]:7.4f} {rand_q6/n_mc:7.4f}"
        )

    print(f"\n  [Exp 2 elapsed: {time.time() - t0:.2f}s]")


def main() -> None:
    t_all = time.time()
    run_exp1()
    run_exp2()
    print(f"\nTOTAL WAVE 65A RUNTIME: {time.time() - t_all:.2f}s")


if __name__ == "__main__":
    main()
