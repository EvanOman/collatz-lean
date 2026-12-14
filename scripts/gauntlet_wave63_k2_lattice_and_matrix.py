#!/usr/bin/env python3
"""Wave 63 Track 2: Exact k=2/k=3 Black-Triangle Lattice Gauntlet,
Master Theorem 7 Lemma C / K-Tail Stress Test at j = c*sqrt(L),
and Continent 29 3x3 & 4x4 Natural/Arctic Matrix Interpretation Shadowing Probe.

Pure Python 3 standard library only; zero Lean edits; target runtime < 25s.

Experiment 1 (Simultaneous Black-Triangle Lattice & Multi-Triangle Walk-Sum):
  1A. Exact integer LLL (de Weger Bareiss) + Fincke-Pohst box enumeration on:
      - k = 1 (2D), k = 2 (3D) across 40 representative cell pairs in L in {128, 256}
        (Delta J in {10, 20, 40}, critical slope J_i = floor(n_i / log2 3))
        at X in {2^16, 2^24, 2^32}, eps = 2^-10, verifying Vol/det = 2^{k+1} eps^k X 3^{-sum d_i}
        and comparing genuine coprime max(d_1 + d_2) against k = 1 max(d_1) and log_3(X).
      - CSR anti-diagonal slope control (n_i = L - floor(J_i log2 3)) testing X_1 != X_2
        filtering against degenerate single-triangle stays.
      - k = 3 (4D) exact LLL across 12 cell triples at X in {2^32, 2^40, 2^48}.
  1B. Direct multi-triangle walk-sum scan on 200 exact uniform E_{K*(L)}(L) bulk
      skeleton walks per (L, c) across L in {128, 256, 512} and 100 frequencies c
      spanning |c| in [1, 2^40], measuring T_black, ell_max, and distinct triangles m_tri.

Experiment 2 (Master Theorem 7 Lemma C & Geometric K-Tail Stress Test at j = c*sqrt(L)):
  Exact 1D prefix-positive DP for L in {64, 128, 256, 512, 1024} and
  C_0 = floor(c_K * sqrt(L)), c_K in {0.1, 0.25, 0.5, 1.0}:
  - Exact K-tail fraction sum_{K > K* + C_0} |E_K(L)| / |E_1(L)| vs Theorem 6c target
    2^{-kappa j} (L/(L+j))^{3/2} at j = floor(c*sqrt(L)).
  - Exact binomial floor ratio P(Bin(L, alpha) = K* + C_0) / P(Bin(L, alpha) = K*),
    exact Cycle-Lemma bulk-domination ratio |E_K(L)| / (L^{-1} C(L, K)),
    and exact Lemma C constants C_C^{exact}(C_0) and C_C^{CL}(C_0).

Experiment 3 (Continent 29 3x3 & 4x4 Natural/Arctic Matrix Shadowing Probe):
  3A. Exact finite shadowing trajectories in the 11-rule mixed-base Collatz SRS
      for x_k = 2^{N-k} * 3^k - 1 (N in {4, 6, 8, 10, 12}) and the expanding rational
      cycle x_A = -19/11 (K=3, S=4, 3^3 > 2^4), tracking exact word structure,
      rewrite lengths, and per-rule firing histograms.
  3B. 2,000 structured & random 3x3 and 4x4 natural ({0,1,2}) and arctic ({-inf,0,1,2})
      upper-triangular and general matrix interpretations tested for 11-rule compatibility
      (weak on all 11, strict on >= 1 firing rule) and direct shadowing-chain monotonicity.
"""

from __future__ import annotations

import bisect
from collections import Counter
from fractions import Fraction
import math
import random
import time
from typing import Dict, List, Optional, Sequence, Tuple


LOG2_3 = math.log2(3.0)
LOG3_2 = 1.0 / LOG2_3  # alpha = log_3(2) ~= 0.6309297535714575
ALPHA = LOG3_2
Q_PROB = 1.0 - ALPHA   # 1 - alpha ~= 0.3690702464285425
H2_ALPHA = -(ALPHA * math.log2(ALPHA) + Q_PROB * math.log2(Q_PROB))
KAPPA = 1.0 - H2_ALPHA  # ~= 0.05004453...
EPS_SHIFT = 10          # eps = 2^-10
EPS = 1.0 / (1 << EPS_SHIFT)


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
    """Exact integer LLL (de Weger's fraction-free algorithm) on row basis.

    Returns (B, lam, D) where:
      - B[i] are the reduced integer basis vectors,
      - D[0] = 1 and D[k] = det(<B[r], B[s]>)_{0 <= r,s < k} > 0,
      - lam[i][j] = D[j+1] * mu_{i,j} (exact integers for 0 <= j < i < n).
    """
    n = len(basis_in)
    dim = len(basis_in[0])
    B = [row[:] for row in basis_in]
    lam = [[0] * n for _ in range(n)]
    D = [1] * (n + 1)

    # Initial exact Gram-Schmidt (Bareiss)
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


def find_genuine_box_hit(
    n_list: Sequence[int],
    J_list: Sequence[int],
    d_list: Sequence[int],
    X: int,
    max_nodes: int = 1200,
    require_primitive: bool = True,
    forbid_same_triangle: bool = True,
) -> Tuple[Optional[Tuple[int, Tuple[int, ...]]], bool]:
    """Search Lambda_k = {(c, r_1,...,r_k): c = r_i 2^{n_i} mod 3^{J_i + d_i}}
    inside |c| <= X, 0 < |r_i| < eps * 3^{J_i} using exact integer LLL + Fincke-Pohst.

    Returns (hit, certified_exhaustive) where hit is (c, (r_1,...,r_k)) or None.
    """
    k = len(n_list)
    dim = k + 1
    J_max = max(J_list)

    # Exact integer scaling so that box is |v_0| <= W_denom, |v_i| < W_denom:
    #   v_0 = c * w_0,  v_i = r_i * w_i
    #   w_0 = 3^{J_max},  w_i = X * 2^{EPS_SHIFT} * 3^{J_max - J_i},  W_denom = X * 3^{J_max}
    pow3_Jmax = 3 ** J_max
    W_denom = X * pow3_Jmax
    weights = [pow3_Jmax] + [(X << EPS_SHIFT) * (3 ** (J_max - J_i)) for J_i in J_list]

    M_list = [3 ** (J_list[i] + d_list[i]) for i in range(k)]
    a_list = [pow(2, -n_list[i], M_list[i]) for i in range(k)]

    # Build exact scaled basis rows
    basis: List[List[int]] = []
    row0 = [weights[0]] + [weights[i + 1] * a_list[i] for i in range(k)]
    basis.append(row0)
    for i in range(k):
        row = [0] * dim
        row[i + 1] = weights[i + 1] * M_list[i]
        basis.append(row)

    B, lam, D = exact_lll_int(basis)

    # Exact float ratios mu[i][j] and norm2_star[j] / W_denom^2 for Fincke-Pohst branching
    W2 = W_denom * W_denom
    mu_f = [[0.0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i):
            mu_f[i][j] = lam[i][j] / D[j + 1]
    # Scale norm2_star by 1 / W_denom^2 using exact integer ratio -> float
    r2_star = [0.0] * dim
    for j in range(dim):
        # D[j+1] / (D[j] * W_denom^2)
        num = D[j + 1]
        den = D[j] * W2
        # Avoid float overflow on big ints via bit-length scaling
        nb = num.bit_length()
        db = den.bit_length()
        shift = max(0, max(nb, db) - 100)
        r2_star[j] = (num >> shift) / max(1, (den >> shift)) if shift > 0 else num / den
        if r2_star[j] == 0.0:
            # Very tiny norm^2 relative to W^2 -> compute via exact log
            r2_star[j] = math.exp(math.log(num) - math.log(den))

    # Helper to test an integer coordinate vector u
    def check_u(u: List[int]) -> Optional[Tuple[int, Tuple[int, ...]]]:
        v0 = 0
        for idx in range(dim):
            if u[idx]:
                v0 += u[idx] * B[idx][0]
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
                if u[idx]:
                    vi += u[idx] * B[idx][i + 1]
            vi *= sign
            if vi == 0 or abs(vi) >= W_denom:
                return None
            r_i = vi // weights[i + 1]
            if r_i == 0:
                return None
            rs.append(r_i)
        if require_primitive:
            g = c
            for r_i in rs:
                g = math.gcd(g, abs(r_i))
            if g != 1:
                return None
        if forbid_same_triangle and k >= 2:
            # Check X_i = r_i * 2^{n_i} all pairwise distinct
            # Compare r_i * 2^{n_i - n_min} to avoid oversized shifts
            n_min = min(n_list)
            xs = [rs[i] << (n_list[i] - n_min) for i in range(k)]
            if len(set(xs)) < k:
                return None
        # Independent exact congruence & box verification
        for i in range(k):
            assert abs(rs[i]) * (1 << EPS_SHIFT) < (3 ** J_list[i])
            assert (rs[i] * pow(2, n_list[i], M_list[i]) - c) % M_list[i] == 0
        return (c, tuple(rs))

    # Quick check of basis vectors first
    for i in range(dim):
        u_unit = [0] * dim
        u_unit[i] = 1
        hit = check_u(u_unit)
        if hit is not None:
            return hit, True

    # Schnorr-Euchner / Fincke-Pohst enumeration inside ||v/W||_2^2 <= dim * 1.0001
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
        # Cap local integer enumeration if radius is huge (far below Minkowski threshold)
        lo = int(math.floor(center - span))
        hi = int(math.ceil(center + span))
        if hi - lo > 60:
            exhausted = False
            lo = c_int - 30
            hi = c_int + 30
        # Traverse outward from c_int (Schnorr-Euchner order)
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
                if found is not None or not exhausted:
                    return
        u[level] = 0

    dfs(dim - 1, 0.0)
    return found, exhausted


# ============================================================================
# Shared Exact 1D Prefix-Positive DP for E_K(L) & Bulk Sampling
# ============================================================================

def k_star(L: int) -> int:
    """Smallest K with 3^K > 2^L."""
    target = 1 << L
    k = 0
    p = 1
    while p <= target:
        k += 1
        p *= 3
    return k


def build_ek_dp(L: int, max_K: Optional[int] = None) -> Tuple[List[List[int]], List[int], List[int]]:
    """Exact forward DP for admissible words of length s with weight k.

    Returns (dp_layers, k_min, B) where dp_layers[s][k] = |E_k(s)| for 0 <= s <= L.
    """
    if max_K is None:
        max_K = L
    pow3 = [3 ** k for k in range(max_K + 2)]
    pow2 = [1 << s for s in range(L + 2)]

    k_min = [0] * (L + 1)
    kc = 0
    for s in range(1, L + 1):
        while pow3[kc] <= pow2[s]:
            kc += 1
        k_min[s] = kc

    B = [0] * (max_K + 1)
    sc = 0
    for j in range(1, max_K + 1):
        while (1 << (sc + 1)) < pow3[j]:
            sc += 1
        B[j] = sc

    dp_layers: List[List[int]] = [[1]]
    for s in range(1, L + 1):
        prev = dp_layers[-1]
        km = k_min[s]
        hi = min(s, max_K)
        cur = [0] * (hi + 1)
        plen = len(prev)
        for k in range(km, hi + 1):
            v = prev[k] if k < plen else 0
            if k - 1 < plen:
                v += prev[k - 1]
            cur[k] = v
        dp_layers.append(cur)

    return dp_layers, k_min, B


def build_backward_dp_for_K(
    L: int,
    K: int,
    k_min: Sequence[int],
    s_stop: int = 0,
) -> Dict[int, List[int]]:
    """Exact backward DP rev[s][k] = # admissible continuations from (s, k) to (L, K)."""
    rev: Dict[int, List[int]] = {}
    cur = [0] * (K + 1)
    cur[K] = 1
    rev[L] = cur
    for s in range(L - 1, s_stop - 1, -1):
        km = k_min[s]
        hi = min(s, K)
        nxt = [0] * (K + 1)
        for k in range(km, hi + 1):
            v = cur[k]
            if k + 1 <= K:
                v += cur[k + 1]
            nxt[k] = v
        cur = nxt
        rev[s] = cur
    return rev


# ============================================================================
# EXPERIMENT 1: Exact k=2 & k=3 Lattice Gauntlet + Multi-Triangle Walk-Sum
# ============================================================================

def run_exp1() -> None:
    t0 = time.time()
    print("=" * 94)
    print("EXPERIMENT 1: EXACT k=2 & k=3 BLACK-TRIANGLE LATTICE GAUNTLET + MULTI-TRIANGLE WALK-SUM")
    print("=" * 94)

    # --- 1A: Exact 3D LLL (k=2) vs 2D LLL (k=1) across 40 cell pairs ---
    t1a = time.time()

    def cell_from_J(J: int) -> Tuple[int, int]:
        """Exact critical-slope cell (n, J) with floor(n / log2 3) == J."""
        n = math.ceil(J * LOG2_3)
        while int(n / LOG2_3) < J:
            n += 1
        while int(n / LOG2_3) > J:
            n -= 1
        assert int(n / LOG2_3) == J
        return (n, J)

    # 40 representative pairs inside L in {128, 256} across Delta J in {10, 20, 40}
    pairs_pos: List[Tuple[int, int, int, int, int, int]] = []  # (L, dJ, n1, J1, n2, J2)
    # 20 pairs in L = 128 (J <= 80)
    j1_128 = {
        10: [22, 26, 30, 34, 38, 42, 48],
        20: [20, 25, 30, 35, 40, 46, 52],
        40: [20, 23, 26, 29, 32, 36],
    }
    for dJ, js in j1_128.items():
        for J1 in js:
            J2 = J1 + dJ
            n1, _ = cell_from_J(J1)
            n2, _ = cell_from_J(J2)
            assert n2 <= 128
            pairs_pos.append((128, dJ, n1, J1, n2, J2))

    # 20 pairs in L = 256 (J <= 161)
    j1_256 = {
        10: [44, 56, 68, 80, 92, 108, 124],
        20: [42, 54, 66, 78, 94, 110, 126],
        40: [40, 52, 66, 80, 96, 112],
    }
    for dJ, js in j1_256.items():
        for J1 in js:
            J2 = J1 + dJ
            n1, _ = cell_from_J(J1)
            n2, _ = cell_from_J(J2)
            assert n2 <= 256
            pairs_pos.append((256, dJ, n1, J1, n2, J2))

    assert len(pairs_pos) == 40

    # Self-test exact LLL on a tiny lattice first (det = 81^2 => Gram det D[3] = 81^4)
    B_test, lam_test, D_test = exact_lll_int([[1, 17, 29], [0, 81, 0], [0, 0, 81]])
    assert D_test[3] == (81 * 81) ** 2

    X_list = [1 << 16, 1 << 24, 1 << 32]
    print("\n[1A-i] Exact k=1 (2D) vs k=2 (3D) Simultaneous Black-Triangle Lattice Hunt (40 pairs, eps = 2^-10):")
    print("       (Comparing balanced-only split d1=floor(s/2), d2=ceil(s/2) AND multi-split max across 5 splits)")
    print(
        f"  {'X':>6s} {'log3(X)':>8s} {'log3(eX)':>9s} {'log3(e2X)':>10s} | "
        f"{'k1_med':>6s} {'k1_max':>6s} {'k1/lg3X':>8s} | "
        f"{'bal_h':>5s} {'bal_md':>6s} {'bal_mx':>6s} | "
        f"{'k2_hit':>6s} {'k2_md':>5s} {'k2_mx':>5s} {'k2/lg3X':>8s} {'cert%':>6s}"
    )
    print("  " + "-" * 110)

    k2_witnesses: Dict[int, Tuple[int, int, int, int, int, int, int, int, Tuple[int, Tuple[int, int]]]] = {}
    for X in X_list:
        log3_X = math.log(X, 3.0)
        log3_eX = math.log(EPS * X, 3.0)
        log3_e2X = math.log(EPS * EPS * X, 3.0)
        k1_maxes: List[int] = []
        k2_bal_maxes: List[int] = []
        k2_maxes: List[int] = []
        k2_bal_hits = 0
        k2_hits_ge0 = 0
        k2_certified = 0
        best_k2_val = -1
        best_witness = None

        s_start = max(0, int(math.floor(log3_e2X)) - 1)
        d1_start = max(0, int(math.floor(log3_eX)) - 1)

        for L_val, dJ, n1, J1, n2, J2 in pairs_pos:
            # Exact k=1 max d_1 on cell (n1, J1)
            best_d1 = -1
            for d1 in range(d1_start, int(math.ceil(log3_eX)) + 7):
                hit, _ = find_genuine_box_hit([n1], [J1], [d1], X, max_nodes=800)
                if hit is not None:
                    best_d1 = d1
                else:
                    if best_d1 >= 0 or d1 > log3_eX + 3:
                        break
            if best_d1 < 0:
                for d1 in range(d1_start - 1, -1, -1):
                    hit, _ = find_genuine_box_hit([n1], [J1], [d1], X, max_nodes=800)
                    if hit is not None:
                        best_d1 = d1
                        break
            k1_maxes.append(best_d1)

            # Exact k=2 max (d1 + d2) — track both balanced-only AND 5-split union
            best_bal = -1
            best_s = -1
            best_hit_info = None
            all_cert = True
            for s in range(s_start, int(math.ceil(max(0.0, log3_e2X))) + 7):
                da_b, db_b = s // 2, s - s // 2
                hit_b, cert_b = find_genuine_box_hit([n1, n2], [J1, J2], [da_b, db_b], X, max_nodes=1200)
                if hit_b is not None:
                    best_bal = s
                    found_s = True
                    best_s = s
                    best_hit_info = (L_val, dJ, n1, J1, n2, J2, da_b, db_b, hit_b)
                else:
                    if not cert_b:
                        all_cert = False
                    found_s = False
                    other_splits = sorted({(0, s), (s, 0)} | ({(s // 3, s - s // 3), (s - s // 3, s // 3)} if s >= 3 else set()) - {(da_b, db_b)})
                    for da, db in other_splits:
                        hit, cert = find_genuine_box_hit([n1, n2], [J1, J2], [da, db], X, max_nodes=1200)
                        if hit is not None:
                            found_s = True
                            best_s = s
                            best_hit_info = (L_val, dJ, n1, J1, n2, J2, da, db, hit)
                            break
                        if not cert:
                            all_cert = False
                if not found_s:
                    if best_s >= 0 or s > max(0.0, log3_e2X) + 2:
                        break
            if best_s < 0 and s_start > 0:
                for s in range(s_start - 1, -1, -1):
                    da_b, db_b = s // 2, s - s // 2
                    hit, _ = find_genuine_box_hit([n1, n2], [J1, J2], [da_b, db_b], X, max_nodes=1200)
                    if hit is not None:
                        best_s = s
                        best_bal = s
                        best_hit_info = (L_val, dJ, n1, J1, n2, J2, da_b, db_b, hit)
                        break

            if best_bal >= 0:
                k2_bal_hits += 1
                k2_bal_maxes.append(best_bal)
            if best_s >= 0:
                k2_hits_ge0 += 1
                k2_maxes.append(best_s)
                if best_s > best_k2_val and best_hit_info is not None:
                    best_k2_val = best_s
                    best_witness = best_hit_info
            if all_cert:
                k2_certified += 1

        k1_sorted = sorted(k1_maxes)
        k1_med = k1_sorted[len(k1_sorted) // 2]
        k1_mx = max(k1_maxes)
        bal_md_str = f"{sorted(k2_bal_maxes)[len(k2_bal_maxes) // 2]:6d}" if k2_bal_maxes else "  none"
        bal_mx_str = f"{max(k2_bal_maxes):6d}" if k2_bal_maxes else "  none"
        if k2_maxes:
            k2_sorted = sorted(k2_maxes)
            k2_med_str = f"{k2_sorted[len(k2_sorted) // 2]:5d}"
            k2_mx = max(k2_maxes)
            k2_mx_str = f"{k2_mx:5d}"
            k2_rat_str = f"{k2_mx / log3_X:8.4f}"
        else:
            k2_med_str = " none"
            k2_mx_str = " none"
            k2_rat_str = "     n/a"

        print(
            f"  2^{X.bit_length()-1:2d}  {log3_X:8.3f} {log3_eX:9.3f} {log3_e2X:10.3f} | "
            f"{k1_med:6d} {k1_mx:6d} {k1_mx / log3_X:8.4f} | "
            f"{k2_bal_hits:2d}/40 {bal_md_str} {bal_mx_str} | "
            f"{k2_hits_ge0:3d}/40 {k2_med_str} {k2_mx_str} {k2_rat_str} "
            f"{100.0 * k2_certified / 40.0:5.1f}%"
        )
        if best_witness is not None:
            k2_witnesses[X] = best_witness

    print("\n  Deepest genuine k=2 witnesses (c != 0, r1 != 0, r2 != 0, gcd=1, X1 != X2):")
    for X, w in k2_witnesses.items():
        L_val, dJ, n1, J1, n2, J2, da, db, (c, (r1, r2)) = w
        print(
            f"    X=2^{X.bit_length()-1}: L={L_val} dJ={dJ} (n1={n1},J1={J1},d1={da}) "
            f"(n2={n2},J2={J2},d2={db}) sum={da+db} | c={c} (log3={math.log(c,3):.2f})"
        )

    # --- 1A-ii: CSR Anti-Diagonal Slope Control (n_i = L - floor(J_i * log2 3)) ---
    # Here X1 = X2 single-triangle degeneracy is alive at Delta J = 10, X = 2^32!
    anti_pairs: List[Tuple[int, int, int, int, int, int]] = []
    for L_val, base_js in ((128, [22, 30]), (256, [44, 60, 76, 92])):
        for dJ in (10, 20, 40):
            for J1 in base_js:
                J2 = J1 + dJ
                n1 = L_val - int(math.floor(J1 * LOG2_3))
                n2 = L_val - int(math.floor(J2 * LOG2_3))
                if n2 >= 16 and n1 < L_val:
                    anti_pairs.append((L_val, dJ, n1, J1, n2, J2))
    anti_pairs = anti_pairs[:12]

    print(f"\n[1A-ii] CSR Anti-Diagonal Slope Control (n_i = L - floor(J_i log2 3), {len(anti_pairs)} pairs, X = 2^32):")
    X_ctrl = 1 << 32
    log3_e2_ctrl = math.log(EPS * EPS * X_ctrl, 3.0)
    max_s_filtered = -1
    max_s_unfiltered = -1
    degen_trapped = 0
    for L_val, dJ, n1, J1, n2, J2 in anti_pairs:
        # Filtered (forbid X1 == X2)
        bf = -1
        for s in range(6, 15):
            da, db = s // 2, s - s // 2
            hit, _ = find_genuine_box_hit([n1, n2], [J1, J2], [da, db], X_ctrl, forbid_same_triangle=True)
            if hit is not None:
                bf = s
            elif bf >= 0 or s > log3_e2_ctrl + 3:
                break
        if bf > max_s_filtered:
            max_s_filtered = bf
        # Unfiltered (allow X1 == X2 single-triangle) at d1=s, d2=0
        bu = -1
        for s in range(6, 17):
            hit, _ = find_genuine_box_hit([n1, n2], [J1, J2], [s, 0], X_ctrl, forbid_same_triangle=False)
            if hit is not None:
                c_u, (r1_u, r2_u) = hit
                if (r1_u << (n1 - n2)) == r2_u:
                    degen_trapped += 1
                bu = s
            elif s > 15:
                break
        if bu > max_s_unfiltered:
            max_s_unfiltered = bu
    print(
        f"  Anti-diagonal X=2^32 (log3(e^2 X) = {log3_e2_ctrl:.2f}, log3(X) = {math.log(X_ctrl, 3):.2f}): "
        f"genuine (X1!=X2) max(d1+d2) = {max_s_filtered}, unfiltered max = {max_s_unfiltered} "
        f"(degenerate X1==X2 hits caught: {degen_trapped})"
    )

    # --- 1A-iii: Exact k=3 (4D LLL) Minkowski Verification ---
    triples: List[Tuple[int, int, int, int, int, int]] = []
    for J1, dJ in [(24, 10), (30, 10), (40, 10), (50, 10), (24, 15), (36, 15),
                   (48, 15), (60, 15), (30, 20), (45, 20), (60, 20), (75, 20)]:
        n1, _ = cell_from_J(J1)
        n2, _ = cell_from_J(J1 + dJ)
        n3, _ = cell_from_J(J1 + 2 * dJ)
        triples.append((n1, J1, n2, J1 + dJ, n3, J1 + 2 * dJ))

    print(f"\n[1A-iii] Exact k=3 (4D LLL) Simultaneous 3-Triangle Minkowski Check ({len(triples)} triples, eps = 2^-10):")
    print(
        f"  {'X':>6s} {'log3(X)':>8s} {'log3(e3X)':>10s} | "
        f"{'hits':>6s} {'k3_med':>6s} {'k3_max':>6s} {'k3/lg3X':>8s} {'k3-e3X':>7s}"
    )
    print("  " + "-" * 68)
    for X3 in (1 << 32, 1 << 40, 1 << 48):
        lg3_X3 = math.log(X3, 3.0)
        lg3_e3X = math.log((EPS ** 3) * X3, 3.0)
        s0 = max(0, int(math.floor(lg3_e3X)) - 1)
        vals3: List[int] = []
        for n1, J1, n2, J2, n3, J3 in triples:
            bs = -1
            for s in range(s0, int(math.ceil(max(0.0, lg3_e3X))) + 5):
                d1 = s // 3
                d2 = (s - d1) // 2
                d3 = s - d1 - d2
                hit, _ = find_genuine_box_hit([n1, n2, n3], [J1, J2, J3], [d1, d2, d3], X3, max_nodes=1200)
                if hit is not None:
                    bs = s
                elif bs >= 0 or s > max(0.0, lg3_e3X) + 2:
                    break
            if bs >= 0:
                vals3.append(bs)
        med3 = sorted(vals3)[len(vals3) // 2] if vals3 else -1
        mx3 = max(vals3) if vals3 else -1
        print(
            f"  2^{X3.bit_length()-1:2d}  {lg3_X3:8.3f} {lg3_e3X:10.3f} | "
            f"{len(vals3):2d}/{len(triples):2d}  {med3:6d} {mx3:6d} {mx3 / lg3_X3:8.4f} {mx3 - lg3_e3X:+7.2f}"
        )

    print(f"  [Exp 1A elapsed: {time.time() - t1a:.2f}s]")

    # --- 1B: Direct Multi-Triangle Walk-Sum Scan on Real CSR Walks ---
    t1b = time.time()
    rng = random.Random(6301)

    # Construct 100 frequencies spanning |c| in [1, 2^40]
    freqs_by_bucket: List[Tuple[str, List[int]]] = []
    small_odd = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 37, 45, 65, 121]
    pow_pm1: List[int] = []
    for b in (8, 10, 12, 16, 20, 24, 28, 32, 36, 40):
        pow_pm1.append((1 << b) - 1)
        pow_pm1.append((1 << b) + 1)

    seen_c = set(small_odd) | set(pow_pm1)
    rand_buckets: Dict[int, List[int]] = {}
    for b in (10, 20, 30, 40):
        lst: List[int] = []
        lo_b = (1 << (b - 1)) | 1
        hi_b = (1 << b) - 1
        while len(lst) < 15:
            cand = rng.randrange(lo_b, hi_b + 1, 2)
            if cand not in seen_c:
                seen_c.add(cand)
                lst.append(cand)
        rand_buckets[b] = lst

    freqs_by_bucket = [
        ("small_odd", small_odd),
        ("2^b +- 1", pow_pm1),
        ("rand_10b", rand_buckets[10]),
        ("rand_20b", rand_buckets[20]),
        ("rand_30b", rand_buckets[30]),
        ("rand_40b", rand_buckets[40]),
    ]
    all_freqs = [c for _, lst in freqs_by_bucket for c in lst]
    assert len(all_freqs) == 100

    print("\n[1B] Direct Multi-Triangle Walk-Sum Scan on Real Uniform E_{K*(L)}(L) Bulk Skeleton Walks:")
    print("     (100 frequencies in [1, 2^40] x 200 independent bulk walks per (L, c), eps = 2^-10)")

    for L in (128, 256, 512):
        K = k_star(L)
        j1 = 2 * ((K + 7) // 8)     # even index ~ K/4
        j2 = 2 * (K // 4)           # even index ~ K/2
        N_steps = (j2 - j1) // 2 + 1
        J_list_walk = [j1 + 2 * m + 2 for m in range(N_steps)]
        J_max_walk = J_list_walk[-1]

        # Build exact DP tables to sample 100% exact uniform E_K(L) bulk skeleton paths
        dp_layers, k_min, B_arr = build_ek_dp(L, K)
        rev = build_backward_dp_for_K(L, K, k_min, s_stop=j1)

        # Exact marginal CDF for position x = i_{j1} of the (j1+1)-th one (0-indexed)
        b_j1 = min(B_arr[j1], L - (K - j1))
        xs_start: List[int] = []
        weights_start: List[int] = []
        for x in range(j1, b_j1 + 1):
            w_x = dp_layers[x][j1] * rev[x + 1][j1 + 1]
            if w_x > 0:
                xs_start.append(x)
                weights_start.append(w_x)
        tot_w = sum(weights_start)
        assert tot_w == dp_layers[L][K], f"DP marginal mismatch at L={L}"
        cdf_start: List[float] = []
        acc = 0.0
        for w_x in weights_start:
            acc += w_x / tot_w
            cdf_start.append(acc)
        cdf_start[-1] = 1.0

        # Precompute exact p_one[s][k] = rev[s+1][k+1] / rev[s][k] in bulk
        b_j2 = min(B_arr[j2], L - (K - j2))
        p_one: Dict[Tuple[int, int], float] = {}
        for s in range(j1 + 1, b_j2 + 2):
            rs = rev[s]
            rs1 = rev[s + 1]
            for k in range(max(k_min[s], j1 + 1), min(s, j2) + 1):
                denom = rs[k]
                if denom > 0:
                    p_one[(s, k)] = rs1[k + 1] / denom

        # Precompute mod3_J, half_3J, thresh_3J, and inv2(n_0) mod 3^{J_max_walk}
        mod_max = 3 ** J_max_walk
        mod_J = [3 ** J for J in J_list_walk]
        half_J = [m // 2 for m in mod_J]
        thresh_J = [m >> EPS_SHIFT for m in mod_J]  # |r| < 3^J / 2^10 <=> |r| <= (3^J >> 10)
        inv2_cache = {n0: pow(2, -n0, mod_max) for n0 in range(1, L + 1)}

        def sample_bulk_skeleton() -> Tuple[int, List[int]]:
            """Sample exact uniform E_K(L) bulk skeleton (n_0, gaps[0..N_steps-2])."""
            u = rng.random()
            idx = bisect.bisect_left(cdf_start, u)
            x = xs_start[idx]
            n0 = L - (x + 1)
            gaps: List[int] = []
            s = x + 1
            k = j1 + 1
            prev_even = x
            while k <= j2:
                if rng.random() < p_one[(s, k)]:
                    k += 1
                    if (k & 1) == 1:
                        # (k-1) is even -> placed i_{k-1} at position s
                        gaps.append(s - prev_even)
                        prev_even = s
                s += 1
            return n0, gaps

        print(f"\n  L = {L:3d} (K* = {K:3d}, bulk 2m in [{j1}, {j2}], N = {N_steps:2d} steps):")
        print(
            f"    {'Bucket':<10s} {'|c| range':<14s} {'walks':>5s} | "
            f"{'mean_Tb':>7s} {'max_Tb':>6s} {'max_Tb/N':>8s} | "
            f"{'max_ell':>7s} {'max_ell/N':>9s} | {'max_m_tri':>9s} {'Tb>ell':>6s}"
        )
        print("    " + "-" * 94)

        for bname, clist in freqs_by_bucket:
            tot_walks = 0
            sum_tb = 0
            max_tb = 0
            max_ell = 0
            max_mtri = 0
            multi_tri_walks = 0

            for c in clist:
                for _ in range(200):
                    tot_walks += 1
                    n0, gaps = sample_bulk_skeleton()
                    z = (c * inv2_cache[n0]) % mod_max
                    n_cur = n0
                    tb = 0
                    cur_tri = 0
                    cur_stay = 0
                    ell_max = 0
                    tris = set()

                    for step in range(N_steps):
                        mJ = mod_J[step]
                        r = z % mJ
                        if r > half_J[step]:
                            r -= mJ
                        if r != 0 and abs(r) <= thresh_J[step]:
                            tb += 1
                            # Unique triangle ID X = r * 2^n_cur
                            tri_id = r << n_cur
                            tris.add(tri_id)
                            if tri_id == cur_tri:
                                cur_stay += 1
                            else:
                                cur_tri = tri_id
                                cur_stay = 1
                            if cur_stay > ell_max:
                                ell_max = cur_stay
                        else:
                            cur_tri = 0
                            cur_stay = 0
                        if step < N_steps - 1:
                            g = gaps[step]
                            z = (z << g) % mod_max
                            n_cur -= g

                    sum_tb += tb
                    if tb > max_tb:
                        max_tb = tb
                    if ell_max > max_ell:
                        max_ell = ell_max
                    mt = len(tris)
                    if mt > max_mtri:
                        max_mtri = mt
                    if mt >= 2:
                        multi_tri_walks += 1

            c_lo, c_hi = min(clist), max(clist)
            rng_str = f"[{c_lo}, {c_hi}]" if c_hi < 10000 else f"[2^{c_lo.bit_length()-1}, 2^{c_hi.bit_length()}]"
            print(
                f"    {bname:<10s} {rng_str:<14s} {tot_walks:5d} | "
                f"{sum_tb / tot_walks:7.4f} {max_tb:6d} {max_tb / N_steps:8.4f} | "
                f"{max_ell:7d} {max_ell / N_steps:9.4f} | {max_mtri:9d} {multi_tri_walks:6d}"
            )

    print(f"  [Exp 1B elapsed: {time.time() - t1b:.2f}s | Exp 1 total: {time.time() - t0:.2f}s]")


# ============================================================================
# EXPERIMENT 2: Master Theorem 7 Lemma C & Geometric K-Tail Stress Test
# ============================================================================

def log_prob_from_count(cnt: int, ones: int, zeros: int) -> float:
    if cnt <= 0:
        return -math.inf
    return math.log(cnt) + ones * math.log(ALPHA) + zeros * math.log(Q_PROB)


def run_exp2() -> None:
    t0 = time.time()
    print("\n" + "=" * 94)
    print("EXPERIMENT 2: MASTER THEOREM 7 LEMMA C & GEOMETRIC K-TAIL STRESS TEST AT j = c*sqrt(L)")
    print("=" * 94)
    print(f"  Constants: alpha = {ALPHA:.6f}, q = {Q_PROB:.6f}, q/alpha = {Q_PROB/ALPHA:.6f}, "
          f"kappa = 1 - H2(alpha) = {KAPPA:.7f}")
    print(f"  Critical c_K / c ratio: (kappa * ln 2) / ln(alpha / q) = "
          f"{(KAPPA * math.log(2.0)) / math.log(ALPHA / Q_PROB):.6f} "
          f"(inverse: {math.log(ALPHA / Q_PROB) / (KAPPA * math.log(2.0)):.3f}x)")

    L_list = (64, 128, 256, 512, 1024)
    cK_list = (0.1, 0.25, 0.5, 1.0)

    print("\n[2A] Exact K-Tail Fraction vs Theorem 6c Target, W3 Binomial Floor Ratio, and Lemma C Scaling:")
    print(
        f"  {'L':>4s} {'c_K':>4s} {'C0':>3s} {'K':>4s} | "
        f"{'K_tail':>10s} {'T6c(c=cK)':>10s} {'T6c(c=1)':>10s} {'j_max/sL':>8s} | "
        f"{'BinRatio':>8s} {'Ek/(C/L)':>8s} {'C_C_ex':>7s} {'C_C_CL':>8s} {'CL/(C0+2)':>9s}"
    )
    print("  " + "-" * 116)

    for L in L_list:
        ks = k_star(L)
        c0_vals = sorted({max(1, int(math.floor(cK * math.sqrt(L)))) for cK in cK_list})
        # Full forward DP up to K = L for exact |E_1(L)| and exact K-tail
        dp_layers, k_min, B_arr = build_ek_dp(L, L)
        ek_row = dp_layers[L]
        e1_total = sum(ek_row[ks:])

        # Exact prefix-sum cache for Lemma C and backward DP per C0
        log_bin_ks = log_prob_from_count(math.comb(L, ks), ks, L - ks)

        for cK in cK_list:
            C0 = max(1, int(math.floor(cK * math.sqrt(L))))
            K = ks + C0
            # Exact K-tail fraction: sum_{K' > K* + C0} |E_{K'}(L)| / |E_1(L)|
            tail_cnt = sum(ek_row[K + 1:])
            tail_frac = tail_cnt / e1_total

            # Theorem 6c target at j = floor(c * sqrt(L)) for c = cK and c = 1.0
            j_match = max(1, int(math.floor(cK * math.sqrt(L))))
            t6c_match = (2.0 ** (-KAPPA * j_match)) * ((L / (L + j_match)) ** 1.5)
            j_one = int(math.floor(math.sqrt(L)))
            t6c_one = (2.0 ** (-KAPPA * j_one)) * ((L / (L + j_one)) ** 1.5)

            # Max j where K_tail < 0.01 * T6c(L, j), expressed as j_max / sqrt(L)
            j_max = 0
            for j_cand in range(1, 20 * int(math.sqrt(L)) + 1):
                tgt = (2.0 ** (-KAPPA * j_cand)) * ((L / (L + j_cand)) ** 1.5)
                if tail_frac < 0.01 * tgt:
                    j_max = j_cand
                else:
                    break
            j_max_norm = j_max / math.sqrt(L)

            # Exact W3 binomial floor ratio P(Bin(L, alpha) = K* + C0) / P(Bin(L, alpha) = K*)
            binom_K = math.comb(L, K)
            log_bin_K = log_prob_from_count(binom_K, K, L - K)
            bin_ratio = math.exp(log_bin_K - log_bin_ks)

            # Exact Cycle-Lemma bulk-domination ratio |E_K(L)| / (L^{-1} C(L, K))
            ek_cnt = ek_row[K]
            ek_over_cl = (ek_cnt * L) / binom_K

            # Exact Lemma C constants C_C^{exact}(C0) and C_C^{CL}(C0)
            j1 = 2 * ((K + 7) // 8)
            j2 = 2 * (K // 4)
            b_j1 = min(B_arr[j1], L - (K - j1))
            log_f_terms = []
            for x in range(j1, b_j1 + 1):
                cx = dp_layers[x][j1] if j1 < len(dp_layers[x]) else 0
                if cx > 0:
                    log_f_terms.append(log_prob_from_count(cx, j1 + 1, x - j1))
            mx_lf = max(log_f_terms)
            log_sum_f = mx_lf + math.log(sum(math.exp(lf - mx_lf) for lf in log_f_terms))

            # Backward DP down to s = j2 + 1 only
            b_j2 = min(B_arr[j2], L - (K - j2))
            rev_cur = [0] * (K + 1)
            rev_cur[K] = 1
            log_g_vals = []
            for s in range(L - 1, j2, -1):
                km = k_min[s]
                hi = min(s, K)
                nrev = [0] * (K + 1)
                for kk in range(km, hi + 1):
                    v = rev_cur[kk]
                    if kk + 1 <= K:
                        v += rev_cur[kk + 1]
                    nrev[kk] = v
                rev_cur = nrev
                y = s - 1
                if j2 <= y <= b_j2 and (j2 + 1) <= K:
                    cy = rev_cur[j2 + 1]
                    if cy > 0:
                        log_g_vals.append(log_prob_from_count(cy, K - 1 - j2, (L - 1 - y) - (K - 1 - j2)))
            log_sup_g = max(log_g_vals)

            log_p_ek = log_prob_from_count(ek_cnt, K, L - K)
            log_p_cl = log_bin_K - math.log(L)
            cc_ex = math.exp(log_sum_f + log_sup_g - log_p_ek)
            cc_cl = math.exp(log_sum_f + log_sup_g - log_p_cl)

            print(
                f"  {L:4d} {cK:4.2f} {C0:3d} {K:4d} | "
                f"{tail_frac:10.3e} {t6c_match:10.3e} {t6c_one:10.3e} {j_max_norm:8.2f} | "
                f"{bin_ratio:8.5f} {ek_over_cl:8.3f} {cc_ex:7.3f} {cc_cl:8.2f} {cc_cl / (C0 + 2):9.4f}"
            )

    print("\n  Asymptotic Gaussian floor exp(-c_K^2 / (2*alpha*q)) prediction:")
    for cK in cK_list:
        g_pred = math.exp(-(cK * cK) / (2.0 * ALPHA * Q_PROB))
        print(f"    c_K = {cK:4.2f}: exp(-c_K^2 / (2*alpha*q)) = {g_pred:.5f}  (1/floor = {1.0/g_pred:.3f}x)")

    print(f"  [Exp 2 elapsed: {time.time() - t0:.2f}s]")


# ============================================================================
# EXPERIMENT 3: Continent 29 3x3 & 4x4 Natural/Arctic Matrix Shadowing Probe
# ============================================================================

# Exact 11-rule Yolcu-Aaronson-Heule mixed-base Collatz SRS:
#   Alphabet: '/' (left), '.' (right), 'f' (2x), 't' (2x+1), '0' (3x), '1' (3x+1), '2' (3x+2)
#   Rules:
#     R0: f. -> .        R1: t. -> 2.
#     R2: /0 -> /t       R3: /1 -> /ff      R4: /2 -> /ft
#     R5: f0 -> 0f       R6: f1 -> 0t       R7: f2 -> 1f
#     R8: t0 -> 1t       R9: t1 -> 2f       R10: t2 -> 2t
SRS_RULES: List[Tuple[str, str, str]] = [
    ("f.->.", "f.", "."),
    ("t.->2.", "t.", "2."),
    ("/0->/t", "/0", "/t"),
    ("/1->/ff", "/1", "/ff"),
    ("/2->/ft", "/2", "/ft"),
    ("f0->0f", "f0", "0f"),
    ("f1->0t", "f1", "0t"),
    ("f2->1f", "f2", "1f"),
    ("t0->1t", "t0", "1t"),
    ("t1->2f", "t1", "2f"),
    ("t2->2t", "t2", "2t"),
]

SWAP_MAP = {
    ("f", "0"): ("0", "f", "f0->0f"),
    ("f", "1"): ("0", "t", "f1->0t"),
    ("f", "2"): ("1", "f", "f2->1f"),
    ("t", "0"): ("1", "t", "t0->1t"),
    ("t", "1"): ("2", "f", "t1->2f"),
    ("t", "2"): ("2", "t", "t2->2t"),
}

LEFT_MAP = {
    "0": ("t", "/0->/t"),
    "1": ("ff", "/1->/ff"),
    "2": ("ft", "/2->/ft"),
}


def int_to_srs_word(n: int) -> str:
    """Encode positive integer n >= 1 as canonical binary SRS word /w."""
    assert n >= 1
    b = bin(n)[3:]  # strip '0b1'
    return "/" + b.replace("0", "f").replace("1", "t") + "."


def srs_word_to_int(word: str) -> int:
    """Decode any mixed-base SRS word /... . to its exact integer value."""
    assert word[0] == "/" and word[-1] == "."
    val = 1
    for ch in word[1:-1]:
        if ch == "f":
            val = 2 * val
        elif ch == "t":
            val = 2 * val + 1
        elif ch == "0":
            val = 3 * val
        elif ch == "1":
            val = 3 * val + 1
        elif ch == "2":
            val = 3 * val + 2
        else:
            raise ValueError(f"Unknown symbol: {ch}")
    return val


def srs_one_collatz_step(word: str) -> Tuple[str, int, Counter]:
    """Execute one exact Collatz step T(n) via the 11-rule SRS (rightmost-first).

    Returns (next_binary_word, rewrite_steps, rule_counts).
    """
    assert word[0] == "/" and word[-1] == "."
    inner = list(word[1:-1])
    counts: Counter = Counter()
    steps = 0
    if not inner:
        return word, 0, counts
    last = inner.pop()
    if last == "f":
        counts["f.->."] += 1
        return "/" + "".join(inner) + ".", 1, counts
    assert last == "t"
    counts["t.->2."] += 1
    steps += 1
    carry = "2"
    # Push ternary digit left across binary digits
    for idx in range(len(inner) - 1, -1, -1):
        new_carry, new_bin, rname = SWAP_MAP[(inner[idx], carry)]
        inner[idx] = new_bin
        carry = new_carry
        counts[rname] += 1
        steps += 1
    rep, rname = LEFT_MAP[carry]
    counts[rname] += 1
    steps += 1
    nxt = "/" + rep + "".join(inner) + "."
    return nxt, steps, counts


def run_srs_steps(n0: int, n_steps: int) -> Tuple[int, str, str, int, Counter]:
    """Run n_steps of T in the 11-rule SRS starting from n0, verifying exact Collatz equality."""
    w0 = int_to_srs_word(n0)
    w = w0
    x = n0
    tot_rewrites = 0
    tot_counts: Counter = Counter()
    for _ in range(n_steps):
        w, st, cnt = srs_one_collatz_step(w)
        x = (3 * x + 1) // 2 if (x & 1) else (x // 2)
        assert srs_word_to_int(w) == x
        tot_rewrites += st
        tot_counts.update(cnt)
    return x, w0, w, tot_rewrites, tot_counts


def run_srs_to_one(n0: int) -> Tuple[int, int, Counter]:
    """Run 11-rule SRS from n0 until reaching 1 ('/.')."""
    w = int_to_srs_word(n0)
    collatz_steps = 0
    tot_rewrites = 0
    tot_counts: Counter = Counter()
    while w != "/.":
        w, st, cnt = srs_one_collatz_step(w)
        collatz_steps += 1
        tot_rewrites += st
        tot_counts.update(cnt)
    return collatz_steps, tot_rewrites, tot_counts


# Matrix arithmetic helpers for Natural (N) and Arctic (A) semirings
NEG_INF = -10 ** 9


def nat_mul(A: List[List[int]], B: List[List[int]], d: int) -> List[List[int]]:
    return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


def nat_ge(A: List[List[int]], B: List[List[int]], d: int) -> bool:
    for i in range(d):
        for j in range(d):
            if A[i][j] < B[i][j]:
                return False
    return True


def nat_vec_mul(M: List[List[int]], v: List[int], d: int) -> List[int]:
    return [sum(M[i][j] * v[j] for j in range(d)) for i in range(d)]


def nat_row_mul(u: List[int], M: List[List[int]], d: int) -> List[int]:
    return [sum(u[i] * M[i][j] for i in range(d)) for j in range(d)]


def nat_dot(u: List[int], v: List[int], d: int) -> int:
    return sum(u[i] * v[i] for i in range(d))


def arc_add(x: int, y: int) -> int:
    return x if x >= y else y


def arc_mul_scalar(x: int, y: int) -> int:
    if x <= NEG_INF // 2 or y <= NEG_INF // 2:
        return NEG_INF
    return x + y


def arc_mul(A: List[List[int]], B: List[List[int]], d: int) -> List[List[int]]:
    res = [[NEG_INF] * d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            best = NEG_INF
            for k in range(d):
                v = arc_mul_scalar(A[i][k], B[k][j])
                if v > best:
                    best = v
            res[i][j] = best
    return res


def arc_ge(A: List[List[int]], B: List[List[int]], d: int) -> bool:
    for i in range(d):
        for j in range(d):
            if A[i][j] < B[i][j]:
                return False
    return True


def arc_vec_mul(M: List[List[int]], v: List[int], d: int) -> List[int]:
    res = [NEG_INF] * d
    for i in range(d):
        best = NEG_INF
        for j in range(d):
            val = arc_mul_scalar(M[i][j], v[j])
            if val > best:
                best = val
        res[i] = best
    return res


def arc_row_mul(u: List[int], M: List[List[int]], d: int) -> List[int]:
    res = [NEG_INF] * d
    for j in range(d):
        best = NEG_INF
        for i in range(d):
            val = arc_mul_scalar(u[i], M[i][j])
            if val > best:
                best = val
        res[j] = best
    return res


def arc_dot(u: List[int], v: List[int], d: int) -> int:
    best = NEG_INF
    for i in range(d):
        val = arc_mul_scalar(u[i], v[i])
        if val > best:
            best = val
    return best


def eval_word_val(
    word: str,
    mats: Dict[str, List[List[int]]],
    u: List[int],
    v: List[int],
    d: int,
    arctic: bool,
) -> int:
    """Evaluate u^T M_w v for a word /... . over N or Arctic semiring."""
    row = u[:]
    rmul = arc_row_mul if arctic else nat_row_mul
    dot = arc_dot if arctic else nat_dot
    for ch in word[1:-1]:
        row = rmul(row, mats[ch], d)
    return dot(row, v, d)


def check_11_rules(
    mats: Dict[str, List[List[int]]],
    u: List[int],
    v: List[int],
    d: int,
    arctic: bool,
) -> Tuple[List[str], List[str]]:
    """Check all 11 SRS rules for weak monotonicity and strictness.

    Returns (failed_rules, strict_rules).
    """
    mmul = arc_mul if arctic else nat_mul
    mge = arc_ge if arctic else nat_ge
    rmul = arc_row_mul if arctic else nat_row_mul
    vmul = arc_vec_mul if arctic else nat_vec_mul

    Mf, Mt = mats["f"], mats["t"]
    M0, M1, M2 = mats["0"], mats["1"], mats["2"]

    failed: List[str] = []
    strict: List[str] = []

    def chk_mat(name: str, L: List[List[int]], R: List[List[int]]) -> None:
        if not mge(L, R, d):
            failed.append(name)
        elif L != R:
            strict.append(name)

    def chk_vec(name: str, L: List[int], R: List[int]) -> None:
        if any(L[i] < R[i] for i in range(d)):
            failed.append(name)
        elif L != R:
            strict.append(name)

    # 2 right-boundary rules
    chk_vec("f.->.", vmul(Mf, v, d), v)
    chk_vec("t.->2.", vmul(Mt, v, d), vmul(M2, v, d))
    # 3 left-boundary rules
    chk_vec("/0->/t", rmul(u, M0, d), rmul(u, Mt, d))
    chk_vec("/1->/ff", rmul(u, M1, d), rmul(rmul(u, Mf, d), Mf, d))
    chk_vec("/2->/ft", rmul(u, M2, d), rmul(rmul(u, Mf, d), Mt, d))
    # 6 swap rules
    chk_mat("f0->0f", mmul(Mf, M0, d), mmul(M0, Mf, d))
    chk_mat("f1->0t", mmul(Mf, M1, d), mmul(M0, Mt, d))
    chk_mat("f2->1f", mmul(Mf, M2, d), mmul(M1, Mf, d))
    chk_mat("t0->1t", mmul(Mt, M0, d), mmul(M1, Mt, d))
    chk_mat("t1->2f", mmul(Mt, M1, d), mmul(M2, Mf, d))
    chk_mat("t2->2t", mmul(Mt, M2, d), mmul(M2, Mt, d))
    return failed, strict


def gen_matrix(rng: random.Random, d: int, arctic: bool, ut: bool, structured: bool) -> List[List[int]]:
    """Generate a d x d natural ({0,1,2}) or arctic ({-inf,0,1,2}) matrix."""
    vals = [NEG_INF, 0, 1, 2] if arctic else [0, 1, 2]
    M = [[NEG_INF if arctic else 0 for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(i if ut else 0, d):
            if structured and i == j:
                M[i][j] = rng.choice([0, 1, 2] if arctic else [1, 2])
            elif structured and arctic and j > i:
                M[i][j] = rng.choice([NEG_INF, 0, 1, 2])
            else:
                M[i][j] = rng.choice(vals)
    return M


def hill_climb_11_rules(
    rng: random.Random,
    d: int,
    arctic: bool,
    ut: bool,
    steps: int = 35,
) -> Tuple[Dict[str, List[List[int]]], List[int], List[int]]:
    """Adversarial coordinate-descent search trying to minimize 11-rule violations
    while avoiding degenerate constant/zero solutions."""
    vals = [NEG_INF, 0, 1, 2] if arctic else [0, 1, 2]
    u = [0] * d if arctic else [1] + [0] * (d - 1)
    v = [0] * d if arctic else [0] * (d - 1) + [1]
    if not ut:
        u = [rng.choice([0, 1]) for _ in range(d)]
        v = [rng.choice([0, 1]) for _ in range(d)]
        if all(x == 0 for x in u):
            u[0] = 1
        if all(x == 0 for x in v):
            v[-1] = 1
    if arctic:
        u = [0] + [rng.choice([NEG_INF, 0, 1]) for _ in range(d - 1)]
        v = [rng.choice([NEG_INF, 0, 1]) for _ in range(d - 1)] + [0]

    # Start from a monotone ordered family M_f <= M_t and M_0 <= M_1 <= M_2
    Mf = gen_matrix(rng, d, arctic, ut, structured=True)
    Mt = [row[:] for row in Mf]
    for i in range(d):
        for j in range(i if ut else 0, d):
            if rng.random() < 0.4:
                Mt[i][j] = max(Mt[i][j], rng.choice(vals))
    M0 = [row[:] for row in Mf]
    M1 = [row[:] for row in M0]
    M2 = [row[:] for row in Mt]
    mats = {"f": Mf, "t": Mt, "0": M0, "1": M1, "2": M2}

    def loss(m_dict: Dict[str, List[List[int]]]) -> int:
        failed, strict = check_11_rules(m_dict, u, v, d, arctic)
        # Penalize failed rules strongly; slightly reward having strict rules
        return len(failed) * 10 - (1 if strict else 0)

    cur_loss = loss(mats)
    syms = ("f", "t", "0", "1", "2")
    for _ in range(steps):
        if cur_loss < 0:  # 0 failed AND >= 1 strict!
            break
        sym = rng.choice(syms)
        i = rng.randrange(d)
        j = rng.randrange(i, d) if ut else rng.randrange(d)
        old = mats[sym][i][j]
        cand = rng.choice(vals)
        if cand == old:
            continue
        mats[sym][i][j] = cand
        nl = loss(mats)
        if nl <= cur_loss:
            cur_loss = nl
        else:
            mats[sym][i][j] = old
    return mats, u, v


def run_exp3() -> None:
    t0 = time.time()
    print("\n" + "=" * 94)
    print("EXPERIMENT 3: CONTINENT 29 3x3 & 4x4 NATURAL/ARCTIC MATRIX SHADOWING PROBE")
    print("=" * 94)

    # --- 3A: Exact Finite Shadowing Trajectories in the 11-Rule SRS ---
    print("\n[3A-i] Exact Shadowing Trajectories x_k = 2^{N-k} * 3^k - 1 in the 11-Rule Collatz SRS:")
    print(
        f"  {'N':>2s} {'x_0=2^N-1':>10s} {'x_N=3^N-1':>10s} {'|w_0|':>5s} {'|w_N|':>5s} "
        f"{'rw(0->N)':>8s} {'rules_0->N':>10s} | {'T->1':>5s} {'rw(0->1)':>8s} {'all11?':>6s}"
    )
    print("  " + "-" * 86)

    shadow_chains: List[Tuple[str, str, str, int]] = []  # (label, w_start, w_end, n_collatz_steps)
    for N in (4, 6, 8, 10, 12):
        x0 = (1 << N) - 1
        xN, w0, wN, rw_grow, cnt_grow = run_srs_steps(x0, N)
        assert xN == (3 ** N) - 1
        c_full, rw_full, cnt_full = run_srs_to_one(x0)
        # Verify exact binary structure of x_k for k = 0..N at N = 6
        if N == 6:
            w_tmp = w0
            for k in range(N + 1):
                xk = (1 << (N - k)) * (3 ** k) - 1
                assert srs_word_to_int(w_tmp) == xk
                if k < N:
                    w_tmp, _, _ = srs_one_collatz_step(w_tmp)
        n_rules_grow = len([r for r in cnt_grow if cnt_grow[r] > 0])
        n_rules_full = len([r for r in cnt_full if cnt_full[r] > 0])
        print(
            f"  {N:2d} {x0:10d} {xN:10d} {len(w0)-2:5d} {len(wN)-2:5d} "
            f"{rw_grow:8d} {n_rules_grow:4d}/11    | {c_full:5d} {rw_full:8d} {n_rules_full:2d}/11"
        )
        shadow_chains.append((f"-1_N{N}", w0, wN, N))

    # Print exact word progression for N = 4 and N = 12 rule histogram
    print("\n  Exact word trajectory for N = 4 (x_0 = 15 -> x_4 = 80, growing phase):")
    w = int_to_srs_word(15)
    for k in range(5):
        val = srs_word_to_int(w)
        print(f"    k={k}: x_{k} = {val:2d}  word = {w:<10s}  (|inner|={len(w)-2}, t-suffix={len(w)-2 - len(w[1:-1].rstrip('t'))})")
        if k < 4:
            w, _, _ = srs_one_collatz_step(w)

    # Expanding rational cycle shadowing: A = (1, 1, 1, 0), K = 3, S = 4, 3^3 = 27 > 16 = 2^4
    # Rational periodic point: T^4(x) = (27x + 19)/16 = x => 11x = -19 => x_A = -19/11
    print("\n[3A-ii] Expanding Rational Cycle Shadowing x_A = -19/11 (K=3, S=4, 3^3/2^4 = 27/16):")
    for m_per in (2, 4, 6):
        S_tot = 4 * m_per
        mod2 = 1 << S_tot
        x0 = (-19 * pow(11, -1, mod2)) % mod2
        if x0 == 0:
            x0 += mod2
        x_end, w0, w_end, rw_rat, cnt_rat = run_srs_steps(x0, S_tot)
        # Verify exact growth formula: (x_end + 19/11) == (27/16)^m_per * (x0 + 19/11)
        assert Fraction(x_end) + Fraction(19, 11) == (Fraction(27, 16) ** m_per) * (Fraction(x0) + Fraction(19, 11))
        fired_rules = len([r for r in cnt_rat if cnt_rat[r] > 0])
        print(
            f"  periods={m_per} ({S_tot:2d} steps): x_0={x0:9d} (|w|={len(w0)-2:2d}) -> "
            f"x_end={x_end:11d} (|w|={len(w_end)-2:2d}), rewrites={rw_rat:3d}, "
            f"distinct rules fired = {fired_rules:2d}/11 (f.->.={cnt_rat['f.->.']}, t.->2.={cnt_rat['t.->2.']})"
        )
        shadow_chains.append((f"rat19_11_p{m_per}", w0, w_end, S_tot))

    # Also include the -17 cycle shadowing chain (K=7, S=11, 3^7/2^11 = 2187/2048, 2 periods = 22 steps)
    x0_m17 = (1 << 22) - 17
    x1_m17, w_m17_0, w_m17_1, rw_m17, cnt_m17 = run_srs_steps(x0_m17, 22)
    assert x1_m17 + 17 == (3 ** 14)  # Wait: (3^7/2^11)^2 * 2^22 = 3^14!
    print(
        f"  -17 cycle (K=7, S=11, 22 steps): x_0={x0_m17:9d} (|w|={len(w_m17_0)-2:2d}) -> "
        f"x_end={x1_m17:11d} (|w|={len(w_m17_1)-2:2d}), rewrites={rw_m17:3d}, "
        f"distinct rules fired = {len([r for r in cnt_m17 if cnt_m17[r] > 0]):2d}/11"
    )

    # --- 3B: Positive Control (Yolcu-Aaronson-Heule 10-rule subsystem T \ {f1->0t} as 3x3 linear) ---
    # Affine 2x2 lifted to 3x3 linear [[A, c], [0, 1]]:
    #   [f](x) = [[1,1],[1,0]] x, [t](x) = [[1,3],[3,4]] x + [1,1],
    #   [0](x) = [[7,2],[2,5]] x + [2,1], [1](x) = [[2,1],[1,1]] x + [1,0], [2](x) = [[2,2],[2,4]] x + [0,2]
    #   [/](x) = [1, 5, 0], [.] = [1, 1, 1] (applied to x=(0,0) -> (1,1,1))
    # Wait: check exact YAH Example 5 with row/col convention:
    # In YAH: [a b](x) = [a]([b](x)), so for word /w., u^T = [1, 5, 0], v = [1, 1, 1]^T!
    yah_mats = {
        "f": [[1, 1, 0], [1, 0, 0], [0, 0, 1]],
        "t": [[1, 3, 1], [3, 4, 1], [0, 0, 1]],
        "0": [[7, 2, 2], [2, 5, 1], [0, 0, 1]],
        "1": [[2, 1, 1], [1, 1, 0], [0, 0, 1]],
        "2": [[2, 2, 0], [2, 4, 2], [0, 0, 1]],
    }
    yah_u = [1, 5, 0]
    yah_v = [1, 1, 1]
    yah_failed, yah_strict = check_11_rules(yah_mats, yah_u, yah_v, 3, arctic=False)
    # Check 15 -> 23 -> 35 -> 53 under YAH Example 5
    yah_vals = [eval_word_val(int_to_srs_word(x), yah_mats, yah_u, yah_v, 3, arctic=False) for x in (15, 23, 35, 53, 80)]
    print(f"\n[3B-ctrl] Positive Control — YAH Example 5 (3x3 linear lift for T \\ {{f1->0t}}):")
    print(f"  Failed rules: {yah_failed}  |  Strict rules ({len(yah_strict)}): {yah_strict[:6]}...")
    print(f"  Shadowing x_k = 15->23->35->53->80 values: {yah_vals} (monotonicity BREAKS at 35->53 where f1->0t fires!)")
    assert yah_failed == ["f1->0t"], f"Unexpected YAH control failures: {yah_failed}"
    assert yah_vals[2] < yah_vals[3], "Expected YAH Example 5 to break monotonicity at 35->53!"

    # --- 3C: 2,000 Structured & Random 3x3 and 4x4 Natural & Arctic Matrix Interpretations ---
    rng = random.Random(6303)
    configs = [
        ("3x3 Nat UT", 3, False, True),
        ("3x3 Nat Gen", 3, False, False),
        ("3x3 Arc UT", 3, True, True),
        ("3x3 Arc Gen", 3, True, False),
        ("4x4 Nat UT", 4, False, True),
        ("4x4 Nat Gen", 4, False, False),
        ("4x4 Arc UT", 4, True, True),
        ("4x4 Arc Gen", 4, True, False),
    ]
    per_cfg = 250  # 8 x 250 = 2,000 interpretations (125 pure random + 125 adversarial hill-climbed)
    print(f"\n[3B] 2,000 Matrix Interpretation Probe ({per_cfg} per family: 125 random + 125 adversarial hill-climb):")
    print(
        f"  {'Family':<12s} {'Tested':>6s} | {'Swap6':>5s} {'Weak11':>6s} {'Str11':>5s} {'StrFire':>7s} | "
        f"{'ShadKill':>8s} {'MinFail':>7s} {'Top Killing Rule'}"
    )
    print("  " + "-" * 96)

    total_tested = 0
    total_weak11 = 0
    total_strict_firing = 0
    weak11_diagnostics: List[str] = []
    global_fail_counts: Counter = Counter()

    # Representative shadowing word pairs for direct monotonicity test (w0 -> wN)
    w_s12_0, w_s12_1 = shadow_chains[4][1], shadow_chains[4][2]      # x_0 = 4095 -> x_12 = 531440
    w_rat_0, w_rat_1 = shadow_chains[-1][1], shadow_chains[-1][2]    # -19/11, 6 periods (24 steps)
    # Also trace 1-step trajectory of x_0 = 15 -> 23 -> 35 -> 53 -> 80 to detect genuine strict firing!
    fire_check_steps: List[Tuple[str, str]] = []
    w_fc = int_to_srs_word(15)
    for _ in range(4):
        wn, _, _ = srs_one_collatz_step(w_fc)
        fire_check_steps.append((w_fc, wn))
        w_fc = wn
    # Plus one full period of -19/11 (4 steps, fires f.->. and t.->2.)
    w_fc2 = shadow_chains[5][1]
    for _ in range(4):
        wn, _, _ = srs_one_collatz_step(w_fc2)
        fire_check_steps.append((w_fc2, wn))
        w_fc2 = wn
    # Probe words for checking degeneracy V(w) == const
    probe_words = [int_to_srs_word(n) for n in (1, 2, 3, 4, 5, 7, 15, 27, 80, 231)]

    for label, d, arctic, ut in configs:
        swap6_ok = 0
        weak11_ok = 0
        strict11_ok = 0
        strict_firing_ok = 0
        shadow_killed = 0
        min_failed = 11
        fam_fails: Counter = Counter()

        for trial in range(per_cfg):
            total_tested += 1
            if trial < per_cfg // 2:
                # Pure random
                mats = {s: gen_matrix(rng, d, arctic, ut, structured=False) for s in ("f", "t", "0", "1", "2")}
                if arctic:
                    u = [0] + [rng.choice([NEG_INF, 0, 1]) for _ in range(d - 1)]
                    v = [rng.choice([NEG_INF, 0, 1]) for _ in range(d - 1)] + [0]
                else:
                    u = [rng.choice([0, 1]) for _ in range(d)]
                    v = [rng.choice([0, 1]) for _ in range(d)]
                    if not any(u):
                        u[0] = 1
                    if not any(v):
                        v[-1] = 1
            else:
                # Adversarial hill-climb targeting all 11 rules simultaneously
                mats, u, v = hill_climb_11_rules(rng, d, arctic, ut, steps=35)

            failed, strict = check_11_rules(mats, u, v, d, arctic)
            if len(failed) < min_failed:
                min_failed = len(failed)
            for r in failed:
                fam_fails[r] += 1
                global_fail_counts[r] += 1

            swap_failed = [r for r in failed if "->" in r and "." not in r and "/" not in r]
            if not swap_failed:
                swap6_ok += 1

            # Direct shadowing monotonicity check across -1 (N=12), -19/11 (p=6), and -17 (p=2)
            v_s0 = eval_word_val(w_s12_0, mats, u, v, d, arctic)
            v_s1 = eval_word_val(w_s12_1, mats, u, v, d, arctic)
            v_r0 = eval_word_val(w_rat_0, mats, u, v, d, arctic)
            v_r1 = eval_word_val(w_rat_1, mats, u, v, d, arctic)
            v_m0 = eval_word_val(w_m17_0, mats, u, v, d, arctic)
            v_m1 = eval_word_val(w_m17_1, mats, u, v, d, arctic)
            if v_s0 < v_s1 or v_r0 < v_r1 or v_m0 < v_m1:
                shadow_killed += 1

            if not failed:
                weak11_ok += 1
                total_weak11 += 1
                # Any valid weak 11-rule interpretation MUST satisfy shadowing monotonicity!
                assert v_s0 >= v_s1 and v_r0 >= v_r1 and v_m0 >= v_m1
                pvals = [eval_word_val(pw, mats, u, v, d, arctic) for pw in probe_words]
                weak11_diagnostics.append(
                    f"    [{label}] strict_matrix_rules={strict} | V(1..231)={pvals}"
                )
                if strict:
                    strict11_ok += 1
                    # Check if ANY step on the real shadowing trajectories decreases strictly
                    # (and stays finite for arctic)
                    fired_strict = False
                    for wa, wb in fire_check_steps:
                        va = eval_word_val(wa, mats, u, v, d, arctic)
                        vb = eval_word_val(wb, mats, u, v, d, arctic)
                        if va > vb and (not arctic or vb > NEG_INF // 2):
                            fired_strict = True
                            break
                    if fired_strict:
                        strict_firing_ok += 1
                        total_strict_firing += 1

        top_rule, top_cnt = fam_fails.most_common(1)[0] if fam_fails else ("none", 0)
        print(
            f"  {label:<12s} {per_cfg:6d} | {swap6_ok:5d} {weak11_ok:6d} {strict11_ok:5d} {strict_firing_ok:7d} | "
            f"{shadow_killed:8d} {min_failed:7d} {top_rule} ({top_cnt})"
        )

    print(f"\n  TOTAL across {total_tested:,d} interpretations: weak11={total_weak11}, strict-on-firing={total_strict_firing}")
    if weak11_diagnostics:
        print("  Anatomy of all Weak11 survivors (verifying phantom/degenerate strictness):")
        for line in weak11_diagnostics:
            print(line)
    print("  Global 11-rule failure frequency ranking (top 6):")
    for rname, cnt in global_fail_counts.most_common(6):
        print(f"    {rname:<10s}: {cnt:5d} / {total_tested} ({100.0 * cnt / total_tested:5.1f}%)")
    print(f"  [Exp 3 elapsed: {time.time() - t0:.2f}s]")


def main() -> int:
    t_all = time.time()
    print("Wave 63 Track 2 — Exact k=2/k=3 Black-Triangle Lattice, Master Theorem 7 Stress Test,")
    print("                  and Continent 29 3x3 & 4x4 Matrix Interpretation Shadowing Probe")
    print("=" * 94)
    run_exp1()
    run_exp2()
    run_exp3()
    elapsed = time.time() - t_all
    print("\n" + "=" * 94)
    print(f"ALL 3 EXPERIMENTS COMPLETED CLEANLY. Total runtime: {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
