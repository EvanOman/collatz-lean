#!/usr/bin/env python3
"""Wave 49 Track 2 — Gate-0 Multi-Pass Terras Tail (MPT) & Syracuse Fourier Mixing Gauntlet.

Pure Python standard library; exact integer arithmetic for all orbit stopping times,
Terras admissible counts N_adm(S), coalescence graphs, and control maps; exact O(3^n)
geometric-convolution Markov lift + radix-3 Cooley-Tukey FFT on Z / 3^n Z.

Experiments:
  1. Full Multi-Pass Terras Tail (MPT) across standard 3n+1 (L = 12..20) and 5+1 control
     families (3n-1, 3n+5, 5n+1, F_2[t] 5n+1, myopic m=4 and m=5 steered maps).
  2. Coalescence & T^{pL}(E_p) image-collapse + asynchronous highway clustering +
     height-inflation separation (L = 12, 14, 16, 18, 20).
  3. Exact Syracuse random-walk distribution mu_n on Z / 3^n Z (n = 2..11):
     TV(mu_n, U_units), L^2 Parseval excess E_2(n), worst primitive mode M_prim(n),
     averaged primitive L^2 norm A_2(n), averaged primitive L^1 norm A_1(n),
     3-adic shell energy decomposition, dominant dyadic-resonant frequencies,
     and oversampled control (Q_n^{(1)} and Q_{n, 2n}).
"""

from __future__ import annotations

import cmath
import math
import time
from collections import Counter, defaultdict

# Exact Terras exponent: delta_0 = 1 - H_2(1 / log_2 3)
LOG2_3 = math.log2(3.0)
P_STAR = 1.0 / LOG2_3
H2_PSTAR = -(P_STAR * math.log2(P_STAR) + (1.0 - P_STAR) * math.log2(1.0 - P_STAR))
DELTA_0 = 1.0 - H2_PSTAR  # 0.05004447...


# ---------------------------------------------------------------------------
# Exact Terras admissible count DP: N_adm(S)
# ---------------------------------------------------------------------------

def compute_n_adm(max_s: int) -> list[int]:
    """Return list N_adm[0..max_s] using exact integer arithmetic (3^k > 2^t)."""
    pow3 = [1] * (max_s + 2)
    for k in range(1, max_s + 2):
        pow3[k] = pow3[k - 1] * 3

    dp = [1]  # t = 0: k = 0 has count 1
    out = [1]
    for t in range(1, max_s + 1):
        two_t = 1 << t
        new_dp = [0] * (t + 1)
        prev_len = len(dp)
        for k in range(t + 1):
            if pow3[k] > two_t:
                val = 0
                if k < prev_len:
                    val += dp[k]
                if k > 0 and k - 1 < prev_len:
                    val += dp[k - 1]
                new_dp[k] = val
        dp = new_dp
        out.append(sum(dp))
    return out


# ---------------------------------------------------------------------------
# Fast exact stopping-time table for 3n+d
# ---------------------------------------------------------------------------

def build_affine_table_3n_plus_d(d: int, bits: int = 12):
    """Build exact `bits`-step jump table for C(x) = (3x+d)/2 (odd) or x/2 (even).

    For x == r (mod 2^bits), C^t(x) = (a_t * x + c_t) / 2^t for all 1 <= t <= bits.
    Tracks exact safe threshold `safe_x[r]` such that for all x > safe_x[r]:
      - If stop_t[r] > 0: sigma(x) == stop_t[r] EXACTLY.
      - If stop_t[r] == 0: sigma(x) > bits AND C^{bits}(x) == (mult3[r] * x + add_c[r]) >> bits EXACTLY.
    """
    mod = 1 << bits
    stop_t = [0] * mod
    safe_x = [0] * mod
    mult3 = [0] * mod
    add_c = [0] * mod

    for r in range(mod):
        a = 1
        c = 0
        rem = r
        s_t = 0
        min_safe = 0
        for t in range(1, bits + 1):
            if rem & 1:
                a *= 3
                c = 3 * c + (d << (t - 1))
                rem = (3 * rem + d) >> 1
            else:
                rem >>= 1
            two_t = 1 << t
            # Exact algebraic invariant: (a * r + c) == rem * 2^t
            assert a * r + c == (rem << t), f"Affine invariant failed at d={d}, r={r}, t={t}"
            if a < two_t:
                # C^t(x) < x iff (two_t - a) * x > c
                denom = two_t - a
                need = c // denom if c >= 0 else -1
                if need > min_safe:
                    min_safe = need
                s_t = t
                break
            else:
                # Non-stopping requires C^t(x) >= x iff (a - two_t) * x + c >= 0
                if c < 0:
                    denom = a - two_t
                    need = (-c - 1) // denom  # x > need <=> x >= ceil((-c)/denom)
                    if need > min_safe:
                        min_safe = need
        stop_t[r] = s_t
        safe_x[r] = min_safe
        mult3[r] = a
        add_c[r] = c
    return stop_t, safe_x, mult3, add_c


def exact_sigma_3n_plus_d(x: int, d: int, max_steps: int) -> int:
    """Exact stopping time sigma(x) = inf{s >= 1 : C^s(x) < x}, capped at max_steps + 1."""
    cur = x
    for s in range(1, max_steps + 1):
        if cur & 1:
            cur = (3 * cur + d) >> 1
        else:
            cur >>= 1
        if cur < x:
            return s
    return max_steps + 1


def scan_3n_plus_1_exact(L_list: list[int], p_max: int):
    """Compute exact stopping times for 2 <= x < 2^{max_L} under 3n+1, up to p_max * max_L."""
    L_sorted = sorted(L_list)
    max_L = L_sorted[-1]
    max_S = p_max * max_L
    bits = 12
    mask = (1 << bits) - 1
    stop_t, safe_x, mult3, add_c = build_affine_table_3n_plus_d(1, bits)

    bounds = [1 << L for L in L_sorted]
    num_buckets = len(L_sorted)
    hist = [[0] * (max_S + 2) for _ in range(num_buckets)]
    survivors_by_bucket: list[list[tuple[int, int]]] = [[] for _ in range(num_buckets)]

    b_idx = 0
    next_bound = bounds[0]
    min_keep = L_sorted[0]

    for x in range(2, bounds[-1]):
        if x == next_bound:
            b_idx += 1
            next_bound = bounds[b_idx]
            min_keep = L_sorted[b_idx]

        r = x & mask
        st = stop_t[r]
        if st != 0 and x > safe_x[r]:
            s = st
        elif st == 0 and x > safe_x[r]:
            cur = (mult3[r] * x + add_c[r]) >> bits
            s = bits
            while s < max_S:
                s += 1
                if cur & 1:
                    cur = (3 * cur + 1) >> 1
                else:
                    cur >>= 1
                if cur < x:
                    break
            else:
                s = max_S + 1
        else:
            s = exact_sigma_3n_plus_d(x, 1, max_S)

        hist[b_idx][s] += 1
        if s > min_keep:
            survivors_by_bucket[b_idx].append((x, s))

    # Cross-check sigma(x) vs sigma_coeff(x) on [2, 2^14)
    pow3 = [1] * (max_S + 2)
    for k in range(1, max_S + 2):
        pow3[k] = pow3[k - 1] * 3
    coeff_mismatches = 0
    for x in range(2, 1 << 14):
        cur = x
        k_odd = 0
        s_real = max_S + 1
        s_coef = max_S + 1
        for t in range(1, max_S + 1):
            if cur & 1:
                cur = (3 * cur + 1) >> 1
                k_odd += 1
            else:
                cur >>= 1
            if s_coef > max_S and pow3[k_odd] < (1 << t):
                s_coef = t
            if s_real > max_S and cur < x:
                s_real = t
                break
        if s_real != s_coef:
            coeff_mismatches += 1

    obs_by_L: dict[int, list[int]] = {}
    cum_hist = [0] * (max_S + 2)
    for bi, L in enumerate(L_sorted):
        hb = hist[bi]
        for s in range(max_S + 2):
            cum_hist[s] += hb[s]
        obs = [0] * (max_S + 1)
        running = cum_hist[max_S + 1]
        for S in range(max_S, -1, -1):
            obs[S] = running
            running += cum_hist[S]
        obs_by_L[L] = obs

    return obs_by_L, survivors_by_bucket, L_sorted, coeff_mismatches


# ---------------------------------------------------------------------------
# Control maps for Experiment 1 (L = 12, 14, 16, 18)
# ---------------------------------------------------------------------------

def scan_control_3n_plus_d(d: int, L_list: list[int], p_max: int):
    """Exact scan for 3n + d (d in {-1, +5}), separating finite-sigma bulk from
    infinite-sigma cycle-trapped starts (where orbit enters a cycle before dropping < x).
    """
    L_sorted = sorted(L_list)
    max_L = L_sorted[-1]
    max_S = p_max * max_L
    bits = 12
    mask = (1 << bits) - 1
    stop_t, safe_x, mult3, add_c = build_affine_table_3n_plus_d(d, bits)

    bounds = [1 << L for L in L_sorted]
    num_buckets = len(L_sorted)
    hist_all = [[0] * (max_S + 2) for _ in range(num_buckets)]
    hist_bulk = [[0] * (max_S + 2) for _ in range(num_buckets)]
    inf_starts: list[tuple[int, int]] = []  # (x, cycle_min)

    b_idx = 0
    next_bound = bounds[0]

    for x in range(2, bounds[-1]):
        if x == next_bound:
            b_idx += 1
            next_bound = bounds[b_idx]

        r = x & mask
        st = stop_t[r]
        if st != 0 and x > safe_x[r]:
            s = st
            is_inf = False
        else:
            if st == 0 and x > safe_x[r]:
                cur = (mult3[r] * x + add_c[r]) >> bits
                s = bits
            else:
                cur = x
                s = 0
            is_inf = False
            while s < max_S:
                s += 1
                if cur & 1:
                    cur = (3 * cur + d) >> 1
                else:
                    cur >>= 1
                if cur < x:
                    break
            else:
                s = max_S + 1
                # Detect cycle-trapped starts (sigma(x) == inf)
                cur2 = cur
                seen = {cur2}
                while True:
                    if cur2 & 1:
                        cur2 = (3 * cur2 + d) >> 1
                    else:
                        cur2 >>= 1
                    if cur2 < x:
                        break
                    if cur2 in seen:
                        is_inf = True
                        cyc_min = cur2
                        w = cur2
                        while True:
                            w = (3 * w + d) >> 1 if (w & 1) else (w >> 1)
                            if w < cyc_min:
                                cyc_min = w
                            if w == cur2:
                                break
                        inf_starts.append((x, cyc_min))
                        break
                    seen.add(cur2)

        hist_all[b_idx][s] += 1
        if not is_inf:
            hist_bulk[b_idx][s] += 1

    def to_obs(hist):
        res = {}
        cum = [0] * (max_S + 2)
        for bi, L in enumerate(L_sorted):
            hb = hist[bi]
            for s in range(max_S + 2):
                cum[s] += hb[s]
            obs = [0] * (max_S + 1)
            run = cum[max_S + 1]
            for S in range(max_S, -1, -1):
                obs[S] = run
                run += cum[S]
            res[L] = obs
        return res

    return to_obs(hist_all), to_obs(hist_bulk), inf_starts


def scan_control_5n_plus_1(L_list: list[int], p_max: int):
    """Exact scan for 5n+1: C(x) = (5x+1)/2 (odd), x/2 (even)."""
    L_sorted = sorted(L_list)
    max_L = L_sorted[-1]
    max_S = p_max * max_L
    bounds = [1 << L for L in L_sorted]
    num_buckets = len(L_sorted)
    hist = [[0] * (max_S + 2) for _ in range(num_buckets)]

    b_idx = 0
    next_bound = bounds[0]
    for x in range(2, bounds[-1]):
        if x == next_bound:
            b_idx += 1
            next_bound = bounds[b_idx]
        if (x & 1) == 0:
            hist[b_idx][1] += 1
            continue
        cur = x
        s = 0
        while s < max_S:
            s += 1
            if cur & 1:
                cur = (5 * cur + 1) >> 1
            else:
                cur >>= 1
            if cur < x:
                break
        else:
            s = max_S + 1
        hist[b_idx][s] += 1

    res = {}
    cum = [0] * (max_S + 2)
    for bi, L in enumerate(L_sorted):
        hb = hist[bi]
        for s in range(max_S + 2):
            cum[s] += hb[s]
        obs = [0] * (max_S + 1)
        run = cum[max_S + 1]
        for S in range(max_S, -1, -1):
            obs[S] = run
            run += cum[S]
        res[L] = obs
    return res


def scan_control_f2t_5n_plus_1(L_list: list[int], p_max: int):
    """Exact scan for F_2[t] 5n+1: C(p) = ((t^2+1)p + 1)/t (odd), p/t (even).

    Tracks BOTH degree stopping time sigma_deg(p) = inf{s >= 1 : deg(C^s(p)) < deg(p)}
    and integer-order sigma_int(p), plus checks periodic trapping on L = 12.
    """
    L_sorted = sorted(L_list)
    max_L = L_sorted[-1]
    max_S = p_max * max_L
    bounds = [1 << L for L in L_sorted]
    num_buckets = len(L_sorted)
    hist_deg = [[0] * (max_S + 2) for _ in range(num_buckets)]
    hist_int = [[0] * (max_S + 2) for _ in range(num_buckets)]

    # Diagnostic at L = 12: how many of the long survivors are cycle-trapped?
    f2_l12_cycle_count = 0
    f2_l12_surv_120 = 0

    b_idx = 0
    next_bound = bounds[0]
    for p in range(2, bounds[-1]):
        if p == next_bound:
            b_idx += 1
            next_bound = bounds[b_idx]
        if (p & 1) == 0:
            hist_deg[b_idx][1] += 1
            hist_int[b_idx][1] += 1
            continue
        cur = p
        s_deg = max_S + 1
        s_int = max_S + 1
        rel_deg = 0
        for s in range(1, max_S + 1):
            if cur & 1:
                cur = ((cur << 2) ^ cur ^ 1) >> 1
                rel_deg += 1
            else:
                cur >>= 1
                rel_deg -= 1
            if s_int > max_S and cur < p:
                s_int = s
            if rel_deg < 0:
                s_deg = s
                if s_int > max_S:
                    s_int = s
                break
        hist_deg[b_idx][s_deg] += 1
        hist_int[b_idx][s_int] += 1

        if b_idx == 0 and s_deg > 120:
            f2_l12_surv_120 += 1
            # Check if cur cycles within 200 steps
            q = cur
            seen = {q}
            for _ in range(200):
                q = (((q << 2) ^ q ^ 1) >> 1) if (q & 1) else (q >> 1)
                if q in seen:
                    f2_l12_cycle_count += 1
                    break
                seen.add(q)

    def to_obs(hist):
        res = {}
        cum = [0] * (max_S + 2)
        for bi, L in enumerate(L_sorted):
            hb = hist[bi]
            for s in range(max_S + 2):
                cum[s] += hb[s]
            obs = [0] * (max_S + 1)
            run = cum[max_S + 1]
            for S in range(max_S, -1, -1):
                obs[S] = run
                run += cum[S]
            res[L] = obs
        return res

    return to_obs(hist_deg), to_obs(hist_int), (f2_l12_surv_120, f2_l12_cycle_count)


def scan_control_myopic_steered(m: int, L_list: list[int], p_max: int):
    """Exact scan for myopic m-steered map:
    On odd x: if v_2(3x+1) >= m, replace d=1 by smallest d in {7,13,19,25,31,37,43}
    with v_2(3x+d) == 1 (always d=7 since 3x+1 == 0 mod 2^m => 3x+7 == 2 mod 4).
    """
    L_sorted = sorted(L_list)
    max_L = L_sorted[-1]
    max_S = p_max * max_L
    bounds = [1 << L for L in L_sorted]
    num_buckets = len(L_sorted)
    hist = [[0] * (max_S + 2) for _ in range(num_buckets)]

    mask_m = (1 << m) - 1
    for r in range(1, 1 << m, 2):
        if ((3 * r + 1) & mask_m) == 0:
            assert ((3 * r + 7) & 3) == 2

    b_idx = 0
    next_bound = bounds[0]
    for x in range(2, bounds[-1]):
        if x == next_bound:
            b_idx += 1
            next_bound = bounds[b_idx]
        if (x & 1) == 0:
            hist[b_idx][1] += 1
            continue
        cur = x
        s = 0
        while s < max_S:
            s += 1
            if cur & 1:
                y = 3 * cur + 1
                if (y & mask_m) == 0:
                    cur = (y + 6) >> 1
                else:
                    cur = y >> 1
            else:
                cur >>= 1
            if cur < x:
                break
        else:
            s = max_S + 1
        hist[b_idx][s] += 1

    res = {}
    cum = [0] * (max_S + 2)
    for bi, L in enumerate(L_sorted):
        hb = hist[bi]
        for s in range(max_S + 2):
            cum[s] += hb[s]
        obs = [0] * (max_S + 1)
        run = cum[max_S + 1]
        for S in range(max_S, -1, -1):
            obs[S] = run
            run += cum[S]
        res[L] = obs
    return res


def theoretical_steered_delta(m: int) -> float:
    """Exact Cramer large-deviation exponential decay rate (bits per compressed step)
    for the myopic m-steered map.
    """
    probs = [(1, 0.5 + 2.0 ** (-(m - 1)))]
    for k in range(2, m):
        probs.append((k, 2.0 ** (-k)))
    mean_a = sum(k * p for k, p in probs)
    if mean_a <= LOG2_3:
        return 0.0

    lo, hi = 0.0, 10.0
    for _ in range(100):
        m1 = lo + (hi - lo) / 3.0
        m2 = hi - (hi - lo) / 3.0
        f1 = -m1 * LOG2_3 - math.log2(sum(p * (2.0 ** (-m1 * k)) for k, p in probs))
        f2 = -m2 * LOG2_3 - math.log2(sum(p * (2.0 ** (-m2 * k)) for k, p in probs))
        if f1 < f2:
            lo = m1
        else:
            hi = m2
    lam = 0.5 * (lo + hi)
    rate_per_odd = -lam * LOG2_3 - math.log2(sum(p * (2.0 ** (-lam * k)) for k, p in probs))
    return rate_per_odd / LOG2_3


# ---------------------------------------------------------------------------
# Experiment 2 — Coalescence & T^{pL}(E_p) Image-Collapse Measurement
# ---------------------------------------------------------------------------

def run_experiment2_coalescence(
    survivors_by_bucket: list[list[tuple[int, int]]],
    L_sorted: list[int],
    L_exp2: list[int],
    p_list: list[int],
    n_adm: list[int],
):
    """For each L in L_exp2 and p in p_list, analyze E_p(L) = {2 <= x < 2^L : sigma(x) > pL}:
      - Synchronous distinct image count |C^{pL}(E_p)| and max multiplicity
      - Asynchronous highway components (union-find on exact orbit states up to step pL)
      - Largest highway cluster (identified by min starter x and peak height)
      - Image height distribution y / 2^L (median, mean, max)
      - Direct Gap #2 test: weighted fraction of y = C^{pL}(x) with sigma(y) > L vs N_adm(L)/2^L
    """
    results = {}
    for L in L_exp2:
        base_E1 = []
        for bi, Lb in enumerate(L_sorted):
            if Lb <= L:
                for x, s in survivors_by_bucket[bi]:
                    if s > L:
                        base_E1.append((x, s))
        two_L = float(1 << L)
        p_adm_L = n_adm[L] / two_L
        results[L] = {}
        base_E1.sort()

        for p in p_list:
            S = p * L
            Ep = [(x, s) for x, s in base_E1 if s > S]
            n_ep = len(Ep)
            if n_ep == 0:
                results[L][p] = {"n_ep": 0}
                continue

            parent = list(range(n_ep))

            def find(a: int) -> int:
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a

            def union(a: int, b: int) -> None:
                ra, rb = find(a), find(b)
                if ra != rb:
                    if ra < rb:
                        parent[rb] = ra
                    else:
                        parent[ra] = rb

            state_owner: dict[int, int] = {}
            img_counts: Counter[int] = Counter()
            img_first_x: dict[int, int] = {}
            heights = []
            peaks = [0] * n_ep
            next_pass_surv = 0

            for idx, (x, sig) in enumerate(Ep):
                if sig > S + L:
                    next_pass_surv += 1
                cur = x
                pk = cur
                owner = state_owner.get(cur)
                if owner is None:
                    state_owner[cur] = idx
                else:
                    union(idx, owner)
                for _ in range(S):
                    if cur & 1:
                        cur = (3 * cur + 1) >> 1
                    else:
                        cur >>= 1
                    if cur > pk:
                        pk = cur
                    owner = state_owner.get(cur)
                    if owner is None:
                        state_owner[cur] = idx
                    else:
                        union(idx, owner)
                peaks[idx] = pk
                img_counts[cur] += 1
                if cur not in img_first_x:
                    img_first_x[cur] = x
                heights.append(cur / two_L)

            n_sync = len(img_counts)
            top_y, max_mult = img_counts.most_common(1)[0]
            top_y_first_x = img_first_x[top_y]

            comp_members: dict[int, list[int]] = defaultdict(list)
            for idx in range(n_ep):
                comp_members[find(idx)].append(idx)
            comp_sizes = sorted(
                ((len(idxs), Ep[idxs[0]][0], max(peaks[i] for i in idxs)) for idxs in comp_members.values()),
                reverse=True,
            )
            n_highways = len(comp_sizes)
            top1_size, top1_min_x, top1_peak = comp_sizes[0]
            top5_size = sum(c[0] for c in comp_sizes[:5])

            heights.sort()
            med_h = heights[n_ep // 2] if (n_ep % 2 == 1) else 0.5 * (heights[n_ep // 2 - 1] + heights[n_ep // 2])
            mean_h = sum(heights) / n_ep
            max_h = heights[-1]

            # Gap #2 test: check sigma(y) > L for every distinct y = C^{pL}(x)
            distinct_img_e1 = 0
            weighted_img_e1 = 0
            for y, mult in img_counts.items():
                if exact_sigma_3n_plus_d(y, 1, L) > L:
                    distinct_img_e1 += 1
                    weighted_img_e1 += mult

            results[L][p] = {
                "n_ep": n_ep,
                "n_sync": n_sync,
                "sync_ratio": n_sync / n_ep,
                "max_mult": max_mult,
                "top_y": top_y,
                "top_y_first_x": top_y_first_x,
                "n_highways": n_highways,
                "hw_ratio": n_highways / n_ep,
                "top1_size": top1_size,
                "top1_min_x": top1_min_x,
                "top1_peak": top1_peak,
                "top1_frac": top1_size / n_ep,
                "top5_frac": top5_size / n_ep,
                "med_h": med_h,
                "mean_h": mean_h,
                "max_h": max_h,
                "img_e1_distinct_frac": distinct_img_e1 / n_sync,
                "img_e1_weighted_frac": weighted_img_e1 / n_ep,
                "p_adm_L": p_adm_L,
                "next_pass_frac": next_pass_surv / n_ep,
            }
    return results


# ---------------------------------------------------------------------------
# Experiment 3 — Exact Syracuse Distribution on Z / 3^n Z & Radix-3 FFT
# ---------------------------------------------------------------------------

def exact_geom_mul_unit_group(P: list[float], M: int) -> list[float]:
    """Given probability vector P[0..M-1] on cyclic group Z / M Z,
    return exact Q[u] = sum_{k=1}^infty 2^{-k} P[(u - k) mod M] in O(M) time.
    """
    Q = [0.0] * M
    if M <= 100:
        scale = 1.0 / (1.0 - 2.0 ** (-M))
        s = 0.0
        w = 0.5
        for k in range(1, M + 1):
            s += w * P[(M - k) % M]
            w *= 0.5
        Q[0] = s * scale
    else:
        s = 0.0
        w = 0.5
        for k in range(1, 81):
            s += w * P[M - k]
            w *= 0.5
        Q[0] = s

    for u in range(1, M):
        Q[u] = 0.5 * (P[u - 1] + Q[u - 1])

    err = abs(Q[0] - 0.5 * (P[M - 1] + Q[M - 1]))
    assert err < 1e-13, f"Geometric convolution wrap error {err}"
    return Q


def compute_syr_residue_dist(n: int, extra_steps: int = 0) -> list[float]:
    """Compute the EXACT distribution mu_n on Z / 3^n Z of:
      syrResidue_n(a) = 2^{extra} * sum_{j=0}^{n-1} 3^{n-1-j} 2^{A_j} (mod 3^n)
    where A_0 = 0, A_j = a_0 + ... + a_{j-1}, a_i ~ i.i.d. Geom(1/2),
    and `extra` is the sum of `extra_steps` additional independent Geom(1/2) variables.
    """
    N = 3 ** n
    M = 2 * (3 ** (n - 1))

    pow2 = [0] * M
    dlog = [-1] * N
    cur = 1
    for u in range(M):
        pow2[u] = cur
        dlog[cur] = u
        cur = (cur << 1) % N
    assert cur == 1

    P = [0.0] * M
    P[0] = 1.0

    step3 = 3
    for _k in range(1, n):
        Q = exact_geom_mul_unit_group(P, M)
        P_next = [0.0] * M
        for u in range(M):
            r = pow2[u] + step3
            if r >= N:
                r -= N
            P_next[dlog[r]] = Q[u]
        P = P_next
        step3 *= 3

    for _ in range(extra_steps):
        P = exact_geom_mul_unit_group(P, M)

    mu = [0.0] * N
    for u in range(M):
        mu[pow2[u]] = P[u]

    assert abs(sum(mu) - 1.0) < 1e-11
    return mu


def fft_radix3(data: list[float], n: int) -> list[complex]:
    """Exact iterative radix-3 Cooley-Tukey DFT on length N = 3^n."""
    N = 3 ** n
    assert len(data) == N

    rev = [0] * N
    for i in range(1, N):
        x = i
        r = 0
        for _ in range(n):
            r = r * 3 + (x % 3)
            x //= 3
        rev[i] = r

    A = [complex(data[rev[i]], 0.0) for i in range(N)]
    half_sqrt3_neg_i = complex(0.0, -0.5 * math.sqrt(3.0))
    two_pi = 2.0 * math.pi

    m = 1
    for _stage in range(n):
        step = 3 * m
        ang = -two_pi / step
        w1 = [cmath.exp(complex(0.0, ang * j)) for j in range(m)]
        w2 = [w * w for w in w1]
        for k in range(0, N, step):
            k1 = k + m
            k2 = k1 + m
            for j in range(m):
                a0 = A[k + j]
                a1 = w1[j] * A[k1 + j]
                a2 = w2[j] * A[k2 + j]
                t1 = a1 + a2
                t2 = (a1 - a2) * half_sqrt3_neg_i
                b0 = a0 - 0.5 * t1
                A[k + j] = a0 + t1
                A[k1 + j] = b0 + t2
                A[k2 + j] = b0 - t2
        m = step
    return A


def verify_all_unit_tests():
    """Exhaustive exactness verification before running experiments:
      1. Affine jump table matches step-by-step exact_sigma_3n_plus_d for ALL x in [2, 2^13)
         and ALL d in {+1, -1, +5} (zero discrepancies!).
      2. Radix-3 FFT matches naive O(N^2) DFT at n = 2, 3 (< 1e-11).
      3. O(n 3^n) Syracuse distribution matches brute-force summation at n = 3 (< 1e-9).
      4. Cramer rate function at m = 100 matches exact DELTA_0 (< 1e-7).
    """
    # 1. Exactness of affine jump table vs brute-force on [2, 2^13) for d in {+1, -1, +5}
    bits = 12
    mask = (1 << bits) - 1
    max_S = 120
    for d in (1, -1, 5):
        stop_t, safe_x, mult3, add_c = build_affine_table_3n_plus_d(d, bits)
        for x in range(2, 1 << 13):
            s_ref = exact_sigma_3n_plus_d(x, d, max_S)
            r = x & mask
            st = stop_t[r]
            if st != 0 and x > safe_x[r]:
                s_fast = st
            elif st == 0 and x > safe_x[r]:
                cur = (mult3[r] * x + add_c[r]) >> bits
                s_fast = bits
                while s_fast < max_S:
                    s_fast += 1
                    cur = ((3 * cur + d) >> 1) if (cur & 1) else (cur >> 1)
                    if cur < x:
                        break
                else:
                    s_fast = max_S + 1
            else:
                s_fast = exact_sigma_3n_plus_d(x, d, max_S)
            assert s_fast == s_ref, f"Mismatch for d={d}, x={x}: fast={s_fast} vs ref={s_ref}"

    # 2. Radix-3 FFT vs naive DFT
    for n in (2, 3):
        N = 3 ** n
        vec = [(i * 7 + 3) % 11 / 17.0 for i in range(N)]
        fast = fft_radix3(vec, n)
        max_err = 0.0
        for xi in range(N):
            s = 0j
            for r in range(N):
                s += vec[r] * cmath.exp(complex(0.0, -2.0 * math.pi * xi * r / N))
            max_err = max(max_err, abs(fast[xi] - s))
        assert max_err < 1e-11, f"FFT error at n={n}: {max_err}"

    # 3. Syracuse distribution vs brute force at n = 3
    N = 27
    mu_fast = compute_syr_residue_dist(3, extra_steps=0)
    mu_brute = [0.0] * N
    for a0 in range(1, 36):
        p0 = 2.0 ** (-a0)
        t1 = (9 + 3 * pow(2, a0, N)) % N
        for a1 in range(1, 36):
            r = (t1 + pow(2, a0 + a1, N)) % N
            mu_brute[r] += p0 * (2.0 ** (-a1))
    assert max(abs(mu_fast[r] - mu_brute[r]) for r in range(N)) < 1e-9

    # 4. Cramer rate function vs DELTA_0
    assert abs(theoretical_steered_delta(100) - DELTA_0) < 1e-7


def analyze_mu_n(n: int, extra_steps: int = 0, want_shells: bool = False):
    """Compute exact mu_n on Z / 3^n Z and all mixing / Fourier diagnostics."""
    N = 3 ** n
    U = 2 * (3 ** (n - 1))
    unif = 1.0 / U

    mu = compute_syr_residue_dist(n, extra_steps=extra_steps)

    tv = 0.0
    l2_sum = 0.0
    for r in range(N):
        if r % 3 != 0:
            tv += abs(mu[r] - unif)
            l2_sum += mu[r] * mu[r]
        else:
            assert mu[r] == 0.0
    tv *= 0.5
    e2_sq = U * l2_sum - 1.0
    e2 = math.sqrt(max(0.0, e2_sq))

    fhat = fft_radix3(mu, n)
    parseval_lhs = sum(abs(v) ** 2 for v in fhat)
    parseval_rhs = N * l2_sum
    assert abs(parseval_lhs - parseval_rhs) < 1e-8 * parseval_rhs

    max_prim = -1.0
    argmax_xi = -1
    prim_l2_sum = 0.0
    prim_l1_sum = 0.0
    top_modes: list[tuple[float, int]] = []
    shell_energy = [0.0] * (n + 1) if want_shells else None

    for xi in range(N):
        mag = abs(fhat[xi])
        if want_shells:
            if xi == 0:
                v3 = n
            else:
                v3 = 0
                tmp = xi
                while tmp % 3 == 0:
                    v3 += 1
                    tmp //= 3
            shell_energy[v3] += mag * mag
        if xi % 3 == 0:
            continue
        prim_l2_sum += mag * mag
        prim_l1_sum += mag
        if mag > max_prim:
            max_prim = mag
            argmax_xi = xi
        if xi <= N // 2:
            if len(top_modes) < 6:
                top_modes.append((mag, xi))
                top_modes.sort(reverse=True)
            elif mag > top_modes[-1][0]:
                top_modes[-1] = (mag, xi)
                top_modes.sort(reverse=True)

    a2 = math.sqrt(prim_l2_sum / U)
    a1 = prim_l1_sum / U
    top5_pairs_e = 2.0 * sum(m * m for m, _ in top_modes[:5])
    top5_energy_frac = top5_pairs_e / prim_l2_sum if prim_l2_sum > 0 else 0.0

    return {
        "n": n,
        "N": N,
        "U": U,
        "tv": tv,
        "e2": e2,
        "e2_sq": e2_sq,
        "max_prim": max_prim,
        "argmax_xi": argmax_xi,
        "a2": a2,
        "a1": a1,
        "prim_l2_sum": prim_l2_sum,
        "top_modes": top_modes,
        "top5_energy_frac": top5_energy_frac,
        "shell_energy": shell_energy,
    }


def main():
    t0 = time.perf_counter()
    verify_all_unit_tests()
    print(f"[All unit tests passed (including 2^13 exact jump-table check on d=+1,-1,+5) in {time.perf_counter() - t0:.3f}s]")
    print(f"Constants: log2(3) = {LOG2_3:.8f}, delta_0 = {DELTA_0:.8f}, "
          f"delta(m=4) = {theoretical_steered_delta(4):.8f}, "
          f"delta(m=5) = {theoretical_steered_delta(5):.8f}")
    print()

    # =========================================================================
    # EXPERIMENT 1: Multi-Pass Terras Tail (MPT) across 3n+1 and 5+1 controls
    # =========================================================================
    t1 = time.perf_counter()
    L_std = [12, 14, 16, 18, 20]
    L_ctrl = [12, 14, 16, 18]
    p_report = [1, 2, 3, 4, 6, 8, 10]
    p_max = 10

    n_adm = compute_n_adm(p_max * max(L_std))
    obs_3n1, surv_buckets, L_sorted, coeff_mismatches = scan_3n_plus_1_exact(L_std, p_max)
    print(f"=== EXPERIMENT 1A: Standard 3n+1 Multi-Pass Terras Tail (scan {time.perf_counter() - t1:.2f}s) ===")
    print(f"Exact sigma(x) vs sigma_coeff(x) mismatches on [2, 2^14): {coeff_mismatches}")

    max_obs_over_pred = 0.0
    max_obs_over_pred_at = None
    max_obs_over_L2_pred = 0.0
    max_obs_over_L2_pred_at = None

    print(f"{'L':>2} {'p':>2} {'S=pL':>4} {'obs':>9} {'pred':>11} {'obs/pred':>9} {'obs/(L^2*pr)':>12} {'R_p(L)':>9} {'2^(-d0*L)':>9} {'R_p/2^-d0L':>10}")
    for L in L_std:
        two_L = 1 << L
        step_decay = 2.0 ** (-DELTA_0 * L)
        for p in p_report:
            S = p * L
            obs = obs_3n1[L][S]
            pred = two_L * n_adm[S] / float(1 << S)
            ratio = obs / pred if pred > 0 else 0.0
            gate_ratio = obs / (L * L * pred) if pred > 0 else 0.0
            if p < p_max:
                obs_next = obs_3n1[L][(p + 1) * L]
                rp = obs_next / obs if obs > 0 else 0.0
                rp_str = f"{rp:9.5f}"
                rp_norm = f"{rp / step_decay:10.4f}" if obs > 0 else f"{'N/A':>10}"
            else:
                rp_str = f"{'-':>9}"
                rp_norm = f"{'-':>10}"
            print(f"{L:2d} {p:2d} {S:4d} {obs:9d} {pred:11.2f} {ratio:9.4f} {gate_ratio:12.6f} {rp_str} {step_decay:9.5f} {rp_norm}")

    for L in L_std:
        two_L = 1 << L
        for p in range(1, p_max + 1):
            S = p * L
            obs = obs_3n1[L][S]
            pred = two_L * n_adm[S] / float(1 << S)
            r = obs / pred
            g = obs / (L * L * pred)
            if r > max_obs_over_pred:
                max_obs_over_pred = r
                max_obs_over_pred_at = (L, p, obs, pred)
            if g > max_obs_over_L2_pred:
                max_obs_over_L2_pred = g
                max_obs_over_L2_pred_at = (L, p, obs, pred)
    print(f"Across ALL p=1..10, L=12..20:")
    print(f"  Peak obs/pred       = {max_obs_over_pred:.4f} at (L,p,obs,pred)={max_obs_over_pred_at}")
    print(f"  Peak obs/(L^2*pred) = {max_obs_over_L2_pred:.6f} at (L,p,obs,pred)={max_obs_over_L2_pred_at}")
    print(f"  Gate-0 criterion obs <= L^2 * pred: {'PASS' if max_obs_over_L2_pred <= 1.0 else 'FAIL'}")
    print()

    # Controls
    t1b = time.perf_counter()
    obs_3nm1_all, obs_3nm1_bulk, inf_3nm1 = scan_control_3n_plus_d(-1, L_ctrl, p_max)
    obs_3np5_all, obs_3np5_bulk, inf_3np5 = scan_control_3n_plus_d(5, L_ctrl, p_max)
    obs_5np1 = scan_control_5n_plus_1(L_ctrl, p_max)
    obs_f2_deg, obs_f2_int, (f2_surv, f2_cyc) = scan_control_f2t_5n_plus_1(L_ctrl, p_max)
    obs_m4 = scan_control_myopic_steered(4, L_ctrl, p_max)
    obs_m5 = scan_control_myopic_steered(5, L_ctrl, p_max)
    print(f"=== EXPERIMENT 1B: 5+1 Control Maps (L = 12..18, scan {time.perf_counter() - t1b:.2f}s) ===")
    cyc_3nm1_counts = Counter(cm for _, cm in inf_3nm1)
    cyc_3np5_counts = Counter(cm for _, cm in inf_3np5)
    print(f"3n-1 cycle-trapped (sigma=inf) starts in [2, 2^18): count={len(inf_3nm1)}, by cycle_min={dict(sorted(cyc_3nm1_counts.items()))}, starts={inf_3nm1}")
    print(f"3n+5 cycle-trapped (sigma=inf) starts in [2, 2^18): count={len(inf_3np5)}, by cycle_min={dict(sorted(cyc_3np5_counts.items()))}")
    print(f"F_2[t] 5n+1 at L=12: {f2_cyc}/{f2_surv} ({100*f2_cyc/f2_surv:.1f}%) of sigma_deg>120 starts are periodic cycle-trapped!")

    for L in L_ctrl:
        two_L = 1 << L
        print(f"\n--- Controls at L = {L} (2^L = {two_L}) ---")
        print(f"{'p':>2} {'S':>3} {'3n+1_pred':>9} | {'3n-1(all/blk)':>15} {'3n+5(all/blk)':>15} {'5n+1(frac)':>13} {'F2[t]_deg(cat)':>16} {'m=4(frac)':>12} {'m=5(obs/pr)':>14}")
        for p in p_report:
            S = p * L
            pred = two_L * n_adm[S] / float(1 << S)
            c_m1_a = obs_3nm1_all[L][S]
            c_m1_b = obs_3nm1_bulk[L][S]
            c_p5_a = obs_3np5_all[L][S]
            c_p5_b = obs_3np5_bulk[L][S]
            c_5 = obs_5np1[L][S]
            c_f2 = obs_f2_deg[L][S]
            cat_pred = two_L * math.comb(S, S // 2) / float(1 << S)
            c_m4 = obs_m4[L][S]
            c_m5 = obs_m5[L][S]
            print(
                f"{p:2d} {S:3d} {pred:9.1f} | "
                f"{c_m1_a:7d}/{c_m1_b:<7d} {c_p5_a:7d}/{c_p5_b:<7d} "
                f"{c_5:6d}({c_5/two_L:.3f}) {c_f2:6d}({c_f2/cat_pred:5.2f}x) "
                f"{c_m4:6d}({c_m4/two_L:.3f}) {c_m5:6d}({c_m5/pred:5.2f}x)"
            )

    print("\n--- Control Diagnostics at L = 18 ---")
    L = 18
    two_L = 1 << L
    d_m5_th = theoretical_steered_delta(5)
    print(f"F_2[t] 5n+1 at L=18: p=10 (S=180) sigma_deg={obs_f2_deg[18][180]} ({obs_f2_deg[18][180]/two_L:.4f}), "
          f"sigma_int={obs_f2_int[18][180]} ({obs_f2_int[18][180]/two_L:.4f}), "
          f"random-walk pred={two_L * math.comb(180, 90) / (1 << 180):.1f}")
    print(f"Myopic m=5 decay rate: theory delta(m=5)={d_m5_th:.6f} (2^(-d*18)={2**(-d_m5_th*18):.4f}), "
          f"empirical R_p(18) for p=1..9:")
    m5_rps = [f"p={p}:{obs_m5[18][(p+1)*18]/obs_m5[18][p*18]:.4f}" for p in range(1, 10)]
    print("  " + ", ".join(m5_rps))
    for name, o_bulk in [("3n-1 bulk", obs_3nm1_bulk), ("3n+5 bulk", obs_3np5_bulk)]:
        mx_r = 0.0
        mx_g = 0.0
        mx_at = None
        for Lc in L_ctrl:
            two_Lc = 1 << Lc
            for p in range(1, p_max + 1):
                S = p * Lc
                pred = two_Lc * n_adm[S] / float(1 << S)
                r = o_bulk[Lc][S] / pred
                g = o_bulk[Lc][S] / (Lc * Lc * pred)
                if r > mx_r:
                    mx_r = r
                    mx_at = (Lc, p, o_bulk[Lc][S], pred)
                if g > mx_g:
                    mx_g = g
        print(f"{name}: peak obs/pred = {mx_r:.4f} at {mx_at}, peak obs/(L^2*pred) = {mx_g:.6f}")
    print()

    # =========================================================================
    # EXPERIMENT 2: Coalescence & T^{pL}(E_p) Image Collapse
    # =========================================================================
    t2 = time.perf_counter()
    L_exp2 = [12, 14, 16, 18, 20]
    p_exp2 = [1, 2, 3, 4, 6, 8]
    coal = run_experiment2_coalescence(surv_buckets, L_sorted, L_exp2, p_exp2, n_adm)
    print(f"=== EXPERIMENT 2: Coalescence & Image Collapse ({time.perf_counter() - t2:.2f}s) ===")
    print(
        f"{'L':>2} {'p':>2} {'|E_p|':>7} {'|Sync|':>7} {'Syc/E':>6} {'MaxM':>5} "
        f"{'|Hw|':>6} {'Hw/E':>6} {'Top1(x*,%,peak)':>24} {'Top5%':>6} "
        f"{'MedY/2L':>8} {'MaxY/2L':>9} {'ImgE1/Adm':>10}"
    )
    for L in L_exp2:
        for p in p_exp2:
            d = coal[L][p]
            if d["n_ep"] == 0:
                print(f"{L:2d} {p:2d} {0:7d} (empty)")
                continue
            top1_s = f"{d['top1_min_x']}({100*d['top1_frac']:4.1f}%,pk={d['top1_peak']})"
            img_ratio = d["img_e1_weighted_frac"] / d["p_adm_L"]
            print(
                f"{L:2d} {p:2d} {d['n_ep']:7d} {d['n_sync']:7d} {d['sync_ratio']:6.3f} {d['max_mult']:5d} "
                f"{d['n_highways']:6d} {d['hw_ratio']:6.3f} {top1_s:>24} {100*d['top5_frac']:5.1f}% "
                f"{d['med_h']:8.2f} {d['max_h']:9.1f} {img_ratio:10.4f}"
            )
    print()

    # =========================================================================
    # EXPERIMENT 3: Exact Syracuse Averaged L^2 / L^1 / Max Fourier Decay on Z/3^n Z
    # =========================================================================
    t3 = time.perf_counter()
    print("=== EXPERIMENT 3A: Exact Syracuse Residue Q_n (A_0=0, n-1 Geom(1/2) steps) on Z / 3^n Z ===")
    print(
        f"{'n':>2} {'3^n':>7} {'TV(U)':>9} {'TV_rat':>7} {'E_2(n)':>9} {'PrimL2':>8} "
        f"{'M_prim':>9} {'M_rat':>7} {'A_2(n)':>9} {'A2_rat':>7} "
        f"{'A_1(n)':>9} {'A1_rat':>7} {'Top5E%':>7} {'argmax_xi (xi/3^n)':>21}"
    )
    res_q0 = []
    for n in range(2, 12):
        r = analyze_mu_n(n, extra_steps=0, want_shells=(n == 10))
        res_q0.append(r)
        if len(res_q0) >= 2:
            prev = res_q0[-2]
            tv_rat = f"{r['tv']/prev['tv']:7.4f}"
            m_rat = f"{r['max_prim']/prev['max_prim']:7.4f}"
            a2_rat = f"{r['a2']/prev['a2']:7.4f}"
            a1_rat = f"{r['a1']/prev['a1']:7.4f}"
        else:
            tv_rat = m_rat = a2_rat = a1_rat = f"{'-':>7}"
        xi_min = min(r["argmax_xi"], r["N"] - r["argmax_xi"])
        xi_info = f"{xi_min} ({xi_min/r['N']:.5f})"
        print(
            f"{n:2d} {r['N']:7d} {r['tv']:9.6f} {tv_rat} {r['e2']:9.6f} {r['prim_l2_sum']:8.4f} "
            f"{r['max_prim']:9.6f} {m_rat} {r['a2']:9.6f} {a2_rat} "
            f"{r['a1']:9.6f} {a1_rat} {100*r['top5_energy_frac']:6.2f}% {xi_info:>21}"
        )

    for r in res_q0[-2:]:
        N = r["N"]
        modes_str = ", ".join(f"xi={xi} (xi/3^n={xi/N:.5f}, |f|={m:.5f})" for m, xi in r["top_modes"][:5])
        print(f"  n={r['n']} top primitive modes: {modes_str}")

    # Shell-by-shell 3-adic energy breakdown at n = 10
    r10 = res_q0[8]  # n = 10
    print("\n--- 3-adic Valuation Shell L^2 Energy Decomposition at n = 10 (N = 59,049) ---")
    for v3, e in enumerate(r10["shell_energy"]):
        cnt = 1 if v3 == 10 else 2 * (3 ** (9 - v3))
        print(f"  v_3(xi) = {v3:2d} (count={cnt:5d}): sum|fhat|^2 = {e:9.5f}, RMS = {math.sqrt(e/cnt):.6f}")

    # Power-law vs exponential slope checks on n = 5..11
    print("\n--- Empirical Scaling Fits (n = 5..11) ---")
    for label, key in [("TV(U)", "tv"), ("M_prim", "max_prim"), ("A_2", "a2"), ("A_1", "a1")]:
        xs = [r["n"] for r in res_q0 if r["n"] >= 5]
        ys = [r[key] for r in res_q0 if r["n"] >= 5]
        # Log-linear slope: log(y) ~ a + b*n => rho = exp(b)
        mx = sum(xs) / len(xs)
        ly = [math.log(y) for y in ys]
        mly = sum(ly) / len(ly)
        b_exp = sum((x - mx) * (y - mly) for x, y in zip(xs, ly)) / sum((x - mx) ** 2 for x in xs)
        # Log-log slope: log(y) ~ a - alpha * log(n)
        lx = [math.log(x) for x in xs]
        mlx = sum(lx) / len(lx)
        b_pow = sum((x - mlx) * (y - mly) for x, y in zip(lx, ly)) / sum((x - mlx) ** 2 for x in lx)
        # Compare R^2 of exp vs power-law fit
        r2_exp = (sum((x - mx) * (y - mly) for x, y in zip(xs, ly)) ** 2) / (
            sum((x - mx) ** 2 for x in xs) * sum((y - mly) ** 2 for y in ly)
        )
        r2_pow = (sum((x - mlx) * (y - mly) for x, y in zip(lx, ly)) ** 2) / (
            sum((x - mlx) ** 2 for x in lx) * sum((y - mly) ** 2 for y in ly)
        )
        print(f"  {label:7s}: exp rho = {math.exp(b_exp):.5f} (R^2={r2_exp:.6f}) | "
              f"power-law n^({b_pow:.4f}) (R^2={r2_pow:.6f})")

    print("\n=== EXPERIMENT 3B: Cross-check Q_n^{(1)} (n Geom steps) & Oversampled Q_{n, 2n} (2n steps) ===")
    print(f"{'n':>2} | {'Q^(1) TV':>10} {'Q^(1) E_2':>10} {'Q^(1) M_p':>10} {'Q^(1) A_2':>10} | "
          f"{'2n TV':>10} {'2n E_2':>10} {'2n M_p':>10} {'2n A_2':>10}")
    for n in range(2, 11):
        r1 = analyze_mu_n(n, extra_steps=1)
        r2n = analyze_mu_n(n, extra_steps=n + 1)
        print(
            f"{n:2d} | {r1['tv']:10.6f} {r1['e2']:10.6f} {r1['max_prim']:10.6f} {r1['a2']:10.6f} | "
            f"{r2n['tv']:10.6f} {r2n['e2']:10.6f} {r2n['max_prim']:10.6f} {r2n['a2']:10.6f}"
        )

    print(f"\n[Experiment 3 finished in {time.perf_counter() - t3:.2f}s]")
    print(f"[TOTAL RUNTIME: {time.perf_counter() - t0:.2f}s]")


if __name__ == "__main__":
    main()
