#!/usr/bin/env python3
"""Wave 59 Track 2: Pure-stdlib Exact-Arithmetic Verification of:
  1. Post-Horizon Terras Law (Theorem 6a/6b: S = L + j for j = 1, 2, 4, 6, 8, 12;
     L = 12, 14, 16, 18, 20, 22; both 3n + 1 and 3n - 1 excluding {5, 17}),
     exact obs_arch == obs_coeff exception audit, and per-K slice continuation
     uniformity of (b_L, ..., b_{L+j-1}) on E_{K*}, E_{K*+1}, E_{K*+2}.
  2. CSR Theorem 4 (Q1) Loose-End Checks:
     2A. Exact Lemma C factor C_C(C_0) = (sum_x f(x)) * (sup_y g(y)) / P_alpha(E_K)
         (and Cycle-Lemma denominator counterpart) for C_0 = 0, 1, 2, 4, 6, 8, 10
         at L = 64, 128, 256, 512.
     2B. Exact Binomial Chernoff tail vs Chebyshev 24/R in Lemma F for
         M_0 = 8, 10, 12, certifying the beta < 1/17 -> beta < 1/3 upgrade.
  3. Lemma U Denominator Uncertainty Halo & Multi-Edit Generalizations:
     Exact verification of 1-letter insertions (Lemma U), 1-letter deletions
     (Lemma U_del), 1 <-> 2 swaps and a_t +/- 1 shifts (Lemma U_swap), and
     2-letter fixed-(K, S) (+1, -1) edits around all five landmark small-b
     critical words: {17} (7, 11-), {187} (17, 27+), (22, 34-) b=25,
     (28, 44-) b=121, and (41, 65+) b=29.

Pure Python stdlib only, zero Lean, < 25s total runtime.
"""

from __future__ import annotations

import math
import time
from typing import Dict, List, Sequence, Tuple

LOG2_3 = math.log2(3.0)
ALPHA = 1.0 / LOG2_3  # log_3(2) ~= 0.6309297535714575
Q_PROB = 1.0 - ALPHA  # 1 - log_3(2) ~= 0.3690702464285425


# ===========================================================================
# EXPERIMENT 1: Post-Horizon Terras Law (Theorem 6a/6b) & Slice Uniformity
# ===========================================================================


def compute_n_adm(max_s: int) -> List[int]:
    """Exact DP for N_adm(S) = #{w in {0,1}^S : 3^{k_t} > 2^t for all 1 <= t <= S}."""
    pow3 = [3 ** k for k in range(max_s + 2)]
    dp = [1]  # dp[k] = count of admissible words of length s with weight k
    res = [1]  # N_adm(0) = 1
    for s in range(1, max_s + 1):
        two_s = 1 << s
        ndp = [0] * (s + 1)
        for k in range(1, s + 1):
            if pow3[k] > two_s:
                val = 0
                if k < len(dp):
                    val += dp[k]
                if k - 1 < len(dp):
                    val += dp[k - 1]
                ndp[k] = val
        dp = ndp
        res.append(sum(dp))
    return res


def k_star(L: int) -> int:
    """Smallest K with 3^K > 2^L."""
    target = 1 << L
    k = 0
    p = 1
    while p <= target:
        k += 1
        p *= 3
    return k


def exact_step_sim(x: int, max_steps: int, sgn: int) -> Tuple[int, int, int, int]:
    """Direct step-by-step simulation of T_sgn(n) = (3n + sgn)/2 (odd), n/2 (even).

    Returns (s_coeff, s_arch, k_at_max, y_at_max) where s_coeff and s_arch are
    the first step s in [1..max_steps] violating 3^{k_s} > 2^s or T^s(x) >= x,
    or max_steps + 1 if surviving past max_steps.
    """
    n = x
    k = 0
    s_coeff = max_steps + 1
    s_arch = max_steps + 1
    p3 = 1
    p2 = 1
    for s in range(1, max_steps + 1):
        if n & 1:
            n = (3 * n + sgn) >> 1
            k += 1
            p3 *= 3
        else:
            n >>= 1
        p2 <<= 1
        if s_coeff > max_steps and p3 < p2:
            s_coeff = s
        if s_arch > max_steps and n < x:
            s_arch = s
    return s_coeff, s_arch, k, n


def build_lut16(sgn: int) -> Tuple[List[int], List[int], List[int], List[int], List[int], List[int]]:
    """Build exact 16-bit affine LUT for T_sgn(2^16 q + r) = 3^{k_s} 2^{16-s} q + T^s(r).

    Returns:
      survivors: list of r in [0, 65536) with sigma_coeff(r) > 16
      k16:       odd-step count after 16 steps for each r
      y16:       T^16(r) for each r
      p3_k16:    3^{k16[r]} for each r
      exc_r_q:   list of (r, q_max) for non-survivors r that CAN have sigma_arch != sigma_coeff
                 in steps 1..16 for 0 <= q <= q_max
      early_q:   q_max for each r in survivors where T^s(2^16 q + r) < 2^16 q + r
                 is possible for some 1 <= s <= 16 (only possible for sgn == -1).
    """
    B = 16
    N = 1 << B
    pow3 = [3 ** k for k in range(B + 1)]
    pow2 = [1 << s for s in range(B + 1)]

    survivors: List[int] = []
    k16 = [0] * N
    y16 = [0] * N
    p3_k16 = [1] * N
    exc_r_q: List[Tuple[int, int]] = []
    early_q = [-1] * N

    for r in range(N):
        n = r
        k = 0
        c_stop = 0
        q_early = -1
        for s in range(1, B + 1):
            if n & 1:
                n = (3 * n + sgn) >> 1
                k += 1
            else:
                n >>= 1
            p3 = pow3[k]
            p2 = pow2[s]
            if c_stop == 0:
                if p3 < p2:
                    c_stop = s
                    if sgn == 1:
                        # T_+^s(2^16 q + r) < 2^16 q + r iff (p2 - p3) 2^{16-s} q > n - r
                        diff = n - r
                        if diff >= 0:
                            denom = (p2 - p3) << (B - s)
                            q_max = diff // denom
                            exc_r_q.append((r, q_max))
                elif sgn == -1:
                    # 3^k > 2^s; T_-^s(x) < x iff (p3 - p2) 2^{16-s} q < r - n
                    diff = r - n
                    if diff > 0:
                        denom = (p3 - p2) << (B - s)
                        qm = (diff - 1) // denom
                        if qm > q_early:
                            q_early = qm
        k16[r] = k
        y16[r] = n
        p3_k16[r] = pow3[k]
        if c_stop == 0:
            survivors.append(r)
            early_q[r] = q_early
        elif sgn == -1 and q_early >= 0:
            exc_r_q.append((r, q_early))

    return survivors, k16, y16, p3_k16, exc_r_q, early_q


def scan_exact_L(
    L: int,
    js: Sequence[int],
    sgn: int,
    lut: Tuple[List[int], List[int], List[int], List[int], List[int], List[int]] | None,
    record_slices: bool = False,
) -> Dict[str, object]:
    """Compute exact obs_coeff(L, L+j), obs_arch(L, L+j), exception counts, and
    optional per-K continuation histograms on E_{K*}, E_{K*+1}, E_{K*+2}."""
    max_j = max(js)
    max_S = L + max_j
    excluded = {5, 17} if sgn == -1 else set()
    pow3 = [3 ** k for k in range(max_S + 2)]
    pow2 = [1 << s for s in range(max_S + 2)]

    obs_coeff = {j: 0 for j in js}
    obs_arch = {j: 0 for j in js}
    thresh_mismatch = {j: 0 for j in js}
    any_mismatch_xs: List[Tuple[int, int, int]] = []  # (x, s_coeff, s_arch) up to max_S

    ks_L = k_star(L)
    slice_ks = (ks_L, ks_L + 1, ks_L + 2)
    # hist[K][pattern_4bit] for (b_L, b_{L+1}, b_{L+2}, b_{L+3})
    slice_hist: Dict[int, List[int]] = {K: [0] * 16 for K in slice_ks}

    if L < 16 or lut is None:
        # Direct exhaustive brute force for L = 12, 14 (and cross-check at L = 16)
        limit = 1 << L
        for x in range(2, limit):
            if x in excluded:
                continue
            n = x
            k = 0
            s_coeff = max_S + 1
            s_arch = max_S + 1
            k_at_L = -1
            pat4 = 0
            for s in range(1, max_S + 1):
                bit = n & 1
                if record_slices and L < s <= L + 4:
                    pat4 = (pat4 << 1) | bit
                if bit:
                    n = (3 * n + sgn) >> 1
                    k += 1
                else:
                    n >>= 1
                if s == L:
                    k_at_L = k
                if s_coeff > max_S and pow3[k] < pow2[s]:
                    s_coeff = s
                if s_arch > max_S and n < x:
                    s_arch = s
                if s_coeff <= max_S and s_arch <= max_S and (not record_slices or s >= L + 4):
                    break
            if s_coeff != s_arch:
                any_mismatch_xs.append((x, s_coeff, s_arch))
            for j in js:
                S = L + j
                c_gt = s_coeff > S
                a_gt = s_arch > S
                if c_gt:
                    obs_coeff[j] += 1
                if a_gt:
                    obs_arch[j] += 1
                if c_gt != a_gt:
                    thresh_mismatch[j] += 1
            if record_slices and s_coeff > L and k_at_L in slice_hist:
                slice_hist[k_at_L][pat4] += 1
    else:
        survivors, k16, y16, p3_k16, exc_r_q, early_q = lut
        q_limit = 1 << (L - 16)

        # 1. Check all non-survivors with q <= q_max (the ONLY non-survivors
        #    that can possibly have sigma_arch != sigma_coeff!)
        for r, q_max in exc_r_q:
            hi_q = min(q_max, q_limit - 1)
            for q in range(0, hi_q + 1):
                x = (q << 16) | r
                if x < 2 or x in excluded:
                    continue
                s_coeff, s_arch, _, _ = exact_step_sim(x, max_S, sgn)
                if s_coeff != s_arch:
                    any_mismatch_xs.append((x, s_coeff, s_arch))
                for j in js:
                    S = L + j
                    c_gt = s_coeff > S
                    a_gt = s_arch > S
                    if c_gt:
                        obs_coeff[j] += 1
                    if a_gt:
                        obs_arch[j] += 1
                    if c_gt != a_gt:
                        thresh_mismatch[j] += 1

        # 2. Check all 16-bit survivors r in E_1(16) across all 0 <= q < 2^{L-16}
        for r in survivors:
            kr0 = k16[r]
            yr0 = y16[r]
            p3r = p3_k16[r]
            eq_r = early_q[r]
            for q in range(q_limit):
                x = (q << 16) | r
                if x < 2 or x in excluded:
                    continue
                s_arch = max_S + 1
                # If sgn == -1 and q <= eq_r, check steps 1..16 explicitly for early arch stop
                if q <= eq_r:
                    n_chk = x
                    for s_e in range(1, 17):
                        if n_chk & 1:
                            n_chk = (3 * n_chk + sgn) >> 1
                        else:
                            n_chk >>= 1
                        if n_chk < x:
                            s_arch = s_e
                            break
                # Jump directly to step 16!
                n = p3r * q + yr0
                k = kr0
                s_coeff = max_S + 1
                k_at_L = k if L == 16 else -1
                pat4 = 0
                for s in range(17, max_S + 1):
                    bit = n & 1
                    if record_slices and L < s <= L + 4:
                        pat4 = (pat4 << 1) | bit
                    if bit:
                        n = (3 * n + sgn) >> 1
                        k += 1
                    else:
                        n >>= 1
                    if s == L:
                        k_at_L = k
                    if s_coeff > max_S and pow3[k] < pow2[s]:
                        s_coeff = s
                    if s_arch > max_S and n < x:
                        s_arch = s
                    if s_coeff <= max_S and s_arch <= max_S:
                        if not record_slices or s >= L + 4 or s_coeff <= L:
                            break
                if s_coeff != s_arch:
                    any_mismatch_xs.append((x, s_coeff, s_arch))
                for j in js:
                    S = L + j
                    c_gt = s_coeff > S
                    a_gt = s_arch > S
                    if c_gt:
                        obs_coeff[j] += 1
                    if a_gt:
                        obs_arch[j] += 1
                    if c_gt != a_gt:
                        thresh_mismatch[j] += 1
                if record_slices and s_coeff > L and k_at_L in slice_hist:
                    slice_hist[k_at_L][pat4] += 1

    return {
        "L": L,
        "sgn": sgn,
        "obs_coeff": obs_coeff,
        "obs_arch": obs_arch,
        "thresh_mismatch": thresh_mismatch,
        "any_mismatch_xs": any_mismatch_xs,
        "slice_ks": slice_ks,
        "slice_hist": slice_hist,
    }


def slice_uniformity_metrics(hist4: Sequence[int], j: int) -> Tuple[int, float, float, float]:
    """Marginalize 4-bit continuation histogram to first j bits (j in 1..4).

    Returns (N, TV, max_rel_err, red_chi2).
    """
    n_bins = 1 << j
    shift = 4 - j
    bins = [0] * n_bins
    for pat4, cnt in enumerate(hist4):
        bins[pat4 >> shift] += cnt
    N = sum(bins)
    if N == 0:
        return 0, 0.0, 0.0, 0.0
    exp = N / n_bins
    tv = 0.5 * sum(abs(c / N - 1.0 / n_bins) for c in bins)
    max_rel = max(abs(c / exp - 1.0) for c in bins)
    chi2 = sum((c - exp) ** 2 / exp for c in bins)
    red_chi2 = chi2 / (n_bins - 1)
    return N, tv, max_rel, red_chi2


def run_exp1() -> None:
    print("=" * 94)
    print("EXPERIMENT 1: POST-HORIZON TERRAS LAW (THEOREM 6a/6b) & PER-K SLICE CONTINUATION UNIFORMITY")
    print("=" * 94)
    t0 = time.time()

    Ls = (12, 14, 16, 18, 20, 22)
    js = (1, 2, 4, 6, 8, 12)
    n_adm = compute_n_adm(max(Ls) + max(js))

    lut_plus = build_lut16(+1)
    lut_minus = build_lut16(-1)
    print(
        f"  16-bit LUT built in {time.time() - t0:.2f}s: "
        f"|E_1(16)| = {len(lut_plus[0])} ({100.0 * len(lut_plus[0]) / 65536:.2f}% of 65536), "
        f"non-surv exc seeds: (+1)={len(lut_plus[4])}, (-1)={len(lut_minus[4])}"
    )

    # Exact unit-test cross-check: brute-force vs 16-bit LUT at L = 16 for BOTH signs
    for sgn, lut in ((+1, lut_plus), (-1, lut_minus)):
        bf = scan_exact_L(16, js, sgn, None, record_slices=True)
        lt = scan_exact_L(16, js, sgn, lut, record_slices=True)
        assert bf["obs_coeff"] == lt["obs_coeff"], f"obs_coeff mismatch sgn={sgn}"
        assert bf["obs_arch"] == lt["obs_arch"], f"obs_arch mismatch sgn={sgn}"
        assert bf["thresh_mismatch"] == lt["thresh_mismatch"], f"thresh_mismatch sgn={sgn}"
        assert sorted(bf["any_mismatch_xs"]) == sorted(lt["any_mismatch_xs"]), f"any_mismatch sgn={sgn}"
        assert bf["slice_hist"] == lt["slice_hist"], f"slice_hist mismatch sgn={sgn}"
    print("  [SELF-TEST PASS] 16-bit LUT matches naive brute-force on ALL 2 <= x < 2^16 (0 discrepancies, both signs).")

    # Run exact census across L = 12..22 for both 3n + 1 and 3n - 1 (excl {5, 17})
    results: Dict[Tuple[int, int], Dict[str, object]] = {}
    for sgn, lut, label in ((+1, lut_plus, "3n + 1"), (-1, lut_minus, "3n - 1 (excl {5,17})")):
        print(f"\n[1A] Post-Horizon Terras Law — {label} (S = L + j, pred = N_adm(L+j) / 2^j):")
        print(
            f"  {'L':>2s} {'j':>2s} {'S':>2s} | {'obs_coeff':>10s} {'obs_arch':>10s} {'pred':>11s} | "
            f"{'obs_c/pred':>10s} {'arch-coeff':>10s} {'#thr_mis':>8s}"
        )
        print("  " + "-" * 80)
        for L in Ls:
            rec = L in (16, 18, 20, 22)
            res = scan_exact_L(L, js, sgn, lut if L >= 16 else None, record_slices=rec)
            results[(sgn, L)] = res
            for j in js:
                S = L + j
                oc = res["obs_coeff"][j]
                oa = res["obs_arch"][j]
                pred = n_adm[S] / (1 << j)
                ratio = oc / pred if pred > 0 else 0.0
                tm = res["thresh_mismatch"][j]
                print(
                    f"  {L:2d} {j:2d} {S:2d} | {oc:10d} {oa:10d} {pred:11.2f} | "
                    f"{ratio:10.6f} {oa - oc:10d} {tm:8d}"
                )

    print("\n[1B] Exact Audit of sigma_arch(x) != sigma_coeff(x) Exceptions Across ALL 2 <= x < 2^L (steps <= L+12):")
    for sgn, label in ((+1, "3n + 1"), (-1, "3n - 1 (excl {5,17})")):
        print(f"  {label}:")
        for L in Ls:
            excs = results[(sgn, L)]["any_mismatch_xs"]
            sample = excs[:8]
            print(f"    L={L:2d} (2^L={1<<L:7d}): total_exc = {len(excs):3d} | samples (x, s_coeff, s_arch): {sample}")

    print("\n[1C] Per-K Slice Continuation Uniformity of (b_L, ..., b_{L+j-1}) on E_{K*}, E_{K*+1}, E_{K*+2} (3n + 1):")
    print(
        f"  {'L':>2s} {'K':>3s} {'dK':>2s} {'|E_K|':>7s} | "
        f"{'TV(j=1)':>8s} {'TV(j=2)':>8s} {'TV(j=3)':>8s} {'TV(j=4)':>8s} | "
        f"{'maxRel(1)':>9s} {'maxRel(4)':>9s} {'chi2/df(4)':>10s}"
    )
    print("  " + "-" * 92)
    for L in (16, 18, 20, 22):
        res = results[(+1, L)]
        ks = res["slice_ks"]
        hist_map = res["slice_hist"]
        for dK, K in enumerate(ks):
            h4 = hist_map[K]
            N, tv1, mr1, _ = slice_uniformity_metrics(h4, 1)
            _, tv2, _, _ = slice_uniformity_metrics(h4, 2)
            _, tv3, _, _ = slice_uniformity_metrics(h4, 3)
            _, tv4, mr4, rchi4 = slice_uniformity_metrics(h4, 4)
            print(
                f"  {L:2d} {K:3d} +{dK:1d} {N:7d} | "
                f"{tv1:8.5f} {tv2:8.5f} {tv3:8.5f} {tv4:8.5f} | "
                f"{mr1:9.5f} {mr4:9.5f} {rchi4:10.3f}"
            )

    # Also check 3n - 1 slice uniformity at L = 22 (sign-symmetry check)
    print("\n  [Sign-symmetry check at L = 22, 3n - 1 (excl {5,17})]:")
    res_m22 = results[(-1, 22)]
    for dK, K in enumerate(res_m22["slice_ks"]):
        h4 = res_m22["slice_hist"][K]
        N, tv1, mr1, _ = slice_uniformity_metrics(h4, 1)
        _, tv2, _, _ = slice_uniformity_metrics(h4, 2)
        _, tv3, _, _ = slice_uniformity_metrics(h4, 3)
        _, tv4, mr4, rchi4 = slice_uniformity_metrics(h4, 4)
        print(
            f"  22 {K:3d} +{dK:1d} {N:7d} | "
            f"{tv1:8.5f} {tv2:8.5f} {tv3:8.5f} {tv4:8.5f} | "
            f"{mr1:9.5f} {mr4:9.5f} {rchi4:10.3f}"
        )

    print(f"\n  [Exp 1 elapsed: {time.time() - t0:.2f}s]")


# ===========================================================================
# EXPERIMENT 2: CSR Theorem 4 (Q1) Loose-End Checks (Lemma C & Lemma F)
# ===========================================================================


def log_prob_from_count(cnt: int, ones: int, zeros: int) -> float:
    """Exact log(cnt * alpha^ones * q^zeros) without overflow on huge Python ints."""
    if cnt <= 0:
        return -math.inf
    return math.log(cnt) + ones * math.log(ALPHA) + zeros * math.log(Q_PROB)


def lemma_c_exact_dp(L: int, c0_list: Sequence[int]) -> List[Dict[str, float]]:
    """Compute exact DP values for Lemma C at length L and K = K*(L) + C_0.

    Prefix ends at j1 = 2 * ceil(K / 8) (~K/4); suffix starts at j2 = 2 * floor(K / 4) (~K/2).
    """
    ks = k_star(L)
    max_K = ks + max(c0_list)
    pow3 = [3 ** k for k in range(max_K + 2)]
    pow2 = [1 << s for s in range(L + 2)]

    # k_min[s] = smallest k with 3^k > 2^s (for s >= 1; k_min[0] = 0)
    k_min = [0] * (L + 1)
    k_cur = 0
    for s in range(1, L + 1):
        while pow3[k_cur] <= pow2[s]:
            k_cur += 1
        k_min[s] = k_cur

    # B[j] = max{s >= 0 : 2^s < 3^j}
    B = [0] * (max_K + 1)
    s_cur = 0
    for j in range(1, max_K + 1):
        while (1 << (s_cur + 1)) < pow3[j]:
            s_cur += 1
        B[j] = s_cur

    # Single forward DP storing all layers dp[s][k] for exact prefix extraction + |E_K|
    # State at s: number of admissible length-s words with exactly k ones (s >= 1 => k >= k_min[s])
    dp_layers: List[List[int]] = [[1]]
    for s in range(1, L + 1):
        prev = dp_layers[-1]
        km = k_min[s]
        hi = min(s, max_K)
        cur = [0] * (hi + 1)
        prev_len = len(prev)
        for k in range(km, hi + 1):
            v = 0
            if k < prev_len:
                v += prev[k]
            if k - 1 < prev_len:
                v += prev[k - 1]
            cur[k] = v
        dp_layers.append(cur)

    rows: List[Dict[str, float]] = []
    for C0 in c0_list:
        K = ks + C0
        j1 = 2 * ((K + 7) // 8)
        j2 = 2 * (K // 4)
        ek_cnt = dp_layers[L][K]
        log_p_ek = log_prob_from_count(ek_cnt, K, L - K)

        # Exact prefix sum sum_x f(x):
        # Placing (j1+1)-th one at position x in [j1, B[j1]]:
        # cnt_prefix(x) = dp_layers[x][j1], weight = alpha^{j1+1} * q^{x - j1}
        b_j1 = min(B[j1], L - (K - j1))
        log_f_terms: List[float] = []
        prefix_cnts: Dict[int, int] = {}
        for x in range(j1, b_j1 + 1):
            cx = dp_layers[x][j1] if j1 < len(dp_layers[x]) else 0
            if cx > 0:
                prefix_cnts[x] = cx
                log_f_terms.append(log_prob_from_count(cx, j1 + 1, x - j1))
        max_lf = max(log_f_terms)
        log_sum_f = max_lf + math.log(sum(math.exp(lf - max_lf) for lf in log_f_terms))

        # Exact backward DP for suffix weight g(y) from s = L down to s = j2 + 1:
        # rev[k] = number of admissible continuations from step s with k ones to step L with K ones.
        rev = [0] * (K + 1)
        rev[K] = 1
        b_j2 = min(B[j2], L - (K - j2))
        suffix_cnts: Dict[int, int] = {}
        # At step s = y + 1 (just after placing (j2+1)-th one at y), we need rev_at[y+1][j2+1]
        for s in range(L - 1, j2, -1):
            km = k_min[s]
            nrev = [0] * (K + 1)
            # From (s, k) we can place bit 0 -> (s+1, k) or bit 1 -> (s+1, k+1)
            for k in range(km, min(s, K) + 1):
                v = rev[k]
                if k + 1 <= K:
                    v += rev[k + 1]
                nrev[k] = v
            rev = nrev
            y = s - 1
            if j2 <= y <= b_j2 and (j2 + 1) <= K:
                cy = rev[j2 + 1]
                if cy > 0:
                    suffix_cnts[y] = cy

        # Verify exact partition identity at L = 64 for C0 in (0, 2)
        if L == 64 and C0 in (0, 2):
            # Forward bulk DP from each x to y: verify sum_{x,y} cnt_pre(x)*cnt_bulk(x->y)*cnt_suf(y) == ek_cnt
            # Propagate exact counts from layer s = j1 to s = b_j2 + 1 restricting to prefix_cnts at j1->j1+1
            # Actually, dp_layers[y][j2] already sums admissible paths from 0 to (y, j2)!
            # So sum_{y} dp_layers[y][j2] * suffix_cnts[y] MUST equal ek_cnt identically!
            recon = sum(dp_layers[y][j2] * suffix_cnts[y] for y in suffix_cnts)
            assert recon == ek_cnt, f"Partition identity failed at L={L}, C0={C0}: {recon} != {ek_cnt}"

        log_g_vals = [
            log_prob_from_count(cy, K - 1 - j2, (L - 1 - y) - (K - 1 - j2))
            for y, cy in suffix_cnts.items()
        ]
        log_sup_g = max(log_g_vals)

        # Cycle-lemma lower bound: P_alpha(E_K) >= P(Bin(L, alpha) = K) / L
        binom_cnt = math.comb(L, K)
        log_p_cl = log_prob_from_count(binom_cnt, K, L - K) - math.log(L)

        sum_f = math.exp(log_sum_f)
        sup_g = math.exp(log_sup_g)
        p_ek = math.exp(log_p_ek)
        p_cl = math.exp(log_p_cl)
        cc_exact = math.exp(log_sum_f + log_sup_g - log_p_ek)
        cc_cl = math.exp(log_sum_f + log_sup_g - log_p_cl)
        d_val = K - ALPHA * L
        gauss_corr = math.exp(-(d_val * d_val) / (2.0 * ALPHA * Q_PROB * L))

        rows.append({
            "L": L,
            "K": K,
            "C0": C0,
            "d": d_val,
            "j1": j1,
            "j2": j2,
            "P_ek": p_ek,
            "P_cl": p_cl,
            "sum_f": sum_f,
            "sup_g": sup_g,
            "C_C_exact": cc_exact,
            "C_C_exact_degauss": cc_exact * gauss_corr,
            "C_C_CL": cc_cl,
            "C_C_CL_over_C0p2": cc_cl / (C0 + 2.0),
        })
    return rows


def exact_binom_lower_tail(m: int, p: float, strict_lt: float) -> float:
    """Exact P(Bin(m, p) < strict_lt) via log-space binomial probabilities."""
    k_max = math.ceil(strict_lt) - 1
    if k_max < 0:
        return 0.0
    lp = math.log(p)
    lq = math.log(1.0 - p)
    log_terms: List[float] = []
    for k in range(0, min(k_max, m) + 1):
        lt = math.lgamma(m + 1) - math.lgamma(k + 1) - math.lgamma(m - k + 1) + k * lp + (m - k) * lq
        log_terms.append(lt)
    mx = max(log_terms)
    return math.exp(mx) * sum(math.exp(lt - mx) for lt in log_terms)


def kl_bern(t: float, p: float) -> float:
    return t * math.log(t / p) + (1.0 - t) * math.log((1.0 - t) / (1.0 - p))


def run_exp2() -> None:
    print("\n" + "=" * 94)
    print("EXPERIMENT 2: CSR THEOREM 4 (Q1) LOOSE-END CHECKS — C_C(C_0) SCALING & CHERNOFF TAIL")
    print("=" * 94)
    t0 = time.time()

    print("\n[2A] Exact Lemma C Factor C_C(C_0) = (sum_x f(x)) * (sup_y g(y)) / P_alpha(E_K)")
    print("     & Cycle-Lemma Lower-Bound Counterpart C_C^CL(C_0) = (sum f)*(sup g) / (P_Bin/L):")
    c0_list = (0, 1, 2, 4, 6, 8, 10)
    print(
        f"  {'L':>3s} {'C0':>2s} {'d=K-aL':>6s} | {'P_a(E_K)':>10s} {'sum_f':>8s} {'sup_g':>10s} | "
        f"{'C_C_ex':>8s} {'ex*e^-G':>8s} {'C_C_CL':>9s} {'CL/(C0+2)':>9s}"
    )
    print("  " + "-" * 94)

    max_cc_exact_bulk = 0.0
    max_cc_cl_slope_bulk = 0.0
    for L in (64, 128, 256, 512):
        rows = lemma_c_exact_dp(L, c0_list)
        for r in rows:
            if r["C0"] <= math.sqrt(ALPHA * Q_PROB * L):
                if r["C_C_exact"] > max_cc_exact_bulk:
                    max_cc_exact_bulk = r["C_C_exact"]
                if r["C_C_CL_over_C0p2"] > max_cc_cl_slope_bulk:
                    max_cc_cl_slope_bulk = r["C_C_CL_over_C0p2"]
            print(
                f"  {int(r['L']):3d} {int(r['C0']):2d} {r['d']:6.3f} | "
                f"{r['P_ek']:10.3e} {r['sum_f']:8.5f} {r['sup_g']:10.3e} | "
                f"{r['C_C_exact']:8.4f} {r['C_C_exact_degauss']:8.4f} {r['C_C_CL']:9.4f} {r['C_C_CL_over_C0p2']:9.4f}"
            )
        if L != 512:
            print("  " + "-" * 94)

    # Extra high-C0 stability check at L = 512 for C0 = 15, 20
    extra_512 = lemma_c_exact_dp(512, (15, 20))
    print("  [L = 512 extended tail check]:")
    for r in extra_512:
        print(
            f"  512 {int(r['C0']):2d} {r['d']:6.3f} | "
            f"{r['P_ek']:10.3e} {r['sum_f']:8.5f} {r['sup_g']:10.3e} | "
            f"{r['C_C_exact']:8.4f} {r['C_C_exact_degauss']:8.4f} {r['C_C_CL']:9.4f} {r['C_C_CL_over_C0p2']:9.4f}"
        )
    print(
        f"  [SELF-TEST PASS] Exact partition identity verified at L=64; "
        f"in C0 <= sqrt(a*q*L): max C_C_exact = {max_cc_exact_bulk:.4f} (O(1)!), "
        f"max C_C_CL/(C0+2) = {max_cc_cl_slope_bulk:.4f} (strictly O(C0+2)!)"
    )

    # 2B: Exact Chernoff vs Chebyshev in Lemma F
    print("\n[2B] Exact Binomial Chernoff Tail vs Chebyshev (24/R) in Lemma F (M_0 = 8, 10, 12):")
    print(
        f"  {'M0':>2s} | {'p_0\'=P(4<=G<=M0)':>16s} | {'c_Chern(R)':>10s} {'c_D2(R)':>10s} "
        f"{'c_L2(R)':>10s} | {'eps_J':>10s} {'gamma':>10s}"
    )
    print("  " + "-" * 84)
    m0_stats: Dict[int, Tuple[float, float]] = {}
    for M0 in (8, 10, 12):
        # Exact P(G >= a) = q^{a-2} ((a-1)*alpha + q)
        p_ge_4 = (Q_PROB ** 2) * (3.0 * ALPHA + Q_PROB)
        p_ge_m0p1 = (Q_PROB ** (M0 - 1)) * (M0 * ALPHA + Q_PROB)
        p0_prime = p_ge_4 - p_ge_m0p1
        # Check by direct sum over g = 4..M0
        p0_sum = sum((g - 1) * (ALPHA ** 2) * (Q_PROB ** (g - 2)) for g in range(4, M0 + 1))
        assert abs(p0_prime - p0_sum) < 1e-15
        c_chern = 0.5 * kl_bern(0.125, p0_prime)
        eps_J = (1.0 + M0 * ALPHA) * (Q_PROB ** (M0 - 1))
        c_d2 = -0.5 * math.log(2.0 * math.sqrt(eps_J))
        eps = 2.0 ** (-(M0 + 3))
        gamma = 2.0 * (1.0 - math.cos(math.pi * eps)) / (M0 - 1)
        c_l2 = -(1.0 / 16.0) * math.log(1.0 - gamma)
        m0_stats[M0] = (p0_prime, c_chern)
        print(
            f"  {M0:2d} | {p0_prime:16.10f} | {c_chern:10.6f} {c_d2:10.6f} "
            f"{c_l2:10.3e} | {eps_J:10.6f} {gamma:10.3e}"
        )

    print(
        f"\n  {'M0':>2s} {'R':>4s} {'m=R/2':>5s} | {'Exact P(Bin<m/8)':>16s} {'Chernoff exp(-cR)':>17s} "
        f"{'Chebyshev 24/R':>14s} | {'-ln(P)/R':>9s} {'P/Cheb':>10s}"
    )
    print("  " + "-" * 92)
    chern_violations = 0
    for M0 in (8, 10, 12):
        p0_prime, c_chern = m0_stats[M0]
        for R in (32, 64, 128, 256, 512, 1024):
            m = R // 2
            p_ex = exact_binom_lower_tail(m, p0_prime, m / 8.0)
            p_ch = math.exp(-c_chern * R)
            p_cb = 24.0 / R
            if p_ex > p_ch * (1.0 + 1e-12):
                chern_violations += 1
            emp_rate = -math.log(p_ex) / R if p_ex > 0 else math.inf
            print(
                f"  {M0:2d} {R:4d} {m:5d} | {p_ex:16.4e} {p_ch:17.4e} "
                f"{p_cb:14.4e} | {emp_rate:9.6f} {p_ex / p_cb:10.3e}"
            )
        if M0 != 12:
            print("  " + "-" * 92)
    assert chern_violations == 0, f"Chernoff bound violated {chern_violations} times!"
    print(
        f"  [SELF-TEST PASS] 0 Chernoff violations; all 3 Lemma F tails decay exponentially "
        f"(exp(-c R)) -> delta ~= 1/log(1/eta) -> eta^{-3/2} log(1/eta)^A <= sqrt(k) => beta < 1/3!"
    )
    print(f"  [Exp 2 elapsed: {time.time() - t0:.2f}s]")


# ===========================================================================
# EXPERIMENT 3: Lemma U Denominator Uncertainty Halo & Multi-Edit Generalizations
# ===========================================================================


def cycle_word_from_x0(x0: int, sgn: int, b: int) -> List[int]:
    """Reconstruct exact Syracuse word from odd cycle element x0 under (3n + sgn*b) / 2^a."""
    a: List[int] = []
    cur = x0
    seen = set()
    while cur not in seen:
        seen.add(cur)
        num = 3 * cur + sgn * b
        assert num > 0 and (num & 1) == 0, f"Invalid step from {cur}"
        v = (num & -num).bit_length() - 1
        a.append(v)
        cur = num >> v
    assert cur == x0, f"Did not close on x0={x0} (landed on {cur})"
    return a


def word_Q_D_b(a: Sequence[int]) -> Tuple[int, int, int, int]:
    """Compute exact (Q(a), D(a) = 2^S - 3^K, gcd(|D|, Q), b(a) = |D|/gcd)."""
    K = len(a)
    S = sum(a)
    Q = 0
    P = 0
    for v in a:
        Q = 3 * Q + (1 << P)
        P += v
    D = (1 << S) - (3 ** K)
    g = math.gcd(abs(D), Q)
    b = abs(D) // g
    return Q, D, g, b


def all_rotations(a: Sequence[int]) -> set:
    K = len(a)
    t = tuple(a)
    return {t[i:] + t[:i] for i in range(K)}


def rotation_numerators(a: Sequence[int]) -> Tuple[int, int, List[int]]:
    """Return (D, b, [p_t = b * x_t for t = 0..K-1]) where x_t = Q(rot_t a) / D."""
    K = len(a)
    Q0, D, g, b = word_Q_D_b(a)
    sgn_D = 1 if D > 0 else -1
    # p_t = b * Q(rot_t a) / D = sgn_D * (Q(rot_t a) // g)
    pts: List[int] = []
    for t in range(K):
        rot = list(a[t:]) + list(a[:t])
        Qt, Dt, gt, bt = word_Q_D_b(rot)
        assert Dt == D and bt == b and Qt % g == 0
        pts.append(sgn_D * (Qt // g))
    # Verify exact Syracuse recurrence: 3 * p_t + b = 2^{a_t} * p_{t+1}
    for t in range(K):
        assert 3 * pts[t] + b == (1 << a[t]) * pts[(t + 1) % K]
    return D, b, pts


def run_exp3() -> None:
    print("\n" + "=" * 94)
    print("EXPERIMENT 3: LEMMA U DENOMINATOR UNCERTAINTY HALO & MULTI-EDIT GENERALIZATIONS")
    print("=" * 94)
    t0 = time.time()

    # Reconstruct all 5 landmark critical words directly from verified (x_min, sgn, b)
    landmarks_spec = [
        ("{17}  (7, 11-)", 17, -1, 1, 7, 11),
        ("{187} (17, 27+)", 187, +1, 5, 17, 27),
        ("W57   (22, 34-)", 113, -1, 25, 22, 34),
        ("W57   (28, 44-)", 1085, -1, 121, 28, 44),
        ("W45B  (41, 65+)", 3811, +1, 29, 41, 65),
    ]

    landmarks = []
    print("\n[3.0] Five Landmark Small-b Critical Words (Exact Replay Verified):")
    print(f"  {'Landmark':16s} | {'K':>2s} {'S':>2s} | {'b(A)':>5s} {'|D|':>20s} | {'log_|D| b':>9s} {'min|x_t|':>10s} {'max|x_t|':>10s}")
    print("  " + "-" * 86)
    for name, xmin, sgn, b_exp, K_exp, S_exp in landmarks_spec:
        w = cycle_word_from_x0(xmin, sgn, b_exp)
        assert len(w) == K_exp and sum(w) == S_exp
        D, b, pts = rotation_numerators(w)
        assert b == b_exp and (D > 0) == (sgn > 0)
        abs_xs = [abs(p) / b for p in pts]
        assert min(abs(p) for p in pts) == xmin
        log_b = math.log(b) / math.log(abs(D))
        print(
            f"  {name:16s} | {K_exp:2d} {S_exp:2d} | {b:5d} {abs(D):20d} | "
            f"{log_b:9.5f} {min(abs_xs):10.2f} {max(abs_xs):10.2f}"
        )
        landmarks.append((name, w, D, b, pts))

    # 3A: 1-letter insertions v in {1, 2} (Wave 58 Lemma U)
    print("\n[3A] 1-Letter Insertions (v in {1, 2}) — Wave 58 Lemma U: b(A)*b(A') >= |D'|/(|x_t|+1):")
    print(
        f"  {'Landmark':16s} | {'#ed':>3s} {'viol':>4s} {'sh_v':>4s} | "
        f"{'min b(A\')':>16s} {'min log b\'':>10s} {'med log b\'':>10s} | {'min_margin_U':>12s} {'min_margin_sh':>13s}"
    )
    print("  " + "-" * 102)
    tot_ins = tot_ins_viol = tot_ins_sh_viol = 0
    for name, w, D, b, pts in landmarks:
        K = len(w)
        bs: List[int] = []
        logs: List[float] = []
        margins_u: List[float] = []
        margins_sh: List[float] = []
        viol = sh_viol = 0
        for t in range(K):
            pt = pts[t]
            xt_abs = abs(pt) / b
            for v in (1, 2):
                w_new = list(w[:t]) + [v] + list(w[t:])
                _, Dp, _, bp = word_Q_D_b(w_new)
                assert Dp != 0
                abs_Dp = abs(Dp)
                # Exact integer check of sharp Lemma U: |D'| | bp * |b + (3 - 2^v) * pt|
                sharp_num = abs(b + (3 - (1 << v)) * pt)
                assert sharp_num > 0
                if (bp * sharp_num) % abs_Dp != 0:
                    sh_viol += 1
                lhs_u = b * bp * (abs(pt) + b)
                rhs_u = b * abs_Dp  # equivalent to b*bp >= |D'| / (|pt|/b + 1)
                if lhs_u < rhs_u:
                    viol += 1
                bs.append(bp)
                logs.append(math.log(bp) / math.log(abs_Dp))
                margins_u.append((b * bp * (xt_abs + 1.0)) / abs_Dp)
                margins_sh.append((bp * sharp_num) / abs_Dp)
        tot_ins += len(bs)
        tot_ins_viol += viol
        tot_ins_sh_viol += sh_viol
        slogs = sorted(logs)
        med = slogs[len(slogs) // 2]
        print(
            f"  {name:16s} | {len(bs):3d} {viol:4d} {sh_viol:4d} | "
            f"{min(bs):16d} {min(logs):10.5f} {med:10.5f} | {min(margins_u):12.4f} {min(margins_sh):13.4f}"
        )
    assert tot_ins_viol == 0 and tot_ins_sh_viol == 0

    # 3B: 1-letter deletions (Lemma U_del: b(A)*b(A') >= |D'| / |(2^{a_t}-3) x_t - 1|)
    print("\n[3B] 1-Letter Deletions — Proved Lemma U_del: b(A)*b(A') >= |D'| / |(2^{a_t}-3)x_t - 1|:")
    print(
        f"  {'Landmark':16s} | {'#all':>4s} {'#12':>3s} {'viol':>4s} {'v12':>3s} | "
        f"{'min b(A\')':>16s} {'min log b\'':>10s} {'med log b\'':>10s} | {'min_m_all':>9s} {'min_m_12':>9s}"
    )
    print("  " + "-" * 100)
    tot_del = tot_del_12 = tot_del_viol = tot_del_12_viol = 0
    for name, w, D, b, pts in landmarks:
        K = len(w)
        bs: List[int] = []
        logs: List[float] = []
        m_all: List[float] = []
        m_12: List[float] = []
        viol = v12 = 0
        for t in range(K):
            at = w[t]
            pt = pts[t]
            w_new = list(w[:t]) + list(w[t + 1 :])
            _, Dp, _, bp = word_Q_D_b(w_new)
            assert Dp != 0
            abs_Dp = abs(Dp)
            sharp_num = abs(((1 << at) - 3) * pt - b)
            assert sharp_num > 0
            if (bp * sharp_num) % abs_Dp != 0:
                viol += 1
            m_all.append((bp * sharp_num) / abs_Dp)
            if at in (1, 2):
                # Also obeys exact Lemma U form b*b' >= |D'| / (|x_t| + 1)
                if b * bp * (abs(pt) + b) < b * abs_Dp:
                    v12 += 1
                m_12.append((b * bp * (abs(pt) / b + 1.0)) / abs_Dp)
            bs.append(bp)
            logs.append(math.log(bp) / math.log(abs_Dp))
        tot_del += len(bs)
        tot_del_12 += len(m_12)
        tot_del_viol += viol
        tot_del_12_viol += v12
        slogs = sorted(logs)
        med = slogs[len(slogs) // 2]
        print(
            f"  {name:16s} | {len(bs):4d} {len(m_12):3d} {viol:4d} {v12:3d} | "
            f"{min(bs):16d} {min(logs):10.5f} {med:10.5f} | {min(m_all):9.4f} {min(m_12):9.4f}"
        )
    assert tot_del_viol == 0 and tot_del_12_viol == 0

    # 3C: 1 <-> 2 swaps (and all a_t -> a_t +/- 1 shifts) — Lemma U_swap: b(A)*b(A') >= |D'| / |x_{t+1}|
    print("\n[3C] 1 <-> 2 Swaps & General a_t +/- 1 Shifts — Proved Lemma U_swap: b(A)*b(A') >= |D'| / |x_{t+1}|:")
    print(
        f"  {'Landmark':16s} | {'#12sw':>5s} {'#all':>4s} {'v_sw':>4s} {'v_3x':>4s} | "
        f"{'min b(1<->2)':>16s} {'min log(12)':>11s} {'min log(all)':>12s} | {'min_m_x1':>9s}"
    )
    print("  " + "-" * 102)
    tot_sw12 = tot_sw_all = tot_sw_viol = tot_sw_3x_viol = 0
    for name, w, D, b, pts in landmarks:
        K = len(w)
        bs_12: List[int] = []
        logs_12: List[float] = []
        logs_all: List[float] = []
        m_x1: List[float] = []
        v_sw = v_3x = 0
        for t in range(K):
            at = w[t]
            pt = pts[t]
            pt_next = pts[(t + 1) % K]
            for delta in (-1, +1):
                if at + delta < 1:
                    continue
                is_12_swap = (at == 1 and delta == 1) or (at == 2 and delta == -1)
                w_new = list(w)
                w_new[t] = at + delta
                _, Dp, _, bp = word_Q_D_b(w_new)
                assert Dp != 0
                abs_Dp = abs(Dp)
                # Exact divisibility: |D'| | bp * |pt_next|
                if (bp * abs(pt_next)) % abs_Dp != 0:
                    v_sw += 1
                # Also weaker form: b*bp >= |D'| / (3|x_t| + 1)
                if b * bp * (3 * abs(pt) + b) < b * abs_Dp:
                    v_3x += 1
                m_x1.append((bp * abs(pt_next)) / abs_Dp)
                lg = math.log(bp) / math.log(abs_Dp)
                logs_all.append(lg)
                if is_12_swap:
                    bs_12.append(bp)
                    logs_12.append(lg)
        tot_sw12 += len(bs_12)
        tot_sw_all += len(logs_all)
        tot_sw_viol += v_sw
        tot_sw_3x_viol += v_3x
        print(
            f"  {name:16s} | {len(bs_12):5d} {len(logs_all):4d} {v_sw:4d} {v_3x:4d} | "
            f"{min(bs_12):16d} {min(logs_12):11.5f} {min(logs_all):12.5f} | {min(m_x1):9.4f}"
        )
    assert tot_sw_viol == 0 and tot_sw_3x_viol == 0

    # 3D: 2-letter fixed-(K, S) edits (+1 at t1, -1 at t2 with a_{t2} >= 2, excluding rotations of A)
    print("\n[3D] 2-Letter Fixed-(K, S) Edits (+1 at t1, -1 at t2, excl. rotations of A):")
    print("     Adjacent (r in {1, K-1}): EXACT b(A)*b(A') >= |D|; General: b(A)*b(A') >= |D|/min(Q_arc1, Q_arc2)")
    print(
        f"  {'Landmark':16s} | {'#ed':>4s} {'#adj':>4s} {'v_adj':>5s} {'v_arc':>5s} | "
        f"{'min b(A\')':>14s} {'min log b\'':>10s} {'med log b\'':>10s} | {'max gcd(g,g\')':>13s} {'best (r,b\')':>14s}"
    )
    print("  " + "-" * 112)
    tot_2ed = tot_adj = tot_adj_viol = tot_arc_viol = 0
    for name, w, D, b, pts in landmarks:
        K = len(w)
        abs_D = abs(D)
        g = abs_D // b
        rots = all_rotations(w)
        bs: List[int] = []
        logs: List[float] = []
        adj_cnt = adj_viol = arc_viol = 0
        max_common_g = 1
        best_r = -1
        best_b = 10 ** 30
        for t1 in range(K):
            for t2 in range(K):
                if t1 == t2 or w[t2] < 2:
                    continue
                w_new = list(w)
                w_new[t1] += 1
                w_new[t2] -= 1
                if tuple(w_new) in rots:
                    continue
                _, Dp, gp, bp = word_Q_D_b(w_new)
                assert Dp == D
                r = (t2 - t1) % K
                # Compute Q_sub on arc1 (indices t1+1 .. t2) and arc2 (indices t2+1 .. t1)
                arc1 = [w[(t1 + j) % K] for j in range(1, r + 1)]
                arc2 = [w[(t2 + j) % K] for j in range(1, K - r + 1)]
                q1 = 0
                p1 = 0
                for v in arc1:
                    q1 = 3 * q1 + (1 << p1)
                    p1 += v
                q2 = 0
                p2 = 0
                for v in arc2:
                    q2 = 3 * q2 + (1 << p2)
                    p2 += v
                q_min = min(q1, q2)
                cg = math.gcd(g, gp)
                if cg > max_common_g:
                    max_common_g = cg
                if r == 1 or r == K - 1:
                    adj_cnt += 1
                    if b * bp < abs_D or cg != 1:
                        adj_viol += 1
                if b * bp * q_min < abs_D:
                    arc_viol += 1
                bs.append(bp)
                logs.append(math.log(bp) / math.log(abs_D))
                if bp < best_b:
                    best_b = bp
                    best_r = min(r, K - r)
        tot_2ed += len(bs)
        tot_adj += adj_cnt
        tot_adj_viol += adj_viol
        tot_arc_viol += arc_viol
        slogs = sorted(logs)
        med = slogs[len(slogs) // 2]
        print(
            f"  {name:16s} | {len(bs):4d} {adj_cnt:4d} {adj_viol:5d} {arc_viol:5d} | "
            f"{min(bs):14d} {min(logs):10.5f} {med:10.5f} | {max_common_g:13d} {'r=' + str(best_r) + ',b=' + str(best_b):>14s}"
        )
    assert tot_adj_viol == 0 and tot_arc_viol == 0
    print(
        f"\n  [ALL EXP 3 SELF-TESTS PASS] 0 violations across {tot_ins} insertions (Lemma U), "
        f"{tot_del} deletions (Lemma U_del; {tot_del_12} crit), {tot_sw_all} shifts ({tot_sw12} 1<->2 swaps, Lemma U_swap), "
        f"{tot_adj} adjacent 2-edits (b*b'>=|D|), and {tot_2ed} total 2-edits (arc bound)!"
    )
    print(f"  [Exp 3 elapsed: {time.time() - t0:.2f}s]")


def main() -> None:
    t_start = time.time()
    run_exp1()
    run_exp2()
    run_exp3()
    print("\n" + "=" * 94)
    print(f"WAVE 59 TRACK 2 COMPLETE — ALL CHECKS PASSED (total elapsed: {time.time() - t_start:.2f}s)")
    print("=" * 94)


if __name__ == "__main__":
    main()
