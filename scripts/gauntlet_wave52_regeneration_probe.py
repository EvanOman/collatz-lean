#!/usr/bin/env python3
"""
Wave 52 Track 2 — Gate-0 Seal of Disproof Mechanism M6 (2-Adic Regeneration Conspiracy)
======================================================================================

Pure stdlib Python, exact integer arithmetic for all Collatz orbits and 2-adic checks,
zero external dependencies, < 25s runtime.

Probes:
  0. Exact Self-Checks & Positive Controls:
     - Exact rising threshold equivalence: 3^o > 2^p <=> o/p >= 0.631 for all 1 <= p <= 16
     - Fast bit-tricked periodic-run scanner verified against naive O(N^2) reference
     - Bit-packed exact Pearson autocorrelation verified against naive float reference
     - Exact LZ76 complexity verified on periodic vs pseudorandom controls
     - Positive controls (skip = 0): 2^200 - 1, 3n+1 rational-cycle 2-adic truncations,
       3n-1 rational-cycle 2-adic truncations (5 + 2^200, 17 + 2^200), unfiltered 3n-1
       attractor hits
  1. Probe R1 — Exact M6 Periodic Regeneration Budget (p <= 16) Past Pass 1 (i in [L, 4L)):
     - Rank <= 2: (c1 * 2^a * 3^b + c2) / c3, c3 | (2^pi - 1), pi <= 12 + rational cycles
     - Rank 3:    (c1 * 2^a * 3^b + c2 * 2^c * 3^d + c4) / c3 + log2(3) near-convergents
     - Rank 4:    4-term {2,3}-S-unit sums + rational-cycle superpositions mod 2^L
     - Depth sweep L in {64, 128, 256, 400, 512} plus Passes 2..6 ([L, 6L)) deep tail check
     - Negative & divergent controls: matched random odd seeds, 3n-1 (excl. small cycles),
       3n+5 (excl. small cycles), 5n+1 (divergent), myopic m=4 steered map (divergent),
       and Sparse Test 28b escaping ray (aperiodic/Sturmian divergent)
  2. Probe R2 — Non-Periodic Structured Regeneration Past Pass 1 (L in {128, 256, 400}):
     - Exact LZ76 phrase complexity c_LZ76(w) / (3L / log2(3L))
     - zlib (level 9) compression ratio on w[L : 4L]
     - Exact multi-lag max autocorrelation max_{1 <= tau <= L} |Corr(w_i, w_{i+tau})|
     - Continuation odd density mean(w[L : 4L]), exact post-Pass-1 stopping time
       sigma_post(x) = sigma(T^L(x)), and normalized post-Pass-1 total glide
       tau_1(T^L(x)) / bitlen(T^L(x))
     - Welch z-scores, exact Mann-Whitney U z-scores, extreme-value ratios, and
       height-matched random control
  3. Probe R3 — Exact 2-Adic Shadowing Lifetime & Transition-Zone Growth Verification:
     - Exact LTE ultrametric supply bound: for any odd (c, r) and N, at most one n* in [1, N]
       exceeds floor(log2 N) + 2; exact tightness at c = r = 1 (v_2(3^{2^k} - 1) = k + 2)
     - Exact bit-consumption vs transition-zone growth ratio Z(t) / o_t -> log2(3) ~ 1.585
       and Z(t) / t = (o_t / t) * log2(3) > 1 on rising periodic bit-block seeds
"""

from __future__ import annotations

import math
import random
import statistics
import time
import zlib
from typing import Callable


# ---------------------------------------------------------------------------
# Exact integer constants and rising-period thresholds (p = 1..16)
# ---------------------------------------------------------------------------

LOG2_3 = math.log(3.0, 2.0)
LOG3_2 = math.log(2.0, 3.0)
MEAN_DRIFT_3N1 = 0.5 * math.log(3.0 / 4.0, 2.0)  # -0.2075187496...
EXPECTED_GLIDE_PER_BIT = -1.0 / MEAN_DRIFT_3N1   # 4.8188416793...


def compute_rising_thresholds(p_max: int = 16, base_mult: int = 3) -> list[int]:
    """Return o_min[p] = smallest integer o >= 1 with base_mult^o > 2^p."""
    o_min = [0] * (p_max + 1)
    for p in range(1, p_max + 1):
        two_p = 1 << p
        o = 1
        while (base_mult ** o) <= two_p:
            o += 1
        o_min[p] = o
    return o_min


O_MIN_3 = compute_rising_thresholds(16, 3)
O_MIN_5 = compute_rising_thresholds(16, 5)


# ---------------------------------------------------------------------------
# Fast bit-packed periodic run detector & naive verifier
# ---------------------------------------------------------------------------

def _filter_runs_ge(eq: int, k: int) -> int:
    """Return bitmask where bit i is 1 iff eq has >= k consecutive 1s starting at i."""
    if k <= 1:
        return eq
    res = eq
    res_len = 1
    pow_mask = eq
    pow_len = 1
    rem = k - 1
    while rem:
        if rem & 1:
            res &= pow_mask >> res_len
            if res == 0:
                return 0
            res_len += pow_len
        rem >>= 1
        if rem:
            pow_mask &= pow_mask >> pow_len
            if pow_mask == 0:
                return 0
            pow_len <<= 1
    return res


def longest_rising_periodic_run_fast(
    bits: int,
    n: int,
    o_min: list[int] = O_MIN_3,
    p_max: int = 16,
) -> tuple[int, int, int, int, int]:
    """
    Scan an n-bit parity sequence packed into int `bits` (bit i = w_i).

    Returns (R_full, R_ext, M_excess, best_p_full, best_pos_full):
      - R_full: longest rising periodic run w[a : a + p + m] with p <= p_max,
                m >= p (at least 2 full periods, r >= 2p), and popcount(u) >= o_min[p].
      - R_ext:  longest rising periodic run with m >= 1 (r >= p + 1).
      - M_excess: max matched excess bits m = r - p over rising runs with m >= 1.
      - best_p_full, best_pos_full: period and start index achieving R_full.
    Note: for any run of length >= 2 * p_max (= 32), R_full == R_ext identically.
    """
    best_full = 0
    best_ext = 0
    best_excess = 0
    best_p_full = 0
    best_pos_full = -1

    for p in range(1, min(p_max, n - 1) + 1):
        limit = n - p
        if limit <= 0:
            break
        mask_lim = (1 << limit) - 1
        eq = (~(bits ^ (bits >> p))) & mask_lim
        if eq == 0:
            continue

        # Minimum run length m in eq that could improve any of (best_full, best_ext, best_excess)
        m_need = min(
            max(1, best_ext - p + 1),
            best_excess + 1,
            max(p, best_full - p + 1),
        )
        filt = _filter_runs_ge(eq, m_need)
        if filt == 0:
            continue

        req = o_min[p]
        pmask = (1 << p) - 1
        extra_m = m_need - 1

        # Every maximal 1-run in filt starting at pos with length flen corresponds
        # to a maximal 1-run in eq starting at pos with exact length flen + extra_m.
        rem = filt
        offset = 0
        while rem:
            tz = (rem & -rem).bit_length() - 1
            pos = offset + tz
            shifted = rem >> tz
            flen = (shifted ^ (shifted + 1)).bit_length() - 1
            rem = shifted >> flen
            offset = pos + flen

            run_len = flen + extra_m
            r = p + run_len
            if r <= best_ext and run_len <= best_excess and r <= best_full:
                continue

            u = (bits >> pos) & pmask
            if u.bit_count() >= req:
                if r > best_ext:
                    best_ext = r
                if run_len > best_excess:
                    best_excess = run_len
                if run_len >= p and r > best_full:
                    best_full = r
                    best_p_full = p
                    best_pos_full = pos

    return best_full, best_ext, best_excess, best_p_full, best_pos_full


def longest_rising_periodic_run_naive(
    w: list[int],
    o_min: list[int] = O_MIN_3,
    p_max: int = 16,
) -> tuple[int, int, int]:
    """Direct O(p_max * N) reference implementation for exact cross-checking."""
    n = len(w)
    best_full = 0
    best_ext = 0
    best_excess = 0
    for p in range(1, min(p_max, n - 1) + 1):
        req = o_min[p]
        i = 0
        while i < n - p:
            if w[i] == w[i + p]:
                j = i
                while j < n - p and w[j] == w[j + p]:
                    j += 1
                m = j - i
                r = p + m
                if sum(w[i : i + p]) >= req:
                    if r > best_ext:
                        best_ext = r
                    if m > best_excess:
                        best_excess = m
                    if m >= p and r > best_full:
                        best_full = r
                i = j
            else:
                i += 1
    return best_full, best_ext, best_excess


# ---------------------------------------------------------------------------
# Exact orbit runners (bit-packed output + alive tracking)
# ---------------------------------------------------------------------------

SMALL_3N_MINUS_1_CYCLE_SET = {
    1, 2,
    5, 7, 10,
    17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34,
}


def run_collatz_parity(
    x: int,
    total_steps: int,
    mult: int = 3,
    add: int = 1,
    stop_at_small: int = 4,
    cycle_set: set[int] | None = None,
    myopic_m: int = 0,
    record_step_L: int = 0,
) -> tuple[int, int, int, int]:
    """
    Iterate compressed map T for up to `total_steps` steps.
    Stops early if `stop_at_small > 0` and cur <= stop_at_small,
    or if `cycle_set` is given and cur in cycle_set.

    Returns (bits, alive_steps, state_at_L, odd_in_L):
      - bits: int packing w_0 .. w_{alive_steps - 1} (bit i = w_i)
      - alive_steps: number of steps recorded before termination (<= total_steps)
      - state_at_L: value of cur right after `record_step_L` steps (0 if terminated earlier)
      - odd_in_L: number of odd steps in [0, record_step_L)
    """
    cur = x
    bits = 0
    state_at_L = 0
    odd_in_L = 0
    mask_m = (1 << myopic_m) - 1 if myopic_m > 0 else 0
    step = 0

    for step in range(total_steps):
        if stop_at_small > 0 and cur <= stop_at_small:
            return bits, step, state_at_L, odd_in_L
        if cycle_set is not None and cur in cycle_set:
            return bits, step, state_at_L, odd_in_L
        if cur & 1:
            bits |= 1 << step
            if step < record_step_L:
                odd_in_L += 1
            if myopic_m > 0:
                y = 3 * cur + 1
                if (y & mask_m) == 0:
                    cur = (y + 6) >> 1
                else:
                    cur = y >> 1
            else:
                cur = (mult * cur + add) >> 1
        else:
            cur >>= 1
        if step + 1 == record_step_L:
            state_at_L = cur

    return bits, total_steps, state_at_L, odd_in_L


def post_pass1_stopping_metrics(y: int, max_steps: int = 20000) -> tuple[int, int]:
    """
    For state y = T^L(x) (y > 1), compute exact:
      - sigma_post = smallest k >= 1 with T^k(y) < y (0 if not reached in max_steps)
      - tau_total  = smallest k >= 0 with T^k(y) == 1 (max_steps if not reached)
    """
    cur = y
    sigma = 0
    for k in range(1, max_steps + 1):
        if cur == 1:
            return (sigma if sigma > 0 else k - 1), k - 1
        if cur & 1:
            cur = (3 * cur + 1) >> 1
        else:
            cur >>= 1
        if sigma == 0 and cur < y:
            sigma = k
        if cur == 1:
            return (sigma if sigma > 0 else k), k
    return sigma, max_steps


def generate_sparse_test28b_bits(total_compressed_steps: int = 2600) -> tuple[int, int, int]:
    """
    Exact Sparse Test 28b escaping ray (Wave 43A/45A):
      N = 128, P_exp = 32, B = 1024 * N^10, H = 12*B + 1 (84 bits),
      f_sched(j) = j * log2(3) - 32 * log2(1 + j / 128),
      A_j = floor(f_sched(j+1)) - floor(f_sched(j)) in {1, 2},
      1 <= d_j <= 47, d_j == 1 mod 6.
    Returns (bits, n_steps, H_bitlen).
    """
    N = 128
    P_exp = 32
    B = 1024 * (N ** 10)
    H = 12 * B + 1
    H_bitlen = H.bit_length()

    def f_sched(j: int) -> float:
        return j * LOG2_3 - P_exp * math.log(1.0 + j / N, 2.0)

    # Verify exact ray defects for the first 300 odd steps as a live invariant check
    bits = 0
    pos = 0
    r = H
    prev_p = math.floor(f_sched(0))
    j = 0
    seen: set[int] = {H}
    while pos < total_compressed_steps:
        cur_p = math.floor(f_sched(j + 1))
        a = cur_p - prev_p
        assert a in (1, 2)
        prev_p = cur_p
        if j < 300:
            lo = (3 * r) >> a
            lo += 1
            rem = 5 if a == 1 else 7
            nxt = lo + (rem + 12 - (lo % 12)) % 12
            d = (nxt << a) - 3 * r
            assert 1 <= d <= 47 and d % 6 == 1
            assert nxt not in seen
            seen.add(nxt)
            r = nxt
        # Emit compressed parity bits: a=1 -> '1', a=2 -> '1','0'
        bits |= 1 << pos
        pos += 1
        if a == 2 and pos < total_compressed_steps:
            pos += 1
        j += 1
    return bits, pos, H_bitlen


# ---------------------------------------------------------------------------
# Probe R2 metrics: Exact LZ76, zlib, exact bit-packed autocorrelation, stats
# ---------------------------------------------------------------------------

def lz76_complexity(s: str) -> int:
    """Exact Lempel-Ziv 1976 exhaustive phrase count c_LZ76(s)."""
    n = len(s)
    if n == 0:
        return 0
    c = 1
    pos = 1
    while pos < n:
        k = 1
        while pos + k <= n and s.find(s[pos : pos + k], 0, pos + k - 1) != -1:
            k += 1
        c += 1
        pos += k
    return c


def bits_to_binstr(bits: int, n: int) -> str:
    """Convert LSB-first packed int `bits` of length `n` into string w_0..w_{n-1}."""
    # bin(bits)[2:] is MSB-first; reverse to get LSB-first
    s = format(bits & ((1 << n) - 1), f"0{n}b")
    return s[::-1]


def max_abs_autocorrelation_fast(bits: int, n: int, max_lag: int) -> tuple[float, int]:
    """
    Exact max_{1 <= tau <= max_lag} |Corr(w_i, w_{i+tau})| using bit_count().
    Returns (max_abs_corr, argmax_lag).
    """
    best = 0.0
    best_lag = 1
    sqrt = math.sqrt
    for tau in range(1, min(max_lag, n - 2) + 1):
        m = n - tau
        mask = (1 << m) - 1
        a = bits & mask
        b = (bits >> tau) & mask
        sa = a.bit_count()
        sb = b.bit_count()
        denom_sq = sa * (m - sa) * sb * (m - sb)
        if denom_sq == 0:
            corr = 1.0 if sa == sb else 0.0
        else:
            sab = (a & b).bit_count()
            corr = abs(m * sab - sa * sb) / sqrt(denom_sq)
        if corr > best:
            best = corr
            best_lag = tau
    return best, best_lag


def max_abs_autocorrelation_naive(w: list[int], max_lag: int) -> float:
    """Naive float Pearson correlation reference for exact self-check."""
    n = len(w)
    best = 0.0
    for tau in range(1, min(max_lag, n - 2) + 1):
        m = n - tau
        a = w[:m]
        b = w[tau:]
        ma = sum(a) / m
        mb = sum(b) / m
        num = sum((x - ma) * (y - mb) for x, y in zip(a, b))
        da = sum((x - ma) ** 2 for x in a)
        db = sum((y - mb) ** 2 for y in b)
        if da == 0.0 or db == 0.0:
            c = 1.0 if ma == mb else 0.0
        else:
            c = abs(num) / math.sqrt(da * db)
        if c > best:
            best = c
    return best


def welch_z(xs: list[float], ys: list[float]) -> float:
    """Two-sample Welch z-statistic (mean(xs) - mean(ys)) / SE."""
    if len(xs) < 2 or len(ys) < 2:
        return 0.0
    mx = statistics.fmean(xs)
    my = statistics.fmean(ys)
    vx = statistics.variance(xs)
    vy = statistics.variance(ys)
    se = math.sqrt(vx / len(xs) + vy / len(ys))
    return 0.0 if se == 0.0 else (mx - my) / se


def mann_whitney_z(xs: list[float], ys: list[float]) -> float:
    """Exact rank-based Mann-Whitney U z-score with tie correction (xs > ys => z > 0)."""
    n1 = len(xs)
    n2 = len(ys)
    if n1 == 0 or n2 == 0:
        return 0.0
    combined = [(v, 0) for v in xs] + [(v, 1) for v in ys]
    combined.sort(key=lambda t: t[0])
    n = n1 + n2
    rank_sum_x = 0.0
    tie_corr = 0.0
    i = 0
    while i < n:
        j = i + 1
        val = combined[i][0]
        while j < n and combined[j][0] == val:
            j += 1
        t = j - i
        if t > 1:
            tie_corr += t * (t * t - 1)
        avg_rank = 0.5 * (i + 1 + j)
        for k in range(i, j):
            if combined[k][1] == 0:
                rank_sum_x += avg_rank
        i = j
    u1 = rank_sum_x - n1 * (n1 + 1) / 2.0
    mu = n1 * n2 / 2.0
    var = (n1 * n2 / 12.0) * ((n + 1.0) - tie_corr / (n * (n - 1.0))) if n > 1 else 0.0
    if var <= 0.0:
        return 0.0
    return (u1 - mu) / math.sqrt(var)


# ---------------------------------------------------------------------------
# Rising rational 3n+1 cycles (for positive controls, Rank 2, Rank 4, R3)
# ---------------------------------------------------------------------------

def build_rising_rational_cycles(p_max: int = 12) -> list[tuple[int, int, int, int, str]]:
    """
    Construct primitive rising rational 3n+1 cycles:
      x_0 = -Q(w) / (3^K - 2^p) in Z_2 (odd denominator D = 3^K - 2^p > 0).
    Returns list of (p, K, Q, D, word_str).
    """
    cycles: list[tuple[int, int, int, int, str]] = []
    seen_ratios: set[tuple[int, int]] = set()
    # Canonical curated + systematic rising words across p = 1..p_max
    candidate_words: list[str] = [
        "1",
        "110",
        "1110",
        "11101", "11110",
        "110110", "111010", "111110",
        "1110110", "1111010", "1111101",
        "11101110", "11110110", "11111010", "11111101",
        "110110110", "111011010", "111101101", "111110110",
        "1110111010", "1111011101", "1111101110",
        "11101101101", "11110111000", "11110110110",
        "111011101101", "111101101110", "111110110110",
    ]
    for w in candidate_words:
        p = len(w)
        if p > p_max:
            continue
        k = w.count("1")
        d = (3 ** k) - (1 << p)
        if d <= 0:
            continue
        # Compute Q(w) such that T^p(x) = (3^k x + Q) / 2^p => x_0 = -Q / (3^k - 2^p)
        q = 0
        rem_k = k
        for i, ch in enumerate(w):
            if ch == "1":
                rem_k -= 1
                q += (3 ** rem_k) << i
        g = math.gcd(q, d)
        q //= g
        d //= g
        if (q, d) in seen_ratios:
            continue
        seen_ratios.add((q, d))
        cycles.append((p, k, q, d, w))
    return cycles


def rational_2adic_truncation(q: int, d: int, L: int) -> int:
    """Return odd positive L-bit integer x == (-q / d) mod 2^L (with bit L-1 set if needed)."""
    mod = 1 << L
    inv_d = pow(d, -1, mod)
    x = (-q * inv_d) % mod
    return x


# ---------------------------------------------------------------------------
# Deep structured algebraic seed generators (Rank <= 2, Rank 3, Rank 4)
# ---------------------------------------------------------------------------

C3_DIVISORS = [1, 3, 5, 7, 9, 15, 17, 31, 63, 127, 255, 4095]

# Continued-fraction convergents (K, S) of log2(3)
CONVERGENTS_LOG2_3 = [(1, 2), (2, 3), (5, 8), (12, 19), (41, 65), (53, 84), (306, 485)]


def normalize_to_L_bits_odd(val: int, L: int) -> int | None:
    """Normalize positive integer `val` to an exact L-bit odd integer if close in scale."""
    if val <= 0:
        return None
    while (val & 1) == 0:
        val >>= 1
    bl = val.bit_length()
    if bl < L - 6 or bl > L + 6:
        return None
    if bl > L:
        val >>= (bl - L)
        val |= 1
    elif bl < L:
        val = (val << (L - bl)) | 1
    if val.bit_length() == L and (val & 1) == 1:
        return val
    return None


def make_rank2_seeds(L: int, target_n: int, rng: random.Random, cycles: list[tuple[int, int, int, int, str]]) -> list[tuple[int, str]]:
    """
    Rank <= 2 algebraic seeds of exact bit-length L:
      (c1 * 2^a * 3^b + c2) / c3, c3 | (2^pi - 1), pi <= 12,
      plus Mersenne-adjacent, ternary-adjacent, and rational-cycle 2-adic truncations.
    """
    seeds: dict[int, str] = {}
    lo = 1 << (L - 1)
    hi = 1 << L

    def add_seed(val: int, label: str) -> None:
        if lo <= val < hi and (val & 1) == 1 and val not in seeds:
            seeds[val] = label

    # 1. Pure Mersenne / Fermat / small shifts
    for delta in (-1, -3, -5, -7, -9, -15, -17, -31, -63, 1, 3, 5, 7, 9, 15, 17, 31):
        v = (1 << L) + delta
        if v >= hi:
            v = (1 << (L - 1)) + delta
        add_seed(v, f"2^L{delta:+d}")

    # 2. Rational-cycle 2-adic truncations (-Q / D) mod 2^L
    for p, k, q, d, w in cycles:
        x = rational_2adic_truncation(q, d, L)
        if x < lo:
            x |= lo
        if (x & 1) == 0:
            x |= 1
        add_seed(x, f"rat_cyc_p{p}_{w[:6]}")

    # 3. Exact (c1 * 2^a * 3^b + c2) // c3 across all c3 in C3_DIVISORS
    max_b = int(L / LOG2_3) + 2
    b_samples = sorted(set(
        [0, 1, 2, 3, 5, 8, 12, 19, 41, 53]
        + [int(max_b * frac) for frac in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.98, 1.0)]
        + [max(0, max_b - d) for d in range(6)]
    ))
    b_samples = [b for b in b_samples if 0 <= b <= max_b]

    for c3 in C3_DIVISORS:
        c3_bits = c3.bit_length()
        for b in b_samples:
            p3 = 3 ** b
            p3_bits = p3.bit_length()
            for c1 in (1, 3, 5, 7, 11, 13):
                base_bits = (c1 * p3).bit_length()
                a_center = max(0, L + c3_bits - base_bits)
                for da in (-1, 0, 1):
                    a = a_center + da
                    if a < 0:
                        continue
                    term = (c1 * p3) << a
                    rem = term % c3
                    for shift in (-rem, c3 - rem, -rem - c3, 2 * c3 - rem):
                        num = term + shift
                        if num <= 0 or (num % c3) != 0:
                            continue
                        val = num // c3
                        if (val & 1) == 0:
                            continue
                        add_seed(val, f"({c1}*2^{a}*3^{b}{shift:+d})/{c3}")
                        if len(seeds) >= target_n * 2:
                            break
                if len(seeds) >= target_n * 2:
                    break
            if len(seeds) >= target_n * 2:
                break

    # Deterministic down-selection preserving canonical seeds first
    items = list(seeds.items())
    if len(items) > target_n:
        # Keep first 40 canonical (Mersenne + rational cycles) + evenly spaced / sampled rest
        head = items[:40]
        tail = items[40:]
        rng.shuffle(tail)
        items = head + tail[: target_n - len(head)]
    return items[:target_n]


def make_rank3_seeds(L: int, target_n: int, rng: random.Random) -> list[tuple[int, str]]:
    """
    Rank 3 algebraic seeds of exact bit-length L:
      (c1 * 2^a * 3^b + c2 * 2^c * 3^d + c4) / c3,
      explicitly including near-convergent pairs 2^S +/- 3^K scaled/shifted
      and multi-scale {2,3}-S-unit sums.
    """
    seeds: dict[int, str] = {}
    lo = 1 << (L - 1)
    hi = 1 << L

    def add_seed(val: int, label: str) -> None:
        if lo <= val < hi and (val & 1) == 1 and val not in seeds:
            seeds[val] = label

    # 1. Near-convergent Diophantine combinations (2^S +/- 3^K) scaled to L bits
    for K, S in CONVERGENTS_LOG2_3:
        if S > L + 20:
            continue
        for mult_exp in (1, 2, 3, 4):
            km, sm = K * mult_exp, S * mult_exp
            if sm > L + 5:
                continue
            p2 = 1 << sm
            p3 = 3 ** km
            for sign in (1, -1):
                comb = abs(p2 + sign * p3)
                if comb == 0:
                    continue
                bl = comb.bit_length()
                # Scale by 2^a or 3^b to hit L bits, plus small odd offset c4
                if bl <= L:
                    a_shift = L - bl
                    # Keep (-1, +1) on shifted convergents to avoid Pass-1 coalescence duplicates
                    # among small positive offsets (+1, +3, +5, +7 -> identical T^L(x)).
                    for c4 in (-1, 1):
                        add_seed((comb << a_shift) + c4, f"2^{a_shift}*|2^{sm}{sign:+d}*3^{km}|{c4:+d}")
                    b_shift = max(0, int((L - bl) / LOG2_3))
                    if b_shift > 0:
                        scaled = comb * (3 ** b_shift)
                        for c4 in (-1, 1):
                            add_seed(scaled + c4, f"3^{b_shift}*|2^{sm}{sign:+d}*3^{km}|{c4:+d}")
                            if scaled * 2 < hi:
                                add_seed(scaled * 2 + c4, f"2*3^{b_shift}*|2^{sm}{sign:+d}*3^{km}|{c4:+d}")

    # 2. Systematic multi-scale & comparable-scale Rank-3 sums divided by c3
    max_b = int(L / LOG2_3) + 1
    c3_pool = [1, 3, 5, 7, 15, 31, 63, 127, 255]
    attempts = 0
    while len(seeds) < target_n and attempts < target_n * 25:
        attempts += 1
        c3 = c3_pool[attempts % len(c3_pool)]
        target_bits = L + c3.bit_length() - 1
        # Primary term near 2^target_bits
        b1 = rng.randint(0, max_b)
        p3_1 = 3 ** b1
        a1 = max(0, target_bits - p3_1.bit_length() + rng.randint(-1, 1))
        c1 = rng.choice((1, 1, 1, 3, 5, 7))
        t1 = (c1 * p3_1) << a1

        # Secondary term: half comparable scale, half hierarchical scale (L/4..3L/4)
        if attempts & 1:
            scale2 = rng.randint(max(4, target_bits - 4), target_bits)
        else:
            scale2 = rng.randint(max(4, target_bits // 4), max(8, (3 * target_bits) // 4))
        b2 = rng.randint(0, max(0, int(scale2 / LOG2_3)))
        p3_2 = 3 ** b2
        a2 = max(0, scale2 - p3_2.bit_length())
        c2 = rng.choice((-5, -3, -1, -1, 1, 1, 3, 5))
        t2 = c2 * (p3_2 << a2)

        raw = t1 + t2
        if raw <= c3:
            continue
        rem = raw % c3
        c4 = -rem if (rng.random() < 0.5) else (c3 - rem)
        if c4 == 0:
            c4 = c3 if rng.random() < 0.5 else -c3
        num = raw + c4
        if num <= 0 or num % c3 != 0:
            continue
        val = num // c3
        if (val & 1) == 0:
            val += c3 if (c3 & 1) else 1
            num = raw + c4 + c3 * c3
        if lo <= val < hi and (val & 1) == 1:
            add_seed(val, f"r3_({c1}*2^{a1}*3^{b1}{c2:+d}*2^{a2}*3^{b2}{c4:+d})/{c3}")

    return list(seeds.items())[:target_n]


def make_rank4_seeds(
    L: int,
    target_n: int,
    rng: random.Random,
    cycles: list[tuple[int, int, int, int, str]],
) -> list[tuple[int, str]]:
    """
    Rank 4 algebraic seeds of exact bit-length L:
      4a: 4-term {2,3}-S-unit sums (c1*2^a1*3^b1 + c2*2^a2*3^b2 + c3*2^a3*3^b3 + c4) / d
      4b: Rational-cycle superpositions (alpha1*(-Q1/D1) + alpha2*(-Q2/D2)) mod 2^L,
          including shifted superpositions 2^m*(-Q1/D1) + (-Q2/D2) and 3^m*(-Q1/D1) + (-Q2/D2).
    """
    seeds: dict[int, str] = {}
    lo = 1 << (L - 1)
    hi = 1 << L
    mod = 1 << L

    def add_seed(val: int, label: str) -> None:
        if lo <= val < hi and (val & 1) == 1 and val not in seeds:
            seeds[val] = label

    # Precompute cycle 2-adic truncations mod 2^L
    cyc_truncs = [(p, w, rational_2adic_truncation(q, d, L)) for (p, _k, q, d, w) in cycles]
    half_target = target_n // 2

    # 4b: Rational-cycle superpositions (planted multi-cycle 2-adic shadows)
    idx = 0
    while len(seeds) < half_target and idx < half_target * 20:
        idx += 1
        p1, w1, x1 = cyc_truncs[rng.randrange(len(cyc_truncs))]
        p2, w2, x2 = cyc_truncs[rng.randrange(len(cyc_truncs))]
        mode = idx % 4
        if mode == 0:
            a1 = rng.choice((1, 2, 3, -1, -2, -3))
            a2 = rng.choice((1, 2, 3, -1, -2, -3))
            val = (a1 * x1 + a2 * x2) % mod
            lbl = f"sup_lin_{a1}*p{p1}{a2:+d}*p{p2}"
        elif mode == 1:
            # Plant cycle 1 at bit shift m above cycle 2
            m = rng.choice((L // 4, L // 3, L // 2, (2 * L) // 3, rng.randint(8, L - 8)))
            val = ((x1 << m) + x2) % mod
            lbl = f"sup_2sh{m}_p{p1}+p{p2}"
        elif mode == 2:
            # Multiply cycle 1 by 3^m to test Pass-2 alignment
            m = rng.randint(1, max(2, L // 2))
            val = (pow(3, m, mod) * x1 + x2) % mod
            lbl = f"sup_3sh{m}_p{p1}+p{p2}"
        else:
            # Combine cycle 1 with 2^m * 3^k * cycle 2
            m = rng.randint(1, L // 2)
            k = rng.randint(1, max(2, L // 3))
            val = (x1 + ((pow(3, k, mod) * x2) << m)) % mod
            lbl = f"sup_2^{m}3^{k}_p{p1}+p{p2}"
        val |= lo | 1
        add_seed(val, lbl)

    # 4a: 4-term {2,3}-S-unit sums
    c3_pool = [1, 3, 5, 7, 15, 31, 63, 127]
    attempts = 0
    while len(seeds) < target_n and attempts < target_n * 25:
        attempts += 1
        d = c3_pool[attempts % len(c3_pool)]
        tb = L + d.bit_length() - 1
        terms = []
        for ti in range(3):
            if ti == 0:
                sc = tb
            elif attempts & 1:
                sc = rng.randint(max(4, tb - 6), tb)
            else:
                sc = rng.randint(max(4, tb // 5), max(8, (4 * tb) // 5))
            b = rng.randint(0, max(0, int(sc / LOG2_3)))
            p3 = 3 ** b
            a = max(0, sc - p3.bit_length())
            c = 1 if ti == 0 else rng.choice((-3, -1, 1, 3))
            terms.append(c * (p3 << a))
        raw = sum(terms)
        if raw <= d:
            continue
        rem = raw % d
        c4 = -rem if (rng.random() < 0.5) else (d - rem)
        if c4 == 0:
            c4 = d
        num = raw + c4
        if num <= 0 or num % d != 0:
            continue
        val = num // d
        if (val & 1) == 0:
            val += d
        if lo <= val < hi and (val & 1) == 1:
            add_seed(val, f"r4_4term_d{d}")

    return list(seeds.items())[:target_n]


def make_random_odd_seeds(L: int, target_n: int, rng: random.Random) -> list[tuple[int, str]]:
    """Matched-size uniform random odd L-bit seeds."""
    lo = 1 << (L - 1)
    seeds: set[int] = set()
    out: list[tuple[int, str]] = []
    while len(out) < target_n:
        val = lo | (rng.getrandbits(L - 1)) | 1
        if val not in seeds:
            seeds.add(val)
            out.append((val, f"rand_L{L}_{len(out)}"))
    return out


# ---------------------------------------------------------------------------
# Stage 0: Self-checks and positive controls
# ---------------------------------------------------------------------------

def run_self_checks(cycles: list[tuple[int, int, int, int, str]]) -> dict[str, object]:
    print("=== Stage 0: Exact Self-Checks & Positive Controls ===")

    # 1. Exact rising threshold equivalence 3^o > 2^p <=> o/p >= 0.631 for p=1..16
    for p in range(1, 17):
        o_exact = O_MIN_3[p]
        o_float = math.ceil(0.631 * p)
        assert o_exact == o_float, f"Threshold mismatch at p={p}: {o_exact} vs {o_float}"
        assert (3 ** o_exact) > (1 << p) and (3 ** (o_exact - 1)) < (1 << p)
    print(f"  [PASS] Exact rising threshold 3^o > 2^p == ceil(0.631*p) for all p = 1..16: {O_MIN_3[1:]}")

    # 2. Fast periodic-run detector vs naive reference on 60 test cases
    chk_rng = random.Random(2026052)
    for trial in range(60):
        n = 120 + (trial % 5) * 30
        if trial < 10:
            pat = [1, 1, 0, 1, 1, 1, 0][: (trial % 7) + 1]
            w = [pat[i % len(pat)] for i in range(n)]
        else:
            p_one = 0.5 if trial < 35 else 0.72
            w = [1 if chk_rng.random() < p_one else 0 for _ in range(n)]
        bits = 0
        for i, b in enumerate(w):
            if b:
                bits |= 1 << i
        rf, re, me, _, _ = longest_rising_periodic_run_fast(bits, n, O_MIN_3, 16)
        nf, ne, nme = longest_rising_periodic_run_naive(w, O_MIN_3, 16)
        assert (rf, re, me) == (nf, ne, nme), f"Detector mismatch on trial {trial}: {(rf,re,me)} vs {(nf,ne,nme)}"
    print("  [PASS] Fast bit-tricked R(w) detector matches naive O(p*N) reference on 60/60 test vectors")

    # 3. Bit-packed autocorrelation vs naive float Pearson correlation
    for trial in range(15):
        n = 150
        w = [chk_rng.randint(0, 1) for _ in range(n)]
        bits = sum((b << i) for i, b in enumerate(w))
        fast_c, _ = max_abs_autocorrelation_fast(bits, n, 60)
        naive_c = max_abs_autocorrelation_naive(w, 60)
        assert abs(fast_c - naive_c) < 1e-12, f"Autocorr mismatch: {fast_c} vs {naive_c}"
    print("  [PASS] Bit-packed exact autocorrelation matches naive Pearson corr to < 1e-12 (15/15)")

    # 4. Exact LZ76 sanity on periodic vs pseudorandom strings
    per_s = "110" * 100
    rnd_s = "".join(str(chk_rng.randint(0, 1)) for _ in range(300))
    c_per = lz76_complexity(per_s) / (300 / math.log(300, 2))
    c_rnd = lz76_complexity(rnd_s) / (300 / math.log(300, 2))
    assert c_per < 0.15 and 0.85 < c_rnd < 1.25
    print(f"  [PASS] Exact LZ76 normalized complexity: periodic (110)^100 = {c_per:.4f}, random(300) = {c_rnd:.4f}")

    # 5. Positive Controls (skip = 0)
    pos_results = {}

    # 5a. 2^200 - 1 on 3n+1 (skip=0 and skip=200)
    x_m200 = (1 << 200) - 1
    b_m200, alive_m200, _, _ = run_collatz_parity(x_m200, 800, mult=3, add=1, stop_at_small=4)
    r_skip0, _, _, p0, _ = longest_rising_periodic_run_fast(b_m200, alive_m200)
    r_skipL, _, _, pL, _ = longest_rising_periodic_run_fast(b_m200 >> 200, alive_m200 - 200)
    assert r_skip0 >= 199, f"Positive control 2^200-1 failed: R={r_skip0}"
    pos_results["2^200-1 (3n+1)"] = (r_skip0, p0, r_skipL, pL)

    # 5b. 3n+1 rational-cycle 2-adic truncation (p=3 w=110 -> x = 2^200 - 5, p=5 w=11101)
    for p, k, q, d, w in cycles:
        if (p == 3 and w == "110") or (p == 5 and w == "11101") or (p == 11 and w == "11110111000"):
            x_rc = rational_2adic_truncation(q, d, 200)
            b_rc, alive_rc, _, _ = run_collatz_parity(x_rc, 800, mult=3, add=1, stop_at_small=4)
            r0, _, _, rp0, _ = longest_rising_periodic_run_fast(b_rc, alive_rc)
            rL, _, _, rpL, _ = longest_rising_periodic_run_fast(b_rc >> 200, alive_rc - 200)
            assert r0 >= 199, f"Positive control 3n+1 rat_cyc {w} failed: R={r0}"
            pos_results[f"3n+1 rat_cyc p={p} ({w})"] = (r0, rp0, rL, rpL)

    # 5c. 3n-1 rational-cycle 2-adic truncations (5 + 2^200, p=3; 17 + 2^200, p=11)
    for base_c, name_c in ((5, "3n-1 5+2^200 (p=3)"), (17, "3n-1 17+2^200 (p=11)")):
        x_c = base_c + (1 << 200)
        b_c, alive_c, _, _ = run_collatz_parity(
            x_c, 800, mult=3, add=-1, stop_at_small=0, cycle_set=SMALL_3N_MINUS_1_CYCLE_SET
        )
        r0, _, _, rp0, _ = longest_rising_periodic_run_fast(b_c, alive_c)
        rL, _, _, rpL, _ = longest_rising_periodic_run_fast(b_c >> 200, max(0, alive_c - 200))
        assert r0 >= 199, f"Positive control {name_c} failed: R={r0}"
        pos_results[name_c] = (r0, rp0, rL, rpL)

    # 5d. Unfiltered 3n-1 hitting real cycle 5 (past Pass 1!)
    b_unfilt, alive_unfilt, _, _ = run_collatz_parity(5, 600, mult=3, add=-1, stop_at_small=0, cycle_set=None)
    r_cyc5, _, _, p_cyc5, _ = longest_rising_periodic_run_fast(b_unfilt >> 100, alive_unfilt - 100)
    assert r_cyc5 == 500
    pos_results["3n-1 real cycle 5 (unfiltered, skip=100)"] = (r_cyc5, p_cyc5, r_cyc5, p_cyc5)

    for k, v in pos_results.items():
        print(f"  [PASS] Positive control {k:42s}: skip=0 R={v[0]:3d} (p={v[1]:2d}) | skip=L R={v[2]:2d} (p={v[3]:2d})")

    return pos_results


# ---------------------------------------------------------------------------
# Probes R1 & R2 combined driver (sharing exact orbit computations)
# ---------------------------------------------------------------------------

def run_probes_r1_and_r2(cycles: list[tuple[int, int, int, int, str]]) -> dict[str, object]:
    print("\n=== Probe R1: Exact M6 Periodic Regeneration Budget (p <= 16, Rank <= 4) ===")
    rng = random.Random(52002026)

    L_levels = [64, 128, 256, 400, 512]
    n_per_L = {64: 400, 128: 400, 256: 400, 400: 400, 512: 100}
    r2_L_levels = {128, 256, 400}

    r1_summary: dict[str, dict[int, dict[str, object]]] = {
        fam: {} for fam in ("Rank<=2", "Rank3", "Rank4", "Random_3n+1")
    }
    r2_summary: dict[str, dict[int, dict[str, object]]] = {
        fam: {} for fam in ("Rank<=2", "Rank3", "Rank4", "Random_3n+1")
    }
    # Store raw R2 vectors for cross-family statistical tests against Random_3n+1
    r2_raw: dict[int, dict[str, dict[str, list[float]]]] = {L: {} for L in r2_L_levels}

    # Global alarm tracker for 3n+1 structured seeds
    max_structured_R_full = 0
    max_structured_R_ext = 0
    max_structured_witness = ""
    alarm_hits_40 = 0
    total_structured_seeds = 0

    # Also track Passes 2..6 ([L, 6L)) on L = 256 rising-Pass-1 / deep seeds
    passes_2_to_6_stats: dict[str, dict[str, object]] = {}

    for L in L_levels:
        cnt = n_per_L[L]
        fam_generators = {
            "Rank<=2": make_rank2_seeds(L, cnt, rng, cycles),
            "Rank3": make_rank3_seeds(L, cnt, rng),
            "Rank4": make_rank4_seeds(L, cnt, rng, cycles),
            "Random_3n+1": make_random_odd_seeds(L, cnt, rng),
        }

        for fam_name, seed_list in fam_generators.items():
            r_full_list: list[int] = []
            r_ext_list: list[int] = []
            m_exc_list: list[int] = []
            best_lbl = ""
            best_r = -1
            best_p = 0
            n_alive_4L = 0
            n_ge_40 = 0

            # Probe R2 accumulators (for L in {128, 256, 400}, deduplicating coalesced T^L(x))
            seen_state_L: set[int] = set()
            lz_norm_list: list[float] = []
            zlib_ratio_list: list[float] = []
            max_corr_list: list[float] = []
            odd_post_list: list[float] = []
            sigma_post_list: list[float] = []
            glide_post_list: list[float] = []
            post_bitlens: list[int] = []

            # Passes 2..6 check at L = 256
            total_steps = 6 * L if L == 256 else 4 * L
            r_full_6L_list: list[int] = []

            denom_lz = (3 * L) / math.log(3 * L, 2.0)

            for x, lbl in seed_list:
                bits, alive, state_L, _odd_L = run_collatz_parity(
                    x, total_steps, mult=3, add=1, stop_at_small=4, record_step_L=L
                )
                # Window [L, min(4L, alive))
                win_end = min(4 * L, alive)
                win_len = max(0, win_end - L)
                if win_len >= 4:
                    post_bits = (bits >> L) & ((1 << win_len) - 1)
                    rf, re, me, bp, _ = longest_rising_periodic_run_fast(post_bits, win_len, O_MIN_3, 16)
                else:
                    rf, re, me, bp = 0, 0, 0, 0

                r_full_list.append(rf)
                r_ext_list.append(re)
                m_exc_list.append(me)
                if rf > best_r:
                    best_r = rf
                    best_lbl = lbl
                    best_p = bp
                if rf >= 40:
                    n_ge_40 += 1

                if fam_name != "Random_3n+1":
                    total_structured_seeds += 1
                    if rf >= 40:
                        alarm_hits_40 += 1
                    if rf > max_structured_R_full:
                        max_structured_R_full = rf
                        max_structured_witness = f"{fam_name} L={L} {lbl} (p={bp})"
                    if re > max_structured_R_ext:
                        max_structured_R_ext = re

                if L == 256:
                    win6_len = max(0, min(6 * L, alive) - L)
                    if win6_len >= 4:
                        post6 = (bits >> L) & ((1 << win6_len) - 1)
                        rf6, _, _, _, _ = longest_rising_periodic_run_fast(post6, win6_len, O_MIN_3, 16)
                    else:
                        rf6 = 0
                    r_full_6L_list.append(rf6)

                if alive >= 4 * L:
                    n_alive_4L += 1

                # Probe R2 on L in {128, 256, 400}: deduplicate coalesced post-Pass-1 states T^L(x)
                # so statistical tests compare strictly distinct, non-coalesced trajectories.
                if L in r2_L_levels and state_L > 1 and state_L not in seen_state_L:
                    seen_state_L.add(state_L)
                    sp, tp = post_pass1_stopping_metrics(state_L)
                    sigma_post_list.append(float(sp))
                    bl_L = state_L.bit_length()
                    post_bitlens.append(bl_L)
                    glide_post_list.append(tp / bl_L)

                    # Strict alive-only continuation window w[L : 4L] (zero trivial-cycle contamination!)
                    if alive >= 4 * L:
                        w_len = 3 * L
                        post_bits = (bits >> L) & ((1 << w_len) - 1)
                        odd_post_list.append(post_bits.bit_count() / w_len)
                        s = bits_to_binstr(post_bits, w_len)
                        lz_norm_list.append(lz76_complexity(s) / denom_lz)
                        zlib_ratio_list.append(len(zlib.compress(s.encode("ascii"), 9)) / w_len)
                        mc, _ = max_abs_autocorrelation_fast(post_bits, w_len, L)
                        max_corr_list.append(mc)

            # Random theoretical upper guide: log2(16 * 3L) + 8
            guide = math.log(16 * 3 * L, 2.0) + 8.0
            r1_summary[fam_name][L] = {
                "n": len(seed_list),
                "alive_4L": n_alive_4L,
                "mean_R_full": statistics.fmean(r_full_list),
                "p95_R_full": sorted(r_full_list)[int(0.95 * (len(r_full_list) - 1))],
                "max_R_full": max(r_full_list),
                "max_R_ext": max(r_ext_list),
                "max_M_exc": max(m_exc_list),
                "ge_40": n_ge_40,
                "guide": guide,
                "best_lbl": best_lbl,
                "best_p": best_p,
            }
            if L == 256:
                passes_2_to_6_stats[fam_name] = {
                    "mean_R_6L": statistics.fmean(r_full_6L_list),
                    "max_R_6L": max(r_full_6L_list),
                    "ge_40_6L": sum(1 for v in r_full_6L_list if v >= 40),
                }

            if L in r2_L_levels:
                r2_raw[L][fam_name] = {
                    "lz": lz_norm_list,
                    "zlib": zlib_ratio_list,
                    "corr": max_corr_list,
                    "odd": odd_post_list,
                    "sigma": sigma_post_list,
                    "glide": glide_post_list,
                }
                r2_summary[fam_name][L] = {
                    "n_alive": len(lz_norm_list),
                    "n_sigma": len(sigma_post_list),
                    "mean_post_bl": statistics.fmean(post_bitlens) if post_bitlens else 0.0,
                    "lz_mean": statistics.fmean(lz_norm_list),
                    "lz_min": min(lz_norm_list),
                    "zlib_mean": statistics.fmean(zlib_ratio_list),
                    "zlib_min": min(zlib_ratio_list),
                    "corr_mean": statistics.fmean(max_corr_list),
                    "corr_max": max(max_corr_list),
                    "odd_mean": statistics.fmean(odd_post_list),
                    "odd_max": max(odd_post_list),
                    "sigma_med": statistics.median(sigma_post_list),
                    "sigma_p95": sorted(sigma_post_list)[int(0.95 * (len(sigma_post_list) - 1))],
                    "sigma_max": int(max(sigma_post_list)),
                    "sigma_gt20": sum(1 for v in sigma_post_list if v > 20) / len(sigma_post_list),
                    "glide_mean": statistics.fmean(glide_post_list),
                    "glide_max": max(glide_post_list),
                }

    # Print Probe R1 summary across L = 64..512
    print(f"  {'Family':12s} {'L':>4s} {'N':>4s} {'Alive':>5s} {'MeanR':>6s} {'P95R':>5s} {'MaxR':>5s} {'MaxExt':>6s} {'MaxExc':>6s} {'Guide':>6s} {'>=40':>4s}")
    for L in L_levels:
        for fam in ("Rank<=2", "Rank3", "Rank4", "Random_3n+1"):
            d = r1_summary[fam][L]
            print(
                f"  {fam:12s} {L:4d} {d['n']:4d} {d['alive_4L']:5d} "
                f"{d['mean_R_full']:6.2f} {d['p95_R_full']:5d} {d['max_R_full']:5d} "
                f"{d['max_R_ext']:6d} {d['max_M_exc']:6d} {d['guide']:6.1f} {d['ge_40']:4d}"
            )

    print("\n  Passes 2..6 ([L, 6L)) deep tail check at L = 256:")
    for fam, st in passes_2_to_6_stats.items():
        print(f"    {fam:12s}: mean R_full={st['mean_R_6L']:.2f}, max R_full={st['max_R_6L']}, hits>=40={st['ge_40_6L']}")

    # Height-matched random control for L = 256 (since Rank<=2 has slightly higher post-Pass-1 height from 2^L-1 / rat cycles)
    hm_rng = random.Random(52009999)
    hm_seeds = make_random_odd_seeds(320, 400, hm_rng)
    hm_lz, hm_zlib, hm_corr, hm_odd = [], [], [], []
    denom_hm = 768 / math.log(768, 2.0)
    for x, _ in hm_seeds:
        bits, alive, _, _ = run_collatz_parity(x, 1024, mult=3, add=1, stop_at_small=4)
        if alive >= 1024:
            pb = (bits >> 256) & ((1 << 768) - 1)
            s = bits_to_binstr(pb, 768)
            hm_odd.append(pb.bit_count() / 768)
            hm_lz.append(lz76_complexity(s) / denom_hm)
            hm_zlib.append(len(zlib.compress(s.encode("ascii"), 9)) / 768)
            mc, _ = max_abs_autocorrelation_fast(pb, 768, 256)
            hm_corr.append(mc)
    print(
        f"\n  Height-matched Random (L_init=320, window=768, n_alive={len(hm_lz)}/400): "
        f"LZ76={statistics.fmean(hm_lz):.4f}, zlib={statistics.fmean(hm_zlib):.4f}, "
        f"max|Corr|={statistics.fmean(hm_corr):.4f}, odd={statistics.fmean(hm_odd):.4f}"
    )

    # -----------------------------------------------------------------------
    # Negative & Divergent Controls (both Probe R1 and Probe R2 metrics!)
    # -----------------------------------------------------------------------
    print("\n=== Negative & Divergent Controls (L = 256, passes 2..4 [256, 1024)) ===")
    ctrl_rng = random.Random(52007777)
    ctrl_seeds = (
        make_rank2_seeds(256, 75, ctrl_rng, cycles)
        + make_rank3_seeds(256, 75, ctrl_rng)
        + make_random_odd_seeds(256, 150, ctrl_rng)
    )
    controls_summary: dict[str, dict[str, object]] = {}

    def eval_control(
        name: str,
        mult: int,
        add: int,
        stop_at_small: int,
        cycle_set: set[int] | None,
        myopic_m: int,
        o_min_primary: list[int] = O_MIN_3,
    ) -> None:
        L = 256
        rf_l, re_l, exc_l = [], [], []
        rf5_l = []
        lz_l, zl_l, mc_l, odd_l = [], [], [], []
        denom = (3 * L) / math.log(3 * L, 2.0)
        alive_4L = 0
        for x, _ in ctrl_seeds:
            bits, alive, _, _ = run_collatz_parity(
                x, 4 * L, mult=mult, add=add, stop_at_small=stop_at_small,
                cycle_set=cycle_set, myopic_m=myopic_m
            )
            win_len = max(0, min(4 * L, alive) - L)
            if win_len >= 4:
                pb = (bits >> L) & ((1 << win_len) - 1)
                rf, re, me, _, _ = longest_rising_periodic_run_fast(pb, win_len, o_min_primary, 16)
                rf_l.append(rf)
                re_l.append(re)
                exc_l.append(me)
                if mult == 5:
                    rf5, _, _, _, _ = longest_rising_periodic_run_fast(pb, win_len, O_MIN_5, 16)
                    rf5_l.append(rf5)
            else:
                rf_l.append(0)
                re_l.append(0)
                exc_l.append(0)
            if alive >= 4 * L:
                alive_4L += 1
                pb = (bits >> L) & ((1 << (3 * L)) - 1)
                s = bits_to_binstr(pb, 3 * L)
                odd_l.append(pb.bit_count() / (3 * L))
                lz_l.append(lz76_complexity(s) / denom)
                zl_l.append(len(zlib.compress(s.encode("ascii"), 9)) / (3 * L))
                mc, _ = max_abs_autocorrelation_fast(pb, 3 * L, L)
                mc_l.append(mc)
        info = {
            "n": len(ctrl_seeds),
            "alive_4L": alive_4L,
            "mean_R": statistics.fmean(rf_l),
            "max_R": max(rf_l),
            "max_Ext": max(re_l),
            "max_Exc": max(exc_l),
            "ge_40": sum(1 for v in rf_l if v >= 40),
            "odd_mean": statistics.fmean(odd_l) if odd_l else 0.0,
            "lz_mean": statistics.fmean(lz_l) if lz_l else 0.0,
            "zlib_mean": statistics.fmean(zl_l) if zl_l else 0.0,
            "corr_mean": statistics.fmean(mc_l) if mc_l else 0.0,
            "corr_max": max(mc_l) if mc_l else 0.0,
        }
        if mult == 5:
            info["max_R_5n1_thresh"] = max(rf5_l)
            info["mean_R_5n1_thresh"] = statistics.fmean(rf5_l)
        controls_summary[name] = info

    eval_control("3n-1 (excl small cyc)", 3, -1, 100, SMALL_3N_MINUS_1_CYCLE_SET, 0)
    eval_control("3n+5 (excl small cyc)", 3, 5, 5000, None, 0)
    eval_control("5n+1 (divergent)", 5, 1, 4, None, 0)
    eval_control("Myopic m=4 steered (div)", 3, 1, 4, None, 4)

    # Sparse Test 28b escaping ray (aperiodic/Sturmian divergent control!)
    t28b_bits, t28b_len, t28b_H_bl = generate_sparse_test28b_bits(2600)
    t28b_slices: dict[int, dict[str, object]] = {}
    for L in (128, 256, 400):
        w_len = 3 * L
        pb = (t28b_bits >> L) & ((1 << w_len) - 1)
        rf, re, me, bp, _ = longest_rising_periodic_run_fast(pb, w_len, O_MIN_3, 16)
        s = bits_to_binstr(pb, w_len)
        denom = w_len / math.log(w_len, 2.0)
        lz = lz76_complexity(s) / denom
        zl = len(zlib.compress(s.encode("ascii"), 9)) / w_len
        mc, mlag = max_abs_autocorrelation_fast(pb, w_len, L)
        odd = pb.bit_count() / w_len
        t28b_slices[L] = {
            "R_full": rf, "R_ext": re, "M_exc": me, "best_p": bp,
            "odd": odd, "lz": lz, "zlib": zl, "corr": mc, "corr_lag": mlag,
        }

    for cname, d in controls_summary.items():
        extra = ""
        if "max_R_5n1_thresh" in d:
            extra = f" | R_5n+1(mean={d['mean_R_5n1_thresh']:.1f},max={d['max_R_5n1_thresh']})"
        print(
            f"  {cname:26s}: alive={d['alive_4L']:3d}/{d['n']} meanR={d['mean_R']:5.2f} "
            f"maxR={d['max_R']:2d} >=40:{d['ge_40']} | odd={d['odd_mean']:.4f} "
            f"LZ76={d['lz_mean']:.4f} zlib={d['zlib_mean']:.4f} max|Corr|={d['corr_mean']:.4f}{extra}"
        )
    s256 = t28b_slices[256]
    print(
        f"  {'Sparse Test 28b (L=256)':26s}: H={t28b_H_bl}b R_full={s256['R_full']:2d}(p={s256['best_p']}) "
        f"maxExt={s256['R_ext']:2d} | odd={s256['odd']:.4f} LZ76={s256['lz']:.4f} "
        f"zlib={s256['zlib']:.4f} max|Corr|={s256['corr']:.4f} (lag={s256['corr_lag']})"
    )

    # -----------------------------------------------------------------------
    # Probe R2 Statistical Comparisons (Welch z & Mann-Whitney U z vs Random)
    # -----------------------------------------------------------------------
    print("\n=== Probe R2: Non-Periodic Regeneration & Continuation Survival vs Matched Random ===")
    r2_tests: dict[int, dict[str, dict[str, tuple[float, float]]]] = {L: {} for L in sorted(r2_L_levels)}
    for L in sorted(r2_L_levels):
        base = r2_raw[L]["Random_3n+1"]
        print(f"  --- L = {L} (continuation window w[{L}:{4*L}], length {3*L}) ---")
        print(f"  {'Family':12s} {'Alive':>5s} {'LZ76':>7s} {'z_LZ':>6s} {'zlib':>7s} {'max|C|':>7s} {'z_C':>6s} {'Odd':>7s} {'MedSig':>6s} {'MaxSig':>6s} {'Glide':>6s} {'z_Gl':>6s} {'MW_Gl':>6s}")
        for fam in ("Rank<=2", "Rank3", "Rank4", "Random_3n+1"):
            d = r2_summary[fam][L]
            if fam == "Random_3n+1":
                zlz = zc = zgl = mwgl = 0.0
            else:
                cur = r2_raw[L][fam]
                r2_tests[L][fam] = {
                    "lz": (welch_z(cur["lz"], base["lz"]), mann_whitney_z(cur["lz"], base["lz"])),
                    "zlib": (welch_z(cur["zlib"], base["zlib"]), mann_whitney_z(cur["zlib"], base["zlib"])),
                    "corr": (welch_z(cur["corr"], base["corr"]), mann_whitney_z(cur["corr"], base["corr"])),
                    "odd": (welch_z(cur["odd"], base["odd"]), mann_whitney_z(cur["odd"], base["odd"])),
                    "sigma": (welch_z(cur["sigma"], base["sigma"]), mann_whitney_z(cur["sigma"], base["sigma"])),
                    "glide": (welch_z(cur["glide"], base["glide"]), mann_whitney_z(cur["glide"], base["glide"])),
                }
                zlz = r2_tests[L][fam]["lz"][0]
                zc = r2_tests[L][fam]["corr"][0]
                zgl, mwgl = r2_tests[L][fam]["glide"]
            print(
                f"  {fam:12s} {d['n_alive']:5d} {d['lz_mean']:7.4f} {zlz:+6.2f} "
                f"{d['zlib_mean']:7.4f} {d['corr_mean']:7.4f} {zc:+6.2f} "
                f"{d['odd_mean']:7.4f} {d['sigma_med']:6.1f} {d['sigma_max']:6d} "
                f"{d['glide_mean']:6.3f} {zgl:+6.2f} {mwgl:+6.2f}"
            )
        t28 = t28b_slices[L]
        # Compute z-score of Sparse Test 28b single ray against Random distribution
        lz_sd = statistics.stdev(base["lz"])
        c_sd = statistics.stdev(base["corr"])
        z_t28_lz = (t28["lz"] - statistics.fmean(base["lz"])) / lz_sd
        z_t28_c = (t28["corr"] - statistics.fmean(base["corr"])) / c_sd
        print(
            f"  {'Sparse28b*':12s} {'1(ray)':>5s} {t28['lz']:7.4f} {z_t28_lz:+6.1f} "
            f"{t28['zlib']:7.4f} {t28['corr']:7.4f} {z_t28_c:+6.1f} "
            f"{t28['odd']:7.4f}  [aperiodic/Sturmian positive control, lag={t28['corr_lag']}]"
        )
        print("    Extremes & sigma_post tail (deduplicated T^L(x)):")
        for fam in ("Rank<=2", "Rank3", "Rank4", "Random_3n+1"):
            d = r2_summary[fam][L]
            mw_sig = 0.0 if fam == "Random_3n+1" else r2_tests[L][fam]["sigma"][1]
            print(
                f"      {fam:12s} uniq={d['n_sigma']:3d} minLZ={d['lz_min']:.4f} "
                f"max|C|={d['corr_max']:.4f} maxOdd={d['odd_max']:.4f} "
                f"P(sig>20)={d['sigma_gt20']:.3f} MW_sig={mw_sig:+5.2f} maxGl={d['glide_max']:.2f}"
            )

    return {
        "r1_summary": r1_summary,
        "r2_summary": r2_summary,
        "r2_tests": r2_tests,
        "r2_raw": r2_raw,
        "passes_2_to_6": passes_2_to_6_stats,
        "controls": controls_summary,
        "t28b": t28b_slices,
        "total_structured_seeds": total_structured_seeds,
        "max_structured_R_full": max_structured_R_full,
        "max_structured_R_ext": max_structured_R_ext,
        "max_structured_witness": max_structured_witness,
        "alarm_hits_40": alarm_hits_40,
        "hm_random": (hm_lz, hm_zlib, hm_corr, hm_odd),
    }


# ---------------------------------------------------------------------------
# Probe R3: Exact 2-Adic Shadowing Lifetime & Transition-Zone Growth
# ---------------------------------------------------------------------------

def v2_int(n: int) -> int:
    """Exact 2-adic valuation v_2(n) for nonzero integer n."""
    assert n != 0
    return (n & -n).bit_length() - 1


def run_probe_r3(cycles: list[tuple[int, int, int, int, str]]) -> dict[str, object]:
    print("\n=== Probe R3: Exact 2-Adic Shadowing Supply Bound & Transition-Zone Growth ===")

    # Part R3a: Exact LTE ultrametric bound v_2(c*3^n - r) <= floor(log2 N) + 2 (for all n != n*)
    N_lte = 4096
    bound_N = N_lte.bit_length() - 1 + 2  # log2(4096) + 2 = 14

    # 1. Exact tightness at c = r = 1: v_2(3^n - 1) <= floor(log2 n) + 2 for all n in 1..4096
    max_excess_c1r1 = -999.0
    exact_hits_pow2 = 0
    sum_v2_c1r1 = 0
    for n in range(1, N_lte + 1):
        # Compute v_2(3^n - 1) using exact modular arithmetic mod 2^30
        val = (pow(3, n, 1 << 30) - 1)
        v = v2_int(val)
        sum_v2_c1r1 += v
        excess = v - (math.log(n, 2.0) + 2.0)
        if excess > max_excess_c1r1:
            max_excess_c1r1 = excess
        assert v <= (n.bit_length() - 1) + 2
        if (n & (n - 1)) == 0 and n >= 2:
            assert v == (n.bit_length() - 1) + 2
            exact_hits_pow2 += 1
    assert exact_hits_pow2 == 12
    print(
        f"  [PASS] R3a-1 (c=r=1, n=1..{N_lte}): 0 violations of v_2(3^n-1) <= floor(log2 n)+2; "
        f"exact equality at all 12/12 powers of two (v_2(3^4096-1)=14); mean v_2={sum_v2_c1r1 / N_lte:.4f}"
    )

    # 2. General odd (c, r) sweep (small pairs + adversarial 2-adically aligned pairs + cycle denominators)
    r3_rng = random.Random(52003333)
    pairs: list[tuple[int, int, str]] = []
    for c in (1, 3, 5, 7, 9, 11, 13, 15, 17, 31, 63, 127):
        for r in (1, 3, 5, 7, 9, 11, 13, 15, 17, 31, 63, 127):
            pairs.append((c, r, "small_odd"))
    # Adversarial 2-adically aligned pairs: r = (c * 3^{n0}) mod 2^48
    mask48 = (1 << 48) - 1
    for i in range(100):
        c = (2 * r3_rng.randint(1, 5000) + 1)
        n0 = r3_rng.randint(1, N_lte)
        r = (c * pow(3, n0, 1 << 48)) & mask48
        if r == 0:
            r = 1
        pairs.append((c, r, "adversarial_aligned"))
    # Rational-cycle (D, Q) pairs
    for p, k, q, d, w in cycles:
        if q & 1:
            pairs.append((d, q, "rat_cycle"))

    N_sweep = 2048
    bound_sweep = (N_sweep.bit_length() - 1) + 2  # 11 + 2 = 13
    mask64 = (1 << 64) - 1
    max_second_best = 0
    total_pairs_checked = len(pairs)
    violations_second_best = 0
    max_first_best_adv = 0

    for c, r, kind in pairs:
        # Track top two valuations across n = 1..N_sweep
        top1 = 0
        top2 = 0
        cur = (c * 3) & mask64
        r_mod = r & mask64
        for n in range(1, N_sweep + 1):
            diff = (cur - r_mod) & mask64
            if diff == 0:
                v = 64
            else:
                v = (diff & -diff).bit_length() - 1
            if v >= top1:
                top2 = top1
                top1 = v
            elif v > top2:
                top2 = v
            cur = (cur * 3) & mask64
        if kind == "adversarial_aligned" and top1 > max_first_best_adv:
            max_first_best_adv = top1
        if top2 > max_second_best:
            max_second_best = top2
        if top2 > bound_sweep:
            violations_second_best += 1

    assert violations_second_best == 0
    print(
        f"  [PASS] R3a-2 ({total_pairs_checked} odd (c,r) pairs, n=1..{N_sweep}): "
        f"max 1st alignment (adversarial) = {max_first_best_adv} bits, "
        f"max 2nd-best valuation = {max_second_best} <= floor(log2 {N_sweep})+2 = {bound_sweep} "
        f"(violations = {violations_second_best})"
    )

    # Part R3b: Exact Bit-Consumption vs Transition-Zone Growth Rate Under T
    # On any rational-cycle periodic 2-adic truncation x = (-Q / D) mod 2^L (period p),
    # at step t in [0, L]:
    #   T^t(x) == T^t(x_inf) (mod 2^{L - t})
    # so exact remaining periodic 2-adic supply is I(t) = L - t (or exact v_2(T^t(x) - x_inf(t))),
    # while the scrambled transition zone above those L - t bits has width:
    #   Z(t) = bitlen(T^t(x)) - (L - t).
    # We measure Z(t) / o_t (per odd step, theory = log2(3) = 1.58496) and Z(L) / L (theory = (o_L/L)*log2(3) > 1).
    L_r3 = 400
    tz_rows = []
    test_cycles = [c for c in cycles if c[0] in (1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)]
    # Pick one representative per period p
    seen_p: set[int] = set()
    rep_cycles = []
    for cyc in test_cycles:
        if cyc[0] not in seen_p:
            seen_p.add(cyc[0])
            rep_cycles.append(cyc)

    for p, k, q, d, w in rep_cycles:
        x = rational_2adic_truncation(q, d, L_r3)
        # Also track exact rational periodic shadow x_inf(t) = -q_t / d mod 2^{L_r3 - t}
        cur = x
        # Precompute q_t along the cycle (exact rational orbit numerator)
        q_cyc = [q]
        qt = q
        for ch in w:
            if ch == "1":
                qt = (3 * qt - d) // 2  # since x = -q/d => (3(-q/d)+1)/2 = -(3q-d)/(2d)
            else:
                qt = qt // 2
            q_cyc.append(qt)
        assert q_cyc[p] == q_cyc[0]

        o_t = 0
        z_per_odd_mid = 0.0
        for t in range(1, L_r3 + 1):
            w_bit = cur & 1
            assert w_bit == int(w[(t - 1) % p]), f"Shadow diverged early at p={p}, t={t}"
            if w_bit:
                cur = (3 * cur + 1) >> 1
                o_t += 1
            else:
                cur >>= 1
            # Verify exact 2-adic shadowing depth >= L_r3 - t
            rem_bits = L_r3 - t
            if rem_bits > 0:
                mod_rem = 1 << rem_bits
                shadow_t = (-q_cyc[t % p] * pow(d, -1, mod_rem)) % mod_rem
                assert (cur & (mod_rem - 1)) == shadow_t
            if t == L_r3 // 2:
                z_mid = cur.bit_length() - rem_bits
                z_per_odd_mid = z_mid / o_t

        # At t = L_r3, remaining supply is 0 (check exact post-L divergence depth)
        # How many extra bits past L_r3 happen to match the periodic shadow?
        mod_chk = 1 << 64
        shadow_L = (-q_cyc[L_r3 % p] * pow(d, -1, mod_chk)) % mod_chk
        diff_L = (cur - shadow_L) & (mod_chk - 1)
        extra_match_L = (diff_L & -diff_L).bit_length() - 1 if diff_L != 0 else 64

        z_L = cur.bit_length()  # at t = L, rem_bits = 0, so entire state is transition zone
        z_per_odd_L = z_L / o_t
        z_per_step_L = z_L / L_r3
        # Check Pass 2..4 R_full on this exact seed
        b_post, alive_post, _, _ = run_collatz_parity(cur, 3 * L_r3, mult=3, add=1, stop_at_small=4)
        rf_post, _, _, bp_post, _ = longest_rising_periodic_run_fast(b_post, alive_post, O_MIN_3, 16)

        tz_rows.append({
            "p": p,
            "w": w,
            "odd_dens": o_t / L_r3,
            "o_L": o_t,
            "Z_L": z_L,
            "Z_per_odd_mid": z_per_odd_mid,
            "Z_per_odd_L": z_per_odd_L,
            "Z_per_supply_L": z_per_step_L,
            "extra_match_L": extra_match_L,
            "R_post": rf_post,
            "p_post": bp_post,
        })

    print(f"  R3b — Periodic 2-Adic Supply Consumption vs Transition-Zone Growth (L = {L_r3}):")
    print(f"  {'p':>2s} {'word':12s} {'o_L/L':>6s} {'o_L':>4s} {'Z(L)':>5s} {'Z/o(mid)':>8s} {'Z/o(L)':>8s} {'Z(L)/L':>7s} {'Extra@L':>7s} {'R_post':>6s}")
    for row in tz_rows:
        print(
            f"  {row['p']:2d} {row['w']:12s} {row['odd_dens']:6.4f} {row['o_L']:4d} "
            f"{row['Z_L']:5d} {row['Z_per_odd_mid']:8.4f} {row['Z_per_odd_L']:8.4f} "
            f"{row['Z_per_supply_L']:7.4f} {row['extra_match_L']:7d} {row['R_post']:6d}"
        )

    # Also verify exact two-zone planted seed consumption law:
    # x = 2^{L1 + L2} - 2^{L1} + r_low (L1=100, L2=300, L=400):
    # Intact upper all-1s width at step t <= L1 is L2 - o_t * log2(3) + O(1)
    L1, L2 = 100, 300
    L_tot = L1 + L2
    r_low = (1 << 99) + 123456789012345678901234567891
    assert r_low < (1 << L1) and (r_low & 1) == 1
    x_two = (1 << L_tot) - (1 << L1) + r_low
    cur = x_two
    o_t = 0
    two_zone_checks = []
    for t in range(1, L_tot + 1):
        if cur & 1:
            cur = (3 * cur + 1) >> 1
            o_t += 1
        else:
            cur >>= 1
        if t in (50, 100, 150, 200, 300, 400):
            # Measure longest contiguous block of 1s inside bits [0, L_tot - t)
            rem = L_tot - t
            if rem > 0:
                lower = cur & ((1 << rem) - 1)
                # Count trailing 1s of (lower >> shift) or longest 1-run in lower
                s_low = bits_to_binstr(lower, rem)
                max_ones = max((len(seg) for seg in s_low.split("0")), default=0)
            else:
                max_ones = 0
            pred_intact = max(0.0, L2 - o_t * LOG2_3)
            two_zone_checks.append((t, o_t, rem, max_ones, pred_intact))
    print("  R3b — Two-zone planted seed x = 2^400 - 2^100 + r_low (L1=100, L2=300):")
    for t, ot, rem, m1, pred in two_zone_checks:
        print(f"    t={t:3d}, o_t={ot:3d}, L-t={rem:3d}: empirical intact 1-run = {m1:3d}, theory max(0, L2 - o_t*log2(3)) = {pred:6.1f}")

    return {
        "N_lte": N_lte,
        "exact_hits_pow2": exact_hits_pow2,
        "mean_v2_c1r1": sum_v2_c1r1 / N_lte,
        "total_pairs_checked": total_pairs_checked,
        "N_sweep": N_sweep,
        "bound_sweep": bound_sweep,
        "max_first_best_adv": max_first_best_adv,
        "max_second_best": max_second_best,
        "violations_second_best": violations_second_best,
        "tz_rows": tz_rows,
        "two_zone_checks": two_zone_checks,
    }


def main() -> None:
    t0 = time.perf_counter()
    cycles = build_rising_rational_cycles(12)
    print(f"Wave 52 Track 2 — Gate-0 Seal of M6 (built {len(cycles)} rising rational 3n+1 cycles, p <= 12)")

    run_self_checks(cycles)
    r12 = run_probes_r1_and_r2(cycles)
    r3 = run_probe_r3(cycles)

    elapsed = time.perf_counter() - t0
    print("\n=== FINAL VERDICT ===")
    print(f"  Total structured 3n+1 algebraic seeds tested (Rank <= 2, 3, 4; L = 64..512): {r12['total_structured_seeds']}")
    print(f"  Max rising periodic run past Pass 1 (R_full): {r12['max_structured_R_full']}  (witness: {r12['max_structured_witness']})")
    print(f"  Max extended run (R_ext):                     {r12['max_structured_R_ext']}")
    print(f"  Alarm hits (R >= 40 past Pass 1):             {r12['alarm_hits_40']} / {r12['total_structured_seeds']}")
    print(f"  Probe R3 LTE second-best violations:          {r3['violations_second_best']} / {r3['total_pairs_checked']}")
    verdict = "SEAL M6 (RECOMMENDED TEST 43 — ZERO ANOMALIES)" if r12["alarm_hits_40"] == 0 else "ANOMALY DETECTED"
    print(f"  VERDICT: {verdict}")
    print(f"  Elapsed wall time: {elapsed:.2f}s")
    assert r12["alarm_hits_40"] == 0, "Alarm threshold R >= 40 triggered!"


if __name__ == "__main__":
    main()
