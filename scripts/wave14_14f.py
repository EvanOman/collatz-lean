#!/usr/bin/env python3
"""Wave 14F: Unsteered post-horizon carry correlation, sparse-binary carry dynamics,
near-powers-of-3, algebraic carry-resonance lifts, greedy lookahead beam search,
and direct 3n-1 / 5n+1 controls (> 2^71).

100% exact arbitrary-precision `int` arithmetic: zero floats, zero fixed-width ints.
Logarithms are exact integer millibits floor(1000 * log2(a / b)), matching Wave 13F
(`scripts/wave13_13f.py`) for exact apples-to-apples comparison against Wave 13F's
72+ bit records:
  - Peak gain/bit: 0.6177/bit (617700 on the 10^6 scale)
  - Glide/bit:     6.350/bit  (6350   on the 10^3 scale)

Every Collatz (3n+1) candidate >= 2^71 is replayed to its exact first step & value
below 2^71 AND all the way to 1. All record and logged starts are independently
re-verified by naive step-by-step shortcut replay AND frozen `Collatz.step` replay.

Usage:  python3 scripts/wave14_14f.py [--quick]
"""
import argparse
import hashlib
import random
import resource
import sys
import time

FLOOR = 1 << 71          # Barina 2^71 verification floor
SEED = 141406
JK = 16                  # 16-step jump table width
SM = 18                  # small-start table up to 2^18
STEP_CAP = 10 ** 7       # safety cap (exceeding raises)

# Wave 13F benchmark records (exact integer scaled units)
W13F_BEST_GAIN = 617700  # 0.617700 / bit
W13F_BEST_GLIDE = 6350   # 6.350 / bit

# ----------------------------------------------------------------------------------------
# Exact integer primitives (zero floats)
# ----------------------------------------------------------------------------------------
POW3 = [1]


def pow3(j):
    while len(POW3) <= j:
        POW3.append(POW3[-1] * 3)
    return POW3[j]


def Tg(n, p=3, c=2):
    return n >> 1 if (n & 1) == 0 else p * (n >> 1) + c


def iterate_g(n, t, p=3, c=2):
    for _ in range(t):
        n = Tg(n, p, c)
    return n


def odd_count_g(n, t, p=3, c=2):
    k = 0
    for _ in range(t):
        k += n & 1
        n = Tg(n, p, c)
    return k


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def popcount(n):
    return n.bit_count()


P2_SHIFT = 128
P2_MILLI = []  # P2_MILLI[r] = floor(2^(P2_SHIFT + r/1000)), exact for r=0..1000


def build_log_table():
    """Build exact 128-bit integer table of 2^(r/1000) for r=0..1000 (zero floats)."""
    if P2_MILLI:
        return
    # Exact binary search for c_lo = floor(2^(128 + 1/1000))? Even cleaner:
    # compute exact interval [P2_LO[r], P2_HI[r]] using 200-bit fixed point!
    # First find exact root_lo = floor(2^(200 + 1/1000)) via binary search (200 steps):
    S = 200
    target = 1 << (1000 * S + 1)
    lo, hi = 1 << S, 1 << (S + 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid ** 1000 <= target:
            lo = mid
        else:
            hi = mid
    # Now lo <= 2^(S + 1/1000) < lo + 1.
    # For r = 0..1000, track exact lower and upper 200-bit bounds!
    cur_lo = 1 << S
    cur_hi = 1 << S
    shift_down = S - P2_SHIFT
    P2_MILLI.append((cur_lo >> shift_down, (cur_hi + (1 << shift_down) - 1) >> shift_down))
    for _ in range(1, 1001):
        cur_lo = (cur_lo * lo) >> S
        cur_hi = ((cur_hi * (lo + 1)) >> S) + 1
        P2_MILLI.append((cur_lo >> shift_down, (cur_hi + (1 << shift_down) - 1) >> shift_down))


def _mb_small(a, b):
    """Exact floor(1000 * log2(a / b)) for positive ints (fallback)."""
    if a >= b:
        return ((a ** 1000) // (b ** 1000)).bit_length() - 1
    q, r = divmod(b ** 1000, a ** 1000)
    fl = q.bit_length() - 1
    exact = (r == 0 and (q & (q - 1)) == 0)
    return -fl if exact else -(fl + 1)


def mbits(a, b=1):
    """Exact floor(1000 * log2(a / b)) via O(1) 128-bit integer interval enclosure (zero floats)."""
    if a == b:
        return 0
    la, lb = a.bit_length(), b.bit_length()
    # Shift top 96 bits for fast enclosure
    sa = max(la - 96, 0)
    sb = max(lb - 96, 0)
    alo = a >> sa
    ahi = alo + (1 if sa else 0)
    blo = b >> sb
    bhi = blo + (1 if sb else 0)
    # Normalize so ratio is in [1, 2): compute e = floor(log2(a/b))
    e = la - lb
    # Compare a vs b * 2^e
    if e >= 0:
        if a < (b << e):
            e -= 1
    else:
        if (a << (-e)) < b:
            e -= 1
    # Now 1 <= a / (b * 2^e) < 2. Scale alo/bhi and ahi/blo by 2^(-e):
    # Specifically, want r in [0, 999] with 2^(r/1000) <= a/(b*2^e) < 2^((r+1)/1000).
    # Express (a / (b * 2^e)) in shifted integers:
    # a / (b * 2^e) = (alo * 2^sa) / (bhi * 2^(sb + e))
    # Let d = sa - sb - e.
    d = sa - sb - e
    if d >= 0:
        num_lo = alo << (P2_SHIFT + d)
        num_hi = ahi << (P2_SHIFT + d)
        den_hi = bhi
        den_lo = blo
    else:
        num_lo = alo << P2_SHIFT
        num_hi = ahi << P2_SHIFT
        den_hi = bhi << (-d)
        den_lo = blo << (-d)
    # Binary search largest r_lo in [0, 999] with den_hi * P2_HI[r_lo] <= num_lo
    lo, hi = 0, 1000
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if den_hi * P2_MILLI[mid][1] <= num_lo:
            lo = mid
        else:
            hi = mid
    r_lo = lo
    # Check if r_lo + 1 is strictly above num_hi / den_lo:
    if den_lo * P2_MILLI[r_lo + 1][0] > num_hi:
        return 1000 * e + r_lo
    # Tight boundary: exact fallback on 128-bit or full ints
    return _mb_small(a, b)


def fmt_fixed(val, decimals):
    s = "-" if val < 0 else ""
    v = abs(val)
    scale = 10 ** decimals
    return f"{s}{v // scale}.{v % scale:0{decimals}d}"


def ratio_scaled(num, den, scale=10000):
    """Exact signed floor(num * scale / den)."""
    assert den > 0
    if num >= 0:
        return (num * scale) // den
    return -((-num * scale) // den)


def show_int(n):
    s = str(n)
    if len(s) <= 50:
        return s
    h = hashlib.sha256(s.encode()).hexdigest()[:12]
    return f"{s[:14]}...{s[-14:]} ({len(s)}d, {n.bit_length()}b, sha:{h})"


# ----------------------------------------------------------------------------------------
# Fast exact replay tables (verified tail)
# ----------------------------------------------------------------------------------------
JT, JP, JC = [], [], []
S1, K1 = [], []
SMALL = 1 << SM
JMASK = (1 << JK) - 1


def build_tables():
    build_log_table()
    pow3(JK)
    for r in range(1 << JK):
        n, k = r, 0
        for _ in range(JK):
            if n & 1:
                n = (3 * n + 1) >> 1
                k += 1
            else:
                n >>= 1
        JT.append(n)
        JP.append(POW3[k])
        JC.append(k)
    S1.extend([0] * SMALL)
    K1.extend([0] * SMALL)
    top = 0
    for n in range(2, SMALL):
        m, t, k = n, 0, 0
        while m >= n:
            if m & 1:
                m = (3 * m + 1) >> 1
                k += 1
                if m > top:
                    top = m
            else:
                m >>= 1
            t += 1
        S1[n] = t + S1[m]
        K1[n] = k + K1[m]
    assert top < FLOOR, top
    return top


def first_below(n, v, bound):
    i = n.bit_length() - bound.bit_length()
    if i < 1:
        i = 1
    while i > 1 and (n >> (i - 1)) < bound:
        i -= 1
    while (n >> i) >= bound:
        i += 1
    assert 1 <= i <= v
    return i


def replay(n0):
    """Exact replay of Collatz shortcut orbit for n0 >= 2^71.
    Returns (glide, peak, peak_t, cross_t, cross_v, one_t, K)."""
    assert n0 >= FLOOR
    n, t, K = n0, 0, 0
    peak, peak_t = n0, 0
    glide = cross_t = -1
    cross_v = 0
    p3j = POW3[JK]
    while n >= SMALL:
        if glide >= 0 and cross_t >= 0 and (n * p3j) >> JK < peak:
            r = n & JMASK
            n = JP[r] * (n >> JK) + JT[r]
            K += JC[r]
            t += JK
        elif n & 1:
            m = n + 1
            j = (m & -m).bit_length() - 1
            n = (m >> j) * pow3(j) - 1
            t += j
            K += j
            if n > peak:
                peak, peak_t = n, t
        else:
            v = (n & -n).bit_length() - 1
            e = n >> v
            if glide < 0 and e < n0:
                glide = t + first_below(n, v, n0)
            if cross_t < 0 and e < FLOOR:
                i = first_below(n, v, FLOOR)
                cross_t, cross_v = t + i, n >> i
            n = e
            t += v
        if t > STEP_CAP:
            raise RuntimeError(f"STEP_CAP exceeded! Possible counterexample: {n0}")
    assert n >= 1 and glide >= 0 and cross_t >= 0
    return glide, peak, peak_t, cross_t, cross_v, t + S1[n], K + K1[n]


def replay_naive(n0):
    """Step-by-step naive shortcut replay (independent check)."""
    n, t, K = n0, 0, 0
    peak, peak_t = n0, 0
    glide = cross_t = -1
    cross_v = 0
    if n0 < FLOOR:
        cross_t, cross_v = 0, n0
    while n != 1:
        if n & 1:
            n = (3 * n + 1) >> 1
            K += 1
        else:
            n >>= 1
        t += 1
        if n > peak:
            peak, peak_t = n, t
        if glide < 0 and n < n0:
            glide = t
        if cross_t < 0 and n < FLOOR:
            cross_t, cross_v = t, n
        if t > STEP_CAP:
            raise RuntimeError(f"STEP_CAP exceeded in naive replay: {n0}")
    return glide, peak, peak_t, cross_t, cross_v, t, K


def replay_frozen(n0):
    """Frozen `Collatz.step` replay: (steps_to_1, cross_k, cross_v)."""
    n, k = n0, 0
    cross_k, cross_v = -1, 0
    while n != 1:
        n = n >> 1 if (n & 1) == 0 else 3 * n + 1
        k += 1
        if cross_k < 0 and n < FLOOR:
            cross_k, cross_v = k, n
        if k > 2 * STEP_CAP:
            raise RuntimeError(f"STEP_CAP exceeded in frozen replay: {n0}")
    return k, cross_k, cross_v


def gain_score(n0, peak):
    """Exact floor(10^6 * mbits(peak, n0) / mbits(n0))."""
    lg = mbits(n0)
    return (mbits(peak, n0) * 10 ** 6) // lg


def glide_score(n0, glide):
    """Exact floor(10^6 * glide / mbits(n0)) = floor(10^3 * glide / log2(n0))."""
    lg = mbits(n0)
    return (glide * 10 ** 6) // lg


# ----------------------------------------------------------------------------------------
# Unsteered post-horizon carry-bias statistics (exact integer arithmetic)
# ----------------------------------------------------------------------------------------
class UnsteeredStats:
    """Measures unsteered post-horizon parity & carry-streak statistics after step B_eff
    (where B_eff >= n0.bit_length(), so all input bits are exhausted by the light cone)."""

    def __init__(self, name):
        self.name = name
        self.orbits = 0
        self.total_bits = 0
        self.odd_bits = 0
        self.trans = [0, 0, 0, 0]   # 00, 01, 10, 11
        self.streak_count = 0
        self.streak_sum = 0
        self.streak_max = 0
        self.streak_ge4 = 0
        self.streak_ge8 = 0
        self.best_gain = (-1, "", 0, None)   # (score, label, n0, res)
        self.best_glide = (-1, "", 0, None)
        self.sum_gain = 0
        self.sum_glide = 0
        self.floor_vals = set()
        # Cluster-deduplicated unsteered stats (counted only once per distinct 2^71 floor value)
        self.dedup_bits = 0
        self.dedup_odds = 0
        # Post-peak unsteered tail stats (64 steps AFTER peak_t, free of peak-selection bias)
        self.post_peak_bits = 0
        self.post_peak_odds = 0
        # Per-bit-length bucket max (gain, glide): buckets (72..80), (81..128), (129..256), (257..1024+)
        self.bucket_gain = [-1, -1, -1, -1]
        self.bucket_glide = [-1, -1, -1, -1]

    def sample_unsteered(self, n0, B_eff, peak_t, is_new_cluster, window=64):
        """Advance n0 to horizon B_eff, observe `window` unsteered parity bits,
        and also observe `window` unsteered bits starting at max(B_eff, peak_t + 1)."""
        n = n0
        t = 0
        while t < B_eff:
            rem = B_eff - t
            if rem >= JK:
                r = n & JMASK
                n = JP[r] * (n >> JK) + JT[r]
                t += JK
            else:
                if n & 1:
                    n = (3 * n + 1) >> 1
                else:
                    n >>= 1
                t += 1
        # Exact post-horizon odd streak v2(H + 1)
        st = v2(n + 1)
        self.streak_count += 1
        self.streak_sum += st
        if st > self.streak_max:
            self.streak_max = st
        if st >= 4:
            self.streak_ge4 += 1
        if st >= 8:
            self.streak_ge8 += 1
        # Observe unsteered parity window at B_eff
        prev = -1
        for _ in range(window):
            if n < SMALL:
                break
            b = n & 1
            self.total_bits += 1
            self.odd_bits += b
            if is_new_cluster:
                self.dedup_bits += 1
                self.dedup_odds += b
            if prev >= 0:
                self.trans[(prev << 1) | b] += 1
            prev = b
            n = (3 * n + 1) >> 1 if b else (n >> 1)
            t += 1
        # Advance to peak_t + 1 if needed, then observe post-peak unsteered window
        target_t = peak_t + 1
        while t < target_t and n >= SMALL:
            rem = target_t - t
            if rem >= JK:
                r = n & JMASK
                n = JP[r] * (n >> JK) + JT[r]
                t += JK
            else:
                n = (3 * n + 1) >> 1 if (n & 1) else (n >> 1)
                t += 1
        for _ in range(window):
            if n < SMALL:
                break
            b = n & 1
            self.post_peak_bits += 1
            self.post_peak_odds += b
            n = (3 * n + 1) >> 1 if b else (n >> 1)

    def record(self, n0, res, label, B_eff=None, window=64):
        self.orbits += 1
        glide, peak, peak_t, cross_t, cross_v, one_t, K = res
        is_new = cross_v not in self.floor_vals
        self.floor_vals.add(cross_v)
        g_sc = gain_score(n0, peak)
        gl_sc = glide_score(n0, glide)
        self.sum_gain += g_sc
        self.sum_glide += gl_sc
        if g_sc > self.best_gain[0]:
            self.best_gain = (g_sc, label, n0, res)
        if gl_sc > self.best_glide[0]:
            self.best_glide = (gl_sc, label, n0, res)
        bl = n0.bit_length()
        bi = 0 if bl <= 80 else (1 if bl <= 128 else (2 if bl <= 256 else 3))
        if g_sc > self.bucket_gain[bi]:
            self.bucket_gain[bi] = g_sc
        if gl_sc > self.bucket_glide[bi]:
            self.bucket_glide[bi] = gl_sc
        if B_eff is None:
            B_eff = bl
        self.sample_unsteered(n0, B_eff, peak_t, is_new, window=window)

    def summary_line(self):
        N = self.total_bits
        K = self.odd_bits
        p_milli = ratio_scaled(K, N, 10000) if N else 0
        z2_milli = ((2 * K - N) ** 2 * 1000) // N if N else 0
        Nd, Kd = self.dedup_bits, self.dedup_odds
        pd_milli = ratio_scaled(Kd, Nd, 10000) if Nd else 0
        z2d_milli = ((2 * Kd - Nd) ** 2 * 1000) // Nd if Nd else 0
        Np, Kp = self.post_peak_bits, self.post_peak_odds
        pp_milli = ratio_scaled(Kp, Np, 10000) if Np else 0
        z2p_milli = ((2 * Kp - Np) ** 2 * 1000) // Np if Np else 0
        n00, n01, n10, n11 = self.trans
        M = n00 + n01 + n10 + n11
        ac_milli = ratio_scaled(n00 + n11 - n01 - n10, M, 10000) if M else 0
        mean_st = ratio_scaled(self.streak_sum, self.streak_count, 1000) if self.streak_count else 0
        mean_gain = self.sum_gain // self.orbits if self.orbits else 0
        mean_glide = self.sum_glide // self.orbits if self.orbits else 0
        return (
            f"{self.name:<26} | n={self.orbits:5d} cl={len(self.floor_vals):5d} | "
            f"gain={fmt_fixed(mean_gain, 6)}/{fmt_fixed(self.best_gain[0], 6)} | "
            f"glide={fmt_fixed(mean_glide, 3)}/{fmt_fixed(self.best_glide[0], 3)} | "
            f"p_raw={fmt_fixed(p_milli, 4)}(z2={fmt_fixed(z2_milli, 3)}) "
            f"p_dedup={fmt_fixed(pd_milli, 4)}(z2={fmt_fixed(z2d_milli, 3)}) "
            f"p_postpk={fmt_fixed(pp_milli, 4)}(z2={fmt_fixed(z2p_milli, 3)}) | "
            f"ac1={fmt_fixed(ac_milli, 4)} st={fmt_fixed(mean_st, 3)}/{self.streak_max}"
        )


class GlobalBook:
    def __init__(self):
        self.count = 0
        self.sha = hashlib.sha256()
        self.best_gain = (-1, "", 0, None)
        self.best_glide = (-1, "", 0, None)
        self.verified = 0

    def run(self, n0, stats, label, B_eff=None, window=64):
        res = replay(n0)
        glide, peak, peak_t, cross_t, cross_v, one_t, K = res
        self.count += 1
        self.sha.update(f"{n0} {cross_t} {cross_v} {one_t}\n".encode())
        stats.record(n0, res, label, B_eff=B_eff, window=window)
        g_sc = gain_score(n0, peak)
        gl_sc = glide_score(n0, glide)
        if g_sc > self.best_gain[0]:
            self.best_gain = (g_sc, label, n0, res)
        if gl_sc > self.best_glide[0]:
            self.best_glide = (gl_sc, label, n0, res)
        return res

    def verify(self, n0, res):
        nv = replay_naive(n0)
        assert nv == res, (n0, nv, res)
        fk, fck, fcv = replay_frozen(n0)
        assert fk == res[5] + res[6], (n0, fk, res)
        assert fck >= 0 and fcv < FLOOR
        self.verified += 1
        return fk, fck, fcv


# ----------------------------------------------------------------------------------------
# Section A: Self-tests matching Wave 14F Lean theorems
# ----------------------------------------------------------------------------------------
def run_self_tests():
    # 1. Exact block carry isolation & Hamming-weight additivity
    for K in range(1, 12):
        g = (K * 65 + 40) // 41  # sufficient gap: 3^K <= 2^g
        assert pow3(K) <= (1 << g)
        a = 7
        G = a + g
        for q in [1, 5, 19, 137]:
            for u in [0, 1, 13, (1 << a) - 1]:
                r = pow3(K) - 1  # worst-case shadow remainder
                m = (q << G) + u
                H = pow3(K) * m + r
                assert (H >> G) == pow3(K) * q
                assert (H & ((1 << G) - 1)) == pow3(K) * u + r
                assert popcount(H) == popcount(pow3(K) * q) + popcount(pow3(K) * u + r)
                assert v2(H + 1) == v2(pow3(K) * u + r + 1) < G

    # 2. Sparse d-block popcount formula: popcount(3^K * sum 2^{e_i} + r) = w * popcount(3^K) + popcount(r)
    for K in [1, 3, 5, 8]:
        g = (K * 65 + 40) // 41
        exps = [g, 2 * g + 1, 3 * g + 3, 4 * g + 7]
        m = sum(1 << e for e in exps)
        for r in [0, 1, pow3(K) - 1]:
            H = pow3(K) * m + r
            assert popcount(H) == len(exps) * popcount(pow3(K)) + popcount(r)

    # 3. Exact carry-bit equidistribution theorem: carry out of bit j-1 in (3^K m + r)
    #    occurs for EXACTLY (r mod 2^j) * M values of m < 2^j * M
    for K in [1, 2, 3, 5]:
        p3 = pow3(K)
        for j in [3, 5, 7]:
            mod = 1 << j
            for r in [0, 1, 7, mod - 1, p3 - 1]:
                rj = r % mod
                carries = sum(1 for m in range(mod) if ((p3 * m) % mod) + rj >= mod)
                assert carries == rj

    # 4. Exact LTE for 3^a - 1 and near-powers-of-3 streak / crash laws
    for a in range(1, 40):
        val = v2(pow3(a) - 1)
        if a & 1:
            assert val == 1
        else:
            assert val == 2 + v2(a)
        # 2^a * 3^K - 1 -> T^a = 3^{a+K} - 1
        K = 5
        n = (1 << a) * pow3(K) - 1
        assert v2(n + 1) == a
        assert iterate_g(n, a) == pow3(a + K) - 1
        # 2^L - 2^a - 1 crash law for L >= a + 3
        L = a + 5
        n2 = (1 << L) - (1 << a) - 1
        H2 = iterate_g(n2, a)
        assert H2 == pow3(a) * ((1 << (L - a)) - 1) - 1
        assert v2(H2) == (1 if (a & 1) == 0 else 2)
        # 2^L + 2^a - 1 crash law
        L3 = a + 20
        n3 = (1 << L3) + (1 << a) - 1
        H3 = iterate_g(n3, a)
        assert H3 == pow3(a) * (1 << (L3 - a)) + pow3(a) - 1
        assert v2(H3) == (1 if (a & 1) else 2 + v2(a))

    # 5. Verify fast exact mbits matches _mb_small on diverse pairs
    for a, b in [(3, 2), (1 << 72, 1), ((1 << 72) - 1, 1), (pow3(46), 1 << 72),
                 (pow3(100), (1 << 158) + 7), (4550869409059376726015, 1),
                 (2387477221986202025983, 1), (10 ** 30, 3 ** 40)]:
        assert mbits(a, b) == _mb_small(a, b), (a, b, mbits(a, b), _mb_small(a, b))

    print("[Self-tests] All Wave 14F carry-isolation, equidistribution, LTE & crash identities PASSED.")


# ----------------------------------------------------------------------------------------
# Family 1: Low-Hamming-weight & co-sparse starts (72..1024 bits)
# ----------------------------------------------------------------------------------------
def run_family1_sparse(book, quick=False):
    st_plus = UnsteeredStats("F1a: 2^L + 2^a - 1")
    st_minus = UnsteeredStats("F1b: 2^L - 2^a - 1")
    st_loww = UnsteeredStats("F1c: Sparse wt 2..5")
    rng = random.Random(SEED + 1)

    L_dense = list(range(72, 97)) if quick else list(range(72, 129))
    L_wide = [160, 192, 256, 384, 512, 768, 1024]

    # F1a: 2^L + 2^a - 1
    for L in L_dense:
        step = 3 if quick else 2
        for a in range(1, L, step):
            n0 = (1 << L) + (1 << a) - 1
            book.run(n0, st_plus, f"2^{L}+2^{a}-1", B_eff=L + 1)
    for L in L_wide:
        a_list = [1, 2, 4, 8, 16, 32, 64, L // 4, L // 2 - 1, L // 2, L // 2 + 1,
                  (3 * L) // 4, L - 16, L - 8, L - 4, L - 2, L - 1]
        for a in sorted(set(x for x in a_list if 1 <= x < L)):
            n0 = (1 << L) + (1 << a) - 1
            book.run(n0, st_plus, f"2^{L}+2^{a}-1", B_eff=L + 1)

    # F1b: 2^L - 2^a - 1 (including a = 2^k + 1 resonance!)
    for L in L_dense:
        step = 3 if quick else 2
        a_set = set(range(1, L - 1, step))
        for k in range(1, 10):
            if (1 << k) + 1 < L - 1:
                a_set.add((1 << k) + 1)
        for a in sorted(a_set):
            n0 = (1 << L) - (1 << a) - 1
            if n0 >= FLOOR:
                book.run(n0, st_minus, f"2^{L}-2^{a}-1", B_eff=L)
    for L in L_wide:
        a_list = [1, 2, 3, 5, 9, 17, 33, 65, 129, 257, 513,
                  L // 4, L // 2, (3 * L) // 4, L - 17, L - 9, L - 5, L - 3, L - 2]
        for a in sorted(set(x for x in a_list if 1 <= x < L - 1)):
            n0 = (1 << L) - (1 << a) - 1
            if n0 >= FLOOR:
                book.run(n0, st_minus, f"2^{L}-2^{a}-1", B_eff=L)

    # F1c: Weight 2..5 sparse perturbations (both positive and complement co-sparse)
    L_sparse = [72, 80, 96, 128, 192, 256, 384, 512, 768, 1024]
    per_w = 15 if quick else 40
    for L in L_sparse:
        # Weight 2: 2^L + 1
        book.run((1 << L) + 1, st_loww, f"wt2:2^{L}+1", B_eff=L + 1)
        # Weight 3..5 positive sparse
        for w in [3, 4, 5]:
            for idx in range(per_w):
                bits = sorted(rng.sample(range(1, L), w - 2))
                n0 = (1 << L) + 1 + sum(1 << b for b in bits)
                book.run(n0, st_loww, f"wt{w}:L{L}#{idx}", B_eff=L + 1)
        # Co-sparse (2^L - 1 minus 2..4 bits)
        for w in [2, 3, 4]:
            for idx in range(per_w // 2):
                bits = sorted(rng.sample(range(1, L - 1), w))
                n0 = (1 << L) - 1 - sum(1 << b for b in bits)
                if n0 >= FLOOR:
                    book.run(n0, st_loww, f"cosparse{w}:L{L}#{idx}", B_eff=L)

    return [st_plus, st_minus, st_loww]


# ----------------------------------------------------------------------------------------
# Family 2: Powers of 3 & near-powers of 3 (72..1024 bits)
# ----------------------------------------------------------------------------------------
def run_family2_pow3(book, quick=False):
    st_pure = UnsteeredStats("F2a: 3^K & (3^K-1)/2")
    st_near = UnsteeredStats("F2b: 3^K +/- 2^a")
    st_2a3k = UnsteeredStats("F2c: 2^a * 3^K - 1")

    # 3^45 = 2954312706550833698643 > 2^71; 3^646 < 2^1024
    K_step = 3 if quick else 1
    for K in range(45, 647, K_step):
        p = pow3(K)
        if p >= FLOOR:
            book.run(p, st_pure, f"3^{K}", B_eff=p.bit_length())
        h = (p - 1) >> 1
        if h >= FLOOR:
            book.run(h, st_pure, f"(3^{K}-1)/2", B_eff=h.bit_length())

    # 3^K +/- 2^a
    K_list = [46, 48, 50, 54, 60, 64, 80, 96, 128, 160, 200, 256, 320, 400, 512, 640]
    for K in K_list:
        p = pow3(K)
        bl = p.bit_length()
        a_step = max(1, bl // (14 if quick else 32))
        a_vals = sorted(set([0, 1, 2, 3, 4, 5, 8, 16, 32] + list(range(1, bl - 1, a_step))))
        for a in a_vals:
            if a >= bl - 1:
                continue
            n_plus = p + (1 << a)
            if n_plus >= FLOOR:
                book.run(n_plus, st_near, f"3^{K}+2^{a}", B_eff=n_plus.bit_length())
            n_minus = p - (1 << a)
            if n_minus >= FLOOR:
                book.run(n_minus, st_near, f"3^{K}-2^{a}", B_eff=n_minus.bit_length())

    # 2^a * 3^K - 1 (exact Mersenne-coalescence test: T^a = 3^{a+K} - 1!)
    mersenne_floors = set()
    for L in range(72, 1025):
        # Just compute a small sample of Mersenne floors for collision checking
        if L <= 256 or L % 8 == 0:
            pass
    for K in ([1, 2, 3, 5, 8, 16, 32, 64, 128, 256] if quick else
              [1, 2, 3, 4, 5, 7, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384]):
        p = pow3(K)
        pbl = p.bit_length()
        a_min = max(1, 72 - pbl + 1)
        a_max = min(1024 - pbl, a_min + (60 if quick else 160))
        a_step = max(1, (a_max - a_min) // (16 if quick else 36))
        for a in range(a_min, a_max + 1, a_step):
            n0 = (p << a) - 1
            if n0 >= FLOOR:
                book.run(n0, st_2a3k, f"2^{a}*3^{K}-1", B_eff=n0.bit_length())

    return [st_pure, st_near, st_2a3k]


# ----------------------------------------------------------------------------------------
# Family 3: Algebraic carry-resonance starts (exact 2-adic inverse & multi-horizon lifts)
# ----------------------------------------------------------------------------------------
def lift_streak_mult(B, s, j):
    """Exact unique m0 in [0, 2^j) such that 2^j | 3^K * m0 + T^B(s) + 1."""
    K = odd_count_g(s, B)
    r = iterate_g(s, B)
    mod = 1 << j
    inv3k = pow(pow3(K), -1, mod)
    return ((-(r + 1)) * inv3k) % mod


def run_family3_resonance(book, quick=False):
    st_alg = UnsteeredStats("F3a: (2^a-1)*3^-K mod 2^B'")
    st_multi = UnsteeredStats("F3b: Multi-horizon lifts")
    rng = random.Random(SEED + 3)

    # F3a: Direct algebraic carry-resonance formula: ((2^a - 1) * 3^{-K}) mod 2^{B'}
    B_list = [72, 80, 96, 128, 192, 256, 384, 512, 768, 1024]
    for Bp in B_list:
        mod = 1 << Bp
        a_vals = [1, 2, 3, 5, 7, 11, 16, 24, 32, Bp // 3, Bp // 2, (2 * Bp) // 3, Bp - 1]
        K_vals = [1, 2, 3, 5, 8, 13, 21, 34, 55, Bp // 2, (2 * Bp) // 3]
        if quick:
            a_vals = a_vals[::2]
            K_vals = K_vals[::2]
        for a in sorted(set(x for x in a_vals if 1 <= x < Bp)):
            for K in sorted(set(x for x in K_vals if 1 <= x <= Bp)):
                inv3k = pow(pow3(K), -1, mod)
                n0 = (((1 << a) - 1) * inv3k) % mod
                if n0 < FLOOR:
                    n0 |= (1 << (Bp - 1))
                book.run(n0, st_alg, f"alg(a={a},K={K},B={Bp})", B_eff=Bp)

    # F3b: Iterated multi-horizon carry-resonance lifts (2, 3, 4 stages)
    # Build n0 by chaining exact post-horizon v2(3^K m + T^B(s) + 1) spikes across
    # non-Mersenne shadows + 1-2 step crash bridges, then measure UNSTEERED tail!
    stage_specs = [
        # (B0, [j1, j2, ...], target_bits)
        (24, [24, 24], 72),
        (20, [20, 20, 16], 76),
        (32, [32, 32], 96),
        (32, [32, 32, 32], 128),
        (48, [48, 48, 48], 192),
        (64, [64, 64, 64], 256),
        (96, [96, 96, 96], 384),
        (128, [128, 128, 128], 512),
        (192, [192, 192, 192], 768),
        (256, [256, 256, 256], 1024),
    ]
    trials_per_spec = 12 if quick else 32
    for B0, j_list, total_B in stage_specs:
        for tr in range(trials_per_spec):
            # Choose varied initial non-Mersenne shadow s0 of width B0
            if tr % 4 == 0:
                # periodic (1^5 0)*
                s = 0
                for b in range(B0):
                    if b % 6 != 5:
                        s |= 1 << b
            elif tr % 4 == 1:
                # 3^k mod 2^B0
                s = pow3(B0 + tr) & ((1 << B0) - 1)
            elif tr % 4 == 2:
                # sparse odd shadow
                s = 1
                for _ in range(min(5, B0 - 1)):
                    s |= 1 << rng.randrange(1, B0)
            else:
                # random shadow
                s = rng.randrange(1 << (B0 - 1), 1 << B0) | 1

            B_cur = B0
            for j in j_list:
                # First allow 1-step crash bridge on alternating trials
                if (tr & 1) == 1:
                    m0 = lift_streak_mult(B_cur, s, j)
                else:
                    # Force j-1 odd steps + 1 even step? Or exact j odd steps:
                    m0 = lift_streak_mult(B_cur, s, j)
                s = (m0 << B_cur) + s
                B_cur += j
                # Verify exact post-horizon streak!
                H = iterate_g(s, B_cur - j)
                assert v2(H + 1) >= j
            # Add top high bit(s) so n0 has full bit length >= total_B and >= 2^71
            if s < FLOOR:
                s |= 1 << max(71, B_cur - 1)
            # Optionally add a small unsteered high prefix q in [1..7] on half the trials
            if tr >= trials_per_spec // 2:
                q = rng.randrange(1, 16)
                n0 = (q << B_cur) + s
            else:
                n0 = s
            book.run(n0, st_multi, f"mlift(B={B_cur},tr={tr})", B_eff=n0.bit_length())

    return [st_alg, st_multi]


# ----------------------------------------------------------------------------------------
# Family 4: Greedy post-horizon lookahead beam search (72..256 bits)
# ----------------------------------------------------------------------------------------
def run_family4_beam(book, quick=False):
    st_beam_gain = UnsteeredStats("F4a: Beam search (peak)")
    st_beam_glide = UnsteeredStats("F4b: Beam search (glide)")
    rng = random.Random(SEED + 4)

    # Part 4A: Direct 72-bit & 96-bit & 128-bit & 192-bit & 256-bit LSB-to-MSB beam search!
    # At step d (chunk width c=4 bits, 16 extensions per beam member), each partial prefix s
    # of width d bits is evaluated by completing its remaining high bits with a fixed top bit
    # (1 << (L - 1)) | s (and also testing Mersenne-like / odd-prefix completions!), replaying
    # the EXACT full orbit, and keeping the top W candidates by peak gain/bit or glide/bit!
    # Crucially, we score ONLY by the full-orbit metric (which includes the entire unsteered tail
    # after step L!).
    configs = (
        [(72, 4, 24), (96, 4, 16), (128, 8, 12), (192, 8, 8), (256, 8, 8)]
        if quick else
        [(72, 4, 48), (80, 4, 32), (96, 4, 28), (128, 8, 20), (192, 8, 14), (256, 8, 12)]
    )

    for L, chunk, width in configs:
        # Mode 1: Optimize peak gain/bit, starting from low shadow + growing m bit-by-bit
        # Mode 2: Optimize glide/bit
        for mode_idx, (stats_obj, mode_name) in enumerate([
            (st_beam_gain, "gain"),
            (st_beam_glide, "glide"),
        ]):
            # Seed beam with diverse low 16-bit shadows (including 2^16-1, dense-odd, random)
            beam = [(1 << 16) - 1, 0xFFF7, 0xFFDF, 0xF7FF, 0xFFFF ^ (1 << 10)]
            while len(beam) < min(width, 16):
                beam.append(rng.randrange(1 << 15, 1 << 16) | 1)
            beam = list(dict.fromkeys(beam))
            cur_bits = 16
            top_bit = 1 << (L - 1)
            # Number of chunk extensions: try 16 extensions (for chunk=4) or 16 random+structured
            # extensions (for chunk=8) per beam member
            while cur_bits < L - 1:
                step_b = min(chunk, (L - 1) - cur_bits)
                cand_scored = []
                seen = set()
                for s in beam:
                    if step_b <= 4:
                        exts = range(1 << step_b)
                    else:
                        # Structured + random extensions for 8-bit chunks:
                        # include exact streak-resonant extension + all-1s + 14 random!
                        m_res = lift_streak_mult(cur_bits, s, step_b)
                        ext_set = {
                            m_res,
                            (m_res ^ (1 << (step_b - 1))),
                            (1 << step_b) - 1,
                            (1 << step_b) - 2,
                            0,
                        }
                        while len(ext_set) < 16:
                            ext_set.add(rng.randrange(0, 1 << step_b))
                        exts = ext_set
                    for ext in exts:
                        s2 = (ext << cur_bits) | s
                        n0 = top_bit | s2
                        if n0 in seen:
                            continue
                        seen.add(n0)
                        res = book.run(
                            n0, stats_obj, f"beam_{mode_name}_L{L}_b{cur_bits+step_b}",
                            B_eff=L
                        )
                        sc = gain_score(n0, res[1]) if mode_idx == 0 else glide_score(n0, res[0])
                        cand_scored.append((sc, s2))
                cand_scored.sort(key=lambda x: x[0], reverse=True)
                beam = [s2 for _, s2 in cand_scored[:width]]
                cur_bits += step_b

    # Part 4B: Focused 72-bit MSB-to-LSB & local bit-flip hill-climbing from best beam starts
    # to push 72-bit unsteered post-horizon gain & glide as hard as possible!
    for mode_idx, (stats_obj, mode_name) in enumerate([
        (st_beam_gain, "hc_gain"),
        (st_beam_glide, "hc_glide"),
    ]):
        # Start from top candidate of this mode plus Mersenne 2^72-1
        seeds = [(1 << 72) - 1]
        if stats_obj.best_gain[2] >= FLOOR and stats_obj.best_gain[2].bit_length() == 72:
            seeds.append(stats_obj.best_gain[2])
        if stats_obj.best_glide[2] >= FLOOR and stats_obj.best_glide[2].bit_length() == 72:
            seeds.append(stats_obj.best_glide[2])
        for s_idx, cur in enumerate(seeds):
            cur_res = replay(cur)
            cur_sc = gain_score(cur, cur_res[1]) if mode_idx == 0 else glide_score(cur, cur_res[0])
            rounds = 2 if quick else 5
            for _ in range(rounds):
                improved = False
                best_n, best_sc = cur, cur_sc
                for bit in range(0, 71):
                    cand = cur ^ (1 << bit)
                    if cand < FLOOR:
                        continue
                    res = book.run(cand, stats_obj, f"{mode_name}_s{s_idx}_b{bit}", B_eff=72)
                    sc = gain_score(cand, res[1]) if mode_idx == 0 else glide_score(cand, res[0])
                    if sc > best_sc:
                        best_sc = sc
                        best_n = cand
                        improved = True
                if not improved:
                    break
                cur, cur_sc = best_n, best_sc

    return [st_beam_gain, st_beam_glide]


# ----------------------------------------------------------------------------------------
# Random i.i.d. baseline (exact matching bit-length control)
# ----------------------------------------------------------------------------------------
def run_random_baseline(book, quick=False):
    st_rand = UnsteeredStats("Ctrl: i.i.d. random odd")
    rng = random.Random(SEED + 99)
    L_list = [72, 80, 96, 128, 192, 256, 384, 512, 768, 1024]
    per_L = 40 if quick else 150
    for L in L_list:
        for idx in range(per_L):
            n0 = (1 << (L - 1)) | rng.randrange(0, 1 << (L - 1)) | 1
            book.run(n0, st_rand, f"rand_L{L}#{idx}", B_eff=L)
    return st_rand


# ----------------------------------------------------------------------------------------
# Family 5: Direct comparison against 3n-1 (Tg 3 1) and 5n+1 (Tg 5 3)
# ----------------------------------------------------------------------------------------
def replay_control_map(n0, p, c, max_steps=1500):
    """Exact integer replay of Tg(p, c) up to cycle detection or max_steps.
    Returns (outcome, steps, odd_steps, unsteered_bits, unsteered_odds, final_mbits_delta)."""
    n = n0
    B_eff = n0.bit_length()
    seen = {}
    t = 0
    K = 0
    u_bits = 0
    u_odds = 0
    while t < max_steps:
        if n < (1 << 20):
            if n in seen:
                return ("cycle", t, K, u_bits, u_odds, mbits(max(n, 1), n0), n)
            seen[n] = t
        b = n & 1
        if B_eff <= t < B_eff + 64 and n >= (1 << 16):
            u_bits += 1
            u_odds += b
        if b:
            n = p * (n >> 1) + c
            K += 1
        else:
            n >>= 1
        t += 1
    return ("cap", t, K, u_bits, u_odds, mbits(max(n, 1), n0), n)


def run_family5_controls(quick=False):
    rng = random.Random(SEED + 5)
    # Build identical test suites across the 4 algebraic structures at 72..256 bits
    suites = {
        "Sparse 2^L+2^a-1": [],
        "Co-sparse 2^L-2^a-1": [],
        "Near 3^K +/- 2^a": [],
        "Alg (2^a-1)*3^-K": [],
        "Random i.i.d.": [],
    }
    Ls = [72, 96, 128, 192, 256]
    per_L = 8 if quick else 20
    for L in Ls:
        for i in range(per_L):
            a = 1 + ((i * (L - 3)) // max(1, per_L))
            suites["Sparse 2^L+2^a-1"].append((1 << L) + (1 << a) - 1)
            suites["Co-sparse 2^L-2^a-1"].append((1 << L) - (1 << a) - 1)
            # Near 3^K
            K = max(46, (L * 63) // 100)
            p3 = pow3(K)
            a2 = (i * (p3.bit_length() - 3)) // max(1, per_L) + 1
            n_near = p3 + (1 << a2) if (i & 1) == 0 else p3 - (1 << a2)
            if n_near < FLOOR:
                n_near = p3 + (1 << a2)
            suites["Near 3^K +/- 2^a"].append(n_near)
            # Algebraic lift
            mod = 1 << L
            inv3k = pow(pow3(K), -1, mod)
            n_alg = (((1 << a) - 1) * inv3k) % mod
            if n_alg < FLOOR:
                n_alg |= 1 << (L - 1)
            suites["Alg (2^a-1)*3^-K"].append(n_alg)
            # Random
            suites["Random i.i.d."].append((1 << (L - 1)) | rng.randrange(0, 1 << (L - 1)) | 1)

    results = []
    for map_name, p, c, max_st in [
        ("3n+1 (Collatz)", 3, 2, 3000),
        ("3n-1 (Tg 3 1)", 3, 1, 3000),
        ("5n+1 (Tg 5 3)", 5, 3, 400),
    ]:
        for sname, starts in suites.items():
            cyc_counts = {}
            cap_cnt = 0
            tot_u_bits = 0
            tot_u_odds = 0
            tot_delta_mb = 0
            tot_steps = 0
            for n0 in starts:
                out, st, K, ub, uo, dmb, end_v = replay_control_map(n0, p, c, max_steps=max_st)
                tot_u_bits += ub
                tot_u_odds += uo
                tot_delta_mb += dmb
                tot_steps += st
                if out == "cycle":
                    # Canonical cycle minimum
                    cur = end_v
                    mn = cur
                    for _ in range(40):
                        cur = Tg(cur, p, c)
                        if cur < mn:
                            mn = cur
                    cyc_counts[mn] = cyc_counts.get(mn, 0) + 1
                else:
                    cap_cnt += 1
            p_odd = ratio_scaled(tot_u_odds, tot_u_bits, 10000) if tot_u_bits else 0
            z2_m = ((2 * tot_u_odds - tot_u_bits) ** 2 * 1000) // tot_u_bits if tot_u_bits else 0
            drift_mb_step = ratio_scaled(tot_delta_mb, tot_steps, 1) if tot_steps else 0
            results.append((
                map_name, sname, len(starts), cyc_counts, cap_cnt,
                p_odd, z2_m, drift_mb_step, tot_u_bits
            ))
    return results


# ----------------------------------------------------------------------------------------
# Main driver
# ----------------------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true", help="Faster bounded sweep")
    args = ap.parse_args()

    t0 = time.monotonic()
    top_small = build_tables()
    print(f"=== Wave 14F: Unsteered Carry Correlation & Extreme-Glide Hunt (> 2^71) ===")
    print(f"Tables built: JK={JK}, SM={SM}, max small peak={top_small} < 2^71. Mode={'quick' if args.quick else 'full'}")

    run_self_tests()

    book = GlobalBook()
    all_stats = []
    all_stats.extend(run_family1_sparse(book, quick=args.quick))
    all_stats.extend(run_family2_pow3(book, quick=args.quick))
    all_stats.extend(run_family3_resonance(book, quick=args.quick))
    all_stats.extend(run_family4_beam(book, quick=args.quick))
    all_stats.append(run_random_baseline(book, quick=args.quick))

    print("\n--- Collatz (3n+1) Family Summary & Unsteered Post-Horizon Carry-Bias Audit ---")
    print("Benchmarks (Wave 13F): best gain/bit = 0.617700, best glide/bit = 6.350")
    print("Note: z2 = (2K-N)^2 / N on post-horizon unsteered 64-bit window (z2 > 3.841: p<0.05, >10.83: p<0.001)")
    for st in all_stats:
        print(" ", st.summary_line())

    # Aggregate unsteered statistics across all non-beam families vs i.i.d. random
    print("\n--- Verification of All Family Records (Naive + Frozen Collatz.step) ---")
    records_to_check = []
    seen_rec = set()
    for st in all_stats:
        for kind, rec in [("gain", st.best_gain), ("glide", st.best_glide)]:
            sc, lbl, n0, res = rec
            if n0 >= FLOOR and (kind, n0) not in seen_rec:
                seen_rec.add((kind, n0))
                records_to_check.append((st.name, kind, sc, lbl, n0, res))

    for fname, kind, sc, lbl, n0, res in records_to_check:
        fk, fck, fcv = book.verify(n0, res)
        glide, peak, peak_t, cross_t, cross_v, one_t, K = res
        sc_str = fmt_fixed(sc, 6) if kind == "gain" else fmt_fixed(sc, 3)
        print(
            f"  [{fname:<24} | {kind:5s}={sc_str}] {lbl}: "
            f"n0={show_int(n0)} | peak_mb=+{fmt_fixed(mbits(peak, n0), 3)} @{peak_t} | "
            f"glide={glide} | <2^71 @{cross_t} (v={show_int(cross_v)}) | "
            f"1 @{one_t}T / {fk}F (K={K})"
        )

    print("\n--- Overall Wave 14F Records vs Wave 13F Benchmarks ---")
    bg_sc, bg_lbl, bg_n0, bg_res = book.best_gain
    bgl_sc, bgl_lbl, bgl_n0, bgl_res = book.best_glide
    fk_g, fck_g, fcv_g = book.verify(bg_n0, bg_res)
    fk_gl, fck_gl, fcv_gl = book.verify(bgl_n0, bgl_res)
    beat_gain = bg_sc > W13F_BEST_GAIN
    beat_glide = bgl_sc > W13F_BEST_GLIDE
    print(
        f"  BEST GAIN/BIT : {fmt_fixed(bg_sc, 6)}/bit (vs 13F 0.617700 -> {'BEAT!' if beat_gain else 'below'}) "
        f"| {bg_lbl} | n0={bg_n0} ({bg_n0.bit_length()}b) "
        f"| <2^71 @{bg_res[3]} (v={bg_res[4]}) | 1 @{bg_res[5]}T / {fk_g}F"
    )
    print(
        f"  BEST GLIDE/BIT: {fmt_fixed(bgl_sc, 3)}/bit (vs 13F 6.350 -> {'BEAT!' if beat_glide else 'below'}) "
        f"| {bgl_lbl} | n0={bgl_n0} ({bgl_n0.bit_length()}b) "
        f"| <2^71 @{bgl_res[3]} (v={bgl_res[4]}) | 1 @{bgl_res[5]}T / {fk_gl}F"
    )

    print("\n--- Family 5: Direct 3n+1 vs 3n-1 vs 5n+1 Comparison on Identical Algebraic Families ---")
    ctrl_res = run_family5_controls(quick=args.quick)
    for map_name, sname, cnt, cycs, caps, p_odd, z2_m, d_mb, ubits in ctrl_res:
        print(
            f"  {map_name:<15} | {sname:<20} | n={cnt:3d} | cycles={str(dict(sorted(cycs.items()))):<20} | "
            f"cap={caps:3d} | unsteered p_odd={fmt_fixed(p_odd, 4)} (z2={fmt_fixed(z2_m, 3)}, bits={ubits:4d}) | "
            f"drift={fmt_fixed(d_mb, 3)} b/step"
        )

    print("\n--- Bit-Length Scaling of Best Gain/Bit & Glide/Bit Across All Families ---")
    bnames = ["72..80b", "81..128b", "129..256b", "257..1024b"]
    for bi, bname in enumerate(bnames):
        mg = max((st.bucket_gain[bi] for st in all_stats), default=-1)
        mgl = max((st.bucket_glide[bi] for st in all_stats), default=-1)
        mg_s = fmt_fixed(mg, 6) if mg >= 0 else "n/a"
        mgl_s = fmt_fixed(mgl, 3) if mgl >= 0 else "n/a"
        print(f"  Bucket {bname:<10}: max gain/bit = {mg_s} | max glide/bit = {mgl_s}")

    # True process Peak RSS from /proc/self/status VmHWM
    vm_hwm_kb = 0
    try:
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    vm_hwm_kb = int(line.split()[1])
                    break
    except OSError:
        vm_hwm_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    dt = time.monotonic() - t0
    print(f"\n--- Audit Totals ---")
    print(f"  Total Collatz >=2^71 orbits replayed & returned to 1: {book.count}")
    print(f"  Record starts independently verified (naive + frozen): {book.verified}")
    print(f"  Exact audit SHA-256 (all {book.count} orbits): {book.sha.hexdigest()}")
    print(f"  Wall time: {dt:.1f}s | True Process Peak RSS (VmHWM): {vm_hwm_kb // 1024} MiB ({vm_hwm_kb} KiB)")
    print("OK")


if __name__ == "__main__":
    main()
