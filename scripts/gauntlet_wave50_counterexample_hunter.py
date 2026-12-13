#!/usr/bin/env python3
"""Wave 50 Track 2 — Deep 2^{64}..2^{512} Counterexample, Extreme-Glider &
Convergent-Close Near-Cycle Hunter (Pure Stdlib Python, Exact Integer Arithmetic).

Zero Lean dependencies. Pure Python standard library, exact integer arithmetic.

Four targeted experiments:
  Hunt 1: Algebraic & structured deep seeds at L = 64, 128, 256, 512 (step cap 50*L):
          - Family A1: 2-adic truncations of D < 0 (growing / negative) rational cycles
          - Family A2: 2-adic truncations of D > 0 (positive) rational cycles
          - Family B:  Lifted Wave 46 K_{8/9} m=36 record survivor, deep K_{8/9} lifts,
                       (1,2)^m / (1,1,2)^m / (1,1,1,2)^m Syracuse lifts, Sturmian
                       log2(3) Christoffel words, lifted 3n-1 / 3n+5 cycle words
          - Family C:  c*2^L - 1 Mersenne-adjacent and c*3^M +/- 1 ternary-adjacent rays
          - Family D:  High/low popcount sparse words, Thue-Morse / Rudin-Shapiro /
                       Fibonacci words, random L-bit odd baseline, and exact uniform
                       DP-sampled admissible E_1(L) baseline
  Hunt 2: 2-adic parity-word landscape roughness diagnostic & evolutionary/beam hunter
          at L = 64, 128, 256:
          - Exact 1-step autocorrelation Corr(sigma, sigma') and height-adjusted
            Corr(sigma_res, sigma_res') under 4 mutation operators:
            (1) w-swap (01 <-> 10, fixed K), (2) w-flip (0 <-> 1, K +/- 1),
            (3) x-LSB flip (bits 1..7), (4) x-MSB flip (bit L-1)
          - Evolutionary / beam search in admissible word space A_L vs equal-budget
            random A_L, fixed-K near-1^L random sampling, and c*2^L - 1 sampling
  Hunt 3: Convergent-close (K, S) exact D factorizations, multiplicative orders
          ord_p(2), 2-stage CRT-MITM record-low b(a) hunt at (53, 84), (53, 85),
          (41, 65), partial factorizations at (94, 149) and (306, 485), plus global
          deep near-cycle minimum return distance min |C^k(x) - x| / x across all
          hunted L = 64..512 orbits
  Hunt 4: Positive control validation on 5n + 1 (exact cycle detection on small seeds
          + deep L = 64 structured/random/evolutionary escape & cycle hunt)
"""

from __future__ import annotations

import itertools
import math
import random
import statistics
import time
from collections import Counter, defaultdict

# ---------------------------------------------------------------------------
# Exact Cramér / MPT / Kontorovich-Lagarias theoretical constants
# ---------------------------------------------------------------------------

LOG2_3 = math.log2(3.0)
P_STAR = 1.0 / LOG2_3
H2_PSTAR = -(P_STAR * math.log2(P_STAR) + (1.0 - P_STAR) * math.log2(1.0 - P_STAR))
DELTA_0 = 1.0 - H2_PSTAR  # 0.0500444729...
CRAMER_SIGMA_MAX = 1.0 / DELTA_0  # 19.98222668...
DRIFT_PER_C_STEP = 0.5 * math.log2(4.0 / 3.0)  # 0.2075187496... (bits lost per C-step)
TYPICAL_TAU1_LOG2 = 1.0 / DRIFT_PER_C_STEP  # 4.818841679...


def _solve_cramer_tau1() -> tuple[float, float]:
    """Exact Cramér max S / log2(x) and S / ln(x) for compressed total stopping time."""
    lo, hi = 1e-6, 0.5
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        p = (1.0 - mid) / LOG2_3
        h2 = -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))
        if 1.0 - h2 < mid:
            hi = mid
        else:
            lo = mid
    alpha = 0.5 * (lo + hi)
    s_over_log2 = 1.0 / alpha
    return s_over_log2, s_over_log2 / math.log(2.0)


CRAMER_TAU1_LOG2, CRAMER_TAU1_LN = _solve_cramer_tau1()  # 28.888744, 41.677648
CRAMER_PEAK_EXP = 2.0  # Exact max gamma = 1 + max_p (p*log2(3)-1)/(1-H2(p)) at p = 3/4

# Wave 46 exact m = 36 K_{8/9} record survivor (n = 2*u - 5 in 3n+1)
WAVE46_U36 = 3459951241268411371519
WAVE46_N36 = 2 * WAVE46_U36 - 5  # 6,919,902,482,536,822,743,033


# ---------------------------------------------------------------------------
# Exact compressed orbit evaluator (3n+1 and general q*n + d)
# ---------------------------------------------------------------------------

def eval_orbit_naive(x0: int, cap: int, mult: int = 3, add: int = 1):
    """Reference step-by-step exact evaluator for unit-testing eval_orbit_fast."""
    x = x0
    sigma = None
    max_x = x0
    min_rel = float("inf")
    min_rel_step = 0
    for s in range(1, cap + 1):
        if x & 1:
            x = (mult * x + add) >> 1
        else:
            x >>= 1
        if x > max_x:
            max_x = x
        if sigma is None and x < x0:
            sigma = s
        if x == x0:
            return (
                sigma if sigma is not None else cap + 1,
                cap + 1,
                max_x,
                0.0,
                s,
                "CYCLE",
                x,
            )
        diff = abs(x - x0)
        if diff < x0:
            rel = diff / x0
            if rel < min_rel:
                min_rel = rel
                min_rel_step = s
        if x == 1:
            return (
                sigma if sigma is not None else s,
                s,
                max_x,
                min_rel,
                min_rel_step,
                "ONE",
                1,
            )
    return (
        sigma if sigma is not None else cap + 1,
        cap + 1,
        max_x,
        min_rel,
        min_rel_step,
        "ESCAPED",
        x,
    )


def eval_orbit_fast(x0: int, cap: int, mult: int = 3, add: int = 1):
    """Fast exact compressed-step orbit evaluator with Brent cycle detection.

    Map: C(x) = (mult * x + add) // 2 if x odd, else x // 2.
    Returns (sigma, tau1, max_x, min_rel_dist, min_rel_step, status, x_end),
    where status in {'ONE', 'CYCLE', 'ESCAPED'}.
    """
    x = x0
    bl0 = x0.bit_length()
    sigma = None
    max_x = x0
    min_rel = float("inf")
    min_rel_step = 0
    s = 0
    # Brent cycle detection on odd iterates (catches attracting cycles too)
    tortoise = x0 if (x0 & 1) else -1
    brent_pow = 1
    brent_len = 0

    while s < cap:
        if x & 1:
            x = (mult * x + add) >> 1
            s += 1
            if x > max_x:
                max_x = x
            if sigma is None and x < x0:
                sigma = s
            if x == x0:
                return (
                    sigma if sigma is not None else cap + 1,
                    cap + 1,
                    max_x,
                    0.0,
                    s,
                    "CYCLE",
                    x,
                )
            diff = abs(x - x0)
            if diff < x0:
                rel = diff / x0
                if rel < min_rel:
                    min_rel = rel
                    min_rel_step = s
            if x == 1:
                return (
                    sigma if sigma is not None else s,
                    s,
                    max_x,
                    min_rel,
                    min_rel_step,
                    "ONE",
                    1,
                )
            if x & 1:
                if x == tortoise:
                    return (
                        sigma if sigma is not None else cap + 1,
                        cap + 1,
                        max_x,
                        min_rel,
                        min_rel_step,
                        "CYCLE",
                        x,
                    )
                brent_len += 1
                if brent_len == brent_pow:
                    tortoise = x
                    brent_pow <<= 1
                    brent_len = 0
        else:
            v = (x & -x).bit_length() - 1
            if s + v > cap:
                v = cap - s
            blx = x.bit_length()
            d = blx - bl0
            if sigma is None and (x >> v) < x0:
                j_sig = d if d >= 1 else 1
                if (x >> j_sig) >= x0:
                    j_sig += 1
            else:
                j_sig = None
            for j in (d - 1, d, d + 1):
                if 1 <= j <= v:
                    xj = x >> j
                    if xj == x0:
                        sig_out = (
                            sigma
                            if sigma is not None
                            else (s + j_sig if (j_sig is not None and j_sig < j) else cap + 1)
                        )
                        return sig_out, cap + 1, max_x, 0.0, s + j, "CYCLE", xj
                    diff = abs(xj - x0)
                    if diff < x0:
                        rel = diff / x0
                        if rel < min_rel:
                            min_rel = rel
                            min_rel_step = s + j
            if j_sig is not None:
                sigma = s + j_sig
            x >>= v
            s += v
            if x == 1:
                return (
                    sigma if sigma is not None else s,
                    s,
                    max_x,
                    min_rel,
                    min_rel_step,
                    "ONE",
                    1,
                )
            if x & 1:
                if x == tortoise:
                    return (
                        sigma if sigma is not None else cap + 1,
                        cap + 1,
                        max_x,
                        min_rel,
                        min_rel_step,
                        "CYCLE",
                        x,
                    )
                brent_len += 1
                if brent_len == brent_pow:
                    tortoise = x
                    brent_pow <<= 1
                    brent_len = 0

    return (
        sigma if sigma is not None else cap + 1,
        cap + 1,
        max_x,
        min_rel,
        min_rel_step,
        "ESCAPED",
        x,
    )


def log2_int(n: int) -> float:
    """High-precision log2(n) for arbitrarily large positive integers."""
    bl = n.bit_length()
    if bl <= 60:
        return math.log2(n)
    shift = bl - 53
    return shift + math.log2(n >> shift)


# ---------------------------------------------------------------------------
# 2-adic parity-word algebra & exact uniform admissible DP sampler
# ---------------------------------------------------------------------------

def word_to_affine(w: list[int], mult: int = 3, add: int = 1) -> tuple[int, int]:
    """Compute (K, Q_L) for compressed parity word w of length L:
    C^L(x) = (mult^K * x + Q_L) / 2^L.
    """
    k = 0
    q = 0
    for t, bit in enumerate(w):
        if bit:
            k += 1
            q = mult * q + (add << t)
    return k, q


def word_to_x0(w: list[int], mult: int = 3, add: int = 1) -> int:
    """Unique x_0 in [0, 2^L) realizing compressed parity word w of length L."""
    L = len(w)
    mod = 1 << L
    k = 0
    q = 0
    for t, bit in enumerate(w):
        if bit:
            k += 1
            q = (mult * q + (add << t)) & (mod - 1)
    inv_mk = pow(pow(mult, k, mod), -1, mod)
    return (-q * inv_mk) & (mod - 1)


def word_to_x0_Lbit(w: list[int], mult: int = 3, add: int = 1) -> int:
    """Return x >= 2^{L-1} with x == x_0(w) (mod 2^L), so x has ~L bits and exact prefix w."""
    L = len(w)
    x = word_to_x0(w, mult, add)
    if x < (1 << (L - 1)):
        x += 1 << L
    return x


def is_admissible_word(w: list[int], mult: int = 3) -> bool:
    """Check Terras admissibility: mult^{k_t} > 2^t for all 1 <= t <= len(w)."""
    p_m = 1
    for t, bit in enumerate(w, 1):
        if bit:
            p_m *= mult
        if p_m <= (1 << t):
            return False
    return True


def build_adm_dp(L: int, mult: int = 3) -> list[list[int]]:
    """Backward DP dp[t][k] = number of admissible extensions of length L-t from (t, k)."""
    pow_m = [1] * (L + 2)
    for k in range(1, L + 2):
        pow_m[k] = pow_m[k - 1] * mult
    dp = [[0] * (L + 2) for _ in range(L + 1)]
    for k in range(L + 1):
        if pow_m[k] > (1 << L):
            dp[L][k] = 1
    for t in range(L - 1, -1, -1):
        two_t = 1 << t
        for k in range(t + 1):
            if t == 0 or pow_m[k] > two_t:
                dp[t][k] = dp[t + 1][k] + dp[t + 1][k + 1]
    return dp


def sample_uniform_admissible(L: int, dp: list[list[int]], rng: random.Random) -> list[int]:
    """Exact uniform sample from A_L = {w in {0,1}^L : 3^{k_t} > 2^t for all 1 <= t <= L}."""
    w = [0] * L
    k = 0
    for t in range(L):
        c0 = dp[t + 1][k]
        c1 = dp[t + 1][k + 1]
        tot = c0 + c1
        if rng.randrange(tot) < c0:
            w[t] = 0
        else:
            w[t] = 1
            k += 1
    return w


def sample_admissible_fixed_k(L: int, target_k: int, rng: random.Random) -> list[int]:
    """Exact uniform sample from A_L with fixed Hamming weight K(w) == target_k."""
    pow3 = [1] * (target_k + 2)
    for j in range(1, target_k + 2):
        pow3[j] = pow3[j - 1] * 3
    dp = [[0] * (target_k + 2) for _ in range(L + 1)]
    if pow3[target_k] > (1 << L):
        dp[L][target_k] = 1
    for t in range(L - 1, -1, -1):
        two_t = 1 << t
        k_lo = max(0, target_k - (L - t))
        k_hi = min(t, target_k)
        for k in range(k_lo, k_hi + 1):
            if t == 0 or pow3[k] > two_t:
                val = dp[t + 1][k]
                if k + 1 <= target_k:
                    val += dp[t + 1][k + 1]
                dp[t][k] = val
    assert dp[0][0] > 0, f"No admissible word at L={L}, K={target_k}"
    w = [0] * L
    k = 0
    for t in range(L):
        c0 = dp[t + 1][k]
        c1 = dp[t + 1][k + 1] if k < target_k else 0
        if rng.randrange(c0 + c1) < c0:
            w[t] = 0
        else:
            w[t] = 1
            k += 1
    return w


def verify_word_prefix(x: int, w: list[int], mult: int = 3, add: int = 1) -> None:
    """Assert x follows compressed parity word w for all len(w) steps."""
    cur = x
    for bit in w:
        assert (cur & 1) == bit, f"Parity mismatch for x={x}"
        cur = (mult * cur + add) >> 1 if bit else (cur >> 1)


def rational_cycle_truncation(w: list[int], L: int, mult: int = 3, add: int = 1) -> int:
    """L-bit 2-adic truncation of periodic rational cycle x = Q(w) / (2^S - mult^K)."""
    S = len(w)
    K, Q = word_to_affine(w, mult, add)
    D = (1 << S) - (mult**K)
    mod = 1 << L
    x = (Q * pow(D, -1, mod)) & (mod - 1)
    if x < (1 << (L - 1)):
        x += mod
    return x


def christoffel_word(K: int, S: int) -> list[int]:
    """Sturmian/Christoffel parity word of length S with K ones, starting with 1
    (upper Sturmian word staying maximally above the line of slope K/S).
    """
    w = []
    for t in range(S):
        # Upper mechanical word: ceil((t+1)*K/S) - ceil(t*K/S)
        v1 = ((t + 1) * K + S - 1) // S
        v0 = (t * K + S - 1) // S
        w.append(v1 - v0)
    return w


def syracuse_exps_to_parity(exps: list[int]) -> list[int]:
    """Convert Syracuse exponent list [a_0, a_1, ...] to compressed parity word."""
    w: list[int] = []
    for a in exps:
        w.append(1)
        if a > 1:
            w.extend([0] * (a - 1))
    return w


def parity_to_syracuse_exps(w: list[int]) -> list[int]:
    """Convert periodic parity word starting with 1 into Syracuse exponents."""
    assert w[0] == 1
    exps: list[int] = []
    cur = 1
    for bit in w[1:]:
        if bit == 1:
            exps.append(cur)
            cur = 1
        else:
            cur += 1
    exps.append(cur)
    return exps


def cycle_parity_word(start: int, mult: int = 3, add: int = 1) -> list[int]:
    """Extract exact compressed parity word of a known periodic cycle containing `start`."""
    w: list[int] = []
    x = start
    for _ in range(10000):
        bit = x & 1
        w.append(bit)
        x = (mult * x + add) >> 1 if bit else (x >> 1)
        if x == start:
            return w
    raise RuntimeError(f"Cycle not closed from {start}")


# ---------------------------------------------------------------------------
# Number-theory helpers for Hunt 3
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int, max_c: int = 80, max_iters: int = 200000) -> int | None:
    if n % 2 == 0:
        return 2
    for c in range(1, max_c + 1):
        x = 2
        y = 2
        d = 1
        it = 0
        while d == 1 and it < max_iters:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
            it += 1
        if 1 < d < n:
            return d
    return None


def factorize(n: int, trial_limit: int = 100000) -> list[tuple[int, int]]:
    if n <= 1:
        return []
    counts: Counter[int] = Counter()
    d = 2
    while d * d <= n and d <= trial_limit:
        while n % d == 0:
            counts[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    stack = [n] if n > 1 else []
    while stack:
        x = stack.pop()
        if x == 1:
            continue
        if is_prime(x):
            counts[x] += 1
        else:
            f = pollard_rho(x)
            if f is None:
                raise RuntimeError(f"pollard_rho failed on {x}")
            stack.append(f)
            stack.append(x // f)
    return sorted(counts.items())


def mult_order(a: int, p: int) -> int:
    assert is_prime(p) and a % p != 0
    order = p - 1
    for q, _ in factorize(p - 1):
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    assert pow(a, order, p) == 1
    return order


def fmt_factors(facs: list[tuple[int, int]]) -> str:
    return " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in facs)


def cyc_q(a: list[int], q: int = 3) -> int:
    pref = 0
    tot = 0
    for aj in a:
        tot = q * tot + (1 << pref)
        pref += aj
    return tot


def is_strict_raney(a: list[int]) -> bool:
    k = len(a)
    s = sum(a)
    pref = 0
    for j in range(1, k):
        pref += a[j - 1]
        if not (k * pref < j * s):
            return False
    return True


def rotate_to_strict_raney(a: list[int]) -> list[int]:
    """By Raney's lemma (gcd(K, S) = 1), return the unique strict-Raney cyclic shift."""
    k = len(a)
    s = sum(a)
    assert math.gcd(k, s) == 1
    # Find index r minimizing k * A_r - r * s
    best_r = 0
    best_val = 0
    pref = 0
    for r in range(1, k):
        pref += a[r - 1]
        val = k * pref - r * s
        if val > best_val:
            best_val = val
            best_r = r
    rot = a[best_r:] + a[:best_r]
    assert is_strict_raney(rot), "Raney rotation failed"
    return rot


def verify_syracuse_cycle(a: list[int], b: int, sign: int) -> tuple[int, int]:
    """Directly iterate exact Syracuse map x -> (3x + sign*b) / 2^{a_j} and confirm closure.
    sign = +1 for 3n + b (2^S > 3^K), sign = -1 for 3n - b (3^K > 2^S).
    Returns (n_0, n_min).
    """
    K = len(a)
    S = sum(a)
    D = (1 << S) - (3**K) if sign == 1 else (3**K) - (1 << S)
    assert D > 0
    Q = cyc_q(a, 3)
    g = math.gcd(D, Q)
    assert D // g == b, f"Expected b={b}, got {D // g}"
    n0 = Q // g
    assert n0 % 2 == 1 and n0 > 0
    x = n0
    n_min = n0
    for aj in a:
        num = 3 * x + sign * b
        assert num > 0 and (num & ((1 << aj) - 1)) == 0
        x = num >> aj
        assert x & 1 == 1
        if x < n_min:
            n_min = x
    assert x == n0, "Syracuse cycle did not close!"
    return n0, n_min


# ---------------------------------------------------------------------------
# Unit tests
# ---------------------------------------------------------------------------

def run_unit_tests() -> None:
    rng = random.Random(202650)
    # 1. Exact equivalence of eval_orbit_fast vs eval_orbit_naive
    for _ in range(1000):
        x0 = rng.randrange(3, 1 << 40)
        r1 = eval_orbit_naive(x0, 4000)
        r2 = eval_orbit_fast(x0, 4000)
        assert r1 == r2, f"Mismatch at {x0}: {r1} vs {r2}"
    # 2. 2-adic parity-word inversion & rational-cycle truncation
    for L in (16, 32, 64):
        w = [rng.randrange(2) for _ in range(L)]
        x = word_to_x0_Lbit(w)
        verify_word_prefix(x, w)
    # 3. Wave 46 K_{8/9} m=36 survivor exact 36-pair {12,21} verification
    cur = WAVE46_N36
    for step in range(36):
        assert cur & 1 == 1
        t1 = 3 * cur + 1
        a1 = (t1 & -t1).bit_length() - 1
        cur = t1 >> a1
        t2 = 3 * cur + 1
        a2 = (t2 & -t2).bit_length() - 1
        cur = t2 >> a2
        assert (a1, a2) in ((1, 2), (2, 1)), f"Wave 46 broke at pair {step}: {(a1, a2)}"
    # 4. Negative cycle words for -1, -5, -17
    for neg in (-1, -5, -17):
        w = cycle_parity_word(neg)
        x64 = rational_cycle_truncation(w, 64)
        rep = (w * (64 // len(w) + 1))[:64]
        verify_word_prefix(x64, rep)


# ---------------------------------------------------------------------------
# Hunt 1: Algebraic & Structured Deep Seeds at L = 64, 128, 256, 512
# ---------------------------------------------------------------------------

def build_hunt1_families(L: int, rng: random.Random) -> dict[str, list[tuple[int, str]]]:
    """Build curated algebraic & structured seed families at bit-scale L."""
    families: dict[str, list[tuple[int, str]]] = {}

    # --- Family A1: 2-adic truncations of D < 0 (growing / negative) rational cycles ---
    fam_a1: list[tuple[int, str]] = []
    # Exact negative integer cycles (-1, -5, -17)
    for neg in (-1, -5, -17):
        w = cycle_parity_word(neg)
        fam_a1.append((rational_cycle_truncation(w, L), f"neg_cyc({neg})"))
    # High-density periodic D < 0 words
    for K, S in ((2, 3), (3, 4), (4, 5), (5, 6), (7, 8), (9, 10), (7, 11), (12, 19), (53, 84)):
        w = christoffel_word(K, S)
        fam_a1.append((rational_cycle_truncation(w, L), f"chris_neg({K},{S})"))
        # Add rotated/random words of same (K, S)
        for j in range(10):
            perm = [1] * K + [0] * (S - K)
            rng.shuffle(perm)
            # Ensure starts with 1
            idx1 = perm.index(1)
            perm = perm[idx1:] + perm[:idx1]
            fam_a1.append((rational_cycle_truncation(perm, L), f"rand_neg({K},{S})#{j}"))
    families["A1_ratcyc_D<0"] = fam_a1

    # --- Family A2: 2-adic truncations of D > 0 (positive) rational cycles ---
    fam_a2: list[tuple[int, str]] = []
    for K, S in ((5, 8), (17, 27), (29, 46), (41, 65), (53, 85), (94, 149)):
        w = christoffel_word(K, S)
        fam_a2.append((rational_cycle_truncation(w, L), f"chris_pos({K},{S})"))
        for j in range(12):
            # Random strict-Raney word via Raney rotation
            exps_pos = sorted(rng.sample(range(1, S), K - 1))
            A = [0] + exps_pos + [S]
            a = [A[i + 1] - A[i] for i in range(K)]
            if math.gcd(K, S) == 1:
                a = rotate_to_strict_raney(a)
            w_r = syracuse_exps_to_parity(a)
            fam_a2.append((rational_cycle_truncation(w_r, L), f"raney_pos({K},{S})#{j}"))
    families["A2_ratcyc_D>0"] = fam_a2

    # --- Family B: Lifted K_{8/9}, Syracuse periodic, Sturmian Christoffel, 3n-1/3n+5 ---
    fam_b: list[tuple[int, str]] = []
    # Wave 46 m=36 survivor & 2-adic lifts preserving all 108 compressed steps
    if L == 64:
        fam_b.append((WAVE46_N36, "wave46_u36_exact(73b)"))
        for c in range(1, 25):
            fam_b.append((WAVE46_N36 + (c << 108), f"wave46_u36_lift+{c}*2^108"))
    else:
        shift = max(0, L - 108)
        base_c = (1 << (shift - 1)) if shift >= 1 else 1
        for delta in range(24):
            c = base_c + delta * (1 if shift < 8 else (1 << (shift - 6)))
            fam_b.append((WAVE46_N36 + (c << 108), f"wave46_u36_lift#{delta}"))
    # Deep K_{8/9} 2-adic extensions of depth m = L // 3
    m_k = L // 3
    mod8 = 1 << (3 * m_k)
    inv_neg9 = pow(-9, -1, mod8)
    inv9 = pow(9, -1, mod8)
    ratio89 = (8 * inv9) % mod8
    for idx in range(25):
        if idx == 0:
            bits = [1] * m_k
        elif idx == 1:
            bits = [r & 1 for r in range(m_k)]
        elif idx == 2:
            bits = [(r + 1) & 1 for r in range(m_k)]
        else:
            bits = [rng.randrange(2) for _ in range(m_k)]
        acc = 0
        pw = 1
        for b_r in bits:
            if b_r:
                acc = (acc + pw) % mod8
            pw = (pw * ratio89) % mod8
        u_m = (inv_neg9 * acc) % mod8
        n_m = 2 * u_m - 5
        if n_m < (1 << (L - 1)):
            n_m += 1 << L
        fam_b.append((n_m, f"K89_m{m_k}#{idx}"))
    # Periodic Syracuse (1,2)^m, (1,1,2)^m, (1,1,1,2)^m, (1,2,2)^m
    for name, pat in (
        ("syr_(1,2)", [1, 2]),
        ("syr_(1,1,2)", [1, 1, 2]),
        ("syr_(1,1,1,2)", [1, 1, 1, 2]),
        ("syr_(1,1,1,1,2)", [1, 1, 1, 1, 2]),
        ("syr_(1,2,2)", [1, 2, 2]),
    ):
        pw = syracuse_exps_to_parity(pat)
        w = (pw * (L // len(pw) + 1))[:L]
        fam_b.append((word_to_x0_Lbit(w), name))
    # Sturmian log2(3) Christoffel words with slope slightly above 1/log2(3) up to 0.95
    for eps in (0.002, 0.005, 0.01, 0.02, 0.04, 0.07, 0.10, 0.12, 0.15, 0.20, 0.25, 0.30):
        K_st = min(L - 1, max(int(math.ceil(L * (P_STAR + eps))), int(math.ceil(L * P_STAR)) + 1))
        w = christoffel_word(K_st, L)
        fam_b.append((word_to_x0_Lbit(w), f"sturmian_K={K_st}/{L}"))
    # Lifted 3n-1 (5, 17) & 3n+5 (19, 23, 187, 347) cycle words into 3n+1
    for label, start, add_c in (
        ("3n-1_cyc5", 5, -1),
        ("3n-1_cyc17", 17, -1),
        ("3n+5_cyc19", 19, 5),
        ("3n+5_cyc23", 23, 5),
        ("3n+5_cyc187", 187, 5),
        ("3n+5_cyc347", 347, 5),
    ):
        cw = cycle_parity_word(start, 3, add_c)
        w = (cw * (L // len(cw) + 1))[:L]
        fam_b.append((word_to_x0_Lbit(w), f"lift_{label}"))
    families["B_lifted_K89_Sturm"] = fam_b

    # --- Family C: c*2^L - 1 Mersenne-adjacent & c*3^M +/- 1 ternary-adjacent ---
    fam_c: list[tuple[int, str]] = []
    pow2L = 1 << L
    for c in range(1, 129):
        fam_c.append((c * pow2L - 1, f"{c}*2^{L}-1"))
    M = int(round(L / LOG2_3))
    pow3M = 3**M
    for c in range(1, 65):
        val1 = c * pow3M - 1
        if val1 & 1 == 0:
            val1 -= 1
        fam_c.append((val1, f"{c}*3^{M}-odd"))
        val2 = c * pow3M + 1
        if val2 & 1 == 0:
            val2 += 1
        fam_c.append((val2, f"{c}*3^{M}+odd"))
    families["C_Mersenne_Ternary"] = fam_c

    # --- Family D1: Binary-sparse / high-popcount / aperiodic sequences ---
    fam_d1: list[tuple[int, str]] = []
    step_k = max(1, (L - 2) // 48)
    for k in range(1, L - 1, step_k):
        fam_d1.append((pow2L - (1 << k) - 1, f"2^{L}-2^{k}-1"))
        fam_d1.append((pow2L + (1 << k) - 1, f"2^{L}+2^{k}-1"))
        fam_d1.append((pow2L + (1 << k) + 1, f"2^{L}+2^{k}+1"))
    # Thue-Morse, complement, Fibonacci word, Rudin-Shapiro
    tm = 0
    rs = 0
    for i in range(L):
        if i.bit_count() & 1:
            tm |= 1 << i
        # Rudin-Shapiro: parity of adjacent 11 pairs in binary i
        if (i & (i >> 1)).bit_count() & 1:
            rs |= 1 << i
    tm |= (1 << (L - 1)) | 1
    tm_inv = (((1 << L) - 1) ^ tm) | (1 << (L - 1)) | 1
    rs |= (1 << (L - 1)) | 1
    # Fibonacci word bits
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    fib_x = 0
    for i in range(L):
        b = int(math.floor((i + 2) / phi)) - int(math.floor((i + 1) / phi))
        if b:
            fib_x |= 1 << i
    fib_x |= (1 << (L - 1)) | 1
    fam_d1.extend([
        (tm, "thue_morse"),
        (tm_inv, "thue_morse_inv"),
        (rs, "rudin_shapiro"),
        (fib_x, "fibonacci_word"),
        (pow2L - 3, f"2^{L}-3"),
        (pow2L - 5, f"2^{L}-5"),
        (pow2L - 7, f"2^{L}-7"),
    ])
    families["D1_sparse_aperiodic"] = fam_d1

    # --- Family D2: Random L-bit odd baseline ---
    fam_d2: list[tuple[int, str]] = []
    n_rand = 250 if L <= 256 else 120
    for i in range(n_rand):
        x = rng.getrandbits(L) | (1 << (L - 1)) | 1
        fam_d2.append((x, f"rand_odd#{i}"))
    families["D2_random_odd"] = fam_d2

    # --- Family D3: Exact uniform DP-sampled admissible E_1(L) baseline ---
    dp = build_adm_dp(L)
    fam_d3: list[tuple[int, str]] = []
    for i in range(n_rand):
        w = sample_uniform_admissible(L, dp, rng)
        x = word_to_x0_Lbit(w)
        fam_d3.append((x, f"unif_E1#{i}"))
    families["D3_uniform_E1"] = fam_d3

    return families


def run_hunt1(rng: random.Random):
    print("=" * 98)
    print("HUNT 1 — ALGEBRAIC & STRUCTURED DEEP SEEDS AT L = 64, 128, 256, 512 (cap = 50*L)")
    print(
        f"Thresholds: Terras sigma/log2(x) Cramér max = {CRAMER_SIGMA_MAX:.2f}, "
        f"tau1/log2(x) Cramér = {CRAMER_TAU1_LOG2:.2f} (tau1/ln(x) = {CRAMER_TAU1_LN:.2f}), "
        f"peak exp = {CRAMER_PEAK_EXP:.2f}"
    )
    print("=" * 98)

    near_cycle_best: dict[int, tuple[float, int, int, str]] = {}
    total_orbits = 0
    total_steps = 0
    escapes: list[tuple[int, str, int, str]] = []
    summary_rows = []

    for L in (64, 128, 256, 512):
        cap = 50 * L
        fams = build_hunt1_families(L, rng)
        print(f"\n--- Bit-scale L = {L} (cap = {cap} compressed C-steps) ---")
        print(
            f"{'Family':<22} {'N':>4} {'Esc':>3} "
            f"{'med_sig/L':>9} {'max_sig/L':>9} {'max_tau/L':>9} {'max_tau/ln':>10} "
            f"{'max_pk/L':>8} {'min_rel_ret':>11}  Champion"
        )
        best_near = (float("inf"), 0, 0, "")
        for fname, seeds in fams.items():
            sig_ratios = []
            best_sig = (-1.0, "")
            best_tau = (-1.0, -1.0, "")
            best_pk = (-1.0, "")
            fam_near = float("inf")
            esc_cnt = 0
            for x0, tag in seeds:
                sig, tau1, max_x, min_rel, min_step, status, _ = eval_orbit_fast(x0, cap)
                total_orbits += 1
                total_steps += tau1 if status == "ONE" else cap
                lx = log2_int(x0)
                sr = sig / lx
                tr = tau1 / lx
                tr_ln = tau1 / (lx * math.log(2.0))
                pk = log2_int(max_x) / lx
                sig_ratios.append(sr)
                if status != "ONE":
                    esc_cnt += 1
                    escapes.append((L, fname, x0, f"{status}:{tag}"))
                if sr > best_sig[0]:
                    best_sig = (sr, tag)
                if tr > best_tau[0]:
                    best_tau = (tr, tr_ln, tag)
                if pk > best_pk[0]:
                    best_pk = (pk, tag)
                if min_rel < fam_near:
                    fam_near = min_rel
                if min_rel < best_near[0]:
                    best_near = (min_rel, min_step, x0, f"{fname}:{tag}")

            med_sr = statistics.median(sig_ratios)
            print(
                f"{fname:<22} {len(seeds):>4} {esc_cnt:>3} "
                f"{med_sr:>9.3f} {best_sig[0]:>9.3f} {best_tau[0]:>9.3f} {best_tau[1]:>10.3f} "
                f"{best_pk[0]:>8.4f} {fam_near:>11.3e}  {best_sig[1]}"
            )
            summary_rows.append(
                (L, fname, len(seeds), esc_cnt, med_sr, best_sig[0], best_tau[0], best_tau[1], best_pk[0], fam_near, best_sig[1])
            )
        near_cycle_best[L] = best_near

    assert len(escapes) == 0, f"Unexpected escape/cycle in 3n+1 Hunt 1: {escapes}"
    print(f"\nHunt 1 Totals: {total_orbits} deep orbits evaluated ({total_steps:,} compressed C-steps), 0 escapes, 0 cycles.")
    return near_cycle_best, total_orbits, total_steps


# ---------------------------------------------------------------------------
# Hunt 2: 2-Adic Parity-Word Landscape Roughness & Evolutionary/Beam Hunter
# ---------------------------------------------------------------------------

def pearson_corr(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    dx = math.sqrt(sum((a - mx) ** 2 for a in xs))
    dy = math.sqrt(sum((b - my) ** 2 for b in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def _ranks(vs: list[float]) -> list[float]:
    n = len(vs)
    order = sorted(range(n), key=lambda i: vs[i])
    r = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and vs[order[j + 1]] == vs[order[i]]:
            j += 1
        avg_rank = 0.5 * (i + j)
        for k in range(i, j + 1):
            r[order[k]] = avg_rank
        i = j + 1
    return r


def spearman_corr(xs: list[float], ys: list[float]) -> float:
    return pearson_corr(_ranks(xs), _ranks(ys))


def sigma_and_residual(x0: int, L: int, cap: int) -> tuple[int, float, float, float, float, int]:
    """Compute (sigma, sigma/lx, sigma_res, pk_exp, min_rel, min_step) where
    sigma_res = (sigma - L) - expected descent steps from C^L(x0) back to x0.
    """
    sig, tau1, max_x, min_rel, min_step, status, _ = eval_orbit_fast(x0, cap)
    assert status == "ONE", f"Unexpected non-ONE status {status} in Hunt 2!"
    lx = log2_int(x0)
    # Compute exact C^L(x0)
    y = x0
    for _ in range(L):
        y = (3 * y + 1) >> 1 if (y & 1) else (y >> 1)
    log_gain = log2_int(y) - lx if y > x0 else 0.0
    expected_post = log_gain / DRIFT_PER_C_STEP
    sig_res = (sig - L) - expected_post
    return sig, sig / lx, sig_res, log2_int(max_x) / lx, min_rel, min_step


def mutate_w_swap(w: list[int], rng: random.Random) -> list[int] | None:
    """Perform a single adjacent 01 <-> 10 swap preserving admissibility & K(w)."""
    L = len(w)
    cands = [i for i in range(L - 1) if w[i] != w[i + 1]]
    rng.shuffle(cands)
    for i in cands:
        w2 = w[:]
        w2[i], w2[i + 1] = w2[i + 1], w2[i]
        if is_admissible_word(w2):
            return w2
    return None


def mutate_w_flip(w: list[int], rng: random.Random, bias_up: float = 0.5) -> list[int] | None:
    """Flip 1 bit of w preserving admissibility."""
    L = len(w)
    idxs = list(range(L))
    rng.shuffle(idxs)
    # Optional preference to try 0->1 or 1->0 first
    for i in idxs:
        if rng.random() < bias_up and w[i] == 1:
            continue
        w2 = w[:]
        w2[i] ^= 1
        if is_admissible_word(w2):
            return w2
    for i in idxs:
        w2 = w[:]
        w2[i] ^= 1
        if is_admissible_word(w2):
            return w2
    return None


def run_hunt2(rng: random.Random, near_cycle_best: dict[int, tuple[float, int, int, str]]):
    print("\n" + "=" * 98)
    print("HUNT 2 — 2-ADIC PARITY-WORD LANDSCAPE ROUGHNESS & EVOLUTIONARY / BEAM HUNTER")
    print("=" * 98)

    # --- Part 2A: 1-Step Autocorrelation Across 4 Mutation Operators ---
    print("\n[Part 2A] 1-Step Fitness-Landscape Autocorrelation (Pearson sig / Pearson res / Spearman res)")
    print(
        f"{'L':>4} {'Regime':<14} {'N':>3} "
        f"{'w-swap (s/r/rho)':>19} {'w-flip (s/r/rho)':>19} "
        f"{'x-LSB  (s/r/rho)':>19} {'x-MSB  (s/r/rho)':>19}"
    )

    for L in (64, 128, 256):
        cap = 50 * L
        dp = build_adm_dp(L)
        n_pairs = 300 if L <= 128 else 240
        regimes = [
            ("unif_A_L", None),
            (f"fixed_K={int(0.80*L)}", int(0.80 * L)),
        ]
        for rname, fixed_k in regimes:
            corrs: dict[str, tuple[float, float, float]] = {}
            samples = []
            for _ in range(n_pairs):
                w = (
                    sample_uniform_admissible(L, dp, rng)
                    if fixed_k is None
                    else sample_admissible_fixed_k(L, fixed_k, rng)
                )
                x = word_to_x0_Lbit(w)
                sig, _, sres, _, mrel, mstep = sigma_and_residual(x, L, cap)
                if mrel < near_cycle_best[L][0]:
                    near_cycle_best[L] = (mrel, mstep, x, f"H2A_{rname}")
                samples.append((w, x, float(sig), sres))

            for mname in ("w-swap", "w-flip", "x-LSB", "x-MSB"):
                xs_s, ys_s, xs_r, ys_r = [], [], [], []
                for w, x, s0, r0 in samples:
                    if mname == "w-swap":
                        w2 = mutate_w_swap(w, rng)
                        if w2 is None:
                            continue
                        x2 = word_to_x0_Lbit(w2)
                    elif mname == "w-flip":
                        w2 = mutate_w_flip(w, rng, bias_up=0.5)
                        if w2 is None:
                            continue
                        x2 = word_to_x0_Lbit(w2)
                    elif mname == "x-LSB":
                        # Flip one of bits 1..7 (keeping x odd)
                        b = rng.randrange(1, 8)
                        x2 = x ^ (1 << b)
                    else:  # x-MSB: flip bit L-1 (preserves first L-1 parity steps!)
                        x2 = x ^ (1 << (L - 1))
                        if x2 < (1 << (L - 2)):
                            x2 += 1 << L
                    s1, _, r1, _, mrel, mstep = sigma_and_residual(x2, L, cap)
                    if mrel < near_cycle_best[L][0]:
                        near_cycle_best[L] = (mrel, mstep, x2, f"H2A_{mname}")
                    xs_s.append(s0)
                    ys_s.append(float(s1))
                    xs_r.append(r0)
                    ys_r.append(r1)
                corrs[mname] = (
                    pearson_corr(xs_s, ys_s),
                    pearson_corr(xs_r, ys_r),
                    spearman_corr(xs_r, ys_r),
                )

            def fmt_c(key: str) -> str:
                cs, cr, sr = corrs[key]
                return f"{cs:+.2f}/{cr:+.2f}/{sr:+.2f}"

            print(
                f"{L:>4} {rname:<14} {n_pairs:>3} "
                f"{fmt_c('w-swap'):>19} {fmt_c('w-flip'):>19} "
                f"{fmt_c('x-LSB'):>19} {fmt_c('x-MSB'):>19}"
            )

    # --- Part 2B: Evolutionary / Beam Hunter vs Equal-Budget Controls ---
    print("\n[Part 2B] Evolutionary / Beam Hunter in A_L vs Equal-Budget Random Baselines")
    print(
        f"{'L':>4} {'Budget':>6} "
        f"{'Evo_Free(sig/L,K)':>20} {'Evo_FixK(sig/L,K)':>20} "
        f"{'Rand_A_L':>10} {'Rand_K=L-2':>11} {'c*2^L-1':>10} {'Evo_MaxPk/L':>12}"
    )

    hunt2_champions = []
    for L, gens, pop in ((64, 24, 70), (128, 18, 60), (256, 12, 40)):
        cap = 50 * L
        budget = gens * pop
        dp = build_adm_dp(L)

        # 1. Free-K Evolutionary / Beam search starting from uniform A_L
        cur_pop = []
        for _ in range(pop):
            w = sample_uniform_admissible(L, dp, rng)
            x = word_to_x0_Lbit(w)
            sig, sr, _, pk, mrel, mstep = sigma_and_residual(x, L, cap)
            if mrel < near_cycle_best[L][0]:
                near_cycle_best[L] = (mrel, mstep, x, "H2B_evo_free")
            cur_pop.append((sr, pk, sum(w), w, x))
        cur_pop.sort(key=lambda t: t[0], reverse=True)
        best_free = cur_pop[0]
        best_pk_evo = max(t[1] for t in cur_pop)

        for _ in range(gens - 1):
            elites = cur_pop[: max(8, pop // 5)]
            nxt = list(elites[:4])
            while len(nxt) < pop:
                parent = rng.choice(elites)[3]
                # Mix 1-3 bit flips and swaps
                child = parent[:]
                n_mut = rng.choice((1, 1, 2, 3))
                for _m in range(n_mut):
                    if rng.random() < 0.7:
                        cand = mutate_w_flip(child, rng, bias_up=0.5)
                    else:
                        cand = mutate_w_swap(child, rng)
                    if cand is not None:
                        child = cand
                x = word_to_x0_Lbit(child)
                sig, sr, _, pk, mrel, mstep = sigma_and_residual(x, L, cap)
                if mrel < near_cycle_best[L][0]:
                    near_cycle_best[L] = (mrel, mstep, x, "H2B_evo_free")
                if pk > best_pk_evo:
                    best_pk_evo = pk
                nxt.append((sr, pk, sum(child), child, x))
            nxt.sort(key=lambda t: t[0], reverse=True)
            cur_pop = nxt
            if cur_pop[0][0] > best_free[0]:
                best_free = cur_pop[0]

        # 2. Fixed-K (K = L - 2, pure 01<->10 swap search near height 3^L)
        k_fix = L - 2
        fix_pop = []
        for _ in range(pop):
            w = sample_admissible_fixed_k(L, k_fix, rng)
            x = word_to_x0_Lbit(w)
            sig, sr, _, pk, mrel, mstep = sigma_and_residual(x, L, cap)
            if mrel < near_cycle_best[L][0]:
                near_cycle_best[L] = (mrel, mstep, x, "H2B_evo_fixK")
            if pk > best_pk_evo:
                best_pk_evo = pk
            fix_pop.append((sr, pk, k_fix, w, x))
        fix_pop.sort(key=lambda t: t[0], reverse=True)
        best_fix = fix_pop[0]

        for _ in range(gens - 1):
            elites = fix_pop[: max(8, pop // 5)]
            nxt = list(elites[:4])
            while len(nxt) < pop:
                child = rng.choice(elites)[3][:]
                for _m in range(rng.choice((1, 2, 3))):
                    cand = mutate_w_swap(child, rng)
                    if cand is not None:
                        child = cand
                x = word_to_x0_Lbit(child)
                sig, sr, _, pk, mrel, mstep = sigma_and_residual(x, L, cap)
                if mrel < near_cycle_best[L][0]:
                    near_cycle_best[L] = (mrel, mstep, x, "H2B_evo_fixK")
                if pk > best_pk_evo:
                    best_pk_evo = pk
                nxt.append((sr, pk, k_fix, child, x))
            nxt.sort(key=lambda t: t[0], reverse=True)
            fix_pop = nxt
            if fix_pop[0][0] > best_fix[0]:
                best_fix = fix_pop[0]

        # 3. Equal-budget random A_L control
        best_rand_a = 0.0
        for _ in range(budget):
            w = sample_uniform_admissible(L, dp, rng)
            x = word_to_x0_Lbit(w)
            _, sr, _, _, mrel, mstep = sigma_and_residual(x, L, cap)
            if mrel < near_cycle_best[L][0]:
                near_cycle_best[L] = (mrel, mstep, x, "H2B_rand_A")
            if sr > best_rand_a:
                best_rand_a = sr

        # 4. Equal-budget random fixed K = L - 2 control (no selection!)
        best_rand_k = 0.0
        for _ in range(budget):
            # Fast uniform K = L - 2 word (pick 2 zero positions in 1..L-1)
            z1, z2 = sorted(rng.sample(range(1, L), 2))
            w = [1] * L
            w[z1] = 0
            w[z2] = 0
            if not is_admissible_word(w):
                w[1] = 1
                w[L - 1] = 0
            x = word_to_x0_Lbit(w)
            _, sr, _, _, mrel, mstep = sigma_and_residual(x, L, cap)
            if mrel < near_cycle_best[L][0]:
                near_cycle_best[L] = (mrel, mstep, x, "H2B_rand_K")
            if sr > best_rand_k:
                best_rand_k = sr

        # 5. Equal-budget c*2^L - 1 (pure 1^L prefix + unguided post-L tail)
        best_c2L = 0.0
        pow2L = 1 << L
        for c in range(1, budget + 1):
            x = c * pow2L - 1
            sig, tau1, max_x, mrel, mstep, status, _ = eval_orbit_fast(x, cap)
            assert status == "ONE"
            lx = log2_int(x)
            sr = sig / lx
            pk = log2_int(max_x) / lx
            if pk > best_pk_evo:
                best_pk_evo = pk
            if mrel < near_cycle_best[L][0]:
                near_cycle_best[L] = (mrel, mstep, x, f"H2B_c2L(c={c})")
            if sr > best_c2L:
                best_c2L = sr

        print(
            f"{L:>4} {budget:>6} "
            f"{best_free[0]:>9.3f} (K={best_free[2]:>3}/{L:<3}) "
            f"{best_fix[0]:>9.3f} (K={k_fix:>3}/{L:<3}) "
            f"{best_rand_a:>10.3f} {best_rand_k:>11.3f} {best_c2L:>10.3f} {best_pk_evo:>12.4f}"
        )
        hunt2_champions.append((L, budget, best_free, best_fix, best_rand_a, best_rand_k, best_c2L, best_pk_evo))

    return hunt2_champions


# ---------------------------------------------------------------------------
# Hunt 3: Convergent-Close D Factorizations, Record-Low b(a) & Near-Cycle Hunt
# ---------------------------------------------------------------------------

def two_stage_crt_mitm(
    K: int,
    S: int,
    sign: int,
    m_small: int,
    m_big: int,
    splits: tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]],
    block_caps: tuple[int, int, int, int],
    left_target: int,
):
    """Exact 2-stage CRT-MITM finding a strict-Raney (K, S) word with
    m_small * m_big | Q(a).
    """
    (k1, s1), (k2, s2), (k3, s3), (k4, s4) = splits
    assert k1 + k2 + k3 + k4 == K and s1 + s2 + s3 + s4 == S
    D = (1 << S) - (3**K) if sign == 1 else (3**K) - (1 << S)
    assert D % (m_small * m_big) == 0

    def enum_block(k: int, s: int, cap: int):
        p3m = [pow(3, k - 1 - j, m_small) for j in range(k)]
        p3b = [pow(3, k - 1 - j, m_big) for j in range(k)]
        p2m = [pow(2, a, m_small) for a in range(s)]
        p2b = [pow(2, a, m_big) for a in range(s)]
        out = []
        for idx, comb in enumerate(itertools.combinations(range(1, s), k - 1)):
            if idx >= cap:
                break
            qm = p3m[0]
            qb = p3b[0]
            for j, a in enumerate(comb, 1):
                qm += p3m[j] * p2m[a]
                qb += p3b[j] * p2b[a]
            out.append((qm % m_small, qb % m_big, comb))
        return out

    L1 = enum_block(k1, s1, block_caps[0])
    L2 = enum_block(k2, s2, block_caps[1])
    R3 = enum_block(k3, s3, block_caps[2])
    R4 = enum_block(k4, s4, block_caps[3])

    c1_m = pow(3, k2 + k3 + k4, m_small)
    c1_b = pow(3, k2 + k3 + k4, m_big)
    c2_m = (pow(3, k3 + k4, m_small) * pow(2, s1, m_small)) % m_small
    c2_b = (pow(3, k3 + k4, m_big) * pow(2, s1, m_big)) % m_big
    c3_m = (pow(3, k4, m_small) * pow(2, s1 + s2, m_small)) % m_small
    c3_b = (pow(3, k4, m_big) * pow(2, s1 + s2, m_big)) % m_big
    c4_m = pow(2, s1 + s2 + s3, m_small)
    c4_b = pow(2, s1 + s2 + s3, m_big)

    bL1: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for i, (qm, qb, _) in enumerate(L1):
        bL1[(c1_m * qm) % m_small].append(((c1_b * qb) % m_big, i))

    left_dict: dict[int, tuple[int, int]] = {}
    for j, (qm, qb, _) in enumerate(L2):
        need = (-c2_m * qm) % m_small
        q2b = (c2_b * qb) % m_big
        for q1b, i in bL1[need]:
            left_dict[(q1b + q2b) % m_big] = (i, j)
            if len(left_dict) >= left_target:
                break
        if len(left_dict) >= left_target:
            break

    bR3: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for i, (qm, qb, _) in enumerate(R3):
        bR3[(c3_m * qm) % m_small].append(((c3_b * qb) % m_big, i))

    best = None
    checked = 0
    for j, (qm, qb, _) in enumerate(R4):
        need = (-c4_m * qm) % m_small
        q4b = (c4_b * qb) % m_big
        for q3b, i in bR3[need]:
            checked += 1
            want = (-(q3b + q4b)) % m_big
            if want in left_dict:
                li, lj = left_dict[want]
                comb1, comb2, comb3, comb4 = L1[li][2], L2[lj][2], R3[i][2], R4[j][2]
                A = (
                    [0]
                    + list(comb1)
                    + [s1]
                    + [s1 + x for x in comb2]
                    + [s1 + s2]
                    + [s1 + s2 + x for x in comb3]
                    + [s1 + s2 + s3]
                    + [s1 + s2 + s3 + x for x in comb4]
                )
                a = [A[t + 1] - A[t] for t in range(K - 1)] + [S - A[K - 1]]
                a_sr = rotate_to_strict_raney(a)
                Q = cyc_q(a_sr, 3)
                g = math.gcd(D, Q)
                b = D // g
                if best is None or b < best[0]:
                    best = (b, g, a_sr, len(left_dict), checked)
                if b == D // (m_small * m_big):
                    return best
    return best


def one_stage_mitm(K: int, S: int, sign: int, mod_p: int, kL: int, sL: int, capL: int, capR: int):
    """Exact 2-list MITM mod prime mod_p | D."""
    D = (1 << S) - (3**K) if sign == 1 else (3**K) - (1 << S)
    assert D % mod_p == 0
    kR, sR = K - kL, S - sL
    p3L = [pow(3, kL - 1 - j, mod_p) for j in range(kL)]
    p2L = [pow(2, a, mod_p) for a in range(sL)]
    p3R = [pow(3, kR - 1 - j, mod_p) for j in range(kR)]
    p2R = [pow(2, a, mod_p) for a in range(sR)]
    cL = pow(3, kR, mod_p)
    cR = pow(2, sL, mod_p)

    ldict: dict[int, tuple[int, ...]] = {}
    for idx, comb in enumerate(itertools.combinations(range(1, sL), kL - 1)):
        if idx >= capL:
            break
        q = p3L[0]
        for j, a in enumerate(comb, 1):
            q += p3L[j] * p2L[a]
        ldict[(cL * q) % mod_p] = comb

    for idx, comb in enumerate(itertools.combinations(range(1, sR), kR - 1)):
        if idx >= capR:
            break
        q = p3R[0]
        for j, a in enumerate(comb, 1):
            q += p3R[j] * p2R[a]
        want = (-cR * q) % mod_p
        if want in ldict:
            c1 = ldict[want]
            A = [0] + list(c1) + [sL] + [sL + x for x in comb]
            a = [A[t + 1] - A[t] for t in range(K - 1)] + [S - A[K - 1]]
            a_sr = rotate_to_strict_raney(a)
            Q = cyc_q(a_sr, 3)
            g = math.gcd(D, Q)
            b = D // g
            return (b, g, a_sr, len(ldict), idx + 1)
    return None


def run_hunt3(rng: random.Random, near_cycle_best: dict[int, tuple[float, int, int, str]]):
    print("\n" + "=" * 98)
    print("HUNT 3 — CONVERGENT-CLOSE D FACTORIZATIONS, RECORD-LOW b(a) & DEEP NEAR-CYCLE HUNT")
    print("=" * 98)

    print("\n[Part 3A] Exact Factorizations, D/N Thresholds & Multiplicative Orders ord_p(2)")
    conv_cases = [
        ("(41, 65) [3n+d]", 41, 65, +1, True),
        ("(53, 84) [3n-d]", 53, 84, -1, True),
        ("(53, 85) [3n+d]", 53, 85, +1, True),
        ("(94, 149) [3n+d]", 94, 149, +1, False),
        ("(306, 485) [3n+d]", 306, 485, +1, False),
    ]
    for label, K, S, sign, full_fac in conv_cases:
        D = (1 << S) - (3**K) if sign == 1 else (3**K) - (1 << S)
        assert D > 0
        N = math.comb(S - 1, K - 1) // K
        d_over_n = D / N
        d_env = math.exp(DELTA_0 * math.log(D))
        if full_fac:
            facs = factorize(D)
            prod = 1
            for p, e in facs:
                prod *= p**e
            assert prod == D
            ords = [(p, mult_order(2, p)) for p, _ in facs]
            ord_str = ", ".join(f"ord_{p}(2)={o} ({(p-1)//o}x)" for p, o in ords)
            print(f"  {label:<18}: D = {D}")
            print(f"    Factorization = {fmt_factors(facs)}")
            print(f"    N(K,S) = {N:,}  |  D/N = {d_over_n:.4f}  |  D^delta_0 = {d_env:.4f}")
            print(f"    Orders: {ord_str}")
        else:
            rem = D
            small = []
            d = 2
            while d <= 1000000 and d * d <= rem:
                while rem % d == 0:
                    small.append(d)
                    rem //= d
                d += 1 if d == 2 else 2
            print(f"  {label:<18}: D_digits = {len(str(D))}, N = {N:.4e}, D/N = {d_over_n:.2f}, D^delta_0 = {d_env:.2f}")
            print(f"    Small factors (< 1e6): {small}  |  cofactor digits = {len(str(rem))}, prime={is_prime(rem)}")

    # --- Part 3B: Random strict-Raney prime-hit verification at (53, 84) ---
    print("\n[Part 3B] Prime-Divisor Equidistribution Check on 40,000 Random Strict-Raney (53, 84) Words")
    K, S = 53, 84
    D53 = 3**K - (1 << S)
    n_samp = 40000
    hits_11 = 0
    hits_467 = 0
    hits_5137 = 0
    min_b_rand = D53
    for _ in range(n_samp):
        comb = sorted(rng.sample(range(1, S), K - 1))
        A = [0] + comb + [S]
        a = [A[i + 1] - A[i] for i in range(K)]
        # Rotation does not change gcd(D, Q(a))
        Q = cyc_q(a, 3)
        if Q % 11 == 0:
            hits_11 += 1
        if Q % 467 == 0:
            hits_467 += 1
        if Q % 5137 == 0:
            hits_5137 += 1
        g = math.gcd(D53, Q)
        b = D53 // g
        if b < min_b_rand:
            min_b_rand = b
    print(
        f"  11|Q: {hits_11}/{n_samp} (exp {n_samp/11:.1f}, ratio {hits_11/(n_samp/11):.3f}) | "
        f"467|Q: {hits_467}/{n_samp} (exp {n_samp/467:.1f}, ratio {hits_467/(n_samp/467):.3f}) | "
        f"5137|Q: {hits_5137}/{n_samp} (exp {n_samp/5137:.1f}, ratio {hits_5137/(n_samp/5137):.3f}) | "
        f"rand min_b = {min_b_rand:,}"
    )

    # --- Part 3C: Exact 2-Stage CRT-MITM Record-Low b(a) Witnesses ---
    print("\n[Part 3C] Exact CRT-MITM Record-Low b(a) Cycle Witnesses (Direct Syracuse-Verified)")

    # 1. (53, 84) [3n - b]: target M = 11 * 467 * 657030219467 => b = 11,979,433
    t0 = time.time()
    res53 = two_stage_crt_mitm(
        K=53,
        S=84,
        sign=-1,
        m_small=11 * 467,
        m_big=657030219467,
        splits=((13, 21), (13, 21), (13, 21), (14, 21)),
        block_caps=(90000, 90000, 90000, 77520),
        left_target=1000000,
    )
    assert res53 is not None, "CRT-MITM (53, 84) failed to find hit!"
    b53, g53, a53, lsz53, chk53 = res53
    n0_53, nmin_53 = verify_syracuse_cycle(a53, b53, sign=-1)
    r53 = sum(1 for x in a53 if x >= 2)
    print(
        f"  (53, 84) [3n - b] ({time.time()-t0:.2f}s, L={lsz53:,}, R_chk={chk53:,}): "
        f"EXACT b = {b53:,} (gcd = {g53:,}, log b / log D = {math.log(b53)/math.log(D53):.4f}, runs r={r53})"
    )
    print(f"    Verified 53-step 3n - {b53} cycle! n_0 = {n0_53:,}, n_min = {nmin_53:,}")
    print(f"    Strict-Raney word a = {a53}")

    # 2. (53, 85) [3n + b]: target M = 963,226,723 => b = 20,039,290,957,242,383
    t1 = time.time()
    D53_85 = (1 << 85) - (3**53)
    res53_85 = one_stage_mitm(53, 85, +1, 963226723, 26, 42, 60000, 60000)
    assert res53_85 is not None, "MITM (53, 85) failed!"
    b85, g85, a85, lsz85, chk85 = res53_85
    n0_85, nmin_85 = verify_syracuse_cycle(a85, b85, sign=+1)
    r85 = sum(1 for x in a85 if x >= 2)
    print(
        f"  (53, 85) [3n + b] ({time.time()-t1:.2f}s, L={lsz85:,}, R_chk={chk85:,}): "
        f"EXACT b = {b85:,} (gcd = {g85:,}, log b / log D = {math.log(b85)/math.log(D53_85):.4f}, runs r={r85})"
    )
    print(f"    Verified 53-step 3n + {b85} cycle! n_0 = {n0_85:,}, n_min = {nmin_85:,}")

    # 3. (41, 65) [3n + b]: target M = 19 * 44,835,377,399 => b | 29 * 17,021 = 493,609
    t2 = time.time()
    D41 = (1 << 65) - (3**41)
    res41 = two_stage_crt_mitm(
        K=41,
        S=65,
        sign=+1,
        m_small=19,
        m_big=44835377399,
        splits=((10, 16), (10, 16), (10, 16), (11, 17)),
        block_caps=(5005, 5005, 5005, 8008),
        left_target=300000,
    )
    assert res41 is not None, "CRT-MITM (41, 65) failed!"
    b41, g41, a41, lsz41, chk41 = res41
    n0_41, nmin_41 = verify_syracuse_cycle(a41, b41, sign=+1)
    r41 = sum(1 for x in a41 if x >= 2)
    print(
        f"  (41, 65) [3n + b] ({time.time()-t2:.2f}s, L={lsz41:,}, R_chk={chk41:,}): "
        f"EXACT b = {b41:,} (gcd = {g41:,}, log b / log D = {math.log(b41)/math.log(D41):.4f}, runs r={r41})"
    )
    print(f"    Verified 41-step 3n + {b41} cycle! n_0 = {n0_41:,}, n_min = {nmin_41:,}")

    # --- Part 3D: Global Deep Near-Cycle Summary across Hunt 1 + Hunt 2 ---
    print("\n[Part 3D] Global Deep Near-Cycle Return Distance min_{k>=1} |C^k(x) - x| / x (Hunt 1 + Hunt 2)")
    print(f"  {'L':>4} {'min_rel_dist':>14} {'log2(1/rel)':>12} {'at_step':>8}  {'Closest |3^k/2^s - 1|':>26}  Source")
    for L in (64, 128, 256, 512):
        rel, step, x, src = near_cycle_best[L]
        bits_close = -math.log2(rel) if rel > 0 else float("inf")
        k_approx = int(round(step / LOG2_3))
        conv_gap = abs((3**k_approx) / (1 << step) - 1.0)
        print(
            f"  {L:>4} {rel:>14.6e} {bits_close:>12.2f} {step:>8}  "
            f"({k_approx},{step}): {conv_gap:.6e}  {src}"
        )


# ---------------------------------------------------------------------------
# Hunt 4: Positive Control Validation on 5n + 1
# ---------------------------------------------------------------------------

def run_hunt4(rng: random.Random):
    print("\n" + "=" * 98)
    print("HUNT 4 — POSITIVE CONTROL VALIDATION ON 5n + 1 (CONFIRMING ZERO FALSE NEGATIVES)")
    print("=" * 98)

    # 1. Small-integer exact cycle & escape detection on 5n + 1 (x = 3..99 odd)
    cycles_found = []
    escapes_small = 0
    ones_small = 0
    for x0 in range(3, 100, 2):
        sig, tau1, max_x, min_rel, min_step, status, x_end = eval_orbit_fast(x0, 2000, mult=5, add=1)
        if status == "CYCLE":
            cycles_found.append((x0, x_end, min_step, min_rel))
        elif status == "ESCAPED":
            escapes_small += 1
        else:
            ones_small += 1
    cyc_starts = [x0 for x0, _, _, _ in cycles_found]
    assert 13 in cyc_starts and 17 in cyc_starts, f"Failed to detect 5n+1 cycles 13, 17: {cyc_starts}"
    assert escapes_small > 0, "Failed to detect escaping 5n+1 orbits!"
    print(
        f"  Small-seed 5n+1 control (odd 3..99, cap=2000): "
        f"ONE={ones_small}, CYCLE={len(cycles_found)} (seeds={cyc_starts[:8]}...), ESCAPED={escapes_small}"
    )

    # 2. Deep L = 64 5n+1 hunter (structured + random + evolutionary, cap = 50*64 = 3200)
    L = 64
    cap = 50 * L
    pow2L = 1 << L
    test_sets = {
        "5n+1_rand_odd(L=64)": [rng.getrandbits(L) | (1 << (L - 1)) | 1 for _ in range(100)],
        "5n+1_c*2^64-1": [c * pow2L - 1 for c in range(1, 33)],
        "5n+1_5adic_cyc13_lift": [
            rational_cycle_truncation(cycle_parity_word(13, 5, 1), L, mult=5, add=1),
            rational_cycle_truncation(cycle_parity_word(17, 5, 1), L, mult=5, add=1),
        ],
    }
    print(f"\n  Deep L = 64 5n+1 control (cap = {cap} compressed steps):")
    print(f"  {'Family':<24} {'N':>4} {'ONE':>4} {'CYC':>4} {'ESC':>4} {'med_log2(x_end)/L':>18} {'max_pk/L':>10}")
    for fname, seeds in test_sets.items():
        c_one = c_cyc = c_esc = 0
        end_ratios = []
        max_pk = 0.0
        for x0 in seeds:
            sig, tau1, max_x, min_rel, min_step, status, x_end = eval_orbit_fast(x0, cap, mult=5, add=1)
            lx = log2_int(x0)
            pk = log2_int(max_x) / lx
            if pk > max_pk:
                max_pk = pk
            if status == "ONE":
                c_one += 1
            elif status == "CYCLE":
                c_cyc += 1
            else:
                c_esc += 1
                end_ratios.append(log2_int(x_end) / lx)
        med_end = statistics.median(end_ratios) if end_ratios else 0.0
        print(f"  {fname:<24} {len(seeds):>4} {c_one:>4} {c_cyc:>4} {c_esc:>4} {med_end:>18.3f} {max_pk:>10.3f}")
        assert c_esc > 0, f"5n+1 deep control {fname} should flag escaping orbits!"


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    t_start = time.time()
    run_unit_tests()
    print(f"Unit tests passed (1,000 random orbit cross-checks + 2-adic/Wave 46/neg-cycle checks) in {time.time() - t_start:.2f}s.\n")

    rng = random.Random(50502026)
    near_cycle_best, _, _ = run_hunt1(rng)
    run_hunt2(rng, near_cycle_best)
    run_hunt3(rng, near_cycle_best)
    run_hunt4(rng)

    elapsed = time.time() - t_start
    print("\n" + "=" * 98)
    print(f"WAVE 50 TRACK 2 COUNTEREXAMPLE HUNTER COMPLETE — Total runtime: {elapsed:.2f}s (exit 0)")
    print("=" * 98)


if __name__ == "__main__":
    main()
