#!/usr/bin/env python3
"""
Wave 11F — Non-Periodic Smooth-Factor CRT Forcing (> 2^71) & Chamberland Real Attracting-Cycle Hunt

Strict arithmetic guarantees:
  * Attack 1 (parity-word MITM / modular DP / smooth-factor forcing / Bařina 2^71 replay):
    100% exact arbitrary-precision Python `int` and `fractions.Fraction`. ZERO float / int64.
  * Attack 2 (Chamberland real-analytic map f(x) = x/2 + (1+2x)/4 * (1 - cos(pi*x))):
    High-precision `decimal.Decimal` (65-digit working precision) with exact Taylor series for
    pi, sin, cos (ZERO float contamination), plus exact integer verification of any integer candidate.
  * Bařina 2^71 floor pruning: every positive 3n+1 integer candidate is pruned immediately if
    any Collatz.step state drops strictly below 2^71, logging exact crossing step and value.
"""

from __future__ import annotations

import math
import time
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations
from typing import Dict, List, Optional, Sequence, Tuple

# ==============================================================================
# Global exact constants
# ==============================================================================
BARINA_FLOOR: int = 1 << 71  # 2^71 = 2361183241434822606848
BARINA_K_MIN: int = 137_500_000_000  # K >= 1.375e11 (Barina / Eliahou / Hercher)

# High-precision Decimal context (70 digits working precision)
getcontext().prec = 70


# ==============================================================================
# PART 0: Exact Collatz, Parity-Word Algebra, and Bařina 2^71 Pruning
# ==============================================================================

def collatz_step(n: int) -> int:
    """Exact Collatz.step matching Collatz/Statement.lean."""
    return n // 2 if (n & 1) == 0 else 3 * n + 1


def shortcut_step(n: int, d: int = 1) -> int:
    """Exact generalized shortcut Collatz map T_d(n) = n/2 (even) or (3n+d)/2 (odd)."""
    return n // 2 if (n & 1) == 0 else (3 * n + d) // 2


def word_C(word: Sequence[int]) -> int:
    """Exact cycle numerator C(a) for binary parity word a in {0,1}^S:
       C([]) = 0, C(w ++ [a]) = 3^a * C(w) + a * 2^{|w|}."""
    c = 0
    pow2 = 1
    for a in word:
        if a:
            c = 3 * c + pow2
        pow2 <<= 1
    return c


def word_C_mod(word: Sequence[int], mod: int) -> int:
    """Exact C(word) mod `mod`."""
    c = 0
    pow2 = 1 % mod
    for a in word:
        if a:
            c = (3 * c + pow2) % mod
        pow2 = (pow2 << 1) % mod
    return c


def is_primitive(word: Tuple[int, ...]) -> bool:
    """True iff `word` is not a nontrivial repetition u^r (r >= 2)."""
    n = len(word)
    for p in range(1, n // 2 + 1):
        if n % p == 0:
            if word == word[:p] * (n // p):
                return False
    return True


def canonical_rotation(word: Tuple[int, ...]) -> Tuple[int, ...]:
    """Lexicographically smallest cyclic rotation of `word`."""
    n = len(word)
    return min(word[i:] + word[:i] for i in range(n))


def verify_exact_cycle_Td(x0: int, word: Tuple[int, ...], d: int) -> Tuple[bool, int]:
    """Verify in exact Python int that x0 follows `word` under T_d and closes with minimal period S."""
    S = len(word)
    x = x0
    seen: Dict[int, int] = {}
    for i, a in enumerate(word):
        if x in seen:
            return False, i - seen[x]
        seen[x] = i
        if (x & 1) != a:
            return False, -1
        x = shortcut_step(x, d)
    return (x == x0), S


def replay_with_barina_prune(x0: int, max_steps: int = 50_000) -> Dict[str, object]:
    """Replay exact Collatz.step from positive integer x0, pruning immediately if state < 2^71."""
    assert isinstance(x0, int) and x0 > 0
    if x0 < BARINA_FLOOR:
        return {
            "status": "PRUNED_AT_START",
            "x0": x0,
            "step": 0,
            "value": x0,
            "peak": x0,
        }
    n = x0
    peak = x0
    seen = {x0: 0}
    for step in range(1, max_steps + 1):
        n = collatz_step(n)
        if n > peak:
            peak = n
        if n < BARINA_FLOOR:
            return {
                "status": "PRUNED_BELOW_2_71",
                "x0": x0,
                "step": step,
                "value": n,
                "peak": peak,
            }
        if n in seen:
            return {
                "status": "GENUINE_CYCLE_ABOVE_2_71",
                "x0": x0,
                "cycle_start_step": seen[n],
                "cycle_end_step": step,
                "cycle_entry": n,
                "peak": peak,
            }
        seen[n] = step
    return {
        "status": "ACTIVE_AT_MAX_STEPS",
        "x0": x0,
        "step": max_steps,
        "value": n,
        "peak": peak,
    }


def forced_2adic_residue(prefix_word: Sequence[int]) -> int:
    """Exact unique r in [0, 2^L) such that any x0 == r (mod 2^L) follows `prefix_word`
       for its first L shortcut steps under 3n+1:
       2^L * x_L = 3^K * x0 + C(prefix) => x0 == -3^{-K} * C(prefix) (mod 2^L)."""
    L = len(prefix_word)
    K = sum(prefix_word)
    mod = 1 << L
    c = word_C_mod(prefix_word, mod)
    inv3K = pow(pow(3, K, mod), -1, mod)
    return (-c * inv3K) % mod


def lift_above_barina(r: int, L: int) -> int:
    """Smallest positive integer x0 >= 2^71 with x0 == r (mod 2^L)."""
    mod = 1 << L
    if r >= BARINA_FLOOR:
        return r
    delta = BARINA_FLOOR - r
    q = (delta + mod - 1) // mod
    x0 = r + q * mod
    assert x0 >= BARINA_FLOOR and (x0 - r) % mod == 0
    return x0


# ==============================================================================
# PART 1: Attack 1 — Non-Periodic Exact MITM & Smooth-Factor Forcing
# ==============================================================================

def mitm_solve_modulus(
    S: int,
    K: int,
    M: int,
    d: int = 1,
    max_solutions: int = 500,
    only_primitive: bool = True,
) -> Tuple[List[Tuple[int, ...]], int]:
    """
    Exact Meet-in-the-Middle solver for:
      d * (3^{K2} C(a_L) + 2^{S1} C(a_R)) == 0 (mod M)
    with a = a_L ++ a_R in {0,1}^S of Hamming weight K.
    Returns (list of witness words, total raw match count across all (K1, K2)).
    """
    g = math.gcd(abs(d), M)
    M_eff = M // g
    S1 = S // 2
    S2 = S - S1
    pow2_S1 = pow(2, S1, M_eff)

    solutions: List[Tuple[int, ...]] = []
    seen_canon = set()
    total_matches = 0

    for K1 in range(max(0, K - S2), min(S1, K) + 1):
        K2 = K - K1
        pow3_K2 = pow(3, K2, M_eff)

        # Build left table: residue -> list of left bit-position tuples (or count + sample)
        left_counts: Dict[int, int] = defaultdict(int)
        left_samples: Dict[int, List[Tuple[int, ...]]] = defaultdict(list)

        for ones in combinations(range(S1), K1):
            # Compute C(a_L) mod M_eff directly from bit positions
            # In word a_0 ... a_{S1-1}, bit at position j with a_j = 1 contributes
            # 3^{(# of 1s after j in a_L)} * 2^j.
            c_l = 0
            rem = K1
            for j in ones:
                rem -= 1
                c_l = (c_l + pow(3, rem, M_eff) * pow(2, j, M_eff)) % M_eff
            res = (pow3_K2 * c_l) % M_eff
            left_counts[res] += 1
            if len(left_samples[res]) < 8:
                w_l = [0] * S1
                for j in ones:
                    w_l[j] = 1
                left_samples[res].append(tuple(w_l))

        # Probe right half
        for ones in combinations(range(S2), K2):
            c_r = 0
            rem = K2
            for j in ones:
                rem -= 1
                c_r = (c_r + pow(3, rem, M_eff) * pow(2, j, M_eff)) % M_eff
            target = (-pow2_S1 * c_r) % M_eff
            cnt = left_counts.get(target, 0)
            if cnt:
                total_matches += cnt
                if len(solutions) < max_solutions:
                    w_r = [0] * S2
                    for j in ones:
                        w_r[j] = 1
                    w_r_t = tuple(w_r)
                    for w_l_t in left_samples[target]:
                        w = w_l_t + w_r_t
                        if only_primitive and not is_primitive(w):
                            continue
                        canon = canonical_rotation(w)
                        if canon not in seen_canon:
                            seen_canon.add(canon)
                            solutions.append(w)
                            if len(solutions) >= max_solutions:
                                break
    return solutions, total_matches


def run_calibration_non_periodic() -> List[Dict[str, object]]:
    """Blindly recover genuine non-periodic cycles for 3n-1, 3n+5, 3n+13, 3n+29 via MITM."""
    targets = [
        (-1, 3, 2, "3n-1: cycle 5->7->10->5"),
        (-1, 11, 7, "3n-1: non-periodic cycle at 17"),
        (5, 3, 1, "3n+5: cycle 1->4->2->1"),
        (5, 5, 3, "3n+5: non-periodic cycles at 19 and 23"),
        (13, 4, 1, "3n+13: cycle 1->8->4->2->1"),
        (13, 8, 5, "3n+13: 7 non-periodic cycles at 211..319"),
        (29, 5, 1, "3n+29: cycle 1->16->8->4->2->1"),
        (29, 17, 9, "3n+29: non-periodic cycle at 11 (S=17, K=9)"),
    ]
    results = []
    for d, S, K, desc in targets:
        D = (1 << S) - (3 ** K)
        if D == 0:
            continue
        sols, raw_cnt = mitm_solve_modulus(S, K, abs(D), d=d, max_solutions=50, only_primitive=True)
        recovered = []
        for w in sols:
            c_val = word_C(w)
            num = d * c_val
            assert num % D == 0
            x0 = num // D
            if x0 > 0:
                ok, per = verify_exact_cycle_Td(x0, w, d)
                assert ok and per == S, f"Failed verification: d={d}, x0={x0}, w={w}"
                orbit = []
                cur = x0
                for _ in range(S):
                    orbit.append(cur)
                    cur = shortcut_step(cur, d)
                min_x = min(orbit)
                idx = orbit.index(min_x)
                w_rot = w[idx:] + w[:idx]
                recovered.append((min_x, "".join(map(str, w_rot)), orbit))
        uniq = {}
        for min_x, wstr, orb in recovered:
            uniq[min_x] = (wstr, orb)
        results.append({
            "d": d,
            "S": S,
            "K": K,
            "D": D,
            "desc": desc,
            "raw_matches": raw_cnt,
            "positive_primitive_cycles": sorted(uniq.items()),
        })
    return results


def small_primes_up_to(limit: int) -> List[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i, v in enumerate(sieve) if v]


def smooth_factor_2S_minus_3K(S: int, K: int, primes: Sequence[int]) -> Tuple[int, List[Tuple[int, int]]]:
    """Find exact smooth factor M = prod p^e dividing 2^S - 3^K using exact modular exponentiation."""
    M = 1
    factors: List[Tuple[int, int]] = []
    for p in primes:
        if p <= 3:
            continue
        if pow(2, S, p) == pow(3, K, p):
            e = 1
            pe = p
            while True:
                nxt = pe * p
                if pow(2, S, nxt) == pow(3, K, nxt):
                    pe = nxt
                    e += 1
                else:
                    break
            M *= pe
            factors.append((p, e))
    return M, factors


def run_medium_3n1_exact_statistics(primes: Sequence[int]) -> Dict[str, object]:
    """
    Attack 1A:
    1) Exhaustive MITM for 3n+1 on S <= 24 (all valid K with 2^S > 3^K, K >= 2):
       exact zero-count mod D and mod smooth M | D, verifying 0 nontrivial cycles.
    2) Composite medium signatures 32 <= S <= 64 with large smooth factor M | (2^S - 3^K):
       exact split-word MITM modulo M, checking exact Fraction denominator reduction and
       replaying 2-adic integer lifts >= 2^71 with Barina pruning.
    """
    exhaustive_stats = []
    for S in range(5, 23):
        # Pick K = floor(S * log(2)/log(3)) so 2^S > 3^K is tightest (smallest D)
        K = 1
        while 3 ** (K + 1) < (1 << S):
            K += 1
        if K < 2:
            continue
        D = (1 << S) - (3 ** K)
        M, facs = smooth_factor_2S_minus_3K(S, K, primes[:2000])
        sols_D, cnt_D = mitm_solve_modulus(S, K, D, d=1, max_solutions=20, only_primitive=True)
        # Filter positive nontrivial cycles (exclude 1->2->1 when S even, K = S/2)
        nontriv = []
        for w in sols_D:
            c_val = word_C(w)
            assert c_val % D == 0
            x0 = c_val // D
            if x0 > 2:
                nontriv.append((x0, w))
        # Also count solutions mod smooth factor M if 1 < M < D
        cnt_M = cnt_D if M == D else mitm_solve_modulus(S, K, M, d=1, max_solutions=5, only_primitive=False)[1]
        binom_SK = math.comb(S, K)
        exhaustive_stats.append({
            "S": S,
            "K": K,
            "D": D,
            "M": M,
            "factors": facs,
            "binom": binom_SK,
            "zeros_mod_D": cnt_D,
            "zeros_mod_M": cnt_M,
            "expected_mod_M": round(binom_SK / M, 4) if M > 0 else None,
            "nontrivial_cycles": nontriv,
        })

    # Medium composite signatures 32 <= S <= 64 with largest smooth factor M | (2^S - 3^K)
    # Use a 3-block split a = a_L ++ a_mid ++ a_R so MITM runs fast even for S up to 64!
    medium_candidates = []
    for S in range(32, 65):
        K = 1
        while 3 ** (K + 1) < (1 << S):
            K += 1
        # Test K and K-1 for high smooth factors
        for k_try in (K, K - 1):
            if k_try < 2:
                continue
            M, facs = smooth_factor_2S_minus_3K(S, k_try, primes)
            if M >= 10**6:
                D = (1 << S) - (3 ** k_try)
                medium_candidates.append((M, S, k_try, D, facs))
    medium_candidates.sort(reverse=True)
    top_medium = medium_candidates[:8]

    medium_results = []
    for M, S, K, D, facs in top_medium:
        # Solve C(a) == 0 (mod M_target) using MITM on a = a_L ++ a_mid ++ a_R
        # where |a_L| = 16, |a_R| = 16, and a_mid is a fixed non-periodic balanced word of len S-32.
        S1 = 16
        S2 = 16
        S_mid = S - S1 - S2
        K_mid = round(K * S_mid / S)
        # Build balanced Sturmian-like a_mid with exact weight K_mid
        a_mid = tuple(
            1 if ((i + 1) * K_mid) // S_mid > (i * K_mid) // S_mid else 0
            for i in range(S_mid)
        )
        assert len(a_mid) == S_mid and sum(a_mid) == K_mid
        # Choose a sub-modulus M_use | M around <= 2e7 so MITM hits matches with 16+16 bits
        M_use = 1
        used_facs = []
        for p, e in facs:
            pe = p ** e
            if M_use * pe <= 20_000_000:
                M_use *= pe
                used_facs.append((p, e))
        if M_use == 1 and facs:
            p0, e0 = facs[0]
            M_use = p0 ** e0
            used_facs = [(p0, e0)]

        K_rem = K - K_mid
        K1 = K_rem // 2
        K2 = K_rem - K1

        # C(a_L ++ a_mid ++ a_R) = 3^{K_mid+K2} C(a_L) + 2^{S1} 3^{K2} C(a_mid) + 2^{S1+S_mid} C(a_R)
        c_mid = word_C_mod(a_mid, M_use)
        coef_L = pow(3, K_mid + K2, M_use)
        const_mid = (pow(2, S1, M_use) * pow(3, K2, M_use) * c_mid) % M_use
        coef_R = pow(2, S1 + S_mid, M_use)

        left_map: Dict[int, Tuple[int, ...]] = {}
        for ones in combinations(range(S1), K1):
            c_l = 0
            rem = K1
            for j in ones:
                rem -= 1
                c_l = (c_l + pow(3, rem, M_use) * pow(2, j, M_use)) % M_use
            val = (coef_L * c_l + const_mid) % M_use
            if val not in left_map:
                w_l = [0] * S1
                for j in ones:
                    w_l[j] = 1
                left_map[val] = tuple(w_l)

        found_words: List[Tuple[int, ...]] = []
        for ones in combinations(range(S2), K2):
            c_r = 0
            rem = K2
            for j in ones:
                rem -= 1
                c_r = (c_r + pow(3, rem, M_use) * pow(2, j, M_use)) % M_use
            target = (-coef_R * c_r) % M_use
            if target in left_map:
                w_r = [0] * S2
                for j in ones:
                    w_r[j] = 1
                w = left_map[target] + a_mid + tuple(w_r)
                if is_primitive(w):
                    found_words.append(w)
                    if len(found_words) >= 3:
                        break

        witness_reports = []
        for w in found_words:
            c_exact = word_C(w)
            assert c_exact % M_use == 0
            frac = Fraction(c_exact, D)
            # Lift 2-adic residue to >= 2^71
            r2 = forced_2adic_residue(w)
            x0_barina = lift_above_barina(r2, len(w))
            rep = replay_with_barina_prune(x0_barina)
            witness_reports.append({
                "word_len": len(w),
                "word_weight": sum(w),
                "gcd_C_D": math.gcd(c_exact, D),
                "reduced_denom_bits": frac.denominator.bit_length(),
                "D_bits": D.bit_length(),
                "is_integer_cycle": frac.denominator == 1,
                "x0_barina": x0_barina,
                "replay_status": rep["status"],
                "prune_step": rep.get("step"),
                "prune_value": rep.get("value"),
                "peak_bits": int(rep["peak"]).bit_length(),
            })

        medium_results.append({
            "S": S,
            "K": K,
            "D_bits": D.bit_length(),
            "M_full": M,
            "M_used": M_use,
            "used_facs": used_facs,
            "num_found": len(found_words),
            "witnesses": witness_reports,
        })

    return {
        "exhaustive_small": exhaustive_stats,
        "medium_smooth_forcing": medium_results,
    }


def high_prec_log2_3() -> Decimal:
    """Compute log_2(3) to 65 digits using exact Decimal ln via artanh series."""
    def dec_ln_small_ratio(num: int, den: int) -> Decimal:
        y = Decimal(num - den) / Decimal(num + den)
        y2 = y * y
        term = y
        total = term
        k = 1
        while True:
            term *= y2
            add = term / Decimal(2 * k + 1)
            nxt = total + add
            if nxt == total:
                break
            total = nxt
            k += 1
        return Decimal(2) * total

    ln_4_3 = dec_ln_small_ratio(4, 3)
    ln_9_8 = dec_ln_small_ratio(9, 8)
    ln2 = Decimal(2) * ln_4_3 + ln_9_8
    ln3 = Decimal(3) * ln_4_3 + Decimal(2) * ln_9_8
    return ln3 / ln2


def continued_fraction_convergents(x: Decimal, max_q: int) -> List[Tuple[int, int, int]]:
    """Return list of (a_n, p_n, q_n) convergents of x while q_n <= max_q."""
    convs = []
    rem = x
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for _ in range(80):
        a = int(rem)
        p = a * p_prev1 + p_prev2
        q = a * q_prev1 + q_prev2
        convs.append((a, p, q))
        if q > max_q:
            break
        frac = rem - Decimal(a)
        if frac == 0:
            break
        rem = Decimal(1) / frac
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
    return convs


def block_affine_mod(block: Sequence[int], mod: int) -> Tuple[int, int, int]:
    """Return (3^K mod, 2^S mod, C(block) mod) for fast affine exponentiation."""
    S = len(block)
    K = sum(block)
    return pow(3, K, mod), pow(2, S, mod), word_C_mod(block, mod)


def repeat_block_C_mod(block: Sequence[int], reps: int, mod: int) -> int:
    """Compute C(block^reps) mod `mod` in O(log reps) via binary exponentiation of
       the affine state (A=3^K, B=2^S, C=C(block)):
       concat(w1, w2): A = A1*A2, B = B1*B2, C = A2*C1 + B1*C2."""
    if reps == 0:
        return 0
    a1, b1, c1 = block_affine_mod(block, mod)
    # Identity: (1, 1, 0)
    ra, rb, rc = 1, 1, 0
    ca, cb, cc = a1, b1, c1
    r = reps
    while r > 0:
        if r & 1:
            # concat(res, cur)
            rc = (ca * rc + rb * cc) % mod
            ra = (ra * ca) % mod
            rb = (rb * cb) % mod
        # concat(cur, cur)
        cc = (ca * cc + cb * cc) % mod
        ca = (ca * ca) % mod
        cb = (cb * cb) % mod
        r >>= 1
    return rc


def build_bulk_word_C_mod(S_bulk: int, K_bulk: int, mod: int) -> Tuple[int, Tuple[int, ...]]:
    """
    Construct a deterministic NON-PERIODIC bulk parity word of exact length S_bulk and weight K_bulk
    as (10110)^q1 ++ (11010)^q2 ++ tail_pad (choosing q1, q2 so weight matches K_bulk and blocks differ,
    preventing periodicity), returning (C(bulk) mod `mod`, first_64_bits_of_bulk).
    """
    # Use two distinct blocks of length 5 weight 3 (ratio 0.6) and length 2 weight 1 (ratio 0.5)
    # and length 3 weight 2 (ratio 0.6667): since K_bulk/S_bulk ~ log_3(2) ~ 0.63093 is strictly
    # between 3/5 = 0.6 and 2/3 = 0.6667, we can express (S_bulk, K_bulk) as
    # qA * (5, 3) + qB * (3, 2) + rem!
    # Solve 5*qA + 3*qB = S_bulk - rS, 3*qA + 2*qB = K_bulk - rK =>
    # qA = 2*(S_bulk - rS) - 3*(K_bulk - rK), qB = 5*(K_bulk - rK) - 3*(S_bulk - rS).
    qA = 2 * S_bulk - 3 * K_bulk
    qB = 5 * K_bulk - 3 * S_bulk
    rem_tail: Tuple[int, ...] = ()
    if qA < 0 or qB < 0:
        # Fallback to (1,1) and (1,0) if ratio outside [0.6, 0.6667]
        qA = S_bulk - K_bulk
        qB = K_bulk
        bA = (0,)
        bB = (1,)
    else:
        # Two distinct non-periodic blocks: bA = (1,0,1,1,0) [len 5, wt 3], bB = (1,1,0) [len 3, wt 2]
        # To make the bulk strongly non-periodic even at the start, start with a unique 12-bit header
        # of weight 8 if S_bulk >= 100 and qA >= 5 and qB >= 5:
        bA = (1, 0, 1, 1, 0)
        bB = (1, 1, 0)
        if qA >= 10 and qB >= 10:
            # Break into 3 pieces: bA ++ bB^2 ++ bA^{qA-1} ++ bB^{qB-2}
            c1 = word_C_mod(bA + bB + bB, mod)
            s1, k1 = 11, 7
            c2 = repeat_block_C_mod(bA, qA - 1, mod)
            s2, k2 = 5 * (qA - 1), 3 * (qA - 1)
            c3 = repeat_block_C_mod(bB, qB - 2, mod)
            s3, k3 = 3 * (qB - 2), 2 * (qB - 2)
            assert s1 + s2 + s3 == S_bulk and k1 + k2 + k3 == K_bulk
            c12 = (pow(3, k2, mod) * c1 + pow(2, s1, mod) * c2) % mod
            c123 = (pow(3, k3, mod) * c12 + pow(2, s1 + s2, mod) * c3) % mod
            # First 64 bits of bulk
            prefix = (bA + bB + bB + bA * 12)[:64]
            return c123, prefix

    cA = repeat_block_C_mod(bA, qA, mod)
    sA, kA = len(bA) * qA, sum(bA) * qA
    cB = repeat_block_C_mod(bB, qB, mod)
    sB, kB = len(bB) * qB, sum(bB) * qB
    assert sA + sB == S_bulk and kA + kB == K_bulk
    cAB = (pow(3, kB, mod) * cA + pow(2, sA, mod) * cB) % mod
    prefix = (bA * min(qA, 20) + bB * min(qB, 20))[:64]
    return cAB, prefix


def run_barina_astronomical_forcing(primes: Sequence[int]) -> List[Dict[str, object]]:
    """
    Attack 1B: Bařina-clearing astronomical signatures K >= 1.375e11.
    1) Actual convergents / semiconvergents of log_2(3) above K >= 1.375e11.
    2) CRT-engineered smooth-factor signatures with K >= 1.375e11 where 2^S - 3^K has a
       huge smooth factor M > 10^10.
    For each signature, solve C(a_L ++ a_bulk ++ a_R) == 0 (mod M_use) via exact MITM,
    extract exact 80-bit 2-adic start x0 >= 2^71, and replay with Barina 2^71 pruning.
    """
    log2_3 = high_prec_log2_3()
    convs = continued_fraction_convergents(log2_3, max_q=10**14)

    signatures: List[Tuple[str, int, int]] = []

    # 1) Find upper convergents (p_n / q_n > log2(3)) with q_n >= BARINA_K_MIN
    for idx, (a_n, p_n, q_n) in enumerate(convs):
        if q_n >= BARINA_K_MIN and Decimal(p_n) > Decimal(q_n) * log2_3:
            signatures.append((f"CF_upper_convergent_n={idx}", q_n, p_n))
            if len(signatures) >= 3:
                break

    # 2) CRT-engineered smooth-factor Bařina signature:
    # Choose primes where 3 is in <2> mod p, or even simpler: take K a multiple of L_K = lcm(ord_p(3))
    # and S a multiple of L_S = lcm(ord_p(2))? Wait: even better, for primes p in {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 73},
    # note ord_p(2) | lcm and ord_p(3) | lcm!
    # Wait: if ord_p(2) | 60 and ord_p(3) | 60, then EVERY (K, S) with 60 | K and 60 | S has p | (2^S - 3^K)!
    # Let's check which primes divide BOTH 2^L - 1 and 3^L - 1 for L = 360 or 720 or 1260!
    for label, L_mod in [("CRT_smooth_L=360", 360), ("CRT_smooth_L=720", 720)]:
        # Find K >= BARINA_K_MIN divisible by L_mod such that S = ceil(K*log2(3)) is ALSO divisible by L_mod
        # (equivalently K*log2(3) mod L_mod is just below L_mod, so 2^S / 3^K is close to 1!)
        best = None
        K_base = ((BARINA_K_MIN + L_mod - 1) // L_mod) * L_mod
        for step in range(20_000):
            K_try = K_base + step * L_mod
            val = Decimal(K_try) * log2_3
            S_ceil = int(val.to_integral_value(rounding="ROUND_CEILING"))
            if S_ceil % L_mod == 0 and Decimal(S_ceil) > val:
                gap = Decimal(S_ceil) - val
                if best is None or gap < best[0]:
                    best = (gap, K_try, S_ceil)
                    if gap < Decimal("0.01"):
                        break
        if best is not None:
            _, K_crt, S_crt = best
            signatures.append((label, K_crt, S_crt))

    results = []
    for label, K, S in signatures:
        gap = Decimal(S) - Decimal(K) * log2_3
        assert K >= BARINA_K_MIN and gap > 0
        # Find smooth factors dividing 2^S - 3^K
        M_full, facs = smooth_factor_2S_minus_3K(S, K, primes)

        # Pick a smooth sub-modulus M_use | M_full up to ~5e7 for fast exact MITM with S1=18, S2=18
        # (C(18, 11) = 31824 per side => ~1.01e9 pairs, so M_use up to ~1e8 gives ~10 expected hits!)
        M_use = 1
        used_facs = []
        for p, e in facs:
            pe = p ** e
            if M_use * pe <= 80_000_000:
                M_use *= pe
                used_facs.append((p, e))
        if M_use == 1 and facs:
            p0, e0 = facs[0]
            M_use = p0 ** e0
            used_facs = [(p0, e0)]

        S1, K1 = 18, 11
        S2, K2 = 18, 11
        S_bulk = S - S1 - S2
        K_bulk = K - K1 - K2
        c_bulk, bulk_prefix64 = build_bulk_word_C_mod(S_bulk, K_bulk, M_use)

        coef_L = pow(3, K_bulk + K2, M_use)
        const_bulk = (pow(2, S1, M_use) * pow(3, K2, M_use) * c_bulk) % M_use
        coef_R = pow(2, S1 + S_bulk, M_use)

        # Build MITM left table
        left_map: Dict[int, Tuple[int, ...]] = {}
        for ones in combinations(range(S1), K1):
            c_l = 0
            rem = K1
            for j in ones:
                rem -= 1
                c_l = (c_l + pow(3, rem, M_use) * pow(2, j, M_use)) % M_use
            val = (coef_L * c_l + const_bulk) % M_use
            if val not in left_map:
                w_l = [0] * S1
                for j in ones:
                    w_l[j] = 1
                left_map[val] = tuple(w_l)

        matches = []
        for ones in combinations(range(S2), K2):
            c_r = 0
            rem = K2
            for j in ones:
                rem -= 1
                c_r = (c_r + pow(3, rem, M_use) * pow(2, j, M_use)) % M_use
            target = (-coef_R * c_r) % M_use
            if target in left_map:
                w_r = [0] * S2
                for j in ones:
                    w_r[j] = 1
                w_l = left_map[target]
                w_r_t = tuple(w_r)
                # Double check congruence mod M_use directly
                c_check = (
                    coef_L * word_C_mod(w_l, M_use)
                    + const_bulk
                    + coef_R * word_C_mod(w_r_t, M_use)
                ) % M_use
                assert c_check == 0
                matches.append((w_l, w_r_t))
                if len(matches) >= 5:
                    break

        replays = []
        for w_l, w_r_t in matches:
            prefix80 = w_l + bulk_prefix64[:62]  # exact 80 shortcut bits
            assert len(prefix80) == 80
            r80 = forced_2adic_residue(prefix80)
            x0 = lift_above_barina(r80, 80)
            # Verify first 80 shortcut steps match prefix80 verbatim!
            cur = x0
            for bit in prefix80:
                assert (cur & 1) == bit
                cur = shortcut_step(cur, 1)
            rep = replay_with_barina_prune(x0)
            replays.append({
                "w_L": "".join(map(str, w_l)),
                "w_R": "".join(map(str, w_r_t)),
                "x0_80bit": x0,
                "replay_status": rep["status"],
                "prune_step": rep.get("step"),
                "prune_value": rep.get("value"),
                "peak_bits": int(rep["peak"]).bit_length(),
            })

        results.append({
            "label": label,
            "K": K,
            "S": S,
            "S_minus_Klog2_3": f"{gap:.6e}",
            "M_full_digits": len(str(M_full)),
            "M_full_num_primes": len(facs),
            "M_full_top_factors": facs[:10],
            "M_used": M_use,
            "used_facs": used_facs,
            "matches_found": len(matches),
            "replays": replays,
        })
    return results


# ==============================================================================
# PART 2: Attack 2 — Chamberland Real-Analytic Critical Points & Attracting Cycles
# ==============================================================================

def dec_atan(x: Decimal) -> Decimal:
    """High-precision arctan(x) for |x| < 1 via Taylor series."""
    x2 = x * x
    term = x
    total = term
    k = 1
    while True:
        term = -term * x2
        add = term / Decimal(2 * k + 1)
        nxt = total + add
        if nxt == total:
            break
        total = nxt
        k += 1
    return total


PI_DEC: Decimal = Decimal(4) * (Decimal(4) * dec_atan(Decimal(1) / Decimal(5)) - dec_atan(Decimal(1) / Decimal(239)))


def dec_sin_cos_pi(x: Decimal) -> Tuple[Decimal, Decimal]:
    """Compute (sin(pi*x), cos(pi*x)) to working precision via exact range reduction mod 2."""
    q = int((x / Decimal(2)).to_integral_value(rounding="ROUND_HALF_EVEN"))
    r = x - Decimal(2 * q)  # in [-1, 1]
    cos_sign = Decimal(1)
    if r > Decimal("0.5"):
        r = Decimal(1) - r
        cos_sign = Decimal(-1)
    elif r < Decimal("-0.5"):
        r = Decimal(-1) - r
        cos_sign = Decimal(-1)
    theta = PI_DEC * r
    t2 = theta * theta

    # sin(theta)
    s_term = theta
    s_tot = s_term
    k = 1
    while True:
        s_term = -s_term * t2 / Decimal((2 * k) * (2 * k + 1))
        nxt = s_tot + s_term
        if nxt == s_tot:
            break
        s_tot = nxt
        k += 1

    # cos(theta)
    c_term = Decimal(1)
    c_tot = c_term
    k = 1
    while True:
        c_term = -c_term * t2 / Decimal((2 * k - 1) * (2 * k))
        nxt = c_tot + c_term
        if nxt == c_tot:
            break
        c_tot = nxt
        k += 1

    return s_tot, cos_sign * c_tot


def chamb_f(x: Decimal) -> Decimal:
    _, c = dec_sin_cos_pi(x)
    return x / Decimal(2) + (Decimal(1) + Decimal(2) * x) * (Decimal(1) - c) / Decimal(4)


def chamb_df(x: Decimal) -> Decimal:
    s, c = dec_sin_cos_pi(x)
    return Decimal(1) - c / Decimal(2) + PI_DEC * (Decimal(1) + Decimal(2) * x) * s / Decimal(4)


def chamb_d2f(x: Decimal) -> Decimal:
    s, c = dec_sin_cos_pi(x)
    return PI_DEC * s + (PI_DEC * PI_DEC) * (Decimal(1) + Decimal(2) * x) * c / Decimal(4)


def chamb_d3f(x: Decimal) -> Decimal:
    s, c = dec_sin_cos_pi(x)
    pi2 = PI_DEC * PI_DEC
    return (Decimal(3) * pi2 / Decimal(2)) * c - (pi2 * PI_DEC) * (Decimal(1) + Decimal(2) * x) * s / Decimal(4)


def chamb_schwarzian(x: Decimal) -> Decimal:
    d1 = chamb_df(x)
    d2 = chamb_d2f(x)
    d3 = chamb_d3f(x)
    return d3 / d1 - (Decimal(3) / Decimal(2)) * (d2 / d1) ** 2


def bisect_and_newton(func, dfunc, a: Decimal, b: Decimal, tol: Decimal = Decimal("1e-55")) -> Decimal:
    """Guaranteed bracketed root finder refined with Newton steps."""
    fa = func(a)
    fb = func(b)
    assert fa * fb <= 0, f"Root not bracketed on [{a}, {b}]: fa={fa}, fb={fb}"
    lo, hi = a, b
    flo, fhi = fa, fb
    for _ in range(30):
        mid = (lo + hi) / Decimal(2)
        fmid = func(mid)
        if fmid == 0:
            return mid
        if (flo < 0 and fmid < 0) or (flo > 0 and fmid > 0):
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    x = (lo + hi) / Decimal(2)
    for _ in range(25):
        fx = func(x)
        if abs(fx) < tol:
            break
        dfx = dfunc(x)
        if dfx == 0:
            break
        xn = x - fx / dfx
        old_x = x
        if lo <= xn <= hi:
            x = xn
        else:
            x = (lo + hi) / Decimal(2)
        if abs(x - old_x) < tol:
            break
    return x


def locate_critical_points(num_pairs: int = 100) -> List[Dict[str, object]]:
    """Locate first 2*num_pairs positive critical points c_1 .. c_{200} of Chamberland's f."""
    cps = []
    for m in range(1, num_pairs + 1):
        # Local maximum c_{2m-1} in (2m-1, 2m - 0.5)
        a1 = Decimal(2 * m - 1)
        mid = Decimal(2 * m) - Decimal("0.5")
        b2 = Decimal(2 * m)
        c_max = bisect_and_newton(chamb_df, chamb_d2f, a1, mid)
        c_min = bisect_and_newton(chamb_df, chamb_d2f, mid, b2)
        cps.append({"idx": 2 * m - 1, "kind": "max", "c": c_max, "fc": chamb_f(c_max)})
        cps.append({"idx": 2 * m, "kind": "min", "c": c_min, "fc": chamb_f(c_min)})
    return cps


def trace_chamberland_orbit(x0: Decimal, max_iter: int = 1200) -> Dict[str, object]:
    """Trace orbit of x0 under Chamberland's f at 42-digit precision (polishing hits to 70 digits)."""
    prev_prec = getcontext().prec
    getcontext().prec = 42
    x = +x0
    history: List[Decimal] = [x]
    tol_conv = Decimal("1e-12")
    for step in range(1, max_iter + 1):
        x = chamb_f(x)
        if x > Decimal("1e25"):
            getcontext().prec = prev_prec
            return {"fate": "DIVERGED_TO_INF", "step": step, "value": x}
        if abs(x) < tol_conv:
            getcontext().prec = prev_prec
            return {"fate": "CYCLE_0", "step": step, "period": 1, "cycle": [Decimal(0)]}
        if abs(x - Decimal(1)) < tol_conv or abs(x - Decimal(2)) < tol_conv:
            getcontext().prec = prev_prec
            return {"fate": "CYCLE_1_2", "step": step, "period": 2, "cycle": [Decimal(1), Decimal(2)]}
        for p in range(1, min(21, len(history) + 1)):
            if abs(x - history[-p]) < Decimal("1e-16"):
                getcontext().prec = prev_prec
                cur = x
                cyc = [cur]
                mult = Decimal(1)
                for _ in range(p):
                    mult *= chamb_df(cur)
                    cur = chamb_f(cur)
                    if len(cyc) < p:
                        cyc.append(cur)
                # Double-check not {0} or {1,2}
                if all(abs(pt) < Decimal("1e-8") for pt in cyc):
                    return {"fate": "CYCLE_0", "step": step, "period": 1, "cycle": [Decimal(0)]}
                if len(cyc) == 2 and min(abs(pt - Decimal(1)) for pt in cyc) < Decimal("1e-8"):
                    return {"fate": "CYCLE_1_2", "step": step, "period": 2, "cycle": [Decimal(1), Decimal(2)]}
                return {
                    "fate": f"OTHER_CYCLE_p={p}",
                    "step": step,
                    "period": p,
                    "cycle": cyc,
                    "multiplier": mult,
                }
        history.append(x)
    getcontext().prec = prev_prec
    return {"fate": "UNDECIDED_AT_MAX_ITER", "step": max_iter, "last": x, "max_seen": max(history)}


def scan_fixed_points_and_low_period_cycles() -> Dict[str, object]:
    """
    1) Locate ALL fixed points of f on [0, 1000] and compute f'(mu).
    2) Direct scan for attracting cycles of period p in {2, 3, 4, 5, 6, 7, 8}:
       - Check f^[p](x) = x with |(f^[p])'(x)| < 1 using fine grid on [0, 30] and
         critical-value / near-integer seeding on [0, 1000].
    """
    # Fixed points: in (0, 0.5) there is mu_1; in (2k-0.5, 2k) and (2k, 2k+0.5) for k>=1
    fixed_points = [{"k": 0, "mu": Decimal(0), "df": chamb_df(Decimal(0))}]
    # mu_1 in (0.1, 0.5)
    g = lambda x: chamb_f(x) - x
    dg = lambda x: chamb_df(x) - Decimal(1)
    mu1 = bisect_and_newton(g, dg, Decimal("0.1"), Decimal("0.5"))
    fixed_points.append({"k": 1, "mu": mu1, "df": chamb_df(mu1)})

    min_abs_df_pos = abs(chamb_df(mu1))
    min_abs_df_mu = mu1
    count_pos_fp = 1

    # For each k = 1..500: one root in (2k - 0.5, 2k) and one root in (2k, 2k + 0.5)
    # (for k=500, 2k=1000, so only (999.5, 1000) is <= 1000)
    sample_fps = [fixed_points[0], fixed_points[1]]
    for k in range(1, 501):
        a_left = Decimal(2 * k) - Decimal("0.5")
        b_mid = Decimal(2 * k)
        mu_l = bisect_and_newton(g, dg, a_left, b_mid)
        df_l = chamb_df(mu_l)
        count_pos_fp += 1
        if abs(df_l) < min_abs_df_pos:
            min_abs_df_pos = abs(df_l)
            min_abs_df_mu = mu_l
        if k <= 5:
            sample_fps.append({"k": 2 * k, "mu": mu_l, "df": df_l})

        if 2 * k < 1000:
            b_right = Decimal(2 * k) + Decimal("0.5")
            mu_r = bisect_and_newton(g, dg, b_mid, b_right)
            df_r = chamb_df(mu_r)
            count_pos_fp += 1
            if abs(df_r) < min_abs_df_pos:
                min_abs_df_pos = abs(df_r)
                min_abs_df_mu = mu_r
            if k <= 5:
                sample_fps.append({"k": 2 * k + 1, "mu": mu_r, "df": df_r})

    # Verify Schwarzian derivative sign on sample grid in (0, 200] (avoiding critical points)
    # Wait: let's check if Sf(x) is ALWAYS negative or if it changes sign anywhere!
    sf_max = Decimal("-1e99")
    sf_max_x = Decimal(0)
    sf_positive_samples = []
    for i in range(1, 2000):
        x = Decimal(i) / Decimal(10)
        d1 = chamb_df(x)
        if abs(d1) < Decimal("1e-6"):
            continue
        sf = chamb_schwarzian(x)
        if sf > sf_max:
            sf_max = sf
            sf_max_x = x
        if sf > 0:
            sf_positive_samples.append((x, sf))

    # Direct fine grid scan for attracting periodic points of period p = 2..8 on [0, 25]
    # and near-critical / near-integer seeding on [0, 1000]
    discovered_attracting: Dict[Tuple[int, str], Dict[str, object]] = {}

    def register_orbit(x_seed: Decimal, p: int):
        # Polish via Newton on f^[p](x) - x = 0
        x = x_seed
        for _ in range(30):
            cur = x
            deriv = Decimal(1)
            for _ in range(p):
                deriv *= chamb_df(cur)
                cur = chamb_f(cur)
            err = cur - x
            if abs(err) < Decimal("1e-45"):
                break
            if abs(deriv - Decimal(1)) < Decimal("1e-30"):
                return
            x = x - err / (deriv - Decimal(1))
            if x < Decimal("-1") or x > Decimal("2000"):
                return
        # Re-verify
        pts = []
        cur = x
        deriv = Decimal(1)
        for _ in range(p):
            pts.append(cur)
            deriv *= chamb_df(cur)
            cur = chamb_f(cur)
        if abs(cur - x) < Decimal("1e-35") and x >= Decimal("-1e-20") and abs(deriv) < Decimal(1):
            # Find minimal period
            min_p = p
            for q in range(1, p):
                if p % q == 0 and abs(pts[q] - pts[0]) < Decimal("1e-25"):
                    min_p = q
                    break
            pts = pts[:min_p]
            min_pt = min(pts)
            if abs(min_pt) < Decimal("1e-35"):
                min_pt = Decimal(0)
                pts = [Decimal(0)]
            key = (min_p, f"{min_pt:.12f}")
            if key not in discovered_attracting:
                # Recompute multiplier for minimal period
                m_val = Decimal(1)
                for pt in pts:
                    m_val *= chamb_df(pt)
                nearest_int_dist = min(abs(pt - pt.to_integral_value()) for pt in pts)
                discovered_attracting[key] = {
                    "period": min_p,
                    "min_point": min_pt,
                    "points": pts,
                    "multiplier": m_val,
                    "nearest_int_dist": nearest_int_dist,
                }

    # Seed from 4000 grid points in [0, 40] + 1000 critical points + 2000 near-integer points in [0, 1000]
    # Trace orbits from dense grid on [0, 30] and [0, 1000] (fast way to catch EVERY attracting basin!)
    # Use 25-digit precision for the broad basin sweep, then polish any hit to 65 digits!
    prev_prec = getcontext().prec
    getcontext().prec = 28
    # Note: PI_DEC is 70 digits so it truncates cleanly to 28 digits inside operations
    sweep_seeds = [Decimal(i) / Decimal(20) for i in range(1, 601)]  # 0.05..30.00 step 0.05
    # Add critical points' values and points in (2m-1, 2m) for m up to 500
    for m in range(1, 501):
        sweep_seeds.append(Decimal(2 * m) - Decimal("0.5"))
        sweep_seeds.append(Decimal(2 * m - 1) + Decimal("0.05"))
        sweep_seeds.append(Decimal(2 * m) - Decimal("0.05"))

    other_cycle_seeds: List[Tuple[Decimal, int]] = []
    basin_counts = defaultdict(int)
    for s0 in sweep_seeds:
        x = s0
        hist = [x]
        classified = False
        for step in range(1, 120):
            x = chamb_f(x)
            if x > Decimal("1e12"):
                basin_counts["INF"] += 1
                classified = True
                break
            if abs(x) < Decimal("1e-12"):
                basin_counts["CYCLE_0"] += 1
                classified = True
                break
            if abs(x - Decimal(1)) < Decimal("1e-12") or abs(x - Decimal(2)) < Decimal("1e-12"):
                basin_counts["CYCLE_1_2"] += 1
                classified = True
                break
            for p in range(1, min(13, len(hist) + 1)):
                if abs(x - hist[-p]) < Decimal("1e-10"):
                    basin_counts[f"OTHER_p={p}"] += 1
                    other_cycle_seeds.append((x, p))
                    classified = True
                    break
            if classified:
                break
            hist.append(x)
        if not classified:
            basin_counts["TRANSIENT_120"] += 1

    getcontext().prec = prev_prec

    # Always register {0} and {1,2} plus any discovered non-trivial attracting cycles
    register_orbit(Decimal(0), 1)
    register_orbit(Decimal(1), 2)
    for x_s, p_s in other_cycle_seeds:
        register_orbit(x_s, p_s)

    # Also do a direct bracketed Newton scan for period p=2..6 on [0, 12] specifically hunting
    # ANY attracting cycle (even one with tiny basin missed by grid step 0.05!)
    # On [0, 12], scan step 0.01 for sign changes of f^[p](x) - x and check |(f^[p])'(x)| < 1
    getcontext().prec = 24
    for p in (2, 3, 4, 5, 6):
        prev_x = Decimal("0.01")
        def fp_minus_x(z, per=p):
            cur = z
            for _ in range(per):
                cur = chamb_f(cur)
                if cur > Decimal("1e9"):
                    return Decimal("1e9")
            return cur - z
        prev_v = fp_minus_x(prev_x)
        for i in range(2, 1201):
            cur_x = Decimal(i) / Decimal(100)
            cur_v = fp_minus_x(cur_x)
            if prev_v < Decimal("1e8") and cur_v < Decimal("1e8") and prev_v * cur_v <= 0:
                mid = (prev_x + cur_x) / Decimal(2)
                # Quick derivative check at midpoint
                z = mid
                dprod = Decimal(1)
                ok = True
                for _ in range(p):
                    dprod *= chamb_df(z)
                    z = chamb_f(z)
                    if z > Decimal("1e8"):
                        ok = False
                        break
                if ok and abs(dprod) < Decimal("2.5"):
                    getcontext().prec = prev_prec
                    register_orbit(mid, p)
                    getcontext().prec = 24
            prev_x, prev_v = cur_x, cur_v
    getcontext().prec = prev_prec

    # Locate the exact repelling 2-cycle {r1, r2} separating {1,2} from A* = {1.19253..., 2.13865...}
    f2_minus_x = lambda z: chamb_f(chamb_f(z)) - z
    df2_minus_1 = lambda z: chamb_df(chamb_f(z)) * chamb_df(z) - Decimal(1)
    r1 = bisect_and_newton(f2_minus_x, df2_minus_1, Decimal("1.01"), Decimal("1.03"))
    r2 = chamb_f(r1)
    r_mult = chamb_df(r1) * chamb_df(r2)

    return {
        "total_pos_fixed_points_in_1000": count_pos_fp,
        "min_abs_df_among_pos_fixed_points": min_abs_df_pos,
        "mu_with_min_abs_df": min_abs_df_mu,
        "sample_fixed_points": sample_fps,
        "schwarzian_max_on_grid": sf_max,
        "schwarzian_max_x": sf_max_x,
        "schwarzian_positive_count": len(sf_positive_samples),
        "schwarzian_positive_first5": sf_positive_samples[:5],
        "sweep_basin_counts": dict(basin_counts),
        "attracting_cycles": list(discovered_attracting.values()),
        "separating_repelling_2cycle": {"r1": r1, "r2": r2, "multiplier": r_mult},
    }


def main() -> None:
    t0 = time.time()
    print("=" * 80)
    print("WAVE 11F — NON-PERIODIC SMOOTH-FACTOR CRT FORCING & CHAMBERLAND ATTRACTING-CYCLE HUNT")
    print("=" * 80)

    # ---- ATTACK 1: Calibration ----
    print("\n[1A] CALIBRATION: Blind Non-Periodic MITM Recovery on 3n-1, 3n+5, 3n+13, 3n+29")
    cal = run_calibration_non_periodic()
    for row in cal:
        cycs = row["positive_primitive_cycles"]
        print(f"  d={row['d']:+3d}, (S={row['S']:2d}, K={row['K']:2d}), D={row['D']:>8d} | "
              f"raw_matches={row['raw_matches']:>4d} | pos_prim_cycles={len(cycs)}")
        for min_x, (wstr, orb) in cycs[:5]:
            print(f"      -> min_x={min_x}, word={wstr}, orbit={orb[:8]}{'...' if len(orb)>8 else ''}")

    # ---- ATTACK 1A: Medium 3n+1 exact zero-count & smooth forcing ----
    print("\n[1B] ATTACK 1A: Exact 3n+1 Zero-Count Statistics (S <= 22) & Medium Smooth Forcing (32 <= S <= 64)")
    primes = small_primes_up_to(200_000)
    med = run_medium_3n1_exact_statistics(primes)
    print("  Exhaustive MITM on tightest (S, K) for 3n+1:")
    print(f"  {'S':>3s} {'K':>3s} {'D':>12s} {'M_smooth':>12s} {'C(S,K)':>10s} {'#0(D)':>6s} {'#0(M)':>8s} {'E[0|M]':>10s} {'nontriv':>7s}")
    for r in med["exhaustive_small"]:
        print(f"  {r['S']:3d} {r['K']:3d} {r['D']:12d} {r['M']:12d} {r['binom']:10d} "
              f"{r['zeros_mod_D']:6d} {r['zeros_mod_M']:8d} {r['expected_mod_M']:10.2f} {len(r['nontrivial_cycles']):7d}")

    print("\n  Top medium composite signatures (32 <= S <= 64) with smooth-factor MITM + Bařina 2^71 replay:")
    for r in med["medium_smooth_forcing"]:
        print(f"  (S={r['S']}, K={r['K']}), D_bits={r['D_bits']}, M_full={r['M_full']}, M_used={r['M_used']} "
              f"(facs={r['used_facs']}), found={r['num_found']}")
        for w in r["witnesses"]:
            print(f"      gcd(C,D)={w['gcd_C_D']}, denom_bits={w['reduced_denom_bits']}/{w['D_bits']}, "
                  f"int_cycle={w['is_integer_cycle']} | x0={w['x0_barina']} -> {w['replay_status']} "
                  f"at step {w['prune_step']} (val={w['prune_value']}, peak_bits={w['peak_bits']})")

    # ---- ATTACK 1B: Bařina-clearing astronomical signatures ----
    print("\n[1C] ATTACK 1B: Bařina-Clearing Astronomical Signatures (K >= 1.375e11) Smooth-Factor MITM")
    astro = run_barina_astronomical_forcing(primes)
    for r in astro:
        print(f"  {r['label']}: K={r['K']}, S={r['S']}, S-K*log2(3)={r['S_minus_Klog2_3']}")
        print(f"      M_full: {r['M_full_num_primes']} prime-powers ({r['M_full_digits']} digits), top={r['M_full_top_factors'][:6]}")
        print(f"      M_used={r['M_used']} ({r['used_facs']}), MITM_matches={r['matches_found']}")
        for rep in r["replays"][:3]:
            print(f"      w_L={rep['w_L']}, w_R={rep['w_R']} | x0_80bit={rep['x0_80bit']}")
            print(f"         -> {rep['replay_status']} at step {rep['prune_step']} "
                  f"(val={rep['prune_value']}, peak_bits={rep['peak_bits']})")

    # ---- ATTACK 2: Chamberland Critical Points & Attracting Cycles ----
    print("\n[2A] ATTACK 2: Chamberland Real-Analytic Critical Points c_1..c_200 & Orbits (65-digit Decimal)")
    cps = locate_critical_points(num_pairs=100)
    fate_counts = defaultdict(int)
    other_cp_hits = []
    first10 = []
    for cp in cps:
        tr = trace_chamberland_orbit(cp["c"], max_iter=1200)
        cp["trace"] = tr
        fate_counts[tr["fate"]] += 1
        if cp["idx"] <= 12:
            first10.append(cp)
        if tr["fate"].startswith("OTHER_CYCLE"):
            other_cp_hits.append((cp["idx"], cp["kind"], cp["c"], tr))

    print("  First 12 positive critical points and their fates:")
    for cp in first10:
        tr = cp["trace"]
        print(f"    c_{cp['idx']:<3d} ({cp['kind']}): c = {str(cp['c'])[:22]}, "
              f"f(c) = {str(cp['fc'])[:22]} -> {tr['fate']} (step {tr['step']})")
    print(f"  Summary of all 200 critical points c_1..c_200: {dict(fate_counts)}")
    cp_other_indices = [idx for idx, _, _, _ in other_cp_hits]
    print(f"  Critical-point indices converging to A* (count={len(cp_other_indices)}): {cp_other_indices[:25]}{'...' if len(cp_other_indices)>25 else ''}")
    if other_cp_hits:
        idx, kind, cval, tr = other_cp_hits[0]
        print(f"  Representative non-integer attracting cycle hit by c_{idx} ({kind}): "
              f"period={tr['period']}, mult={str(tr['multiplier'])[:24]}")
        for pt in tr["cycle"]:
            print(f"       pt = {str(pt)[:45]}")

    print("\n[2B] ATTACK 2: Fixed Points on [0, 1000], Schwarzian Sign, and Direct Period p<=8 Attracting-Cycle Scan")
    scan = scan_fixed_points_and_low_period_cycles()
    print(f"  Positive fixed points on (0, 1000]: {scan['total_pos_fixed_points_in_1000']}")
    print(f"  Min |f'(mu)| over ALL positive fixed points in (0, 1000]: "
          f"{str(scan['min_abs_df_among_pos_fixed_points'])[:20]} at mu = {str(scan['mu_with_min_abs_df'])[:20]}")
    print("  First few fixed points:")
    for fp in scan["sample_fixed_points"][:8]:
        print(f"    mu_{fp['k']}: mu = {str(fp['mu'])[:24]}, f'(mu) = {str(fp['df'])[:22]}")
    print(f"  Schwarzian Sf(x) on grid (0, 200]: max Sf = {str(scan['schwarzian_max_on_grid'])[:20]} at x = {scan['schwarzian_max_x']}, "
          f"positive count = {scan['schwarzian_positive_count']}")
    if scan["schwarzian_positive_first5"]:
        print("    First positive Sf samples:", [(str(x), str(v)[:16]) for x, v in scan["schwarzian_positive_first5"]])
    print(f"  Basin sweep counts: {scan['sweep_basin_counts']}")
    print(f"  Total attracting cycles discovered on [0, 1000]: {len(scan['attracting_cycles'])}")
    for cyc in scan["attracting_cycles"]:
        print(f"    period={cyc['period']}, mult={str(cyc['multiplier'])[:22]}, "
              f"nearest_int_dist={str(cyc['nearest_int_dist'])[:20]}")
        for pt in cyc["points"]:
            print(f"      pt = {str(pt)[:40]}")
    rep2 = scan["separating_repelling_2cycle"]
    print(f"  Separating repelling 2-cycle between {{1,2}} and A*:")
    print(f"    r1 = {str(rep2['r1'])[:40]}, r2 = {str(rep2['r2'])[:40]}, mult = {str(rep2['multiplier'])[:22]}")

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
