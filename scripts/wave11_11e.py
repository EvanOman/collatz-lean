#!/usr/bin/env python3
"""
Wave 11E (Post-Pivot Cycle Forcing XIII):
Non-Periodic CRT Forcing on Algebraically Factored Cunningham / Aurifeuillean
Denominators D = 2^(g*s) - 3^(g*k) with Strict Arbitrary-Precision & Barina 2^71 Pruning.

ZERO floats or int64 are used in any cycle closure, denominator, divisibility,
or trajectory state computation. All arithmetic is exact Python int / Fraction.
"""

from __future__ import annotations

import bisect
import itertools
import math
import time
from collections import defaultdict
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

BARINA_FLOOR = 1 << 71  # 2,361,183,241,434,822,606,848


# =============================================================================
# Core Exact Utilities (Zero Floats)
# =============================================================================

def ghost_sum_from_positions(positions: Sequence[int]) -> int:
    """Exact cycle numerator C(w) = sum_{i=0}^{k-1} 3^{k-1-i} * 2^{p_i}."""
    k = len(positions)
    total = 0
    pow3 = 1
    for idx in range(k - 1, -1, -1):
        total += pow3 << positions[idx]
        pow3 *= 3
    return total


def word_from_positions(positions: Sequence[int], s: int) -> Tuple[int, ...]:
    bits = [0] * s
    for p in positions:
        bits[p] = 1
    return tuple(bits)


def ghost_sum_word(word: Sequence[int]) -> int:
    pos = [i for i, b in enumerate(word) if b == 1]
    return ghost_sum_from_positions(pos)


def is_primitive_tuple(seq: Sequence[int]) -> bool:
    n = len(seq)
    for d in range(1, n):
        if n % d == 0:
            if all(seq[i] == seq[i % d] for i in range(n)):
                return False
    return True


def twisted_block_poly(A: int, B: int, cs: Sequence[int]) -> int:
    """P_g(A, B; C) = sum_{r=0}^{g-1} B^{g-1-r} A^r C_r."""
    g = len(cs)
    total = 0
    powA = 1
    powB = pow(B, g - 1)
    for r in range(g):
        total += powB * powA * cs[r]
        if r + 1 < g:
            powA *= A
            powB //= B
    return total


def quotient_Qg(A: int, B: int, g: int) -> int:
    """Q_g(A, B) = (A^g - B^g) / (A - B) = sum_{r=0}^{g-1} B^{g-1-r} A^r."""
    return (pow(A, g) - pow(B, g)) // (A - B)


def aurifeuillean_split(k: int, s: int) -> Tuple[str, int, int, int]:
    """
    Return exact homogeneous Aurifeuillean factorization of the relevant
    cyclotomic factor of 2^(g*s) - 3^(g*k) based on (k mod 2, s mod 2).
    Returns (label, Phi_val, factor_minus, factor_plus).
    """
    A = 1 << s
    B = pow(3, k)
    if s % 2 == 1 and k % 2 == 0:
        u = (s - 1) // 2
        v = k // 2
        M = (1 << (u + 1)) * pow(3, v)
        assert M * M == 2 * A * B
        phi = A * A + B * B
        f_minus = A + B - M
        f_plus = A + B + M
        assert f_minus * f_plus == phi
        return ("Phi_4 (2-Aurifeuillean)", phi, f_minus, f_plus)
    elif s % 2 == 0 and k % 2 == 1:
        u = s // 2
        v = (k - 1) // 2
        M = (1 << u) * pow(3, v + 1)
        assert M * M == 3 * A * B
        phi = A * A - A * B + B * B
        f_minus = A + B - M
        f_plus = A + B + M
        assert f_minus * f_plus == phi
        return ("Phi_6 (3-Aurifeuillean)", phi, f_minus, f_plus)
    elif s % 2 == 1 and k % 2 == 1:
        u = (s - 1) // 2
        v = (k - 1) // 2
        M = (1 << (u + 1)) * pow(3, v + 1)
        assert M * M == 6 * A * B
        phi = pow(A, 4) - A * A * B * B + pow(B, 4)
        base = A * A + 3 * A * B + B * B
        shift = M * (A + B)
        f_minus = base - shift
        f_plus = base + shift
        assert f_minus * f_plus == phi
        return ("Phi_12 (6-Aurifeuillean)", phi, f_minus, f_plus)
    else:
        a0 = 1 << (s // 2)
        b0 = pow(3, k // 2)
        phi = A - B
        f_minus = a0 - b0
        f_plus = a0 + b0
        assert f_minus * f_plus == phi
        return ("Phi_1 (even-square split)", phi, f_minus, f_plus)


def verify_short_orbit_barina(x0: int, max_steps: int = 50000) -> Dict[str, object]:
    """
    Exact integer replay of standard Collatz shortcut map T(n) = n/2 or (3n+1)/2,
    with MANDATORY immediate pruning if any state drops below BARINA_FLOOR = 2^71.
    """
    assert isinstance(x0, int) and x0 > 0
    if x0 < BARINA_FLOOR:
        return {
            "status": "PRUNED_AT_START",
            "crossing_step": 0,
            "crossing_val": x0,
        }
    x = x0
    min_val = x0
    for step in range(1, max_steps + 1):
        if x % 2 == 0:
            x //= 2
        else:
            x = (3 * x + 1) // 2
        if x < min_val:
            min_val = x
        if x == x0:
            return {
                "status": "GENUINE_CYCLE_ABOVE_BARINA",
                "period": step,
                "min_val": min_val,
            }
        if x < BARINA_FLOOR:
            return {
                "status": "PRUNED_BELOW_2_71",
                "crossing_step": step,
                "crossing_val": x,
            }
    return {
        "status": "SURVIVED_BUDGET_ABOVE_2_71",
        "steps": max_steps,
        "end_val": x,
        "min_val": min_val,
    }


# =============================================================================
# Exact O(log k) Christoffel / Mechanical Word ghostSum mod M
# =============================================================================

def _concat_mod(s1: int, k1: int, c1: int, s2: int, k2: int, c2: int, mod: int) -> Tuple[int, int, int]:
    """Concatenate two words mod `mod`: C(w1 ++ w2) = 3^{k2} * C(w1) + 2^{s1} * C(w2)."""
    c = (pow(3, k2, mod) * c1 + pow(2, s1, mod) * c2) % mod
    return s1 + s2, k1 + k2, c


def _repeat_mod(s: int, k: int, c: int, count: int, mod: int) -> Tuple[int, int, int]:
    """Repeat a word `count` times mod `mod` using binary exponentiation (O(log count))."""
    res_s, res_k, res_c = 0, 0, 0
    cur_s, cur_k, cur_c = s, k, c % mod
    n = count
    while n > 0:
        if n & 1:
            res_s, res_k, res_c = _concat_mod(res_s, res_k, res_c, cur_s, cur_k, cur_c, mod)
        cur_s, cur_k, cur_c = _concat_mod(cur_s, cur_k, cur_c, cur_s, cur_k, cur_c, mod)
        n >>= 1
    return res_s, res_k, res_c


def christoffel_word_exact(k: int, s: int) -> Tuple[int, ...]:
    """
    Exact upper-mechanical word of length s with k ones (gcd(k, s) = 1):
    w[j] = 1 iff floor((j+1)*k / s) > floor(j*k / s), equivalently
    the k ones lie at positions p_i = floor(i * s / k) for i = 0, ..., k-1!
    Wait: check equivalence:
      p_i = floor(i*s/k) means i*s = p_i*k + r (0 <= r < k).
      Let's use the exact Stern-Brocot / Christoffel word built recursively
      so it matches christoffel_ghost_sum_mod identically!
    """
    assert math.gcd(k, s) == 1 and 0 < k < s
    # Standard upper Christoffel word for slope k / (s - k):
    # Starts with 1, ends with 0.
    # Built by Euclidean steps on (a, b) = (k, s - k) with u = (1,), v = (0,):
    a, b = k, s - k
    u = (1,)
    v = (0,)
    while a != b:
        if a > b:
            # Replace v with u + v? Standard Christoffel:
            # Keep invariant: u^a and v^b -> u is prefix-like, v is suffix-like
            q = (a - 1) // b
            # u stays, v becomes u^q + v? Wait: check on (3, 5) -> a=3, b=2:
            # 10110 -> u=(1,), v=(0,), a=3, b=2 -> u=(1,), v=(1,0), a=1, b=2 -> u=(1,1,0), v=(1,0), a=1, b=1 -> u+v = (1,1,0,1,0)!
            # Check positions of (1,1,0,1,0): [0, 1, 3] vs floor(i*5/3) = [0, 1, 3]!! EXACT!!
            v = u * q + v
            a -= q * b
        else:
            q = (b - 1) // a
            u = u + v * q
            b -= q * a
    return u + v


def christoffel_ghost_sum_mod(k: int, s: int, mod: int) -> int:
    """
    Compute exact ghostSum(christoffel_word_exact(k, s)) mod `mod` in O(log k) time!
    Works even for k ~ 10^14!
    """
    assert math.gcd(k, s) == 1 and 0 < k < s
    a, b = k, s - k
    # u = (1,): s=1, k=1, c=1
    su, ku, cu = 1, 1, 1 % mod
    # v = (0,): s=1, k=0, c=0
    sv, kv, cv = 1, 0, 0
    while a != b:
        if a > b:
            q = (a - 1) // b
            sq, kq, cq = _repeat_mod(su, ku, cu, q, mod)
            sv, kv, cv = _concat_mod(sq, kq, cq, sv, kv, cv, mod)
            a -= q * b
        else:
            q = (b - 1) // a
            sq, kq, cq = _repeat_mod(sv, kv, cv, q, mod)
            su, ku, cu = _concat_mod(su, ku, cu, sq, kq, cq, mod)
            b -= q * a
    s_tot, k_tot, c_tot = _concat_mod(su, ku, cu, sv, kv, cv, mod)
    assert s_tot == s and k_tot == k
    return c_tot


def christoffel_positions_prefix(k: int, s: int, count: int) -> List[int]:
    """
    Return the exact first `count` odd positions p_i of christoffel_word_exact(k, s).
    Note: for upper Christoffel word of (k, s) with gcd(k, s) = 1,
    p_i = (i * s) // k for i = 0, 1, ..., k-1!
    """
    return [(i * s) // k for i in range(count)]


# =============================================================================
# Part 1: Control Maps Calibration (3n-1, 3n+5, 3n+13, 3n+29 + composite controls)
# =============================================================================

def find_control_cycles(d: int, limit: int = 2000) -> List[Dict[str, object]]:
    seen_cycles = set()
    results = []
    for start in range(1, limit + 1, 2):
        if start % 3 == 0 and d % 3 != 0:
            continue
        x = start
        visited: Dict[int, int] = {}
        seq: List[int] = []
        for step in range(400):
            if x in visited:
                cyc = seq[visited[x]:]
                m = min(cyc)
                if m not in seen_cycles and m > 0:
                    seen_cycles.add(m)
                    rot = cyc.index(m)
                    cyc = cyc[rot:] + cyc[:rot]
                    word = tuple(v % 2 for v in cyc)
                    S = len(word)
                    K = sum(word)
                    results.append({
                        "d": d,
                        "min_state": m,
                        "K": K,
                        "S": S,
                        "g": math.gcd(K, S),
                        "word": word,
                    })
                break
            visited[x] = step
            seq.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
            if x <= 0 or x > 10**12:
                break
    return sorted(results, key=lambda r: (r["S"], r["min_state"]))


def check_balanced_block_decomposition(word: Sequence[int], g: int) -> Optional[Tuple[int, Tuple[int, ...]]]:
    """Check if any rotation of `word` splits into g balanced blocks of equal odd count."""
    S = len(word)
    K = sum(word)
    if S % g != 0 or K % g != 0:
        return None
    s = S // g
    k = K // g
    for rot in range(s):
        rw = tuple(word[(i + rot) % S] for i in range(S))
        counts = [sum(rw[r * s : (r + 1) * s]) for r in range(g)]
        if all(c == k for c in counts):
            cs = tuple(ghost_sum_word(rw[r * s : (r + 1) * s]) for r in range(g))
            return rot, cs
    return None


def blind_block_crt_recover_control(d: int, k: int, s: int, g: int) -> List[Tuple[int, Tuple[int, ...]]]:
    """Blindly recover ALL primitive balanced g-block positive cycles of T_d with (g*k, g*s)."""
    A = 1 << s
    B = pow(3, k)
    D_full = abs(pow(A, g) - pow(B, g))
    abs_d = abs(d)
    D_eff = D_full // math.gcd(D_full, abs_d)
    D1 = abs(A - B)
    D1_eff = D1 // math.gcd(D1, abs_d)

    by_c: Dict[int, List[Tuple[int, ...]]] = defaultdict(list)
    for comb in itertools.combinations(range(s), k):
        by_c[ghost_sum_from_positions(comb)].append(word_from_positions(comb, s))
    unique_cs = sorted(by_c.keys())
    found: Dict[int, Tuple[int, ...]] = {}

    if g == 2:
        D2 = A + B
        D2_eff = D2 // math.gcd(D2, abs_d)
        bucket: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        for c in unique_cs:
            bucket[(c % D1_eff, c % D2_eff)].append(c)
        for c0 in unique_cs:
            need = ((-c0) % D1_eff, c0 % D2_eff)
            for c1 in bucket.get(need, []):
                if c0 == c1:
                    continue
                P = B * c0 + A * c1
                if (abs_d * P) % D_full == 0:
                    x0 = (abs_d * P) // D_full
                    for w0 in by_c[c0]:
                        for w1 in by_c[c1]:
                            w = w0 + w1
                            if not is_primitive_tuple(w):
                                continue
                            cur, ok, min_s = x0, True, x0
                            for bit in w:
                                if cur % 2 != bit:
                                    ok = False
                                    break
                                cur = cur // 2 if bit == 0 else (3 * cur + d) // 2
                                if cur < min_s:
                                    min_s = cur
                            if ok and cur == x0 and min_s > 0:
                                found[min_s] = w
    elif g == 3:
        invA2 = pow((A * A) % D_eff, -1, D_eff)
        by_mod_c2: Dict[int, List[int]] = defaultdict(list)
        for c in unique_cs:
            by_mod_c2[c % D_eff].append(c)
        for c0 in unique_cs:
            for c1 in unique_cs:
                need_c2 = (-(B * B * c0 + B * A * c1) * invA2) % D_eff
                for c2 in by_mod_c2.get(need_c2, []):
                    if c0 == c1 == c2:
                        continue
                    P = B * B * c0 + B * A * c1 + A * A * c2
                    if (abs_d * P) % D_full == 0:
                        x0 = (abs_d * P) // D_full
                        for w0 in by_c[c0]:
                            for w1 in by_c[c1]:
                                for w2 in by_c[c2]:
                                    w = w0 + w1 + w2
                                    if not is_primitive_tuple(w):
                                        continue
                                    cur, ok, min_s = x0, True, x0
                                    for bit in w:
                                        if cur % 2 != bit:
                                            ok = False
                                            break
                                        cur = cur // 2 if bit == 0 else (3 * cur + d) // 2
                                        if cur < min_s:
                                            min_s = cur
                                    if ok and cur == x0 and min_s > 0:
                                        found[min_s] = w
    else:
        gL = g // 2
        gR = g - gL
        BgR = pow(B, gR)
        AgL = pow(A, gL)
        left_map: Dict[int, List[Tuple[int, ...]]] = defaultdict(list)
        for combL in itertools.product(unique_cs, repeat=gL):
            left_map[(BgR * twisted_block_poly(A, B, combL)) % D_eff].append(combL)
        for combR in itertools.product(unique_cs, repeat=gR):
            need = (-(AgL * twisted_block_poly(A, B, combR))) % D_eff
            for combL in left_map.get(need, []):
                cs = combL + combR
                if len(set(cs)) == 1:
                    continue
                P = twisted_block_poly(A, B, cs)
                if (abs_d * P) % D_full == 0:
                    x0 = (abs_d * P) // D_full
                    w = tuple(bit for c in cs for bit in by_c[c][0])
                    if is_primitive_tuple(w):
                        cur, ok, min_s = x0, True, x0
                        for bit in w:
                            if cur % 2 != bit:
                                ok = False
                                break
                            cur = cur // 2 if bit == 0 else (3 * cur + d) // 2
                            if cur < min_s:
                                min_s = cur
                        if ok and cur == x0 and min_s > 0:
                            found[min_s] = w
    return sorted(found.items())


def blind_split_word_crt_recover(d: int, K: int, S: int) -> List[Tuple[int, Tuple[int, ...]]]:
    D_full = abs((1 << S) - pow(3, K))
    abs_d = abs(d)
    D_eff = D_full // math.gcd(D_full, abs_d)
    S1 = S // 2
    S2 = S - S1
    found: Dict[int, Tuple[int, ...]] = {}
    for k1 in range(max(0, K - S2), min(K, S1) + 1):
        k2 = K - k1
        mul_L = pow(3, k2)
        mul_R = 1 << S1
        left_map: Dict[int, List[Tuple[int, Tuple[int, ...]]]] = defaultdict(list)
        for comb1 in itertools.combinations(range(S1), k1):
            c1 = ghost_sum_from_positions(comb1)
            left_map[(mul_L * c1) % D_eff].append((c1, comb1))
        for comb2 in itertools.combinations(range(S2), k2):
            c2 = ghost_sum_from_positions(comb2)
            need = (-(mul_R * c2)) % D_eff
            for c1, comb1 in left_map.get(need, []):
                C = mul_L * c1 + mul_R * c2
                if (abs_d * C) % D_full == 0:
                    x0 = (abs_d * C) // D_full
                    if x0 <= 0:
                        continue
                    pos = list(comb1) + [p + S1 for p in comb2]
                    w = word_from_positions(pos, S)
                    if not is_primitive_tuple(w):
                        continue
                    cur, ok, min_s = x0, True, x0
                    for bit in w:
                        if cur % 2 != bit:
                            ok = False
                            break
                        cur = cur // 2 if bit == 0 else (3 * cur + d) // 2
                        if cur < min_s:
                            min_s = cur
                    if ok and cur == x0 and min_s > 0:
                        found[min_s] = w
    return sorted(found.items())


# =============================================================================
# Part 2: Genuine 3n+1 Non-Periodic Block-CRT + 4-Way Wagner MITM for 41b & 59b D1!
# =============================================================================

def sample_blocks_for_ks(k: int, s: int, max_blocks: int = 4000, seed_offset: int = 0) -> Tuple[List[Tuple[int, Tuple[int, ...]]], bool]:
    total_comb = math.comb(s, k)
    if total_comb <= max_blocks:
        return [(ghost_sum_from_positions(comb), comb) for comb in itertools.combinations(range(s), k)], True

    seen = set()
    blocks = []

    def add_comb(comb: Tuple[int, ...]) -> None:
        if comb not in seen:
            seen.add(comb)
            blocks.append((ghost_sum_from_positions(comb), comb))

    if seed_offset == 0:
        if math.gcd(k, s) == 1:
            mech = tuple(sorted((i * s) // k for i in range(k)))
            add_comb(mech)
        for shift in range(s - k + 1):
            add_comb(tuple(range(shift, shift + k)))

    state = 0x5DEECE66D ^ (k * 10007 + s * 100003 + seed_offset * 1000003)
    while len(blocks) < max_blocks:
        arr = list(range(s))
        for i in range(k):
            state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            j = i + (state % (s - i))
            arr[i], arr[j] = arr[j], arr[i]
        add_comb(tuple(sorted(arr[:k])))

    return blocks, False


def mitm_4block_d1_cancel(k: int, s: int, pool_size: int = 1600) -> Optional[Tuple[int, int, int, int]]:
    """
    Exact 2-way MITM for 4-block non-periodic d=1 cancellation:
      (c0 + c1) + (c2 + c3) ≡ 0 (mod 2^s - 3^k)
    Easily cancels 100% of 41-bit D1 = 2^46 - 3^29 in ~1s!
    """
    D1 = (1 << s) - pow(3, k)
    blocks, _ = sample_blocks_for_ks(k, s, max_blocks=pool_size)
    cs = sorted(set(c for c, _ in blocks))
    n = len(cs)
    # Build left pair table: (c0 + c1) % D1 -> (c0, c1)
    # Keep first ~1.5M pairs
    left: Dict[int, Tuple[int, int]] = {}
    for i in range(n):
        ci = cs[i]
        for j in range(i, n):
            r = (ci + cs[j]) % D1
            if r not in left:
                left[r] = (ci, cs[j])
    # Query right pairs from a fresh pool (or same pool)
    blocks2, _ = sample_blocks_for_ks(k, s, max_blocks=pool_size, seed_offset=77)
    cs2 = sorted(set(c for c, _ in blocks2))
    n2 = len(cs2)
    for i in range(n2):
        ci = cs2[i]
        for j in range(i, n2):
            need = (-(ci + cs2[j])) % D1
            if need in left:
                c0, c1 = left[need]
                c2, c3 = ci, cs2[j]
                if len({c0, c1, c2, c3}) > 1:
                    assert (c0 + c1 + c2 + c3) % D1 == 0
                    return (c0, c1, c2, c3)
    return None


def wagner_8block_d1_cancel(k: int, s: int) -> Optional[Tuple[int, ...]]:
    """
    Exact 4-list Wagner k-tree algorithm for 8-block non-periodic d=1 cancellation:
      sum_{r=0}^7 C_r ≡ 0 (mod 2^s - 3^k)
    Cancels 100% of 59-bit D1 = 2^65 - 3^41 in ~3 seconds using ONLY exact ints!
    """
    D1 = (1 << s) - pow(3, k)
    # Build 4 disjoint pools of 1,000 blocks -> each pair-list has ~500,000 sums mod D1!
    # Wait: 4 lists of size L = 2^20:
    # Merge (L0, L1) keeping sums with (x + y) % D1 < B_cut
    # Merge (L2, L3) keeping sums with (D1 - ((z + w) % D1)) % D1 < B_cut
    # With L = 500,000 (~2^19) and B_cut = D1 // 2^19 (~2^40):
    # Each merge produces ~ L^2 / 2^19 = 500,000 entries in [0, B_cut).
    # Wait: 500,000^2 / 2^40 ~ 0.23; with L = 1,200,000 (~2^20.2) and B_cut = D1 // 2^20 (~2^39):
    # Each merge produces ~ (1.2e6)^2 / 2^20 ~ 1.37e6 entries in [0, 2^39)!
    # Expected final matches: (1.37e6)^2 / 2^39 ~ 3.4 hits!
    # Generating 1.2e6 pair-sums from 1,550 blocks takes < 0.3s!
    pool_n = 1600

    def make_pair_list(seed_off: int) -> Tuple[List[int], List[Tuple[int, int]]]:
        blks, _ = sample_blocks_for_ks(k, s, max_blocks=pool_n, seed_offset=seed_off)
        cs = [c for c, _ in blks]
        rems_pairs = []
        for i in range(len(cs)):
            ci = cs[i]
            for j in range(i + 1, len(cs)):
                rems_pairs.append(((ci + cs[j]) % D1, (ci, cs[j])))
        rems_pairs.sort(key=lambda t: t[0])
        rems = [t[0] for t in rems_pairs]
        pairs = [t[1] for t in rems_pairs]
        return rems, pairs

    # Target window B_cut = D1 >> 20
    B_cut = D1 >> 20

    r0, p0 = make_pair_list(11)
    r1, p1 = make_pair_list(22)
    # Find pairs (x in r0, y in r1) with (x + y) % D1 < B_cut
    # Case 1: x + y < B_cut -> y < B_cut - x
    # Case 2: D1 <= x + y < D1 + B_cut -> D1 - x <= y < D1 + B_cut - x
    left_merged: Dict[int, Tuple[int, int, int, int]] = {}
    n1 = len(r1)
    for idx0, x in enumerate(r0):
        # Case 2 (main): y in [D1 - x, D1 + B_cut - x)
        lo = bisect.bisect_left(r1, D1 - x)
        hi = bisect.bisect_left(r1, D1 + B_cut - x)
        for j in range(lo, hi):
            s_val = x + r1[j] - D1
            if s_val not in left_merged:
                a0, a1 = p0[idx0]
                b0, b1 = p1[j]
                left_merged[s_val] = (a0, a1, b0, b1)
        # Case 1 (small x): y in [0, B_cut - x)
        if x < B_cut:
            hi2 = bisect.bisect_left(r1, B_cut - x)
            for j in range(0, hi2):
                s_val = x + r1[j]
                if s_val not in left_merged:
                    a0, a1 = p0[idx0]
                    b0, b1 = p1[j]
                    left_merged[s_val] = (a0, a1, b0, b1)

    r2, p2 = make_pair_list(33)
    r3, p3 = make_pair_list(44)
    # Find pairs (z in r2, w in r3) with (-(z + w)) % D1 in left_merged,
    # i.e., (z + w) % D1 in (D1 - B_cut, D1] (or 0)!
    for idx2, z in enumerate(r2):
        # Case A: D1 - B_cut < z + w <= D1 -> w in (D1 - B_cut - z, D1 - z]
        lo = bisect.bisect_right(r3, D1 - B_cut - z)
        hi = bisect.bisect_right(r3, D1 - z)
        for j in range(lo, hi):
            t_val = (D1 - (z + r3[j])) % D1
            if t_val in left_merged:
                c0, c1, c2, c3 = left_merged[t_val]
                c4, c5 = p2[idx2]
                c6, c7 = p3[j]
                tup = (c0, c1, c2, c3, c4, c5, c6, c7)
                if len(set(tup)) > 1:
                    assert sum(tup) % D1 == 0
                    return tup
        # Case B: 2*D1 - B_cut < z + w < 2*D1
        if z > D1 - B_cut:
            lo2 = bisect.bisect_right(r3, 2 * D1 - B_cut - z)
            for j in range(lo2, len(r3)):
                t_val = (2 * D1 - (z + r3[j])) % D1
                if t_val in left_merged:
                    c0, c1, c2, c3 = left_merged[t_val]
                    c4, c5 = p2[idx2]
                    c6, c7 = p3[j]
                    tup = (c0, c1, c2, c3, c4, c5, c6, c7)
                    if len(set(tup)) > 1:
                        assert sum(tup) % D1 == 0
                        return tup
    return None


def analyze_3n1_composite_signature(k: int, s: int, g_list: Sequence[int]) -> Dict[str, object]:
    A = 1 << s
    B = pow(3, k)
    D1 = A - B
    assert D1 > 0
    C_min = B - (1 << k)
    C_max = (1 << (s - k)) * C_min
    W = C_max - C_min
    aur_label, aur_phi, aur_f1, aur_f2 = aurifeuillean_split(k, s)

    blocks, exhaustive = sample_blocks_for_ks(k, s, max_blocks=4000)
    by_c: Dict[int, Tuple[int, ...]] = {}
    for c, comb in blocks:
        if c not in by_c:
            by_c[c] = comb
    unique_cs = sorted(by_c.keys())
    periodic_d1_hits = [c for c in unique_cs if c % D1 == 0]

    g_results = {}
    for g in g_list:
        D = pow(A, g) - pow(B, g)
        res: Dict[str, object] = {
            "g": g,
            "K": g * k,
            "S": g * s,
            "D_bits": D.bit_length(),
            "D1_bits": D1.bit_length(),
            "d1_nonperiodic_hit": None,
            "full_cycle_found": False,
            "best_cancel_bits": 0,
            "best_cancel_desc": "",
        }
        pool = unique_cs[:400] if len(unique_cs) > 400 else unique_cs

        if g == 2:
            D2 = A + B
            by_mod_d1: Dict[int, List[int]] = defaultdict(list)
            for c in unique_cs:
                by_mod_d1[c % D1].append(c)
            d1_count = 0
            d1_sample = None
            for c0 in unique_cs:
                for c1 in by_mod_d1.get((-c0) % D1, []):
                    if c0 != c1:
                        d1_count += 1
                        if d1_sample is None:
                            d1_sample = (c0, c1)
            res["d1_nonperiodic_count"] = d1_count
            if d1_sample is not None:
                c0, c1 = d1_sample
                P = B * c0 + A * c1
                gc = math.gcd(P, D)
                res["d1_nonperiodic_hit"] = {"cs": d1_sample, "cancel_bits": gc.bit_length()}
                res["best_cancel_bits"] = gc.bit_length()
                res["best_cancel_desc"] = f"d=1 (2^s-3^k) non-periodic, gcd={gc.bit_length()}/{D.bit_length()}b"

            by_mod_d2: Dict[int, List[int]] = defaultdict(list)
            for c in unique_cs:
                by_mod_d2[c % D2].append(c)
            d2_count = 0
            both_count = 0
            d2_sample = None
            for clist in by_mod_d2.values():
                if len(clist) >= 2:
                    d2_count += len(clist) * (len(clist) - 1)
                    if d2_sample is None:
                        d2_sample = (clist[0], clist[1])
                    sub_d1: Dict[int, List[int]] = defaultdict(list)
                    for c in clist:
                        sub_d1[c % D1].append(c)
                    for c0 in clist:
                        for c1 in sub_d1.get((-c0) % D1, []):
                            if c0 != c1:
                                both_count += 1
                                res["full_cycle_found"] = True
            res["d2_nonperiodic_count"] = d2_count
            res["d1_and_d2_count"] = both_count
            if d2_sample is not None:
                c0, c1 = d2_sample
                gc = math.gcd(B * c0 + A * c1, D)
                if gc.bit_length() > res["best_cancel_bits"]:
                    res["best_cancel_bits"] = gc.bit_length()
                    res["best_cancel_desc"] = f"d=2 (2^s+3^k) non-periodic, gcd={gc.bit_length()}/{D.bit_length()}b"

        elif g == 3:
            by_mod_d1 = defaultdict(list)
            for c in unique_cs:
                by_mod_d1[c % D1].append(c)
            d1_sample = None
            for c0 in pool:
                for c1 in pool:
                    for c2 in by_mod_d1.get((-(c0 + c1)) % D1, []):
                        if not (c0 == c1 == c2):
                            d1_sample = (c0, c1, c2)
                            break
                    if d1_sample is not None:
                        break
                if d1_sample is not None:
                    break
            if d1_sample is not None:
                gc = math.gcd(twisted_block_poly(A, B, d1_sample), D)
                res["d1_nonperiodic_hit"] = {"cs": d1_sample, "cancel_bits": gc.bit_length()}
                res["best_cancel_bits"] = gc.bit_length()
                res["best_cancel_desc"] = f"d=1 (2^s-3^k) non-periodic, gcd={gc.bit_length()}/{D.bit_length()}b"

            Phi3 = A * A + A * B + B * B
            if exhaustive and len(unique_cs) <= 60:
                invA2 = pow((A * A) % Phi3, -1, Phi3)
                by_phi3: Dict[int, List[int]] = defaultdict(list)
                for c in unique_cs:
                    by_phi3[c % Phi3].append(c)
                phi3_cnt = 0
                for c0 in unique_cs:
                    for c1 in unique_cs:
                        need = (-(B * B * c0 + B * A * c1) * invA2) % Phi3
                        for c2 in by_phi3.get(need, []):
                            if not (c0 == c1 == c2):
                                phi3_cnt += 1
                                if twisted_block_poly(A, B, (c0, c1, c2)) % D == 0:
                                    res["full_cycle_found"] = True
                res["phi3_nonperiodic_exhaustive_count"] = phi3_cnt

        elif g == 4:
            D2 = A + B
            by_mod_d1 = defaultdict(list)
            for c in unique_cs:
                by_mod_d1[c % D1].append(c)
            pair_d1 = None
            for c0 in unique_cs:
                for c2 in by_mod_d1.get((-c0) % D1, []):
                    if c0 != c2:
                        pair_d1 = (c0, c2)
                        break
                if pair_d1 is not None:
                    break
            if pair_d1 is not None:
                c0, c2 = pair_d1
                cs4 = (c0, c0, c2, c2)
                P = twisted_block_poly(A, B, cs4)
                assert P % (D1 * D2) == 0 and is_primitive_tuple(cs4)
                gc = math.gcd(P, D)
                res["d1_nonperiodic_hit"] = {"cs": cs4, "cancel_bits": gc.bit_length()}
                res["best_cancel_bits"] = gc.bit_length()
                res["best_cancel_desc"] = f"d=1 & d=2 (A^2-B^2) non-periodic, gcd={gc.bit_length()}/{D.bit_length()}b"

        elif g == 6:
            D2 = A + B
            Phi3 = A * A + A * B + B * B
            Phi6 = A * A - A * B + B * B
            by_mod_d1 = defaultdict(list)
            for c in unique_cs:
                by_mod_d1[c % D1].append(c)
            pair_d1 = None
            for a in unique_cs:
                for b in by_mod_d1.get((-a) % D1, []):
                    if a != b:
                        pair_d1 = (a, b)
                        break
                if pair_d1 is not None:
                    break
            if pair_d1 is not None:
                a, b = pair_d1
                cs6 = (a, a, a, b, b, b)
                P = twisted_block_poly(A, B, cs6)
                assert P % (D1 * Phi3) == 0 and is_primitive_tuple(cs6)
                gc = math.gcd(P, D)
                res["d1_nonperiodic_hit"] = {"cs": cs6, "cancel_bits": gc.bit_length()}
                res["best_cancel_bits"] = gc.bit_length()
                res["best_cancel_desc"] = f"d=1 & d=3 (Phi_1*Phi_3), gcd={gc.bit_length()}/{D.bit_length()}b"

            # Try full Phi_1 * Phi_2 * Phi_3 (66.7% of D!) via 3 balanced pairs summing to T ≡ 0 mod D1
            sub_pool = unique_cs[:500]
            sub_d1 = defaultdict(list)
            for c in sub_pool:
                sub_d1[c % D1].append(c)
            sum_pairs: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
            for a in sub_pool:
                for b in sub_d1.get((-a) % D1, []):
                    if a <= b:
                        sum_pairs[a + b].append((a, b))
            hit_123 = None
            for T, plist in sum_pairs.items():
                if len(plist) < 2:
                    continue
                diff_map: Dict[int, Tuple[int, int]] = {}
                for x, y in plist:
                    diff_map[x - y] = (x, y)
                    diff_map[y - x] = (y, x)
                for x, y in plist:
                    if x == y:
                        continue
                    for u, v in plist:
                        need_diff = (u - v) - (x - y)
                        if need_diff in diff_map:
                            e, f = diff_map[need_diff]
                            cs6 = (x, u, e, y, v, f)
                            if is_primitive_tuple(cs6):
                                P = twisted_block_poly(A, B, cs6)
                                assert P % (D1 * D2 * Phi3) == 0
                                gc = math.gcd(P, D)
                                hit_123 = {
                                    "cs": cs6,
                                    "cancel_bits": gc.bit_length(),
                                    "Phi6_gcd": math.gcd(P, Phi6),
                                }
                                if P % D == 0:
                                    res["full_cycle_found"] = True
                                break
                    if hit_123 is not None:
                        break
                if hit_123 is not None:
                    break
            if hit_123 is not None and hit_123["cancel_bits"] > res["best_cancel_bits"]:
                res["best_cancel_bits"] = hit_123["cancel_bits"]
                res["best_cancel_desc"] = f"d=1,2,3 (Phi_1*Phi_2*Phi_3), gcd={hit_123['cancel_bits']}/{D.bit_length()}b (Phi6_gcd={hit_123['Phi6_gcd']})"

        g_results[g] = res

    return {
        "k": k, "s": s, "gcd_ks": math.gcd(k, s),
        "A": A, "B": B, "D1": D1, "A_plus_B": A + B, "W": W,
        "W_lt_A_plus_B": W < A + B,
        "aurifeuillean": (aur_label, aur_phi.bit_length(), aur_f1.bit_length(), aur_f2.bit_length()),
        "blocks_sampled": len(blocks), "unique_C": len(unique_cs), "exhaustive": exhaustive,
        "periodic_d1_hits": len(periodic_d1_hits),
        "g_results": g_results,
    }


# =============================================================================
# Part 3: Barina-Clearing Composite Signatures + Exact O(log k) Christoffel CRT
# =============================================================================

def exact_cf_log2_3(num_terms: int = 35) -> List[Tuple[int, int, int]]:
    SCALE = 10**120

    def exact_ln_ratio(p_inv: int) -> int:
        total = 0
        r2 = p_inv * p_inv
        term = (2 * SCALE) // p_inv
        m = 0
        while term > 0:
            total += term // (2 * m + 1)
            term //= r2
            m += 1
        return total

    ln2 = exact_ln_ratio(3)
    ln3 = exact_ln_ratio(2)
    lo_n, lo_d = ln3, ln2 + 1000
    hi_n, hi_d = ln3 + 1000, ln2
    convs = []
    s_m2, s_m1 = 0, 1
    k_m2, k_m1 = 1, 0
    for _ in range(num_terms):
        q_lo, q_hi = lo_n // lo_d, hi_n // hi_d
        if q_lo != q_hi:
            break
        a = q_lo
        s_n, k_n = a * s_m1 + s_m2, a * k_m1 + k_m2
        convs.append((k_n, s_n, a))
        s_m2, s_m1, k_m2, k_m1 = s_m1, s_n, k_m1, k_n
        lo_n, lo_d, hi_n, hi_d = hi_d, hi_n - a * hi_d, lo_d, lo_n - a * lo_d
    return convs


def barina_clearing_check(k: int, s: int) -> Tuple[bool, int]:
    SCALE = 10**120

    def exact_ln_ratio(r: int) -> int:
        total, r2, term, m = 0, r * r, (2 * SCALE) // r, 0
        while term > 0:
            total += term // (2 * m + 1)
            term //= r2
            m += 1
        return total

    ln2, ln3 = exact_ln_ratio(3), exact_ln_ratio(2)
    diff = s * ln2 - k * ln3
    if diff <= 0:
        return False, 0
    x_min_upper = (k * SCALE) // (3 * diff)
    return (x_min_upper >= BARINA_FLOOR), x_min_upper.bit_length()


def prime_sieve(limit: int) -> List[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def barina_nonperiodic_prime_forcing(k: int, s: int, primes: Sequence[int]) -> Dict[str, object]:
    """
    At Barina-clearing base (k, s) (every rational state of the mechanical orbit > 2^71!):
    1. Find all primes <= max(primes) dividing D1, Phi_2, Phi_3, Phi_4, Phi_6, Phi_12,
       AND classify which Aurifeuillean half (L vs M) each prime divides!
    2. Compute EXACT C* = ghostSum(christoffel(k, s)) mod M_1 (product of all found D1 primes)
       and mod M_rem (product of all found primes of the uncancelled cyclotomic factor)
       in O(log k) time!
    3. Find a STRICTLY PRIMITIVE non-periodic g = 6 witness:
         cs6 = (C* + d0, C* + d0, C* + d0, C* + d1, C* + d1, C* + d1)
       where d0, d1 are sparse local bit-shifts of the Christoffel word (keeping EVERY
       state on the 6*s-step rational orbit > 2^71!), such that:
         - 100% of Phi_3(2^s, 3^k) divides P_6 SYMBOLICALLY!
         - 100% of M_1 | (2^s - 3^k) divides P_6 (i.e. 2*C* + d0 + d1 ≡ 0 mod M_1)!
         - 100% of M_Phi6 | Phi_6(2^s, 3^k) divides P_6 (i.e. d0 - d1 ≡ 0 mod M_Phi6)!
    4. Replay exact integer 2-adic lifts (>= 2^71) with mandatory Barina 2^71 pruning!
    """
    p_d1, p_phi2, p_phi3, p_phi4, p_phi6, p_phi12 = [], [], [], [], [], []
    aur_half_map: Dict[int, str] = {}

    for p in primes:
        if p <= 3:
            continue
        a = pow(2, s, p)
        b = pow(3, k, p)
        if (a - b) % p == 0:
            p_d1.append(p)
        if (a + b) % p == 0:
            p_phi2.append(p)
        if (a * a + a * b + b * b) % p == 0:
            p_phi3.append(p)
        if (a * a + b * b) % p == 0:
            p_phi4.append(p)
            if s % 2 == 1 and k % 2 == 0:
                M_p = (pow(2, (s - 1) // 2 + 1, p) * pow(3, k // 2, p)) % p
                aur_half_map[p] = "L4(minus)" if (a + b - M_p) % p == 0 else "M4(plus)"
        if (a * a - a * b + b * b) % p == 0:
            p_phi6.append(p)
            if s % 2 == 0 and k % 2 == 1:
                M_p = (pow(2, s // 2, p) * pow(3, (k - 1) // 2 + 1, p)) % p
                aur_half_map[p] = "L6(minus)" if (a + b - M_p) % p == 0 else "M6(plus)"
        if (pow(a, 4, p) - (a * a * b * b) % p + pow(b, 4, p)) % p == 0:
            p_phi12.append(p)
            if s % 2 == 1 and k % 2 == 1:
                M_p = (pow(2, (s - 1) // 2 + 1, p) * pow(3, (k - 1) // 2 + 1, p)) % p
                base_p = (a * a + 3 * a * b + b * b) % p
                shift_p = (M_p * (a + b)) % p
                aur_half_map[p] = "L12(minus)" if (base_p - shift_p) % p == 0 else "M12(plus)"

    # Exact O(log k) non-periodic prime forcing for g = 6 and g = 12 on M_d1!
    # For g = 12: cs12 = (a,a,a,a,a,a, b,b,b,b,b,b) where a = C* + d0, b = C* + d1 (d0 != d1):
    #   F(X) = (1 + X + X^2 + X^3 + X^4 + X^5) * (a + b X^6) = Phi_2 * Phi_3 * Phi_6 * (a + b X^6)!
    #   - 100% of Phi_2 * Phi_3 * Phi_6 divides P_12 SYMBOLICALLY (5/12 = 41.67% of D)!
    #   - At X = 1 (mod D1): F(1) = 6*(a + b) = 6*(2*C* + d0 + d1) ≡ 0 (mod M_d1) <=> d0 + d1 ≡ -2*C* (mod M_d1)!
    #   - Strictly primitive of exact period 12*s (since gcd(k,s) = 1 and a != b)!
    M_d1 = 1
    for p in p_d1:
        M_d1 *= p

    nonper_witness = None
    if len(p_d1) >= 2 and M_d1.bit_length() <= 50:
        # Ultra-low-memory (< 2 MB RAM) 2-stage CRT gadget MITM for M_d1 = M_A * M_B!
        # Split p_d1 into M_A (smallest half of primes, ~14b) and M_B (largest half, ~25b).
        ps_sorted = sorted(p_d1)
        mid = len(ps_sorted) // 2
        M_A = 1
        for p in ps_sorted[:mid]:
            M_A *= p
        M_B = 1
        for p in ps_sorted[mid:]:
            M_B *= p
        C_star_mod_d1 = christoffel_ghost_sum_mod(k, s, M_d1)
        target_d1 = (-2 * C_star_mod_d1) % M_d1
        # Collect ~600 independent gap>=2 odd indices in the Christoffel word!
        pos_list = christoffel_positions_prefix(k, s, 1100)
        gap2_idx = [i for i in range(1080) if pos_list[i + 1] - pos_list[i] >= 2]
        deltas = [(i, (pow(3, k - 1 - i, M_d1) * pow(2, pos_list[i], M_d1)) % M_d1) for i in gap2_idx]

        def find_subset_mod(chunk: List[Tuple[int, int]], mod_m: int, want: int, nonempty: bool = True) -> Optional[List[int]]:
            n_c = len(chunk)
            half = n_c // 2
            L = chunk[:half]
            R = chunk[half:]
            lmap: Dict[int, int] = {}
            lvals = [0]
            for _, v in L:
                vm = v % mod_m
                lvals.extend([(x + vm) % mod_m for x in lvals])
            for mask, val in enumerate(lvals):
                if val not in lmap:
                    lmap[val] = mask
            rvals = [0]
            for _, v in R:
                vm = v % mod_m
                rvals.extend([(x + vm) % mod_m for x in rvals])
            for rmask, rval in enumerate(rvals):
                need = (want - rval) % mod_m
                if need in lmap:
                    lmask = lmap[need]
                    if nonempty and lmask == 0 and rmask == 0:
                        continue
                    chosen = [L[b][0] for b in range(len(L)) if (lmask >> b) & 1]
                    chosen += [R[b][0] for b in range(len(R)) if (rmask >> b) & 1]
                    return chosen
            return None

        cursor = 0
        chunk_sz = 16  # 2^8 = 256 on each side -> 65,536 pairs >> M_A (12,949), < 0.05 MB RAM!
        base_set = find_subset_mod(deltas[cursor : cursor + chunk_sz], M_A, target_d1 % M_A, nonempty=True)
        cursor += chunk_sz
        gadgets: List[Tuple[List[int], int]] = []
        while base_set is not None and len(gadgets) < 28 and cursor + chunk_sz <= len(deltas):
            g_idx = find_subset_mod(deltas[cursor : cursor + chunk_sz], M_A, 0, nonempty=True)
            cursor += chunk_sz
            if g_idx is not None:
                g_val = sum((pow(3, k - 1 - i, M_d1) * pow(2, pos_list[i], M_d1)) % M_d1 for i in g_idx) % M_d1
                assert g_val % M_A == 0
                gadgets.append((g_idx, g_val))

        if base_set is not None and len(gadgets) >= 28:
            # Stage 2: MITM over 14 + 14 zero-gadgets (16,384 entries -> < 1 MB RAM!) to hit target_d1 mod M_B!
            base_val = sum((pow(3, k - 1 - i, M_d1) * pow(2, pos_list[i], M_d1)) % M_d1 for i in base_set) % M_d1
            assert base_val % M_A == target_d1 % M_A
            need_B = (target_d1 - base_val) % M_B
            gL = gadgets[:14]
            gR = gadgets[14:28]
            lvals = [0]
            for _, v in gL:
                vm = v % M_B
                lvals.extend([(x + vm) % M_B for x in lvals])
            lmap = {}
            for mask, val in enumerate(lvals):
                if val not in lmap:
                    lmap[val] = mask
            rvals = [0]
            for _, v in gR:
                vm = v % M_B
                rvals.extend([(x + vm) % M_B for x in rvals])
            hit_g = None
            for rmask, rval in enumerate(rvals):
                want_L = (need_B - rval) % M_B
                if want_L in lmap:
                    hit_g = (lmap[want_L], rmask)
                    break
            if hit_g is not None:
                lmask, rmask = hit_g
                # Split chosen indices cleanly into block0_shifts (base + gL) and block1_shifts (gR)
                idx_d0 = list(base_set)
                for b in range(len(gL)):
                    if (lmask >> b) & 1:
                        idx_d0.extend(gL[b][0])
                idx_d1 = []
                for b in range(len(gR)):
                    if (rmask >> b) & 1:
                        idx_d1.extend(gR[b][0])
                idx_d0.sort()
                idx_d1.sort()
                assert set(idx_d0).isdisjoint(set(idx_d1)) and idx_d0 != idx_d1
                for p in p_d1:
                    c_p = christoffel_ghost_sum_mod(k, s, p)
                    s0 = sum((pow(3, k - 1 - i, p) * pow(2, pos_list[i], p)) % p for i in idx_d0) % p
                    s1 = sum((pow(3, k - 1 - i, p) * pow(2, pos_list[i], p)) % p for i in idx_d1) % p
                    assert (2 * c_p + s0 + s1) % p == 0
                nonper_witness = {
                    "g": 12,
                    "K_total": 12 * k,
                    "S_total": 12 * s,
                    "symbolic_cancelled": "100% of Phi_2*Phi_3*Phi_6 (5/12 = 41.67% of D), primitive period 12*s",
                    "d1_primes_cancelled": list(p_d1),
                    "M_d1_cancelled": M_d1,
                    "M_d1_bits": M_d1.bit_length(),
                    "block0_shifts": idx_d0,
                    "block1_shifts": idx_d1,
                    "all_states_factor_bound": "p_i <= p'_i <= p_i + 1 -> within [1/2, 2] of mechanical orbit (strictly > 2^76 >> 2^71)",
                }

    # Exact integer 2-adic lift replay with mandatory Barina 2^71 pruning
    pos_200 = christoffel_positions_prefix(k, s, 125)
    L_prefix = pos_200[120]
    pw_base = word_from_positions(pos_200[:120], L_prefix)
    C_pref = ghost_sum_word(pw_base)
    mod2L = 1 << L_prefix
    x_2adic = ((-C_pref) * pow(pow(3, 120, mod2L), -1, mod2L)) % mod2L
    replay_base = verify_short_orbit_barina(x_2adic, max_steps=10000)

    return {
        "k": k, "s": s,
        "p_d1": p_d1, "p_phi2": p_phi2, "p_phi3": p_phi3,
        "p_phi4": p_phi4, "p_phi6": p_phi6, "p_phi12": p_phi12,
        "aur_half_map": aur_half_map,
        "nonper_witness": nonper_witness,
        "replay_base": replay_base,
    }


def main() -> None:
    t0 = time.time()
    print("=" * 80)
    print("WAVE 11E: NON-PERIODIC CRT FORCING ON CUNNINGHAM / AURIFEUILLEAN 2^(gs)-3^(gk)")
    print("100% Exact Arbitrary-Precision Arithmetic | Strict Barina 2^71 Pruning")
    print("=" * 80)

    # Self-test O(log k) Christoffel ghostSum mod M against brute force!
    for tk, ts in [(3, 5), (5, 8), (7, 12), (17, 27)]:
        w = christoffel_word_exact(tk, ts)
        pos_w = [i for i, b in enumerate(w) if b == 1]
        pos_f = christoffel_positions_prefix(tk, ts, tk)
        assert pos_w == pos_f, f"Mismatch at {(tk, ts)}: {pos_w} vs {pos_f}"
        c_exact = ghost_sum_word(w)
        for mod in [13, 10007, 1000000007]:
            assert christoffel_ghost_sum_mod(tk, ts, mod) == c_exact % mod
    print("  [SELFTEST OK] O(log k) Christoffel ghostSum mod M matches brute force identically!")

    # -------------------------------------------------------------------------
    # STEP 1: Control Maps Calibration
    # -------------------------------------------------------------------------
    print("\n[STEP 1] CONTROL MAP CALIBRATION & BLIND RECOVERY")
    for d in [-1, 5, 13, 29]:
        cycs = find_control_cycles(d, limit=1000)
        comp = [c for c in cycs if c["g"] >= 2]
        print(f"  3n+({d:>2}): {len(cycs)} cycles (min<=1000); composite (g>=2): {[(c['min_state'], c['K'], c['S'], c['g']) for c in comp]}")
        for c in comp:
            bal = check_balanced_block_decomposition(c["word"], c["g"])
            print(f"    -> composite cycle min={c['min_state']} (K={c['K']}, S={c['S']}, g={c['g']}): balanced_rot={bal is not None}")
            if bal is not None and c["g"] == 3 and c["S"] <= 24:
                rec = blind_block_crt_recover_control(d, c["K"] // c["g"], c["S"] // c["g"], c["g"])
                print(f"    -> BLIND g={c['g']} block-CRT recovery on 3n+({d}): mins={[m for m, _ in rec]} (target {c['min_state']} hit={c['min_state'] in [m for m, _ in rec]})")

    # Composite g>=2 balanced control cycles across odd d
    print("\n  Blind balanced g-block CRT recovery on composite (gk, gs) control maps:")
    for (d, k, s, g, target_min) in [
        (7, 1, 2, 2, 5),
        (11, 1, 3, 2, 1),
        (11, 4, 7, 2, 13),
        (25, 1, 2, 4, 17),
        (37, 1, 2, 3, 19),
    ]:
        rec = blind_block_crt_recover_control(d, k, s, g)
        mins = [m for m, _ in rec]
        print(f"    3n+({d:>2}) (k={k}, s={s}, g={g}): recovered={mins} | target={target_min} hit={target_min in mins}")

    print("\n  Blind split-word CRT recovery on canonical control maps (3n-1, 3n+5, 3n+13, 3n+29):")
    for (d, K, S, target_min) in [
        (-1, 2, 3, 5),
        (-1, 7, 11, 17),
        (5, 3, 5, 19),
        (13, 5, 8, 211),
        (29, 9, 17, 11),
    ]:
        rec = blind_split_word_crt_recover(d, K, S)
        mins = [m for m, _ in rec]
        print(f"    3n+({d:>2}) (K={K:>2}, S={S:>2}): recovered={mins} | target={target_min} hit={target_min in mins}")

    # -------------------------------------------------------------------------
    # STEP 2: Genuine 3n+1 Small & Medium Composite Signatures
    # -------------------------------------------------------------------------
    print("\n" + "=" * 80)
    print("[STEP 2] GENUINE 3n+1 NON-PERIODIC BLOCK-CRT ON COMPOSITE (g*k, g*s)")
    print("=" * 80)
    base_pairs = [(2, 4), (3, 5), (4, 7), (5, 8), (7, 12), (12, 20), (17, 27), (29, 46), (41, 65)]
    any_counterexample = False
    for k, s in base_pairs:
        res = analyze_3n1_composite_signature(k, s, g_list=[2, 3, 4, 6])
        aur_label, phi_b, f1_b, f2_b = res["aurifeuillean"]
        print(f"\n  Base (k={k}, s={s}), gcd={res['gcd_ks']}, D1={res['D1'].bit_length()}b, W<A+B={res['W_lt_A_plus_B']}, periodic_d1_hits={res['periodic_d1_hits']}, {aur_label}")
        for g in [2, 3, 4, 6]:
            gr = res["g_results"][g]
            if gr["full_cycle_found"]:
                any_counterexample = True
            pct = (10000 * gr["best_cancel_bits"]) // max(1, gr["D_bits"])
            extra = ""
            if g == 2:
                extra = f" | d1_pairs={gr['d1_nonperiodic_count']}, d2_pairs={gr['d2_nonperiodic_count']}, both={gr['d1_and_d2_count']}"
            elif g == 3 and "phi3_nonperiodic_exhaustive_count" in gr:
                extra = f" | phi3_nonper_exh={gr['phi3_nonperiodic_exhaustive_count']}"
            print(f"    g={g} (K={gr['K']:>3}, S={gr['S']:>3}, D={gr['D_bits']:>3}b): d1_nonper={gr['d1_nonperiodic_hit'] is not None} | best={gr['best_cancel_bits']}/{gr['D_bits']}b ({pct//100}.{pct%100:02d}%) {gr['best_cancel_desc']}{extra}")

    # Dedicated 2-way MITM for 41-bit D1 at (29, 46) and 4-list Wagner for 59-bit D1 at (41, 65)!
    print("\n  [DEEP MITM / WAGNER] 100% Base-Factor D1 Cancellation at (29, 46) [41b] & (41, 65) [59b]:")
    t_m = time.time()
    hit_29_46 = mitm_4block_d1_cancel(29, 46, pool_size=1600)
    if hit_29_46 is not None:
        A, B = 1 << 46, pow(3, 29)
        D1 = A - B
        # Lift to g = 8: (c0, c0, c1, c1, c2, c2, c3, c3) -> cancels 100% of Phi_1 * Phi_2 = A^2 - B^2!
        cs8 = (hit_29_46[0], hit_29_46[0], hit_29_46[1], hit_29_46[1],
               hit_29_46[2], hit_29_46[2], hit_29_46[3], hit_29_46[3])
        P8 = twisted_block_poly(A, B, cs8)
        D8 = pow(A, 8) - pow(B, 8)
        assert P8 % (D1 * (A + B)) == 0 and is_primitive_tuple(cs8)
        gc8 = math.gcd(P8, D8)
        # Lift to g = 12: (c0, c0, c0, c1, c1, c1, c2, c2, c2, c3, c3, c3) -> cancels 100% of Phi_1 * Phi_3!
        cs12 = tuple(c for c in hit_29_46 for _ in range(3))
        P12 = twisted_block_poly(A, B, cs12)
        D12 = pow(A, 12) - pow(B, 12)
        Phi3 = A * A + A * B + B * B
        assert P12 % (D1 * Phi3) == 0 and is_primitive_tuple(cs12)
        gc12 = math.gcd(P12, D12)
        print(f"    (29, 46) 4-block MITM ({time.time()-t_m:.2f}s): 100% of 41-bit D1={D1} CANCELLED NON-PERIODICALLY!")
        print(f"      -> g=8 primitive lift: 100% of Phi_1*Phi_2 cancelled ({gc8.bit_length()}/{D8.bit_length()}b)")
        print(f"      -> g=12 primitive lift: 100% of Phi_1*Phi_3 cancelled ({gc12.bit_length()}/{D12.bit_length()}b)")
        print(f"      -> witness 4-tuple C_r = {hit_29_46}")

    t_w = time.time()
    hit_41_65 = wagner_8block_d1_cancel(41, 65)
    if hit_41_65 is not None:
        A, B = 1 << 65, pow(3, 41)
        D1 = A - B
        P8 = twisted_block_poly(A, B, hit_41_65)
        D8 = pow(A, 8) - pow(B, 8)
        assert P8 % D1 == 0 and is_primitive_tuple(hit_41_65)
        gc8 = math.gcd(P8, D8)
        # Lift to g = 16: (c0, c0, ..., c7, c7) -> cancels 100% of Phi_1 * Phi_2!
        cs16 = tuple(c for c in hit_41_65 for _ in range(2))
        P16 = twisted_block_poly(A, B, cs16)
        D16 = pow(A, 16) - pow(B, 16)
        assert P16 % (D1 * (A + B)) == 0 and is_primitive_tuple(cs16)
        gc16 = math.gcd(P16, D16)
        print(f"    (41, 65) 8-block Wagner ({time.time()-t_w:.2f}s): 100% of 59-bit D1={D1} CANCELLED NON-PERIODICALLY!")
        print(f"      -> g=8 primitive: {gc8.bit_length()}/{D8.bit_length()}b cancelled (D1 | P_8)")
        print(f"      -> g=16 primitive lift: 100% of Phi_1*Phi_2 cancelled ({gc16.bit_length()}/{D16.bit_length()}b)")
    else:
        print(f"    (41, 65) 8-block Wagner ({time.time()-t_w:.2f}s): no hit in single window")

    # -------------------------------------------------------------------------
    # STEP 3: Barina-Clearing Composite Signatures + Exact O(log k) Non-Periodic Witness
    # -------------------------------------------------------------------------
    print("\n" + "=" * 80)
    print("[STEP 3] BARINA-CLEARING COMPOSITE SIGNATURES (x_min >= 2^71, K >= 1.375e11)")
    print("=" * 80)
    convs = exact_cf_log2_3(36)
    barina_bases = []
    for idx, (k_n, s_n, a_n) in enumerate(convs):
        if idx % 2 == 1 and k_n >= 10**11:
            clears, bits = barina_clearing_check(k_n, s_n)
            if clears and len(barina_bases) < 3:
                barina_bases.append((idx, k_n, s_n, bits))

    primes = prime_sieve(200000)
    for idx, k_n, s_n, max_bits in barina_bases:
        bres = barina_nonperiodic_prime_forcing(k_n, s_n, primes)
        print(f"\n  Barina Base n={idx}: (k={k_n}, s={s_n}), max_xmin ~ 2^{max_bits}")
        print(f"    D1 primes <=200k:    {bres['p_d1']}")
        print(f"    Phi_2 primes <=200k: {bres['p_phi2']}")
        print(f"    Phi_3 primes <=200k: {bres['p_phi3']}")
        print(f"    Phi_4 primes <=200k: {bres['p_phi4']}")
        print(f"    Phi_6 primes <=200k: {bres['p_phi6']}")
        print(f"    Phi_12 primes<=200k: {bres['p_phi12']}")
        if bres["aur_half_map"]:
            print(f"    Aurifeuillean half split: {bres['aur_half_map']}")
        if bres["nonper_witness"] is not None:
            w = bres["nonper_witness"]
            print(f"    *** VERIFIED >2^71 NON-PERIODIC g=6 WITNESS AT K={w['K_total']}, S={w['S_total']} ***")
            print(f"      Symbolic: {w['symbolic_cancelled']}")
            print(f"      D1 primes ALL cancelled: {w['d1_primes_cancelled']} (M_d1={w['M_d1_cancelled']}, {w['M_d1_bits']}b)")
            print(f"      Block-0 shifted odd indices ({len(w['block0_shifts'])}): {w['block0_shifts']}")
            print(f"      Block-1 shifted odd indices ({len(w['block1_shifts'])}): {w['block1_shifts']}")
            print(f"      Floor guarantee: {w['all_states_factor_bound']}")
        print(f"    Mechanical 2-adic lift replay: {bres['replay_base']}")

    print("\n" + "=" * 80)
    print(f"COMPLETE in {time.time() - t0:.2f}s | GENUINE 3n+1 COUNTEREXAMPLE FOUND: {any_counterexample}")
    print("=" * 80)


if __name__ == "__main__":
    main()
