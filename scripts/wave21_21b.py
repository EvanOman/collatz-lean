#!/usr/bin/env python3
"""
Wave 21B — Exact integer verification script for:
  Pillar 1: Zero-Baker all-m convergent exclusions beyond (41, 65) —
            intermediate semiconvergents, A * q_5, A * q_7, q_7 = (306, 485),
            all 1 <= K <= 970, and honest small-prime / CRT boundaries at q_7 & q_9.
  Pillar 2: Complete prime-factor (< 2,000,000), LTE-valuation, multiplicative-order,
            and periodicity anatomy of all 8 stubborn upper convergents
            q_7, q_9, q_11, q_13, q_15, q_17, q_19, q_21 (m = 75 entry)
            plus q_21 + q_22 (Barina 2^71 Eliahou-Hercher minimum).

100% exact integer arithmetic (stdlib only); target < 15s wall time, < 100 MiB RAM.
"""

from __future__ import annotations

import math
import resource
import time
from typing import Dict, List, Sequence, Tuple

Circuit = Tuple[int, int]  # (rise k >= 1, fall l >= 1)


def sieve_primes(limit: int) -> List[int]:
    """Return all primes >= 5 and < limit using a compact bytearray sieve."""
    sieve = bytearray(b"\x01") * limit
    sieve[0:2] = b"\x00\x00"
    r = math.isqrt(limit - 1)
    for i in range(2, r + 1):
        if sieve[i]:
            sieve[i * i : limit : i] = b"\x00" * (((limit - 1 - i * i) // i) + 1)
    return [i for i in range(5, limit) if sieve[i]]


def trial_factor(n: int) -> List[Tuple[int, int]]:
    res: List[Tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            res.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        res.append((n, 1))
    return res


def mult_order(a: int, p: int) -> int:
    """Exact multiplicative order of a modulo prime p."""
    a %= p
    assert a != 0
    order = p - 1
    for q, _ in trial_factor(order):
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    return order


def vp_det(p: int, K: int, S: int) -> int:
    """Exact p-adic valuation v_p(2^S - 3^K)."""
    e = 0
    pe = p
    while pow(2, S, pe) == pow(3, K, pe):
        e += 1
        pe *= p
    return e


def eliahou_ceil_exact(K: int, S: int, hi_init: int = 200_000) -> int:
    """Largest integer B >= 1 satisfying (3*B + 1)^K >= 2^S * B^K."""
    assert (1 << S) > 3**K
    lo, hi = 1, hi_init
    while (3 * hi + 1) ** K >= (1 << S) * (hi**K):
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (3 * mid + 1) ** K >= (1 << S) * (mid**K):
            lo = mid
        else:
            hi = mid - 1
    assert (3 * lo + 1) ** K >= (1 << S) * (lo**K)
    assert (3 * (lo + 1) + 1) ** K < (1 << S) * ((lo + 1) ** K)
    return lo


def crt_k_crit_exact(K: int, S: int) -> int:
    """Least k >= 1 such that K * 2^S < (3 * 2^k - 2) * (2^S - 3^K)."""
    D = (1 << S) - 3**K
    assert D > 0
    lhs = K * (1 << S)
    k = 1
    while not (lhs < (3 * (1 << k) - 2) * D):
        k += 1
    return k


def fall_sum_mod(w: Sequence[Circuit], M: int) -> int:
    """Exact circuitFallSum(w) mod M via fast modular exponentiation."""
    acc = 0
    k_after = 0
    for k, l in reversed(w):
        term = (pow(3, k_after, M) * pow(2, k, M) * ((pow(2, l, M) - 1) % M)) % M
        acc = (term + pow(2, k + l, M) * acc) % M
        k_after += k
    return acc


def fall_sum_rep_plus_2_mod(r: int, k1: int, l1: int, k2: int, l2: int, M: int) -> int:
    """Exact circuitFallSum([(1,1)]^r ++ [(k1,l1), (k2,l2)]) mod M."""
    pref = (2 * (pow(4, r, M) - pow(3, r, M))) % M
    tail = fall_sum_mod([(k1, l1), (k2, l2)], M)
    return (pow(3, k1 + k2, M) * pref + pow(2, 2 * r, M) * tail) % M


def bohm_num_mod(k: int, d_vals: Sequence[int], M: int) -> int:
    """Exact bohmNum(k, d) mod M = sum_{j=0}^{k-1} 3^{k-1-j} * 2^{d_j} mod M."""
    acc = 0
    for j in range(k):
        acc = (acc + pow(3, k - 1 - j, M) * pow(2, d_vals[j], M)) % M
    return acc


def verify_pillar1(primes: List[int]) -> None:
    print("=" * 78)
    print("PILLAR 1 — ZERO-BAKER CONVERGENT EXCLUSIONS BEYOND (41, 65) & HONEST BOUNDARIES")
    print("=" * 78)

    # 1. Exact sign check for q_6 = (53, 84) [NEGATIVE SIGN — Test 8 flagged!]
    assert (1 << 84) < 3**53, "q_6 = (53, 84) must have 2^84 < 3^53"
    print(f"[PASS] q_6 = (53, 84): 2^84 < 3^53 (D = 2^84 - 3^53 < 0, lower convergent; "
          f"excluded by sign alone, Test 8 flagged)")

    # 2. All positive intermediate pairs (prompt list + true Farey upper semiconvergents + q_7)
    semiconv_specs = [
        ("q_5", 41, 65, 1192, 11),
        ("q_5 + q_6 (prompt & Farey)", 94, 149, 3342, 12),
        ("q_6 + 2*q_5 (prompt)", 135, 214, 2159, 12),
        ("q_6 + 3*q_5 (prompt)", 176, 279, 1816, 11),
        ("q_6 + 4*q_5 (prompt)", 217, 344, 1652, 11),
        ("q_6 + 5*q_5 (prompt)", 258, 409, 1557, 11),
        ("q_5 + 2*q_6 (Farey)", 147, 233, 6724, 13),
        ("q_5 + 3*q_6 (Farey)", 200, 317, 12824, 14),
        ("q_5 + 4*q_6 (Farey)", 253, 401, 27113, 15),
        ("q_7 (upper convergent)", 306, 485, 99780, 17),
    ]
    print("\nExact Eliahou ceilings & zero-descent CRT k_crit for all pairs q_5 .. q_7:")
    for label, K, S, exp_B, exp_kcrit in semiconv_specs:
        B = eliahou_ceil_exact(K, S)
        kc = crt_k_crit_exact(K, S)
        assert B == exp_B, f"{label}: B={B} != {exp_B}"
        assert kc == exp_kcrit, f"{label}: k_crit={kc} != {exp_kcrit}"
        assert 485 * K <= 306 * S, f"{label}: expected 485*K <= 306*S"
        print(f"  ({K:3d}, {S:3d}) [{label:26s}]: B = {B:5d}, k_crit = {kc:2d}, 485K <= 306S OK")

    # 3. Verify exact slope-monotonicity & ALL 1 <= K <= 970 have 485*K <= 306*S
    first_closer = None
    for K in range(1, 1000):
        S = (3**K).bit_length()
        assert (1 << S) > 3**K and (1 << (S - 1)) <= 3**K
        if 306 * S < 485 * K:
            first_closer = (K, S)
            break
    assert first_closer == (971, 1539), f"Unexpected first_closer={first_closer}"
    print(f"\n[PASS] Exact Farey minimality: EVERY 1 <= K <= 970 with 3^K < 2^S satisfies "
          f"485*K <= 306*S (first stricter pair is q_7 + q_8 = (971, 1539))")

    # 4. Exact multiples A * q_5 and A * q_7 (A = 1..5): identical Eliahou ceiling!
    for A in range(1, 6):
        assert eliahou_ceil_exact(41 * A, 65 * A) == 1192
    for A in range(1, 4):
        assert eliahou_ceil_exact(306 * A, 485 * A) == 99780
    print("[PASS] Multiples A*q_5 (A=1..5) all have B = 1192; A*q_7 (A=1..3) all have B = 99780")

    # 5. Exact q_9 = (15601, 24727) CRT k_crit = 29 & Eliahou ceiling = 285,817,607
    K9, S9 = 15601, 24727
    D9 = (1 << S9) - 3**K9
    assert D9 > 0
    assert K9 * (1 << S9) < (3 * (1 << 29) - 2) * D9
    assert K9 * (1 << S9) >= (3 * (1 << 28) - 2) * D9
    # Exact linear valley bound floor((K9 * 2^S9 - D9) / (3 * D9)) = 285,820,186
    # (from Bernoulli linear bound D * (3*N + 1) <= K * 2^S; exact power ceiling is 285,817,607)
    B9_lin = (K9 * (1 << S9) - D9) // (3 * D9)
    assert B9_lin == 285820186, f"B9_lin={B9_lin}"
    print(f"[PASS] q_9 = (15601, 24727): D > 0, k_crit = 29, exact linear valley ceil = {B9_lin:,}")

    # 6. Exact self-contained mod-32 algebraic drop + 12,472-integer compressed descent to 99,780
    surv32 = [7, 15, 27, 31]
    # Verify algebraic drop for every residue r not in {0, 1, 7, 15, 27, 31}
    for r in range(32):
        if r in (0, 1, 7, 15, 27, 31):
            continue
        a, c = 32, r
        dropped = False
        for _ in range(10):
            if a % 2 == 0 and c % 2 == 0:
                a //= 2
                c //= 2
            elif a % 2 == 0 and c % 2 == 1:
                a *= 3
                c = 3 * c + 1
            else:
                break
            if a < 32 and c < r:
                dropped = True
                break
        assert dropped, f"r={r} did not drop algebraically"
    cnt, max_steps, total_steps = 0, 0, 0
    for k in range(0, 99780 // 32 + 1):
        for r in surv32:
            n = 32 * k + r
            if n <= 99780:
                cnt += 1
                cur = n
                steps = 0
                while cur >= n:
                    cur = cur // 2 if cur % 2 == 0 else (3 * cur + 1) // 2
                    steps += 1
                    assert steps <= 140
                max_steps = max(max_steps, steps)
                total_steps += steps
    assert cnt == 12472 and max_steps == 135 and total_steps == 190760
    print(f"[PASS] Self-contained mod-32 descent <= 99,780: {cnt:,} survivors, "
          f"max {max_steps} compressed steps, {total_steps:,} total steps")

    # 7. Exact prime census (< 2,000,000) for intermediate semiconvergents
    inter_targets = [
        ("q_6 [NEG]", 53, 84, [(11, 1), (467, 1)]),
        ("q_5+q_6", 94, 149, [(7, 3), (30809, 1), (1765553, 1)]),
        ("q_6+2q_5", 135, 214, []),
        ("q_6+3q_5", 176, 279, []),
        ("q_6+4q_5", 217, 344, []),
        ("q_6+5q_5", 258, 409, []),
        ("q_5+2q_6", 147, 233, [(5, 1)]),
        ("q_5+3q_6", 200, 317, [(2593, 1), (6791, 1)]),
        ("q_5+4q_6", 253, 401, [(53, 1)]),
    ]
    print("\nIntermediate semiconvergent prime census (ALL primes < 2,000,000):")
    for label, K, S, expected in inter_targets:
        found = [(p, vp_det(p, K, S)) for p in primes if pow(2, S, p) == pow(3, K, p)]
        assert found == expected, f"{label}: {found} != {expected}"
        print(f"  {label:12s} ({K:3d}, {S:3d}): {found}")

    # 8. Exact 3n + d realization at q_7 = (306, 485) bypassing p = 929
    K7, S7 = 306, 485
    D7 = (1 << S7) - 3**K7
    w_q7_2 = [(1, 48), (305, 131)]
    assert sum(k for k, _ in w_q7_2) == K7 and sum(k + l for k, l in w_q7_2) == S7
    F_q7_2 = (3**305) * 2 * ((1 << 48) - 1) + (1 << 49) * (1 << 305) * ((1 << 131) - 1)
    assert D7 % 929 == 0 and D7 % (929**2) != 0
    assert F_q7_2 % 929 == 0
    g7 = math.gcd(D7, F_q7_2)
    assert g7 % 929 == 0
    d7 = D7 // g7
    assert d7 % 2 == 1 and d7 % 929 != 0
    print(f"\n[PASS] Honest q_7 small-prime & 3n+d witness: w = [(1,48),(305,131)] has "
          f"929 | gcd(D(q_7), F(w)), yielding a primitive 3n + d cycle with 929 nmid d")


def verify_pillar2(primes: List[int]) -> None:
    print("\n" + "=" * 78)
    print("PILLAR 2 — COMPLETE PRIME-FACTOR & ORDER ANATOMY OF STUBBORN CONVERGENTS q_7..q_21")
    print("=" * 78)

    stubborn_specs = [
        ("q_7", 306, 485, [(929, 1)]),
        ("q_9", 15601, 24727, [(5, 2), (1051459, 1)]),
        ("q_11", 79335, 125743, [(23, 1), (42937, 1)]),
        ("q_13", 190537, 301994, [(15661, 1), (714517, 1)]),
        ("q_15", 10781274, 17087915, [(17, 1), (41, 1), (47, 1), (2281, 1), (1537031, 1)]),
        ("q_17", 171928773, 272500658, []),
        ("q_19 (D_72)", 397573379, 630138897, [(5, 1), (431, 1), (5233, 1)]),
        ("q_21 (m=75)", 6586818670, 10439860591, [(79, 1), (1153, 1)]),
        ("q_21+q_22 (2^71)", 72057431991, 114208327604, []),
    ]

    # Exact verification of ALL primes < 2,000,000 dividing D(q_k)
    order_table: Dict[int, Tuple[int, int, int, int, int]] = {}
    for label, K, S, expected in stubborn_specs:
        t1 = time.time()
        found = [(p, vp_det(p, K, S)) for p in primes if pow(2, S, p) == pow(3, K, p)]
        dt = time.time() - t1
        assert found == expected, f"{label}: {found} != {expected}"
        prod_M = 1
        for p, v in found:
            prod_M *= p**v
        print(f"\n{label:18s} ({K}, {S}): {len(found)} primes < 2M ({dt:.2f}s), M = {prod_M}")
        for p, v in found:
            o2 = mult_order(2, p)
            o3 = mult_order(3, p)
            inv2 = pow(2, -1, p)
            o32 = mult_order((3 * inv2) % p, p)
            L_p = math.lcm(o2, o3)
            idx = (p - 1) // L_p
            order_table[p] = (o2, o3, o32, L_p, idx)
            # Check exact m = 1 prime-order obstruction: ord_p(2) does NOT divide (S - K)
            m1_killed = ((S - K) % o2 != 0)
            assert m1_killed, f"Expected m=1 prime obstruction at {label} mod {p}"
            print(f"  p={p:7d} (v={v}): ord2={o2:7d}, ord3={o3:7d}, ord(3/2)={o32:7d}, "
                  f"L_p={L_p:7d}, idx={idx:2d}, m=1 killed={m1_killed}")
            # Verify periodicity of circuitFallSum and bohmNum modulo p with period L_p
            test_w1 = [(3, 5), (7, 2), (4, 9)]
            test_w2 = [(3 + L_p, 5 + 2 * L_p), (7 + 3 * L_p, 2 + L_p), (4, 9 + L_p)]
            assert fall_sum_mod(test_w1, p) == fall_sum_mod(test_w2, p)
            d1 = [0, 3, 5, 9, 12]
            d2 = [x + L_p for x in d1]
            assert bohm_num_mod(5, d1, p) == bohm_num_mod(5, d2, p)

    # Verify ALL explicit small-prime-insufficiency witnesses (M | circuitFallSum w)
    print("\nVerifying explicit small-prime-insufficiency witnesses (ALL primes < 2M simultaneously):")
    witnesses_3 = [
        ("q_7", 306, 485, 929, [(1, 2), (1, 36), (304, 141)]),
        ("q_9", 15601, 24727, 25 * 1051459, [(1, 703), (5, 2058), (15595, 6365)]),
        ("q_11", 79335, 125743, 23 * 42937, [(1, 220), (1, 232), (79333, 45956)]),
        ("q_13", 190537, 301994, 15661 * 714517, [(1, 28830), (3, 22246), (190533, 60381)]),
        ("q_15", 10781274, 17087915, 17 * 41 * 47 * 2281 * 1537031,
         [(1, 299378), (16, 462283), (10781257, 5544980)]),
        ("q_21 (m=2)", 6586818670, 10439860591, 79 * 1153,
         [(40, 409), (6586818630, 3853041512)]),
    ]
    for label, K, S, M, w in witnesses_3:
        assert all(k >= 1 and l >= 1 for k, l in w)
        assert sum(k for k, _ in w) == K
        assert sum(k + l for k, l in w) == S
        assert pow(2, S, M) == pow(3, K, M)
        assert fall_sum_mod(w, M) == 0
        print(f"  [PASS] {label:12s}: m={len(w)}, M={M:16d} | F(w) — word={w}")

    # Verify explicit m = 75 witness for q_21 = (6586818670, 10439860591)
    r75, k1, l1, k2, l2 = 73, 68, 1678, 6586818529, 3853040170
    assert r75 + 2 == 75
    assert r75 + k1 + k2 == 6586818670
    assert 2 * r75 + k1 + l1 + k2 + l2 == 10439860591
    assert fall_sum_rep_plus_2_mod(r75, k1, l1, k2, l2, 79 * 1153) == 0
    print(f"  [PASS] q_21 (m=75) : m=75, M={79 * 1153:16d} | F([(1,1)]^73 ++ [(68,1678),(6586818529,3853040170)])")

    # Verify q_21 + q_22 exact decomposition from q_21 and q_22
    q21, p21 = 6586818670, 10439860591
    q22, p22 = 65470613321, 103768467013
    assert q21 + q22 == 72057431991
    assert p21 + p22 == 114208327604
    assert p21 * q22 - q21 * p22 == 1  # unimodularity of consecutive convergents!
    print("[PASS] Unimodularity p_21 * q_22 - q_21 * p_22 = 1 and q_21 + q_22 = (72057431991, 114208327604)")


def main() -> None:
    t0 = time.time()
    primes = sieve_primes(2_000_000)
    assert len(primes) == 148931  # primes in [5, 2_000_000)
    verify_pillar1(primes)
    verify_pillar2(primes)
    dt = time.time() - t0
    rss_mib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print("\n" + "=" * 78)
    print(f"ALL WAVE 21B EXACT CHECKS PASSED in {dt:.2f}s | Peak RSS: {rss_mib:.2f} MiB")
    print("=" * 78)


if __name__ == "__main__":
    main()
