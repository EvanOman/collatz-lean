#!/usr/bin/env python3
"""Wave 19B exact verification & certificate generator.

Verifies both pillars of Collatz/Wave19/ReachOnePowerLowerBound.lean using exact
integer / Fraction arithmetic:

1. Pillar 1 (3n + 1 Applegate-Lagarias power-law lower bound on Collatz.iter):
   - Computes and verifies an exact integer bottom-up DP certificate mod 3^7 = 2187
     (a_max = 16, B = 10000) achieving alpha = 39 / 50 = 0.78 (hence also 77 / 100
     and 3 / 4 = 0.75).
   - Verifies exact step weight bounds w[a]^q * 2^(p*a) <= B^q * 3^p for all a = 1..16.
   - Verifies exact backward-tree disjointness, Collatz.iter bridge, and finite-N
     reach-1 counts on Icc 1 N for N <= 5000.

2. Pillar 2 (5n + 1 multi-tree control-map barrier):
   - Verifies three pairwise-disjoint 5n + 1 Syracuse cycles {1, 3}, {13, 33, 83},
     and {17, 43, 27}, together with non-cycle backward-tree roots u1 = 19, u2 = 211,
     u3 = 691.
   - Computes and verifies an exact integer mod-25 backward-tree certificate
     (k = 2, a_max = 20, B = 10000) achieving beta = 1 / 4 = 0.25 simultaneously on
     all three pairwise-disjoint basins.
   - Verifies exact pairwise disjointness and empirical basin counts up to N = 5000.

Usage:
    python3 scripts/wave19_19b.py
    python3 scripts/wave19_19b.py --emit-lean
"""

from __future__ import annotations

import argparse
import sys
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Basic 3n + 1 and 5n + 1 Syracuse / Collatz maps
# ---------------------------------------------------------------------------

def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def two_val(n: int) -> int:
    assert n > 0
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def syr_c(c: int, x: int) -> tuple[int, int]:
    y = c * x + 1
    a = two_val(y)
    return y >> a, a


def syr3(x: int) -> int:
    return syr_c(3, x)[0]


def syr5(x: int) -> int:
    return syr_c(5, x)[0]


def back_step(c: int, a: int, u: int) -> int | None:
    num = (1 << a) * u - 1
    if num % c != 0:
        return None
    return num // c


# ---------------------------------------------------------------------------
# Exact integer lower-bound weights w[a] <= B * (c / 2^a)^(p / q)
# ---------------------------------------------------------------------------

def exact_step_weights(c: int, a_max: int, p: int, q: int, B: int) -> list[int]:
    w = [0] * (a_max + 1)
    alpha = p / q
    for a in range(1, a_max + 1):
        val = int(B * ((c / (1 << a)) ** alpha))
        rhs = (B ** q) * (c ** p)
        pow2 = 1 << (p * a)
        while ((val + 1) ** q) * pow2 <= rhs:
            val += 1
        while (val ** q) * pow2 > rhs:
            val -= 1
        assert val >= 1
        assert (val ** q) * pow2 <= rhs
        assert ((val + 1) ** q) * pow2 > rhs
        w[a] = val
    return w


# ---------------------------------------------------------------------------
# Pillar 1: 3n + 1 bottom-up DP certificate (k = 7, a_max = 16, alpha = 39/50)
# ---------------------------------------------------------------------------

def build_3n1_certificate(
    k: int = 7,
    a_max: int = 16,
    p: int = 39,
    q: int = 50,
    B: int = 10000,
    scale: int = 5000,
    iters: int = 140,
) -> tuple[list[int], list[int], dict[int, list[int]], int]:
    mod = 3 ** k
    w = exact_step_weights(3, a_max, p, q, B)
    wf = [w[a] / B for a in range(a_max + 1)]

    # Smooth power iteration to find positive eigenvector c[r]
    cf = [1.0 if r % 3 != 0 else 0.0 for r in range(mod)]
    for _ in range(iters):
        dp_f: dict[int, list[float]] = {}
        for mp in range(1, k):
            m = 3 ** mp
            base = [float("inf")] * m
            for r in range(mod):
                if r % 3 != 0:
                    rm = r % m
                    if cf[r] < base[rm]:
                        base[rm] = cf[r]
            if mp == 1:
                dp_f[1] = base
            else:
                prev = dp_f[mp - 1]
                pm = 3 ** (mp - 1)
                cur = [0.0] * m
                for r in range(m):
                    if r % 3 != 0:
                        s = 0.0
                        for a in range(1, a_max + 1):
                            num = (1 << a) * r - 1
                            if num % 3 == 0:
                                ch = (num // 3) % pm
                                if ch % 3 != 0:
                                    s += wf[a] * prev[ch]
                        cur[r] = max(base[r], s)
                dp_f[mp] = cur
        prev = dp_f[k - 1]
        pm = 3 ** (k - 1)
        sv = [0.0] * mod
        for r in range(mod):
            if r % 3 != 0:
                s = 0.0
                for a in range(1, a_max + 1):
                    num = (1 << a) * r - 1
                    if num % 3 == 0:
                        ch = (num // 3) % pm
                        if ch % 3 != 0:
                            s += wf[a] * prev[ch]
                sv[r] = s
        avg = sum(sv[r] for r in range(mod) if r % 3 != 0) / (2 * (3 ** (k - 1)))
        for r in range(mod):
            if r % 3 != 0:
                cf[r] = 0.5 * cf[r] + 0.5 * (sv[r] / avg)

    c_int = [max(1, int(round(cf[r] * scale))) if r % 3 != 0 else 0 for r in range(mod)]
    dp_int, min_gap = verify_3n1_integer_dp(c_int, w, k, a_max, B)
    return w, c_int, dp_int, min_gap


def verify_3n1_integer_dp(
    c_int: list[int], w: list[int], k: int, a_max: int, B: int
) -> tuple[dict[int, list[int]], int]:
    """Pure-integer verification matching the Lean TTree DP definition verbatim."""
    mod = 3 ** k
    assert len(c_int) == mod
    for r in range(mod):
        if r % 3 != 0:
            assert c_int[r] > 0

    # Compute base[mp] top-down via exact 3-way collapse (matching TTree.collapse)
    base: dict[int, list[int]] = {k: list(c_int)}
    for mp in range(k - 1, 0, -1):
        m = 3 ** mp
        hi = base[mp + 1]
        lo = [0] * m
        for r in range(m):
            if r % 3 != 0:
                lo[r] = min(hi[r], hi[r + m], hi[r + 2 * m])
        base[mp] = lo

    # Cross-check that base[mp][r] == min_{r' == r mod 3^mp} c_int[r']
    for mp in range(1, k):
        m = 3 ** mp
        for r in range(mod):
            if r % 3 != 0:
                assert base[mp][r % m] <= c_int[r]

    # Bottom-up integer DP
    dp: dict[int, list[int]] = {1: list(base[1])}
    for mp in range(2, k):
        m = 3 ** mp
        pm = 3 ** (mp - 1)
        prev = dp[mp - 1]
        cur = [0] * m
        for r in range(m):
            if r % 3 != 0:
                s = 0
                for a in range(1, a_max + 1):
                    num = (1 << a) * r - 1
                    if num % 3 == 0:
                        ch = (num // 3) % pm
                        if ch % 3 != 0:
                            s += w[a] * prev[ch]
                cur[r] = max(base[mp][r], s // B)
        dp[mp] = cur

    # Root check at mp = k: B * c[r] <= sum_{a valid} w[a] * dp[k - 1][child]
    pm = 3 ** (k - 1)
    prev = dp[k - 1]
    min_gap = 10 ** 30
    for r in range(mod):
        if r % 3 != 0:
            s = 0
            for a in range(1, a_max + 1):
                num = (1 << a) * r - 1
                if num % 3 == 0:
                    ch = (num // 3) % pm
                    if ch % 3 != 0:
                        s += w[a] * prev[ch]
            assert s >= B * c_int[r], f"Failed at r={r}: s={s} < {B * c_int[r]}"
            gap = (s // B) - c_int[r]
            if gap < min_gap:
                min_gap = gap
    return dp, min_gap


# ---------------------------------------------------------------------------
# Pillar 2: 5n + 1 three disjoint cycles & mod-25 beta = 1/4 certificate
# ---------------------------------------------------------------------------

def build_5n1_certificate(
    a_max: int = 20,
    p: int = 1,
    q: int = 4,
    B: int = 10000,
    scale: int = 1000,
    iters: int = 140,
) -> tuple[list[int], list[int], list[int], int]:
    mod = 25
    w = exact_step_weights(5, a_max, p, q, B)
    wf = [w[a] / B for a in range(a_max + 1)]

    cf = [1.0 if r % 5 != 0 else 0.0 for r in range(mod)]
    for _ in range(iters):
        base1 = [float("inf")] * 5
        for r in range(mod):
            if r % 5 != 0:
                rm = r % 5
                if cf[r] < base1[rm]:
                    base1[rm] = cf[r]
        sv = [0.0] * mod
        for r in range(mod):
            if r % 5 != 0:
                s = 0.0
                for a in range(1, a_max + 1):
                    num = (1 << a) * r - 1
                    if num % 5 == 0:
                        ch = (num // 5) % 5
                        if ch % 5 != 0:
                            s += wf[a] * base1[ch]
                sv[r] = s
        avg = sum(sv[r] for r in range(mod) if r % 5 != 0) / 20.0
        for r in range(mod):
            if r % 5 != 0:
                cf[r] = 0.5 * cf[r] + 0.5 * (sv[r] / avg)

    c5 = [max(1, int(round(cf[r] * scale))) if r % 5 != 0 else 0 for r in range(mod)]
    base1_i = [0] * 5
    for rm in range(1, 5):
        base1_i[rm] = min(c5[rm + 5 * j] for j in range(5))
    min_gap = 10 ** 30
    for r in range(mod):
        if r % 5 != 0:
            assert c5[r] > 0
            s = 0
            for a in range(1, a_max + 1):
                num = (1 << a) * r - 1
                if num % 5 == 0:
                    ch = (num // 5) % 5
                    if ch % 5 != 0:
                        s += w[a] * base1_i[ch]
            assert s >= B * c5[r], f"5n+1 failed at r={r}: s={s} < {B * c5[r]}"
            min_gap = min(min_gap, (s // B) - c5[r])
    return w, c5, base1_i, min_gap


def verify_empirical_checks() -> dict[str, int]:
    # 1. Verify back_step properties & Collatz.iter bridge on all odd u in [5..200], 3 ∤ u
    for u in range(5, 200, 2):
        if u % 3 == 0:
            continue
        for a in range(1, 13):
            v = back_step(3, a, u)
            if v is not None and v % 3 != 0:
                assert v >= 5 and v % 2 == 1
                assert 3 * v == (1 << a) * u - 1 < (1 << a) * u
                nxt, aval = syr_c(3, v)
                assert nxt == u and aval == a
                cur = v
                for _ in range(a + 1):
                    cur = collatz_step(cur)
                assert cur == u

    # 2. Count reach-1 total, odd, and T(5) up to N = 5000
    reach_cache: dict[int, bool] = {1: True}
    t5_cache: dict[int, bool] = {1: False, 5: True}

    def reaches_one(n: int) -> bool:
        path = []
        cur = n
        while cur not in reach_cache:
            path.append(cur)
            cur = collatz_step(cur)
        res = reach_cache[cur]
        for x in path:
            reach_cache[x] = res
        return res

    def in_t5(w: int) -> bool:
        path = []
        cur = w
        while cur not in t5_cache:
            path.append(cur)
            cur = syr3(cur)
        res = t5_cache[cur]
        for x in path:
            t5_cache[x] = res
        return res

    N = 5000
    reach_all = sum(1 for n in range(1, N + 1) if reaches_one(n))
    reach_odd = sum(1 for n in range(1, N + 1, 2) if reaches_one(n))
    t5_cnt = sum(1 for n in range(1, N + 1, 2) if in_t5(n))
    assert reach_all == N  # Collatz holds up to 5000
    assert t5_cnt <= reach_odd <= reach_all

    # 3. Verify 5n + 1 three disjoint cycles & roots
    assert syr5(1) == 3 and syr5(3) == 1
    assert syr5(13) == 33 and syr5(33) == 83 and syr5(83) == 13
    assert syr5(17) == 43 and syr5(43) == 27 and syr5(27) == 17
    c1, c2, c3 = {1, 3}, {13, 33, 83}, {17, 43, 27}
    assert c1.isdisjoint(c2) and c1.isdisjoint(c3) and c2.isdisjoint(c3)
    assert syr5(19) == 3 and 19 not in c1 and 19 % 5 != 0
    assert syr5(211) == 33 and 211 not in c2 and 211 % 5 != 0
    assert syr5(691) == 27 and 691 not in c3 and 691 % 5 != 0

    # Empirical 5n + 1 basin counts up to N = 5000 (bounded 200 syr5 steps)
    b1 = b13 = b17 = 0
    for n in range(1, N + 1, 2):
        cur = n
        hit = 0
        for _ in range(200):
            if cur in c1:
                hit = 1
                break
            if cur in c2:
                hit = 13
                break
            if cur in c3:
                hit = 17
                break
            if cur > 10 ** 30:
                break
            cur = syr5(cur)
        if hit == 1:
            b1 += 1
        elif hit == 13:
            b13 += 1
        elif hit == 17:
            b17 += 1
    assert b1 > 0 and b13 > 0 and b17 > 0
    return {
        "N": N,
        "reach_all": reach_all,
        "reach_odd": reach_odd,
        "t5_cnt": t5_cnt,
        "basin5_1": b1,
        "basin5_13": b13,
        "basin5_17": b17,
    }


def emit_ttree_lean(vals: list[int], depth: int, base: int = 0, p3: int = 1) -> str:
    """Emit compact Lean TTree expression in LSD-first base-3 order."""
    if depth == 0:
        return f".leaf {vals[base]}"
    c0 = emit_ttree_lean(vals, depth - 1, base, 3 * p3)
    c1 = emit_ttree_lean(vals, depth - 1, base + p3, 3 * p3)
    c2 = emit_ttree_lean(vals, depth - 1, base + 2 * p3, 3 * p3)
    return f".node ({c0}) ({c1}) ({c2})"


def emit_root_ttree_lean(vals: list[int], depth: int) -> str:
    """Emit root TTree with dummy c0 = .leaf 0 (since multiples of 3 are unused)."""
    assert depth >= 1
    c1 = emit_ttree_lean(vals, depth - 1, 1, 3)
    c2 = emit_ttree_lean(vals, depth - 1, 2, 3)
    return f"TTree.node (.leaf 0) ({c1}) ({c2})"


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 19B exact verification & certificate generator")
    parser.add_argument("--emit-lean", action="store_true", help="Print Lean certificate snippets")
    args = parser.parse_args()

    t0 = time.perf_counter()

    # Pillar 1: 3n + 1 at alpha = 39 / 50 = 0.78 (k = 7, a_max = 16, B = 10000)
    w3, c3, _dp3, gap3 = build_3n1_certificate(
        k=7, a_max=16, p=39, q=50, B=10000, scale=5000
    )
    c3_pos = [x for x in c3 if x > 0]

    # Pillar 2: 5n + 1 at beta = 1 / 4 = 0.25 (k = 2, a_max = 20, B = 10000)
    w5, c5, base5, gap5 = build_5n1_certificate(
        a_max=20, p=1, q=4, B=10000, scale=1000
    )
    c5_pos = [x for x in c5 if x > 0]

    emp = verify_empirical_checks()
    elapsed = time.perf_counter() - t0

    print("=== Wave 19B Exact Verification Summary ===")
    print(
        f"Pillar 1 (3n+1): k=7 (mod 2187), a_max=16, alpha=39/50=0.78 (=> 77/100, 3/4), "
        f"B=10000, min_gap={gap3}, c_range=[{min(c3_pos)}, {max(c3_pos)}]"
    )
    print(f"  w3[1..16] = {w3[1:]}")
    print(
        f"Pillar 2 (5n+1): k=2 (mod 25), a_max=20, beta=1/4=0.25, "
        f"B=10000, min_gap={gap5}, c5_range=[{min(c5_pos)}, {max(c5_pos)}]"
    )
    print(f"  w5[1..20] = {w5[1:]}")
    print(f"  base5[1..4] = {base5[1:]}")
    print(f"  c5[0..24] = {c5}")
    print(
        f"Empirical checks (N={emp['N']}): reach_all={emp['reach_all']}, "
        f"reach_odd={emp['reach_odd']}, |T(5) cap [1..N]|={emp['t5_cnt']}"
    )
    print(
        f"Empirical 5n+1 basins (N={emp['N']}, <=200 steps): "
        f"Basin5(1)={emp['basin5_1']}, Basin5(13)={emp['basin5_13']}, "
        f"Basin5(17)={emp['basin5_17']}"
    )
    print(f"All assertions passed in {elapsed:.3f}s.")

    if args.emit_lean:
        print("\n--- LEAN 3n+1 w3 ---")
        for a in range(1, len(w3)):
            print(f"  | {a} => {w3[a]}")
        print("\n--- LEAN 3n+1 c3_c1 (depth 6) ---")
        print(emit_ttree_lean(c3, 6, 1, 3))
        print("\n--- LEAN 3n+1 c3_c2 (depth 6) ---")
        print(emit_ttree_lean(c3, 6, 2, 3))
        print("\n--- LEAN 5n+1 w5 ---")
        for a in range(1, len(w5)):
            print(f"  | {a} => {w5[a]}")
        print("\n--- LEAN 5n+1 c5 ---")
        for r in range(25):
            if r % 5 != 0:
                print(f"  | {r} => {c5[r]}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
