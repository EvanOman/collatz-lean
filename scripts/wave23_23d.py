#!/usr/bin/env python3
"""Wave 23D: Exact Binary-Extension Popcount Stopping-Time Trees & Branching Census.

Explores and certifies the exact finite binary-extension stopping-time reduction
tree E_w for the standard Collatz map (3n + 1), computes exact branching sizes
|E_w|, surviving-branch counts, branching ratios, minimal uniform stopping-time
bounds T_max(w), emits compact Lean 4 StopTree certificates, and verifies the
sharp popcount = 2 separation against 3n - 1 and 5n + 1.
"""

from __future__ import annotations

import argparse
import json
import time
from dataclasses import dataclass
from typing import List, Tuple


def terras_step(n: int) -> Tuple[int, int]:
    """One Terras step: returns (next_n, odd_flag).
    If n is even: 1 Collatz step (n // 2), odd_flag = 0.
    If n is odd:  2 Collatz steps ((3*n + 1) // 2), odd_flag = 1.
    """
    if n & 1 == 0:
        return n >> 1, 0
    return (3 * n + 1) >> 1, 1


def find_lift_drop(r: int, max_s: int = 2000) -> Tuple[int, int, int]:
    """Find the minimal S >= 1 such that 3^K < 2^S and terrasIter S r <= r
    (and terrasIter S r < r when r > 1).
    Returns (S, K, y) where t = S + K is the exact Collatz.iter step count.
    """
    cur = r
    K = 0
    pow3 = 1
    pow2 = 1
    for S in range(1, max_s + 1):
        cur, odd = terras_step(cur)
        if odd:
            K += 1
            pow3 *= 3
        pow2 <<= 1
        if pow3 < pow2 and ((r == 1 and cur <= r) or (r > 1 and cur < r)):
            return S, K, cur
    raise RuntimeError(f"No lift drop found for r={r} within max_s={max_s}")


def find_strict_drop_terras(n: int, max_steps: int = 5000) -> Tuple[int, int, int]:
    """Find the minimal Terras S >= 1 such that terrasIter S n < n (for n > 1).
    Returns (S, K, y) where t = S + K is the exact Collatz.iter step count.
    """
    cur = n
    K = 0
    for S in range(1, max_steps + 1):
        cur, odd = terras_step(cur)
        if odd:
            K += 1
        if cur < n:
            return S, K, cur
    raise RuntimeError(f"No strict drop found for n={n} within max_steps={max_steps}")


def exact_collatz_stopping_time(n: int, max_steps: int = 10000) -> int:
    """Exact minimal t >= 1 with Collatz.iter t n < n (for n > 1)."""
    cur = n
    for t in range(1, max_steps + 1):
        if cur & 1 == 0:
            cur >>= 1
        else:
            cur = 3 * cur + 1
        if cur < n:
            return t
    raise RuntimeError(f"No Collatz drop for n={n}")


@dataclass
class NodeInfo:
    r: int
    weight: int
    bit_len: int
    S_lift: int
    K_lift: int
    y_lift: int
    t_lift: int
    S_strict: int
    K_strict: int
    t_strict: int
    num_children: int


def build_tree_levels(max_weight: int) -> List[List[NodeInfo]]:
    """Build exact exception sets E_1, E_2, ..., E_{max_weight}."""
    levels: List[List[NodeInfo]] = []
    curr_nodes = [1]
    for w in range(1, max_weight + 1):
        level_info: List[NodeInfo] = []
        next_nodes: List[int] = []
        for r in curr_nodes:
            bl = r.bit_length()
            S_lift, K_lift, y_lift = find_lift_drop(r)
            if r > 1:
                S_st, K_st, _ = find_strict_drop_terras(r)
                t_st = S_st + K_st
            else:
                S_st, K_st, t_st = S_lift, K_lift, S_lift + K_lift
            children = [(1 << a) + r for a in range(bl, S_lift)]
            level_info.append(
                NodeInfo(
                    r=r,
                    weight=w,
                    bit_len=bl,
                    S_lift=S_lift,
                    K_lift=K_lift,
                    y_lift=y_lift,
                    t_lift=S_lift + K_lift,
                    S_strict=S_st,
                    K_strict=K_st,
                    t_strict=t_st,
                    num_children=len(children),
                )
            )
            if w < max_weight:
                next_nodes.extend(children)
        levels.append(level_info)
        curr_nodes = next_nodes
    return levels


def build_stop_tree_lean(r: int, depth: int) -> str:
    """Emit a compact Lean StopTree literal certifying depth extra bits above r."""
    if depth == 0:
        S, _, _ = find_strict_drop_terras(r)
        return f".leaf {S}"
    S, _, _ = find_lift_drop(r)
    bl = r.bit_length()
    if S <= bl:
        return f".branch {S} []"
    children = [build_stop_tree_lean((1 << a) + r, depth - 1) for a in range(bl, S)]
    if depth == 1:
        # Leaf list: pack compactly onto lines
        return f".branch {S} [{', '.join(children)}]"
    inner = ",\n".join(children)
    return f".branch {S} [\n{inner}\n]"


def build_stop_tree_compact_lines(r: int, depth: int, indent: int = 2) -> str:
    """Emit a readable, nicely indented Lean StopTree literal."""
    pad = " " * indent
    if depth == 0:
        S, _, _ = find_strict_drop_terras(r)
        return f"L {S}"
    S, _, _ = find_lift_drop(r)
    bl = r.bit_length()
    if S <= bl:
        return f"B {S} []"
    if depth == 1:
        # All children are leaves; emit as a single compact B S [L s1, L s2, ...] or leafList!
        leaf_s = [str(find_strict_drop_terras((1 << a) + r)[0]) for a in range(bl, S)]
        return f"BL {S} [{', '.join(leaf_s)}]"
    children = [
        build_stop_tree_compact_lines((1 << a) + r, depth - 1, indent + 2)
        for a in range(bl, S)
    ]
    joined = (",\n" + pad + "  ").join(children)
    return f"B {S} [\n{pad}  {joined}\n{pad}]"


def verify_control_maps() -> dict:
    """Verify exact popcount = 2 (and 3) cycles for 3n - 1 and 5n + 1."""
    def iter_minus(n: int) -> int:
        return n >> 1 if (n & 1) == 0 else 3 * n - 1

    def iter_five(n: int) -> int:
        return n >> 1 if (n & 1) == 0 else 5 * n + 1

    def orbit_cycle(f, start: int, limit: int = 100) -> List[int]:
        cur = start
        orbit = [cur]
        for _ in range(limit):
            cur = f(cur)
            if cur == start:
                return orbit
            orbit.append(cur)
        raise RuntimeError(f"No cycle for {start}")

    c_minus_5 = orbit_cycle(iter_minus, 5)
    c_minus_17 = orbit_cycle(iter_minus, 17)
    c_five_17 = orbit_cycle(iter_five, 17)
    c_five_13 = orbit_cycle(iter_five, 13)
    return {
        "3n-1_5": {
            "cycle": c_minus_5,
            "period": len(c_minus_5),
            "min": min(c_minus_5),
            "popcount": bin(5).count("1"),
        },
        "3n-1_17": {
            "cycle": c_minus_17,
            "period": len(c_minus_17),
            "min": min(c_minus_17),
            "popcount": bin(17).count("1"),
        },
        "5n+1_17": {
            "cycle": c_five_17,
            "period": len(c_five_17),
            "min": min(c_five_17),
            "popcount": bin(17).count("1"),
        },
        "5n+1_13": {
            "cycle": c_five_13,
            "period": len(c_five_13),
            "min": min(c_five_13),
            "popcount": bin(13).count("1"),
        },
    }


def bit_positions(n: int) -> List[int]:
    """Return sorted list of bit indices where n has a 1-bit."""
    pos = []
    i = 0
    while n > 0:
        if n & 1:
            pos.append(i)
        n >>= 1
        i += 1
    return pos


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 23D popcount stopping-time tree explorer")
    parser.add_argument("--max-weight", type=int, default=7, help="Max Hamming weight W to explore")
    parser.add_argument("--emit-tree", type=int, default=0, help="Emit compact Lean StopTree for weight W")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary")
    args = parser.parse_args()

    if args.emit_tree > 0:
        W = args.emit_tree
        print(build_stop_tree_compact_lines(1, W - 1, indent=2))
        return

    t0 = time.perf_counter()
    levels = build_tree_levels(args.max_weight)
    elapsed = time.perf_counter() - t0

    summary = []
    for idx, lvl in enumerate(levels):
        w = idx + 1
        surviving = [nd for nd in lvl if nd.num_children > 0]
        terminated = len(lvl) - len(surviving)
        max_S = max(nd.S_lift for nd in lvl) if lvl else 0
        max_t_lift = max(nd.t_lift for nd in lvl) if lvl else 0
        max_t_strict = max((nd.t_strict for nd in lvl if nd.r > 1), default=0)
        if w == 1:
            T_max_w = 1
            worst_r, worst_t = 2, 1
        else:
            prev_anc_max = max(nd.t_lift for prev in levels[: w - 1] for nd in prev)
            T_max_w = max(1, prev_anc_max, max_t_strict)
            worst_nd = max(lvl, key=lambda nd: nd.t_strict if nd.r > 1 else 0)
            worst_r, worst_t = worst_nd.r, worst_nd.t_strict
            # Verify exact Collatz stopping time matches Terras t_strict
            assert exact_collatz_stopping_time(worst_r) == worst_t
        ratio = (len(lvl) / len(levels[idx - 1])) if idx > 0 else 1.0
        total_up_to_w = sum(len(levels[j]) for j in range(w))
        summary.append({
            "w": w,
            "size_E_w": len(lvl),
            "total_nodes_le_w": total_up_to_w,
            "surviving_branch_nodes": len(surviving),
            "terminated_nodes": terminated,
            "growth_ratio": round(ratio, 3),
            "max_S_lift": max_S,
            "max_t_lift": max_t_lift,
            "max_t_strict": max_t_strict,
            "T_max_le_w": T_max_w,
            "worst_r": worst_r,
            "worst_r_bits": bit_positions(worst_r),
            "worst_t": worst_t,
        })

    controls = verify_control_maps()

    if args.json:
        print(json.dumps({"elapsed_s": round(elapsed, 4), "levels": summary, "controls": controls}, indent=2))
        return

    print(f"Wave 23D Exact Popcount Tree Census (max_weight={args.max_weight}, elapsed={elapsed:.3f}s)")
    print(
        f"{'w':>2} | {'|E_w|':>7} | {'Cumul':>7} | {'Surv':>6} | {'Term':>5} | {'Ratio':>6} | "
        f"{'max S':>5} | {'T_max(<=w)':>10} | {'worst r (bits)'}"
    )
    print("-" * 105)
    for row in summary:
        print(
            f"{row['w']:>2} | {row['size_E_w']:>7} | {row['total_nodes_le_w']:>7} | "
            f"{row['surviving_branch_nodes']:>6} | {row['terminated_nodes']:>5} | "
            f"{row['growth_ratio']:>6.2f} | {row['max_S_lift']:>5} | "
            f"{row['T_max_le_w']:>10} | {row['worst_r']} {row['worst_r_bits']}"
        )

    print("\nExplicit levels E_1..E_4:")
    for w_idx in range(min(4, len(levels))):
        print(f"  E_{w_idx+1} ({len(levels[w_idx])} nodes):")
        for nd in levels[w_idx]:
            print(
                f"    r={nd.r} (bits={nd.bit_len}, set_bits={bit_positions(nd.r)}): "
                f"S={nd.S_lift}, K={nd.K_lift}, t={nd.t_lift}, y={nd.y_lift}, "
                f"children={nd.num_children}"
            )

    print("\nControl map cycles at popcount = 2 (and 3):")
    for k, v in controls.items():
        print(f"  {k}: popcount={v['popcount']}, period={v['period']}, min={v['min']}, cycle={v['cycle']}")


if __name__ == "__main__":
    main()
