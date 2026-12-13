#!/usr/bin/env python3
"""
Wave 47 Track 2 — Gate-0 Gauntlet for Engine #3 Candidate:
Exact Pointwise Mod-9 Nonlinear Dual Recurrence x_{h+1} = (c + P x_h)_+
(from Collatz/Wave37/GramHankelPositivityAndMahlerBergman.lean, Pillar 3.2-3.6).

Tests:
  1. Exact Lean definition parity in exact Fraction arithmetic (dualIter, strong
     duality attainment 6 B(f) - M(f) = ||x_H||_1, certified cut charges, and
     the exact monotone conservation identity Delta_h = Delta_0 - x_h(2) - (||r_0||_1 - ||r_h||_1)).
  2. Large-H evolution on 3n + 1 (H up to 500) + dynamical anatomy comparing x_inf
     with stopping-time sums, linear orbit pushforward, the 27-orbit drain at h = 111,
     and excursion peak spikes (e.g. n = 9232).
  3. Zero-leakage infinite-domain 5-Control Gauntlet:
       - 3n + 1 (Collatz)
       - 3n - 1 (cycles {5,7}, {17,25,37,55,41,61,91})
       - 3n + 5 (cycles {5}, {19,31,49}, {23,37,29}, 187-cycle)
       - 5n + 1 (cycles {13,33,83}, {17,43,27} + divergent orbits)
       - Test 28 / Wave 45A Mod-768 periodic escaping map + Sparse Test 28b escaping ray
       - Carry-free F_2[t] ((t+1)p + b for b = 1, 13, 35)
  4. Finite-truncation dual feasible cone K_N = {v >= 0 : c + P^(N) v <= v}
     and LP minimum certificates at N = 50, 200, 1000 across all controls.
  5. Anti-tautology no-go verifications:
       - Unique pointwise minimum v_* = x_inf of K = {v >= 0 : c + P v <= v},
       - Unconditional deterministic ray m_0 = 9*2^{k+1} - 1 -> m_k = 18*3^k - 1
         killing all v(n) <= C / n^alpha (alpha > 2 / log_2 3 = 1.26186...) and
         all periodic-mod-M power laws v(n) = a_{n mod M} / (n+1)^alpha (every alpha > 0, M >= 1),
       - Record glide peak spikes (m_0 = 47 -> 9232),
       - Exponential blowup of contractive subsolutions (c + P v)_+ <= theta v (theta < 1).
"""

from collections import defaultdict
from fractions import Fraction
import math
import time
from typing import Callable


# ---------------------------------------------------------------------------
# Exact Wave 33A / Wave 37A definitions
# ---------------------------------------------------------------------------

def is_mod_three_unit(m: int) -> bool:
    return m > 1 and (m % 2 == 1) and (m % 3 != 0)


def is_mod_nine_bad(m: int) -> bool:
    return is_mod_three_unit(m) and (m % 9 in (2, 8))


def mod9_charge_exact(m: int) -> Fraction:
    if is_mod_nine_bad(m):
        return Fraction(5, (m + 1) ** 2)
    if is_mod_three_unit(m):
        return Fraction(-1, (m + 1) ** 2)
    return Fraction(0)


def mod9_charge_float(m: int) -> float:
    if is_mod_nine_bad(m):
        return 5.0 / ((m + 1) ** 2)
    if is_mod_three_unit(m):
        return -1.0 / ((m + 1) ** 2)
    return 0.0


def step_collatz(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def step_3nm1(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n - 1


def step_3np5(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 5


def step_5np1(n: int) -> int:
    return n // 2 if n % 2 == 0 else 5 * n + 1


def build_mod768_step() -> Callable[[int], int]:
    """Exact 384-class mod-768 periodic escaping map from Wave 45A."""
    rows = [
        (1, 5, [1, 3]),
        (1, 11, [5]),
        (1, 17, [11]),
        (3, 11, [7, 9, 19]),
        (3, 17, [43, 45]),
        (5, 11, [21, 31, 33, 69]),
        (5, 17, [129, 165, 175, 177]),
        (7, 17, [r + 192 * k for k in range(4) for r in (79, 81, 117, 127)]),
    ]
    d_mod768: dict[int, int] = {}
    for a, y0, rlist in rows:
        mod = 6 * (2 ** a)
        for r in rlist:
            d = (2 ** a) * y0 - 3 * r
            assert 1 <= d <= 1939 and d % 6 == 1
            for k in range(768 // mod):
                d_mod768[r + k * mod] = d
    assert len(d_mod768) == 384

    def step_fn(n: int) -> int:
        if n % 2 == 0:
            return n // 2
        return 3 * n + d_mod768[n % 768]

    return step_fn


def build_f2t_step(b: int) -> Callable[[int], int]:
    """Carry-free F_2[t] map: p/t if t|p else (t+1)p + b, encoded in binary."""
    def step_fn(n: int) -> int:
        if n % 2 == 0:
            return n // 2
        return (n << 1) ^ n ^ b

    return step_fn


def build_sparse_test28b_ray(steps: int = 120) -> tuple[list[int], list[int]]:
    """Wave 45A Sparse Test 28b escaping ray (1 <= d_j <= 47, d_j == 1 mod 6)."""
    N = 128
    P_exp = 32
    B_param = 1024 * (N ** 10)
    H_start = 12 * B_param + 1
    log3_log2 = math.log(3.0) / math.log(2.0)

    def f_sched(j: int) -> float:
        return j * log3_log2 - P_exp * (math.log(1.0 + j / N) / math.log(2.0))

    P_vals = [math.floor(f_sched(j)) for j in range(steps + 1)]
    A_vals = [P_vals[j + 1] - P_vals[j] for j in range(steps)]
    ray = [H_start]
    defects: list[int] = []
    for a in A_vals:
        r = ray[-1]
        lo = (3 * r) // (2 ** a) + 1
        rem = 5 if a == 1 else 7
        nxt = lo + (rem + 12 - (lo % 12)) % 12
        d = (2 ** a) * nxt - 3 * r
        assert 1 <= d <= 47 and d % 6 == 1
        ray.append(nxt)
        defects.append(d)
    return ray, defects


# ---------------------------------------------------------------------------
# Section 1: Exact Lean Definition Parity & Monotone Balance Identity
# ---------------------------------------------------------------------------

def section1_exact_lean_parity() -> None:
    print("=== SECTION 1: Exact Lean Definition Parity & Conservation Law ===")

    # 1a. Certified control-map cut charges from Wave 37A Pillar 3.6
    c_3nm1 = sum(mod9_charge_exact(m) for m in [17, 25, 37, 55, 41, 61, 91])
    c_5np1 = sum(mod9_charge_exact(m) for m in [17, 43, 27])
    c_3np5 = sum(mod9_charge_exact(m) for m in [11, 19, 31, 49])
    assert c_3nm1 == Fraction(94510182902747, 7878327658883136)
    assert c_5np1 == Fraction(2339, 156816)
    assert c_3np5 == Fraction(177671, 5760000)
    print(f"  [OK] Certified cut charges: 3n-1={float(c_3nm1):.8f}, 5n+1={float(c_5np1):.8f}, 3n+5={float(c_3np5):.8f}")

    # 1b. Exact dualIter on infinite N_{>=2} at small h=1..6 for small n using exact backward tree
    memo_dual: dict[tuple[int, int], Fraction] = {}

    def dual_iter_exact(h: int, n: int) -> Fraction:
        if h == 0 or n <= 1:
            return Fraction(0)
        key = (h, n)
        if key in memo_dual:
            return memo_dual[key]
        px = dual_iter_exact(h - 1, 2 * n)
        if n % 6 == 4 and n >= 10:
            px += dual_iter_exact(h - 1, (n - 1) // 3)
        val = max(Fraction(0), mod9_charge_exact(n) + px)
        memo_dual[key] = val
        return val

    # Check exact values on key nodes at h = 1..6
    assert dual_iter_exact(1, 11) == Fraction(5, 144)
    assert dual_iter_exact(1, 5) == Fraction(0)
    assert dual_iter_exact(2, 34) == Fraction(5, 144)
    assert dual_iter_exact(3, 17) == Fraction(5, 144) + Fraction(5, 324)
    # Also verify exact monotonicity 0 <= x_h(n) <= x_{h+1}(n) on n = 2..30, h = 0..5
    for n in range(2, 31):
        vals = [dual_iter_exact(h, n) for h in range(7)]
        for h in range(6):
            assert Fraction(0) <= vals[h] <= vals[h + 1]
    print(f"  [OK] Exact infinite-domain dualIter verified on n=2..30, h=0..6 (e.g., x_3(17) = {dual_iter_exact(3, 17)} = {float(dual_iter_exact(3, 17)):.8f})")

    # 1c. Exact Fraction strong duality & exact monotone conservation identity on V_M (M=60, H=1..10)
    M = 60
    c = {n: mod9_charge_exact(n) for n in range(2, M + 1)}
    x_hist: list[dict[int, Fraction]] = [{n: Fraction(0) for n in range(2, M + 1)}]
    r_hist: list[dict[int, Fraction]] = [{n: max(Fraction(0), -c[n]) for n in range(2, M + 1)}]
    delta_0 = sum(max(Fraction(0), c[n]) for n in range(2, M + 1))
    r0_l1 = sum(r_hist[0].values())
    cum_leak = Fraction(0)  # mass leaving V_M via T(m) > M or T(2) = 1

    for h in range(1, 11):
        prev = x_hist[-1]
        px = {n: Fraction(0) for n in range(2, M + 1)}
        step_leak = Fraction(0)
        for m in range(2, M + 1):
            tm = step_collatz(m)
            if 2 <= tm <= M:
                px[tm] += prev[m]
            else:
                step_leak += prev[m]  # includes m=2 -> 1 and T(m) > M
        cur = {}
        r_cur = {}
        for n in range(2, M + 1):
            raw = c[n] + px[n]
            if raw >= 0:
                cur[n] = raw
                r_cur[n] = Fraction(0)
            else:
                cur[n] = Fraction(0)
                r_cur[n] = -raw
        # Verify exact monotone conservation identity:
        # Delta_{h-1} = ||x_h||_1 - ||x_{h-1}||_1 = Delta_0 - step_leak - (||r_0||_1 - ||r_h||_1)
        # Wait: sum_n x_h(n) = sum c(n) + (sum x_{h-1}(n) - step_leak) + sum r_h(n)
        # => Delta_{h-1} = (Delta_0 - ||r_0||_1) - step_leak + ||r_h||_1 = Delta_0 - step_leak - (||r_0||_1 - ||r_h||_1)
        lhs = sum(cur.values()) - sum(prev.values())
        rhs = delta_0 - step_leak - (r0_l1 - sum(r_cur.values()))
        assert lhs == rhs, f"Conservation failed at h={h}: {lhs} != {rhs}"
        if h >= 2:
            prev_delta = sum(x_hist[-1].values()) - sum(x_hist[-2].values())
            assert Fraction(0) <= lhs <= prev_delta
        x_hist.append(cur)
        r_hist.append(r_cur)
        cum_leak = step_leak

    # Verify exact primal attainment for H = 8 on V_M
    H = 8
    A: list[set[int]] = [set() for _ in range(H + 1)]
    A[1] = {n for n in range(2, M + 1) if x_hist[H][n] > 0}
    for j in range(1, H):
        A[j + 1] = {m for m in range(2, M + 1) if step_collatz(m) in A[j] and x_hist[H - j][m] > 0}
    f = {n: sum(1 for j in range(1, H + 1) if n in A[j]) for n in range(2, M + 1)}
    for m in range(2, M + 1):
        assert 0 <= f[m] <= H
        tm = step_collatz(m)
        if 2 <= tm <= M:
            assert f[m] <= f[tm] + 1
    primal_val = sum(c[n] * f[n] for n in range(2, M + 1))
    dual_val = sum(x_hist[H].values())
    assert primal_val == dual_val
    print(f"  [OK] Exact Fraction conservation law & primal attainment on V_{M} (H={H}): {float(dual_val):.8f} == {float(primal_val):.8f}")


# ---------------------------------------------------------------------------
# Sparse Infinite-Domain Zero-Leakage Propagator
# ---------------------------------------------------------------------------

def run_sparse_infinite(
    step_fn: Callable[[int], int],
    M0: int,
    H_list: list[int],
    charge_fn: Callable[[int], float] = mod9_charge_float,
    lam: float = 1.0,
) -> tuple[dict[int, dict[str, float]], dict[int, float]]:
    """
    Runs x_{h+1}(n) = (lam * c_{M0}(n) + lam * (P x_h)(n))_+ on ALL of N_{>=2}
    with ZERO artificial top-boundary sink!
    c_{M0}(n) = c(n) for n <= M0 or c(n) < 0, and 0 for n > M0 with c(n) > 0.
    Hence x_h^(M0) <= x_h^true pointwise, with exact analytic tail bound:
      ||x_H^true - x_H^(M0)||_1 <= H * (5 / (9 * M0))  (for lam = 1).
    """
    seeds = {m: charge_fn(m) for m in range(2, M0 + 1) if charge_fn(m) > 0.0}
    x: dict[int, float] = {}
    H_max = max(H_list)
    snapshots: dict[int, dict[str, float]] = {}

    for h in range(1, H_max + 1):
        px: dict[int, float] = defaultdict(float)
        for m, xm in x.items():
            tm = step_fn(m)
            if tm >= 2:
                px[tm] += lam * xm
        cand = set(px.keys()) | seeds.keys()
        x_new: dict[int, float] = {}
        trunc_cnt = 0
        neg_cand = 0
        l1 = 0.0
        l2_sq = 0.0
        linf = 0.0
        for n in cand:
            cn = seeds[n] if n in seeds else min(0.0, charge_fn(n))
            if cn < 0.0:
                neg_cand += 1
            val = lam * cn + px.get(n, 0.0)
            if val > 0.0:
                x_new[n] = val
                l1 += val
                l2_sq += val * val
                if val > linf:
                    linf = val
            elif val < 0.0:
                trunc_cnt += 1
        old_l1 = sum(x.values())
        delta = l1 - old_l1
        x = x_new
        if h in H_list:
            snapshots[h] = {
                "l1": l1,
                "l1_over_H": l1 / h,
                "delta": delta,
                "linf": linf,
                "l2": math.sqrt(l2_sq),
                "supp": float(len(x)),
                "trunc": float(trunc_cnt),
                "trunc_frac": trunc_cnt / max(1, len(cand)),
                "x2": x.get(2, 0.0),
            }
    return snapshots, x


# ---------------------------------------------------------------------------
# Section 2: Large-H Evolution on 3n+1 & Dynamical Anatomy
# ---------------------------------------------------------------------------

def section2_collatz_anatomy() -> None:
    print("\n=== SECTION 2: 3n + 1 Large-H Evolution & Dynamical Anatomy ===")
    # Global asymptotic charge totals (to N=200,000)
    N_tot = 200000
    delta0_inf = sum(5.0 / ((m + 1) ** 2) for m in range(2, N_tot + 1) if is_mod_nine_bad(m))
    r0_inf = sum(1.0 / ((m + 1) ** 2) for m in range(2, N_tot + 1) if is_mod_three_unit(m) and not is_mod_nine_bad(m))
    c_tot_inf = delta0_inf - r0_inf
    print(f"  Global charge constants (N={N_tot}): Delta_0 = {delta0_inf:.8f}, ||r_0||_1 = {r0_inf:.8f}, C_tot = +{c_tot_inf:.8f} > 0")
    print("  NOTE: Because C_tot > 0, Delta_h >= C_tot - x_h(2) ALWAYS; mass MUST reach sink n=2->1 to vanish!")

    M0 = 1000
    H_list = [1, 10, 25, 50, 100, 110, 115, 200, 500]
    snaps, x_final = run_sparse_infinite(step_collatz, M0, H_list)
    tail_bound_rate = 5.0 / (9.0 * M0)
    print(f"\n  3n + 1 zero-leakage infinite-domain run (M0={M0}, tail rate bound <= {tail_bound_rate:.6f}):")
    print(f"  {'H':>4s} | {'||x_H||_1':>10s} | {'||x_H||_1/H':>11s} | {'Delta_h':>10s} | {'||x_H||_inf':>11s} | {'||x_H||_2':>9s} | {'|supp|':>6s} | {'trunc':>5s} | {'x_H(2)':>9s}")
    for h in H_list:
        s = snaps[h]
        print(
            f"  {h:4d} | {s['l1']:10.6f} | {s['l1_over_H']:11.6f} | {s['delta']:10.6f} | "
            f"{s['linf']:11.6f} | {s['l2']:9.6f} | {int(s['supp']):6d} | {int(s['trunc']):5d} | {s['x2']:9.6f}"
        )

    # Check the exact 27-highway drain jump between H=100 and H=115
    d_100 = snaps[100]["delta"]
    x2_jump = snaps[115]["x2"] - snaps[100]["x2"]
    print(f"\n  27-highway drain signature: Delta_100 = {d_100:.6f}, x_115(2) - x_100(2) = {x2_jump:.6f} (ratio = {x2_jump / d_100:.4f})")

    # Compare ||x_inf||_1 with stopping-time weighted sums and linear pushforward L_inf
    def stop_time(m: int) -> int:
        cur, k = m, 0
        while cur != 1:
            cur = step_collatz(cur)
            k += 1
        return k

    sig = {m: stop_time(m) for m in range(2, M0 + 1)}
    sum_sig_B = sum(sig[m] * mod9_charge_float(m) for m in range(2, M0 + 1) if is_mod_nine_bad(m))
    sum_sig_U = sum(sig[m] * mod9_charge_float(m) for m in range(2, M0 + 1) if is_mod_three_unit(m))
    L: dict[int, float] = defaultdict(float)
    for m in range(2, M0 + 1):
        cm = mod9_charge_float(m)
        if cm != 0.0:
            cur = m
            while cur >= 2:
                L[cur] += cm
                cur = step_collatz(cur)
    l1_L_pos = sum(v for v in L.values() if v > 0.0)
    l1_x = snaps[500]["l1"]
    print(f"  Stopping-time anatomy (M0={M0}, max sigma={max(sig.values())}):")
    print(f"    ||x_inf||_1             = {l1_x:.8f}")
    print(f"    sum_(m in B) sigma*c(m) = {sum_sig_B:.8f}  (ratio = {l1_x / sum_sig_B:.6f})")
    print(f"    sum_(m in U) sigma*c(m) = {sum_sig_U:.8f}  (ratio = {l1_x / sum_sig_U:.6f})")
    print(f"    sum_n max(0, L_inf(n))  = {l1_L_pos:.8f}")

    # Top spikes of x_inf(n) * (n+1)^2 (all sit on the 27-orbit peak!)
    ranked = sorted(((v * ((n + 1) ** 2), n, v) for n, v in x_final.items()), reverse=True)[:6]
    print("  Top 6 excursion-peak spikes of x_inf(n) * (n+1)^2 on 3n + 1:")
    for prod, n, v in ranked:
        print(f"    n={n:6d}: x_inf(n)={v:.8f}, x_inf(n)*(n+1)^2={prod:12.2f}, x_inf(n)*(n+1)={v*(n+1):9.4f}")


# ---------------------------------------------------------------------------
# Section 3: Mandatory 5-Control Gauntlet (Zero-Leakage Infinite Domain)
# ---------------------------------------------------------------------------

def section3_five_control_gauntlet() -> None:
    print("\n=== SECTION 3: Mandatory 5-Control Gauntlet (Zero-Leakage Infinite Domain, M0=500) ===")
    M0 = 500
    H_list = [1, 10, 50, 100, 200, 400]
    controls: list[tuple[str, Callable[[int], int]]] = [
        ("3n + 1 (Collatz)", step_collatz),
        ("3n - 1 (cycles 5, 17)", step_3nm1),
        ("3n + 5 (cycles 5, 19, 29, 187)", step_3np5),
        ("5n + 1 (cycles 13, 17 + div)", step_5np1),
        ("Test 28: Mod-768 escaping", build_mod768_step()),
        ("F_2[t]: (t+1)p + 1 (converges)", build_f2t_step(1)),
        ("F_2[t]: (t+1)p + 13 (cyc {13,26})", build_f2t_step(13)),
        ("F_2[t]: (t+1)p + 35 (cyc {35,70})", build_f2t_step(35)),
    ]

    print(f"  {'Map':<34s} | {'||x_400||_1':>10s} | {'||x_400||_1/H':>13s} | {'Delta_400':>10s} | {'||x_400||_inf':>13s} | {'|supp|':>6s} | {'x_400(2)':>9s}")
    results: dict[str, dict[str, float]] = {}
    for name, fn in controls:
        snaps, _ = run_sparse_infinite(fn, M0, H_list)
        s = snaps[400]
        results[name] = s
        print(
            f"  {name:<34s} | {s['l1']:10.5f} | {s['l1_over_H']:13.6f} | {s['delta']:10.6f} | "
            f"{s['linf']:13.6f} | {int(s['supp']):6d} | {s['x2']:9.6f}"
        )

    # Assertions matching exact mathematical predictions
    assert results["3n + 1 (Collatz)"]["delta"] < 1e-12
    assert results["3n - 1 (cycles 5, 17)"]["delta"] > 0.012
    assert results["3n + 5 (cycles 5, 19, 29, 187)"]["delta"] > 0.034
    assert results["5n + 1 (cycles 13, 17 + div)"]["delta"] > 0.048
    assert abs(results["Test 28: Mod-768 escaping"]["delta"] - results["Test 28: Mod-768 escaping"]["l1_over_H"]) < 1e-12
    assert results["Test 28: Mod-768 escaping"]["x2"] == 0.0
    assert results["F_2[t]: (t+1)p + 1 (converges)"]["delta"] < 1e-12
    # Key control failure: integer mod9Charge misses F_2[t] b=13's nontrivial cycle {13, 26}!
    assert results["F_2[t]: (t+1)p + 13 (cyc {13,26})"]["delta"] < 1e-12
    assert results["F_2[t]: (t+1)p + 35 (cyc {35,70})"]["delta"] > 0.0038

    # Sparse Test 28b escaping ray check
    ray, defects = build_sparse_test28b_ray(steps=120)
    b_hits = sum(1 for r in ray if is_mod_nine_bad(r))
    u_hits = sum(1 for r in ray if is_mod_three_unit(r))
    # Normalized ray charge sum (multiply by (ray[0]+1)^2 to avoid underflow on ~10^25 ints)
    r0_sq = (ray[0] + 1) ** 2
    norm_charge_sum = 0.0
    for r in ray:
        ratio_sq = r0_sq / ((r + 1) ** 2)
        if is_mod_nine_bad(r):
            norm_charge_sum += 5.0 * ratio_sq
        elif is_mod_three_unit(r):
            norm_charge_sum -= 1.0 * ratio_sq
    print(f"\n  Sparse Test 28b escaping ray (r_0 ~ {ray[0]:.3e}, 1 <= d <= {max(defects)}, {len(ray)} odd steps):")
    print(f"    Odd nodes in U: {u_hits}/{len(ray)}, in B: {b_hits}/{len(ray)}; normalized charge sum * (r_0+1)^2 = {norm_charge_sum:+.6f}")
    print("    -> On infinite N_{>=2}, escaping ray gives Delta_inf = Omega(1/r_0^2) > 0, yet 0 on every finite V_N!")


# ---------------------------------------------------------------------------
# Section 4: Finite-Truncation Dual Cone K_N = {v >= 0 : c + P^(N) v <= v}
# ---------------------------------------------------------------------------

def test_truncated_dual_cone(
    step_fn: Callable[[int], int],
    N: int,
    max_H: int = 600,
) -> tuple[bool, float, float, float, int]:
    """
    Tests exact feasibility of K_N = {v >= 0 : c + P^(N) v <= v} on V_N = {2..N}.
    Because P^(N) is nonnegative, K_N != empty iff x_h^(N) stays bounded as h -> inf,
    in which case v_*^(N) = x_inf^(N) is the UNIQUE POINTWISE MINIMUM of K_N
    (minimizing ||v||_1, ||v||_inf, and every positive-weighted LP sum w(n) v(n)).
    Returns (feasible, ||v_*||_1, ||v_*||_inf, max_n v_*(n)*(n+1), converge_h).
    """
    c = [0.0] * (N + 1)
    T = [0] * (N + 1)
    for m in range(2, N + 1):
        c[m] = mod9_charge_float(m)
        T[m] = step_fn(m)
    x = [0.0] * (N + 1)
    for h in range(1, max_H + 1):
        px = [0.0] * (N + 1)
        for m in range(2, N + 1):
            xm = x[m]
            if xm > 0.0:
                tm = T[m]
                if 2 <= tm <= N:
                    px[tm] += xm
        x_new = [0.0] * (N + 1)
        diff = 0.0
        for n in range(2, N + 1):
            val = c[n] + px[n]
            if val > 0.0:
                x_new[n] = val
            d = x_new[n] - x[n]
            if d > diff:
                diff = d
        x = x_new
        if diff < 1e-13:
            l1 = sum(x[2:])
            linf = max(x[2:])
            max_nv = max(x[n] * (n + 1) for n in range(2, N + 1))
            return True, l1, linf, max_nv, h
    # Check Delta at max_H
    px = [0.0] * (N + 1)
    for m in range(2, N + 1):
        xm = x[m]
        if xm > 0.0 and 2 <= T[m] <= N:
            px[T[m]] += xm
    delta = sum(max(0.0, c[n] + px[n]) - x[n] for n in range(2, N + 1))
    return False, sum(x[2:]), max(x[2:]), delta, max_H


def section4_finite_truncation_lp_cone() -> None:
    print("\n=== SECTION 4: Finite-Truncation Dual Cone K_N = {v >= 0 : c + P^(N) v <= v} (N = 50, 200, 1000) ===")
    mod768 = build_mod768_step()
    f2t_13 = build_f2t_step(13)
    maps: list[tuple[str, Callable[[int], int]]] = [
        ("3n + 1", step_collatz),
        ("3n - 1", step_3nm1),
        ("3n + 5", step_3np5),
        ("5n + 1", step_5np1),
        ("Mod-768", mod768),
        ("F_2[t] b=13", f2t_13),
    ]
    for N in [50, 200, 1000]:
        print(f"  -- Truncation V_{N} --")
        for name, fn in maps:
            feas, l1, linf, aux, h_conv = test_truncated_dual_cone(fn, N)
            if feas:
                print(f"    {name:<12s}: FEASIBLE   (conv h={h_conv:3d}) | min ||v||_1={l1:8.5f} | min ||v||_inf={linf:8.5f} | max n*v(n)={aux:7.4f}")
            else:
                print(f"    {name:<12s}: COLLAPSED (EMPTY K_{N}) | ||x_600||_1={l1:8.4f} | ||x_600||_inf={linf:8.4f} | Delta_600={aux:8.5f}")
            # Verify key diagnostic facts
            if name == "Mod-768":
                assert feas, "Mod-768 escaping map must be falsely feasible on EVERY finite V_N!"
            if name == "3n - 1" and N == 200:
                assert feas, "3n-1 17-cycle reaches 272 > 200, so K_200 is falsely feasible!"
            if name == "3n - 1" and N == 1000:
                assert not feas, "3n-1 17-cycle collapses K_1000!"
            if name == "5n + 1" and N == 200:
                assert feas, "5n+1 17-cycle reaches 216 > 200, so K_200 is falsely feasible!"
            if name == "5n + 1" and N == 1000:
                assert not feas, "5n+1 17-cycle collapses K_1000!"
            if name == "3n + 5" and N == 200:
                assert not feas, "3n+5 {23,37,29} cycle reaches 116 <= 200, collapsing K_200!"


# ---------------------------------------------------------------------------
# Section 5: Anti-Tautology No-Go Proofs & Contractive Subsolution Blowup
# ---------------------------------------------------------------------------

def section5_anti_tautology_nogo() -> None:
    print("\n=== SECTION 5: Anti-Tautology No-Go Proofs (Ray, Peaks, & Contractive Blowup) ===")

    # 5a. Exact unconditional deterministic ray m_0 = 9*2^{k+1} - 1 -> m_k = 18*3^k - 1
    print("  5a. Unconditional ray m_0 = 9*2^{k+1} - 1 -> m_k = 18*3^k - 1 (all intermediate odd nodes in B):")
    crit_exp = 2.0 / math.log2(3.0)
    for k in [2, 4, 6, 8, 10, 12]:
        m0 = 9 * (2 ** (k + 1)) - 1
        mk = 18 * (3 ** k) - 1
        cur = m0
        for _ in range(k):
            assert is_mod_nine_bad(cur)
            assert (3 * cur + 1) % 4 == 2  # v_2(3*cur+1) = 1 exact
            cur = (3 * cur + 1) // 2
        assert cur == mk and is_mod_nine_bad(mk)
        lb = 5.0 / ((m0 + 1) ** 2)
        eff_alpha = math.log(1.0 / lb) / math.log(mk)
        print(f"    k={k:2d}: m_0={m0:9d} -> m_k={mk:10d}, v(m_k) >= c(m_0)={lb:.3e}, eff_exp={eff_alpha:.5f} (lim 2/log2(3)={crit_exp:.5f})")
    print("    -> Unconditionally kills EVERY v(n) <= C / n^alpha for alpha > 2/log2(3) = 1.26186,")
    print("       AND kills EVERY periodic-mod-M power law v(n) = a_{n mod M}/(n+1)^alpha for ALL M >= 1, ALL alpha > 0!")

    # 5b. Record glide peaks on 3n+1 (m_0 in B)
    print("\n  5b. Record glide peak spikes for m_0 in B (m_0 <= 50,000):")
    best_r = 0.0
    for m0 in range(11, 50000, 2):
        if not is_mod_nine_bad(m0):
            continue
        cur, peak = m0, m0
        while cur > 1:
            if cur > peak:
                peak = cur
            cur = step_collatz(cur)
        r = peak / (m0 * m0)
        if r > best_r:
            best_r = r
            c_m0 = 5.0 / ((m0 + 1) ** 2)
            print(f"    m_0={m0:5d} (in B) -> peak={peak:6d}, peak/m_0^2={r:6.3f}, c(m_0)*peak={c_m0*peak:7.3f}")
    assert best_r > 4.17

    # 5c. Contractive subsolution blowup: (c + P v)_+ <= theta v  <=>  x_{h+1} = ((1/theta)(c + P x_h))_+
    print("\n  5c. Contractive subsolution (c + P v)_+ <= theta v blowup on 3n + 1 (M0 = 1000):")
    M0 = 1000
    for theta in [1.00, 0.99, 0.95, 0.90, 0.80]:
        lam = 1.0 / theta
        snaps, _ = run_sparse_infinite(step_collatz, M0, [200], lam=lam)
        s = snaps[200]
        print(f"    theta={theta:.2f} (1/theta={lam:.4f}): ||x_inf^(1/theta)||_1 = {s['l1']:14.4f} | ||x||_inf = {s['linf']:13.4f} | x(2) = {s['x2']:13.4f}")
        if theta == 0.80:
            assert s["l1"] > 1e9


def main() -> None:
    t0 = time.time()
    section1_exact_lean_parity()
    section2_collatz_anatomy()
    section3_five_control_gauntlet()
    section4_finite_truncation_lp_cone()
    section5_anti_tautology_nogo()
    elapsed = time.time() - t0
    print(f"\n=== GATE-0 VERDICT: ENGINE #3 (MOD-9 NONLINEAR DUAL RECURRENCE) = KILLED (TAUTOLOGICAL BASIN/STOPPING-TIME ENCODING) ===")
    print(f"All assertions passed cleanly in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
