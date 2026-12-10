#!/usr/bin/env python3
"""Wave 18C exact verification & parameter discovery script.

Computes exact rational/integer bounds for:
  - Pillar 1: 3n+1 vs 5n+1 escape-drift separation constants & witness chains
  - Pillar 2: Universal {2,3}-smooth two-circuit multi-swap catalog & mixed-sign bounds
  - Pillar 3: Barina 2^71 (K_0 = 72,057,431,991) Raney cascade (R_71, fixed-q caps)
              and unconditional K_0 = 190,537 bounded-rise / max-rise tradeoffs
"""

from fractions import Fraction
import math
import time


def odd_coprime_3(n: int) -> int:
    n = abs(n)
    if n == 0:
        return 0
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    return n


def defect_z_singleton(k: int, l: int) -> int:
    return 2 * (3**k) - (2**k) - (2 ** (k + l))


def cut_den_z_singleton(k: int, l: int) -> int:
    return (2 ** (k + l)) - (3**k)


def cocycle_det_singleton(c1: tuple[int, int], c2: tuple[int, int]) -> int:
    d1, D1 = defect_z_singleton(*c1), cut_den_z_singleton(*c1)
    d2, D2 = defect_z_singleton(*c2), cut_den_z_singleton(*c2)
    return d1 * D2 - d2 * D1


def raney_sd_A(r: int, q: int) -> Fraction:
    p = Fraction(65, 41) ** q
    return (
        Fraction(6518, 4345) * Fraction(41, 24) * (p - 1)
        + (Fraction(53, 84) - Fraction(2173, 4345))
        + Fraction(3, 2) * (r - q) * p
    )


def raney_sd_B(r: int, q: int, C: int) -> Fraction:
    A = raney_sd_A(r, q)
    return (
        A * (C - Fraction(41, 24))
        + (Fraction(53, 84) - Fraction(2173, 4345)) * Fraction(17, 24)
        + (Fraction(6518, 4345) * Fraction(41, 24) - Fraction(2173, 4345)) * q
        + Fraction(33, 16) * (r - q)
    )


def min_C_for_q(q: int) -> int:
    C = 2
    while 2 * (q + 1) > (1 << C):
        C += 1
    return C


def pillar1_check() -> None:
    print("=== PILLAR 1: 3n+1 vs 5n+1 ESCAPE-DRIFT SEPARATION ===")
    X0 = 6174023680
    denom = 7 * X0 - 1
    log2 = math.log(2)
    log3 = math.log(3)
    log2_3 = log3 / log2
    eps = 2.0 / (denom * log2)
    print(f"X0 = {X0}, 7*X0 - 1 = {denom}")
    print(f"log2(3)       = {log2_3:.12f}")
    print(f"log2(3) + eps = {log2_3 + eps:.12f}  (< 1.5849625008)")
    print(f"m/K upper     = {log2_3 - 1 + eps:.12f}  (< 0.5849625008)")
    print(f"K_{{>=2}}/K lo  = {2 - log2_3 - eps:.12f}  (> 0.4150374992)")
    print(f"avg rise K/m  > {1 / 0.5849625008:.6f}")

    # Verify explicit 5n+1 (1,1)-only chain of length r = 5 starting at 2*4^5 - 1 = 2047
    r = 5
    xs = [2 * (4 ** (r - j)) * (5**j) - 1 for j in range(r + 1)]
    for j in range(r):
        x, y = xs[j], xs[j + 1]
        assert x % 2 == 1 and y % 2 == 1
        assert 5 * x + 1 == 4 * y
        assert x < y
    print(f"5n+1 (1,1)-only strictly increasing chain (r={r}): {xs}")
    # Also small witness x0 = 7 -> 9 (4*9 = 36 = 5*7 + 1), x0 = 31 -> 39 -> 49
    for r0 in (1, 2, 3):
        chain = [2 * (4 ** (r0 - j)) * (5**j) - 1 for j in range(r0 + 1)]
        print(f"  r={r0}: {' -> '.join(map(str, chain))}")


def pillar2_check() -> None:
    print("\n=== PILLAR 2: UNIVERSAL {2,3}-SMOOTH TWO-CIRCUIT CATALOG ===")
    named = [
        ((1, 1), (2, 1)),
        ((1, 1), (1, 2)),
        ((1, 1), (2, 2)),
        ((1, 1), (1, 3)),
        ((2, 1), (3, 1)),
        ((3, 2), (4, 2)),
        ((2, 1), (1, 2)),
    ]
    for c1, c2 in named:
        d1, D1 = defect_z_singleton(*c1), cut_den_z_singleton(*c1)
        d2, D2 = defect_z_singleton(*c2), cut_den_z_singleton(*c2)
        det = cocycle_det_singleton(c1, c2)
        oc3 = odd_coprime_3(det)
        print(
            f"  {c1} vs {c2}: defectZ=({d1},{d2}), cutDenZ=({D1},{D2}), "
            f"det={det}, oddCoprime3={oc3}"
        )

    # Scan small pairs (k<=6, l<=4) for mixed-sign {2,3}-smooth pairs
    mixed_smooth = []
    circuits = [(k, l) for k in range(1, 7) for l in range(1, 5)]
    for i, c1 in enumerate(circuits):
        for c2 in circuits[i + 1 :]:
            D1, D2 = cut_den_z_singleton(*c1), cut_den_z_singleton(*c2)
            d1, d2 = defect_z_singleton(*c1), defect_z_singleton(*c2)
            det = cocycle_det_singleton(c1, c2)
            if det != 0 and odd_coprime_3(det) == 1 and D1 * D2 < 0:
                mixed_smooth.append((c1, c2, det, (d1, d2), (D1, D2)))
    print(f"Found {len(mixed_smooth)} mixed-sign cutDenZ {{2,3}}-smooth pairs (k<=6, l<=4):")
    for item in mixed_smooth[:12]:
        print("   ", item)


def pillar3_check() -> None:
    print("\n=== PILLAR 3: BARINA 2^71 RANEY CASCADE & K0=190,537 TRADEOFFS ===")
    K71 = 72057431991
    # Check slope bound lg(83 * K71)
    prod = 83 * K71
    print(f"K71 = {K71:,}, 83*K71 = {prod:,}, log2(83*K71) = {math.log2(prod):.6f}")
    for slope_name, slope in [("43", Fraction(43, 1)), ("85/2", Fraction(85, 2))]:
        # Verify 83 * K71 < 2^slope: for 85/2 check (83*K71)^2 < 2^85
        ok = (prod * prod < (1 << 85)) if slope == Fraction(85, 2) else (prod < (1 << 43))
        print(f"  Slope {slope_name}: exact check 83*K71 < 2^{slope_name} -> {ok}")
        best_r = 0
        for r in range(1, 60):
            C = min_C_for_q(r)
            val = slope * raney_sd_A(r, r) + raney_sd_B(r, r, C)
            if val < K71:
                best_r = r
            else:
                print(
                    f"    Max R_71 = {best_r} (2^{best_r} = {1 << best_r:,}; "
                    f"total 1<=r<={best_r}: {(1 << (best_r + 1)) - 2:,} sign classes)"
                )
                val_best = slope * raney_sd_A(best_r, best_r) + raney_sd_B(
                    best_r, best_r, min_C_for_q(best_r)
                )
                print(
                    f"    At r={best_r} (C={min_C_for_q(best_r)}): LHS = {float(val_best):,.2f} < {K71:,} "
                    f"(margin {float(K71 - val_best):,.2f})"
                )
                print(
                    f"    At r={r} (C={C}): LHS = {float(val):,.2f} >= {K71:,}"
                )
                break

    # Fixed-q caps under RawFloor 71 with slope 43 (exact!) using raneySD_A / raneySD_B
    print("\n  Fixed-q caps under RawFloor 71 (self-damped, slope=43):")
    slope = Fraction(43, 1)
    for q in range(1, 11):
        C = min_C_for_q(q)
        # Since raneySD is linear in (r - q), solve exactly!
        # val(r) = val(q) + (r - q) * step_r
        base = slope * raney_sd_A(q, q) + raney_sd_B(q, q, C)
        step = (
            slope * Fraction(3, 2) * (Fraction(65, 41) ** q)
            + Fraction(3, 2) * (Fraction(65, 41) ** q) * (C - Fraction(41, 24))
            + Fraction(33, 16)
        )
        max_extra = int((K71 - base) / step)
        # Verify exact inequality
        r_max = q + max_extra
        while slope * raney_sd_A(r_max, q) + raney_sd_B(r_max, q, C) >= K71:
            r_max -= 1
        while slope * raney_sd_A(r_max + 1, q) + raney_sd_B(r_max + 1, q, C) < K71:
            r_max += 1
        val = slope * raney_sd_A(r_max, q) + raney_sd_B(r_max, q, C)
        print(f"    q <= {q:2d} (C={C}): r <= {r_max:13,}  (LHS = {float(val):,.1f})")

    # Unconditional K0 = 190,537 bounded-rise & max_rise tradeoffs
    print("\n  Unconditional K0 = 190,537 max_rise tradeoffs:")
    K0 = 190537
    for m in [73, 100, 1000, 10000, 95268, 111456]:
        min_max_rise = (K0 + m - 1) // m
        print(f"    m <= {m:6d} => max_rise >= {min_max_rise}")
    # Also check how B=2 combines with cycle_high_rise_density_lower!
    # Wait: if all rises <= 2, K = riseOneCount + 2 * (m - riseOneCount),
    # and highRiseOdds = 2 * (m - riseOneCount) > 0.4150374992 * K
    # Also K <= 2*m and m < 0.5849625008 * K => for B=2, m >= ceil(190537/2) = 95269.
    # Wait: if B=2, then EVERY circuit has rise 1 or 2, AND highRiseOdds = 2 * m_2!
    # Even better: K_1 + K_2 = K, m = m_1 + m_2, K = m_1 + 2*m_2 = m + m_2 <= 2*m!
    # AND m <= F < 0.5849625008 * K, while K_2 = 2*m_2 = 2*(K - m) > 0.8300749984 * K!
    # Wait: check that! If B = 2:
    # K = m_1 + 2*m_2 = (m_1 + m_2) + m_2 = m + m_2 => m_2 = K - m!
    # Since m < 0.5849625008 * K, m_2 = K - m > 0.4150374992 * K,
    # so K_{>=2} = 2*m_2 > 0.8300749984 * K (> 83% of all odd steps are in rise-2 circuits!!),
    # AND m_1 = 2*m - K < 0.1699250016 * K!
    print(f"    For B=2 cycles: m >= {(K0 + 1)//2} (95,269), m_2 > 0.4150374992*K, K_2 > 0.8300749984*K!")


if __name__ == "__main__":
    t0 = time.perf_counter()
    pillar1_check()
    pillar2_check()
    pillar3_check()
    dt = time.perf_counter() - t0
    print(f"\nDone in {dt:.3f}s")
