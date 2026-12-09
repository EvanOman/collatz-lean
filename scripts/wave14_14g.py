#!/usr/bin/env python3
"""
Wave 14G: Exact integer verification for:
1. Tweet paper toy map T_17 (cycles 1, 5, 17; 2- and 3-dilation invariance;
   Theorem 4 residue-class universality; Theorem 6 witness construction).
2. 3n-1 and 3n+5 residue-class coverage (including moduli divisible by 5 for 3n+5).
3. Base-2 kernel / Myhill-Nerode state growth lower bounds on 3n-1 and 3n+5,
   plus Mersenne/odd-branch 3^a-section distinctness witnesses.
"""

from collections import defaultdict


# ============================================================
# 1. Tweet paper toy map T_17
# ============================================================
def T17(n: int) -> int:
    if n % 2 == 0:
        return n // 2
    return (n + 17 * (n % 3)) // 3


def T17_basin(n: int) -> int:
    if n <= 0:
        return 0
    seen = set()
    x = n
    while x not in (1, 5, 17):
        if x in seen:
            raise RuntimeError(f"Unexpected cycle at {x}")
        seen.add(x)
        x = T17(x)
    return x


def verify_T17():
    print("=== 1. Tweet Paper Toy Map T_17 ===")
    table = {n: T17(n) for n in range(1, 18)}
    expected = {
        1: 6, 2: 1, 3: 1, 4: 2, 5: 13, 6: 3, 7: 8, 8: 4, 9: 3,
        10: 5, 11: 15, 12: 6, 13: 10, 14: 7, 15: 5, 16: 8, 17: 17,
    }
    assert table == expected, f"Mismatch: {table}"
    print("  Table 1..17 matches paper exactly.")

    # Verify cycles
    assert [1, T17(1), T17(T17(1)), T17(T17(T17(1)))] == [1, 6, 3, 1]
    assert [5, T17(5), T17(T17(5)), T17(T17(T17(5)))] == [5, 13, 10, 5]
    assert T17(17) == 17
    print("  Cycles verified: 1->6->3->1, 5->13->10->5, 17->17.")

    # Verify B_17 = 17N and f(2n) = f(3n) = f(n) up to 20000
    b_counts = defaultdict(int)
    for n in range(1, 20001):
        b = T17_basin(n)
        b_counts[b] += 1
        assert (b == 17) == (n % 17 == 0)
        assert T17_basin(2 * n) == b
        assert T17_basin(3 * n) == b
    print(f"  Verified B_17 = 17N and f(2n)=f(3n)=f(n) for 1..20000. Basin counts: {dict(b_counts)}")

    # Check Theorem 4 example from paper: 73 = 1 + 18*(5-1)
    assert T17(73) == 30 and T17(30) == 15 and T17(15) == 5
    print("  Paper example 73 -> 30 -> 15 -> 5 verified.")

    # Check Theorem 6 construction for k=10, p=2, l=17, word d=5 (e=3)
    k, p, ell = 10, 2, 17
    e, d = 3, 5
    D = 100  # 10^2 > 2 * 2^3 = 16
    r0 = (-D * d) % (p ** e)
    r = r0 if r0 % ell != 0 else r0 + p ** e
    assert 0 <= r < D and r % ell != 0
    for j in range(e + 1):
        dj = d % (p ** j)
        assert (D * dj + r) % (p ** j) == 0
        rj = (D * dj + r) // (p ** j)
        assert 0 <= rj < D
        for n in range(1, 20):
            lhs = T17_basin(D * (p ** j * n + dj) + r)
            rhs = T17_basin(D * n + rj)
            assert lhs == rhs
    print(f"  Theorem 6 section identity verified for k={k}, p={p}, e={e}, d={d}, D={D}, r={r}.")


# ============================================================
# 2. 3n-1 and 3n+5 basins and residue-class coverage
# ============================================================
def step_minus(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n - 1


def step_plus5(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 5


def build_basin_oracle(step_fn, targets, max_steps=10000):
    cache = {0: 0}
    for t in targets:
        cache[t] = t

    def get(n: int) -> int:
        if n in cache:
            return cache[n]
        path = []
        seen = {}
        x = n
        while x not in cache:
            if x in seen:
                # Found a cycle not in targets
                cyc_min = min(path[seen[x]:])
                for v in path:
                    cache[v] = -cyc_min
                return cache[n]
            if len(path) > max_steps:
                return -1
            seen[x] = len(path)
            path.append(x)
            x = step_fn(x)
        res = cache[x]
        for v in path:
            cache[v] = res
        return res

    return get


def verify_minus_and_plus5():
    print("\n=== 2. 3n-1 and 3n+5 Basin Coverage & Moduli Divisible by 5 ===")
    minus_oracle = build_basin_oracle(step_minus, [1, 5, 17])
    plus5_oracle = build_basin_oracle(step_plus5, [1, 5, 19, 23, 187, 347])

    # Check 3n-1 cycles and 2-dilation + Mersenne/odd identity
    for n in range(1, 5000):
        b = minus_oracle(n)
        assert b in (1, 5, 17), f"Unexpected 3n-1 basin {b} for {n}"
        assert minus_oracle(2 * n) == b
    for a in range(1, 8):
        for n in range(0, 200):
            assert minus_oracle((1 << a) * n + 1) == minus_oracle((3 ** a) * n + 1)
    print("  3n-1: all 1..5000 land in {1, 5, 17}; 2-dilation and 2^a*n+1 <-> 3^a*n+1 verified.")

    # Check 3n+5 cycles, gcd(n,5) invariance, and 2^a(n+1)-5 <-> 3^a(n+1)-5
    counts5 = defaultdict(int)
    for n in range(1, 10000):
        b = plus5_oracle(n)
        counts5[b] += 1
        assert plus5_oracle(2 * n) == b
        if n % 5 == 0:
            assert b not in (1, 19, 23)
    print(f"  3n+5: basin counts on 1..9999: {dict(sorted(counts5.items()))}")
    for a in range(3, 8):
        for n in range(0, 100):
            lhs = plus5_oracle((1 << a) * (n + 1) - 5)
            rhs = plus5_oracle((3 ** a) * (n + 1) - 5)
            assert lhs == rhs
    print("  3n+5: 2^a*(n+1)-5 <-> 3^a*(n+1)-5 verified for a=3..7, n=0..99.")

    # Check whether BOTH basinD 5 19 and basinD 5 23 hit EVERY residue class x mod M with 5 ∤ x
    # even when 5 | M!
    for M in [5, 10, 15, 25, 30, 50, 75]:
        hits19 = set()
        hits23 = set()
        hits1 = set()
        for n in range(1, 200000):
            if n % 5 == 0:
                continue
            b = plus5_oracle(n)
            if b == 19:
                hits19.add(n % M)
            elif b == 23:
                hits23.add(n % M)
            elif b == 1:
                hits1.add(n % M)
        expected_classes = {r for r in range(M) if r % 5 != 0}
        miss19 = expected_classes - hits19
        miss23 = expected_classes - hits23
        miss1 = expected_classes - hits1
        print(f"  3n+5 mod {M:2d} (coprime-to-5 classes={len(expected_classes)}): "
              f"miss(B_1)={len(miss1)}, miss(B_19)={len(miss19)}, miss(B_23)={len(miss23)}")

    return minus_oracle, plus5_oracle


# ============================================================
# 3. Base-2 Kernel / Myhill-Nerode State Lower Bounds
# ============================================================
def analyze_2kernel(name, oracle, target, max_a=10, probe_n=64):
    print(f"\n=== 3. Base-2 Kernel Lower Bound: {name} (target={target}) ===")
    # Distinct sections n -> (oracle(2^a * n + r) == target) on n = 0..probe_n-1
    # Cumulative over a' <= a and level-only at a
    cum_sigs = set()
    for a in range(0, max_a + 1):
        level_sigs = set()
        step = 1 << a
        for r in range(step):
            sig = tuple(oracle(step * n + r) == target for n in range(probe_n))
            level_sigs.add(sig)
            cum_sigs.add(sig)
        # Note: even r = 2r' duplicates (a-1, r') by 2-dilation invariance!
        odd_sigs = set()
        if a >= 1:
            for r in range(1, step, 2):
                sig = tuple(oracle(step * n + r) == target for n in range(probe_n))
                odd_sigs.add(sig)
        print(f"  a={a:2d} (2^a={step:4d}): level_distinct={len(level_sigs):4d}, "
              f"odd_r_distinct={len(odd_sigs):4d}/{step//2 if a>=1 else 0:4d}, "
              f"cum_2kernel_lb={len(cum_sigs):5d}")


def analyze_3pow_sections(minus_oracle, plus5_oracle):
    print("\n=== 4. Distinctness of 3^a-Sections (Direct Base-2 Attack) ===")
    # For 3n-1: g_a(n) = 1_{3^a * n + 1 in B_1} for a = 1..12
    sigs_m = {}
    for a in range(1, 13):
        p3 = 3 ** a
        sig = tuple(minus_oracle(p3 * n + 1) == 1 for n in range(1, 40))
        sigs_m[a] = sig
    distinct_m = len(set(sigs_m.values()))
    print(f"  3n-1: g_a(n)=1_{{3^a n + 1 in B_1}} for a=1..12 (n=1..39): {distinct_m}/12 pairwise distinct.")

    # Find smallest distinguishing n for all pairs (a, b) with 1 <= a < b <= 10
    max_witness = 0
    for a in range(1, 11):
        for b in range(a + 1, 11):
            pa, pb = 3 ** a, 3 ** b
            w = None
            for n in range(1, 500):
                if (minus_oracle(pa * n + 1) == 1) != (minus_oracle(pb * n + 1) == 1):
                    w = n
                    break
            assert w is not None, f"No witness for ({a}, {b})"
            if w > max_witness:
                max_witness = w
    print(f"  3n-1: max smallest distinguishing n across all 45 pairs 1<=a<b<=10 is n={max_witness}.")

    # For 3n+5: f_a(n) = 1_{3^a * (n+1) - 5 in B_19} for a = 3..12
    sigs_p5 = {}
    for a in range(3, 13):
        p3 = 3 ** a
        sig = tuple(plus5_oracle(p3 * (n + 1) - 5) == 19 for n in range(0, 60))
        sigs_p5[a] = sig
    distinct_p5 = len(set(sigs_p5.values()))
    print(f"  3n+5: f_a(n)=1_{{3^a(n+1)-5 in B_19}} for a=3..12 (n=0..59): {distinct_p5}/10 pairwise distinct.")

    # Also test T17's 2-kernel growth for comparison!
    cum_t17 = set()
    print("\n=== 5. Base-2 Kernel Lower Bound: T_17 (target=5) ===")
    for a in range(0, 10):
        step = 1 << a
        level_sigs = set()
        for r in range(step):
            sig = tuple(T17_basin(step * n + r) == 5 for n in range(48))
            level_sigs.add(sig)
            cum_t17.add(sig)
        print(f"  a={a:2d} (2^a={step:4d}): level_distinct={len(level_sigs):4d}, cum_2kernel_lb={len(cum_t17):5d}")


def main():
    verify_T17()
    minus_oracle, plus5_oracle = verify_minus_and_plus5()
    analyze_2kernel("3n-1", minus_oracle, target=1, max_a=10, probe_n=48)
    analyze_2kernel("3n-1", minus_oracle, target=5, max_a=10, probe_n=48)
    analyze_2kernel("3n+5", plus5_oracle, target=19, max_a=9, probe_n=48)
    analyze_3pow_sections(minus_oracle, plus5_oracle)


if __name__ == "__main__":
    main()
