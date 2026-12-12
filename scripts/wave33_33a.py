#!/usr/bin/env python3
"""Exact rational/integer verification for Wave 33A:
- Pillar 1: Nonlinear ternary transfer potential p_{k,m}(y), periodicity, sibling inequality
- Pillar 2: Mod-9 inverse coefficient K(h) bounds, A bound, and control-map violations
- Pillar 3: 9/8 paired-step identity, 9^17 < 8^18 < 9^18/8 threshold, D = C(17,8) = 24310,
            24310^1000 > 2^14569, and 18 Hausdorff-dimension cylinder inequalities.
"""

from fractions import Fraction
import math


def syr_exp_step(n: int) -> tuple[int, int]:
    v = 3 * n + 1
    a = 0
    while v % 2 == 0:
        v //= 2
        a += 1
    return a, v


def check_pillar1() -> None:
    # Compute p_{k, m}(y) on residues mod 3^(k+1) using exact Fraction
    # First check small (k, m) directly on integers and verify periodicity mod 3^(k+1).
    def compute_table(max_k: int, m: int) -> list[list[Fraction]]:
        tables: list[list[Fraction]] = []
        # k = 0: modulus 3
        t0 = [Fraction(0) if r % 3 == 0 else Fraction(1) for r in range(3)]
        tables.append(t0)
        for k in range(1, max_k + 1):
            mod = 3 ** (k + 1)
            prev_mod = 3**k
            prev = tables[k - 1]
            cur: list[Fraction] = []
            for y in range(mod):
                base = Fraction(0) if y % 3 == 0 else Fraction(1)
                total = Fraction(0)
                for a in range(1, m + 1):
                    val = (1 << a) * y
                    if val % 3 == 1:
                        z = (val - 1) // 3
                        total += Fraction(3, 1 << a) * prev[z % prev_mod]
                cur.append(max(base, total))
            tables.append(cur)
        return tables

    tables = compute_table(max_k=6, m=14)
    # Check nonnegativity, monotonicity in k, and upper bound <= 2^k
    for k, tbl in enumerate(tables):
        assert len(tbl) == 3 ** (k + 1)
        for y, val in enumerate(tbl):
            assert val >= 0
            assert val <= Fraction(1 << k)
            if k > 0:
                prev_val = tables[k - 1][y % (3**k)]
                assert prev_val <= val

    # Check monotonicity in m at k = 4
    t_m8 = compute_table(max_k=4, m=8)[4]
    t_m12 = compute_table(max_k=4, m=12)[4]
    for r in range(len(t_m8)):
        assert t_m8[r] <= t_m12[r]

    # Check finite sibling inequality on odd x in [1..99]
    t5 = tables[5]
    t6 = tables[6]
    B = 2
    for x in range(1, 100, 2):
        a0, y = syr_exp_step(x)
        if a0 + 6 * B <= 14:
            lhs = t6[y % (3**7)] / y
            rhs = (
                Fraction(3 * x, 3 * x + 1) * (t5[x % (3**6)] / x)
                + Fraction(5, 21 * (3 * x + 1)) * (1 - Fraction(1, 64**B))
            )
            assert lhs >= rhs, f"Sibling inequality failed at x={x}: {lhs} < {rhs}"

    # Check which odd x <= 3^7 satisfy p_{6,14}(x)/x >= 5/21
    hits = [x for x in range(1, 3**7, 2) if t6[x] / x >= Fraction(5, 21)]
    assert hits == [1, 5], f"Unexpected depth-6 hits: {hits}"
    print(f"[Pillar 1] OK: depth 0..6 tables verified, sibling ineq verified, depth-6 hits = {hits}")


def check_pillar2() -> None:
    # 1. Exact K(h) bounds
    assert Fraction(3, 5) * Fraction(14, 13) ** 2 < Fraction(209, 300)
    assert Fraction(16, 25) + Fraction(3, 80) * Fraction(8, 7) ** 2 < Fraction(209, 300)
    assert Fraction(3, 20) * Fraction(6, 5) ** 2 == Fraction(27, 125)
    assert Fraction(27, 125) < Fraction(209, 300)
    assert Fraction(9, 4) + Fraction(27, 125) < Fraction(209, 300) + Fraction(9, 5)

    # Check rearrangement coefficients:
    # M <= A + (209/300) M + (9/5) B  ==>  M <= 300 A + 90 (6 B - M)
    lhs_M = Fraction(1) - Fraction(209, 300)
    assert 300 * lhs_M == 91
    assert 300 * Fraction(9, 5) == 540
    assert 540 == 90 * 6
    assert 91 - 90 == 1

    # 2. Check finite partial sum of A = sum_{m in U, m <= 5000} (1 + k(m)) / (m + 1)^2 < 7
    A_partial = Fraction(0)
    for m in range(3, 5000, 2):
        if m % 3 != 0:
            k, _ = syr_exp_step(m)
            A_partial += Fraction(1 + k, (m + 1) ** 2)
    assert A_partial < 7

    # 3. Control-map cycle charges (6 B - M) / H
    def is_U(m: int) -> bool:
        return m > 1 and m % 2 == 1 and m % 3 != 0

    def is_B(m: int) -> bool:
        return is_U(m) and (m % 9 in (2, 8))

    def cycle_charge(step_fn, start: int) -> tuple[list[int], Fraction]:
        seen = []
        cur = start
        while cur not in seen:
            seen.append(cur)
            cur = step_fn(cur)
        assert cur == start, f"Did not return to {start}: stopped at {cur}"
        assert 1 not in seen
        M_val = sum((Fraction(1, (m + 1) ** 2) for m in seen if is_U(m)), Fraction(0))
        B_val = sum((Fraction(1, (m + 1) ** 2) for m in seen if is_B(m)), Fraction(0))
        return seen, 6 * B_val - M_val

    step_3m1 = lambda n: n // 2 if n % 2 == 0 else 3 * n - 1
    step_5p1 = lambda n: n // 2 if n % 2 == 0 else 5 * n + 1
    step_3p5 = lambda n: n // 2 if n % 2 == 0 else 3 * n + 5

    c1, q1 = cycle_charge(step_3m1, 17)
    c2, q2 = cycle_charge(step_5p1, 17)
    c3, q3 = cycle_charge(step_3p5, 23)
    assert q1 > 0, f"3n-1 charge not positive: {q1}"
    assert q2 > 0, f"5n+1 charge not positive: {q2}"
    assert q3 > 0, f"3n+5 charge not positive: {q3}"
    assert q2 == Fraction(5, 18**2) - Fraction(1, 44**2)
    assert q3 == Fraction(5, 30**2) - Fraction(1, 24**2) - Fraction(1, 38**2)
    print(
        f"[Pillar 2] OK: K(h) bounds verified, A_5000 = {float(A_partial):.6f} < 7; "
        f"charges: 3n-1={float(q1):.6f} (len {len(c1)}), "
        f"5n+1={float(q2):.6f} (len {len(c2)}), "
        f"3n+5={float(q3):.6f} (len {len(c3)})"
    )


def check_pillar3() -> None:
    # 1. Exact threshold 9^17 < 8^18 and 9^18 > 8^19
    assert 9**17 == 16_677_181_699_666_569
    assert 8**18 == 18_014_398_509_481_984
    assert 9**17 < 8**18
    assert 9**18 > 8**19

    # 2. Exact branching count and entropy certificate
    D = math.comb(17, 8)
    assert D == 24_310
    assert D == math.comb(17, 9)
    assert D**1000 > 2**14569
    # Implies log2(D)/17 > 14569/17000 = 0.857 and log2(D)/34 > 14569/34000 = 0.4285
    assert Fraction(14569, 17000) == Fraction(857, 1000)
    assert Fraction(14569, 34000) == Fraction(4285, 10000)

    # 3. All 18 Hausdorff-dimension cylinder inequalities C(s, floor(s/2))^17 <= 24310^s
    for s in range(18):
        lhs = math.comb(s, s // 2) ** 17
        rhs = D**s
        assert lhs <= rhs, f"Hausdorff inequality failed at s={s}: {lhs} > {rhs}"

    # 4. Exact 5-step Collatz pairing check
    def collatz_iter(k: int, n: int) -> int:
        for _ in range(k):
            n = n // 2 if n % 2 == 0 else 3 * n + 1
        return n

    for u in range(3, 200):
        for b in (0, 1):
            if (9 * u + b) % 8 == 0:
                v = (9 * u + b) // 8
                assert collatz_iter(5, 2 * u - 5) == 2 * v - 5

    print(
        f"[Pillar 3] OK: 9^17 < 8^18 < 9^18/8*9 verified, D = {D}, "
        f"D^1000 > 2^14569 (rate > 0.857 / 0.4285), 18 Hausdorff inequalities verified, "
        f"paired_five_steps verified."
    )


if __name__ == "__main__":
    check_pillar1()
    check_pillar2()
    check_pillar3()
    print("ALL WAVE 33A EXACT CHECKS PASSED.")
