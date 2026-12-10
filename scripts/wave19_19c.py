#!/usr/bin/env python3
"""Wave 19C exact verification script (exact int/Fraction arithmetic).

Verifies all three pillars of Wave 19C:
  Pillar 1: Lagarias (1985) & Bernstein (1994) 2-adic shift conjugacy, bijection
            on Z/2^K Z, exact 2-adic isometry, rational periodicity, and 2-adic
            density of rational cycles in Z_(2).
  Pillar 2: Bohm-Sontacchi (1978) equivalence, exact 2-adic and 3-adic valuations
            of bohmNum, Levi ben Gerson / Catalan |2^L - 3^k| = 1 classification,
            and small-denominator / period <= 5 exclusion checks.
  Pillar 3: Complete Z-extension of 3n + 1, exact sign-duality with 3n - 1,
            Bernstein denominator sign dichotomy, and all 5 known Z-cycles.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import time


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_iter(k: int, n: int) -> int:
    for _ in range(k):
        n = collatz_step(n)
    return n


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def T_iter(k: int, n: int) -> int:
    for _ in range(k):
        n = T(n)
    return n


def T_int(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def T_int_iter(k: int, x: int) -> int:
    for _ in range(k):
        x = T_int(x)
    return x


def T_minus(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n - 1) // 2


def T_minus_iter(k: int, n: int) -> int:
    for _ in range(k):
        n = T_minus(n)
    return n


def T_rat(q: Fraction) -> Fraction:
    assert q.denominator % 2 == 1, f"Not in Z_(2): {q}"
    return q / 2 if q.numerator % 2 == 0 else (3 * q + 1) / 2


def T_rat_iter(k: int, q: Fraction) -> Fraction:
    for _ in range(k):
        q = T_rat(q)
    return q


def two_val(m: int) -> int:
    if m == 0:
        return 0
    m = abs(m)
    v = 0
    while m % 2 == 0:
        m //= 2
        v += 1
    return v


def parity_word(K: int, n: int) -> list[bool]:
    return [(T_iter(i, n) % 2 == 1) for i in range(K)]


def parity_vec(K: int, n: int) -> int:
    return sum((T_iter(i, n) % 2) << i for i in range(K))


def ones_count(K: int, n: int) -> int:
    return sum(T_iter(i, n) % 2 for i in range(K))


def compressed_carry(K: int, n: int) -> int:
    c = 0
    for i in range(K):
        if T_iter(i, n) % 2 == 1:
            c = 3 * c + (1 << i)
    return c


def word_bohm_num(w: list[bool]) -> int:
    ones = [i for i, b in enumerate(w) if b]
    k = len(ones)
    return sum((3 ** (k - 1 - j)) * (1 << d) for j, d in enumerate(ones))


def bernstein_rat(w: list[bool]) -> Fraction:
    L = len(w)
    assert L >= 1
    k = sum(1 for b in w if b)
    den = (1 << L) - (3 ** k)
    assert den % 2 != 0 and den != 0
    return Fraction(word_bohm_num(w), den)


def verify_pillar1() -> None:
    # 1. Terras compressed bridge and affine formula
    for n in range(1, 200):
        for K in range(1, 12):
            c = ones_count(K, n)
            carry = compressed_carry(K, n)
            tk = T_iter(K, n)
            assert tk == collatz_iter(K + c, n)
            assert (1 << K) * tk == (3 ** c) * n + carry
            w = parity_word(K, n)
            assert carry == word_bohm_num(w)
            # Shift conjugacy
            assert parity_vec(K, T(n)) == parity_vec(K + 1, n) // 2

    # 2. Lagarias bijection and exact 2-adic isometry on Z / 2^K Z
    for K in range(0, 11):
        mod = 1 << K
        imgs = [parity_vec(K, n) for n in range(mod)]
        assert len(set(imgs)) == mod
        assert set(imgs) == set(range(mod))
        # Periodicity mod 2^K
        if K <= 7:
            for n in range(mod):
                for t in range(1, 4):
                    assert parity_vec(K, n + mod * t) == parity_vec(K, n)

    # Exact 2-adic isometry check on pairs mod 2^6
    K = 6
    mod = 1 << K
    for m in range(mod):
        for n in range(m + 1, mod):
            v = two_val(abs(m - n))
            assert 0 <= v < K
            for j in range(K + 1):
                assert (parity_vec(j, m) == parity_vec(j, n)) == (j <= v)
            assert (T_iter(v, m) % 2) != (T_iter(v, n) % 2)

    # 3. Bernstein rational periodicity & 2-adic density
    for L in range(1, 7):
        for mask in range(1 << L):
            w = [bool((mask >> i) & 1) for i in range(L)]
            q = bernstein_rat(w)
            assert q.denominator % 2 == 1
            cur = q
            for i in range(L):
                assert (cur.numerator % 2 != 0) == w[i]
                cur = T_rat(cur)
                w_rot = w[i + 1 :] + w[: i + 1]
                assert cur == bernstein_rat(w_rot)
            assert cur == q

    # 2-adic approximation of arbitrary n by both minimal and strictly positive rational cycles
    for n in range(0, 64):
        for K in range(1, 9):
            w = parity_word(K, n)
            num = word_bohm_num(w)
            den = (1 << K) - (3 ** sum(w))
            assert den % 2 != 0
            assert (den * n - num) % (1 << K) == 0
            q = bernstein_rat(w)
            for i in range(K):
                assert (T_rat_iter(i, q).numerator % 2 != 0) == (T_iter(i, n) % 2 == 1)
            # Strictly positive rational cycle approximant
            w_pos = w + [True] + [False] * (2 * K)
            L_pos = len(w_pos)
            k_pos = sum(w_pos)
            den_pos = (1 << L_pos) - (3 ** k_pos)
            num_pos = word_bohm_num(w_pos)
            assert den_pos > 0 and num_pos > 0 and den_pos % 2 == 1
            assert (den_pos * n - num_pos) % (1 << K) == 0
            q_pos = bernstein_rat(w_pos)
            assert q_pos > 0 and T_rat_iter(L_pos, q_pos) == q_pos
            for i in range(K):
                assert (T_rat_iter(i, q_pos).numerator % 2 != 0) == (T_iter(i, n) % 2 == 1)

    print("[PASS] Pillar 1: Lagarias bijection (K<=10), 2-adic isometry, shift conjugacy, Bernstein cycles, 2-adic density.")


def verify_pillar2() -> None:
    # 1. Exact 2-adic and 3-adic valuations of bohmNum
    for L in range(1, 9):
        for k in range(1, L + 1):
            for d in combinations(range(L), k):
                val = sum((3 ** (k - 1 - j)) * (1 << dj) for j, dj in enumerate(d))
                assert two_val(val) == d[0]
                assert val % 3 != 0

    # 2. Levi ben Gerson / Catalan |2^L - 3^k| = 1 for k, L <= 50
    pos_one = [(k, L) for k in range(1, 51) for L in range(1, 80) if (1 << L) - (3 ** k) == 1]
    neg_one = [(k, L) for k in range(1, 51) for L in range(1, 80) if (3 ** k) - (1 << L) == 1]
    assert pos_one == [(1, 2)], f"Unexpected 2^L - 3^k = 1: {pos_one}"
    assert neg_one == [(1, 1), (2, 3)], f"Unexpected 3^k - 2^L = 1: {neg_one}"

    # 3. Exhaustive small-case classification for 1 <= L <= 5
    solutions_le5 = []
    for L in range(1, 6):
        for k in range(1, L + 1):
            D = (1 << L) - (3 ** k)
            if D <= 0:
                continue
            for d in combinations(range(L), k):
                num = sum((3 ** (k - 1 - j)) * (1 << dj) for j, dj in enumerate(d))
                if num % D == 0:
                    n = num // D
                    solutions_le5.append((L, k, D, d, n))
    # Only elements of the trivial cycle {1, 2} appear for L <= 5!
    assert solutions_le5 == [
        (2, 1, 1, (0,), 1),
        (2, 1, 1, (1,), 2),
        (4, 2, 7, (0, 2), 1),
        (4, 2, 7, (1, 3), 2),
    ], f"Unexpected L<=5 solutions: {solutions_le5}"

    # Verify specifically (k=3, L=5, D=5) residues mod 5
    res_3_5 = []
    for d in combinations(range(5), 3):
        num = sum((3 ** (2 - j)) * (1 << dj) for j, dj in enumerate(d))
        assert num % 5 != 0
        res_3_5.append((d, num, num % 5))
    assert len(res_3_5) == 10

    print("[PASS] Pillar 2: Bohm-Sontacchi valuations, |2^L - 3^k| = 1, L<=5 complete classification (zero D=5 solutions).")


def verify_pillar3() -> None:
    # 1. Exact sign duality T_int_iter k (-n) == -T_minus_iter k n
    for n in range(0, 200):
        for k in range(0, 20):
            assert T_int_iter(k, -n) == -T_minus_iter(k, n)
            assert T_int_iter(k, n) == T_iter(k, n)

    # 2. All 5 known pairwise-disjoint Z-cycles of T_int
    cycles = [
        ("C0", [0], [False]),
        ("C1", [1, 2], [True, False]),
        ("Cneg1", [-1], [True]),
        ("Cneg5", [-5, -7, -10], [True, True, False]),
        (
            "Cneg17",
            [-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34],
            [True, True, True, True, False, True, True, True, False, False, False],
        ),
    ]

    all_elems: set[int] = set()
    for name, orbit, w in cycles:
        L = len(orbit)
        assert len(w) == L
        assert len(set(orbit)) == L
        # Verify disjointness across cycles
        assert all_elems.isdisjoint(orbit), f"Overlap on {name}"
        all_elems.update(orbit)
        # Verify step-by-step T_int orbit and parity word
        for i in range(L):
            nxt = orbit[(i + 1) % L]
            assert T_int(orbit[i]) == nxt, f"{name} step {i}: T_int({orbit[i]}) != {nxt}"
            assert (orbit[i] % 2 != 0) == w[i], f"{name} parity {i}"
        assert T_int_iter(L, orbit[0]) == orbit[0]
        # Verify exact Bernstein formula x_w = orbit[0]
        q = bernstein_rat(w)
        assert q == Fraction(orbit[0], 1), f"{name}: bernstein_rat={q} != {orbit[0]}"
        k = sum(w)
        den = (1 << L) - (3 ** k)
        num = word_bohm_num(w)
        print(
            f"  {name:6s}: L={L:2d}, k={k}, 2^L-3^k={den:4d}, bohmNum={num:4d}, "
            f"x_w={q}, orbit={orbit}"
        )
        # For negative cycles, verify positive T_minus orbit
        if orbit[0] < 0:
            pos_orbit = [-x for x in orbit]
            for i in range(L):
                assert T_minus(pos_orbit[i]) == pos_orbit[(i + 1) % L]
            assert T_minus_iter(L, pos_orbit[0]) == pos_orbit[0]

    print("[PASS] Pillar 3: Complete Z-extension sign-duality & all 5 known Z-cycles verified.")


def main() -> None:
    t0 = time.perf_counter()
    verify_pillar1()
    verify_pillar2()
    verify_pillar3()
    elapsed = time.perf_counter() - t0
    print(f"All Wave 19C exact checks passed in {elapsed:.3f}s.")


if __name__ == "__main__":
    main()
