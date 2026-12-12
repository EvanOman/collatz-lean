#!/usr/bin/env python3
"""Wave 32B numerical & exact algebraic sanity checks.

Verifies:
1. Exact rational inequalities used in the Lean 4 Chernoff and amplification proofs.
2. Exact resolvent identity (I - 2^{-alpha} U) C_alpha f = (3/2)^alpha M_lin f and
   telescoping strictification identity on ZMod(3^k) for k = 2, 3, 4.
3. Exact backward word-to-Collatz.iter identity and simultaneous residue-class
   coalescence at equal clock (s + n) on small scales.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
import math


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_iter(t: int, n: int) -> int:
    for _ in range(t):
        n = collatz_step(n)
    return n


def back_offset(w: list[int]) -> int:
    """Exact backward offset backOffset(w) = syrOffset(w.reverse)."""
    if not w:
        return 0
    return 3 * back_offset(w[1:]) + (1 << sum(w[1:]))


def back_sum(w: list[int]) -> int:
    """Wave 22C backSum 3 len(w) (fun j => sum(w[j+1:]))."""
    return sum((3**j) * (1 << sum(w[j + 1 :])) for j in range(len(w)))


def check_exact_constants() -> None:
    assert 2**8 == 256 > 243 == 3**5
    assert 16**32 < (15**15) * (17**17)
    assert 10**9 < (9**4) * (11**5)
    assert 2**9 == 512 > 486 == 2 * (3**5)
    assert Fraction(5, 4) ** (-3) * Fraction(5, 3) == Fraction(64, 75) < 1
    assert Fraction(3, 2) ** (-4) * 3 == Fraction(16, 27) < 1
    assert 101 <= 12**2
    print("[OK] Exact rational Chernoff & amplification constants verified.")


def check_resolvent_and_strictification() -> None:
    alpha = 0.85
    b = 2.0 ** (-alpha)
    a = 1.5**alpha
    for k in (2, 3, 4):
        M = 3**k
        D = 2 * (3 ** (k - 1))
        # Arbitrary 3^{k-1}-periodic test function vanishing on multiples of 3
        per = 3 ** (k - 1)
        f = [0.0 if x % 3 == 0 else 1.0 + ((x % per) % 7) * 0.13 for x in range(M)]

        # Exact geometric closed form of C_alpha f(x) using period D of 2^e mod 3^k
        denom = 1.0 - b**D
        C_f = [0.0] * M
        for x in range(M):
            acc = 0.0
            p2 = 2 % M
            for e in range(1, D + 1):
                u = (p2 * x) % M
                if u % 3 == 1:
                    acc += (3.0**alpha) * (2.0 ** (-e * alpha)) * f[(u - 1) // 3]
                p2 = (2 * p2) % M
            C_f[x] = acc / denom

        max_res_err = 0.0
        for x in range(M):
            u = (2 * x) % M
            m_lin = f[(u - 1) // 3] if u % 3 == 1 else 0.0
            lhs = C_f[x] - b * C_f[u]
            rhs = a * m_lin
            max_res_err = max(max_res_err, abs(lhs - rhs))
        assert max_res_err < 1e-12, f"Resolvent mismatch at k={k}: {max_res_err}"

        # Check telescoping strictification identity on an arbitrary nonnegative R
        R = [0.0 if x % 3 == 0 else (1.0 if x == 2 else 0.0) for x in range(M)]
        Delta = [0.0] * M
        for x in range(M):
            s = 0.0
            p2 = 1
            for i in range(D):
                s += ((D - 1 - i) / D) * (b**i) * R[(p2 * x) % M]
                p2 = (2 * p2) % M
            Delta[x] = s
        max_tele_err = 0.0
        min_margin = float("inf")
        for x in range(M):
            lhs = R[x] + b * Delta[(2 * x) % M] - Delta[x]
            p2 = 1
            rhs = 0.0
            for j in range(D):
                rhs += (b**j) * R[(p2 * x) % M]
                p2 = (2 * p2) % M
            rhs /= D
            max_tele_err = max(max_tele_err, abs(lhs - rhs))
            if x % 3 != 0:
                min_margin = min(min_margin, lhs)
        assert max_tele_err < 1e-13, f"Telescope mismatch at k={k}: {max_tele_err}"
        assert min_margin > 0.0, f"Strictification non-positive at k={k}: {min_margin}"
    print("[OK] Resolvent & telescoping strictification identities verified for k = 2, 3, 4.")


def check_backward_and_coalescence() -> None:
    # Check backOffset == backSum and Collatz.iter(s + n, x) == y on small words
    words_checked = 0
    for n in (1, 2, 3, 4):
        pow3 = 3**n
        # Enumerate words with e_i in {1, 2, 3}
        stack: list[list[int]] = [[]]
        words: list[list[int]] = []
        while stack:
            cur = stack.pop()
            if len(cur) == n:
                words.append(cur)
            else:
                for e in (1, 2, 3):
                    stack.append(cur + [e])
        for w in words:
            bo = back_offset(w)
            assert bo == back_sum(w)
            assert bo % 2 == 1
            s = sum(w)
            # Find a small odd y with 2^s * y > bo and 3^n | (2^s * y - bo)
            inv2s = pow(1 << s, -1, pow3)
            y0 = (bo * inv2s) % pow3
            y = y0 if y0 % 2 == 1 else y0 + pow3
            while (1 << s) * y <= bo:
                y += 2 * pow3
            x = ((1 << s) * y - bo) // pow3
            assert x >= 1 and x % 2 == 1
            assert collatz_iter(s + n, x) == y
            words_checked += 1

    # Demonstrate simultaneous equal-clock matching across all 3^K classes for K = 1, n = 6
    K = 1
    n = 6
    mod = 3**K
    by_clock_end: dict[tuple[int, int], dict[int, list[int]]] = defaultdict(lambda: defaultdict(list))
    for x in range(1, 20000, 2):
        # Run exactly n odd steps
        cur = x
        s = 0
        for _ in range(n):
            cur = 3 * cur + 1
            while cur % 2 == 0:
                cur //= 2
                s += 1
        by_clock_end[(s, cur)][x % mod].append(x)
    complete_groups = 0
    for (s, y), buckets in by_clock_end.items():
        m = min(len(buckets[r]) for r in range(mod))
        for t in range(m):
            grp = [buckets[r][t] for r in range(mod)]
            assert all(collatz_iter(s + n, x) == y for x in grp)
            assert {x % mod for x in grp} == set(range(mod))
            complete_groups += 1
    assert complete_groups > 100
    print(
        f"[OK] Verified {words_checked} backward words & {complete_groups} "
        f"equal-clock mod-3^{K} coalescing groups in [1, 20000] (n={n})."
    )


if __name__ == "__main__":
    check_exact_constants()
    check_resolvent_and_strictification()
    check_backward_and_coalescence()
    print("[PASS] All Wave 32B verification checks succeeded.")
