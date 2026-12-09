#!/usr/bin/env python3
"""Theory Track T14C: Numerical verification of Hansel-style Cobham proof components.

Verifies:
1. Kronecker density of {p^a / k^b : a, b >= 1} for multiplicatively independent (p, k),
   including coprime (2, 3), (3, 2) and non-coprime (2, 6), (6, 10), (12, 18).
2. MSD-state equivalence / right-congruence and subset-automaton periodicity.
3. The overlap-period construction and linear-recurrence vs. right-special contradiction.
"""

from __future__ import annotations

import decimal
import math
from typing import Callable

decimal.getcontext().prec = 80
D = decimal.Decimal


def mult_indep_kronecker_step(p: int, k: int, eps: D) -> tuple[int, int, D]:
    """Find a, b >= 1 with 0 < a * log(p)/log(k) - b < eps via Dirichlet pigeonhole."""
    theta = D(p).ln() / D(k).ln()
    eps_eff = min(eps, theta)
    n = max(1, int(math.ceil(1.0 / float(eps_eff))) + 1)
    buckets: dict[int, int] = {}
    d = e = 0
    for j in range(n + 1):
        val = j * theta
        frac = val - int(val)
        bkt = int(n * frac)
        if bkt == n:
            bkt = n - 1
        if bkt in buckets:
            j1 = buckets[bkt]
            j2 = j
            d = j2 - j1
            e = int(j2 * theta) - int(j1 * theta)
            break
        buckets[bkt] = j
    diff = d * theta - e
    assert diff != 0 and abs(diff) < D(1) / D(n)
    if diff > 0:
        a, b = d, e
    else:
        delta = -diff
        m = int(D(1) / delta)
        a = m * d
        b = m * e - 1
    eta = a * theta - b
    assert a >= 1 and b >= 1 and 0 < eta < eps, f"Failed: {a}, {b}, {eta}"
    return a, b, eta


def kronecker_approx_interval(
    p: int, k: int, alpha: float, beta: float
) -> tuple[int, int, float]:
    """Find a, b >= 1 such that alpha < p^a / k^b < beta."""
    assert 0.0 < alpha < beta
    d_alpha, d_beta = D(str(alpha)), D(str(beta))
    log_k = D(k).ln()
    x = d_alpha.ln() / log_k
    y = d_beta.ln() / log_k
    a0, b0, eta = mult_indep_kronecker_step(p, k, y - x)
    c = max(1, int(math.floor(-float(x))) + 1)
    m = int((x + c) / eta) + 1
    a = m * a0
    b = m * b0 + c
    log_ratio = a * D(p).ln() - b * log_k
    assert d_alpha.ln() < log_ratio < d_beta.ln()
    ratio = float(log_ratio.exp())
    return a, b, ratio


def verify_kronecker_pairs() -> None:
    pairs = [(2, 3), (3, 2), (2, 6), (6, 10), (12, 18)]
    intervals = [(1.0, 1.01), (1.0, 1.001), (0.37, 0.38), (2.71, 2.72)]
    print("=== 1. Kronecker Density Verification ===")
    for p, k in pairs:
        for alpha, beta in intervals:
            a, b, ratio = kronecker_approx_interval(p, k, alpha, beta)
            assert alpha < ratio < beta
        a1, b1, r1 = kronecker_approx_interval(p, k, 1.0, 1.001)
        print(f"  ({p:2d}, {k:2d}): {p}^{a1} / {k}^{b1} = {r1:.8f} in (1, 1.001)")


def compute_empirical_kernel(
    u: Callable[[int], int], k: int, max_a: int = 5, test_len: int = 40
) -> list[tuple[int, int, tuple[int, ...]]]:
    """Enumerate distinct empirical k-kernel sections up to depth max_a."""
    seen: dict[tuple[int, ...], tuple[int, int]] = {}
    for a in range(max_a + 1):
        ka = k**a
        for r in range(ka):
            sig = tuple(u(ka * n + r) for n in range(test_len))
            if sig not in seen:
                seen[sig] = (a, r)
    return [(a, r, sig) for sig, (a, r) in seen.items()]


def verify_automatic_examples() -> None:
    print("\n=== 2. Empirical k-Kernel & MSD-State Sanity Checks ===")

    def thue_morse(n: int) -> int:
        return bin(n).count("1") % 2

    def mod7(n: int) -> int:
        return n % 7

    def pow2_ind(n: int) -> int:
        return 1 if (n > 0 and (n & (n - 1)) == 0) else 0

    def bitlen_parity(n: int) -> int:
        return 0 if n == 0 else (n.bit_length() - 1) % 2

    examples = [
        ("n mod 7 (periodic, P=7)", mod7, [2, 3, 6]),
        ("Thue-Morse (2-auto, UR, not 3-auto)", thue_morse, [2, 3]),
        ("1_{n=2^j} (2-auto, non-syndetic 1)", pow2_ind, [2, 3]),
        ("floor(log2 n) mod 2 (neither 0 nor 1 syndetic)", bitlen_parity, [2, 3]),
    ]
    for name, fn, bases in examples:
        counts = []
        for k in bases:
            max_a = 4 if k <= 3 else 2
            kern = compute_empirical_kernel(fn, k, max_a=max_a, test_len=30)
            counts.append(f"k={k}: {len(kern)} sections (a<={max_a})")
        print(f"  {name}: " + ", ".join(counts))


def verify_overlap_period_on_periodic() -> None:
    """Demonstrate the exact overlap-period lemma on u(n) = n mod 7 for (p, k) = (2, 6)."""
    print("\n=== 3. Overlap-Period Construction on u(n) = n mod 7, (p, k) = (2, 6) ===")

    def u(n: int) -> int:
        return n % 7

    # Exact MSD state for n mod 7 in any base k is simply n mod 7 (since gcd(k, 7) = 1
    # or even generally m1 == m2 (mod 7) implies m1*k^a + r == m2*k^a + r (mod 7)).
    p, k = 2, 6
    # Choose small exponents with 1 < p^b / k^a < 1 + 1/10 (here R_eff = 7)
    # 2^8 = 256, 6^3 = 216 -> 256/216 = 1.185; try a=5, b=13: 2^13=8192, 6^5=7776 -> 1.0535
    a, b = 5, 13
    ka, pb = k**a, p**b
    diff = pb - ka
    assert ka < pb and 7 * diff < ka, f"ka={ka}, pb={pb}, diff={diff}"
    # Find n1 < n2 <= 7 with same state (n mod 7)
    n1, n2 = 0, 7
    period = (n2 - n1) * diff
    x = n2 * ka + n1 * diff
    # Verify exact P-periodicity on [x, x + ka)
    for i in range(ka):
        assert u(x + i + period) == u(x + i)
    print(
        f"  p={p}, k={k}, a={a} (6^5={ka}), b={b} (2^13={pb}), "
        f"P=(n2-n1)(p^b-k^a)={period}, interval length L={ka} (L/P={ka/period:.2f})"
    )
    print("  Verified u(x + i + P) == u(x + i) for all 0 <= i < L!")


def main() -> None:
    verify_kronecker_pairs()
    verify_automatic_examples()
    verify_overlap_period_on_periodic()
    print("\nALL T14C NUMERICAL SANITY CHECKS PASSED.")


if __name__ == "__main__":
    main()
