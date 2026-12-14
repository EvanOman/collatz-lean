#!/usr/bin/env python3
"""Exact finite regressions for the all-slice CSR metric note (stdlib only).

Run: python3 scripts/contrib/evanoman_w1_csr_metric.py
No floating-point estimates of the Fourier mean are used as proof.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm


def check_constants() -> None:
    assert 3**63 < 2**100 and 3**631 > 2**1000  # .630 < alpha < .631
    assert 3**9 > 2**13  # lambda - 1 > 4/9
    x = Q(40, 117)
    assert x**3 - 3 * x + 1 > 0 and 2 / (9 * x) == Q(13, 20)
    assert Q(7, 10) * Q(63, 100) * Q(369, 1000) ** 2 > Q(6, 100)
    assert Q(63, 100) ** 2 * Q(37, 100) > Q(81, 1000)
    assert Q(7, 40) * Q(81, 1000) > Q(14, 1000)
    assert Q(7, 10) * Q(4, 27) < Q(15, 100)
    assert Q(7, 80) * Q(81, 100) > Q(14, 1000)
    assert Q(7, 5) * Q(9, 100) < Q(15, 100)
    assert Q(900 - 631, 1000 - 631) > Q(72, 100)
    assert Q(200, 3) * Q(20, 17) < 100


def check_slice(length: int, k: int) -> int:
    r = length - k
    count = comb(length, k)
    boundary = [(3**j).bit_length() - 1 for j in range(k)]
    skeletons: Counter[tuple[int, ...]] = Counter()
    for ones in combinations(range(length), k):
        if all(i <= b for i, b in zip(ones, boundary)):
            skeletons[ones[::2]] += 1

    size = sum(skeletons.values())
    assert length * size >= count
    # Rearrange size/count >= (k/length - alpha)/(1-alpha).
    a, b = k * count - length * size, length * (count - size)
    assert a <= 0 or 3**a <= 2**b
    atom = Q(k**k * r**r, length**length)
    assert (20 * count * atom) ** 2 * (r + 1) >= 9

    dense = 10 * k > 9 * length
    cutoff = 3 if dense else 4
    # Test the shortest allowed grid and the full grid, retaining only
    # complete windows. In particular the final free one is not counted.
    for depth in {(k + 1) // 2 + 2, max(k, (k + 1) // 2 + 2)}:
        rows = range((k + 7) // 8, k // 4) if dense else range(min((k - 1) // 2, depth // 2))
        scale = 10 * lcm(*range(1, length + 1))
        weighted = 0
        for anchors, multiplicity in skeletons.items():
            fillings = 1
            factor = 1
            for m, j in enumerate(range(1, k, 2)):
                right = anchors[m + 1] if j + 1 < k else length
                gap = right - anchors[m]
                width = min(right - 1, boundary[j]) - anchors[m]
                assert width >= 1
                fillings *= width
                if j + 1 < k:
                    assert gap - 2 <= width <= gap - 1
                if m not in rows:
                    continue
                assert j + 1 < k and j + 1 <= depth
                if dense:
                    assert width == gap - 1
                if gap >= cutoff:
                    assert width >= 2
                    factor *= scale - 7 * scale // (10 * (gap - 1))
                else:
                    factor *= scale
            assert fillings == multiplicity and fillings <= 2**r
            weighted += multiplicity * factor
        p = Q(k, length)
        # Keep the first-bit factor p in the unconditioned upper bound.
        free_mean = 1 - Q(7, 10) * p * (1 - p) ** (cutoff - 2)
        assert atom * weighted <= p * (scale * free_mean) ** len(rows)
        if r == 0:
            assert size == 1 and weighted == scale ** len(rows)
    return count


def check_parity_words(length: int, offset: int) -> None:
    """Use actual iterates as an independent check of the modular phases."""
    seen = set()
    for start in range(2**length):
        y = start
        ones = []
        admissible = True
        for i in range(length):
            if y % 2:
                ones.append(i)
                y = 3 * y + offset
            y //= 2
            admissible &= 3 ** len(ones) > 2 ** (i + 1)
        k = len(ones)
        assert admissible == (3**k > 2**length and all(2**i <= 3**j for j, i in enumerate(ones)))
        seen.add(tuple(ones))
        modulus = 3**k
        residue = sum(3 ** (k - j - 1) * pow(2, i - length, modulus) for j, i in enumerate(ones))
        assert (y - offset * residue) % modulus == 0
    assert len(seen) == 2**length


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O: this regression script uses assertions.")
    check_constants()
    tested = 0
    slices = 0
    for length in range(1, 23):
        for k in range(1, length + 1):
            if 3**k > 2**length:
                tested += check_slice(length, k)
                slices += 1
    for length in range(1, 13):
        for offset in (1, -1, 5):
            check_parity_words(length, offset)
    print(f"PASS: {tested:,} candidate words, {slices} slices; parity/phase controls +1, -1, +5")


if __name__ == "__main__":
    main()
