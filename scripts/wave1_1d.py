#!/usr/bin/env python3
"""Exact searches for cycles of the compressed odd-affine map. Uses only the stdlib.

Bits are chronological. A 1 applies (a*x+d)/2, a 0 applies x/2.
Run python3 -B scripts/wave1_1d.py. --max-period controls the exponential part.
"""
import argparse
from collections import Counter
from itertools import product
from math import comb, gcd
from random import Random


def step(n, a=3, d=1):
    return (a * n + d) // 2 if n & 1 else n // 2


def affine(word):
    """Return k and C such that 2^m T^m(n) = 3^k n + C on this cylinder."""
    k = c = 0
    for i, bit in enumerate(word):
        if bit == "1":
            k += 1
            c = 3 * c + (1 << i)
    return k, c


def witness(word):
    k, c = affine(word)
    delta = (1 << len(word)) - 3**k
    g = gcd(c, delta)
    if delta < 0:
        g = -g
    return c // g, delta // g


def replay(word, p, q):
    """Independent forward check, including every rational parity decision."""
    assert q > 0 and q & 1 and gcd(p, q) == 1
    n = p
    for bit in word:
        assert (n & 1) == int(bit)
        n = step(n, 3, q)
    assert n == p


def primitive_necklaces(m):
    """Standard necklace recursion, emitting one Lyndon word per primitive orbit."""
    bits = [0] * (m + 1)

    def generate(i, period):
        if i > m:
            if period == m:
                yield "".join("01"[b] for b in bits[1:])
            return
        bits[i] = bits[i - period]
        yield from generate(i + 1, period)
        if bits[i - period] == 0:
            bits[i] = 1
            yield from generate(i + 1, i)

    yield from generate(1, 1)


def run_count(word):
    return sum(b == "1" and word[i - 1] == "0" for i, b in enumerate(word))


def show(label, record):
    word, p, q = record
    replay(word, p, q)
    z = (2 * p + q) // (2 * q)
    print(f"  {label}: m={len(word)} k={word.count('1')} blocks={run_count(word)} "
          f"p/q={p}/{q} nearest={z} distance={abs(p-z*q)}/{q} word={word}")


def exhaustive(limit):
    best = {}
    counts = Counter()
    integers = []
    negative_integers = []
    for m in range(1, limit + 1):
        primitive_word_count = 0
        for word in primitive_necklaces(m):
            primitive_word_count += m
            counts["necklaces"] += 1
            p, q = witness(word)
            if p <= 0:
                if p < 0 and q == 1:
                    replay(word, p, q)
                    negative_integers.append((word, p))
                continue
            counts["positive_necklaces"] += 1
            counts["positive_phases"] += m
            if q == 1:
                replay(word, p, q)
                integers.append((word, p))
                continue
            blocks = run_count(word)
            for label, selected, key in [
                ("smallest q", True, (q, m)),
                ("smallest q with >=5 blocks", blocks >= 5, (q, m)),
                ("most blocks, then smallest q", True, (-blocks, q, m)),
            ]:
                if selected and (label not in best or key < best[label][0]):
                    best[label] = key, (word, p, q)
            # Among all phases, require the nearest ordinary integer to be >=2.
            # Compare rational distances by cross multiplication.
            x = p
            label = "nearest integer >=2"
            for i in range(m):
                if 2 * x >= 3 * q:
                    r = x % q
                    r = min(r, q - r)
                    if label not in best or r * best[label][0][1] < best[label][0][0] * q:
                        best[label] = (r, q), (word[i:] + word[:i], x, q)
                x = step(x, 3, q)
            assert x == p
        # Independent count: all binary words have unique primitive period dividing m.
        counts[f"primitive_{m}"] = primitive_word_count
        assert sum(counts[f"primitive_{j}"] for j in range(1, m + 1) if m % j == 0) == 1 << m
    print(f"Exhaustive primitive necklaces, 1 <= m <= {limit}: "
          f"{counts['necklaces']} necklaces, {counts['positive_necklaces']} positive "
          f"({counts['positive_phases']} distinct positive phases); "
          f"positive integral representatives {integers}")
    print(f"  negative integral representatives {negative_integers}")
    for label, (_, record) in best.items():
        show(label, record)


def structured_words(m, k):
    """A clustered word, a balanced word, local swaps and 64 fixed-seed shuffles."""
    balanced = "".join(str((i+1)*k//m - i*k//m) for i in range(m))
    words = {balanced, "1" * k + "0" * (m - k)}
    boundaries = [i for i in range(m - 1) if balanced[i] != balanced[i + 1]]
    for j in range(min(len(boundaries), 24)):
        i = boundaries[j * len(boundaries) // min(len(boundaries), 24)]
        words.add(balanced[:i] + balanced[i+1] + balanced[i] + balanced[i+2:])
    rng = Random((m << 16) + k)
    bits = list(balanced)
    for _ in range(64):
        rng.shuffle(bits)
        words.add("".join(bits))
    return sorted(words)


def near_powers():
    print("Convergent odd counts, both integer exponents bracketing k*log2(3):")
    for k in (1, 2, 5, 12, 41, 53, 306, 665):
        power = 3**k
        for m in (power.bit_length() - 1, power.bit_length()):
            delta = (1 << m) - power
            words = structured_words(m, k)
            integral = []
            min_q = None
            for word in words:
                p, q = witness(word)
                replay(word, p, q)
                if q == 1:
                    integral.append(p)
                min_q = q if min_q is None else min(min_q, q)
            # The floor of the absolute relative gap in parts per billion.
            ppb = abs(delta) * 10**9 // power
            print(f"  m={m} k={k} sign={'+' if delta>0 else '-'} "
                  f"|delta|/3^k floor_ppb={ppb} words={len(words)} "
                  f"min_q_bits={min_q.bit_length()} integral_starts={sorted(set(integral))}")


def long_convergents():
    """Search 1^a (01)^b 0^c by exact block arithmetic, taking four b's per slope."""
    print("Long near-convergents, each with b in {0,1,floor((m-k)/2),m-k}:")
    for m, k in [(24727, 15601), (50508, 31867), (125743, 79335), (301994, 190537)]:
        delta = (1 << m) - 3**k
        results = []
        for b in [0, 1, (m-k)//2, m-k]:
            a = k - b
            c = m - k - b
            pa, pb = 3**a, 3**b
            coeff = pb * (pa - (1 << a)) + ((1 << (2*b)) - pb) * (1 << (a+1))
            g = gcd(coeff, abs(delta)) * (1 if delta > 0 else -1)
            p, q = coeff // g, delta // g
            # Replay the blocks. The divisibility conditions certify *all* bits:
            # x+q loses a factor two at each 1, and x-2q loses four at each 01.
            assert (p + q) % (1 << a) == 0
            y = pa * ((p + q) >> a) - q
            assert (y - 2*q) % (1 << (2*b)) == 0
            y = 2*q + pb * ((y - 2*q) >> (2*b))
            assert y % (1 << c) == 0 and (y >> c) == p
            results.append(q.bit_length())
        ppt = abs(delta) * 10**12 // 3**k
        print(f"  m={m} k={k} sign={'+' if delta>0 else '-'} "
              f"|delta|/3^k floor_per_trillion={ppt} q_bits={results}")


def few_blocks(m, k, max_blocks):
    """Exhaust all words up to rotation with <=max_blocks cyclic 1-runs.

    Every run length and every intervening zero gap is positive. Orientations related
    by cyclically rotating whole blocks may occur multiple times and are counted.
    """
    zeroes = m - k
    delta = (1 << m) - 3**k
    powers = [3**j for j in range(k+1)]
    offsets = [p - (1 << j) for j, p in enumerate(powers)]
    for blocks in range(1, max_blocks+1):
        count = 0
        min_q = delta
        minimum = None
        integral = set()

        def visit(ones_left, zeroes_left, remaining, pos, c, prefix):
            nonlocal count, min_q, minimum
            if remaining == 1:
                c = powers[ones_left] * c + (offsets[ones_left] << pos)
                divisor = gcd(c, delta)
                q = delta // divisor
                count += 1
                if minimum is None or q < min_q:
                    min_q = q
                    runs = prefix + ((ones_left, zeroes_left),)
                    word = "".join("1"*ones + "0"*zeros for ones, zeros in runs)
                    minimum = word, c // divisor
                if q == 1:
                    integral.add(c // delta)
                return
            for a in range(1, ones_left - remaining + 2):
                new_c = powers[a] * c + (offsets[a] << pos)
                for b in range(1, zeroes_left - remaining + 2):
                    visit(ones_left-a, zeroes_left-b, remaining-1, pos+a+b, new_c,
                          prefix + ((a, b),))

        visit(k, zeroes, blocks, 0, 0, ())
        assert count == comb(k-1, blocks-1) * comb(zeroes-1, blocks-1)
        word, p = minimum
        assert run_count(word) == blocks and witness(word) == (p, min_q)
        replay(word, p, min_q)
        print(f"  m={m} k={k} blocks={blocks} oriented_compositions={count} "
              f"min_q={min_q} integral_starts={sorted(integral)}")


def controls():
    print("Control cycles in chronological order, including primitive 3n+d examples:")
    for a, d, starts in [
        (3, -1, [1, 5, 17]), (3, 1, [-1, -5, -17]), (5, 1, [1, 13, 17]),
        (3, 5, [19, 23]), (3, 7, [5]), (3, 11, [13]), (3, 13, [211]),
    ]:
        for start in starts:
            x = start
            orbit = []
            while x not in orbit and len(orbit) < 100:
                orbit.append(x)
                x = step(x, a, d)
            assert x == start and gcd(start, abs(d)) == 1
            print(f"  a={a} d={d} period={len(orbit)} orbit={orbit}")
    x = maximum = 7
    seen = {x}
    odd = 0
    for j in range(1, 10001):
        odd += x & 1
        x = step(x, 5, 1)
        assert x not in seen and x > 7
        seen.add(x)
        maximum = max(maximum, x)
        if j in (100, 1000, 10000):
            print(f"  5n+1 start=7 t={j} odd={odd} bits={x.bit_length()} "
                  f"peak_bits={maximum.bit_length()} residue_mod_10^6={x % 10**6}")


def finite_prefixes():
    print("All-odd climbs, n=2^m-1:")
    for m in (8, 32, 128):
        x = (1 << m) - 1
        for j in range(1, m + 1):
            y = step(x)
            assert y == 3**j * (1 << (m-j)) - 1 and y > x
            x = y
        print(f"  m={m} peak_at_m={x}")
    # Construct a convergent positive start for every short parity word by taking
    # its endpoint to be a power of two. Search exponents modulo ord_(3^k)(2).
    count = 0
    max_bits = 0
    for m in range(1, 9):
        for letters in product("01", repeat=m):
            word = "".join(letters)
            k, c = affine(word)
            divisor = 3**k
            period = 2 * 3**(k-1) if k else 1
            h = next(i for i in range(period) if pow(2, m+i, divisor) == c % divisor)
            while (1 << (m+h)) <= c:
                h += period
            n = ((1 << (m+h)) - c) // divisor
            x = n
            for b in word:
                assert (x & 1) == int(b)
                x = step(x)
            assert x == 1 << h
            count += 1
            max_bits = max(max_bits, n.bit_length())
    print(f"Convergent positive lifts for all {count} parity words of lengths 1..8; "
          f"largest witness bit length={max_bits}")


def near_integer_family():
    print("Explicit family 0(10)^t, rotated to its last even phase:")
    for t in (2, 8, 32, 128):
        word = "0" + "10"*t
        rotated = word[-1] + word[:-1]
        p = 4*(4**t-3**t)
        q = 2*4**t-3**t
        replay(rotated, p, q)
        assert 2*q - p == 2*3**t and run_count(rotated) == t
        print(f"  t={t} period={2*t+1} q_bits={q.bit_length()} "
              f"2-p/q={2*3**t}/{q}")


def mixed_ghost():
    """One rational periodic point satisfying simultaneous real and dyadic constraints."""
    start, x = 37, 37
    prefix = ""
    for _ in range(8):
        prefix += str(x & 1)
        x = step(x)
    v = prefix + "1" + "01"*5 + "1"
    # 2^(k+j) = 2^24727 is close to 3^(k-1). The first zero run makes
    # the contribution at the start of the long odd run small in real size.
    k, j = 15602, 9125
    zeros = j + len(v) + 1
    word = v + "0"*zeros + "1"*k + "0"*j
    p, q = witness(word)
    replay(word, p, q)
    assert q > 1 and p > 0 and (p - start*q) % 256 == 0
    assert 10_000 * abs(p - 3*q) < q and run_count(word) >= 5
    print(f"Mixed ghost: v={v}, L={zeros}, k={k}, j={j}, m={len(word)}, "
          f"ones={word.count('1')}, blocks={run_count(word)}, q_bits={q.bit_length()}, "
          f"p/q mod 256={p*pow(q, -1, 256) % 256}, "
          f"floor(10^9*p/q)={10**9*p//q}")

    # Simultaneously target 5 in the real, 2-adic and 3-adic metrics. The
    # prefix is the eight actual bits from 5. The odd tail followed by four
    # halvings enforces 5 mod 27 since -1/2^4 = 5 mod 27.
    hits = 0
    for middle in product("01", repeat=12):
        word = "10001010" + "".join(middle) + "1"*7 + "0"*4
        p, q = witness(word)
        diff = p - 5*q
        if q == 1 or run_count(word) < 5 or 40_000*abs(diff) >= q or diff % (256*27):
            continue
        replay(word, p, q)
        hits += 1
        print(f"Mixed ghost at 5: word={word}, m={len(word)}, ones={word.count('1')}, "
              f"blocks={run_count(word)}, p/q={p}/{q}, p-5q={diff}")
    assert hits > 0
    print(f"  hits={hits} among 4096 words, radius=1/40000, modulus=256*27")

    word = "111101011010101" + "0"*104 + "1"*154 + "0"*86
    p, q = witness(word)
    replay(word, p, q)
    residues = tuple(p * pow(q, -1, modulus) % modulus for modulus in (8, 9, 5))
    assert residues == (7, 2, 3) and 1696*q < 100*p < 1697*q
    assert word[0] != word[-1]  # No end blocks merge under cyclic rotation.
    ones = [len(run) for run in word.split("0") if run]
    zeros = [len(run) for run in word.split("1") if run]
    assert max(ones) == 154 and ones.count(154) == 1
    assert max(zeros) == 104 and zeros.count(104) == 1
    assert len(word) == 359 and len(str(q)) == 109
    print(f"Three-prime ghost: primitive m={len(word)}, ones={word.count('1')}, "
          f"blocks={len(ones)}, q_digits={len(str(q))}, (mod 8,9,5)={residues}, "
          f"floor(10^9*p/q)={10**9*p//q}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-period", type=int, default=22)
    args = parser.parse_args()
    if args.max_period < 1:
        parser.error("--max-period must be positive")
    controls()
    finite_prefixes()
    near_integer_family()
    mixed_ghost()
    exhaustive(args.max_period)
    near_powers()
    long_convergents()
    print("Positive near-powers, exhaustive low-block compositions:")
    for m, k, blocks in [(8, 5, 3), (20, 12, 3), (65, 41, 3), (485, 306, 2)]:
        few_blocks(m, k, blocks)


if __name__ == "__main__":
    main()
