#!/usr/bin/env python3
"""Exact cyclic-word experiments for odd (q*n+c)/2^a maps. Standard library only."""

import argparse
from collections import Counter
from functools import cache
from math import comb, gcd
from random import Random


MODELS = ((3, 1), (3, -1), (5, 1))
SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
BITS = 64


def model_name(q, c):
    return f"{q}n{c:+}"


def decimal_ratio(n, d, digits=4):
    """Decimal truncated by integer division."""
    whole, frac = divmod(n * 10**digits // d, 10**digits)
    return f"{whole}.{frac:0{digits}}"


def numerator(word, q):
    value = 0
    offset = 0
    for exponent in word:
        value = q * value + (1 << offset)
        offset += exponent
    return value


def rotations(word, q, delta, value):
    """Transport numerator around the word, checking exact shift and gcd invariance."""
    values = []
    common = gcd(value, delta)
    for exponent in word:
        values.append(value)
        value, rem = divmod(q * value + delta, 1 << exponent)
        assert rem == 0 and value % 2 == 1 and gcd(value, delta) == common
    assert value == values[0]
    return values


def necklace_words(size):
    """Primitive binary necklaces of length size, converted to their circular one-gaps.

    The recursion copies a candidate period or replaces its next zero by a one
    starting a new period. A leaf with period size is a Lyndon representative.
    """
    bits = [0] * (size + 1)

    def visit(i, period):
        if i > size:
            if period == size:
                ones = [j for j in range(1, size + 1) if bits[j]]
                if ones:
                    ends = ones[1:] + [ones[0] + size]
                    yield tuple(b - a for a, b in zip(ones, ends))
            return
        bits[i] = bits[i - period]
        yield from visit(i + 1, period)
        if bits[i - period] == 0:
            bits[i] = 1
            yield from visit(i + 1, i)

    yield from visit(1, 1)


def balanced(k, s):
    return tuple((j + 1) * s // k - j * s // k for j in range(k))


@cache
def envelopes(k, s, q):
    return (q**k - 2**k) // (q - 2), numerator(balanced(k, s), q)


@cache
def input_ones(k, q):
    return sum((q**j).bit_count() for j in range(k))


@cache
def prime_power_tests(delta):
    out = []
    for p in SMALL_PRIMES:
        power = 1
        while delta % (power * p) == 0:
            power *= p
        if power > 1:
            out.append((p, power))
    return out


def odd_trajectory(start, q, c, word):
    value = start
    states = [start]
    for exponent in word:
        assert value % 2 == 1
        raw = q * value + c
        assert raw & -raw == 1 << exponent
        value = raw >> exponent
        states.append(value)
    return tuple(states)


def rotate(word, index):
    return word[index:] + word[:index]


def exhaustive(max_s):
    stats = {model: Counter() for model in MODELS}
    examples = {model: [] for model in MODELS}
    largest = {model: (0, ()) for model in MODELS}
    extrema = {}
    generated = 0
    weight = Counter()
    for s in range(1, max_s + 1):
        for word in necklace_words(s):
            generated += 1
            k = len(word)
            weight[s, k] += 1
            for q in (3, 5):
                delta = (1 << s) - q**k
                c = 1 if delta > 0 else -1
                if (q, c) not in stats:
                    continue
                counts = stats[q, c]
                values = rotations(word, q, delta, numerator(word, q))
                least = min(values)
                assert values.count(least) == 1
                lo, hi = envelopes(k, s, q)
                assert lo <= least <= hi
                key = (k, s, q)
                prev_min, prev_max = extrema.get(key, (least, least))
                extrema[key] = min(prev_min, least), max(prev_max, least)
                common = gcd(least, delta)
                counts["words"] += 1
                counts["unit_gcd"] += common == 1
                counts["proper_gcd"] += 1 < common < abs(delta)
                passed = True
                for p, pe in prime_power_tests(abs(delta)):
                    counts["p_tests"] += 1
                    counts["p_shared"] += least % p == 0
                    counts["p_full"] += least % pe == 0
                    passed &= least % pe == 0
                counts["small_pass"] += passed
                # Population at the minimal rotation, including integral hits.
                # A bit addition carrying 2^j + 2^j to 2^(j+1) loses one set bit.
                total_input = input_ones(k, q)
                counts["ones_in"] += total_input
                counts["carry_units"] += total_input - least.bit_count()
                mask = (1 << BITS) - 1
                odd_residue = least * pow(abs(delta), -1, 1 << BITS) & mask
                counts["residue_ones"] += odd_residue.bit_count()
                assert odd_residue.bit_count() + (-odd_residue & mask).bit_count() == BITS + 1
                at_min = rotate(word, values.index(least))
                if 1 < common < abs(delta) and common > largest[q, c][0]:
                    largest[q, c] = (common, (at_min, least, abs(delta)))
                if least % abs(delta) == 0:
                    states = odd_trajectory(least // abs(delta), q, c, at_min)
                    assert states[-1] == states[0] and min(states) > 0
                    if (q, c) == (3, -1):
                        mirror = odd_trajectory(-states[0], 3, 1, at_min)
                        assert mirror == tuple(-state for state in states)
                    examples[q, c].append((states[:-1], at_min))

    # Independent weight count: every length-s binary word has a least period d|s.
    for s in range(1, max_s + 1):
        for k in range(1, s + 1):
            assert sum((s // r) * weight[s // r, k // r]
                       for r in range(1, gcd(s, k) + 1) if gcd(s, k) % r == 0) == comb(s, k)
    for (k, s, q), (actual_lo, actual_hi) in extrema.items():
        lo, hi = envelopes(k, s, q)
        assert actual_lo == lo
        assert (actual_hi == hi) == (gcd(s, k) == 1)
    print(f"Exhaustive: S<={max_s}; {generated} primitive necklaces; {len(extrema)} (k,S,q) envelopes.")
    print("model words gcd=1 proper_gcd hits p_tests p_shared p_full all_small_pass bit_carries/input_bits 64bit_ones/bits")
    for q, c in MODELS:
        counts = stats[q, c]
        hits = sorted(examples[q, c])
        print(model_name(q, c), *(counts[key] for key in ("words", "unit_gcd", "proper_gcd")),
              len(hits), *(counts[key] for key in ("p_tests", "p_shared", "p_full", "small_pass")),
              f"{counts['carry_units']}/{counts['ones_in']}",
              f"{counts['residue_ones']}/{BITS * counts['words']}")
        for states, exps in hits:
            print("  cycle", states, "exponents", exps)
        print("  largest proper gcd (word, numerator, |D|):", largest[q, c])
    known = {(3, 1): {1}, (3, -1): {1, 5, 17}, (5, 1): {1, 13, 17}}
    if max_s >= 11:
        for model, expected in known.items():
            assert {states[0] for states, _ in examples[model]} >= expected


def near_convergents():
    # Upper convergents, in (number of odd steps, total divisions) order.
    print("Upper convergents for log_2(3); minimum ratio over rotations, truncated.")
    print("k S family min_ratio gcd carry_units/input_bits 64bit_ones")
    for k, s in ((5, 8), (41, 65), (306, 485)):
        smooth = balanced(k, s)
        shuffled = list(smooth)
        Random(k).shuffle(shuffled)
        words = {"spike": (1,) * (k - 1) + (s - k + 1,),
                 "grouped": tuple(sorted(smooth)), "shuffled": tuple(shuffled),
                 "balanced": smooth}
        delta = 2**s - 3**k
        for name, word in words.items():
            least = min(rotations(word, 3, delta, numerator(word, 3)))
            lo, hi = envelopes(k, s, 3)
            assert lo <= least <= hi
            if name == "spike":
                assert least == lo
            if name == "balanced":
                assert least == hi
            incoming = input_ones(k, 3)
            bits = (least * pow(delta, -1, 1 << BITS)) % (1 << BITS)
            print(k, s, name, decimal_ratio(least, delta), gcd(least, delta),
                  f"{incoming - least.bit_count()}/{incoming}", bits.bit_count())


def structured_gcd():
    print("Primitive B^h C^h, B=(1,b), C=(b,1): |D| bits, Q_h bits, gcd/Q_h, reduced-denominator bits.")
    for q, c, b in ((3, 1, 3), (3, -1, 2), (5, 1, 4)):
        u, v = 2**(1 + b), q**2
        for h in (2, 8, 32):
            word = (1, b) * h + (b, 1) * h
            total_s = sum(word)
            delta = 2**total_s - q**len(word)
            assert c * delta > 0
            geosum = (u**h - v**h) // (u - v)
            least = min(rotations(word, q, delta, numerator(word, q)))
            common = gcd(least, delta)
            assert common % geosum == 0
            assert sum(a == a_next == 1 for a, a_next in zip(word, rotate(word, 1))) == 1
            print(model_name(q, c), h, abs(delta).bit_length(), geosum.bit_length(),
                  common // geosum, (abs(delta) // common).bit_length())


def cyclotomic_masks():
    # Two blocks B,C with equal length/sum and a single internal prefix +1.
    # If P is the {0,1} mask polynomial, the resultant satisfies the AM-GM bound.
    print("Mixed masks: model, block count, mask count, maximum gcd(E,numerator), minimum E/g.")
    for q, c, b in ((3, 1, 3), (3, -1, 2), (5, 1, 4)):
        u, v = 2**(1 + b), q**2
        block0, block1 = (1, b), (2, b - 1)
        assert numerator(block1, q) - numerator(block0, q) == 2
        for ell in (5, 6, 7, 8, 11, 13):
            e = (u**ell - v**ell) // (u - v)
            delta = u**ell - v**ell
            assert c * delta > 0
            largest = 0
            terms = [u**j * v**(ell - 1 - j) for j in range(ell)]
            for mask in range(1, 2**ell - 1):
                word = tuple(a for j in range(ell) for a in (block1 if mask >> j & 1 else block0))
                n = numerator(word, q)
                g = gcd(n, e)
                encoded = sum(term for j, term in enumerate(terms) if mask >> j & 1)
                assert n == numerator(block0, q) * e + 2 * encoded
                assert 0 < encoded < e and gcd(encoded, e) == g < e
                if ell in (5, 7, 11, 13):
                    t = mask.bit_count()
                    bound_num = (t * (ell - t))**(ell - 1)
                    bound_den = (ell - 1)**(ell - 1)
                    assert g**2 * bound_den <= bound_num < e**2 * bound_den
                assert n % abs(delta) != 0 and abs(delta) // gcd(n, delta) % (e // g) == 0
                largest = max(g, largest)
            print(model_name(q, c), ell, 2**ell - 2, largest, e // largest)


def large_minimum_ghosts():
    print("Balanced B^h C^h: k0 S0 h one-runs min_ratio gcd_bits reduced-denominator_bits.")
    for k, s in ((5, 8), (41, 65), (306, 485)):
        b = balanced(k, s)
        c = tuple(((j + 1) * s + 1) // k - (j * s + 1) // k for j in range(k))
        u, v = 2**s, 3**k
        for h in (2, 8):
            word = b * h + c * h
            delta = u**(2 * h) - v**(2 * h)
            # A unique (+1,-1) in the k-shift difference certifies primitivity.
            diff = tuple(a - d for a, d in zip(word, rotate(word, k)))
            assert sum(pair == (1, -1) for pair in zip(diff, rotate(diff, 1))) == 1
            value = numerator(word, 3)
            least = min(rotations(word, 3, delta, value))
            common = gcd(least, delta)
            geosum = (u**h - v**h) // (u - v)
            assert common % geosum == 0 and common < delta
            # n_min >= 1/[2(2^(S0/k0)-3)]; exact comparison after raising to k.
            assert (2 * least)**k * u >= (delta + 6 * least)**k
            runs = sum(a == 1 and prev > 1 for prev, a in zip(word, rotate(word, 1)))
            print(k, s, h, runs, decimal_ratio(least, delta), common.bit_length(),
                  (delta // common).bit_length())


def doubled_words():
    word = (4, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 2, 3)
    states = odd_trajectory(165, 3, 1, word)
    assert len(word) == 17 and sum(word) == 27 and 2**27 > 3**17 and states[-1] == 167
    print("Single contracting word: 165 -> 167, k=17 S=27. Minimum intermediate state:", min(states))
    trials = equality = 0
    for s in range(1, 11):
        u = 1 << s
        for mask in range(1 << (s - 1)):
            offsets = [0] + [j for j in range(1, s) if mask >> (j - 1) & 1] + [s]
            word = tuple(b - a for a, b in zip(offsets, offsets[1:]))
            k, v = len(word), 3**len(word)
            if u <= v:
                continue
            sigma = numerator(word, 3)
            modulus = 2 * u**2
            # After the double word the state must be odd modulo 2.
            residue = ((u**2 - (u + v) * sigma) * pow(v**2, -1, modulus)) % modulus
            for shift in range(3):
                n = residue + shift * modulus
                states = odd_trajectory(n, 3, 1, word * 2)
                assert ((u - v) * n - sigma) % (2 * u**2) == 0
                assert states[k] <= n and ((n == states[k]) == ((u - v) * n == sigma))
                trials += 1
                equality += n == states[k]
    print("Doubled contracting words S<=10, three starts per word:", trials, "trials;", equality, "equalities.")


def local_witnesses():
    word = (1, 1, 1, 5)
    delta = 2**sum(word) - 3**len(word)
    sigma = numerator(word, 3)
    base = 4 * pow(3, -1, 5) % 5
    order = next(t for t in range(1, 5) if pow(base, t, 5) == 1)
    assert (delta, sigma, order) == (175, 65, 4)
    assert delta % 25 == 0 and delta % 125 != 0 and sigma % 5 == 0 and sigma % 25 != 0
    print("Primitive p=5 at order 4 of 4/3: D=175, numerator=65, valuations 2 versus 1.")
    print("Local prime and prefix tests: k S min max repeated-block length/start indices width < 2^length.")
    for i in (2, 3):
        k = 12**i
        s = 12 * (((3**k).bit_length() + 11) // 12) + 1
        delta = 2**s - 3**k
        tail = balanced(k - 3, s - 6)
        word = (4, 1, 1) + tail
        assert gcd(k, s) == 1 and all(delta % p == 1 for p in (5, 7, 13))
        sigma = numerator(word, 3)
        assert sigma * pow(delta, -1, 128) % 128 == 165 % 128
        values = rotations(word, 3, delta, sigma)
        assert len(set(values)) == k
        lo, hi = min(values), max(values)
        t = len(tail) // 4
        first = {}
        witness = None
        for j in range(len(tail) - t + 1):
            piece = tail[j:j + t]
            if piece in first:
                if witness is None:
                    witness = (first[piece] + 3, j + 3)
            else:
                first[piece] = j
        assert len(first) <= t + 1 and witness is not None
        a, b = witness
        # Identical odd-step prefix implies equal residues modulo 2^(1+sum(piece)).
        assert (values[a] - values[b]) % (1 << (1 + sum(word[a:a + t]))) == 0
        narrow = hi - lo < (1 << t) * delta
        if i == 3:
            assert narrow
        print(k, s, decimal_ratio(lo, delta), decimal_ratio(hi, delta), t, witness, narrow)


def finite_glides():
    print("All-ones finite word: length, start=2^(k+1)-1, odd endpoint, endpoint/start (truncated).")
    for k in (8, 16, 32, 64):
        start = 2**(k + 1) - 1
        value = start
        for j in range(1, k + 1):
            raw = 3 * value + 1
            assert raw % 4 == 2
            value = raw // 2
            assert value == 3**j * 2**(k + 1 - j) - 1 and value > start
        print(k, start, value, decimal_ratio(value, start))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-s", type=int, default=20, help="cap on total divisions in exhaustive search (default 20)")
    args = parser.parse_args()
    if not 1 <= args.max_s <= 24:
        parser.error("--max-s must be between 1 and 24")
    exhaustive(args.max_s)
    near_convergents()
    structured_gcd()
    cyclotomic_masks()
    large_minimum_ghosts()
    doubled_words()
    local_witnesses()
    finite_glides()


if __name__ == "__main__":
    main()
