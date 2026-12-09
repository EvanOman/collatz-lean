#!/usr/bin/env python3
"""Exact cyclic-window counts and variable-precision congruence tests for Wave 2A."""

from collections import defaultdict
from dataclasses import dataclass
from math import gcd
from random import Random

from wave1_1a import balanced, numerator, odd_trajectory, rotations


@dataclass(frozen=True)
class Orbit:
    word: tuple
    q: int
    c: int
    values: tuple  # odd numerators of the states over a common reduced denominator
    den: int

    @classmethod
    def build(cls, gaps, q=3, c=1):
        word = tuple(gaps)
        assert word and min(word) > 0 and c in (-1, 1)
        delta = 2**sum(word) - q**len(word)
        assert c * delta > 0
        ns = rotations(word, q, delta, numerator(word, q))
        g = gcd(ns[0], delta)
        values = tuple(n // g for n in ns)
        den = abs(delta) // g
        assert len(set(values)) == len(word), "support is for primitive cycles"
        for i, gap in enumerate(word):
            assert q * values[i] + c * den == values[(i + 1) % len(word)] << gap
        if den == 1:
            assert odd_trajectory(values[0], q, c, word) == values + (values[0],)
        return cls(word, q, c, values, den)


def discrepancy_width(gaps):
    k, s = len(gaps), sum(gaps)
    scaled = [0]
    for a in gaps:
        scaled.append(scaled[-1] + k * a - s)
    assert scaled[-1] == 0
    return max(scaled) - min(scaled)  # divide by k


def summary(orbit):
    """Check every factor length through first uniqueness. Later words cannot collide."""
    word, q, values, den = orbit.word, orbit.q, orbit.values, orbit.den
    k = len(word)
    width = max(values) - min(values)
    labels = [0] * k
    dyadic = [2] * k
    best_split = [2] * k
    least = [None, None]   # smallest aggregate capacity with an actual repetition
    first = [None] * 5    # forward/split aggregate, forward/split class count, pair distance
    qpow = 1
    for t in range(k + 1):
        groups = defaultdict(list)
        for i, code in enumerate(labels):
            groups[code].append(i)
        if len(groups) == k:
            unique = t
            break
        totals = [0, 0]
        for indices in groups.values():
            i = indices[0]
            for j, mod in enumerate((dyadic[i], best_split[i])):
                cap = 1 + width // (den * mod)
                totals[j] += cap
                if cap < len(indices) and first[2+j] is None:
                    first[2+j] = t
            starts = sorted(values[p] for p in indices)
            if first[4] is None and any(b-a < den*dyadic[i] for a,b in zip(starts, starts[1:])):
                first[4] = t
        for j, cap in enumerate(totals):
            if least[j] is None or cap < least[j][0]:
                least[j] = (cap, t, len(groups))
            if cap < k and first[j] is None:
                first[j] = t
        qpow *= q
        intern = {}
        for i in range(k):
            gap = word[(i+t) % k]
            key = labels[i], gap
            labels[i] = intern.setdefault(key, len(intern))
            dyadic[i] <<= gap
            # max_{0<=h<=t+1} 2^(1+S_(h,t+1)) q^h.
            best_split[i] = max(best_split[i] << gap, 2*qpow)
    else:
        raise AssertionError("primitive word did not separate")
    return unique, least, first


def crt_obstruction(orbit, depth_limit):
    """First total number of gaps at which some phase's residue misses the real interval."""
    gaps, vals, q, c, den = orbit.word, orbit.values, orbit.q, orbit.c, orbit.den
    k = len(gaps)
    lo = (min(vals) + den - 1) // den
    hi = max(vals) // den
    # Compute from the two words, independently of the rational state, then check it.
    for depth in range(depth_limit + 1):
        for h in range(depth + 1):
            t = depth - h
            qm = q**h
            for i in range(k):
                future = tuple(gaps[j % k] for j in range(i, i+t))
                past = tuple(gaps[j % k] for j in range(i-h, i))
                fs, ps = sum(future), sum(past)
                dm = 2 << fs
                f = ((2**fs - c*numerator(future, q)) * pow(q**t, -1, dm)) % dm
                p = c*numerator(past, q) * pow(2**ps, -1, qm) % qm
                residue = f + dm * ((p - f) * pow(dm, -1, qm) % qm)
                mod = dm * qm
                assert (den*residue - vals[i]) % mod == 0
                if lo + (residue - lo) % mod > hi:
                    assert den > 1
                    return depth, h, t, i
    return None


def shuffled_word(k, s, seed, biased=False, unrestricted=False):
    rng = Random(seed)
    if unrestricted:   # uniform positive composition at fixed k and S
        cuts = [0] + sorted(rng.sample(range(1, s), k-1)) + [s]
        return tuple(b-a for a, b in zip(cuts, cuts[1:]))
    def segment(size, twos):
        gaps = [1]*(size-twos) + [2]*twos
        rng.shuffle(gaps)
        return gaps
    if biased:
        left = k // 2
        twos = left // 2
        return tuple(segment(left, twos) + segment(k-left, s-k-twos))
    return tuple(segment(k, s-k))


def isolated_units(k, s, seed):
    """Two densities, with every gap of one flanked by gaps of two."""
    rng = Random(seed)
    free = list(range(0, 2*(k//2), 2))
    split = (len(free)+1)//2
    left, right = free[:split], free[split:]
    first_twos = len(left)//10
    last_twos = s - k - (k-len(free)) - first_twos
    twos = set(rng.sample(left, first_twos) + rng.sample(right, last_twos))
    return tuple(1 if i in range(0, 2*(k//2), 2) and i not in twos else 2 for i in range(k))


def wide_span_certificate():
    """Certify every global-span packing test at once, without building large orbit arrays."""
    k, s = 79335, 125743
    word = isolated_units(k, s, 17)
    assert sum(word) == s and all(a+b >= 3 for a,b in zip(word, word[1:]+word[:1]))
    labels = list(word)
    length = 1
    while len(set(labels)) < k:
        classes = {}
        labels = [classes.setdefault((x, labels[(i+length)%k]), len(classes))
                  for i, x in enumerate(labels)]
        length *= 2
        assert length <= k
    delta = 2**s - 3**k
    assert delta > 0 and gcd(k, s) == 1
    den = delta // gcd(delta, numerator(word,3))
    prefix = 2*((k//2+1)//2)
    cost = sum(word[:prefix])
    # Every rotation has N >= 3^k-2^k. The prefix grows by at least 3^prefix/2^cost.
    minimum_floor = (3**k-2**k)//delta
    width_floor = (3**k-2**k) * (3**prefix-2**cost) // (delta << cost)
    modulus = 2 * 4**(length-1)
    assert den > 1 and minimum_floor > 3 and width_floor >= (k-1)*modulus
    print("All-length wide-span certificate:", (k,s), "unique by", length, "minimum >=",
          minimum_floor, "span >=", width_floor.bit_length(), "bits (lower bound);",
          "required span bits", ((k-1)*modulus).bit_length(), "denominator bits", den.bit_length())


def entropy_check(orbit):
    """Integer-power version of the uniform multiplicity / geometric-weight bound."""
    k, s = len(orbit.word), sum(orbit.word)
    width = max(orbit.values)-min(orbit.values)
    for t in range(k+1):
        m = 1 + width // (orbit.den*2*orbit.q**t)
        assert k**k * (k**k*(s-k)**(s-k))**t <= m**k * (s**s)**t


def integer_near_return(word):
    """Lift the complete gap word to a positive integer and replay its actual jumps."""
    k, s = len(word), sum(word)
    mod = 2 << s
    start = mod + ((2**s-numerator(word,3)) * pow(3**k,-1,mod)) % mod
    end = odd_trajectory(start, 3, 1, word)[-1]
    assert 0 < end < start and 1021*start < (start-end)*10**6 < 1022*start
    print("Actual integer near-return:", k, "odd steps;", start.bit_length(),
          "start bits; relative endpoint decrease strictly between 1021 and 1022 ppm")


def rising_run_fail(orbit):
    # At each start of L successive odd shortcut inputs, 2^L | x+1 is necessary.
    # Each positive Syracuse gap supplies the final compulsory halving of its odd update.
    if orbit.q != 3 or orbit.c != 1:
        return None
    for i, p in enumerate(orbit.values):
        length = 1
        while orbit.word[(i + length - 1) % len(orbit.word)] == 1:
            length += 1
        if p + orbit.den < orbit.den << length:
            return True
    return False


def display(name, orbit, limit):
    unique, least, first = summary(orbit)
    crt = crt_obstruction(orbit, limit)
    k = len(orbit.word)
    width = max(orbit.values)-min(orbit.values)
    print(name, "k/S", (k, sum(orbit.word)), "floor(min),floor(W)",
          (min(orbit.values)//orbit.den, width//orbit.den),
          "k*Delta", discrepancy_width(orbit.word), "den bits", orbit.den.bit_length(),
          "first unique", unique, "best repeated (cap,t,p)", least,
          "first failure [total F,M; class F,M; pair]", first,
          "CRT(depth,h,t,i)", crt, "odd-run failure", rising_run_fail(orbit))
    if orbit.den == 1:
        assert all(f is None for f in first) and crt is None
    return unique, least, first, crt


def two_run_checks():
    cases = 0
    for a, b in ((4, 3), (32, 27), (8, 5)):
        def weight(m):
            return (a**m - b**m) // (a-b)
        for m in range(2, 64):
            e = weight(m)
            for l in range(1, m):
                word = (11,) * (m-l) + (17,) * l
                n = sum(c * a**j * b**(m-1-j) for j, c in enumerate(word))
                if gcd(e, 6) == 1:
                    assert gcd(e, n) == weight(gcd(m, l))
                    den = (a**m - b**m) // gcd(a**m - b**m, n)
                    assert den % (e // weight(gcd(m, l))) == 0
                    cases += 1
    return cases


def tagged_family_check(k=79335, s=125743):
    """Certify all forward and split packing inequalities for two primitive rational words."""
    d = (k - 1).bit_length()
    cell_size = 4 * d + 1
    cells, tail_size = divmod(k, cell_size)
    low_cells = cells // 2
    tail = ([1, 2] * ((tail_size + 1) // 2))[:tail_size]
    additions = s - cells * (6 * d + 3) - sum(tail)
    assert 0 <= additions <= (cells - low_cells) * d

    word = []
    for tag in range(cells):
        word.append(3)
        for bit in range(d):
            word.extend((2, 1) if tag >> bit & 1 else (1, 2))
        upgrade = min(additions, d) if tag >= low_cells else 0
        additions -= upgrade
        for pair in range(d):
            word.extend((2, 2) if pair < upgrade else (1, 2))
    word.extend(tail)
    assert additions == 0 and len(word) == k and sum(word) == s

    swap = 1 + 2 * d + 2  # second filler pair in the first low cell
    other = word.copy()
    assert other[swap:swap+2] == [1, 2]
    other[swap:swap+2] = [2, 1]
    delta = (1 << s) - 3**k
    assert delta > 1 and gcd(delta, 6) == 1
    ns = [numerator(w, 3) for w in (word, other)]
    # The swap increases exactly one prefix exponent, A_(swap+1), by one.
    assert ns[1] - ns[0] == 3**(k-2-swap) << sum(word[:swap+1])
    dens = [delta // gcd(n, delta) for n in ns]
    assert max(dens) > 1

    # Each positive log factor in the product is at most the full product.
    # Thus every phase is >= 3^(k-1)/delta, exceeding k/3 in this instance.
    assert 3**k > k * delta
    stretch = low_cells * cell_size
    low_halves = low_cells * (6 * d + 3)
    unique_length = 3 * cell_size
    max_short_modulus = 1 << (3 * unique_length + 1)
    gain = 3**stretch - (1 << low_halves)
    guaranteed_span = (gain * 3**(k-1)) // (delta << low_halves)
    assert guaranteed_span >= k * max_short_modulus

    for w, n in zip((word, other), ns):
        assert sum(w[:stretch]) == low_halves
        prefix_n = numerator(w[:stretch], 3)
        # Actual difference across the low segment, with denominator cleared.
        assert gain * n + delta * prefix_n >= (delta << low_halves) * guaranteed_span
        assert max(w) == 3 and all(
            w[j] != 1 or w[(j+1) % k] != 1 or w[(j+2) % k] != 1 for j in range(k))
        # Exact, collision-free base-4 encoding of all cyclic windows at the cutoff.
        keep = (1 << (2 * unique_length)) - 1
        window = 0
        for x in w[:unique_length]:
            window = 4 * window + x
        windows = set()
        for j in range(k):
            windows.add(window)
            window = (4 * window + w[(j+unique_length) % k]) & keep
        assert len(windows) == k
    # Every shorter class has capacity >= k, even at its maximizing split.
    # Every longer word has a unique prefix of length unique_length.
    print("Tagged near-cycles", (k, s), "cells/size", (cells, cell_size),
          "all windows unique by", unique_length, "min >=", 3**(k-1)//delta,
          "span lower bound bits", guaranteed_span.bit_length(),
          "short-capacity threshold bits", (k * max_short_modulus).bit_length(),
          "reduced denominator bits", [v.bit_length() for v in dens])


def main():
    # Genuine controls double as tests of signs, endpoint parity, wraparound, and both moduli.
    for name, w, q, c in (
            ("3+ at 1", (2,), 3, 1), ("3- at 17", (1,1,1,2,1,1,4), 3, -1),
            ("5+ at 13", (1,1,5), 5, 1), ("5+ at 17", (1,3,3), 5, 1)):
        orb = Orbit.build(w, q, c)
        assert orb.den == 1 and min(orb.values) == int(name.split()[-1])
        entropy_check(orb)
        display(name, orb, 20)

    for name, gaps in (
            ("floor 485/306", balanced(306, 485)),
            ("binary shuffle", shuffled_word(306, 485, 20261204)),
            ("composition", shuffled_word(306, 485, 20261204, unrestricted=True)),
            ("two-density", shuffled_word(306, 485, 20261204, biased=True)),
            ("ternary improvement", shuffled_word(41, 65, 4, unrestricted=True)),
            ("pair survivor", shuffled_word(306, 485, 2, unrestricted=True))):
        orb = Orbit.build(gaps)
        assert orb.den > 1
        _, _, hits, crt = display(name, orb, 40)
        if name == "floor 485/306":
            assert hits[:2] == [7, 6]
        elif name == "ternary improvement":
            assert all(t is None for t in hits) and crt == (7, 1, 6, 16)
        elif name == "pair survivor":
            assert all(t is None for t in hits) and crt == (15, 0, 15, 131)

    integer_near_return(shuffled_word(306, 485, 2, unrestricted=True))
    wide_span_certificate()
    tagged_family_check()

    # Count exact passes at every window length and test the change from F to M.
    for k, s in ((41,65), (306,485)):
        for style in ('binary', 'composition', 'two-density'):
            counts = [0]*5
            runs = 0
            for seed in range(64):
                orb = Orbit.build(shuffled_word(k, s, seed, biased=style=='two-density',
                                               unrestricted=style=='composition'))
                assert orb.den > 1
                runs += rising_run_fail(orb)
                for j, failure in enumerate(summary(orb)[2]):
                    counts[j] += failure is None
            print("64 seeded", (s,k), style, "passes [total F,M; class F,M; pair]", counts,
                  "odd-run failures", runs)
    print("Exact two-run gcd and denominator tests:", two_run_checks())
    m, a, b, code = 11, 16, 9, 29
    e = (a**m-b**m)//(a-b)
    selected = sum(a**j*b**(m-1-j) for j in range(m) if code >> j & 1)
    assert gcd(e, selected) == 23 and gcd(e, 5*e+2*selected) == 23
    print("At eleven blocks, a=16,b=9,mask=29 gives gcd(E,N)=23.")


if __name__ == '__main__':
    main()
