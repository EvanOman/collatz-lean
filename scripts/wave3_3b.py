#!/usr/bin/env python3
"""Exact, standard-library replay of two-sided CRT and adjacent-rise height tests.

Run with python3 -B scripts/wave3_3b.py. Indices refer to odd phases in the
original Wave 2 orientation. A depth is the number t+h of prescribed odd gaps.
"""
from collections import deque
from dataclasses import dataclass
from functools import cache
from math import gcd
from random import Random

from wave1_1a import numerator
from wave2_2d import switch_family, switched_word


def tagged(swapped):
    """Wave 2A tagged_family_check (its generator is local to that function)."""
    k, total = 79335, 125743
    d = (k - 1).bit_length()
    cells, tail = divmod(k, 4 * d + 1)
    leftover = [1 + j % 2 for j in range(tail)]
    upgrades = total - cells * (6*d + 3) - sum(leftover)
    word = []
    for tag in range(cells):
        word.append(3)
        for bit in range(d):
            word.extend((2, 1) if tag & (1 << bit) else (1, 2))
        upgrade = min(upgrades, d) if tag >= cells // 2 else 0
        upgrades -= upgrade
        for pair in range(d):
            word.extend((2, 2) if pair < upgrade else (1, 2))
    word.extend(leftover)
    if swapped:
        j = 1 + 2*d + 2
        assert word[j:j+2] == [1, 2]
        word[j:j+2] = [2, 1]
    assert len(word) == k and sum(word) == total and upgrades == 0
    return word


def word_crt(future, past, q, c):
    """Two word offsets give the unique class, independent of orbit construction."""
    s, b = sum(future), sum(past)
    binary, odd = 2 << s, q**len(past)
    f = ((1 << s) - c*numerator(future, q)) * pow(q**len(future), -1, binary) % binary
    p = c*numerator(past, q) * pow(1 << b, -1, odd) % odd
    return f + binary*((p - f)*pow(binary, -1, odd) % odd), binary*odd


class Orbit:
    """Represent phases over their common reduced denominator. Save sparse checkpoints."""
    stride = 128

    def __init__(self, word, q=3, c=1):
        self.word, self.q, self.c = word, q, c
        delta = (1 << sum(word)) - q**len(word)
        assert c*delta > 0 and gcd(delta, 2*q) == 1
        initial = numerator(word, q)
        common = gcd(initial, delta)
        self.den = abs(delta) // common
        self.checkpoints = []
        value = initial // common
        self.least = self.greatest = value
        self.minimum_phase = 0
        for i, gap in enumerate(word):
            if i % self.stride == 0:
                self.checkpoints.append(value)
            if value < self.least:
                self.least = value
                self.minimum_phase = i
            self.greatest = max(self.greatest, value)
            scaled = q*value + c*self.den
            value = scaled >> gap
            assert scaled == value << gap and value % 2 == 1
        assert value == self.checkpoints[0]
        self.lo = (self.least + self.den - 1) // self.den
        self.hi = self.greatest // self.den

    def at(self, i):
        block, offset = divmod(i, self.stride)
        value = self.checkpoints[block]
        for j in range(i-offset, i):
            value = (self.q*value + self.c*self.den) >> self.word[j]
        return value

    def direct(self, i, t, h):
        k = len(self.word)
        future = [self.word[j % k] for j in range(i, i+t)]
        past = [self.word[j % k] for j in range(i-h, i)]
        return word_crt(future, past, self.q, self.c)


class RangeMax:
    """Report the qualifying endpoints of a future window without scanning all t."""
    def __init__(self, scores):
        size = 1 << (len(scores)-1).bit_length()
        self.size = size
        tree = [min(scores)-1] * (2*size)
        tree[size:size+len(scores)] = scores
        for j in range(size-1, 0, -1):
            tree[j] = max(tree[j*2], tree[j*2+1])
        self.tree = tree

    def above(self, lower, upper, cutoff):
        def visit(j, a, b):
            if b < lower or upper < a or self.tree[j] <= cutoff:
                return
            if a == b:
                yield a
                return
            mid = (a + b) // 2
            yield from visit(2*j, a, mid)
            yield from visit(2*j+1, mid+1, b)
        return visit(1, 0, self.size-1)


@dataclass(frozen=True)
class Miss:
    n: int
    i: int
    t: int
    h: int
    s: int
    b: int
    modulus_bits: int
    inspected: int  # windows actually requiring residue evaluation across all searched depths


class Search:
    # Proven upward approximation, only used to prune. No floating-point logs.
    p, q = 24727, 15601

    def __init__(self, orbit):
        assert orbit.q == 3 and 3**self.q < 1 << self.p
        self.orbit = orbit
        self.prefix = [0]
        self.score = [0]
        self.prepare(len(orbit.word))

    def prepare(self, n):
        word = self.orbit.word
        k = len(word)
        if len(self.prefix) >= k+n:
            return
        for j in range(len(self.prefix), k+n):
            self.prefix.append(self.prefix[-1]+word[(j-1) % k])
            self.score.append(self.q*self.prefix[-1]-self.p*j)
        self.index = RangeMax(self.score)

    @staticmethod
    def endpoints(mode, n):
        if mode == 'mixed':
            return 1, n-1
        if mode == 'future':
            return n, n
        if mode == 'past':
            return 0, 0
        assert mode == 'any'
        return 0, n

    def first(self, mode, lo, hi, phase=None):
        # The interval has count consecutive integers. M <= count is automatic.
        # If M>count, 1+s+(p/q)h > floor(log2(count)), so the index must report it.
        count = hi-lo+1
        assert count > 0
        floor_log = count.bit_length()-1
        k, orbit, score = len(self.orbit.word), self.orbit, self.score
        phases = range(k) if phase is None else (phase,)
        if orbit.den == 1:
            extrema = (orbit.least, orbit.greatest) if phase is None else (orbit.at(phase),)*2
            if lo <= extrema[0] and extrema[1] <= hi:
                return None
        # At some phase, d*z-p never vanishes for z in the band. Every split
        # has M >= 2^(n+1), so beyond this explicit bound failure is certain.
        distance = max(abs(orbit.den*lo-orbit.greatest), abs(orbit.den*hi-orbit.least))
        limit = max(2, distance.bit_length())

        def possible(n):
            self.prepare(n)
            start, end = self.endpoints(mode, n)
            if start > end:
                return False
            cut = self.q*(floor_log-1) - self.p*n
            if phase is not None:
                return next(self.index.above(phase+start, phase+end, score[phase]+cut), None) is not None
            # Sliding maximum of score[i+start .. i+end] for every possible i.
            todo = deque()
            next_j = start
            for i in phases:
                while next_j <= i+end:
                    while todo and score[todo[-1]] <= score[next_j]:
                        todo.pop()
                    todo.append(next_j)
                    next_j += 1
                while todo[0] < i+start:
                    todo.popleft()
                if score[todo[0]] > score[i]+cut:
                    return True
            return False

        # The upper estimate is monotone under adding a past or future gap as
        # allowed by the mode. Thus all n below this starting depth are certified.
        low, high = -1, 1
        while not possible(high):
            assert high < limit
            low, high = high, min(limit, 2*high)
        while high-low > 1:
            mid = (high+low)//2
            if possible(mid):
                high = mid
            else:
                low = mid
        inspected = 0
        n = high
        while n <= limit:
            self.prepare(n)
            start, end = self.endpoints(mode, n)
            cut = self.q*(floor_log-1) - self.p*n
            # Cache only for this depth to keep memory independent of the number of rounds.
            @cache
            def parameters(s, h):
                m = 3**h << (s+1)
                return (m, pow(orbit.den, -1, m)) if m > count else (m, 0)

            for i in phases:  # ties: least phase, then least t
                value = None
                for j in self.index.above(i+start, i+end, score[i]+cut):
                    t, s = j-i, self.prefix[j]-self.prefix[i]
                    h = n-t
                    m, inv = parameters(s, h)
                    if m <= count:
                        continue
                    if value is None:
                        value = orbit.at(i)
                    inspected += 1
                    residue = (value % m)*inv % m
                    first = lo + (residue-lo) % m
                    if first > hi:
                        assert orbit.direct(i, t, h) == (residue, m)
                        jpast = (i-h) % k
                        b = self.prefix[jpast+h] - self.prefix[jpast]
                        return Miss(n, i, t, h, s, b, m.bit_length(), inspected)
            n += 1
        raise AssertionError("no certificate by the integer-separation bound")


def direct_height_rows():
    """For each odd start, record the prefix that first reaches 2r-1 switches.

    Its final input is even, immediately after the r-th rise. Count all odd
    inputs seen there to obtain the exact rise sum, using only shortcut steps.
    """
    for B, kernel in ((6, (12,16,21,23)), (8, (15,18,22,26)),
                      (10, (17,22,25,29)), (12, (23,27,30,32))):
        precisions = [0]*4
        maxima = [0]*4
        for seed in range(1, 1 << B, 2):
            x, bits, switches, odds = seed, 1, 0, 1
            while switches < 9:
                odd = x % 2
                x = (3*x+1)//2 if odd else x//2
                parity = x % 2
                bits += 1
                odds += parity
                if odd != parity:
                    switches += 1
                    if switches >= 3 and parity == 0:
                        j = (switches-3)//2
                        precisions[j] = max(precisions[j], bits)
                        maxima[j] = max(maxima[j], odds)
        assert tuple(precisions) == kernel
        assert all(K <= M-r for r,(K,M) in enumerate(zip(maxima,precisions),2))
        print("height B", B, "r=2..5 minimum M", precisions,
              "maximum observed rise sums", maxima, flush=True)


def rise_sums_test(orbit, r):
    """Can a bound solely on the sum of r rises under a height cap exclude a valley?

    For each ghost sum K, exhibit an actual odd integer starting no higher than
    the ghost valley, with sum at least K. A start 2^k-1 gives k initial rises
    and at least r-1 more odds in the remaining circuits.
    """
    k, gaps = len(orbit.word), orbit.word
    valleys = sorted((j+1) % k for j in range(k) if gaps[j] > 1)
    cyc = valleys + [j+k for j in valleys]
    maximum = 0
    # For small bound failures test all smaller odd starts at that valley directly.
    records = [(0, 0)]
    def actual_sum(n):
        result = 0
        for _ in range(r):
            rise = ((n+1) & -(n+1)).bit_length()-1
            result += rise
            peak = 3**rise * ((n+1) >> rise) - 1
            n = peak // (peak & -peak)
        return result
    unresolved = []
    next_valley = iter(zip(valleys, [cyc[j+r] - v for j, v in enumerate(valleys)]))
    v, total = next(next_valley)
    value = orbit.checkpoints[0]
    hard = []
    for i, gap in enumerate(gaps):
        if i == v:
            maximum = max(maximum, total)
            witness = (1 << (total-r+1)) - 1
            if value < witness*orbit.den:
                hard.append((value // orbit.den, i, total))
            v, total = next(next_valley, (-1, 0))
        value = (3*value + orbit.den) >> gap
    # Establish smallest witnesses up to the largest requested sum, or the
    # greatest relevant height. If all are certified from the closed-form
    # witness, this loop is empty.
    if hard:
        wanted = max(total for _, _, total in hard)
        max_height = max(height for height, _, _ in hard)
        for n in range(1, max_height+1, 2):
            seen = actual_sum(n)
            if seen > records[-1][1]:
                records.append((n, seen))
                if seen >= wanted:
                    break
        for height, i, total in hard:
            if not any(n <= height and achieved >= total for n, achieved in records):
                unresolved.append((height, i, total))
    return len(valleys), maximum, len(hard), unresolved


def validate_search():
    """Compare whole search, ties included, to unpruned enumeration from gap words."""
    orbit = Orbit([1, 1, 3])
    search = Search(orbit)
    cases = 0
    for lo, hi, phase in ((orbit.lo, orbit.hi, None), (2, 2, None), (1, 8192, 2)):
        for mode in ('any', 'mixed', 'future', 'past'):
            hit = search.first(mode, lo, hi, phase)
            phases = range(len(orbit.word)) if phase is None else (phase,)
            def brute():
                for n in range(32):
                    for i in phases:
                        for t in range(n+1):
                            h = n-t
                            if mode == 'mixed' and min(t,h) == 0:
                                continue
                            if (mode == 'future' and h) or (mode == 'past' and t):
                                continue
                            residue, m = orbit.direct(i, t, h)
                            if lo + (residue-lo) % m > hi:
                                return n, i, t, h
                raise AssertionError("brute depth cutoff reached")
            assert brute() == (hit.n, hit.i, hit.t, hit.h)
            if phase is not None:
                assert hit.n > len(orbit.word)
            cases += 1
    print("exhaustive small-word search cross-checks", cases, flush=True)


def controls():
    for q, c, seed in ((3,-1,5), (3,-1,17), (5,1,13), (5,1,17)):
        x = seed
        word = []
        while True:
            scaled = q*x+c
            gap = (scaled & -scaled).bit_length()-1
            word.append(gap)
            x = scaled >> gap
            if x == seed:
                break
        orbit = Orbit(word, q, c)
        assert orbit.den == 1 and orbit.at(0) == seed
        for i in range(len(word)):
            for n in range(41):
                for h in range(n+1):
                    residue, m = orbit.direct(i, n-h, h)
                    assert orbit.at(i) % m == residue
                    assert orbit.lo + (residue-orbit.lo) % m <= orbit.hi
        print("control", (q,c,seed), "gaps", word, "band", (orbit.lo,orbit.hi),
              "passing windows", len(word)*861, flush=True)


@cache
def minimum_height_bits(k, s):
    """First b for which Eliahou's upper ratio excludes a minimum >= 2^b."""
    assert k > 0 and 3**k < 1 << s

    def excludes(b):
        return (3*(1 << b)+1)**k < 1 << (s+b*k)

    # The ratio (3+2^-b)^k strictly decreases with b.
    low, high = -1, 1
    while not excludes(high):
        low, high = high, 2*high
    while high-low > 1:
        mid = (high+low)//2
        if excludes(mid):
            high = mid
        else:
            low = mid
    assert excludes(high) and (high == 0 or not excludes(high-1))
    return high


def experiments(name, word):
    orbit = Orbit(word)
    if name == "2D":
        assert ((1 << sum(word))-3**len(word)) // orbit.den == 26286475
        assert orbit.least//orbit.den == 185491
    else:
        assert orbit.den.bit_length() == 125725
    print(name, "k,S", (len(word), sum(word)), "den bits", orbit.den.bit_length(),
          "minimum phase, floor", (orbit.minimum_phase, orbit.least//orbit.den),
          "integer band cardinality bits", (orbit.hi-orbit.lo+1).bit_length(), flush=True)
    search = Search(orbit)
    for mode in ('any', 'mixed', 'future', 'past'):
        hit = search.first(mode, orbit.lo, orbit.hi)
        print(name, "full", mode, hit, flush=True)
    # A separate, phase-specific test bounds the cycle minimum by floor(x_min).
    for mode in ('any', 'mixed'):
        hit = search.first(mode, 1, orbit.least//orbit.den, orbit.minimum_phase)
        print(name, "minimum", mode, hit, flush=True)
    cap_bits = minimum_height_bits(len(word), sum(word))
    assert cap_bits == (29 if name == "2D" else 33)
    # The word locates the minimum rotation. Only k and S determine this cap.
    for mode in ('any', 'mixed'):
        hi = (1 << cap_bits)-1
        hit = search.first(mode, 1, hi, orbit.minimum_phase)
        residue, m = orbit.direct(hit.i, hit.t, hit.h)
        lift = 1 + (residue-1) % m
        assert lift > hi
        print(name, "Eliahou minimum cap bits", cap_bits, mode, hit,
              "first positive lift, modulus", (lift,m), flush=True)
    for r in (2,3,4,5):
        v, largest, hard, failed = rise_sums_test(orbit, r)
        print(name, "adjacent rises", r, "valleys, max sum, enumerated-witness cases",
              (v,largest,hard), "violations", len(failed), "first", failed[:1], flush=True)
        assert not failed


if __name__ == '__main__':
    direct_height_rows()
    validate_search()
    controls()
    base, chosen, _ = switch_family(15601, 24727, 29, Random(21))
    experiments("2D", switched_word(base, chosen, 0x1db1e3))
    for swap in (False, True):
        experiments("2A-swap" if swap else "2A-base", tagged(swap))
