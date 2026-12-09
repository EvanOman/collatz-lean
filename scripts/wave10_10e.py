#!/usr/bin/env python3
"""Exact Wave 10E cycle-forcing experiments. Run with python3 -B from any directory.

Every orbit state, congruence, divisibility test and bound below uses Python
integers or Fractions. Worker processes only partition exact integer work.
"""
import sys
from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction
from itertools import compress
from math import gcd, isqrt, prod
from multiprocessing import Pool
from os import cpu_count

sys.dont_write_bytecode = True

import wave7_7e as two_ends
import wave9_9e as seven_nines

FLOOR = 1 << 71
WORKERS = max(1, min(8, (cpu_count() or 2) - 2))

# ATTACK ONE

LOCK_ODDS = 128
LOCK_PRIMES = (5, 7, 11, 23, 563, 1907, 18661)
LOCK_EXTRA = 13


def lock_terminal(k, s, odds):
    """Chronological odd positions of the last mechanical gaps, and their step count."""
    depth = s - (k-odds)*s//k
    return depth, [i*s//k - (s-depth) for i in range(k-odds, k)]


def lock_lattice(tail, depth):
    """Least pair (z0,x0) with 2^depth x0 = 3^odds z0 + C, and the offset C."""
    odds = len(tail)
    c = sum((1 << e) * 3**(odds-1-i) for i, e in enumerate(tail))
    x0 = c * pow(2, -depth, 3**odds) % 3**odds
    z0, rem = divmod((x0 << depth) - c, 3**odds)
    assert rem == 0 and 0 <= z0 < 1 << depth
    return z0, x0, c


def lock_first_crossing(x):
    """Exact shortcut replay. Stop on the first state below the floor or on a return."""
    start, step, odds, low = x, 0, 0, x
    while x >= FLOOR:
        odd = x & 1
        odds += odd
        x = (3*x+1)//2 if odd else x//2
        step += 1
        if x == start:
            raise RuntimeError(("positive integer return above the floor", start, step))
        if x >= FLOOR:
            low = min(low, x)
    return step, x, low, odds


def lock_join(k, s, edits, primes, bits=16):
    """Four-list join on the full prime product. Returns bucket, hits, mask and word."""
    modulus, bucket_mod = prod(primes), primes[-1]
    assert pow(2, s, modulus) == pow(3, k, modulus)
    count = 4*bits
    ranks = []
    for j in range(1, count+1):
        i = j*k//(count+1) + j**3
        while (i+1)*s//k - i*s//k < 2 or any(i+h in edits for h in (-1, 0, 1)):
            i += 1
        ranks.append(i)
    assert len(set(ranks)) == count and all(b-a > 2 for a, b in zip(ranks, ranks[1:]))
    weights = [pow(2, i*s//k, modulus)*pow(3, k-i-1, modulus) % modulus for i in ranks]
    rows = [two_ends.w6.subset_sums(weights[j:j+bits], modulus) for j in range(0, count, bits)]
    target = -two_ends.endpoint_numerator(k, s, edits, modulus) % modulus
    buckets = []
    for row in (rows[1], rows[3]):
        by_residue = defaultdict(list)
        for mask, value in enumerate(row):
            by_residue[value % bucket_mod].append((value, mask))
        buckets.append(by_residue)
    for intermediate in range(bucket_mod):
        left = defaultdict(list)
        for i, a in enumerate(rows[0]):
            for b, j in buckets[0].get((intermediate-a) % bucket_mod, ()):
                left[(a+b) % modulus].append(i | j << bits)
        hits = []
        for i, a in enumerate(rows[2]):
            for b, j in buckets[1].get((target-intermediate-a) % bucket_mod, ()):
                for low in left.get((target-a-b) % modulus, ()):
                    hits.append(low | i << 2*bits | j << 3*bits)
        if hits:
            mask = min(hits)
            word = edits.copy()
            word.update((i, i*s//k+1) for j, i in enumerate(ranks) if mask >> j & 1)
            assert two_ends.endpoint_numerator(k, s, word, modulus) == 0
            return intermediate, len(hits), mask, word
    raise ArithmeticError("no hit on the complete grid")


def lock_certify(k, s, hi, seam, tail, depth, width, primes):
    """Splice both cylinders, clear the primes, then measure both exact valuations."""
    odds = len(tail)
    pos = seven_nines.lock_cylinder(seam, width)
    replay = two_ends.screen_endpoint(seam, width)
    assert replay is not None and replay[0] == pos
    edits = two_ends.splice_endpoints(k, s, width, pos, depth, tail)
    bucket, hits, mask, word = lock_join(k, s, edits, primes)
    excess = sum((1 << max(0, e-i*s//k))-1 for i, e in word.items())
    right = max([0]+[e-i*s//k for i, e in word.items()])
    assert excess <= k and s-k-2*len(word) >= 92
    lower = (k-len(word))*(1-hi)//(3*(1 << (right+1))*hi)
    assert lower > FLOOR
    v2, v3, back = two_ends.endpoint_depths(k, s, word, seam, width, odds, depth)
    for p, e in ((2, v2), (3, v3)):
        modulus = p**(e+1)
        det = pow(2, s, modulus) - pow(3, k, modulus)
        residual = (det*seam - two_ends.endpoint_numerator(k, s, word, modulus)) % modulus
        assert residual and residual % p**e == 0
    actual = set(seven_nines.lock_cylinder(seam, v2+1))
    count = len(actual)+1
    expected = {word.get(i, i*s//k) for i in range(count)}
    assert all((e in actual) == (e in expected) for e in range(v2))
    assert (v2 in actual) != (v2 in expected)
    return (v2, v3, back), (bucket, hits, mask), right, len(pos), replay[1], replay[2]


def attack_one():
    k, s, lo, hi = two_ends.large_endpoint_signature()
    l2, _ = two_ends.w6.scan_log_bounds(Fraction(1, 3))
    assert 0 < lo <= hi and hi*10**26 < k*l2*20367
    cap = 2*k*(1+lo)//(3*lo)
    depth, tail = lock_terminal(k, s, LOCK_ODDS)
    assert depth == 203
    assert (depth, tail) == lock_terminal(*two_ends.w6.SIGNATURES[-1], LOCK_ODDS)
    z0, x0, _ = lock_lattice(tail, depth)
    modulus = 3**LOCK_ODDS
    print("absolute rank lattice: odds, reverse steps, z0, x0", LOCK_ODDS, depth, z0, x0)
    for p in (*LOCK_PRIMES, LOCK_EXTRA):
        assert pow(2, s, p) == pow(3, k, p)
    rows, record = [], None
    for h in range(256, 449, 32):
        # Least seam representative ending in h ones, then its next 63 lattice points.
        least = (((x0+1)*pow(2, -h, modulus) % modulus) << h) - 1
        period = modulus << h
        family = []
        for n in range(64):
            seam = least + n*period
            assert seam % modulus == x0 and seam % (1 << h) == (1 << h)-1
            assert FLOOR <= seam <= cap
            z = z0 + ((seam-x0)//modulus << depth)
            assert (seam << depth) == modulus*z + sum(
                (1 << e) * 3**(LOCK_ODDS-1-i) for i, e in enumerate(tail))
            incoming = two_ends.screen_endpoint(z, depth)
            assert incoming is not None and incoming[0] == tail and incoming[2] == seam
            family.append((lock_first_crossing(seam), n, seam, z))
        rows.append((h, family))
        best = max(family)
        if record is None or best[0][0] > record[1][0][0]:
            record = (h, best)
    tested = sum(len(family) for _, family in rows)
    steps = sorted(row[0][0] for _, family in rows for row in family)
    print("locked lattice candidates replayed, first-crossing min/median/max, counts above",
          "2500/3000/3500/4000/4500/5000:", tested, steps[0], steps[len(steps)//2], steps[-1],
          [sum(v > t for v in steps) for t in (2500, 3000, 3500, 4000, 4500, 5000)])
    for h, family in rows:
        print("planted ones", h, "first crossings by lattice index", [row[0][0] for row in family])
    results = []
    for h, family in rows:
        (step, drop, low, odds), n, seam, z = family[0]
        width = 500*((step-1)//500)
        match, join, right, forward_odds, minimum, endpoint = lock_certify(
            k, s, hi, seam, tail, depth, width, LOCK_PRIMES)
        results.append((h, seam.bit_length(), width, match, step, drop))
        print("seven-prime least representative: planted ones, start bits, forward bits,",
              "(v2,v3,reverse steps), first crossing step/value, join (bucket,hits,mask):",
              h, seam.bit_length(), width, match, step, drop, join)
    assert [(r[0], r[4], r[5]) for r in results] == [
        (256, 3204, 1656722172021502982632), (288, 2940, 1348681620657589093451),
        (320, 3255, 2201006711478316789004), (352, 3623, 2348728576219238733412),
        (384, 4077, 1830813458689690724956), (416, 4214, 1408332370190151482546),
        (448, 4448, 1835373548429527488589)]
    assert all(r[3][0] >= r[2] and r[3][1] >= LOCK_ODDS and r[3][2] >= depth for r in results)
    h, ((step, drop, low, odds), n, seam, z) = record
    width = 5000
    assert step > width
    for label, primes in (("seven", LOCK_PRIMES), ("eight", (LOCK_EXTRA, *LOCK_PRIMES))):
        match, join, right, forward_odds, minimum, endpoint = lock_certify(
            k, s, hi, seam, tail, depth, width, primes)
        print(label, "prime record join: (v2,v3,reverse steps), (bucket,hits,mask), right shift:",
              match, join, right)
        assert match[0] >= width and match[1] >= LOCK_ODDS and match[2] >= depth
    print("record: planted ones, lattice index, start bits, start, predecessor:",
          h, n, seam.bit_length(), seam, z)
    print("record forward:", width, "bits,", forward_odds, "odd, minimum", minimum,
          "endpoint", endpoint, "; all states above the floor through step", step-1,
          "; first crossing", step, drop, "; least safe state", low, "; odd steps", odds)
    mask = sum(1 << e for e in seven_nines.lock_cylinder(seam, width))
    print("record forward mask", hex(mask))
    return record


# ATTACK TWO

CARRY_LOW, CARRY_HIGH = 860564, 80497517
CARRY_DS = tuple(d for d in range(5, 119, 2) if d % 3)
CARRY_DEPTH, CARRY_SPLIT, CARRY_BITS = 28, 14, 12
_CARRY_TABLES = {}


def carry_census():
    """Every uniform block decomposition of every known cycle with 1<d<119."""
    rows, cycles = [], 0
    for d in CARRY_DS:
        for m in range(1, 250001, 2):
            if gcd(m, d) != 1:
                continue
            orbit, _ = seven_nines_orbit(m, d)
            if not orbit:
                continue
            cycles += 1
            rows.extend(carry_decompositions(orbit, d))
    return cycles, rows


def seven_nines_orbit(m, d):
    """Full cycle through m when m is its global minimum, else an empty list."""
    x, seen, states = m, set(), []
    while x >= m and x not in seen:
        states.append(x)
        seen.add(x)
        x = (3*x+d)//2 if x & 1 else x//2
    return (states if x == m else []), len(states)


def carry_decompositions(orbit, d):
    """All cuts into r>=2 blocks of equal width and equal odd weight, at every rotation."""
    period, weight = len(orbit), sum(x & 1 for x in orbit)
    common = gcd(period, weight)
    rows = []
    for r in range(2, common+1):
        if common % r:
            continue
        width, odds = period//r, weight//r
        a, b = 1 << width, 3**odds
        for cut in range(width):
            digits = []
            for i in range(r):
                t = cut+i*width
                if sum(orbit[(t+j) % period] & 1 for j in range(width)) != odds:
                    break
                digit, rem = divmod(a*orbit[(t+width) % period]-b*orbit[t % period], d)
                assert rem == 0
                digits.append(digit)
            else:
                rows.append((d, width, odds, r, cut, len(set(digits)), (a-b) % d == 0, min(orbit)))
    return rows


def _carry_table(d):
    """For each residue of an actual scaled integer, the exact twelve-step affine map."""
    if d not in _CARRY_TABLES:
        modulus = 1 << CARRY_BITS
        table = []
        for r in range(modulus):
            y, a = r, 1
            for _ in range(CARRY_BITS):
                if y & 1:
                    y, a = (3*y+d)//2, 3*a
                else:
                    y //= 2
            table.append((a, modulus*y-a*r))
        _CARRY_TABLES[d] = table
    return _CARRY_TABLES[d]


def _carry_children(h, r, a, c):
    """Surviving children of the class r = m/d (mod 2^h) with state (a*m+c*d)/2^h.

    A child is discarded when (2^(h+1)-A)*m > C*d for every m >= CARRY_LOW*d.
    """
    modulus = 1 << h
    for child in (r, r+modulus):
        if (a*child+c) >> h & 1:
            A, C = 3*a, 3*c+modulus
        else:
            A, C = a, c
        if (2*modulus-A)*CARRY_LOW <= C:
            yield child, A, C


def carry_roots():
    nodes = [(0, 1, 0)]
    for h in range(CARRY_SPLIT):
        nodes = [child for r, a, c in nodes for child in _carry_children(h, r, a, c)]
    return nodes


def _carry_subtree(root):
    """Exact descent of every required minimum in one residue subtree, for all d."""
    depth = CARRY_DEPTH
    modulus = 1 << depth
    step, mask, rounds = 9*modulus, (1 << CARRY_BITS)-1, tuple(range(1, 120))
    per_d = []
    for d in CARRY_DS:
        # Residues m mod 9 needing a direct test: m = d (mod 3), or 2m = d (mod 9).
        wanted = {v for v in range(9) if (v-d) % 3 == 0 or (2*v-d) % 9 == 0}
        offsets = [tuple(j for j in range(9) if (v+j*modulus) % 9 in wanted) for v in range(9)]
        per_d.append((d, CARRY_LOW*d, CARRY_HIGH*d, _carry_table(d), offsets))
    leaves = tested = worst = 0
    stack = [(CARRY_SPLIT, *root)]
    while stack:
        h, r, a, c = stack.pop()
        if h < depth:
            stack.extend((h+1, *child) for child in _carry_children(h, r, a, c))
            continue
        leaves += 1
        for d, low, stop, table, offsets in per_d:
            cd = c*d
            first = low + (d*r-low) % modulus
            for j in offsets[first % 9]:
                for m in range(first+j*modulus, stop, step):
                    tested += 1
                    y = (a*m+cd) >> depth
                    if y >= m:
                        for n in rounds:
                            mult, offset = table[y & mask]
                            y = (mult*y+offset) >> CARRY_BITS
                            if y < m:
                                break
                        else:
                            # Never reached in the recorded run: exact state-by-state replay.
                            y, seen, n = m, set(), 0
                            while y >= m and y not in seen:
                                seen.add(y)
                                y = (3*y+d)//2 if y & 1 else y//2
                            if y >= m:
                                raise RuntimeError(("positive 3n+d cycle", d, m, len(seen)))
                            n = len(seen)
                        if n > worst:
                            worst = n
    return leaves, tested, worst


def _carry_low_range(_):
    return seven_nines._carry_descent_scan()


def carry_window_check(d, count):
    """Independent state-by-state replay of a window, including the inductive classes."""
    start = CARRY_LOW*d + 1 - (CARRY_LOW*d) % 2
    latest = 0
    for m in range(start, start+2*count, 2):
        if m % 3 == 0:
            continue
        y, n = m, 0
        while y >= m:
            y = (3*y+d)//2 if y & 1 else y//2
            n += 1
            assert n < 5000
        latest = max(latest, n)
    return latest


def attack_two():
    # Farey neighbours and the exact minimum cap for every width below 24727.
    p, q = 23673, 14936
    assert 2**1054 < 3**665 and p*665-1054*q == 1 and 3**q < 2**p and p+1054 == 24727
    assert (3*CARRY_HIGH+1)**q < (CARRY_HIGH**q << p)
    assert (3*(CARRY_HIGH-1)+1)**q >= ((CARRY_HIGH-1)**q << p)
    assert CARRY_HIGH < FLOOR
    # At the old cap the same test gives exactly the Wave 9E constant.
    assert (3*CARRY_LOW+1)**2301 < (CARRY_LOW**2301 << 3647)
    # A skipped m has the odd predecessor (2m-d)/3 >= 250001, coprime to three.
    assert (2*CARRY_LOW*5-5)//3 >= 250001
    assert pow(2, CARRY_DEPTH, 9) == 7
    cycles, rows = carry_census()
    assert cycles == 102
    by_kind = defaultdict(int)
    for row in rows:
        by_kind[row[5], row[6]] += 1
    wide = sorted(row for row in rows if row[5] >= 3)
    assert all(not row[6] for row in wide) and {row[0] for row in wide} == {91}
    assert max(row[1]*row[3] for row in rows) <= 106
    print("known cycles with 1<d<119 and minimum <=250000:", cycles,
          "; decompositions by (distinct digits, first-edge divisor):", sorted(by_kind.items()))
    print("decompositions with at least three digits (d,width,odds,blocks,cut,digits,first edge,min):",
          wide)
    for d, m, width in ((119, 256, 25), (151, 277, 18)):
        orbit, _ = seven_nines_orbit(min_state(m, d), d)
        hits = [row for row in carry_decompositions(orbit, d) if row[5] >= 3 and row[6]]
        assert hits and all(row[1] == width for row in hits)
        print("positive control: residual, width, odds, blocks, digits", d, *hits[0][1:4], hits[0][5])
    roots = carry_roots()
    with Pool(WORKERS) as pool:
        low = pool.apply_async(_carry_low_range, (0,))
        leaves = tested = worst = 0
        for a, b, c in pool.imap_unordered(_carry_subtree, roots, chunksize=1):
            leaves, tested, worst = leaves+a, tested+b, max(worst, c)
        old = low.get()
    assert old == (93222, 976292960, 43397818, 406)
    odd = sum(((CARRY_HIGH-CARRY_LOW)*d+1)//2 for d in CARRY_DS)
    print("descent scan 860564 <= m/d < 80497517: odd minima in range, depth-28 classes,",
          "individually replayed, most twelve-step rounds:", odd, leaves, tested, worst)
    print("independent window replays, latest first descent:",
          [carry_window_check(d, 20000) for d in (5, 59, 115)])
    # First unexcluded slope and its eligible residuals for one to four blocks per digit.
    s, k = 24727, 15601
    assert 3**k < 2**s and p*k-s*14936 == 1
    for arity in (1, 2, 3, 4):
        eligible = [d for d in CARRY_DS if pow(2, arity*s, d) == pow(3, arity*k, d)]
        print("width 24727, blocks per digit", arity, "eligible residuals below 119:", eligible)
    return leaves, tested, worst


def min_state(x, d):
    """Global minimum of the cycle through x."""
    states, y = [], x
    while y not in states:
        states.append(y)
        y = (3*y+d)//2 if y & 1 else y//2
    assert y == x
    return min(states)


# ATTACK THREE

PULSE_S, PULSE_K = 18340740190704, 11571718688839
PULSE_CLOCKS = (1019, 1013, 1009, 7, 5, 9)
PULSE_BOUND = 10**9
_TAG = 44


def _pulse_prime_segment(task):
    """Primes q in [lo,hi) dividing D_1 or a clock cyclotomic value, with the exact order."""
    lo, hi, small = task
    sieve = bytearray([1]) * (hi-lo)
    for p in small:
        if p*p >= hi:
            break
        first = max(p*p, (lo+p-1)//p*p)
        sieve[first-lo::p] = bytes((hi-1-first)//p+1)
    found = []
    for q in compress(range(lo, hi), sieve):
        a, b = pow(2, PULSE_S % (q-1), q), pow(3, PULSE_K % (q-1), q)
        if a == b:
            found.append((q, 1))
            continue
        for t in (5, 7, 1009, 1013, 1019):
            if (q-1) % t == 0 and pow(a, t, q) == pow(b, t, q):
                found.append((q, t))
        if (q-1) % 9 == 0 and pow(a, 9, q) == pow(b, 9, q) and pow(a, 3, q) != pow(b, 3, q):
            found.append((q, 9))
    return found


def pulse_small_primes(bound):
    """Every prime 5 <= q < bound whose order for 2^s/3^k is 1 or a clock index."""
    small = [p for p in range(2, isqrt(bound)+2) if all(p % d for d in range(2, isqrt(p)+1))]
    step = 1 << 22
    tasks = [(lo, min(lo+step, bound), small) for lo in range(5, bound, step)]
    by_order = defaultdict(list)
    with Pool(WORKERS) as pool:
        for found in pool.imap(_pulse_prime_segment, tasks, chunksize=2):
            for q, t in found:
                by_order[t].append(q)
    return {t: sorted(v) for t, v in by_order.items()}


def _pulse_root(n, degree):
    """Least integer whose given power is at least n."""
    lo, hi = 0, 1
    while hi**degree < n:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**degree < n:
            lo = mid
        else:
            hi = mid
    return hi


def _pulse_movable(start):
    """Movable odd ranks from a given rank on: the next shortcut slot is free."""
    s, k = PULSE_S, PULSE_K
    a = start
    while True:
        if (a+1)*s//k - a*s//k == 2:
            yield a
        a += 1


def _pulse_unit(a, q):
    return pow(3, PULSE_K-1-a, q) * pow(2, a*PULSE_S//PULSE_K, q) % q


def _pulse_merge(left, right, q, half, shift):
    """All pairs with left+right-shift in [-half,half] modulo q, as sorted tagged keys."""
    out = []
    mask = (1 << _TAG)-1
    for li, key in enumerate(left):
        x = key >> _TAG
        lo = (shift-x-half) % q
        hi = lo+2*half
        spans = ((lo, hi),) if hi < q else ((lo, q-1), (0, hi-q))
        for a, b in spans:
            for ri in range(bisect_left(right, a << _TAG), bisect_right(right, b << _TAG | mask)):
                out.append((x + (right[ri] >> _TAG) - shift) % q << _TAG | li << 22 | ri)
    out.sort()
    return out


def pulse_signed_solution(q, first_rank, target=0, signed=True):
    """Generalized birthday tree on sums of two movable ranks per list.

    Returns (on, off, next_rank) with sum(on)-sum(off) = target modulo q. With
    signed=False every list is positive. Each rank occurs in exactly one list.
    """
    levels = 1 if q < 1 << 32 else 2 if q < 1 << 52 else 3
    size = _pulse_root(8*q, levels+1)
    width = 2
    while width*(width-1)//2 < size:
        width += 1
    ranks = _pulse_movable(first_rank)
    pools, lists = [], []
    for index in range(1 << levels):
        pool = [next(ranks) for _ in range(width)]
        weights = [_pulse_unit(a, q) for a in pool]
        sign = -1 if signed and index >= 1 << (levels-1) else 1
        pools.append((pool, sign))
        lists.append(sorted(sign*(weights[i]+weights[j]) % q << _TAG | i*width+j
                            for i in range(width) for j in range(i+1, width)))
    assert all(len(row) < 1 << 22 for row in lists)
    half = q
    history = [lists]
    for level in range(levels):
        half = 0 if level == levels-1 else half//(2*size if level == 0 else size)
        current = history[-1]
        merged = [_pulse_merge(current[i], current[i+1], q, half, target if level == i == 0 else 0)
                  for i in range(0, len(current), 2)]
        assert all(len(row) < 1 << 22 for row in merged)
        history.append(merged)
    assert history[-1][0], "enlarge the pools"

    def expand(level, index, entry):
        tag = history[level][index][entry] & ((1 << _TAG)-1)
        if level == 0:
            pool, sign = pools[index]
            return [(sign, pool[tag // width]), (sign, pool[tag % width])]
        return (expand(level-1, 2*index, tag >> 22) +
                expand(level-1, 2*index+1, tag & ((1 << 22)-1)))

    chosen = expand(levels, 0, 0)
    on = sorted(a for sign, a in chosen if sign > 0)
    off = sorted(a for sign, a in chosen if sign < 0)
    assert len(set(on+off)) == len(chosen) == 2 << levels
    assert (sum(_pulse_unit(a, q) for a in on) - sum(_pulse_unit(a, q) for a in off) - target) % q == 0
    return on, off, pools[-1][0][-1]+1


def _pulse_cyclotomic(t, x, modulus):
    """Phi_t(x) modulo modulus for the clock indices used here."""
    if t == 9:
        return (pow(x, 6, modulus) + pow(x, 3, modulus) + 1) % modulus
    value = 0
    for _ in range(t):
        value = (value*x+1) % modulus
    return value


def pulse_exact_gcd(t, on, off):
    """gcd of the signed amplitude with Phi_t(A,B), by reduction modulo the amplitude."""
    s, k = PULSE_S, PULSE_K
    ranks = on+off
    first, last = min(ranks)*s//k, max(ranks)
    value = abs(sum(3**(last-a) << (a*s//k-first) for a in on) -
                sum(3**(last-a) << (a*s//k-first) for a in off))
    assert value
    while value % 2 == 0:
        value //= 2
    while value % 3 == 0:
        value //= 3
    if value == 1:
        return 1, 1
    ratio = pow(2, s, value) * pow(pow(3, k, value), -1, value) % value
    return gcd(value, _pulse_cyclotomic(t, ratio, value)), value.bit_length()


def pulse_schedule(primes):
    """Choose every signed rank set, lowest ranks first for the long clocks."""
    s, k = PULSE_S, PULSE_K
    assert gcd(s, k) == 1 and (2**77+1)*3072 <= k*2**46
    marks, next_rank = {}, 1
    for t in PULSE_CLOCKS:
        q = prod(primes.get(t, ()))
        on, off, next_rank = pulse_signed_solution(max(q, 11), next_rank)
        marks[t] = (on, off)
    # Average block digit modulo the small part of D_1. The mechanical digit
    # comes from the Euclidean substitution, never from an expanded power.
    q = prod(primes[1])
    assert pow(2, s, q) == pow(3, k, q)
    average = two_ends.w6.scan_christoffel(k, s-k, q)[2]
    for t, (on, off) in marks.items():
        fire = pow(3, -1, q) if t == 9 else pow(t, -1, q)
        average += sum(_pulse_unit(a, q) for a in on) * fire
        average += sum(_pulse_unit(a, q) for a in off) * (1-fire)
    constant, none, next_rank = pulse_signed_solution(q, next_rank, -average % q, signed=False)
    assert not none
    marks[1] = (constant, [])
    assert (average + sum(_pulse_unit(a, q) for a in constant)) % q == 0
    return marks, next_rank


def pulse_audit(primes, marks):
    """Independent recomputation of every small-prime cancellation and exact clock gcd."""
    s, k = PULSE_S, PULSE_K
    r = prod(PULSE_CLOCKS)
    used = [a for on, off in marks.values() for a in on+off]
    assert len(used) == len(set(used)) and all((a+1)*s//k - a*s//k == 2 for a in used)
    removed = {}
    for t in PULSE_CLOCKS:
        on, off = marks[t]
        for q in primes.get(t, ()):
            a, b = pow(2, s, q*q), pow(3, k, q*q)
            z = a * pow(b, -1, q*q) % (q*q)
            value = _pulse_cyclotomic(t, z, q*q)
            # q divides Phi_t(A,B) exactly once, and the amplitude vanishes there.
            assert value % q == 0 and value and (a-b) % q
            assert (sum(_pulse_unit(i, q) for i in on) - sum(_pulse_unit(i, q) for i in off)) % q == 0
        factor, bits = pulse_exact_gcd(t, on, off)
        assert factor % prod(primes.get(t, ())) == 0
        removed[t] = factor
        print("clock", t, "ranks on/off", on, off, "normalized amplitude bits", bits,
              "exact gcd with Phi", factor, "scanned primes", primes.get(t, ()))
        # The clock index itself is coprime to D_1 and to its own cyclotomic value.
        for ell in ((3,) if t == 9 else (t,)):
            assert (pow(2, s, ell)-pow(3, k, ell)) % ell
    for q in primes[1]:
        assert (pow(2, s, q*q)-pow(3, k, q*q)) % (q*q) and r % q
        total = two_ends.w6.scan_christoffel(k, s-k, q)[2]
        total += sum(_pulse_unit(a, q) for a in marks[1][0])
        for t in PULSE_CLOCKS:
            fire = Fraction(1, 3) if t == 9 else Fraction(1, t)
            for rank_set, share in zip(marks[t], (fire, 1-fire)):
                total += sum(_pulse_unit(a, q) for a in rank_set) * share.numerator * pow(
                    share.denominator, -1, q)
        assert total % q == 0
    print("constant ranks clearing", primes[1], "from the average digit:", marks[1][0])
    return removed


def _pulse_percent(raw_lo, raw_hi, d_lo, d_hi):
    scale = 100 * 10**12
    return scale*(raw_lo-d_hi)//raw_lo, -((-scale*(raw_hi-d_lo))//raw_hi)


def pulse_interval(label, degrees, removed, period):
    """Outward log2 bounds. degrees maps a cyclotomic index to its degree."""
    s = PULSE_S
    degree = sum(degrees.values())
    gone = prod(removed)
    index_bits = sum((3 if n == 9 else n).bit_length() for n in degrees)
    lo = degree*s - (gone-1).bit_length()
    hi = (degree+1)*s + index_bits - (gone.bit_length()-1)
    percent = _pulse_percent((period-1)*s, period*s, lo, hi)
    print(label, "blocks, primitive steps, log2 d bounds, percent x 10^12:",
          period, period*s, (lo, hi), percent)
    return lo, hi, percent


def pulse_control():
    """Replay a complete small 3n+d schedule with every feature of the record."""
    s, k = 29, 16
    a, b = 2**s, 3**k
    places = [i*s//k for i in range(k)]
    free = [i for i in range(1, k-1) if places[i]+1 < places[i+1]]
    unit = [2**e * 3**(k-1-i) for i, e in enumerate(places)]
    clocks = {5: ([free[0]], [free[1]]), 7: ([free[2]], []), 9: ([free[3]], [free[4]])}
    constant = [free[5]]

    def fires(t, j):
        return j % 9 < 3 if t == 9 else j % t == 0

    def phi(n):
        return sum(a**i * b**(n-1-i) for i in range(n))

    d1, phi3, phi9 = a-b, a*a+a*b+b*b, a**6+a**3*b**3+b**6
    base = sum(unit) + sum(unit[i] for i in constant)
    origin = Fraction(base + sum(unit[i] for _, off in clocks.values() for i in off), d1)
    for t, (on, off) in clocks.items():
        amplitude = sum(unit[i] for i in on) - sum(unit[i] for i in off)
        if t == 9:
            origin += Fraction(amplitude * b**6, d1*phi9)
        else:
            origin += Fraction(amplitude * b**(t-1), a**t-b**t)
    x, d = origin.as_integer_ratio()
    assert (d1*phi(5)*phi(7)*phi9) % d == 0 and gcd(d, phi3) == 1
    assert d % (phi(5)*phi(7)*phi9 // gcd(phi(5)*phi(7)*phi9, 6**64)) == 0
    start = minimum = x
    blocks = 315
    for j in range(blocks):
        marked = places.copy()
        for i in constant:
            marked[i] += 1
        for t, (on, off) in clocks.items():
            for i in on:
                marked[i] += int(fires(t, j))
            for i in off:
                marked[i] += int(not fires(t, j))
        assert len(set(marked)) == k
        for e in range(s):
            assert bool(x & 1) == (e in marked)
            x = (3*x+d)//2 if x & 1 else x//2
            minimum = min(minimum, x)
            assert (x == start) == (j*s+e+1 == blocks*s)
    # A single firing phase on the nine-clock keeps Phi_3 in the denominator.
    single = origin - Fraction(unit[free[3]]*b**6 - unit[free[4]]*b**6, d1*phi9) + Fraction(
        (unit[free[3]]-unit[free[4]]) * b**8, a**9-b**9)
    assert single.denominator % phi3 == 0
    print("signed 3n+d control: primitive steps, reduced denominator bits, minimum numerator,",
          "Phi_3 absent:", blocks*s, d.bit_length(), minimum, gcd(d, phi3) == 1)


def attack_three():
    s, k = PULSE_S, PULSE_K
    pulse_control()
    primes = pulse_small_primes(PULSE_BOUND)
    print("primes below", PULSE_BOUND, "by order of 2^s/3^k:", dict(sorted(primes.items())))
    assert primes == {1: [23, 563, 1907, 18661], 5: [11], 7: [71, 11677, 184103039],
                      9: [181, 530533, 1848277, 99131509], 1009: [22993093], 1013: [2027],
                      1019: [2039, 38723, 613439]}
    marks, next_rank = pulse_schedule(primes)
    removed = pulse_audit(primes, marks)
    print("signed ranks in total, largest rank:", sum(len(a)+len(b) for a, b in marks.values()),
          next_rank-1)
    period = prod(PULSE_CLOCKS)
    assert period == 315*1009*1013*1019
    degrees = {5: 4, 7: 6, 9: 6, 1009: 1008, 1013: 1012, 1019: 1018}
    old = seven_nines._pulse_interval(315, (1, 1, 1), [22993093, 2027, 2039], True)
    lo, hi, percent = pulse_interval("record", degrees, [removed[t] for t in PULSE_CLOCKS], period)
    assert old[1] < 99999999*10**6 < percent[0] and hi < 61478161119239761
    # Symbolic optimum at this period: one index per exact prime power, plus D_1.
    optimum = 1 + 4 + 6 + 6 + 1008 + 1012 + 1018
    assert sum(degrees.values())+1 == optimum == 3055
    # Lean power comparison: d divides the product of the six clock determinants.
    assert sum(PULSE_CLOCKS) * 10**8 < period-1
    return marks


if __name__ == "__main__":
    attack_one()
    attack_two()
    attack_three()
