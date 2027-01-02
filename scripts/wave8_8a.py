#!/usr/bin/env python3
"""Exact replays for Wave 8A."""

# BEGIN GHOST
def prefix_replay(*, next_prefix=False):
    """Rebuild the packet proof with independently computed maximal dyadic valuations."""
    import re
    from pathlib import Path

    lean = (Path(__file__).resolve().parents[1] /
            "Collatz/Wave8/SixtyPlusCircuits.lean").read_text()
    memo = [(1, 53, 53)]
    rows = [(54, 1, 1, 54), (53, 2, 1, 70), (46, 3, 1, 89),
            (39, 4, 1, 109), (36, 5, 1, 130), (34, 6, 6, 150)]
    if next_prefix:
        rows.append((35, 7, 1, 1600))
    for bits, length, first, cap in rows:
        nodes = 0
        allowance = max(150, cap)

        def saved(n, top, cost):
            return ((n == 0 and top < 2**84 and cost <= allowance)
                    or (n == 2 and top < 2**49 and cost+61 <= allowance)
                    or any(n == m and top < 2**b and cost+k <= allowance for m, b, k in memo))

        def check(n, v, stride, e, cost):
            nonlocal nodes
            nodes += 1
            slots = 2**e
            d = stride if e else 0
            top = v+d*(slots-1)
            if saved(n, top, cost):
                return
            assert n > 0
            t = d & -d
            q = 0 if t == 0 or (v+1) % t else (
                -(v+1)//t * pow(d//t, -1, slots)) % slots
            largest = v+1+d*q
            K = (largest & -largest).bit_length()-1
            if saved(n-1, (3**K*(top+1)-1) >> (K+1), cost+K):
                return
            k = ((v+1) & -(v+1)).bit_length()-1
            peak = 3**k*((v+1) >> k)-1
            f = (peak & -peak).bit_length()-1
            period = 2**(1+k+f)
            if d % period == 0:
                check(n-1, peak >> f, 2*3**k*(d//period), e, cost+k)
            else:
                assert e > 0
                check(n, v, 2*d, e-1, cost)
                check(n, v+d, 2*d, e-1, cost)

        root, stride = 2**first-1, 2**first
        if length == 7:
            check(length, root, stride, bits-first, 0)
            print(f"Wave 9 replay: starts <2^{bits}, {length} circuits, "
                  f"odds ≤{cap}, endpoint <2^84: {nodes} nodes")
            continue
        level = set()
        pattern = (rf"^packet_cell prefix{length}c\d+ {length} "
                   r"(\d+) (\d+) (\d+) (\d+) \w+$")
        for v, d, e, cost in re.findall(pattern, lean, re.M):
            v, d, e, cost = map(int, (v, d, e, cost))
            assert (d << e) == 1 << bits and d % stride == 0 and cost == 150-cap
            assert v % stride == root and 0 <= v < d and (v, d) not in level
            level.add((v, d))
            check(length, v, d, e, cost)
        cells = len(level)
        assert cells > 0
        while len(level) > 1:
            v, d = max(level, key=lambda leaf: leaf[1])
            half = d//2
            base = v % half
            level.remove((base, d))
            level.remove((base+half, d))
            assert (base, half) not in level
            level.add((base, half))
        assert level == {(root, stride)}
        print(f"B={bits}, {length} circuits, first rise ≥{first}, "
              f"odds ≤{cap}, endpoint <2^84: {cells} packets, {nodes} nodes")
        if first == 1:
            memo.append((length, bits, cap))
        elif next_prefix:
            # Complete the 34-bit six-circuit row using the five-circuit row.
            assert (length, bits, first) == (6, 34, 6) and (5, 36, 130) in memo
            for k in range(1, first):
                assert (3**k * 2**bits - 1) // 2**(k+1) < 2**36 and k+130 <= cap
            memo.append((length, bits, cap))


def phase_replay():
    """Compute the 36-term reciprocal bound, including all 35 affine corrections."""
    from fractions import Fraction as Q

    from wave5_5a import log_interval

    def reciprocal_phase(d):
        n = 3**abs(d)
        p = 1 << (n.bit_length()-1)
        return Q(p, n) if d >= 0 else Q(n, 2*p)

    means = [sum(reciprocal_phase(j-i) for j in range(36))/36 for i in range(36)]
    C = max(means)
    assert means.index(C) == 11 and C == Q(1963999721309783479, 2665339502805909504)

    def coefficient(F):
        return C * (1 + Q(1, 3*F))**35 / (3*F)

    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    for s, k in ((75235, 47468), (125743, 79335)):
        low, high = s*lo2 - k*hi3, s*hi2 - k*lo3
        left, right = 1, 2**33
        while right-left > 1:
            mid = (right+left)//2
            if k*coefficient(mid) < low:
                right = mid
            else:
                left = mid
        assert k*coefficient(right) < low <= high < k*coefficient(left)
        print(f"36-phase floor crossing for {s}/{k}: F={right}")


def ghost_families():
    """Count the residue classes and check every retained signed cut modulo both primes."""
    from itertools import product

    from wave3_3b import Orbit
    from wave5_5a import affine
    from wave7_7a import ghost_exponents

    k, s = ghost_exponents()
    tail = 2*s - 3*k
    fixtures = [
        (19, 18, (True, False, True, False), 2, (1, 2, 1, 2)),
        (23, 11, (True, True, False, False), 1, (14, 1, 1, 39)),
    ]

    def compose_mod(maps, p):
        a, b = 1, 0
        for c, d in maps:
            a, b = c*a % p, (c*b + d) % p
        return a, b

    for p, period, edits, cut, witness in fixtures:
        r = pow(3, k, p) * pow(2, -s, p) % p
        h = pow(3 * pow(4, -1, p), tail, p)
        assert pow(r, period, p) == pow(h, period, p) == 1

        def arc(q, edit):
            a = pow(r, q, p)
            b = 1 + (5 + 2*edit*pow(9, -1, p))*a - 6*pow(h, q, p)
            return a, b % p

        tables = [[arc(q, edit) for q in range(period)] for edit in edits]
        hits = singular = 0
        for sizes in product(range(period), repeat=4):
            maps = [row[q] for row, q in zip(tables, sizes)]
            a, b = maps[cut]
            e, f = compose_mod(maps[cut+1:] + maps[:cut], p)
            D = (1-a*e) % p
            N = ((1-e)*b+(a-1)*f) % p
            singular += D == 0
            hits += D == 0 and 3*N % p != 0
            if sizes == tuple(q % period for q in witness):
                assert (D, N) == (0, 4)
                assert maps == [arc(q+period*(2**101+j), edit)
                                for j, (q, edit) in enumerate(zip(witness, edits))]
        print(f"mod {p}: {hits}/{period**4} classes rejected, {singular} singular")

    signed, anchored = 0, 0
    for seed, gaps in ((1, (1,)), (5, (1, 2)), (17, (1, 1, 1, 2, 1, 1, 4))):
        orbit, n = Orbit(list(gaps), c=-1), len(gaps)
        assert orbit.den == 1 and orbit.least == seed
        for start, anchor_gap in enumerate(gaps):
            x, u = orbit.at(start), orbit.at((start+1) % n)
            assert 2**anchor_gap * u == 3*x-1
            for i in range(start+1, start+n+1):
                for j in range(i+1, i+n+1):
                    v, w = orbit.at(i % n), orbit.at(j % n)
                    a, b = affine([gaps[h % n] for h in range(i, j)], -1)
                    e, f = affine([gaps[h % n] for h in range(j, i+n)], -1)
                    assert a*v+b == w and e*w+f == v
                    assert (3*w-1-4*u) - (3*v-1-4*u) == 3*(w-v)
                    for p, *_ in fixtures:
                        D, N = 1-a*e, (1-e)*b + (a-1)*f
                        # The denominators of these normalized arcs are powers of two.
                        assert D.denominator % p and N.denominator % p
                        assert D.numerator % p or 3*N.numerator % p == 0
                    signed += 1
                    anchored += anchor_gap == 2
    assert (signed, anchored) == (352, 53)
    print(f"{signed} signed triples retained at both primes, {anchored} with anchor gap two")

# END GHOST

# BEGIN ROTATION
def overlap_budget(length, bits):
    """Sum the one-, two- and three-circuit upper heights with upward rounding."""
    heights = []
    for _ in range(length):
        heights.append(bits)
        bits = 1584963 * bits // 1000000 + 1
        if len(heights) >= 2:
            bits = min(bits, 2448595 * heights[-2] // 1000000 + 10)
        if len(heights) >= 3:
            bits = min(bits, 3822049 * heights[-3] // 1000000 + 22)
    return sum(heights)


def rotation_rows():
    """T6 elementary seed, T8 rotation to a fixed bit cap, then a finite determinant."""
    from fractions import Fraction
    from math import gcd
    from wave5_5d import _circuit_log_bounds

    l2, h2 = _circuit_log_bounds(2, 480)
    l3, h3 = _circuit_log_bounds(3, 480)
    dlo, dhi = Fraction(1584962, 10**6), Fraction(1584963, 10**6)
    assert dlo < l3 / h2 <= h3 / l2 < dhi
    for power, slope, base in ((14, Fraction(921, 100), Fraction(1563503, 10**6)),
                               (9, Fraction(605, 100), Fraction(1552056, 10**6))):
        assert power+dhi-1 <= dlo*slope
        assert dhi**2 * (dhi-(dhi-1)/slope) < base**3
    slope = Fraction(921, 100)
    assert 174 <= 110*dlo
    assert (dhi+1)*(1+(dhi-1)*110/slope) < 21
    assert dhi*dhi-(dlo-1)/slope < Fraction(2448595, 10**6)
    assert dhi+(dhi-1)*110/slope < 9
    for m in (100, 150, 200, 300, 400, 500, 600):
        weight = -(-Fraction(65**m-41**m, 24*41**(m-1)) // 1)
        old_bits = 68
        while old_bits < (m*(weight*(old_bits+1))**48).bit_length():
            old_bits = (m*(weight*(old_bits+1))**48).bit_length()
        upper = old_bits * weight
        stages = []
        while True:
            bits = (m*upper**18-1).bit_length()
            value = overlap_budget(m, bits)+1
            stages.append((bits, value))
            if value >= upper:
                break
            upper = value
        x = l3 / h2
        p0, p1, q0, q1 = 0, 1, 1, 0
        while True:
            a = int(x)
            p0, p1, q0, q1 = p1, p0+a*p1, q1, q0+a*q1
            err = max(abs(p1*l2-q1*h3), abs(p1*h2-q1*l3))
            if upper <= q1 and 10*upper*err <= 1:
                break
            x = 1/(x-a)
        assert gcd(q1, p1) == 1
        refined_bits = (2*m*q1-1).bit_length()
        yield m, weight, old_bits, stages, p1, q1, refined_bits, overlap_budget(m, refined_bits)+1


def rotation():
    for m, _, _, stages, _, _, bits, final in rotation_rows():
        print(f"m={m}  T8 bits={stages[-1][0]}  T8 cap={stages[-1][1]}  "
              f"determinant bits={bits}  final cap={final}")


# END ROTATION

# BEGIN EXCLUSION
# (Incoming bits, strict two-rise cap, stride, outgoing bits).
LARGE_PAIRS = ((6143000, 7380001, 550000, 10461000),
               (10461000, 12730017, 1040000, 17909000),
               (17909000, 26400001, 4200000, 33354000))


def grouped_pair_replay(rows=LARGE_PAIRS):
    """Replay the dyadic modular and bit-window tests using the system GMP."""
    import ctypes as ct
    from ctypes.util import find_library

    class Integer(ct.Structure):
        _fields_ = [("alloc", ct.c_int), ("size", ct.c_int),  # pyward: ignore[PW008] -- ctypes.Structure requires class-level _fields_
                    ("limbs", ct.POINTER(ct.c_ulong))]

    lib = ct.CDLL(find_library("gmp"))
    def call(name, *args):
        op = getattr(lib, "__gmpz_" + name)
        return op(*(ct.byref(x) if isinstance(x, Integer) else ct.c_ulong(x) for x in args))

    def inverse_three(k, h):
        a, modulus, inv = Integer(), Integer(), Integer()
        for value in (a, modulus, inv):
            call("init", value)
        try:
            call("ui_pow_ui", a, 3, k)
            call("ui_pow_ui", modulus, 2, h)
            assert call("invert", inv, a, modulus)
            # GMP's positive limbs are stored from least to most significant.
            size = inv.size * ct.sizeof(ct.c_ulong)
            return int.from_bytes(ct.string_at(inv.limbs, size), "little")
        finally:
            for value in (a, modulus, inv):
                call("clear", value)

    for B, M, stride, H in rows:
        count = 0
        b, m = B+stride-1, M-stride+1
        for k in range(1, B+1, stride):
            if b+2*k < m:
                continue
            h = m-k
            u = inverse_three(k, h)
            w = b.bit_length()+3
            t = h-w
            assert (u & ((1<<t)-1)) >= 1<<(b-k)
            mask = (1<<h)-1
            live, word, needle = mask, u<<w, u>>t
            for j in range(w):
                matches = word >> j
                live &= matches if needle >> j & 1 else matches ^ mask
            assert live == 0
            count += 1
        J = M-1
        rem = 3**(J%1000)
        assert 3**1000 <= 2**1585
        assert 1585*(J//1000)+(rem-1).bit_length()+B <= J+H
        print(f"{B:,} bits, {count} modular groups, rise sum ≤ {J:,}, output {H:,} bits")


def closing_replay():
    """Check every quotient of a terminal fall in the 553-million-step band."""
    D, stride = 3**32768, 50000
    inverse = pow(2, -stride, D)
    residue = D-1
    threshold = 1 << (stride+49)
    for _ in range(11061):
        assert residue >= threshold
        residue = residue*inverse % D
    print("11,061 residue groups exclude arriving rises ≥ 32,768 at any endpoint below 2^49")


def exclusion_replay():
    from fractions import Fraction as Q
    from wave5_5a import log_interval

    l2, h2 = log_interval(2)
    l3, h3 = log_interval(3)
    M, F, T, U = 62, 1247401429, 2**36, 2**49
    assert Q(M-49,F)+Q(49,T) < Q(12,10**9)
    assert Q(M-54,F)+Q(54,T) < Q(87,10**10)
    assert Q(M-57,F)+Q(57,T) < Q(525,10**11)
    assert M*36+59*2500000 < 171928773
    assert M*49+55*3120000 < 171928773
    first = Q(2,F) + Q(4,T) + Q(56,U)
    assert first < Q(175,10**11) < 272500658*l2-171928773*h3
    print(f"m=62, initial mixed gap upper bound {float(first):.12g}")
    last = Q(5,T) + Q(57,U)
    assert last < 630138897*l2-397573379*h3
    print(f"m=62, final mixed gap upper bound {float(last):.12g}")
    for j in range(2, 6):
        cap = 57002450+overlap_budget(j,33354000)
        print(f"m={57+j}, five-circuit prefix and nine pair rows give K ≤ {cap:,}")
    assert 57002450+overlap_budget(2,33354000) < 171928773
    assert 57002450+overlap_budget(4,33354000) <= 353000000
    assert 57002450+overlap_budget(5,33354000) <= 553000000
    assert 353000000+32767 < 397573379
    assert 30602361+overlap_budget(10,17909000) < 6586818670
    assert 30602300+overlap_budget(15,17909000) < 10**12
    print("The 1,247,401,429 floor, high-valley counts and bounded arriving rise cross both directed gaps.")


def sixty_four_replay():
    from fractions import Fraction as Q
    from wave5_5a import log_interval

    F, R, T, U = 1342185472, 2**34, 2**36, 2**49
    for h, e, k, gap in ((49,219000,10781274,Q(12,10**9)),
                         (54,1000000,64497107,Q(87,10**10)),
                         (59,1750000,118212940,Q(525,10**11))):
        assert 64*36+(h-1)*e < k
        assert Q(64-h,F)+Q(h,T) < gap
    assert 64*34+61*2750000 < 171928773
    assert 64*36+60*2700000 < 171928773
    assert 64*49+55*3120000 < 171928773
    first = Q(2,F)+Q(1,R)+Q(5,T)+Q(56,U)
    assert first < Q(175,10**11)
    full = 100002450+overlap_budget(4,58509000)
    front = 100002450+overlap_budget(3,58509000)
    assert full == 618135191 and 3*full < 4*553000000
    assert front == 394510905 and front+32767 < 397573379
    assert front+32767 <= 36+62*6370000
    assert front-89+32767 <= 49+59*6690000
    assert 64*36+62*6370000 < 397573379
    assert 64*49+59*6690000 < 397573379
    assert full <= 36+61*10200000 and full-89 <= 49+58*11000000
    assert 3*(64*36+62*10200000) < 4*553000000
    assert 3*(64*49+59*11000000) < 4*553000000
    l2, _ = log_interval(2)
    _, h3 = log_interval(3)
    last = Q(1,R)+Q(3,T)+Q(60,U)
    assert last < 630138897*l2-397573379*h3
    k49 = 100002361+overlap_budget(8,58509000)
    assert k49 == 3711966725 and k49 < 6586818670
    print(f"m=64, mixed gaps {float(first):.12g} and {float(last):.12g}; "
          f"49-bit full budget {k49:,}")

# END EXCLUSION

# BEGIN SIXTY THREE
TENTH_PAIR = (33354000, 43000001, 4800000, 58509000)


def sixty_three_replay():
    from fractions import Fraction as Q
    from wave5_5a import log_interval

    F, T, U = 1247401429, 2**36, 2**49
    l2, _ = log_interval(2)
    _, h3 = log_interval(3)
    stages = ((49, 219000, 10781274, Q(12, 10**9)),
              (54, 1000000, 64497107, Q(87, 10**10)),
              (58, 1700000, 118212940, Q(525, 10**11)))
    for high, charge, minimum, gap in stages:
        assert 63*36+(high-1)*charge < minimum
        assert Q(63-high, F)+Q(high, T) < gap
    assert 57002450+overlap_budget(1, 33354000) <= 36+57*1700000
    assert 57002450+overlap_budget(2, 33354000) <= 36+58*2500000
    _, strict_cap, _, bits = TENTH_PAIR
    start = 57002450+strict_cap-1
    assert start+overlap_budget(1, bits) <= 36+59*2700000
    assert 63*36+60*2700000 < 171928773
    assert 63*49+55*3120000 < 171928773
    first = Q(2, F)+Q(5, T)+Q(56, U)
    assert first < Q(175, 10**11) < 272500658*l2-171928773*h3
    front, full = (start+overlap_budget(j, bits) for j in (3, 4))
    assert (front, full) == (394510905, 618135191)
    assert 13**4 < 2**15 and 3*full <= 4*553000000
    assert front+32767 < 397573379
    assert 63*49+56*5500000 < 397573379
    last = Q(6, T)+Q(57, U)
    assert last < 630138897*l2-397573379*h3
    assert 30602361+overlap_budget(11, 17909000) < 6586818670
    print(f"m=63, front {front:,}, full {full:,}, directed gaps {float(first):.12g}, {float(last):.12g}")

# END SIXTY THREE

# BEGIN DESCENT
from wave7_7a import INVERSE_ROWS

LOWER = 2**30
MODULUS = 3
DEPTH = 13
LANES = 10923
FUEL = 420
LIMIT = LOWER + MODULUS * (LANES << DEPTH)


def shortcut(y):
    return (3*y + 1 if y % 2 else y) // 2


def prune_kind(a, m, b, s):
    if b < a and s <= m:
        return "descent"
    if b % 3 == 2 and s % 3 == 0 and 2*b <= 3*a and 2*s <= 3*m:
        return "predecessor"
    if any(b % g == r and s % g == 0 and b << k <= g*a and s << k <= g*m
           for k, g, r, _ in INVERSE_ROWS):
        return "tabulated"
    return None


def children(a, m, b, s):
    for d in (0, 1):
        y = b + d*s
        yield a+d*m, 2*m, shortcut(y), s*(3 if y % 2 else 1)


def certificate_source():
    """Generate short closed leaves so the kernel can release each reduction."""
    declarations = []

    def branch(h, a, m, b, s):
        if prune_kind(a, m, b, s):
            return "C%"
        if h == DEPTH - 8:
            name = f"band_{a - LOWER}"
            declarations.append(
                f"private theorem {name} : scan₈ {LANES} {FUEL} {h} {a} {m} {b} {s} := C%")
            return name
        left, right = (branch(h-1, *row) for row in children(a, m, b, s))
        return f"(join₈ {left} {right})"

    roots = [branch(DEPTH, LOWER+r, MODULUS, LOWER+r, MODULUS) for r in range(MODULUS)]
    return "\n".join(declarations + ["", f"private theorem completeGrid : ∀ r : Fin {MODULUS},",
        f"    scan₈ {LANES} {FUEL} {DEPTH} (2^30+r.val) {MODULUS} (2^30+r.val) {MODULUS} := by",
        "  intro r", "  fin_cases r"] + [f"  · exact {root}" for root in roots]) + "\n"

def descent_replay():
    """Replay every pruning decision, packed update, and scalar eight-step tail."""
    from collections import Counter

    base = 2**54
    units = (base**LANES-1)//(base-1)
    indices = (LANES*base**LANES-base*units)//(base-1)
    cutoff = 2**28
    low = (cutoff-1)*units
    safe, half = (2**52-1)*units, (2**53-1)*units
    stats = Counter()
    jumps = []
    for r in range(256):
        z, g = r, 1
        for _ in range(8):
            g *= 3 if z%2 else 1
            z = shortcut(z)
        jumps.append((z, g))

    def tail(word):
        for _ in range(LANES):
            y, word = word & (base-1), word >> 54
            count = 0
            while y >= cutoff and count < 128:
                b, g = jumps[y%256]
                y = b + g*(y//256)
                count += 1
            assert y < cutoff
            stats["scalar jumps"] += count

    def walk(h, a, m, b, s):
        kind = prune_kind(a, m, b, s)
        if kind:
            stats[kind] += LANES << h
            return
        if h:
            for child in children(a, m, b, s):
                walk(h-1, *child)
            return
        assert b+LANES*s < base
        word = b*units + s*indices
        for t in range(FUEL+1):
            if t < FUEL and word & low == word:
                break
            if t == FUEL or word & safe != word:
                stats["scalar packets"] += 1
                tail(word)
                break
            odds = word & units
            word = ((word + 2*(word & ((base-1)*odds)) + odds) >> 1) & half
        stats["packed updates"] += t
        stats["longest packet"] = max(stats["longest packet"], t)
        stats["packets"] += 1

    for r in range(MODULUS):
        walk(DEPTH, LOWER+r, MODULUS, LOWER+r, MODULUS)
    assert sum(stats[k] for k in ("descent", "predecessor", "tabulated")) + LANES*stats["packets"] == LIMIT-LOWER
    print(f"raw grid [{LOWER}, {LIMIT})", dict(stats))


def check_grid_source():
    from pathlib import Path

    module = Path(__file__).resolve().parents[1] / "Collatz/Wave8/SixtyPlusCircuits.lean"
    grid = module.read_text().split("-- BEGIN GRID\n", 1)[1].split("-- END GRID", 1)[0]
    assert grid.strip() == certificate_source().strip()
    assert LIMIT == 1342185472
    print(f"generated grid matches Lean: {MODULUS} classes, {DEPTH} splits, {LANES} lanes")

# END DESCENT

if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", nargs="?", default="summary",
                        choices=("summary", "descent", "pairs", "closing", "prefix", "next-prefix", "all"))
    check = parser.parse_args().check
    if check in ("summary", "all"):
        check_grid_source()
        phase_replay()
        rotation()
        exclusion_replay()
        sixty_three_replay()
        sixty_four_replay()
        ghost_families()
    if check in ("pairs", "all"):
        grouped_pair_replay()
        grouped_pair_replay((TENTH_PAIR,))
    if check in ("closing", "all"):
        closing_replay()
    if check in ("prefix", "all"):
        prefix_replay()
    if check == "next-prefix":
        prefix_replay(next_prefix=True)
    if check in ("descent", "all"):
        descent_replay()
