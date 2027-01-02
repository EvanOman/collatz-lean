#!/usr/bin/env python3
"""Wave 9D exact replays: moment sweep to 2^26, 8192-bit linked-tile flights,
rational ghosts at four primes, overlap bases and iterated bank stalls.

Run with `python3 -B scripts/wave9_9d.py <command>`.  Every orbit, mass and
comparison is exact integer or rational arithmetic.  The `moments` command
compiles and runs the C helper `scripts/wave9_9d_moments.c` and checks it
against independent pure-Python computations.
"""

import argparse
from fractions import Fraction
from hashlib import sha256
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
FLOOR = 1 << 71


def shortcut(n):
    return (3*n + 1)//2 if n & 1 else n//2


# ---------------------------------------------------------------------------
# 1. Moments
# ---------------------------------------------------------------------------

def direct_sweep(cap):
    """Brute-force maximum of R_m(H) over 1<=H<=cap and all m, with Fractions."""
    states = list(range(cap + 1))
    counts = [0]*(cap + 1)
    best = (Fraction(1), 0, 1, 1)          # ratio, m, H, W; R_0(1) = 1
    entry = [0]*(cap + 1)
    m = 0
    root = 0 if cap <= 2 else None
    while True:
        m += 1
        mass = 0
        for n in range(1, cap + 1):
            x = states[n]
            if x & 1:
                counts[n] += 1
            x = shortcut(x)
            states[n] = x
            if x > 2:
                entry[n] = m + 1
            mass += 1 << counts[n]
            ratio = Fraction(mass << m, 3**m * n)
            if ratio > best[0]:
                best = (ratio, m, n, mass)
        if root is None and max(states[1:]) <= 2:
            root = m
        if root is not None and m > root:
            seed = min(n for n in range(1, cap + 1) if entry[n] == root) if root else 1
            return best, root, seed


def periodic_mass(m, h):
    """W_m(h) from one residue period: a full period of 2^m starts has mass 3^m."""
    full, rest = divmod(h, 1 << m)
    total = full * 3**m
    for n in range(1, rest + 1):
        x, odd = n, 0
        for _ in range(m):
            odd += x & 1
            x = shortcut(x)
        total += 1 << odd
    return total


def python_mass(m, h):
    """W_m(h) independently of the helper: a period count, then NumPy integer arrays if needed."""
    full, rest = divmod(h, 1 << m)
    if rest * m <= 4 * 10**8:
        return periodic_mass(m, h)
    try:
        import numpy as np
    except ImportError:
        return None
    hist = [0]*(m + 1)
    one = np.uint64(1)
    for lo in range(1, rest + 1, 1 << 20):
        x = np.arange(lo, min(lo + (1 << 20), rest + 1), dtype=np.uint64)
        odd = np.zeros(len(x), dtype=np.int64)
        for _ in range(m):
            assert int(x.max()) < 1 << 61          # 3x+1 stays inside 64 bits
            bit = x & one
            odd += bit.astype(np.int64)
            x = np.where(bit == one, (x + x + x + one) >> one, x >> one)
        for c, k in enumerate(np.bincount(odd, minlength=m + 1).tolist()):
            hist[c] += k
    return full * 3**m + sum(k << c for c, k in enumerate(hist))


def build_helper(workdir):
    exe = os.path.join(workdir, "wave9_9d_moments")
    subprocess.run(["gcc", "-O2", "-fopenmp", "-o", exe,
                    os.path.join(HERE, "wave9_9d_moments.c")], check=True)
    return exe


def run_helper(exe, *args):
    env = dict(os.environ, OMP_WAIT_POLICY="passive")
    env.setdefault("OMP_NUM_THREADS", "4")
    out = subprocess.run([exe, *map(str, args)], check=True, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout
    return [line.split() for line in out.splitlines()]


def parse_sweep(rows):
    bands = []
    for row in rows:
        if row[0] == "band":
            bands.append(dict(start=int(row[1]), end=int(row[2]), m=int(row[4]), H=int(row[6]),
                              W=int(row[8]), root=int(row[10]), seed=int(row[12])))
    return bands, rows[-1]


def moments(bits, outputs=None):
    with tempfile.TemporaryDirectory() as work:
        exe = build_helper(work)
        # Small caps: the helper against the brute-force Fraction sweep.
        for cap, width, sub in ((2, 1, 1), (17, 5, 2), (83, 13, 4), (257, 13, 4), (4096, 64, 8)):
            (ratio, m, h, w), root, seed = direct_sweep(cap)
            for skip in (0, 1):
                (band,), _ = parse_sweep(run_helper(exe, "sweep", cap, width, sub, skip))
                assert (band["m"], band["H"], band["W"], band["root"], band["seed"]) == \
                    (m, h, w, root, seed), (cap, band)
        cap = 1 << bits
        if outputs:
            first, second, third = (open(p).read().split("\n") for p in outputs)
            first, second, third = ([r.split() for r in t if r] for t in (first, second, third))
        else:
            first = run_helper(exe, "sweep", cap, 4096, 64, 0)
            second = run_helper(exe, "sweep", cap, 1024, 32, 1)
            third = run_helper(exe, "roots", cap)
        a, stats_a = parse_sweep(first)
        b, stats_b = parse_sweep(second)
        assert a == b, "the two sweeps disagree"
        roots = [(int(r[1]), int(r[2]), int(r[4]), int(r[6])) for r in third if r[0] == "band"]
        assert roots == [(x["start"], x["end"], x["root"], x["seed"]) for x in a]
        print("sweep statistics", " ".join(stats_a), "|", " ".join(stats_b))
        best = None
        for band in a:
            m, h, w = band["m"], band["H"], band["W"]
            check = python_mass(m, h)
            assert check is None or check == w
            direct = run_helper(exe, "mass", m, h)[0]
            assert int(direct[-1]) == w
            if check is None:
                print("  (NumPy absent: this band was rechecked by the helper's direct count only)")
            ratio = Fraction(w << m, 3**m * h)
            print("band", band["start"], band["end"], "m", m, "H", h, "W", w, "ratio", ratio,
                  "last_root", band["root"], "first_seed", band["seed"], flush=True)
            if best is None or ratio > best[0]:
                best = (ratio, m, h, w)
        print("all-band winner (ratio, m, H, W)", *best)
        assert best[1:] == (45, 83, 42060480512)
        assert best[0] == Fraction(1479871596569275068841984, 245207954643719196987369)


# ---------------------------------------------------------------------------
# 2. Linked tiles and flights
# ---------------------------------------------------------------------------

def tile_alphabet():
    from wave5_5c import B, M, tile_words
    entries = tile_words()
    assert B == 2**27 and M == 3**18
    return {r: (word, c) for r, word, c in entries}, [r for r, _, _ in entries]


B, M = 2**27, 3**18
LOWER = Fraction(4147566280, 253202761)
UPPER = Fraction(14836183480, 253202761)


def itinerary_seed(keys, alphabet):
    """Least nonnegative start whose successive 27-step sources have the given keys."""
    start = center = 0
    coefficient = period = 1
    for key in keys:
        digit = (key - center) * pow(coefficient, -1, B) % B
        start += period * digit
        center, remainder = divmod(M*(center + coefficient*digit) + alphabet[key][1], B)
        assert remainder == 0
        period *= B
        coefficient *= M
    return start


def greedy_seed(bits, first_rank, alphabet):
    """Least base-2^27 lift at each tile, with one branch at the first tile."""
    n = end = 0
    scale = period = 1
    depth = 0
    while True:
        inverse = pow(scale, -1, B)
        options = sorted(((r - end)*inverse % B, c) for r, (_, c) in alphabet.items())
        digit, c = options[first_rank if depth == 0 else 0]
        candidate = n + period*digit
        if candidate >= 1 << bits:
            assert depth and all(n + period*d >= 1 << bits for d, _ in options)
            return n, depth
        end, rem = divmod(M*(end + scale*digit) + c, B)
        assert rem == 0
        n, period, scale, depth = candidate, period*B, scale*M, depth + 1


def crt_seed(bits, keys, alphabet, initial_odds, past_length, variant):
    """An odd run, then a prescribed tile itinerary, with a prescribed Syracuse past."""
    depth = len(keys)
    first_tile = itinerary_seed(keys, alphabet)
    tile_period = B**depth
    # From n = 2^L u - 1, L odd shortcuts lead to 3^L u - 1.
    u = (first_tile + 1) * pow(3, -initial_odds, tile_period) % tile_period
    dyadic_period = tile_period << initial_odds
    dyadic_seed = ((u << initial_odds) - 1) % dyadic_period
    three = 3**past_length
    exponents = [1 + int((j + variant) % 5 == 0) for j in range(past_length)]
    past_residue = 0
    for e in exponents:
        past_residue = (3*past_residue + 1) * pow(2, -e, three) % three
    seed = dyadic_seed + dyadic_period * (
        (past_residue - dyadic_seed) * pow(dyadic_period, -1, three) % three)
    period = three * dyadic_period
    low = 1 << (bits - 1)
    assert period <= low
    seed += ((low - seed + period - 1)//period) * period
    assert low <= seed < 2*low
    x = seed
    for e in reversed(exponents):
        x, rem = divmod((x << e) - 1, 3)
        assert rem == 0 and x > 0 and x & 1
    for e in exponents:
        x, rem = divmod(3*x + 1, 1 << e)
        assert rem == 0 and x & 1
    assert x == seed
    for _ in range(initial_odds):
        assert x & 1
        x = shortcut(x)
    assert x % tile_period == first_tile
    return seed, x


def linked_depth(x, alphabet, prescribed=()):
    """Replay parity, the affine identity, the five trits and the nested real windows."""
    rate = Fraction(M, B)
    interval = (x + LOWER, x + UPPER)
    depth = 0
    scale = Fraction(1)
    while x % B in alphabet:
        key = x % B
        if depth < len(prescribed):
            assert key == prescribed[depth]
        word, c = alphabet[key]
        before = x
        for digit in word:
            assert int(digit) == x % 2
            x = shortcut(x)
        assert len(word) == 27 and word.count("1") == 18
        assert B*x == M*before + c and (B*x - c) % 243 == 0
        depth += 1
        scale *= rate
        window = ((x + LOWER)/scale, (x + UPPER)/scale)
        assert interval[0] <= window[0] <= window[1] <= interval[1]
        interval = window
        if depth > 1024:
            raise ArithmeticError("tile exit horizon exceeded")
    assert depth >= len(prescribed)
    return depth


def raw_flight(seed):
    """Glide, first passage below 2^71 and first hit of one on the raw clock."""
    glide = crossing = None
    x = peak = seed
    peak_time = 0
    for raw in range(400001):
        if glide is None and x < seed:
            glide = raw
        if crossing is None and x < FLOOR:
            crossing = (raw, x)
        if x == 1:
            return glide, crossing[0], crossing[1], raw, peak, peak_time
        if x & 1:
            x = 3*x + 1
            if x > peak:
                peak, peak_time = x, raw + 1
        else:
            x >>= 1
    raise ArithmeticError("unfinished raw orbit")


def odd_core_flight(seed):
    """The same first passages from odd-to-odd jumps (an independent stepping rule)."""
    x, raw = seed, 0
    crossing = None

    def halve(x, raw, crossing):
        twos = (x & -x).bit_length() - 1
        if crossing is None:
            if x < FLOOR:
                crossing = (raw, x)
            elif (x >> twos) < FLOOR:
                # the least j with x / 2^j < 2^71
                j = x.bit_length() - 71
                while (x >> j) >= FLOOR:
                    j += 1
                while j > 0 and (x >> (j - 1)) < FLOOR:
                    j -= 1
                crossing = (raw + j, x >> j)
        return x >> twos, raw + twos, crossing

    x, raw, crossing = halve(x, raw, crossing)
    while x != 1:
        x, raw = 3*x + 1, raw + 1
        x, raw, crossing = halve(x, raw, crossing)
    if crossing is None:
        crossing = (raw, 1)
    return crossing[0], crossing[1], raw


def lcg_keys(keys, depth, variant):
    state = variant + 1
    path = []
    for _ in range(depth):
        state = (1664525*state + 1013904223) % 2**32
        path.append(keys[state % len(keys)])
    return path


def escape(bits=8192, all_seeds=False, lean=False):
    alphabet, keys = tile_alphabet()
    flights = []

    def record(family, variant, initial_odds, seed, tile_start, prescribed):
        assert 0 < seed < 1 << bits
        depth = linked_depth(tile_start, alphabet, prescribed)
        glide, floor_time, landing, one, peak, peak_time = raw_flight(seed)
        assert (floor_time, landing, one) == odd_core_flight(seed)
        flights.append(dict(family=family, variant=variant, odds=initial_odds, seed=seed,
                            tile_start=tile_start, depth=depth, glide=glide, floor=floor_time,
                            landing=landing, one=one, peak=peak, peak_time=peak_time))

    # Family G: greedy least lifts, linked from the very first shortcut.
    for rank in (0, 1, 2, 3, 7, 15, 31, 63):
        seed, depth = greedy_seed(bits, rank, alphabet)
        record("greedy", rank, 0, seed, seed, [])
        assert flights[-1]["depth"] == depth
    # Family P: one tile repeated, the dyadic shadow of the negative rational -c/(M-B).
    repeat = (bits - 1)//27
    by_offset = sorted(keys, key=lambda r: alphabet[r][1])
    for index in (0, 1, len(keys)//3, len(keys)//2, 2*len(keys)//3, len(keys) - 2, len(keys) - 1):
        key = by_offset[index]
        seed = itinerary_seed([key]*repeat, alphabet)
        c = alphabet[key][1]
        assert (seed*(M - B) + c) % B**repeat == 0
        record("periodic", index, 0, seed, seed, [key]*repeat)
    # Family C: an odd run, a pseudo-random legal itinerary and a ternary past.
    # (odd run, prescribed tiles, ternary predecessors); each row fits below 2^8191.
    configs = [(64, 299, 20), (380, 287, 24), (2080, 224, 30), (2720, 201, 20), (2777, 200, 8)]
    assert bits == 8192
    for initial_odds, depth, past in configs:
        for variant in range(32):
            path = lcg_keys(keys, depth, variant)
            seed, tile_start = crt_seed(bits, path, alphabet, initial_odds, past, variant)
            record("crt", variant, initial_odds, seed, tile_start, path)
    assert len({f["seed"] for f in flights}) == len(flights)
    if all_seeds:
        for f in flights:
            print("family variant odds depth glide floor landing one peak_time seed",
                  f["family"], f["variant"], f["odds"], f["depth"], f["glide"], f["floor"],
                  f["landing"], f["one"], f["peak_time"], f["seed"])
    groups = {}
    for f in flights:
        groups.setdefault((f["family"], f["odds"]), []).append(f)
    for (family, odds), group in groups.items():
        print("family odds count min/max(depth, glide, floor, one)", family, odds, len(group),
              *[(min(f[k] for f in group), max(f[k] for f in group))
                for k in ("depth", "glide", "floor", "one")])
    print("starts", len(flights), "minimum linked depth", min(f["depth"] for f in flights),
          "all return to one:", all(f["one"] > 0 for f in flights))
    winners = {}
    for name in ("depth", "glide", "floor", "one"):
        f = max(flights, key=lambda f: (f[name], f["floor"]))
        winners[name] = f
        seed = f["seed"]
        digest = sha256(seed.to_bytes((seed.bit_length() + 7)//8, "big")).hexdigest()
        print("winner", name, "family", f["family"], "variant", f["variant"], "odds", f["odds"],
              "depth", f["depth"], "glide", f["glide"], "floor", f["floor"], "landing",
              f["landing"], "one", f["one"], "bits", seed.bit_length(), "sha256", digest)
    f = max(flights, key=lambda f: Fraction(f["peak"], f["seed"]))
    exponent = f["peak"].bit_length() - f["seed"].bit_length()
    exponent -= int(f["peak"] < (f["seed"] << exponent))
    print("winner peak family", f["family"], "variant", f["variant"], "odds", f["odds"],
          "peak_time", f["peak_time"], "floor_log2(peak/seed)", exponent)
    if lean:
        f = winners["one"]
        seed, odds = f["seed"], f["odds"]
        assert (seed + 1) % (1 << odds) == 0
        lift = ((seed + 1) >> odds) - 1
        print("lean odds", odds, "depth", f["depth"], "floor", f["floor"], "landing",
              f["landing"], "one", f["one"])
        print("lean liftIndex", lift)
        x = seed
        marks = []
        for raw in range(f["floor"] + 1):
            if raw % 15000 == 0 or raw == f["floor"]:
                marks.append((raw, x))
            x = 3*x + 1 if x & 1 else x >> 1
        for raw, value in marks:
            print("lean mark", raw, value)
    return flights


# ---------------------------------------------------------------------------
# 3. Rational ghosts and the moving detecting prime
# ---------------------------------------------------------------------------

GHOST8_K = 1679197375015203809383671105181226286109973630925593948958278644511892431814244194985650574284220958418312203051410413536632246933688350594164433413325467862620676996710096533651919179030003012424000705526489181797381315275031390794774950531
GHOST8_S = 2661464870708498534603373253776923764375997231532634924027555773668230426888852462524308470137441225833585933823065632042640066829027479374839218451534654257617007589700595238255733308701373180828505245994823078921565919524037065905413337009
PRIMES_5_43 = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


def atanh_bounds(q, precision):
    """Integers lo <= 2^precision * atanh(1/q) <= hi."""
    total = terms = n = 0
    power = (1 << precision)//q
    while power:
        total += power//(2*n + 1)
        terms += 1
        power //= q*q
        n += 1
    return total, total + 2*terms + 2


def log_bounds(precision=4000):
    lo3, hi3 = atanh_bounds(3, precision)      # log 2 = 2 atanh(1/3)
    lo5, hi5 = atanh_bounds(5, precision)      # log(3/2) = 2 atanh(1/5)
    return (2*lo3, 2*hi3), (2*lo3 + 2*lo5, 2*hi3 + 2*hi5)


def convergents(log2, log3):
    lo, hi = Fraction(log3[0], log2[1]), Fraction(log3[1], log2[0])
    p0, q0, p1, q1 = 1, 0, None, None
    out = []
    while True:
        a = lo.numerator//lo.denominator
        if a != hi.numerator//hi.denominator:
            return out
        p0, q0, p1, q1 = (a, 1, 1, 0) if p1 is None else (a*p0 + p1, a*q0 + q1, p0, q0)
        out.append((q0, p0))                    # (K, S) with S/K near log2(3)
        lo, hi = lo - a, hi - a
        if lo == 0 or hi == 0:
            return out
        lo, hi = 1/hi, 1/lo


def ghost_numbers(K, S, p):
    """Residues of the denominator 2^S-3^K and of the numerator of the edited word."""
    L = 2*S - 3*K
    D = (pow(2, S, p) - pow(3, K, p)) % p
    N = (pow(2, S, p) + 47*pow(3, K - 2, p) - 6*pow(3, L, p)*pow(2, S - 2*L, p)) % p
    return D, N


def small_ghost_check():
    """The closed form N/D against a literal gap word, on small exponents."""
    for K, S in ((17, 27), (29, 46), (41, 65)):
        L, A = 2*S - 3*K, 2*K - S
        word = [2, 1] + [1, 2]*(A - 1) + [2]*L
        assert len(word) == K and sum(word) == S
        a, b = Fraction(1), Fraction(0)
        for d in word:
            a, b = 3*a/2**d, (3*b + 1)/2**d
        x = b/(1 - a)
        y = x
        for d in word:
            y = (3*y + 1)/2**d
        assert y == x
        assert x == Fraction(2**S + 47*3**(K - 2) - 6*3**L*2**(S - 2*L), 2**S - 3**K)
        # integer lifts within one of every phase that carry the residues modulo 11 exist
        # at every cut only for an integral cycle
        D = x.denominator
        if D % 11:
            ok, y = True, x
            for d in word + [word[0]]:
                near = [z for z in (y.numerator//y.denominator, -(-y.numerator//y.denominator))
                        if (z*y.denominator - y.numerator) % 11 == 0 and abs(z - y) < 1]
                ok = ok and bool(near)
                y = (3*y + 1)/2**d
            assert ok == (D == 1)


def ghost():
    small_ghost_check()
    log2, log3 = log_bounds()
    conv = convergents(log2, log3)
    scale = 1 << (4000 - 800)

    def gap(K, S):
        return S*log2[0] - K*log3[1], S*log2[1] - K*log3[0]

    index = conv.index((GHOST8_K, GHOST8_S))
    lo, hi = gap(GHOST8_K, GHOST8_S)
    assert 0 < lo and hi < scale
    print("Wave 8D ghost: convergent index", index, "2^800*gap in",
          (float(Fraction(lo, scale)), float(Fraction(hi, scale))))
    print("  2^S-3^K modulo primes 5..43:",
          [(p, ghost_numbers(GHOST8_K, GHOST8_S, p)[0]) for p in PRIMES_5_43])
    found = None
    tested = units = 0
    for i, (K1, S1) in enumerate(conv):
        if not 795 <= K1.bit_length() <= 830:
            continue
        pairs = [(j*K1, j*S1, (i, j)) for j in range(1, 13)]
        for i2 in range(i + 1, min(i + 4, len(conv))):
            K2, S2 = conv[i2]
            pairs += [(j*K1 + j2*K2, j*S1 + j2*S2, (i, j, i2, j2))
                      for j in range(1, 6) for j2 in range(1, 6)]
        for K, S, tag in pairs:
            tested += 1
            lo, hi = gap(K, S)
            if not (0 < lo and hi < scale and 2*S > 3*K and 2*K - S > 1):
                continue
            if any(ghost_numbers(K, S, p)[0] == 0 for p in PRIMES_5_43[:9]):
                continue
            units += 1
            detect = [q for q in range(37, 3000) if all(q % r for r in range(2, int(q**0.5) + 1))
                      and ghost_numbers(K, S, q)[0] == 0 and ghost_numbers(K, S, q)[1] != 0]
            if detect and (found is None or (K.bit_length(), detect[0]) < found[0]):
                found = ((K.bit_length(), detect[0]), K, S, tag, detect, (lo, hi))
    _, K, S, tag, detect, (lo, hi) = found
    L = 2*S - 3*K
    print("candidates tested", tested, "with unit denominator at all primes 5..31:", units)
    print("new ghost: combination", tag, "bits", K.bit_length(), "detecting primes below 3000", detect)
    print("  K =", K)
    print("  S =", S)
    print("  2^800*gap in", (float(Fraction(lo, scale)), float(Fraction(hi, scale))))
    table = [(p, *ghost_numbers(K, S, p)) for p in PRIMES_5_43 + (47,)]
    print("  (prime, denominator, numerator) residues:", table)
    assert all(d for _, d, _ in table[:-1]) and table[-1][1] == 0 and table[-1][2] != 0
    M = 1
    for p in PRIMES_5_43:
        M *= p
    r3, r2, r3l, r4 = pow(3, K, M), pow(2, S, M), pow(3, L, M), pow(4, L, M)
    den = (9*r2*r4 - 9*r3*r4) % M
    print("  M =", M, "residues (3^K, 2^S, 3^L, 4^L) =", (r3, r2, r3l, r4),
          "inverse of the cleared denominator", pow(den, -1, M), "inverse of two", pow(2, -1, M))
    print("  residues modulo 47:", (pow(3, K, 47), pow(2, S, 47), pow(3, L, 47), pow(4, L, 47)))
    # Interior cuts on the four primes of the mission, with the gap-two anchor.
    m = 19*23*29*31
    D, N = ghost_numbers(K, S, m)
    x = N*pow(D, -1, m) % m
    half = pow(2, -1, m)
    u = (3*x + 1)*half**2 % m
    v, rows = u, []
    for d in (1, 1, 2):
        v = (3*v + 1)*half**d % m
        rows.append((v, (3*v + 1 - 4*u) % m))
    print("  modulo 19*23*29*31 =", m, ": entry", x, "anchor", u, "(endpoint, displacement):", rows)
    print("  displacement residues per prime:",
          [[(p, r % p) for p in (19, 23, 29, 31)] for _, r in rows])


# ---------------------------------------------------------------------------
# 4. Overlap bases for any number of circuits
# ---------------------------------------------------------------------------

def overlap(max_circuits=14):
    from decimal import Decimal, getcontext
    from itertools import product
    getcontext().prec = 40
    for label, delta in (("lower", Fraction(1584962, 10**6)), ("upper", Fraction(1584963, 10**6))):
        for J in (14, 9):
            a = delta*J/(J + delta - 1)          # paying circuit
            b = delta - (delta - 1)/J            # circuit after a large following cofactor
            sustained = delta*a
            assert b*b <= sustained and sustained >= delta
            # the extremal scalar chain satisfies the loss inequality and every window
            theta = delta/(J + delta - 1)
            H = [Fraction(1)]
            for i in range(40):
                H.append(H[-1]*(delta if i % 2 == 0 else a))
            c = [0 if i % 2 == 0 else theta*H[i] for i in range(41)]
            k = [H[i] - c[i] for i in range(41)]
            for i in range(40):
                assert H[i+1] + (delta - 1)*c[i] <= delta*H[i]
                assert delta*k[i] + c[i] <= J*max(1, c[i], c[i+1]) and k[i] >= 0
            assert all(H[2*n] == sustained**n for n in range(21))
            rows = []
            for r in range(2, max_circuits + 1):
                best = 0
                for alternatives in product((0, 1), repeat=r - 1):
                    rates = [delta]*r
                    for i, branch in enumerate(alternatives):
                        rates[i + branch] = min(rates[i + branch], (a, b)[branch])
                    value = 1
                    for rate in rates:
                        value *= rate
                    best = max(best, value)
                closed = delta*sustained**((r - 1)//2) if r % 2 else delta*b*sustained**(r//2 - 1)
                assert best == closed
                root = (Decimal(best.numerator)/Decimal(best.denominator)) ** (Decimal(1)/Decimal(r))
                rows.append((r, str(root)[:10]))
            limit = (Decimal(sustained.numerator)/Decimal(sustained.denominator)).sqrt()
            print(f"delta {label} J={J}: r-circuit bases", rows, "sustained limit", str(limit)[:10])


# ---------------------------------------------------------------------------
# 5. Iterated banks on the toy system
# ---------------------------------------------------------------------------

def banks(cutoffs=(1000, 10000, 100000)):
    def toy(n):
        return (n + 7*(n % 2))//2

    for X in cutoffs:
        total = sum(Fraction(1, n) for n in range(1, X + 1))
        bad = sum(Fraction(1, n) for n in range(1, X + 1) if n % 7 not in (1, 2, 4))
        # stage j: bank {1}, clock j.  A start survives while it has not been seen at one.
        state = {n: n for n in range(1, X + 1)}
        alive = set(state)
        shares = {}
        stage = 0
        product_q = Fraction(1)
        mass = total
        while True:
            hit = {n for n in alive if state[n] == 1}
            alive -= hit
            new_mass = sum(Fraction(1, n) for n in alive)
            product_q *= new_mass/mass
            mass = new_mass
            stage += 1
            shares[stage] = mass/total
            if not hit and stage > X.bit_length() + 4:
                break
            for n in alive:
                state[n] = toy(state[n])
        assert mass == bad and product_q == bad/total
        assert all(n % 7 not in (1, 2, 4) for n in alive)
        picks = [j for j in (1, 2, 4, 8, 16, stage) if j <= stage]
        print("X", X, "stages to stall", stage, "survivor share by stage",
              [(j, round(float(shares[j]), 6)) for j in picks],
              "bad share", round(float(bad/total), 6), "4/7 =", round(4/7, 6),
              "sum of stage contractions", round(float(sum(1 - shares[j]/(shares[j-1] if j > 1 else 1)
                                                         for j in shares)), 6),
              "log(total/bad)", round(__import__("math").log(float(total/bad)), 6))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    sweep = sub.add_parser("moments")
    sweep.add_argument("--bits", type=int, choices=range(22, 27), default=26)
    sweep.add_argument("--outputs", nargs=3, metavar=("SWEEP_A", "SWEEP_B", "ROOTS"),
                       help="reuse saved helper outputs instead of recomputing the long sweeps")
    hunt = sub.add_parser("escape")
    hunt.add_argument("--all-seeds", action="store_true")
    hunt.add_argument("--lean", action="store_true", help="print the data used by the Lean certificate")
    sub.add_parser("ghost")
    sub.add_parser("overlap")
    sub.add_parser("banks")
    args = p.parse_args()
    sys.path.insert(0, HERE)  # pyward: ignore[PW049] -- standalone script imports sibling scripts
    if args.command == "moments":
        moments(args.bits, args.outputs)
    elif args.command == "escape":
        escape(8192, args.all_seeds, args.lean)
    elif args.command == "ghost":
        ghost()
    elif args.command == "overlap":
        overlap()
    elif args.command == "banks":
        banks()


if __name__ == "__main__":
    main()
