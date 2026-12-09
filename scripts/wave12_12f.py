#!/usr/bin/env python3
"""Wave 12F: exact 2-adic shadow tracking, multi-stage shadow chaining, extreme-glide forcing.

Everything is exact arbitrary-precision `int` arithmetic (no floats, no fixed-width ints on
orbit states or congruences).  Logarithms are reported in *millibits* computed exactly:
    mbits(a, b) = floor(1000 * log2(a / b)) = bit_length(a**1000 // b**1000) - 1   (a >= b).

Maps:  T(n) = n/2 (n even), (3n+d)/2 (n odd)  on all of Z   (Lean: `Tz d`, `T1` on N).
One T-step on an odd state is two steps of the frozen `Collatz.step`; the frozen orbit's peak
is exactly twice the T-orbit peak (+1000 millibits).

Sections
  A. self-tests replaying every Lean theorem of Collatz/Wave12/ShadowTrackingAndDivergence.lean
  B. multi-stage chain construction (Hensel/CRT) and per-chain verification
  C. candidate families from 2^71 to 2^1024, every orbit replayed below 2^71 and down to 1
  D. Mersenne cores 2^L - 1 for every L in [71, 1024], and their coalescence census
  E. luck-versus-search-bits experiment (random lifts and Mersenne + searched high bits)
  F. glide-record shadows and the shadow-then-collapse family
  G. coalescence among all logged candidates (identical first values below 2^71)

Usage:  python3 scripts/wave12_12f.py [--quick]
RAM: under 100 MiB (one orbit state at a time; the exact millibit logs take 1000th powers).
Runtime: about 5 minutes (`--quick`: about 10 seconds).
"""
import argparse
import random
import sys
from collections import defaultdict
from fractions import Fraction

FLOOR = 1 << 71          # Barina's verified bound: every start below 2^71 reaches 1
SEED = 120612


# ----------------------------------------------------------------------------------------
# exact primitives
# ----------------------------------------------------------------------------------------
def T(n, d=1):
    """Shortcut map on Z (Python // is floor division, as Lean's Int `/` for divisor 2)."""
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def iterate(n, t, d=1):
    for _ in range(t):
        n = T(n, d)
    return n


def odd_count(n, t, d=1):
    k = 0
    for _ in range(t):
        k += n & 1
        n = T(n, d)
    return k


def word(n, t, d=1):
    w = []
    for _ in range(t):
        w.append(n & 1)
        n = T(n, d)
    return w


def mbits(a, b):
    """floor(1000*log2(a/b)) for integers a >= b >= 1, exactly."""
    assert a >= b >= 1
    return ((a ** 1000) // (b ** 1000)).bit_length() - 1


def fmt_mb(x):
    """millibits -> 'bits.mmm' string, integer arithmetic only."""
    s = '-' if x < 0 else ''
    x = abs(x)
    return f"{s}{x // 1000}.{x % 1000:03d}"


def ratio_milli(a, b):
    """floor(1000*a/b) as 'x.xxx' string (exact rational, integer arithmetic)."""
    q = (1000 * a) // b
    return f"{q // 1000}.{q % 1000:03d}"


# ----------------------------------------------------------------------------------------
# multi-stage shadow chaining (Lean: multi_stage_shadow_chain)
# ----------------------------------------------------------------------------------------
def chain_len(stages):
    return sum(L for _, L in stages)


def chain_odd(stages, d=1):
    return sum(odd_count(r, L, d) for r, L in stages)


def chain_class(stages, d=1):
    """Canonical realizer c in [0, 2^B) of the chain; realizers are exactly c + 2^B Z.

    Backward Hensel/CRT recursion, identical to the Lean proof: if c' realises the tail modulo
    2^B', then n = r + 2^L m realises (r, L) :: tail iff  T^L r + 3^K m == c' (mod 2^B'),
    and 3^K is a unit modulo 2^B'.
    """
    c, B = 0, 0
    for r, L in reversed(stages):
        K = odd_count(r, L, d)
        rL = iterate(r, L, d)
        mod = 1 << B
        m0 = ((c - rL) * pow(3 ** K, -1, mod)) % mod if B else 0
        c = (r + (m0 << L)) % (1 << (L + B))
        B += L
    return c, B


def is_chain(stages, n, d=1):
    for r, L in stages:
        if (n - r) % (1 << L) != 0:
            return False
        n = iterate(n, L, d)
    return True


def realizer_above_floor(stages, d=1):
    c, B = chain_class(stages, d)
    n = c
    while n < FLOOR:
        n += 1 << B
    return n, c, B


def verify_chain(stages, n, d=1):
    """Replays every claim of the Lean chain theorems on one realizer n >= 0."""
    c, B = chain_class(stages, d)
    K = chain_odd(stages, d)
    assert 0 <= c < (1 << B) and (n - c) % (1 << B) == 0
    assert is_chain(stages, n, d)
    target_word = [b for r, L in stages for b in word(r, L, d)]
    assert word(n, B, d) == target_word and sum(target_word) == K   # chain_oddCount
    nB = iterate(n, B, d)
    for m in (1, 2, -3, 12345):                                      # chain_growth_exact
        assert iterate(n + (m << B), B, d) == nB + 3 ** K * m
    if d == 1 and n >= 0:
        assert 3 ** K * n <= (1 << B) * nB                           # chain_gain_lower
        assert (1 << K) * (nB + 1) <= 3 ** K * (n + 1)               # chain_gain_upper
        x, kpre = n, 0
        for r, L in stages:                                          # chain_stage_cost
            if r < 0:
                assert (1 << (L + kpre)) <= 3 ** kpre * (n - r)
            kpre += odd_count(r, L, d)
            x = iterate(x, L, d)
        if K == B:                                                   # chain_all_odd_is_mersenne
            assert (n + 1) % (1 << B) == 0
    return c, B, K, nB


# ----------------------------------------------------------------------------------------
# exact orbit replay
# ----------------------------------------------------------------------------------------
def replay(n0):
    """Full replay of the 3n+1 shortcut orbit of n0 down to 1.

    Returns dict with exact: peak value and step, glide (first t with n_t < n0), first step
    and value below 2^71, total T-steps and odd steps to reach 1.
    """
    assert n0 >= 1
    n, t, odd = n0, 0, 0
    peak, peak_t = n0, 0
    glide = None
    below_t, below_v = (0, n0) if n0 < FLOOR else (None, None)
    while n != 1:
        if n & 1:
            n = (3 * n + 1) >> 1
            odd += 1
            if n > peak:
                peak, peak_t = n, t + 1
        else:
            n >>= 1
        t += 1
        if glide is None and n < n0:
            glide = t
        if below_t is None and n < FLOOR:
            below_t, below_v = t, n
    return dict(n0=n0, bits=n0.bit_length(), peak=peak, peak_t=peak_t, glide=glide,
                below_t=below_t, below_v=below_v, steps=t, odd=odd)


CANDIDATES = 0
CROSSINGS = defaultdict(list)     # first value below 2^71 -> [(label, B, step)]


def full(n0):
    """Complete replay (below 2^71 and down to 1) of a search sample; counted, not logged."""
    global CANDIDATES
    r = replay(n0)
    CANDIDATES += 1
    assert r['below_t'] is not None and r['below_v'] < FLOOR and r['glide'] is not None
    return r


def report(label, n0, B=None, log=True, extra=''):
    """Replay n0 completely and print one exact log line."""
    r = full(n0)
    if r['below_t'] > 0:
        CROSSINGS[r['below_v']].append((label, B, r['below_t']))
    gain = mbits(r['peak'], n0)
    r['gain_mb'] = gain
    if log:
        print(f"  {label:<34s} bits={r['bits']:>4d} peak_gain={fmt_mb(gain):>9s}b"
              f" (gain/bits={ratio_milli(gain, 1000 * r['bits'])}) peak@{r['peak_t']:<5d}"
              f" glide={r['glide']:<6d} (glide/bits={ratio_milli(r['glide'], r['bits'])})"
              f" <2^71@{r['below_t']:<6d} val={r['below_v']}"
              f" reach1@{r['steps']} (odd={r['odd']}, frozen-steps={r['steps'] + r['odd']})"
              f"{extra}")
    return r


# ----------------------------------------------------------------------------------------
# A. self-tests = replays of the Lean theorems
# ----------------------------------------------------------------------------------------
NEG17_CYCLE = [-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34]
NEG5_CYCLE = [-5, -7, -10]


def self_tests(quick):
    rng = random.Random(SEED)
    print("A. self-tests (exact replays of the Lean theorems)")
    # periodic points and odd counts
    assert T(-1) == -1 and iterate(-5, 3) == -5 and iterate(-17, 11) == -17
    assert odd_count(-5, 3) == 2 and odd_count(-17, 11) == 7
    assert [iterate(-17, i) for i in range(11)] == NEG17_CYCLE
    # rational cycles as integer cycles of 3n+q (Wave 10A scaling law)
    for a, q, S in ((19, 5, 5), (23, 5, 5), (187, 5, 27), (211, 13, 8)):
        assert iterate(a, S, q) == a, (a, q)
    # shadow_tracking_exact / partial / parity / oddCount_shadow, all signs, several d
    trials = 300 if quick else 3000
    for _ in range(trials):
        d = rng.choice([1, -1, 5, 7, 13, -3, 2, 0])      # the difference law needs no parity
        r = rng.randint(-10 ** 9, 10 ** 9)
        m = rng.randint(-10 ** 12, 10 ** 12)
        L = rng.randint(0, 80)
        n = r + (m << L)
        K = odd_count(r, L, d)
        assert iterate(n, L, d) == iterate(r, L, d) + 3 ** K * m
        assert odd_count(n, L, d) == K and word(n, L, d) == word(r, L, d)
        j = rng.randint(0, L)
        assert iterate(n, j, d) == iterate(r, j, d) + 3 ** odd_count(r, j, d) * (m << (L - j))
        # shadow_escape_exact: parity differs exactly at v2(n - r)
        if m != 0:
            v = L + ((m & -m).bit_length() - 1)
            assert word(n, v, d) == word(r, v, d)
            assert iterate(n, v, d) % 2 != iterate(r, v, d) % 2
            assert (1 << v) <= abs(n - r)                 # shadow_horizon
    # closed forms at escape
    for L in range(0, 40):
        for m in (1, 3, -2, 77):
            assert iterate((m << L) - 1, L) == 3 ** L * m - 1
    for j in range(0, 12):
        for m in (1, 3, -2, 77):
            assert iterate((m << (3 * j)) - 5, 3 * j) == 9 ** j * m - 5
            assert iterate((m << (11 * j)) - 17, 11 * j) == 2187 ** j * m - 17
    # rational_shadow_tracking: q*n == a (mod 2^L)
    for a, q in ((19, 5), (23, 5), (187, 5), (211, 13), (-17, 1), (-1, 7)):
        for L in (5, 17, 40):
            n = (a * pow(q, -1, 1 << L)) % (1 << L) + (rng.randint(1, 99) << L)
            lhs = q * iterate(n, L, 1)
            rhs = iterate(a, L, q) + 3 ** odd_count(a, L, q) * ((q * n - a) >> L)
            assert lhs == rhs
    # speed limits, all-odd <=> Mersenne class, Mersenne dominance (exhaustive, small B)
    Bmax = 10 if quick else 13
    for B in range(1, Bmax + 1):
        mers = [iterate((1 << B) - 1, t) for t in range(B + 1)]
        for n in range(0, 1 << B):
            x, K = n, 0
            for t in range(B + 1):
                assert x <= mers[t]                                    # mersenne_dominates
                assert (1 << K) * (x + 1) <= 3 ** K * (n + 1)          # growth_upper
                assert 3 ** K * n <= (1 << t) * x                      # growth_lower
                assert (K == t) == ((n + 1) % (1 << t) == 0)           # all_odd_iff_mersenne
                K += x & 1
                x = T(x)
    # Terras bijection / uniqueness of the chain class (exhaustive, small chains)
    for d in (1, -1, 5):
        for L in range(0, 9 if quick else 11):
            seen = {tuple(word(n, L, d)) for n in range(1 << L)}
            assert len(seen) == 1 << L                                 # terras_bijection
    targets = [-1, 0, 1, 2] + NEG5_CYCLE + NEG17_CYCLE + [27, 703, -3]
    for _ in range(40 if quick else 200):
        d = rng.choice([1, 1, 1, -1, 5])
        stages = []
        while chain_len(stages) < 10:
            stages.append((rng.choice(targets), rng.randint(0, 5)))
        c, B = chain_class(stages, d)
        hits = [n for n in range(0, 1 << B) if is_chain(stages, n, d)]
        assert hits == [c], (stages, hits, c)                          # exactly one class
        verify_chain(stages, c + (rng.randint(0, 5) << B), d)
        # chain_free_continuation: any residue a mod 2^N after the chain
        a, N = rng.randint(-50, 50), rng.randint(1, 6)
        c2, B2 = chain_class(stages + [(a, N)], d)
        assert is_chain(stages, c2, d) and (iterate(c2, B, d) - a) % (1 << N) == 0
    # shadow_then_collapse: n = 2^(L+1) m - 1, m = (2^(3^L)+1)/3^(L+1)
    for L in range(0, 5 if quick else 7):
        num = (1 << 3 ** L) + 1
        assert num % 3 ** (L + 1) == 0                                 # LTE lemma
        n = (num // 3 ** (L + 1) << (L + 1)) - 1
        assert iterate(n, L + 1) == 1 << 3 ** L
        assert iterate(n, L + 1 + 3 ** L) == 1
    # mersenne_71_excursion / mersenne_1024_excursion numerics
    assert (1 << 41) * ((1 << 71) - 1) <= 3 ** 71 - 1 < (1 << 42) * ((1 << 71) - 1)
    assert (1 << 599) * ((1 << 1024) - 1) <= 3 ** 1024 - 1 < (1 << 600) * ((1 << 1024) - 1)
    print("   all Lean-theorem replays passed")


# ----------------------------------------------------------------------------------------
# C. candidate families
# ----------------------------------------------------------------------------------------
def split(B, parts):
    base = B // parts
    out = [base] * parts
    out[0] += B - base * parts
    return out


def families(B, rng):
    """Deterministic designed chains with total designed length B."""
    fam = []
    fam.append(("mersenne (-1)^B", [(-1, B)]))
    fam.append(("single -5 shadow", [(-5, B)]))
    fam.append(("single -17 shadow", [(-17, B)]))
    a, b = split(B, 2)
    fam.append(("chain -1 | -5", [(-1, a), (-5, b)]))
    fam.append(("chain -5 | -1", [(-5, a), (-1, b)]))
    fam.append(("chain -1 | -17", [(-1, a), (-17, b)]))
    fam.append(("chain -17 | -1", [(-17, a), (-1, b)]))
    a, b, c = split(B, 3)
    fam.append(("chain -1 | -5 | -17", [(-1, a), (-5, b), (-17, c)]))
    fam.append(("chain -17 | -5 | -1", [(-17, a), (-5, b), (-1, c)]))
    # Mersenne blocks separated by one forced halving: word (1^7 0)^J
    st, rem = [], B
    while rem > 0:
        l = min(7, rem)
        st.append((-1, l))
        rem -= l
        if rem > 0:
            st.append((0, 1))
            rem -= 1
    fam.append(("gap chain (1^7 0)*", st))
    # re-landing: -1 shadow, e forced halvings, -1 shadow again
    a, b = split(B - 2, 2)
    fam.append(("re-land -1 | 00 | -1", [(-1, a), (0, 2), (-1, b)]))
    # shadow of the trivial cycle and of forced descent, for contrast
    a, b = split(B, 2)
    fam.append(("chain -1 | trivial cycle 1", [(-1, a), (1, b)]))
    fam.append(("chain -1 | halvings 0", [(-1, a), (0, b)]))
    # random mixed chains over the three negative cycles (all rotations)
    pool = [-1] + NEG5_CYCLE + NEG17_CYCLE
    for i in range(3):
        st, rem = [], B
        while rem > 0:
            l = min(rem, rng.randint(1, max(2, B // 6)))
            st.append((rng.choice(pool), l))
            rem -= l
        fam.append((f"random mixed chain #{i}", st))
    return fam


def run_families(budgets, rng, quick):
    print("\nC. designed chains: exact replays (peak gain in bits of the T-orbit; "
          "frozen-map peak = +1 bit)")
    best = {}
    for B in budgets:
        print(f" budget B = {B} designed steps (realizer class mod 2^{B})")
        for name, stages in families(B, rng):
            assert chain_len(stages) == B
            n0, c, _ = realizer_above_floor(stages)
            _, _, K, nB = verify_chain(stages, n0)
            # designed gain 3^K / 2^B in millibits (may be negative)
            p3, p2 = 3 ** K, 1 << B
            dg = mbits(p3, p2) if p3 >= p2 else -mbits(p2, p3) - 1
            r = report(name, n0, B, extra=f" | K={K} designed_gain={fmt_mb(dg)}b"
                       f" lifted={'yes' if n0 != c else 'no'}")
            best[(B, name)] = r
        # random 2-adic lifts: random B-bit odd integers (top bit set)
        ns = 32 if quick else (256 if B <= 256 else 96)
        gains, glides, delays = [], [], []
        for _ in range(ns):
            n0 = rng.getrandbits(B) | (1 << (B - 1)) | 1
            r = report("random", n0, B, log=False)
            gains.append(r['gain_mb'])
            glides.append(r['glide'])
            delays.append(r['steps'])
        gains.sort()
        glides.sort()
        delays.sort()
        print(f"  {'random B-bit lifts':<34s} samples={ns} peak_gain: max={fmt_mb(gains[-1])}b"
              f" median={fmt_mb(gains[ns // 2])}b | glide: max={glides[-1]}"
              f" median={glides[ns // 2]} | reach1: max={delays[-1]} median={delays[ns // 2]}"
              f" min={delays[0]} (all {ns} replayed below 2^71 and to 1)")
    return best


# ----------------------------------------------------------------------------------------
# D. every Mersenne core 2^L - 1, L = 71..1024
# ----------------------------------------------------------------------------------------
def mersenne_sweep(lo, hi):
    print(f"\nD. Mersenne cores 2^L - 1 for every L in [{lo}, {hi}] (each replayed to 1)")
    rows = []
    for L in range(lo, hi + 1):
        n0 = (1 << L) - 1
        r = report("mersenne", n0, L, log=False)
        assert iterate(n0, L) == 3 ** L - 1                       # shadow_growth_at_escape
        luck = r['gain_mb'] - mbits(3 ** L - 1, n0)               # post-escape extra peak
        rows.append((L, r, luck))

    def show(tag, row):
        L, r, luck = row
        print(f"  {tag:<28s} L={L:<5d} peak_gain={fmt_mb(r['gain_mb'])}b"
              f" (gain/L={ratio_milli(r['gain_mb'], 1000 * L)}, post-escape luck"
              f" {fmt_mb(luck)}b) peak@{r['peak_t']} glide={r['glide']}"
              f" (glide/L={ratio_milli(r['glide'], L)}) <2^71@{r['below_t']}"
              f" val={r['below_v']} reach1@{r['steps']}"
              f" (reach1/L={ratio_milli(r['steps'], L)})")

    show("max gain/L", max(rows, key=lambda x: Fraction(x[1]['gain_mb'], x[0])))
    show("min gain/L", min(rows, key=lambda x: Fraction(x[1]['gain_mb'], x[0])))
    show("max post-escape luck", max(rows, key=lambda x: x[2]))
    show("max glide/L", max(rows, key=lambda x: Fraction(x[1]['glide'], x[0])))
    show("min glide/L", min(rows, key=lambda x: Fraction(x[1]['glide'], x[0])))
    show("max reach1/L", max(rows, key=lambda x: Fraction(x[1]['steps'], x[0])))
    show("min reach1/L", min(rows, key=lambda x: Fraction(x[1]['steps'], x[0])))
    for L in (71, 128, 256, 512, 1024):
        if lo <= L <= hi:
            show(f"L = {L}", rows[L - lo])
    n = len(rows)
    sg = sum(r['gain_mb'] for _, r, _ in rows)
    sL = sum(L for L, _, _ in rows)
    print(f"  aggregate over {n} cores: sum(peak_gain)/sum(L) = {ratio_milli(sg, 1000 * sL)}"
          f" bits/bit (deterministic part log2(3/2) = 0.584962...);"
          f" sum(glide)/sum(L) = {ratio_milli(sum(r['glide'] for _, r, _ in rows), sL)};"
          f" sum(reach1)/sum(L) = {ratio_milli(sum(r['steps'] for _, r, _ in rows), sL)};"
          f" cores with zero post-escape luck: {sum(1 for _, _, l in rows if l == 0)}")
    return rows


def cross_floor(n):
    """First value below 2^71 and its step."""
    t = 0
    while n >= FLOOR:
        n = n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
        t += 1
    return n, t


def coalescence_census(rows, rng):
    """Mersenne cores are not independent: count distinct first values below 2^71."""
    print("\nD2. coalescence census of the Mersenne cores (first value below 2^71)")
    classes = defaultdict(list)
    for L, r, _ in rows:
        if L >= 72:
            classes[r['below_v']].append((L, r['below_t']))
    n = sum(len(v) for v in classes.values())
    sizes = sorted((len(v) for v in classes.values()), reverse=True)
    const = sum(1 for v in classes.values() if len({t - L for L, t in v}) == 1)
    print(f"   {n} cores (L = 72..{rows[-1][0]}) pass through only {len(classes)} distinct"
          f" values below 2^71; class sizes (largest first): {sizes}")
    print(f"   classes in which (crossing step - L) is constant, i.e. the cores merge with"
          f" step offset equal to the difference of their L: {const} of {len(classes)}")
    big = max(classes.values(), key=len)
    print(f"   largest class: L in {[L for L, _ in big]}")
    # Lean: mersenne_odd_merge -- odd L and L+1 merge two steps after escape
    odd = 0
    for L in range(71, rows[-1][0], 2):
        a = iterate(3 ** L - 1, 2)                 # T^(L+2)(2^L - 1)
        b = iterate(3 ** (L + 1) - 1, 2)           # T^(L+3)(2^(L+1) - 1)
        assert a == b == (3 ** (L + 1) - 1) // 4
        odd += 1
    print(f"   exact merge T^(L+2)(2^L-1) = T^(L+3)(2^(L+1)-1) = (3^(L+1)-1)/4 verified for"
          f" all {odd} odd L (Lean: mersenne_odd_merge)")
    # controls
    ctl_m, ctl_r = set(), set()
    lo, hi = 72, rows[-1][0]
    for L in range(lo, hi + 1):
        m = rng.getrandbits(16) | (1 << 15) | 1
        ctl_m.add(cross_floor((m << L) - 1)[0])
        ctl_r.add(cross_floor(rng.getrandbits(L) | (1 << (L - 1)) | 1)[0])
    print(f"   control, 2^L m - 1 with a random odd 16-bit cofactor m per L: {len(ctl_m)}"
          f" distinct values of {hi - lo + 1}")
    print(f"   control, random odd L-bit starts: {len(ctl_r)} distinct values of"
          f" {hi - lo + 1}")


# ----------------------------------------------------------------------------------------
# E. luck versus search bits
# ----------------------------------------------------------------------------------------
def luck_experiment(B, kmax, rng):
    """Best peak gain among 2^k random B-bit starts, k = 0..kmax (one nested sample)."""
    print(f"\nE1. luck vs search effort, random {B}-bit odd starts"
          f" (best peak gain among the first 2^k samples)")
    best_gain_frac = None            # (peak, n0) compared exactly by cross-multiplication
    best_glide = 0
    out = []
    N = 1 << kmax
    nxt, k = 1, 0
    for i in range(1, N + 1):
        n0 = rng.getrandbits(B) | (1 << (B - 1)) | 1
        r = full(n0)
        peak, gl = r['peak'], r['glide']
        if best_gain_frac is None or peak * best_gain_frac[1] > best_gain_frac[0] * n0:
            best_gain_frac = (peak, n0)
        best_glide = max(best_glide, gl)
        if i == nxt:
            out.append((k, mbits(*best_gain_frac), best_glide))
            nxt <<= 1
            k += 1
    for k, g, gl in out:
        print(f"   k={k:<2d} samples=2^{k:<2d} best_peak_gain={fmt_mb(g):>8s}b"
              f"  best_glide={gl}")
    r = report("E1 best-gain winner", best_gain_frac[1], B)
    print(f"   all {N} samples were replayed below 2^71 and down to 1")
    return out, r


def hybrid_search(B, s, samples, rng):
    """Mersenne core with searched high bits: n = 2^(B-s) m - 1, m odd with s bits."""
    L = B - s
    best_peak, best_glide = None, None
    for _ in range(samples):
        m = rng.getrandbits(s) | (1 << (s - 1)) | 1
        n0 = (m << L) - 1
        r = full(n0)
        peak, gl = r['peak'], r['glide']
        if best_peak is None or peak * best_peak[1] > best_peak[0] * n0:
            best_peak = (peak, n0, m)
        if best_glide is None or gl > best_glide[0]:
            best_glide = (gl, n0, m)
    rp = report(f"hybrid B={B} s={s} best peak", best_peak[1], B,
                extra=f" | m={best_peak[2]} samples={samples}")
    rg = report(f"hybrid B={B} s={s} best glide", best_glide[1], B,
                extra=f" | m={best_glide[2]} samples={samples}")
    return rp, rg


# ----------------------------------------------------------------------------------------
# F. glide-record shadows and shadow-then-collapse
# ----------------------------------------------------------------------------------------
GLIDE_RECORDS = [27, 703, 10087, 35655, 270271, 362343, 381727, 626331, 1027431, 1126015,
                 8088063, 13421671, 20638335, 26716671, 56924955, 63728127, 217740015,
                 1200991791, 1827397567, 2788008987, 12235060455]


def glide_record_shadows(rng):
    print("\nF1. shadows of small glide records g: n = g + 2^L m with L = glide(g) "
          "(guaranteed glide L at a cost of L designed bits; compare Mersenne 2^L - 1)")
    for g in GLIDE_RECORDS:
        rg = replay(g)
        peak, gl = rg['peak'], rg['glide']
        L = max(gl, 72)
        m = rng.getrandbits(8) | 1
        n0 = g + (m << L)
        assert word(n0, L) == word(g, L)
        K = odd_count(g, L)
        assert iterate(n0, L) == iterate(g, L) + 3 ** K * m           # shadow_tracking_exact
        r = report(f"shadow of {g}", n0, L,
                   extra=f" | g: glide={gl} own_peak_gain={fmt_mb(mbits(peak, g))}b"
                         f" K={K} L={L}")
        assert r['glide'] >= gl
        rm = replay((1 << L) - 1)
        print(f"      same-cost Mersenne 2^{L}-1: peak_gain="
              f"{fmt_mb(mbits(rm['peak'], (1 << L) - 1))}b glide={rm['glide']}")


def collapse_family(quick):
    print("\nF2. shadow-then-collapse: n = 2^(L+1) m - 1 with 3^(L+1) m = 2^(3^L) + 1")
    global CANDIDATES
    # L = 0 gives m = 1, n0 = 1: the trivial cycle 1 -> 2 -> 1 itself.
    assert ((1 << 1) + 1) // 3 == 1 and iterate(1, 2) == 1
    for L in range(1, 6 if quick else 8):
        m = ((1 << 3 ** L) + 1) // 3 ** (L + 1)
        n0 = (m << (L + 1)) - 1
        r = replay(n0)
        CANDIDATES += 1
        assert r['peak'] == 1 << 3 ** L and r['peak_t'] == L + 1
        assert r['steps'] == L + 1 + 3 ** L
        bt = r['below_t']
        print(f"   L+1={L + 1}: bits(n0)={r['bits']} peak=2^{3 ** L} at step {r['peak_t']},"
              f" peak_gain={fmt_mb(mbits(r['peak'], n0))}b, <2^71@{bt}"
              f" val={r['below_v']}, reach1@{r['steps']} (exactly L+1+3^L)")


# ----------------------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--quick', action='store_true')
    args = ap.parse_args()
    quick = args.quick
    rng = random.Random(SEED)

    self_tests(quick)

    print("\nB. chain mechanics on a worked example (stages (-1,24), (-5,24), (-17,24))")
    stages = [(-1, 24), (-5, 24), (-17, 24)]
    c, B = chain_class(stages)
    _, _, K, cB = verify_chain(stages, c)
    print(f"   canonical realizer c = {c} (< 2^{B}), designed odd steps K = {K}")
    print(f"   T^{B}(c) = {cB};  every realizer c + 2^{B} m lands on T^{B}(c) + 3^{K} m")
    x = c
    for r_, L_ in stages:
        v = x - r_
        v2 = (v & -v).bit_length() - 1
        print(f"   stage target {r_:>4d}, L={L_}: state = {x}, v2(state - target) = {v2}"
              f" (>= {L_})")
        x = iterate(x, L_)
    n0, _, _ = realizer_above_floor(stages)
    report("worked example (lifted above 2^71)", n0, B)

    budgets = [72, 128, 256] if quick else [72, 96, 128, 192, 256, 384, 512, 768, 1024]
    run_families(budgets, rng, quick)

    rows = mersenne_sweep(71, 200 if quick else 1024)
    coalescence_census(rows, rng)

    luck_experiment(128, 8 if quick else 14, rng)
    print("\nE2. Mersenne core + searched high bits: n = 2^(B-s) m - 1 "
          "(s searched bits, deterministic part (B-s) log2(3/2))")
    for B, s, samples in ([(128, 16, 256)] if quick else
                          [(128, 16, 4096), (128, 32, 4096), (256, 16, 4096),
                           (256, 32, 4096), (512, 16, 1024), (512, 32, 1024),
                           (1024, 16, 512), (1024, 32, 512)]):
        hybrid_search(B, s, samples, rng)
        rm = replay((1 << B) - 1)
        print(f"      pure Mersenne 2^{B}-1: peak_gain="
              f"{fmt_mb(mbits(rm['peak'], (1 << B) - 1))}b glide={rm['glide']}"
              f" (all {samples} samples replayed below 2^71 and to 1)")

    glide_record_shadows(rng)
    collapse_family(quick)

    print("\nG. coalescence among logged candidates (same first value below 2^71)")
    groups = [(v, sorted(set((lab, B) for lab, B, _ in g))) for v, g in CROSSINGS.items()]
    groups = [(v, g) for v, g in groups if len(g) >= 2]
    distinct_starts = sum(len(g) for g in CROSSINGS.values())
    print(f"   {distinct_starts} replays above the floor pass through {len(CROSSINGS)} distinct"
          f" crossing values; {len(groups)} values are shared by two or more different starts")
    shown = 0
    for v, g in sorted(groups, key=lambda x: -len(x[1])):
        mixed = len({lab for lab, _ in g}) >= 2
        if mixed and shown < 12:
            print(f"   val={v}: " + "; ".join(f"{lab} [B={B}]" for lab, B in g[:8])
                  + (" ..." if len(g) > 8 else ""))
            shown += 1

    print(f"\nfully replayed starts (logged individually or as search/aggregate samples; every"
          f" one crossed below 2^71 and reached 1): {CANDIDATES}")
    print("OK")


if __name__ == '__main__':
    sys.exit(main())
