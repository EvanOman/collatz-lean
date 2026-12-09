#!/usr/bin/env python3
"""Wave 13F: horizon-to-base-6 carry coupling, two-zone steering, base-6 odd-digit wavefronts,
coalescence-evasion census, and exact Barina-2^71 / return-to-1 replays.

Everything is exact arbitrary-precision `int` arithmetic: no floats anywhere, no fixed-width
ints.  Logarithms are reported in millibits, floor(1000*log2(a/b)), computed exactly (a
128-bit interval enclosure decides the floor; when it cannot, the full 1000th powers are
used).

Maps:  Tg(p, c):  n -> n/2 (n even),  p*floor(n/2) + c (n odd).
       (3, 2) is the Collatz shortcut map T, (3, 1) is (3n-1)/2, (5, 3) is (5n+1)/2.
One T-step on an odd state is two steps of the frozen `Collatz.step`; a replay that reaches 1
after t shortcut steps with K odd steps reaches 1 after t + K frozen steps.

Sections
  A. self-tests replaying the theorems of Collatz/Wave13/CarryAutomatonAndDriftForcing.lean
  B. base-6 odd-digit starts: the exact Mersenne-tail tree, density sweep, periodic blocks
     as rational shadows, family table
  C. two-zone designs (shadow | steering residue | base-6 prefix) and the budget-law census
  D. carry renewal by search: Mersenne core + searched multiplier, odd-digit versus random
  E. coalescence-evasion census (cluster counts at the 2^71 floor) for swept families, and
     the prefix-length threshold for merging into the Mersenne clusters
  F. record table; every logged start is re-verified by a naive replay and a frozen-map replay

Every start that is replayed (logged or bulk) is run in exact arithmetic to its first value
below 2^71 and on to 1.  Logged starts print the crossing step and value; bulk samples are
summarised by count and a SHA-256 over (start, crossing step, crossing value, steps to 1),
and `--dump FILE` writes one line per bulk sample.

Usage:  python3 scripts/wave13_13f.py [--quick] [--dump FILE]
RAM: under 300 MiB.  Runtime: a few minutes (`--quick`: well under a minute).
"""
import argparse
import hashlib
import random
import sys

FLOOR = 1 << 71          # Barina: every start below 2^71 reaches 1
SEED = 131306
JK = 16                  # jump-table width for the verified tail
SM = 18                  # small-start table: steps to 1 for n < 2^SM
STEP_CAP = 10 ** 7       # no replay below comes near this; exceeding it raises

# ----------------------------------------------------------------------------------------
# exact primitives
# ----------------------------------------------------------------------------------------
POW3 = [1]


def pow3(j):
    while len(POW3) <= j:
        POW3.append(POW3[-1] * 3)
    return POW3[j]


def Tg(n, p=3, c=2):
    return n >> 1 if n & 1 == 0 else p * (n >> 1) + c


def iterate(n, t, p=3, c=2):
    for _ in range(t):
        n = Tg(n, p, c)
    return n


def odd_count(n, t, p=3, c=2):
    k = 0
    for _ in range(t):
        k += n & 1
        n = Tg(n, p, c)
    return k


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def _mb_small(a, b):
    """floor(1000*log2(a/b)) for positive ints, exactly (use on moderate sizes)."""
    if a >= b:
        return ((a ** 1000) // (b ** 1000)).bit_length() - 1
    q, r = divmod(b ** 1000, a ** 1000)
    fl = q.bit_length() - 1
    exact = (r == 0 and q & (q - 1) == 0)
    return -fl if exact else -(fl + 1)


def mbits(a, b=1):
    """floor(1000*log2(a/b)) for positive ints, exactly."""
    la, lb = a.bit_length(), b.bit_length()
    if la <= 160 and lb <= 160:
        return _mb_small(a, b)
    sa = max(la - 128, 0)
    sb = max(lb - 128, 0)
    alo = a >> sa
    ahi = alo + (1 if sa else 0)
    blo = b >> sb
    bhi = blo + (1 if sb else 0)
    lo = _mb_small(alo, bhi)
    hi = _mb_small(ahi, blo)
    if lo == hi:
        return lo + 1000 * (sa - sb)
    return _mb_small(a, b)


def fmt_mb(x):
    s = '-' if x < 0 else ''
    x = abs(x)
    return f"{s}{x // 1000}.{x % 1000:03d}"


def ratio_milli(a, b):
    """floor(1000*a/b) printed as x.xxx (exact integer arithmetic)."""
    q = (1000 * a) // b
    return f"{q // 1000}.{q % 1000:03d}"


def digits6(n):
    d = []
    while n:
        n, r = divmod(n, 6)
        d.append(r)
    return d


def from_digits6(d):
    n = 0
    for x in reversed(d):
        n = 6 * n + x
    return n


def show_int(n):
    s = str(n)
    if len(s) <= 60:
        return s
    h = hashlib.sha256(s.encode()).hexdigest()[:16]
    return f"{s[:18]}...{s[-18:]} ({len(s)} digits, sha256 {h})"


# ----------------------------------------------------------------------------------------
# tables for the verified tail
# ----------------------------------------------------------------------------------------
JT, JP, JC = [], [], []
S1, K1 = [], []
SMALL = 1 << SM
JMASK = (1 << JK) - 1


def build_tables():
    pow3(JK)
    for r in range(1 << JK):
        n, k = r, 0
        for _ in range(JK):
            if n & 1:
                n = (3 * n + 1) >> 1
                k += 1
            else:
                n >>= 1
        JT.append(n)
        JP.append(POW3[k])
        JC.append(k)
    S1.extend([0] * SMALL)
    K1.extend([0] * SMALL)
    top = 0
    for n in range(2, SMALL):
        m, t, k = n, 0, 0
        while m >= n:
            if m & 1:
                m = (3 * m + 1) >> 1
                k += 1
                if m > top:
                    top = m
            else:
                m >>= 1
            t += 1
        S1[n] = t + S1[m]
        K1[n] = k + K1[m]
    # no start below 2^SM ever climbs to the floor, so peaks above the floor are never
    # missed by the table lookup
    assert top < FLOOR, top
    return top


def first_below(n, v, bound):
    """smallest i in [1, v] with (n >> i) < bound, given n >= bound > (n >> v)."""
    i = n.bit_length() - bound.bit_length()
    if i < 1:
        i = 1
    while i > 1 and (n >> (i - 1)) < bound:
        i -= 1
    while (n >> i) >= bound:
        i += 1
    assert 1 <= i <= v
    return i


def replay(n0):
    """Exact replay of the shortcut orbit of n0 >= 2^71.

    Returns (glide, peak, peak_t, cross_t, cross_v, one_t, K):
      glide    first t with T^t(n0) < n0
      peak     max_t T^t(n0), attained first at peak_t
      cross_t  first t with T^t(n0) < 2^71, cross_v that value
      one_t    first t with T^t(n0) = 1,  K the number of odd steps among them
    Odd and even runs are taken in one exact step each (Lean: `streak_value`); once the orbit
    is below both n0 and 2^71, 16-step table jumps (Lean: `shadow`) are used when no
    intermediate value can exceed the recorded peak, and the last stretch below 2^18 is a
    table lookup."""
    assert n0 >= FLOOR
    n, t, K = n0, 0, 0
    peak, peak_t = n0, 0
    glide = cross_t = -1
    cross_v = 0
    p3j = POW3[JK]
    while n >= SMALL:
        if glide >= 0 and cross_t >= 0 and (n * p3j) >> JK < peak:
            r = n & JMASK
            n = JP[r] * (n >> JK) + JT[r]
            K += JC[r]
            t += JK
        elif n & 1:
            m = n + 1
            j = (m & -m).bit_length() - 1
            n = (m >> j) * pow3(j) - 1
            t += j
            K += j
            if n > peak:
                peak, peak_t = n, t
        else:
            v = (n & -n).bit_length() - 1
            e = n >> v
            if glide < 0 and e < n0:
                glide = t + first_below(n, v, n0)
            if cross_t < 0 and e < FLOOR:
                i = first_below(n, v, FLOOR)
                cross_t, cross_v = t + i, n >> i
            n = e
            t += v
        if t > STEP_CAP:
            raise RuntimeError(f"step cap exceeded: possible non-terminating orbit {n0}")
    assert n >= 1 and glide >= 0 and cross_t >= 0
    return glide, peak, peak_t, cross_t, cross_v, t + S1[n], K + K1[n]


def replay_naive(n0):
    """Step-by-step replay, no tables, no run compression (independent check)."""
    n, t, K = n0, 0, 0
    peak, peak_t = n0, 0
    glide = cross_t = -1
    cross_v = 0
    if n0 < FLOOR:
        cross_t, cross_v = 0, n0
    while n != 1:
        if n & 1:
            n = (3 * n + 1) >> 1
            K += 1
        else:
            n >>= 1
        t += 1
        if n > peak:
            peak, peak_t = n, t
        if glide < 0 and n < n0:
            glide = t
        if cross_t < 0 and n < FLOOR:
            cross_t, cross_v = t, n
        if t > STEP_CAP:
            raise RuntimeError(f"step cap exceeded: possible non-terminating orbit {n0}")
    return glide, peak, peak_t, cross_t, cross_v, t, K


def replay_frozen(n0):
    """The frozen map of Collatz/Statement.lean: (steps to 1, first step below 2^71, value)."""
    n, k = n0, 0
    cross_k, cross_v = -1, 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        k += 1
        if cross_k < 0 and n < FLOOR:
            cross_k, cross_v = k, n
    return k, cross_k, cross_v


# ----------------------------------------------------------------------------------------
# logging
# ----------------------------------------------------------------------------------------
class Book:
    """Collects every replayed start; keeps records; hashes bulk samples."""

    def __init__(self, dump=None):
        self.count = 0
        self.logged = 0
        self.sha = hashlib.sha256()
        self.dump = open(dump, 'w') if dump else None
        self.best_glide = None      # (glide*1000000 // log-millibits, label, n0)
        self.best_gain = None
        self.verified = 0

    def note(self, n0, res, label=None):
        glide, peak, peak_t, cross_t, cross_v, one_t, K = res
        self.count += 1
        rec = f"{n0} {cross_t} {cross_v} {one_t}\n"
        self.sha.update(rec.encode())
        if self.dump:
            self.dump.write(rec)
        # exact comparison of per-bit ratios by cross-multiplication on bit lengths is not
        # exact enough; use millibit logs only for the few record candidates
        return res

    def consider(self, n0, res, label):
        glide, peak = res[0], res[1]
        lg = mbits(n0)
        g = (glide * 10 ** 6) // lg
        if self.best_glide is None or g > self.best_glide[0]:
            self.best_glide = (g, label, n0)
        pg = (mbits(peak, n0) * 10 ** 6) // lg
        if self.best_gain is None or pg > self.best_gain[0]:
            self.best_gain = (pg, label, n0)


BOOK = None


def run(n0, label=None):
    """Replay n0 exactly (to below 2^71 and to 1) and book it."""
    res = replay(n0)
    BOOK.note(n0, res, label)
    return res


def verify_fully(n0, res):
    """Independent naive and frozen replays of a logged start."""
    nv = replay_naive(n0)
    assert nv == res, (n0, nv, res)
    fk, fck, fcv = replay_frozen(n0)
    assert fk == res[5] + res[6], (n0, fk, res)
    assert fck >= 0 and fcv < FLOOR
    BOOK.verified += 1


def line(label, n0, res, extra=''):
    glide, peak, peak_t, cross_t, cross_v, one_t, K = res
    lg = mbits(n0)
    pg = mbits(peak, n0)
    return (f"  {label:<34} bits {n0.bit_length():>4}  gain {fmt_mb(pg):>8} "
            f"({ratio_milli(pg, lg)}/bit) @t={peak_t:<5} glide {glide:>5} "
            f"({ratio_milli(glide * 1000, lg)}/bit)  <2^71 @t={cross_t} v={cross_v}  "
            f"1 @t={one_t}{extra}")


def log(label, n0, extra='', show=True):
    res = run(n0, label)
    verify_fully(n0, res)
    BOOK.logged += 1
    BOOK.consider(n0, res, label)
    if show:
        print(line(label, n0, res, extra))
    return res


# ----------------------------------------------------------------------------------------
# constructions
# ----------------------------------------------------------------------------------------
def word_realizer(word):
    """The unique c < 2^len(word) whose first len(word) parities are `word`.
    Returns (c, K, T^B(c))."""
    c, x, K = 0, 0, 0
    for t, b in enumerate(word):
        if (x & 1) != b:
            c += 1 << t
            x += pow3(K)
        if x & 1:
            x = (3 * x + 1) >> 1
            K += 1
        else:
            x >>= 1
    return c, K, x


def steering_residue(K, rho, j):
    """The unique r < 2^j with 2^j | 3^K r + rho + 1 (Lean: `post_horizon_streak_class`)."""
    if j == 0:
        return 0
    mod = 1 << j
    return (-(rho + 1) * pow(pow3(K), -1, mod)) % mod


def two_zone(B, K, j, s, r, q, P):
    return (1 << B) * (r + (1 << j) * q + (1 << K) * P) + s


def all_fives(D):
    return 6 ** D - 1


def const_block(d, D):
    return d * (6 ** D - 1) // 5


def periodic_block(pattern, D):
    return from_digits6([pattern[i % len(pattern)] for i in range(D)])


def random_odd_digit(D, rng):
    return from_digits6([rng.choice((1, 3, 5)) for _ in range(D)])


def odd_tree_random(D, rng):
    """One random root-to-leaf path of the odd-digit Mersenne-tail tree: a D-digit base-6
    number with all digits odd and at least D + 1 forced odd steps."""
    u, v = 1, 0
    for i in range(D):
        p3 = pow3(i)
        if i < D - 1:
            ok = [d for d in (1, 3, 5) if ((u + d * p3) >> 1) & 1]
            d = rng.choice(ok)
        else:
            d = max((1, 3, 5), key=lambda d: v2((u + d * p3) >> 1))
        assert (u + d * p3) % 2 == 0
        u = (u + d * p3) >> 1
        v += d * 6 ** i
    assert v + 1 == u << D
    return v


def odd_tree_best(D, rng, tries):
    best = None
    for _ in range(tries):
        n = odd_tree_random(D, rng)
        s = v2(n + 1)
        if best is None or s > best[0]:
            best = (s, n)
    return best


def odd_tree_exact(Dmax):
    """Exact enumeration of the tree.  Level i holds all (u, v) with v an i-digit odd-digit
    number, v + 1 = 2^i u, u odd.  Returns per-D node counts and the exact maximum of
    v2(n + 1) over all D-digit odd-digit numbers n (with a witness)."""
    level = [(1, 0)]
    out = {}
    for i in range(Dmax):
        p3, p6 = pow3(i), 6 ** i
        nxt = []
        best = (-1, 0)
        for u, v in level:
            for d in (1, 3, 5):
                u2 = (u + d * p3) >> 1
                v2n = v + d * p6
                if u2 & 1:
                    nxt.append((u2, v2n))
                    s = i + 1
                else:
                    s = i + 1 + v2(u2)
                if s > best[0]:
                    best = (s, v2n)
        out[i + 1] = (len(nxt), best[0], best[1])
        level = nxt
    return out


# ----------------------------------------------------------------------------------------
# A. self-tests (one block per Lean theorem family)
# ----------------------------------------------------------------------------------------
def self_tests(quick):
    rng = random.Random(SEED)
    maps = ((3, 2), (3, 1), (5, 3))
    reps = 300 if quick else 2000

    # padic_lightcone / sharp_cap_general / full_exhaustion
    for p, c in maps:
        for _ in range(reps):
            t = rng.randrange(0, 60)
            n = rng.getrandbits(rng.randrange(1, 120))
            K = odd_count(n, t, p, c)
            x = iterate(n, t, p, c)
            assert x // p ** K == n >> t
            assert x % p ** K == iterate(n % (1 << t), t, p, c)
            A = rng.randrange(1, 50)
            if n < A << t:
                assert x < A * p ** K
            # undrained_iff / lightcone_general
            assert (x // (2 * p) ** K > 0) == (n >= 1 << (t + K))
    # 3n+5 (c >= p) violates the p-adic light cone: the hypothesis c < p is needed
    assert iterate(1, 1, 3, 4) // 3 ** 1 != 1 >> 1

    # drift_two_sided, gain_upper, mersenne_cap, mersenne_cap_eq (exhaustive, small N)
    for N in range(1, 11 if quick else 13):
        for n in range(1 << N):
            x = n
            K = 0
            for t in range(N + 1):
                q = n >> t
                assert 3 ** K * q <= x < 3 ** K * (q + 1)
                if n >= 1 << t:
                    assert (x << t) < 2 * 3 ** K * n
                cap = 3 ** t << (N - t)
                assert x < cap
                assert (x + 1 == cap) == (n == (1 << N) - 1)
                K += x & 1
                x = Tg(x)

    # horizon_mixed_radix / horizon_base6_coupling / horizon_prefix / horizon_digit
    for _ in range(reps):
        B = rng.randrange(1, 60)
        s = rng.getrandbits(B)
        m = rng.getrandbits(rng.randrange(1, 100))
        K = odd_count(s, B)
        rho = iterate(s, B)
        H = iterate((m << B) + s, B)
        assert H == 3 ** K * m + rho and rho < 3 ** K
        assert H // 3 ** K == m and H % 3 ** K == rho
        low = 3 ** K * (m % (1 << K)) + rho
        assert H == 6 ** K * (m >> K) + low and low < 6 ** K
        dH, dP = digits6(H), digits6(m >> K)
        assert dH[K:] == dP

    # streak_iff_general / streak_value_general / all_odd_iff / streak_exact
    for p, c in maps:
        for _ in range(reps):
            n = rng.getrandbits(rng.randrange(1, 80))
            L = (p - 2) * n + 2 * c - p
            j = 0
            x = n
            while x & 1 and j < 200:
                x = Tg(x, p, c)
                j += 1
            # j = exact streak (n = 1 under 3n-1 is a fixed point: skip the degenerate case)
            if L != 0:
                assert j == v2(abs(L)), (p, c, n)
                assert (1 << j) * ((p - 2) * x + 2 * c - p) == p ** j * L
    for _ in range(reps):
        H = rng.getrandbits(rng.randrange(1, 80))
        j = v2(H + 1)
        assert all(iterate(H, i) & 1 for i in range(j)) and iterate(H, j) % 2 == 0
        assert (1 << j) * (iterate(H, j) + 1) == 3 ** j * (H + 1)

    # post_horizon_streak_iff / _value / _le / mersenne_zone_streak
    for _ in range(reps):
        B = rng.randrange(1, 40)
        s = rng.getrandbits(B)
        m = rng.getrandbits(rng.randrange(1, 60))
        K, rho = odd_count(s, B), iterate(s, B)
        H = 3 ** K * m + rho
        j = v2(H + 1)
        n = (m << B) + s
        assert all(iterate(n, B + i) & 1 for i in range(j)) and iterate(n, B + j) % 2 == 0
        assert (1 << j) * (iterate(n, B + j) + 1) == 3 ** j * (H + 1)
        assert 1 << j <= 3 ** K * (m + 1)
        nm = (m << B) + (1 << B) - 1
        jm = v2(m + 1)
        assert all(iterate(nm, B + i) & 1 for i in range(jm)) and iterate(nm, B + jm) % 2 == 0

    # post_horizon_word_class / _card: exhaustive over m < 2^(j+2), all three maps
    for p, c in maps:
        for _ in range(40 if quick else 150):
            B = rng.randrange(0, 12)
            s = rng.getrandbits(B) if B else 0
            j = rng.randrange(0, 7)
            w = [rng.randrange(2) for _ in range(j)]
            good = []
            for m in range(1 << (j + 2)):
                n = (m << B) + s
                x = iterate(n, B, p, c)
                ok = True
                for i in range(j):
                    if x & 1 != w[i]:
                        ok = False
                        break
                    x = Tg(x, p, c)
                if ok:
                    good.append(m)
            assert len(good) == 4
            r = good[0]
            assert r < 1 << j and good == [r + (k << j) for k in range(4)]

    # two_zone_steering / prefix_parity_blind / streak_drains_prefix / oddCount_prefix_blind
    for _ in range(reps // 2):
        B = rng.randrange(2, 40)
        s = rng.getrandbits(B)
        K, rho = odd_count(s, B), iterate(s, B)
        j = rng.randrange(0, K + 1)
        r = steering_residue(K, rho, j)
        q = rng.getrandbits(K - j) if K > j else 0
        P = rng.getrandbits(rng.randrange(1, 70))
        n = two_zone(B, K, j, s, r, q, P)
        n_noP = two_zone(B, K, j, s, r, q, 0)
        x, y, z = n, s, n_noP
        for i in range(B + K):
            if i < B:
                assert x & 1 == y & 1
                y = Tg(y)
            assert x & 1 == z & 1
            x, z = Tg(x), Tg(z)
        HB = iterate(n, B)
        assert HB // 6 ** K == P
        assert all(iterate(n, B + i) & 1 for i in range(j))
        HJ = iterate(n, B + j)
        assert HJ // 6 ** (K + j) == P >> (2 * j)
        assert (1 << j) * (HJ + 1) == 3 ** j * (HB + 1)
        # uniqueness of the steering residue
        if j <= 8:
            for r2 in range(1 << j):
                n2 = two_zone(B, K, j, s, r2, 0, 0)
                assert all(iterate(n2, B + i) & 1 for i in range(j)) == (r2 == r)

    # exhaustion: undrained_budget, wavefront_exhaustion (all three maps), sharpness
    worst = {mc: (0, 1) for mc in maps}
    for p, c in maps:
        a, b = (41, 65) if p == 3 else (31, 72)
        for L in range(1, 11 if quick else 14):
            for n in range(1 << (L - 1), 1 << L):
                x, K = n, 0
                for t in range(L + 1):
                    if n >= 1 << (t + K):
                        assert t + K < L and 2 * K < L
                        if 1 << t <= p ** K:
                            assert (a + b) * t < b * L
                            if t * worst[(p, c)][1] > worst[(p, c)][0] * L:
                                worst[(p, c)] = (t, L)
                    else:
                        assert x < (2 * p) ** K
                    K += x & 1
                    x = Tg(x, p, c)

    # allFives_lifetime / allFives_crash / head51_fives / odd-digit blocks
    for D in range(1, 40):
        for q in (1, 3, 5, 7, 11):
            n = q * 6 ** D - 1
            assert all(iterate(n, i) & 1 for i in range(D))
            assert iterate(n, D) == q * 9 ** D - 1 and iterate(n, D) % 2 == 0
        assert iterate(6 ** D - 1, D + 3) == (9 ** D - 1) // 8
        h = 32 * 6 ** D - 1
        dh = digits6(h)
        assert dh == [5] * D + [1, 5] and v2(h + 1) == D + 5
    for _ in range(reps):
        n = rng.getrandbits(60)
        for j in range(0, 12):
            assert all(iterate(n, i) & 1 for i in range(j)) == ((n % 6 ** j + 1) % (1 << j) == 0)
        if n & 1:
            d = digits6(n) + [0, 0]
            assert Tg(n) % 2 == (d[1] + d[0] // 2) % 2
        n36 = 36 * n + 21
        assert n36 & 1 and Tg(n36) % 2 == 0
        n216 = 216 * n + 43
        assert n216 & 1 and Tg(n216) & 1 and Tg(Tg(n216)) % 2 == 0

    # allFives_prefix_state
    for _ in range(reps // 5):
        A = rng.randrange(0, 30)
        D = rng.randrange(1, 30)
        q = rng.randrange(1, 50)
        s = rng.getrandbits(A) if A else 0
        n = ((q * 6 ** D - 1) << A) + s
        for t in range(A, A + D + 1):
            K = odd_count(n, t)
            c = q * 2 ** (A + D - t) * 3 ** (D + K) - iterate(n, t)
            assert 1 <= c <= 3 ** K
    # allOnes_decay
    for D in range(4, 60):
        n = (6 ** D - 1) // 5
        for k in range((D - 4) // 3 + 1):
            assert 5 * iterate(n, 4 + 3 * k) == 2 ** (D - 4 - 3 * k) * 3 ** (D + 2 + k) + 1

    # control_exhausted_yet_persistent
    for k in range(1, 30):
        assert iterate(5, 3 * k, 3, 1) == 5 and odd_count(5, 3 * k, 3, 1) == 2 * k
        assert 5 < 1 << (3 * k) < 3 ** (2 * k)

    # replay engine: accelerated == naive, frozen consistency
    for _ in range(60 if quick else 400):
        n0 = rng.getrandbits(rng.randrange(72, 400)) | (1 << 71) | 1
        res = replay(n0)
        assert res == replay_naive(n0)
        fk, fck, fcv = replay_frozen(n0)
        assert fk == res[5] + res[6]
    # millibit logs: interval path agrees with the full computation
    for _ in range(40 if quick else 200):
        a = rng.getrandbits(rng.randrange(161, 900)) | 1
        b = rng.getrandbits(rng.randrange(1, 900)) | 1
        assert mbits(a, b) == _mb_small(a, b)
    print("A. self-tests: all Lean theorem replays passed")
    for (p, c), (t, L) in worst.items():
        print(f"   exhaustion sharpness, map ({p},{c}): largest t/L with undrained prefix and "
              f"coefficient >= 1 is {t}/{L} = {ratio_milli(t, L)}")


# ----------------------------------------------------------------------------------------
# B. base-6 odd-digit starts
# ----------------------------------------------------------------------------------------
def section_tree(quick):
    print("\nB1. The odd-digit Mersenne-tail tree (exact enumeration)")
    Dmax = 20 if quick else 32
    tree = odd_tree_exact(Dmax)
    print("   D  nodes(streak>=D, extendable)  max forced odd steps  per digit  per bit   "
          "caps: all-fives D, Mersenne floor(D*log2 6)")
    for D in sorted(tree):
        cnt, best, wit = tree[D]
        if D <= 8 or D % 4 == 0 or D >= 28:
            cap = (6 ** D).bit_length() - 1
            print(f"  {D:>2}  {cnt:>9}  {best:>4}   {ratio_milli(best, D)}   "
                  f"{ratio_milli(best * 1000, mbits(wit))}   {D} / {cap}   "
                  f"witness digits (low first) {''.join(map(str, digits6(wit)))}")
    return tree


def stat_block(label, starts):
    """Exact bulk statistics for a list of starts; every start is replayed to 1."""
    n_s = len(starts)
    tot_streak = tot_glide = tot_one = tot_gain = tot_bits = 0
    best_gl = best_gn = None
    glides = []
    for n0 in starts:
        res = run(n0)
        tot_streak += v2(n0 + 1)
        tot_glide += res[0]
        tot_one += res[5]
        gain_bits = res[1].bit_length() - n0.bit_length()     # exact integer bit-length gain
        tot_gain += gain_bits
        tot_bits += n0.bit_length()
        glides.append(res[0])
        if best_gl is None or res[0] > best_gl[0]:
            best_gl = (res[0], n0, res)
        if best_gn is None or res[1] * best_gn[1] > best_gn[2][1] * n0:   # peak/n0, exact
            best_gn = (0, n0, res)
    glides.sort()
    med = glides[n_s // 2]
    print(f"  {label:<30} n={n_s:<6} mean streak {ratio_milli(tot_streak, n_s)}  "
          f"mean glide {ratio_milli(tot_glide, n_s)} (median {med})  "
          f"mean bit-length gain {ratio_milli(tot_gain, n_s)}  "
          f"mean steps to 1 per bit {ratio_milli(tot_one, tot_bits)}")
    return best_gl, best_gn


def section_density(quick, rng):
    print("\nB2. Odd-digit density sweep (50 base-6 digits, about 129 bits); every start "
          "replayed to 1")
    S = 400 if quick else 6000
    D = 50
    lo = 6 ** (D - 1)
    cands = []
    for label, pick in (
            ("all digits odd", lambda i: rng.choice((1, 3, 5))),
            ("digits odd w.p. 3/4", lambda i: rng.choice((1, 3, 5, 1, 3, 5, 0, 2, 4, 1, 3, 5))),
            ("uniform digits, odd start", lambda i: rng.randrange(6)),
            ("digits odd w.p. 1/4", lambda i: rng.choice((0, 2, 4, 0, 2, 4, 1, 3, 5, 0, 2, 4))),
            ("all digits even but the last", lambda i: rng.choice((0, 2, 4)))):
        starts = []
        while len(starts) < S:
            d = [pick(i) for i in range(D)]
            if d[0] % 2 == 0:
                d[0] = rng.choice((1, 3, 5))          # compare odd starts with odd starts
            if d[-1] == 0:
                d[-1] = rng.choice((1, 3, 5)) if 'even' not in label else rng.choice((2, 4))
            n = from_digits6(d)
            assert n >= lo
            starts.append(n)
        bg, bn = stat_block(label, starts)
        cands.append((label, bg, bn))
    starts = [rng.randrange(lo, 6 ** D) | 1 for _ in range(S)]
    bg, bn = stat_block("control: random odd integers", starts)
    cands.append(("control", bg, bn))
    for label, bg, bn in cands:
        log(f"B2 best glide [{label[:18]}]", bg[1], show=True)
    return cands


def rational_fate(a, q):
    """Orbit of the rational a/q (q odd) under the shortcut map, on numerators:
    a -> a/2 (a even), (3a + q)/2 (a odd).
    Returns (preperiod, cycle length, odd steps per cycle, cycle numerators)."""
    t, seen, path = 0, {}, []
    while a not in seen:
        seen[a] = t
        path.append(a)
        a = a // 2 if a % 2 == 0 else (3 * a + q) // 2
        t += 1
        assert t < 10 ** 6
    pre = seen[a]
    cyc = path[pre:]
    return pre, len(cyc), sum(x & 1 for x in cyc), cyc


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def odd_strings(k):
    out = [[]]
    for _ in range(k):
        out = [d + [x] for d in out for x in (1, 3, 5)]
    return out


def eventually_periodic_block(tail, pat, reps):
    """digits (low first): tail, then `pat` repeated `reps` times."""
    return from_digits6(list(tail) + list(pat) * reps)


def section_periodic(quick):
    """An odd-digit block with low digits `tail` (length L) followed by a period-P pattern of
    value v repeated up to D digits equals  tail + 6^L v (6^D - 1)/(6^P - 1); modulo
    2^(L+D) it is the rational (tail*q - 6^L v)/q, q = 6^P - 1, and it follows the orbit of
    that rational for L + D steps."""
    print("\nB4. (Eventually) periodic odd-digit blocks are rational shadows: fate of "
          "(tail*q - 6^L v)/q, q = 6^P - 1")
    Lmax, Pmax = (1, 3) if quick else (2, 6)
    expanding = {}
    for L in range(Lmax + 1):
        for P in range(1, Pmax + 1):
            q = 6 ** P - 1
            n_exp = n_all = 0
            for tail in odd_strings(L):
                for d in odd_strings(P):
                    a0 = from_digits6(tail) * q - 6 ** L * from_digits6(d)
                    pre, Pc, Kc, cyc = rational_fate(a0, q)
                    n_all += 1
                    if 3 ** Kc > 2 ** Pc:
                        n_exp += 1
                        a = max(cyc)                  # numerator nearest 0 (all negative)
                        assert a < 0
                        g = gcd(a, q)
                        key = (a // g, q // g)
                        rate = mbits(3 ** Kc, 2 ** Pc)
                        expanding.setdefault(key, []).append((L + P, L, P, tail, d, pre,
                                                              Pc, Kc, rate))
            print(f"  tail {L}, period {P}: {n_all:>5} odd-digit blocks, {n_exp:>4} follow an "
                  f"expanding cycle, {n_all - n_exp:>5} a contracting one")
    print("  expanding cycles reached (element nearest 0; length; odd steps; bits gained per "
          "step) and the shortest block reaching each:")
    out = []
    for key in sorted(expanding, key=lambda k: (k[1], -k[0])):
        lst = expanding[key]
        _, L, P, tail, d, pre, Pc, Kc, rate = min(lst, key=lambda z: (z[0], z[5]))
        print(f"   {key[0]}/{key[1]}: cycle length {Pc}, {Kc} odd, "
              f"{ratio_milli(rate, 1000 * Pc)} bits/step; reached by {len(lst)} blocks; "
              f"shortest: tail {''.join(map(str, tail)) or '-'}, period "
              f"{''.join(map(str, d))} (digits low first), preperiod {pre}")
        out.append((key, L, P, tail, d))
    print("  replays of 60-digit blocks (about 155 bits) for each expanding cycle:")
    for key, L, P, tail, d in out:
        reps = (60 - L) // P
        n0 = eventually_periodic_block(tail, d, reps)
        q = 6 ** P - 1
        a, x = from_digits6(tail) * q - 6 ** L * from_digits6(d), n0
        for _ in range(L + P * reps):                 # exact shadowing check
            assert (a & 1) == (x & 1)
            a = a // 2 if a % 2 == 0 else (3 * a + q) // 2
            x = Tg(x)
        log(f"{''.join(map(str, tail))}({''.join(map(str, d))})* ~ {key[0]}/{key[1]}", n0)
    return out


def family_members(N, rng, tries):
    """Named starts of about N bits (all >= 2^71)."""
    D = (N * 1000 + 2584) // 2585              # ceil(N / log2 6)
    out = []
    out.append(("Mersenne 2^N-1", (1 << N) - 1))
    out.append((f"all-fives 6^{D}-1", all_fives(D)))
    out.append((f"51+fives 32*6^{D-2}-1", 32 * 6 ** (D - 2) - 1))
    out.append((f"all-ones ({D} digits)", const_block(1, D)))
    out.append((f"all-threes ({D} digits)", const_block(3, D)))
    out.append((f"(15)* ({D} digits)", periodic_block((1, 5), D)))
    out.append((f"(51)* ({D} digits)", periodic_block((5, 1), D)))
    out.append((f"(135)* ({D} digits)", periodic_block((1, 3, 5), D)))
    s, n = odd_tree_best(D, rng, tries)
    out.append((f"odd-digit tree best (streak {s})", n))
    B = N // 2
    D2 = ((N - B) * 1000) // 2585
    out.append((f"Mersenne {B} + fives {D2}: 2^B 6^D-1", (1 << B) * 6 ** D2 - 1))
    return out


def section_families(quick, rng, tree):
    print("\nB3. Family table (gain = peak gain in bits; glide in shortcut steps)")
    sizes = (72, 128, 256) if quick else (72, 128, 256, 512, 1024)
    for N in sizes:
        print(f" N = {N}")
        for label, n0 in family_members(N, rng, 16 if quick else 200):
            if n0 < FLOOR:
                continue
            log(label, n0)
        S = 200 if quick else (4000 if N <= 256 else 600)
        D = (N * 1000 + 2584) // 2585
        od = [random_odd_digit(D, rng) for _ in range(S)]
        od = [n for n in od if n >= FLOOR]
        bg, bn = stat_block(f"random odd-digit x{S}", od)
        log("  best glide of those", bg[1])
        log("  best peak of those", bn[1])
        ro = [rng.getrandbits(N) | (1 << (N - 1)) | 1 for _ in range(S)]
        bg, bn = stat_block(f"random odd N-bit x{S}", ro)
        log("  best glide of those", bg[1])
        log("  best peak of those", bn[1])
    # exact optimum of the tree for every D whose numbers are >= 2^71
    print(" exact odd-digit optimum (maximal forced odd steps over all D-digit odd-digit "
          "numbers)")
    for D in sorted(tree):
        cnt, best, wit = tree[D]
        if wit >= FLOOR:
            log(f"exact tree optimum D={D} streak {best}", wit)


# ----------------------------------------------------------------------------------------
# C. two-zone designs and the budget-law census
# ----------------------------------------------------------------------------------------
def section_budget(quick, rng):
    print("\nC1. Budget-law census: #{m < 2^w : post-horizon streak >= j} (exact counts)")
    w = 10 if quick else 14
    for (p, c, name) in ((3, 2, "3n+1"), (3, 1, "3n-1"), (5, 3, "5n+1")):
        B = 20
        s = rng.getrandbits(B) | 1
        K = odd_count(s, B, p, c)
        base = iterate(s, B, p, c)
        counts = [0] * (w + 3)
        maxj = (0, 0)
        for m in range(1 << w):
            x = p ** K * m + base                 # shadow identity (checked in section A)
            j = 0
            while x & 1:
                x = Tg(x, p, c)
                j += 1
            for i in range(min(j, w + 2) + 1):
                counts[i] += 1
            if j > maxj[0]:
                maxj = (j, m)
        ok = all(counts[j] == 1 << (w - j) for j in range(w + 1))
        assert ok
        print(f"  {name}: shadow s={s} (B={B}, K={K}); counts for j=0..{w} are exactly "
              f"2^(w-j): {ok}; longest streak {maxj[0]} at m={maxj[1]} "
              f"({maxj[1].bit_length()} bits)")
    # luck window for 3n+1: streak can exceed bits(m) only inside 2^j <= 3^K (m+1)
    print("  luck window (3n+1): max over m < 2^w of post-horizon streak, against "
          "w + K*log2(3)")
    for B in (8, 16, 24):
        best = (0, 0, 0)
        for _ in range(20 if quick else 200):
            s = rng.getrandbits(B) | 1
            K, rho = odd_count(s, B), iterate(s, B)
            for m in range(1 << 8):
                j = v2(3 ** K * m + rho + 1)
                assert 1 << j <= 3 ** K * (m + 1)
                if j - max(m.bit_length(), 1) > best[0]:
                    best = (j - max(m.bit_length(), 1), s, m)
        s, m = best[1], best[2]
        K = odd_count(s, B)
        print(f"   B={B}: largest streak excess over bits(m) is {best[0]} "
              f"(s={s}, K={K}, m={m}); bound K*log2(3) = {fmt_mb(mbits(3 ** K))}")


def design(N, kind, prefix, rng):
    """A two-zone start of about N bits.  Returns (label, n0, designed_gain_millibits, info)."""
    if kind == 'gap':                       # (1^7 0)* shadow
        B = (N // 4) // 8 * 8
        word = ([1] * 7 + [0]) * (B // 8)
    elif kind == 'm5':                      # shadow of the integer cycle through -5
        B = (N // 4) // 3 * 3
        word = None
    elif kind == 'rand70':                  # a fresh random word with 70% odd steps
        B = N // 4
        word = [1 if rng.randrange(10) < 7 else 0 for _ in range(B)]
    else:
        raise ValueError(kind)
    if word is None:
        s = (1 << B) - 5
        K, rho = odd_count(s, B), iterate(s, B)
    else:
        s, K, rho = word_realizer(word)
    j = K
    r = steering_residue(K, rho, j)
    pbits = N - B - K
    if prefix == 'fives':
        D = max((pbits * 1000) // 2585, 1)
        P = all_fives(D)
    elif prefix == 'odd':
        D = max((pbits * 1000) // 2585, 1)
        P = random_odd_digit(D, rng)
    else:
        P = rng.getrandbits(pbits) | (1 << (pbits - 1))
    n0 = two_zone(B, K, j, s, r, 0, P)
    # verify the Lean statement on this very instance
    HB = iterate(n0, B)
    HJ = iterate(n0, B + j)
    assert HB // 6 ** K == P and HJ // 6 ** (K + j) == P >> (2 * j)
    assert all(iterate(n0, B + i) & 1 for i in range(min(j, 64)))
    assert (1 << j) * (HJ + 1) == 3 ** j * (HB + 1)
    designed = mbits(3 ** (K + j), 1 << (B + j))
    return (f"{kind}|steer {j}|{prefix}", n0, designed, (B, K, j, P.bit_length()))


def section_two_zone(quick, rng):
    print("\nC2. Two-zone designs: shadow (B bits, K odd) | steered streak j = K | base-6 "
          "prefix")
    print("    designed = (K+j) log2(3) - (B+j); the cap for the same N is the Mersenne "
          "start (0.585 N)")
    sizes = (96, 256) if quick else (96, 128, 256, 512, 1024)
    for N in sizes:
        print(f" N = {N}")
        log("Mersenne 2^N-1", (1 << N) - 1, extra=f"  designed {fmt_mb(mbits(3 ** N, 1 << N))}")
        for kind in ('gap', 'rand70', 'm5'):
            for prefix in ('fives', 'odd', 'random'):
                label, n0, designed, (B, K, j, pb) = design(N, kind, prefix, rng)
                if n0 < FLOOR:
                    continue
                log(label, n0, extra=f"  designed {fmt_mb(designed)} "
                                     f"[B={B} K={K} j={j} prefix {pb} bits]")


# ----------------------------------------------------------------------------------------
# D. carry renewal by search
# ----------------------------------------------------------------------------------------
def search(label, gen, S, keep=3):
    """Replay S generated starts; return the best by glide and by peak/n0 (exact)."""
    by_glide, by_gain = [], []
    tot_glide = tot_bits = 0
    for _ in range(S):
        n0 = gen()
        res = run(n0)
        tot_glide += res[0]
        tot_bits += n0.bit_length()
        by_glide.append((res[0], n0))
        if len(by_glide) > 4 * keep:
            by_glide.sort(reverse=True)
            del by_glide[keep:]
        by_gain.append((res[1], n0))
        if len(by_gain) > 4 * keep:
            by_gain.sort(key=lambda pn: pn[0] * 2 ** 40 // pn[1], reverse=True)
            del by_gain[keep:]
    by_glide.sort(reverse=True)
    # exact ordering of peak/n0 among the survivors
    from functools import cmp_to_key
    by_gain.sort(key=cmp_to_key(lambda a, b: -1 if a[0] * b[1] > b[0] * a[1] else
                                (1 if a[0] * b[1] < b[0] * a[1] else 0)))
    print(f"  {label}: {S} starts, mean glide {ratio_milli(tot_glide, S)}, "
          f"mean glide per bit {ratio_milli(tot_glide, tot_bits)}")
    g = by_glide[0][1]
    p = by_gain[0][1]
    log("   best glide", g)
    log("   best peak ", p)
    return g, p


def section_search(quick, rng):
    print("\nD1. Odd-digit multipliers versus matched random multipliers "
          "(n = 2^48 m + 2^48 - 1, m a 10-digit base-6 number)")
    lo, hi = (6 ** 10 - 1) // 5, 6 ** 10
    odd_ms = []
    stack = [[]]
    while stack:                                   # all 3^10 odd-digit 10-digit numbers
        d = stack.pop()
        if len(d) == 10:
            odd_ms.append(from_digits6(d))
        else:
            for x in (1, 3, 5):
                stack.append(d + [x])
    if quick:
        odd_ms = odd_ms[::20]
    it = iter(odd_ms)
    search("odd-digit m (exhaustive)" if not quick else "odd-digit m (every 20th)",
           lambda: ((next(it) + 1) << 48) - 1, len(odd_ms))
    search("random odd m in the same range",
           lambda: (((rng.randrange(lo, hi) | 1) + 1) << 48) - 1, len(odd_ms))

    print("\nD2. Record attack by search: n = 2^d (m+1) - 1 with m random and odd, "
          "n in [2^(N-1), 2^N)")
    plan = ((72, 0, 12), (72, 40, 12), (72, 56, 12), (128, 104, 10)) if quick else (
        (72, 0, 17), (72, 32, 17), (72, 40, 17), (72, 48, 18), (72, 56, 16),
        (96, 72, 16), (128, 104, 15), (256, 232, 13), (512, 490, 11), (1024, 1002, 10))
    for N, d, k in plan:
        w = N - d                                  # bits of m; top bit set, m odd
        S = min(1 << k, 1 << (w - 2))

        def gen(d=d, w=w):
            m = rng.getrandbits(w) | (1 << (w - 1)) | 1
            return ((m + 1) << d) - 1 if d else m
        search(f"N={N} Mersenne core d={d}, {w} searched bits", gen, S)


# ----------------------------------------------------------------------------------------
# E. coalescence-evasion census
# ----------------------------------------------------------------------------------------
def census(label, members):
    """members: list of (index, n0).  Prints clusters at the floor and per-bit sums."""
    keys = {}
    sum_gain = sum_lg = sum_glide = sum_one = 0
    best_g = best_p = None
    rows = []
    for idx, n0 in members:
        res = run(n0)
        lg = mbits(n0)
        pg = mbits(res[1], n0)
        keys.setdefault(res[4], []).append(idx)
        sum_gain += pg
        sum_lg += lg
        sum_glide += res[0]
        sum_one += res[5]
        rows.append((idx, n0, res))
        if best_g is None or res[0] * best_g[1] > best_g[0] * lg:
            best_g = (res[0], lg, idx, n0, res)
        if best_p is None or pg * best_p[1] > best_p[0] * lg:
            best_p = (pg, lg, idx, n0, res)
    big = max(len(v) for v in keys.values())
    print(f"  {label:<44} members {len(members):>4}  clusters {len(keys):>4}  "
          f"largest {big:>3}  gain/bit {ratio_milli(sum_gain, sum_lg)}  "
          f"glide/bit {ratio_milli(sum_glide * 1000, sum_lg)}  "
          f"to-1/bit {ratio_milli(sum_one * 1000, sum_lg)}  "
          f"max glide/bit {ratio_milli(best_g[0] * 1000, best_g[1])} (idx {best_g[2]})  "
          f"max gain/bit {ratio_milli(best_p[0], best_p[1])} (idx {best_p[2]})")
    BOOK.consider(best_g[3], best_g[4], f"E:{label} idx {best_g[2]}")
    BOOK.consider(best_p[3], best_p[4], f"E:{label} idx {best_p[2]}")
    verify_fully(best_g[3], best_g[4])
    return keys, rows


def section_census(quick, rng):
    print("\nE. Coalescence-evasion census: distinct first values below 2^71 per family")
    step = 16 if quick else 1
    Ls = list(range(72, 1025, step))
    Ds = [D for D in range(28, 397, max(step // 2, 1))]
    fixed_m = from_digits6([5, 3, 1, 5, 3, 1])          # the odd-digit block 135135 (base 6)
    fam = {}
    # these two families are always swept completely (section E2 needs their floor values)
    fam['Mersenne 2^L-1'] = [(L, (1 << L) - 1) for L in range(72, 1025)]
    fam['all-fives 6^D-1'] = [(D, all_fives(D)) for D in Ds]
    fam['51+fives 32*6^D-1'] = [(D, 32 * 6 ** D - 1) for D in Ds]
    fam['all-ones'] = [(D, const_block(1, D)) for D in range(28, 397)]
    fam['all-threes'] = [(D, const_block(3, D)) for D in Ds]
    fam['(15)*'] = [(D, periodic_block((1, 5), D)) for D in Ds]
    fam['(135)*'] = [(D, periodic_block((1, 3, 5), D)) for D in Ds]
    fam['odd-digit tree (8 random paths, best)'] = [
        (D, odd_tree_best(D, rng, 8)[1]) for D in Ds]
    fam['random odd-digit (fresh)'] = [(D, random_odd_digit(D, rng)) for D in Ds]
    fam['hybrid 2^L m + 2^L - 1, m = 135135_6 fixed'] = [
        (L, ((fixed_m + 1) << L) - 1) for L in Ls]
    fam['hybrid, m = all-fives 6^(L//8) - 1'] = [
        (L, (1 << (L - (L // 8) * 2585 // 1000)) * 6 ** (L // 8) - 1) for L in Ls]
    fam['hybrid, fresh 16-digit odd-digit m'] = [
        (L, ((random_odd_digit(16, rng) + 1) << (L - 41)) - 1) for L in Ls]
    fam['hybrid, fresh random odd 41-bit m'] = [
        (L, (((rng.getrandbits(41) | (1 << 40) | 1) + 1) << (L - 41)) - 1) for L in Ls]
    tz = []
    for L in Ls:
        if L >= 96:
            _, n0, _, _ = design(L, 'gap', 'fives', rng)
            tz.append((L, n0))
    fam['two-zone gap|steer|fives'] = tz
    tz = []
    for L in Ls:
        if L >= 96:
            _, n0, _, _ = design(L, 'gap', 'odd', rng)
            tz.append((L, n0))
    fam['two-zone gap|steer|fresh odd-digit prefix'] = tz
    fam['control: random odd L-bit'] = [(L, rng.getrandbits(L) | (1 << (L - 1)) | 1) for L in Ls]
    results = {}
    for label, members in fam.items():
        members = [(i, n) for i, n in members if n >= FLOOR]
        results[label] = census(label, members)
    mers_keys = set(results['Mersenne 2^L-1'][0])
    mers_by_L = {idx: res[4] for idx, n0, res in results['Mersenne 2^L-1'][1]}
    for label in results:
        if label.startswith('Mersenne'):
            continue
        keys = results[label][0]
        inter = sum(len(v) for k, v in keys.items() if k in mers_keys)
        tot = sum(len(v) for v in keys.values())
        print(f"   {label:<44} members landing on a Mersenne-core floor value: {inter}/{tot}")
    # all-fives starts are literally Mersenne orbit points: 6^D - 1 = T^D(2^(2D) - 1)
    hits = checked = 0
    for D, n0, res in results['all-fives 6^D-1'][1]:
        if 2 * D in mers_by_L:
            checked += 1
            hits += (mers_by_L[2 * D] == res[4])
    print(f"   all-fives 6^D-1 versus Mersenne 2^(2D)-1: identical floor value in "
          f"{hits}/{checked} cases (Lean: mersenne_hits_allFives)")

    print("\nE2. Prefix-sharing coalescence: two-zone starts (gap shadow B=64, K=56, steered "
          "streak 56)")
    print("    with a D-digit prefix; M = lands on a Mersenne-core floor value, O = on an "
          "all-ones floor value, . = neither")
    ones_keys = set(results['all-ones'][0])
    s, K, rho = word_realizer(([1] * 7 + [0]) * 8)
    B, j = 64, K
    r = steering_residue(K, rho, j)
    Dr = list(range(8, 125, 4))
    print("    D = " + ' '.join(f"{D:>3}" for D in Dr))
    for name, mk in (("all-fives 6^D-1", all_fives),
                     ("51+fives 32*6^(D-2)-1", lambda D: 32 * 6 ** (D - 2) - 1),
                     ("all-ones", lambda D: const_block(1, D)),
                     ("(135)*", lambda D: periodic_block((1, 3, 5), D)),
                     ("fresh random odd-digit", lambda D: random_odd_digit(D, rng))):
        row = []
        for D in Dr:
            n0 = two_zone(B, K, j, s, r, 0, mk(D))
            res = run(n0)
            row.append('M' if res[4] in mers_keys else ('O' if res[4] in ones_keys else '.'))
        print(f"    {name:<24}" + ' '.join(f"{x:>3}" for x in row))
    return results


# ----------------------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------------------
def worked_examples():
    """The two instances kernel-checked in the Lean file (section 7)."""
    print("\nG. Worked two-zone instances (the Lean file checks the same numbers)")
    out = []
    # instance 1: gap shadow (1^7 0)^3, K = 21, steer j = 16, q = 21, prefix all-fives 6^12-1
    s, K, rho = word_realizer(([1] * 7 + [0]) * 3)
    B, j, q, P = 24, 16, 21, all_fives(12)
    r = steering_residue(K, rho, j)
    n0 = two_zone(B, K, j, s, r, q, P)
    HB, HJ = iterate(n0, B), iterate(n0, B + j)
    print(f"  s={s} B={B} K={K} rho={rho} j={j} r={r} q={q} P=6^12-1={P}")
    print(f"  n0={n0}  T^B={HB}  T^(B+j)={HJ}")
    assert HB // 6 ** K == P and HJ // 6 ** (K + j) == P >> (2 * j)
    res = log("worked two-zone 1", n0)
    out.append((n0, res))
    # instance 2: the -5 shadow 2^24 - 5 (word (110)^8), K = 16, steer j = 16,
    # prefix 135135135135135_6
    s, K, rho = word_realizer([1, 1, 0] * 8)
    B, j, q, P = 24, 16, 0, periodic_block((5, 3, 1), 15)
    r = steering_residue(K, rho, j)
    n0 = two_zone(B, K, j, s, r, q, P)
    HB, HJ = iterate(n0, B), iterate(n0, B + j)
    print(f"  s={s} B={B} K={K} rho={rho} j={j} r={r} q={q} P={P}")
    print(f"  n0={n0}  T^B={HB}  T^(B+j)={HJ}")
    assert HB // 6 ** K == P and HJ // 6 ** (K + j) == P >> (2 * j)
    res = log("worked two-zone 2", n0)
    out.append((n0, res))
    for n0, res in out:
        print(f"  frozen steps to 1 for {n0}: {res[5] + res[6]}")
    return out


def main():
    global BOOK
    ap = argparse.ArgumentParser()
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--dump', default=None, help='write one line per replayed start')
    args = ap.parse_args()
    BOOK = Book(args.dump)
    rng = random.Random(SEED)
    top = build_tables()
    print(f"Wave 13F exact script.  floor = 2^71 = {FLOOR}.  "
          f"max excursion of any start below 2^{SM}: {top} < 2^71")
    self_tests(args.quick)
    tree = section_tree(args.quick)
    section_density(args.quick, rng)
    section_periodic(args.quick)
    section_families(args.quick, rng, tree)
    section_budget(args.quick, rng)
    section_two_zone(args.quick, rng)
    section_search(args.quick, rng)
    section_census(args.quick, rng)
    worked_examples()

    print("\nF. Records over every start replayed in this run")
    g, label, n0 = BOOK.best_glide
    print(f"  best glide per bit: {g // 1000000}.{g % 1000000:06d}  [{label}]  n0 = "
          f"{show_int(n0)}")
    log("   record glide/bit", n0)
    g, label, n0 = BOOK.best_gain
    print(f"  best peak gain per bit: {g // 1000000}.{g % 1000000:06d}  [{label}]  n0 = "
          f"{show_int(n0)}")
    log("   record gain/bit", n0)
    print(f"\nreplayed starts: {BOOK.count} (all crossed below 2^71 and reached 1); "
          f"logged with naive + frozen re-verification: {BOOK.verified}")
    print(f"sha256 over (start, crossing step, crossing value, steps to 1): "
          f"{BOOK.sha.hexdigest()}")
    print("counterexample found: NO")
    print("OK")
    if BOOK.dump:
        BOOK.dump.close()
    return 0


if __name__ == '__main__':
    sys.exit(main())
