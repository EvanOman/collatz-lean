#!/usr/bin/env python3
"""Wave 14D (Red-Team Wave 14): exact arithmetic companion to
Collatz/Wave14/Wave14RedTeam.lean.

Standard library only, exact integer / rational arithmetic throughout (no floats in any
check; floats appear only in printed summaries).  Peak RSS is reported at the end.

Conventions (as in the Lean development): a circuit is a pair (k, l) = (rise, fall) with
K = sum k, S = sum (k + l), D = 2^S - 3^K and

    F([])      = 0
    F(c :: cs) = 3^K(cs) * 2^k * (2^l - 1) + 2^(k+l) * F(cs).

A closed circuit path through the valley x satisfies D * (x + 1) = F.
"""
import itertools
import resource
import sys
import time
from fractions import Fraction
from math import comb, factorial, isqrt

T0 = time.time()
CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        print("FAILED:", msg)
        sys.exit(1)
    CHECKS += 1


# ---------------------------------------------------------------------------------------
# circuit words
# ---------------------------------------------------------------------------------------

def odds(w):
    return sum(k for k, _ in w)


def steps(w):
    return sum(k + l for k, l in w)


def fall_sum(w):
    f, kk = 0, 0
    for k, l in reversed(w):
        f = 3 ** kk * 2 ** k * (2 ** l - 1) + 2 ** (k + l) * f
        kk += k
    return f


def cut_den(w):
    return 2 ** steps(w) - 3 ** odds(w)


def defect(w):
    return fall_sum(w) - 2 * cut_den(w)


def crt_min_q(k0, l):
    if l % 2 == 0:
        return 3 * 2 ** k0
    if k0 % 2 == 1:
        return 2 ** k0
    return 5 * 2 ** k0


def crt_step(k0):
    return 6 * 2 ** k0


def rotation_fall_sums(w):
    """F of every rotation of w, by the O(1) update F(r ++ [c]) from F(c :: r)."""
    m = len(w)
    K, S = odds(w), steps(w)
    f = fall_sum(w)
    out = []
    for i in range(m):
        out.append(f)
        k, l = w[i]
        single = 2 ** k * (2 ** l - 1)
        num = f - 3 ** (K - k) * single
        assert num % 2 ** (k + l) == 0
        fr = num >> (k + l)
        f = 3 ** k * fr + 2 ** (S - k - l) * single
    assert f == out[0]
    return out


def is_primitive(w):
    m = len(w)
    for p in range(1, m):
        if m % p == 0 and w == w[:p] * (m // p):
            return False
    return True


# ---------------------------------------------------------------------------------------
# Strike 1a: reach of the below-crtMinQ filter; the interval filter is divisibility
# ---------------------------------------------------------------------------------------

def strike_1a():
    print("== Strike 1a: reach of the CRT quotient-gap filter")
    alphabet = [(k, l) for k in range(1, 5) for l in range(1, 5)]
    fired = passed = words = cycles = 0
    for m in range(1, 5):
        for w in itertools.product(alphabet, repeat=m):
            w = list(w)
            D = cut_den(w)
            if D <= 0:
                continue
            words += 1
            F = fall_sum(w)
            k0 = w[0][0]
            Krest = odds(w) - k0
            # crt_filter_reach / crt_corridor_pass, for every value of the last fall
            for l in range(1, 5):
                if F < crt_min_q(k0, l) * D:
                    fired += 1
                    check(3 ** Krest < 5 * D, "crt_filter_reach")
                else:
                    passed += 1
                if 5 * D <= 3 ** Krest:
                    check(crt_min_q(k0, l) * D <= F, "crt_corridor_pass")
            # valley_mod_gap_iff_not_dvd with the true last fall
            q0, st = crt_min_q(k0, w[-1][1]), crt_step(k0)
            below = F < q0 * D
            inside = False
            if not below:
                t = (F // D - q0) // st
                for tt in (t - 1, t, t + 1):
                    if tt >= 0 and (q0 + tt * st) * D < F < (q0 + (tt + 1) * st) * D:
                        inside = True
            check((below or inside) == (F % D != 0), "valley_mod_gap_iff_not_dvd")
            if F % D == 0:
                cycles += 1
                check(all(c == (1, 1) for c in w), "only trivial words divide")
    print(f"   {words} positive-sign words (m <= 4, k, l <= 4); filter fired {fired}, "
          f"silent {passed}; divisible words {cycles} (all trivial)")
    # threshold arithmetic of flat_exceeds_raw_floor
    check(8 * 5133837314 > 9 * 4563410945, "raw floor threshold")
    check(8 * 5133837313 <= 9 * 4563410945, "raw floor threshold is sharp")
    check(8 * 23 >= 9 * 5 * 4, "flat_passes_crt_min threshold (5 * 2^2 <= 8 m / 9)")


# ---------------------------------------------------------------------------------------
# Strike 1b: the flat family
# ---------------------------------------------------------------------------------------

def strip_table(kmax):
    """S(K) for every K <= kmax whose strip 8*3^K < 9*2^S, 3*2^S <= 4*3^K is non-empty."""
    tab = {}
    p3 = 1
    for K in range(kmax + 1):
        S = (8 * p3 // 9).bit_length() - 1
        while not 8 * p3 < 9 * 2 ** S:
            S += 1
        if 3 * 2 ** S <= 4 * p3:
            tab[K] = S
            check(not (8 * p3 < 9 * 2 ** (S - 1)) if S > 0 else True, "strip S unique (low)")
            check(not (3 * 2 ** (S + 1) <= 4 * p3), "strip S unique (high)")
        p3 *= 3
    return tab


def flat_words(tab, kmax):
    """Back-pointers of a flat word for every strip point (flat_exists)."""
    back = {0: None}
    for K in range(1, kmax + 1):
        if K not in tab:
            continue
        if K - 1 in back and tab[K] == tab[K - 1] + 2:
            back[K] = (1, 1)
        elif K - 2 in back and tab[K] == tab[K - 2] + 3:
            back[K] = (2, 1)
    return back


def build(back, K):
    w = []
    while K > 0:
        c = back[K]
        w.append(c)
        K -= c[0]
    w.reverse()
    return w


def verify_flat_word(w, K, S, primes=()):
    """All clauses of crt_gap_filter_systematic_failure that are checkable on one word."""
    m = len(w)
    check(odds(w) == K and steps(w) == S, "flat signature")
    D = 2 ** S - 3 ** K
    check(D > 0, "positive sign")
    check(is_primitive(w), "flat_primitive")
    check(K <= 2 * m, "flat_odds_le")
    Fs = rotation_fall_sums(w)
    worst = None
    divisible = 0
    for i, F in enumerate(Fs):
        check(8 * m * D <= 9 * F, "flat_rotation_quotient")
        if m >= 23:
            k0 = w[i][0]
            for l in (1, 2):
                check(crt_min_q(k0, l) * D <= F, "flat_passes_crt_min")
            check(5 * 2 ** k0 * D <= F, "flat_passes_crt_min (max)")
        r = Fraction(F, m * D)
        worst = r if worst is None else min(worst, r)
        divisible += F % D == 0
    for p in primes:
        check(D % p == 1, f"D = 1 mod {p}")
    return worst, divisible


def strike_1b():
    print("== Strike 1b: flat words pass the filter at every rotation")
    KMAX = 20000
    tab = strip_table(KMAX)
    back = flat_words(tab, KMAX)
    check(set(back) == set(tab), "flat_exists: every strip point carries a flat word")
    print(f"   strip points K <= {KMAX}: {len(tab)}, all reached by flat words")
    # cross-check the rotation update against direct evaluation
    w = build(back, 41)
    direct = [fall_sum(w[i:] + w[:i]) for i in range(len(w))]
    check(direct == rotation_fall_sums(w), "rotation update = direct evaluation")
    # every positive-sign strip point up to K = 600: full rotation check
    n = 0
    worst = None
    div = 0
    for K in sorted(tab):
        S = tab[K]
        if K == 0 or K > 600 or 2 ** S <= 3 ** K:
            continue
        w = build(back, K)
        for a in range(len(w) + 1):         # Flat: every prefix in the strip
            ka, sa = odds(w[:a]), steps(w[:a])
            check(tab.get(ka) == sa, "prefix in strip")
        r, d = verify_flat_word(w, K, S)
        check((d > 0) == (w == [(1, 1)]), "D | F only for the trivial word (1,1)")
        if len(w) >= 23:
            worst = r if worst is None else min(worst, r)
        div += d
        n += 1
    print(f"   {n} positive-sign strip signatures K <= 600 verified at every rotation; "
          f"min F/(m D) over words with m >= 23 = {float(worst):.4f} (bound 8/9 = 0.8889); "
          f"rotations with D | F: {div} (the trivial word (1,1))")
    return tab, back


# ---------------------------------------------------------------------------------------
# Strike 1c: congruence signatures evade every small-prime obstruction
# ---------------------------------------------------------------------------------------

def primes_with_pm1_dividing(L, bound=10 ** 4):
    out = []
    for p in range(5, bound):
        if L % (p - 1) == 0 and all(p % q for q in range(2, isqrt(p) + 1)):
            out.append(p)
    return out


def log2_3_bracket():
    """Exact rational bracket lo < log2(3) < hi from consecutive convergents."""
    lo, hi = Fraction(176251, 111202), Fraction(301994, 190537)
    check(2 ** 176251 < 3 ** 111202, "176251/111202 < log2 3")
    check(2 ** 301994 > 3 ** 190537, "log2 3 < 301994/190537")
    check(hi - lo == Fraction(1, 111202 * 190537), "consecutive convergents")
    return lo, hi


def strike_1c(tab, back):
    print("== Strike 1c: signatures K = 1 + L i, S = 2 + L j")
    for L in (4, 12, 60):
        ps = primes_with_pm1_dividing(L)
        pts = [K for K in sorted(tab)
               if K > 1 and K % L == 1 and tab[K] % L == 2 and 2 ** tab[K] > 3 ** K]
        check(len(pts) >= 2, f"L = {L}: strip congruence points exist")
        done = []
        for K in pts[:3]:
            S = tab[K]
            w = build(back, K)
            r, d = verify_flat_word(w, K, S, primes=ps)
            D = 2 ** S - 3 ** K
            C = 3 ** K // D
            check(C * D < 3 ** K and 3 <= C, "convergent-close: C D < 3^K")
            done.append((K, S, len(w), C, float(r), d))
        for K, S, m, C, r, d in done:
            print(f"   L = {L:3d} primes {ps}: (K, S) = ({K}, {S}), m = {m}, "
                  f"3^K / D >= {C}, min F/(m D) = {r:.4f}, rotations with D | F: {d}")
    # congruence identity for the census modulus L = 7920
    L = 7920
    ps = primes_with_pm1_dividing(L)
    check(ps[:7] == [5, 7, 11, 13, 17, 19, 23], "L = 7920 covers the census primes")
    for p in ps:
        for i in range(0, 40, 3):
            for j in range(0, 40, 3):
                check((pow(2, 2 + L * j, p) - pow(3, 1 + L * i, p)) % p == 1,
                      "cutDen_mod_prime_eq_one")
    print(f"   L = 7920: {len(ps)} primes below 10^4 with (p - 1) | L: {ps}")
    # first strip congruence point for L = 7920, located with an exact rational bracket
    lo, hi = log2_3_bracket()
    found = None
    for i in range(1, 400000):
        K = 1 + L * i
        S = (K * hi.numerator) // hi.denominator + 1          # S > K * hi > K * log2 3
        if S % L != 2:
            continue
        # 3 * 2^S <= 4 * 3^K  <=>  S - 2 < (K - 1) log2 3, implied by S - 2 < (K - 1) lo
        if S - 2 < (K - 1) * lo:
            found = (i, (S - 2) // L, K, S)
            break
    check(found is not None, "L = 7920: a strip congruence point exists below i = 4 * 10^5")
    i, j, K, S = found
    dlo, dhi = S - K * hi, S - K * lo
    check(0 < dlo, "L = 7920: positive sign")
    for p in ps:
        check((pow(2, S, p) - pow(3, K, p)) % p == 1, "L = 7920 point: D = 1 mod p")
    print(f"   L = 7920: first rigorous strip point (i, j) = ({i}, {j}), K = {K}, S = {S}, "
          f"S - K log2 3 in ({float(dlo):.5f}, {float(dhi):.5f})")


# ---------------------------------------------------------------------------------------
# Strike 1d: two perturbations
# ---------------------------------------------------------------------------------------

def strike_1d():
    print("== Strike 1d: two-perturbation words")
    ones = lambda n: [(1, 1)] * n
    # cocycle identity and vanishing on trivial blocks
    for n in range(0, 12):
        check(defect(ones(n)) == 0, "defectZ_ones")
    alphabet = [(k, l) for k in range(1, 4) for l in range(1, 4)]
    for a in itertools.product(alphabet, repeat=2):
        for b in itertools.product(alphabet, repeat=2):
            a_, b_ = list(a), list(b)
            check(defect(a_ + b_) == 3 ** odds(b_) * defect(a_) + 2 ** steps(a_) * defect(b_),
                  "defectZ_append")
    for k in range(1, 7):
        for l in range(1, 7):
            check(defect([(k, l)]) == 2 * 3 ** k - 2 ** k - 2 ** (k + l), "defectZ_singleton")
    # closed form
    for a in range(0, 4):
        for b in range(0, 4):
            for k1, l1, k2, l2 in itertools.product(range(1, 4), repeat=4):
                w = ones(a) + [(k1, l1)] + ones(b) + [(k2, l2)]
                d1 = 2 * 3 ** k1 - 2 ** k1 - 2 ** (k1 + l1)
                d2 = 2 * 3 ** k2 - 2 ** k2 - 2 ** (k2 + l2)
                check(defect(w) == 4 ** a * (3 ** (b + k2) * d1 + 2 ** (k1 + l1) * 4 ** b * d2),
                      "two_perturbation_defect")
    # the dichotomy-breaking family (1,1)(1,2)(1,1)^b(3,1)
    check(defect([(1, 2)]) == -4 and defect([(3, 1)]) == 30, "defects -4 and +30")
    trap = 0
    for b in range(0, 400):
        w = ones(1) + [(1, 2)] + ones(b) + [(3, 1)]
        check(3 ** odds(w) < 2 ** steps(w), "family: positive sign")
        for rot in (w, w[1:] + w[:1], w[-1:] + w[:-1]):
            check(defect(rot) > 0, "family: positive defect at start and perturbation cuts")
            D, F = cut_den(rot), fall_sum(rot)
            trap += D < F < 2 * D
        check(fall_sum(w) % cut_den(w) != 0, "family: no cycle (exact divisibility)")
    check(trap == 0, "family: the trap D < F < 2 D never fires")
    print("   family (1,1)(1,2)(1,1)^b(3,1), b < 400: positive sign, defect > 0 at three cuts, "
          "trap never fires, D never divides F")
    # exhaustive exact search: ones^a (k1,l1) ones^b (k2,l2)
    A, R = 24, 6
    pos = neg = 0
    hits_pos, hits_neg = [], []
    f1 = {n: 2 * (4 ** n - 3 ** n) for n in range(A + 1)}
    for a in range(A + 1):
        for b in range(A + 1):
            for k1, l1, k2, l2 in itertools.product(range(1, R + 1), repeat=4):
                if (k1, l1) == (1, 1) and (k2, l2) == (1, 1):
                    continue
                K = a + k1 + b + k2
                S = 2 * a + k1 + l1 + 2 * b + k2 + l2
                D = 2 ** S - 3 ** K
                # F(ones a ++ c1 ++ ones b ++ c2) by fallSum_append
                s2 = 2 ** k2 * (2 ** l2 - 1)
                tail = 3 ** k2 * f1[b] + 4 ** b * s2
                mid = 3 ** (b + k2) * 2 ** k1 * (2 ** l1 - 1) + 2 ** (k1 + l1) * tail
                F = 3 ** (k1 + b + k2) * f1[a] + 4 ** a * mid
                if D > 0:
                    pos += 1
                    if F % D == 0:
                        hits_pos.append((a, (k1, l1), b, (k2, l2)))
                elif D < 0:
                    neg += 1
                    if F % (-D) == 0:
                        hits_neg.append((a, (k1, l1), b, (k2, l2), F // D - 1))
    w = ones(3) + [(2, 3)] + ones(2) + [(3, 1)]
    K, S = odds(w), steps(w)
    check(fall_sum(w) == 3 ** (2 + 2 + 3) * f1[3] + 4 ** 3 * (
        3 ** 5 * 2 ** 2 * 7 + 2 ** 5 * (3 ** 3 * f1[2] + 4 ** 2 * 2 ** 3)), "append formula")
    check(hits_pos == [], "no positive two-perturbation cycle in the box")
    valleys = sorted({h[4] for h in hits_neg})
    check(-5 in valleys and -17 in valleys, "negative cycles -5 and -17 are recovered")
    print(f"   exhaustive box a, b <= {A}, k, l <= {R}: {pos} positive-sign words, "
          f"0 with D | F; {neg} negative-sign words, {len(hits_neg)} with D | F "
          f"(valleys {valleys})")


# ---------------------------------------------------------------------------------------
# Strike 2: 3n + d, grafting, 3n - 1 basins
# ---------------------------------------------------------------------------------------

def step_d(d, n):
    return n // 2 if n % 2 == 0 else 3 * n + d


def strike_2():
    print("== Strike 2: automaticity audit companions")
    # 3n + d, d in {5, 11, 13}
    for d, period in ((5, 4), (11, 8), (13, 5)):
        n, orbit = 1, []
        for _ in range(period):
            orbit.append(n)
            n = step_d(d, n)
        check(n == 1 and d not in orbit, f"3n+{d}: cycle through 1 avoiding the root")
        # scaled root tree: depth-j preimages of d are d * (depth-j preimages of 1)
        J, N = 40, 4000
        for start in range(1, N + 1):
            x, y = start, (start // d if start % d == 0 else None)
            for j in range(J + 1):
                lhs = x == d
                rhs = y == 1
                check(lhs == rhs, "scaled_root_tree_iff")
                x = step_d(d, x)
                if y is not None:
                    y = step_d(1, y)
        # positivity block at the root 1 (label d), none at the root d (labels d a)
        block = any(a % 2 == 1 and a % 3 != 0 and (2 ** k * a - d) % 3 == 0 and 2 ** k * a <= d
                    for a in range(1, d + 1) for k in range(1, d.bit_length() + 1))
        check(block, f"HasPositivityBlock {d}")
        check(all(2 ** k * d * a > d for a in range(1, 50) for k in range(1, 12)),
              "no blocked slot in the root-d tree")
    # 14B's iff on d < 400
    for d in range(1, 400, 2):
        if d % 3 == 0:
            continue
        block = any(a % 2 == 1 and a % 3 != 0 and (2 ** k * a - d) % 3 == 0 and 2 ** k * a <= d
                    for a in range(1, d + 1) for k in range(1, d.bit_length() + 1))
        check(block == (d != 1), "pos_odd_no_positivity_block_iff")
    print("   3n+5, 3n+11, 3n+13: second cycle through 1, scaled root trees to depth 40, "
          "positivity block present at root 1 and absent at root d")
    # grafting
    Dd = 12
    c = 2 ** Dd + 1
    graft = lambda n: c if n == c else step_d(1, n)
    for start in range(1, 6000):
        x = y = start
        for j in range(Dd + 1):
            check((x == 1) == (y == 1), "graft_root_tree_iff")
            x, y = graft(x), step_d(1, y)
    check(graft(c) == c and c != 1, "grafted fixed point")
    print(f"   graft at c = 2^{Dd} + 1: depth-{Dd} root tree of 1 unchanged on [1, 6000)")
    # 3n - 1: the 5-basin and the 17-basin meet every class
    def minus_root(n):
        seen = 0
        while n not in (1, 5, 17):
            n = n // 2 if n % 2 == 0 else 3 * n - 1
            seen += 1
            assert seen < 10 ** 4
        return n
    LIM = 40000
    roots = [0] + [minus_root(n) for n in range(1, LIM)]
    worst = 0
    for M in range(1, 97):
        for cl in range(M):
            n5 = next(n for n in range(101, LIM) if n % M == cl and roots[n] == 5)
            n17 = next(n for n in range(101, LIM) if n % M == cl and roots[n] == 17)
            worst = max(worst, n5, n17)
            check(n5 > 100 and n17 > 100, "both basins meet the class")
    print(f"   3n-1: 5-basin and 17-basin both meet every class mod M <= 96 above 100 "
          f"(largest first witness {worst})")
    # every period P <= 64: congruent mod P members of the two basins (periodic classifiers)
    for P in range(1, 65):
        n5 = next(n for n in range(1000, LIM) if roots[n] == 5)
        check(any(roots[n] == 17 and n % P == n5 % P for n in range(1000, LIM)),
              "periodic classifier collision")


# ---------------------------------------------------------------------------------------
# Strike 3: T13 vs T14 chain ceilings, three-log wall arithmetic
# ---------------------------------------------------------------------------------------

def closes(pref, base, c, m, F):
    return (c * m * (pref * m * (F + 1))) ** 2 * base ** m <= 4 ** F * 10000 ** m


def budget(pref, base, m, F, kmax):
    return (pref * m * (F + 1)) ** 2 * base ** m <= kmax ** 2 * 10000 ** m


def ceiling(pref, base, F, kmax=10 ** 105):
    """Largest m with all m' <= m closed inside the cutoff (monotone in m)."""
    m = 0
    while closes(pref, base, 82, m + 1, F) and budget(pref, base, m + 1, F, kmax):
        m += 1
    return m


def strike_3():
    print("== Strike 3a: T13 chain (41, 2.4286) against T14 chain (44, 2.4261)")
    T13, T14 = (41, 24286), (44, 24261)
    check(closes(*T14, 82, 64, 71) and not closes(*T14, 82, 65, 71), "T14 ceiling 64 at 2^71")
    check(closes(*T14, 82, 106, 100) and not closes(*T14, 82, 107, 100),
          "T14 ceiling 106 at 2^100")
    check(closes(*T13, 82, 64, 71) and not closes(*T13, 82, 65, 71), "T13 ceiling 64 at 2^71")
    check(closes(*T13, 82, 106, 100) and not closes(*T13, 82, 107, 100),
          "T13 ceiling 106 at 2^100")
    check(budget(*T14, 65, 71, 10 ** 105) and budget(*T14, 107, 100, 10 ** 105),
          "budgets inside the 10^105 window")
    for F in range(163):
        for m in range(261):
            check((not closes(*T14, 82, m, F)) or closes(*T13, 82, m, F),
                  "t14_no_gain_below_163")
    check(closes(*T14, 82, 201, 163) and not closes(*T13, 82, 201, 163)
          and closes(*T13, 82, 200, 163), "first gain at 2^163")
    check(closes(*T13, 82, 17, 36) and not closes(*T14, 82, 17, 36)
          and closes(*T14, 82, 16, 36), "loss at 2^36")
    for F, m13 in ((36, 17), (44, 27), (61, 50), (84, 83), (99, 105)):
        check(closes(*T13, 82, m13, F) and not closes(*T13, 82, m13 + 1, F)
              and closes(*T14, 82, m13 - 1, F) and not closes(*T14, 82, m13, F),
              "t14_loss_floors")
    first_gain = next(F for F in range(1, 400) if ceiling(*T14, F) > ceiling(*T13, F))
    losses = [F for F in range(1, 163) if ceiling(*T14, F) < ceiling(*T13, F)]
    check(first_gain == 163, "first floor with a T14 gain is 2^163")
    check(losses == [36, 44, 61, 84, 99], "floors below 2^163 where T14 closes fewer")
    print(f"   first floor where T14 closes more circuits than T13: 2^{first_gain}; "
          f"floors below it where T14 closes fewer: {losses}")
    print("   exact ceilings inside the 10^105 window:")
    print("   floor   T13   T14   T14 with prefactor 41")
    table = {}
    for F in (36, 71, 100, 150, 163, 200, 364, 365, 1000):
        a, b, c = ceiling(*T13, F), ceiling(*T14, F), ceiling(41, 24261, F)
        table[F] = (a, b, c)
        print(f"   2^{F:<5d} {a:5d} {b:5d} {c:5d}")
    check(table[71] == (64, 64, 64) and table[100] == (106, 106, 106), "no gain at 2^71, 2^100")
    check(table[36][:2] == (17, 16), "one circuit lost at 2^36")
    # what pair factor would the chain need to close a prescribed count at 2^71?
    need = {}
    for target in (65, 72, 117):
        lo_b, hi_b = 10000, 24261
        check(closes(44, lo_b, 82, target, 71) and not closes(44, hi_b, 82, target, 71),
              "pair-factor bisection bracket")
        while hi_b - lo_b > 1:
            mid = (lo_b + hi_b) // 2
            if closes(44, mid, 82, target, 71):
                lo_b = mid
            else:
                hi_b = mid
        need[target] = lo_b
        print(f"   to close {target} circuits at 2^71 the chain needs pair factor <= "
              f"{lo_b / 10000:.4f} (T14 has 2.4261)")
    check(need[65] < 24261 and need[72] < need[65] and need[117] < need[72],
          "required pair factors decrease")
    check((ceiling(*T14, 100) - ceiling(*T14, 71)) * 100 // 29 == 144,
          "1.44 circuits per bit of floor between 2^71 and 2^100")
    # per-circuit bases: 1.55759^2 <= 2.4261 < 1.55760^2, 1.55839^2 < 2.4286 <= 1.55840^2
    check(155759 ** 2 * 10000 <= 24261 * 10 ** 10 < 155760 ** 2 * 10000, "sqrt(2.4261)")
    check(155839 ** 2 * 10000 < 24286 * 10 ** 10 <= 155840 ** 2 * 10000, "sqrt(2.4286)")

    print("== Strike 3b: three-log wall arithmetic")
    # schwarzExponent₂ n W <= n * min(W, isqrt(2 n))
    for n in range(0, 260):
        for W in range(0, 50):
            se = sum(max(0, n - comb(T + 1, 2)) for T in range(1, W + 1))
            check(se <= n * min(W, isqrt(2 * n)), "schwarzExponent₂_le")
    # wall_L: (K1 + K2 + 1)^2 > 2 K1 K2 L for L <= 2
    for K1 in range(0, 120):
        for K2 in range(0, 120):
            check((K1 + K2 + 1) ** 2 > 2 * K1 * K2 * 2, "wall_L")
    # L = 3 is reachable by the two combinatorial constraints alone
    check((1 + 1 + 1) ** 2 <= 2 * 1 * 1 * 3 + 3 and (2 + 2 + 1) ** 2 > 2 * 2 * 2 * 3, "L = 3 edge")
    # wall_nat: with L >= 3, R3 >= 1 and 1492 L (2 R1 + R3) < 1000 s, s^2 <= 2 N,
    # N <= (R1+1)(R2+1)(R3+1), necessarily R2 >= 5
    worst = None
    for L in range(3, 8):
        for R1 in range(0, 30):
            for R3 in range(1, 30):
                for R2 in range(0, 12):
                    N = (R1 + 1) * (R2 + 1) * (R3 + 1)
                    s = isqrt(2 * N)
                    ok = 1492 * L * (2 * R1 + R3) < 1000 * s
                    if ok:
                        check(R2 >= 5, "wall_nat")
                        worst = R2 * L if worst is None else min(worst, R2 * L)
    check(worst is not None and worst >= 15, "kappa = R2 L >= 15 in the box")
    print(f"   box L <= 7, R1, R3 < 30, R2 < 12: least admissible kappa = R2 L is {worst}")
    # 2984/1000 < log 3 * e, from exact rational bounds
    e_lo = sum(Fraction(1, factorial(i)) for i in range(15))
    # log 3 = 2 atanh(1/2) = 2 sum (1/2)^(2i+1) / (2i+1), partial sums are lower bounds
    l3_lo = 2 * sum(Fraction(1, (2 * i + 1) * 2 ** (2 * i + 1)) for i in range(20))
    check(l3_lo * e_lo > Fraction(2984, 1000), "log 3 * e > 2.984")
    # constants of three_log_height_exponent_wall_large (k >= 100)
    l3_hi = l3_lo + 2 * Fraction(1, 41 * 2 ** 41) * Fraction(4, 3)      # geometric tail
    check(l3_lo > Fraction(10986, 10000) and l3_hi < Fraction(10987, 10000), "log 3 window")
    check(e_lo > Fraction(27182, 10000), "e > 2.7182")
    check(1 / (9 * e_lo) <= Fraction(409, 10000), "1/(9e) <= 0.0409")
    check(Fraction(409, 10000) + Fraction(1, 100) * 2 * l3_hi <= Fraction(629, 10000),
          "q log(1/q) <= 0.0629 for q <= 1/100")
    check(Fraction(10986, 10000) * 10000 == 2 * 5493, "5493 = 10986 / 2")
    check(4 * 1000 ** 2 * 5 <= (1492 * 3) ** 2, "wall_nat: R2 >= 5")
    check(4 * 1000 ** 2 * 45 <= (1492 * 9) ** 2, "wall_nat: R2 >= 45 when L >= 9")
    check(4 * 629 ** 2 * 171 <= (5493 * 3) ** 2, "wall_nat: R2 >= 171 when q k < 1")
    check(min(45 * 9, 171 * 3) == 405, "kappa >= 405")
    for K1 in range(0, 120):
        for K2 in range(0, 120):
            check((2 * (K1 + K2) + 1) ** 2 > 2 * K1 * K2 * 8, "wall_L9")
    # trade-off: gamma = log2(3) - 1, factor (1 + g)(1 + g - g / kappa)
    lo, hi = log2_3_bracket()
    g_lo, g_hi = lo - 1, hi - 1
    for kappa in (12, 15, 20, 100):
        check((1 + g_lo) * (1 + g_lo - g_hi / kappa) >= Fraction(24286, 10000),
              f"pair factor >= 2.4286 at kappa = {kappa}")
    check((1 + g_hi) * (1 + g_hi - g_lo / Fraction(111, 10)) < Fraction(24286, 10000),
          "a gain needs kappa < 11.1")
    check((1 + g_lo) * (1 + g_lo - g_hi / Fraction(1111, 100)) >= Fraction(24286, 10000),
          "no gain at kappa = 11.11")
    f15 = (1 + g_lo) * (1 + g_lo - g_hi / 15)
    print(f"   pair factor at kappa = 15: >= {float(f15):.5f} (T13 pair wall 2.4286, "
          f"T14 moving shift 2.4261); break-even kappa in (11.10, 11.11)")


def main():
    strike_1a()
    tab, back = strike_1b()
    strike_1c(tab, back)
    strike_1d()
    strike_2()
    strike_3()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"ALL EXACT CHECKS PASSED ({CHECKS} checks, {time.time() - T0:.1f} s, "
          f"peak RSS {rss / 1024:.0f} MiB)")
    check(rss < 1024 * 1024, "peak RSS below 1 GiB")


if __name__ == "__main__":
    main()
