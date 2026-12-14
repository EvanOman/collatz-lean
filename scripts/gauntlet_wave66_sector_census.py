#!/usr/bin/env python3
"""Wave 66 gauntlet -- Calibrated Sector Census and Aperiodic-Word Loophole Test.

Conventions (Terras map T, parity word A of length S with K ones at positions
i_0 < ... < i_{K-1}):

    Q(A) = sum_j 3^(K-1-j) * 2^(i_j),   D = 2^S - 3^K,   x_A = Q(A) / D,
    b(A) = |D| / gcd(Q(A), |D|)         (the "sector" of the rational cycle of A).

b(A) is rotation invariant, and b(A) = 1 iff A is the parity word of an integer
cycle of 3n+1 (D > 0) or 3n-1 (D < 0).  The calibrated independence model says
that Q(A) mod |D| behaves like a uniform residue, i.e. for primitive necklaces

    E[# necklaces with b(A) = b] = (N_words / S) * phi(b) / |D|     (b | D),
    E[# necklaces with b(A) | b] = (N_words / S) * b / |D|.

Part 2A  exhaustive census, K = 5..20, both critical S, every pair with
         C(S, K) <= 500000 (all words enumerated, periodic words removed exactly).
Part 2A' exact transfer-matrix counts of #{A : m | Q(A)} over ALL C(S, K) words
         for every divisor m <= 600 of |D|, K = 5..53 (exact bias eps_m(K, S)).
Part 2B  exact-integer meet-in-the-middle census, K = 35..53, both signs.
         Every hit is re-verified with a full big-integer gcd(Q(A), |D|).
Part 2C  structured aperiodic / low-complexity word scan at the convergents
         K = 41, 53, 306, 665 against matched random controls.

All number theory (Q, D, gcd, factor verification, counts, Pearson statistics,
pass/fail gates) is exact int / Fraction arithmetic.  Floats are used only to
print p-values and z-scores.  Pure standard library; deterministic for a given --seed (default 66);
Part 2B uses a small process pool (--serial disables it).
"""

import math
import multiprocessing
import os
import random
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import repeat
from math import comb, gcd

SEED = 66
CAP_2A = 500000
Z_GATE = 5            # per-bin |z| gate (exact: (O-E)^2 <= Z_GATE^2 * E)
CHI_T = 12            # chi^2 gate (Laurent-Massart): chi2 <= df + 2 sqrt(df t) + 2 t,
                      # false-alarm probability <= exp(-t) per test (exact rational check)
WORKERS = 4           # process pool size for Part 2B (capped by the CPU count)

# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------

def crit_pairs(k_lo, k_hi):
    """Both critical S for each K: floor and ceil of K*log2(3), exactly."""
    out = []
    for K in range(k_lo, k_hi + 1):
        s_floor = (3 ** K).bit_length() - 1          # 2^S < 3^K
        out.append((K, s_floor + 1))                 # D > 0
        out.append((K, s_floor))                     # D < 0
    return out


def is_prime(n):
    """Deterministic Miller-Rabin (valid far beyond 2^81 with these bases)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor_small(n):
    """Trial division; only used for |D| < 2^33 (Part 2A) and sub-pairs."""
    out = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out.append(n)
    return out


def divisors(primes):
    ds = [1]
    for p, e in sorted(Counter(primes).items()):
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def phi(n, primes):
    out = n
    for p in set(primes):
        if n % p == 0:
            out = out // p * (p - 1)
    return out


_BLOCK = {}
_KEEP = {(20, 12), (20, 13), (22, 14), (24, 15)}     # large block lists kept in memory


def block(s, k):
    """All Q-values of words of length s and weight k (list of ints)."""
    key = (s, k)
    if key in _BLOCK:
        return _BLOCK[key]
    if k < 0 or k > s:
        out = []
    elif s == 0:
        out = [0]
    elif s <= 9:
        top = 1 << (s - 1)
        out = block(s - 1, k) + [3 * q + top for q in block(s - 1, k - 1)]
    else:
        h = s // 2
        out = []
        for ka in range(max(0, k - (s - h)), min(h, k) + 1):
            t = 3 ** (k - ka)
            right = [b << h for b in block(s - h, k - ka)]
            for a in block(h, ka):
                ta = t * a
                out += [ta + b for b in right]
    if s <= 12 or (s, k) in _KEEP:
        _BLOCK[key] = out
    return out


def decode(q, k):
    """Inverse of Q on a block: positions of the k ones (i_0 = v_2(Q), ...)."""
    pos = []
    p3 = 3 ** (k - 1)
    for _ in range(k):
        i = (q & -q).bit_length() - 1
        pos.append(i)
        q -= p3 << i
        p3 //= 3
    assert q == 0
    return pos


def is_primitive(mask, S, K):
    """False iff the length-S word `mask` is a proper power B^r."""
    g = gcd(S, K)
    full = (1 << S) - 1
    for r in range(2, g + 1):
        if g % r == 0:
            sh = S // r
            if ((mask << sh) | (mask >> (S - sh))) & full == mask:
                return False
    return True


def q_of_bits(bits):
    q = 0
    for i, b in enumerate(bits):
        if b:
            q = 3 * q + (1 << i)
    return q


# ---------------------------------------------------------------------------
# Display-only statistics (floats)
# ---------------------------------------------------------------------------

def chi2_sf(x, df):
    """Upper tail of chi-square (regularised incomplete gamma), display only."""
    if df <= 0:
        return 1.0
    a, x = df / 2.0, x / 2.0
    if x <= 0:
        return 1.0
    lg = math.lgamma(a)
    if x < a + 1:
        term = 1.0 / a
        tot = term
        n = a
        for _ in range(10000):
            n += 1
            term *= x / n
            tot += term
            if term < tot * 1e-15:
                break
        return max(0.0, 1.0 - tot * math.exp(-x + a * math.log(x) - lg))
    tiny = 1e-300
    b = x + 1 - a
    c = 1 / tiny
    d = 1 / b
    h = d
    for i in range(1, 10000):
        an = -i * (i - a)
        b += 2
        d = an * d + b
        d = tiny if abs(d) < tiny else d
        c = b + an / c
        c = tiny if abs(c) < tiny else c
        d = 1 / d
        delta = d * c
        h *= delta
        if abs(delta - 1) < 1e-15:
            break
    return math.exp(-x + a * math.log(x) - lg) * h


def pois_pmf(k, mu):
    if mu <= 0:
        return 1.0 if k == 0 else 0.0
    return math.exp(k * math.log(mu) - mu - math.lgamma(k + 1))


def pois_two_sided(k, mu):
    """min(1, 2 * min(P(X <= k), P(X >= k))) for X ~ Poisson(mu); display only."""
    if mu <= 0:
        return 1.0 if k == 0 else 0.0
    if mu > 5000:
        z = abs(k - mu) / math.sqrt(mu)
        return math.erfc(z / math.sqrt(2))
    lo = sum(pois_pmf(i, mu) for i in range(0, k + 1))
    hi = max(0.0, 1.0 - lo + pois_pmf(k, mu))
    return min(1.0, 2 * min(lo, hi))


def zscore(obs, exp):
    return (obs - exp) / math.sqrt(exp) if exp > 0 else 0.0


def fmt_fac(primes):
    return "*".join(("%d^%d" % (p, e)) if e > 1 else str(p)
                    for p, e in sorted(Counter(primes).items()))


# ---------------------------------------------------------------------------
# Shared sector test:  observed sector histogram vs  n * phi(b) / M,  b | M
# ---------------------------------------------------------------------------

def chi_ok(chi, df):
    """Exact check of chi <= df + 2 sqrt(df * CHI_T) + 2 CHI_T."""
    exc = chi - df - 2 * CHI_T
    return exc <= 0 or exc * exc <= 4 * df * CHI_T


class Gate:
    def __init__(self):
        self.fail = []
        self.checks = 0

    def check(self, ok, label):
        self.checks += 1
        if not ok:
            self.fail.append(label)


def sector_test(hist, n, M, primes, gate, label):
    """hist: {b: count} with b | M, sum = n.  Model: P(b) = phi(b) / M.

    Returns dict with exact Pearson chi^2 (bins with E >= 5 kept separate, all
    other sectors pooled into one tail bin), df, and the pooled-tail counts.
    """
    bins = []
    tail_o, tail_e = 0, Fraction(0)
    for b in divisors(primes):
        e = Fraction(n * phi(b, primes), M)
        o = hist.get(b, 0)
        if e >= 5:
            bins.append((b, o, e))
        else:
            tail_o += o
            tail_e += e
    assert sum(o for _, o, _ in bins) + tail_o == n
    chi = Fraction(0)
    worst = 0.0
    for b, o, e in bins:
        chi += (o - e) ** 2 / e
        worst = max(worst, abs(zscore(o, float(e))))
        gate.check((o - e) ** 2 <= Z_GATE ** 2 * e, "%s bin b=%d z" % (label, b))
    ncat = len(bins)
    if tail_e >= 5:
        chi += (tail_o - tail_e) ** 2 / tail_e
        ncat += 1
    df = max(ncat - 1, 0)
    if df > 0:
        gate.check(chi_ok(chi, df), "%s chi2" % label)
    # pooled deep tail: exact one-sided excess gate O <= E + 5 sqrt(E) + 5
    exc = tail_o - tail_e - 5
    gate.check(exc <= 0 or exc * exc <= 25 * tail_e, "%s deep-tail excess" % label)
    return {"chi": chi, "df": df, "tail_o": tail_o, "tail_e": tail_e,
            "worst": worst, "bins": bins}


# ---------------------------------------------------------------------------
# Part 2A -- exhaustive small-K sector census
# ---------------------------------------------------------------------------

_ALL_HIST = {}
_PRIM_HIST = {}


def all_hist(K, S):
    """Histogram {b(A): #words} over ALL C(S, K) words (exact)."""
    key = (K, S)
    if key not in _ALL_HIST:
        absd = abs((1 << S) - 3 ** K)
        h = S // 2
        cnt = Counter()
        for ka in range(max(0, K - (S - h)), min(h, K) + 1):
            t = 3 ** (K - ka)
            right = [b << h for b in block(S - h, K - ka)]
            for a in block(h, ka):
                ta = t * a
                cnt.update(map(gcd, [ta + b for b in right], repeat(absd)))
        assert sum(cnt.values()) == comb(S, K)
        _ALL_HIST[key] = Counter({absd // g: c for g, c in cnt.items()})
    return _ALL_HIST[key]


def prim_hist(K, S):
    """Histogram over primitive words: remove A = B^r exactly (b(B^r) = b(B))."""
    key = (K, S)
    if key not in _PRIM_HIST:
        h = Counter(all_hist(K, S))
        g = gcd(K, S)
        for r in range(2, g + 1):
            if g % r == 0:
                h.subtract(prim_hist(K // r, S // r))
        assert min(h.values()) >= 0
        _PRIM_HIST[key] = +h
    return _PRIM_HIST[key]


def part_2a(gate):
    print("=" * 100)
    print("PART 2A -- exhaustive sector census (all words, primitive necklaces), "
          "C(S,K) <= %d" % CAP_2A)
    print("=" * 100)
    pairs = [(K, S) for K, S in crit_pairs(5, 20) if comb(S, K) <= CAP_2A]
    skipped = [(K, S) for K, S in crit_pairs(5, 20) if comb(S, K) > CAP_2A]
    print("%-8s %-4s %-22s %8s | %-13s | %-34s | %-15s | %s" % (
        "(K,S)", "sign", "|D|", "N_neck", "gcd>1 o/e", "per-prime  p:obs/exp",
        "chi2/df (p)", "b=1 o/e ; min b"))
    tot_words = 0
    agg_g_o, agg_g_e = 0, Fraction(0)
    agg_one_o, agg_one_e = 0, Fraction(0)
    agg_chi, agg_df = Fraction(0), 0
    prime_cells = []
    tails = {10: [0, Fraction(0)], 100: [0, Fraction(0)], 1000: [0, Fraction(0)]}
    for K, S in pairs:
        D = (1 << S) - 3 ** K
        absd = abs(D)
        primes = factor_small(absd)
        wh = prim_hist(K, S)
        nwords = sum(wh.values())
        tot_words += comb(S, K)
        assert all(c % S == 0 for c in wh.values()), "necklace orbit size"
        nh = {b: c // S for b, c in wh.items()}
        n = nwords // S
        label = "2A(%d,%d)" % (K, S)
        res = sector_test(nh, n, absd, primes, gate, label)
        g_o = n - nh.get(absd, 0)
        g_e = Fraction(n * (absd - phi(absd, primes)), absd)
        agg_g_o += g_o
        agg_g_e += g_e
        one_o = nh.get(1, 0)
        one_e = Fraction(n, absd)
        agg_one_o += one_o
        agg_one_e += one_e
        agg_chi += res["chi"]
        agg_df += res["df"]
        cells = []
        for p in sorted(set(primes)):
            o = sum(c for b, c in nh.items() if (absd // b) % p == 0)
            e = Fraction(n, p)
            prime_cells.append((K, S, p, o, e))
            cells.append("%d:%d/%.1f" % (p, o, float(e)))
        for T in tails:
            tails[T][0] += sum(c for b, c in nh.items() if absd // b >= T)
            tails[T][1] += sum(Fraction(n * phi(b, primes), absd)
                               for b in divisors(primes) if absd // b >= T)
        chi_txt = ("%.2f/%d (%.3f)" % (float(res["chi"]), res["df"],
                                        chi2_sf(float(res["chi"]), res["df"]))
                   if res["df"] else "-")
        print("%-8s %-4s %-22s %8d | %5d/%-7.1f | %-34s | %-15s | %d/%.2g ; %d" % (
            "(%d,%d)" % (K, S), "+" if D > 0 else "-",
            fmt_fac(primes), n, g_o, float(g_e), " ".join(cells)[:34], chi_txt,
            one_o, float(one_e), min(nh)))
    print("skipped (C(S,K) > %d): %s" % (CAP_2A, " ".join("(%d,%d)" % p for p in skipped)))
    print("-- 2A aggregates over %d pairs, %d words enumerated exhaustively --" % (
        len(pairs), tot_words))
    print("   necklaces with gcd(Q,|D|) > 1 : obs %d vs exp %.2f  (z = %+.2f)" % (
        agg_g_o, float(agg_g_e), zscore(agg_g_o, float(agg_g_e))))
    gate.check((agg_g_o - agg_g_e) ** 2 <= Z_GATE ** 2 * agg_g_e, "2A aggregate gcd>1")
    pc_chi = sum((o - e) ** 2 / e for _, _, _, o, e in prime_cells if e >= 5)
    pc_df = sum(1 for c in prime_cells if c[4] >= 5)
    small_o = sum(o for _, _, _, o, e in prime_cells if e < 5)
    small_e = sum(e for _, _, _, o, e in prime_cells if e < 5)
    print("   per-prime cells (E >= 5)      : %d cells, chi2 = %.2f  (p = %.3f)" % (
        pc_df, float(pc_chi), chi2_sf(float(pc_chi), pc_df)))
    print("   per-prime cells (E < 5) pooled: obs %d vs exp %.2f  (Poisson p = %.3f)" % (
        small_o, float(small_e), pois_two_sided(small_o, float(small_e))))
    gate.check(chi_ok(pc_chi, pc_df), "2A per-prime chi2")
    print("   pooled sector chi2            : %.2f / %d df  (p = %.3f)" % (
        float(agg_chi), agg_df, chi2_sf(float(agg_chi), agg_df)))
    for T in sorted(tails):
        o, e = tails[T]
        print("   deep tail gcd(Q,|D|) >= %-5d  : obs %d vs exp %.3f  (Poisson p = %.3f)" % (
            T, o, float(e), pois_two_sided(o, float(e))))
        exc = o - e - 5
        gate.check(exc <= 0 or exc * exc <= 25 * e, "2A deep tail >= %d" % T)
    print("   integer cycles (b = 1)        : obs %d vs exp %.4f  (Poisson p = %.3f)" % (
        agg_one_o, float(agg_one_e), pois_two_sided(agg_one_o, float(agg_one_e))))
    return agg_one_o


# ---------------------------------------------------------------------------
# Part 2A' -- exact transfer-matrix census over ALL words, K = 5..53
# ---------------------------------------------------------------------------

TM_MAX_MOD = 600


def count_residues(K, S, m):
    """Exact #{words of length S, weight K : Q = r (mod m)} for every r."""
    rows = [[0] * m for _ in range(K + 1)]
    rows[0][0] = 1
    for i in range(S):
        t = pow(2, i, m)
        inv = [0] * m
        for r in range(m):
            inv[(3 * r + t) % m] = r
        for j in range(min(i, K - 1), max(0, K - (S - i)) - 1, -1):
            src = rows[j]
            dst = rows[j + 1]
            rows[j + 1] = [dst[r] + src[inv[r]] for r in range(m)]
            if j < K - (S - i - 1):
                rows[j] = [0] * m
    return rows[K]


def part_2a_tm(gate):
    print()
    print("=" * 100)
    print("PART 2A' -- exact transfer-matrix census over ALL C(S,K) words, K = 5..53, both signs:")
    print("  eps_m(K,S) = m * #{A : m | Q(A)} / C(S,K) - 1  for every divisor 1 < m <= %d of |D|"
          % TM_MAX_MOD)
    print("  (exact integer counts incl. periodic words; the sector law is eps = 0;\n"
          "   gate |eps| <= m (3/4)^K on every gcd(K,S) = 1 pair with K >= 12)")
    print("=" * 100)
    worst = {}
    ncell = 0
    words = 0
    for K, S in crit_pairs(5, 53):
        absd = abs((1 << S) - 3 ** K)
        primes = FACTORS[(K, S)] if (K, S) in FACTORS else None
        if primes is None:
            primes = []
            n = absd
            q = 5
            while q <= TM_MAX_MOD and n > 1:
                while n % q == 0:
                    primes.append(q)
                    n //= q
                q += 2
        small = [q for q in primes if q <= TM_MAX_MOD]
        for m in divisors(small):
            if m == 1 or m > TM_MAX_MOD:
                continue
            row = count_residues(K, S, m)
            total = comb(S, K)
            assert sum(row) == total
            eps = Fraction(m * row[0], total) - 1
            ncell += 1
            words += total
            key = ((K - 5) // 7, gcd(K, S) > 1)
            if abs(eps) > worst.get(key, (Fraction(-1),))[0]:
                worst[key] = (abs(eps), K, S, m, eps)
            if K >= 12 and gcd(K, S) == 1:
                gate.check(abs(eps) * 4 ** K <= m * 3 ** K, "2A' eps_%d(%d,%d)" % (m, K, S))
    print("   %d (pair, divisor) cells, %.3g words counted exactly" % (ncell, words))
    for band, alg in sorted(worst):
        _, K, S, m, eps = worst[(band, alg)]
        print("   K in [%2d,%2d], gcd(K,S) %s: max |eps| = %.3e at (K,S) = (%d,%d), m = %-3d  [m (3/4)^K = %.3e]" % (
            5 + 7 * band, 11 + 7 * band, "> 1" if alg else "= 1", abs(float(eps)), K, S, m,
            m * 0.75 ** K))
    for (K, S), ms in (((41, 65), (19, 29, 551)), ((41, 64), (23, 239, 529)),
                       ((53, 84), (11, 467))):
        txt = []
        for m in ms:
            row = count_residues(K, S, m)
            eps = Fraction(m * row[0], comb(S, K)) - 1
            spread = Fraction(m * (max(row) - min(row)), comb(S, K))
            txt.append("m=%d: eps=%+.2e, m*(max-min)/C=%.2e" % (m, float(eps), float(spread)))
        print("   (%d,%d): %s" % (K, S, "; ".join(txt)))


# ---------------------------------------------------------------------------
# Part 2B -- exact MITM sector census, K = 35..53
# ---------------------------------------------------------------------------

FACTORS = {
    (35, 56): [13, 778247, 2177087039],
    (35, 55): [139, 241, 1871, 223412591],
    (36, 58): [11, 137, 1090879, 84026491],
    (36, 57): [7, 23, 311, 119419368919],
    (37, 59): [5, 5, 5, 47, 2475787, 8674781],
    (37, 58): [263, 616173116879413],
    (38, 61): [7, 17, 1033, 20743, 374524783],
    (38, 60): [193, 458651, 2236003291],
    (39, 62): [11, 7369, 6897825847943],
    (39, 61): [5, 10555031, 33097243273],
    (40, 64): [5, 13, 499, 769, 24917, 10119313],
    (40, 63): [89, 32969589013507337],
    (41, 65): [19, 29, 17021, 44835377399],
    (41, 64): [23, 23, 239, 7237, 19701228121],
    (42, 67): [17, 2244409615186120807],
    (42, 66): [5, 7, 11, 11, 139, 4498297, 13456249],
    (43, 69): [5, 23, 21787, 104585240486117],
    (43, 68): [181, 313, 503, 1453, 799632373],
    (44, 70): [7, 41, 163, 9837019, 425525537],
    (44, 69): [73, 113, 1193, 468737, 85516241],
    (45, 72): [13, 3673, 186793, 198230552929],
    (45, 71): [5, 109297, 1085353605526247],
    (46, 73): [17, 192491569, 177790780231],
    (46, 72): [347, 14929, 10909147, 73267153],
    (47, 75): [63890213, 175146035340337],
    (47, 74): [119773, 4912441, 13085722271],
    (48, 77): [31, 2657, 866236288500930433],
    (48, 76): [5, 5, 23, 109, 131, 311, 2837, 8059, 72089],
    (49, 78): [431, 613, 629569, 378347894423],
    (49, 77): [29, 139, 21876358665043136381],
    (50, 80): [11, 13, 191, 251, 499, 9931, 36791, 392851],
    (50, 79): [7, 17, 17, 599, 2351, 39817321268743],
    (51, 81): [5, 71, 14303, 52024479480558217],
    (51, 80): [479, 4153, 474928023689356333],
    (52, 83): [7, 8423, 54448273735017386047],
    (52, 82): [19, 8707, 313249, 1094473, 28657457],
    (53, 85): [963226723, 20039290957242383],
    (53, 84): [11, 467, 11979433, 657030219467],
}
NAMED = ((35, 56), (39, 62), (41, 65), (46, 73), (53, 84))
WIDE_CAP = 10 ** 9          # largest modulus for the wide tier
DEEP_CAP = 10 ** 12         # largest p_max for the deep tier
WIDE_TARGET = 12000         # target expected hits, wide tier


def verify_factors():
    for (K, S), ps in FACTORS.items():
        absd = abs((1 << S) - 3 ** K)
        prod = 1
        for p in ps:
            assert is_prime(p), (K, S, p)
            prod *= p
        assert prod == absd, (K, S)
    assert sorted(FACTORS) == sorted(crit_pairs(35, 53))


def residue_table(vals, m):
    """{residue: value} plus {residue: [more values]} for colliding residues."""
    res = [q % m for q in vals]
    table = dict(zip(res, vals))
    extra = {}
    if len(table) != len(vals):
        for r, q in zip(res, vals):
            if table[r] != q:
                extra.setdefault(r, []).append(q)
    return table, extra


def mitm(K, S, m, sk, splits, rng, sub=None):
    """Exact MITM for words  P | M | T  with  Q(A) = 0 (mod m).

    P and T range over all words of block shape sk = (s, k) (or over two
    independent random subsets of size `sub`), M over `splits` distinct random
    middle words.  Returns (hist {b(A): count}, n_pairs, n_periodic); every hit
    is re-verified with a full big-integer gcd and proper powers B^r are
    removed exactly (they are counted in n_periodic).
    """
    absd = abs((1 << S) - 3 ** K)
    s1, k1 = sk
    sm, km = S - 2 * s1, K - 2 * k1
    assert 0 <= km <= sm
    full = block(s1, k1)
    if sub is not None and sub < len(full):
        P = rng.sample(full, sub)
        T = rng.sample(full, sub)
        ptab, pext = residue_table(P, m)
        ttab, text = residue_table(T, m)
    else:
        P = T = full
        ptab, pext = residue_table(P, m)
        ttab, text = ptab, pext
    tres = list(ttab)
    k2 = K - k1
    c = (-pow(2, s1, m) * pow(pow(3, k2, m), -1, m)) % m
    v = c * pow(2, sm, m) % m
    vinv = pow(v, -1, m)
    splits = min(splits, comb(sm, km))
    check_prim = gcd(K, S) > 1
    seen = set()
    hist = Counter()
    periodic = 0
    p3k2, p3k1 = 3 ** k2, 3 ** k1
    has = ptab.__contains__
    while len(seen) < splits:
        ones = tuple(sorted(rng.sample(range(sm), km)))
        if ones in seen:
            continue
        seen.add(ones)
        qm = 0
        mid_mask = 0
        for i in ones:
            qm = 3 * qm + (1 << i)
            mid_mask |= 1 << (s1 + i)
        base = p3k1 * qm
        u = c * base % m
        for key in filter(has, [(u + v * x) % m for x in tres]):
            tr = (key - u) * vinv % m
            for qt in [ttab[tr]] + text.get(tr, []):
                rest = (base + (qt << sm)) << s1
                for qp in [ptab[key]] + pext.get(key, []):
                    g = gcd(p3k2 * qp + rest, absd)
                    assert g % m == 0
                    if check_prim:
                        mask = mid_mask
                        for i in decode(qp, k1):
                            mask |= 1 << i
                        for i in decode(qt, k1):
                            mask |= 1 << (s1 + sm + i)
                        if not is_primitive(mask, S, K):
                            periodic += 1
                            continue
                    hist[absd // g] += 1
    return hist, len(P) * len(T) * splits, periodic


def _mitm_task(task):
    K, S, _tier, m, sk, splits, sub, run_seed = task
    hist, npairs, periodic = mitm(K, S, m, sk, splits, random.Random(run_seed), sub)
    return dict(hist), npairs, periodic


def run_tasks(tasks, serial):
    """Ordered results; a small process pool when available, else serial."""
    nproc = min(WORKERS, os.cpu_count() or 1)
    if serial or nproc < 2:
        return map(_mitm_task, tasks)
    try:
        pool = multiprocessing.Pool(nproc)
    except (OSError, ValueError, ImportError):
        return map(_mitm_task, tasks)
    with pool:
        return list(pool.imap(_mitm_task, tasks, chunksize=1))


def part_2b(gate, seed, serial):
    print()
    print("=" * 100)
    print("PART 2B -- exact MITM sector census, K = 35..53, both signs (primitive words only)")
    print("  tier W: modulus m = largest prime-power factor of |D| below %.0e" % WIDE_CAP)
    print("  tier D: modulus m = p_max (largest prime factor) when %.0e < p_max <= %.0e"
          % (WIDE_CAP, DEEP_CAP))
    print("  tier H: high-statistics replication of tier W with an independent family (K = 41, 53)")
    print("  model given m | Q:  P(b(A) = b) = phi(b) / (|D|/m),  b | |D|/m")
    print("  'alg' marks gcd(K,S) > 1, where D = prod_{d | gcd} Phi_d(2^(S/g), 3^(K/g)) splits")
    print("  algebraically (the independence model is NOT claimed there; reported, not gated)")
    print("=" * 100)
    verify_factors()
    print("%-8s %-3s %-4s %-13s %-9s | %-21s | %-44s | %-15s | %s" % (
        "(K,S)", "sgn", "tier", "modulus m", "pairs", "hits obs/exp (z)",
        "cofactor primes  p:obs/exp", "chi2/df (p)", "min b (log2 |D|/b) [periodic removed]"))
    detail = {}
    agg = {}
    cells = []
    unreachable = []
    pmax_done = 0
    tasks = []
    for K, S in crit_pairs(35, 53):
        primes = FACTORS[(K, S)]
        pp = sorted(p ** e for p, e in Counter(primes).items())
        pmax = max(primes)
        runs = []
        wide = [q for q in pp if q <= WIDE_CAP]
        if wide:
            runs.append(("W", wide[-1]))
        if WIDE_CAP < pmax <= DEEP_CAP:
            runs.append(("D", pmax))
        if wide and K in (41, 53):
            runs.append(("H", wide[-1]))
        if pmax > DEEP_CAP:
            unreachable.append((K, S))
        else:
            pmax_done += 1
        for tier, m in runs:
            if tier == "D":
                sk = (24, 15) if m > 5 * 10 ** 9 else (22, 14)
                n = comb(*sk)
                cap = (8 if K == 53 else 6) if (K, S) in NAMED else (2 if m > 10 ** 11 else 1)
                splits = max(1, min(cap, 220 * m // (n * n) + 1))
                sub = None
            else:
                sk = (20, (40 * K + S) // (2 * S)) if tier == "W" else (22, 14)
                n = comb(*sk)
                target = WIDE_TARGET if tier == "W" else 4 * WIDE_TARGET
                if 4 * n * n >= target * m:
                    splits = 4
                    sub = math.isqrt(target * m // splits) + 1
                    sub = None if sub >= n else sub
                else:
                    sub = None
                    splits = min(8 if tier == "W" else 5, target * m // (n * n) + 1)
            run_seed = seed * 1000003 + K * 10007 + S * 101 + "WDH".index(tier)
            tasks.append((K, S, tier, m, sk, splits, sub, run_seed))
    for task, (hist, npairs, periodic) in zip(tasks, run_tasks(tasks, serial)):
        K, S, tier, m = task[:4]
        primes = FACTORS[(K, S)]
        D = (1 << S) - 3 ** K
        absd = abs(D)
        alg = gcd(K, S) > 1
        if True:
            hits = sum(hist.values())
            hit_e = Fraction(npairs, m)
            cof = absd // m
            cprimes = list(primes)
            mm = m
            for p in sorted(set(primes)):
                while mm % p == 0:
                    mm //= p
                    cprimes.remove(p)
            label = "2B(%d,%d)%s" % (K, S, tier)
            g2 = Gate() if alg else gate
            res = sector_test(hist, hits, cof, cprimes, g2, label)
            g2.check((hits - hit_e) ** 2 <= Z_GATE ** 2 * hit_e + 25, label + " hit rate")
            a = agg.setdefault(alg, {"hit_o": 0, "hit_e": Fraction(0), "chi": Fraction(0),
                                     "df": 0, "tail_o": 0, "tail_e": Fraction(0), "runs": 0,
                                     "flag": 0})
            a["hit_o"] += hits
            a["hit_e"] += hit_e
            a["chi"] += res["chi"]
            a["df"] += res["df"]
            a["tail_o"] += res["tail_o"]
            a["tail_e"] += res["tail_e"]
            a["runs"] += 1
            a["flag"] += 1 if g2.fail else 0
            ctxt = []
            for p in sorted(set(cprimes)):
                o = sum(c for b, c in hist.items() if (cof // b) % p == 0)
                e = Fraction(hits, p)
                cells.append((alg, K, S, tier, p, o, e))
                if p < 10 ** 6:
                    ctxt.append("%d:%d/%.1f" % (p, o, float(e)))
            chi_txt = ("%.2f/%d (%.3f)" % (float(res["chi"]), res["df"],
                                            chi2_sf(float(res["chi"]), res["df"]))
                       if res["df"] else "-")
            bmin = min(hist) if hist else absd
            print("%-8s %-3s %-4s %-13d %-9.3g | %6d/%-8.1f(%+5.1f) | %-44s | %-15s | %d (%.1f)%s%s" % (
                "(%d,%d)" % (K, S), "+" if D > 0 else "-", tier, m, npairs, hits,
                float(hit_e), zscore(hits, float(hit_e)), " ".join(ctxt)[:44], chi_txt,
                bmin, math.log2(absd / bmin),
                (" [%d]" % periodic) if alg else "",
                "  alg" + ("-FLAG" if g2.fail else "") if alg else ""))
            detail[(K, S, tier)] = (m, cof, cprimes, hist, hits)
    for alg in (False, True):
        a = agg[alg]
        name = "gcd(K,S) > 1 (alg)" if alg else "gcd(K,S) = 1"
        print("-- 2B aggregates, %s: %d runs --" % (name, a["runs"]))
        print("   MITM hit rate                  : obs %d vs exp %.1f  (z = %+.2f)" % (
            a["hit_o"], float(a["hit_e"]), zscore(a["hit_o"], float(a["hit_e"]))))
        print("   pooled sector chi2             : %.2f / %d df  (p = %.3g)" % (
            float(a["chi"]), a["df"], chi2_sf(float(a["chi"]), a["df"])))
        big = [c for c in cells if c[0] == alg and c[6] >= 5]
        sml = [c for c in cells if c[0] == alg and c[6] < 5]
        pc = sum((o - e) ** 2 / e for *_, o, e in big)
        print("   cofactor-prime cells (E >= 5)  : %d cells, chi2 = %.2f  (p = %.3g), max |z| = %.2f" % (
            len(big), float(pc), chi2_sf(float(pc), len(big)),
            max(abs(zscore(o, float(e))) for *_, o, e in big)))
        so, se = sum(c[5] for c in sml), sum(c[6] for c in sml)
        print("   cofactor-prime cells (E < 5)   : obs %d vs exp %.2f  (Poisson p = %.3g)" % (
            so, float(se), pois_two_sided(so, float(se))))
        print("   pooled deep-tail sectors (E<5) : obs %d vs exp %.2f  (Poisson p = %.3g)" % (
            a["tail_o"], float(a["tail_e"]), pois_two_sided(a["tail_o"], float(a["tail_e"]))))
        if alg:
            print("   runs outside the gates         : %d / %d (reported, not gated)" % (
                a["flag"], a["runs"]))
        else:
            gate.check(chi_ok(pc, len(big)), "2B cofactor-prime chi2 (coprime)")
            gate.check((a["hit_o"] - a["hit_e"]) ** 2 <= Z_GATE ** 2 * a["hit_e"],
                       "2B aggregate hit rate (coprime)")
            exc = a["tail_o"] - a["tail_e"] - 5
            gate.check(exc <= 0 or exc * exc <= 25 * a["tail_e"], "2B pooled deep tail (coprime)")
    print("   p_max sector reached exactly in %d / 38 pairs; out of reach (p_max > %.0e): %s" % (
        pmax_done, DEEP_CAP, " ".join("(%d,%d)" % ks for ks in unreachable)))
    print("-- full divisor histograms, K = 41 and K = 53 (obs/exp, two-sided Poisson p) --")
    for key in sorted(detail):
        if key[0] not in (41, 53):
            continue
        m, cof, cprimes, hist, hits = detail[key]
        rows = []
        for b in divisors(cprimes):
            e = Fraction(hits * phi(b, cprimes), cof)
            o = hist.get(b, 0)
            if o or e >= Fraction(1, 100):
                rows.append("g=%d: %d/%.2f (p=%.2f)" % (
                    cof // b, o, float(e), pois_two_sided(o, float(e))))
        print("   (%d,%d) tier %s, m=%d, %d hits, g = gcd(Q,|D|)/m: %s" % (
            key[0], key[1], key[2], m, hits, "; ".join(rows)))
    return detail


# ---------------------------------------------------------------------------
# Part 2C -- structured aperiodic / low-complexity word scan
# ---------------------------------------------------------------------------

CONVERGENTS = ((41, 65), (53, 84), (306, 485), (665, 1054))
TRIAL_BOUND = 10 ** 6


def thue_morse(n):
    return bin(n).count("1") & 1


def rudin_shapiro(n):
    return bin(n & (n >> 1)).count("1") & 1


def paperfolding(n):
    n += 1
    return ((n // (n & -n)) >> 1) & 1


def toeplitz(n):
    n += 1
    return ((n & -n).bit_length() - 1) & 1


def mechanical(num, den, off, length):
    return [((off + i + 1) * num) // den - ((off + i) * num) // den for i in range(length)]


def swap_perturb(base, sel):
    """Weight-preserving perturbation: swap '10' -> '01' at sites where sel(i)."""
    w = list(base)
    i = 0
    n = len(w)
    while i < n - 1:
        if w[i] == 1 and w[i + 1] == 0 and sel(i):
            w[i], w[i + 1] = 0, 1
            i += 2
        else:
            i += 1
    return w


def necklace_key(bits):
    """Canonical rotation: least rotation among those starting a longest 0-run."""
    s = "".join(map(str, bits))
    n = len(s)
    ss = s + s
    run = 1
    while "0" * (run + 1) in ss:
        run += 1
    pat = "1" + "0" * run
    best = None
    i = ss.find(pat)
    while 0 <= i < n:
        cand = ss[i + 1:i + 1 + n]
        if best is None or cand < best:
            best = cand
        i = ss.find(pat, i + 1)
    return best


def small_primes(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(bound) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(range(i * i, bound + 1, i)))
    return [i for i in range(bound + 1) if sieve[i]]


def part_2c(gate, seed):
    print()
    print("=" * 100)
    print("PART 2C -- structured aperiodic / low-complexity words vs matched random controls")
    print("  model rate = 1 - prod_{p | D, p < %.0e} (1 - 1/p);  M = 2 n min|Q mod D| / |D| ~ Exp(1)"
          % TRIAL_BOUND)
    print("=" * 100)
    rng = random.Random(seed + 1)
    plist = small_primes(TRIAL_BOUND)
    tot_struct = 0
    for K, S in CONVERGENTS:
        D = (1 << S) - 3 ** K
        absd = abs(D)
        sp = [p for p in plist if absd % p == 0]
        rate = 1 - math.prod(Fraction(p - 1, p) for p in sp)
        base = mechanical(K, S, 0, S)
        assert sum(base) == K
        fams = []
        # F1: the Sturmian (mechanical) word of slope K/S at every phase
        fams.append(("Sturmian, all phases", [mechanical(K, S, off, S) for off in range(S)]))
        # F2: Beatty words with Fibonacci-tilted slope (K*233 + t) / (S*233)
        f2 = []
        for t in range(-232, 233):
            if t == 0:
                continue
            for off in (89 * abs(t), 144 * abs(t) + 55):
                w = mechanical(K * 233 + t, S * 233, off, S)
                if sum(w) == K:
                    f2.append(w)
        fams.append(("Beatty/Fib-tilted", f2))
        nph = 260
        for name, seq in (("Thue-Morse pert.", thue_morse),
                          ("Rudin-Shapiro pert.", rudin_shapiro),
                          ("Paperfolding pert.", paperfolding),
                          ("Toeplitz pert.", toeplitz)):
            fams.append((name, [swap_perturb(base, lambda i, h=h: seq(h + i))
                                for h in range(nph)]))
        allstruct = []
        seen_all = set()
        rows = []
        for name, words in fams:
            uniq = {}
            for w in words:
                assert sum(w) == K and len(w) == S
                uniq.setdefault(necklace_key(w), w)
            ws = list(uniq.values())
            for k_, w in uniq.items():
                if k_ not in seen_all:
                    seen_all.add(k_)
                    allstruct.append(w)
            rows.append((name, ws))
        rows.append(("ALL STRUCTURED", allstruct))
        n_all = len(allstruct)
        tot_struct += n_all
        ctrl_swap = [swap_perturb(base, lambda i: rng.random() < 0.5) for _ in range(n_all)]
        ctrl_unif = []
        for _ in range(n_all):
            ones = set(rng.sample(range(S), K))
            ctrl_unif.append([1 if i in ones else 0 for i in range(S)])
        rows.append(("ctrl: random swaps", ctrl_swap))
        rows.append(("ctrl: uniform words", ctrl_unif))
        print("(K,S)=(%d,%d) sign %s  |D| ~ 2^%.1f  primes<%.0e of D: %s  model gcd>1 rate %.4f" % (
            K, S, "+" if D > 0 else "-", math.log2(absd), TRIAL_BOUND,
            ",".join(map(str, sp)) or "none", float(rate)))
        print("   %-20s %6s | %-22s | %-30s | %-8s %-9s | %s" % (
            "family", "n", "gcd>1 obs/exp (z)", "smallest primes p:obs/exp", "M", "1-e^-M",
            "min b: log2(|D|/b)"))
        for name, ws in rows:
            n = len(ws)
            if n == 0:
                print("   %-20s %6d | (empty)" % (name, 0))
                continue
            gs = []
            mn = absd
            for w in ws:
                q = q_of_bits(w)
                r = q % absd
                mn = min(mn, r, absd - r)
                gs.append(gcd(q, absd))
            g1 = sum(1 for g in gs if g > 1)
            e = n * rate
            var = e * (1 - rate)
            z = (g1 - float(e)) / math.sqrt(float(var)) if var > 0 else 0.0
            pc = " ".join("%d:%d/%.1f" % (p, sum(1 for g in gs if g % p == 0), n / p)
                          for p in sp[:3])
            M = 2 * n * mn / absd
            gmax = max(gs)
            print("   %-20s %6d | %5d/%-8.1f (%+.2f) | %-30s | %-8.3f %-9.4f | %.1f" % (
                name, n, g1, float(e), z, pc, M, 1 - math.exp(-M), math.log2(gmax)))
            if var > 0 and n >= 100:
                gate.check((g1 - e) ** 2 <= Z_GATE ** 2 * var + 25, "2C(%d,%d) %s gcd rate" % (K, S, name))
            gate.check(mn > 0, "2C(%d,%d) %s: Q = 0 mod D (integer cycle!)" % (K, S, name))
            # near-cycle gate: P(min <= x) ~ 2 n x / D; flag only below 1e-6
            gate.check(2 * n * mn * 10 ** 6 >= absd, "2C(%d,%d) %s min|Q mod D|" % (K, S, name))
        assert n_all >= 500, "need >= 500 structured necklaces per convergent"
    return tot_struct


# ---------------------------------------------------------------------------

def main():
    args = sys.argv[1:]
    serial = "--serial" in args
    seed = int(args[args.index("--seed") + 1]) if "--seed" in args else SEED
    t0 = time.time()
    gate = Gate()
    cycles = part_2a(gate)
    part_2a_tm(gate)
    t1 = time.time()
    part_2b(gate, seed, serial)
    t2 = time.time()
    nstruct = part_2c(gate, seed)
    t3 = time.time()
    print()
    print("=" * 100)
    print("VERDICT")
    print("=" * 100)
    print("timings: 2A+2A' %.1fs, 2B %.1fs, 2C %.1fs, total %.1fs" % (
        t1 - t0, t2 - t1, t3 - t2, t3 - t0))
    print("exact gates evaluated: %d ; failed: %d" % (gate.checks, len(gate.fail)))
    for f in gate.fail:
        print("   GATE FAIL: " + f)
    print("2A integer cycles found (b = 1): %d   2C structured necklaces scanned: %d" % (
        cycles, nstruct))
    if gate.fail:
        print("RESULT: DEVIATION FROM THE CALIBRATED INDEPENDENCE MODEL DETECTED -- inspect above.")
        return 1
    print("RESULT: no deviation from the calibrated sector law (N/S) * phi(b)/|D| at the "
          "gates (|z| <= %d per bin, chi2 <= df + 2 sqrt(%d df) + %d) on every gcd(K,S) = 1 pair." % (Z_GATE, CHI_T, 2 * CHI_T))
    return 0


if __name__ == "__main__":
    sys.exit(main())
