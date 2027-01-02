#!/usr/bin/env python3
"""Wave 13E: two-switch / multi-type switch forcing at the Barina scale, Lean-identical floor
certificates, and valley-forced Q_g classification.

Everything is exact: Python `int` / `Fraction` and integer fixed-point interval arithmetic
with directed rounding.  No floats and no fixed-width integers are used anywhere (the
`array('I')` objects below hold list indices only, never arithmetic values).

Conventions (identical to `Collatz.Wave1.AdversarialBarriers`):
  * shortcut map  T_q(x) = x/2 (x even), (3x+q)/2 (x odd);
  * parity word w (1 = odd step), S = len(w), K = number of ones;
  * C(w) = ghostSum w, so 2^S y = 3^K x + q C(w) along w; D = 2^S - 3^K.

Parts (run all by default, or pass part names):
  sieve      primes p < 2^LIM with p | 2^(gS) - 3^(gK) at the convergents n = 23, 25, 27
             (segmented sieve, exact modular powers, worker processes)   [--lim=30 --workers=8]
  comm       non-consecutive standard-word switches: exact commutators, transposition counts,
             exact check of the multi-type increment formula on W_7
  barina     multi-type switch knapsack (interval k-tree) on n = 23, 25, 27, g | 6;
             Lean-identical floor certificate (P = 256), integer lift replays against 2^71,
             two-switch collision census        [--emit-lean prints the Lean programs]
  census     r-switch separation of words with M | C(w), all signatures S <= 12
  g2         the g = 2 all-words wall and where it fails
  classify   all cycles of 3n + (2^s - 3^k) of slope s/k and their gcd ladder
"""

import os
import sys
import time
from array import array
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from multiprocessing import Pool

BARINA = 1 << 71
PREC = 256                # fractional bits of the Lean interval evaluator (`runItv 256`)
ONE = 1 << PREC
CF_PREC = 640             # precision used only to extract the partial quotients of log2 3
T0 = time.time()


def log(msg=""):
    print(msg, flush=True)


def opt(name, default):
    for a in sys.argv[1:]:
        if a.startswith(f"--{name}="):
            return int(a.split("=", 1)[1])
    return default


# ---------------------------------------------------------------------------
# Core exact helpers
# ---------------------------------------------------------------------------

def ghost_sum(word):
    """C(w), computed from the right exactly as the Lean `ghostSum` recursion."""
    c, mul = 0, 1
    for b in reversed(word):
        if b:
            c = mul + 2 * c
            mul *= 3
        else:
            c = 2 * c
    return c


def wstr(word):
    return "".join("1" if b else "0" for b in word)


def is_primitive(word):
    n = len(word)
    return all(word[t:] + word[:t] != word for t in range(1, n) if n % t == 0)


def has_balanced_rotation(word, g):
    S, K = len(word), sum(word)
    if S % g or K % g:
        return False
    s, k = S // g, K // g
    for j in range(s):
        r = word[j:] + word[:j]
        if all(sum(r[i * s:(i + 1) * s]) == k for i in range(g)):
            return True
    return False


def orbit_word(x, q, steps):
    w = []
    for _ in range(steps):
        if x & 1:
            w.append(1)
            x = (3 * x + q) >> 1
        else:
            w.append(0)
            x >>= 1
    return tuple(w), x


def small_factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def fstr(n):
    return " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in small_factor(n).items()) or "1"


def cf_log2_3(terms=40):
    """Exact partial quotients of log2(3) from rigorous integer enclosures of ln 2, ln 3."""
    one = 1 << CF_PREC

    def atanh_inv(n):
        tot, term, n2, m = 0, one // n, n * n, 0
        while term > 0:
            tot += term // (2 * m + 1)
            term //= n2
            m += 1
        return tot, m
    a3, m3 = atanh_inv(3)
    a5, m5 = atanh_inv(5)
    err = 4 * (m3 + m5) + 16
    ln2 = (2 * a3, 2 * a3 + err)
    ln3 = (2 * a3 + 2 * a5, 2 * a3 + 2 * a5 + 2 * err)
    lo, hi = (ln3[0], ln2[1]), (ln3[1], ln2[0])
    cf = []
    for _ in range(terms):
        a1, a2 = lo[0] // lo[1], hi[0] // hi[1]
        if a1 != a2:
            break
        cf.append(a1)
        nlo, nhi = (hi[1], hi[0] - a1 * hi[1]), (lo[1], lo[0] - a1 * lo[1])
        if nlo[1] <= 0 or nhi[1] <= 0:
            break
        lo, hi = nlo, nhi
    return cf


# ---------------------------------------------------------------------------
# Straight-line words
# ---------------------------------------------------------------------------

class Node:
    """Straight-line word: a bit, a concatenation, or a power."""
    __slots__ = ("kind", "a", "b", "n", "s", "k", "name", "_tri")

    def __init__(self, kind, a=None, b=None, n=0, name=None):
        self.kind, self.a, self.b, self.n, self.name = kind, a, b, n, name
        if kind == "bit":
            self.s, self.k = 1, a
        elif kind == "cat":
            self.s, self.k = a.s + b.s, a.k + b.k
        else:
            self.s, self.k = a.s * n, a.k * n
        self._tri = {}


def cat(*nodes):
    out = nodes[0]
    for x in nodes[1:]:
        out = Node("cat", out, x)
    return out


def power(a, n):
    return a if n == 1 else Node("pow", a, None, n)


def tri_cat(t1, t2, M):
    """(2^s, 3^k, C) mod M of a concatenation: C(uv) = 3^kv C(u) + 2^su C(v)."""
    return (t1[0] * t2[0] % M, t1[1] * t2[1] % M, (t2[1] * t1[2] + t1[0] * t2[2]) % M)


def tri(node, M):
    t = node._tri.get(M)
    if t is not None:
        return t
    if node.kind == "bit":
        t = (2 % M, 3 % M, 1 % M) if node.a else (2 % M, 1 % M, 0)
    elif node.kind == "cat":
        t = tri_cat(tri(node.a, M), tri(node.b, M), M)
    else:
        base, n = tri(node.a, M), node.n
        t = None
        while n:
            if n & 1:
                t = base if t is None else tri_cat(t, base, M)
            base = tri_cat(base, base, M)
            n >>= 1
    node._tri[M] = t
    return t


def tri_list(nodes, M):
    t = None
    for nd in nodes:
        t = tri(nd, M) if t is None else tri_cat(t, tri(nd, M), M)
    return t


def letters(node, start, count):
    """The letters of the word at positions [start, start+count), without expanding it."""
    out = []

    def rec(nd, lo, hi):
        if lo >= hi:
            return
        if nd.kind == "bit":
            out.append(nd.a)
        elif nd.kind == "cat":
            sa = nd.a.s
            if lo < sa:
                rec(nd.a, lo, min(hi, sa))
            if hi > sa:
                rec(nd.b, max(lo, sa) - sa, hi - sa)
        else:
            sa = nd.a.s
            i = lo // sa
            while i * sa < hi:
                rec(nd.a, max(lo, i * sa) - i * sa, min(hi, (i + 1) * sa) - i * sa)
                i += 1
    rec(node, start, min(start + count, node.s))
    return tuple(out)


def full(node):
    return letters(node, 0, node.s)


def expand_to(node, stop):
    """Left-to-right list of maximal sub-nodes whose name is in `stop`."""
    if node.name in stop:
        return [node]
    if node.kind == "cat":
        return expand_to(node.a, stop) + expand_to(node.b, stop)
    if node.kind == "pow":
        return expand_to(node.a, stop) * node.n
    raise ValueError("reached a bit without hitting a stop node")


def standard_words(cf, top):
    """W[-1] = 0, W[0] = 1, W[i] = W[i-1]^(a_i) W[i-2]: the standard (mechanical) words of
    the convergents of log2 3, with (k_i, s_i) the i-th convergent."""
    W = {-1: Node("bit", 0, name=-1), 0: Node("bit", 1, name=0)}
    for i in range(1, top + 1):
        nd = Node("cat", power(W[i - 1], cf[i]), W[i - 2])
        nd.name = i
        W[i] = nd
    return W


def slp_program(nodes):
    """Compile a list of SLP nodes (concatenated left to right) into instructions
    `bit b` / `cat i j` with backward offsets (0 = most recent value); the Lean `Ins`."""
    prog = []
    index = {}

    def emit(ins):
        prog.append(ins)
        return len(prog) - 1

    def ref(i):
        return len(prog) - 1 - i

    def comp(nd):
        if id(nd) in index:
            return index[id(nd)]
        if nd.kind == "bit":
            i = emit(("bit", nd.a))
        elif nd.kind == "cat":
            ia = comp(nd.a)
            ib = comp(nd.b)
            i = emit(("cat", ref(ia), ref(ib)))
        else:
            base = comp(nd.a)
            acc = None
            n = nd.n
            while n:
                if n & 1:
                    acc = base if acc is None else emit(("cat", ref(acc), ref(base)))
                n >>= 1
                if n:
                    base = emit(("cat", ref(base), ref(base)))
            i = acc
        index[id(nd)] = i
        return i

    acc = None
    for nd in nodes:
        i = comp(nd)
        acc = i if acc is None else emit(("cat", ref(acc), ref(i)))
    if acc != len(prog) - 1:              # the result must be the most recent value
        acc = emit(("cat", ref(acc), ref(emit_empty(prog))))
    return prog


def emit_empty(prog):
    raise AssertionError("program result is not the last instruction")


def run_program(prog, M):
    """Reference evaluator of the Lean `runTri`: (S, K, 2^S mod M, 3^K mod M, C mod M)."""
    env = []
    for ins in prog:
        if ins[0] == "bit":
            v = (1, 1, 2 % M, 3 % M, 1 % M) if ins[1] else (1, 0, 2 % M, 1 % M, 0)
        else:
            u, w = env[-1 - ins[1]], env[-1 - ins[2]]
            v = (u[0] + w[0], u[1] + w[1], u[2] * w[2] % M, u[3] * w[3] % M,
                 (w[3] * u[4] + u[2] * w[4]) % M)
        env.append(v)
    return env[-1]


# --- the Lean interval evaluator `runItv P`, mirrored instruction by instruction ---------
# summary = (S, K, lo, hi, gam, pmin) in units of 2^-PREC:
#   lo <= 3^K/2^S <= hi,  gam <= C/2^S,  pmin <= 3^(k_j)/2^j for every prefix length j <= S.

def itv_bit(b):
    if b:
        return (1, 1, 3 * ONE // 2, (3 * ONE + 1) // 2, ONE // 2, ONE)
    return (1, 0, ONE // 2, (ONE + 1) // 2, 0, ONE // 2)


def itv_cat(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] * v[2] // ONE, u[3] * v[3] // ONE + 1,
            v[2] * u[4] // ONE + v[4], min(u[5], u[2] * v[5] // ONE))


def run_itv(prog):
    env = []
    for ins in prog:
        if ins[0] == "bit":
            v = itv_bit(ins[1])
        else:
            v = itv_cat(env[-1 - ins[1]], env[-1 - ins[2]])
        env.append(v)
    return env[-1]


def itv_floor(t):
    """Largest F accepted by the Lean check `F * 2^P * (2^P - lo) <= pmin * gam` (needs
    hi < 2^P).  Every state of the rational cycle is then >= F."""
    assert t[3] < ONE, "word is not falling"
    return (t[5] * t[4]) // (ONE * (ONE - t[2]))


def lean_program(prog, per_line=8):
    toks = []
    for ins in prog:
        toks.append(f".bit {'true' if ins[1] else 'false'}" if ins[0] == "bit"
                    else f".cat {ins[1]} {ins[2]}")
    lines = []
    for i in range(0, len(toks), per_line):
        lines.append("  " + ", ".join(toks[i:i + per_line]))
    return "[\n" + ",\n".join(lines) + "]"


# ---------------------------------------------------------------------------
# Part `sieve`: primes of 2^(gS) - 3^(gK) below 2^LIM at n = 23, 25, 27
# ---------------------------------------------------------------------------

def convergents(cf, top):
    ks = {-1: (0, 1), 0: (1, 1)}
    for i in range(1, top + 1):
        ks[i] = (cf[i] * ks[i - 1][0] + ks[i - 2][0], cf[i] * ks[i - 1][1] + ks[i - 2][1])
    return ks


def base_primes(limit):
    s = bytearray([1]) * (limit + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(3, limit + 1) if s[i]]


def sieve_segment(args):
    """Primes p in [lo, hi) (lo odd, lo >= 5) and, for n in (23, 25, 27), the multiplicative
    order o | 12 of r_n = 2^(S_n) 3^(-K_n) mod p when r_n^12 = 1.  Then p | 2^(gS_n) - 3^(gK_n)
    iff o | g.  r_24..r_27 follow from r_22, r_23 by the convergent recurrence."""
    lo, hi, bp, K22, S22, K23, S23, a24, a25, a26, a27 = args
    n = (hi - lo + 1) // 2
    sv = bytearray([1]) * n
    for q in bp:
        if q * q >= hi:
            break
        st = max(q * q, ((lo + q - 1) // q) * q)
        if st % 2 == 0:
            st += q
        i0 = (st - lo) // 2
        if i0 < n:
            sv[i0::q] = bytearray(len(range(i0, n, q)))
    out = []
    cnt = 0
    i = sv.find(1)
    while i >= 0:
        p = lo + 2 * i
        e = p - 1
        r22 = pow(2, S22 % e, p) * pow(3, e - K22 % e, p) % p
        r23 = pow(2, S23 % e, p) * pow(3, e - K23 % e, p) % p
        r24 = pow(r23, a24, p) * r22 % p
        r25 = pow(r24, a25, p) * r23 % p
        r26 = pow(r25, a26, p) * r24 % p
        r27 = pow(r26, a27, p) * r25 % p
        for nn, r in ((23, r23), (25, r25), (27, r27)):
            r2 = r * r % p
            r6 = r2 * r2 % p * r2 % p
            if r6 * r6 % p == 1:
                o = next(d for d in (1, 2, 3, 4, 6, 12) if pow(r, d, p) == 1)
                out.append((nn, p, o))
        cnt += 1
        i = sv.find(1, i + 1)
    return cnt, out


def part_sieve(cf):
    lim_bits = opt("lim", 30)
    workers = opt("workers", max(1, min(8, (os.cpu_count() or 2) - 2)))
    LIM = 1 << lim_bits
    log("=" * 78)
    log(f"PART sieve: primes p < 2^{lim_bits} of 2^(gS) - 3^(gK), n = 23, 25, 27 "
        f"({workers} worker processes)")
    ks = convergents(cf, 27)
    for n in (23, 25, 27):
        log(f"  n={n}: (K, S) = {ks[n]}")
    t = time.time()
    bp = base_primes(isqrt(LIM) + 1)
    SEG = 1 << 22
    tasks = []
    for lo in range(1, LIM, SEG):
        a = max(lo, 5)
        tasks.append((a if a % 2 else a + 1, min(lo + SEG, LIM), bp, ks[22][0], ks[22][1],
                      ks[23][0], ks[23][1], cf[24], cf[25], cf[26], cf[27]))
    tot, hits = 0, []
    if workers > 1:
        with Pool(workers) as pool:
            for cnt, out in pool.imap_unordered(sieve_segment, tasks, chunksize=1):
                tot += cnt
                hits += out
    else:
        for tk in tasks:
            cnt, out = sieve_segment(tk)
            tot += cnt
            hits += out
    hits.sort()
    log(f"  {tot} primes in [5, 2^{lim_bits}) tested [{time.time() - t:.1f}s]")
    res = {}
    for n in (23, 25, 27):
        K, S = ks[n]
        rows = []
        for (m, p, o) in hits:
            if m != n:
                continue
            # independent exact recheck with full exponents, and the exact p-adic valuation
            assert pow(2, o * S, p) == pow(3, o * K, p)
            assert all(pow(2, d * S, p) != pow(3, d * K, p) for d in (1, 2, 3, 4, 6, 12) if d < o)
            v = 1
            while pow(2, o * S, p ** (v + 1)) == pow(3, o * K, p ** (v + 1)):
                v += 1
            rows.append((p, o, v))
        res[n] = rows
        log(f"  n={n}: (p, order of 2^S/3^K mod p, v_p(2^(oS) - 3^(oK))): {rows}")
        for g in (1, 2, 3, 4, 6, 12):
            ps = [p for (p, o, v) in rows if g % o == 0]
            bits = sum(p.bit_length() for p in ps)
            new = [p for p in ps if p >= 1 << 24]
            log(f"      g={g:2d}: {len(ps)} primes (about {bits} bits); beyond Wave 12E's 2^24: {new}")
    return res, lim_bits


# ---------------------------------------------------------------------------
# Part `comm`: non-consecutive standard-word switches
# ---------------------------------------------------------------------------

def transposition_distance(a, b):
    """Minimal number of adjacent letter transpositions turning a into b (same length and
    number of ones): sum of |p_i - p'_i| over the sorted positions of the ones."""
    pa = [i for i, x in enumerate(a) if x]
    pb = [i for i, x in enumerate(b) if x]
    assert len(a) == len(b) and len(pa) == len(pb)
    return sum(abs(x - y) for x, y in zip(pa, pb))


_SITE_VARIANT_CACHE = {}


def site_variant(W, mask, cache=None):
    """The W_5 occurrence with switch set `mask` (bit 0: type D = (W_1, W_3) inside the first
    W_4; bit 1: type B = (W_2, W_4); bit 2: type A = (W_4, W_3), Wave 12E's switch).
    W_5 = [W_3 W_3] [W_2 W_4] [W_4 W_3]  with  W_3 W_3 = W_2 W_2 [W_1 W_3]."""
    target_cache = _SITE_VARIANT_CACHE if cache is None else cache
    key = (id(W[5]), mask)
    if key in target_cache:
        return target_cache[key]
    P, Q, R, W1 = W[4], W[3], W[2], W[1]
    if mask == 0:
        nd = W[5]
    else:
        x1 = cat(R, R, Q, W1) if mask & 1 else cat(Q, Q)
        x2 = cat(P, R) if mask & 2 else cat(R, P)
        x3 = cat(Q, P) if mask & 4 else cat(P, Q)
        nd = cat(x1, x2, x3)
    target_cache[key] = nd
    return nd


def switch_types(W):
    """(tag, u, v, letters before u inside W_5, odd steps after v inside W_5,
    kappa = C(vu) - C(uv))."""
    P, Q, R, W1 = W[4], W[3], W[2], W[1]
    out = []
    for tag, u, v, pre in (("D", W1, Q, 2 * R.s), ("B", R, P, 2 * Q.s), ("A", P, Q, 2 * P.s)):
        wu, wv = full(u), full(v)
        kappa = ghost_sum(wv + wu) - ghost_sum(wu + wv)
        # Lean `ghostSum_commutator`: C(vu) - C(uv) = D_v C(u) - D_u C(v)
        assert kappa == (2 ** v.s - 3 ** v.k) * ghost_sum(wu) - (2 ** u.s - 3 ** u.k) * ghost_sum(wv)
        after = W[5].k - (sum(letters(W[5], 0, pre)) + u.k + v.k)
        out.append((tag, u, v, pre, after, kappa))
    return out


def part_comm(cf):
    log("=" * 78)
    log("PART comm: non-consecutive standard-word switches (exact)")
    W = standard_words(cf, 9)
    log("  standard words W_i = W_(i-1)^(a_i) W_(i-2): "
        + ", ".join(f"W_{i}=({W[i].k},{W[i].s})" for i in range(0, 9)))
    log("  switch u v -> v u for u = W_j, v = W_i (j < i):  kappa = C(vu) - C(uv), "
        "t = adjacent letter transpositions between uv and vu")
    for i in range(2, 9):
        for j in range(max(0, i - 4), i):
            wu, wv = full(W[j]), full(W[i])
            kappa = ghost_sum(wv + wu) - ghost_sum(wu + wv)
            assert kappa == (2 ** W[i].s - 3 ** W[i].k) * ghost_sum(wu) \
                - (2 ** W[j].s - 3 ** W[j].k) * ghost_sum(wv)
            t = transposition_distance(wu + wv, wv + wu)
            ham = sum(1 for a, b in zip(wu + wv, wv + wu) if a != b)
            pure = abs(kappa) & (abs(kappa) - 1) == 0
            if i - j == 1:
                assert t == 1 and abs(kappa) == 2 ** (W[i].s + W[j].s - 2)
            if i - j == 2:
                assert t == cf[i]            # W_(i-2) crosses a_i copies of W_(i-1)
            log(f"      (W_{j}, W_{i}): kappa = {'-' if kappa < 0 else '+'}2^{abs(kappa).bit_length() - 1}"
                f"{'' if pure else '.. (not a power of two)'} = {kappa if abs(kappa) < 10 ** 12 else str(kappa)[:14] + '...'}"
                f", t = {t}, Hamming distance {ham}")
    # exact check of the three-type increment formula on W_7 (485 letters, all masks)
    types = switch_types(W)
    for (tag, u, v, pre, after, kappa) in types:
        log(f"  type {tag}: u = ({u.k},{u.s}), v = ({v.k},{v.s}), offset {pre} in W_5, "
            f"kappa = {kappa} ({'2^' + str(kappa.bit_length() - 1) if kappa & (kappa - 1) == 0 else 'not a power of two'})")
    assert all(full(site_variant(W, m)) != full(W[5]) for m in range(1, 8))
    assert len({full(site_variant(W, m)) for m in range(8)}) == 8
    items = expand_to(W[7], {5, 4})
    base = full(W[7])
    c_base = ghost_sum(base)
    K7 = W[7].k
    offs, s_off, k_off = [], 0, 0
    for it in items:
        if it.name == 5:
            offs.append((s_off, k_off))
        s_off += it.s
        k_off += it.k
    checked = 0
    rng = 12345
    for trial in range(40):
        masks = []
        for _ in offs:
            rng = (rng * 6364136223846793005 + 1442695040888963407) % (1 << 64)
            masks.append((rng >> 33) % 8 if trial else 0)
        if trial <= 21 and trial > 0:           # single switches first
            masks = [0] * len(offs)
            masks[(trial - 1) // 3 % len(offs)] = 1 << ((trial - 1) % 3)
        word, si, expect = [], 0, c_base
        for it in items:
            if it.name == 5:
                m = masks[si]
                word += full(site_variant(W, m))
                so, ko = offs[si]
                for b, (tag, u, v, pre, after, kappa) in enumerate(types):
                    if m >> b & 1:
                        expect += 2 ** (so + pre) * 3 ** (K7 - ko - W[5].k + after) * kappa
                si += 1
            else:
                word += full(it)
        assert len(word) == W[7].s and sum(word) == K7
        assert ghost_sum(word) == expect
        checked += 1
    log(f"  increment formula C(w') = C(w) + sum 2^pre 3^suf kappa: exact on {checked} switch "
        f"sets of W_7 ({len(offs)} sites, 3 types each)")
    return types


# ---------------------------------------------------------------------------
# Interval k-tree (generalized birthday) subset-sum solver modulo M
# ---------------------------------------------------------------------------

def subset_sums(vals, M, shift=0):
    out = [shift % M]
    for v in vals:
        out += [(x + v) % M for x in out]
    return out


def ktree_interval(deltas, target, M, n=16, t=None, cap_mul=2):
    """Find a set I of indices with sum(deltas[i] for i in I) == target (mod M).
    2^t lists of 2^n subset sums; inner levels keep sums in a centred window shrinking by n
    bits per level; the root needs an exact match.  Returns sorted indices or None."""
    bits = M.bit_length()
    if t is None:
        t = 1
        while n * (t + 1) - 3 < bits:
            t += 1
    nl = 1 << t
    if nl * n > len(deltas):
        return None
    cap = cap_mul << n
    # cut bits per inner level (levels 1 .. t-1); the last inner level takes what is left
    need = max(0, bits - 2 * n + 3)
    cuts = []
    for lvl in range(1, t):
        c = min(n, need)
        cuts.append(c)
        need -= c
    back = {}

    def node(level, idx):
        if level == 0:
            grp = deltas[idx * n:(idx + 1) * n]
            return subset_sums(grp, M, -target if idx == nl - 1 else 0)
        La = node(level - 1, 2 * idx)
        Lb = node(level - 1, 2 * idx + 1)
        tot_cut = sum(cuts[:level])
        H = max(1, M >> (tot_cut + 1))                  # keep sums in [-H, H)
        order = sorted(range(len(Lb)), key=Lb.__getitem__)
        sb = [Lb[i] for i in order]
        nb = len(sb)
        vals, ia, ib = [], array("I"), array("I")
        if level == 1:                                  # inputs are residues in [0, M)
            for i, a in enumerate(La):
                lo = (-a - H) % M
                hi = lo + 2 * H
                j = bisect_left(sb, lo)
                while j < nb and sb[j] < hi:
                    vals.append((a + sb[j] + H) % M - H)
                    ia.append(i)
                    ib.append(order[j])
                    j += 1
                if hi > M:
                    j = 0
                    hi -= M
                    while j < nb and sb[j] < hi:
                        vals.append((a + sb[j] + H) % M - H)
                        ia.append(i)
                        ib.append(order[j])
                        j += 1
                if len(vals) >= cap:
                    break
        else:                                           # inputs are centred integers
            for i, a in enumerate(La):
                j = bisect_left(sb, -a - H)
                hi = -a + H
                while j < nb and sb[j] < hi:
                    vals.append(a + sb[j])
                    ia.append(i)
                    ib.append(order[j])
                    j += 1
                if len(vals) >= cap:
                    break
        back[(level, idx)] = (ia, ib)
        return vals

    def expand(level, idx, e):
        if level == 0:
            return [idx * n + b for b in range(n) if e >> b & 1]
        ia, ib = back[(level, idx)]
        return expand(level - 1, 2 * idx, ia[e]) + expand(level - 1, 2 * idx + 1, ib[e])

    if t == 1:
        La, Lb = node(0, 0), node(0, 1)
        look = {}
        for i, a in enumerate(La):
            look.setdefault(a, i)
        for j, b in enumerate(Lb):
            i = look.get((-b) % M)
            if i is not None and (i or j):
                return sorted(expand(0, 0, i) + expand(0, 1, j))
        return None
    La, Lb = node(t - 1, 0), node(t - 1, 1)
    look = {}
    for i, a in enumerate(La):
        look.setdefault(a % M, i)
    for j, b in enumerate(Lb):
        i = look.get((-b) % M)
        if i is not None:
            picks = sorted(expand(t - 1, 0, i) + expand(t - 1, 1, j))
            if picks:
                return picks
    return None


# ---------------------------------------------------------------------------
# Part `barina`: multi-type switch knapsack, floors, lifts, two-switch census
# ---------------------------------------------------------------------------

def replay_lift(prefix, cap=200000):
    """Smallest positive integer >= 2^71 whose first len(prefix) parities are `prefix`;
    exact shortcut replay until the first state below 2^71."""
    L = len(prefix)
    k = sum(prefix)
    c = ghost_sum(prefix)
    n0 = (-c * pow(3 ** k, -1, 1 << L)) % (1 << L)
    if n0 < BARINA:
        n0 += ((BARINA - n0 + (1 << L) - 1) >> L) << L
    w, _ = orbit_word(n0, 1, L)
    assert w == tuple(prefix)
    x, step = n0, 0
    while x >= BARINA and step < cap:
        x = (3 * x + 1) >> 1 if x & 1 else x >> 1
        step += 1
    return n0, step, x


def lifts_of(nodes, starts, L=192):
    """Integer lifts of the cyclic word `nodes` at the rotation offsets `starts`."""
    offs, tot = [], 0
    for nd in nodes:
        offs.append(tot)
        tot += nd.s

    def window(st, count):
        out = ()
        i = bisect_right(offs, st) - 1
        while len(out) < count:
            nd = nodes[i]
            out += letters(nd, st - offs[i], count - len(out))
            i = (i + 1) % len(nodes)
            st = offs[i]
        return out

    out = []
    for st in starts:
        pre = window(st % tot, L)
        assert len(pre) == L
        n0, step, x = replay_lift(pre)
        assert n0 >= BARINA and x < BARINA, "lift did not drop below 2^71 within the cap"
        out.append((st, n0, step, x))
    return out


def rebuild(node, off, sw_offs, sw_mask, W):
    """The node with the W_5 occurrences at absolute offsets `sw_offs` (sorted) replaced by
    their switched variants; unswitched subtrees are shared, powers are kept as powers."""
    i = bisect_left(sw_offs, off)
    if i == len(sw_offs) or sw_offs[i] >= off + node.s:
        return node
    if node.name == 5:
        assert sw_offs[i] == off
        return site_variant(W, sw_mask[off])
    if node.kind == "cat":
        return Node("cat", rebuild(node.a, off, sw_offs, sw_mask, W),
                    rebuild(node.b, off + node.a.s, sw_offs, sw_mask, W))
    assert node.kind == "pow"
    parts, run = [], 0
    for c in range(node.n):
        o = off + c * node.a.s
        j = bisect_left(sw_offs, o)
        if j == len(sw_offs) or sw_offs[j] >= o + node.a.s:
            run += 1
        else:
            if run:
                parts.append(power(node.a, run))
                run = 0
            parts.append(rebuild(node.a, o, sw_offs, sw_mask, W))
    if run:
        parts.append(power(node.a, run))
    return cat(*parts)


def two_switch_census(deltas, c0, primes, M, n_items):
    """Exact census of single and double switches among the first n_items increments:
    which primes of M divide C(w) after one switch, after two switches."""
    d = deltas[:n_items]
    N = len(d)
    single = {p: sum(1 for x in d if (c0 + x) % p == 0) for p in primes}
    double = {}
    for p in primes:
        cnt = {}
        for x in d:
            r = x % p
            cnt[r] = cnt.get(r, 0) + 1
        tgt = (-c0) % p
        tot = 0
        for x in d:
            r = x % p
            tot += cnt.get((tgt - r) % p, 0)
            if (2 * r - tgt) % p == 0:
                tot -= 1
        double[p] = tot // 2
    best1 = max(((gcd(M, c0 + x), i) for i, x in enumerate(d)), default=(1, -1))
    best2 = (1, -1, -1)
    for i in range(N):
        b = c0 + d[i]
        for j in range(i + 1, N):
            g = gcd(M, b + d[j])
            if g > best2[0]:
                best2 = (g, i, j)
    return dict(N=N, single=single, double=double, best1=best1, best2=best2)


def build_attack(cf, n, g, plist, label, types_allowed="DBA", n_list=16, census_items=768,
                 t_force=None):
    """Multi-type switch knapsack on the word W_n^g.

    Sites are the occurrences of W_5 = W_4^3 W_3 in the leading W_J of each copy.  Each site
    carries three independent switches on disjoint letter ranges:
      A: (W_4, W_3)  consecutive, one transposition, kappa = 2^25 (Wave 12E's switch);
      B: (W_2, W_4)  non-consecutive, W_2 jumps over W_3 W_3 W_2;
      D: (W_1, W_3)  non-consecutive, W_1 jumps over W_2 W_2 W_1.
    Every switch preserves (K, S); a switch adds 2^pre 3^suf kappa to C, independently."""
    W = standard_words(cf, n)
    top = W[n]
    K1, S1 = top.k, top.s
    K, S = g * K1, g * S1
    assert gcd(K1, S1) == 1
    types = [ty for ty in switch_types(W) if ty[0] in types_allowed]
    primes = [(p, v) for (p, o, v) in plist if g % o == 0]
    M = 1
    for p, v in primes:
        M *= p ** v
    res = dict(label=label, n=n, g=g, K=K, S=S, primes=primes, M=M, types=types_allowed)
    base_nodes = [top] * g
    base_prog = slp_program(base_nodes)
    base_itv = run_itv(base_prog)
    assert (base_itv[0], base_itv[1]) == (S, K)
    res["base_floor"] = itv_floor(base_itv)
    res["gap_bits"] = PREC - (ONE - base_itv[3]).bit_length() + 1      # D > 2^(S - gap_bits)
    assert (ONE - base_itv[3]) >= 1 << (PREC - res["gap_bits"])
    spread = [(S * i) // 16 for i in range(16)]
    res["base_lifts"] = lifts_of(base_nodes, spread)
    if M == 1:
        res.update(solved=True, picks=[], nodes=base_nodes, floor=res["base_floor"], lifts=[],
                   n_switched=0, census=None, by_type={})
        return res
    # number of lists and of sites
    bits = M.bit_length()
    t = 1
    while n_list * (t + 1) - 3 < bits:
        t += 1
    if t_force:
        t = max(t, t_force)
    need_items = (1 << t) * n_list
    need_sites = max(-(-need_items // len(types)), -(-census_items // len(types)))
    J = 6

    def count_sites(j):
        return sum(1 for x in expand_to(W[j], {5, 4}) if x.name == 5)
    while count_sites(J) < need_sites:
        J += 1
    assert J <= n
    items = expand_to(W[J], {5, 4})
    site_off = []
    s_off = k_off = 0
    for it in items:
        if it.name == 5 and len(site_off) < need_sites:
            site_off.append((s_off, k_off))
        s_off += it.s
        k_off += it.k
    # increments: site r lives in copy r mod g only (so every nonempty solution is aperiodic)
    entries, deltas = [], []
    kap = {ty[0]: ty[5] % M for ty in types}
    for r, (so, ko) in enumerate(site_off):
        j = r % g
        for b, (tag, u, v, pre, after, kappa) in enumerate(types):
            p2 = j * S1 + so + pre
            s3 = K - j * K1 - ko - W[5].k + after
            entries.append((j, r, tag))
            deltas.append(pow(2, p2, M) * pow(3, s3, M) * kap[tag] % M)
    c0 = tri_list(base_nodes, M)
    assert c0[0] == c0[1], "M must divide 2^S - 3^K"
    res["base_misses"] = [p for p, v in primes if c0[2] % p]
    res.update(t=t, J=J, n_sites=len(site_off), n_items=len(deltas))
    res["census"] = two_switch_census(deltas, c0[2], [p for p, v in primes], M, census_items)
    picks = ktree_interval(deltas, (-c0[2]) % M, M, n=n_list, t=t)
    if picks is None and (1 << (t + 1)) * n_list <= len(deltas):
        picks = ktree_interval(deltas, (-c0[2]) % M, M, n=n_list, t=t + 1)
    if not picks:
        res.update(solved=False)
        return res
    assert (c0[2] + sum(deltas[i] for i in picks)) % M == 0
    bit_of = {"D": 1, "B": 2, "A": 4}
    per_copy = [dict() for _ in range(g)]
    by_type = {}
    for i in picks:
        j, r, tag = entries[i]
        so = site_off[r][0]
        per_copy[j][so] = per_copy[j].get(so, 0) | bit_of[tag]
        by_type[tag] = by_type.get(tag, 0) + 1
    # aperiodic iff no proper shift e | g leaves the per-copy switch sets invariant
    assert not any(all(per_copy[jj] == per_copy[(jj + e) % g] for jj in range(g))
                   for e in range(1, g) if g % e == 0)
    nodes, switched_starts = [], []
    for jj in range(g):
        offs = sorted(per_copy[jj])
        nodes.append(rebuild(top, 0, offs, per_copy[jj], W))
        switched_starts += [jj * S1 + o for o in offs]
    assert sum(x.s for x in nodes) == S and sum(x.k for x in nodes) == K
    c1 = tri_list(nodes, M)
    assert c1[2] == 0 and c1[0] == c1[1]
    for p, v in primes:                       # independent recheck prime power by prime power
        cp = tri_list(nodes, p ** v)
        assert cp[2] == 0 and cp[0] == cp[1]
    prog = slp_program(nodes)
    rp = run_program(prog, M)
    assert rp[0] == S and rp[1] == K and rp[2] == rp[3] and rp[4] == 0
    it = run_itv(prog)
    assert (it[0], it[1]) == (S, K)
    floor = itv_floor(it)
    assert floor >= BARINA, "switched word does not clear 2^71"
    lifts = lifts_of(nodes, sorted(set(spread + switched_starts)))
    res.update(solved=True, picks=picks, nodes=nodes, prog=prog, floor=floor, lifts=lifts,
               n_switched=len(picks), n_sites_touched=len(switched_starts), by_type=by_type,
               resid=rp[2], per_copy=[len(x) for x in per_copy])
    return res


def report_attack(res):
    log(f"  [{res['label']}] K = {res['K']}, S = {res['S']}; switch types {res['types']}")
    log(f"      2^S - 3^K > 2^(S - {res['gap_bits']}) (interval enclosure); mechanical word: "
        f"certified floor >= 2^{res['base_floor'].bit_length() - 1}")
    steps = [st for (_, _, st, _) in res["base_lifts"]]
    log(f"      mechanical word: {len(steps)} integer lifts all drop below 2^71 "
        f"(crossing steps {min(steps)}..{max(steps)})")
    pl = [p if v == 1 else f"{p}^{v}" for p, v in res["primes"]]
    if res["M"] == 1:
        log("      no prime below the sieve bound divides 2^S - 3^K: nothing to cancel")
        return
    log(f"      target M = {' * '.join(map(str, pl))} ({res['M'].bit_length()} bits, every prime "
        f"below the sieve bound); mechanical word misses {res['base_misses']}")
    cs = res["census"]
    if cs:
        g1, g2 = cs["best1"][0], cs["best2"][0]
        log(f"      census on {cs['N']} increments: one switch cancels p for "
            f"{ {p: c for p, c in cs['single'].items() if c} } of them; two switches cancel p for "
            f"{cs['double']} pairs")
        log(f"      deepest single switch: gcd(M, C) = {g1} ({g1.bit_length()} bits); deepest "
            f"two-switch collision: gcd(M, C) = {g2} = {fstr(g2)} ({g2.bit_length()} bits)")
    if not res["solved"]:
        log(f"      knapsack ({1 << res['t']} lists of 2^16): NOT solved")
        return
    steps = [st for (_, _, st, _) in res["lifts"]]
    log(f"      SOLVED ({1 << res['t']} lists of 2^16 over {res['n_items']} increments at "
        f"{res['n_sites']} sites of W_{res['J']}): {res['n_switched']} switches "
        f"{dict(sorted(res['by_type'].items()))} at {res['n_sites_touched']} sites, per copy "
        f"{res['per_copy']}; M | C(w') and M | 2^S - 3^K (rechecked per prime); aperiodic")
    log(f"      switched word: program length {len(res['prog'])}; Lean-identical floor "
        f"certificate: every rational state >= 2^{res['floor'].bit_length() - 1} (>= 2^71)")
    st, n0, step, x = res["lifts"][-1]
    log(f"      {len(steps)} integer lifts all drop below 2^71 (crossing steps "
        f"{min(steps)}..{max(steps)}); e.g. offset {st}: n0 = {n0} ({n0.bit_length()} bits), "
        f"first state < 2^71 at shortcut step {step}: {x}")


def part_barina(cf, sieve_res, lim_bits):
    log("=" * 78)
    log(f"PART barina: multi-type switch knapsack on n = 23, 25, 27 (all primes < 2^{lim_bits})")
    results = []
    plans = [(n, g) for n in (23, 25, 27) for g in (1, 2, 3, 4, 6)]
    total_lifts = 0
    for (n, g) in plans:
        t = time.time()
        res = build_attack(cf, n, g, sieve_res[n], f"n={n} g={g}")
        res["time"] = time.time() - t
        results.append(res)
        report_attack(res)
        total_lifts += len(res["base_lifts"]) + len(res.get("lifts", []))
        log(f"      [{res['time']:.1f}s]")
    # non-consecutive switches alone (types B, D), and a forced-size run, at g = 1
    for (n, g, ty, lab) in [(27, 1, "DB", "n=27 g=1 non-consecutive only"),
                            (25, 2, "DB", "n=25 g=2 non-consecutive only")]:
        t = time.time()
        res = build_attack(cf, n, g, sieve_res[n], lab, types_allowed=ty)
        res["time"] = time.time() - t
        results.append(res)
        report_attack(res)
        total_lifts += len(res["base_lifts"]) + len(res.get("lifts", []))
        log(f"      [{res['time']:.1f}s]")
    solved = [r for r in results if r["solved"] and r["M"] > 1]
    log(f"  summary: {len(solved)} switched words with every prime < 2^{lim_bits} of D cancelled; "
        f"largest M: {max((r['M'].bit_length() for r in solved), default=0)} bits; "
        f"{total_lifts} integer lift replays, all below 2^71; "
        f"unsolved: {[r['label'] for r in results if not r['solved']]}")
    return results


def part_lean_export(cf, results):
    log("=" * 78)
    log("PART lean-export: programs embedded in the Lean file")
    W = standard_words(cf, 27)
    out = []
    for n in (23, 25, 27):
        prog = slp_program([W[n]])
        it = run_itv(prog)
        gap = PREC - (ONE - it[3]).bit_length() + 1
        fl = itv_floor(it)
        # largest e with 2^e * (2^P - lo) <= 2^P, i.e. D < 2^(S - e + 1) roughly
        log(f"  standard word W_{n}: program length {len(prog)}, (K, S) = ({it[1]}, {it[0]}), "
            f"2^S - 3^K >= 2^(S - {gap}), floor >= 2^{fl.bit_length() - 1}")
        out.append((f"progW{n}", prog, None, it[0], it[1], None, fl, gap))
    want = {"n=27 g=1": "progN27Multi", "n=25 g=2": "progN25G2Multi",
            "n=27 g=1 non-consecutive only": "progN27NonConsec", "n=27 g=2": "progN27G2Multi"}
    for res in results:
        nm = want.get(res["label"])
        if nm is None or not res["solved"] or res["M"] == 1:
            continue
        prog = res["prog"]
        log(f"  [{res['label']}] {nm}: program length {len(prog)}, M = {res['M']}, "
            f"2^S mod M = {res['resid']}, floor >= 2^{res['floor'].bit_length() - 1}")
        out.append((nm, prog, res["M"], res["S"], res["K"], res["resid"], res["floor"], None))
    if "--emit-lean" in sys.argv:
        for (nm, prog, M, S, K, resid, fl, gap) in out:
            log(f"-- BEGIN LEAN {nm} M={M} S={S} K={K} resid={resid} "
                f"floorbits={fl.bit_length() - 1} gap={gap}")
            log(lean_program(prog))
            log(f"-- END LEAN {nm}")
    return out


# ---------------------------------------------------------------------------
# Part `census`: how many switches separate two words with M | C(w)?
# ---------------------------------------------------------------------------

def part_census():
    log("=" * 78)
    log("PART census: switch distance between distinct words with M | C(w), S <= 12, "
        "all M | 2^S - 3^K, M >= 5")
    by_r = {}
    by_r_nonrot = {}
    disjoint_two = 0
    pairs = 0
    tight_window = Fraction(0)
    tight_count = Fraction(0)
    worst = None
    for S in range(4, 13):
        for K in range(1, S):
            D = 2 ** S - 3 ** K
            if D <= 1:
                continue
            ws = []
            for pos in combinations(range(S), K):
                w = [0] * S
                for p in pos:
                    w[p] = 1
                ws.append(tuple(w))
            Cs = {w: ghost_sum(w) for w in ws}
            ones = {w: [i for i, x in enumerate(w) if x] for w in ws}
            rots = {w: {w[r:] + w[:r] for r in range(S)} for w in ws} if len(ws) <= 1000 else None
            for M in [m for m in range(5, D + 1) if D % m == 0]:
                good = [w for w in ws if Cs[w] % M == 0]
                for a, b in combinations(good, 2):
                    pairs += 1
                    r = sum(abs(x - y) for x, y in zip(ones[a], ones[b]))
                    i0 = next(i for i in range(S) if a[i] != b[i])
                    i1 = next(i for i in range(S - 1, -1, -1) if a[i] != b[i])
                    ell = i1 - i0 + 1
                    kap = sum(a[i0:i1 + 1])
                    assert kap == sum(b[i0:i1 + 1])
                    diff = abs(ghost_sum(a[i0:i1 + 1]) - ghost_sum(b[i0:i1 + 1]))
                    # Lean `window_rigidity`: M | reduced difference, M <= it, M 2^kap < 2^ell 3^kap
                    assert diff % M == 0 and M <= diff
                    assert M * 2 ** kap < 2 ** ell * 3 ** kap
                    # Lean `switch_count_lower_bound` with B = 1 (adjacent transpositions)
                    assert M * 2 ** kap <= r * 2 ** ell * 3 ** kap
                    f1 = Fraction(M * 2 ** kap, 2 ** ell * 3 ** kap)
                    if f1 > tight_window:
                        tight_window, worst = f1, (S, K, M, wstr(a), wstr(b), ell, kap, r)
                    tight_count = max(tight_count, Fraction(M * 2 ** kap, r * 2 ** ell * 3 ** kap))
                    by_r[r] = by_r.get(r, 0) + 1
                    isrot = b in (rots[a] if rots else {a[q:] + a[:q] for q in range(S)})
                    if not isrot:
                        by_r_nonrot[r] = by_r_nonrot.get(r, 0) + 1
                    if r == 2:
                        da = [i for i in range(S) if a[i] != b[i]]
                        if len(da) == 4 and da[1] == da[0] + 1 and da[3] == da[2] + 1 and da[2] > da[1]:
                            disjoint_two += 1
    assert 1 not in by_r
    log(f"  {pairs} unordered pairs of distinct words with a common M | C; none at switch "
        f"distance 1 (Wave 12E `switching_rigidity`)")
    log(f"  pairs by switch distance r (all / non-rotations): "
        + ", ".join(f"r={r}: {by_r[r]}/{by_r_nonrot.get(r, 0)}" for r in sorted(by_r)[:12])
        + (" ..." if len(by_r) > 12 else ""))
    log(f"  two disjoint adjacent switches: {disjoint_two} unordered = {2 * disjoint_two} ordered "
        f"(Wave 12D counted 1892 ordered)")
    log(f"  window rigidity M 2^kap < 2^ell 3^kap holds on every pair; largest ratio "
        f"M 2^kap / (2^ell 3^kap) = {tight_window} at (S, K, M, w, w', ell, kap, r) = {worst}")
    log(f"  switch-count bound M 2^kap <= r 2^ell 3^kap: largest ratio {tight_count}")


# ---------------------------------------------------------------------------
# Part `g2`: the all-words wall for two blocks
# ---------------------------------------------------------------------------

def part_g2():
    log("=" * 78)
    log("PART g2: for every word of signature (2k, 2s): (2^s + 3^k) | C(w) versus period s")
    rows = []
    witness = None
    for s in range(1, 11):
        for k in range(1, s + 1):
            Mod = 2 ** s + 3 ** k
            width = (2 ** (s - k) - 1) * (3 ** k - 2 ** k)
            n_div = n_per = n_bad = 0
            first_bad = None
            for pos in combinations(range(2 * s), 2 * k):
                w = [0] * (2 * s)
                for p in pos:
                    w[p] = 1
                per = w[:s] == w[s:]
                if ghost_sum(w) % Mod == 0:
                    n_div += 1
                    if not per:
                        n_bad += 1
                        if first_bad is None:
                            first_bad = tuple(w)
                else:
                    assert not per               # period s always gives divisibility
                n_per += per
            if width < Mod:
                assert n_bad == 0                # Lean `g2_all_words_wall`
            rows.append((k, s, width < Mod, n_div, n_per, n_bad))
            if n_bad and witness is None:
                witness = (k, s, first_bad)
    ok = [(k, s) for (k, s, c, _, _, _) in rows if c]
    log(f"  width W(k,s) = (2^(s-k) - 1)(3^k - 2^k) < 2^s + 3^k holds at {len(ok)} of {len(rows)} "
        f"pairs with s <= 10: {ok}")
    log("  at all of them the wall holds for every word (0 non-periodic solutions).")
    bad = [(k, s, nb) for (k, s, c, _, _, nb) in rows if nb]
    wall_anyway = [(k, s) for (k, s, c, _, _, nb) in rows if not c and nb == 0]
    log(f"  width fails and the wall fails (k, s, non-periodic words with (2^s+3^k) | C): {bad}")
    log(f"  width fails but the wall still holds: {wall_anyway}")
    if witness:
        k, s, w = witness
        log(f"  smallest failure: (k, s) = ({k}, {s}), w = {wstr(w)}, C(w) = {ghost_sum(w)} = "
            f"{ghost_sum(w) // (2 ** s + 3 ** k)} * {2 ** s + 3 ** k}, primitive: {is_primitive(w)}")
    return witness


# ---------------------------------------------------------------------------
# Part `classify`: valley-forced classification of Q_g | C(w)
# ---------------------------------------------------------------------------

def valley_bound(k, s, q):
    """Largest n with n^k 2^s <= (3n+q)^k (0 if none)."""
    f = lambda n: n ** k * 2 ** s <= (3 * n + q) ** k
    if not f(1):
        return 0
    hi = 1
    while f(hi):
        hi *= 2
    lo = hi // 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if f(mid):
            lo = mid
        else:
            hi = mid
    return lo


def cycles_in_range(args):
    """All cycles of T_q whose minimum is an odd n in [lo, hi), as (n, K, S)."""
    q, lo, hi = args
    out = []
    for n in range(lo | 1, hi, 2):
        x, K, S = n, 0, 0
        seen = None
        while True:
            if x & 1:
                x = (3 * x + q) >> 1
                K += 1
            else:
                x >>= 1
            S += 1
            if x < n:
                break
            if x == n:
                out.append((n, K, S))
                break
            if S > 64:
                if seen is None:
                    seen = set()
                if x in seen:
                    break                      # a cycle whose minimum exceeds n
                seen.add(x)
    return out


def cycles_with_min_upto(q, bound, pool=None):
    """All cycles of T_q whose minimum is an odd n <= bound, as (n, K, S)."""
    if pool is None or bound < 1 << 21:
        return cycles_in_range((q, 1, bound + 1))
    step = 1 << 19
    out = []
    for part in pool.imap(cycles_in_range, [(q, lo, min(lo + step, bound + 1))
                                            for lo in range(0, bound + 1, step)]):
        out += part
    return out


def absorbing_data(q, m):
    """All cycles of T_q reached from the odd n < m, and the largest number of steps any of
    them needs to reach its cycle (for the Lean `cycle_mem_of_valley` hypotheses)."""
    cyc_of = {}
    cycles = []
    T = 0
    for n in range(1, m, 2):
        x, steps, path = n, 0, {}
        while x not in cyc_of and x not in path:
            path[x] = steps
            x = (3 * x + q) >> 1 if x & 1 else x >> 1
            steps += 1
        if x not in cyc_of:                       # new cycle through x
            c, y = [], x
            while True:
                c.append(y)
                y = (3 * y + q) >> 1 if y & 1 else y >> 1
                if y == x:
                    break
            i = c.index(min(c))
            c = c[i:] + c[:i]
            cycles.append(c)
            for y in c:
                cyc_of[y] = len(cycles) - 1
            steps = path[x]
        T = max(T, steps)
    return cycles, T


def part_classify():
    workers = opt("workers", max(1, min(8, (os.cpu_count() or 2) - 2)))
    log("=" * 78)
    log("PART classify: all cycles of 3n+q, q = 2^s - 3^k, of slope s/k (every g, every word)")
    log("  A cycle of slope s/k has an odd state n with n^k 2^s <= (3n+q)^k (valley bound n*).")
    log("  gcd(state, q) is constant on a cycle; gcd = q means q * (a cycle of 3n+1).")
    total_nonper = total_cycles = total_starts = 0
    q_hits, trivial_hits = [], []
    bases = [(2, 4), (3, 5), (4, 7), (5, 8), (6, 10), (7, 12), (8, 13), (9, 15), (10, 16),
             (10, 17), (11, 18), (12, 20), (13, 21), (14, 23), (15, 24)]
    pool = Pool(workers) if workers > 1 else None
    for (k, s) in bases:
        t = time.time()
        q = 2 ** s - 3 ** k
        nb = valley_bound(k, s, q)
        cyc = [(n, K, S) for (n, K, S) in cycles_with_min_upto(q, nb, pool) if K * s == S * k]
        g0 = gcd(k, s)
        k0, s0 = k // g0, s // g0
        by_g, ladder = {}, {}
        nonper = unb = 0
        for (n, K, S) in cyc:
            w, back = orbit_word(n, q, S)
            assert back == n and (sum(w), len(w)) == (K, S)
            D = 2 ** S - 3 ** K
            assert D * n == q * ghost_sum(w)               # exact closure
            d = gcd(n, q)
            x = n
            for b in w:                                    # gcd is constant along the cycle
                assert gcd(x, q) == d
                x = (3 * x + q) >> 1 if x & 1 else x >> 1
            ladder[d] = ladder.get(d, 0) + 1
            if d == q:
                # q * (cycle of 3n+1 through n / q); the trivial cycle 1 -> 2 -> 1 has slope 2
                if n == q and (K, S) == (1, 2):
                    trivial_hits.append((k, s))
                else:
                    q_hits.append((k, s, n, K, S))
            if K % k == 0:
                g = K // k
                assert (D // q) * n == ghost_sum(w)        # Q_g | C(w), cofactor n
                bal = has_balanced_rotation(w, g)
                by_g.setdefault(g, [0, 0])
                by_g[g][0] += 1
                if g >= 2:
                    nonper += 1
                    by_g[g][1] += (not bal)
                    unb += (not bal)
            else:
                by_g.setdefault(Fraction(K, k), [0, 0])[0] += 1
        total_nonper += nonper
        total_cycles += len(cyc)
        total_starts += (nb + 1) // 2
        log(f"  base ({k},{s}) [primitive slope ({k0},{s0})]: q = {q} = {fstr(q)}, valley bound "
            f"n* = {nb}, cycles of slope s/k: {len(cyc)} [{time.time() - t:.1f}s]")
        log(f"      cycles by g (genuinely unbalanced in brackets): "
            + ", ".join(f"g={g}: {v[0]}" + (f" [{v[1]}]" if (g != 1 and v[1]) else "")
                        for g, v in sorted(by_g.items())))
        log(f"      non-periodic full-Q_g solutions (g >= 2): {nonper}, genuinely unbalanced {unb}; "
            f"gcd ladder {dict(sorted(ladder.items()))}; cycles with q | state: {ladder.get(q, 0)}")
    if pool is not None:
        pool.close()
        pool.join()
    log(f"  totals over {len(bases)} bases: {total_starts} odd starts, {total_cycles} cycles of the "
        f"right slope, {total_nonper} non-periodic full-Q_g solutions")
    log(f"  cycles with q | state: only q * (1 -> 2 -> 1) at the slope-2 bases {trivial_hits}; "
        f"nontrivial: {q_hits}")
    # data for the Lean classification theorems at (5,8) and (4,7)
    for (k, s) in [(5, 8), (4, 7)]:
        q = 2 ** s - 3 ** k
        m = valley_bound(k, s, q) + 1
        assert (3 * m + q) ** k < m ** k * 2 ** s
        cycles, T = absorbing_data(q, m)
        log(f"  Lean data ({k},{s}): q = {q}, m = {m}, all odd n < m reach a cycle within T = {T} "
            f"steps; cycles reached: "
            + "; ".join(f"min {c[0]} len {len(c)} odd {sum(x & 1 for x in c)}" for c in cycles))
        if "--emit-lean" in sys.argv:
            for c in cycles:
                log(f"      cycle {c}")
    return q_hits


# ---------------------------------------------------------------------------

def main():
    parts = [a for a in sys.argv[1:] if not a.startswith("--")]
    run_all = not parts
    log("Wave 13E exact computations (no floats; all checks are integer assertions)")
    cf = cf_log2_3(40)
    log(f"  exact CF of log2(3): {cf[:30]}")
    sieve_res = None
    if run_all or "sieve" in parts or "barina" in parts:
        sieve_res, lim_bits = part_sieve(cf)
    if run_all or "comm" in parts:
        part_comm(cf)
    if run_all or "barina" in parts:
        results = part_barina(cf, sieve_res, lim_bits)
        part_lean_export(cf, results)
    if run_all or "census" in parts:
        part_census()
    if run_all or "g2" in parts:
        part_g2()
    q_hits = []
    if run_all or "classify" in parts:
        q_hits = part_classify()
    log("=" * 78)
    log(f"COUNTEREXAMPLE FOUND: {'YES ' + str(q_hits) if q_hits else 'NO'}   "
        f"(total {time.time() - T0:.1f}s)")


if __name__ == "__main__":
    main()
