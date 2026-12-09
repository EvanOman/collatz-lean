#!/usr/bin/env python3
"""Wave 12E: unbalanced multi-weight block forcing and exact MITM / knapsack forcing.

Everything here is exact: Python `int` and explicit integer interval arithmetic
(fixed point with directed rounding).  No floats and no fixed-width integers are
used for cycle closure, divisibility, floor certificates or orbit replay.

Conventions (identical to `Collatz.Wave1.AdversarialBarriers`):
  * shortcut map  T_q(x) = x/2 (x even), (3x+q)/2 (x odd);
  * parity word w (1 = odd step), S = len(w), K = number of ones;
  * C(w) = sum_i 3^(K-1-i) 2^(p_i)   (p_i = position of the i-th odd step),
    so  2^S y = 3^K x + q C(w)  along w, and a cycle is x = q C(w) / (2^S - 3^K).

Parts (run all by default, or pass part names on the command line):
  identity   unbalanced g-block numerator identity, commutator identity, drift bounds
  walls      balanced vs genuinely unbalanced cancellation at (2g,4g) and (3g,5g)
  classify   all cycles of 3n+(2^s-3^k) with slope s/k  (= all Q_g | C(w), every g)
  calib      blind unbalanced recovery on 3n-1, 3n+5, 3n+13, 3n+29
  tight      genuine 3n+1 at tight signatures S <= 65
  barina     2^71-clearing commutator knapsack on convergent blocks + integer lifts
             (add --emit-lean to print the straight-line programs embedded in the Lean file)
"""

import sys
import time
from math import gcd, isqrt
from itertools import combinations
from bisect import bisect_right

BARINA = 1 << 71
T0 = time.time()


def log(msg=""):
    print(msg, flush=True)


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


def sig(word):
    return (sum(word), len(word))


def rotations(word):
    return [word[t:] + word[:t] for t in range(len(word))]


def is_primitive(word):
    n = len(word)
    return all(word[t:] + word[:t] != word for t in range(1, n) if n % t == 0)


def has_balanced_rotation(word, g):
    """Is some rotation a concatenation of g blocks with equal (k, s)?"""
    S, K = len(word), sum(word)
    if S % g or K % g:
        return False
    s, k = S // g, K // g
    for j in range(s):
        r = word[j:] + word[:j]
        if all(sum(r[i * s:(i + 1) * s]) == k for i in range(g)):
            return True
    return False


def wstr(word):
    return "".join("1" if b else "0" for b in word)


def decode_word(c, length, k):
    """Inverse of ghost_sum on words of given length and count (parity peeling)."""
    out = []
    for _ in range(length):
        if c & 1:
            out.append(1)
            k -= 1
            c = (c - 3 ** k) >> 1
        else:
            out.append(0)
            c >>= 1
    assert c == 0 and k == 0
    return tuple(out)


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


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d >>= 1
        r += 1
    for a in small:  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rho(n):
    if n % 2 == 0:
        return 2
    c = 1
    while True:
        f = lambda v: (v * v + c) % n
        x = y = 2
        d = 1
        while d == 1:
            x = f(x)
            y = f(f(y))
            d = gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factorize(n):
    out = {}
    def rec(m):
        if m == 1:
            return
        if is_probable_prime(m):
            out[m] = out.get(m, 0) + 1
            return
        d = _rho(m)
        rec(d)
        rec(m // d)
    for p in (2, 3, 5, 7, 11, 13):
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    rec(n)
    return dict(sorted(out.items()))


def fstr(n):
    return " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in factorize(n).items()) or "1"


def primes_upto(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if sieve[i]]


class LCG:
    """Tiny deterministic exact PRNG (reproducible, no floats)."""
    def __init__(self, seed):
        self.s = seed
    def next(self, n):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.s >> 16) % n


# ---------------------------------------------------------------------------
# Part `identity`: Lean-mirrored identities, checked on random exact instances
# ---------------------------------------------------------------------------

def unbalanced_block_sum(blocks):
    """sum_r 2^(s_0+..+s_{r-1}) * 3^(k_{r+1}+..+k_{g-1}) * C(b_r)."""
    tot = 0
    for r, b in enumerate(blocks):
        pre = sum(len(x) for x in blocks[:r])
        suf = sum(sum(x) for x in blocks[r + 1:])
        tot += (1 << pre) * 3 ** suf * ghost_sum(b)
    return tot


def part_identity():
    log("=" * 78)
    log("PART identity: unbalanced block identity, commutator, drift bounds (exact)")
    rng = LCG(12)
    n_id = n_comm = n_drift = n_swap_sign = 0
    for _ in range(4000):
        g = 1 + rng.next(6)
        blocks = [tuple(rng.next(2) for _ in range(rng.next(9))) for _ in range(g)]
        flat = tuple(b for blk in blocks for b in blk)
        assert ghost_sum(flat) == unbalanced_block_sum(blocks)
        n_id += 1
        u, v = blocks[0], blocks[-1]
        (ku, su), (kv, sv) = sig(u), sig(v)
        Du, Dv = 2 ** su - 3 ** ku, 2 ** sv - 3 ** kv
        # commutator: C(uv) - C(vu) = (3^kv - 2^sv) C(u) - (3^ku - 2^su) C(v)
        assert ghost_sum(u + v) + Dv * ghost_sum(u) == ghost_sum(v + u) + Du * ghost_sum(v)
        n_comm += 1
        if Du < 0 and Dv > 0 and ku > 0 and kv > 0:
            assert ghost_sum(u + v) < ghost_sum(v + u)
            n_swap_sign += 1
        # drift bounds along a block from a random start (any odd q)
        q = 2 * rng.next(40) + 1
        k, s = sig(flat)
        c = ghost_sum(flat)
        assert 3 ** k - 2 ** k <= c <= 2 ** (s - k) * (3 ** k - 2 ** k)
        x = 1 + rng.next(10 ** 6)
        # the unique start in the residue class following `flat` from near x
        if s:
            x0 = (-q * c * pow(3 ** k, -1, 2 ** s)) % (2 ** s)
            x0 += 2 ** s * (1 + rng.next(50))
            w2, y = orbit_word(x0, q, s)
            assert w2 == flat and 2 ** s * y == 3 ** k * x0 + q * c
            assert 3 ** k * (x0 + q) + q * 2 ** s <= 2 ** s * (y + q) + q * 2 ** k
            assert 2 ** s * y <= 3 ** k * x0 + q * 2 ** (s - k) * (3 ** k - 2 ** k)
            n_drift += 1
    log(f"  ghostSum_unbalanced_blocks identity:   {n_id} random block lists, all exact")
    log(f"  commutator identity C(uv)-C(vu):       {n_comm} pairs, all exact")
    log(f"  climb-before-fall strict sign:         {n_swap_sign} climbing/falling pairs, all C(uv) < C(vu)")
    log(f"  exact drift window (lower and upper):  {n_drift} replayed blocks, all inside")


# ---------------------------------------------------------------------------
# Part `walls`: balanced vs genuinely unbalanced cancellation at (2g,4g), (3g,5g)
# ---------------------------------------------------------------------------

def necklace_scan(K, S, g):
    """Exact gcd(C, D) census over primitive necklaces, split by balanced rotation."""
    D = 2 ** S - 3 ** K
    table = {}
    seen = set()
    pw3 = [3 ** e for e in range(K + 1)]
    for rest in combinations(range(1, S), K - 1):
        pos = (0,) + rest
        w = [0] * S
        for p in pos:
            w[p] = 1
        w = tuple(w)
        canon = min(rotations(w))
        if canon in seen:
            continue
        seen.add(canon)
        if not is_primitive(w):
            continue
        c = sum(pw3[K - 1 - i] << p for i, p in enumerate(pos))
        key = (gcd(c, D), has_balanced_rotation(w, g))
        ent = table.setdefault(key, [0, w])
        ent[0] += 1
    return D, table


def part_walls():
    log("=" * 78)
    log("PART walls: balanced vs genuinely unbalanced words at (2g,4g) and (3g,5g)")
    # g = 2: every word of signature (2k, 2s) has a balanced rotation (necklace splitting)
    checked = 0
    for s in range(1, 10):
        for k in range(0, s + 1):
            for pos in combinations(range(2 * s), 2 * k):
                w = [0] * (2 * s)
                for p in pos:
                    w[p] = 1
                assert has_balanced_rotation(tuple(w), 2)
                checked += 1
    log(f"  g = 2 necklace splitting: all {checked} words with S = 2s <= 18 have a balanced rotation")
    # balanced Phi_4 wall at g = 4 (Lean: phi4_balanced_wall_2_4, phi4_balanced_wall_3_5)
    for (k, s) in [(2, 4), (3, 5)]:
        phi4 = 4 ** s + 9 ** k
        blocks = []
        for pos in combinations(range(s), k):
            b = [0] * s
            for p_ in pos:
                b[p_] = 1
            blocks.append(tuple(b))
        hits = 0
        for b0 in blocks:
            for b1 in blocks:
                for b2 in blocks:
                    for b3 in blocks:
                        if ghost_sum(b0 + b1 + b2 + b3) % phi4 == 0:
                            assert b0 == b2 and b1 == b3
                            hits += 1
        log(f"  balanced Phi_4 wall ({k},{s}) g=4: Phi_4 = {phi4}; {len(blocks) ** 4} balanced 4-block words, "
            f"{hits} with Phi_4 | C, all of block period 2")
    summary = []
    for (k, s, gmax) in [(2, 4, 6), (3, 5, 5)]:
        A, B = 2 ** s, 3 ** k
        for g in range(2, gmax + 1):
            t = time.time()
            D, table = necklace_scan(g * k, g * s, g)
            Q = D // (A - B)
            best_bal = max((G for (G, bal) in table if bal), default=1)
            best_unb = max((G for (G, bal) in table if not bal), default=1)
            n_bal = sum(v[0] for (G, bal), v in table.items() if bal)
            n_unb = sum(v[0] for (G, bal), v in table.items() if not bal)
            full_q = [(G, bal) for (G, bal) in table if G % Q == 0]
            log(f"  base ({k},{s}) g={g}: D = {D} = {fstr(D)}, Q_g = {Q} = {fstr(Q)}; "
                f"primitive necklaces: {n_bal} balanced-rotation, {n_unb} genuinely unbalanced "
                f"[{time.time() - t:.1f}s]")
            log(f"      best balanced   gcd(C,D) = {best_bal} = {fstr(best_bal)} "
                f"({best_bal.bit_length()}/{D.bit_length()} bits)")
            if n_unb:
                wb = table[(best_unb, False)][1]
                log(f"      best unbalanced gcd(C,D) = {best_unb} = {fstr(best_unb)} "
                    f"({best_unb.bit_length()}/{D.bit_length()} bits), word {wstr(wb)}, "
                    f"3n+{D // best_unb} cycle start {ghost_sum(wb) // best_unb}")
            only_unb = sorted({G for (G, bal) in table if not bal and G > 1} -
                              {G for (G, bal) in table if bal})
            # which prime-power divisors of D are reached only by unbalanced words
            ppow = [p ** e for p, e in factorize(D).items()]
            reach_bal = {pp for pp in ppow if any(G % pp == 0 for (G, bal) in table if bal)}
            reach_unb = {pp for pp in ppow if any(G % pp == 0 for (G, bal) in table if not bal)}
            log(f"      prime powers of D cancelled by some balanced word: {sorted(reach_bal)}; "
                f"only by unbalanced words: {sorted(reach_unb - reach_bal)}")
            log(f"      gcd values reached only by unbalanced words: {only_unb[-6:]}")
            log(f"      primitive words with Q_g | C (full d>1 cancellation): {len(full_q)}")
            assert not full_q
            summary.append((k, s, g, D, best_bal, best_unb))
    return summary


# ---------------------------------------------------------------------------
# Part `classify`: every cycle of 3n + q, q = 2^s - 3^k, with slope exactly s/k
# ---------------------------------------------------------------------------

def valley_bound(k, s, q):
    """Largest n with n^k 2^s <= (3n+q)^k (0 if none): a cycle of slope s/k has an odd state <= it."""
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


def cycles_with_min_upto(q, bound):
    """All cycles of T_q whose minimum is an odd n <= bound, as (n, K, S)."""
    out = []
    for n in range(1, bound + 1, 2):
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
                    break  # fell into a cycle whose minimum exceeds n
                seen.add(x)
    return out


def part_classify():
    log("=" * 78)
    log("PART classify: all cycles of 3n+q, q = 2^s - 3^k, of slope s/k (every g, every word)")
    log("  (valley bound: such a cycle has an odd state n with n^k 2^s <= (3n+q)^k)")
    res = {}
    for (k, s) in [(2, 4), (3, 5), (4, 7), (5, 8), (7, 12), (12, 20)]:
        t = time.time()
        q = 2 ** s - 3 ** k
        nb = valley_bound(k, s, q)
        cyc = [(n, K, S) for (n, K, S) in cycles_with_min_upto(q, nb) if K * s == S * k]
        by_g = {}
        rows = []
        other = []
        for (n, K, S) in cyc:
            w, back = orbit_word(n, q, S)
            assert back == n and sig(w) == (K, S)
            D = 2 ** S - 3 ** K
            assert D * n == q * ghost_sum(w)               # exact closure
            if K % k:
                # slope s/k but (K, S) is not an integer multiple of (k, s)
                other.append((n, K, S))
                continue
            g = K // k
            assert (D // q) * n == ghost_sum(w)            # Q_g | C(w), cofactor n
            prim = is_primitive(w)
            bal = has_balanced_rotation(w, g)
            by_g.setdefault(g, []).append((n, prim, bal, gcd(n, q)))
            rows.append((n, K, S, g, prim, bal))
        res[(k, s)] = rows
        log(f"  base ({k},{s}): q = {q}, valley bound n* = {nb}, cycles of slope s/k: {len(cyc)} "
            f"[{time.time() - t:.1f}s]")
        for g in sorted(by_g):
            ent = by_g[g]
            unb = [n for (n, prim, bal, _) in ent if not bal]
            red = [n for (n, _, _, d) in ent if d > 1]
            shown = [n for (n, _, _, _) in ent][:10]
            log(f"      g={g}: {len(ent)} cycles, minima {shown}{'...' if len(ent) > 10 else ''}; "
                f"genuinely unbalanced: {len(unb)} {unb[:6]}; gcd(min,q)>1: {red[:6]}")
        if other:
            log(f"      slope s/k but signature not a multiple of ({k},{s}): {len(other)} cycles, "
                f"e.g. {other[:4]}")
        nonper = [(n, g) for (n, K, S, g, prim, bal) in rows if g >= 2]
        full3n1 = [n for (n, K, S, g, prim, bal) in rows if n % q == 0]
        log(f"      non-periodic full-Q_g solutions (g >= 2): {len(nonper)}; "
            f"states divisible by q (images of 3n+1 cycles): {full3n1}")
    return res


# ---------------------------------------------------------------------------
# Unbalanced MITM: all words of signature (K, S) with M | C(w)
# ---------------------------------------------------------------------------

def half_table(L):
    """tab[k] = list of C(u) over all words u of length L with k ones."""
    tab = {0: [0]}
    for length in range(1, L + 1):
        new = {}
        for k in range(0, length + 1):
            lst = []
            if k in tab and k <= length - 1:
                lst += [2 * c for c in tab[k]]
            if k >= 1 and (k - 1) in tab:
                m = 3 ** (k - 1)
                lst += [m + 2 * c for c in tab[k - 1]]
            new[k] = lst
        tab = new
    return tab


def gen_half(L, k, qa, qb, La, Lb, mul, mod):
    """Yield (mul * C(u)) % mod for all u of length L = La+Lb with k ones, with C(u)."""
    for ka in range(max(0, k - Lb), min(La, k) + 1):
        kb = k - ka
        m3 = 3 ** kb
        sh = 1 << La
        A = qa[ka]
        Bl = [sh * c for c in qb[kb]]
        for a in A:
            base = m3 * a
            for b in Bl:
                c = base + b
                yield (mul * c) % mod, c


def mitm_all(K, S, M, limit=10000):
    """All words w of length S with K ones and M | C(w), by an unbalanced two-half
    meet-in-the-middle over every weight split (k_u, K - k_u).  Exact; peak memory is
    one hashed half for one k_u."""
    L1 = S // 2
    L2 = S - L1
    La, Lb = L1 // 2, L1 - L1 // 2
    Lc, Ld = L2 // 2, L2 - L2 // 2
    qa, qb, qc, qd = half_table(La), half_table(Lb), half_table(Lc), half_table(Ld)
    sols = []
    n_left = n_right = 0
    sh = pow(2, L1, M)
    for ku in range(max(0, K - L2), min(L1, K) + 1):
        kv = K - ku
        left = {}
        for r, c in gen_half(L1, ku, qa, qb, La, Lb, pow(3, kv, M), M):
            n_left += 1
            if r in left:
                e = left[r]
                if isinstance(e, list):
                    e.append(c)
                else:
                    left[r] = [e, c]
            else:
                left[r] = c
        neg = (-sh) % M
        for r, c in gen_half(L2, kv, qc, qd, Lc, Ld, neg, M):
            n_right += 1
            if r in left:
                e = left[r]
                for cu in (e if isinstance(e, list) else [e]):
                    w = decode_word(cu, L1, ku) + decode_word(c, L2, kv)
                    cw = ghost_sum(w)
                    assert cw % M == 0 and cw == 3 ** kv * cu + 2 ** L1 * c
                    if len(sols) < limit:
                        sols.append(w)
        del left
    return sols, n_left, n_right


def cycles_from_words(words, q, K, S):
    """Group MITM solutions into cycles of T_q; exact replay of each."""
    D = 2 ** S - 3 ** K
    out = {}
    for w in words:
        num = q * ghost_sum(w)
        if num % D:
            continue
        x = num // D
        w2, back = orbit_word(x, q, S)
        assert w2 == w and back == x
        orb = []
        y = x
        for _ in range(S):
            orb.append(y)
            y = (3 * y + q) >> 1 if y & 1 else y >> 1
        out.setdefault(min(orb), w if x == min(orb) else None)
        if x == min(orb):
            out[min(orb)] = w
    return out


def climb_fall_profile(word, cut):
    """Cut a word into blocks of length `cut` and report their (k, s) and type."""
    blocks = [word[i:i + cut] for i in range(0, len(word), cut)]
    prof = []
    for b in blocks:
        k, s = sig(b)
        prof.append((k, s, "climb" if 3 ** k > 2 ** s else "fall"))
    return blocks, prof


def part_calib():
    log("=" * 78)
    log("PART calib: blind unbalanced recovery on control maps (given only q and (K,S))")
    out = {}
    # 3n - 1 : x (3^K - 2^S) = C(w)
    for (K, S) in [(2, 3), (7, 11)]:
        Dm = 3 ** K - 2 ** S
        t = time.time()
        sols, nl, nr = mitm_all(K, S, Dm)
        mins = {}
        for w in sols:
            x = ghost_sum(w) // Dm
            y, orb = x, []
            for b in w:
                assert (y & 1) == b
                orb.append(y)
                y = (3 * y - 1) >> 1 if y & 1 else y >> 1
            assert y == x
            if x == min(orb):
                mins[x] = w
        log(f"  3n-1 ({K},{S}): |2^S-3^K| = {Dm}; MITM halves {nl}+{nr}; solutions {len(sols)}; "
            f"cycle minima {sorted(mins)} [{time.time() - t:.2f}s]")
        for x, w in sorted(mins.items()):
            if is_primitive(w) and S > 3:
                blocks, prof = climb_fall_profile(w, 4)
                log(f"      min {x}: word {wstr(w)} primitive; 4-letter blocks {prof} "
                    f"(identity check {ghost_sum(w) == unbalanced_block_sum(blocks)})")
        out[("3n-1", K, S)] = sorted(mins)
    # 3n + q
    for (q, K, S) in [(5, 3, 5), (5, 17, 27), (13, 5, 8), (13, 15, 24), (29, 9, 17)]:
        D = 2 ** S - 3 ** K
        M = D // gcd(D, q)
        t = time.time()
        sols, nl, nr = mitm_all(K, S, M)
        cyc = cycles_from_words(sols, q, K, S)
        prim = {x: w for x, w in cyc.items() if is_primitive(w) and gcd(x, q) == 1}
        log(f"  3n+{q} ({K},{S}): D = {D} = {fstr(D)}, modulus M = D/gcd(D,q) = {M}; "
            f"MITM halves {nl}+{nr}; solutions {len(sols)}; primitive reduced cycle minima "
            f"{sorted(prim)} [{time.time() - t:.2f}s]")
        for x, w in sorted(prim.items()):
            for g in (2, 3, 4, 5):
                if K % g == 0 and S % g == 0:
                    log(f"      min {x}: composite ({K // g},{S // g}) x {g}; "
                        f"balanced rotation exists: {has_balanced_rotation(w, g)}; word {wstr(w)}")
        out[(q, K, S)] = sorted(prim)
    # 3n + 29 at (41, 65): a full two-half MITM needs 2^32 half-words; use the valley bound.
    q, K, S = 29, 41, 65
    D = 2 ** S - 3 ** K
    nb = valley_bound(K, S, q)
    t = time.time()
    cyc = [(n, k, s) for (n, k, s) in cycles_with_min_upto(q, nb) if (k, s) == (K, S)]
    log(f"  3n+{q} ({K},{S}): D = {D} = {fstr(D)}; two-half MITM would need 2^32 half-words, so the "
        f"valley bound is used instead: odd minimum <= n* = {nb}; cycles found: "
        f"{[n for n, _, _ in cyc]} [{time.time() - t:.2f}s]")
    for (n, _, _) in cyc:
        w, back = orbit_word(n, q, S)
        assert back == n and D * n == q * ghost_sum(w)
        blocks, prof = climb_fall_profile(w, 13)
        assert ghost_sum(w) == unbalanced_block_sum(blocks)
        log(f"      min {n}: word {wstr(w)}")
        log(f"          five 13-letter blocks (k_r, s_r, type) = {prof}; unbalanced identity exact")
    out[(q, K, S)] = [n for n, _, _ in cyc]
    return out


# ---------------------------------------------------------------------------
# Part `tight`: genuine 3n+1 at tight signatures S <= 65
# ---------------------------------------------------------------------------

def part_tight():
    log("=" * 78)
    log("PART tight: genuine 3n+1 at tight signatures (all words, every weight split)")
    out = {}
    for (K, S) in [(5, 8), (10, 16), (15, 24), (20, 32), (25, 40), (17, 27), (29, 46)]:
        D = 2 ** S - 3 ** K
        t = time.time()
        sols, nl, nr = mitm_all(K, S, D)
        log(f"  ({K},{S}): D = {D} = {fstr(D)} ({D.bit_length()} bits); words C({S},{K}); "
            f"MITM halves {nl}+{nr}; words with D | C(w): {len(sols)} [{time.time() - t:.1f}s]")
        assert not sols
        out[(K, S)] = (D, len(sols))
        # largest proper cancellation: for each prime p | D, words with (D/p) | C  <=> 3n+p cycles
        fac = factorize(D)
        if S <= 46:
            for p in fac:
                if p > 10 ** 4:
                    continue
                M = D // p
                t = time.time()
                sols, nl, nr = mitm_all(K, S, M)
                cyc = cycles_from_words(sols, p, K, S)
                prim = sorted(x for x, w in cyc.items() if w is not None and is_primitive(w))
                det = []
                for x in prim[:4]:
                    w = cyc[x]
                    g = gcd(K, S)
                    det.append((x, "unbalanced" if g > 1 and not has_balanced_rotation(w, g)
                                else ("balanced-rotation" if g > 1 else "prime signature")))
                log(f"      all but p = {p}: words with (D/{p}) | C: {len(sols)}; primitive 3n+{p} "
                    f"cycle minima {prim[:8]} {det} [{time.time() - t:.1f}s]")
    # valley closure: a 3n+1 cycle of slope s/k needs an odd state <= n*(k,s)
    log("  valley closure (covers every multiple (gk, gs) and every word at once):")
    for (k, s) in [(5, 8), (17, 27), (29, 46), (41, 65)]:
        nb = valley_bound(k, s, 1)
        worst = 0
        for n in range(1, nb + 1, 2):
            x, steps = n, 0
            while x != 1:
                x = (3 * x + 1) >> 1 if x & 1 else x >> 1
                steps += 1
            worst = max(worst, steps)
        log(f"      slope {s}/{k}: any cycle has an odd state <= {nb}; every odd n <= {nb} reaches 1 "
            f"within {worst} shortcut steps  =>  no 3n+1 cycle of signature ({k}g, {s}g) for any g")
        out[("valley", k, s)] = (nb, worst)
    D = 2 ** 65 - 3 ** 41
    log(f"  (41,65): D = {D} = {fstr(D)} ({D.bit_length()} bits); closed by the valley bound above")
    return out


# ---------------------------------------------------------------------------
# Part `barina`: 2^71-clearing convergent words, commutator knapsack, lifts
# ---------------------------------------------------------------------------

PREC = 640          # fixed-point precision (bits) of the interval arithmetic
ONE = 1 << PREC


def cf_log2_3(terms=40):
    """Exact partial quotients of log2(3) from rigorous integer enclosures of ln 2, ln 3."""
    def atanh_inv(n):
        tot, term, n2, m = 0, ONE // n, n * n, 0
        while term > 0:
            tot += term // (2 * m + 1)
            term //= n2
            m += 1
        return tot, m
    a3, m3 = atanh_inv(3)
    a5, m5 = atanh_inv(5)
    err = 4 * (m3 + m5) + 16
    ln2 = (2 * a3, 2 * a3 + err)                    # ln 2 = 2 atanh(1/3)
    ln3 = (2 * a3 + 2 * a5, 2 * a3 + 2 * a5 + 2 * err)   # ln 3 = ln 2 + 2 atanh(1/5)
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
    return cf, ln2, ln3


class Node:
    """Straight-line word: a bit, a concatenation, or a power."""
    __slots__ = ("kind", "a", "b", "n", "s", "k", "name", "_tri", "_aff")

    def __init__(self, kind, a=None, b=None, n=0, name=None):
        self.kind, self.a, self.b, self.n, self.name = kind, a, b, n, name
        if kind == "bit":
            self.s, self.k = 1, a
        elif kind == "cat":
            self.s, self.k = a.s + b.s, a.k + b.k
        else:
            self.s, self.k = a.s * n, a.k * n
        self._tri = {}
        self._aff = None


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


# --- rigorous interval affine maps x -> rho x + gam, rho = 3^k/2^s, gam = C/2^s ---
# value = (rho_lo, rho_hi, gam_lo, gam_hi, pmin_lo) in units of 2^-PREC, where
# pmin is a lower bound for min over all proper prefixes t of 3^(k_t)/2^(s_t) (incl. t = 0).

def aff_cat(u, v):
    rl = (u[0] * v[0]) >> PREC
    rh = -((-(u[1] * v[1])) >> PREC)
    gl = ((v[0] * u[2]) >> PREC) + v[2]
    gh = -((-(v[1] * u[3])) >> PREC) + v[3]
    pm = min(u[4], (u[0] * v[4]) >> PREC)
    return (rl, rh, gl, gh, pm)


def aff(node):
    if node._aff is not None:
        return node._aff
    if node.kind == "bit":
        t = (3 * ONE // 2, 3 * ONE // 2, ONE // 2, ONE // 2, ONE) if node.a else \
            (ONE // 2, ONE // 2, 0, 0, ONE)
    elif node.kind == "cat":
        t = aff_cat(aff(node.a), aff(node.b))
    else:
        base, n = aff(node.a), node.n
        t = None
        while n:
            if n & 1:
                t = base if t is None else aff_cat(t, base)
            base = aff_cat(base, base)
            n >>= 1
    node._aff = t
    return t


def letters(node, start, count):
    """The letters of the word at positions [start, start+count), without expanding it."""
    out = []
    def rec(nd, lo, hi):          # local window [lo, hi) inside nd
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


def dividing_primes(K, S, gs, plist):
    """For each g in gs: primes p in plist with p | 2^(gS) - 3^(gK)."""
    out = {g: [] for g in gs}
    for p in plist:
        if p < 5:
            continue
        r = pow(2, S % (p - 1), p) * pow(pow(3, K % (p - 1), p), -1, p) % p
        for g in gs:
            if pow(r, g, p) == 1:
                out[g].append(p)
    return out


def subset_sums(vals, M):
    out = [0]
    for v in vals:
        out += [(x + v) % M for x in out]
    return out


def choose_layers(primes, n_layers, n):
    """Disjoint sub-products of `primes`, each about 2^n, used as merge moduli."""
    remaining = list(primes)
    layers = []
    lo, hi = 1 << (n - 3), 1 << (n + 1)
    for _ in range(n_layers):
        best = None
        m = len(remaining)
        if m > 16:
            cand = sorted(remaining)[:16]
        else:
            cand = remaining
        for mask in range(1, 1 << len(cand)):
            prod = 1
            for t in range(len(cand)):
                if mask >> t & 1:
                    prod *= cand[t]
                    if prod > hi:
                        break
            if lo <= prod <= hi and (best is None or abs(prod.bit_length() - n) < abs(best[0].bit_length() - n)
                                     or (prod.bit_length() == best[0].bit_length() and prod > best[0])):
                best = (prod, [cand[t] for t in range(len(cand)) if mask >> t & 1])
        if best is None:
            break
        layers.append(best[0])
        for q in best[1]:
            remaining.remove(q)
    return layers


def ktree_plan(primes, n_sites_avail, n=16, tmax=4):
    """Pick the number of lists 2^t and the layer moduli; return (t, layers, log2 of the
    expected number of solutions) or None.  All quantities are integers."""
    M = 1
    for q in primes:
        M *= q
    best = None
    for t in range(1, tmax + 1):
        if (1 << t) * n > n_sites_avail:
            break
        layers = choose_layers(primes, t - 1, n)
        if len(layers) < t - 1:
            continue
        size = 1 << n
        cap = 1 << (n + 2)
        for m in layers:
            size = min(cap, size * size // m)
        mfin = M
        for m in layers:
            mfin //= m
        if size == 0:
            continue
        exp_log = 2 * size.bit_length() - 2 - mfin.bit_length()
        if exp_log >= 3:
            return (t, layers, exp_log)
        if best is None or exp_log > best[2]:
            best = (t, layers, exp_log)
    return None


def ktree_solutions(deltas, target, primes, plan, n=16):
    """Generalized-birthday (k-tree) solver for subset sums == target (mod prod(primes)),
    layered along CRT sub-moduli.  Yields lists of chosen indices.  Exact."""
    t, layers, _ = plan
    M = 1
    for q in primes:
        M *= q
    nl = 1 << t
    cap = 1 << (n + 2)
    groups = [deltas[i * n:(i + 1) * n] for i in range(nl)]
    levels = [[subset_sums(g, M) for g in groups]]      # level 0: plain value lists
    for m in layers:
        prev = levels[-1]
        cur = []
        for pi in range(0, len(prev), 2):
            L1, L2 = prev[pi], prev[pi + 1]
            want = target % m if pi + 2 == len(prev) else 0
            buckets = {}
            for i, e in enumerate(L1):
                v = e if isinstance(e, int) else e[0]
                buckets.setdefault(v % m, []).append(i)
            out = []
            for jx, e in enumerate(L2):
                v = e if isinstance(e, int) else e[0]
                hit = buckets.get((want - v) % m)
                if hit:
                    for i in hit:
                        e1 = L1[i]
                        v1 = e1 if isinstance(e1, int) else e1[0]
                        out.append(((v1 + v) % M, i, jx))
                    if len(out) >= cap:
                        break
            cur.append(out)
            del buckets
        levels.append(cur)

    def expand(level, li, ei):
        if level == 0:
            return [li * n + b for b in range(n) if ei >> b & 1]
        _, i, jx = levels[level][li][ei]
        return expand(level - 1, 2 * li, i) + expand(level - 1, 2 * li + 1, jx)

    La, Lb = levels[-1]
    idx = {}
    for i, e in enumerate(La):
        v = e if isinstance(e, int) else e[0]
        idx.setdefault(v, i)
    top = len(levels) - 1
    for jx, e in enumerate(Lb):
        v = e if isinstance(e, int) else e[0]
        i = idx.get((target - v) % M)
        if i is not None:
            yield expand(top, 0, i) + expand(top, 1, jx)


def certify_floor(segments):
    """Rigorous lower bound on every rational state of the cycle of the cyclic word
    seg_0 seg_1 ... (each an SLP node), by exact interval arithmetic."""
    tot = None
    for nd in segments:
        tot = aff(nd) if tot is None else aff_cat(tot, aff(nd))
    rl, rh, gl, gh, _ = tot
    assert rh < ONE, "word is not falling"
    # fixed point x0 = gam / (1 - rho)
    x_lo = (gl << PREC) // (ONE - rl)
    x_hi = -((-(gh << PREC)) // (ONE - rh))
    floor_lo = None
    start_lo, start_hi = x_lo, x_hi
    lo, hi = x_lo, x_hi
    for nd in segments:
        a = aff(nd)
        inner = (lo * a[4]) >> PREC            # every state inside the segment is >= x * pmin
        floor_lo = inner if floor_lo is None else min(floor_lo, inner)
        lo = ((a[0] * lo) >> PREC) + a[2]
        hi = -((-(a[1] * hi)) >> PREC) + a[3]
    # closure consistency of the enclosure
    assert lo <= start_hi and start_lo <= hi
    return floor_lo, (x_lo, x_hi)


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


def build_attack(cf, n, g, level, n_sites, plist, label, n_list=16):
    """Unbalanced commutator knapsack on the word W_n^g.

    Blocks: P = W_level (climbing for even level), Q = W_(level-1) (falling).  A site is an
    occurrence of W_(level+1) = P^a Q; switching it to P^(a-1) Q P preserves (K, S) exactly
    and adds 2^(prefix) 3^(suffix) (C(QP) - C(PQ)) to the numerator.  Every one of the g
    copies of W_n carries its own independent switch set, inside its leading W_J."""
    W = standard_words(cf, n)
    top = W[n]
    K1, S1 = top.k, top.s
    K, S = g * K1, g * S1
    assert gcd(K1, S1) == 1
    P, Q = W[level], W[level - 1]
    assert 3 ** P.k > 2 ** P.s and 3 ** Q.k < 2 ** Q.s        # climbing / falling
    a = cf[level + 1]
    site_plain = W[level + 1]
    site_swap = cat(power(P, a - 1), Q, P) if a > 1 else cat(Q, P)
    assert (site_swap.k, site_swap.s) == (site_plain.k, site_plain.s)
    assert letters(site_swap, 0, site_swap.s) != letters(site_plain, 0, site_plain.s)
    J = level + 1
    def count_sites(j):
        return sum(1 for x in expand_to(W[j], {level + 1, level}) if x.name == level + 1)
    while count_sites(J) < n_sites:
        J += 1
    items = expand_to(W[J], {level + 1, level})
    rest = []
    for j in range(J + 1, n + 1):
        # W_j = W_(j-1) . [W_(j-1)^(a_j - 1) W_(j-2)]
        rest.append(cat(power(W[j - 1], cf[j] - 1), W[j - 2]) if cf[j] > 1 else W[j - 2])
    assert sum(x.s for x in items) + sum(x.s for x in rest) == S1
    assert sum(x.k for x in items) + sum(x.k for x in rest) == K1
    site_idx, offs = [], []
    s_off = k_off = 0
    for i, it in enumerate(items):
        if it.name == level + 1 and len(site_idx) < n_sites:
            site_idx.append(i)
            offs.append((s_off, k_off))
        s_off += it.s
        k_off += it.k
    all_primes = dividing_primes(K1, S1, [g], plist)[g]
    # exact commutator of the two blocks (Lean: ghostSum_commutator, climb_fall_swap_lt)
    wP, wQ = letters(P, 0, P.s), letters(Q, 0, Q.s)
    kappa_exact = ghost_sum(wQ + wP) - ghost_sum(wP + wQ)
    assert kappa_exact == (2 ** Q.s - 3 ** Q.k) * ghost_sum(wP) - (2 ** P.s - 3 ** P.k) * ghost_sum(wQ)
    assert kappa_exact > 0
    # standard words: PQ and QP differ only in their last two letters (10 <-> 01), so the
    # switch moves one odd step by one position and the commutator is a pure power of two
    pq, qp = wP + wQ, wQ + wP
    assert pq[:-2] == qp[:-2] and pq[-2:] == (1, 0) and qp[-2:] == (0, 1)
    assert kappa_exact == 2 ** (P.s + Q.s - 2)
    # 2^S - 3^K = 2^S (1 - rho) with 1 - rho >= 2^-PREC * (ONE - rho_hi) > 2^-200
    rho_hi = aff(top)[1]
    assert rho_hi < ONE and (ONE - rho_hi).bit_length() > PREC - 200 and S1 - 200 > kappa_exact.bit_length()
    res = dict(label=label, n=n, g=g, K=K, S=S, level=level, P=(P.k, P.s), Q=(Q.k, Q.s), a=a,
               J=J, n_items=len(items), n_sites=len(site_idx), all_primes=all_primes,
               kappa_exact=kappa_exact)
    base_nodes = (items + rest) * g
    base_floor, _ = certify_floor(items + rest)
    res["base_floor_bits"] = base_floor.bit_length() - PREC
    spread = [(S * i) // 16 for i in range(16)]
    res["base_lifts"] = lifts_of(base_nodes, spread)
    # largest prefix of the prime list (by size) the k-tree can absorb
    primes, plan = list(all_primes), None
    while primes:
        plan = ktree_plan(primes, len(site_idx), n=n_list)
        if plan is not None:
            break
        primes = primes[:-1]
    M = 1
    for p in primes:
        M *= p
    res.update(primes=primes, M=M, plan=plan)
    if not primes:
        res.update(solved=(not all_primes), sigma=None, floor_bits=res["base_floor_bits"], lifts=[])
        return res
    tP, tQ = tri(P, M), tri(Q, M)
    kappa = (tri_cat(tQ, tP, M)[2] - tri_cat(tP, tQ, M)[2]) % M
    # site (copy j, r): each position r is used in exactly one copy (j = r mod g).  Modulo a
    # prime of 2^S1 - 3^K1 the same position in different copies has the same increment, so
    # reusing positions across copies would waste the knapsack's range; it also makes every
    # nonempty solution aperiodic.
    sites = [(r % g, r) for r in range(len(site_idx))]
    deltas = []
    for (j, r) in sites:
        so, ko = offs[r]
        pre = j * S1 + so + (a - 1) * P.s
        suf = K - j * K1 - ko - (a - 1) * P.k - P.k - Q.k
        deltas.append(pow(2, pre, M) * pow(3, suf, M) * kappa % M)
    c0 = None
    for nd in base_nodes:
        c0 = tri(nd, M) if c0 is None else tri_cat(c0, tri(nd, M), M)
    assert c0[0] == c0[1], "M must divide 2^S - 3^K"
    res["base_misses"] = [p for p in primes if c0[2] % p]
    sigma = None
    n_candidates = 0
    for picks in ktree_solutions(deltas, (-c0[2]) % M, primes, plan, n=n_list):
        n_candidates += 1
        if not picks:
            continue                      # the mechanical (periodic for g > 1) word itself
        sig_sets = [frozenset(r for (j, r) in (sites[i] for i in picks) if j == jj) for jj in range(g)]
        # aperiodic iff no proper shift e | g, e < g, leaves the switch sets invariant
        if any(all(sig_sets[jj] == sig_sets[(jj + e) % g] for jj in range(g))
               for e in range(1, g) if g % e == 0):
            continue
        sigma = sig_sets
        break
    res["n_candidates"] = n_candidates
    if sigma is None:
        res.update(solved=False)
        return res
    nodes = []
    switched_starts = []
    for jj in range(g):
        s_off = jj * S1
        for i, it in enumerate(items):
            r = site_idx.index(i) if i in site_idx else None
            if r is not None and r in sigma[jj]:
                nodes.append(site_swap)
                switched_starts.append(s_off)
            else:
                nodes.append(it)
            s_off += it.s
        nodes += rest
    c1 = None
    for nd in nodes:
        c1 = tri(nd, M) if c1 is None else tri_cat(c1, tri(nd, M), M)
    assert c1[2] == 0 and c1[0] == c1[1]
    for p in primes:                       # independent recheck prime by prime
        cp = None
        for nd in nodes:
            cp = tri(nd, p) if cp is None else tri_cat(cp, tri(nd, p), p)
        assert cp[2] == 0 and cp[0] == cp[1]
    assert sum(x.s for x in nodes) == S and sum(x.k for x in nodes) == K
    floor, _ = certify_floor(nodes)
    assert floor >> PREC >= BARINA
    lifts = lifts_of(nodes, sorted(set(spread + switched_starts)))
    res.update(solved=True, sigma=[sorted(x) for x in sigma],
               n_switched=sum(len(x) for x in sigma), floor_bits=floor.bit_length() - PREC,
               lifts=lifts, nodes=nodes)
    return res


def part_barina():
    log("=" * 78)
    log("PART barina: 2^71-clearing convergent words, unbalanced commutator knapsack, lifts")
    cf, ln2, ln3 = cf_log2_3(40)
    log(f"  exact CF of log2(3): {cf[:32]}")
    W = standard_words(cf, 31)
    for i in (21, 23, 25, 27):
        fl, _ = certify_floor([W[i]])
        log(f"  convergent n={i}: (K,S) = ({W[i].k}, {W[i].s}); certified rational floor of the "
            f"standard word: > 2^{fl.bit_length() - PREC - 1}  "
            f"({'clears' if fl >> PREC >= BARINA else 'below'} 2^71)")
    t = time.time()
    PL = 1 << 24
    plist = primes_upto(PL)
    log(f"  primes below 2^24: {len(plist)} [{time.time() - t:.1f}s]")
    results = []
    plans = [(23, 1), (23, 2), (23, 3), (23, 4), (23, 6), (27, 1), (27, 2), (27, 3), (27, 4), (27, 6)]
    for (n, g) in plans:
        t = time.time()
        label = f"n={n} g={g}"
        res = build_attack(cf, n, g, 4, 256, plist, label)
        res["time"] = time.time() - t
        results.append(res)
        log(f"  [{label}] K = {res['K']}, S = {res['S']}")
        log(f"      blocks P = W_4 {res['P']} (climbing), Q = W_3 {res['Q']} (falling); site "
            f"W_5 = P^{res['a']} Q -> P^{res['a'] - 1} Q P; {res['n_sites']} sites in the leading W_{res['J']} of the copies")
        log(f"      commutator C(QP) - C(PQ) = {res['kappa_exact']} = 2^{res['kappa_exact'].bit_length() - 1} "
            f"(PQ, QP differ only in the last two letters 10/01) < 2^(S-200) < 2^S - 3^K: "
            f"one switch never maps a cycle word to a cycle word")
        log(f"      primes < 2^24 dividing 2^S - 3^K: {res['all_primes']}")
        steps = [st for (_, _, st, _) in res["base_lifts"]]
        log(f"      mechanical word: certified rational floor > 2^{res['base_floor_bits'] - 1}; "
            f"{len(steps)} integer lifts all drop below 2^71 (crossing steps {min(steps)}..{max(steps)})")
        if not res["all_primes"]:
            log("      nothing to cancel below 2^24")
        elif not res["primes"]:
            log("      knapsack: no feasible plan")
        else:
            tt, layers, elog = res["plan"]
            log(f"      target M = {res['M']} = {' * '.join(map(str, res['primes']))} "
                f"({res['M'].bit_length()} bits); dropped primes: "
                f"{[p for p in res['all_primes'] if p not in res['primes']]}")
            log(f"      mechanical word misses: {res['base_misses']}; k-tree: {1 << tt} lists of 2^16, "
                f"layer moduli {layers}")
            if not res["solved"]:
                log(f"      knapsack: NOT solved ({res['n_candidates']} candidates)")
            else:
                steps = [st for (_, _, st, _) in res["lifts"]]
                log(f"      SOLVED: {res['n_switched']} switched sites, per copy {[len(x) for x in res['sigma']]}; "
                    f"M | C(w') and M | 2^S - 3^K (rechecked prime by prime); aperiodic")
                log(f"      switched word: certified rational floor > 2^{res['floor_bits'] - 1} (>= 2^71); "
                    f"{len(steps)} integer lifts all drop below 2^71 (crossing steps {min(steps)}..{max(steps)})")
                st, n0, step, x = res["lifts"][-1]
                log(f"      e.g. lift at offset {st}: n0 = {n0} ({n0.bit_length()} bits), first state "
                    f"< 2^71 at shortcut step {step}: {x}")
        log(f"      [{res['time']:.1f}s]")
    return results, cf


# ---------------------------------------------------------------------------
# Lean export: straight-line program for the kernel-checked Barina witness
# ---------------------------------------------------------------------------

def slp_program(nodes):
    """Compile a list of SLP nodes (concatenated left to right) into instructions
    `bit b` / `cat i j` with backward offsets (0 = most recent value)."""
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
    assert acc == len(prog) - 1
    return prog


def run_program(prog, M):
    """Reference evaluator (same semantics as the Lean `runProg`)."""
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


def lean_program(prog, per_line=8):
    toks = []
    for ins in prog:
        toks.append(f".bit {'true' if ins[1] else 'false'}" if ins[0] == "bit"
                    else f".cat {ins[1]} {ins[2]}")
    lines = []
    for i in range(0, len(toks), per_line):
        lines.append("  " + ", ".join(toks[i:i + per_line]))
    return "[\n" + ",\n".join(lines) + "]"


def part_lean_export(results):
    log("=" * 78)
    log("PART lean-export: straight-line programs for the kernel-checked witnesses")
    for res in results:
        if not res.get("solved") or not res.get("primes"):
            continue
        prog = slp_program(res["nodes"])
        v = run_program(prog, res["M"])
        assert v[0] == res["S"] and v[1] == res["K"] and v[2] == v[3] and v[4] == 0
        in_lean = {"n=27 g=1": "progN27", "n=23 g=4": "progN23G4", "n=27 g=4": "progN27G4"}.get(res["label"])
        log(f"  [{res['label']}] program length {len(prog)}; run = (S, K, 2^S mod M, 3^K mod M, C mod M) "
            f"= ({v[0]}, {v[1]}, {v[2]}, {v[3]}, {v[4]})"
            + (f"   [Lean: {in_lean}]" if in_lean else ""))
        if "--emit-lean" in sys.argv:
            tag = res["label"].split(" (")[0].replace("=", "").replace(" ", "_")
            log(f"-- BEGIN LEAN {tag} M={res['M']} S={res['S']} K={res['K']}")
            log(lean_program(prog))
            log(f"-- END LEAN {tag}")


# ---------------------------------------------------------------------------

def main():
    parts = [a for a in sys.argv[1:] if not a.startswith("--")]
    run_all = not parts
    log("Wave 12E exact computations (no floats; all checks are integer assertions)")
    if run_all or "identity" in parts:
        part_identity()
    if run_all or "walls" in parts:
        part_walls()
    if run_all or "classify" in parts:
        part_classify()
    if run_all or "calib" in parts:
        part_calib()
    if run_all or "tight" in parts:
        part_tight()
    if run_all or "barina" in parts:
        results, _ = part_barina()
        part_lean_export(results)
    log("=" * 78)
    log(f"COUNTEREXAMPLE FOUND: NO   (total {time.time() - T0:.1f}s)")


if __name__ == "__main__":
    main()
