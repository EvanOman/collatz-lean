#!/usr/bin/env python3
"""Wave 13B: Mersenne-core affine coalescence automaton, post-escape crash law, word collapse.

Exact integer arithmetic only (Python int, Fraction).  Sections:

  A. self-tests of the main Lean statements of Collatz/Wave13/MersenneCoalescenceAndCarryRenewal.lean
  B. the affine-pair automaton for (x, a x + b) under the shortcut map T_q,d(n) = n/2 | (q n + d)/2
     - exact transition rule on the relation  c*y = a*x + b
     - exact class-merge counts c_s (brute force over all residues mod 2^s == automaton DP)
     - 3n-1 control (exact conjugacy) and 5n+1 control (no coalescence)
  C. Mersenne merge families: which residues L mod 2^a force T^(L+s)(2^L-1) = T^(L+1+s)(2^(L+1)-1)
  D. the 2^L - 1 cluster census at the 2^71 floor, explained pair by pair
  E. post-escape crash law v2(3^L - 1) and the post-crash residue law
  F. word collapse (every parity word is a prefix of an orbit reaching 1) and Terras survivors

Run:  python3 scripts/wave13_13b.py            (full)
      python3 scripts/wave13_13b.py --quick    (smoke test)
"""
import random
import resource
import sys
import time
from collections import defaultdict
from fractions import Fraction
from math import comb, gcd

FLOOR = 1 << 71
MERGED = (1, 0, 1)


# ----------------------------------------------------------------------------------------
# basic maps
# ----------------------------------------------------------------------------------------
def T(n, q=3, d=1):
    """Shortcut map n/2 | (q n + d)/2 on Z (Python >> is floor division)."""
    return n >> 1 if n & 1 == 0 else (q * n + d) >> 1


def iterate(n, t, q=3, d=1):
    for _ in range(t):
        n = T(n, q, d)
    return n


def odd_count(n, t, q=3, d=1):
    k = 0
    for _ in range(t):
        k += n & 1
        n = T(n, q, d)
    return k


def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1


def frac(x, digits=4):
    """Exact rational -> truncated decimal string (integer arithmetic only)."""
    x = Fraction(x)
    s = x.numerator * 10 ** digits // x.denominator
    return f"{s // 10 ** digits}.{s % 10 ** digits:0{digits}d}"


# ----------------------------------------------------------------------------------------
# B. the affine-pair automaton
# ----------------------------------------------------------------------------------------
def pair_step(state, ex, q=3, d=1):
    """One synchronized step of the relation c*y = a*x + b (a, c odd powers of q).

    ex is the parity bit of x.  The parity of y is forced: ey = ex XOR (b mod 2).
    Substituting x = (2x' - d ex)/q^ex, y = (2y' - d ey)/q^ey gives
        c q^ex * y' = a q^ey * x' + (b q^(ex+ey) - a d ex q^ey + c d ey q^ex)/2,
    which is then divided by gcd(a', b', c') (a power of q).  The merged relation is (1, 0, 1).
    """
    a, b, c = state
    ey = ex ^ (b & 1)
    b2 = b * q ** (ex + ey) - a * d * ex * q ** ey + c * d * ey * q ** ex
    assert b2 & 1 == 0
    a2, c2, b2 = a * q ** ey, c * q ** ex, b2 >> 1
    g = gcd(gcd(a2, c2), b2)
    return (a2 // g, b2 // g, c2 // g)


def class_merge_brute(r, s, a=3, b=2, q=3, d=1):
    """ClassMerge s r: T^s r = T^s(a r + b) and q^K(s,r) = a * q^K(s, a r + b)."""
    x, y, kx, ky = r, a * r + b, 0, 0
    for _ in range(s):
        kx += x & 1
        ky += y & 1
        x, y = T(x, q, d), T(y, q, d)
    return x == y and q ** kx == a * q ** ky


def automaton_dp(start, smax, q=3, d=1, cap=400000):
    """Exact distribution of the automaton state under uniform parity bits.

    Returns the list of merged masses m_s (out of 2^s) for s = 0..S, S <= smax, stopping when the
    number of live states exceeds cap, and the state-count history."""
    dist = {start: 1}
    merged = [dist.get(MERGED, 0)]
    sizes = [len(dist)]
    for _ in range(smax):
        nd = defaultdict(int)
        for st, w in dist.items():
            if st == MERGED:
                nd[MERGED] += 2 * w
            else:
                nd[pair_step(st, 0, q, d)] += w
                nd[pair_step(st, 1, q, d)] += w
        dist = nd
        merged.append(dist.get(MERGED, 0))
        sizes.append(len(dist))
        if len(dist) > cap:
            break
    return merged, sizes, dist


def automaton_mc(start, trials, smax, rng, q=3, d=1, first_bit=None):
    """Monte Carlo merge times of the automaton under uniform bits (None = not merged by smax).

    Inlined version of pair_step for reduced states (gcd(a, c) = 1); checked against pair_step
    in section A.  first_bit forces the parity of x at the first step."""
    times = []
    getbit = rng.getrandbits
    for _ in range(trials):
        a, b, c = start
        t = 0
        merged = (a == 1 and b == 0 and c == 1)
        while not merged and t < smax:
            ex = getbit(1) if (t > 0 or first_bit is None) else first_bit
            a, b, c = fast_step(a, b, c, ex, q, d)
            t += 1
            merged = (b == 0 and a == 1 and c == 1)
        times.append(t if merged else None)
    return times


def fast_step(a, b, c, ex, q, d):
    if ex:
        if b & 1:                      # x odd, y even
            b = (b * q - a * d) >> 1
            if a != 1:
                a //= q
                b //= q
            else:
                c *= q
        else:                          # both odd
            b = (q * b - a * d + c * d) >> 1
    else:
        if b & 1:                      # x even, y odd
            b = (b * q + c * d) >> 1
            if c != 1:
                c //= q
                b //= q
            else:
                a *= q
        else:                          # both even
            b >>= 1
    return a, b, c


def tail_fn(times):
    """times -> function s -> exact fraction of trials not merged by step s."""
    import bisect
    srt = sorted(t for t in times if t is not None)
    n = len(times)
    return lambda s: Fraction(n - bisect.bisect_right(srt, s), n)


# ----------------------------------------------------------------------------------------
# A. self-tests of the Lean statements
# ----------------------------------------------------------------------------------------
def section_A(quick, rng):
    print("A. self-tests of the Lean statements")
    reps = 300 if quick else 3000
    for _ in range(reps):
        t = rng.randrange(0, 40)
        r = rng.getrandbits(rng.randrange(1, 90))
        m = rng.getrandbits(rng.randrange(1, 90))
        K = odd_count(r, t)
        assert iterate(r + (m << t), t) == iterate(r, t) + 3 ** K * m      # shadow_tracking
        assert odd_count(r + (m << t), t) == K                              # oddCount_shadow
        for j in range(t):                                                  # shadow_parity
            assert iterate(r + (m << t), j) & 1 == iterate(r, j) & 1
        L = rng.randrange(0, 60)
        assert iterate((m + 1 << L) - 1, L) == 3 ** L * (m + 1) - 1         # mersenne_shadow
        # affine_pair_coalescence / affine_pair_merge_rigid
        a, b, s = rng.choice([(3, 2), (9, 8), (27, 26), (1, 1), (3, 1)]) + (rng.randrange(1, 12),)
        r = rng.randrange(1 << s)
        eqT = iterate(r, s) == iterate(a * r + b, s)
        eqK = 3 ** odd_count(r, s) == a * 3 ** odd_count(a * r + b, s)
        hits = [mm for mm in range(40) if iterate(r + (mm << s), s) ==
                iterate(a * (r + (mm << s)) + b, s)]
        if eqT and eqK:
            assert len(hits) == 40
        if not eqK:
            assert len(hits) <= 1
        # fast_step == pair_step
        st = (3, 2, 1)
        for _ in range(60):
            ex = rng.getrandbits(1)
            assert fast_step(*st, ex, 3, 1) == pair_step(st, ex, 3, 1)
            st = pair_step(st, ex, 3, 1)
        st = (25, 8, 1)
        for _ in range(40):
            ex = rng.getrandbits(1)
            assert fast_step(*st, ex, 5, 1) == pair_step(st, ex, 5, 1)
            st = pair_step(st, ex, 5, 1)
    # classMerge_add, classMerge_mono, mergeCount_table, merge_density_exact
    table = {1: 0, 2: 1, 3: 3, 4: 7, 5: 15, 6: 31, 7: 63, 8: 128, 9: 260, 10: 527}
    for s, cnt in table.items():
        cls = [class_merge_brute(r, s) for r in range(1 << s)]
        assert sum(cls) == cnt
        for r in range(1 << s):
            assert class_merge_brute(r + (1 << s) * 5, s) == cls[r]
            if cls[r]:
                assert class_merge_brute(r, s + 1)
        if s <= 8:
            assert sum(class_merge_brute(x, s) for x in range(3 << s)) == 3 * cnt
    # first_level_merge
    for k in range(0, 12):
        for m in range(1, 200):
            if (3 ** k * m) % 4 == 3:
                x = (m << k) - 1
                assert iterate(x, k + 2) == iterate(3 * x + 2, k + 2)
    # Lean instances of mersenne_merge_of_class and the certified table
    for (r, mod, s) in [(1, 2, 2), (30, 64, 8), (78, 128, 9), (110, 256, 10), (198, 256, 10)]:
        for qq in range(0, 6):
            L = r + mod * qq
            assert iterate((1 << L) - 1, L + s) == iterate((1 << (L + 1)) - 1, L + 1 + s)
    for qq in range(0, 6):                       # mersenne_merge_29_mod_64_gap_three
        L = 29 + 64 * qq
        assert iterate((1 << L) - 1, L + 8) == iterate((1 << (L + 3)) - 1, L + 3 + 8)
    cert = [sum(class_merge_brute(3 ** r - 1, a + 3) for r in range(1 << (a + 1)))
            for a in range(8 if quick else 10)]          # mersenne_certified_table
    assert cert == [1, 2, 4, 8, 16, 33, 67, 136, 275, 554][:len(cert)], cert
    for L in range(2, 300, 2):                   # mersenne_even_post_crash_step
        v = 2 + v2(L)
        assert iterate(3 ** L - 1, v + 1) == (3 ** (L + 1) + 2 ** v - 3) >> (v + 1)
        if L % 4 == 2:                           # mersenne_two_mod_four_post_crash
            assert iterate(3 ** L - 1, 3) == (3 ** L - 1) // 8
            assert iterate(3 ** L - 1, 4) == (3 ** (L + 1) + 5) // 16
    # mersenne_even_post_crash_relation, pair_after_crash
    for L in range(2, 300, 2):
        v = 2 + v2(L)
        u = iterate(3 ** L - 1, v)
        assert u & 1 and u == (3 ** L - 1) >> v
        assert iterate(3 ** (L + 1) - 1, v) == 3 ** (v // 2 + 1) * u + (2 - v % 2)
    # sign conjugacy (Tz_neg)
    for _ in range(reps):
        n = rng.randrange(-10 ** 9, 10 ** 9)
        assert T(-n, 3, -1) == -T(n, 3, 1)
    print("   shadow tracking, affine coalescence + rigidity, class periodicity, merge counts,"
          " first-level merges,")
    print(f"   Mersenne families, certified table {cert}, even post-crash relation and step,"
          " sign conjugacy: OK")


def section_B(quick, rng):
    print("\nB. affine-pair automaton for the relation c*y = a*x + b")
    # B0: the automaton tracks the true pair exactly
    for (q, d, a, b) in [(3, 1, 3, 2), (3, 1, 9, 8), (3, -1, 3, -2), (5, 1, 25, 8), (3, 1, 27, 26)]:
        for _ in range(100 if quick else 1000):
            x = rng.getrandbits(200) + (1 << 220)
            y = a * x + b
            st = (a, b, 1)
            for _ in range(150):
                st = pair_step(st, x & 1, q, d)
                x, y = T(x, q, d), T(y, q, d)
                aa, bb, cc = st
                assert cc * y == aa * x + bb and gcd(aa, cc) == 1
                if st == MERGED:
                    assert x == y
    print("   relation c*y = a*x + b is preserved exactly along true orbits"
          " (3n+1: (x,3x+2), (x,9x+8), (x,27x+26); 3n-1: (x,3x-2); 5n+1: (x,25x+8))")

    # B1: the first states from (3, 2, 1)
    print("   transition table from (a,b,c) = (3,2,1)  [y = 3x+2]   (bit of x: next state)")
    seen, frontier = {(3, 2, 1)}, [(3, 2, 1)]
    rows = 0
    while frontier and rows < 12:
        st = frontier.pop(0)
        n0, n1 = pair_step(st, 0), pair_step(st, 1)
        print(f"     {str(st):>14}: 0 -> {str(n0):<14} 1 -> {n1}")
        rows += 1
        for n in (n0, n1):
            if n not in seen and n != MERGED:
                seen.add(n)
                frontier.append(n)
    print("     merges happen only through y = 3x+1 with x odd (state (3,1,1), bit 1) or its"
          " mirror x = 3y+1 with y odd (state (1,-1,3), bit 0)")

    # B2: exact class-merge counts, brute force vs automaton DP
    S_brute = 12 if quick else 18
    merged, sizes, _ = automaton_dp((3, 2, 1), 24 if quick else 64, cap=20000 if quick else 400000)
    for s in range(1, S_brute + 1):
        cnt = sum(1 for r in range(1 << s) if class_merge_brute(r, s))
        assert cnt == merged[s], (s, cnt, merged[s])
    print(f"   class-merge counts c_s = #{{r < 2^s : class r merges by step s}} for (x, 3x+2):"
          f" brute force == automaton DP for s <= {S_brute}")
    print("     s    c_s                      p_s = c_s/2^s   live states")
    for s in list(range(1, 13)) + list(range(16, len(merged), 4)):
        if s < len(merged):
            print(f"     {s:<4d} {merged[s]:>22d}   {frac(Fraction(merged[s], 1 << s), 6)}"
                  f"        {sizes[s]}")
    S_exact = len(merged) - 1
    p_exact = [Fraction(m, 1 << s) for s, m in enumerate(merged)]
    print(f"   exact DP reached depth {S_exact} ({sizes[-1]} live states):"
          f" p_{S_exact} = {frac(p_exact[S_exact], 6)}")

    # B2b: sporadic merges (equality of iterates without the class condition)
    spor = []
    for s in range(1, 13):
        for r in range(1 << s):
            if iterate(r, s) == iterate(3 * r + 2, s) and not class_merge_brute(r, s):
                spor.append((s, r))
    print(f"   sporadic merges (T^s r = T^s(3r+2) but the class does not merge), s <= 12,"
          f" r < 2^s: {len(spor)} {spor[:6]}")

    # B3: 3n-1 control: exact conjugacy  r <-> -r
    for s in range(1, (10 if quick else 14) + 1):
        c_plus = [class_merge_brute(r, s, 3, 2, 3, 1) for r in range(1 << s)]
        c_minus = [class_merge_brute(r, s, 3, -2, 3, -1) for r in range(1 << s)]
        assert sum(c_plus) == sum(c_minus)
        for r in range(1 << s):
            assert c_plus[r] == c_minus[(-r) % (1 << s)]
    m_minus, _, _ = automaton_dp((3, -2, 1), 20, 3, -1)
    assert m_minus[:21] == merged[:21]
    print("   3n-1 control: (x, 3x-2) under 3n-1 has the SAME class-merge counts as (x, 3x+2)"
          " under 3n+1,")
    print("     and class r merges for 3n+1 iff class -r merges for 3n-1 (exact conjugacy"
          " T_-(n) = -T_+(-n)): the automaton is sign-blind")
    # 5n+1 exact DP
    m5, _, _ = automaton_dp((25, 8, 1), 22, 5, 1, cap=200000)
    m5b, _, _ = automaton_dp((5, 1, 1), 22, 5, 1, cap=200000)
    k5 = len(m5) - 1
    k5b = len(m5b) - 1
    print(f"   5n+1 exact DP: (x,25x+8) p_{k5} = {frac(Fraction(m5[k5], 1 << k5), 6)};"
          f"  (x,5x+1) p_1 = {frac(Fraction(m5b[1], 2), 4)}, p_{k5b} ="
          f" {frac(Fraction(m5b[k5b], 1 << k5b), 6)}"
          f"   (3n+1 (x,3x+2): p_{min(k5, S_exact)} = {frac(p_exact[min(k5, S_exact)], 6)})")

    # B4: Monte Carlo tails
    trials = 1000 if quick else 4000
    smax = 2000 if quick else 20000
    marks = [10, 30, 100, 300, 1000, 3000, 10000, 20000]
    print(f"   Monte Carlo merge-time tails (uniform parity bits): fraction NOT merged by"
          f" step s")
    print("     pair            trials " + "".join(f"{m:>8d}" for m in marks if m <= smax))
    tails = {}
    for name, start, q, d, tr, sm in [
            ("3n+1 (x,3x+2)", (3, 2, 1), 3, 1, trials, smax),
            ("3n-1 (x,3x-2)", (3, -2, 1), 3, -1, trials // 2, min(smax, 3000)),
            ("3n+1 (x,9x+8)", (9, 8, 1), 3, 1, trials // 2, min(smax, 3000)),
            ("3n+1 (x,x+1)", (1, 1, 1), 3, 1, trials // 2, min(smax, 3000)),
            ("5n+1 (x,25x+8)", (25, 8, 1), 5, 1, trials // 4, min(smax, 3000)),
            ("5n+1 (x,5x+1)", (5, 1, 1), 5, 1, trials // 4, min(smax, 3000))]:
        times = automaton_mc(start, tr, sm, rng, q, d)
        tf = tail_fn(times)
        tails[name] = (tf, sm)
        print(f"     {name:<15s} {tr:>6d} "
              + "".join((f"{frac(tf(m), 4):>8s}" if m <= sm else "       -")
                        for m in marks if m <= smax))
    tf, sm = tails["3n+1 (x,3x+2)"]
    # local decay exponent  -d log(tail) / d log(s)  between marks (float only for display)
    import math
    ex = []
    pts = [m for m in marks if m <= sm and tf(m) > 0]
    for u, w in zip(pts, pts[1:]):
        ex.append(f"{-(math.log(float(tf(w))) - math.log(float(tf(u)))) / (math.log(w) - math.log(u)):.2f}")
    print(f"     local decay exponents of the (x,3x+2) tail between consecutive marks: {ex}")
    return p_exact, tails


# ----------------------------------------------------------------------------------------
# C. Mersenne merge families
# ----------------------------------------------------------------------------------------
def mersenne_merge_step(L, smax, gap=1):
    """Least s <= smax such that the class of 3^L - 1 merges with 3^(L+gap) - 1 (else None)."""
    x = 3 ** L - 1
    st = (3 ** gap, 3 ** gap - 1, 1)
    for s in range(1, smax + 1):
        st = pair_step(st, x & 1)
        x = T(x)
        if st == MERGED:
            return s
    return None


def section_C(quick):
    print("\nC. Mersenne merge families: L = r (mod 2^a)  =>"
          "  T^(L+s)(2^L-1) = T^(L+gap+s)(2^(L+gap)-1),  s <= a+2")
    A = 10 if quick else 15
    Lmax = 300 if quick else 1100
    all_fams = {}
    for gap in (1, 3):
        print(f"   gap {gap}:   a   certified residues mod 2^a   density    new primitive"
              f" families  r mod 2^a : s")
        prev = set()
        fam = {}
        for a in range(1, A + 1):
            mod = 1 << a
            cert = {}
            for r in range(mod):
                s = mersenne_merge_step(r if r >= 1 else mod, a + 2, gap)
                if s is not None:
                    cert[r] = s
            new = sorted((r, s) for r, s in cert.items() if (r % (mod >> 1)) not in prev)
            if a == 1:
                new = sorted(cert.items())
            prev = set(cert)
            for r, s in new:
                fam[(a, r)] = s
            shown = ", ".join(f"{r}:{s}" for r, s in new[:5]) + (" ..." if len(new) > 5 else "")
            print(f"            {a:<3d} {len(cert):>8d} / {mod:<8d}      "
                  f"{frac(Fraction(len(cert), mod), 5)}    {len(new):>4d}  [{shown}]")
        checked = 0
        for (a, r), s in fam.items():
            L = r if r >= 1 else (1 << a)
            while L <= Lmax:
                assert iterate(3 ** L - 1, s) == iterate(3 ** (L + gap) - 1, s), (a, r, s, L)
                if L <= 48:
                    assert iterate((1 << L) - 1, L + s) == \
                        iterate((1 << (L + gap)) - 1, L + gap + s)
                checked += 1
                L += 1 << a
        print(f"          {len(fam)} primitive families verified on {checked} true orbits"
              f" (L <= {Lmax})")
        all_fams[gap] = fam
    return all_fams


# ----------------------------------------------------------------------------------------
# D. cluster census
# ----------------------------------------------------------------------------------------
def cross_floor(n, q=3, d=1, floor=FLOOR):
    t = 0
    while n >= floor:
        n = n >> 1 if n & 1 == 0 else (q * n + d) >> 1
        t += 1
    return n, t


def pair_merge_time(x, y, floor=FLOOR, q=3, d=1, cap=None):
    """Synchronized merge step of two orbits; None if either drops below floor first."""
    s = 0
    while x != y:
        if (floor is not None and (x < floor or y < floor)) or (cap is not None and s >= cap):
            return None
        x = x >> 1 if x & 1 == 0 else (q * x + d) >> 1
        y = y >> 1 if y & 1 == 0 else (q * y + d) >> 1
        s += 1
    return s


def census(escape, Llo, Lhi, q=3, d=1):
    """Clusters of the starts escape(L) by first value below the floor."""
    clusters = defaultdict(list)
    post = {}
    for L in range(Llo, Lhi + 1):
        v, t = cross_floor(escape(L), q, d)
        clusters[v].append(L)
        post[L] = t
    return clusters, post


def section_D(quick, rng):
    Lhi = 300 if quick else 1024
    print(f"\nD. cluster census of the Mersenne cores 2^L - 1, L = 72..{Lhi}, at the 2^71 floor")
    clusters, post = census(lambda L: 3 ** L - 1, 72, Lhi)      # T^L(2^L - 1) = 3^L - 1
    sizes = sorted((len(v) for v in clusters.values()), reverse=True)
    ncl = len(clusters)
    print(f"   {Lhi - 71} cores -> {ncl} distinct first values below 2^71; sizes {sizes}")
    sync = all(len({post[L] for L in v}) == 1 for v in clusters.values())
    print(f"   in every cluster the post-escape crossing step is the same for all members"
          f" (merges are synchronized after escape): {sync}")
    # adjacent pairs
    merge_step = {}
    for L in range(72, Lhi):
        merge_step[L] = pair_merge_time(3 ** L - 1, 3 ** (L + 1) - 1)
    odd_steps = {merge_step[L] for L in range(73, Lhi, 2)}
    assert odd_steps == {2}
    ev = [(L, merge_step[L]) for L in range(72, Lhi, 2)]
    unmerged = [L for L, s in ev if s is None]
    blocks = (Lhi - 71) - len(range(73, Lhi, 2))
    runs = 1 + len(unmerged)
    print(f"   step 1 (Lean mersenne_merge_odd): every odd L merges with L+1 two steps after"
          f" escape -> {blocks} odd-even blocks")
    print(f"   step 2: {len(ev) - len(unmerged)} of {len(ev)} even L merge with L+1 above the"
          f" floor -> {runs} runs of consecutive L")
    is_runs = all(sorted(v) == list(range(min(v), max(v) + 1)) for v in clusters.values())
    print(f"   step 3: non-adjacent merges (L, L+j), j >= 3, glue {runs - ncl} further runs"
          f" -> {ncl} clusters   (clusters are runs of consecutive L: {is_runs})")
    ev_merged = sorted(s for _, s in ev if s is not None)
    print("   even L, merge step with L+1 (post-escape): quantiles "
          + ", ".join(f"q{int(qq * 100)}={ev_merged[min(len(ev_merged) - 1, int(qq * len(ev_merged)))]}"
                      for qq in (0.1, 0.25, 0.5, 0.75, 0.9)))
    third = len(ev) // 3
    for name, part in (("small L", ev[:third]), ("middle L", ev[third:2 * third]),
                       ("large L", ev[2 * third:])):
        row = [Fraction(sum(1 for _, s in part if s is not None and s <= cut), len(part))
               for cut in (16, 64, 256, 1024, 4096)]
        print(f"     {name:<9s} (L {part[0][0]}..{part[-1][0]}): fraction merged by step"
              f" 16/64/256/1024/4096 = " + " ".join(frac(v, 3) for v in row))
    # automaton model conditioned on the crash:  start (3^(v/2+1), 2 - v%2, 1), next bit odd
    tr = 300 if quick else 1500
    cap = max(post.values())
    tfs = {}
    for v in range(3, 9):
        times = automaton_mc((3 ** (v // 2 + 1), 2 - v % 2, 1), tr, cap, rng, first_bit=1)
        tfs[v] = tail_fn(times)
    pred = Fraction(0)
    pred_by = defaultdict(Fraction)
    obs_by = defaultdict(int)
    for L, s in ev:
        v = 2 + v2(L)
        avail = min(post[L], post[L + 1]) - v
        p = tfs[min(v, 8)](max(avail, 0))
        pred += p
        pred_by[min(v, 8)] += p
        obs_by[min(v, 8)] += s is None
    print(f"   automaton model started from the post-crash relation (Lean"
          f" mersenne_even_post_crash_relation), uniform bits afterwards:")
    print(f"     expected even L not merged with L+1 above the floor: {frac(pred, 1)}"
          f"   observed: {len(unmerged)}")
    print("     by v = 2 + v2(L) (model / observed): "
          + ", ".join(f"v={v}{'+' if v == 8 else ''}: {frac(pred_by[v], 1)} / {obs_by[v]}"
                      for v in sorted(pred_by)))
    # controls
    ctl_ind = ctl_aff = 0
    for L in range(72, Lhi, 2):
        bits = int(L * 1.585)
        x = rng.getrandbits(bits) | (1 << bits)
        ctl_ind += pair_merge_time(x, rng.getrandbits(bits) | (1 << bits)) is not None
        ctl_aff += pair_merge_time(x, 3 * x + 2) is not None
    print(f"   controls with random x of the size of 3^L: independent pairs (x, x') merging"
          f" above the floor: {ctl_ind} of {len(ev)};  affine pairs (x, 3x+2): {ctl_aff} of"
          f" {len(ev)}")
    # fixed cofactor: cores 2^L m - 1 keep the relation (x, 3x+2); a fresh m per L destroys it
    fixed = []
    for _ in range(1 if quick else 3):
        m = rng.getrandbits(16) | (1 << 15) | 1
        cl, _ = census(lambda L: 3 ** L * m - 1, 72, Lhi)
        fixed.append((m, len(cl)))
    fresh, _ = census(lambda L: 3 ** L * (rng.getrandbits(16) | (1 << 15) | 1) - 1, 72, Lhi)
    print(f"   prediction test: cores 2^L m - 1 with ONE fixed odd 16-bit m for all L keep"
          f" y = 3x+2: clusters (m, count) = {fixed};")
    print(f"     a fresh random m for each L (12F's control): {len(fresh)} clusters of"
          f" {Lhi - 71}")

    # 3n-1 census: cores 2^L + 1 (the +1 shadow of 3n-1), T_-^L(2^L+1) = 3^L + 1
    for L in range(1, 60):
        assert iterate((1 << L) + 1, L, 3, -1) == 3 ** L + 1
    cl, _ = census(lambda L: 3 ** L + 1, 72, Lhi, 3, -1)
    steps = defaultdict(set)
    unm = 0
    for L in range(72, Lhi):
        s = pair_merge_time(3 ** L + 1, 3 ** (L + 1) + 1, FLOOR, 3, -1)
        if s is None:
            unm += 1
        else:
            steps[L % 2].add(s)
    assert steps[0] == {2}
    print(f"   3n-1 census (cores 2^L + 1, escape 3^L + 1, relation (x, 3x-2)):"
          f" {Lhi - 71} cores -> {len(cl)} clusters;")
    print(f"     EVEN L always merge with L+1 at step 2, odd L from step {min(steps[1])} on,"
          f" {unm} adjacent pairs unmerged: same mechanism, parities swapped")
    for L in range(1, 400):
        assert v2(3 ** L + 1) == (2 if L % 2 else 1)
    print("     but v2(3^L + 1) = 1 (L even), 2 (L odd): no long crash for 3n-1")
    cl2, _ = census(lambda L: (1 << L) - 1, 72, Lhi, 3, -1)
    print(f"     control: 3n-1 started at 2^L - 1 (which shadows the 3n-1 cycle -1 <-> -2):"
          f" {len(cl2)} clusters")

    # 5n+1: cores (4^j - 1)/3 shadow -1/3; escape (25^j - 1)/3; relation (x, 25x+8)
    win = 300 if quick else 2000
    jhi = 60 if quick else 200
    merged5 = 0
    for j in range(20, jhi):
        x = (25 ** j - 1) // 3
        if j <= 40:
            assert iterate((4 ** j - 1) // 3, 2 * j, 5, 1) == x
        merged5 += pair_merge_time(x, 25 * x + 8, None, 5, 1, cap=win) is not None
    print(f"   5n+1 census (cores (4^j-1)/3, escape (25^j-1)/3, relation (x, 25x+8)):"
          f" {merged5} of {jhi - 20} adjacent pairs merge within {win} post-escape steps")
    return ncl, unmerged


# ----------------------------------------------------------------------------------------
# E. crash law
# ----------------------------------------------------------------------------------------
def section_E(quick):
    Lhi = 600 if quick else 4096
    print(f"\nE. post-escape crash law, L = 1..{Lhi}")
    for L in range(1, Lhi + 1):
        x = 3 ** L - 1
        v = v2(x)
        assert v == (1 if L % 2 else 2 + v2(L))
        if L <= 400:
            n = (1 << L) - 1
            y = iterate(n, L)
            assert y == x
            for j in range(v + 1):
                assert iterate(x, j) == x >> j
            assert (x >> v) & 1 == 1
    print("   v2(3^L - 1) = 1 (L odd), 2 + v2(L) (L even): exactly that many forced halvings"
          " after the peak 3^L - 1")
    # post-crash residue law: L = 2^k l,  u = (3^L - 1)/2^(k+2)  =  l * w_k  (mod 2^(k+2))
    for k in range(1, 9):
        w = (3 ** (1 << k) - 1) >> (k + 2)
        assert (3 ** (1 << k) - 1) == w << (k + 2) and w & 1
        assert w % 8 == (1 if k == 1 else 5)
        for l in range(1, 200):
            L = (1 << k) * l
            u = (3 ** L - 1) >> (k + 2)
            assert (u - l * w) % (1 << (k + 2)) == 0
    print("   post-crash residue: L = 2^k l => (3^L - 1)/2^(k+2) = l * w_k (mod 2^(k+2)),"
          " w_k = (3^(2^k) - 1)/2^(k+2), w_1 = 1, w_k = 5 (mod 8) for k >= 2")
    for L in range(2, Lhi + 1, 2):
        u = (3 ** L - 1) >> v2(3 ** L - 1)
        l = L >> v2(L)
        if L % 4 == 2:
            assert u % 8 == l % 8
        else:
            assert u % 8 == (5 * l) % 8
        # second crash length  v2(3u + 1)
        c2 = v2(3 * u + 1)
        key = (L % 4 == 2, l % 8)
        expect = {(True, 1): 2, (True, 3): 1, (True, 7): 1, (False, 3): 1, (False, 5): 2,
                  (False, 7): 1}
        if key in expect:
            assert c2 == expect[key]
        else:
            assert c2 >= 3
    for L in range(1, Lhi + 1, 2):
        u = (3 ** L - 1) >> 1
        assert u % 4 == 1 and (3 * u + 1) == (3 ** (L + 1) - 1) // 2
        assert v2(3 * u + 1) == 1 + v2(L + 1)
    print("   second crash: L odd -> v2(3u+1) = 1 + v2(L+1);  L = 2 (mod 4), l = L/2:"
          " l=1 (8) -> 2, l=3 (4) -> 1, l=5 (8) -> >=3;")
    print("                 L = 0 (mod 4), l = odd part: l=5 (8) -> 2, l=3 (4) -> 1,"
          " l=1 (8) -> >=3")
    # post-escape itinerary depends only on L mod 2^a for a+2 steps
    for a in range(1, 9):
        for r in range(1, (1 << a) + 1):
            base = [iterate(3 ** r - 1, j) & 1 for j in range(a + 2)]
            for q in range(1, 6):
                L = r + q * (1 << a)
                assert [iterate(3 ** L - 1, j) & 1 for j in range(a + 2)] == base
    print("   the first a+2 post-escape parities of 2^L - 1 depend only on L mod 2^a (a >= 1)")


# ----------------------------------------------------------------------------------------
# F. word collapse and Terras survivors
# ----------------------------------------------------------------------------------------
def word_class(w):
    """Least c >= 0 following the parity word w (list of 0/1)."""
    c, L = 0, 0
    for bit in w:
        if (iterate(c, L) & 1) != bit:
            c += 1 << L
        L += 1
    return c


def collapse_witness(w):
    """n0 following w with T^len(w)(n0) = 2^N, as in the Lean proof of every_word_reaches_one."""
    L = len(w)
    c = word_class(w)
    K = sum(w)
    y = iterate(c, L)
    mod = 3 ** K
    N = 0
    while not ((1 << N) >= y and ((1 << N) - y) % mod == 0 and (c > 0 or (1 << N) > y)):
        N += 1
    m = ((1 << N) - y) // mod
    return c + (m << L), N


def section_F(quick):
    Lw = 8 if quick else 12
    print(f"\nF. word collapse: every parity word of length <= {Lw}")
    worst = (0, None)
    total = 0
    for L in range(0, Lw + 1):
        for code in range(1 << L):
            w = [(code >> i) & 1 for i in range(L)]
            n0, N = collapse_witness(w)
            assert n0 > 0
            x = n0
            for bit in w:
                assert x & 1 == bit
                x = T(x)
            assert x == 1 << N
            assert iterate(x, N) == 1
            total += 1
            if N > worst[0]:
                worst = (N, w)
    print(f"   {total} words: explicit n0 follows the word, lands exactly on 2^N, reaches 1;"
          f" largest N used: {worst[0]}")
    # Terras generating function, binomial law, survivors
    Bmax = 14 if quick else 20
    print("   Terras counts: #{n < 2^B : K_B(n) = k} = C(B,k);  survivors n >= 3 with"
          " T^t n >= n for all t <= B")
    print("     B   survivors(n>=3)  coeff-survivors(2^B <= 3^K)   2^B     ratio    Lean bounds ok")
    for B in range(1, Bmax + 1):
        hist = defaultdict(int)
        surv = 0
        coeff = 0
        surv_all = 0
        for n in range(1 << B):
            x, k, ok = n, 0, True
            for _ in range(B):
                k += x & 1
                x = T(x)
                if x < n:
                    ok = False
            hist[k] += 1
            if 3 ** k >= 1 << B:
                coeff += 1
            if ok:
                surv_all += 1
                if n >= 3:
                    surv += 1
                    assert 4 * B <= 7 * k and (1 << B) * 3 ** k <= 10 ** k
        for k in range(B + 1):
            assert hist[k] == comb(B, k)
        for lam in (2, 3, 5):
            assert sum(c * lam ** k for k, c in hist.items()) == (1 + lam) ** B
        b1 = surv ** 7 * 6912 ** B <= 823543 ** B
        b2 = coeff ** 8 * 84375 ** B <= 16777216 ** B
        assert b1 and b2
        if B % 2 == 0 or B == Bmax:
            print(f"     {B:<3d} {surv:>10d} {coeff:>18d} {1 << B:>18d}   "
                  f"{frac(Fraction(surv, 1 << B), 4)}   {b1 and b2}   (all n: {surv_all})")


def main():
    quick = "--quick" in sys.argv
    t0 = time.time()
    rng = random.Random(1313)
    section_A(quick, rng)
    section_B(quick, rng)
    section_C(quick)
    section_D(quick, rng)
    section_E(quick)
    section_F(quick)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
    print(f"\nOK  ({time.time() - t0:.1f} s, peak RSS {rss} MB)")


if __name__ == "__main__":
    main()
