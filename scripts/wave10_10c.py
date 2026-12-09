#!/usr/bin/env python3
"""Wave 10C -- base-6 (2x3) local cellular automaton, light-cone identities,
periodic-background / wavefront forcing, and 3n+1 vs 3n-1 / 3n+5 / 5n+1 comparison.

EXACTNESS DISCIPLINE
  * every orbit, digit string, cycle and comparison uses Python arbitrary-precision
    integers (or exact integer cross-multiplication).  Floats appear ONLY inside
    print formatting (fmt_* helpers / math.log for a displayed decimal), never in a
    decision, an assertion, a record comparison or a search objective.
  * every start value >= 2^71 that is reported is replayed all the way to 1 and the
    first step at which it drops below Barina's bound 2^71 is reported.
  * the optional C helper scripts/wave10_10c_scan.c (unsigned __int128 with
    overflow-abort guards) is only used for the exhaustive scan in section E(i);
    every record holder it reports is re-verified here in arbitrary precision.

MAPS      Tg(p,c):  n even -> n/2 ;  n odd -> p*floor(n/2) + c
  3n+1 = Tg(3,2)   3n-1 = Tg(3,1)   3n+5 = Tg(3,4)   5n+1 = Tg(5,3)
  natural base b = 2p ; the injected constant is carry-free iff c < p.

usage:  python3 scripts/wave10_10c.py [A] [B] [C] [D] [E] [F] [--L12|--L11] [--quick]
        (no section letters = run everything; the exhaustive scan in E(i) covers n < 6^13 by
         default, ~45 s on 12 cores, --L12 ~8 s; all RNG seeds are fixed, output is reproducible)
"""
import math
import os
import random
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

TWO71 = 1 << 71
HERE = os.path.dirname(os.path.abspath(__file__))
MAPS = {"3n+1": (3, 2), "3n-1": (3, 1), "3n+5": (3, 4), "5n+1": (5, 3)}

# ----------------------------------------------------------------------------
# exact helpers
# ----------------------------------------------------------------------------
_P6 = [1]


def pow6(k):
    while len(_P6) <= k:
        _P6.append(_P6[-1] * 6)
    return _P6[k]


def len6(n):
    """exact number of base-6 digits of n (0 for n = 0)."""
    if n == 0:
        return 0
    L = n.bit_length() * 100000 // 258497          # integer estimate, corrected exactly below
    while pow6(L) <= n:
        L += 1
    while L > 0 and pow6(L - 1) > n:
        L -= 1
    return L


def lenb(n, b):
    if b == 6:
        return len6(n)
    L = 0
    while n:
        n //= b
        L += 1
    return L


def digits(n, b=6):
    """little-endian digit list."""
    out = []
    while n:
        n, r = divmod(n, b)
        out.append(r)
    return out


def undigits(ds, b=6):
    n = 0
    for d in reversed(ds):
        n = n * b + d
    return n


def s6(n, b=6):
    ds = digits(n, b)
    return "".join(str(d) for d in reversed(ds)) if ds else "0"


def short6(n, keep=24):
    s = s6(n)
    if len(s) <= 2 * keep + 5:
        return s
    return s[:keep] + "..." + s[-keep:] + f"(len {len(s)})"


def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1


def Tg(n, p=3, c=2):
    return p * (n >> 1) + c if n & 1 else n >> 1


def Tint(y):
    """3n+1 shortcut on all of Z (Python floor semantics are exact here)."""
    return (3 * y + 1) // 2 if y & 1 else y // 2


def fmt_f(x, nd=4):
    return f"{x:.{nd}f}"


def fmt_frac(fr, nd=5):
    return f"{fr.numerator}/{fr.denominator} ~ {float(fr):.{nd}f}"


def profile(n, cap=10 ** 7):
    """Exact replay of the 3n+1 shortcut orbit of n all the way to 1."""
    assert n >= 1
    x, t, peak, tpeak = n, 0, n, 0
    sigma = None
    fx_peak = n
    t71 = 0 if n < TWO71 else None
    odd = 0
    while x != 1:
        if x & 1:
            x = 3 * (x >> 1) + 2
            odd += 1
        else:
            x >>= 1
        t += 1
        if x > peak:
            peak, tpeak = x, t
        if sigma is None:
            if x < n:
                sigma = t
            elif x > fx_peak:
                fx_peak = x
        if t71 is None and x < TWO71:
            t71 = t
        if t >= cap:
            raise RuntimeError("step cap hit in profile() -- UNRESOLVED ORBIT")
    L = len6(n)
    return dict(n=n, L=L, sigma=sigma, steps=t, odd=odd, peak=peak, tpeak=tpeak,
                dL=len6(peak) - L, dL_fx=len6(fx_peak) - L, t71=t71, reached1=True)


def stopping_time(n, cap=10 ** 6):
    x, t = n, 0
    while True:
        x = 3 * (x >> 1) + 2 if x & 1 else x >> 1
        t += 1
        if x < n:
            return t
        if t >= cap:
            raise RuntimeError("stopping-time cap hit -- UNRESOLVED")


def banner(title):
    print()
    print("=" * 100)
    print(title)
    print("=" * 100)


# ----------------------------------------------------------------------------
# digit-list cellular automaton (little-endian lists, base b = 2p)
# ----------------------------------------------------------------------------
def halfL(ds, p):
    """floor(n/2):  d'_i = p*(d_{i+1} % 2) + d_i // 2   (no carry at all)."""
    k = len(ds)
    return [p * ((ds[i + 1] & 1) if i + 1 < k else 0) + (ds[i] >> 1) for i in range(k)]


def mulL(ms, p, c):
    """p*m + c:  digit_i = p*(m_i % 2) + carry_in,  carry_out = m_i // 2,  first carry_in = c."""
    out = []
    carry = c
    for d in ms:
        out.append(p * (d & 1) + carry)
        carry = d >> 1
    if carry:
        out.append(carry)
    return out


def ca_step(ds, p, c):
    if not ds or ds[0] % 2 == 0:
        return halfL(ds, p)
    return mulL(halfL(ds, p), p, c)


def frozen_odd_step_digits(ds):
    """frozen Collatz.step on odd n in base 6: 3n+1 with digit0 = 3*(d0%2)+1."""
    out = [3 * (ds[0] & 1) + 1]
    for i in range(len(ds) - 1):
        out.append(3 * (ds[i + 1] & 1) + (ds[i] >> 1))
    if ds[-1] >> 1:
        out.append(ds[-1] >> 1)
    return out


def ripple(ms, p, c, b):
    """Schoolbook p*m + c vs p*m in base b: number of positions i >= 1 whose incoming carry differs."""
    ca, cb, chain = c, 0, 0
    i = 0
    k = len(ms)
    while True:
        d = ms[i] if i < k else 0
        ca, cb = (p * d + ca) // b, (p * d + cb) // b
        if ca == cb:
            return chain
        chain += 1
        i += 1
        if i > k + 4:
            return chain


# ----------------------------------------------------------------------------
# SECTION A
# ----------------------------------------------------------------------------
def section_A(quick=False):
    banner("A. BASE-2p DIGIT CELLULAR AUTOMATON: exact validation, neighbourhoods, carry-ripple census")
    rng = random.Random(1001)
    for name, (p, c), b, bound in [("3n+1", (3, 2), 6, 6 ** (6 if quick else 7)),
                                   ("3n-1", (3, 1), 6, 6 ** (6 if quick else 7)),
                                   ("5n+1", (5, 3), 10, 10 ** 5)]:
        t0 = time.time()
        maxdig = 0
        for n in range(bound):
            ds = digits(n, b)
            out = ca_step(ds, p, c)
            if out:
                m = max(out)
                if m > maxdig:
                    maxdig = m
            assert undigits(out, b) == Tg(n, p, c), (name, n)
        assert maxdig < b
        for _ in range(2000):
            ds = [rng.randrange(b) for _ in range(199)] + [rng.randrange(1, b)]
            n = undigits(ds, b)
            out = ca_step(ds, p, c)
            assert max(out) < b and undigits(out, b) == Tg(n, p, c)
        print(f"  [{name} in base {b}] digit CA == integer map for ALL n < {bound} and 2000 random 200-digit n; "
              f"max output digit {maxdig} < {b} (no normalisation ever needed)   [{time.time() - t0:.1f}s]")
    # frozen step (3n+1 without the halving)
    for n in range(1, 6 ** 6, 2):
        assert undigits(frozen_odd_step_digits(digits(n)), 6) == 3 * n + 1
    for _ in range(2000):
        ds = [rng.randrange(1, 6, 2)] + [rng.randrange(6) for _ in range(198)] + [rng.randrange(1, 6)]
        out = frozen_odd_step_digits(ds)
        assert max(out) < 6 and undigits(out, 6) == 3 * undigits(ds, 6) + 1
    print("  [frozen Collatz.step, odd branch 3n+1] digit0 = 4, digit_{i+1} = 3*(d_{i+1}%2) + d_i//2 : exact (all odd n < 6^6 + 2000 random)")
    # control: 3n+5 (c = 4 >= p) breaks digit validity
    bad = 0
    first = None
    for n in range(1, 6 ** 5, 2):
        out = mulL(halfL(digits(n), 3), 3, 4)
        assert undigits(out, 6) == Tg(n, 3, 4)
        if max(out) >= 6:
            bad += 1
            if first is None:
                first = n
    print(f"  [control 3n+5, c=4 >= p=3] un-normalised rule yields a digit >= 6 for {bad} of {6 ** 5 // 2} odd n < 6^5 "
          f"(first n = {first} = {s6(first)}_6): a genuine carry is needed")

    # ---- neighbourhood analysis (fixed width 5 in, 6 out)
    W = 5

    def out_digits(ds, p, c):
        o = digits(Tg(undigits(ds), p, c))
        return o + [0] * (W + 1 - len(o))

    for branch in ("odd", "even"):
        dep = [[False] * W for _ in range(W + 1)]
        witness = {}
        formula_ok = True
        cnt = 0
        for n in range(6 ** W):
            ds = digits(n)
            ds = ds + [0] * (W - len(ds))
            if (ds[0] & 1) != (1 if branch == "odd" else 0):
                continue
            cnt += 1
            o = out_digits(ds, 3, 2)
            # closed formulas
            for j in range(W + 1):
                dj = ds[j] if j < W else 0
                dj1 = ds[j + 1] if j + 1 < W else 0
                if branch == "odd":
                    if j == 0:
                        f = 3 * ((dj1 + dj // 2) % 2) + 2
                    else:
                        f = 3 * ((dj1 + dj // 2) % 2) + (3 * (dj % 2) + ds[j - 1] // 2) // 2
                else:
                    f = 3 * (dj1 % 2) + dj // 2
                if f != o[j]:
                    formula_ok = False
            for i in range(W):
                for alt in range(6):
                    if alt == ds[i] or (i == 0 and (alt & 1) != (ds[0] & 1)):
                        continue
                    ds2 = ds[:]
                    ds2[i] = alt
                    o2 = out_digits(ds2, 3, 2)
                    for j in range(W + 1):
                        if o2[j] != o[j] and not dep[j][i]:
                            dep[j][i] = True
                            witness[(j, i)] = (undigits(ds), undigits(ds2))
        print(f"  [3n+1 {branch} branch] closed digit formula verified on all {cnt} width-{W} inputs: {formula_ok}")
        assert formula_ok
        for j in range(W + 1):
            deps = [i for i in range(W) if dep[j][i]]
            print(f"      output digit {j} depends exactly on input digits {deps}")
            exp = [i for i in ((j - 1, j, j + 1) if branch == "odd" else (j, j + 1)) if 0 <= i < W]
            assert deps == exp, (branch, j, deps, exp)
        if branch == "odd":
            for key in [(2, 1), (2, 2), (2, 3)]:
                a, bb = witness[key]
                print(f"      witness out[{key[0]}] depends on in[{key[1]}]: n={s6(a).zfill(W)}_6 -> T={s6(Tg(a)).zfill(W + 1)}_6 ; "
                      f"n'={s6(bb).zfill(W)}_6 -> T={s6(Tg(bb)).zfill(W + 1)}_6")
    print("  => even step: 2-cell neighbourhood {j, j+1}.  odd shortcut step: 3-cell neighbourhood {j-1, j, j+1}")
    print("     (NOT {j, j+1} as the brief claimed): radius 1, zero carry ripple, plus the global parity bit d_0 % 2.")

    # ---- transducer definiteness + carry-ripple census
    print("  carry transducer for m -> p*m + c in base b (schoolbook, right to left):")
    cases = [("3n+1 base 6", 3, 2, 6, 6 ** 7), ("3n-1 base 6", 3, 1, 6, 6 ** 7), ("3n+5 base 6", 3, 4, 6, 6 ** 7),
             ("5n+1 base 6", 5, 3, 6, 6 ** 7), ("5n+1 base 10", 5, 3, 10, 10 ** 5), ("3n+1 base 2", 3, 2, 2, 2 ** 16)]
    for name, p, c, b, bound in cases:
        if quick:
            bound = min(bound, 6 ** 5)
        reach = {0, c}
        changed = True
        while changed:
            changed = False
            for d in range(b):
                for ca in list(reach):
                    co = (p * d + ca) // b
                    if co not in reach:
                        reach.add(co)
                        changed = True
        definite = all((p * d + ca) // b == (p * d) // b for d in range(b) for ca in reach)
        best, arg = -1, None
        for m in range(bound):
            r = ripple(digits(m, b), p, c, b)
            if r > best:
                best, arg = r, m
        print(f"    {name:13s}: reachable carries {sorted(reach)}; carry-out independent of carry-in: {str(definite):5s}; "
              f"max ripple of the '+{c}' over m < {bound}: {best}  (first at m = {s6(arg, b)}_{b})")
    print("  explicit unbounded-ripple witness families (ripple length r for j = 1..40, all verified exactly):")
    ok5 = all(ripple(digits(6 ** j - 1), 3, 4, 6) == j and Tg(2 * 6 ** j - 1, 3, 4) == 3 * 6 ** j + 1 for j in range(1, 41))
    ok51 = all(ripple(digits((6 ** j - 1) // 5), 5, 3, 6) == j for j in range(1, 41))
    okb = [ripple(digits((4 ** j - 1) // 3, 2), 3, 2, 2) for j in range(1, 41)]
    print(f"    3n+5 base 6 : n = 2*6^j - 1 (m = 55..5): (3n+5)/2 = 3*6^j + 1, ripple = j : {ok5}")
    print(f"    5n+1 base 6 : m = 11..1 (j ones): 5m = 55..5, ripple = j : {ok51}")
    okbin = okb == [2 * j for j in range(1, 41)]
    print(f"    3n+1 base 2 : m = (4^j-1)/3 = 0101..01: 3m = 2^(2j)-1, 3m+2 = 2^(2j)+1, ripple = {okb[:6]}... = 2j : {okbin}")
    assert ok5 and ok51 and okbin


# ----------------------------------------------------------------------------
# SECTION B
# ----------------------------------------------------------------------------
def section_B(quick=False):
    banner("B. EXACT LIGHT-CONE IDENTITIES   floor(T^t(n) / b^K) = floor(n / 2^(t+K)),  b = 2p,  K = #odd steps")
    rng = random.Random(2002)
    for name, (p, c), b in [("3n+1", (3, 2), 6), ("3n-1", (3, 1), 6), ("5n+1", (5, 3), 10), ("3n+5 (control, c>=p)", (3, 4), 6)]:
        fails = checks = 0
        lenviol = 0
        for _ in range(40 if quick else 150):
            n = rng.randrange(b ** 49, b ** rng.randrange(50, 300))
            x, K = n, 0
            L = lenb(x, b)
            for t in range(1, 301):
                odd = x & 1
                x = Tg(x, p, c)
                K += odd
                L2 = lenb(x, b)
                if (L2 - L) not in ((0, 1) if odd else (-1, 0)):
                    lenviol += 1
                L = L2
                checks += 1
                if x // b ** K != n >> (t + K):
                    fails += 1
                for j in (1, 3, 7):
                    if x // b ** (K + j) != (n // b ** j) >> (t + K):
                        fails += 1
        print(f"  [{name:22s} base {b:2d}] {checks} (n,t) pairs, t <= 300: light-cone failures = {fails}; "
              f"digit-length steps outside {{-1,0}} (even) / {{0,+1}} (odd): {lenviol}")
        if c < p:
            assert fails == 0 and lenviol == 0
    # exhaustive digit length
    for name, (p, c), b in [("3n+1", (3, 2), 6), ("3n-1", (3, 1), 6), ("5n+1", (5, 3), 10)]:
        for n in range(2, 6 ** 6):
            d = lenb(Tg(n, p, c), b) - lenb(n, b)
            assert d in ((0, 1) if n & 1 else (-1, 0)), (name, n)
    print("  digit-length change per shortcut step in {-1,0} (even) / {0,+1} (odd): exhaustive for 2 <= n < 6^6, all three zero-carry maps")
    # affine splitting  T^t(2^(t+K) q + s) = b^K q + T^t(s),  T^t(s) < b^K
    for name, (p, c), b in [("3n+1", (3, 2), 6), ("3n-1", (3, 1), 6), ("5n+1", (5, 3), 10)]:
        cnt = 0
        for s in range(0, 2 ** (9 if quick else 11)):
            x, K = s, 0
            for t in range(1, 15):
                K += x & 1
                x = Tg(x, p, c)
                if s < 2 ** (t + K):
                    assert x < b ** K, (name, s, t)
                    for q in (1, 2, 3, rng.randrange(1, 10 ** 30)):
                        n = (q << (t + K)) + s
                        y = n
                        for _ in range(t):
                            y = Tg(y, p, c)
                        assert y == b ** K * q + x, (name, s, t, q)
                        cnt += 1
        print(f"  [{name} base {b}] splitting T^t(2^(t+K) q + s) = {b}^K q + T^t(s) with T^t(s) < {b}^K: {cnt} exact checks, 0 failures")
    print("  => the part of T^t(n) above base-6 position K is literally the base-6 expansion of floor(n / 2^(t+K)):")
    print("     the 'light cone' carries NO dynamics; all Collatz information lives in the K injected low digits T^t(n mod 2^(t+K)).")


# ----------------------------------------------------------------------------
# SECTION C
# ----------------------------------------------------------------------------
def parity_agreement(n, y0, step_y, cap):
    """number of initial steps on which the parity of T^i(n) equals that of the reference orbit of y0."""
    x, y = n, y0
    for i in range(cap):
        if (x ^ y) & 1:
            return i
        x = 3 * (x >> 1) + 2 if x & 1 else x >> 1
        y = step_y(y)
    return cap


def row(tag, pr):
    return (f"    {tag:22s} L6={pr['L']:4d} sigma={str(pr['sigma']):>6s} dL={pr['dL']:4d} t_peak={pr['tpeak']:6d} "
            f"first<2^71@{str(pr['t71']):>6s} steps->1={pr['steps']:6d}")


def section_C(quick=False):
    banner("C. MERSENNE CORES, ALL-5 STRINGS, BASE-6 REPUNITS AND NEGATIVE-CYCLE SHADOWS (exact)")
    rng = random.Random(3003)
    cnt = 0
    for m in list(range(1, 60)) + [100, 200, 300]:
        for q in (1, 3, 5, 7, rng.randrange(1, 10 ** 20)):
            x = q * 2 ** m - 1
            for k in range(m + 1):
                assert x == q * 3 ** k * 2 ** (m - k) - 1
                if k < m:
                    assert x & 1
                x = Tg(x)
                cnt += 1
    print(f"  T^k(q*2^m - 1) = q*3^k*2^(m-k) - 1 for all k <= m (and odd for k < m): {cnt} exact checks")
    for j in range(1, 151):
        x = 2 ** (2 * j) - 1
        for k in range(j + 1):
            if k % 7 == 0 or k == j:
                top = digits(2 ** (2 * j - 2 * k) - 1)
                assert digits(x) == [5] * k + top
            x = Tg(x) if k < j else x
        assert x == 6 ** j - 1
        y = x
        for k in range(j):
            assert digits(y)[:j - k] == [5] * (j - k)
            y = Tg(y)
        assert y == 9 ** j - 1
        for q in (1, 2, 3, 4, 5, 7, 35):
            n = q * 6 ** j - 1
            z = n
            for i in range(1, j + 1):
                z = Tg(z)
                assert z > n and z == q * 9 ** i * 6 ** (j - i) - 1
    print("  T^j(2^(2j)-1) = 6^j-1 = '55..5' (j fives);  T^k(2^(2j)-1) = [base-6 of 2^(2j-2k)-1][5]^k ;  T^j(6^j-1) = 9^j-1 ;")
    print("  T^i(q*6^j-1) = q*9^i*6^(j-i)-1 > q*6^j-1 for 1 <= i <= j  (each odd step eats exactly one trailing 5): verified j <= 150")
    print("  => the all-5 block IS the Mersenne core seen in base 6 (n = -1 mod 2^j): base 6 does NOT crush it.")

    print("  size-matched comparison (base-6 length L): binary Mersenne 2^m-1 vs all-5 string 6^L-1")
    for L in (10, 20, 29, 40, 60, 100, 200):
        m = 1
        while 2 ** (m + 1) - 1 < 6 ** L:
            m += 1
        pa, pb = profile(2 ** m - 1), profile(6 ** L - 1)
        print(row(f"2^{m}-1", pa))
        print(row(f"6^{L}-1", pb))

    print("  uniform backgrounds a*(6^j-1)/5 = 'aa..a' vs the 2-adic rational -a/5 (reference orbit: y -> y/2 | (3y+5)/2 from y=-a)")
    step5 = lambda y: (3 * y + 5) // 2 if y & 1 else y // 2
    for a in range(1, 6):
        y, seen, orb = -a, {}, []
        while y not in seen:
            seen[y] = len(orb)
            orb.append(y)
            y = step5(y)
        cyc = orb[seen[y]:]
        P, K = len(cyc), sum(v & 1 for v in cyc)
        print(f"    a={a}: -{a}/5 -> preperiod {seen[y]}, cycle {[str(Fraction(v, 5)) for v in cyc]} (P={P}, K={K}, 3^K {'>' if 3 ** K > 2 ** P else '<'} 2^P)")
    allreach = True
    for a in range(1, 6):
        for j in range(1, (60 if quick else 201)):
            n = a * (6 ** j - 1) // 5
            ag = parity_agreement(n, -a, step5, j + 50)
            assert ag == j + v2(a), (a, j, ag)
            pr = profile(n)
            allreach &= pr["reached1"]
            if j in (10, 29, 50, 100, 200):
                print(row(f"'{a}'x{j} (agree {ag})", pr))
    print(f"    parity agreement with -a/5 is EXACTLY j + v2(a) steps for all a in 1..5, j <= 200; all {5 * 200} strings replayed to 1: {allreach}")

    print("  negative-cycle shadows (reference orbits in Z: -5 -> -7 -> -10 -> -5 [P=3,K=2, x9/8];  -17 cycle [P=11,K=7, x2187/2048])")
    y, cyc17 = -17, []
    while True:
        cyc17.append(y)
        y = Tint(y)
        if y == -17:
            break
    assert len(cyc17) == 11 and sum(v & 1 for v in cyc17) == 7
    assert Tint(Tint(Tint(-5))) == -5
    for base, name in ((6, "6^j"), (2, "2^M")):
        for e in ((30, 60, 100, 200) if base == 6 else (80, 160, 320, 640)):
            for sh, per, num, den in ((5, 3, 9, 8), (17, 11, 2187, 2048)):
                n = base ** e - sh
                ag = parity_agreement(n, -sh, Tint, e + 50)
                assert ag == e, (base, e, sh, ag)
                x = n
                for k in range(1, e // per + 1):
                    for _ in range(per):
                        x = Tg(x)
                    assert x * den ** k == base ** e * num ** k - sh * den ** k
                pr = profile(n)
                print(row(f"{name[:-1]}{e}-{sh} (agree {ag})", pr))
    print("    shadows follow the negative cycle for EXACTLY j (resp. M) steps, growing by 9/8 per 3 (resp. 2187/2048 per 11), then decouple; all reach 1.")


# ----------------------------------------------------------------------------
# SECTION D
# ----------------------------------------------------------------------------
def classify(d, starts, cap=200000):
    """orbits of the 3y+d shortcut map from the given integer starts; returns (cycles, assignment, unresolved)."""
    memo, cycles, assign, unresolved = {}, [], {}, []
    for y0 in starts:
        y, path, pos = y0, [], {}
        ok = True
        while y not in memo and y not in pos:
            pos[y] = len(path)
            path.append(y)
            y = (3 * y + d) // 2 if y & 1 else y // 2
            if len(path) > cap:
                ok = False
                break
        if not ok:
            unresolved.append(y0)
            continue
        if y in memo:
            cid = memo[y]
        else:
            cyc = path[pos[y]:]
            cid = len(cycles)
            cycles.append(dict(P=len(cyc), K=sum(v & 1 for v in cyc), elems=cyc, d=d))
        for v in path:
            memo[v] = cid
        assign[y0] = (cid, pos.get(y, len(path)))
    return cycles, assign, unresolved


def cyc_desc(cy):
    d = cy["d"]
    P, K = cy["P"], cy["K"]
    m = min(cy["elems"], key=abs)
    grow = 3 ** K > 2 ** P
    rate = (K * math.log(3) - P * math.log(2)) / P
    return f"(P={P},K={K}) {'GROWING' if grow else 'decaying'} [{math.exp(rate):.4f}/step] x_min={Fraction(m, d)}"


def section_D(quick=False):
    banner("D. PERIODIC BASE-6 BACKGROUNDS  W^infinity  <->  2-adic rational x = -W/(6^p - 1)  <->  3y+d map, d = 6^p - 1")
    pmax = 5 if quick else 7
    for p in range(1, pmax + 1):
        t0 = time.time()
        d = 6 ** p - 1
        cycles, assign, unresolved = classify(d, [-W for W in range(6 ** p)])
        counts = Counter(cid for cid, _ in assign.values())
        grow = [i for i, cy in enumerate(cycles) if 3 ** cy["K"] > 2 ** cy["P"]]
        zero = [i for i, cy in enumerate(cycles) if cy["elems"] == [0]]
        for i, cy in enumerate(cycles):
            signs = {(v > 0) - (v < 0) for v in cy["elems"]}
            assert len(signs) == 1
            if cy["elems"] != [0]:
                assert (3 ** cy["K"] > 2 ** cy["P"]) == (signs == {-1}), "sign/growth mismatch"
                assert 3 ** cy["K"] != 2 ** cy["P"]
        ngrow = sum(counts[i] for i in grow)
        nzero = sum(counts[i] for i in zero)
        ndec = sum(counts.values()) - ngrow - nzero
        maxpre = max(pre for _, pre in assign.values())
        print(f"  p={p} d={d}: {6 ** p} words -> {len(cycles)} distinct cycles; landing in GROWING (negative) cycle: {ngrow}; "
              f"decaying (positive) cycle: {ndec}; zero: {nzero}; unresolved: {len(unresolved)}; max preperiod {maxpre}  [{time.time() - t0:.1f}s]")
        gW = [(-y0) for y0, (cid, _) in assign.items() if cid in grow]
        print(f"      words landing in a growing cycle: {[s6(w).zfill(p) for w in gW[:8]]}   (expected: only W = 55..5, i.e. x = -1)")
        assert gW == [d]
        # slowest-decaying positive cycle: largest K/P (exact cross-multiplication)
        pos = [i for i in range(len(cycles)) if i not in grow and i not in zero]
        if pos:
            best = pos[0]
            for i in pos[1:]:
                if cycles[i]["K"] * cycles[best]["P"] > cycles[best]["K"] * cycles[i]["P"]:
                    best = i
            top = sorted(pos, key=lambda i: -counts[i])[:3]
            print(f"      most populated decaying cycles: " + " | ".join(f"{counts[i]}x {cyc_desc(cycles[i])}" for i in top))
            print(f"      slowest-decaying (max K/P) cycle: {counts[best]}x {cyc_desc(cycles[best])}")
    print("  WHY (a proof valid for every p; the table above confirms it for p <= %d): a rational cycle point with parity word (P,K) is" % pmax)
    print("    x = c/(2^P - 3^K), c = sum_i 3^(K-1-i) 2^(t_i) >= 3^K - 2^K (odd-step positions t_i >= i).  If 3^K > 2^P then")
    print("    |x| >= (3^K-2^K)/(3^K-2^P) >= 1, equality iff all-odd: every point of a growing cycle is <= -1, and only {-1} touches -1.")
    print("    A pure background has x in (-1,0] unless W = 55..5, and (-1,oo) is forward invariant (x/2 > -1/2, (3x+1)/2 > -1).")
    print("    Hence the ONLY pure periodic base-6 background whose 2-adic limit sits on a growing cycle is 55..5 (x = -1, the Mersenne core).")

    # ---- truncation theorem: n_j = W (6^(pj)-1)/(6^p-1) follows x for exactly p*j + v2(W) steps
    rng = random.Random(4004)
    tested = 0
    tops = []
    for p in range(1, (4 if quick else 7)):
        d = 6 ** p - 1
        Ws = range(1, 6 ** p) if p <= 3 else [rng.randrange(1, 6 ** p) for _ in range(120)]
        stepd = lambda y, d=d: (3 * y + d) // 2 if y & 1 else y // 2
        for W in Ws:
            for j in ((4, 9, max(1, 30 // p + 1)) if p <= 3 else (30 // p + 1,)):
                n = W * (6 ** (p * j) - 1) // d
                ag = parity_agreement(n, -W, stepd, p * j + 80)
                assert ag == p * j + v2(W), (p, W, j, ag)
                tested += 1
                if p * j >= 29:
                    pr = profile(n)
                    tops.append((pr["sigma"], pr["dL"], p, W, j, pr))
    print(f"  truncations W^j follow the parity of -W/(6^p-1) for EXACTLY p*j + v2(W) steps, then deviate: {tested} exact checks, 0 failures")
    big = [t for t in tops if t[5]["n"] >= TWO71]
    print(f"  {len(tops)} truncations with p*j >= 29 digits replayed exactly to 1 ({len(big)} of them start >= 2^71; all dropped below 2^71 and reached 1).")
    print("  top 6 by stopping time (word W shown in base 6):")
    for sg, dl, p, W, j, pr in sorted(tops, key=lambda t: (-t[0], -t[1]))[:6]:
        print(row(f"({s6(W).zfill(p)})^{j}", pr))
    print("  top 4 by peak digit gain dL:")
    for sg, dl, p, W, j, pr in sorted(tops, key=lambda t: (-t[1], -t[0]))[:4]:
        print(row(f"({s6(W).zfill(p)})^{j}", pr))

    # ---- D2: eventually periodic backgrounds = negative rationals y/d with y < -d : negative cycles of 3y+d
    print("  D2. eventually-periodic backgrounds (periodic bulk + finite right defect) = negative rationals y/d of any size:")
    for p in range(1, (3 if quick else 5)):
        d = 6 ** p - 1
        B = 60000 if p <= 2 else 200000
        cycles, assign, unresolved = classify(d, [-y for y in range(1, B + 1)])
        neg = [cy for cy in cycles if cy["elems"][0] < 0]
        neg.sort(key=lambda cy: (-Fraction(cy["K"], cy["P"]), cy["P"]))
        prim = [cy for cy in neg if gcd(min(cy["elems"], key=abs), d) == 1]
        print(f"    d={d}: starts y in [-{B},-1]: {len(neg)} negative (growing) cycles, {len(prim)} primitive (gcd(y,d)=1); unresolved {len(unresolved)}")
        for cy in neg[:7]:
            m = min(cy["elems"], key=abs)
            assert 3 ** cy["K"] > 2 ** cy["P"]
            print(f"       {cyc_desc(cy)}  {'primitive' if gcd(m, d) == 1 else 'non-primitive'}")
        # shadows of the primitive growing cycles
        for cy in prim[:3]:
            y0 = min(cy["elems"], key=abs)
            for digs in (30, 60):
                j = -(-digs // p)
                M = 6 ** (p * j)
                n = (y0 * pow(d, -1, M)) % M
                stepd = lambda y, d=d: (3 * y + d) // 2 if y & 1 else y // 2
                ag = parity_agreement(n, y0, stepd, p * j + 400)
                assert ag >= p * j
                pr = profile(n)
                print(row(f"  shadow x={Fraction(y0, d)} @{p * j}d (agree {ag})", pr))
    print("    best per-step growth of any eventually-periodic background is 3/2 (x = -1); every finite shadow decouples after ~its digit count and reaches 1.")


# ----------------------------------------------------------------------------
# SECTION E
# ----------------------------------------------------------------------------
def run_scan(Lmax):
    src = os.path.join(HERE, "wave10_10c_scan.c")
    exe = "/tmp/wave10_10c_scan"
    if not os.path.exists(src):
        return None
    for flags in (["-O2", "-fopenmp"], ["-O2"]):
        try:
            r = subprocess.run(["gcc"] + flags + ["-o", exe, src], capture_output=True, text=True)
        except FileNotFoundError:
            return None
        if r.returncode == 0:
            break
    else:
        return None
    r = subprocess.run([exe, str(Lmax)], capture_output=True, text=True)
    if r.returncode != 0:
        print("  C helper aborted:", r.stderr.strip())
        return None
    return r.stdout.splitlines()


def py_scan(Lmax):
    """pure-python fallback with identical output format."""
    N = 6 ** Lmax
    minsig, mindl = {}, {}
    per = {}
    for n in range(2, N):
        L = len6(n)
        x, sig, peak = n, 0, n
        while True:
            x = 3 * (x >> 1) + 2 if x & 1 else x >> 1
            sig += 1
            if x < n:
                break
            if x > peak:
                peak = x
        dl = len6(peak) - L
        minsig.setdefault(sig, n)
        mindl.setdefault(dl, n)
        e = per.setdefault(L, [n, sig, n, dl, n, peak])
        if sig > e[1]:
            e[0], e[1] = n, sig
        if dl > e[3]:
            e[2], e[3] = n, dl
        if peak * e[4] > e[5] * n:
            e[4], e[5] = n, peak
    out = [f"MINSIGMA {s} {n}" for s, n in sorted(minsig.items())]
    out += [f"MINDL {d} {n}" for d, n in sorted(mindl.items())]
    out += [f"PERLEN {L} {e[0]} {e[1]} {e[2]} {e[3]} {e[4]} {e[5]}" for L, e in sorted(per.items())]
    return out


def first_excursion(n):
    x, sig, peak = n, 0, n
    while True:
        x = 3 * (x >> 1) + 2 if x & 1 else x >> 1
        sig += 1
        if x < n:
            return sig, peak
        if x > peak:
            peak = x


def realise_signal(bits):
    """the unique n in [0, 2^m) whose first m shortcut parities are `bits` (1 = odd)."""
    n, y, pw3, last = 0, 0, 1, -1
    for i, v in enumerate(bits):
        if (y & 1) != v:
            n += 1 << i
            y += pw3
            last = i
        if v:
            y = 3 * (y >> 1) + 2
            pw3 *= 3
        else:
            y >>= 1
    return n, last


def longest_zero_run(n, m):
    best = cur = 0
    for i in range(m):
        if (n >> i) & 1:
            cur = 0
        else:
            cur += 1
            if cur > best:
                best = cur
    return best


def section_E(quick=False, Lmax=12):
    banner("E. ADVERSARIAL WAVEFRONT / DIVERGENT-ORBIT SEARCH (3n+1, exact)")
    # ---------------- (i) exhaustive
    t0 = time.time()
    lines = run_scan(8 if quick else Lmax)
    src = "C helper (unsigned __int128, overflow-abort guards)"
    if lines is None:
        Lmax = 7
        lines = py_scan(Lmax)
        src = "pure-python fallback"
    elif quick:
        Lmax = 8
    print(f"  (i) exhaustive first-excursion scan of all 2 <= n < 6^{Lmax} = {6 ** Lmax}  [{src}, {time.time() - t0:.1f}s]")
    minsig, mindl, per = {}, {}, {}
    for ln in lines:
        f = ln.split()
        if f[0] == "MINSIGMA":
            minsig[int(f[1])] = int(f[2])
        elif f[0] == "MINDL":
            mindl[int(f[1])] = int(f[2])
        elif f[0] == "PERLEN":
            per[int(f[1])] = [int(v) for v in f[2:]]

    def records(minmap):
        recs, bestn = [], None
        for s in sorted(minmap, reverse=True):
            if bestn is None or minmap[s] < bestn:
                bestn = minmap[s]
                recs.append((minmap[s], s))
        return sorted(recs)
    srec, drec = records(minsig), records(mindl)
    # re-verify every record holder in arbitrary precision
    for n, s in srec:
        assert first_excursion(n)[0] == s, n
    for n, dl in drec:
        sg, pk = first_excursion(n)
        assert len6(pk) - len6(n) == dl, n
    print(f"      stopping-time records sigma(n) (n ascending; {len(srec)} records, each re-verified in Python bigints); last 14:")
    for n, s in srec[-14:]:
        L = len6(n)
        print(f"        n={n:>13d} = {s6(n):>14s}_6  L={L:2d}  sigma={s:4d}  sigma/L={s / L:6.2f}  sigma/bit={s / n.bit_length():5.2f}")
    print(f"      digit-gain records dL(n) = len6(first-excursion peak) - len6(n)  ({len(drec)} records):")
    for n, dl in drec:
        sg, pk = first_excursion(n)
        print(f"        n={n:>13d} = {s6(n):>14s}_6  L={len6(n):2d}  dL={dl:2d}  peak={pk} = {s6(pk)}_6  sigma={sg}")
    print("      per digit length L: max sigma / max dL / max peak:n ratio (least argmax), vs the all-5 string 6^L-1")
    for L in sorted(per):
        nsig, sig, ndl, dl, nrat, pk = per[L]
        sg2, pk2 = first_excursion(nrat)
        assert pk2 == pk and first_excursion(nsig)[0] == sig
        s5 = first_excursion(6 ** L - 1) if L > 0 else None
        gain = math.log(pk / nrat) / math.log(6)
        print(f"        L={L:2d}: max sigma={sig:4d} at {s6(nsig):>13s}_6 | max dL={dl:2d} at {s6(ndl):>13s}_6 | "
              f"max peak/n at {s6(nrat):>13s}_6 (log6 ratio {gain:5.2f}) | all-5: sigma={s5[0]:3d}, dL={len6(s5[1]) - L}")

    # ---------------- (ii) hill climbing above 2^71
    print()
    print("  (ii) evolutionary search over base-6 strings of length L (all starts >= 6^(L-1) > 2^71 for L >= 29)")
    assert 6 ** 28 > TWO71
    rng = random.Random(5005)

    def score(ds, kind):
        n = undigits(ds)
        if kind == "sigma":
            return (stopping_time(n), 1)
        if kind == "t71":
            x, t = n, 0
            while x >= TWO71:
                x = 3 * (x >> 1) + 2 if x & 1 else x >> 1
                t += 1
            return (t, 1)
        # peak ratio peak/n as an exact fraction (peak, n)
        x, peak = n, n
        while x != 1:
            x = 3 * (x >> 1) + 2 if x & 1 else x >> 1
            if x > peak:
                peak = x
        return (peak, n)

    def geq(a, b):
        return a[0] * b[1] >= b[0] * a[1]

    def mutate(cur, L):
        cand = cur[:]
        r = rng.random()
        if r < 0.30:                                   # one digit
            cand[rng.randrange(L)] = rng.randrange(6)
        elif r < 0.42:                                 # two digits
            cand[rng.randrange(L)] = rng.randrange(6)
            cand[rng.randrange(L)] = rng.randrange(6)
        elif r < 0.72:                                 # resample everything above position i
            i = rng.randrange(L)                       # (keeps n mod 6^i, hence the first i parities)
            for k in range(i, L):
                cand[k] = rng.randrange(6)
        elif r < 0.82:                                 # block copy
            ln = rng.randrange(1, 9)
            i, j = rng.randrange(L - ln + 1), rng.randrange(L - ln + 1)
            cand[j:j + ln] = cur[i:i + ln]
        elif r < 0.91:                                 # all-5 tail of random length (n = -1 mod 6^j)
            j = rng.randrange(1, L)
            cand[:j] = [5] * j
        else:                                          # binary Mersenne tail (n = -1 mod 2^r)
            n2 = undigits(cand) | ((1 << rng.randrange(1, (L * 258) // 100)) - 1)
            if n2 < 6 ** L:
                cand = digits(n2)
        if len(cand) != L or cand[-1] == 0 or cand == cur:
            return None
        return cand

    for L in (30, 40, 60):
        m = 1
        while 2 ** (m + 1) - 1 < 6 ** L:
            m += 1
        mers = digits(2 ** m - 1)
        assert len(mers) == L
        seeds = [("all-5", [5] * L), (f"2^{m}-1", mers),
                 ("(54)*", ([4, 5] * L)[:L]), ("(5551)*", ([1, 5, 5, 5] * L)[:L]),
                 ("6^L-5", digits(6 ** L - 5)), ("6^L-17", digits(6 ** L - 17))]
        for r in range(3):
            seeds.append((f"random{r}", [rng.randrange(6) for _ in range(L - 1)] + [rng.randrange(1, 6)]))
        base = {nm: profile(undigits(ds)) for nm, ds in seeds[:2]}
        rs = []
        for _ in range(300 if quick else 20000):
            rs.append(stopping_time(undigits([rng.randrange(6) for _ in range(L - 1)] + [rng.randrange(1, 6)])))
        bits = L * math.log2(6)
        print(f"    L={L} (~{bits:.0f} bits): baselines  all-5: sigma={base['all-5']['sigma']}, dL={base['all-5']['dL']}, <2^71@{base['all-5']['t71']}"
              f" | 2^{m}-1: sigma={base[f'2^{m}-1']['sigma']}, dL={base[f'2^{m}-1']['dL']}, <2^71@{base[f'2^{m}-1']['t71']}"
              f" | random L-digit: mean sigma={sum(rs) / len(rs):.2f}, max of {len(rs)} = {max(rs)}")
        print(f"          heuristic large-deviation ceiling for max sigma over ALL L-digit n: ~{0.6931 / 0.03466:.1f} steps/bit ~ {bits * 0.6931 / 0.03466:.0f} steps")
        for kind in ("sigma", "dL", "t71"):
            iters = 300 if quick else (2500 if kind == "dL" else 6000)
            best = None
            evals = 0
            for nm, seed in seeds:
                cur = seed[:]
                curv = score(cur, kind)
                for _ in range(iters):
                    cand = mutate(cur, L)
                    if cand is None:
                        continue
                    v = score(cand, kind)
                    evals += 1
                    if geq(v, curv):
                        cur, curv = cand, v
                if best is None or not geq(best[1], curv):      # strictly better only
                    best = (cur, curv, nm)
            n = undigits(best[0])
            assert n >= TWO71 and len6(n) == L
            pr = profile(n)     # exact replay to 1
            tag = " [= the binary Mersenne seed 2^%d-1: not improved]" % m if n == 2 ** m - 1 else ""
            print(f"      objective {kind:5s}: champion (seed {best[2]}, {evals} exact evaluations) n = {s6(n)}_6{tag}")
            print(f"          sigma={pr['sigma']} ({pr['sigma'] / L:.1f}/digit, {pr['sigma'] / n.bit_length():.2f}/bit)  dL={pr['dL']} (peak at step {pr['tpeak']})  "
                  f"first below 2^71 at step {pr['t71']}  reaches 1 after {pr['steps']} steps: {pr['reached1']}")

    # ---------------- (iii) contrast across maps
    print()
    print("  (iii) fate of 200 random 30-digit (base 6) starts under each map (exact; 'escapes' = exceeds start*10^300 within 20000 steps)")
    starts = [rng.randrange(6 ** 29, 6 ** 30) for _ in range(40 if quick else 200)]
    BLOW = 10 ** 300
    for name in ("3n+1", "3n-1", "3n+5", "5n+1"):
        p, c = MAPS[name]
        fate = Counter()
        esc_steps = []
        for n in starts:
            x, small = n, {}
            lim = n * BLOW
            res = "unresolved"
            for t in range(20000):
                if x > lim:
                    res = "escapes"
                    esc_steps.append(t)
                    break
                if x < 10 ** 6:
                    if x in small:
                        cyc = [x]
                        y = Tg(x, p, c)
                        while y != x:
                            cyc.append(y)
                            y = Tg(y, p, c)
                        res = f"cycle(min={min(cyc)},P={len(cyc)},K={sum(v & 1 for v in cyc)})"
                        break
                    small[x] = t
                x = Tg(x, p, c)
            fate[res] += 1
        extra = f"  (median escape step {sorted(esc_steps)[len(esc_steps) // 2]})" if esc_steps else ""
        print(f"      {name}: " + ", ".join(f"{k}: {v}" for k, v in sorted(fate.items(), key=lambda kv: -kv[1])) + extra)

    # ---------------- (iv) quasi-periodic parity signals
    print()
    print("  (iv) prescribed quasi-periodic parity signals -> unique 2-adic start; does it stabilise to a natural number?")
    m = 800 if quick else 3000

    def beatty(fl):
        # upper mechanical word: K_i = ceil(i*theta) = floor(i*theta) + 1 for i >= 1 (theta irrational), K_0 = 0
        K = [0] + [fl(i) + 1 for i in range(1, m + 1)]
        return [K[i + 1] - K[i] for i in range(m)]
    sig = {}
    sig["golden slope (sqrt5-1)/2 ~0.6180 (sub-critical)"] = beatty(lambda i: (isqrt(5 * i * i) - i) // 2)
    sig["slope 2/3+sqrt2/1000 ~0.6681 (super-critical)"] = beatty(lambda i: (2000 * i + isqrt(18 * i * i)) // 3000)
    # slope 1.05*log_3(2), exact integer comparison of 3^(20b) with 2^(21i)
    Ks, b = [], 0
    for i in range(m + 1):
        while 3 ** (20 * b) < 2 ** (21 * i):      # K_i = min b with 3^(20b) >= 2^(21i) = ceil(1.05 i log_3 2)
            b += 1
        Ks.append(b)
    sig["slope 1.05*log_3(2) ~0.6625 (super-critical)"] = [Ks[i + 1] - Ks[i] for i in range(m)]
    # minimal growing envelope: K_i = min b with 3^b > 2^i
    Ks, b = [0], 0
    for i in range(1, m + 1):
        while 3 ** b <= 2 ** i:
            b += 1
        Ks.append(b)
    sig["critical envelope K_i = min{b: 3^b > 2^i} ~0.6309+"] = [Ks[i + 1] - Ks[i] for i in range(m)]
    sig["control: all-odd (2-adic -1)"] = [1] * m
    x, bits27 = 27, []
    for i in range(m):
        bits27.append(x & 1)
        x = Tg(x)
    sig["control: true parity signal of n = 27"] = bits27
    for name, bits in sig.items():
        assert all(v in (0, 1) for v in bits) and len(bits) == m
        n, last = realise_signal(bits)
        x = n
        for v in bits:               # exact replay check
            assert (x & 1) == v
            x = Tg(x)
        dens = bin(n).count("1")
        zr = longest_zero_run(n, m)
        stab = "STABILISES at n = %d" % n if last < m // 2 else "does NOT stabilise"
        K = sum(bits)
        print(f"      {name}:")
        print(f"          m={m}, K={K}; 2-adic start has {dens}/{m} one-bits, longest zero-run {zr}, last forced 1-bit at index {last} -> {stab}")
        if last >= m // 2:
            for mm in (300, 1000, m):
                if mm > m:
                    continue
                nm, _ = realise_signal(bits[:mm])
                if nm < 2:
                    continue
                pr = profile(nm)
                print(f"          truncation n_{mm} ({nm.bit_length()} bits, L6={pr['L']}): sigma={pr['sigma']}, dL={pr['dL']}, "
                      f"first below 2^71 at step {pr['t71']}, reaches 1 after {pr['steps']} steps")
    print("      => no prescribed signal stabilises (bit density ~1/2, zero-runs ~log2 m): the finite truncations are m-step wavefronts that then collapse.")


# ----------------------------------------------------------------------------
# SECTION F
# ----------------------------------------------------------------------------
def entropy(counter):
    tot = sum(counter.values())
    return -sum(v / tot * math.log2(v / tot) for v in counter.values() if v)


def section_F(quick=False):
    banner("F. BASE-6 DIGIT STATISTICS, LENGTH DRIFT ('Lyapunov'), ENTROPY, DIGIT-WEIGHT POTENTIALS")
    rng = random.Random(6006)
    nstart = 4 if quick else 20
    print("  mean digit-length drift per shortcut step (exact digit lengths; random 400-digit base-6 starts)")
    for name, b in (("3n+1", 6), ("3n-1", 6), ("3n+5", 6), ("5n+1", 6), ("5n+1", 10)):
        p, c = MAPS[name]
        tot_d = tot_t = odd = 0
        dig = Counter()
        pair = Counter()
        low = Counter()
        trans = Counter()
        for _ in range(nstart):
            x = rng.randrange(6 ** 399, 6 ** 400)
            L0 = lenb(x, b)
            t = 0
            floor = 6 ** 60
            while t < 3000 and x >= floor:
                if b == 6 and t % 40 == 0:
                    ds = digits(x)
                    bulk = ds[8:-8]
                    dig.update(bulk)
                    pair.update(zip(bulk[1:], bulk[:-1]))
                d0 = x % 6
                odd += x & 1
                x = Tg(x, p, c)
                low[d0] += 1
                trans[(d0, x % 6)] += 1
                t += 1
            tot_d += lenb(x, b) - L0
            tot_t += t
        fr = Fraction(tot_d, tot_t)
        mult = p
        theory = 0.5 * math.log(mult / 4) / math.log(b)
        line = (f"    {name} base {b:2d}: drift = {fmt_frac(fr)} digits/step over {tot_t} steps "
                f"(theory 0.5*log({mult}/4)/log({b}) = {theory:+.5f}); odd fraction = {odd / tot_t:.4f}")
        print(line)
        if b == 6:
            h1, h2 = entropy(dig), entropy(pair)
            tot = sum(dig.values())
            print(f"        bulk digit freq (x1e-4): {[round(1e4 * dig[d] / tot) for d in range(6)]}  H1={h1:.4f} bits (max {math.log2(6):.4f}); "
                  f"H2={h2:.4f} (max {2 * math.log2(6):.4f}); H2-H1={h2 - h1:.4f}")
            tl = sum(low.values())
            print(f"        low digit d_0 freq (x1e-4): {[round(1e4 * low[d] / tl) for d in range(6)]}")
            if name in ("3n+1", "3n-1"):
                print(f"        d_0 -> d_0' transition counts (rows d_0 = 0..5):")
                for a in range(6):
                    print("            " + " ".join(f"{trans[(a, bb)]:6d}" for bb in range(6)))
    print("  => bulk stays at maximal entropy for every map (x3 and /2 preserve the uniform Bernoulli measure): no entropy decay;")
    print("     all structure sits in the low digit: orbits leave 0 mod 3 after the first odd step, so d_0 in {1,2,4,5};")
    print("     after an odd 3n+1 step d_0' in {2,5} (n = 2 mod 3, frequency 2/3); after an odd 3n-1 step d_0' in {1,4}.")

    print("  digit-count potentials Phi(n) = sum_i w(d_i), w >= 0:")
    print("    family q*6^j - 1 (random 20-digit q), k = j steps: mean change in len6 and in the count of each digit")
    for j in (5, 10, 20, 40):
        dl = 0
        dc = [0] * 6
        N = 200
        for _ in range(N):
            q = rng.randrange(6 ** 19, 6 ** 20)
            n = q * 6 ** j - 1
            y = q * 9 ** j - 1
            x = n
            for _ in range(j):
                x = Tg(x)
            assert x == y
            dl += len6(y) - len6(n)
            a, bb = Counter(digits(n)), Counter(digits(y))
            for d in range(6):
                dc[d] += bb[d] - a[d]
        print(f"      j={j:2d}: mean dLen = {dl / N:+.3f} (theory j*log6(1.5) = {j * math.log(1.5) / math.log(6):+.3f}); "
              f"mean d(count of digit 0..5) = {[round(v / N, 2) for v in dc]};  break-even w(5)/mean(w(0..4)) = {sum(dc[:5]) / -dc[5]:.3f}")
    print("    NOTE: on this family the count of 5s DROPS by ~0.8j while every other count rises by ~0.2j, so a digit weight with")
    print("    w(5) > ~1.3 * mean(w(0..4)) DOES decrease along the whole all-5 run: unlike binary Mersenne cores, the base-6 all-5 core")
    print("    is NOT by itself an obstruction to digit-weight potentials.  The obstructions are the exact witnesses below.")
    print("    exact single-witness obstructions (n > 2 whose k-step image has >= as many of EVERY digit, so no w >= 0 can strictly decrease in k steps):")
    bound = 6 ** (5 if quick else 6)
    cvec = lambda n: tuple(Counter(digits(n))[d] for d in range(6))
    found = {}
    for n in range(3, bound):
        x = n
        cn = None
        for k in range(1, 13):
            x = Tg(x)
            if x <= 2:
                break
            if k in found:
                continue
            if x < n and len6(x) < len6(n):
                continue
            if cn is None:
                cn = cvec(n)
            cx = cvec(x)
            if all(cx[d] >= cn[d] for d in range(6)):
                found[k] = (n, x)
        if len(found) == 12:
            break
    for k in range(1, 13):
        if k in found:
            n, x = found[k]
            print(f"      k={k:2d}: n = {s6(n)}_6 -> T^{k}(n) = {s6(x)}_6")
        else:
            print(f"      k={k:2d}: no witness below 6^{len6(bound - 1)}")
    print("    (for 3n-1 the genuine cycles 5->7->10->5 and the 17-cycle forbid ANY strictly decreasing potential, local or not.)")
    for cyc0, P in ((5, 3), (17, 11)):
        x = cyc0
        for _ in range(P):
            x = Tg(x, 3, 1)
        assert x == cyc0
    x = 13
    for _ in range(7):
        x = Tg(x, 5, 3)
    assert x == 13
    print("    verified: 3n-1 cycles T^3(5)=5, T^11(17)=17 ; 5n+1 cycle T^7(13)=13 -- all three maps are zero-carry radius-1 CAs in base 2p.")


# ----------------------------------------------------------------------------
def main():
    args = [a for a in sys.argv[1:]]
    quick = "--quick" in args
    Lmax = 11 if "--L11" in args else 12 if "--L12" in args else 13
    want = [a.upper() for a in args if not a.startswith("--")]
    secs = [("A", section_A), ("B", section_B), ("C", section_C), ("D", section_D), ("E", section_E), ("F", section_F)]
    print("Wave 10C -- base-6 Collatz cellular automaton & wavefront forcing -- exact arbitrary-precision run")
    print(f"python {sys.version.split()[0]}; Barina bound 2^71 = {TWO71}; 6^28 = {6 ** 28} > 2^71: {6 ** 28 > TWO71}")
    T0 = time.time()
    for name, fn in secs:
        if want and name not in want:
            continue
        t0 = time.time()
        if name == "E":
            fn(quick, Lmax)
        else:
            fn(quick)
        print(f"  [section {name} done in {time.time() - t0:.1f}s]")
    print()
    print(f"ALL REQUESTED SECTIONS PASSED THEIR EXACT ASSERTIONS  (total {time.time() - T0:.1f}s)")


if __name__ == "__main__":
    main()
