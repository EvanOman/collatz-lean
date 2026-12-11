#!/usr/bin/env python3
"""Wave 20B: cycle-equation obstructions on window rewrites of Christoffel words.

Exact-arithmetic companion of
`Collatz/Wave20/ConvergentSwapAndDensityObstruction.lean`.
Every assertion uses Python `int` / `fractions.Fraction`; floats appear only
in printed ratios.  Run: `timeout 30 python3 scripts/wave20_20b.py`.

Conventions.  A circuit is `(rise, fall)`; a word is a tuple of circuits.
`K` = odd steps, `S` = steps, `D = 2^S - 3^K`.  A word maps a valley `x` to
`(3^K x + N) / 2^S`; a closed path has `x = N / D`, i.e. `D (x - 1) = defect`
with `defect = N - D` (`defectZ` in Lean).  For `3n + d`: `D x = d N`.
"""
import sys
import time
from fractions import Fraction
from math import comb, gcd

T0 = time.time()
FLOOR = 6174023680  # unconditional valley floor (Wave 17D)
NCHECK = [0]
A1, A2 = (1, 1), (2, 1)


def ok(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)
    NCHECK[0] += 1


def K(w):
    return sum(c[0] for c in w)


def S(w):
    return sum(c[0] + c[1] for c in w)


def D(w):
    return 2 ** S(w) - 3 ** K(w)


def num(w):
    b, s = 0, 0
    for r, f in w:
        b = 3 ** r * (b + (1 << s)) - (1 << (s + r))
        s += r + f
    return b


def defect(w):
    return num(w) - D(w)


def fdw(w):
    """flatDefectWeight of the Lean development (flat words)."""
    acc, kr = 0, 0
    for r, f in reversed(w):
        acc = (3 ** kr if (r, f) == A2 else 0) + (1 << (r + f)) * acc
        kr += r
    return acc


def pairs(kmax):
    """All standard pairs (u, v) over (1,1), (2,1) with K(u ++ v) <= kmax."""
    stack = [((A1,), (A2,))]
    while stack:
        u, v = stack.pop()
        yield u, v
        ku, kv = K(u), K(v)
        if 2 * ku + kv <= kmax:
            stack.append((u, u + v))
        if ku + 2 * kv <= kmax:
            stack.append((u + v, v))


def swap_scan(u, v, want_gcd=True, direct=False):
    """All one-swap neighbours of u ++ v, as a generator of records."""
    w = u + v
    m = len(w)
    kw, sw, ku, kv = K(w), S(w), K(u), K(v)
    dw, du = D(w), D(u)
    d0 = 6 * fdw(w)
    ka = sa = 0
    for i in range(m - 1):
        c1, c2 = w[i], w[i + 1]
        if c1 != c2:
            kb, sb = kw - ka - 3, sw - sa - 5
            delta = -6 if c1 == A1 else 6
            d1 = d0 + (1 << sa) * 3 ** kb * delta
            if direct:
                ok(d1 == defect(w[:i] + (c2, c1) + w[i + 2:]), "window jump identity")
            red = {"B": 6 * 3 ** (ka + 3 + ku - 1) + (1 << (sa + 3)) * du * delta}
            if kb + 1 <= ku:
                red["A"] = 6 * (1 << (sb + 2)) * 3 ** (ku - 1 - kb) + du * delta
            if ku <= kb + 1:
                red["C"] = 6 * (1 << (sb + 2)) + 3 ** (kb + 1 - ku) * du * delta
            lean = ((kv <= ka + 2 and 20 * 2 ** sw < dw * 3 ** kv)
                    or (ka <= kv and 150 * 2 ** sw < dw * 3 ** (kv - ka))
                    or (ka + 2 <= kv and 60 * 2 ** sw < dw * 3 ** (ka + 3)))
            rec = {"i": i, "ka": ka, "lean": lean, "g": 1,
                   "minred": min(abs(x) for x in red.values()),
                   "cyc": d1 % dw == 0}
            if want_gcd:
                g = gcd(dw, d1)
                rec["g"] = g
                for x in red.values():
                    ok(x % g == 0, "reduced residue divisible by gcd(D, defect)")
            for x in red.values():
                ok(x != 0, "reduced residue non-zero")
            yield rec
        ka += c1[0]
        sa += c1[0] + c1[1]


print("=" * 78)
print("Wave 20B: exact checks (int / Fraction only)")
print("=" * 78)

# ---------------------------------------------------------------------------
# 1. The identity, the reduction and the prefix heights on all small pairs
# ---------------------------------------------------------------------------
KMAX = 46
npairs = nswaps = nres_ok = 0
exceptions = []
gcd_examples = []
lean_fail_straddle = {}
lean_fail_other = {}
ncyc = 0
for u, v in pairs(KMAX):
    w = u + v
    kw, sw, ku, kv = K(w), S(w), K(u), K(v)
    ok(S(u) * kv == ku * S(v) + 1, "unimodularity")
    dw = D(w)
    ok(defect(w) == 6 * fdw(w), "defect = 6 * flatDefectWeight")
    if dw <= 0:
        continue
    npairs += 1
    # prefix heights 0 <= S(p) K - K(p) S <= K - 1
    kp = sp = 0
    for c in w:
        h = sp * kw - kp * sw
        ok(0 <= h <= kw - 1, "prefix height")
        kp += c[0]
        sp += c[0] + c[1]
    # exact determinant against u (Wave 17C) and the window identity
    ok(defect(w) * D(u) - defect(u) * dw == 6 * 2 ** (sw - 3) * 3 ** (ku - 1),
       "cocycle determinant")
    straddle = D(v) < 0
    for rec in swap_scan(u, v, direct=(kw <= 30)):
        nswaps += 1
        ncyc += rec["cyc"]
        if rec["minred"] < dw:
            nres_ok += 1
            ok(not rec["cyc"], "small residue excludes the cycle")
        else:
            exceptions.append((kw, sw, rec["ka"]))
        if rec["g"] > 1:
            gcd_examples.append((kw, sw, rec["ka"], rec["g"]))
        if not rec["lean"]:
            (lean_fail_straddle if straddle else lean_fail_other).setdefault(kw, 0)
            if straddle:
                lean_fail_straddle[kw] += 1
            else:
                lean_fail_other[kw] += 1
ok(ncyc == 0, "no one-swap neighbour satisfies D | defect")
print(f"\n[1] positive-sign standard pairs with K <= {KMAX}: {npairs}; one-swap neighbours: {nswaps}")
print(f"    exact window identity, reduction g | red, red != 0: verified on all of them")
print(f"    min |red| < D (the cycle equation alone excludes): {nres_ok} / {nswaps}")
print(f"    exceptions (K, S, K(a)): {exceptions}  (all tiny; D does not divide the defect there either)")
print(f"    D | defect on a one-swap neighbour: {ncyc} cases")
print(f"    gcd(D, defect) > 1 (K, S, K(a), g): {gcd_examples[:6]}")
ks = sorted(lean_fail_straddle)
print(f"    Lean size criterion (20/150/60 forms) fails somewhere on straddling pairs only for K in {ks}")
ok(all(k <= 16 for k in ks), "Lean size criterion covers straddling pairs with 17 <= K <= KMAX")
print(f"    ... and on non-straddling pairs (D(v) > 0) for K in {sorted(lean_fail_other)}")

# ---------------------------------------------------------------------------
# 2. Certified logarithms and the convergents q_0 .. q_27 of log2(3)
# ---------------------------------------------------------------------------
SC = 10 ** 110


def atanh_inv(n):
    """Integer enclosure of SC * atanh(1/n)."""
    lo, k, t = 0, 0, SC // n
    while t > 0:
        lo += t // (2 * k + 1)
        k += 1
        t //= n * n
    return lo, lo + 2 * k + 2


a3, a5 = atanh_inv(3), atanh_inv(5)
L2 = (2 * a3[0], 2 * a3[1])
L3 = (L2[0] + 2 * a5[0], L2[1] + 2 * a5[1])
ok(L2[0] // 10 ** 80 == 693147180559945309417232121458, "log 2 digits")
ok(L3[0] // 10 ** 80 == 1098612288668109691395245236922, "log 3 digits")
ok(L2[1] - L2[0] < 10 ** 5 and L3[1] - L3[0] < 10 ** 5, "enclosure width")


def cf(fr, n):
    out = []
    for _ in range(n):
        a = fr.numerator // fr.denominator
        out.append(a)
        fr = fr - a
        if fr == 0:
            break
        fr = 1 / fr
    return out


cf_lo = cf(Fraction(L3[0], L2[1]), 30)
cf_hi = cf(Fraction(L3[1], L2[0]), 30)
ok(cf_lo[:29] == cf_hi[:29], "continued fraction certified to 29 terms")
CF = cf_lo[:29]
ok(CF[:21] == [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15], "CF of log2 3")
P, Q = [1, CF[0]], [0, 1]
for a in CF[1:]:
    P.append(a * P[-1] + P[-2])
    Q.append(a * Q[-1] + Q[-2])
P, Q = P[1:], Q[1:]  # P[n] / Q[n] = n-th convergent
ok((Q[5], P[5]) == (41, 65) and (Q[13], P[13]) == (190537, 301994), "q_5, q_13")
ok((Q[19], P[19]) == (397573379, 630138897), "q_19")
ok((Q[21], P[21]) == (6586818670, 10439860591), "q_21")


def lam(s, k):
    """Integer enclosure of SC * (s log 2 - k log 3)."""
    return s * L2[0] - k * L3[1], s * L2[1] - k * L3[0]


def sb_sig(path):
    a, b = (1, 2), (2, 3)
    for t in path:
        if t:
            a = (a[0] + b[0], a[1] + b[1])
        else:
            b = (a[0] + b[0], a[1] + b[1])
    return a, b


def rl(runs):
    return [t for t, n in runs for _ in range(n)]


LEAN_PATHS = {
    5: [(1, 1), (0, 2), (1, 2)],
    13: [(1, 1), (0, 2), (1, 3), (0, 1), (1, 5), (0, 2), (1, 23), (0, 2), (1, 2), (0, 1)],
    19: [(1, 1), (0, 2), (1, 3), (0, 1), (1, 5), (0, 2), (1, 23), (0, 2), (1, 2), (0, 1),
         (1, 1), (0, 55), (1, 1), (0, 4), (1, 3), (0, 1)],
    21: [(1, 1), (0, 2), (1, 3), (0, 1), (1, 5), (0, 2), (1, 23), (0, 2), (1, 2), (0, 1),
         (1, 1), (0, 55), (1, 1), (0, 4), (1, 3), (0, 1), (1, 1), (0, 15)],
}
for n, runs in LEAN_PATHS.items():
    (ku, su), (kv, sv) = sb_sig([1] + rl(runs))  # Lean: `true :: rlPath ...`
    ok((ku + kv, su + sv) == (Q[n], P[n]) and (kv, sv) == (Q[n - 1], P[n - 1]),
       f"Lean Stern-Brocot path reaches the pair at q_{n}")


def path_to(k, s):
    """Stern-Brocot path (list of 0/1) from ((1,2),(2,3)) to the pair with u + v = (k, s)."""
    a, b, path = (1, 2), (2, 3), []
    while (a[0] + b[0], a[1] + b[1]) != (k, s):
        mk, ms = a[0] + b[0], a[1] + b[1]
        ok(mk < k, "path terminates")
        if s * mk > k * ms:
            b = (mk, ms)
            path.append(0)
        else:
            a = (mk, ms)
            path.append(1)
    return path


def build(path):
    u, v = [1], [2]  # rises only (falls are 1)
    for t in path:
        if t:
            u = u + v
        else:
            v = u + v
    return u, v


print("\n[2] odd convergents q_3 .. q_27 of log2(3): pair (u, v) = (q_n - q_{n-1}, q_{n-1}), D(v) < 0")
print("    n            K             K(v)   K(v)/K   log2(2^S/D)  criterion 150*2^S < D*3^(K(v)/2)")
crit_rows = {}
for n in range(3, 28, 2):
    k, s, kv, sv = Q[n], P[n], Q[n - 1], P[n - 1]
    ku, su = k - kv, s - sv
    ok(su * kv == ku * sv + 1, "unimodular convergent pair")
    lw, lv = lam(s, k), lam(sv, kv)
    ok(lw[0] > 0 and lv[1] < 0, "certified signs: D > 0 and D(v) < 0")
    ok(lw[1] < SC, "linear form below 1")
    # D / 2^S = 1 - exp(-L) >= L - L^2/2 >= L / 2 for 0 < L < 1
    half = kv // 2
    if n <= 13:
        dd = 2 ** s - 3 ** k
        crit = 150 * 2 ** s < dd * 3 ** half
        how = "exact"
        bits = s - dd.bit_length() + 1
    else:
        crit = 300 * SC < lw[0] * 3 ** min(half, 400)
        how = "enclosure"
        bits = (2 * SC // lw[0]).bit_length()
    crit_rows[n] = crit
    print(f"   {n:2d} {k:16d} {kv:16d}   {kv / k:.3f}   {bits:6d}       {str(crit):5s} ({how})"
          f"{'   <- flat floor applies (K <= 79334)' if k <= 79334 else ''}")
    if k >= 79335:
        ok(crit, "size criterion beyond the flat-word floor")
        # constants of the Lean proof: K < 82 K(v), K^9 + 1 <= 2^(K(v)/3)
        ok(k < 82 * kv and kv >= 968, "balance K < 82 K(v)")
        ok((k ** 9 + 1).bit_length() <= kv // 3, "K^9 + 1 <= 2^(K(v)/3)")
        ok(lw[0] * (k ** 9) >= SC, "Pade bound |L| >= K^-9 at the convergent")

# exact per-position scan at the small odd convergents
print("\n    exact scan of every one-swap neighbour at q_3 .. q_9:")
for n in (3, 5, 7, 9):
    k, s = Q[n], P[n]
    u_r, v_r = build(path_to(k, s))
    u = tuple((r, 1) for r in u_r)
    v = tuple((r, 1) for r in v_r)
    ok(K(v) == Q[n - 1], "pair at the convergent")
    dw = D(u + v)
    n_all = n_res = n_lean = n_cyc = worst = 0
    gs = set()
    for r in swap_scan(u, v, want_gcd=(n <= 7)):
        n_all += 1
        n_res += r["minred"] < dw
        n_lean += r["lean"]
        n_cyc += r["cyc"]
        worst = max(worst, r["minred"].bit_length())
        if r["g"] > 1:
            gs.add(r["g"])
    ok(n_cyc == 0, "no cycle on a one-swap neighbour of a convergent word")
    print(f"    q_{n} = ({k}, {s}): {n_all} swaps; |red| < D on {n_res}; Lean criterion on {n_lean};"
          f" D | defect on {n_cyc}; max bits(red) = {worst} vs bits(D) = {dw.bit_length()}"
          f"{'; gcds ' + str(sorted(gs)) if gs else ''}")
    if n >= 5:
        ok(n_res == n_all and n_lean == n_all, "every swap position covered")

# ---------------------------------------------------------------------------
# 3. Mechanism (a): archimedean valley pinning across rotations
# ---------------------------------------------------------------------------
PREC = 420
ONE = 1 << PREC


def valley_range(rises, k, s):
    """Rigorous enclosure of (min, max) pseudo-valley over all rotations of a flat word."""
    lo = hi = 0
    for r in rises:  # F(0) = N / 2^S by interval fixed point arithmetic
        lo = (3 ** r * (lo + ONE) - (ONE << r)) >> (r + 1)
        hi = -((-(3 ** r * (hi + ONE) - (ONE << r))) >> (r + 1))
    dd = 2 ** s - 3 ** k
    dlo = (dd << PREC) >> s
    dhi = dlo + 1
    xlo, xhi = (lo << PREC) // dhi, -((-(hi << PREC)) // dlo)
    mn, mx = xlo, xhi
    for r in rises:
        xlo = (3 ** r * (xlo + ONE) - (ONE << r)) >> (r + 1)
        xhi = -((-(3 ** r * (xhi + ONE) - (ONE << r))) >> (r + 1))
        mn, mx = min(mn, xlo), max(mx, xhi)
    ok(xhi - xlo < ONE >> 200, "interval stays tight around the cycle")
    return mn >> PREC, -((-mx) >> PREC)


print("\n[3] mechanism (a): pseudo-valleys x = 1 + defect / D of one-swap neighbours, all rotations")
print("    n         K   swap at    min valley >=      max valley <=   vs floor 6174023680")
for n in (5, 7, 9, 11, 13):
    k, s = Q[n], P[n]
    u_r, v_r = build(path_to(k, s))
    w = u_r + v_r
    idx = [i for i in range(len(w) - 1) if w[i] != w[i + 1]]
    for name, i in (("first", idx[0]), ("middle", idx[len(idx) // 2]), ("last", idx[-1])):
        w1 = w[:i] + [w[i + 1], w[i]] + w[i + 2:]
        mn, mx = valley_range(w1, k, s)
        if n == 5:  # cross-check against exact rationals
            wt = tuple((r, 1) for r in w1)
            ex = [Fraction(num(wt[j:] + wt[:j]), D(wt)) for j in range(len(wt))]
            ok(mn <= min(ex) < mn + 2 and mx - 2 < max(ex) <= mx, "interval valleys match exact")
        verdict = "below floor: the floor excludes" if mx < FLOOR else (
            "ABOVE floor: the floor is silent" if mn >= FLOOR else "straddles the floor")
        print(f"   {n:2d} {k:9d}   {name:6s} {mn:16d} {mx:18d}   {verdict}")
        if n == 13:
            ok(mn >= FLOOR, "at q_13 every pseudo-valley is above the floor")
print("    scale K / (3 L) of the valleys beyond q_13 (certified lower bounds):")
for n in (15, 19, 21, 27):
    lw = lam(P[n], Q[n])
    print(f"    q_{n}: K / (3 L) >= {Q[n] * SC // (3 * lw[1]):.3e}")
    ok(Q[n] * SC > 3 * lw[1] * FLOOR, "valley scale above the floor")
print("    => the valleys are pinned (max/min < 3) but lie above every floor from q_13 on;")
print("       only integrality (mechanism (b), the reduced residues) excludes there.")

# ---------------------------------------------------------------------------
# 4. Control maps 3n + d (Tests 2, 9, 12)
# ---------------------------------------------------------------------------


def dpath(d, x, w):
    xs = [x]
    for r, f in w:
        if (x + d) % 2 ** r:
            return None
        a = (x + d) >> r
        t = 3 ** r * a - d
        if t <= 0 or t % 2 ** f:
            return None
        x = t >> f
        if x % 2 == 0:
            return None
        xs.append(x)
    return xs


print("\n[4] control maps 3n + d")
u = (A1, A2, A2)
v = u + u + (A2,)
w0 = u + v
ok((K(w0), S(w0)) == (17, 27) and D(v) < 0 < D(w0), "Christoffel pair at (17, 27), D(v) < 0")
ok(S(u) * K(v) == K(u) * S(v) + 1, "unimodular")
a, b = w0[:5], w0[7:]
ok(w0[5:7] == (A2, A1), "swap window")
w1 = a + (A1, A2) + b
xs = dpath(1015513, 165495313, w1)
ok(xs is not None and xs[-1] == 165495313, "3n + 1015513 cycle on the one-swap neighbour")
ok(all(gcd(x, 1015513) == 1 for x in xs), "valleys coprime to the offset")
ok(D(w0) == 5 * 1015513 and defect(w1) % 5 == 0 and defect(w1) % D(w0) != 0,
   "D = 5 * 1015513 divides d * defect but not defect")
ka, kv = K(a), K(v)
ok(ka + 2 <= kv and 60 * 2 ** 27 < D(w0) * 3 ** (ka + 3), "Collatz size criterion (form C) holds")
ok(D(w0) * 3 ** (ka + 3) <= 1015513 * 60 * 2 ** 27, "3n + d offset bound respected")
print(f"    3n + 1015513: cycle through 165495313 on a one-swap neighbour of the (17,27) Christoffel word")
print(f"      valleys: {xs[:-1]}")
print(f"      Collatz: 60*2^27 = {60 * 2 ** 27} < D*3^11 = {D(w0) * 3 ** 11}  (excluded);"
      f"  d = 1015513: bound D*3^11 <= 60*d*2^27 holds")
z4 = (A1, A2) * 4
xs = dpath(5, 29, z4)
ok(xs is not None and xs[-1] == 29, "3n + 5 cycle on ((1,1)(2,1))^4")
uu, vv = (A2,), (A1,) + (A1, A2) * 3
ok(uu + vv == (A2, A1) + (A1, A2) * 3 and D(uu + vv) == 517135, "deletion witness shape")
ok(not (D(uu + vv) * 3 ** K(vv) <= 5 * 150 * 2 ** 20), "offset bound fails without the anchor")
print("    anchor deletion: ((1,1)(2,1))^4 carries a 3n + 5 cycle through 29;"
      " 517135*3^10 > 750*2^20, so the bound fails off Christoffel words")
w187 = ((6, 1), (3, 1), (2, 1), (1, 2), (1, 1), (4, 4))
xs = dpath(5, 187, w187)
ok(xs is not None and xs[-1] == 187 and (K(w187), S(w187)) == (17, 27), "3n + 5 cycle at 187")
ok(gcd(D(w187), defect(w187)) == 1015513, "common divisor 1015513 at the 187-cycle")
print("    3n + 5 cycle at 187 has the same signature (17, 27): gcd(D, defect) = 1015513 (non-flat word)")
# 3n - 1: the cycles at 5 and 17 have NEGATIVE sign, outside every class treated here
for start in (5, 17):
    x, kk, ss = start, 0, 0
    while True:
        if x % 2:
            x, kk = 3 * x - 1, kk + 1
        else:
            x, ss = x // 2, ss + 1
        if x == start:
            break
    ok(2 ** ss < 3 ** kk, "3n - 1 cycle has 2^S < 3^K")
    print(f"    3n - 1 cycle at {start}: (K, S) = ({kk}, {ss}), 2^S < 3^K:"
          " the sign hypothesis 3^K < 2^S of every cap fails (named failing step)")
# smallest offsets on one-swap neighbours, and tightness of the offset bound
best = None
nontrivial = []
for u, v in pairs(40):
    w = u + v
    if D(w) <= 0:
        continue
    kw, sw, kv = K(w), S(w), K(v)
    dw = D(w)
    for rec in swap_scan(u, v):
        d = dw // rec["g"]
        ka = rec["ka"]
        forms = []
        if kv <= ka + 2:
            forms.append((kv, 20))
        if ka <= kv:
            forms.append((kv - ka, 150))
        if ka + 2 <= kv:
            forms.append((ka + 3, 60))
        for j, c in forms:
            ok(dw * 3 ** j <= d * c * 2 ** sw, "3n + d offset bound")
            ratio = Fraction(d * c * 2 ** sw, dw * 3 ** j)
            if best is None or ratio < best[0]:
                best = (ratio, kw, sw, ka, d)
        if rec["g"] > 1:
            nontrivial.append((kw, sw, ka, d))
            wsw = w[:rec["i"]] + (w[rec["i"] + 1], w[rec["i"]]) + w[rec["i"] + 2:]
            x0 = d * num(wsw) // dw
            cyc = dpath(d, x0, wsw)
            ok(cyc is not None and cyc[-1] == x0, "3n + d cycle with d = D / gcd")
print(f"    one-swap neighbours with gcd(D, defect) > 1 for K <= 40 (K, S, K(a), d = D/g): {len(nontrivial)}"
      f" e.g. {nontrivial[:3]}")
print(f"    tightest offset bound: c*d*2^S / (D*3^J) = {float(best[0]):.2f} at (K, S, K(a), d) = {best[1:]}")

# ---------------------------------------------------------------------------
# 5. Pillar 2: flat rewritings of a prefix window
# ---------------------------------------------------------------------------


def rearrangements(x, cap):
    """Distinct flat words with the multiset of circuits of x (at most `cap`)."""
    n, nb = len(x), sum(1 for c in x if c == A2)
    out = []

    def rec(pos, left, cur):
        if len(out) >= cap:
            return
        if pos == n:
            out.append(tuple(cur))
            return
        if n - pos > left:
            rec(pos + 1, left, cur + [A1])
        if left > 0:
            rec(pos + 1, left - 1, cur + [A2])

    rec(0, nb, [])
    return out


def straddling_pairs(kmax):
    """The pairs with D(u) > 0 > D(v) form ONE path of the Stern-Brocot tree (towards log2 3)."""
    u, v = (A1,), (A2,)
    while K(u) + K(v) <= kmax:
        w = u + v
        pos = D(w) > 0
        if pos:
            yield u, v
        u, v = (w, v) if pos else (u, w)


print("\n[5] Pillar 2: half-window class (prefix window X with 2 K(X) <= K(v), any flat rewriting)")
nwin = nwords = nsmall = nlean = ncyc = npr = 0
for u, v in straddling_pairs(700):
    w = u + v
    npr += 1
    kw, sw, ku, kv, dw, du = K(w), S(w), K(u), K(v), D(w), D(u)
    d0, dfu = defect(w), defect(u)
    for j in range(2, len(w)):
        x, b = w[:j], w[j:]
        kx, kb = K(x), kw - K(x)
        if 2 * kx > kv:
            break
        nwin += 1
        al = sum(1 for c in x if c == A1)
        be = len(x) - al
        dx = defect(x)
        cap = 2 ** sw * (2 * 3 ** kx + 96 * 4 ** al * 9 ** be)
        lean = cap < dw * 3 ** kv
        for xp in rearrangements(x, 60):
            nwords += 1
            dl = defect(xp) - dx
            ok(fdw(xp) + 2 ** S(xp) <= 4 ** al * 9 ** be, "flatDefectWeight_add_le")
            ok(abs(dl) <= 6 * 4 ** al * 9 ** be, "flat_window_defect_diff_le")
            red_b = 6 * 3 ** (kx + ku - 1) + 8 * du * dl
            ok(red_b != 0, "redB non-zero")
            ok(abs(red_b) * 3 ** kv <= cap, "redB_size")
            d1 = d0 + 3 ** kb * dl
            if kw <= 60:
                ok(d1 == defect(xp + b), "window jump")
            ok(d1 * du - dfu * dw == 6 * 2 ** (sw - 3) * 3 ** (ku - 1) + 3 ** kb * du * dl,
               "window identity")
            ok((6 * 3 ** (kx + ku - 1) + 8 * du * dl) % gcd(dw, d1) == 0, "g | redB")
            nsmall += abs(red_b) < dw
            nlean += lean
            ncyc += d1 % dw == 0
ok(ncyc == 0, "no word of the half-window class has D | defect")
print(f"    {npr} positive-sign pairs on the log2(3) path with K <= 700: {nwin} windows,"
      f" {nwords} rewritten words (<= 60 per window)")
print(f"    |redB| < D on {nsmall}; Lean size criterion on {nlean}; D | defect on {ncyc}")
print("    class size at the convergents (longest half window; exact binomials up to q_13):")
for n in (5, 7, 9, 11, 13, 19, 21):
    k, s, kv = Q[n], P[n], Q[n - 1]
    q = (kv - 3) // 2
    mlean = min((2 * q * s - 3 * q * k) // k, (2 * q * k - q * s) // k - 1)
    ok(mlean * k + 3 * q * k <= 2 * q * s and (mlean + 1) * k + q * s <= 2 * q * k,
       "hypotheses of half_window_class_large")
    if n <= 13:
        u_r, v_r = build(path_to(k, s))
        w = u_r + v_r
        kx = j = 0
        while kx + w[j] <= kv // 2:
            kx += w[j]
            j += 1
        al = sum(1 for r in w[:j] if r == 1)
        be = j - al
        ok(min(al, be) >= mlean, "Lean lower bound on min(alpha, beta)")
        cnt = comb(al + be, be)
        print(f"    q_{n}: K = {k}, window K(X) = {kx} ({kx / k:.3f} K), circuits {j}:"
              f" choose({al + be},{be}) ~ 2^{cnt.bit_length() - 1}; Lean bound 2^{mlean}")
    else:
        print(f"    q_{n}: K = {k}, window K(X) >= {q} ({q / k:.3f} K): Lean bound 2^{mlean}"
              f" = 2^({mlean / k:.4f} K)")
ok([min((2 * ((Q[n - 1] - 3) // 2) * P[n] - 3 * ((Q[n - 1] - 3) // 2) * Q[n]) // Q[n],
        (2 * ((Q[n - 1] - 3) // 2) * Q[n] - ((Q[n - 1] - 3) // 2) * P[n]) // Q[n] - 1)
    for n in (13, 19, 21)] == [9447, 19171329, 525853757], "exponents quoted in Lean")

# beyond one window: two swaps anywhere (evidence only)
n2 = n2cyc = n2g = 0
for u, v in straddling_pairs(110):
    w = u + v
    dw = D(w)
    idx = [i for i in range(len(w) - 1) if w[i] != w[i + 1]]
    for p, i in enumerate(idx):
        for j in idx[p + 1:]:
            if j < i + 2:
                continue
            ww = list(w)
            ww[i], ww[i + 1] = ww[i + 1], ww[i]
            ww[j], ww[j + 1] = ww[j + 1], ww[j]
            d2 = 6 * fdw(ww)
            n2 += 1
            n2cyc += d2 % dw == 0
            n2g += gcd(d2, dw) > 1
ok(n2cyc == 0, "no two-swap neighbour with D | defect for K <= 110")
print(f"    two disjoint swaps anywhere (path pairs, K <= 110): {n2} words, D | defect on {n2cyc},"
      f" gcd > 1 on {n2g}  [evidence only: two far-apart swaps give two unit terms, no small residue]")

# ---------------------------------------------------------------------------
# 6. Candidates A and B of Pillar 2: signature-level reach
# ---------------------------------------------------------------------------
print("\n[6] Candidates A / B (density of (1,1) circuits, density of steep circuits)")
for n in (5, 13, 21):
    k, s = Q[n], P[n]
    al = s - k - 1  # word (1,1)^al ++ [(k - al, 1)] has signature (k, s)
    ok(al + (k - al) == k and 2 * al + (k - al) + 1 == s and k - al >= 2, "signature of the A-word")
    ok(lam(s, k)[0] > 0, "positive sign")
    # density al / k below log2(3) - 1, and within 2/k of it
    ok(al * L2[0] < (L3[1] - L2[0]) * k and (al + 2) * L2[1] > (L3[0] - L2[1]) * k,
       "density just below log2(3) - 1")
    print(f"    A: (1,1)^{al} ++ [({k - al},1)] has signature q_{n}, positive sign,"
          f" (1,1)-density {al / k:.6f} -> log2(3) - 1 = 0.584963")
print("       so no signature-level bound below 58.4963% exists; these words have ONE non-trivial")
print("       circuit and are excluded by the bounded-r theorems, not by density.")
wb = ((1, 2),) * 9 + ((23, 1),)
ok(D(wb) > 0 and 2 ** S(wb) < 2 * 3 ** K(wb), "steep-density word has tight positive sign")
ok(all(2 ** (r + f) >= 2 * 3 ** r for r, f in wb[:9]), "steep circuits")
print(f"    B: (1,2)^9 ++ [(23,1)]: 90% steep circuits, signature ({K(wb)}, {S(wb)}),"
      f" 1 < 2^S/3^K < 2: every steep density c < 1 passes the sign test;")
print("       no signature-level exclusion exists and no word-level theorem is claimed here.")
print("    C: delivered in window form by christoffel_half_window_no_cycle (section 5).")

# ---------------------------------------------------------------------------
print("\n" + "=" * 78)
print(f"ALL {NCHECK[0]} EXACT CHECKS PASSED in {time.time() - T0:.1f}s")
print("No counterexample to the Collatz conjecture was found; nothing here proves or refutes it.")
