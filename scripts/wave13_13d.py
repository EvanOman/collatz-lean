#!/usr/bin/env python3
"""Wave 13D (Red-Team Wave 13): exact integer verification.

Everything is exact `int` arithmetic; no floating point enters a check (floats are used only
to print exponents).  Each section mirrors a block of
`Collatz/Wave13/Wave13RedTeam.lean`.

  Strike 1  valley-spread exponent bounds, the two-circuit rational family, explicit `3n+d`
            cycles outside the square window, and the exact ceilings of the T13 chain.
  Strike 2  word collapse onto any target for `3n-1`, `3n+1`, `3n+5`; size of collapsing
            realizers; sign-blind Terras counting.
  Strike 3  vacuity of the switch-count bound, the weighted bound, unit-switch collisions,
            half-period double switches.
"""
import itertools
import random
import resource
import sys
import time
from math import comb, gcd, log

T0 = time.time()
CHECKS = 0
random.seed(1313)


def ok(cond, msg=""):
    global CHECKS
    if not cond:
        print("FAILED:", msg)
        sys.exit(1)
    CHECKS += 1


# ---------------------------------------------------------------------------------------
# shared machinery
# ---------------------------------------------------------------------------------------
def tz(d, n):
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def circuit_from(d, x):
    """Maximal odd run then maximal even run of 3n+d from the odd valley x."""
    k, n = 0, x
    while n % 2 == 1:
        n = (3 * n + d) // 2
        k += 1
    l = 0
    while n % 2 == 0:
        n //= 2
        l += 1
    return k, l, n


def dfits(d, k, l, x, y):
    if k < 1 or l < 1 or (x + d) % 2 ** k:
        return False
    a = (x + d) // 2 ** k
    return 2 ** l * y + d == 3 ** k * a and y % 2 == 1


def ghost(w):
    """ghostSum of Wave 1: C([]) = 0, C(0 t) = 2 C(t), C(1 t) = 3^k(t) + 2 C(t)."""
    c, k = 0, 0
    for b in reversed(w):
        if b:
            c = 3 ** k + 2 * c
            k += 1
        else:
            c = 2 * c
    return c


# ---------------------------------------------------------------------------------------
# Strike 1a: exponent bounds, saturation, drift
# ---------------------------------------------------------------------------------------
def strike1_bounds():
    worst = 0.0
    for d in [1, 5, 7, 11, 13, 439]:
        for x in range(1, 4001, 2):
            k, l, y = circuit_from(d, x)
            ok(dfits(d, k, l, x, y), "circuit fits")
            ok((2 ** l * y + d) ** 5 <= (x + d) ** 8, "dfits_exponent")
            ok((y + d) ** 5 <= (x + d) ** 8, "dfits_valley_exponent")
            ok(3 ** k * (x + d) <= 2 ** (k + l) * (y + d), "drift, one circuit")
            if x + d > 1:
                worst = max(worst, log(2 ** l * y + d) / log(x + d))
            # m circuits
            z, K, S = x, 0, 0
            for m in range(1, 5):
                kk, ll, z = circuit_from(d, z)
                K += kk
                S += kk + ll
                ok((z + d) ** (5 ** m) <= (x + d) ** (8 ** m), "dpath_valley_exponent")
                ok(3 ** K * (x + d) <= 2 ** S * (z + d), "dpath_drift_le")
    for k in range(1, 200, 2):
        x, y = 2 ** k - 1, (3 ** k - 1) // 2
        ok(circuit_from(1, x) == (k, 1, y), "mersenne circuit")
        ok(2 * y + 1 == 3 ** k and x + 1 == 2 ** k, "mersenne saturation")
    print(f"[1a] exponent bounds, drift, Mersenne saturation; largest one-circuit exponent "
          f"seen {worst:.4f} (log2 3 = 1.5850)")


# ---------------------------------------------------------------------------------------
# Strike 1b: two-circuit rational family
# ---------------------------------------------------------------------------------------
def fam(k1, k2, l):
    D = 2 ** (k1 + k2 + l + 1) - 3 ** (k1 + k2)
    x = 2 ** k1 * (3 ** k2 + 2 * 2 ** k2 * (2 ** l - 1)) - D
    y = 2 ** k2 * (2 ** k1 * 2 ** l + 3 ** k1 * (2 ** l - 1)) - D
    return D, x, y


def strike1_family():
    n = 0
    for k1 in range(1, 15):
        for k2 in range(1, 15):
            for l in range(1, 30):
                if 3 ** (k1 + k2) >= 2 ** (k1 + k2 + l + 1):
                    continue
                D, x, y = fam(k1, k2, l)
                ok(x > 0 and y > 0, "positive valleys")
                ok(dfits(D, k1, 1, x, y) and dfits(D, k2, l, y, x), "two_circuit_rational_cycle")
                ok(circuit_from(D, x) == (k1, 1, y) and circuit_from(D, y) == (k2, l, x),
                   "the map really makes these circuits")
                n += 1
    # instances
    D, x, y = fam(40, 1, 23)
    ok(D == 2 ** 65 - 3 ** 41 and gcd(x, D) == 1, "41/65 primitive")
    ok(86 * D <= x < 87 * D and x ** 4 <= y * D ** 3 and not x ** 5 <= y * D ** 4, "41/65")
    e1 = log(y / D) / log(x / D)
    D, x, y = fam(305, 1, 178)
    ok(D == 2 ** 485 - 3 ** 306, "306/485 denominator")
    ok(977 * D <= x < 978 * D and x ** 18 <= y * D ** 17 and not x ** 19 <= y * D ** 18,
       "306/485")
    print(f"[1b] {n} two-circuit rational cycles replayed; (41,65): floor 86, exponent "
          f"{e1:.3f}; (306,485): floor 977, exponent 18.86")
    # balanced signatures and the all-C theorem
    K, S = 3, 5
    sigs = []
    while K < 120:
        ok(9 * 3 ** K <= 8 * 2 ** S and 3 * 2 ** S <= 4 * 3 ** K, "balanced signature")
        sigs.append((K, S))
        if 81 * 3 ** K <= 64 * 2 ** S:
            K, S = K + 2, S + 3
        else:
            K, S = K + 5, S + 8
    for C in range(0, 12):
        K, S = next(p for p in sigs if p[0] >= 6 * C + 16)
        k1, l = K - 1, S - K - 1
        ok(k1 >= 1 and l >= 1, "family parameters")
        D, x, y = fam(k1, 1, l)
        ok(dfits(D, k1, 1, x, y) and dfits(D, 1, l, y, x), "cycle")
        ok(2 * D <= x <= 8 * D and x ** (C + 1) <= y * D ** C, "rational_no_polynomial_ceiling")
    print(f"[1b] rational_no_polynomial_ceiling verified for C = 0..11 "
          f"({len(sigs)} balanced signatures)")


# ---------------------------------------------------------------------------------------
# Strike 1c: integer cycles of 3n+d outside the square window
# ---------------------------------------------------------------------------------------
CS439 = [(3, 1), (7, 1), (2, 2), (6, 2), (1, 1), (1, 3), (2, 1), (6, 1), (5, 2), (3, 1), (8, 1),
         (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (5, 2), (1, 1), (1, 1), (2, 1), (1, 2), (2, 2),
         (4, 1), (4, 1), (1, 1), (7, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1),
         (1, 1), (4, 2), (1, 1), (1, 1), (1, 1), (2, 2), (3, 1), (2, 3), (2, 1), (2, 7), (1, 1),
         (3, 1), (2, 3), (3, 1), (3, 5)]


def cycles_of(d, lim):
    seen, res = set(), []
    for s in range(1, lim, 2):
        if gcd(s, d) != 1 or s in seen:
            continue
        n, path, loc = s, [], {}
        while n not in seen and n not in loc:
            loc[n] = len(path)
            path.append(n)
            n = tz(d, n)
        if n in loc:
            res.append(path[loc[n]:])
        seen.update(path)
    return res


def valleys_of(cyc):
    return [cyc[i] for i in range(len(cyc)) if cyc[i] % 2 == 1 and cyc[i - 1] % 2 == 0]


def strike1_small_d():
    x, vs = 4513, []
    for (k, l) in CS439:
        vs.append(x)
        kk, ll, y = circuit_from(439, x)
        ok((kk, ll) == (k, l) and dfits(439, k, l, x, y), "3n+439 circuit")
        x = y
    ok(x == 4513 and len(CS439) == 48, "3n+439 closes")
    ok(sum(k for k, _ in CS439) == 126 and sum(k + l for k, l in CS439) == 200, "signature")
    ok(min(vs) == 4513 and max(vs) == 48355007 and 4513 ** 2 < 48355007, "square escape")
    ok(gcd(4513, 439) == 1 and 10 * 439 < 4513, "primitive, floor above 10 d")
    ok((2 ** 200 - 3 ** 126) % 439 == 0, "439 divides 2^200 - 3^126")
    x, vs = 131, []
    for (k, l) in [(4, 2), (6, 1), (2, 1), (2, 1), (1, 4)]:
        vs.append(x)
        ok(circuit_from(13, x)[:2] == (k, l), "3n+13 circuit")
        x = circuit_from(13, x)[2]
    ok(x == 131 and vs == [131, 179, 1087, 1231, 1393] and 131 ** 2 < 1393 * 13, "3n+13")
    # census
    rat, raw, ncyc = [], [], 0
    for d in range(1, 1000, 2):
        if d % 3 == 0:
            continue
        for cyc in cycles_of(d, 12 * d + 100):
            v = valleys_of(cyc)
            if len(v) < 2:
                continue
            ncyc += 1
            mn, mx = min(v), max(v)
            if mn >= 2 * d and mx * d >= mn * mn:
                rat.append((d, len(v), mn, mx))
            if mn > d and mx >= mn * mn:
                raw.append((d, len(v), mn, mx))
    ok((439, 48, 4513, 48355007) in raw, "census finds the 439 cycle")
    print(f"[1c] 3n+439 (48 circuits, valleys 4513 .. 48355007 > 4513^2) and 3n+13 replayed; "
          f"census d < 1000: {ncyc} multi-circuit primitive cycles, {len(rat)} outside the "
          f"rational square window with floor >= 2d, {len(raw)} outside the integer one")


# ---------------------------------------------------------------------------------------
# Strike 1d: exact ceilings of the T13 chain
# ---------------------------------------------------------------------------------------
def closes_lin(c, m, F):
    return (c * m * (41 * m * (F + 1))) ** 2 * 24286 ** m <= 4 ** F * 10000 ** m


def budget_le(m, F, kmax):
    return (41 * m * (F + 1)) ** 2 * 24286 ** m <= kmax ** 2 * 10000 ** m


def closes_pow9(m, F):
    return m ** 2 * (41 * m * (F + 1)) ** 18 * 24286 ** (9 * m) <= 4 ** F * 10000 ** (9 * m)


def mmax(pred, hi=1 << 16):
    lo = 0
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if pred(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def strike1_t13():
    ok(mmax(lambda m: closes_lin(82, m, 71)) == 64, "64 at 2^71")
    ok(mmax(lambda m: closes_lin(82, m, 100)) == 106, "106 at 2^100")
    ok(all(closes_lin(82, m, 71) and budget_le(m, 10 ** 80, 10 ** 105) for m in range(65)),
       "table of t13_window_ceiling_71")
    ok(mmax(lambda m: budget_le(m, 71, 10 ** 105)) == 512, "cutoff slack 512")
    ok(budget_le(107, 100, 10 ** 105), "cutoff slack at 2^100")
    # monotonicity used by closesLin_mono / budgetLe_anti
    for m in (1, 7, 64, 106):
        for F in range(60, 140):
            ok((not closes_lin(82, m, F)) or closes_lin(82, m, F + 1), "closesLin_succ")
            ok((not budget_le(m, F + 1, 10 ** 30)) or budget_le(m, F, 10 ** 30), "budgetLe_anti")
    # first floor at which the 10^105 cutoff binds
    first = None
    for F in range(300, 400):
        if mmax(lambda m: closes_lin(82, m, F)) > mmax(lambda m: budget_le(m, F, 10 ** 105)):
            first = F
            break
    ok(first == 365, "cutoff binds first at 2^365")
    ok(mmax(lambda m: closes_lin(82, m, 364)) == 508 and budget_le(509, 364, 10 ** 105), "364")
    ok(mmax(lambda m: closes_lin(82, m, 365)) == 510, "365 close")
    ok(mmax(lambda m: budget_le(m, 365, 10 ** 105)) == 509, "365 budget")
    ok(mmax(lambda m: closes_lin(12000, m, 365)) == 499, "365 fallback window")
    ok(mmax(lambda m: closes_pow9(m, 71)) == 0 and mmax(lambda m: closes_pow9(m, 100)) == 0,
       "exponent nine closes nothing at 2^71, 2^100")
    ok(mmax(lambda m: closes_pow9(m, 365)) == 32, "exponent nine at 2^365")
    # second cutoff
    ok(closes_lin(12000, 18114, 11655) and not budget_le(18114, 11655, 10 ** 3500), "11655")
    ok(budget_le(18113, 11655, 10 ** 3500), "11655 budget")
    ok(mmax(lambda m: closes_lin(12000, m, 11654), 1 << 15)
       <= mmax(lambda m: budget_le(m, 11654, 10 ** 3500), 1 << 15), "11654 not yet binding")
    ok(closes_pow9(1974, 11655) and not closes_pow9(1975, 11655), "exponent nine at 2^11655")
    # the stylised inequality of T13 (base 1.54812, no prefactor): 82 circuits
    sty = mmax(lambda m: 82 * m * 154812 ** m * 71 < 2 ** 71 * 100000 ** m)
    ok(sty == 82, "T13 window_closes_at_two_pow_71")
    print("[1d] T13 chain: 64 circuits at 2^71 (stylised claim: 82; Wave 13A unconditional: 71), "
          "106 at 2^100; 10^105 cutoff binds first at 2^365 (510 vs 509; fallback 499; "
          "exponent nine: 32); 10^3500 cutoff binds at 2^11655 (18114 vs 18113; exponent "
          "nine: 1974)")


# ---------------------------------------------------------------------------------------
# Strike 2: word collapse
# ---------------------------------------------------------------------------------------
def follower_class(d, w):
    """The residue r mod 2^L whose first L parities under 3n+d are w."""
    r = 0
    for j, b in enumerate(w):
        n = r
        for _ in range(j):
            n = tz(d, n)
        if (n % 2 == 1) != b:
            r += 2 ** j
    return r


def follows(d, w, n):
    for b in w:
        if (n % 2 == 1) != b:
            return False
        n = tz(d, n)
    return True


def realizer(d, w, c):
    """Smallest positive follower of w that sits on c * 2^N after |w| steps."""
    L, K = len(w), sum(w)
    r = follower_class(d, w)
    if r <= 0:
        r += 2 ** L
    y = r
    for _ in range(L):
        y = tz(d, y)
    mod = 3 ** K
    N = 0
    while True:
        t = c * 2 ** N - y
        if t >= 0 and t % mod == 0:
            return r + 2 ** L * (t // mod), N
        N += 1
        if N > 4 * mod + 64:
            return None


CYCLES = {
    -1: {1: {1}, 5: {5, 7, 10}, 17: {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}},
    5: {1: {1, 4, 2}, 19: {19, 31, 49, 76, 38}, 23: {23, 37, 58, 29, 46}},
    1: {1: {1, 2}},
}


def strike2_collapse():
    for d, cyc in CYCLES.items():
        for c, members in cyc.items():
            ok(all(tz(d, v) in members for v in members), "cycle closed")
    count, biggest = 0, 0
    for d in (-1, 5, 1):
        targets = list(CYCLES[d]) + ([5, 7, 11, 25, 871] if d == 1 else [])
        for L in range(0, 8):
            for w in itertools.product([False, True], repeat=L):
                for c in targets:
                    res = realizer(d, w, c)
                    ok(res is not None, "realizer exists")
                    n0, N = res
                    ok(n0 > 0 and follows(d, w, n0), "positive follower")
                    y = n0
                    for _ in range(L):
                        y = tz(d, y)
                    ok(y == c * 2 ** N, "sits on c 2^N")
                    for _ in range(N):
                        y = tz(d, y)
                    ok(y == c, "reaches c")
                    if c in CYCLES[d]:
                        for other, members in CYCLES[d].items():
                            ok((y in members) == (other == c), "basins separated")
                    biggest = max(biggest, n0.bit_length())
                    count += 1
    print(f"[2a] {count} (map, word, target) triples for 3n-1, 3n+5, 3n+1, |w| <= 7: a "
          f"positive follower lands on c*2^N and reaches c; largest realizer {biggest} bits")
    # size of collapsing realizers of 1^L
    for L in range(1, 8):
        good = [N for N in range(0, 4 * 3 ** (L - 1) + 2) if (2 ** N + 1) % 3 ** L == 0]
        ok(good[0] == 3 ** (L - 1), "least N is 3^(L-1)")
        ok(all(N % (2 * 3 ** (L - 1)) == 3 ** (L - 1) for N in good), "N odd multiple")
        n0 = 2 ** L * (2 ** good[0] + 1) // 3 ** L - 1
        ok(follows(1, [True] * L, n0), "realizer follows 1^L")
        y = n0
        for _ in range(L):
            y = tz(1, y)
        ok(y == 2 ** good[0] and 2 ** (L + 3 ** (L - 1)) < 3 ** L * (n0 + 1), "collapse size")
        # 3n-1: followers 1 + 2^L m
        goodm = [N for N in range(1, 4 * 3 ** (L - 1) + 2) if (2 ** N - 1) % 3 ** L == 0]
        ok(goodm[0] == 2 * 3 ** (L - 1), "minus: least N is 2*3^(L-1)")
    for L in range(0, 9):
        ok((2 ** (3 ** L) + 1) % 3 ** (L + 1) == 0, "3^(L+1) | 2^(3^L)+1")
    print("[2b] least collapsing exponent of 1^L is exactly 3^(L-1) (3n+1) and 2*3^(L-1) "
          "(3n-1), L <= 7")


def odd_count(d, B, n):
    k = 0
    for _ in range(B):
        k += n % 2
        n = tz(d, n)
    return k


def strike2_terras():
    for B in range(0, 15):
        cm = [0] * (B + 1)
        cp = [0] * (B + 1)
        coef_m = coef_p = surv_m = 0
        for n in range(2 ** B):
            km, kp = odd_count(-1, B, n), odd_count(1, B, n)
            ok(km == odd_count(1, B, (2 ** B - n) % 2 ** B), "oddCountZ_minus_eq")
            cm[km] += 1
            cp[kp] += 1
            coef_m += 2 ** B <= 3 ** km
            coef_p += 2 ** B <= 3 ** kp
            if n >= 2:
                x, good = n, True
                for _ in range(B):
                    x = tz(-1, x)
                    if x < n:
                        good = False
                        break
                if good:
                    surv_m += 1
                    ok(2 ** B <= 3 ** km, "survivorsMinus_subset")
        ok(cm == [comb(B, k) for k in range(B + 1)] == cp, "binomial law, both signs")
        ok(coef_m == coef_p, "card_coefficientSurvivorsMinus")
        ok(coef_m ** 8 * 84375 ** B <= 16777216 ** B, "0.96891^B decay")
        ok(surv_m ** 8 * 84375 ** B <= 16777216 ** B, "terras_survivors_minus_exp_decay")
        if B >= 5:
            ok(surv_m >= 2, "5 and 17 survive")
    print("[2c] B <= 14: odd-step counts of 3n-1 are binomial, coefficient-survivor counts of "
          "the two signs coincide, 0.96891^B bound holds, 5 and 17 always survive")


# ---------------------------------------------------------------------------------------
# Strike 3: switches
# ---------------------------------------------------------------------------------------
def strike3():
    # (a) vacuity: every colliding pair already satisfies D 2^k < 2^l 3^k
    pairs = worst_num = 0
    worst_den = 1
    for S in range(2, 12):
        for K in range(1, S):
            words = [w for w in itertools.product([False, True], repeat=S) if sum(w) == K]
            gs = [ghost(w) for w in words]
            for i in range(len(words)):
                for j in range(i + 1, len(words)):
                    g = gcd(gs[i], gs[j])
                    while g % 2 == 0:
                        g //= 2
                    while g % 3 == 0:
                        g //= 3
                    if g > 1:
                        pairs += 1
                        ok(g * 2 ** K < 2 ** S * 3 ** K, "switch_count_bound_of_window")
                        ok(g <= abs(gs[i] - gs[j]), "general_rigidity")
                        if g * 2 ** K * worst_den > worst_num * 2 ** S * 3 ** K:
                            worst_num, worst_den = g * 2 ** K, 2 ** S * 3 ** K
    print(f"[3a] {pairs} colliding word pairs (S <= 11, moduli prime to 6): D*2^k < 2^l*3^k "
          f"always, so r*B = 1 already satisfies switch_count_lower_bound; largest ratio "
          f"{worst_num / worst_den:.4f}")
    # (b) weighted displacement along random switch paths
    for _ in range(4000):
        w = [random.random() < 0.6 for _ in range(random.randint(2, 14))]
        w0, s, signed = list(w), 0, 0
        for _ in range(random.randint(1, 5)):
            i = random.randint(0, len(w) - 2)
            j = random.randint(i + 1, len(w) - 1)
            e = random.randint(j + 1, len(w))
            p, u, v, t = w[:i], w[i:j], w[j:e], w[e:]
            c = ghost(v + u) - ghost(u + v)
            wt = 2 ** len(p) * 3 ** sum(t)
            ok(ghost(p + v + u + t) - ghost(w) == wt * c, "window_identity")
            signed += wt * c
            s += wt * abs(c)
            w = p + v + u + t
        ok(ghost(w) - ghost(w0) == signed and abs(signed) <= s, "WSwitchPath.diff_le")
    # (c) unit switches a half-period apart
    n = 0
    for L in range(0, 10):
        for mid in itertools.product([False, True], repeat=L):
            mid = list(mid)
            x, y = L + 2, sum(mid) + 1
            M = 2 ** x + 3 ** y
            w = [True, False] + mid + [True, False] + mid
            w2 = [False, True] + mid + [False, True] + mid
            ok(w != w2 and ghost(w) % M == 0 and ghost(w2) % M == 0, "unit_switch_collision")
            ok(gcd(M, 6) == 1, "M prime to 6")
            ok(ghost(w) == (3 ** y + 2 ** x) * ghost([True, False] + mid), "ghostSum_square")
            # the two transpositions and their weights
            mid1 = [False, True] + mid + [True, False] + mid
            w1 = 3 ** sum(mid + [True, False] + mid)
            w2w = 2 ** (L + 2) * 3 ** sum(mid)
            ok(ghost(mid1) - ghost(w) == w1 and ghost(w2) - ghost(mid1) == w2w, "two unit steps")
            ok(w1 + w2w == 3 ** sum(mid) * M, "unit_switch_weight")
            n += 1
    print(f"[3b] {n} unit-switch collisions (r = 2, B = 1) modulo 2^x + 3^y, x <= 11; "
          f"weighted sum = 3^k(mid) * M exactly")
    # (d) half-period double switch
    hits = total = 0
    for _ in range(6000):
        la = random.randint(1, 5)
        a = [random.random() < 0.5 for _ in range(la)]
        a2 = list(a)
        random.shuffle(a2)
        m = [random.random() < 0.5 for _ in range(random.randint(0, 5))]
        p = [random.random() < 0.5 for _ in range(random.randint(0, 3))]
        t = [random.random() < 0.5 for _ in range(random.randint(0, 3))]
        s, k = la + len(m), sum(m) + sum(a)
        lhs = ghost(p + a2 + m + a2 + t) - ghost(p + a + m + a + t)
        ok(lhs == 2 ** len(p) * 3 ** sum(t) * (3 ** k + 2 ** s) * (ghost(a2) - ghost(a)),
           "half_period_double_switch")
        if k >= 1 and 3 ** k < 2 ** s:
            D = 2 ** (2 * s) - 3 ** (2 * k)
            ok(D == (2 ** s - 3 ** k) * (2 ** s + 3 ** k), "factorisation")
            if ghost(p + a + m + a + t) % D == 0:
                total += 1
                lhs_div = ghost(p + a2 + m + a2 + t) % D == 0
                rhs_div = (ghost(a2) - ghost(a)) % (2 ** s - 3 ** k) == 0
                ok(lhs_div == rhs_div, "half_period_collision_iff")
                hits += lhs_div and a2 != a
    # exhaustive small case of the iff (p = t = [])
    for la in range(1, 5):
        for lm in range(0, 4):
            for a in itertools.product([False, True], repeat=la):
                for m in itertools.product([False, True], repeat=lm):
                    a, m = list(a), list(m)
                    s, k = la + lm, sum(a) + sum(m)
                    if k < 1 or 3 ** k >= 2 ** s:
                        continue
                    D = 2 ** (2 * s) - 3 ** (2 * k)
                    if ghost(a + m + a + m) % D:
                        continue
                    for a2 in set(itertools.permutations(a)):
                        a2 = list(a2)
                        total += 1
                        ok((ghost(a2 + m + a2 + m) % D == 0)
                           == ((ghost(a2) - ghost(a)) % (2 ** s - 3 ** k) == 0),
                           "half_period_collision_iff (exhaustive)")
    print(f"[3c] half-period double switches: identity on 6000 random words, collision "
          f"criterion on {total} cases with D | C(w)")


def main():
    strike1_bounds()
    strike1_family()
    strike1_small_d()
    strike1_t13()
    strike2_collapse()
    strike2_terras()
    strike3()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
    print(f"ALL OK: {CHECKS} exact checks passed in {time.time() - T0:.1f}s, "
          f"peak RSS {rss:.0f} MB")


if __name__ == "__main__":
    main()
