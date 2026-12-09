#!/usr/bin/env python3
"""Wave 12B: basins of 3n-1 in arithmetic progressions, and the sign-reflected Tao identities.

Every count is an exact integer: orbits and identities use Python integers only, and the
basin of each start is stored in one byte.  Output is one JSON object per line on stdout.
Peak memory is below 100 MiB at the default cutoff 10^7; the standard library suffices.

    python3 -B scripts/wave12_12b.py            # full run, X = 10^7
    python3 -B scripts/wave12_12b.py 1000000    # smaller cutoff
"""

import json
import math
import random
import sys
from fractions import Fraction

MODULI = (8, 9, 12, 16, 24, 27)
CYCLE_MINIMA = {-1: (1, 5, 17), +1: (1,)}
KL = Fraction(21, 25)


def emit(obj):
    print(json.dumps(obj, sort_keys=True), flush=True)


def step(n, sign):
    return n // 2 if n % 2 == 0 else 3 * n + sign


# ----------------------------------------------------------------------------------------
# Exact basin labels for every start up to X
# ----------------------------------------------------------------------------------------

def basin_labels(X, sign):
    """lab[n] = least element of the cycle that the orbit of n enters (0 if unresolved).

    Starts are resolved in increasing order: an orbit is followed until it falls below its
    start, whose label is then known, or until it meets a cycle minimum."""
    minima = CYCLE_MINIMA[sign]
    lab = bytearray(X + 1)
    for m in minima:
        if m <= X:
            lab[m] = m
    peak = 0
    unresolved = 0
    for n in range(2, X + 1):
        if lab[n]:
            continue
        if n & 1 == 0:
            lab[n] = lab[n >> 1]
            continue
        cur = n
        steps = 0
        while True:
            cur = 3 * cur + sign
            if cur > peak:
                peak = cur
            cur >>= 1
            while cur & 1 == 0:
                cur >>= 1
            if cur < n:
                lab[n] = lab[cur]
                break
            if cur in minima:
                lab[n] = cur
                break
            steps += 1
            if steps > 100_000:
                unresolved += 1
                break
    return lab, peak, unresolved


def class_table(lab, X, M, labels):
    """counts[r][label] over 1 <= n <= X with n % M == r."""
    out = {}
    for r in range(M):
        cell = lab[(r if r else M):X + 1:M]
        out[r] = {a: cell.count(a) for a in labels}
    return out


def harmonic_weights(lab, X, labels):
    """Share of the harmonic sum up to X carried by each basin (floating sums of 1/n)."""
    acc = {a: 0.0 for a in labels}
    for n in range(1, X + 1):
        a = lab[n]
        if a in acc:
            acc[a] += 1.0 / n
    total = math.fsum(1.0 / n for n in range(1, X + 1))
    return {a: acc[a] / total for a in labels}


def kl_floor(count, X):
    """count / X^(21/25) as a float, from exact integers."""
    return count / (X ** float(KL))


def run_basins(X):
    cutoffs = [c for c in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7) if c <= X]
    if X not in cutoffs:
        cutoffs.append(X)
    lab_m, peak_m, unres_m = basin_labels(X, -1)
    lab_p, peak_p, unres_p = basin_labels(X, +1)
    emit({"kind": "orbit_census", "X": X,
          "minus": {"peak": peak_m, "unresolved": unres_m,
                    "basin_sizes": {a: lab_m.count(a, 1) for a in (1, 5, 17)}},
          "plus": {"peak": peak_p, "unresolved": unres_p,
                   "reach_one": lab_p.count(1, 1),
                   "bad_starts": X - lab_p.count(1, 1)}})
    emit({"kind": "log_density_by_basin", "X": X,
          "minus": harmonic_weights(lab_m, X, (1, 5, 17)),
          "orbit_minimum_at_most_17": lab_m.count(0, 1) == 0})

    worst = {}
    for M in MODULI:
        for Xc in cutoffs:
            tm = class_table(lab_m, Xc, M, (1, 5, 17))
            tp = class_table(lab_p, Xc, M, (1,))
            size = {r: (Xc - r) // M + (1 if r else 0) for r in range(M)}
            row = {"kind": "class_census", "M": M, "X": Xc, "empty_cells": 0}
            for a in (5, 17, 1):
                dens = {r: Fraction(tm[r][a], size[r]) for r in range(M)}
                rmin = min(dens, key=lambda r: dens[r])
                rmax = max(dens, key=lambda r: dens[r])
                row[f"basin{a}"] = {
                    "min_class": rmin, "min_count": tm[rmin][a],
                    "min_density": float(dens[rmin]),
                    "max_class": rmax, "max_density": float(dens[rmax]),
                    "min_count_over_X^0.84": min(kl_floor(tm[r][a], Xc) for r in range(M)),
                }
                row["empty_cells"] += sum(1 for r in range(M) if tm[r][a] == 0)
            bad_minus = {r: tm[r][5] + tm[r][17] for r in range(M)}
            bad_plus = {r: size[r] - tp[r][1] for r in range(M)}
            row["minus_bad"] = {
                "min_density": float(min(Fraction(bad_minus[r], size[r]) for r in range(M))),
                "min_count_over_X^0.84": min(kl_floor(bad_minus[r], Xc) for r in range(M)),
            }
            row["plus_bad_total"] = sum(bad_plus.values())
            emit(row)
            if Xc == cutoffs[-1]:
                worst[M] = row
        if len(cutoffs) >= 2:
            # local growth exponent of the thinnest cell between the last two cutoffs
            Xa, Xb = cutoffs[-2], cutoffs[-1]
            ta = class_table(lab_m, Xa, M, (1, 5, 17))
            tb = class_table(lab_m, Xb, M, (1, 5, 17))
            exps = {}
            for a in (5, 17):
                vals = [math.log(tb[r][a] / ta[r][a]) / math.log(Xb / Xa)
                        for r in range(M) if ta[r][a] > 0]
                exps[a] = {"min": float(min(vals)), "max": float(max(vals))}
            emit({"kind": "growth_exponent", "M": M, "from": Xa, "to": Xb,
                  "kl_exponent": float(KL), "basin5": exps[5], "basin17": exps[17]})
    return lab_m, lab_p, worst


# ----------------------------------------------------------------------------------------
# Finite checks of the statements proved in Lean
# ----------------------------------------------------------------------------------------

def lift4m(n):
    j = 0
    while n % 2 == 0:
        n //= 2
        j += 1
    return (4 * n - 1) << j


def check_domination_lemmas(lab_m, X):
    """minus_basin_count_le_nonmultiples and the lift, on an initial range."""
    Xs = min(X // 4, 250_000)
    ok = True
    for a in (1, 5, 17):
        members = [n for n in range(1, Xs + 1) if lab_m[n] == a]
        nonmult = sum(1 for n in range(1, 4 * Xs + 1) if lab_m[n] == a and n % 3)
        ok &= len(members) <= 2 * nonmult
        mult = [n for n in members if n % 3 == 0]
        images = [lift4m(n) for n in mult]
        ok &= len(set(images)) == len(images)
        ok &= all(m % 3 != 0 and m <= 4 * n and lab_m[m] == a for n, m in zip(mult, images))
    # the tempting lift n = 2^j m -> 2^j (3m-1) is not injective: 171 and 192 collide
    naive = lambda n: ((3 * (n >> ((n & -n).bit_length() - 1)) - 1)
                       << ((n & -n).bit_length() - 1))
    emit({"kind": "lean_finite_checks", "range": Xs, "count_le_twice_nonmultiples_and_lift": ok,
          "naive_lift_collision": [171, 192, naive(171), naive(192)]})
    return ok


def check_reflection_rule(trials=20000, seed=12):
    """refl_count_rules, odd rule: a class rule of 3n+1 at x pulls back the class of -x."""
    rnd = random.Random(seed)
    ok = True
    for _ in range(trials):
        N = rnd.randrange(1, 60)
        x = rnd.randrange(0, 3 * N)
        Np = 3 * N * rnd.randrange(1, 4)
        # find y with 2y = 3x+1 (mod 3N); then every n with N' | n+y has 3N | 2n+1+3x
        ys = [y for y in range(Np) if (2 * y - 3 * x - 1) % (3 * N) == 0]
        if not ys:
            continue
        y = rnd.choice(ys)
        n = (-y) % Np + Np * rnd.randrange(0, 5)
        if n == 0:
            continue
        ok &= (2 * n + 1 + 3 * x) % (3 * N) == 0
        w, rem = divmod(2 * n + 1, 3)
        ok &= rem == 0 and (w + x) % N == 0 and w % 2 == 1 and 3 * w - 1 == 2 * n
    emit({"kind": "reflection_rule", "trials": trials, "ok": ok})
    return ok


def v2(n):
    return (n & -n).bit_length() - 1


def syr(n, sign):
    m = 3 * n + sign
    return m >> v2(m)


def fnat(a):
    n = len(a)
    pre = [0]
    for x in a:
        pre.append(pre[-1] + x)
    return sum(3 ** (n - 1 - m) * 2 ** pre[m] for m in range(n)), pre[n]


def check_sign_identities(trials=4000, seed=7):
    """The identities that change sign in the Lean replay."""
    rnd = random.Random(seed)
    ok = {"affine": True, "bracket": True, "residue_reflection": True,
          "ternary_reflection": True, "stability": True}
    for _ in range(trials):
        N = 2 * rnd.randrange(1, 10 ** 9) + 1
        n = rnd.randrange(1, 12)
        a, cur = [], N
        for _ in range(n):
            a.append(v2(3 * cur - 1))
            cur = syr(cur, -1)
        F, p = fnat(a)
        # syr_iterate_key and the one-sided bracket
        ok["affine"] &= (2 ** p) * cur + F == 3 ** n * N
        ok["bracket"] &= (Fraction(3 ** n * N, 2 ** p) - 3 ** n <= cur
                          <= Fraction(3 ** n * N, 2 ** p))
        # valuationResidue_eq_neg: the 3n-1 residue is minus the 3n+1 residue mod 2^(p+1)
        mod = 2 ** (p + 1)
        inv = pow(3 ** n, -1, mod)
        res_minus = inv * (2 ** p + F) % mod
        res_plus = inv * (2 ** p - F) % mod
        ok["residue_reflection"] &= res_minus == (-res_plus) % mod and N % mod == res_minus
        # valVec_stable_below: the class of N modulo 2^(p+1) determines the tuple
        N2 = N + mod * rnd.randrange(1, 1000)
        b, cur2 = [], N2
        for _ in range(n):
            b.append(v2(3 * cur2 - 1))
            cur2 = syr(cur2, -1)
        ok["stability"] &= a == b
        # solvable_iff_fmapZ: endpoint = -(F * 2^-p) mod 3^n, the reflected offset law
        m3 = 3 ** n
        ok["ternary_reflection"] &= cur % m3 == (-F * pow(2, -p, m3)) % m3
    emit({"kind": "sign_identities", "trials": trials, **ok})
    return all(ok.values())


def reflected_law_check(k=5):
    """syracZ for 3n-1 is the reflection of Tao's law: compare empirical endpoint residues.

    Odd starts uniform modulo 2^B have exactly geometric valuation prefixes while the
    prefix sum stays below B, so the two endpoint histograms modulo 3^k, restricted to
    those starts, are reflections of one another as exact multisets."""
    B = 20
    mod3 = 3 ** k
    hist = {+1: {}, -1: {}}
    for sign in (+1, -1):
        for N in range(1, 2 ** B, 2):
            cur, s, good = N, 0, True
            for _ in range(k):
                m = 3 * cur + sign
                e = v2(m)
                s += e
                cur = m >> e
                if s >= B:
                    good = False
                    break
            if good:
                r = cur % mod3
                hist[sign][r] = hist[sign].get(r, 0) + 1
    same = all(hist[+1].get(r, 0) == hist[-1].get((-r) % mod3, 0) for r in range(mod3))
    emit({"kind": "reflected_offset_law", "k": k, "bits": B,
          "retained_plus": sum(hist[+1].values()), "retained_minus": sum(hist[-1].values()),
          "histograms_are_reflections": same})
    return same


def main():
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 7
    lab_m, lab_p, worst = run_basins(X)
    checks = [
        check_domination_lemmas(lab_m, X),
        check_reflection_rule(),
        check_sign_identities(),
        reflected_law_check(),
    ]
    summary = {
        "kind": "summary", "X": X, "all_checks_pass": all(checks),
        "every_class_meets_every_basin": all(w["empty_cells"] == 0 for w in worst.values()),
        "plus_bad_starts": sum(w["plus_bad_total"] for w in worst.values()),
        "thinnest_minus_cell": {
            str(M): {"basin5_density": w["basin5"]["min_density"],
                     "basin17_density": w["basin17"]["min_density"],
                     "bad_density": w["minus_bad"]["min_density"],
                     "bad_count_over_X^0.84": w["minus_bad"]["min_count_over_X^0.84"]}
            for M, w in worst.items()},
    }
    emit(summary)
    return 0 if summary["all_checks_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
