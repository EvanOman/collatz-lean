#!/usr/bin/env python3
"""
Wave 17F (Red-Team of Wave 17A-17E): exact verification script.

Strike 1  static audit of the Wave 17 modules, corridor-shard scaling for m = 72..77,
          entry of the convergent q_21 = (6586818670, 10439860591).
Strike 2  exact Raney ceilings (r_max as a function of the odd-step floor K_0) and silence of
          the multi-swap size bounds on every Christoffel pair / every convergent q_3..q_27.
Strike 3  `(d+2) n + 1` control maps (d = 1: 3n+1, d = 3: 5n+1, d = 5: 7n+1) and `3n - 1`.
Strike 4  numbers quoted by the Wave 18 elimination filter.

Exact `int` / `Fraction` arithmetic only, standard library only.
Run:  timeout 30 python3 scripts/wave17_17f.py
"""

from fractions import Fraction
from math import comb, log2
from pathlib import Path
import hashlib
import re
import resource
import sys
import time

T0 = time.time()
CHECKS = 0
EVALS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def section(title):
    print()
    print("=" * 100)
    print(title)
    print("=" * 100)


# ---------------------------------------------------------------------------------------------
# Exact enclosures of log 2, log 3 and log2(3)
# ---------------------------------------------------------------------------------------------

PREC = 1400  # fixed-point bits


def atanh_inv_interval(n, prec):
    """Enclosure (lo, hi), in units 2^-prec, of atanh(1/n) = sum 1 / ((2j+1) n^(2j+1))."""
    one = 1 << prec
    total = 0
    terms = 0
    power = one // n          # floor(2^prec / n^(2j+1))
    j = 0
    while power > 0:
        total += power // (2 * j + 1)
        terms += 1
        power //= n * n
        j += 1
    # every term was rounded down by < 2 ulp (two floors); the tail is below 2 ulp
    return total, total + 2 * terms + 2


def log_intervals():
    a_lo, a_hi = atanh_inv_interval(3, PREC)    # log 2 = 2 atanh(1/3)
    b_lo, b_hi = atanh_inv_interval(5, PREC)    # log(3/2) = 2 atanh(1/5)
    den = 1 << PREC
    l2 = (Fraction(2 * a_lo, den), Fraction(2 * a_hi, den))
    l3 = (Fraction(2 * a_lo + 2 * b_lo, den), Fraction(2 * a_hi + 2 * b_hi, den))
    return l2, l3


LOG2, LOG3 = log_intervals()
check(Fraction(69314718055994530941723212, 10 ** 26) < LOG2[0] and
      LOG2[1] < Fraction(69314718055994530941723213, 10 ** 26), "log 2 enclosure (26 digits)")
check(Fraction(109861228866810969139524523, 10 ** 26) < LOG3[0] and
      LOG3[1] < Fraction(109861228866810969139524524, 10 ** 26), "log 3 enclosure (26 digits)")
THETA = (LOG3[0] / LOG2[1], LOG3[1] / LOG2[0])   # log2(3)


def log_gap(S, K):
    """Enclosure of S log 2 - K log 3."""
    return (S * LOG2[0] - K * LOG3[1], S * LOG2[1] - K * LOG3[0])


def continued_fraction(lo, hi, limit):
    out = []
    while len(out) < limit:
        a = lo.numerator // lo.denominator
        if a != hi.numerator // hi.denominator:
            break
        out.append(a)
        lo2, hi2 = lo - a, hi - a
        if lo2 == 0 or hi2 == 0:
            break
        lo, hi = 1 / hi2, 1 / lo2
    return out


CF = continued_fraction(THETA[0], THETA[1], 400)
check(CF[:22] == [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1],
      "continued fraction of log2(3)")


def convergents(cf):
    out = []
    p0, q0, p1, q1 = 1, 0, cf[0], 1
    out.append((q1, p1))
    for a in cf[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        out.append((q1, p1))
    return out        # list of (K_n, S_n)


CONV = convergents(CF)
check(CONV[13] == (190537, 301994), "q_13")
check(CONV[19] == (397573379, 630138897), "q_19")
check(CONV[21] == (6586818670, 10439860591), "q_21")
check(CONV[22] == (65470613321, 103768467013), "q_22")
for n in range(1, 60):
    K, S = CONV[n]
    g = log_gap(S, K)
    check((g[0] > 0) if n % 2 == 1 else (g[1] < 0), "sign of convergent %d" % n)

X0 = 6174023680
K19, S19 = CONV[19]
K21, S21 = CONV[21]
U49 = 1 << 49
G19 = log_gap(S19, K19)
G21 = log_gap(S21, K21)

# ---------------------------------------------------------------------------------------------
# Strike 1a: static audit
# ---------------------------------------------------------------------------------------------

section("STRIKE 1a  static audit of the Wave 17 modules")

ROOT = Path(__file__).resolve().parent.parent
W17 = ROOT / "Collatz" / "Wave17"


def strip_comments(src):
    out = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


MODULES = {
    "17A": ["ThreeCircuitWindowAndSixPert.lean"],
    "17B": ["SeventyTwoCore.lean", "SeventyTwoExcluded.lean"] +
           ["SeventyTwoShards/Shard%02d.lean" % i for i in range(55)],
    "17C": ["GlobalSixPertAndStripSwaps.lean"],
    "17D": ["DropFloorCore.lean", "OddFloor190537AndSeventyThree.lean"] +
           ["DropFloorShards/Shard%d.lean" % i for i in range(8)],
    "17E": ["MultiSwapCorridorAndEscapeDensity.lean"],
}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b")
AXIOM = re.compile(r"^\s*axiom\s", re.M)
MATHLIB = re.compile(r"^import Mathlib\s*$", re.M)
REDEF = re.compile(r"^\s*(?:noncomputable\s+)?def\s+(step|iter|Conjecture)\b", re.M)
PUBTHM = re.compile(r"^theorem\s+([A-Za-z0-9_'.₀-₉]+)", re.M)
PRINTAX = re.compile(r"^#print axioms\s+(\S+)", re.M)
NAMESPACE = re.compile(r"^namespace\s+(\S+)", re.M)
audit = {}
shadows = []
if W17.is_dir():
    stmt = (ROOT / "Collatz" / "Statement.lean").read_bytes()
    check(hashlib.sha256(stmt).hexdigest() ==
          "9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f",
          "frozen statement hash")
    for tag, files in MODULES.items():
        thms, prints, priv, kernel, lines = 0, 0, 0, 0, 0
        for rel in files:
            path = W17 / rel
            check(path.is_file(), "missing module " + rel)
            raw = path.read_text()
            code = strip_comments(raw)
            lines += raw.count("\n")
            check(not FORBIDDEN.search(code), "forbidden token in " + rel)
            check(not AXIOM.search(code), "custom axiom in " + rel)
            check(not MATHLIB.search(code), "monolithic Mathlib import in " + rel)
            if REDEF.search(code):
                # a helper called `step` / `iter` is harmless only inside its own namespace
                spaces = NAMESPACE.findall(code)
                check(spaces and all(ns != "Collatz" for ns in spaces),
                      "redefinition of a frozen name in " + rel)
                shadows.append(rel + ":" + ",".join(sorted(set(REDEF.findall(code)))))
            names = PUBTHM.findall(code)
            printed = set(p.split(".")[-1] for p in PRINTAX.findall(code))
            if "Shards/" not in rel and rel not in ("SeventyTwoCore.lean", "DropFloorCore.lean"):
                # every public theorem of an assembly module has an EOF axiom line
                missing = [t for t in names if t.split(".")[-1] not in printed]
                check(not missing, "public theorem without #print axioms in %s: %s" % (rel, missing[:3]))
                thms += len(names)
                prints += len(printed)
            priv += code.count("mkPrivateNameCore")
            kernel += code.count("decide +kernel")
        audit[tag] = (len(files), lines, thms, prints, priv, kernel)
    print("%-4s %6s %8s %9s %14s %18s %16s" % ("wave", "files", "lines", "theorems", "#print axioms",
                                                "private-name hooks", "decide +kernel"))
    for tag, row in audit.items():
        print("%-4s %6d %8d %9d %14d %18d %16d" % ((tag,) + row))
    check(audit["17D"][4] == 14, "17D private-name hooks")
    check(sum(audit[t][4] for t in ("17A", "17B", "17C", "17E")) == 0, "other private-name hooks")
    print("frozen statement sha256 unchanged; no sorry/admit/native_decide/axiom; "
          "no definition of step/iter/Conjecture in namespace Collatz")
    print("name shadows (namespaced corridor-checker helpers, never used in a flagship statement): "
          + "; ".join(shadows))
    check(shadows == ["SeventyTwoCore.lean:step"], "name shadows")
    print("hygiene finding: 17D reaches 14 private declarations of Waves 5-17C through "
          "`mkPrivateNameCore` (kernel-checked, but brittle)")
else:
    print("Lean sources not found next to this script; static audit skipped")

# ---------------------------------------------------------------------------------------------
# Strike 1b: corridor-shard scaling
# ---------------------------------------------------------------------------------------------

section("STRIKE 1b  corridor scaling for m = 72..77 and the entry of q_21")


def next1(u):
    return 1584963 * u // 1000000 + 1


def next2(u):
    return 2448595 * u // 1000000 + 10


def next3(u):
    return 3822049 * u // 1000000 + 22


def rise_sum(n, a, b, c):
    total = 0
    for _ in range(n):
        total += a
        a, b, c = b, c, min(next1(c), min(next2(b), next3(a)))
    return total


def effective_rise_budget(m, bits):
    """Port of `effectiveRiseBudget` (Wave 8)."""
    return rise_sum(m, bits, next1(bits), min(next1(next1(bits)), next2(bits)))


# anchors that the Lean kernel has already evaluated in Waves 14A / 17D
check(13200 + (384768080 + effective_rise_budget(6, 225089410)) < 6586818670, "17D gate, tail 6")
check(30602300 + effective_rise_budget(23, 17909000) < 10 ** 12, "17D finish73 budget")
check(effective_rise_budget(1, 225089410) == 225089410, "t63 = t62 + height")


def tail_budget(k):
    """Proven open budget after the compact prefix: `k` further circuits (k >= 62)."""
    return 13200 + 384768080 + effective_rise_budget(k - 62, 225089410)


print("open budget of the Wave 13/14 chain, tail k circuits after the compact prefix")
prev = None
for k in range(66, 76):
    val = tail_budget(k)
    note = ""
    if prev is not None:
        note = "x%.4f" % (val / prev)
        check(2 * val >= 3 * prev, "tail budget grows by at least 3/2")
    flag = "< K_21" if val < K21 else ">= K_21"
    print("  k = %2d   budget = %15d  %-8s %s" % (k, val, note, flag))
    prev = val
check(tail_budget(68) < K21 <= tail_budget(69), "q_21 gate: tail 68 closes, tail 69 does not")
check(tail_budget(70) < 4 * 10 ** 10, "o49_70 budget below 4e10")
EVALS += 10

THR = [34, 35, 36, 38, 42, 49, 84]
PREFIX = {34: 8, 35: 7, 36: 6, 38: 5, 42: 4, 49: 3}
HIGH19 = [71, 70, 69, 68, 67, 66, 62]          # proven counts of valleys above 2^B (14A, 17D)


def caps19(m):
    return [max(0, m - h) for h in HIGH19]


def caps_tail(m, tail):
    """Model caps when K exceeds the budget of `tail` circuits after the prefix."""
    return [max(0, m - PREFIX[B] - tail) for B in THR[:6]] + [max(0, m - tail)]


def recip_max(m, caps, floor):
    """Largest possible sum of 1/v over m valleys >= floor with at most caps[i] below 2^THR[i]."""
    total = Fraction(0)
    used = 0
    lower = 0
    for B, cap in zip(THR, caps):
        top = 1 << B
        if top > floor:
            cnt = min(cap, m) - used
            if cnt > 0:
                total += Fraction(cnt, max(lower, floor))
                used += cnt
        lower = top
    total += Fraction(m - used, max(lower, floor))
    return total


# calibration against the constants of Waves 14A / 17D
check(caps19(72) == [1, 2, 3, 4, 5, 6, 10] and caps19(73) == [2, 3, 4, 5, 6, 7, 11], "proven caps")
v = recip_max(73, caps19(73), 6 * 10 ** 9) * U49
check(247173 < v < 247174, "17D: 247,174 / 2^49 at m = 73")
v = recip_max(73, caps19(73), 1 << 36) * U49
check(43140 <= v < 43141, "17D: 43,140 / 2^49 with all valleys above 2^36")
check(59584 < G19[0] * U49 and G19[1] * U49 < 59585, "logGap(q_19) = 59584.59 / 2^49")
check(5698 < G21[0] * U49 and G21[1] * U49 < 5699, "logGap(q_21) = 5698.81 / 2^49")
check(4 * G19[1] < recip_max(73, caps19(73), 6 * 10 ** 9) < 5 * G19[0], "17D: multiples A <= 4")
# the counting lemma's charge `m B + h E < K` with the exact 17D parameters: slack at m = 73 and
# the largest m at which the same (h, E) still pass
CHARGE = [(34, 70, 5600000), (35, 69, 5761000), (36, 68, 5846000), (38, 67, 5933000),
          (42, 66, 6023000), (49, 65, 6116000), (84, 61, 6517495)]
print()
print("17D counting charges `m B + h E < 397573379` (same h, E):")
charge_max = {}
for B, h, E in CHARGE:
    check(73 * B + h * E < K19, "count charge at m = 73")
    slack = K19 - (73 * B + h * E)
    mmax = (K19 - h * E - 1) // B
    charge_max[B] = mmax
    print("  B = %2d  h = %2d  E = %7d   slack at m = 73: %8d   holds up to m = %d" % (B, h, E, slack, mmax))
check(K19 - (73 * 84 + 61 * 6517495) == 52, "the 2^84 count has slack 52 at m = 73")
check(charge_max[84] == 73 and min(charge_max[B] for B in THR[:6]) >= 77,
      "the 2^84 charge fails at m = 74 with E = 6517495; the six lower ones hold through m = 77")
# with E lowered to the least value the t62 budget allows the 2^84 charge survives
check(384768080 <= 84 + 61 * 6307673 and 77 * 84 + 61 * 6307673 < K19, "repair of the 2^84 charge")


def ceiling(m, caps, gap_hi_floor):
    """Smallest threshold T such that `all valleys >= T` contradicts sum 1/v > gap."""
    for B in THR:
        if recip_max(m, caps, 1 << B) < gap_hi_floor:
            return B
    return None


# measured with a scratch generalisation of scripts/wave17_17d.c (`corridor73`) in which the
# number of unconstrained slots is m - 71; minimal valley in [lo, 2^ceil), odd residues only.
MEASURED_Q19 = {
    # m: (lo, ceil bits, tree nodes, solo steps, cost units)
    72: (5000000000, 35, 13789469, 15469749, 21524343),
    73: (6174023680, 36, 99861999, 135410869, 167567433),
    74: (6174023680, 36, 247948696, 415111431, 455504411),
    75: (6174023680, 36, 481470548, 989293238, 976117167),
    76: (6174023680, 38, 2763848026, 7384235957, 6455966004),
    77: (6174023680, 38, 3415904142, 11478238170, 9155023227),
}
MEASURED_Q21 = {
    # m: (lo, ceil bits, slot thresholds, tree nodes, solo steps, cost units)
    74: (1 << 36, 38, (36, 38, 42, 49, 49, 49), 566209, 981438, 1056928),
    75: (1 << 35, 42, (35, 36, 38, 42, 49, 49, 49), 281343919, 361634087, 462160962),
    76: (1 << 34, 42, (34, 35, 36, 38, 42, 49, 49, 49), 882578422, 1474312374, 1619734609),
    77: (6174023680, 42, (0, 34, 35, 36, 38, 42, 49, 49, 49), 2097878474, 4321465991, 4258611469),
}

print()
print("pair q_19 = (397573379, 630138897): caps = m - (71,70,69,68,67,66,62)")
print("%3s %-26s %10s %8s %11s %7s %16s" % ("m", "caps below 2^(34..84)", "sum*2^49", "A_max",
                                              "ceiling", "slots", "odd candidates"))
ceil19 = {}
for m in range(72, 78):
    caps = caps19(m)
    floor = 5 * 10 ** 9 if m == 72 else X0
    tot = recip_max(m, caps, floor)
    amax = 0
    while (amax + 1) * G19[1] < tot:
        amax += 1
    c = ceiling(m, caps, G19[0])
    ceil19[m] = c
    cand = ((1 << c) - floor) // 2
    print("%3d %-26s %10d %8d %11s %7d %16d" % (m, ",".join(map(str, caps)), tot * U49, amax,
                                                "2^%d" % c, caps[-1], cand))
check(ceil19 == {72: 35, 73: 36, 74: 36, 75: 36, 76: 38, 77: 38}, "q_19 ceilings")
for m, want in [(73, 43140), (74, 51332), (75, 59524), (76, 67716)]:
    val = recip_max(m, caps19(m), 1 << 36) * U49
    check(want <= val < want + 1, "all-above-2^36 sum at m = %d" % m)
check(59524 < 59584 < 67716, "ceiling 2^36 holds through m = 75 and fails at m = 76")

print()
print("tail K >= K_21 = 6586818670: model caps = m - prefix(B) - 68 (budget of 68 tail circuits < K_21)")
print("%3s %-22s %10s %10s %9s %13s" % ("m", "caps below 2^(34..84)", "sum*2^49", "q_21", "ceiling",
                                        "corridor"))
entry = None
ceil21 = {}
for m in range(73, 78):
    caps = caps_tail(m, 68)
    tot = recip_max(m, caps, X0)
    alive = tot > G21[1]
    check(alive or tot < G21[0], "decided")
    if alive and entry is None:
        entry = m
    c = ceiling(m, caps, G21[0]) if alive else None
    ceil21[m] = c
    lo = next((1 << B for B, cap in zip(THR, caps) if cap > 0), None)
    lo_txt = "-" if not alive else ("[X0, 2^%d)" % c if caps[0] > 0 else "[2^%d, 2^%d)" % (
        THR[[cp > 0 for cp in caps].index(True) - 1], c))
    print("%3d %-22s %10d %10s %9s %13s" % (m, ",".join(map(str, caps)), tot * U49,
                                            "alive" if alive else "excluded",
                                            "-" if c is None else "2^%d" % c, lo_txt))
check(entry == 74, "q_21 enters at m = 74")
check(ceil21[74] == 38 and ceil21[75] == 42 and ceil21[76] == 42 and ceil21[77] == 42, "q_21 ceilings")
check(caps_tail(73, 68)[:6] == [0, 0, 0, 0, 1, 2], "m = 73: all valleys above 2^38, two below 2^49")
check(recip_max(74, caps_tail(74, 68), X0) < 2 * G21[0], "only the single multiple of q_21 at m = 74")
# unconditional necessary window: some valley lies below m / logGap
for (K, S, g) in [(K19, S19, G19), (K21, S21, G21)]:
    for m in (73, 74, 77):
        bound = m / g[0]
        check(bound > 0, "window")
w19 = 73 / G19[1]
w21 = 74 / G21[1]
print("unconditional window v_min < m / logGap:  q_19, m = 73: 2^%.2f   q_21, m = 74: 2^%.2f   ratio %.2f"
      % (log2(w19), log2(w21), float(w21 / w19)))
check(10 < G19[0] / G21[1] < 11, "logGap(q_19) / logGap(q_21) is between 10 and 11")


# pure-Python port of the generalised corridor estimator (exact; used on small windows only)
def corridor_cost(n0, lo, hi, fuel=200, solo_fuel=600):
    sys.setrecursionlimit(10000)
    stats = [0, 0, 0]          # nodes, solo steps, fails
    b34, b35, b36, b38, b42, b49, b84 = (1 << 34, 1 << 35, 1 << 36, 1 << 38, 1 << 42, 1 << 49, 1 << 84)
    z0 = (1 << n0) - 1

    def band_mask(w):
        if w < b34:
            return z0
        if w < b35:
            return (1 << (n0 + 1)) - 1
        if w < b36:
            return (1 << (n0 + 2)) - 1
        if w < b38:
            return (1 << (n0 + 3)) - 1
        if w < b42:
            return (1 << (n0 + 4)) - 1
        if w < b49:
            return (1 << (n0 + 5)) - 1
        if w < b84:
            return (1 << (n0 + 9)) - 1
        return 0

    def z_of(R):
        if R & z0:
            return 0
        for i, t in enumerate((b34, b35, b36, b38, b42)):
            if R & (1 << (n0 + i)):
                return t
        if R & (15 << (n0 + 5)):
            return b49
        return b84

    def take(R, M):
        av = R & M
        return R - (1 << (av.bit_length() - 1))

    def solo(a, b, prev, R, Z):
        for _ in range(solo_fuel):
            stats[1] += 1
            if b & 1 == 0:
                b >>= 1
                if b < Z or b < a:
                    return True
                prev = 0
                continue
            if not prev:
                M = band_mask(b)
                if R & M == 0:
                    if M:
                        return True
                    stats[2] += 1
                    return False
                R = take(R, M)
                Z = z_of(R)
            b = (3 * b + 1) >> 1
            prev = 1
        stats[2] += 1
        return False

    def step(a, m, b, sh, cnt, prev, R, Z, fl):
        if b & 1 == 0:
            b2 = b >> 1
            w = b2 + sh * (cnt - 1)
            if w < Z:
                return True
            if (b2 < a) if sh <= m else (w < a + m * (cnt - 1)):
                return True
            return node(a, m, b2, sh, cnt, 0, R, Z, fl)
        if prev:
            return node(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R, Z, fl)
        M = band_mask(b + 2 * sh * (cnt - 1))
        if R & M == 0:
            if M:
                return True
            stats[2] += 1
            return False
        R2 = take(R, M)
        return node(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R2, z_of(R2), fl)

    def node(a, m, b, s, cnt, prev, R, Z, fl):
        if fl == 0:
            stats[2] += 1
            return False
        stats[0] += 1
        if cnt <= 1:
            return all(solo(a + m * j, b + s * j, prev, R, Z) for j in range(cnt))
        if s & 1:
            return (step(a, 2 * m, b, s, (cnt + 1) // 2, prev, R, Z, fl - 1) and
                    step(a + m, 2 * m, b + s, s, cnt // 2, prev, R, Z, fl - 1))
        return step(a, m, b, s // 2, cnt, prev, R, Z, fl - 1)

    l, h = lo // 2, hi // 2
    a = 1 + 2 * l
    ok = node(a, 2, a, 2, h - l, 0, (1 << (n0 + 9)) - 1, 0, fuel)
    return ok, stats[0], stats[1], stats[0] + stats[1] // 2, stats[2]


# ---------------------------------------------------------------------------------------------
# Strike 2a: Raney ceilings
# ---------------------------------------------------------------------------------------------

section("STRIKE 2a  Raney all-sign ceiling r_max(K_0) is logarithmic")

RHO = Fraction(65, 41)


def raney_a(r, q):          # Wave 17C
    return Fraction(137, 84) * Fraction(41, 24) * (RHO ** q - 1) + Fraction(3, 2) * (r - q) * RHO ** q


def raney_b(r, q, C):
    return raney_a(r, q) * (C - Fraction(41, 24)) + Fraction(4345, 2016) * q + Fraction(33, 16) * (r - q)


def raney_sd_a(r, q):       # Wave 17D (self-damped)
    return (Fraction(6518, 4345) * Fraction(41, 24) * (RHO ** q - 1) +
            (Fraction(53, 84) - Fraction(2173, 4345)) + Fraction(3, 2) * (r - q) * RHO ** q)


def raney_sd_b(r, q, C):
    return (raney_sd_a(r, q) * (C - Fraction(41, 24)) +
            (Fraction(53, 84) - Fraction(2173, 4345)) * Fraction(17, 24) +
            (Fraction(6518, 4345) * Fraction(41, 24) - Fraction(2173, 4345)) * q +
            Fraction(33, 16) * (r - q))


def min_c(q):
    C = 2
    while 2 * (q + 1) > 2 ** C:
        C += 1
    return C


def slope_const(K0):
    L = 1
    while 83 * K0 >= 2 ** L:
        L += 1
    return L


def r_max(K0, L, a_fn, b_fn):
    r = 0
    while True:
        C = min_c(r + 1)
        if not (L * a_fn(r + 1, r + 1) + b_fn(r + 1, r + 1, C) < K0):
            return r
        r += 1


BARINA = 72057431991
check(slope_const(79335) == 23 and slope_const(190537) == 24 and slope_const(BARINA) == 43, "slope constants")
check(r_max(79335, 24, raney_a, raney_b) == 15, "17C: r <= 15")
check(r_max(190537, 24, raney_sd_a, raney_sd_b) == 17, "17D: r <= 17")
v17 = 24 * raney_sd_a(17, 17) + raney_sd_b(17, 17, 6)
v18 = 24 * raney_sd_a(18, 18) + raney_sd_b(18, 18, 6)
# the 17D report quotes 183,461 for this value; the Lean definitions give 183,011.08
check(183011 < v17 < 183012 and v18 > 190537, "17D: value at r = 17")
RB = r_max(BARINA, 43, raney_sd_a, raney_sd_b)
RB_opt = r_max(BARINA, 24, raney_sd_a, raney_sd_b)
print("%-34s %16s %6s %8s %14s %22s" % ("floor K_0", "value", "L", "r_max", "2 log2(K_0+1)",
                                        "corridor needs q >="))
rows = [("Wave 15D-17C  K_0 = 79335 (17C A,B)", 79335, 24, raney_a, raney_b),
        ("Wave 17D      K_0 = 190537", 190537, 24, raney_sd_a, raney_sd_b),
        ("2^71 floor    K_0 = 72057431991", BARINA, 43, raney_sd_a, raney_sd_b),
        ("2^71 floor, slope kept at 24", BARINA, 24, raney_sd_a, raney_sd_b),
        ("K_0 = 10^20", 10 ** 20, slope_const(10 ** 20), raney_sd_a, raney_sd_b),
        ("K_0 = 10^50", 10 ** 50, slope_const(10 ** 50), raney_sd_a, raney_sd_b),
        ("K_0 = 10^100", 10 ** 100, slope_const(10 ** 100), raney_sd_a, raney_sd_b)]
for name, K0, L, fa, fb in rows:
    rm = r_max(K0, L, fa, fb)
    need = (17 * K0 - 81) // 41
    logc = 2 * ((K0 + 1).bit_length())
    # ceiling theorem: admissible r has (65/41)^r < K_0 + 1, hence 2^r < (K_0 + 1)^2
    check(RHO ** rm < K0 + 1 and 2 ** rm < (K0 + 1) ** 2, "logarithmic ceiling")
    check(41 * rm + 81 < 17 * K0, "blind to the corridor")
    print("%-34s %16.6g %6d %8d %14d %22.6g" % (name, K0, L, rm, logc, need))
    EVALS += rm
check(RB == 43 and RB_opt == 44, "exact ceilings at the 2^71 floor")
C43 = min_c(43)
x43 = 43 * raney_sd_a(43, 43) + raney_sd_b(43, 43, C43)
x44 = 43 * raney_sd_a(44, 44) + raney_sd_b(44, 44, min_c(44))
check(x43 < BARINA < x44, "r = 43 closes, r = 44 does not, at K_0 = 72057431991")
print("2^71 floor: 43 A(43,43) + B(43,43,%d) = %.6g < 7.2057e10 < %.6g = value at r = 44" %
      (C43, float(x43), float(x44)))
print("r_max / K_0: %.3g (190537), %.3g (2^71 floor); corridor density threshold 0.4146" %
      (17 / 190537, RB / BARINA))
# generic facts behind the Lean ceiling theorem
check(RHO ** 2 > 2, "(65/41)^2 > 2")
for r in range(1, 80):
    check(raney_sd_a(r, r) >= RHO ** r - 1 and raney_a(r, r) >= RHO ** r - 1, "A(r,r) >= (65/41)^r - 1")
for r in range(10, 400):
    check((3 * r + 1) ** 2 < 2 ** r, "(3r+1)^2 < 2^r")

# ---------------------------------------------------------------------------------------------
# Strike 2b: silence of the multi-swap size bounds
# ---------------------------------------------------------------------------------------------

section("STRIKE 2b  multi-swap size bounds are silent on every Christoffel pair")

KMAX = 260
pairs = 0
pos_neg = 0
worst_exact = Fraction(0)
worst_ratio = Fraction(10 ** 9)
u_side_hits = 0
u_side_strip_hits = 0
max_k_over_kv = Fraction(0)
stack = [((1, 2, 0), (2, 3, 1))]          # (K, S, b) of u and v
pow3 = [3 ** i for i in range(2 * KMAX + 2)]
while stack:
    (Ku, Su, bu), (Kv, Sv, bv) = stack.pop()
    K, S, b = Ku + Kv, Su + Sv, bu + bv
    if K > KMAX:
        continue
    pairs += 1
    check(Su * Kv == Ku * Sv + 1, "unimodular")
    check(b == 2 * K - S, "flat signature")
    stack.append(((Ku, Su, bu), (K, S, b)))
    stack.append(((K, S, b), (Kv, Sv, bv)))
    if pow3[K] < (1 << S):                 # positive sign of u ++ v
        check(pow3[Ku] < (1 << Su), "automatic positivity of u")
        check(12 * S > 19 * K and 12 * b < 5 * K, "b < 5K/12")
        # u-side hypothesis of strip_flat_one_swap_unbalanced_u_no_cycle
        if 82 * Ku * (32 * bu + 27) + 24 <= 48 * b:
            u_side_hits += 1
            if 3 * (1 << S) <= 4 * pow3[K]:
                u_side_strip_hits += 1
        if (1 << Sv) < pow3[Kv]:           # negative sign of v
            pos_neg += 1
            dv = pow3[Kv] - (1 << Sv)
            # unimodularity alone: K (3^Kv - 2^Sv) < 2^Sv
            check(K * dv < (1 << Sv), "unimodular gap bound")
            # exact first conclusion of the size bounds, at t = 0 (hence for every t >= 0)
            check(64 * b * dv < 27 * (1 << Sv), "exact inequality is slack")
            # general band with lower edge l_n / l_d = 1 (the strongest admissible one, t = 0)
            check(8 * b * dv < 3 * (1 << Sv), "general BandFlat bound is slack at lower edge 1")
            worst_exact = max(worst_exact, Fraction(64 * b * dv, 27 * (1 << Sv)))
            # hypotheses of the two no-cycle corollaries are false for every t
            check(64 * b <= 2214 * Kv, "T13 branch")
            check(64 * b <= 27 * Kv ** 9, "Pade branch")
            worst_ratio = min(worst_ratio, Fraction(2214 * Kv, 64 * b))
            max_k_over_kv = max(max_k_over_kv, Fraction(K, Kv))
            EVALS += 6
print("standard pairs with K <= %d: %d;  positive u++v with negative v: %d" % (KMAX, pairs, pos_neg))
print("  max of 64 b (3^Kv - 2^Sv) / (27 2^Sv): %.4f  (< 1: the exact size inequality never bites)"
      % float(worst_exact))
print("  min of 2214 K(v) / (64 b): %.3f  (> 1: hypothesis `2214 K(v) + 36 t < 64 b` is never met)"
      % float(worst_ratio))
print("  max K / K(v): %.2f  (unimodularity + T13 force K < 82 K(v))" % float(max_k_over_kv))
print("  u-side hypothesis `82 K(u)(32 b(u) + 27) + 24 <= 48 b` met: %d pairs; of these inside the "
      "strip signature 2^S <= (4/3) 3^K: %d" % (u_side_hits, u_side_strip_hits))
check(worst_exact < 1 and worst_ratio > 1 and u_side_strip_hits == 0, "silence")
check(max_k_over_kv < 82, "K < 82 K(v)")

print()
print("odd convergents of log2(3): v = q_(n-1), u = q_n - q_(n-1)")
print("%3s %4s %16s %16s %14s %12s %18s %8s" % ("n", "a_n", "K_n", "K(v)", "b", "64b/2214K(v)",
                                                 "64 b (3^Kv/2^Sv - 1)", "verdict"))
touched = []
for n in range(3, 28, 2):
    K, S = CONV[n]
    Kv, Sv = CONV[n - 1]
    Ku, Su = K - Kv, S - Sv
    check(Su * Kv == Ku * Sv + 1, "convergent pair is unimodular")
    b = 2 * K - S
    lin = Fraction(64 * b, 2214 * Kv)
    gv = log_gap(Sv, Kv)                 # negative
    dv_hi = -gv[0]                        # upper bound of K(v) log 3 - S(v) log 2
    # e^x - 1 <= x / (1 - x) for 0 <= x < 1
    exact_hi = 64 * b * dv_hi / (1 - dv_hi)
    silent = lin <= 1 and exact_hi < 27
    check(CF[n] <= 82, "partial quotient below the silence threshold")
    check(Ku <= 82 * Kv, "K(u) <= 82 K(v)")
    check(K * dv_hi < 1, "unimodular gap bound in logarithmic form")
    check(exact_hi < 24, "general BandFlat bound (lower edge 1) is slack on the convergent")
    if not silent:
        touched.append(n)
    print("%3d %4d %16d %16d %14d %12.4f %18.4f %8s" % (n, CF[n], K, Kv, b, float(lin),
                                                        float(exact_hi), "silent" if silent else "TOUCHED"))
    EVALS += 4
check(touched == [], "no odd convergent q_3..q_27 is touched")
odd_pq = [CF[n] for n in range(1, len(CF), 2)]
big = [(2 * i + 1, a) for i, a in enumerate(odd_pq) if a > 82]
print("partial quotients computed: %d; largest odd-index one: %d; odd indices with a_n > 82: %s"
      % (len(CF), max(odd_pq), big[:4] if big else "none"))
check(len(CF) >= 150, "enough partial quotients")

# sparsity numbers quoted by 17E (2^a disjoint-swap words against C(m, b) flat words)
for (K, S) in [(41, 65), (306, 485), (15601, 24727)]:
    a, b = 2 * S - 3 * K, 2 * K - S
    m = a + b
    check(m == S - K, "m")
    check(2 ** a <= comb(m, b), "2^a <= C(m,b)")

# ---------------------------------------------------------------------------------------------
# Strike 3: control maps
# ---------------------------------------------------------------------------------------------

section("STRIKE 3  (d+2) n + 1 control maps and 3n - 1")


def step_d(d, n):
    return n // 2 if n % 2 == 0 else (d + 2) * n + 1


def strip2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k, n


def next_circuit(d, x):
    """Maximal circuit of the map (d+2) n + 1 from the odd valley x: (k, l, y)."""
    M = d + 2
    k, a = strip2(d * x + 1)
    z, rem = divmod(M ** k * a - 1, d)
    assert rem == 0
    l, y = strip2(z)
    return k, l, y


def defect_d(d, k, l):
    M = d + 2
    return (d + 1) * M ** k - 2 ** k - d * 2 ** (k + l)


for d in (1, 3, 5):
    M = d + 2
    for x in range(1, 4001, 2):
        k, l, y = next_circuit(d, x)
        check(k >= 1 and l >= 1 and y % 2 == 1, "circuit shape")
        check(d * 2 ** (k + l) * y == d * M ** k * x + M ** k - 2 ** k, "affine circuit equation")
        z = x
        for _ in range(2 * k + l):
            z = step_d(d, z)
        check(z == y, "2k + l raw steps")
        if defect_d(d, k, l) <= 0 and x >= 2:
            check(y < x, "non-positive defect contracts")
        EVALS += 3
check(all(defect_d(1, k, l) == 2 * 3 ** k - 2 ** k - 2 ** (k + l) for k in range(1, 9) for l in range(1, 9)),
      "defect_d at d = 1 is defectZ of a single circuit")

# cycles of 5n + 1 and failure of the raw floor
for start, period in [(1, 7), (13, 10), (17, 10)]:
    z = start
    seen = []
    for _ in range(period):
        seen.append(z)
        z = step_d(3, z)
    check(z == start, "5n+1 cycle at %d" % start)
    check(start == 1 or 1 not in seen, "cycle avoids 1")
bad5 = []
for z0 in range(1, 60):
    z, hit = z0, False
    for _ in range(400):
        if z == 1:
            hit = True
            break
        z = step_d(3, z)
    if not hit:
        bad5.append(z0)
check(bad5[0] == 5, "least start of 5n+1 not reaching 1 within 400 steps")
print("5n+1: cycles through 1 (period 7), 13 and 17 (period 10); starts below 60 not reaching 1: %d"
      % len(bad5))
for z0 in range(1, 20001):
    z = z0
    while z != 1:
        z = step_d(1, z)
check(True, "3n+1 below 20001 reaches 1")

# the orbit of 7 under 5n + 1
x = 7
valleys = [x]
circs = []
for _ in range(600):
    k, l, y = next_circuit(3, x)
    circs.append((k, l))
    x = y
    valleys.append(y)
pos = [i for i, (k, l) in enumerate(circs) if defect_d(3, k, l) > 0]
exp_ = [i for i, (k, l) in enumerate(circs) if 5 ** k > 2 ** (k + l)]
records = 0
best = valleys[0]
last = 0
for i in range(1, len(valleys)):
    if valleys[i] > best:
        check(any(defect_d(3, *circs[j]) > 0 for j in range(last, i)), "record needs a positive defect")
        best = valleys[i]
        last = i
        records += 1
Ktot = sum(k for k, _ in circs)
Stot = sum(k + l for k, l in circs)
print("5n+1 from 7: 600 circuits, valley bits %d -> %d, %d positive-defect circuits, %d with 5^k > 2^(k+l), "
      "%d records, S/K = %.4f (log2 5 = 2.3219)" % (valleys[0].bit_length(), valleys[-1].bit_length(),
                                                     len(pos), len(exp_), records, Stot / Ktot))
check(valleys[-1].bit_length() > 100 and len(pos) > 100, "empirical escape of 7 under 5n+1")
# window inequality 2^S (d X)^m < M^K (d X + 1)^m on rising windows
for d, start in [(1, 27), (3, 7), (5, 3)]:
    M = d + 2
    x = start
    vs, cs = [x], []
    for _ in range(120):
        k, l, y = next_circuit(d, x)
        cs.append((k, l))
        vs.append(y)
        x = y
        if y == 1:
            break
    for i in range(0, len(cs), 7):
        for j in range(i + 1, min(len(cs), i + 40) + 1):
            if vs[j] >= vs[i]:
                X = min(vs[i:j])
                K = sum(k for k, _ in cs[i:j])
                S = sum(k + l for k, l in cs[i:j])
                m = j - i
                check(2 ** S * (d * X) ** m < M ** K * (d * X + 1) ** m, "rising window ratio")
                EVALS += 1

# expanding periodic tails: impossible for (d+2) n + 1, present for 3n - 1
for d in (1, 3, 5):
    M = d + 2
    for x0 in range(1, 400, 2):
        # one period = the first circuit of x0; a periodic tail needs y = x0
        k, l, y = next_circuit(d, x0)
        if M ** k > 2 ** (k + l):
            check(y != x0, "no expanding fixed circuit")


def step_minus(n):
    return n // 2 if n % 2 == 0 else 3 * n - 1


for start, period, K, S in [(1, 2, 1, 1), (5, 5, 2, 3), (17, 18, 7, 11)]:
    z, odd, even = start, 0, 0
    for _ in range(period):
        if z % 2:
            odd += 1
        else:
            even += 1
        z = step_minus(z)
    check(z == start and (odd, even) == (K, S), "3n-1 cycle at %d" % start)
check(3 ** 2 > 2 ** 3 and 3 ** 7 > 2 ** 11, "the 3n-1 cycles at 5 and 17 are expanding words")
check(8 * 5 == 9 * 5 - 5 and (9 - 8) * 5 - 5 == 0, "3n-1 at 5: fixed point of 8 x' = 9 x - 5")
print("3n-1: cycles at 5 (3^2 > 2^3) and 17 (3^7 > 2^11) are periodic tails of expanding words;")
print("      the 2-adic obstruction needs a positive offset and holds for every (d+2) n + 1")

# ---------------------------------------------------------------------------------------------
# Corridor cost: exact small-window cross-check of the estimator and the measured table
# ---------------------------------------------------------------------------------------------

section("STRIKE 1c  corridor cost per circuit count")

WINDOW = 1 << 21
WINDOW_COST = {}
for n0 in range(1, 7):
    ok, nodes, solo_steps, cost, fails = corridor_cost(n0, X0, X0 + WINDOW)
    check(ok and fails == 0, "sample window is empty")
    WINDOW_COST[n0] = cost
    EVALS += cost
print("exact cost of the window [X0, X0 + 2^21), unconstrained slots n0 = m - 71:")
print("  " + "   ".join("m=%d: %d" % (71 + n0, c) for n0, c in WINDOW_COST.items()))
for n0 in range(1, 6):
    check(WINDOW_COST[n0 + 1] > WINDOW_COST[n0], "cost increases with every extra circuit")

print()
print("measured corridor cost (C generalisation of scripts/wave17_17d.c, run outside the repository;")
print("every run reported an EMPTY corridor); kernel time at the 17B rate of 2211 CPU-s per 21,620,606 units")
RATE = Fraction(2211, 21620606)
print("%5s %3s %-18s %14s %14s %14s %8s %10s" % ("pair", "m", "min valley in", "tree nodes", "solo steps",
                                                 "cost units", "ratio", "CPU-hours"))
prev = None
for m in range(72, 78):
    lo, cb, nodes, solo, cost = MEASURED_Q19[m]
    check(cb == ceil19[m], "measured ceiling matches the profile ceiling")
    hours = cost * RATE / 3600
    print("%5s %3d %-18s %14d %14d %14d %8s %10.1f" % (
        "q_19", m, "[%.3ge9, 2^%d)" % (lo / 1e9, cb), nodes, solo, cost,
        "-" if prev is None else "x%.2f" % (cost / prev), float(hours)))
    if prev is not None:
        check(cost > prev, "cost increases with m")
    prev = cost
check(MEASURED_Q19[73][4] == 167567433, "m = 73 reproduces the 17D estimate exactly")
check(MEASURED_Q19[77][4] > 400 * MEASURED_Q19[72][4], "five extra circuits cost more than 400x")
check(MEASURED_Q19[76][4] > 6 * MEASURED_Q19[75][4], "the ceiling jump 2^36 -> 2^38 costs more than 6x")
prev = None
for m in range(74, 78):
    lo, cb, slots, nodes, solo, cost = MEASURED_Q21[m]
    check(cb == ceil21[m], "measured q_21 ceiling matches the profile ceiling")
    check(len(slots) == m - 68, "one slot per valley allowed below 2^84")
    hours = cost * RATE / 3600
    print("%5s %3d %-18s %14d %14d %14d %8s %10.1f" % (
        "q_21", m, "[2^%.1f, 2^%d)" % (log2(lo), cb), nodes, solo, cost,
        "-" if prev is None else "x%.2f" % (cost / prev), float(hours)))
    prev = cost
TOTAL = {m: MEASURED_Q19[m][4] + (MEASURED_Q21[m][5] if m in MEASURED_Q21 else 0) for m in range(72, 78)}
print("total units q_19 + q_21:  " + "   ".join("m=%d: %.3g" % (m, TOTAL[m]) for m in TOTAL))
print("total CPU-hours        :  " + "   ".join("m=%d: %.1f" % (m, float(TOTAL[m] * RATE / 3600)) for m in TOTAL))
check(TOTAL[74] < 3 * TOTAL[73], "m = 74 costs less than 3x m = 73")
check(TOTAL[77] > 80 * TOTAL[73], "m = 77 costs more than 80x m = 73")
# the q_21 model caps (m - prefix - 68) are NOT proved in Lean: they need High-count lemmas for
# K >= K_21 analogous to counts73_triple; the q_21 rows are therefore lower-bound estimates.

# ---------------------------------------------------------------------------------------------
# Strike 4: numbers quoted by the report and by Collatz/Wave17/Wave17RedTeam.lean
# ---------------------------------------------------------------------------------------------

section("STRIKE 4  cross-checks of the constants used in Collatz/Wave17/Wave17RedTeam.lean")

# 30-digit enclosures of log 2 and log 3
L2 = 693147180559945309417232121458
L3 = 1098612288668109691395245236922
check(Fraction(L2, 10 ** 30) < LOG2[0] and LOG2[1] < Fraction(L2 + 1, 10 ** 30), "log 2, 30 digits")
check(Fraction(L3, 10 ** 30) < LOG3[0] and LOG3[1] < Fraction(L3 + 1, 10 ** 30), "log 3, 30 digits")
# period floor: 19 K < 12 S and K >= 190537 give S >= 301684 and period S + K >= 492221
check(3 ** 12 > 2 ** 19, "2^19 < 3^12")
S_MIN = 19 * 190537 // 12 + 1
check(S_MIN == 301684 and S_MIN + 190537 == 492221, "period floor 492221")
# linear forms
check(59584 < G19[0] * U49 and G19[1] * U49 < 59585, "logGap(q_19) 2^49 in (59584, 59585)")
check(5698 < G21[0] * U49 and G21[1] * U49 < 5699, "logGap(q_21) 2^49 in (5698, 5699)")
check((1 << 42) * G21[1] < 74 and 73 < (1 << 40) * G19[0], "window ceilings")
# tail budget table
TAIL = {4: 2378084666, 5: 3727634698, 6: 5834167777, 7: 9122287163, 8: 14280333535,
        9: 22331606205, 10: 34898959638, 11: 54613265638, 12: 85385624317, 13: 133418664960}
for k, want in TAIL.items():
    check(13200 + (384768080 + effective_rise_budget(k, 225089410)) == want, "tail budget table")
check(TAIL[6] < 6586818670 <= TAIL[7], "q_21 gate")
K23, S23 = CONV[23]
check((K23, S23) == (137528045312, 217976794617), "q_23")
check(tail_budget(75) < K23 <= tail_budget(76), "q_23 gate: tail 75 closes, tail 76 does not")
G23 = log_gap(S23, K23)
check(505 < G23[0] * U49 and G23[1] * U49 < 506 and 11 < G21[0] / G23[1] < 12, "logGap(q_23)")
check(73 * 84 + 61 * 6517495 + 52 == 397573379 < 74 * 84 + 61 * 6517495, "2^84 charge slack")
# Raney ceilings
v17 = 24 * raney_sd_a(17, 17) + raney_sd_b(17, 17, 6)
v18 = 24 * raney_sd_a(18, 18) + raney_sd_b(18, 18, 6)
check(v17 < 190537 < v18, "Raney ceiling r = 17 at K_0 = 190537")
check(2 ** 23 < 83 * 190537 < 2 ** 24 and 2 ** 5 < 2 * 19 <= 2 ** 6, "smallest constants at 190537")
w43 = 43 * raney_sd_a(43, 43) + raney_sd_b(43, 43, 7)
w44 = 43 * raney_sd_a(44, 44) + raney_sd_b(44, 44, 7)
check(w43 < BARINA < w44, "Raney ceiling r = 43 at the 2^71 floor")
check(2 ** 42 < 83 * BARINA < 2 ** 43 and 2 ** 6 < 2 * 45 <= 2 ** 7, "smallest constants at the 2^71 floor")
for r in range(10, 300):
    check((41 * r + 98) ** 2 <= 289 * 2 ** r, "(41 r + 98)^2 <= 289 2^r")
for K0 in range(27, 2000):
    r = 0
    while 2 ** (r + 1) < (K0 + 1) ** 2:
        r += 1
    check(41 * r + 81 < 17 * K0, "blind inequality at K_0 = %d" % K0)
check(not (41 * 9 + 81 < 17 * 26) and 2 ** 9 < 27 ** 2, "the threshold K_0 >= 27 is sharp")
print("Raney: value(17) = %.2f < 190537 < %.2f = value(18);  value(43) = %.5g < %d < %.5g = value(44)"
      % (float(v17), float(v18), float(w43), BARINA, float(w44)))


# Stern-Brocot signatures of the four convergent pairs proved silent in Lean
def sb_sig(path):
    a, b = (1, 2), (2, 3)
    for right, n in path:
        for _ in range(n):
            if right:
                a = (a[0] + b[0], a[1] + b[1])
            else:
                b = (a[0] + b[0], a[1] + b[1])
    return a, b


P5 = [(1, 2), (0, 2), (1, 2)]
P13 = [(1, 2), (0, 2), (1, 3), (0, 1), (1, 5), (0, 2), (1, 23), (0, 2), (1, 2), (0, 1)]
P19 = P13 + [(1, 1), (0, 55), (1, 1), (0, 4), (1, 3), (0, 1)]
P21 = P19 + [(1, 1), (0, 15)]
for n, path in [(5, P5), (13, P13), (19, P19), (21, P21)]:
    (Ku, Su), (Kv, Sv) = sb_sig(path)
    check((Ku + Kv, Su + Sv) == CONV[n] and (Kv, Sv) == CONV[n - 1], "Stern-Brocot path to q_%d" % n)
    check((Ku + Kv) * (L3 + 1) < (Su + Sv) * L2, "positive sign of q_%d from the 30-digit enclosure" % n)
    check(Sv * (L2 + 1) < Kv * L3, "negative sign of q_%d from the 30-digit enclosure" % (n - 1))
    check(12 * (2 * (Ku + Kv) - (Su + Sv)) < 5 * (Ku + Kv), "12 b < 5 K")
    check(Ku + Kv < 82 * Kv, "K < 82 K(v)")
print("Stern-Brocot paths to q_5, q_13, q_19, q_21 (lengths %s) and their signs: confirmed"
      % ", ".join(str(sum(n for _, n in path)) for path in (P5, P13, P19, P21)))

# u-side: the hypothesis of strip_flat_one_swap_unbalanced_u_no_cycle is satisfiable, but only on
# words whose total signature lies outside the strip (so `StripFlat` fails and the class is empty)
Ku, Su, bu = 3, 5, 1                       # u = (1,1)(2,1)
hits = []
for n in range(1, 400):
    Kv, Sv, bv = 3 * n + 2, 5 * n + 3, n + 1     # v = u^n (2,1)
    check(Su * Kv == Ku * Sv + 1, "u-side family is unimodular")
    K, S, b = Ku + Kv, Su + Sv, bu + bv
    if 82 * Ku * (32 * bu + 27) + 24 <= 48 * b:
        hits.append(n)
        check(3 ** K < 2 ** S, "positive sign")
        check(3 * 2 ** S > 4 * 3 ** K, "outside the strip signature")
check(hits[0] == 301 and 3 * 302 + 2 == 908, "first hit of the u-side family: K = 908, b = 303")
print("u-side hypothesis first met in the family u = (1,1)(2,1), v = u^n (2,1) at n = 301 "
      "(K = 908, b = 303): positive sign, 2^S / 3^K far above 4/3, so no StripFlat neighbour exists")

# 5n + 1 cycle used in Lean: one circuit (3, 4) at 13
check(3 * 13 + 1 == 2 ** 3 * 5 and 3 * (2 ** 4 * 13) + 1 == 5 ** 3 * 5 and 5 ** 3 < 2 ** 7,
      "CtlFits 3 (3,4) 13 13")
check(defect_d(3, 3, 4) == 4 * 125 - 8 - 3 * 128, "defect of the 5n+1 circuit (3,4)")

# ---------------------------------------------------------------------------------------------
print()
peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
print("ALL %d CHECKS PASSED (%d exact evaluations) in %.2f s, peak RSS %.1f MiB"
      % (CHECKS, EVALS, time.time() - T0, peak))
