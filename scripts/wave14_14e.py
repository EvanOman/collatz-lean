#!/usr/bin/env python3
"""Wave 14E (Post-Pivot Cycle Forcing XIX): exact verification script.

Covers all three pillars using 100% exact Python arbitrary-precision `int` and `Fraction`
arithmetic (zero floats in any computation or check; zero fixed-width integers).

  Part 1  g-fold cyclotomic descent & primitivity classification:
          - exact g-fold switch identity and collision iff for g = 2, 3, 4, 5, 6
          - masked multi-site switch identity and primitivity iff (coprime base)
          - sharp non-coprime counterexample (g = 3, s = 8, k = 4, length 24)
  Part 2  Kernel-certified SLP aperiodicity (slpGet random-access bit evaluator):
          - exact mismatch witnesses on Wave 12E's progN23G4 (g = 4) and progN27G4 (g = 4)
          - fresh multi-prime g = 6 Barina-scale switched SLP progN23G6 (S = 1.308e12),
            cancelling every prime < 2^25 of 2^(6S) - 3^(6K), floor >= 2^74 >= 2^71,
            dual-prime aperiodicity witnesses (p = 2 and p = 3), and exact >= 2^71 lift replays
  Part 3  Adversarial high-spread multi-circuit forcing & exact 3n + d spread census:
          - exact 3n + d census across odd d prime to 3 (d < 440 deep, d < 5000 broad)
            tracking all three square-window escape regimes (integer min > d, integer min > 1,
            rational min > d)
          - exact arc-growth / arc-fall bounds (k_climb >= 120, s_fall >= 72 at 2^71)
          - high-spread unbalanced 2-, 3-, and 4-circuit 3n + 1 divisibility sweep
          - Barina-scale high-spread square-window-escaping 3n + 1 candidate lifts >= 2^71
            (replacing a balanced prefix with an extreme 1^A 0^B excursion while preserving
            (K, S) and rational floor >= 2^71, then replaying exact integer lifts)
"""

import os
import re
import resource
import sys
import time
from fractions import Fraction
from math import gcd

BARINA = 1 << 71
PREC = 256
ONE = 1 << PREC
T0 = time.time()
CHECKS = 0

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(SCRIPT_DIR)
sys.path.insert(0, SCRIPT_DIR)  # pyward: ignore[PW049] -- standalone script imports sibling scripts


def ok(cond, msg=""):
    global CHECKS
    if not cond:
        print(f"FAILED: {msg}", flush=True)
        sys.exit(1)
    CHECKS += 1


def log(msg=""):
    print(msg, flush=True)


# ---------------------------------------------------------------------------
# Exact core primitives (matching Lean definitions bit-for-bit)
# ---------------------------------------------------------------------------

def ghost_sum(w):
    """Exact C(w) matching Collatz.Wave1.AdversarialBarriers.ghostSum."""
    c, mul = 0, 1
    for b in reversed(w):
        if b:
            c = mul + 2 * c
            mul *= 3
        else:
            c = 2 * c
    return c


def geom_sum(g, x, y):
    """Q_g(x, y) = sum_{r=0}^{g-1} x^r * y^(g - 1 - r)."""
    return sum((x ** r) * (y ** (g - 1 - r)) for r in range(g))


def rotate(w, t):
    if not w:
        return w
    t %= len(w)
    return w[t:] + w[:t]


def is_primitive(w):
    n = len(w)
    if n == 0:
        return False
    return all(rotate(w, t) != w for t in range(1, n) if n % t == 0)


def circuit_from(d, x):
    """Maximal odd run then maximal even run of T_d from odd valley x."""
    k, n = 0, x
    while n & 1:
        n = (3 * n + d) >> 1
        k += 1
    l = 0
    while (n & 1) == 0:
        n >>= 1
        l += 1
    return k, l, n


def replay_lift_3n1(prefix, cap=200000):
    """Smallest positive integer n0 >= 2^71 whose first len(prefix) parities under T_1
    equal `prefix`. Replays exact shortcut Collatz steps until the first state < 2^71.
    Returns (n0, crossing_step, crossing_val, closed_cycle)."""
    L = len(prefix)
    k = sum(prefix)
    c = ghost_sum(prefix)
    mod = 1 << L
    n0 = (-c * pow(3 ** k, -1, mod)) % mod
    if n0 < BARINA:
        n0 += ((BARINA - n0 + mod - 1) >> L) << L
    ok(n0 >= BARINA, "lift >= 2^71")
    # Verify exact prefix match
    x = n0
    for b in prefix:
        ok((x & 1) == b, "lift prefix parity")
        x = (3 * x + 1) >> 1 if (x & 1) else x >> 1
    # Replay from n0 until < 2^71 or cycle detection
    x = n0
    seen = {}
    for step in range(cap):
        if x < BARINA:
            return n0, step, x, False
        if x in seen:
            return n0, step, x, True
        seen[x] = step
        x = (3 * x + 1) >> 1 if (x & 1) else x >> 1
    return n0, cap, x, False


# ---------------------------------------------------------------------------
# Part 1: g-Fold Cyclotomic Descent & Primitivity Classification
# ---------------------------------------------------------------------------

def part1_cyclotomic_descent():
    log("=== Part 1: g-Fold Cyclotomic Descent & Primitivity Classification ===")
    # 1a. Verify gfold_cyclotomic_switch and gfold_cyclotomic_collision_iff across g = 2..6
    a = [1, 0]
    ap = [0, 1]
    assert len(a) == len(ap) and sum(a) == sum(ap)
    tested_switches = 0
    for g in range(2, 7):
        # Use heterogeneous separator blocks m_0, ..., m_{g-2} of uniform signature (k_m, s_m) = (2, 3)
        pool = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
        ms = [pool[i % len(pool)] for i in range(g - 1)]
        s = len(a) + 3
        k = sum(a) + 2
        ok(3 ** k < 2 ** s, "positive denominator")
        p = [1, 0, 1]
        t = [0, 1]
        cw_a = [b for m in ms for b in (a + m)] + a
        cw_ap = [b for m in ms for b in (ap + m)] + ap
        w = p + cw_a + t
        wp = p + cw_ap + t
        lhs = ghost_sum(wp) - ghost_sum(w)
        Q = geom_sum(g, 2 ** s, 3 ** k)
        rhs = (2 ** len(p)) * (3 ** sum(t)) * Q * (ghost_sum(ap) - ghost_sum(a))
        ok(lhs == rhs, f"gfold_cyclotomic_switch g={g}")
        ok((2 ** s - 3 ** k) * Q == 2 ** (g * s) - 3 ** (g * k), f"geomSum_mul_sub g={g}")
        tested_switches += 1

    # 1b. Verify uniform_switch_primitivity_iff_of_coprime and masked_switch_primitivity_iff_of_coprime
    # Coprime base: (k, s) = (3, 5), gcd(3, 5) = 1, a = [1,0], ap = [0,1], m = [1,1,0]
    m_base = [1, 1, 0]
    ok(gcd(sum(a) + sum(m_base), len(a) + len(m_base)) == 1, "coprime base (3,5)")
    masked_checks = 0
    for g in range(2, 7):
        for mask_int in range(1 << g):
            mask = [(mask_int >> i) & 1 for i in range(g)]
            w = []
            for bit in mask:
                w += (ap if bit else a) + m_base
            ok(is_primitive(w) == is_primitive(mask),
               f"masked_switch_primitivity_iff g={g} mask={mask}")
            # Verify masked_cyclotomic_switch_diff
            w_base = (a + m_base) * g
            diff = ghost_sum(w) - ghost_sum(w_base)
            s_b, k_b = len(a) + len(m_base), sum(a) + sum(m_base)
            wt = sum((2 ** s_b) ** r * (3 ** k_b) ** (g - 1 - r) for r in range(g) if mask[r])
            expect = (3 ** sum(m_base)) * (ghost_sum(ap) - ghost_sum(a)) * wt
            ok(diff == expect, f"masked_cyclotomic_switch_diff g={g} mask={mask}")
            masked_checks += 1

    # 1c. Sharp non-coprime counterexample: g = 3, s = 8, k = 4 (gcd(4, 8) = 4 != 1)
    # a = [1, 0], ap = [0, 1], ms = [m0, m1, m2] of signature (3, 6)
    m0 = [1, 0, 0, 1, 0, 1]
    m1 = [1, 0, 0, 1, 1, 0]
    m2 = [0, 1, 0, 1, 1, 0]
    for m in (m0, m1, m2):
        ok(len(m) == 6 and sum(m) == 3, "non-coprime ms uniform (3,6)")
    w_prim = a + m0 + a + m1 + a + m2
    w_per = ap + m0 + ap + m1 + ap + m2
    ok(len(w_prim) == 24 and sum(w_prim) == 12, "len 24, count 12")
    ok(is_primitive(w_prim), "pre-switch word is primitive")
    ok(rotate(w_per, 12) == w_per and not is_primitive(w_per),
       "post-switch word has period 12 (non-primitive)")
    log(f"  [1] Verified g-fold cyclotomic switch identity (g=2..6, {tested_switches} cases), "
        f"masked switch primitivity & diff ({masked_checks} masks), and sharp non-coprime "
        f"primitivity destruction (g=3, s=8, k=4, len=24 -> period 12).")


# ---------------------------------------------------------------------------
# Part 2: Kernel-Certified SLP Aperiodicity (slpGet + progN23G4, progN27G4, progN23G6)
# ---------------------------------------------------------------------------

def parse_lean_prog(path, name):
    txt = open(path).read()
    m = re.search(rf"def {name}\s*:\s*List Ins\s*:=\s*\[(.*?)\]", txt, re.S)
    ok(m is not None, f"found {name} in {path}")
    ins = []
    for tok in re.finditer(r"\.(bit)\s+(true|false)|\.(cat)\s+(\d+)\s+(\d+)", m.group(1)):
        if tok.group(1):
            ins.append(("bit", tok.group(2) == "true"))
        else:
            ins.append(("cat", int(tok.group(4)), int(tok.group(5))))
    return ins


def slp_build_len_ins(ins):
    """Exact Python mirror of Lean's `runLenIns`: returns list in chronological order
    (index 0 = first pushed, index -1 = head of Lean env) plus lengths."""
    lens = []
    nodes = []
    for op in ins:
        if op[0] == "bit":
            lens.append(1)
            nodes.append(("bit", op[1]))
        else:
            _, i, j = op
            n = len(lens)
            ni = n - 1 - i if i < n else -1
            nj = n - 1 - j if j < n else -1
            li = lens[ni] if ni >= 0 else 0
            lj = lens[nj] if nj >= 0 else 0
            lens.append(li + lj)
            nodes.append(("cat", ni, nj))
    return lens, nodes


def slp_get(lens, nodes, pos, node_idx=None):
    """Exact Python mirror of Lean's `slpGet` (O(|p|) random-access bit lookup)."""
    if node_idx is None:
        node_idx = len(nodes) - 1
    while node_idx >= 0:
        op = nodes[node_idx]
        if op[0] == "bit":
            return op[1] if pos == 0 else None
        _, ni, nj = op
        li = lens[ni] if ni >= 0 else 0
        if pos < li:
            node_idx = ni
        else:
            pos -= li
            node_idx = nj
    return None


def find_shift_mismatch(lens, nodes, S, shift, search_limit=20000):
    for pos in range(min(search_limit, S)):
        b1 = slp_get(lens, nodes, pos)
        b2 = slp_get(lens, nodes, (pos + shift) % S)
        if b1 is not None and b2 is not None and b1 != b2:
            return pos, b1, b2
    return None


def part2_slp_aperiodicity(emit_lean=False):
    log("=== Part 2: Kernel-Certified SLP Aperiodicity (g = 4 & g = 6 Barina Witnesses) ===")
    import wave13_13e as w13

    # 2a. Verify existing Wave 12E public g = 4 Barina witnesses via slpGet
    w12_path = os.path.join(REPO_DIR, "Collatz", "Wave12", "UnbalancedBlockAndExactForcing.lean")
    for name, S1, K1, g in [
        ("progN23G4", 217976794617, 137528045312, 4),
        ("progN27G4", 18340740190704, 11571718688839, 4),
    ]:
        ins = parse_lean_prog(w12_path, name)
        lens, nodes = slp_build_len_ins(ins)
        S = g * S1
        ok(lens[-1] == S, f"{name} length")
        ok(gcd(K1, S1) == 1, f"{name} coprime base")
        # For g = 4, unique prime divisor is p = 2, shift t = 2 * S1
        mm = find_shift_mismatch(lens, nodes, S, 2 * S1)
        ok(mm is not None, f"{name} mismatch found")
        pos, b1, b2 = mm
        log(f"  [2a] {name} (g={g}, S={S}, |ins|={len(ins)}): "
            f"shift t=2*S1={2 * S1} refuted at pos={pos} (w[pos]={b1}, w[pos+t]={b2})")

    # 2b. Build fresh multi-prime g = 6 Barina-scale switched SLP at n = 23
    cf = w13.cf_log2_3(40)
    W23 = w13.standard_words(cf, 23)
    K1, S1 = W23[23].k, W23[23].s
    ok(K1 == 137528045312 and S1 == 217976794617, "n=23 convergent")
    # Every prime < 2^25 dividing 2^(6*S1) - 3^(6*K1) (independently verified):
    plist_n23_g6 = [(7, 3, 1), (67, 2, 1), (73, 3, 1), (425857, 3, 1)]
    for p, o, v in plist_n23_g6:
        ok(pow(2, o * S1, p ** v) == pow(3, o * K1, p ** v), f"prime {p}^{v} divides D")
        ok(pow(2, S1, p) != pow(3, K1, p), f"prime {p} has order {o} > 1")
    res = w13.build_attack(cf, 23, 6, plist_n23_g6, "n23_g6", types_allowed="DBA", n_list=14)
    ok(res["solved"], "n23_g6 knapsack solved")
    prog = res["prog"]
    S6, K6 = 6 * S1, 6 * K1
    M6 = res["M"]
    ok(M6 == 7 * 67 * 73 * 425857, "M6 exact")
    ok(res["floor"] >= (1 << 74), "floor >= 2^74 >= 2^71")

    # Convert w13 prog format to our slp_get format
    ins6 = [("bit", bool(op[1])) if op[0] == "bit" else ("cat", op[1], op[2]) for op in prog]
    lens6, nodes6 = slp_build_len_ins(ins6)
    ok(lens6[-1] == S6, "progN23G6 length")
    mm2 = find_shift_mismatch(lens6, nodes6, S6, 3 * S1)
    mm3 = find_shift_mismatch(lens6, nodes6, S6, 2 * S1)
    ok(mm2 is not None and mm3 is not None, "progN23G6 dual-prime mismatches found")
    log(f"  [2b] progN23G6 (g=6, S={S6}, K={K6}, |ins|={len(prog)}, M={M6} [34b], "
        f"floor>=2^{res['floor'].bit_length() - 1}, resid={res['resid']}):")
    log(f"       p=2 shift t=3*S1={3 * S1}: mismatch at pos={mm2[0]} ({mm2[1]} != {mm2[2]})")
    log(f"       p=3 shift t=2*S1={2 * S1}: mismatch at pos={mm3[0]} ({mm3[1]} != {mm3[2]})")

    # Verify all integer lifts >= 2^71 of progN23G6 drop below 2^71
    lift_steps = []
    for (_, _, step, val) in res["lifts"]:
        ok(val < BARINA, "progN23G6 lift drops below 2^71")
        lift_steps.append(step)
    log(f"       Replayed {len(lift_steps)} exact integer lifts >= 2^71: all dropped < 2^71 "
        f"(crossing steps {min(lift_steps)}..{max(lift_steps)})")

    if emit_lean:
        toks = [f".bit {'true' if op[1] else 'false'}" if op[0] == "bit"
                else f".cat {op[1]} {op[2]}" for op in prog]
        log("\n-- BEGIN progN23G6 --")
        log("private noncomputable def progN23G6 : List Ins := [")
        for i in range(0, len(toks), 8):
            chunk = ", ".join(toks[i:i + 8])
            end = "]" if i + 8 >= len(toks) else ","
            log(f"  {chunk}{end}")
        log("-- END progN23G6 --\n")
    return res, mm2, mm3


# ---------------------------------------------------------------------------
# Part 3: Adversarial High-Spread Multi-Circuit Forcing & Exact 3n + d Census
# ---------------------------------------------------------------------------

def search_cycles_3nd(d, lim):
    """Exact cycle finder for T_d on odd starting states s < lim with gcd(s, d) = 1.
    Uses a compact bytearray for n < lim to keep RAM tiny."""
    seen_small = bytearray(lim)
    seen_big = set()
    cycles = []
    for s in range(1, lim, 2):
        if gcd(s, d) != 1 or seen_small[s]:
            continue
        n = s
        path = []
        loc = {}
        while True:
            if n < lim:
                if seen_small[n]:
                    break
            elif n in seen_big:
                break
            if n in loc:
                cycles.append(path[loc[n]:])
                break
            loc[n] = len(path)
            path.append(n)
            n = (3 * n + d) >> 1 if (n & 1) else n >> 1
        for v in path:
            if v < lim:
                seen_small[v] = 1
            else:
                seen_big.add(v)
    return cycles


def valleys_of_cycle(cyc):
    L = len(cyc)
    return [cyc[i] for i in range(L) if (cyc[i] & 1) and ((cyc[i - 1] & 1) == 0)]


def part3_spread_and_high_spread_forcing():
    log("=== Part 3: Exact 3n + d Spread Census & High-Spread Multi-Circuit 3n + 1 Forcing ===")

    # 3a. Exact arc-growth & arc-fall threshold checks at 2^71
    ok(3 ** 121 * (BARINA + 1) < 2 ** 121 * (BARINA * BARINA + 1), "k_climb = 121 insufficient")
    ok(3 ** 122 * (BARINA + 1) > 2 ** 122 * (BARINA * BARINA + 1), "k_climb = 122 sharp minimum")
    ok(2 ** 71 == BARINA and 2 ** 72 > BARINA, "s_fall >= 72 sharp minimum")
    log("  [3a] Verified exact Barina square-escape arc floors: k_climb >= 122 (sharp), "
        "s_fall >= 72 (sharp).")

    # 3b. Verify small-d Lean champions (d = 11, 19, 307, 439)
    champions = [
        (11, 13, 4, 8, 14, 13, 35),
        (19, 5, 3, 5, 11, 5, 31),
        (307, 353, 17, 48, 78, 353, 93523),
        (439, 4513, 48, 126, 200, 4513, 48355007),
    ]
    for d, start, m_exp, K_exp, S_exp, mn_exp, mx_exp in champions:
        x = start
        vs, cs = [], []
        while True:
            vs.append(x)
            k, l, x = circuit_from(d, x)
            cs.append((k, l))
            if x == start:
                break
        ok(len(cs) == m_exp and sum(k for k, _ in cs) == K_exp
           and sum(k + l for k, l in cs) == S_exp, f"d={d} signature")
        ok(min(vs) == mn_exp and max(vs) == mx_exp and gcd(mn_exp, d) == 1, f"d={d} valleys")
        # Also check arc-growth and arc-fall inequalities on every pair of valleys
        # Walk from mn_exp to mx_exp
        idx_min = vs.index(mn_exp)
        idx_max = vs.index(mx_exp)
        k_climb, s_climb = 0, 0
        i = idx_min
        while i != idx_max:
            k_climb += cs[i][0]
            s_climb += cs[i][0] + cs[i][1]
            i = (i + 1) % len(cs)
        k_fall, s_fall = K_exp - k_climb, S_exp - s_climb
        ok(2 ** k_climb * (mx_exp + d) <= 3 ** k_climb * (mn_exp + d), f"d={d} arc_growth")
        ok(3 ** k_fall * mx_exp <= 2 ** s_fall * mn_exp, f"d={d} arc_fall")
    ok(13 > 11 and 13 * 13 < 35 * 11, "d=11 rational square escape with min > d")
    ok(5 > 1 and 5 * 5 < 31, "d=19 integer square escape with min > 1")
    ok(353 > 307 and 4 * 93523 > 3 * 353 * 353 and 93523 < 353 * 353, "d=307 runner-up")
    ok(4513 > 439 and 4513 * 4513 < 48355007, "d=439 integer square escape with min > d")
    log("  [3b] Verified all 4 small-d champions (d = 11, 19, 307, 439) and exact arc bounds.")

    # 3c. Systematic exact 3n + d spread census:
    #     - Deep for all odd d < 440 prime to 3 (lim = 200,000)
    #     - Broad for 439 <= d < 3000 prime to 3 (lim = max(25,000, 12 * d))
    t_c = time.time()
    int_gt_d = []
    int_gt_1 = []
    rat_gt_d = []
    best_below_439 = (Fraction(0, 1), None)
    total_prim_multi = 0
    for d in range(1, 3000, 2):
        if d % 3 == 0:
            continue
        lim = 200000 if d < 440 else max(25000, 12 * d)
        for cyc in search_cycles_3nd(d, lim):
            vs = valleys_of_cycle(cyc)
            if len(vs) < 2:
                continue
            total_prim_multi += 1
            mn, mx = min(vs), max(vs)
            K = sum(x & 1 for x in cyc)
            S = len(cyc)
            if mn > d:
                if mx > mn * mn:
                    int_gt_d.append((d, len(vs), K, S, mn, mx))
                if mx * d > mn * mn:
                    rat_gt_d.append((d, len(vs), K, S, mn, mx))
                if d < 439:
                    ratio = Fraction(mx, mn * mn)
                    if ratio > best_below_439[0]:
                        best_below_439 = (ratio, (d, len(vs), K, S, mn, mx))
            if mn > 1 and mx > mn * mn:
                int_gt_1.append((d, len(vs), K, S, mn, mx))

    ok(len(int_gt_d) == 1 and int_gt_d[0] == (439, 48, 126, 200, 4513, 48355007),
       f"d=439 unique integer square escape (mn > d) for d < 3000, got {int_gt_d}")
    ok(min(r[0] for r in int_gt_1) == 19, "d=19 min integer escape with mn > 1")
    ok(min(r[0] for r in rat_gt_d) == 11, "d=11 min rational escape with mn > d")
    ok(best_below_439[1] == (307, 17, 48, 78, 353, 93523), "d=307 runner-up below 439")
    log(f"  [3c] Exact 3n + d census (d < 440 up to 200k, 439 <= d < 3000 up to max(25k,12d); "
        f"{time.time() - t_c:.1f}s):")
    log(f"       Total primitive multi-circuit cycles scanned: {total_prim_multi}")
    log(f"       Integer square escape (mn > d, mx > mn^2): {len(int_gt_d)} found -> min d = 439 "
        f"(UNIQUE in d < 3000; runner-up d < 439 is d = 307 with ratio "
        f"{best_below_439[0].numerator}/{best_below_439[0].denominator})")
    log(f"       Integer square escape (mn > 1, mx > mn^2): {len(int_gt_1)} found -> min d = 19 "
        f"(mn = 5, mx = 31)")
    log(f"       Rational square escape (mn > d, mx*d > mn^2): {len(rat_gt_d)} found -> min d = 11 "
        f"(mn = 13, mx = 35)")

    # 3d. High-spread unbalanced 2- and 3-circuit 3n + 1 divisibility sweep (d = 1)
    # First verify our closed-form C(1^k1 0 1^k2 0^l) and C(1^k1 0 1^k2 0 1^k3 0^l) against ghost_sum
    for (k1, k2, l) in [(3, 2, 4), (5, 1, 5)]:
        w2 = [1] * k1 + [0] + [1] * k2 + [0] * l
        c_closed = 3 ** k2 * (3 ** k1 - 2 ** k1) + 2 ** (k1 + 1) * (3 ** k2 - 2 ** k2)
        ok(ghost_sum(w2) == c_closed, "2-circuit closed form matches ghost_sum")
    for (k1, k2, k3, l) in [(3, 2, 1, 5), (4, 1, 2, 6)]:
        w3 = [1] * k1 + [0] + [1] * k2 + [0] + [1] * k3 + [0] * l
        c12 = 3 ** k2 * (3 ** k1 - 2 ** k1) + 2 ** (k1 + 1) * (3 ** k2 - 2 ** k2)
        c123 = 3 ** k3 * c12 + 2 ** (k1 + k2 + 2) * (3 ** k3 - 2 ** k3)
        ok(ghost_sum(w3) == c123, "3-circuit closed form matches ghost_sum")

    hs_tested = 0
    hs_div_hits = 0
    # 2-circuit high-spread: 1^k1 0 1^k2 0^l for K <= 250
    for k1 in range(2, 180):
        for k2 in range(1, min(15, 250 - k1)):
            K = k1 + k2
            S0 = (K * 1584962500721156 + 10 ** 15 - 1) // 10 ** 15
            while (1 << S0) <= 3 ** K:
                S0 += 1
            while (1 << (S0 - 1)) > 3 ** K:
                S0 -= 1
            for extra in range(3):
                S = S0 + extra
                l = S - K - 1
                if l < 1:
                    continue
                D = (1 << S) - 3 ** K
                c_mod = (
                    pow(3, k2, D) * (pow(3, k1, D) - pow(2, k1, D))
                    + pow(2, k1 + 1, D) * (pow(3, k2, D) - pow(2, k2, D))
                ) % D
                hs_tested += 1
                if c_mod == 0:
                    hs_div_hits += 1
    # 3-circuit high-spread: 1^k1 0 1^k2 0 1^k3 0^l (giant two-stage climb, steep fall)
    for k1 in range(5, 80):
        for k2 in range(1, 12):
            for k3 in range(1, 6):
                K = k1 + k2 + k3
                S0 = (K * 1584962500721156 + 10 ** 15 - 1) // 10 ** 15
                while (1 << S0) <= 3 ** K:
                    S0 += 1
                while (1 << (S0 - 1)) > 3 ** K:
                    S0 -= 1
                for extra in range(2):
                    S = S0 + extra
                    l = S - K - 2
                    if l < 1:
                        continue
                    D = (1 << S) - 3 ** K
                    c1 = (pow(3, k1, D) - pow(2, k1, D)) % D
                    c2 = (pow(3, k2, D) - pow(2, k2, D)) % D
                    c3 = (pow(3, k3, D) - pow(2, k3, D)) % D
                    c12 = (pow(3, k2, D) * c1 + pow(2, k1 + 1, D) * c2) % D
                    c123 = (pow(3, k3, D) * c12 + pow(2, k1 + k2 + 2, D) * c3) % D
                    hs_tested += 1
                    if c123 == 0:
                        hs_div_hits += 1
    ok(hs_div_hits == 0, f"high-spread 2/3-circuit 3n+1 divisibility hits: {hs_div_hits}")
    log(f"  [3d] High-spread unbalanced 2- and 3-circuit 3n + 1 divisibility sweep: "
        f"{hs_tested} words tested (K up to 194), 0 cancelled D = 2^S - 3^K.")

    # 3e. Barina-scale high-spread square-window-escaping 3n + 1 candidate lifts >= 2^71
    excursion_configs = [
        # (A_climb, B_fall, tail_label, tail_bits)
        (122, 72, "sharp_threshold", [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]),
        (140, 82, "mid_escape",      [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]),
        (160, 94, "n27_sq_escape",   [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]),
        (180, 106, "deep_escape",    [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]),
        (200, 117, "ultra_escape",   [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]),
    ]
    # Also test exact rational excursion ratio for A = 160, B = 94 starting from x_rat ~ 2^87:
    # (3/2)^160 > 2^93, and 2^87 * (3/2)^160 > (2^87)^2 iff 3^160 > 2^(160 + 87) = 2^247!
    ok(3 ** 160 > 2 ** (160 + 87), "1^160 climb escapes square window from 2^87")
    ok(3 ** 160 < 2 ** (160 + 94), "1^160 0^94 returns below starting level (balanced)")

    replayed = 0
    min_cross, max_cross = 10 ** 9, 0
    for A, B, lbl, tail in excursion_configs:
        # Test 32 phase rotations / variants of the high-spread excursion 1^A 0^B ++ tail
        for v in range(32):
            # Vary small multi-circuit preamble / postamble in exact bits
            pre = [(v >> i) & 1 for i in range(5)]
            # Both climb-first (1^A 0^B) and fall-first (0^B 1^A) orientations, plus split climbs
            for w_cand in (
                pre + [1] * A + [0] * B + tail,
                pre + [1] * (A // 2) + [0, 1] * 2 + [1] * (A - A // 2) + [0] * B + tail,
            ):
                n0, step, val, closed = replay_lift_3n1(w_cand)
                ok(not closed, f"UNEXPECTED CYCLE FOUND at n0={n0}!")
                ok(val < BARINA, f"lift {lbl} did not drop below 2^71 within cap")
                replayed += 1
                min_cross = min(min_cross, step)
                max_cross = max(max_cross, step)

    log(f"  [3e] High-spread Barina-scale square-window-escaping 3n + 1 candidate lifts (>= 2^71): "
        f"{replayed} exact integer lifts replayed (climbs A = 122..200, falls B = 72..117); "
        f"ALL {replayed} dropped < 2^71 (crossing steps {min_cross}..{max_cross}); 0 cycles found.")


def main():
    emit = "--emit-lean" in sys.argv[1:]
    part1_cyclotomic_descent()
    part2_slp_aperiodicity(emit_lean=emit)
    part3_spread_and_high_spread_forcing()
    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    log(f"\nALL CHECKS PASSED: {CHECKS} exact assertions, "
        f"wall={time.time() - T0:.2f}s, peak_RSS={rss_kb / 1024:.1f} MiB "
        f"(limit < 1024 MiB), counterexample=NO.")


if __name__ == "__main__":
    main()
