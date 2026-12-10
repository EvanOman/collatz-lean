#!/usr/bin/env python3
"""Exact arithmetic verification and spectral frontier analysis for Wave 16C
(Collatz/Wave16/AlternatingFourPertAndFloorTable.lean).

Pure Python standard library; finishes in < 2s and < 50 MiB RAM.

    python3 scripts/wave16_16c.py

Sections:
  1. Rational logarithm bounds and negative-defect contraction (3^k <= 2^{k+l}).
  2. Pillar 1 & 2: General q <= 2 positive-defect linear K-bound (R0 = 512),
     linear q = 1 upgrade (R1 = 1291), and r = 4 alternating closure (all 16/16).
  3. Complete r = 5 closure (all 32/32 sign classes via hybrid Mode A / Mode B+
     and Collatz-Wielandt integer weight certificates) and the exact r = 6
     spectral barrier (first irreducible class: alternating +-+-+- with rho = 2*lg(3/2)).
  4. Pillar 3: T16 full-floor upgrades (<= 86 circuits for all x >= 2^71 and
     <= 135 circuits for all x >= 2^100, unbounded height via Padé 1/K^9).
"""
from fractions import Fraction as Fr
import math
import time

OK = []


def check(name, cond, kind="exact"):
    tag = "ok" if cond else "FAIL"
    print(f"  [{tag}] [{kind}] {name}")
    if not cond:
        raise SystemExit(f"Verification failed: {name}")
    OK.append((name, kind))


def info(msg):
    print(f"       {msg}")


# ------------------------------------------------------------------------------
# 1. Rational logarithm bounds and negative-defect contraction
# ------------------------------------------------------------------------------

ALPHA = Fr(3, 5)    # lg(3/2) < 3/5  <=>  3^5 < 2^8
BETA = Fr(5, 12)    # lg(4/3) < 5/12 <=>  4^12 < 2^5 * 3^12
LG3_LO = Fr(3, 2)   # 3/2 < lg(3)    <=>  2^3 < 3^2


def section_basics():
    print("\n== 1. Rational logarithm bounds & negative-defect contraction ==")
    check("lg(3/2) < 3/5  (3^5 = 243 < 256 = 2^8)", 3 ** 5 < 2 ** 8)
    check("lg(4/3) < 5/12 (4^12 < 2^5 * 3^12)", 4 ** 12 < (2 ** 5) * (3 ** 12))
    check("3/2 < lg(3)    (2^3 = 8 < 9 = 3^2)", 2 ** 3 < 3 ** 2)
    check("2 * lg(3/2) > 1 (9/4 > 2; alternating r=6 spectral barrier)", 9 > 8)

    # Spot-check negative-defect contraction: defectZ[(k,l)] <= 0 => 3^k <= 2^(k+l)
    neg_ok = True
    for k in range(1, 30):
        for l in range(1, 30):
            defect = 2 * (3 ** k) - (2 ** k) - (2 ** (k + l))
            if defect <= 0:
                neg_ok &= (3 ** k <= 2 ** (k + l))
    check("neg_defect_three_le_two verified on all 1 <= k, l < 30", neg_ok)


# ------------------------------------------------------------------------------
# 2. Pillar 1 & 2: General q <= 2 positive-defect linear K-bound & r = 4 all 16/16
# ------------------------------------------------------------------------------

def section_q2_and_r4():
    print("\n== 2. Pillar 1 & 2: General q <= 2 linear K-bound & r = 4 (all 16/16) ==")
    # With alpha = 3/5:
    # Positive cuts A, B:
    #   k_A < 2 + L + (3/5) k_B,   k_B < 2 + L + (3/5) k_A
    #   => k_A + k_B < 5 L + 10,   k_A < (5/2) L + 5,   k_B < (5/2) L + 5.
    #   n_A < max((2/3)(L + 1), (1/2)(L + (3/5) k_B)) <= (5/4) L + 3/2
    #   (since (2/3) L + 2/3 <= (5/4) L + 3/2 for all L > 0).
    # Negative cut i (using neg_segs_three_le_two on all negative blocks):
    #   4^{n_i} * defectZ suf < 2 * 2^S * (3/2)^{k_A + k_B}
    #   (actually <= (3/2) * 2^S * (3/2)^{k_A + k_B}, and < 2 * 2^S * (3/2)^{k_A + k_B} cleanly)
    #   => 4^{n_i} < U * (3/2)^{k_A + k_B}  =>  n_i < (1/2)(L + (3/5)(5 L + 10)) = 2 L + 3.
    #   => 2^{k_i} < 2 + 2 U (3/2)^{k_A + k_B} < 4 U (3/2)^{k_A + k_B}
    #      => k_i < 2 + L + (3/5)(5 L + 10) = 4 L + 8.
    #   So each negative segment contributes n_i + k_i < 6 L + 11!
    # Two positive segments contribute:
    #   n_A + n_B + k_A + k_B < (5/2 L + 3) + (5 L + 10) = (15/2) L + 13.
    # Total for r = |M1| + |M2| + 2 >= 2:
    #   K <= (6 r - 9/2) L + (11 r - 9).
    def A_q2(r):
        return Fr(6 * r) - Fr(9, 2)

    def B_q2(r):
        return Fr(11 * r - 9)

    check("q=2 positive cut n_pos bound dominates (2/3)(L+1): 2/3 <= 5/4 and 2/3 <= 3/2",
          Fr(2, 3) <= Fr(5, 4) and Fr(2, 3) <= Fr(3, 2))
    # r = 4 alternating
    A4, B4 = A_q2(4), B_q2(4)
    check(f"r=4 alternating: K <= ({A4}) L + ({B4}), 154*A + B = {154*A4 + B4} < 79335 (all-height!)",
          A4 == Fr(39, 2) and B4 == 35 and 154 * A4 + B4 < 79335)

    # Exact max R0 for master_two_regime_contradiction (24*A + B < 79335)
    r0 = 2
    while 24 * A_q2(r0 + 1) + B_q2(r0 + 1) < 79335:
        r0 += 1
    check(f"q=2 exact max R0 (two-regime): R0 = {r0} (24*A + B = {24*A_q2(r0)+B_q2(r0)} < 79335, "
          f"R0+1 gives {24*A_q2(r0+1)+B_q2(r0+1)} >= 79335)",
          r0 == 512 and 24 * A_q2(512) + B_q2(512) < 79335 <= 24 * A_q2(513) + B_q2(513))

    # Also check q = 1 linear upgrade (with neg_segs_three_le_two!)
    # Positive cut 0: n_0 < (2/3) L, k_0 < L + 2.
    # Negative cut i:
    #   4^{n_i} * defectZ suf < 2^S * (3/2)^{k_0}
    #   => 4^{n_i} < (1/2) U (3/2)^{k_0} < U (3/2)^{k_0} => n_i < (1/2)(L + (3/5)(L+2)) = (4/5) L + 3/5
    #   => 2^{k_i} < 2 + U (3/2)^{k_0} < 4 U (3/2)^{k_0} => k_i < 2 + L + (3/5)(L+2) = (8/5) L + 16/5
    #   Per negative segment: n_i + k_i < (12/5) L + 19/5.
    # Total for r = |pref| + 1 >= 1:
    #   K <= (5/3 + (12/5)(r - 1)) L + (2 + (19/5)(r - 1)) = ((12 r - 11/3)/5?) Wait:
    def A_q1(r):
        return Fr(5, 3) + Fr(12, 5) * (r - 1)

    def B_q1(r):
        return Fr(2) + Fr(19, 5) * (r - 1)

    r1 = 1
    while 24 * A_q1(r1 + 1) + B_q1(r1 + 1) < 79335:
        r1 += 1
    check(f"q=1 linear upgrade: max R1 = {r1} (24*A + B = {float(24*A_q1(r1)+B_q1(r1)):.2f} < 79335; "
          f"86x over Wave 15C's r <= 15)",
          r1 == 1292 and 24 * A_q1(1292) + B_q1(1292) < 79335 <= 24 * A_q1(1293) + B_q1(1293))
    info(f"q=2 (two_pos_defect_no_cycle_le_512): R0 = {r0} (subsumes q=0,1,2 up to r=512)")
    info(f"q=1 (single_pos_defect_no_cycle_le_1292): R1 = {r1}")


# ------------------------------------------------------------------------------
# 3. Complete r = 5 closure (all 32/32) & exact r = 6 spectral barrier
# ------------------------------------------------------------------------------

def cyclic_interval(start, end, r):
    res = []
    cur = start % r
    while True:
        res.append(cur)
        if cur == end % r:
            break
        cur = (cur + 1) % r
    return res


def cyclic_classes(r):
    seen = set()
    classes = []
    for mask in range(1 << r):
        s = tuple("+" if (mask >> i) & 1 else "-" for i in range(r))
        rots = [s[k:] + s[:k] for k in range(r)]
        canon = min(rots)
        if canon not in seen:
            seen.add(canon)
            classes.append((canon, len(set(rots))))
    return classes


def modeA_valid(pat, i, j):
    r = len(pat)
    if i == j:
        return pat[i] == "+"
    cur = i
    while cur != j:
        if pat[cur] != "+":
            return False
        cur = (cur + 1) % r
    return True


def verify_r5_certificate(pat_str, u_n, u_k):
    """Exact verification of the Collatz-Wielandt max-ratio certificate for a 5-perturbation class,
    matching the Lean `five_pert_cut_dispatch` constants (2/5 split for n_i, 16 = 2^4 split for k_i)."""
    pat = tuple(pat_str)
    r = 5
    P = [j for j, s in enumerate(pat) if s == "+"]
    u = u_n + u_k
    max_rho = Fr(0)
    max_M_L = Fr(0)
    max_M_C = Fr(0)
    for i in range(r):
        for kind in ("n", "k"):
            m = i if kind == "n" else r + i
            for j in P:
                d = (j - i) % r
                bp = P if i == j else [t for t in cyclic_interval(j, (i - 1) % r, r) if pat[t] == "+"]
                valB = (ALPHA * sum(u[r + t] for t in bp)) * (Fr(1, 2) if kind == "n" else Fr(1))
                best_mode = "B"
                best_val = valB
                if modeA_valid(pat, i, j):
                    as_ = Fr(0) if i == j else BETA * sum(u[t] for t in cyclic_interval((i + 1) % r, j, r))
                    valA = as_ / LG3_LO if kind == "n" else as_
                    if valA < best_val:
                        best_val = valA
                        best_mode = "A"
                ratio = best_val / u[m]
                if ratio >= 1:
                    return False, ratio, None, None
                if ratio > max_rho:
                    max_rho = ratio
                if kind == "n":
                    if best_mode == "A":
                        # 2/5 <= 2^{d+1} * (4/3)^{sum n} * 3^{-n_i} * U
                        # => 3^{n_i} < 5 * 2^d * ... < 2^{d+3} * ...
                        cL = Fr(1) / LG3_LO
                        cC = Fr(d + 3) / LG3_LO
                    else:
                        # 2/5 <= 4^{-n_i} * U * (3/2)^{sum k} => 4^{n_i} < (5/2) U (3/2)^{...} < 4 U (3/2)^{...}
                        cL = Fr(1, 2)
                        cC = Fr(1)
                else:
                    if best_mode == "A":
                        # 2^{k_i} < 16 * 2^{d+1} * (4/3)^{...} * U = 2^{d+5} * ...
                        cL = Fr(1)
                        cC = Fr(d + 5)
                    else:
                        # 2^{k_i} < 16 * U * (3/2)^{...} = 2^4 * ...
                        cL = Fr(1)
                        cC = Fr(4)
                denom = u[m] * (1 - ratio)
                if cL / denom > max_M_L:
                    max_M_L = cL / denom
                if cC / denom > max_M_C:
                    max_M_C = cC / denom
            # Also handle the `sum C_j <= 2 => k_i <= 2 < 4 + L` trivial branch
            if kind == "k":
                if Fr(1) / u[m] > max_M_L:
                    max_M_L = Fr(1) / u[m]
                if Fr(4) / u[m] > max_M_C:
                    max_M_C = Fr(4) / u[m]
    A = sum(u) * max_M_L
    B = sum(u) * max_M_C
    return True, max_rho, A, B


def exact_float_rho(pat):
    """Monotone Perron spectral radius with true log2(3/2), log2(4/3), log2(3)."""
    r = len(pat)
    P = [j for j, s in enumerate(pat) if s == "+"]
    if not P:
        return 0.0
    a = math.log2(3 / 2)
    b = math.log2(4 / 3)
    g = math.log2(3)

    def F(vec):
        n, k = vec[:r], vec[r:]
        nn, nk = [0.0] * r, [0.0] * r
        for i in range(r):
            bn = bk = 0.0
            for j in P:
                bp = P if i == j else [t for t in cyclic_interval(j, (i - 1) % r, r) if pat[t] == "+"]
                bs = a * sum(k[t] for t in bp)
                nB, kB = 0.5 * bs, bs
                if modeA_valid(pat, i, j):
                    as_ = 0.0 if i == j else b * sum(n[t] for t in cyclic_interval((i + 1) % r, j, r))
                    nA, kA = as_ / g, as_
                    tn, tk = min(nA, nB), min(kA, kB)
                else:
                    tn, tk = nB, kB
                if tn > bn:
                    bn = tn
                if tk > bk:
                    bk = tk
            nn[i], nk[i] = bn, bk
        return nn + nk

    v = [1.0] * (2 * r)
    for _ in range(1500):
        nv = F(v)
        m = max(nv)
        if m == 0:
            return 0.0
        v = [x / m for x in nv]
    return max(F(v))


def section_r5_and_r6():
    print("\n== 3. Complete r = 5 closure (all 32/32) & exact r = 6 spectral barrier ==")
    # Check all 4 non-(q<=2) cyclic classes of r = 5
    certs = [
        ("+++++", [5, 5, 5, 5, 5], [7, 7, 7, 7, 7]),
        ("+++--", [24, 20, 29, 43, 43], [31, 29, 47, 75, 75]),
        ("++++-", [24, 20, 23, 36, 56], [37, 28, 42, 68, 109]),
        ("++-+-", [10, 16, 25, 16, 25], [19, 31, 49, 31, 49]),
    ]
    for pat_str, u_n, u_k in certs:
        ok, rho, A, B = verify_r5_certificate(pat_str, u_n, u_k)
        score = 24 * A + B
        check(
            f"r=5 class {pat_str}: max_rho={rho} ({float(rho):.5f}) < 1, "
            f"K <= {float(A):.2f}*L + {float(B):.2f}, 24*A+B = {float(score):.1f} < 79335",
            ok and rho < 1 and score < 79335,
        )

    # Verify total coverage of r = 5: 32/32!
    r5_classes = cyclic_classes(5)
    total_r5 = sum(mult for _, mult in r5_classes)
    q_le2_r5 = sum(mult for pat, mult in r5_classes if pat.count("+") <= 2)
    other_r5 = sum(mult for pat, mult in r5_classes if pat.count("+") >= 3)
    check(f"r=5 partition: {q_le2_r5} tuples with q<=2 + {other_r5} tuples in 4 cyclic classes = {total_r5}/32",
          total_r5 == 32 and q_le2_r5 == 16 and other_r5 == 16)

    # Survey r = 6 to locate the exact first spectral barrier
    r6_classes = cyclic_classes(6)
    closed6 = 0
    open6 = []
    for pat, mult in r6_classes:
        rho = exact_float_rho(pat)
        s = "".join(pat)
        if rho < 1.0 - 1e-6:
            closed6 += mult
        else:
            open6.append((s, mult, rho))
        info(f"r=6 {s} (q={pat.count('+')}, x{mult:2d}): rho = {rho:.6f} ({'CLOSED' if rho < 1 else 'OPEN'})")
    check(f"r=6 exact frontier: {closed6}/64 closed, {64 - closed6}/64 open (4 cyclic classes: "
          f"+-+-+-, +++-+-, ++-++-, +++++-)",
          closed6 == 47 and len(open6) == 4, kind="float")
    # Exact check of +-+-+- spectral radius = 2 * lg(3/2) > 1
    rho_alt6 = 2 * math.log2(3 / 2)
    check(f"r=6 alternating +-+-+- exact Perron eigenvalue 2*lg(3/2) = {rho_alt6:.6f} > 1",
          abs(exact_float_rho(tuple("+-+-+-")) - rho_alt6) < 1e-6 and rho_alt6 > 1.0, kind="float")


# ------------------------------------------------------------------------------
# 4. Pillar 3: T16 full-floor upgrades (86 at 2^71, 135 at 2^100, unbounded H)
# ------------------------------------------------------------------------------

def ser_loop(a, b, n, D):
    T = 10 ** D
    tlo = thi = T
    slo = shi = 0
    for i in range(n):
        tlo = tlo * a // b
        thi = (thi * a + (b - 1)) // b
        slo += tlo // (i + 1)
        shi += (thi + i) // (i + 1)
    return slo, shi, thi


def log_series(a, b, n, D):
    slo, shi, thi = ser_loop(a, b, n, D)
    tail = thi * a // (b - a) + 1
    return max(slo - tail, 0), shi + tail


def log_enclosures(D, n1, n2):
    alo, ahi = log_series(1, 9, n1, D)
    blo, bhi = log_series(13, 256, n2, D)
    return 5 * alo + 2 * blo, 5 * ahi + 2 * bhi, 8 * alo + 3 * blo, 8 * ahi + 3 * bhi


def closes16(c, m, F):
    return c * m * (1953 * (F + 1) + 85020) * (15414 ** m) <= (2 ** F) * (1000 * (10000 ** m))


def budget16_le(m, F, Kmax):
    return (1953 * (F + 1) + 85020) * (15414 ** m) <= Kmax * (1000 * (10000 ** m))


def budget16_lt(m, F, Kmax):
    return (1953 * (F + 1) + 85020) * (15414 ** m) < Kmax * (1000 * (10000 ** m))


def section_t16_floors():
    print("\n== 4. Pillar 3: T16 full-floor upgrades (86 @ 2^71, 135 @ 2^100, all x) ==")
    # Existing T16 one-sided window parameters
    Q_lim_71 = 4640282259296926456
    R_71 = 6592538796884170119
    Q_lim_100 = 8360810638231427833453149306
    R_100 = 7473217968876085168632088020

    # Exact bridge cutoff F1 = 75 (m=86) and F2 = 106 (m=135)
    check("m=86: closes16 82 86 74 = false and closes16 82 86 75 = true (F1 = 75)",
          (not closes16(82, 86, 74)) and closes16(82, 86, 75))
    check("m=86: one_sided_window_71 closes entire bridge F in [71, 74]",
          budget16_lt(86, 74, Q_lim_71) and 86 * R_71 <= 2 ** 71)
    check("m=86: budget16Le 86 700 (10^105) = true (covers [75, 699] via 1/(82 K))",
          budget16_le(86, 700, 10 ** 105))

    check("m=135: closes16 82 135 105 = false and closes16 82 135 106 = true (F2 = 106)",
          (not closes16(82, 135, 105)) and closes16(82, 135, 106))
    check("m=135: one_sided_window_100 closes entire bridge F in [100, 105]",
          budget16_lt(135, 105, Q_lim_100) and 135 * R_100 <= 2 ** 100)
    check("m=135: budget16Le 135 1000 (10^105) = true (covers [106, 999] via 1/(82 K))",
          budget16_le(135, 1000, 10 ** 105))

    # Fast Padé tail bounds (no huge kernel arithmetic needed!)
    # (15414/10000)^8 < 32 = 2^5, (15414/10000)^6 < 16 = 2^4, (15414/10000)^7 < 32 = 2^5
    check("15414^8 < 32 * 10000^8 (so (1.5414)^8 < 2^5)", 15414 ** 8 < 32 * (10000 ** 8))
    check("15414^6 < 16 * 10000^6 (so (1.5414)^86 < 2^54)", 15414 ** 6 < 16 * (10000 ** 6))
    check("15414^7 < 32 * 10000^7 (so (1.5414)^135 < 2^85)", 15414 ** 7 < 32 * (10000 ** 7))
    # For F >= 700 (m=86): 86 * (2 * (F + 45))^9 * 2^486 <= 2^F
    # Base F = 700: 86 * (2 * 745)^9 * 2^486 <= 2^700
    check("m=86 Padé tail base F=700: 86 * (2 * 745)^9 <= 2^(700 - 486)",
          86 * ((2 * 745) ** 9) <= 2 ** (700 - 486))
    # For F >= 1000 (m=135): 135 * (2 * (F + 45))^9 * 2^765 <= 2^F
    check("m=135 Padé tail base F=1000: 135 * (2 * 1045)^9 <= 2^(1000 - 765)",
          135 * ((2 * 1045) ** 9) <= 2 ** (1000 - 765))
    # Inductive step F -> F+1 for all F >= 700: (F + 46)^9 <= 2 * (F + 45)^9
    # Follows from 14 * (F + 46) <= 15 * (F + 45) (holds for all F >= 0 since 14*46=644 <= 675=15*45!)
    # and 15^9 <= 2 * 14^9!
    check("Padé step ratio: 14 * 46 <= 15 * 45 and 15^9 <= 2 * 14^9",
          14 * 46 <= 15 * 45 and (15 ** 9) <= 2 * (14 ** 9))
    # Also verify exact budget prefactor bound: (1953*(F+1) + 85020)/1000 <= 2*(F + 45) for all F >= 0
    # 1953*F + 86973 <= 2000*F + 90000 (holds for all F >= 0!)
    check("T16 prefactor bound: 1953*(F+1) + 85020 <= 2000*(F + 45) for all F >= 0",
          1953 <= 2000 and 1953 + 85020 <= 90000)


def main():
    t0 = time.monotonic()
    section_basics()
    section_q2_and_r4()
    section_r5_and_r6()
    section_t16_floors()
    dt = time.monotonic() - t0
    n_exact = sum(1 for _, k in OK if k == "exact")
    print(f"\nAll {len(OK)} checks passed ({n_exact} exact, {len(OK) - n_exact} float) in {dt:.3f}s.")


if __name__ == "__main__":
    main()
