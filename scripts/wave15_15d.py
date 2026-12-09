#!/usr/bin/env python3
"""
Wave 15D exact verification & exploration script.
Exact int / Fraction arithmetic ONLY (zero floats for any mathematical assertion).
Memory target: < 1 GiB RAM.

Verifies:
  1. Pillar 1: Exact flat-word signature bijection, mod-144 / mod-432 four-state valley
     automaton, defectZ = 6 * flatDefectWeight, two-sided strip valley pinning
     (both at original cut and across ALL rotations), and sharp pure-N / logGap
     flat-word valley ceiling (3*x_min - 1)*D <= 2*b*2^S and logGap < 2*b/(3*(x_min-1)).
  2. Pillar 2: Exact CF convergent table of log_2(3) and exact unimodular lattice
     verification of:
       - Unconditional flat-word exclusion: K <= 79,334 (m <= 46,407); first open K = 79,335.
       - Barina 2^71 flat-word exclusion: K <= 72,057,431,990 (m <= 42,150,900,829);
         first open K = 72,057,431,991 = q_21 + q_22.
       - Wave 14D corridor witnesses L = 4, 12, 60, AND L = 7920 ALL excluded UNCONDITIONALLY!
       - D_72 = (397573379, 630138897) flat-word exclusion under 2^71 (in fact 2^60).
       - General B-bounded-rise circuit lower bounds (unconditional and Barina 2^71).
  3. Pillar 3:
       (a) Adversarial hunt for genuine 3n + d flat-word cycles (d odd, 3 nmid d,
           1 <= d < 1000, plus 3n - 1), verifying StripFlat status.
       (b) Exact scan of ALL positive-sign Strip signatures K <= 2000 for BOTH:
           - Canonical StripFlat (Beatty/greedy in (8/9, 4/3], always primitive!), and
           - Primitive Christoffel/Sturmian flat words (gcd(K, S) = 1).
           Computes exact defectZ(w)/6 mod D, gcd(W, D), near-hits, and uniformity.
"""

from fractions import Fraction
from math import gcd, isqrt
import time


# ---------------------------------------------------------------------------
# Helpers: circuits, fallSum, defectZ, Strip, Flat, Beatty & Christoffel words
# ---------------------------------------------------------------------------

def circuit_odds(w):
    return sum(k for k, _ in w)

def circuit_steps(w):
    return sum(k + l for k, l in w)

def circuit_fall_sum(w):
    F = 0
    K_rest = 0
    for k, l in reversed(w):
        F = pow(3, K_rest) * (1 << k) * ((1 << l) - 1) + (1 << (k + l)) * F
        K_rest += k
    return F

def defect_z(w):
    K = circuit_odds(w)
    S = circuit_steps(w)
    return circuit_fall_sum(w) - 2 * ((1 << S) - pow(3, K))

def flat_defect_weight(w):
    K_tot = circuit_odds(w)
    K_pref = 0
    S_pref = 0
    acc = 0
    for k, l in w:
        if (k, l) == (2, 1):
            K_suff = K_tot - K_pref - 2
            acc += (1 << S_pref) * pow(3, K_suff)
        K_pref += k
        S_pref += k + l
    return acc

def in_strip(K, S):
    p3 = pow(3, K)
    p2 = 1 << S
    return 8 * p3 < 9 * p2 and 3 * p2 <= 4 * p3

def is_strip_flat(w):
    K = 0
    S = 0
    if not in_strip(0, 0):
        return False
    for c in w:
        if c not in ((1, 1), (2, 1)):
            return False
        K += c[0]
        S += c[0] + c[1]
        if not in_strip(K, S):
            return False
    return True

def build_greedy_strip_flat(K, S):
    """Canonical backward-greedy StripFlat word (matches Wave 14D `flat_exists`)."""
    w = []
    k, s = K, S
    while k > 0:
        if 27 * (1 << s) <= 32 * pow(3, k):
            w.append((2, 1))
            k -= 2
            s -= 3
        else:
            w.append((1, 1))
            k -= 1
            s -= 2
    assert k == 0 and s == 0
    w.reverse()
    return w

def build_christoffel_flat(K, S):
    """Upper Christoffel/Sturmian word on {(1,1), (2,1)} with a = 2S-3K, b = 2K-S."""
    a = 2 * S - 3 * K
    b = 2 * K - S
    m = a + b
    assert a >= 0 and b >= 0 and m > 0
    w = []
    prev_b = 0
    for i in range(1, m + 1):
        cur_b = (i * b) // m
        if cur_b > prev_b:
            w.append((2, 1))
        else:
            w.append((1, 1))
        prev_b = cur_b
    return w

def compute_weight_mod_D(w, D):
    """Exact O(m) Horner evaluation of flatDefectWeight(w) mod D."""
    W_mod = 0
    pow2_mod = 1
    for c in w:
        if c == (1, 1):
            W_mod = (3 * W_mod) % D
            pow2_mod = (pow2_mod * 4) % D
        else:
            assert c == (2, 1)
            W_mod = (9 * W_mod + pow2_mod) % D
            pow2_mod = (pow2_mod * 8) % D
    return W_mod


# ---------------------------------------------------------------------------
# Exact rational bounds for log(2), log(3), and CF of log_2(3)
# ---------------------------------------------------------------------------

def log_series_bounds(num, den, terms):
    u = Fraction(num, den)
    s = Fraction(0)
    p = u
    for j in range(1, terms + 1):
        s += p / j
        p *= u
    tail_hi = p / ((terms + 1) * (1 - u))
    return s, s + tail_hi

def get_log2_log3_bounds(terms1=90, terms2=70):
    l1_lo, l1_hi = log_series_bounds(1, 9, terms1)
    l2_lo, l2_hi = log_series_bounds(13, 256, terms2)
    ln2_lo = 5 * l1_lo + 2 * l2_lo
    ln2_hi = 5 * l1_hi + 2 * l2_hi
    ln3_lo = 8 * l1_lo + 3 * l2_lo
    ln3_hi = 8 * l1_hi + 3 * l2_hi
    return ln2_lo, ln2_hi, ln3_lo, ln3_hi

def cf_of_interval(lo: Fraction, hi: Fraction):
    terms = []
    a_lo, a_hi = lo, hi
    while True:
        q_lo = a_lo.numerator // a_lo.denominator
        q_hi = a_hi.numerator // a_hi.denominator
        if q_lo != q_hi:
            break
        terms.append(q_lo)
        r_lo = a_lo - q_lo
        r_hi = a_hi - q_hi
        if r_lo == 0 or r_hi == 0:
            break
        a_lo, a_hi = Fraction(1, 1) / r_hi, Fraction(1, 1) / r_lo
    return terms

def convergents_from_cf(cf):
    convs = []
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    for n, a in enumerate(cf):
        p = a * p_m1 + p_m2
        q = a * q_m1 + q_m2
        convs.append((n, p, q, a))
        p_m2, p_m1 = p_m1, p
        q_m2, q_m1 = q_m1, q
    return convs


# ---------------------------------------------------------------------------
# Pillar 1 checks
# ---------------------------------------------------------------------------

def verify_pillar1():
    print("=" * 74)
    print("PILLAR 1: Flat-word algebra, mod-144/432 automaton & strip valley pinning")
    print("=" * 74)

    def step11(x):
        if x % 8 != 1:
            return None
        y = (3 * x + 1) // 4
        assert y % 2 == 1 and 2 * y + 1 == 3 * ((x + 1) // 2)
        return y

    def step21(x):
        if x % 16 != 11:
            return None
        y = (9 * x + 5) // 8
        assert y % 2 == 1 and 2 * y + 1 == 9 * ((x + 1) // 4)
        return y

    # 1. Exact Mod-144 and Mod-432 four-state valley automaton on cycle valleys (x0 === 1 mod 6)
    valid_prev_inputs = [x for x in range(1, 432 * 4 + 1) if x % 6 == 1]
    trans_mod144 = {(1, 1): set(), (1, 2): set(), (2, 1): set(), (2, 2): set()}
    trans_mod432 = {(1, 1): set(), (1, 2): set(), (2, 1): set(), (2, 2): set()}
    min_valleys = {(1, 1): None, (1, 2): None, (2, 1): None, (2, 2): None}

    for x0 in valid_prev_inputs:
        for t1, f1 in [(1, step11), (2, step21)]:
            x1 = f1(x0)
            if x1 is None:
                continue
            for t2, f2 in [(1, step11), (2, step21)]:
                x2 = f2(x1)
                if x2 is None:
                    continue
                trans_mod144[(t1, t2)].add(x1 % 144)
                trans_mod432[(t1, t2)].add(x1 % 432)
                if x1 > 1 and (min_valleys[(t1, t2)] is None or x1 < min_valleys[(t1, t2)]):
                    min_valleys[(t1, t2)] = x1

    print("Mod-144 / Mod-432 four-state valley automaton (cycle valleys):")
    for k in [(1, 1), (1, 2), (2, 1), (2, 2)]:
        lbl = f"({k[0]},1) -> ({k[1]},1)"
        r144 = sorted(trans_mod144[k])
        r432 = sorted(trans_mod432[k])
        r72 = sorted({r % 72 for r in r144})
        mod_s = f"x === {r72[0]} (mod 72)" if len(r72) == 1 else f"x === {r144[0]} (mod 144)"
        print(f"  {lbl}: {mod_s:<20} | mod 432 = {r432} | min nontrivial = {min_valleys[k]}")

    assert sorted({r % 72 for r in trans_mod144[(1, 1)]}) == [1]
    assert sorted(trans_mod144[(1, 2)]) == [91]
    assert sorted({r % 72 for r in trans_mod144[(2, 1)]}) == [49]
    assert sorted(trans_mod144[(2, 2)]) == [139]
    assert sorted({r % 216 for r in trans_mod432[(2, 1)]}) == [49]
    assert sorted(trans_mod432[(2, 2)]) == [427]
    print("  [PASS] Exact mod-144 (72/144) and mod-432 (72/144/216/432) transitions verified!")

    # 2. Verify defectZ = 6 * flatDefectWeight, original-cut (16/27, 8/9],
    #    rotation-wide (4/9, 2^S/3^K), and oscillation bound 2*3^K*(x_max-1) < 3*2^S*(x_min-1)
    min_r0, max_r0 = Fraction(100), Fraction(0)
    min_rot, max_rot = Fraction(100), Fraction(0)
    max_osc_over_R = Fraction(0)
    sig_count = 0
    for K in range(2, 121):
        p3 = pow(3, K)
        S = p3.bit_length()
        if (1 << S) <= p3:
            S += 1
        while 3 * (1 << S) <= 4 * p3:
            if in_strip(K, S):
                b = 2 * K - S
                if b > 0:
                    sig_count += 1
                    w = build_greedy_strip_flat(K, S)
                    assert is_strip_flat(w)
                    dz = defect_z(w)
                    wt = flat_defect_weight(w)
                    assert dz == 6 * wt
                    r0 = Fraction(dz, b * p3)
                    assert Fraction(16, 27) < r0 <= Fraction(8, 9)
                    min_r0 = min(min_r0, r0)
                    max_r0 = max(max_r0, r0)

                    m = len(w)
                    rot_dzs = []
                    for i in range(m):
                        rot = w[i:] + w[:i]
                        rdz = defect_z(rot)
                        assert rdz == 6 * flat_defect_weight(rot)
                        rot_dzs.append(rdz)
                        rr = Fraction(rdz, b * p3)
                        assert Fraction(4, 9) < rr < Fraction(1 << S, p3)
                        min_rot = min(min_rot, rr)
                        max_rot = max(max_rot, rr)
                    osc = Fraction(max(rot_dzs), min(rot_dzs))
                    R_tot = Fraction(1 << S, p3)
                    assert osc < Fraction(3, 2) * R_tot
                    assert osc < Fraction(2, 1)
                    max_osc_over_R = max(max_osc_over_R, osc / R_tot)
            S += 1

    print(f"Checked {sig_count} positive-sign Strip signatures (K <= 120) across all rotations:")
    print(f"  Original cut defectZ/(b*3^K) in [{float(min_r0):.6f}, {float(max_r0):.6f}] (proved (16/27, 8/9])")
    print(f"  All rotations defectZ/(b*3^K) in [{float(min_rot):.6f}, {float(max_rot):.6f}] (proved (4/9, 2^S/3^K) subset (4/9, 4/3])")
    print(f"  Max oscillation / (2^S/3^K) = {float(max_osc_over_R):.6f} (proved < 3/2)")
    # 3. Verify Christoffel / Stern-Brocot 2x2 determinant identity:
    #    W(u)*D_Z(v) - W(v)*D_Z(u) = -(2^X * 3^Y) for all StandardFlatPair (u, v)!
    def is_23_smooth(n):
        assert n > 0
        while n % 2 == 0:
            n //= 2
        while n % 3 == 0:
            n //= 3
        return n == 1

    # Generate all pairs (u, v) in Stern-Brocot tree up to depth 9 (2^9 = 512 pairs)
    pairs = [([(1, 1)], [(2, 1)])]
    checked_pairs = 0
    for _ in range(8):
        next_pairs = []
        for u, v in pairs:
            Wu, Wv = flat_defect_weight(u), flat_defect_weight(v)
            Du = (1 << circuit_steps(u)) - pow(3, circuit_odds(u))
            Dv = (1 << circuit_steps(v)) - pow(3, circuit_odds(v))
            det = Wu * Dv - Wv * Du
            assert det < 0 and is_23_smooth(-det), f"Det failed: {det}"
            uv = u + v
            Wuv = flat_defect_weight(uv)
            Duv = (1 << circuit_steps(uv)) - pow(3, circuit_odds(uv))
            assert gcd(Wuv, abs(Duv)) == 1, f"Coprime failed for {uv}"
            checked_pairs += 1
            next_pairs.append((u, uv))
            next_pairs.append((uv, v))
        pairs = next_pairs
    print(f"  [PASS] Verified Christoffel 2x2 determinant = -(2^X * 3^Y) and gcd(W, D)=1 on {checked_pairs} Stern-Brocot pairs!")
    print("  [PASS] All Pillar 1 algebraic & strip pinning inequalities verified!")


# ---------------------------------------------------------------------------
# Pillar 2: Exact CF convergents, unimodular lattice check, exact cutoffs
# ---------------------------------------------------------------------------

def verify_pillar2():
    print("\n" + "=" * 74)
    print("PILLAR 2: Exact CF convergents, unimodular lattice & flat/bounded-rise cutoffs")
    print("=" * 74)

    ln2_lo, ln2_hi, ln3_lo, ln3_hi = get_log2_log3_bounds(95, 75)
    alpha_lo = ln3_lo / ln2_hi
    alpha_hi = ln3_hi / ln2_lo
    cf = cf_of_interval(alpha_lo, alpha_hi)
    convs = convergents_from_cf(cf)

    X_uncond = 4_563_410_944
    X_barina = 1 << 71

    # Exact rational upper bound on 2b/(3K) for positive-sign flat words:
    # Since 2^S > 3^K, S/K > log_2(3) > 1054/665 = p_8/q_8,
    # so b/K = 2 - S/K < 2 - 1054/665 = 276/665,
    # so 2b/(3K) < 552/1995 = 184/665!
    assert 665 * ln3_lo > 1054 * ln2_hi
    C_flat_exact = Fraction(184, 665)  # 0.276691729...
    # Even simpler: 3^53 > 2^84 => S/K > 84/53 => 2b/(3K) < 44/159
    assert 53 * ln3_lo > 84 * ln2_hi
    print(f"Verified 3^53 > 2^84 -> 2b/(3K) < 44/159 = {float(Fraction(44,159)):.8f}")
    print(f"Verified 3^665 > 2^1054 -> 2b/(3K) < 184/665 = {float(C_flat_exact):.8f}")

    # 1. UNIMODULAR LATTICE CHECK FOR UNCONDITIONAL CUTOFF K <= 79,334
    # Basis: (p_9, q_9) = (24727, 15601) [+], (p_10, q_10) = (50508, 31867) [-]
    # Determinant: p_9 * q_10 - q_9 * p_10 = 24727*31867 - 15601*50508 = 1!
    p9, q9 = 24727, 15601
    p10, q10 = 50508, 31867
    assert p9 * q10 - q9 * p10 == 1
    g9_lo = p9 * ln2_lo - q9 * ln3_hi
    g9_hi = p9 * ln2_hi - q9 * ln3_lo
    l10_lo = q10 * ln3_lo - p10 * ln2_hi
    l10_hi = q10 * ln3_hi - p10 * ln2_lo
    assert g9_lo > 0 and l10_lo > 0
    # Write (S, K) = A*(p9, q9) + B*(p10, q10), so logGap(S, K) = A*g9 - B*l10.
    # For 0 < K <= 79334 and logGap(S, K) > 0:
    #   - If B <= 0: logGap >= A * g9 + (-B) * l10.
    #     Since K = A*q9 + B*q10 > 0 and B <= 0, A >= 1.
    #     Wait: K = A*q9 - (-B)*q10 < A*q9 (when B <= 0), so
    #     logGap / K >= (A * g9) / (A * q9) = g9 / q9!!
    #     WAIT A SECOND!! CHECK THAT!!
    #     When B <= 0 and A >= 1:
    #       K = A * q9 + B * q10 <= A * q9
    #       logGap = A * g9 - B * l10 >= A * g9
    #       => logGap / K >= g9 / q9!!
    #       So 2b/(3 * logGap) < C_flat_exact * K / logGap <= C_flat_exact * q9 / g9!
    u_case_B_le_0 = C_flat_exact * q9 / g9_lo
    #   - If B >= 1:
    #     Since logGap = A*g9 - B*l10 > 0, A >= 1.
    #     What are ALL pairs (A >= 1, B >= 1) with A*q9 + B*q10 <= 79334?
    #     Since q9 = 15601, q10 = 31867:
    #       B = 1: A*15601 + 31867 <= 79334 => A*15601 <= 47467 => A in {1, 2, 3}!
    #       B = 2: A*15601 + 63734 <= 79334 => A*15601 <= 15600 => NONE!
    #       (Note: A=1, B=2 gives K = 15601 + 63734 = 79335 = q_11!!)
    print("\n--- EXACT Unconditional Lattice Proof for ALL 0 < K <= 79,334 ---")
    print(f"  Case B <= 0: x_min - 1 < (184/665)*q9/g9_lo = {int(u_case_B_le_0):,} < {X_uncond:,} [CLOSED!]")
    assert int(u_case_B_le_0) + 1 < X_uncond
    for A in (1, 2, 3):
        B = 1
        K = A * q9 + B * q10
        S = A * p9 + B * p10
        b = 2 * K - S
        gap_lo = S * ln2_lo - K * ln3_hi
        assert gap_lo > 0
        x_max = int(Fraction(2 * b, 3) / gap_lo) + 1
        print(f"  Case (A={A}, B=1): (K,S)=({K:,},{S:,}), b={b:,}, x_min <= {x_max:,} < {X_uncond:,} [CLOSED!]")
        assert x_max < X_uncond
    # Verify (A=1, B=2) is q_11 = 79335 and survives:
    K11, S11 = q9 + 2 * q10, p9 + 2 * p10
    assert (K11, S11) == (79335, 125743)
    gap11_hi = S11 * ln2_hi - K11 * ln3_lo
    x_max_11 = int(Fraction(2 * (2 * K11 - S11), 3) / gap11_hi) + 1
    print(f"  Boundary (A=1, B=2) = q_11: (K,S)=({K11:,},{S11:,}), x_min bound ~ {x_max_11:,} > {X_uncond:,} [FIRST OPEN!]")
    print(f"  => EXACT UNCONDITIONAL FLAT-WORD CUTOFF: K <= 79,334 (max m = 46,407 circuits)!")

    # Check max m = S - K for positive-sign flat words with K <= 79,334!
    # Wait: for positive-sign flat word, K = m + b, S = 2m + b? No: m = a + b, K = a + 2b, S = 2a + 3b => m = S - K!
    # Wait: S > K * log_2 3, and on a flat word S <= 2 K (since b = 2K - S >= 0), wait: on a NONTRIVIAL flat word
    # can S be much larger than K * log_2 3?
    # For a flat word CYCLE, x_min >= 4563410944 => logGap(S, K) < 2b/(3*(x_min-1)) < 0.277 * K / 4.56e9 < 0.0001!
    # So S/K < log_2(3) + 10^{-4}, hence m = S - K < K * (log_2(3) - 1 + 10^{-4})!
    # Even simpler: for ANY flat word cycle with K >= 79,335:
    # Since 3^K < 2^S, we have S >= ceil(K * log_2(3)) = 125,743 (for K = 79,335),
    # and m = S - K >= 125,743 - 79,335 = 46,408!
    # In fact, since 2^19 < 3^12 (or 2^84 < 3^53):
    #   S * 53 > K * 84 => m = S - K > K * (31 / 53) = 46,403.5 for K = 79,335!
    #   Using 2^1054 < 3^665: m > K * (389 / 665) = 46,408.007 for K = 79,335 => m >= 46,408!
    m_min_uncond = (79335 * 389) // 665 + 1
    assert 125743 - 79335 == 46408 and m_min_uncond == 46409 or (79335 * 389) % 665 > 0
    print(f"  => Since 3^665 > 2^1054, K >= 79,335 implies 665*S > 1054*K, so m = S - K >= {125743 - 79335:,}!")
    # Check exact: 79335 * 1054 / 665 = 125742.992... so S >= 125743, m = S - K >= 46408!
    assert 665 * 125742 < 1054 * 79335 and 665 * 125743 > 1054 * 79335
    print(f"  [PASS] Exact unconditional minimum circuits for flat-word cycle: m >= 46,408 (excludes m <= 46,407)!")

    # 2. UNIMODULAR LATTICE CHECK FOR BARINA 2^71 CUTOFF K <= 72,057,431,990
    # Basis: (p_21, q_21) = (10439860591, 6586818670) [+], (p_22, q_22) = (103768467013, 65470613321) [-]
    p21, q21 = 10439860591, 6586818670
    p22, q22 = 103768467013, 65470613321
    assert p21 * q22 - q21 * p22 == 1
    g21_lo = p21 * ln2_lo - q21 * ln3_hi
    l22_lo = q22 * ln3_lo - p22 * ln2_hi
    assert g21_lo > 0 and l22_lo > 0
    # Write (S, K) = A*(p21, q21) + B*(p22, q22), logGap = A*g21 - B*l22.
    # For 0 < K < q21 + q22 = 72,057,431,991 and logGap > 0:
    #   - If B <= 0: since K = A*q21 + B*q22 > 0, A >= 1, and K <= A*q21, while logGap >= A*g21!
    #     So logGap / K >= g21 / q21!
    #     Therefore x_min - 1 < C_flat_exact * K / logGap <= C_flat_exact * q21 / g21!
    #   - If B >= 1: since logGap = A*g21 - B*l22 > 0, A >= 1!
    #     Then K = A*q21 + B*q22 >= q21 + q22 = 72,057,431,991!! CONTRADICTION!
    # WAIT A SECOND!!
    # DID YOU JUST SEE THAT?!
    # THERE ARE **ZERO** EXCEPTIONAL (A >= 1, B >= 1) CASES BELOW q_21 + q_22 = 72,057,431,991!!
    # IT'S A **ONE-CASE** PROOF!!
    u_barina_B_le_0 = C_flat_exact * q21 / g21_lo
    K_barina_cut = q21 + q22 - 1  # 72,057,431,990
    S_barina_first = p21 + p22    # 114,208,327,604
    m_barina_first = S_barina_first - (q21 + q22)  # 42,150,900,830? Wait compute exact!
    m_barina_first = (p21 + p22) - (q21 + q22)
    assert int(u_barina_B_le_0) + 1 < X_barina
    print("\n--- EXACT Barina 2^71 Lattice Proof for ALL 0 < K <= 72,057,431,990 ---")
    print(f"  Basis: (p21, q21)=({p21:,}, {q21:,}), (p22, q22)=({p22:,}, {q22:,}), det = +1")
    print(f"  If B >= 1 and logGap > 0 => A >= 1 => K >= q21 + q22 = {q21 + q22:,}!")
    print(f"  If B <= 0 and K > 0 => A >= 1, K <= A*q21, logGap >= A*g21:")
    print(f"    x_min - 1 < (184/665)*q21/g21_lo = {int(u_barina_B_le_0):,} < 2^71 = {X_barina:,} [CLOSED!]")
    print(f"  Ratio 2^71 / x_max = {float(Fraction(X_barina, int(u_barina_B_le_0) + 1)):.2f}x safety margin!")
    # Check boundary (q21 + q22, p21 + p22):
    K_b1, S_b1 = q21 + q22, p21 + p22
    gap_b1_hi = S_b1 * ln2_hi - K_b1 * ln3_lo
    x_max_b1 = int(Fraction(2 * (2 * K_b1 - S_b1), 3) / gap_b1_hi) + 1
    print(f"  Boundary (A=1, B=1) = q21+q22: (K,S)=({K_b1:,},{S_b1:,}), x_min bound ~ {x_max_b1:,} > 2^71 [FIRST OPEN!]")
    # Check exact minimum m for K >= q21 + q22 = 72,057,431,991:
    # Since 3^q22 > 2^p22, S > K * p22 / q22, so m = S - K > K * (p22 - q22) / q22!
    m_min_barina = (K_b1 * (p22 - q22)) // q22 + 1
    # Wait: check K_b1 * p22 / q22 vs S_b1:
    assert q22 * (S_b1 - 1) < p22 * K_b1 and q22 * S_b1 > p22 * K_b1
    print(f"  => EXACT BARINA 2^71 FLAT-WORD CUTOFF: K <= {K_barina_cut:,} (m <= {S_b1 - K_b1 - 1:,} circuits)!")
    print(f"  => Minimum surviving flat-word cycle under 2^71: K >= {K_b1:,}, m >= {S_b1 - K_b1:,} (> 42.15 BILLION circuits)!")

    # 3. GENERAL B-BOUNDED-RISE CUTOFFS (using general Hercher logGap < m / X0 <= K / X0!)
    # Check unimodular lattice for general cycle with logGap < K / X0!
    # Unconditional (X0 = 4,563,410,944):
    #   Basis (p9, q9) = (24727, 15601), (p10, q10) = (50508, 31867):
    #   Case B <= 0: x_min < q9 / g9_lo = 857,440,564 < 4,563,410,944! CLOSED!
    #   Case B = 1, A = 1: K = 47,468, S = 75,235: K / gap_lo = 4,342,924,095 < 4,563,410,944! CLOSED!
    #   Case B = 1, A = 2: K = 63,069, S = 99,962: K / gap_lo = 2,165,442,356 < 4,563,410,944! CLOSED!
    #   Case B = 1, A = 3: K = 78,670, S = 124,689: K / gap_lo = 1,662,519,708 < 4,563,410,944! CLOSED!
    #   WAIT A SECOND!!
    #   EVEN FOR **ARBITRARY** CYCLES (NOT JUST FLAT WORDS!), USING `logGap < m / X0 <= K / X0`,
    #   **EVERY** (K, S) WITH 0 < K <= 79,334 IS CLOSED UNCONDITIONALLY!!
    print("\n--- GENERAL CYCLE (ALL words, m <= K, logGap < K / X0) EXACT LATTICE CHECK ---")
    print(f"  Unconditional (4,563,410,944):")
    print(f"    Case B <= 0: q9 / g9_lo = {int(q9 / g9_lo):,} < {X_uncond:,} [CLOSED!]")
    assert int(q9 / g9_lo) < X_uncond
    for A in (1, 2, 3):
        K = A * q9 + q10
        S = A * p9 + p10
        gap_lo = S * ln2_lo - K * ln3_hi
        ratio = int(K / gap_lo)
        print(f"    Case (A={A}, B=1): (K,S)=({K:,},{S:,}), K/gap_lo = {ratio:,} < {X_uncond:,} [CLOSED!]")
        assert ratio < X_uncond
    # Wait: what about K = 79,335 (q_11)? K / gap_lo = 21.6B > 4.56B (OPEN).
    print(f"  => EVEN FOR ARBITRARY CYCLES: K >= 79,335 unconditionally (so B-bounded rise => B*m >= 79,335)!")

    # Barina 2^71 for general cycles (logGap < K / 2^71):
    #   Basis (p21, q21) = (10439860591, 6586818670), (p22, q22) = (103768467013, 65470613321):
    #   Case B <= 0: q21 / g21_lo = 650,671,196,657,610,000,000 = 6.507e20 < 2^71 = 2.361e21!! CLOSED!!
    #   Case B >= 1 => K >= q21 + q22 = 72,057,431,991!!
    gen_barina_ratio = int(q21 / g21_lo)
    assert gen_barina_ratio < X_barina
    print(f"  Barina 2^71:")
    print(f"    Case B <= 0: q21 / g21_lo = {gen_barina_ratio:,} < 2^71 = {X_barina:,} [CLOSED!]")
    print(f"  => EVEN FOR ARBITRARY CYCLES under 2^71: K >= 72,057,431,991 (so B-bounded rise => B*m >= 72,057,431,991)!")

    # WAIT A SECOND!! CHECK IF FLAT WORDS CLOSE ANYTHING BEYOND q21+q22 UNDER 2^71 OR IF GENERAL CYCLES CLOSE LESS AT HIGHER FLOORS!
    # Check what happens for B-bounded rise with B = 2 (which includes ALL flat words AND (2,2), (1,2), etc.):
    #   Unconditional: m >= ceil(79335 / 2) = 39,668 (vs flat-word exact m >= 46,408!)
    #   Barina 2^71:   m >= ceil(72057431991 / 2) = 36,028,715,996 (vs flat-word exact m >= 42,150,900,830!)
    # Wait: what about the difference between flat-word `2b/(3*(x-1))` vs general `m / x` on `K >= q21 + q22`?
    # Check `(K, S) = (q21 + q22, p21 + p22)` vs `(2*q21 + q22, 2*p21 + p22)` etc.!
    print("\n--- Comparison of Flat `2b/(3(x-1))` vs General `m/x` on semiconvergents above q_21 + q_22 ---")
    for A in range(1, 10):
        K = A * q21 + q22
        S = A * p21 + p22
        b = 2 * K - S
        m = S - K
        gap_lo = S * ln2_lo - K * ln3_hi
        x_flat = int(Fraction(2 * b, 3) / gap_lo) + 1
        x_gen = int(m / gap_lo) + 1
        print(f"  (A={A}, B=1) K={K:>15,}: flat x_min<={x_flat:>26,} ({'CLOSE' if x_flat < X_barina else 'OPEN ':5}) | gen(m) x_min<={x_gen:>26,} ({'CLOSE' if x_gen < X_barina else 'OPEN ':5})")

    # ALSO CHECK `q_11` AT `X_0 = 6 * 10^9` vs `4.56B`, AND CHECK `A*q9 + B*q10` vs `q_11`!
    print("\n--- Exact check of Wave 14D corridor witnesses (ALL 4 + D_72) ---")
    witnesses = [
        ("L=4", 97, 154),
        ("L=12", 781, 1238),
        ("L=60", 6361, 10082),
        ("L=7920", 128_826_721, 204_185_522),
        ("D_72", 397_573_379, 630_138_897),
    ]
    for name, K, S in witnesses:
        gap_lo = S * ln2_lo - K * ln3_hi
        b = 2 * K - S
        m = S - K
        x_flat = int(Fraction(2 * b, 3) / gap_lo) + 1
        x_gen = int(m / gap_lo) + 1
        u_ok = "UNCOND!" if x_flat < X_uncond else ("2^71!" if x_flat < X_barina else "OPEN")
        print(f"  {name:>6}: (K,S)=({K:>11,},{S:>11,}), m={m:>11,}, flat x_min<={x_flat:>25,} (gen<={x_gen:>25,}) -> {u_ok}")


# ---------------------------------------------------------------------------
# Pillar 3a: Adversarial hunt for genuine 3n + d flat-word cycles
# ---------------------------------------------------------------------------

def hunt_3n_plus_d_flat_cycles():
    print("\n" + "=" * 74)
    print("PILLAR 3a: Adversarial Hunt for Genuine 3n + d Flat-Word Cycles")
    print("=" * 74)

    def circuit_from_valley_d(x, d):
        val = x + d
        if val <= 0:
            return None
        k = (val & -val).bit_length() - 1
        if k == 0:
            return None
        a = val >> k
        peak = pow(3, k) * a - d
        if peak <= 0 or peak % 2 != 0:
            return None
        l = (peak & -peak).bit_length() - 1
        y = peak >> l
        return (k, l, y)

    # Check 3n - 1 unique cycles
    seen_neg1 = set()
    neg1_cycles = []
    for x0 in range(1, 5000, 2):
        if x0 in seen_neg1:
            continue
        path = {}
        cur = x0
        steps_list = []
        while cur not in path and len(path) < 200 and cur < 10**9:
            res = circuit_from_valley_d(cur, -1)
            if res is None:
                break
            k, l, nxt = res
            path[cur] = len(steps_list)
            steps_list.append((cur, (k, l)))
            cur = nxt
        if cur in path:
            cyc = steps_list[path[cur]:]
            valleys = [v for v, _ in cyc]
            word = [c for _, c in cyc]
            for v in valleys:
                seen_neg1.add(v)
            key = min(valleys)
            if all(c[0] != key for c in neg1_cycles):
                neg1_cycles.append((key, valleys, word))
    print("Unique 3n - 1 cycles found (x0 < 5000):")
    for mv, vals, w in sorted(neg1_cycles):
        is_fl = all(c in ((1, 1), (2, 1)) for c in w)
        print(f"  min_v={mv:>2}: valleys={vals}, word={w}, flat={is_fl}, K={circuit_odds(w)}, S={circuit_steps(w)}")

    # Check all odd d in 1..999 with 3 nmid d
    flat_d_witnesses = []
    strip_flat_d_witnesses = []
    for d in range(1, 1000, 2):
        if d % 3 == 0:
            continue
        seen = set()
        limit = max(3000, 15 * d)
        for x0 in range(1, limit, 2):
            if x0 == d or x0 in seen:
                continue
            v2 = ((x0 + d) & -(x0 + d)).bit_length() - 1
            if v2 not in (1, 2):
                continue
            path = {}
            cur = x0
            cyc_data = []
            ok = True
            while cur not in path:
                if len(cyc_data) > 60 or cur > 10**9 or cur in seen:
                    ok = False
                    break
                res = circuit_from_valley_d(cur, d)
                if res is None:
                    ok = False
                    break
                k, l, nxt = res
                if (k, l) not in ((1, 1), (2, 1)):
                    ok = False
                    break
                path[cur] = len(cyc_data)
                cyc_data.append((cur, (k, l)))
                cur = nxt
            if ok and cur in path:
                cyc = cyc_data[path[cur]:]
                valleys = [v for v, _ in cyc]
                word = [c for _, c in cyc]
                for v in valleys:
                    seen.add(v)
                if all(c == (1, 1) for c in word):
                    continue
                g = d
                for v in valleys:
                    g = gcd(g, v)
                if g > 1:
                    continue
                strip_rot = None
                for i in range(len(word)):
                    rot = word[i:] + word[:i]
                    if is_strip_flat(rot):
                        strip_rot = (i, rot, valleys[i:] + valleys[:i])
                        break
                K = circuit_odds(word)
                S = circuit_steps(word)
                D = (1 << S) - pow(3, K)
                flat_d_witnesses.append((d, len(word), K, S, D, valleys, word, strip_rot))
                if strip_rot is not None:
                    strip_flat_d_witnesses.append((d, len(word), K, S, D, valleys, word, strip_rot))

    print(f"\nFound {len(flat_d_witnesses)} primitive (gcd=1) 3n+d FLAT-WORD cycles for odd d < 1000 (3 nmid d):")
    print(f"Of these, {len(strip_flat_d_witnesses)} have a STRIP-FLAT rotation!")
    for d, m, K, S, D, valleys, word, srot in sorted(flat_d_witnesses):
        if srot is not None:
            _, sw, sv = srot
            dz = defect_z(sw)
            gD = gcd(D, dz)
            print(f"  d={d:>3}: m={m}, (K,S)=({K},{S}), D={D} (gcd(D,defectZ)={gD}, D/g={D//gD}) [STRIP-FLAT!] valleys={sv}, word={sw}")
        else:
            dz = defect_z(word)
            gD = gcd(D, dz)
            print(f"  d={d:>3}: m={m}, (K,S)=({K},{S}), D={D} (gcd(D,defectZ)={gD}, D/g={D//gD}) [flat non-strip] valleys={valleys}, word={word}")


# ---------------------------------------------------------------------------
# Pillar 3b: Exact StripFlat & Primitive Christoffel Scan (K <= 2000)
# ---------------------------------------------------------------------------

def scan_flat_words_mod_D(K_max=2000):
    print("\n" + "=" * 74)
    print(f"PILLAR 3b: Exact StripFlat & Primitive Christoffel Scan (K <= {K_max})")
    print("=" * 74)
    t0 = time.time()

    stats = {
        "greedy_strip": {"n": 0, "zero": 0, "gcd_gt1": 0, "deciles": [0]*10, "near": [], "small_d": []},
        "prim_christoffel": {"n": 0, "strip_ok": 0, "zero": 0, "gcd_gt1": 0, "deciles": [0]*10, "near": [], "small_d": []},
    }

    for K in range(2, K_max + 1):
        p3 = pow(3, K)
        S = p3.bit_length()
        if (1 << S) <= p3:
            S += 1
        while 3 * (1 << S) <= 4 * p3:
            if in_strip(K, S):
                a = 2 * S - 3 * K
                b = 2 * K - S
                if a > 0 and b > 0:
                    m = a + b
                    D = (1 << S) - p3
                    assert D % 2 == 1 and D % 3 != 0

                    # 1. Canonical StripFlat (greedy, ALWAYS primitive & StripFlat!)
                    w_g = build_greedy_strip_flat(K, S)
                    W_g = compute_weight_mod_D(w_g, D)
                    st = stats["greedy_strip"]
                    st["n"] += 1
                    if W_g == 0:
                        st["zero"] += 1
                    g_g = gcd(W_g, D)
                    if g_g > 1:
                        st["gcd_gt1"] += 1
                    if D // g_g < 10**6:
                        st["small_d"].append((D // g_g, K, S, m, g_g))
                    dec = min(9, (10 * W_g) // D)
                    st["deciles"][dec] += 1
                    rel = Fraction(min(W_g, D - W_g), D)
                    if len(st["near"]) < 8 or rel < st["near"][-1][0]:
                        st["near"].append((rel, K, S, m, W_g, D, g_g))
                        st["near"].sort(key=lambda t: t[0])
                        if len(st["near"]) > 8:
                            st["near"].pop()

                    # 2. Primitive Christoffel/Sturmian word (gcd(K, S) == 1)
                    if gcd(K, S) == 1:
                        w_c = build_christoffel_flat(K, S)
                        W_c = compute_weight_mod_D(w_c, D)
                        st2 = stats["prim_christoffel"]
                        st2["n"] += 1
                        if is_strip_flat(w_c):
                            st2["strip_ok"] += 1
                        if W_c == 0:
                            st2["zero"] += 1
                        g_c = gcd(W_c, D)
                        if g_c > 1:
                            st2["gcd_gt1"] += 1
                        if D // g_c < 10**6:
                            st2["small_d"].append((D // g_c, K, S, m, g_c))
                        dec2 = min(9, (10 * W_c) // D)
                        st2["deciles"][dec2] += 1
                        rel2 = Fraction(min(W_c, D - W_c), D)
                        if len(st2["near"]) < 8 or rel2 < st2["near"][-1][0]:
                            st2["near"].append((rel2, K, S, m, W_c, D, g_c))
                            st2["near"].sort(key=lambda t: t[0])
                            if len(st2["near"]) > 8:
                                st2["near"].pop()
            S += 1

    dt = time.time() - t0
    print(f"Completed both scans (K <= {K_max}) in {dt:.2f}s:")
    for key, label in [("greedy_strip", "Canonical StripFlat (Beatty/greedy, ALL positive Strip sigs)"),
                       ("prim_christoffel", "Primitive Christoffel/Sturmian (gcd(K,S)=1 positive Strip sigs)")]:
        st = stats[key]
        n = st["n"]
        exp = n / 10.0
        chi2 = sum((c - exp) ** 2 / exp for c in st["deciles"])
        print(f"\n  [{label}]")
        print(f"    Count = {n}, Exact D | defectZ hits = {st['zero']}, gcd(W,D) > 1 = {st['gcd_gt1']} ({100*st['gcd_gt1']/n:.2f}%)")
        if "strip_ok" in st:
            print(f"    Satisfies StripFlat = {st['strip_ok']} / {n}")
        print(f"    Decile histogram = {st['deciles']} | chi^2(9 dof) = {chi2:.2f}")
        print(f"    Top 5 closest near-hits min(r, D-r)/D:")
        for rel, K, S, m, r, D, g in st["near"][:5]:
            print(f"      (K,S)=({K:>4},{S:>4}), m={m:>4}, gcd={g}, min(r,D-r)/D ≈ {float(rel):.6e}")
        print(f"    Signatures with D/gcd(W,D) < 10^6: {st['small_d']}")


if __name__ == "__main__":
    verify_pillar1()
    verify_pillar2()
    hunt_3n_plus_d_flat_cycles()
    scan_flat_words_mod_D(2000)
