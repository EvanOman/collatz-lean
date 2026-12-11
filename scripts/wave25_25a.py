#!/usr/bin/env python3
"""Exact verification script for Wave 25A:
Universal gcd(|D(T)|, C(T)) Reduced-Subword Cancellation &
Exponential Aperiodic (w(eps) ++ w(!eps) / Cube-Free Thue-Morse) Cycle Exclusions.

Uses exact arbitrary-precision int/Fraction arithmetic only.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from math import gcd

# 30-digit certified enclosures matching Wave 24D
LOG2_LO = 693147180559945309417232121458
LOG2_HI = 693147180559945309417232121459
LOG3_LO = 1098612288668109691395245236922
LOG3_HI = 1098612288668109691395245236923


def circuit_odds(w: list[tuple[int, int]]) -> int:
    return sum(r for r, _ in w)


def circuit_steps(w: list[tuple[int, int]]) -> int:
    return sum(r + f for r, f in w)


def cut_den(w: list[tuple[int, int]]) -> int:
    return (1 << circuit_steps(w)) - (3 ** circuit_odds(w))


def circuit_offset(w: list[tuple[int, int]]) -> int:
    """Matches Lean Collatz.Wave15D circuitOffset:
    circuitOffset [] = 0
    circuitOffset (⟨r, f⟩ :: rest) =
      3^(K rest) * (3^r - 2^r) + 2^(r + f) * circuitOffset rest
    """
    if not w:
        return 0
    r, f = w[0]
    rest = w[1:]
    return (3 ** circuit_odds(rest)) * (3 ** r - 2 ** r) + (1 << (r + f)) * circuit_offset(rest)


def geom_pow(a: int, b: int, m: int) -> int:
    res = 0
    for j in range(m):
        res += (a ** j) * (b ** (m - 1 - j))
    return res


def bit_weight(a: int, b: int, eps: list[bool]) -> int:
    if not eps:
        return 0
    return (b ** (len(eps) - 1) if eps[0] else 0) + a * bit_weight(a, b, eps[1:])


def block_word(A: list[tuple[int, int]], B: list[tuple[int, int]], eps: list[bool]) -> list[tuple[int, int]]:
    out = []
    for flag in eps:
        out.extend(B if flag else A)
    return out


def comp_pair_word(A: list[tuple[int, int]], B: list[tuple[int, int]], eps: list[bool]) -> list[tuple[int, int]]:
    return block_word(A, B, eps) + block_word(A, B, [not b for b in eps])


def thue_morse_bits(n: int) -> list[bool]:
    bits = [False]
    for _ in range(n):
        bits = bits + [not b for b in bits]
    return bits


def verify_pillar1_identities() -> None:
    print("=== Pillar 1: Exact Reduced-Subword Cancellation Verification ===")
    # Test on arbitrary aperiodic T with large gcd(|D(T)|, C(T))
    A = [(3, 1), (1, 1)]  # K=4, S=6, D=-17
    B = [(1, 1), (3, 1)]  # K=4, S=6, D=-17
    eps = [False, True, True, False, True]
    T = comp_pair_word(A, B, eps)
    Xp = [(2, 1), (1, 2), (3, 2)]
    w_suf = Xp + T
    w_pre = T + Xp

    DT = cut_den(T)
    CT = circuit_offset(T)
    g = gcd(abs(DT), CT)
    D0 = DT // g
    C0 = CT // g
    assert DT == g * D0 and CT == g * C0

    # Suffix elimination
    lhs_suf = D0 * circuit_offset(w_suf) - C0 * cut_den(w_suf)
    rhs_suf = (3 ** circuit_odds(T)) * (D0 * circuit_offset(Xp) - C0 * cut_den(Xp))
    assert lhs_suf == rhs_suf, (lhs_suf, rhs_suf)

    # Prefix elimination
    lhs_pre = D0 * circuit_offset(w_pre) - C0 * cut_den(w_pre)
    rhs_pre = (1 << circuit_steps(T)) * (D0 * circuit_offset(Xp) - C0 * cut_den(Xp))
    assert lhs_pre == rhs_pre, (lhs_pre, rhs_pre)

    GM = geom_pow(1 << circuit_steps(A), 3 ** circuit_odds(A), len(eps))
    assert DT % GM == 0 and CT % GM == 0
    assert g % GM == 0
    print(f"  Verified exact suffix & prefix cancellation: len(eps)={len(eps)}, K(T)={circuit_odds(T)}, "
          f"GM={GM}, gcd(|D(T)|, C(T))={g}, g/GM={g // GM}")


def verify_block_pairs() -> dict[str, dict]:
    print("\n=== Pillar 2: Candidate Same-Signature Block Pairs {A, B} ===")
    pairs = {
        # 1. Expanding (4, 6), D = -17 < 0, ZERO x_min floor
        "exp_4_6": ([(3, 1), (1, 1)], [(1, 1), (3, 1)]),
        # 2. Near-log2(3) expanding (7, 11), D = -139 < 0, ZERO x_min floor, tiny discrepancy B <= 2!
        #    Check two distinct valid words of signature (7, 11) built from (2,1) and (1,1):
        #    3*(2,1) + 1*(1,1) => K=7, S=3*3+2=11!
        "exp_7_11": ([(2, 1), (2, 1), (2, 1), (1, 1)], [(2, 1), (1, 1), (2, 1), (2, 1)]),
        # 3. Near-log2(3) contracting (5, 8), D = +13 > 0, tiny discrepancy B = 1!
        #    2*(2,1) + 1*(1,1) => K=5, S=8!
        "con_5_8": ([(2, 1), (2, 1), (1, 1)], [(1, 1), (2, 1), (2, 1)]),
        # 4. Strictly contracting high-excess (2, 5), D = +23 > 0, C < D (ZERO x_min floor!), 68.1% unrestricted!
        "scon_2_5": ([(1, 2), (1, 1)], [(1, 1), (1, 2)]),
        # 5. Strictly contracting high-excess (2, 6), D = +55 > 0, C < D (ZERO x_min floor!), 71.9% unrestricted!
        "scon_2_6": ([(1, 3), (1, 1)], [(1, 1), (1, 3)]),
        # 6. Strictly contracting (3, 7), D = 128 - 27 = +101 > 0, C < D (ZERO x_min floor!)
        "scon_3_7": ([(1, 3), (2, 1)], [(2, 1), (1, 3)]),
    }
    info = {}
    for name, (A, B) in pairs.items():
        kA, sA, DA, CA = circuit_odds(A), circuit_steps(A), cut_den(A), circuit_offset(A)
        kB, sB, DB, CB = circuit_odds(B), circuit_steps(B), cut_den(B), circuit_offset(B)
        assert kA == kB and sA == sB and DA == DB and CA != CB and DA != 0
        assert len(A) == len(B)
        a, b = 1 << sA, 3 ** kA
        # Test exact formula for all eps of length 4
        M = 4
        GM = geom_pow(a, b, M)
        for mask in range(1 << M):
            eps = [bool((mask >> i) & 1) for i in range(M)]
            T = comp_pair_word(A, B, eps)
            DT, CT = cut_den(T), circuit_offset(T)
            P = bit_weight(a, b, eps)
            D0_exp = DA * (a ** M + b ** M)
            C0_exp = (b ** M) * CA + (a ** M) * CB - DA * (CB - CA) * P
            assert DT == GM * D0_exp
            assert CT == GM * C0_exp
            assert min(CA, CB) * (a ** M + b ** M) <= C0_exp <= max(CA, CB) * (a ** M + b ** M)
        regime = "EXPANDING (0-floor)" if DA < 0 else (
            "STRICT-CONTRACTING (0-floor)" if max(CA, CB) < DA else "GEN-CONTRACTING (Wave17D)"
        )
        print(f"  {name:10s}: (k,s)=({kA},{sA}), len={len(A)}, D={DA}, C(A)={CA}, C(B)={CB}, "
              f"slope={sA/kA:.4f}, {regime}")
        info[name] = {"A": A, "B": B, "k": kA, "s": sA, "D": DA, "CA": CA, "CB": CB}
    return info


def verify_rfold_balanced() -> None:
    print("\n=== Pillar 2b: General r-Fold Balanced Aperiodic Verification ===")
    A = [(2, 1), (2, 1), (2, 1), (1, 1)]
    B = [(2, 1), (1, 1), (2, 1), (2, 1)]
    k, s = circuit_odds(A), circuit_steps(A)
    a, b = 1 << s, 3 ** k
    # r = 3, c = 1, M = 4
    E = [
        [True, False, False, True],
        [False, True, False, False],
        [False, False, True, False],
    ]
    # Check column sums = 1
    M = 4
    for j in range(M):
        assert sum(1 for row in E if row[j]) == 1
    T = []
    for row in E:
        T.extend(block_word(A, B, row))
    GM = geom_pow(a, b, M)
    DT, CT = cut_den(T), circuit_offset(T)
    assert DT % GM == 0 and CT % GM == 0
    # Check convex ratio bound
    D0 = DT // GM
    C0 = CT // GM
    G_r = geom_pow(a ** M, b ** M, len(E))
    assert D0 == cut_den(A) * G_r
    assert min(circuit_offset(A), circuit_offset(B)) * G_r <= C0 <= max(circuit_offset(A), circuit_offset(B)) * G_r
    print(f"  r=3, c=1, M=4: GM={GM} divides both D(T) and C(T); D0/G_r={D0//G_r}, "
          f"C0/G_r in [{min(circuit_offset(A), circuit_offset(B))}, {max(circuit_offset(A), circuit_offset(B))}]")


def check_sign_pos(K: int, S: int) -> bool:
    return K * LOG3_HI < S * LOG2_LO


def check_up_enc(K: int, S: int) -> bool:
    return (S - 1) * LOG2_HI < K * LOG3_LO


def compute_ologk_thresholds(pairs_info: dict[str, dict]) -> None:
    print("\n=== Pillar 2/3: Exact O(log K) Bounded-Discrepancy Aperiodic & Thue-Morse Thresholds ===")
    signatures = [
        ("q_13", 190537, 301994),
        ("nonconv_200k", 200000, 316993),
        ("nonconv_1M", 1000000, 1584963),
        ("q_21+q_22", 72057431991, 114208327604),
        ("q_23", 137528045312, 217976794617),
    ]
    for sig_name, K, S in signatures:
        assert check_sign_pos(K, S) and check_up_enc(K, S)

    # For expanding {A, B} with D < 0 (so a = 2^s < 3^k = b):
    # |D0| = |D(A)| * (a^M + b^M) <= 2 * |D(A)| * b^M
    # |C0| <= max(CA, CB) * (a^M + b^M) <= 2 * max(CA, CB) * b^M
    # Condition: G * (|D0| * K + |C0|) * 2^(B + 1) < 3^(2 M k) = b^(2M)
    # Stronger sufficient condition (independent of eps!):
    # G * (2 * |D(A)| * K + 2 * max(CA, CB)) * 2^(B + 1) < b^M = 3^(M * k)
    # Wait: even sharper using a^M + b^M < 2 * b^M:
    # G * (|D(A)| * K + max(CA, CB)) * 2^(B + 2) < 3^(M * k) !!
    # (Since a^M + b^M <= 2 * b^M, so (|D0|*K + |C0|) <= 2 * (|D(A)|*K + maxC) * b^M,
    #  and dividing both sides by b^M gives G * (|D(A)|*K + maxC) * 2^(B + 2) < b^M = 3^(M*k)!)
    for pname in ["exp_4_6", "exp_7_11", "con_5_8"]:
        p = pairs_info[pname]
        k, s, DA, CA, CB = p["k"], p["s"], p["D"], p["CA"], p["CB"]
        maxC = max(CA, CB)
        print(f"\n  Pair {pname} (k={k}, s={s}, D={DA}, maxC={maxC}):")
        for sig_name, K, S in signatures:
            G = 82 * K + 1
            # For Bresenham complement (Kx, Sx) = (K - 2Mk, S - 2Ms):
            # Bfit: Sx * K <= Kx * S + (B - 1) * K
            # Need smallest M and B >= 1 satisfying both Bfit and threshold
            found_M = None
            for M in range(1, 200):
                kt = 2 * M * k
                st = 2 * M * s
                kx, sx = K - kt, S - st
                if kx <= 0 or 3 * kx >= 2 * sx or 3 * sx > 5 * kx:
                    continue
                # Minimal B >= 1 with sx * K <= kx * S + (B - 1) * K
                diff = sx * K - kx * S
                Bdisc = 1 if diff <= 0 else (diff + K - 1) // K + 1
                aM = (1 << (M * s))
                bM = 3 ** (M * k)
                lhs = G * (abs(DA) * K + maxC) * (aM + bM) * (1 << (Bdisc + 1))
                rhs = 3 ** (2 * M * k)
                if lhs < rhs:
                    # Also check the simplified eps-free bound for expanding pairs
                    if DA < 0:
                        lhs_simp = G * (abs(DA) * K + maxC) * (1 << (Bdisc + 2))
                        rhs_simp = 3 ** (M * k)
                        if lhs_simp < rhs_simp:
                            found_M = (M, Bdisc, kt, 2 * sx - 3 * kx - 1)
                            break
                    else:
                        found_M = (M, Bdisc, kt, 2 * sx - 3 * kx - 1)
                        break
            # Also find smallest Thue-Morse level n (M = 2^(n-1), word = thueMorseWord A B n)
            found_tm = None
            for n in range(2, 12):
                M = 1 << (n - 1)
                kt = 2 * M * k
                st = 2 * M * s
                kx, sx = K - kt, S - st
                if kx <= 0 or 3 * kx >= 2 * sx or 3 * sx > 5 * kx:
                    continue
                diff = sx * K - kx * S
                Bdisc = 1 if diff <= 0 else (diff + K - 1) // K + 1
                aM = (1 << (M * s))
                bM = 3 ** (M * k)
                lhs = G * (abs(DA) * K + maxC) * (aM + bM) * (1 << (Bdisc + 1))
                rhs = 3 ** (2 * M * k)
                if lhs < rhs:
                    if DA < 0:
                        lhs_simp = G * (abs(DA) * K + maxC) * (1 << (Bdisc + 2))
                        rhs_simp = 3 ** (M * k)
                        if lhs_simp < rhs_simp:
                            found_tm = (n, M, Bdisc, kt, 2 * sx - 3 * kx - 1)
                            break
                    else:
                        found_tm = (n, M, Bdisc, kt, 2 * sx - 3 * kx - 1)
                        break
            print(f"    {sig_name:13s}: compPair M={found_M[0]} (2^{found_M[0]} aperiodic words, "
                  f"K(T)={found_M[2]}, B={found_M[1]}, comp>=2^{found_M[3]}); "
                  f"TM n={found_tm[0]} (K(T)={found_tm[3]}, B={found_tm[2]})")


def compute_unrestricted_thresholds(pairs_info: dict[str, dict]) -> None:
    print("\n=== Pillar 2c: Unrestricted Arbitrary-Parity-Word Linear-Density Aperiodic Exclusions ===")
    # For contracting scon_2_5 (k=2, s=5, D=23, CA=11, CB=7):
    # |D0| + 2|C0| <= (23 + 22) * (32^M + 9^M) < 90 * 32^M (since 9^M <= 32^M, so 32^M + 9^M <= 2 * 32^M,
    # coeff <= 2 * (23 + 22) = 90)
    # Wait: even tighter: 32^M + 9^M <= 2 * 32^M, so
    # G * (|D0| + 2|C0|) * 2^(S - K) < 2 * 2^(6M) * 3^(4M)
    # Suffices: G * 90 * 32^M * 2^(S - K) < 2 * 2^(6M) * 3^(4M)
    # <=> G * 45 * 2^(S - K) < (2 * 81)^M = 162^M !!
    #
    # For contracting scon_2_6 (k=2, s=6, D=55, CA=19, CB=7):
    # |D0| + 2|C0| <= (55 + 38) * (64^M + 9^M) <= 186 * 64^M
    # Suffices: G * 93 * 2^(S - K) < (4 * 81)^M = 324^M !!
    #
    # For expanding exp_4_6 (k=4, s=6, D=-17, CA=227, CB=659):
    # |D0| + 2|C0| <= (17 + 1318) * (64^M + 81^M) <= 2670 * 81^M
    # Suffices: G * 1335 * 2^(S - K) < (16 * 81)^M = 1296^M !!
    configs = [
        ("scon_2_5", 45, 162, 4, 6),
        ("scon_2_6", 93, 324, 4, 8),
        ("exp_4_6", 1335, 1296, 8, 4),
    ]
    for name, coeff, base, kt_mult, ex_mult in configs:
        # Pure-rational all-K threshold:
        # Need (K^9 + 1) * coeff < 2^(K / 1000) for K >= 190537
        assert (191000 ** 9 + 1) * coeff < (1 << 190)
        # Need 2^586 < base^thresh, with thresh * K <= 1000 * M
        thresh = 1
        while (1 << 586) >= base ** thresh:
            thresh += 1
        frac_fixed = (kt_mult * thresh) / 1000.0
        frac_free = 1.0 - frac_fixed
        ex_frac = (ex_mult * thresh) / 1000.0
        print(f"  {name:10s}: coeff={coeff}, base={base}, all-K thresh={thresh}/1000 "
              f"(1000*M >= {thresh}*K), K(T)/K >= {frac_fixed:.3%}, "
              f"UNRESTRICTED = {frac_free:.3%}, excess-halvings = {ex_frac:.3f}K (budget 0.585K)")

    # Exact T13 witnesses for scon_2_5 (68.1% unrestricted, ZERO x_min floor!) and exp_4_6 (54.7% unrestricted, ZERO x_min floor!)
    print("\n  Exact T13 Unrestricted Aperiodic Witnesses (2^M subwords x exponential complements):")
    signatures = [
        ("q_13", 190537, 301994),
        ("nonconv_200k", 200000, 316993),
        ("nonconv_1M", 1000000, 1584963),
        ("q_23", 137528045312, 217976794617),
    ]
    for name, coeff, base, kt_mult, ex_mult in [("scon_2_5", 45, 162, 4, 6), ("scon_2_6", 93, 324, 4, 8), ("exp_4_6", 1335, 1296, 8, 4)]:
        p = pairs_info[name]
        k, s = p["k"], p["s"]
        print(f"    [{name}]:")
        for sig_name, K, S in signatures:
            # Find e such that (82 * K + 1) * coeff < 2^e
            val = (82 * K + 1) * coeff
            e = val.bit_length()
            assert val < (1 << e)
            # Need 2^(e + S - K) < base^M
            # Exact log check:
            # base = 2^u * 3^v:
            #   162 = 2^1 * 3^4
            #   324 = 2^2 * 3^4
            #   1296 = 2^4 * 3^4
            u = {162: 1, 324: 2, 1296: 4}[base]
            v = 4
            # Need 2^(e + S - K - u*M) < 3^(v*M)
            # Certified via: (e + S - K - u*M) * LOG2_HI < (v*M) * LOG3_LO
            num = (e + S - K) * LOG2_HI
            den = u * LOG2_HI + v * LOG3_LO
            M = num // den + 1
            assert (e + S - K - u * M) * LOG2_HI < (v * M) * LOG3_LO
            kx = K - 2 * M * k
            sx = S - 2 * M * s
            m_comp = min(sx - kx - 1, kx - 3)
            assert kx >= 3 and kx + 1 <= sx and m_comp > 0
            print(f"      {sig_name:13s}: e={e}, M={M} (2^{M} aperiodic subwords, K(T)={2*M*k} = {2*M*k/K:.2%}), "
                  f"comp>=2^{m_comp} (total >= 2^{M + m_comp})")


def find_deletion_countermodels() -> None:
    print("\n=== Pillar 3: Test 9 Deletion Countermodels (3n + d & 3n - 1) ===")
    # 1. Aperiodic compPairWord with M = 2, eps = [False, True] -> [A, B, B, A]
    #    Use small expanding or contracting pair!
    #    For A = [(1, 2), (1, 1)] (K=2, S=5), B = [(1, 1), (1, 2)] (K=2, S=5):
    #    compPairWord A B [False, True] = [A, B, B, A] has K=8, S=20, D=2^20 - 3^8 = 1042015 > 0.
    #    Better: smaller word with compPairWord A B [False] = [A, B] (M=1) or [False, True] (M=2)!
    #    For a coprime DPath d x w x with w = X' ++ compPairWord A B [False, True]:
    #    Take A = [(2, 1), (1, 1)]? Wait: K=3, S=5. B = [(1, 1), (2, 1)] (K=3, S=5, D=+5).
    #    For M=1: T = [A, B] = [(2,1),(1,1),(1,1),(2,1)] (K=6, S=10).
    #    Even better: M=2, eps = [False, True] with A = [(1, 2), (1, 1)], B = [(1, 1), (1, 2)]?
    #    Let's check a concrete w = X' ++ T where T = compPairWord A B [False, True] (4 blocks, NOT a square!)
    #    Wait: for any w with cutDenZ w > 0, take d = cutDenZ w // gcd(cutDenZ w, circuitOffset w),
    #    x = circuitOffset w // gcd(cutDenZ w, circuitOffset w)!
    #    Then DPath d x w x ALWAYS EXISTS IF every intermediate state is a positive odd integer!
    #    Let's check!
    def check_dpath(d: int, x0: int, w: list[tuple[int, int]]):
        x = x0
        steps = []
        for r, f in w:
            if (x + d) % (1 << r) != 0:
                return None
            a = (x + d) // (1 << r)
            if a <= 0:
                return None
            num = (3 ** r) * a - d
            if num <= 0 or num % (1 << f) != 0:
                return None
            y = num // (1 << f)
            if y % 2 != 1:
                return None
            steps.append((x, y, a, r, f))
            x = y
        if x != x0:
            return None
        return steps

    candidates = [
        ("scon_2_5_TM2", [(2, 1)], comp_pair_word([(1, 2), (1, 1)], [(1, 1), (1, 2)], [False, True])),
        ("exp_4_6_M1", [(1, 3)], comp_pair_word([(3, 1), (1, 1)], [(1, 1), (3, 1)], [False])),
        ("con_3_5_TM2", [(1, 2)], comp_pair_word([(2, 1), (1, 1)], [(1, 1), (2, 1)], [False, True])),
        ("exp_4_6_TM2", [(1, 10)], comp_pair_word([(3, 1), (1, 1)], [(1, 1), (3, 1)], [False, True])),
    ]
    for label, Xp, T in candidates:
        w = Xp + T
        D = cut_den(w)
        C = circuit_offset(w)
        if D <= 0:
            continue
        g = gcd(D, C)
        d = D // g
        x = C // g
        steps = check_dpath(d, x, w)
        print(f"  {label:14s}: K={circuit_odds(w)}, S={circuit_steps(w)}, d={d}, x={x}, "
              f"coprime={gcd(x,d)==1}, valid_DPath={steps is not None}")
        if steps is not None and label in ("scon_2_5_TM2", "exp_4_6_M1"):
            for st in steps:
                print(f"    step x={st[0]} -> y={st[1]}, a={st[2]}, r={st[3]}, f={st[4]}")

    # 2. 3n - 1 Sign-Breaking for EXPANDING compPairWord:
    #    Can a pure expanding compPairWord carry a 3n - 1 cycle (D0 * (-x) = C0)?
    #    Let's check! On 3n - 1, any pure word T with D(T) < 0 and |D(T)| | C(T) gives an integer 3n - 1 cycle!
    #    Wait: for A = [(3, 1), (1, 1)], B = [(1, 1), (3, 1)] (K=4, S=6, D=-17):
    #    C(A) = 3*(27-8) + 16*(3-2) = 57 + 16 = 73? Let's check exact values!
    for name, (A, B) in [
        ("exp_4_6", ([(3, 1), (1, 1)], [(1, 1), (3, 1)])),
        ("exp_7_11", ([(2, 1), (2, 1), (2, 1), (1, 1)], [(2, 1), (1, 1), (2, 1), (2, 1)])),
    ]:
        DA, CA, CB = cut_den(A), circuit_offset(A), circuit_offset(B)
        print(f"  3n-1 check {name}: D={DA}, CA={CA}, CB={CB}, CA%|D|={CA%abs(DA)}, CB%|D|={CB%abs(DA)}")
    # Also check an expanding pair where BOTH A and B have 3n-1 rational cycles, or where compPairWord
    # has D0 | C0 (exact integer 3n - 1 cycle on an aperiodic compPairWord!!).
    # Wait: if A and B are TWO DIFFERENT words of the SAME expanding signature (k, s) that BOTH lie on
    # a 3n - 1 cycle (or even simpler: T = compPairWord A B eps where D(T) | C(T) on 3n - 1)!
    # WAIT A SECOND!! On 3n - 1, the 5-cycle is [⟨2, 1⟩] (K=2, S=3, D=-1, C=5).
    # The 17-cycle is [⟨4, 1⟩, ⟨3, 3⟩] (K=7, S=11, D=-139, C=2363 = 17*139).
    # What if we take A = [⟨2, 1⟩] ++ [⟨2, 1⟩] (no, same as B).
    # What about A = [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] (K=6, S=9) vs another (6, 9) word?
    # Even better: check if ANY expanding word T = compPairWord A B [False, True] has an exact 3n - 1
    # cycle (or rational 3n - 1 cycle D0 * (-x) = C0 with x = C0 / (-D0) > 0, and exact integer 3n - 1
    # cycle for block23 / block711)!
    # Wait: can we find an expanding pair A, B (same signature, A != B) where A and B BOTH satisfy
    # (-D(A)) | C(A) and (-D(A)) | C(B)?? Wait: if C(A) = x * (-D) and C(B) = x * (-D) with SAME x,
    # then C(A) = C(B), which gives Δ = 0 — wait: can two DISTINCT words A != B of same signature have
    # the SAME C(A) = C(B)? Even better: if C(A) = x₁ * (-D) and C(B) = x₂ * (-D) with x₁ != x₂,
    # then for 3n - 1:
    # A = [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] has K=6, S=9, D = 512 - 729 = -217, C = 5 * 217 = 1085 (x₁ = 5)
    # Wait: if D = -217, 217 = 7 * 31. On 3n - 1, every cycle has D | C; the only known 3n-1 cycles are 1, 5, 17!
    # Look at (14, 22): 2 * (7, 11) and 7 * (2, 3) have different K=14, S=22 vs 21.
    # For (2, 3) vs (7, 11): LCM(2, 7) = 14? No, 7 * (2, 3) = (14, 21) while 2 * (7, 11) = (14, 22).
    # For 3n - d (d > 0) or rational 3n - 1, D0 * (-x) = d * C0 ALWAYS has positive solution x = C0, d = -D0!
    # Let's check for exp_4_6: T = compPairWord A B [False, True], D0 < 0 < C0, so on 3n - (-D0) (negative d!),
    # x = C0 satisfies D0 * (-C0) = (-D0) * C0, AND on 3n - 1 specifically, block23 & block711 give exact
    # integer cycles (and we can ALSO check whether exp_4_6 or a (3,4)/(5,7) pair has a 3n-1 cycle with d=1!).
    # Wait: check if A = [⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩] etc. No, (1, 1) has x=1 on 3n+1, -1 on 3n-1!
    # WAIT A SECOND!!
    # On 3n - 1: 1 → (3*1 - 1)/2 = 1!!
    # Wait: for 3n - 1, x = 1 has circuit ⟨1, 0⟩? No, (3*1 - 1) = 2 = 2^1 * 1 (rise=∞? No, 1 is fixed by (3n-1)/2!).
    # In our Circuit notation (x - 1 = 2^r * a, 2^f * y - 1 = 3^r * a):
    # For x = 1: 1 - 1 = 0, so a = 0!
    # For x = 5: ⟨2, 1⟩ (K=2, S=3, D=-1, C=5).
    # For x = 17: [⟨4, 1⟩, ⟨3, 3⟩] (K=7, S=11, D=-139, C=2363 = 17*139).
    # What about [⟨4, 1⟩, ⟨3, 3⟩] (starting at 17) vs its ROTATION [⟨3, 3⟩, ⟨4, 1⟩] (starting at 41)!!
    # HOLD EVERYTHING!! STOP THE PRESSES!!
    # CHECK A = [⟨4, 1⟩, ⟨3, 3⟩] AND B = [⟨3, 3⟩, ⟨4, 1⟩]!!
    A17 = [(4, 1), (3, 3)]
    B17 = [(3, 3), (4, 1)]
    print(f"  17-cycle pair A17={A17}, B17={B17}:")
    print(f"    K={circuit_odds(A17)}, S={circuit_steps(A17)}, D={cut_den(A17)}, "
          f"C(A17)={circuit_offset(A17)} = {circuit_offset(A17)//139}*139, "
          f"C(B17)={circuit_offset(B17)} = {circuit_offset(B17)//139}*139!")
    assert circuit_offset(A17) == 17 * 139
    assert circuit_offset(B17) == 41 * 139
    # Wait: on 3n - 1, A17 goes 17 -> 41 -> 17 and B17 goes 41 -> 17 -> 41!
    # AND BOTH have D = -139, C(A17) = 17 * 139, C(B17) = 41 * 139 (DISTINCT!),
    # SO FOR EVERY M >= 1 AND EVERY eps in {0, 1}^M:
    # C0(A17, B17, eps) = b^M * 17 * 139 + a^M * 41 * 139 + 139 * (24 * 139) * P_eps
    # IS DIVISIBLE BY 139, AND for M = 1, eps = [False] (T = A17 ++ B17):
    # What is D0 and C0?!
    T17 = comp_pair_word(A17, B17, [False, True])
    DT17, CT17 = cut_den(T17), circuit_offset(T17)
    g17 = gcd(abs(DT17), CT17)
    print(f"    compPairWord A17 B17 [F, T]: D={DT17}, C={CT17}, gcd={g17}, 139|gcd={g17 % 139 == 0}")


def compute_honest_entropy_wall() -> None:
    print("\n=== Honest Wall: Entropy / Density Gap of Exponential Aperiodic Family ===")
    # A compPairWord A B eps of length 2Mk has 2^M choices out of ~2^(2Mk) binary parity strings (or > 2^(2Mk*0.585) words).
    # For k = 4 (exp_4_6): 2^M out of 2^(8M) parity patterns -> density <= 2^(-7M).
    # For k = 2 (scon_2_5): 2^M out of 2^(4M) -> density <= 2^(-3M).
    # At M = c * log2(K), number of starting positions is K, so union-bound probability of hitting ANY
    # compPairWord of length 2Mk in a random word of length K is <= K * 2^M / 2^(2Mk) = K * 2^(-(2k-1)M) << 1!
    for k in [2, 4, 7]:
        # Since M >= (log3(K^2)) / k ~ 2 * log3(K) / k, (2k - 1) * M ~ (4 - 2/k) * log3(K) > 2 * log2(K)
        print(f"  k={k}: 2^M choices in length 2Mk -> 2^M / 2^(2Mk) = 2^(-{2*k-1} M); "
              f"for M = 10, 2^10 = {1<<10} vs 2^{20*k} = {1<<(20*k)}")


if __name__ == "__main__":
    t0 = time.time()
    verify_pillar1_identities()
    info = verify_block_pairs()
    verify_rfold_balanced()
    compute_ologk_thresholds(info)
    compute_unrestricted_thresholds(info)
    find_deletion_countermodels()
    compute_honest_entropy_wall()
    print(f"\nCompleted all exact verifications in {time.time() - t0:.2f}s.")
