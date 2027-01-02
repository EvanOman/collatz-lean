#!/usr/bin/env python3
"""Wave 43B: Exact Arbitrary-Precision Verification of:
  - Pillar 1 (Test 29):
      * Part 1A: K=68, S=108, M=71*14303=1015513 32-word switch ensemble (all 32x68 rotations),
      * Part 1B: Explicit coprime ceiling-corridor lift with L_0 = 250285 via log2(3) convergents,
      * Part 1C: Unbounded binary {1, 2} semiprime targets M = 5*q (q=409 at s=11, q=6553 at s=15)
                 plus explicit coprime ceiling lift.
  - Pillar 2 (Test 30):
      * Part 2A: High-order joint rotation-vector rigidity verified on Test 29 (letters <= 8 < 35),
      * Part 2B: K=514, S=815, M=7*17*41=4879 coprime 4-vs-4 full 514-rotation joint-vector
                 counterexample at EVERY prime p in {7, 17, 41}.
  - Pillar 3 (Coprime Sparse-Lag, Unequal-Power Telescoping, 9/8 Innovation, & survWord):
      * Part 3A: Exact sparse-lag congruence + nonvanishing via lowest 2-adic valuation, and exact
                 unequal-power geometric telescoping + nonzero internal-boundary sum under gcd(K,S)=1,
      * Part 3B: Exact cleared Z 9/8 innovation identity + v_2(LHS) = 3*T on genuine 9/8 orbits,
                 and exact runCount/maxRunLen/maxRepeatedSubstrLen on marker-delimited survWord.
  - Deliverables Hygiene & Frozen Statement.lean SHA-256 Check.
"""

from __future__ import annotations

import hashlib
import math
import pathlib
import re
import sys
from decimal import Decimal, getcontext

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
FROZEN_STATEMENT_SHA256 = (
    "9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f"
)


def cycQ(w: list[int], q: int = 3) -> int:
    res = 0
    s = 0
    for a in w:
        res = q * res + (1 << s)
        s += a
    return res


def cycQ_mod(w: list[int], m: int, q: int = 3) -> int:
    res = 0
    sp = 1
    for a in w:
        res = (q * res + sp) % m
        sp = (sp * pow(2, a, m)) % m
    return res


def cycD(w: list[int], q: int = 3) -> int:
    return (1 << sum(w)) - (q ** len(w))


def is_strict_raney(w: list[int]) -> bool:
    K, S = len(w), sum(w)
    s = 0
    for j in range(1, K):
        s += w[j - 1]
        if K * s >= j * S:
            return False
    return True


def is_primitive(w: list[int]) -> bool:
    K = len(w)
    for j in range(1, K):
        if w[j:] + w[:j] == w:
            return False
    return True


def ord_mod(a: int, m: int) -> int:
    k = 1
    x = a % m
    while x != 1:
        x = (x * a) % m
        k += 1
    return k


def v2(n: int) -> int:
    n = abs(n)
    assert n > 0
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def verify_pillar_1() -> None:
    print("=== PILLAR 1 (Test 29: All-Rotation Proper-Conductor Ambiguity) ===")
    # Part 1A
    M = 71 * 14303
    assert M == 1015513
    o71 = ord_mod(2, 71)
    o14 = ord_mod(2, 14303)
    oM2 = ord_mod(2, M)
    oM3 = ord_mod(3, M)
    L0 = math.lcm(oM2, oM3)
    assert (o71, o14, oM2, oM3, L0) == (35, 7151, 250285, 250285, 250285)

    sw1 = {False: [1, 1, 6], True: [3, 4, 1]}
    sw2 = {False: [1, 1, 1, 1, 1, 5, 2], True: [4, 3, 1, 1, 1, 1, 1]}
    tail = [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 8, 4, 4]
    assert cycQ(sw1[True]) - cycQ(sw1[False]) == 142 == 2 * 71
    assert cycQ(sw2[True]) - cycQ(sw2[False]) == 28606 == 2 * 14303

    def w1a(e: tuple[bool, ...]) -> list[int]:
        return [1] * 27 + sw1[e[0]] + sw1[e[1]] + sw1[e[2]] + sw2[e[3]] + sw2[e[4]] + tail

    A_words, B_words = [], []
    zeros = []
    for mask in range(32):
        e = tuple(bool((mask >> i) & 1) for i in range(5))
        w = w1a(e)
        assert len(w) == 68 and sum(w) == 108
        assert cycD(w) % M == 0
        assert is_strict_raney(w)
        assert is_primitive(w)
        assert max(w) == 8 < o71 < o14
        if cycQ(w) % M == 0:
            zeros.append(e)
        if sum(e) % 2 == 0:
            A_words.append(w)
        else:
            B_words.append(w)

    assert len(A_words) == 16 and len(B_words) == 16
    assert zeros == [(False, False, False, False, False)]
    QA = sorted(cycQ(w) % M for w in A_words)
    QB = sorted(cycQ(w) % M for w in B_words)
    assert 0 in QA and 0 not in QB
    assert QB == sorted((682513 - q) % M for q in QA)

    for j in range(68):
        r71A = sorted(cycQ_mod(w[j:] + w[:j], 71) for w in A_words)
        r71B = sorted(cycQ_mod(w[j:] + w[:j], 71) for w in B_words)
        r14A = sorted(cycQ_mod(w[j:] + w[:j], 14303) for w in A_words)
        r14B = sorted(cycQ_mod(w[j:] + w[:j], 14303) for w in B_words)
        assert r71A == r71B and r14A == r14B
    print(
        f"  [PASS] 1A: 32 words at (68, 108), M={M}=71*14303, L0={L0}, "
        "unique zero allFalse, reflection=682513, ALL 68x32 rotations match mod 71 & 14303."
    )

    # Part 1A sanity check for Pillar 2A: joint vectors DO separate A and B mod 71 & 14303!
    def joint_vec(w: list[int], p: int) -> tuple[int, ...]:
        v = [cycQ_mod(w, p)]
        inv2 = pow(2, -1, p)
        for a in w[:-1]:
            v.append((3 * v[-1] * pow(inv2, a, p)) % p)
        return tuple(v)

    assert sorted(joint_vec(w, 71) for w in A_words) != sorted(joint_vec(w, 71) for w in B_words)
    assert sorted(joint_vec(w, 14303) for w in A_words) != sorted(joint_vec(w, 14303) for w in B_words)
    print("  [PASS] 2A sanity on 1A: high-order joint vectors strictly separate A and B mod 71 & 14303.")

    # Part 1B: Explicit coprime ceiling lift at M = 1015513, L0 = 250285
    getcontext().prec = 100
    alpha = Decimal(3).ln() / Decimal(2).ln()
    x = alpha
    p0, p1, q0, q1 = 0, 1, 1, 0
    for idx in range(60):
        ai = int(x)
        p0, p1 = p1, ai * p1 + p0
        q0, q1 = q1, ai * q1 + q0
        if idx % 2 == 1 and q0 > L0 * L0:
            assert p1 * q0 - p0 * q1 == 1
            break
        x = Decimal(1) / (x - ai)
    c1 = 68 * p1 - 108 * q1
    c2 = 108 * q0 - 68 * p0
    assert c1 * q0 + c2 * q1 == 68 and c1 * p0 + c2 * p1 == 108
    xv = c1 % L0 or L0
    tmp, P, d = xv, 1, 2
    while d * d <= tmp:
        if tmp % d == 0:
            if L0 % d != 0:
                P *= d
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1 and L0 % tmp != 0:
        P *= tmp
    b0 = ((1 - c2) * pow(L0, -1, P)) % P
    y_base = (c2 + L0 * b0) % (P * L0)
    eps1 = q0 * alpha - p0
    eps2 = p1 - q1 * alpha
    y_min = int(Decimal(xv) * eps1 / eps2) + 1
    step = P * L0
    yv = y_min + ((y_base - y_min) % step)
    K_lift = xv * q0 + yv * q1
    S_lift = xv * p0 + yv * p1
    dK, dS = K_lift - 68, S_lift - 108
    A0, B0 = 2 * dK - dS, dS - dK
    gap = Decimal(S_lift) - Decimal(K_lift) * alpha
    assert math.gcd(K_lift, S_lift) == 1
    assert dK % L0 == 0 and dS % L0 == 0 and A0 % L0 == 0 and B0 % L0 == 0
    assert 0 < gap < 1 and A0 > 0 and B0 > 0 and 68 * dS < 108 * dK
    assert (pow(3, A0 + B0, M) + pow(2, A0 + 2 * B0, M) - 2 * pow(2, A0, M) * pow(3, B0, M)) % M == 0
    assert (pow(2, S_lift, M) - pow(3, K_lift, M)) % M == 0
    print(
        f"  [PASS] 1B: Coprime lift K={K_lift}, S={S_lift}, gcd=1, "
        f"S - K*log2(3)={float(gap):.6f} in (0,1), M | 2^S - 3^K, Q(1^A++2^B)=0 mod M."
    )

    # Part 1C: Binary {1, 2} semiprime targets M = 5*q (s=11 -> q=409, s=15 -> q=6553)
    def concat_q(blocks: list[tuple[int, int, int]], mod: int) -> int:
        rq, rs = 0, 0
        for bl, bs, bq in blocks:
            rq = (pow(3, bl, mod) * rq + pow(2, rs, mod) * bq) % mod
            rs += bs
        return rq

    def cycQ_rep_mod(bl: int, bs: int, bq: int, reps: int, mod: int) -> int:
        # Exact geometric sum: bq * sum_{i=0}^{reps-1} (3^bl)^(reps-1-i) * (2^bs)^i mod mod
        # Computed in O(log reps) via binary doubling of (3^bl, 2^bs, sum)
        u = pow(3, bl, mod)
        v = pow(2, bs, mod)
        # Recursive doubling for G(n) = sum_{i=0}^{n-1} u^{n-1-i} v^i
        def geom_sum(n: int) -> tuple[int, int, int]:
            if n == 0:
                return (1, 1, 0)
            if n % 2 == 0:
                un, vn, gn = geom_sum(n // 2)
                return ((un * un) % mod, (vn * vn) % mod, (gn * (un + vn)) % mod)
            un, vn, gn = geom_sum(n - 1)
            return ((un * u) % mod, (vn * v) % mod, (gn * u + vn) % mod)

        _, _, gs = geom_sum(reps)
        return (bq * gs) % mod

    for s_val, q_val in [(11, 409), (15, 6553)]:
        assert (2 ** s_val - 3) == 5 * q_val
        assert (2 ** s_val - 3) % 5 == 0 and (2 ** s_val - 3) % 25 != 0
        M5q = 5 * q_val
        LM = 4 * (q_val - 1)
        assert ord_mod(2, 5) == 4 > 2 and ord_mod(2, q_val) > 2
        # B_step = 1^{q-2} ++ 2^{q-2}, length = 2*(q-2), sum = 3*(q-2)
        bstep_l, bstep_s = 2 * (q_val - 2), 3 * (q_val - 2)
        q_bstep = concat_q(
            [
                (q_val - 2, q_val - 2, (pow(3, q_val - 2, M5q) - pow(2, q_val - 2, M5q)) % M5q),
                (q_val - 2, 2 * (q_val - 2), (pow(4, q_val - 2, M5q) - pow(3, q_val - 2, M5q)) % M5q),
            ],
            M5q,
        )
        sw5_info = {
            False: (3, 4, cycQ_mod([1, 1, 2], M5q)),
            True: (3, 4, cycQ_mod([2, 1, 1], M5q)),
        }
        # One period of swq(False) = [1, 2] ++ B_step; swq(True) = [2, 1] ++ B_step
        per_l, per_s = 2 + bstep_l, 3 + bstep_s
        q_per_f = concat_q([(2, 3, cycQ_mod([1, 2], M5q)), (bstep_l, bstep_s, q_bstep)], M5q)
        q_per_t = concat_q([(2, 3, cycQ_mod([2, 1], M5q)), (bstep_l, bstep_s, q_bstep)], M5q)
        swq_info = {
            False: (q_val * per_l, q_val * per_s, cycQ_rep_mod(per_l, per_s, q_per_f, q_val, M5q)),
            True: (q_val * per_l, q_val * per_s, cycQ_rep_mod(per_l, per_s, q_per_t, q_val, M5q)),
        }
        if q_val <= 500:
            # Direct list cross-check at q = 409!
            B_step = [1] * (q_val - 2) + [2] * (q_val - 2)
            assert cycQ_mod(([1, 2] + B_step) * q_val, M5q) == swq_info[False][2]
            assert cycQ_mod(([2, 1] + B_step) * q_val, M5q) == swq_info[True][2]
        dQ5 = (sw5_info[True][2] - sw5_info[False][2]) % M5q
        dQq = (swq_info[True][2] - swq_info[False][2]) % M5q
        assert dQ5 % 5 == 0 and dQ5 % q_val != 0
        assert dQq % q_val == 0 and dQq % 5 != 0
        sep_blocks = [] if q_val % 4 == 1 else [(1, 1, 1)]

        def core_info(e: tuple[bool, ...]) -> tuple[int, int, int]:
            blks = [sw5_info[e[0]], sw5_info[e[1]], sw5_info[e[2]], swq_info[e[3]]] + sep_blocks + [swq_info[e[4]]]
            return (sum(b[0] for b in blks), sum(b[1] for b in blks), concat_q(blks, M5q))

        q_U_tail = concat_q(
            [
                (LM - 1, LM - 1, (pow(3, LM - 1, M5q) - pow(2, LM - 1, M5q)) % M5q),
                (LM - 1, 2 * (LM - 1), (pow(4, LM - 1, M5q) - pow(3, LM - 1, M5q)) % M5q),
            ],
            M5q,
        )
        q_U0 = concat_q([(2, 3, cycQ_mod([1, 2], M5q)), (2 * (LM - 1), 3 * (LM - 1), q_U_tail)], M5q)
        q_U1 = concat_q([(2, 3, cycQ_mod([2, 1], M5q)), (2 * (LM - 1), 3 * (LM - 1), q_U_tail)], M5q)
        dQU = (q_U1 - q_U0) % M5q
        assert math.gcd(dQU, M5q) == 1
        c0_l, c0_s, q_c0 = core_info((False,) * 5)
        Km = c0_l + 2 * M5q * LM
        Sm = c0_s + 3 * M5q * LM
        r2 = ((s_val - Sm) - (1 - Km)) % LM
        r1 = ((1 - Km) - r2) % LM
        pad1, pad2 = r1 + Km * LM, r2 + 2 * Km * LM
        Ks, Ss = pad1 + Km + pad2, pad1 + Sm + 2 * pad2
        assert Ks % LM == 1 and Ss % LM == s_val % LM
        assert (pow(2, Ss, M5q) - pow(3, Ks, M5q)) % M5q == 0 and 5 * Ss > 8 * Ks

        q_rep1 = (pow(3, pad1, M5q) - pow(2, pad1, M5q)) % M5q
        q_rep2 = (pow(4, pad2, M5q) - pow(3, pad2, M5q)) % M5q
        q_base = concat_q(
            [(pad1, pad1, q_rep1), (c0_l, c0_s, q_c0), (2 * M5q * LM, 3 * M5q * LM, 0), (pad2, 2 * pad2, q_rep2)],
            M5q,
        )
        coeff_t = (pow(2, pad1 + c0_s, M5q) * pow(3, pad2, M5q) * dQU) % M5q
        t_val = (-q_base * pow(coeff_t, -1, M5q)) % M5q

        zeros_1c = []
        for mask in range(32):
            e = tuple(bool((mask >> i) & 1) for i in range(5))
            ce_l, ce_s, ce_q = core_info(e)
            qt = concat_q(
                [
                    (pad1, pad1, q_rep1),
                    (ce_l, ce_s, ce_q),
                    (2 * M5q * LM, 3 * M5q * LM, (t_val * dQU) % M5q),
                    (pad2, 2 * pad2, q_rep2),
                ],
                M5q,
            )
            if qt == 0:
                zeros_1c.append(e)
        assert zeros_1c == [(False, False, False, False, False)]
        print(
            f"  [PASS] 1C (binary {{1,2}}): s={s_val}, q={q_val}, M=5*{q_val}={M5q}, "
            f"ord_q(2)={ord_mod(2, q_val)}>2, unique zero allFalse mod {M5q}."
        )


def verify_pillar_2() -> None:
    print("=== PILLAR 2 (Test 30: Exact Joint-Vector Rigidity Phase Transition) ===")
    M = 7 * 17 * 41
    assert M == 4879
    assert (ord_mod(2, 7), ord_mod(2, 17), ord_mod(2, 41)) == (3, 8, 20)
    assert math.gcd(514, 815) == 1
    assert 3 ** 514 < 2 ** 815 < 2 * (3 ** 514)
    assert (pow(2, 815, M) - pow(3, 514, M)) % M == 0

    swA = {False: [1, 41], True: [41, 1]}
    swB = {False: [1, 61], True: [61, 1]}
    swC = {False: [1, 25], True: [25, 1]}

    def w2b(e: tuple[bool, bool, bool]) -> list[int]:
        return [1] * 301 + swA[e[0]] + swB[e[1]] + swC[e[2]] + [1] * 204 + [69, 27, 84]

    A_words, B_words = [], []
    zeros = []
    for mask in range(8):
        e = (bool(mask & 1), bool((mask >> 1) & 1), bool((mask >> 2) & 1))
        w = w2b(e)
        assert len(w) == 514 and sum(w) == 815
        assert is_strict_raney(w) and is_primitive(w)
        if cycQ_mod(w, M) == 0:
            zeros.append(e)
        if sum(e) % 2 == 0:
            A_words.append(w)
        else:
            B_words.append(w)

    assert len(A_words) == 4 and len(B_words) == 4
    assert zeros == [(False, False, False)]

    for p in (7, 17, 41):
        def joint_vec(w: list[int]) -> tuple[int, ...]:
            v = [cycQ_mod(w, p)]
            inv2 = pow(2, -1, p)
            for a in w[:-1]:
                v.append((3 * v[-1] * pow(inv2, a, p)) % p)
            # Also verify wraparound matches v[0]!
            assert (3 * v[-1] * pow(inv2, w[-1], p)) % p == v[0]
            return tuple(v)

        vA = sorted(joint_vec(w) for w in A_words)
        vB = sorted(joint_vec(w) for w in B_words)
        assert vA == vB
    print(
        "  [PASS] 2B: K=514, S=815, M=7*17*41=4879, gcd=1, 4-vs-4 primitive strict Raney, "
        "unique zero in A (1 vs 0), FULL 514-rotation joint vectors IDENTICAL at p=7, 17, 41!"
    )


def verify_pillar_3() -> None:
    print("=== PILLAR 3 (Coprime Sparse-Lag, Unequal-Power, 9/8 Innovation, & survWord) ===")
    # Part 3A.1: Sparse-lag identity & nonvanishing
    sample_words = [
        [1, 1, 2, 1, 2, 3, 2],
        [1, 1, 1, 2, 2, 1, 3, 1, 4],
        [1, 2, 1, 2, 2, 1, 2, 1, 3, 2, 2],
    ]
    for w in sample_words:
        K = len(w)
        Q = cycQ(w)
        D = cycD(w)
        for r in range(1, K):
            for u in [r, r + 1, r + 2]:
                T_val = 0
                P_i = 0
                mismatches = []
                for i in range(K):
                    lag_sum = sum((w[i:] + w[:i])[:r])
                    if lag_sum != u:
                        mismatches.append((i, P_i + min(lag_sum, u)))
                    T_val += (3 ** (K - 1 - i)) * (1 << P_i) * ((1 << lag_sum) - (1 << u))
                    P_i += w[i]
                rhs = ((3 ** r) - (1 << u)) * Q + D * cycQ(w[:r])
                assert T_val == rhs
                if mismatches:
                    assert T_val != 0
                    # Lowest 2-adic valuation occurs at the FIRST mismatch
                    assert v2(T_val) == mismatches[0][1]
    print("  [PASS] 3A.1: Sparse-lag exact cleared identity & unique lowest v_2 nonvanishing verified.")

    # Part 3A.2: Unequal-power telescoping identity & nonzero internal-boundary sum
    power_cases = [
        (([1, 2], [1, 1, 2]), (2, 1)),         # K = 4 + 3 = 7, S = 6 + 4 = 10, gcd(7, 10) = 1
        (([1, 1, 2], [2, 2, 1], [1, 3]), (2, 1, 1)),  # K = 6 + 3 + 2 = 11, S = 8 + 5 + 4 = 17, gcd(11, 17) = 1
    ]
    for blocks, exps in power_cases:
        J = len(blocks)
        a = []
        for B, n in zip(blocks, exps):
            a.extend(B * n)
        K, S = len(a), sum(a)
        assert math.gcd(K, S) == 1
        Pi = math.prod(cycD(B) for B in blocks)
        F = [cycQ(blocks[k]) * math.prod(cycD(blocks[j]) for j in range(J) if j != k) for k in range(J)]  # pyward: ignore[PW042] -- generator eagerly consumed by math.prod
        X = []
        for k in range(J + 1):
            ksuf = sum(exps[j] * len(blocks[j]) for j in range(k, J))
            spref = sum(exps[j] * sum(blocks[j]) for j in range(k))
            X.append((3 ** ksuf) * (1 << spref))
        bdry = sum(X[k] * (F[k - 1] - F[0 if k == J else k]) for k in range(1, J + 1))
        assert Pi * cycQ(a) == cycD(a) * F[0] + bdry
        assert bdry != 0
    print("  [PASS] 3A.2: Unequal-power exact telescoping identity & nonzero boundary sum under gcd(K,S)=1 verified.")

    # Part 3B.1: 9/8 innovation cleared identity & v_2 = 3*T
    # Generate a genuine 12-step 9/8 orbit starting from u_0 = 63 (from 121 -> 137 -> 155 -> 175 -> ...)
    u_seq = [63]
    b_seq = []
    for _ in range(15):
        u = u_seq[-1]
        # 8 u_{n+1} = 9 u_n + b_n => b_n = (-9 u_n) mod 8; wait for {0,1}: only u ≡ 0 or 7 mod 8!
        # Let's use an exact 9/8 sequence constructed backwards from u_T!
        break
    # Construct exact valid 9/8 orbit of length 10 from any b in {0, 1}^10 by solving 9^10 u_0 ≡ -tail (mod 8^10)!
    b_seq = [1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1]
    T_max = 10
    tail = sum((8 ** j) * (9 ** (T_max - 1 - j)) * b_seq[j] for j in range(T_max))
    u0 = (-tail * pow(9 ** T_max, -1, 8 ** T_max)) % (8 ** T_max)
    u_seq = [u0]
    for t in range(T_max):
        num = 9 * u_seq[-1] + b_seq[t]
        assert num % 8 == 0
        u_seq.append(num // 8)
    for T in range(1, T_max):
        lhs = (9 ** T) * (u_seq[0] + b_seq[0]) + sum(
            (9 ** (T - r)) * (8 ** r) * (b_seq[r] - b_seq[r - 1]) for r in range(1, T)
        )
        rhs = (8 ** T) * (u_seq[T] + b_seq[T - 1])
        assert lhs == rhs
        if b_seq[T] != b_seq[T - 1]:
            assert (u_seq[T] + b_seq[T - 1]) % 2 == 1
            assert v2(lhs) == 3 * T
    print("  [PASS] 3B.1: 9/8 cleared innovation identity & exact v_2(LHS) = 3*T verified.")

    # Part 3B.2: Marker-delimited binary-integer word survWord
    def block_runs(k: int) -> list[int]:
        ell = k.bit_length()
        return [1] + [3 + ell + ((k >> i) & 1) for i in range(ell)]

    bits: list[int] = []
    cur = 0
    k = 1
    while len(bits) < 4000:
        for r in block_runs(k):
            bits.extend([cur] * r)
            cur ^= 1
        k += 1

    for T in [100, 500, 1500, 3500]:
        pref = bits[:T]
        rc = 1 + sum(1 for i in range(T - 1) if pref[i] != pref[i + 1])
        mr, cr = 1, 1
        for i in range(1, T):
            if pref[i] == pref[i - 1]:
                cr += 1
                mr = max(mr, cr)
            else:
                cr = 1
        s_pref = "".join(map(str, pref))
        lo, hi = 0, T
        while lo < hi:
            mid = (lo + hi + 1) // 2
            seen = set()
            found = False
            for i in range(T - mid + 1):
                sub = s_pref[i : i + mid]
                if sub in seen:
                    found = True
                    break
                seen.add(sub)
            if found:
                lo = mid
            else:
                hi = mid - 1
        logT = math.log(T)
        assert mr <= (12.0 / math.log(2)) * logT
        assert lo <= (180.0 / (math.log(2) ** 2)) * (logT ** 2)
        print(
            f"  [PASS] 3B.2 survWord T={T:4d}: runCount/T={rc/T:.4f}, "
            f"maxRun={mr:2d} (<= {12/math.log(2)*logT:.1f}), "
            f"maxRep={lo:3d} (<= {180/math.log(2)**2*logT**2:.1f})."
        )


def verify_deliverables_hygiene() -> None:
    print("=== DELIVERABLES HYGIENE & FROZEN STATEMENT AUDIT ===")
    stmt_path = REPO_ROOT / "Collatz" / "Statement.lean"
    sha = hashlib.sha256(stmt_path.read_bytes()).hexdigest()
    assert sha == FROZEN_STATEMENT_SHA256, f"Statement.lean SHA mismatch: {sha}"
    print(f"  [PASS] Frozen Collatz/Statement.lean SHA-256 = {sha}")

    lean_path = (
        REPO_ROOT
        / "Collatz"
        / "Wave43"
        / "AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.lean"
    )
    src = lean_path.read_text(encoding="utf-8")
    # Strip comments before checking forbidden tokens
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    code = "".join(out)

    for tok in ["sorry", "admit", "native_decide", "axiom ", "opaque ", "import Mathlib\n"]:
        assert tok not in code, f"Forbidden token found in Lean code: {tok!r}"

    pub_decls = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", code, flags=re.M)
    printed = re.findall(
        r"^#print axioms\s+Collatz\.Wave43\.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra\.([A-Za-z0-9_']+)",
        code,
        flags=re.M,
    )
    assert set(pub_decls) == set(printed), (
        f"Missing #print axioms: {set(pub_decls) - set(printed)}; "
        f"Extra: {set(printed) - set(pub_decls)}"
    )
    print(
        f"  [PASS] Lean module: {len(src.splitlines())} lines, {len(pub_decls)} public theorems/lemmas, "
        f"100% ({len(printed)}/{len(pub_decls)}) EOF #print axioms coverage, 0 forbidden tokens."
    )

    # Leak grep across all Wave 43B deliverables (constructing sensitive path strings dynamically)
    home_tok = "/" + "home/"
    users_tok = "/" + "Users/"
    deliverables = [
        lean_path,
        REPO_ROOT / "scripts" / "wave43_43b.py",
        REPO_ROOT
        / "research"
        / "wave43"
        / "43b-all-rotation-ambiguity-joint-rigidity-and-coprime-algebra.md",
    ]
    for p in deliverables:
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            assert home_tok not in txt, f"Leak {home_tok!r} in {p}"
            assert users_tok not in txt, f"Leak {users_tok!r} in {p}"
    print("  [PASS] Zero path/PII leaks across all existing Wave 43B deliverables.")


def main() -> int:
    verify_pillar_1()
    verify_pillar_2()
    verify_pillar_3()
    verify_deliverables_hygiene()
    print("\nALL WAVE 43B VERIFICATION CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
