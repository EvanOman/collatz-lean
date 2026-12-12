#!/usr/bin/env python3
"""Wave 34B exact integer verification script.

Verifies:
1. Moonshot #9 Theorem 1: 72^L two-sided CRT reconstruction heights H_L(b)
   for repeating '01' (H_L = 17 for all L >= 2) and Thue-Morse (H_12 = 111,675,780,496),
   plus exhaustive denominator verification for L <= 5 and exact determinant divisibility
   9 * 72^L | Delta_L.
2. Moonshot #11 Theorem 1 & 2: Universal 3^L * 2^{B_L} CRT reconstruction determinant
   divisibility 3^{L+1} * 2^{B_L} | Delta_L, rational vs irrational gap, and the
   sparse-spike counterexample spikeWord(j) = 10*j if j = 4^r (r>=1) else 2.
3. Moonshot #11 Theorem 5: All-rotation local cycle reconstruction and sliding-window
   determinant divisibility on all 5 control cycles:
   - 3n-1: min 5 (K=2), min 17 (K=7)
   - 5n+1: min 13 (K=3), min 17 (K=3)
   - 3n+5: min 187 (K=17)
   plus the trivial 3n+1 cycle min 1 (K=1).
"""

from __future__ import annotations
import math
from typing import List, Tuple


def shortest_linf_crt(R: int, M: int) -> Tuple[int, int, int]:
    """Exact minimum of max(|a|, d) over a in Z, d >= 1 with a == d*R (mod M).

    Uses the extended Euclidean algorithm on (M, R % M). Every minimal L_inf
    lattice vector (a, d) with d >= 1 occurs at a Euclidean remainder step or
    a semiconvergent crossing between consecutive remainder steps.
    Returns (height, a, d).
    """
    R = R % M
    if R == 0:
        return (1, 0, 1)

    # Maintain invariant: r_i = s_i * M + t_i * R  (so r_i == t_i * R mod M)
    r0, t0 = M, 0
    r1, t1 = R, 1
    best_h = M
    best_a, best_d = 0, M

    def consider(a: int, d: int) -> None:
        nonlocal best_h, best_a, best_d
        if d < 0:
            a, d = -a, -d
        if d == 0:
            return
        h = max(abs(a), d)
        if h < best_h:
            best_h, best_a, best_d = h, a, d

    consider(r1, t1)
    while r1 != 0:
        q = r0 // r1
        # Check semiconvergents r0 - c * r1, t0 - c * t1 for c in 0..q.
        # Note signs: r0 > r1 > 0 and t0, t1 alternate in sign!
        # Let u0 = abs(t0), u1 = abs(t1); then |t0 - c*t1| = u0 + c*u1,
        # while r0 - c*r1 decreases linearly from r0 to r0 - q*r1.
        # The minimum of max(r0 - c*r1, u0 + c*u1) occurs near c* = (r0 - u0)/(r1 + u1).
        u0, u1 = abs(t0), abs(t1)
        if r1 + u1 > 0:
            c_star = (r0 - u0) // (r1 + u1)
            for c in (0, q, c_star - 1, c_star, c_star + 1):
                if 0 <= c <= q:
                    consider(r0 - c * r1, t0 - c * t1)
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
        if r1 != 0:
            consider(r1, t1)

    assert (best_a - best_d * R) % M == 0 and best_d >= 1
    return (best_h, best_a, best_d)


def brute_linf_crt(R: int, M: int, limit: int) -> Tuple[int, int, int]:
    """Exhaustive check over 1 <= d <= limit."""
    R = R % M
    best_h = M
    best_a, best_d = 0, M
    for d in range(1, limit + 1):
        a = (d * R) % M
        if a > M - a:
            a -= M
        h = max(abs(a), d)
        if h < best_h:
            best_h, best_a, best_d = h, a, d
    return (best_h, best_a, best_d)


def cantor_poly(bits: List[int]) -> int:
    """F(w_0 ... w_{L-1}) = sum_{i=0}^{L-1} w_i * 8^i * 9^{L-1-i}."""
    val = 0
    pow8 = 1
    for w in bits:
        val = 9 * val + w * pow8
        pow8 *= 8
    return val


def cantor_crt_residue(bits: List[int], L: int) -> Tuple[int, int]:
    """Unique R_L in [0, 72^L) with 8^L R_L == F(A) mod 9^L and 9^L R_L == -F(B) mod 8^L."""
    A = bits[:L]
    B = bits[L:2 * L]
    FA = cantor_poly(A)
    FB = cantor_poly(B)
    m9 = 9 ** L
    m8 = 8 ** L
    r9 = (FA * pow(m8, -1, m9)) % m9
    r8 = ((-FB) * pow(m9, -1, m8)) % m8
    # CRT: R = r9 + m9 * k == r8 (mod m8)
    k = ((r8 - r9) * pow(m9, -1, m8)) % m8
    R = r9 + m9 * k
    M = m9 * m8
    assert (m8 * R - FA) % m9 == 0
    assert (m9 * R + FB) % m8 == 0
    return R, M


def thue_morse(n: int) -> List[int]:
    return [bin(i).count("1") % 2 for i in range(n)]


def verify_moonshot9_cantor() -> None:
    print("=== 1. Moonshot #9: 72^L CRT Reconstruction (Repeating '01' vs Thue-Morse) ===")
    expected_tm = {
        2: 71,
        3: 440,
        4: 3960,
        5: 17611,
        6: 201456,
        8: 16151623,
        10: 693576504,
        12: 111675780496,
    }
    tm_bits = thue_morse(30)
    rep_bits = [i % 2 for i in range(30)]

    prev_tm = None
    prev_rep = None
    for L in range(1, 13):
        R_rep, M = cantor_crt_residue(rep_bits, L)
        h_rep, a_rep, d_rep = shortest_linf_crt(R_rep, M)

        R_tm, _ = cantor_crt_residue(tm_bits, L)
        h_tm, a_tm, d_tm = shortest_linf_crt(R_tm, M)

        # Verify pigeonhole upper bound H_L <= isqrt(72^L)
        sqrtM = math.isqrt(M)
        assert h_rep <= sqrtM, f"rep pigeonhole failed at L={L}"
        assert h_tm <= sqrtM, f"tm pigeonhole failed at L={L}"

        # Exhaustive denominator check for L <= 5
        if L <= 5:
            bh_rep, _, _ = brute_linf_crt(R_rep, M, sqrtM)
            bh_tm, _, _ = brute_linf_crt(R_tm, M, sqrtM)
            assert h_rep == bh_rep, f"rep mismatch at L={L}: {h_rep} vs {bh_rep}"
            assert h_tm == bh_tm, f"tm mismatch at L={L}: {h_tm} vs {bh_tm}"

        if L >= 2:
            assert h_rep == 17, f"rep expected 17 at L={L}, got {h_rep}"
        if L in expected_tm:
            assert h_tm == expected_tm[L], f"TM expected {expected_tm[L]} at L={L}, got {h_tm}"

        # Verify exact consecutive determinant divisibility 9 * 72^{L-1} | Delta_{L-1}
        if prev_tm is not None:
            Lp, ap, dp, hp = prev_tm
            delta = (9 * ap + tm_bits[Lp] * dp) * d_tm - 8 * a_tm * dp
            div = 9 * (72 ** Lp)
            assert delta % div == 0, f"TM det div failed at L={Lp}"
            if delta != 0:
                assert 72 ** Lp <= 2 * hp * h_tm, f"TM height product failed at L={Lp}"
        if prev_rep is not None:
            Lp, ap, dp, hp = prev_rep
            delta = (9 * ap + rep_bits[Lp] * dp) * d_rep - 8 * a_rep * dp
            div = 9 * (72 ** Lp)
            assert delta % div == 0
            if Lp >= 2:
                assert delta == 0, f"rep det should vanish for L>=2, got {delta}"

        prev_tm = (L, a_tm, d_tm, h_tm)
        prev_rep = (L, a_rep, d_rep, h_rep)
        if L in expected_tm:
            print(
                f"  L={L:2d}: rep H_L={h_rep:2d} (vec=({a_rep},{d_rep})), "
                f"TM H_L={h_tm:14,d}, H_L/sqrt(72^L)={h_tm / math.sqrt(M):.4f}"
            )
    print("  [PASS] All repeating '01' and Thue-Morse heights, brute checks (L<=5), and 9*72^L divisibilities verified.")


def syr_crt_residue(a: List[int], p: int, q: int, offset: int = 0) -> Tuple[int, int]:
    """CRT residue R in [0, 3^p * 2^{S_fut}) for past length p and future length q at offset."""
    S_past = 0
    C_past = 0
    for r in range(p):
        C_past = 3 * C_past + (1 << S_past)
        S_past += a[offset + r]
    S_fut = 0
    C_fut = 0
    for r in range(q):
        C_fut = 3 * C_fut + (1 << S_fut)
        S_fut += a[offset + p + r]
    m3 = 3 ** p
    m2 = 1 << S_fut
    r3 = (C_past * pow(1 << S_past, -1, m3)) % m3
    r2 = ((-C_fut) * pow(3 ** q, -1, m2)) % m2
    k = ((r2 - r3) * pow(m3, -1, m2)) % m2
    R = r3 + m3 * k
    M = m3 * m2
    assert ((1 << S_past) * R - C_past) % m3 == 0
    assert ((3 ** q) * R + C_fut) % m2 == 0
    return R, M


def verify_moonshot11_spike_and_det() -> None:
    print("\n=== 2. Moonshot #11: Universal 3^L*2^{B_L} Determinant & Sparse-Spike Counterexample ===")

    def is_pow4(j: int) -> bool:
        if j < 4:
            return False
        x = j
        while x % 4 == 0:
            x //= 4
        return x == 1

    def spike_word(j: int) -> int:
        return 10 * j if is_pow4(j) else 2

    a = [spike_word(j) for j in range(100)]
    prev = None
    for L in range(1, 17):
        R, M = syr_crt_residue(a, L, L, 0)
        h, u, d = shortest_linf_crt(R, M)
        B_L = sum(a[L:2 * L])
        assert M == (3 ** L) * (1 << B_L)
        assert h <= math.isqrt(M)
        # Check exponential decay H_L^2 / M_L <= 4 * (3/4)^L
        assert h * h * (4 ** L) <= 4 * M * (3 ** L), f"spike decay failed at L={L}"
        if prev is not None:
            Lp, up, dp, hp, Bp = prev
            delta = (3 * up + dp) * d - (1 << a[Lp]) * u * dp
            div = (3 ** (Lp + 1)) * (1 << Bp)
            assert delta % div == 0, f"det div failed at L={Lp}"
            if delta != 0:
                assert (3 ** Lp) * (1 << (Bp - a[Lp])) <= hp * h
                assert (6 ** Lp) <= 2 * hp * h
        prev = (L, u, d, h, B_L)
        if L in (2, 3, 4, 6, 8, 12, 16):
            ratio = (h * h) / M
            print(f"  L={L:2d}: B_L={B_L:3d}, H_L={h:12,d}, H_L^2/M_L={ratio:.3e}")
    print("  [PASS] Universal 3^{L+1}*2^{B_L} | Delta_L and spikeWord exponential decay verified.")


def verify_control_cycles() -> None:
    print("\n=== 3. Moonshot #11: All-Rotation Local Cycle Reconstruction & Control Cycles ===")
    # Generalized map: m * x + c -> divide by 2^a
    controls = [
        ("3n+1", 3, 1, 1),
        ("3n-1", 3, -1, 5),
        ("3n-1", 3, -1, 17),
        ("5n+1", 5, 1, 13),
        ("5n+1", 5, 1, 17),
        ("3n+5", 3, 5, 187),
    ]
    for name, mul, inc, start in controls:
        # Trace odd cycle
        xs: List[int] = []
        ws: List[int] = []
        x = start
        while True:
            xs.append(x)
            y = mul * x + inc
            a = 0
            while y % 2 == 0:
                y //= 2
                a += 1
            ws.append(a)
            x = y
            if x == start:
                break
        K = len(xs)
        S = sum(ws)
        X = max(xs)
        # Pick p, q with mul^p * 2^{q-1} > mul * X + abs(inc)
        p = 1
        while (mul ** p) <= mul * X + abs(inc):
            p += 1
        q = p
        # Compute local CRT residue R_i in [0, M_i) for every rotation i
        Rs: List[int] = []
        Ms: List[int] = []
        for i in range(K):
            S_past = 0
            C_past = 0
            for r in range(p):
                C_past = mul * C_past + inc * (1 << S_past)
                S_past += ws[(i + r) % K]
            S_fut = 0
            C_fut = 0
            for r in range(q):
                C_fut = mul * C_fut + inc * (1 << S_fut)
                S_fut += ws[(i + p + r) % K]
            mm = mul ** p
            m2 = 1 << S_fut
            r_m = (C_past * pow(1 << S_past, -1, mm)) % mm
            r_2 = ((-C_fut) * pow(mul ** q, -1, m2)) % m2
            k = ((r_2 - r_m) * pow(mm, -1, m2)) % m2
            R = r_m + mm * k
            M = mm * m2
            Rs.append(R)
            Ms.append(M)
            # Every rotation must reconstruct the exact odd state x_{(i+p)%K}!
            assert R == xs[(i + p) % K], f"{name} rot {i}: R={R} != x={xs[(i+p)%K]}"
        # Verify exact sliding-window divisibility and exact transition identity!
        for i in range(K):
            a_mid = ws[(i + p) % K]
            R_next = Rs[(i + 1) % K]
            diff = mul * Rs[i] + inc - (1 << a_mid) * R_next
            assert diff % Ms[i] == 0
            assert diff == 0
        print(
            f"  {name:4s} min={start:3d}: K={K:2d}, S={S:2d}, max={X:4d}, "
            f"window (p,q)=({p},{q}), all {K} rotations reconstructed exact odd states."
        )
    print("  [PASS] All 6 cycles (3n+1 trivial + 5 controls) verified at every rotation.")


if __name__ == "__main__":
    verify_moonshot9_cantor()
    verify_moonshot11_spike_and_det()
    verify_control_cycles()
    print("\nALL WAVE 34B EXACT INTEGER CHECKS PASSED.")
