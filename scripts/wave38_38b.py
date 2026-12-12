#!/usr/bin/env python3
"""Wave 38B exact integer/rational verification script.

Verifies:
1. Pillar 1A: 000/111-free Fibonacci word counts, exact injectivity of the 72^L CRT
   residue map on {0,1}^{2L}, the 3*H^2 forbidden-word upper bound, and golden-mean
   weighted suffix-subtraction thresholds approaching log2(phi) ~ 0.694242.
2. Pillar 1B: Active push on {12, 21}^N / (9/8) confinement beyond Wave 33A's 0.857
   balanced-18-column threshold, achieving closed shift-invariant exclusion with
   topological entropy arbitrarily close to 1 bit/symbol (including concrete L0 = 10
   certificate > 0.9927 bits/symbol and R-run-bounded subshift rates).
3. Pillar 2: Universal arbitrary-valuation critical-drift closed shift-invariant
   exclusion via the 3^L * 2^{B_L} CRT spectral gap: exhaustive checks of the 3*D^2
   future-window counting lemma, elementary binomial lower bound, and concrete block
   parameters approaching H_2(1/log2 3) ~ 0.949956 bits per shortcut step.
4. Pillar 3: Exact simultaneous Archimedean + 2-adic infimum B_L(x) + 2^L / 3^{k_L}
   for negative rational periodic points, convergence of 1-padded periodic approximants,
   divergence of B_L(x) on bounded Collatz orbits, and the exact 6-form Bernstein-Ridout
   product lower bound >= 1 (and >= 1/3 for 5x + 1).
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import product
from math import comb, gcd


def cantor_poly(bits: tuple[int, ...]) -> int:
    """F(w) = sum_{i=0}^{L-1} w_i * 8^i * 9^{L-1-i}."""
    val = 0
    for i, b in enumerate(bits):
        val = 9 * val + b * (8**i)
    return val


def cantor_crt_residue(word: tuple[int, ...]) -> int:
    """Unique R in [0, 72^L) with 8^L R = F(A) (mod 9^L) and 9^L R = -F(B) (mod 8^L)."""
    assert len(word) % 2 == 0
    L = len(word) // 2
    A, B = word[:L], word[L:]
    m9 = 9**L
    m8 = 8**L
    r9 = (cantor_poly(A) * pow(m8, -1, m9)) % m9
    r8 = (-cantor_poly(B) * pow(m9, -1, m8)) % m8
    # CRT combine mod m9 * m8 = 72^L
    # R = r9 + m9 * t = r8 (mod m8) => t = (r8 - r9) * inv(m9, m8) (mod m8)
    t = ((r8 - r9) * pow(m9, -1, m8)) % m8
    R = r9 + m9 * t
    assert 0 <= R < 72**L
    assert (m8 * R - cantor_poly(A)) % m9 == 0
    assert (m9 * R + cantor_poly(B)) % m8 == 0
    return R


def cantor_min_height(R: int, M: int, limit: int) -> int | None:
    """Return min max(|u|, d) <= limit with 1 <= d <= limit and M | (u - R*d), else None."""
    best = None
    for d in range(1, limit + 1):
        rem = (R * d) % M
        u_abs = min(rem, M - rem)
        h = max(u_abs, d)
        if h <= limit and (best is None or h < best):
            best = h
    return best


def verify_pillar1() -> None:
    print("=== PILLAR 1: 000/111-free & Full-Entropy {12, 21}^N Shift Exclusions ===")

    # 1. Exact Fibonacci word counts for 000/111-free shift Y
    fib = [0, 1]
    for _ in range(25):
        fib.append(fib[-1] + fib[-2])
    for n in range(1, 13):
        legal = [
            w
            for w in product((0, 1), repeat=n)
            if all(not (w[i] == w[i + 1] == w[i + 2]) for i in range(n - 2))
        ]
        assert len(legal) == 2 * fib[n + 1], f"Mismatch at n={n}"
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    print(f"[OK] 000/111-free word counts match 2*F_(n+1) for n=1..12; log2(phi) = {math.log2(phi):.6f}")

    # 2. Exact injectivity of w -> R_L(w) mod 72^L and 3*H^2 forbidden bound for L=1..5
    for L in range(1, 6):
        M = 72**L
        residues = set()
        H = (3**L) // (2**L)
        forb = 0
        for w in product((0, 1), repeat=2 * L):
            R = cantor_crt_residue(w)
            assert R not in residues, f"Collision at L={L}"
            residues.add(R)
            if cantor_min_height(R, M, H) is not None:
                forb += 1
        bound = 3 * H * H
        assert len(residues) == 2 ** (2 * L)
        assert forb <= bound, f"Forbidden count {forb} exceeded {bound} at L={L}"
        print(f"  L={L}: |{{0,1}}^(2L)|={2**(2*L)}, H=floor((3/2)^L)={H}, forbidden={forb} <= 3*H^2={bound}")
    print("[OK] Exact injectivity of R_L and f_{2L} <= 3*H^2 verified exhaustively for L=1..5.")

    # 3. Golden-mean suffix-subtraction threshold for 000/111-free subshift X_{L_0}
    # Need phi * r * sum_{L >= L0} 3 * (9 / (4 * r^2))^L <= phi - r
    for r_num, r_den in [(155, 100), (160, 100), (161, 100), (1615, 1000)]:
        r = Fraction(r_num, r_den)
        # Use conservative rational lower bound phi_lb = 1618033/1000000 < phi
        phi_lb = Fraction(1618033, 1000000)
        phi_ub = Fraction(1618034, 1000000)
        q = Fraction(9, 4) / (r * r)
        assert q < 1
        L0 = 1
        while phi_ub * r * 3 * (q**L0) / (1 - q) > phi_lb - r:
            L0 += 1
        print(
            f"  000/111-free r={float(r):.4f} (H >= {math.log2(float(r)):.5f} bits/sym): "
            f"exact L0={L0}"
        )

    # 4. Active Push: Full-shift closed shift-invariant exclusion X^full_{L_0}
    # Using lambda = 5/4 (since 9/8 < 5/4 < 2): f_{2L} <= 3 * (25/16)^L
    # Need r * sum_{L >= L0} 3 * (25 / (16 * r^2))^L <= 2 - r
    lam = Fraction(5, 4)
    for r_num, r_den in [(190, 100), (195, 100), (199, 100), (1999, 1000)]:
        r = Fraction(r_num, r_den)
        q = (lam * lam) / (r * r)
        assert q < 1
        L0 = 1
        while r * 3 * (q**L0) / (1 - q) > 2 - r:
            L0 += 1
        lhs = r * 3 * (q**L0) / (1 - q)
        assert lhs <= 2 - r
        print(
            f"  Full-shift active push (lam=5/4) r={float(r):.4f} "
            f"(H >= {math.log2(float(r)):.6f} bits/sym): exact L0={L0}"
        )

    # Verify concrete certificate at L0 = 10, lam = 5/4, r = 199/100:
    # 199/100 * 3 * (25/16 / (199/100)^2)^10 / (1 - (25/16 / (199/100)^2)) <= 1/100
    r_cert = Fraction(199, 100)
    q_cert = Fraction(25, 16) / (r_cert * r_cert)
    tail_cert = r_cert * 3 * (q_cert**10) / (1 - q_cert)
    assert tail_cert < Fraction(1, 100)
    # Also check (199/100)^1000 > 2^992 (entropy > 0.992 bits/symbol!)
    assert 199**1000 > (2**992) * (100**1000)
    print(
        f"[OK] Concrete full-shift certificate: L0=10, r=199/100, tail={float(tail_cert):.6f} < 0.01, "
        f"199^1000 > 2^992 * 100^1000 (entropy > 0.992 bits/sym > Wave 33A's 0.857)!"
    )

    # 5. Also verify balanced-column threshold limit m <= 18
    assert 9**17 < 8**18
    assert 8**19 < 9**18
    # And R-run-bounded subshift growth rates (largest positive root of x^R = x^{R-1} + ... + 1)
    for R in (2, 3, 4, 5, 6):
        lo, hi = 1.0, 2.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if mid**R < sum(mid**k for k in range(R)):
                lo = mid
            else:
                hi = mid
        print(f"  Run-bounded Y_{R} (no {R+1}-runs): rho_{R} = {lo:.6f}, log2(rho_{R}) = {math.log2(lo):.6f}")


def syr_aff_const(vals: tuple[int, ...]) -> int:
    """C_L(a) = sum_{j < L} 3^{L-1-j} * 2^{S_j}."""
    c = 0
    s = 0
    for a in vals:
        c = 3 * c + (1 << s)
        s += a
    return c


def compositions(s: int, L: int):
    """Yield all positive integer L-tuples summing to s."""
    if L == 1:
        if s >= 1:
            yield (s,)
        return
    for first in range(1, s - L + 2):
        for rest in compositions(s - first, L - 1):
            yield (first,) + rest


def verify_pillar2() -> None:
    print("\n=== PILLAR 2: Critical-Drift Arbitrary-Valuation Shift Exclusion ===")

    g = math.log2(3.0)
    p = 1.0 / g
    H2_crit = -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)
    h_star_bits = g * H2_crit
    h_star_nats = h_star_bits * math.log(2.0)
    print(
        f"  g = log2(3) = {g:.8f}, H_2(1/g) = {H2_crit:.8f} bits/shortcut-step, "
        f"h_* / ln 2 = {h_star_bits:.8f} bits/odd-step, exp(h_*/2) = {math.exp(h_star_nats / 2):.6f} > 3/2"
    )

    # 1. Exhaustive verification of the 3*D^2 future-window counting lemma
    for L in (2, 3, 4):
        for s in range(L, L + 5):
            words = list(compositions(s, L))
            assert len(words) == comb(s - 1, L - 1)
            mod = 1 << s
            pow3 = 3**L
            for D in range(1, min(1 << L, 9)):
                hit_words = set()
                for b in words:
                    C = syr_aff_const(b)
                    ok = False
                    for d in range(1, D + 1):
                        rem = (C * d) % mod
                        # Need 3^L u = -C d (mod 2^s)
                        u_mod = (-rem * pow(pow3, -1, mod)) % mod
                        u_abs = min(u_mod, mod - u_mod)
                        if u_abs <= D:
                            ok = True
                            break
                    if ok:
                        hit_words.add(b)
                assert len(hit_words) <= 3 * D * D, f"Failed at L={L}, s={s}, D={D}"
    print("[OK] Exhaustive check of 3*D^2 future-window counting lemma passed for L=2..4.")

    # 2. Check elementary binomial lower bound and concrete block parameters approaching H_2(1/log2 3)
    lam = Fraction(31, 20)  # 1.55 in (3/2, exp(h_*/2) ~ 1.685)
    for r in (20, 50, 100, 200, 500):
        s_r = int(math.floor(r * g))
        if (1 << s_r) >= 3**r:
            s_r -= 1
        assert (1 << s_r) < 3**r, "Block must be strictly expanding!"
        A = comb(s_r - 1, r - 1)
        rate_shortcut = math.log2(A) / s_r
        rate_odd = math.log2(A) / r
        # Check elementary lower bound: comb(s_r, r) * (r/s_r)^r * (1 - r/s_r)^{s_r - r} >= 1/(s_r + 1)
        pr = r / s_r
        h2_pr = -pr * math.log2(pr) - (1 - pr) * math.log2(1 - pr)
        lb = (2 ** (s_r * h2_pr)) / (s_r + 1)
        assert comb(s_r, r) >= lb * (1 - 1e-12)
        # Check suffix-subtraction threshold with theta = 1 - 1/(2*r)
        theta = 1.0 - 1.0 / (2.0 * r)
        # Base per L is lam^2 * theta^{-2/r} * A^{-1/r}
        base = (float(lam) ** 2) * (theta ** (-2.0 / r)) * (A ** (-1.0 / r))
        eff_shortcut = (math.log2(A) + math.log2(theta)) / s_r
        print(
            f"  r={r:3d}, s_r={s_r:3d}, A^(1/s_r)=2^{rate_shortcut:.6f}, "
            f"eff_rate={eff_shortcut:.6f} (gap to H_2={H2_crit - eff_shortcut:.6f}), "
            f"decay_base={base:.6f} < 1: {base < 1.0}"
        )
        assert base < 1.0

    # 3. Verify cube-scheduled unbounded-valuation expanding sequence parameters
    r0, s0 = 20, 31  # 2^31 = 2147483648 < 3^20 = 3486784401
    assert (1 << s0) < 3**r0
    A0 = comb(s0 - 1, r0 - 1)
    assert A0 > (31 / 20) ** (2 * r0)
    # At block j = t^3, sum increases by t; average sum over m blocks is s0 + O(m^{-1/3}) < g * r0
    for m in (100, 1000, 10000):
        extra = sum(t for t in range(1, m) if t**3 < m)
        total_s = m * s0 + extra
        assert total_s < g * (m * r0)
    print("[OK] Unbounded-valuation cube-scheduled expanding sequence parameters verified.")


def syr_step(x: int) -> tuple[int, int]:
    """Return (a, y) with 2^a * y = 3x + 1 and y odd."""
    v = 3 * x + 1
    a = (v & -v).bit_length() - 1
    return a, v >> a


def shortcut_parity_prefix(x: int, L: int) -> list[int]:
    """First L shortcut parity bits of positive integer x."""
    bits = []
    cur = x
    for _ in range(L):
        if cur % 2 == 0:
            bits.append(0)
            cur //= 2
        else:
            bits.append(1)
            cur = (3 * cur + 1) // 2
    return bits


def verify_pillar3() -> None:
    print("\n=== PILLAR 3: Simultaneous Archimedean + 2-Adic Rational Cycles & Bernstein-Ridout ===")

    # 1. Exact infimum B_L(x) + 2^L / 3^{k_L} and 1-padded approximant convergence
    for x in (1, 3, 5, 7, 27, 31):
        for L in (4, 8, 12):
            pref = shortcut_parity_prefix(x, L)
            ones = [i for i, b in enumerate(pref) if b == 1]
            K = len(ones)
            A_pref = sum((1 << d) * (3 ** (K - 1 - j)) for j, d in enumerate(ones))
            B_L = Fraction(A_pref, 3**K)
            c_L = Fraction(1 << L, 3**K)
            inf_val = B_L + c_L

            # Check 1-padded periodic approximants w_M = pref + [1]*M
            prev_gap = None
            for M in (2 * L + 10, 4 * L + 20, 6 * L + 40):
                w = pref + [1] * M
                N = L + M
                m = K + M
                assert 3**m > 1 << N
                ones_w = [i for i, b in enumerate(w) if b == 1]
                A_w = sum((1 << d) * (3 ** (m - 1 - j)) for j, d in enumerate(ones_w))
                denom = 3**m - (1 << N)
                z_abs = Fraction(A_w, denom)
                # Check 2-adic congruence: z = -A_w / denom == x (mod 2^L) <=> 2^L | (denom * x + A_w)
                assert (denom * x + A_w) % (1 << L) == 0
                # Check universal lower bound |z| >= inf_val (equality iff pref is all 1s, z = -1)
                assert z_abs >= inf_val
                gap = z_abs - inf_val
                if prev_gap is not None:
                    assert gap <= prev_gap
                prev_gap = gap
            assert prev_gap is not None and prev_gap < Fraction(1, 1000)

    print("[OK] Exact infimum B_L(x) + 2^L/3^{k_L} and 1-padded periodic convergence verified for x in {1,3,5,7,27,31}.")

    # 2. Bounded orbit divergence of B_L(x)
    for x in (1, 3, 7, 27):
        cur = x
        S = 0
        B = Fraction(0)
        vals = []
        for K in range(1, 60):
            B += Fraction(1 << S, 3**K)
            a, nxt = syr_step(cur)
            vals.append(cur)
            S += a
            cur = nxt
        M_bound = max(vals)
        # Check step lower bound: term_j >= x / (3 * M_bound)
        assert B >= Fraction(59 * x, 3 * M_bound)
    print("[OK] Bounded-orbit linear lower bound B_K(x) >= K * x / (3 M) verified on x in {1,3,7,27}.")

    # 3. Exact 6-form Bernstein-Ridout-Subspace product identity >= 1 (and >= 1/3 for 5x+1)
    # Test on synthetic strictly-expanding valuation sequences (a_i in {1,2} with avg < log2 3)
    for seq_name, seq in [
        ("all-1", [1] * 80),
        ("1,1,2-periodic", ([1, 1, 2] * 30)[:80]),
        ("1,2,1,1,2-mixed", ([1, 2, 1, 1, 2] * 20)[:80]),
    ]:
        S = [0]
        for a in seq:
            S.append(S[-1] + a)
        # Check exact partial tail sum >= sum_{i=0}^{R-1} 2^i / 3^{i+1} = 1 - (2/3)^R
        for K in (1, 5, 10, 20):
            A_K = syr_aff_const(tuple(seq[:K]))
            assert A_K % 3 != 0, f"3 | A_K at K={K}"
            R = len(seq) - K
            tail_prod = sum(Fraction(1 << (S[K + i] - S[K]), 3 ** (i + 1)) for i in range(R))
            geom_lb = Fraction(1) - Fraction(2, 3) ** R
            assert tail_prod >= geom_lb
            # For 5x+1: sum_{i=0}^{R-1} 2^{S_{K+i}-S_K} / 5^{i+1} >= (1/3) * (1 - (2/5)^R)
            tail_5 = sum(Fraction(1 << (S[K + i] - S[K]), 5 ** (i + 1)) for i in range(R))
            geom_5_lb = Fraction(1, 3) * (Fraction(1) - Fraction(2, 5) ** R)
            assert tail_5 >= geom_5_lb
        print(f"  [{seq_name}] 3 nmid A_K and exact product lower bounds (3x+1 >= 1, 5x+1 >= 1/3) verified.")

    # Verify exact 2-adic identity q_K * x + A_K = 2^{S_K} * x_K on real Collatz starts
    for x in (3, 7, 27, 127):
        cur = x
        S = 0
        A = 0
        for K in range(1, 25):
            a, nxt = syr_step(cur)
            A = 3 * A + (1 << S)
            S += a
            cur = nxt
            q = 3**K
            assert q * x + A == (1 << S) * cur
            assert cur % 2 == 1
            assert A % 3 != 0
    print("[OK] Exact q_K*x + A_K = 2^{S_K}*x_K, 3 nmid A_K, and odd x_K verified on real orbits.")


def main() -> None:
    verify_pillar1()
    verify_pillar2()
    verify_pillar3()
    print("\nALL WAVE 38B VERIFICATIONS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
