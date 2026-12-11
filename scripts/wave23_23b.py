#!/usr/bin/env python3
"""
Wave 23B — Exact 3-adic & 5-adic Primitive Fourier Spectrum Census (m = 1..8 / 1..6),
Mersenne 1/(2^(m+1)-1) Breakdown at m = 5 (xi = 32 = 2^5), and 5n+1 Critical-Drift
Resonance Verification.

Usage:
  python3 scripts/wave23_23b.py                  # Full census + diagnostics (< 5s)
  python3 scripts/wave23_23b.py --emit-tables    # Emit Lean 4 certificate tables
"""

import cmath
import math
import random
import sys
import time
from fractions import Fraction


def compute_tao_mu_float(p: int, m_max: int):
    """Compute exact-pullback Syracuse stationary measure mu_m on Z/p^m Z for p in {3, 5}."""
    ord1 = 2 if p == 3 else 4
    mu = [1.0]
    mus = {0: mu}
    for m in range(1, m_max + 1):
        mod = p ** m
        L = ord1 * (p ** (m - 1))
        if L <= 120:
            denom = 1.0 - (0.5 ** L)
            a_max = L
        else:
            denom = 1.0
            a_max = 65
        new_mu = [0.0] * mod
        inv2 = (mod + 1) // 2
        prev_mu = mu
        inv2_pow = 1
        w = 0.5 / denom
        for _ in range(1, a_max + 1):
            inv2_pow = (inv2_pow * inv2) % mod
            step_inc = (p * inv2_pow) % mod
            y = inv2_pow
            for x in range(len(prev_mu)):
                new_mu[y] += w * prev_mu[x]
                y += step_inc
                if y >= mod:
                    y -= mod
            w *= 0.5
        mu = new_mu
        mus[m] = mu
    return mus


def compute_tao_mu_exact_rat(p: int, m_max: int):
    """Exact rational computation of taoMu / taoMu5 for small m."""
    ord1 = 2 if p == 3 else 4
    mu = [Fraction(1)]
    mus = {0: mu}
    for m in range(1, m_max + 1):
        mod = p ** m
        L = ord1 * (p ** (m - 1))
        denom = (1 << L) - 1
        inv2 = (mod + 1) // 2
        new_mu = [Fraction(0)] * mod
        inv2_pow = 1
        for a in range(1, L + 1):
            inv2_pow = (inv2_pow * inv2) % mod
            w = Fraction(1 << (L - a), denom)
            for x, val in enumerate(mu):
                if val != 0:
                    y = (inv2_pow * (p * x + 1)) % mod
                    new_mu[y] += w * val
        mu = new_mu
        mus[m] = mu
    return mus


def dft_pow_p(arr, p: int):
    """Exact radix-p Cooley-Tukey FFT: F[xi] = sum_y arr[y] * exp(2*pi*i*xi*y/N)."""
    n = len(arr)
    if n == 1:
        return [complex(arr[0])]
    m = 0
    tmp = n
    while tmp > 1:
        tmp //= p
        m += 1

    res = [0j] * n
    for i in range(n):
        rev = 0
        x = i
        for _ in range(m):
            rev = rev * p + (x % p)
            x //= p
        res[rev] = complex(arr[i])

    w_p = [cmath.exp(2j * math.pi * k / p) for k in range(p)]

    size = p
    while size <= n:
        step = size // p
        twiddle_base = cmath.exp(2j * math.pi / size)
        tw = [1.0 + 0j] * step
        for j in range(1, step):
            tw[j] = tw[j - 1] * twiddle_base
        for start in range(0, n, size):
            for j in range(step):
                t = tw[j]
                t_pow = 1.0 + 0j
                vals = [0j] * p
                for r in range(p):
                    vals[r] = res[start + j + r * step] * t_pow
                    t_pow *= t
                for q in range(p):
                    s = 0j
                    for r in range(p):
                        s += vals[r] * w_p[(q * r) % p]
                    res[start + j + q * step] = s
        size *= p
    return res


def run_census(p: int, m_max: int):
    t0 = time.time()
    mus = compute_tao_mu_float(p, m_max)
    print(f"=== {p}n + 1 ({p}-adic) Primitive Fourier Spectrum Census (m = 1..{m_max}) ===")
    print(
        f"{'m':>2} | {f'{p}^m':>6} | {'max |mu_hat|':>12} | {'max |mu_hat|^2':>14} | "
        f"{'1/best_sq':>9} | {'1/(2^(m+1)-1)':>13} | {'worst xi':>9} | {'|F(1)|^2':>12}"
    )
    rows = []
    for m in range(1, m_max + 1):
        F = dft_pow_p(mus[m], p)
        mod = p ** m
        best_sq = -1.0
        best_xi = -1
        for xi in range(1, mod // 2 + 1):
            if xi % p == 0:
                continue
            sq = F[xi].real ** 2 + F[xi].imag ** 2
            if sq > best_sq:
                best_sq = sq
                best_xi = xi
        thresh = 1.0 / ((1 << (m + 1)) - 1)
        f1_sq = F[1].real ** 2 + F[1].imag ** 2
        print(
            f"{m:>2} | {mod:>6} | {math.sqrt(best_sq):>12.9f} | {best_sq:>14.10f} | "
            f"{1.0/best_sq:>9.4f} | {thresh:>13.10f} | {best_xi:>9} | {f1_sq:>12.10f}"
        )
        rows.append((m, mod, math.sqrt(best_sq), best_sq, best_xi, f1_sq))
    print(f"Elapsed: {time.time() - t0:.2f}s\n")
    return rows


def check_5n1_sqrt_m_resonance():
    """Verify 5n+1 critical-drift resonance at xi = 2^(2m) via exact negative-binomial convolution."""
    print("=== 5n + 1 Critical-Drift Resonance at xi = 2^(2m) (Negative-Binomial Convolution) ===")
    random.seed(7)
    T = 22
    N = 20000
    UMAX = 16
    M2 = 1 << UMAX
    inv5 = pow(5, -1, M2)
    samples = []
    for _ in range(N):
        z = 0.0
        W = 0
        p2 = 1
        p5_inv = inv5
        p5_flt = 5.0
        sT = 0
        for _ in range(T):
            z += p2 / p5_flt
            if sT < UMAX:
                W = (W + p5_inv * (1 << sT)) % M2
            b = 1
            while random.random() < 0.5:
                b += 1
            sT += b
            p2 *= 1 << b
            p5_flt *= 5.0
            p5_inv = (p5_inv * inv5) % M2
        samples.append((z, W, sT))

    def log_nb(n, s):
        if s < n:
            return -1e9
        return math.lgamma(s) - math.lgamma(n) - math.lgamma(s - n + 1) - s * math.log(2.0)

    for m in [40, 80, 200, 1000, 5000]:
        n = m - T
        k = 2 * m
        acc = 0j
        for z, W, sT in samples:
            for r in range(-10, 11):
                rem = k - r - sT
                if rem < n:
                    continue
                p = math.exp(log_nb(n, rem))
                if p < 1e-12:
                    continue
                if r >= 0:
                    ph = ((1 << r) * z) % 1.0
                else:
                    u = -r
                    Q = (-W) % (1 << u)
                    ph = (z / (1 << u) + Q / (1 << u)) % 1.0
                acc += p * cmath.exp(2j * math.pi * ph)
        F = acc / N
        print(
            f"  m={m:5d}, xi=2^(2m): F={F.real:+.6f}{F.imag:+.6f}j, "
            f"|F|={abs(F):.6f}, sqrt(m)*|F|={math.sqrt(m)*abs(F):.5f}"
        )
    print()


def emit_lean_tables():
    """Emit verified Lean 4 integer certificate tables for 3n+1 (m=5) and 5n+1 (m=2, 3)."""
    print("-- === 3n+1 m=5 (mod 243) tables (S = 10^7, S0 = 10^9) ===")
    c9 = math.cos(math.pi / 9)
    c27 = math.cos(math.pi / 27)
    c81 = math.cos(math.pi / 81)
    c243 = math.cos(math.pi / 243)
    s243 = math.sin(math.pi / 243)
    for name, val in [("c9", c9), ("c27", c27), ("c81", c81), ("c243", c243), ("s243", s243)]:
        lo = math.floor(val * 10**10)
        print(f"-- {name} in ({lo}/10^10, {lo+1}/10^10)")

    S = 10**7
    S0 = 10**9
    z0_re = int(round(math.cos(2 * math.pi / 243) * S0))
    z0_im = int(round(math.sin(2 * math.pi / 243) * S0))
    print(f"-- z0_243 = ({z0_re}, {z0_im}) / 10^9")
    z243Half = []
    for k in range(122):
        ang = 2 * math.pi * k / 243
        re = int(math.floor(math.cos(ang) * S)) if math.cos(ang) >= 0 else int(math.ceil(math.cos(ang) * S))
        im = int(math.floor(math.sin(ang) * S))
        while re * re + im * im > S * S:
            if abs(re) >= abs(im):
                re = re - 1 if re > 0 else re + 1
            else:
                im = im - 1 if im > 0 else im + 1
        z243Half.append((re, im))

    print("private def z243Half (k : ℕ) : ℤ × ℤ :=\n  match k with")
    for row in range(0, 122, 4):
        chunk = z243Half[row : row + 4]
        parts = []
        for idx, (r, i) in enumerate(chunk):
            k = row + idx
            if k == 121:
                parts.append(f"| _ => ({r}, {i})")
            else:
                parts.append(f"| {k} => ({r}, {i})")
        print("  " + " ".join(parts))

    def z243(k):
        r = k % 243
        if r <= 121:
            return z243Half[r]
        p = z243Half[243 - r]
        return (p[0], -p[1])

    mu3 = compute_tao_mu_exact_rat(3, 3)[3]
    mu3_num = [int(x * 262143) for x in mu3]
    f3Half = []
    for k in range(14):
        re = sum(mu3_num[n] * z243(9 * k * n)[0] for n in range(27))
        im = sum(mu3_num[n] * z243(9 * k * n)[1] for n in range(27))
        f3Half.append((int(round(re / 262143)), int(round(im / 262143))))

    print("\nprivate def f3Half23 (k : ℕ) : ℤ × ℤ :=\n  match k with")
    for row in range(0, 14, 4):
        chunk = f3Half[row : row + 4]
        parts = []
        for idx, (r, i) in enumerate(chunk):
            k = row + idx
            if k == 13:
                parts.append(f"| _ => ({r}, {i})")
            else:
                parts.append(f"| {k} => ({r}, {i})")
        print("  " + " ".join(parts))

    def f3Tab(k):
        r = k % 27
        if r <= 13:
            return f3Half[r]
        p = f3Half[27 - r]
        return (p[0], -p[1])

    inv4 = [0] + [pow(2, -a, 81) for a in range(1, 19)]
    f4Half = []
    for k in range(41):
        re = 0
        im = 0
        for a in range(1, 19):
            w = 1 << (18 - a)
            zr, zi = z243(3 * inv4[a] * k)
            fr, fi = f3Tab(inv4[a] * k)
            re += w * (zr * fr - zi * fi)
            im += w * (zr * fi + zi * fr)
        den = 262143 * S
        f4Half.append((int(round(re / den)), int(round(im / den))))

    print("\nprivate def f4Half23 (k : ℕ) : ℤ × ℤ :=\n  match k with")
    for row in range(0, 41, 4):
        chunk = f4Half[row : row + 4]
        parts = []
        for idx, (r, i) in enumerate(chunk):
            k = row + idx
            if k == 40:
                parts.append(f"| _ => ({r}, {i})")
            else:
                parts.append(f"| {k} => ({r}, {i})")
        print("  " + " ".join(parts))

    inv5 = [0] + [pow(2, -a, 243) for a in range(1, 19)]
    print("\n-- inv5Mod243 (a=1..18):", inv5[1:])

    # 5n+1 tables (S5 = 10^6, S5_0 = 10^8)
    print("\n-- === 5n+1 m=2,3 (mod 25, 125) tables (S5 = 10^6, S5_0 = 10^8) ===")
    c25 = math.cos(math.pi / 25)
    c125 = math.cos(math.pi / 125)
    s125 = math.sin(math.pi / 125)
    for name, val in [("c25", c25), ("c125", c125), ("s125", s125)]:
        lo = math.floor(val * 10**9)
        print(f"-- {name} in ({lo}/10^9, {lo+1}/10^9)")
    S5 = 10**6
    S50 = 10**8
    z5_0_re = int(round(math.cos(2 * math.pi / 125) * S50))
    z5_0_im = int(round(math.sin(2 * math.pi / 125) * S50))
    print(f"-- z0_125 = ({z5_0_re}, {z5_0_im}) / 10^8")

    z125Half = []
    for k in range(63):
        ang = 2 * math.pi * k / 125
        re = int(math.floor(math.cos(ang) * S5)) if math.cos(ang) >= 0 else int(math.ceil(math.cos(ang) * S5))
        im = int(math.floor(math.sin(ang) * S5))
        while re * re + im * im > S5 * S5:
            if abs(re) >= abs(im):
                re = re - 1 if re > 0 else re + 1
            else:
                im = im - 1 if im > 0 else im + 1
        z125Half.append((re, im))

    print("private def z125Half (k : ℕ) : ℤ × ℤ :=\n  match k with")
    for row in range(0, 63, 4):
        chunk = z125Half[row : row + 4]
        parts = []
        for idx, (r, i) in enumerate(chunk):
            k = row + idx
            if k == 62:
                parts.append(f"| _ => ({r}, {i})")
            else:
                parts.append(f"| {k} => ({r}, {i})")
        print("  " + " ".join(parts))

    def z125(k):
        r = k % 125
        if r <= 62:
            return z125Half[r]
        p = z125Half[125 - r]
        return (p[0], -p[1])

    mu5_1 = [0, 1, 2, 8, 4]
    f1_5 = []
    for k in range(3):
        re = sum(mu5_1[n] * z125(25 * k * n)[0] for n in range(5))
        im = sum(mu5_1[n] * z125(25 * k * n)[1] for n in range(5))
        f1_5.append((int(round(re / 15)), int(round(im / 15))))
    print("\n-- f1_5Half (k=0..2):", f1_5)

    def f1_5Tab(k):
        r = k % 5
        if r <= 2:
            return f1_5[r]
        p = f1_5[5 - r]
        return (p[0], -p[1])

    inv25 = [0] + [pow(2, -a, 25) for a in range(1, 17)]
    inv125 = [0] + [pow(2, -a, 125) for a in range(1, 17)]
    f2_5Half = []
    for k in range(13):
        re = 0
        im = 0
        for a in range(1, 17):
            w = 1 << (16 - a)
            zr, zi = z125(5 * inv25[a] * k)
            fr, fi = f1_5Tab(inv25[a] * k)
            re += w * (zr * fr - zi * fi)
            im += w * (zr * fi + zi * fr)
        den = (1 << 16) * S5
        f2_5Half.append((int(round(re / den)), int(round(im / den))))
    print("\nprivate def f2_5Half (k : ℕ) : ℤ × ℤ :=\n  match k with")
    for row in range(0, 13, 4):
        chunk = f2_5Half[row : row + 4]
        parts = []
        for idx, (r, i) in enumerate(chunk):
            k = row + idx
            if k == 12:
                parts.append(f"| _ => ({r}, {i})")
            else:
                parts.append(f"| {k} => ({r}, {i})")
        print("  " + " ".join(parts))
    print("-- inv25 (a=1..16):", inv25[1:])
    print("-- inv125 (a=1..16):", inv125[1:])


if __name__ == "__main__":
    if "--emit-tables" in sys.argv:
        emit_lean_tables()
    else:
        t_all = time.time()
        run_census(3, 8)
        run_census(5, 6)
        check_5n1_sqrt_m_resonance()
        print(f"Total runtime: {time.time() - t_all:.2f}s")
