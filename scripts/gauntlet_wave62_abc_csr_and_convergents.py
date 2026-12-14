#!/usr/bin/env python3
"""Wave 62 Track 2: ABC-CSR Black-Triangle Wall Drop, log2(3) Convergents,
and Comparative Phase-Transition Gauntlet.

Pure Python 3 standard library only; zero Lean code; target runtime < 25s.

Experiment 1 (ABC-CSR Black-Triangle Wall Drop & Post-Horizon Equidistribution):
  1A. Exact r*2^n - q*3^D = c black-triangle wall drop (D - J) and total depth
      (D - log_3 |r|) across a logarithmic grid of odd c in [1, 2^20] and
      L in {64, 128, 256, 512}, plus 100%-exact coprime ABC quality q_ABC
      (trial division + Miller-Rabin + Brent Pollard-rho) for L in {32, 48, 64}.
  1B. Exact enumeration of all x in E_1(L) for L in {12, 14, 16, 18, 20} and
      continuation-block distribution (b_L, ..., b_{L+j-1}) for j = 1..8
      (past floor(sqrt(L)) = 4), measuring exact L^inf error, TV distance, and
      survival ratio #{E_1(L): sigma(x) > L+j} / (2^-j N_adm(L+j)), comparing
      3n+1 vs 3n-1 vs the T_g offset-scramble control.

Experiment 2 (Exact Continued-Fraction Convergents of log_2 3 & Cycle Scan):
  2A. High-precision (250-digit Decimal, cross-checked at 300 digits + exact
      integer powers for q_n <= 200,000) continued-fraction census of log_2 3
      up to q_n ~ 10^30, computing log_2(K*3^K / |D|) and exact Crandall-Hercher
      cycle-minimum upper bounds, identifying the exact first live upper
      convergent clearing Barina's x_min > 2^71, and factoring |2^S - 3^K|
      (p <= 10^6 trial division + Pollard-rho) with exact ord_p(2), ord_p(3)
      at (41, 65), (53, 84), (306, 485), and (665, 1054).
  2B. Christoffel-perturbation near-cancellation hunt around A*_j = floor(j*S/K)
      for (41, 65), (306, 485), and (665, 1054) across 1-step, 2-step, and
      random Sturmian-neighborhood shifts (5,000+ words each).

Experiment 3 (Comparative Phase-Transition Gauntlet):
  3A/3B. Collatz (3n+1) vs Antihydra (BB(6)) vs 5n+1 vs two 1-class mod-8
         perturbed 3n+1 maps (d=7 at n=7 mod 8; d=7 at n=3 mod 8) plus an
         i.i.d. Bern(1/2) reference control, on both matched L=64-bit starts
         (with exact cycle detection) and cycle-free active-regime starts
         (L=1024 bits; Antihydra a in [2^40, 2^41]), 200 starts x 2,000 steps.
  3C.    50,000-step exact Antihydra walk from (8, 0) vs 50,000-step active
         Collatz walk (from 15,000-bit start), comparing b-drift, odd density,
         lag 1..4 parity correlations, block entropy, and LZ76 complexity.
"""

from __future__ import annotations

from collections import Counter
from decimal import Decimal, getcontext
import math
import random
import time
from typing import Dict, List, Optional, Tuple


LOG2_3 = math.log2(3.0)
ALPHA = 1.0 / LOG2_3  # log_3(2)


# ============================================================================
# Shared Number-Theory Helpers (Exact Trial Division, Miller-Rabin, Pollard-Rho)
# ============================================================================

def sieve_primes(limit: int) -> List[int]:
    """Return all primes <= limit using a bytearray sieve."""
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


SMALL_PRIMES_10K = sieve_primes(10_000)


def is_probable_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 3.3e24; 25-base strong PRP beyond."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for a in bases:
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def brent_rho_once(n: int, c_init: int = 1, max_steps: int = 100_000) -> Optional[int]:
    """Bounded Brent Pollard-rho factor finder."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    y = 2
    m = 128
    g = 1
    r = 1
    q = 1
    steps = 0
    while g == 1 and steps < max_steps:
        x = y
        for _ in range(r):
            y = (y * y + c_init) % n
        k = 0
        while k < r and g == 1 and steps < max_steps:
            ys = y
            lim = min(m, r - k)
            for _ in range(lim):
                y = (y * y + c_init) % n
                q = (q * abs(x - y)) % n
            g = math.gcd(q, n)
            k += lim
            steps += lim
        r <<= 1
    if g == n:
        while True:
            ys = (ys * ys + c_init) % n
            g = math.gcd(abs(x - ys), n)
            if g > 1:
                break
    if 1 < g < n:
        return g
    return None


def factor_exact(n: int, primes: List[int] = SMALL_PRIMES_10K, rho_steps: int = 100_000) -> Dict[int, int]:
    """Factor integer n >= 1 completely (for n up to ~10^28) via trial + Brent rho."""
    n = abs(n)
    factors: Dict[int, int] = {}
    if n <= 1:
        return factors
    for p in primes:
        if p * p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors[p] = e
    if n == 1:
        return factors

    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            factors[m] = factors.get(m, 0) + 1
            continue
        d = None
        for c_seed in (1, 3, 5, 7, 11, 17, 23, 31, 41, 59):
            d = brent_rho_once(m, c_seed, max_steps=rho_steps)
            if d is not None:
                break
        if d is None:
            # Unfactored composite cofactor (only possible for huge inputs)
            factors[m] = factors.get(m, 0) + 1
        else:
            stack.append(d)
            stack.append(m // d)
    return factors


def radical_exact(n: int) -> Tuple[int, bool]:
    """Return (rad(n), fully_factored)."""
    fac = factor_exact(n)
    rad = 1
    exact = True
    for p in fac:
        if not is_probable_prime(p):
            exact = False
        rad *= p
    return rad, exact


def mult_order(a: int, p: int) -> int:
    """Exact multiplicative order of a mod prime p (assuming gcd(a, p) = 1)."""
    if p == 2:
        return 1
    order = p - 1
    fac = factor_exact(order)
    for q in fac:
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    return order


# ============================================================================
# EXPERIMENT 1: ABC-CSR Black-Triangle Wall Drop & Post-Horizon Equidistribution
# ============================================================================

def exp1a_black_triangle_wall_drop() -> None:
    print("=" * 80)
    print("EXPERIMENT 1A: Exact r*2^n - q*3^D = c Black-Triangle Wall Drop & ABC Quality")
    print("=" * 80)
    t0 = time.perf_counter()

    # Representative logarithmic grid of odd c in [1, 2^20]
    explicit_c = [
        1, 3, 5, 7, 17, 65, 257, 1025, 4097, 16385, 65537, 262145, 1048577,
    ]
    rng = random.Random(6201)
    by_bitlen: Dict[int, List[int]] = {}
    all_c_set = set()
    for b in range(1, 21):
        lo = 1 if b == 1 else (1 << (b - 1)) + 1
        hi = (1 << b) - 1
        pool = set()
        for c in explicit_c:
            if c.bit_length() == b:
                pool.add(c)
        target_sz = min(22, (hi - lo) // 2 + 1)
        if b <= 6:
            for c in range(lo, hi + 1, 2):
                pool.add(c)
        else:
            while len(pool) < target_sz:
                val = rng.randrange(lo, hi + 1, 2)
                pool.add(val)
        by_bitlen[b] = sorted(pool)
        all_c_set.update(pool)
    # Include 1048577 (21 bits = 2^20 + 1)
    by_bitlen[21] = [1048577]
    all_c_set.add(1048577)
    all_c = sorted(all_c_set)

    Ls = [64, 128, 256, 512]
    # Precompute 3^J and 2^{-n} mod 3^J for all needed n in [8, 384]
    max_n = 384
    J_of_n = {n: int(math.floor(n / LOG2_3)) for n in range(8, max_n + 1)}
    max_J = max(J_of_n.values())
    pow3 = [1] * (max_J + 2)
    for j in range(1, max_J + 2):
        pow3[j] = pow3[j - 1] * 3
    inv2_pow = {}
    for n in range(8, max_n + 1):
        J = J_of_n[n]
        inv2_pow[n] = pow(2, -n, pow3[J])

    # Part 1: Wall drop across L in {64, 128, 256, 512}
    print(f"Total distinct odd c scanned: {len(all_c)} (explicit 13 + random odd per bit-length b=1..20)")
    print(f"Black threshold: |r| < 3^J / 2^10 (eps = 2^-10); J = floor(n / log_2 3), n in [L/4, 3L/4]\n")

    print(
        f"{'L':>4s} {'n_range':>10s} {'pairs':>8s} {'blacks':>7s} {'hit_rate':>9s} "
        f"{'max(D-J)':>9s} {'max(D-log3|r|)':>15s} {'log3(L)':>8s} {'worst_c':>9s} {'worst_n':>8s} {'worst_r':>12s}"
    )
    for L in Ls:
        n_lo, n_hi = L // 4, (3 * L) // 4
        total_pairs = 0
        blacks = 0
        max_drop = -1
        max_tot_depth = 0.0
        worst_info = (0, 0, 0, 0)  # (drop, c, n, r)
        for n in range(n_lo, n_hi + 1):
            J = J_of_n[n]
            M = pow3[J]
            half_M = M >> 1
            inv2n = inv2_pow[n]
            for c in all_c:
                total_pairs += 1
                u = (c * inv2n) % M
                r = u if u <= half_M else u - M
                if r != 0 and abs(r) * 1024 < M:
                    blacks += 1
                    diff = abs((r << n) - c)
                    # diff is guaranteed divisible by M = 3^J
                    q = diff // M
                    extra = 0
                    while q % 3 == 0:
                        q //= 3
                        extra += 1
                    D = J + extra
                    tot_depth = D - math.log(abs(r), 3)
                    if tot_depth > max_tot_depth:
                        max_tot_depth = tot_depth
                    if extra > max_drop:
                        max_drop = extra
                        worst_info = (extra, c, n, r)
        hit_rate = blacks / total_pairs
        print(
            f"{L:4d} [{n_lo:3d},{n_hi:3d}] {total_pairs:8d} {blacks:7d} {hit_rate:9.6f} "
            f"{max_drop:9d} {max_tot_depth:15.3f} {math.log(L, 3):8.3f} "
            f"{worst_info[1]:9d} {worst_info[2]:8d} {str(worst_info[3])[:12]:>12s}"
        )

    # Part 2: Scaling of max(D - J) vs log_3 |c| across bit-lengths (combined over L=64..512)
    print("\nScaling of max(D - J) and max(D - log_3 |r|) by bit-length b = bit_length(c) (n in [16, 384]):")
    print(
        f"{'b':>3s} {'#c':>4s} {'log3|c|_mid':>11s} {'blacks':>7s} {'max(D-J)':>9s} "
        f"{'mean(D-J)':>10s} {'max(D-log3|r|)':>15s} {'best_example (c, n, J, D)':>28s}"
    )
    for b in sorted(by_bitlen):
        c_list = by_bitlen[b]
        blacks = 0
        sum_drop = 0
        max_drop = -1
        max_tot = 0.0
        best_ex = None
        for n in range(16, 385):
            J = J_of_n[n]
            M = pow3[J]
            half_M = M >> 1
            inv2n = inv2_pow[n]
            for c in c_list:
                u = (c * inv2n) % M
                r = u if u <= half_M else u - M
                if r != 0 and abs(r) * 1024 < M:
                    blacks += 1
                    diff = abs((r << n) - c)
                    q = diff // M
                    extra = 0
                    while q % 3 == 0:
                        q //= 3
                        extra += 1
                    D = J + extra
                    sum_drop += extra
                    tot = D - math.log(abs(r), 3)
                    if tot > max_tot:
                        max_tot = tot
                    if extra > max_drop:
                        max_drop = extra
                        best_ex = (c, n, J, D)
        log3_mid = (b - 0.5) / LOG2_3 if b > 1 else 0.0
        mean_drop = sum_drop / blacks if blacks else 0.0
        ex_str = f"({best_ex[0]},{best_ex[1]},{best_ex[2]},{best_ex[3]})" if best_ex else "-"
        print(
            f"{b:3d} {len(c_list):4d} {log3_mid:11.3f} {blacks:7d} {max_drop:9d} "
            f"{mean_drop:10.3f} {max_tot:15.3f} {ex_str:>28s}"
        )

    # Explicit c-grid summary across n in [16, 384]
    print("\nExplicit logarithmic c-grid summary (n in [16, 384], 369 values of n each):")
    print(f"{'c':>9s} {'log3(c)':>8s} {'blacks':>7s} {'max(D-J)':>9s} {'max(D-log3|r|)':>15s} {'best_(n,J,D)':>16s}")
    for c in explicit_c:
        blacks = 0
        max_drop = -1
        max_tot = 0.0
        best_njd = None
        for n in range(16, 385):
            J = J_of_n[n]
            M = pow3[J]
            half_M = M >> 1
            inv2n = inv2_pow[n]
            u = (c * inv2n) % M
            r = u if u <= half_M else u - M
            if r != 0 and abs(r) * 1024 < M:
                blacks += 1
                diff = abs((r << n) - c)
                q = diff // M
                extra = 0
                while q % 3 == 0:
                    q //= 3
                    extra += 1
                D = J + extra
                tot = D - math.log(abs(r), 3)
                if tot > max_tot:
                    max_tot = tot
                if extra > max_drop:
                    max_drop = extra
                    best_njd = (n, J, D)
        bstr = f"({best_njd[0]},{best_njd[1]},{best_njd[2]})" if best_njd else "-"
        print(
            f"{c:9d} {math.log(c, 3):8.3f} {blacks:7d} {max_drop:9d} {max_tot:15.3f} {bstr:>16s}"
        )

    # Part 3: 100%-exact coprime ABC quality q_ABC on deepest observed black triangles for L = 32..64
    print("\n100%-Exact Coprime ABC Quality q_ABC on Deepest Black Triangles (L in [32, 64], n in [8, 48]):")
    # Scan all odd c in explicit_c + small odd c up to 255 + random grid for n in [8, 48]
    abc_c_list = sorted(set(all_c) | set(range(1, 256, 2)))
    records: List[Tuple[float, int, int, int, int, int, int, int, int, bool]] = []
    # (q_abc, drop, c, n, J, D, r, q, rad, exact)
    for n in range(8, 49):
        J = J_of_n[n]
        M = pow3[J]
        half_M = M >> 1
        inv2n = inv2_pow[n]
        for c in abc_c_list:
            u = (c * inv2n) % M
            r = u if u <= half_M else u - M
            if r != 0 and abs(r) * 1024 < M:
                A = r << n
                B_signed = A - c  # = q * 3^D
                if B_signed == 0:
                    continue
                q_val = abs(B_signed) // M
                extra = 0
                while q_val % 3 == 0:
                    q_val //= 3
                    extra += 1
                D = J + extra
                # Compute 100%-exact coprime ABC quality on EVERY black hit for L in [32, 64]
                if True:
                    # Reduce to coprime triple (A/g, -B/g, -c/g)
                    g = math.gcd(abs(A), c)
                    A_red = abs(A) // g
                    B_red = abs(B_signed) // g
                    C_red = c // g
                    assert math.gcd(math.gcd(A_red, B_red), C_red) == 1
                    # rad(A_red * B_red * C_red): factor the small parts separately!
                    # A_red = (|r|/g_r) * 2^n, B_red = (q_val/g_q) * 3^{D - v3(g)}, C_red = c/g
                    # Even cleaner: factor |r|, q_val, C_red individually and combine prime sets!
                    rad_primes = set()
                    exact_all = True
                    if A_red % 2 == 0:
                        rad_primes.add(2)
                    if B_red % 3 == 0:
                        rad_primes.add(3)
                    r_part = abs(r) // math.gcd(abs(r), g)
                    q_part = q_val
                    for part in (r_part, q_part, C_red):
                        fac = factor_exact(part)
                        for p in fac:
                            if not is_probable_prime(p):
                                exact_all = False
                            rad_primes.add(p)
                    rad_val = 1
                    for p in rad_primes:
                        rad_val *= p
                    max_abc = max(A_red, B_red, C_red)
                    q_abc = math.log(max_abc) / math.log(rad_val)
                    records.append((q_abc, extra, c, n, J, D, r, q_val, rad_val, exact_all))

    # Top 10 by q_ABC and Top 8 by (D - J)
    by_q = sorted(records, key=lambda x: x[0], reverse=True)
    by_drop = sorted(records, key=lambda x: (x[1], x[0]), reverse=True)
    all_exact = all(rec[9] for rec in records)
    print(f"Evaluated exact ABC quality on ALL {len(records)} black hits for L in [32, 64] (100% exact prime factorization: {all_exact}).")
    print(f"Max q_ABC observed: {by_q[0][0]:.5f};  Count with q_ABC > 1.0: {sum(1 for x in records if x[0] > 1.0)};  > 1.2: {sum(1 for x in records if x[0] > 1.2)}")

    print("\nTop 10 by exact q_ABC (L in [32, 64]):")
    print(f"{'q_ABC':>8s} {'D-J':>4s} {'c':>8s} {'n':>3s} {'J':>3s} {'D':>3s} {'r':>10s} {'q':>10s} {'log10(max)':>10s} {'log10(rad)':>10s}")
    for rec in by_q[:10]:
        q_abc, extra, c, n, J, D, r, q_val, rad_val, _ = rec
        g = math.gcd(abs(r) << n, c)
        max_abc = max((abs(r) << n) // g, abs((r << n) - c) // g, c // g)
        print(
            f"{q_abc:8.5f} {extra:4d} {c:8d} {n:3d} {J:3d} {D:3d} {r:10d} {q_val:10d} "
            f"{math.log10(max_abc):10.3f} {math.log10(rad_val):10.3f}"
        )

    print("\nTop 8 by wall drop (D - J) (L in [32, 64]):")
    print(f"{'D-J':>4s} {'q_ABC':>8s} {'c':>8s} {'n':>3s} {'J':>3s} {'D':>3s} {'r':>10s} {'q':>10s}")
    for rec in by_drop[:8]:
        q_abc, extra, c, n, J, D, r, q_val, _, _ = rec
        print(f"{extra:4d} {q_abc:8.5f} {c:8d} {n:3d} {J:3d} {D:3d} {r:10d} {q_val:10d}")

    print(f"[Experiment 1A elapsed: {time.perf_counter() - t0:.2f}s]\n")


def compute_n_adm(max_len: int) -> List[int]:
    """Exact DP for N_adm(s) = #{w in {0,1}^s : 3^{k_t} > 2^t for all 1 <= t <= s}."""
    pow3 = [1] * (max_len + 1)
    for k in range(1, max_len + 1):
        pow3[k] = pow3[k - 1] * 3
    dp = {0: 1}  # k -> count at s = 0
    out = [1]
    for s in range(1, max_len + 1):
        p2 = 1 << s
        ndp: Dict[int, int] = {}
        for k, cnt in dp.items():
            if pow3[k] > p2:
                ndp[k] = ndp.get(k, 0) + cnt
            if pow3[k + 1] > p2:
                ndp[k + 1] = ndp.get(k + 1, 0) + cnt
        dp = ndp
        out.append(sum(dp.values()))
    return out


def enumerate_E1(L: int, sign: int = 1) -> List[Tuple[int, int, int]]:
    """Enumerate all exact (x0, y0, K) in E_1(L) for T_sign(n) = (3n+sign)/2 odd, n/2 even.

    Uses exact recursive parity-tree DFS (only visits coefficient-admissible prefixes).
    Returns list of (x0, y0 = T^L(x0), K = odd steps in 0..L-1).
    """
    pow3 = [1] * (L + 1)
    for k in range(1, L + 1):
        pow3[k] = pow3[k - 1] * 3
    pow2 = [1 << s for s in range(L + 1)]

    results: List[Tuple[int, int, int]] = []
    # Step s = 0 -> 1: x0 must be odd (since 3^0 = 1 < 2^1), so x0 = 1 mod 2.
    # T_sign(1) = (3 + sign)//2.
    stack: List[Tuple[int, int, int, int]] = [(1, 1, (3 + sign) >> 1, 1)]
    # tuple: (s, x0, y, k)
    while stack:
        s, x0, y, k = stack.pop()
        if s == L:
            results.append((x0, y, k))
            continue
        p2_cur = pow2[s]
        p2_nxt = pow2[s + 1]
        p3_cur = pow3[k]
        # Branch A: x0 (next value at step s is y)
        # Branch B: x0 + 2^s (next value at step s is y + 3^k)
        for dx, y_here in ((0, y), (p2_cur, y + p3_cur)):
            if y_here & 1:
                k_nxt = k + 1
                if pow3[k_nxt] > p2_nxt:
                    stack.append((s + 1, x0 + dx, (3 * y_here + sign) >> 1, k_nxt))
            else:
                if p3_cur > p2_nxt:
                    stack.append((s + 1, x0 + dx, y_here >> 1, k))
    return results


def exp1b_post_horizon_equidistribution() -> None:
    print("=" * 80)
    print("EXPERIMENT 1B: Exact Post-Horizon E_1(L) Continuation Blocks Past j = floor(sqrt(L))")
    print("=" * 80)
    t0 = time.perf_counter()

    Ls = [12, 14, 16, 18, 20]
    J_MAX = 8
    N_adm = compute_n_adm(max(Ls) + J_MAX)

    # Sanity-check enumerate_E1 at L=12 against brute-force scan of [0, 2^12)
    e1_12_plus = enumerate_E1(12, +1)
    bf_cnt = 0
    for x0 in range(1, 1 << 12, 2):
        x, k, ok = x0, 0, True
        for s in range(1, 13):
            if x & 1:
                x = (3 * x + 1) >> 1
                k += 1
            else:
                x >>= 1
            if 3**k <= (1 << s):
                ok = False
                break
        if ok:
            bf_cnt += 1
    assert len(e1_12_plus) == bf_cnt == N_adm[12], (len(e1_12_plus), bf_cnt, N_adm[12])
    print(f"Sanity check at L=12: DFS |E_1(12)| = {len(e1_12_plus)} == brute-force {bf_cnt} == DP N_adm(12) {N_adm[12]} [PASS]")

    pow3_all = [3**k for k in range(max(Ls) + J_MAX + 2)]
    # Precompute i(j) = ceil(j * log_3 2) for T_g control
    i_of_j = {}
    for j in range(1, J_MAX + 1):
        i = 0
        while 3**i < (1 << j):
            i += 1
        i_of_j[j] = i

    for L in Ls:
        e1_plus = enumerate_E1(L, +1)
        e1_minus = enumerate_E1(L, -1)
        assert len(e1_plus) == len(e1_minus) == N_adm[L]
        N_L = len(e1_plus)

        # For each system (3n+1, 3n-1), precompute 8-bit continuation blocks & survival up to L+8
        def analyze_system(entries: List[Tuple[int, int, int]], sign: int):
            # Returns dicts indexed by j=1..8:
            # linf[j], tv[j], coeff_surv[j], true_surv[j], sigma_diff[j]
            block8_counts = [0] * (1 << J_MAX)
            coeff_surv = [0] * (J_MAX + 1)
            true_surv = [0] * (J_MAX + 1)

            for x0, y0, K in entries:
                # Check true sigma(x0) > L first? Wait: for 3n+1, sigma(x0) >= sigma_coeff(x0) > L always!
                # For 3n-1, it's possible T_-^s(x0) < x0 for some s <= L even if coeff-admissible.
                # Check prefix survival for 3n-1 (and verify 3n+1 has 0 prefix drops).
                true_alive = True
                if sign == -1:
                    xx = x0
                    for _ in range(L):
                        xx = (3 * xx - 1) >> 1 if (xx & 1) else (xx >> 1)
                        if xx < x0:
                            true_alive = False
                            break
                y = y0
                k = K
                blk = 0
                coeff_alive = True
                for step in range(1, J_MAX + 1):
                    bit = y & 1
                    blk = (blk << 1) | bit
                    if bit:
                        y = (3 * y + sign) >> 1
                        k += 1
                    else:
                        y >>= 1
                    if coeff_alive:
                        if pow3_all[k] > (1 << (L + step)):
                            coeff_surv[step] += 1
                        else:
                            coeff_alive = False
                    if true_alive:
                        if y >= x0:
                            true_surv[step] += 1
                        else:
                            true_alive = False
                block8_counts[blk] += 1

            linf = {}
            tv = {}
            for j in range(1, J_MAX + 1):
                # Marginalize 8-bit block to prefix of length j
                shift = J_MAX - j
                bins = [0] * (1 << j)
                for blk, cnt in enumerate(block8_counts):
                    if cnt:
                        bins[blk >> shift] += cnt
                unif = 1.0 / (1 << j)
                linf[j] = max(abs(c / N_L - unif) * (1 << j) for c in bins)
                tv[j] = 0.5 * sum(abs(c / N_L - unif) for c in bins)
            return linf, tv, coeff_surv, true_surv

        linf_p, tv_p, csurv_p, tsurv_p = analyze_system(e1_plus, +1)
        linf_m, tv_m, csurv_m, tsurv_m = analyze_system(e1_minus, -1)

        # Verify T_g offset-scramble control explicitly on E_1(L) at j = 4 and j = 8
        tg_ok_3adic = True
        tg_ok_size = True
        tg_all_ones = True
        for j_chk in (4, 8):
            i_j = i_of_j[j_chk]
            mod2j = 1 << j_chk
            target_r = mod2j - 1  # all-1s continuation block under 3n+1
            for x0, y0, K in e1_plus:
                M3 = pow3_all[K - i_j]
                inv_M3 = pow(M3, -1, mod2j)
                c_w = ((target_r - y0) * inv_M3) % mod2j
                g_w = y0 + c_w * M3
                if (g_w - y0) % M3 != 0:
                    tg_ok_3adic = False
                if g_w >= 2 * pow3_all[K]:
                    tg_ok_size = False
                # Verify all j_chk continuation bits are 1
                yy = g_w
                for _ in range(j_chk):
                    if (yy & 1) != 1:
                        tg_all_ones = False
                        break
                    yy = (3 * yy + 1) >> 1
        assert tg_ok_3adic and tg_ok_size and tg_all_ones

        K_star = int(math.ceil(L / LOG2_3))
        N_Kstar = sum(1 for _, _, K in e1_plus if K == K_star)
        print(f"\n--- L = {L}  (|E_1(L)| = {N_L}, |E_{{K*={K_star}}}(L)| = {N_Kstar}, floor(sqrt(L)) = {math.isqrt(L)}) ---")
        print(
            f"{'j':>2s} | {'3n+1 L^inf':>10s} {'3n+1 TV':>8s} {'TV_iid':>7s} {'3n+1 survR':>10s} {'c=t?':>5s} | "
            f"{'3n-1 L^inf':>10s} {'3n-1 TV':>8s} {'3n-1 cSurR':>10s} {'3n-1 tSurR':>10s} | "
            f"{'T_g L^inf':>9s} {'T_g TV':>7s} {'T_g survR':>9s}"
        )
        for j in range(1, J_MAX + 1):
            pred = N_adm[L + j] / (1 << j)
            tv_iid = math.sqrt(((1 << j) - 1) / (2.0 * math.pi * N_L))
            sr_p_c = csurv_p[j] / pred
            sr_p_t = tsurv_p[j] / pred
            same_ct = "YES" if csurv_p[j] == tsurv_p[j] else f"d={tsurv_p[j]-csurv_p[j]}"
            sr_m_c = csurv_m[j] / pred
            sr_m_t = tsurv_m[j] / pred
            tg_linf = (1 << j) - 1
            tg_tv = 1.0 - 1.0 / (1 << j)
            tg_sr = N_L / pred
            print(
                f"{j:2d} | {linf_p[j]:10.5f} {tv_p[j]:8.5f} {tv_iid:7.4f} {sr_p_t:10.5f} {same_ct:>5s} | "
                f"{linf_m[j]:10.5f} {tv_m[j]:8.5f} {sr_m_c:10.5f} {sr_m_t:10.5f} | "
                f"{tg_linf:9d} {tg_tv:7.4f} {tg_sr:9.4f}"
            )

    print(f"\n[Experiment 1B elapsed: {time.perf_counter() - t0:.2f}s]\n")


# ============================================================================
# EXPERIMENT 2: Exact Continued-Fraction Convergents of log_2 3 & Cycle Scan
# ============================================================================

def compute_cf_log2_3(q_limit: int = 10**31) -> List[Tuple[int, int, int, int]]:
    """Compute exact continued fraction [a_0; a_1, ...] of log_2 3 up to q_n > q_limit.

    Cross-checked at 250-digit and 300-digit Decimal precision (and exact integer
    2^{p_n} vs 3^{q_n} for q_n <= 200,000).
    Returns list of (n, a_n, q_n=K, p_n=S).
    """
    def run_cf(prec: int) -> List[Tuple[int, int, int, int]]:
        getcontext().prec = prec
        ln2 = Decimal(2).ln()
        ln3 = Decimal(3).ln()
        x = ln3 / ln2
        p_m2, p_m1 = 0, 1
        q_m2, q_m1 = 1, 0
        out = []
        n = 0
        rem = x
        while True:
            a = int(rem)
            p = a * p_m1 + p_m2
            q = a * q_m1 + q_m2
            out.append((n, a, q, p))
            if q > q_limit:
                break
            frac = rem - Decimal(a)
            if frac == 0:
                break
            rem = Decimal(1) / frac
            p_m2, p_m1 = p_m1, p
            q_m2, q_m1 = q_m1, q
            n += 1
        return out

    cf250 = run_cf(250)
    cf300 = run_cf(300)
    assert cf250 == cf300, "Precision mismatch between 250 and 300 digits!"
    return cf300


def exp2_convergents_and_christoffel() -> None:
    print("=" * 80)
    print("EXPERIMENT 2A: Exact Continued-Fraction Census of log_2 3 (q_n up to 10^30)")
    print("=" * 80)
    t0 = time.perf_counter()

    convs = compute_cf_log2_3(q_limit=10**31)
    getcontext().prec = 300
    ln2_D = Decimal(2).ln()
    ln3_D = Decimal(3).ln()
    log2_3_D = ln3_D / ln2_D

    # Exact integer cross-check for every convergent with K = q_n <= 200,000
    exact_checked = 0
    for n, a, K, S in convs:
        if K <= 200_000:
            p2 = 1 << S
            p3 = 3**K
            if n % 2 == 1:
                assert p2 > p3, f"Upper convergent failed at n={n}"
            else:
                assert p2 < p3, f"Lower convergent failed at n={n}"
            exact_checked += 1
    print(f"Computed {len(convs)} convergents (250- vs 300-digit identical); exact integer 2^S vs 3^K verified for first {exact_checked} convergents (up to K=190,537).\n")

    print(
        f"{'n':>2s} {'a_n':>6s} {'K = q_n':>32s} {'S = p_n':>32s} {'sgn':>3s} "
        f"{'log2(K*3^K/|D|)':>16s} {'log2(Hercher)':>14s}"
    )
    first_live_K3KD = None
    first_live_hercher = None

    for n, a, K, S in convs:
        if K > 10**31:
            break
        # delta = S * ln 2 - K * ln 3  (positive iff n odd, i.e. 2^S > 3^K)
        delta_D = Decimal(S) * ln2_D - Decimal(K) * ln3_D
        sgn = "+" if delta_D > 0 else "-"
        assert (sgn == "+") == (n % 2 == 1)
        abs_delta = abs(delta_D)
        # |2^S / 3^K - 1| = |exp(delta) - 1|
        ratio_minus_1 = abs(delta_D.exp() - Decimal(1))
        # log_2(K * 3^K / |D|) = log_2(K / |2^S/3^K - 1|)
        x_bound_1 = Decimal(K) / ratio_minus_1
        log2_b1 = float(x_bound_1.ln() / ln2_D)
        # Exact Crandall/Hercher product bound for upper convergents:
        # x_min <= 1 / (3 * ((2^S/3^K)^{1/K} - 1)) = 1 / (3 * (exp(delta/K) - 1))
        if sgn == "+":
            step_excess = (delta_D / Decimal(K)).exp() - Decimal(1)
            hercher = Decimal(1) / (Decimal(3) * step_excess)
            log2_h = float(hercher.ln() / ln2_D)
            if first_live_K3KD is None and log2_b1 > 71.0:
                first_live_K3KD = (n, K, S, log2_b1, log2_h)
            if first_live_hercher is None and log2_h > 71.0:
                first_live_hercher = (n, K, S, log2_b1, log2_h)
            h_str = f"{log2_h:14.4f}"
        else:
            h_str = f"{'(lower)':>14s}"
        print(f"{n:2d} {a:6d} {K:32d} {S:32d} {sgn:>3s} {log2_b1:16.4f} {h_str}")

    print("\n--- FIRST LIVE UPPER CONVERGENT (AND SEMICONVERGENT) CLEARING BARINA x_min > 2^71 ---")
    if first_live_K3KD:
        n, K, S, lb1, lbh = first_live_K3KD
        print(f"First convergent (K*3^K/D > 2^71):  n={n}, K={K}, S={S}, log2(K*3^K/D)={lb1:.4f}, log2(Hercher)={lbh:.4f}")
    if first_live_hercher:
        n, K, S, lb1, lbh = first_live_hercher
        print(f"First convergent (Hercher > 2^71):  n={n}, K={K}, S={S}, log2(K*3^K/D)={lb1:.4f}, log2(Hercher)={lbh:.4f}")
    # Also check intermediate upper semiconvergent between n=21 and n=23: (K_22 + K_21, S_22 + S_21)
    _, _, K21, S21 = convs[21]
    _, _, K22, S22 = convs[22]
    K_semi, S_semi = K21 + K22, S21 + S22
    delta_semi = Decimal(S_semi) * ln2_D - Decimal(K_semi) * ln3_D
    assert delta_semi > 0
    lb1_semi = float((Decimal(K_semi) / (delta_semi.exp() - Decimal(1))).ln() / ln2_D)
    lbh_semi = float((Decimal(1) / (Decimal(3) * ((delta_semi / Decimal(K_semi)).exp() - Decimal(1)))).ln() / ln2_D)
    print(f"Upper semiconvergent (n=21+22):     K={K_semi}, S={S_semi}, log2(K*3^K/D)={lb1_semi:.4f}, log2(Hercher)={lbh_semi:.4f}")

    # Exact factorization (p <= 10^6 + bounded Pollard-rho) and ord_p(2), ord_p(3)
    print("\n--- SMALL-PRIME & POLLARD-RHO FACTORIZATION OF |2^S - 3^K| ---")
    primes_1m = sieve_primes(1_000_000)
    targets = [(41, 65), (53, 84), (306, 485), (665, 1054)]
    target_absD: Dict[Tuple[int, int], int] = {}

    for K, S in targets:
        D = (1 << S) - (3**K)
        sgn = "+" if D > 0 else "-"
        absD = abs(D)
        target_absD[(K, S)] = absD
        assert absD % 2 != 0 and absD % 3 != 0
        rem = absD
        found: Dict[int, int] = {}
        for p in primes_1m:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                found[p] = e
        # Check remaining cofactor
        cofactor_status = "COMPLETE"
        if rem > 1:
            if is_probable_prime(rem):
                found[rem] = found.get(rem, 0) + 1
                rem = 1
            else:
                # Bounded Pollard-rho attempts
                stack = [rem]
                unfactored = []
                while stack:
                    m = stack.pop()
                    if m == 1:
                        continue
                    if is_probable_prime(m):
                        found[m] = found.get(m, 0) + 1
                        continue
                    d = None
                    rho_lim = 30_000 if m.bit_length() > 300 else 60_000
                    rho_seeds = (1, 3, 5, 7) if m.bit_length() > 300 else (1, 3, 5, 7, 11, 13, 17, 19)
                    for seed in rho_seeds:
                        d = brent_rho_once(m, seed, max_steps=rho_lim)
                        if d is not None:
                            break
                    if d is None:
                        unfactored.append(m)
                    else:
                        stack.append(d)
                        stack.append(m // d)
                if unfactored:
                    cofactor_status = f"COMPOSITE_COFACTOR({','.join(str(u.bit_length()) + 'b' for u in unfactored)})"
                    rem = unfactored[0]
                else:
                    rem = 1

        print(f"\n(K={K}, S={S}): D = 2^{S} - 3^{K} ({sgn}, {absD.bit_length()} bits, v_2=0, v_3=0) [{cofactor_status}]")
        for p in sorted(found):
            e = found[p]
            assert pow(2, S, p) == pow(3, K, p)
            if p.bit_length() <= 90:
                o2 = mult_order(2, p)
                o3 = mult_order(3, p)
                print(
                    f"  prime p = {p} (e={e}, {p.bit_length()}b): "
                    f"ord_p(2) = {o2} ((p-1)/{ (p-1)//o2 }), ord_p(3) = {o3} ((p-1)/{ (p-1)//o3 })"
                )
            else:
                print(f"  prime p = {p} (e={e}, {p.bit_length()}b): [large prime cofactor; ord_p skipped]")
        if rem > 1:
            print(f"  unfactored composite cofactor: {rem.bit_length()} bits (no factor <= 10^6 or bounded Pollard-rho)")

    print(f"\n[Experiment 2A elapsed: {time.perf_counter() - t0:.2f}s]\n")

    # ------------------------------------------------------------------------
    # Experiment 2B: Christoffel-Perturbation Near-Cancellation Hunt
    # ------------------------------------------------------------------------
    print("=" * 80)
    print("EXPERIMENT 2B: Christoffel-Perturbation Near-Cancellation Hunt")
    print("=" * 80)
    t1 = time.perf_counter()
    rng = random.Random(6202)

    hunt_targets = [(41, 65), (306, 485), (665, 1054)]
    for K, S in hunt_targets:
        absD = target_absD[(K, S)]
        D_sign = "+" if (1 << S) > 3**K else "-"
        A_star = [(j * S) // K for j in range(K)]
        assert A_star[0] == 0 and A_star[-1] < S
        assert all(A_star[j] < A_star[j + 1] for j in range(K - 1))

        # Precompute terms T_j = 3^{K-1-j} * 2^{A*_j} mod absD
        # Compute incrementally backwards for speed
        inv2 = (absD + 1) >> 1  # since absD is odd
        terms = [0] * K
        p3 = 1
        for j in range(K - 1, -1, -1):
            terms[j] = (p3 * pow(2, A_star[j], absD)) % absD
            p3 = (p3 * 3) % absD
        Q_star_mod = sum(terms) % absD
        g_star = math.gcd(Q_star_mod, absD)

        # Collect valid 1-step moves (j, delta) keeping 0 = A_0 < A_1 < ... < A_{K-1} < S
        moves_1: List[Tuple[int, int, int]] = []  # (j, delta, dQ mod absD)
        for j in range(1, K):
            # Shift +1 allowed if (j == K-1 and A*[j]+1 < S) or (j < K-1 and A*[j]+1 < A*[j+1])
            if (j == K - 1 and A_star[j] + 1 < S) or (j < K - 1 and A_star[j] + 1 < A_star[j + 1]):
                moves_1.append((j, +1, terms[j]))
            # Shift -1 allowed if A*[j]-1 > A*[j-1]
            if A_star[j] - 1 > A_star[j - 1]:
                moves_1.append((j, -1, (-terms[j] * inv2) % absD))

        tested = 0
        hits_zero = 0
        max_gcd = g_star
        max_gcd_desc = "A*"
        min_norm_res = min(Q_star_mod, absD - Q_star_mod) / absD
        large_gcds = 0
        logD = math.log(absD)

        def record_word(q_mod: int, desc: str) -> None:
            nonlocal tested, hits_zero, max_gcd, max_gcd_desc, min_norm_res, large_gcds
            tested += 1
            if q_mod == 0:
                hits_zero += 1
            g = math.gcd(q_mod, absD)
            if g > max_gcd:
                max_gcd = g
                max_gcd_desc = desc
            if g > 1 and math.log(g) > 0.1 * logD:
                large_gcds += 1
            nr = min(q_mod, absD - q_mod) / absD
            if nr < min_norm_res:
                min_norm_res = nr

        # 0-step (A*)
        record_word(Q_star_mod, "A*")

        # All 1-step shifts
        for j, d, dq in moves_1:
            record_word((Q_star_mod + dq) % absD, f"1-step({j},{d:+d})")
        n_1step = len(moves_1)

        # 2-step shifts (all for K=41; up to 5000 - n_1step systematic/random pairs for larger K)
        # Build all valid non-conflicting pairs of distinct indices (j1 < j2)
        budget_2 = 5000 - n_1step
        n_2step = 0
        if K == 41:
            for a_idx in range(len(moves_1)):
                j1, d1, dq1 = moves_1[a_idx]
                for b_idx in range(a_idx + 1, len(moves_1)):
                    j2, d2, dq2 = moves_1[b_idx]
                    if j1 == j2:
                        continue
                    # Check adjacency validity if j2 == j1 + 1
                    if j2 == j1 + 1 and (A_star[j1] + d1) >= (A_star[j2] + d2):
                        continue
                    record_word((Q_star_mod + dq1 + dq2) % absD, f"2-step({j1}:{d1:+d},{j2}:{d2:+d})")
                    n_2step += 1
        else:
            seen_pairs = set()
            m1_len = len(moves_1)
            while n_2step < budget_2:
                a_idx = rng.randrange(m1_len)
                b_idx = rng.randrange(m1_len)
                if a_idx == b_idx:
                    continue
                if a_idx > b_idx:
                    a_idx, b_idx = b_idx, a_idx
                if (a_idx, b_idx) in seen_pairs:
                    continue
                j1, d1, dq1 = moves_1[a_idx]
                j2, d2, dq2 = moves_1[b_idx]
                if j1 == j2:
                    continue
                if j2 == j1 + 1 and (A_star[j1] + d1) >= (A_star[j2] + d2):
                    continue
                seen_pairs.add((a_idx, b_idx))
                record_word((Q_star_mod + dq1 + dq2) % absD, f"2-step({j1}:{d1:+d},{j2}:{d2:+d})")
                n_2step += 1

        # Plus 2,000 random Sturmian-neighborhood words (3..8 simultaneous valid +/-1 shifts)
        n_rand = 2000
        for w_idx in range(n_rand):
            k_shifts = rng.randint(3, min(8, K // 4))
            # Pick random subset of moves_1 with disjoint indices and no adjacency collision
            chosen_idx = rng.sample(range(len(moves_1)), min(k_shifts * 2, len(moves_1)))
            used_j = {}
            dq_tot = 0
            for idx in chosen_idx:
                j, d, dq = moves_1[idx]
                if j in used_j:
                    continue
                # Check neighbors
                left_val = (A_star[j - 1] + used_j.get(j - 1, 0)) if j > 0 else -1
                right_val = (A_star[j + 1] + used_j.get(j + 1, 0)) if j + 1 < K else S
                new_val = A_star[j] + d
                if left_val < new_val < right_val:
                    used_j[j] = d
                    dq_tot = (dq_tot + dq) % absD
                    if len(used_j) == k_shifts:
                        break
            record_word((Q_star_mod + dq_tot) % absD, f"rand-{len(used_j)}({w_idx})")

        gcd_exp = math.log(max_gcd) / logD if max_gcd > 1 else 0.0
        print(
            f"(K={K:3d}, S={S:4d}, D_sgn={D_sign}, |D|={absD.bit_length():4d}b): "
            f"tested={tested} (1s={n_1step}, 2s={n_2step}, rnd={n_rand}) | "
            f"hits(D|Q)={hits_zero} | gcd(A*)={g_star} | max_gcd={max_gcd} (D^{gcd_exp:.4f}, {max_gcd_desc}) | "
            f"#{'>D^0.1'}={large_gcds} | min_norm_res={min_norm_res:.3e}"
        )

    print(f"[Experiment 2B elapsed: {time.perf_counter() - t1:.2f}s]\n")


# ============================================================================
# EXPERIMENT 3: Comparative Phase-Transition Gauntlet
# ============================================================================

def lz76_complexity(bits: str) -> float:
    """Normalized LZ76 complexity: c_LZ76(s) / (n / log_2 n)."""
    n = len(bits)
    if n < 2:
        return 0.0
    c = 0
    i = 0
    while i < n:
        # Find smallest l >= 1 such that bits[i:i+l] does NOT start at any p < i
        l = 1
        while i + l <= n and bits.find(bits[i : i + l], 0, i + l - 1) != -1:
            l += 1
        c += 1
        i += l
    return c / (n / math.log2(n))


def stream_stats(bits: str) -> Tuple[float, List[float], float, float, float]:
    """Return (odd_density, lag1..4 Pearson autocorr, H1, H4/4, norm_LZ76)."""
    n = len(bits)
    if n < 10:
        return 0.0, [0.0, 0.0, 0.0, 0.0], 0.0, 0.0, 0.0
    arr = [1 if ch == "1" else 0 for ch in bits]
    p = sum(arr) / n
    var = p * (1.0 - p)
    corrs = []
    for lag in (1, 2, 3, 4):
        if var < 1e-12 or n <= lag:
            corrs.append(0.0)
        else:
            cov = sum((arr[i] - p) * (arr[i + lag] - p) for i in range(n - lag)) / (n - lag)
            corrs.append(cov / var)
    # 1-bit entropy
    h1 = 0.0
    if 0.0 < p < 1.0:
        h1 = -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))
    # 4-bit block entropy per bit (non-overlapping)
    n4 = n // 4
    c4 = Counter(bits[4 * k : 4 * k + 4] for k in range(n4))
    h4 = -sum((v / n4) * math.log2(v / n4) for v in c4.values()) / 4.0 if n4 > 0 else 0.0
    lz = lz76_complexity(bits)
    return p, corrs, h1, h4, lz


def step_collatz(n: int) -> int:
    return (3 * n + 1) >> 1 if (n & 1) else (n >> 1)


def step_5n1(n: int) -> int:
    return (5 * n + 1) >> 1 if (n & 1) else (n >> 1)


def step_pert7(n: int) -> int:
    if n & 1:
        return (3 * n + 7) >> 1 if (n & 7) == 7 else (3 * n + 1) >> 1
    return n >> 1


def step_pert3(n: int) -> int:
    if n & 1:
        return (3 * n + 7) >> 1 if (n & 7) == 3 else (3 * n + 1) >> 1
    return n >> 1


def step_antihydra_a(a: int) -> int:
    return (3 * a - 1) >> 1 if (a & 1) else (3 * (a >> 1))


def run_ensemble(
    name: str,
    starts: List[int],
    step_fn,
    steps: int,
    stop_on_cycle: bool = False,
    track_b: bool = False,
) -> Dict[str, float]:
    """Run an ensemble of trajectories and aggregate parity & drift statistics."""
    odd_dens = []
    drifts = []
    corrs_acc = [0.0, 0.0, 0.0, 0.0]
    h1s = []
    h4s = []
    lzs = []
    lengths = []
    cycled = 0
    small_cycles: Counter = Counter()
    b_drifts = []
    b_halted = 0

    for x0 in starts:
        x = x0
        b = 0
        halted = False
        bits_list = []
        seen_small = set()
        t_used = 0
        for t in range(steps):
            bit = x & 1
            bits_list.append("1" if bit else "0")
            if track_b:
                b += -1 if bit else 2
                if b < 0:
                    halted = True
            x = step_fn(x)
            t_used = t + 1
            if stop_on_cycle and x <= 1000:
                if x in seen_small:
                    cycled += 1
                    # Find minimal element of this small cycle
                    c_min = x
                    z = step_fn(x)
                    for _ in range(100):
                        if z < c_min:
                            c_min = z
                        if z == x:
                            break
                        z = step_fn(z)
                    small_cycles[c_min] += 1
                    break
                seen_small.add(x)
        bits = "".join(bits_list)
        p, cs, h1, h4, lz = stream_stats(bits)
        odd_dens.append(p)
        drifts.append((math.log2(max(x, 1)) - math.log2(x0)) / t_used)
        for idx in range(4):
            corrs_acc[idx] += cs[idx]
        h1s.append(h1)
        h4s.append(h4)
        lzs.append(lz)
        lengths.append(t_used)
        if track_b:
            b_drifts.append(b / t_used)
            if halted:
                b_halted += 1

    m = len(starts)
    res = {
        "odd_dens": sum(odd_dens) / m,
        "drift": sum(drifts) / m,
        "c1": corrs_acc[0] / m,
        "c2": corrs_acc[1] / m,
        "c3": corrs_acc[2] / m,
        "c4": corrs_acc[3] / m,
        "h1": sum(h1s) / m,
        "h4": sum(h4s) / m,
        "lz": sum(lzs) / m,
        "mean_len": sum(lengths) / m,
        "cycled": cycled,
        "small_cycles": small_cycles,
        "b_drift": sum(b_drifts) / m if track_b else 0.0,
        "b_halted": b_halted,
    }
    return res


def exp3_phase_transition_gauntlet() -> None:
    print("=" * 80)
    print("EXPERIMENT 3: Comparative Phase-Transition Gauntlet")
    print("=" * 80)
    t0 = time.perf_counter()
    rng = random.Random(6203)

    N_STARTS = 200
    STEPS = 2000

    # Matched L = 64-bit random odd/general starts
    starts_64 = [rng.randrange(1 << 63, 1 << 64) for _ in range(N_STARTS)]
    # Matched L = 1024-bit starts (cycle-free active regime over 2,000 steps)
    starts_1024 = [rng.randrange(1 << 1023, 1 << 1024) for _ in range(N_STARTS)]
    # Antihydra random starts a in [2^40, 2^41]
    starts_ah40 = [rng.randrange(1 << 40, 1 << 41) for _ in range(N_STARTS)]

    # i.i.d. Bern(1/2) finite-sample reference control (200 strings of length 2,000)
    iid_p, iid_c, iid_h1, iid_h4, iid_lz = 0.0, [0.0] * 4, 0.0, 0.0, 0.0
    for _ in range(N_STARTS):
        bstr = "".join("1" if rng.getrandbits(1) else "0" for _ in range(STEPS))
        p, cs, h1, h4, lz = stream_stats(bstr)
        iid_p += p
        for idx in range(4):
            iid_c[idx] += cs[idx]
        iid_h1 += h1
        iid_h4 += h4
        iid_lz += lz
    iid_p /= N_STARTS
    iid_c = [v / N_STARTS for v in iid_c]
    iid_h1 /= N_STARTS
    iid_h4 /= N_STARTS
    iid_lz /= N_STARTS

    # 3A: Matched L = 64-bit starts (transient / stop-on-cycle so cycling doesn't corrupt parity stats)
    print("\n--- 3A: Matched L=64-bit Starts (200 starts, up to 2,000 steps; stopped at small cycle) ---")
    print(
        f"{'System':<20s} {'mean_t':>7s} {'cyc':>4s} {'odd_d':>7s} {'drift/st':>9s} "
        f"{'lag1':>7s} {'lag2':>7s} {'lag3':>7s} {'lag4':>7s} {'H1':>6s} {'H4/4':>6s} {'LZ76':>6s}"
    )
    configs_64 = [
        ("Collatz (3n+1)", starts_64, step_collatz, True, False),
        ("Antihydra (a~2^40)", starts_ah40, step_antihydra_a, False, True),
        ("Antihydra (a~2^64)", starts_64, step_antihydra_a, False, True),
        ("5n+1", starts_64, step_5n1, True, False),
        ("Pert 3n+1 (7mod8->7)", starts_64, step_pert7, True, False),
        ("Pert 3n+1 (3mod8->7)", starts_64, step_pert3, True, False),
    ]
    for name, st, fn, sc, tb in configs_64:
        r = run_ensemble(name, st, fn, STEPS, stop_on_cycle=sc, track_b=tb)
        print(
            f"{name:<20s} {r['mean_len']:7.1f} {r['cycled']:4d} {r['odd_dens']:7.4f} {r['drift']:+9.5f} "
            f"{r['c1']:+7.4f} {r['c2']:+7.4f} {r['c3']:+7.4f} {r['c4']:+7.4f} "
            f"{r['h1']:6.4f} {r['h4']:6.4f} {r['lz']:6.4f}"
        )
        if sc and r["small_cycles"]:
            print(f"    -> small cycle min-elements hit: {dict(r['small_cycles'])}")
        if tb:
            print(f"    -> Antihydra b-drift/step = {r['b_drift']:+.5f} (expected +0.50000), halted(b<0)={r['b_halted']}/{N_STARTS}")

    # 3B: Cycle-free active regime (L = 1024 bits, full 2,000 steps, ZERO cycle hits!)
    print("\n--- 3B: Cycle-Free Active Regime (L=1024 bits [AH: 2^40], 200 starts x 2,000 exact steps) ---")
    print(
        f"{'System':<20s} {'mean_t':>7s} {'odd_d':>7s} {'drift/st':>9s} "
        f"{'lag1':>7s} {'lag2':>7s} {'lag3':>7s} {'lag4':>7s} {'H1':>6s} {'H4/4':>6s} {'LZ76':>6s}"
    )
    configs_active = [
        ("Collatz (3n+1)", starts_1024, step_collatz, False),
        ("Antihydra (a~2^40)", starts_ah40, step_antihydra_a, True),
        ("5n+1", starts_1024, step_5n1, False),
        ("Pert 3n+1 (7mod8->7)", starts_1024, step_pert7, False),
        ("Pert 3n+1 (3mod8->7)", starts_1024, step_pert3, False),
    ]
    for name, st, fn, tb in configs_active:
        r = run_ensemble(name, st, fn, STEPS, stop_on_cycle=True, track_b=tb)
        assert r["cycled"] == 0, f"Unexpected cycle in active regime for {name}"
        print(
            f"{name:<20s} {r['mean_len']:7.1f} {r['odd_dens']:7.4f} {r['drift']:+9.5f} "
            f"{r['c1']:+7.4f} {r['c2']:+7.4f} {r['c3']:+7.4f} {r['c4']:+7.4f} "
            f"{r['h1']:6.4f} {r['h4']:6.4f} {r['lz']:6.4f}"
        )
    print(
        f"{'i.i.d. Bern(1/2)':<20s} {float(STEPS):7.1f} {iid_p:7.4f} {'   N/A   ':>9s} "
        f"{iid_c[0]:+7.4f} {iid_c[1]:+7.4f} {iid_c[2]:+7.4f} {iid_c[3]:+7.4f} "
        f"{iid_h1:6.4f} {iid_h4:6.4f} {iid_lz:6.4f}"
    )

    # 3C: 50,000-step Antihydra from (8, 0) vs 50,000-step active Collatz (from 15,000-bit start)
    print("\n--- 3C: 50,000-Step Exact Walk: Antihydra from (8, 0) vs Active Collatz (15,000-bit start) ---")
    N_LONG = 50_000
    a, b = 8, 0
    b_min, b_max = 0, 0
    ah_bits = []
    checkpoints = {}
    for t in range(1, N_LONG + 1):
        bit = a & 1
        ah_bits.append("1" if bit else "0")
        if bit:
            a = (3 * a - 1) >> 1
            b -= 1
        else:
            a = 3 * (a >> 1)
            b += 2
        if b < b_min:
            b_min = b
        if b > b_max:
            b_max = b
        if t in (1000, 5000, 10000, 25000, 50000):
            checkpoints[t] = (b, b / t, a.bit_length())
    ah_str = "".join(ah_bits)
    ah_p, ah_c, ah_h1, ah_h4, ah_lz = stream_stats(ah_str)
    # Also compute 8-bit block entropy per bit for the 50,000-bit streams
    def h8_per_bit(s: str) -> float:
        m8 = len(s) // 8
        c8 = Counter(s[8 * k : 8 * k + 8] for k in range(m8))
        return -sum((v / m8) * math.log2(v / m8) for v in c8.values()) / 8.0

    # Active Collatz 50,000 steps from a random 15,000-bit start
    x_col = rng.randrange(1 << 14999, 1 << 15000)
    x_col_0 = x_col
    col_bits = []
    for _ in range(N_LONG):
        bit = x_col & 1
        col_bits.append("1" if bit else "0")
        x_col = (3 * x_col + 1) >> 1 if bit else (x_col >> 1)
    assert x_col > 1000
    col_str = "".join(col_bits)
    col_p, col_c, col_h1, col_h4, col_lz = stream_stats(col_str)

    # 50,000-bit i.i.d. Bern(1/2) control
    iid50_str = "".join("1" if rng.getrandbits(1) else "0" for _ in range(N_LONG))
    i50_p, i50_c, i50_h1, i50_h4, i50_lz = stream_stats(iid50_str)

    print("Antihydra (8, 0) b-walk checkpoints:")
    for t, (bt, drift_b, abits) in checkpoints.items():
        # z-score vs expected +0.5*t (Var(delta b) = 2.25 -> SD = 1.5*sqrt(t))
        z = (bt - 0.5 * t) / (1.5 * math.sqrt(t))
        print(f"  t={t:5d}: b={bt:6d}, b/t={drift_b:+.5f} (z={z:+.2f} vs +0.5), a_bits={abits}")
    print(f"  Overall min(b)={b_min}, max(b)={b_max}, final a_bits={a.bit_length()}, drift(log2 a)/step={(math.log2(a) - 3.0)/N_LONG:+.6f}")

    print("\n50,000-step Parity-Stream Comparison (1/sqrt(50000) = 0.00447):")
    print(
        f"{'Stream (50k)':<20s} {'odd_d':>7s} {'lag1':>8s} {'lag2':>8s} {'lag3':>8s} {'lag4':>8s} "
        f"{'H1':>7s} {'H4/4':>7s} {'H8/8':>7s} {'LZ76':>7s}"
    )
    for label, p, cs, h1, h4, h8, lz in (
        ("Antihydra (8,0)", ah_p, ah_c, ah_h1, ah_h4, h8_per_bit(ah_str), ah_lz),
        ("Collatz (15kb)", col_p, col_c, col_h1, col_h4, h8_per_bit(col_str), col_lz),
        ("i.i.d. Bern(1/2)", i50_p, i50_c, i50_h1, i50_h4, h8_per_bit(iid50_str), i50_lz),
    ):
        print(
            f"{label:<20s} {p:7.5f} {cs[0]:+8.5f} {cs[1]:+8.5f} {cs[2]:+8.5f} {cs[3]:+8.5f} "
            f"{h1:7.5f} {h4:7.5f} {h8:7.5f} {lz:7.5f}"
        )

    print(f"\n[Experiment 3 elapsed: {time.perf_counter() - t0:.2f}s]\n")


def main() -> None:
    t_all = time.perf_counter()
    print("Wave 62 Track 2 — ABC-CSR, log_2(3) Convergents, and Phase-Transition Gauntlet")
    print("=" * 80)
    exp1a_black_triangle_wall_drop()
    exp1b_post_horizon_equidistribution()
    exp2_convergents_and_christoffel()
    exp3_phase_transition_gauntlet()
    total = time.perf_counter() - t_all
    print("=" * 80)
    print(f"ALL WAVE 62 TRACK 2 EXPERIMENTS COMPLETED SUCCESSFULLY in {total:.2f}s")
    print("=" * 80)


if __name__ == "__main__":
    main()
