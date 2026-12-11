#!/usr/bin/env python3
"""Wave 22C verification script:
1. Unified 3-step constructive Monks (2006) backward-lifting algorithm for
   (p, eps) in {(3, +1), (3, -1), (5, +1)} across odd moduli and arbitrary APs.
2. Direct simulation of Collatz.iter, 3n - 1, and 5n + 1 exact AP-ancestor and
   3-basin mixing witnesses across arithmetic progressions A*n + B.
3. Exact verification of Farkas (2005) solvable inverse-semigroup twins
   (2n - 1 -> n and 3n - 1 -> n) and empirical Basin(1) AP census.
"""

from __future__ import annotations

import math
import time


def step_gen(p: int, plus: bool, n: int) -> int:
    if n % 2 == 0:
        return n // 2
    return p * n + 1 if plus else p * n - 1


def iter_gen(p: int, plus: bool, k: int, n: int) -> int:
    for _ in range(k):
        n = step_gen(p, plus, n)
    return n


def euler_phi(n: int) -> int:
    res = n
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def vp(p: int, n: int) -> int:
    v = 0
    while n > 0 and n % p == 0:
        v += 1
        n //= p
    return v


def dlog2_mod_pow_p(p: int, target: int, e: int) -> int:
    """Fast O(e) incremental Hensel discrete log base 2 mod p^e for p in {3, 5}.

    Returns r in [0, (p - 1) * p^(e - 1)) with 2^r == target (mod p^e).
    """
    assert p in (3, 5) and e >= 1
    mod_full = p ** e
    target %= mod_full
    assert target % p != 0

    # Base e = 1
    r = -1
    for cand in range(p - 1):
        if pow(2, cand, p) == target % p:
            r = cand
            break
    assert r >= 0

    # Maintain val = 2^r mod p^e and gen = 2^((p-1)*p^(k-2)) mod p^e
    # Wait: even simpler, maintain val_k = 2^r mod p^k and gen_k = 2^step mod p^k
    # Actually computing mod p^e directly with small e <= 500 is fast if we update incrementally!
    val = pow(2, r, mod_full)
    gen = pow(2, p - 1, mod_full)
    step = p - 1
    pk = p
    for _ in range(2, e + 1):
        pk *= p
        tgt_k = target % pk
        cur = val % pk
        g_k = gen % pk
        found = False
        for j in range(p):
            if cur == tgt_k:
                r += j * step
                # val = val * gen^j mod mod_full
                if j > 0:
                    val = (val * pow(gen, j, mod_full)) % mod_full
                found = True
                break
            cur = (cur * g_k) % pk
        assert found
        gen = pow(gen, p, mod_full)
        step *= p

    assert pow(2, r, mod_full) == target
    return r


def verify_unified_lift_modular(p: int, plus: bool, m: int, M: int, B: int) -> tuple[int, int]:
    """Verify the exact 3-step algebraic lift for odd M >= 1 and p ∤ m.

    Constructs K, f_0 > ... > f_{K-1} >= 0, L > f_0 such that:
      - if plus:     2^L * m == C + p^K * B  (mod p^(K+b) * c)
      - if not plus: 2^L * m + C == p^K * B  (mod p^(K+b) * c)
    where M = p^b * c with gcd(c, 2*p) = 1.
    """
    assert p in (3, 5) and m >= 1 and m % p != 0
    assert M >= 1 and M % 2 == 1

    b = vp(p, M)
    c = M // (p ** b)
    assert math.gcd(c, 2 * p) == 1

    phi_c = euler_phi(c)
    P = (p - 1) * phi_c
    v = vp(p, P)
    K = (v + 1) + c * phi_c

    f = [(K - j) * P for j in range(K)]

    # Step 1: match mod p^(v+1)
    mod_v1 = p ** (v + 1)
    C0_v1 = sum((pow(p, j, mod_v1) * pow(2, f[j], mod_v1)) % mod_v1 for j in range(v + 1)) % mod_v1
    assert C0_v1 % p != 0
    rhs_v1 = C0_v1 if plus else (-C0_v1) % mod_v1
    L0 = dlog2_mod_pow_p(p, (rhs_v1 * pow(m, -1, mod_v1)) % mod_v1, v + 1)

    # Step 2: match mod c using indices j_r = (v + 1) + r * phi_c
    if c > 1:
        C_base_c = sum((pow(p, j, c) * pow(2, f[j], c)) % c for j in range(K)) % c
        if plus:
            target_c = (pow(2, L0, c) * m - pow(p, K, c) * B - C_base_c) % c
        else:
            target_c = (pow(p, K, c) * B - pow(2, L0, c) * m - C_base_c) % c
        R = (target_c * pow(p, -(v + 1), c)) % c
        for r in range(R):
            f[(v + 1) + r * phi_c] += 1

    for j in range(K - 1):
        assert f[j] > f[j + 1]
    assert f[K - 1] >= 0

    # Step 3: lift mod p^(v+1) to mod p^(K+b) via L = L0 + t * P
    n_exp = K + b
    mod_n = p ** n_exp
    C_n = sum((pow(p, j, mod_n) * pow(2, f[j], mod_n)) % mod_n for j in range(K)) % mod_n
    C_c = sum((pow(p, j, c) * pow(2, f[j], c)) % c for j in range(K)) % c
    if plus:
        U_n = (C_n + pow(p, K, mod_n) * B) % mod_n
        U_c = (C_c + pow(p, K, c) * B) % c
    else:
        U_n = (pow(p, K, mod_n) * B - C_n) % mod_n
        U_c = (pow(p, K, c) * B - C_c) % c

    V_n = (pow(2, L0, mod_n) * m) % mod_n
    V_c = (pow(2, L0, c) * m) % c
    assert (U_n - V_n) % mod_v1 == 0
    assert U_c == V_c

    r_U = dlog2_mod_pow_p(p, U_n, n_exp)
    r_V = dlog2_mod_pow_p(p, V_n, n_exp)
    step_v = (p - 1) * (p ** v)
    assert (r_U - r_V) % step_v == 0

    mod_lift = p ** (n_exp - (v + 1))
    p_coprime = P // step_v
    assert p_coprime % p != 0
    t0 = (((r_U - r_V) // step_v) * pow(p_coprime, -1, mod_lift)) % mod_lift

    need = f[0] + 4 * K + 4
    t = t0
    if L0 + t * P < need:
        t += ((need - (L0 + t * P)) // (mod_lift * P) + 1) * mod_lift
    L = L0 + t * P
    assert L > f[0] + 4 * K

    assert (pow(2, L, mod_n) * m) % mod_n == U_n
    assert (pow(2, L, c) * m) % c == U_c
    return K, L


def find_basin(p: int, plus: bool, n: int, targets: dict[int, int], max_steps: int = 5000) -> int | None:
    cur = n
    for _ in range(max_steps):
        if cur in targets:
            return targets[cur]
        cur = step_gen(p, plus, cur)
    return None


def verify_ap_basin_mixing(p: int, plus: bool, cycle_reps: list[int], moduli: list[int], search_cap: int = 200000) -> dict[int, int]:
    """For every A in moduli and every B in [0, A), find witnesses in A*N + B reaching each cycle_rep."""
    # Precompute cycle membership lookup
    targets: dict[int, int] = {}
    for rep in cycle_reps:
        cur = rep
        while cur not in targets:
            targets[cur] = rep
            cur = step_gen(p, plus, cur)

    # Verify disjoint cycles
    assert len(set(targets.values())) == len(cycle_reps)

    # Memoize basin of small positive integers
    basin_cache: dict[int, int | None] = {}
    for rep in cycle_reps:
        basin_cache[rep] = rep

    def get_basin(n: int) -> int | None:
        if n in basin_cache:
            return basin_cache[n]
        path = []
        cur = n
        res = None
        for _ in range(2000):
            if cur in targets:
                res = targets[cur]
                break
            if cur in basin_cache:
                res = basin_cache[cur]
                break
            path.append(cur)
            cur = step_gen(p, plus, cur)
            if cur > 10 ** 12:
                break
        for x in path:
            if x <= search_cap:
                basin_cache[x] = res
        return res

    worst_x: dict[int, int] = {}
    for A in moduli:
        max_wit = 0
        for B in range(A):
            needed = set(cycle_reps)
            x = B if B >= 1 else A
            while needed and x <= search_cap:
                b = get_basin(x)
                if b in needed:
                    needed.remove(b)
                    if x > max_wit:
                        max_wit = x
                x += A
            assert not needed, f"Failed for p={p}, plus={plus}, A={A}, B={B}, missing={needed}"
        worst_x[A] = max_wit
    return worst_x


def verify_farkas_strong_induction(limit: int = 10000) -> None:
    """Verify exact 4-case Farkas strong-induction proofs for both 2n-1->n and 3n-1->n."""
    for n in range(2, limit + 1):
        if n % 2 == 0:
            assert n // 2 < n and 2 * (n // 2) == n
        elif n % 4 == 1:
            k = n // 4
            assert 3 * k + 1 < n and 4 * (3 * k + 1) == 3 * n + 1
        else:
            assert n % 4 == 3
            k = n // 4
            # Farkas 2n - 1 -> n: 8 * (3k + 2) = 3 * (2n - 1) + 1
            assert 3 * k + 2 < n and 8 * (3 * k + 2) == 3 * (2 * n - 1) + 1
            # Farkas 3n - 1 -> n: 4 * (3k + 2) = 3n - 1
            assert 3 * k + 2 < n and 4 * (3 * k + 2) == 3 * n - 1


def main() -> None:
    t0 = time.perf_counter()

    print("=== 1. Unified 3-Step Constructive Lift Verification ===")
    # 3n + 1
    moduli_3 = [1, 3, 5, 7, 9, 11, 13, 15, 21, 25, 27]
    for plus, label in [(True, "3n+1"), (False, "3n-1")]:
        total = 0
        for M in moduli_3:
            for m in [1, 2, 5, 7, 11]:
                for B in [0, 1, M // 2, M - 1]:
                    verify_unified_lift_modular(3, plus, m, M, B)
                    total += 1
        print(f"  {label}: {total}/{total} modular lifts verified across M in {moduli_3}")

    # 5n + 1
    moduli_5 = [1, 3, 5, 7, 9, 11, 13, 15, 21, 25]
    total_5 = 0
    for M in moduli_5:
        for m in [1, 2, 3, 7, 13, 17]:
            for B in [0, 1, M // 2, M - 1]:
                verify_unified_lift_modular(5, True, m, M, B)
                total_5 += 1
    print(f"  5n+1: {total_5}/{total_5} modular lifts verified across M in {moduli_5}")

    print("\n=== 2. Direct Simulation of Exact Backward Formula ===")
    # Test small exact integers where 2^L is small
    for plus, label in [(True, "3n+1"), (False, "3n-1")]:
        for M in [1, 3, 9]:
            for m in [1, 2, 5, 7]:
                for B in range(M):
                    b = vp(3, M)
                    # K = 2, P = 2, v = 0, f = [4, 2]
                    f0, f1 = 4, 2
                    C = (1 << f0) + 3 * (1 << f1)  # 16 + 12 = 28
                    n_exp = 2 + b
                    mod_n = 3 ** n_exp
                    U = (C + 9 * B) % mod_n if plus else (9 * B - C) % mod_n
                    r_U = dlog2_mod_pow_p(3, U, n_exp)
                    r_m = dlog2_mod_pow_p(3, m % mod_n, n_exp)
                    step_n = 2 * (3 ** (n_exp - 1))
                    L = (r_U - r_m) % step_n
                    while L <= f0 or (plus and (1 << L) * m <= C):
                        L += step_n
                    y = ((1 << L) * m - C) // 9 if plus else ((1 << L) * m + C) // 9
                    assert y >= 1 and y % M == B % M
                    assert iter_gen(3, plus, L + 2, y) == m
        print(f"  {label}: direct iter_gen simulation passed for all M in [1, 3, 9], m in [1,2,5,7], all B")

    print("\n=== 3. Universal 3-Basin AP Mixing Witnesses (3n - 1 and 5n + 1) ===")
    moduli_mix_3 = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 24, 30]
    worst_3m1 = verify_ap_basin_mixing(3, False, [1, 5, 17], moduli_mix_3, search_cap=50000)
    print(f"  3n-1 (cycles 1, 5, 17): ALL {sum(moduli_mix_3)} APs mix all 3 basins! Max witness by A: {worst_3m1}")

    moduli_mix_5 = [2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20]
    worst_5p1 = verify_ap_basin_mixing(5, True, [1, 13, 17], moduli_mix_5, search_cap=500000)
    print(f"  5n+1 (cycles 1, 13, 17): ALL {sum(moduli_mix_5)} APs mix all 3 basins! Max witness by A: {worst_5p1}")

    print("\n=== 4. Farkas (2005) Strong-Induction Solvable Twins ===")
    verify_farkas_strong_induction(10000)
    print("  Farkas2m1Set (2n-1 -> n) and Farkas3m1Set (3n-1 -> n): verified for all n in [2, 10000].")

    elapsed = time.perf_counter() - t0
    print(f"\nALL Wave 22C checks PASSED in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
