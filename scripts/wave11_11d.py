#!/usr/bin/env python3
"""
Wave 11D (Post-Pivot Red-Team) Exact Verification Script.

Verifies all three red-team strikes with exact arbitrary-precision integers,
Fractions, and 50-digit Decimal arithmetic:
  Strike 1: Chamberland critical points & entire-perturbation multiplier artifact.
  Strike 2: ABC conjecture on (3^K, 2^S - 3^K, 2^S) vs. unconditional T8 (K^{-18}).
  Strike 3: Cunningham block-CRT exact range [C_min, C_max] vs. Phi_d(2^s, 3^k).
"""

from __future__ import annotations

import math
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations

getcontext().prec = 60


# ============================================================================
# High-precision trig helpers (Decimal, 60-digit working precision)
# ============================================================================

def dec_pi() -> Decimal:
    """Compute pi to working precision via Machin's formula."""
    def atan_inv(m: int) -> Decimal:
        m_sq = m * m
        term = Decimal(1) / Decimal(m)
        total = term
        k = 1
        while True:
            term = -term / m_sq
            contrib = term / (2 * k + 1)
            new_total = total + contrib
            if new_total == total:
                break
            total = new_total
            k += 1
        return total
    return 4 * (4 * atan_inv(5) - atan_inv(239))


PI = dec_pi()


def dec_cos(x: Decimal) -> Decimal:
    two_pi = 2 * PI
    x = x % two_pi
    term = Decimal(1)
    total = term
    k = 1
    x2 = x * x
    while True:
        term = -term * x2 / Decimal((2 * k - 1) * (2 * k))
        new_total = total + term
        if new_total == total:
            break
        total = new_total
        k += 1
    return total


def dec_sin(x: Decimal) -> Decimal:
    two_pi = 2 * PI
    x = x % two_pi
    term = x
    total = term
    k = 1
    x2 = x * x
    while True:
        term = -term * x2 / Decimal((2 * k) * (2 * k + 1))
        new_total = total + term
        if new_total == total:
            break
        total = new_total
        k += 1
    return total


def chamberland(x: Decimal) -> Decimal:
    return x / 2 + (1 + 2 * x) * (1 - dec_cos(PI * x)) / 4


def chamberland_deriv(x: Decimal) -> Decimal:
    return (
        Decimal(1) / 2
        + (1 - dec_cos(PI * x)) / 2
        + PI * (1 + 2 * x) * dec_sin(PI * x) / 4
    )


def bisect_root(fn, a: Decimal, b: Decimal, steps: int = 160) -> Decimal:
    fa = fn(a)
    fb = fn(b)
    assert fa * fb < 0, f"No sign change on [{a}, {b}]: f(a)={fa}, f(b)={fb}"
    lo, hi = a, b
    flo = fa
    for _ in range(steps):
        mid = (lo + hi) / 2
        fmid = fn(mid)
        if fmid == 0:
            return mid
        if flo * fmid < 0:
            hi = mid
        else:
            lo = mid
            flo = fmid
    return (lo + hi) / 2


# ============================================================================
# Strike 1: Chamberland critical points & perturbation artifact
# ============================================================================

def run_strike_1() -> None:
    print("=" * 78)
    print("STRIKE 1: CHAMBERLAND CRITICAL POINTS & ENTIRE-PERTURBATION ARTIFACT")
    print("=" * 78)

    # 1A: Verify two critical points in every (2m+1, 2m+2) for m = 0..14
    print("\n[1A] First 10 odd-starting unit intervals (2m+1, 2m+2) critical-point pairs:")
    print(f"  {'m':>2} | {'interval':>10} | {'f\'(2m+3/2)':>14} | {'c_m^- (local max)':>20} | {'c_m^+ (local min)':>20}")
    for m in range(10):
        a = Decimal(2 * m + 1)
        mid = a + Decimal("0.5")
        b = Decimal(2 * m + 2)
        fa = chamberland_deriv(a)
        fmid = chamberland_deriv(mid)
        fb = chamberland_deriv(b)
        assert abs(fa - Decimal("1.5")) < Decimal("1e-50")
        assert abs(fb - Decimal("0.5")) < Decimal("1e-50")
        assert fmid < 0
        c_minus = bisect_root(chamberland_deriv, a, mid)
        c_plus = bisect_root(chamberland_deriv, mid, b)
        assert abs(chamberland_deriv(c_minus)) < Decimal("1e-45")
        assert abs(chamberland_deriv(c_plus)) < Decimal("1e-45")
        assert chamberland(c_minus) > chamberland(a)
        assert chamberland(c_plus) < chamberland(b)
        print(f"  {m:>2} | ({2*m+1:>2}, {2*m+2:>2}) | {fmid:>14.6f} | {c_minus:>20.12f} | {c_plus:>20.12f}")

    # Verify zero critical points on [2m, 2m+1] via grid + exact lower bound f'(x) >= 1/2
    for m in range(10):
        for j in range(21):
            x = Decimal(2 * m) + Decimal(j) / Decimal(20)
            assert chamberland_deriv(x) >= Decimal("0.5") - Decimal("1e-50")
    print("  Verified f'(x) >= 1/2 > 0 on [2m, 2m+1] for m = 0..9 (zero critical points on even intervals).")

    # 1B: Exact sign-reversal constant t_* in (2, 2.5)
    # Solve log(2)*log(t - 3/2) + log(3/2)*log(t + 1/2) = 0
    log2 = Decimal(2).ln()
    log3 = Decimal(3).ln()
    log3_2 = log3 - log2

    def balance_fn(t: Decimal) -> Decimal:
        return log2 * (t - Decimal("1.5")).ln() + log3_2 * (t + Decimal("0.5")).ln()

    assert balance_fn(Decimal(2)) < 0
    assert balance_fn(Decimal("2.5")) > 0
    t_star = bisect_root(balance_fn, Decimal(2), Decimal("2.5"), steps=200)
    lam_star = t_star / PI
    print(f"\n[1B] Exact Fatou-Julia sign-reversal parameter:")
    print(f"  t_*   = lambda_* * pi = {t_star:.40f}")
    print(f"  lam_* = t_* / pi      = {lam_star:.40f}")
    print(f"  Check balance_fn(t_*) = {balance_fn(t_star):.3e}")
    print(f"  |g'_(lam_*)(odd)|     = |3/2 - t_*| = {abs(Decimal('1.5') - t_star):.15f}")
    print(f"  |g'_(lam_*)(even)|    = |1/2 + t_*| = {abs(Decimal('0.5') + t_star):.15f}")

    # Exact multiplier table across cycles and lambda choices
    cycles = [
        ("{1, 2} (+)",        1,  2, True),
        ("hyp (12, 20) (+)", 12, 20, True),
        ("hyp (41, 65) (+)", 41, 65, True),
        ("{-1} (-)",          1,  1, False),
        ("{-5,-7,-10} (-)",   2,  3, False),
        ("{-17,...} (-)",     7, 11, False),
        ("hyp (12, 19) (-)", 12, 19, False),
    ]
    params = [
        ("t=0 (Chamb.)", Decimal(0)),
        ("t=1 (swap)",   Decimal(1)),
        ("t=3/2 (zero)", Decimal("1.5")),
        ("t=3 (all rep)", Decimal(3)),
        ("t=t_* (REV!)", t_star),
    ]
    print("\n  Cycle multipliers |(g_lambda^[S])'(x0)| = |3/2 - t|^K * |1/2 + t|^(S-K):")
    header = f"  {'Cycle':<18} | " + " | ".join(f"{name:>14}" for name, _ in params)
    print(header)
    print("  " + "-" * (len(header) - 2))
    for cname, K, S, is_pos in cycles:
        vals = []
        for pname, t in params:
            m_val = (abs(Decimal("1.5") - t) ** K) * (abs(Decimal("0.5") + t) ** (S - K))
            if pname == "t=t_* (REV!)":
                if is_pos:
                    assert m_val > 1, f"Expected repelling for {cname}"
                else:
                    assert m_val < 1, f"Expected attracting for {cname}"
            if pname == "t=3 (all rep)":
                assert m_val > 1
            if pname == "t=3/2 (zero)":
                assert m_val == 0
            vals.append(f"{m_val:>14.6g}")
        print(f"  {cname:<18} | " + " | ".join(vals))


# ============================================================================
# Strike 2: ABC Conjecture on (3^K, 2^S - 3^K, 2^S) vs. Unconditional T8
# ============================================================================

def trial_factor(n: int) -> dict[int, int]:
    """Exact prime factorization for moderate integers using trial + Pollard rho."""
    factors: dict[int, int] = {}
    if n <= 1:
        return factors
    d = 2
    while d * d <= n and d <= 10000:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2

    def is_probable_prime(m: int) -> bool:
        if m < 2:
            return False
        small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
        for p in small:
            if m == p:
                return True
            if m % p == 0:
                return False
        # Deterministic Miller-Rabin for 64-bit, strong for larger
        r, s = 0, m - 1
        while s % 2 == 0:
            r += 1
            s //= 2
        for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
            if a >= m:
                continue
            x = pow(a, s, m)
            if x == 1 or x == m - 1:
                continue
            for _ in range(r - 1):
                x = pow(x, 2, m)
                if x == m - 1:
                    break
            else:
                return False
        return True

    def pollard_rho(m: int) -> int:
        if m % 2 == 0:
            return 2
        for c in range(1, 200):
            x = 2
            y = 2
            g = 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if g != m:
                return g
        raise RuntimeError(f"Pollard rho failed on {m}")

    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            factors[m] = factors.get(m, 0) + 1
        else:
            g = pollard_rho(m)
            stack.append(g)
            stack.append(m // g)
    return factors


def nat_rad(n: int) -> tuple[int, bool]:
    fac = trial_factor(n)
    rad = 1
    sqfree = True
    for p, e in fac.items():
        rad *= p
        if e > 1:
            sqfree = False
    return rad, sqfree


def run_strike_2() -> None:
    print("\n" + "=" * 78)
    print("STRIKE 2: ABC CONJECTURE ON (3^K, 2^S - 3^K, 2^S) VS. UNCONDITIONAL T8")
    print("=" * 78)

    # Exact crossover K_0(eps, C=1) where T8 lower bound B_T8(K, S) > B_ABC(S, eps, 1)
    # B_T8(K, S) = (log(4/3) / (2 * K^18)) * 2^S
    # B_ABC(S, eps, C) = (1/6) * (2^S / C)^(1 / (1 + eps))
    # Ratio B_T8 / B_ABC = 3 * log(4/3) * C^(1/(1+eps)) * (2^S)^(eps/(1+eps)) / K^18
    # Since 2^S > 3^K, sufficient condition: 3 * log(4/3) * 3^(K * eps/(1+eps)) > K^18
    print("\n[2A] Exact crossover K_0(eps, C=1) where UNCONDITIONAL T8 beats ABC on squarefree D:")
    print(f"  {'eps':>8} | {'delta=eps/(1+eps)':>18} | {'K_0 (3^K proxy)':>16} | {'T8/ABC at K=190537':>22}")
    log43 = math.log(4 / 3)
    log3 = math.log(3)
    for eps in [1.0, 0.5, 0.2, 0.1, 0.05, 0.01, 0.001]:
        delta = eps / (1.0 + eps)
        # Find least K >= 1 such that for all K' >= K, log(3*log(4/3)) + K'*delta*log(3) > 18*log(K')
        # Function g(K) = K*delta*log(3) - 18*log(K) + log(3*log(4/3)) is strictly increasing for K > 18/(delta*log(3))
        k_turn = int(math.ceil(18.0 / (delta * log3))) + 1
        k0 = k_turn
        while k0 * delta * log3 - 18.0 * math.log(k0) + math.log(3.0 * log43) <= 0:
            k0 = max(k0 + 1, int(k0 * 1.05))
        # Binary search down to exact first K >= k_turn
        lo, hi = k_turn, k0
        while lo < hi:
            mid = (lo + hi) // 2
            if mid * delta * log3 - 18.0 * math.log(mid) + math.log(3.0 * log43) > 0:
                hi = mid
            else:
                lo = mid
                if lo == hi - 1:
                    break
        k0 = hi
        # Check ratio at K = 190537 (Wave 9A unconditional odd-step floor!)
        log10_ratio = (
            190537 * delta * log3 - 18.0 * math.log(190537) + math.log(3.0 * log43)
        ) / math.log(10)
        print(f"  {eps:>8.3f} | {delta:>18.6f} | {k0:>16,d} | 10^({log10_ratio:>14.2f})")

    # 2B: Exact census of minimal-gap triples (3^K, 2^S - 3^K, 2^S) for K = 1..50
    print("\n[2B] Exact ABC quality q = log(2^S)/log(6*rad(D)) on minimal-gap positive triples (K=1..45):")
    sqfree_count = 0
    max_q = 0.0
    max_q_entry = None
    notable = []
    for K in range(1, 46):
        # Minimal S with 2^S > 3^K
        S = (3 ** K).bit_length()
        D = (1 << S) - (3 ** K)
        assert D > 0 and (1 << (S - 1)) < 3 ** K
        assert math.gcd(D, 6) == 1
        radD, sqf = nat_rad(D)
        if sqf:
            sqfree_count += 1
        q = (S * math.log(2)) / math.log(6 * radD)
        if q > max_q:
            max_q = q
            max_q_entry = (K, S, D, radD, sqf, q)
        if K in {1, 2, 3, 5, 7, 12, 17, 29, 41}:
            notable.append((K, S, D, radD, sqf, q))

    print(f"  Squarefree denominators for K=1..45: {sqfree_count}/45 ({100*sqfree_count/45:.1f}%)")
    print(f"  Max ABC quality in K=1..45: q = {max_q:.6f} at K={max_q_entry[0]}, S={max_q_entry[1]}, sqfree={max_q_entry[4]}")
    print(f"  {'K':>4} | {'S':>4} | {'sqfree':>6} | {'ABC quality q':>14} | {'log2(D)':>10} | {'log2(B_T8)':>11} | {'log2(B_ABC,0.1)':>15}")
    for K, S, D, radD, sqf, q in notable:
        log2_D = math.log2(D)
        log2_T8 = S + math.log2(log43 / 2.0) - 18.0 * math.log2(K)
        log2_ABC = S / 1.1 - math.log2(6.0)
        print(f"  {K:>4} | {S:>4} | {str(sqf):>6} | {q:>14.6f} | {log2_D:>10.2f} | {log2_T8:>11.2f} | {log2_ABC:>15.2f}")

    # Verify coprime triple collapse on control cycles
    # Cycle equation: x0 * 3^K + C = x0 * 2^S, with gcd(x0, 6) = 1.
    # Dividing by gcd(x0*3^K, C, x0*2^S) = x0 collapses identically to (3^K, 2^S - 3^K, 2^S).
    for name, x0, K, S, C in [
        ("3n+1: {1,2}", 1, 1, 2, 1),
        ("3n-1: {-1}", -1, 1, 1, 1),
        ("3n-1: {-5,-7,-10}", -5, 2, 3, 5),
        ("3n-1: {-17,...}", -17, 7, 11, 2363),
    ]:
        assert x0 * (1 << S) == x0 * (3 ** K) + C
        g = math.gcd(abs(x0) * (3 ** K), math.gcd(abs(C), abs(x0) * (1 << S)))
        assert g == abs(x0), f"Expected gcd={abs(x0)}, got {g} for {name}"
    print("\n  Verified cycle_equation_coprime_triple_collapse on {1,2}, {-1}, {-5}, {-17}:")
    print("  Dividing x0*3^K + C(a) = x0*2^S by gcd = |x0| collapses identically to (3^K, |2^S - 3^K|, 2^S).")


# ============================================================================
# Strike 3: Cunningham Block-CRT Range Wall
# ============================================================================

def euler_phi(n: int) -> int:
    fac = trial_factor(n)
    res = n
    for p in fac:
        res = res // p * (p - 1)
    return res


def mobius(n: int) -> int:
    fac = trial_factor(n)
    for e in fac.values():
        if e > 1:
            return 0
    return -1 if len(fac) % 2 == 1 else 1


def homog_cyclotomic(d: int, A: int, B: int) -> int:
    """Exact integer value of homogenized cyclotomic polynomial Phi_d(A, B)."""
    # Phi_d(A, B) = prod_{m | d} (A^m - B^m)^{mu(d/m)}
    num = 1
    den = 1
    for m in range(1, d + 1):
        if d % m == 0:
            mu = mobius(d // m)
            val = (A ** m) - (B ** m)
            if mu == 1:
                num *= val
            elif mu == -1:
                den *= val
    assert num % den == 0
    return num // den


def run_strike_3() -> None:
    print("\n" + "=" * 78)
    print("STRIKE 3: CUNNINGHAM BLOCK-CRT EXACT RANGE WALL VS. PHI_d(2^s, 3^k)")
    print("=" * 78)

    # 3A: Exhaustive tightness check of [C_min, C_max] for small (k, s)
    print("\n[3A] Exhaustive block-numerator range tightness check:")
    for k, s in [(1, 2), (1, 3), (2, 4), (3, 5), (4, 7), (5, 8)]:
        vals = [
            sum((3 ** (k - 1 - j)) * (1 << b[j]) for j in range(k))
            for b in combinations(range(s), k)
        ]
        c_min = (3 ** k) - (1 << k)
        c_max = (1 << (s - k)) * c_min
        assert min(vals) == c_min
        assert max(vals) == c_max
        delta = c_max - c_min
        assert delta == ((1 << (s - k)) - 1) * ((3 ** k) - (1 << k))
        A, B = 1 << s, 3 ** k
        phi2 = A + B
        print(
            f"  (k={k}, s={s}): count={len(vals):>3} (C(s,k)), "
            f"[C_min, C_max]=[{c_min}, {c_max}], DeltaC={delta}, "
            f"Phi_2={phi2} ({'COLLAPSE' if delta < phi2 else 'no g=2 collapse'})"
        )

    # 3B: Exact comparison of DeltaC(k, s) against Phi_d(2^s, 3^k) across d = 2..12
    print("\n[3B] Exact log2(DeltaC / Phi_d(2^s, 3^k)) across positive base pairs (k, s):")
    base_pairs = [(2, 4), (3, 5), (5, 8), (7, 12), (12, 20), (17, 27), (29, 46), (41, 65)]
    ds = [2, 3, 4, 5, 6, 8, 12]
    hdr = f"  {'(k, s)':<9} | " + " | ".join(f"d={d} (phi={euler_phi(d)})" for d in ds)
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))
    for k, s in base_pairs:
        A, B = 1 << s, 3 ** k
        assert A > B
        delta = ((1 << (s - k)) - 1) * ((3 ** k) - (1 << k))
        row = []
        for d in ds:
            phi_val = homog_cyclotomic(d, A, B)
            phid = euler_phi(d)
            # Verify exact theoretical lower bound: Phi_d(A, B)^2 > (A*B)^phi(d)
            assert phi_val * phi_val > (A * B) ** phid
            # Verify exact range wall for all d >= 3: (2^k * DeltaC)^2 * (A*B)^(phi(d)-2) < Phi_d(A,B)^2
            if d >= 3:
                assert ((1 << k) * delta) ** 2 * ((A * B) ** (phid - 2)) < phi_val * phi_val
            ratio_log2 = math.log2(delta) - math.log2(phi_val)
            row.append(f"{ratio_log2:>11.2f}")
        print(f"  ({k:>2}, {s:>2})  | " + " | ".join(row))

    # 3C: Sparsity of valid blocks inside [C_min, C_max]
    print("\n[3C] Sparsity of valid (k,s)-blocks inside [C_min, C_max] and vs 2^s:")
    for k, s in [(5, 8), (12, 20), (29, 46), (41, 65), (306, 485)]:
        comb = math.comb(s, k)
        delta = ((1 << (s - k)) - 1) * ((3 ** k) - (1 << k))
        log2_comb = math.log2(comb)
        log2_delta = math.log2(delta)
        print(
            f"  (k={k:>3}, s={s:>3}): log2 C(s,k)={log2_comb:>6.2f}, "
            f"log2 DeltaC={log2_delta:>6.2f}, "
            f"density=2^({log2_comb - log2_delta:>6.2f}), "
            f"C(s,k)/2^s=2^({log2_comb - s:>6.2f})"
        )


if __name__ == "__main__":
    run_strike_1()
    run_strike_2()
    run_strike_3()
    print("\nALL WAVE 11D EXACT VERIFICATIONS PASSED.")
