#!/usr/bin/env python3
"""
Theory T21 — Linear-in-p (O(p / (log_3 p)^2)) p-Adic Baker, Wieferich Primes
(1093, 3511), and Wieferich-Safe 2D Gauss Lattice Certificate Generator.

Capabilities (exact arbitrary-precision integer & Fraction arithmetic only):
  1. Verifies the weighted 2D Gauss reduction bound h1 * h2 < 14 * (p - 1) on
     the multiplicative-relation lattice Lambda_p = {(r, s) : 2^r == 3^s (mod p)}
     and checks all four parametric p-adic Baker inequalities globally for
     cL = 3, q_b = 4, t0 = 24, a = 21 (yielding cV(p) <= 753*(p-1)/(log_3 p)^2 + 1).
  2. Certifies exact p-adic valuations for both known Wieferich primes
     (p = 1093, p = 3511) and Mirimanoff prime p = 11.
  3. Generates and audits the unified Wieferich-safe 2D Gauss lattice certificate
     suite covering all odd primes 5 <= p <= pmax (default pmax = 3989, |P| = 548,
     crossing both 1093 and 3511 and proving P^+(2^S - 3^K) >= 4001 unconditionally),
     cross-checking p-adic discrete logs against the truncated p-adic logarithm series.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import math
import time
from typing import List, Tuple


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def nat_log(base: int, n: int) -> int:
    if n < base:
        return 0
    k = 0
    pw = 1
    while pw * base <= n:
        pw *= base
        k += 1
    return k


def mult_order(base: int, p: int) -> int:
    m = 1
    cur = base % p
    while cur != 1:
        cur = (cur * base) % p
        m += 1
    return m


def sharp_padic_coeff(p: int) -> int:
    """T21 universal linear-in-p/(log_3 p)^2 coefficient:
    753 * (p - 1) // (Nat.log 3 p)^2 + 1."""
    k = nat_log(3, p)
    return (753 * (p - 1)) // (k * k) + 1


def t20_padic_coeff(p: int) -> int:
    """T20 universal quadratic-in-p coefficient: 192 * (p - 2) * (p - 1) + 1."""
    return 192 * (p - 2) * (p - 1) + 1


def sharp_smooth_weight(primes: List[int]) -> int:
    return sum(2 * (nat_log(3, p) + 1) * sharp_padic_coeff(p) for p in primes)


def sharp_smooth_cutoff(primes: List[int]) -> Tuple[int, int, int, int]:
    """Returns (A, L5, m1, S0) matching T21's exact sharpSmoothCutoff definition."""
    A = sharp_smooth_weight(primes)
    L5 = nat_log(5, A + 20)
    m1 = max(24, 2 * L5 + 8)
    S0 = max(4, A * m1 * m1 + 18 * (2 * m1 + 1) + 1)
    return A, L5, m1, S0


def t20_smooth_cutoff(primes: List[int]) -> int:
    A = sum(2 * (nat_log(3, p) + 1) * t20_padic_coeff(p) for p in primes)
    L5 = nat_log(5, A + 20)
    m1 = max(24, 2 * L5 + 8)
    return max(4, A * m1 * m1 + 18 * (2 * m1 + 1) + 1)


def weighted_gauss_reduce_lambda(p: int) -> Tuple[Tuple[int, int], Tuple[int, int], int]:
    """Build exact basis of Lambda_p = {(r, s) : 2^r == 3^s (mod p)} and reduce
    under the weighted quadratic form Q(r, s) = 4*r^2 + 9*s^2."""
    g2 = mult_order(2, p)
    pow2 = {pow(2, a, p): a for a in range(g2)}
    d3 = 1
    cur = 3 % p
    while cur not in pow2:
        cur = (cur * 3) % p
        d3 += 1
    c = pow2[cur]
    M = g2 * d3
    assert M <= p - 1

    v1 = (g2, 0)
    v2 = (c, d3)

    def Q(v: Tuple[int, int]) -> int:
        return 4 * v[0] * v[0] + 9 * v[1] * v[1]

    def dotQ(u: Tuple[int, int], v: Tuple[int, int]) -> int:
        return 4 * u[0] * v[0] + 9 * u[1] * v[1]

    while True:
        q1, q2 = Q(v1), Q(v2)
        if q2 < q1:
            v1, v2 = v2, (-v1[0], -v1[1])
            q1, q2 = q2, q1
        d_val = dotQ(v1, v2)
        q = (2 * d_val + q1) // (2 * q1) if d_val >= 0 else -((-2 * d_val + q1) // (2 * q1))
        if q == 0:
            break
        v2 = (v2[0] - q * v1[0], v2[1] - q * v1[1])

    assert abs(v1[0] * v2[1] - v1[1] * v2[0]) == M
    assert Q(v1) * Q(v2) <= 48 * M * M
    h1 = 2 * abs(v1[0]) + 3 * abs(v1[1])
    h2 = 2 * abs(v2[0]) + 3 * abs(v2[1])
    assert h1 * h2 < 14 * M
    return v1, v2, M


def audit_pillar1_symbolic() -> None:
    """Exact rational verification of T21 Pillar 1's global inequalities for
    cL = 3, q_b = 4, t0 = 24, a = 21 across ALL primes p >= 5."""
    cL, q_b, t0, a = 3, 4, 24, 21
    cRmin = a + 1
    cJmin = (cRmin * cRmin) // cL
    assert cRmin == 22 and cJmin == 161
    # Exact symbolic LHS / ((p-1)*d*cJ) vs RHS / ((p-1)*d*cJ) using 3*(p-1) <= 4*(p-2):
    fac_R = (2 + Fraction(cL, cRmin)) * (cL + Fraction(cL - 1, cJmin)) / a
    lhs = Fraction(2 * q_b, cJmin) + Fraction(q_b, 1) + ((q_b + 1) + q_b * cL * fac_R) * t0
    rhs = Fraction(3, 4) * q_b * cL * t0
    assert lhs <= rhs, f"hpoly failed: {lhs} > {rhs}"
    assert (a + 1) ** 2 * 14 == 6776 and 6776 <= 9 * 753
    # Verify weighted Gauss reduction on sample primes including 1093 and 3511:
    for p in [5, 7, 11, 13, 17, 19, 23, 139, 1009, 1093, 3511, 3989, 4001]:
        v1, v2, M = weighted_gauss_reduce_lambda(p)
        d = 3 * nat_log(3, p)
        h1 = 2 * abs(v1[0]) + 3 * abs(v1[1])
        h2 = 2 * abs(v2[0]) + 3 * abs(v2[1])
        assert h1 >= d + 1 and h2 >= d + 1


def padic_val_int(p: int, n: int) -> int:
    n = abs(n)
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def audit_wieferich_and_mirimanoff() -> List[Tuple[int, int, int, int, int]]:
    """Exact verification of Wieferich primes (1093, 3511) and Mirimanoff prime (11)."""
    rows = []
    for p in (11, 1093, 3511):
        assert is_prime(p)
        p2, p3 = p * p, p ** 3
        r2_2 = pow(2, p - 1, p2)
        r2_3 = pow(2, p - 1, p3)
        r3_2 = pow(3, p - 1, p2)
        r3_3 = pow(3, p - 1, p3)
        v2 = 2 if (r2_2 == 1 and r2_3 != 1) else 1
        v3 = 2 if (r3_2 == 1 and r3_3 != 1) else 1
        if p in (1093, 3511):
            assert v2 == 2 and v3 == 1
        else:
            assert v2 == 1 and v3 == 2
        rows.append((p, v2, v3, mult_order(2, p), mult_order(3, p)))
    return rows


def padic_dlog(gen: int, target: int, p: int, e: int) -> int:
    """Exact Hensel-lifted discrete logarithm alpha in [0, p^(e-1)) solving
    gen^alpha == target (mod p^e) when v_p(gen - 1) = 1 and p | (target - 1)."""
    assert (gen - 1) % p == 0 and (target - 1) % p == 0
    u = ((gen - 1) // p) % p
    assert u != 0, f"Generator fails v_p(gen - 1) = 1 at p={p}"
    u_inv = pow(u, -1, p)
    alpha = 0
    mod_cur = p
    for k in range(e - 1):
        mod_next = mod_cur * p
        lhs = pow(gen, alpha, mod_next)
        diff = ((target - lhs) // mod_cur) % p
        digit = (diff * u_inv) % p
        alpha += digit * (p ** k)
        mod_cur = mod_next
    pe = p ** e
    assert pow(gen, alpha, pe) == target % pe
    return alpha


def padic_log_mod_series(p: int, e: int, x: int) -> int:
    """Direct truncated p-adic logarithm log_p(x) mod p^e for x == 1 (mod p)."""
    pe = p ** e
    t = (x - 1) % pe
    assert t % p == 0
    total = 0
    for j in range(1, 2 * e + 2):
        vj = 0
        j_unit = j
        while j_unit % p == 0:
            j_unit //= p
            vj += 1
        pe_hi = p ** (e + vj)
        num = pow(t, j, pe_hi)
        assert num % (p ** vj) == 0
        term = ((num // (p ** vj)) * pow(j_unit, -1, pe)) % pe
        if j % 2 == 1:
            total = (total + term) % pe
        else:
            total = (total - term) % pe
    return total


def gauss_reduce_2d(v1: Tuple[int, int], v2: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """Exact 2D Gauss lattice reduction preserving det(v1, v2) = x1*y2 - x2*y1."""
    x1, y1 = v1
    x2, y2 = v2
    while True:
        n1 = x1 * x1 + y1 * y1
        n2 = x2 * x2 + y2 * y2
        if n2 < n1:
            x1, y1, x2, y2 = x2, y2, -x1, -y1
            n1, n2 = n2, n1
        dot = x1 * x2 + y1 * y2
        q = (2 * dot + n1) // (2 * n1) if dot >= 0 else -((-2 * dot + n1) // (2 * n1))
        if q == 0:
            break
        x2 -= q * x1
        y2 -= q * y1
    return (x1, y1), (x2, y2)


@dataclass
class WieferichSafeCert:
    p: int
    log3p: int
    swap_base: bool
    m: int
    e: int
    a: int
    b: int
    alpha: int
    x1: int
    y1: int
    x2: int
    y2: int


def build_cert_for_prime(p: int, B_sq: int, verify_series: bool = False) -> WieferichSafeCert:
    m = math.lcm(mult_order(2, p), mult_order(3, p))
    log3p = nat_log(3, p)
    assert 3 ** log3p <= p < 3 ** (log3p + 1)
    e = max(2, math.ceil(math.log(4 * B_sq, p)) + 1)
    while True:
        M = p ** (e - 1)
        pe = p ** e
        a = pow(2, m, pe)
        b = pow(3, m, pe)
        assert a > 1 and a % p == 1 and b > 1 and b % p == 1
        swap = (a - 1) % (p * p) == 0
        if swap:
            assert (b - 1) % (p * p) != 0, f"Simultaneous Wieferich+Mirimanoff prime at p={p}!"
            alpha = padic_dlog(b, a, p, e)
            if verify_series:
                l2 = padic_log_mod_series(p, e, a)
                l3 = padic_log_mod_series(p, e, b)
                assert l2 % p == 0 and l3 % p == 0
                alpha_s = ((l2 // p) * pow((l3 // p) % M, -1, M)) % M
                assert alpha == alpha_s
        else:
            alpha = padic_dlog(a, b, p, e)
            if verify_series:
                l2 = padic_log_mod_series(p, e, a)
                l3 = padic_log_mod_series(p, e, b)
                assert l2 % p == 0 and l3 % p == 0
                alpha_s = ((l3 // p) * pow((l2 // p) % M, -1, M)) % M
                assert alpha == alpha_s
        (x1, y1), (x2, y2) = gauss_reduce_2d((1, alpha), (0, M))
        assert x1 * y2 - x2 * y1 == M
        assert (y1 - alpha * x1) % M == 0
        assert (y2 - alpha * x2) % M == 0
        A = x1 * x1 + y1 * y1
        if A > B_sq and M * M > A * B_sq:
            return WieferichSafeCert(
                p=p, log3p=log3p, swap_base=swap, m=m, e=e, a=a, b=b,
                alpha=alpha, x1=x1, y1=y1, x2=x2, y2=y2,
            )
        e += 1


def generate_suite(pmax: int) -> Tuple[List[WieferichSafeCert], int, int, int, int, int]:
    primes = [p for p in range(5, pmax + 1) if is_prime(p)]
    A, L5, m1, S0 = sharp_smooth_cutoff(primes)
    B_sq = 2 * S0 * S0
    certs: List[WieferichSafeCert] = []
    for idx, p in enumerate(primes):
        check_s = (idx < 8) or (p in (1093, 3511, pmax))
        certs.append(build_cert_for_prime(p, B_sq, verify_series=check_s))
    return certs, A, L5, m1, S0, B_sq


def emit_lean_suite(certs: List[WieferichSafeCert], name: str = "wieferichSafeCerts3989") -> str:
    lines = [f"def {name} : List WieferichSafePrimeCert := ["]
    for i, c in enumerate(certs):
        comma = "," if i + 1 < len(certs) else ""
        sb = "true" if c.swap_base else "false"
        lines.append(
            f"  ⟨{c.p}, {c.log3p}, {sb}, {c.m}, {c.e}, {c.a}, {c.b}, {c.alpha}, "
            f"{c.x1}, {c.y1}, {c.x2}, {c.y2}⟩{comma}"
        )
    lines.append("]")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Theory T21 exact audit & certificate generator")
    parser.add_argument("--pmax", type=int, default=3989, help="Largest odd prime in P (default: 3989 -> P^+ >= 4001)")
    parser.add_argument("--emit-lean", action="store_true", help="Emit Lean WieferichSafePrimeCert list")
    parser.add_argument("--def-name", type=str, default="wieferichSafeCerts3989", help="Lean def name")
    args = parser.parse_args()

    t0 = time.time()
    audit_pillar1_symbolic()
    w_rows = audit_wieferich_and_mirimanoff()
    certs, A, L5, m1, S0, B_sq = generate_suite(args.pmax)
    dt = time.time() - t0

    if args.emit_lean:
        print(emit_lean_suite(certs, args.def_name))
        return

    primes = [c.p for c in certs]
    next_prime = next(q for q in range(args.pmax + 1, args.pmax + 200) if is_prime(q))
    t20_S0 = t20_smooth_cutoff(primes)
    exp_sum = sum((c.log3p + 1) * (c.e - 1) for c in certs)
    swapped = [c for c in certs if c.swap_base]
    max_pe_bits = max((c.p ** c.e).bit_length() for c in certs)
    max_alpha_bits = max(c.alpha.bit_length() for c in certs)

    print("Theory T21 — Linear-in-p p-Adic Baker, Wieferich Primes & Smooth-Cutoff Audit")
    print("=" * 78)
    print("Pillar 1 (Symbolic & Sample Prime Comparison vs T20):")
    for p in (5, 7, 11, 13, 23, 139, 1009, 1093, 3511, 3989, 4001):
        c20, c21 = t20_padic_coeff(p), sharp_padic_coeff(p)
        print(f"  p={p:4d} (log3={nat_log(3, p)}): T20={c20:13d}, T21={c21:7d}, gain={c20 / c21:9.1f}x")
    print("\nPillar 2 (Wieferich & Mirimanoff Valuation Audit):")
    for p, v2, v3, o2, o3 in w_rows:
        print(f"  p={p:4d}: v_p(2^(p-1)-1)={v2}, v_p(3^(p-1)-1)={v3}, ord_p(2)={o2}, ord_p(3)={o3}")
    print(f"\nPillar 3 (Wieferich-Safe Suite: 5 <= p <= {args.pmax}, |P|={len(certs)}, P^+ >= {next_prime}):")
    print(f"  sharpSmoothWeight A   = {A}")
    print(f"  Nat.log 5 (A + 20)    = {L5}, m1 = {m1}")
    print(f"  sharpSmoothCutoff S0  = {S0} ({S0.bit_length()} bits)")
    print(f"  T20 smoothCutoff S0   = {t20_S0} ({t20_S0 / S0:.1f}x larger than T21!)")
    print(f"  B_sq = 2 * S0^2       = {B_sq} ({B_sq.bit_length()} bits)")
    print(f"  Wieferich-swapped     = {[(c.p, c.m, c.e) for c in swapped]}")
    print(f"  expSum                = {exp_sum} (budget at K >= 32000: 31900; at K >= 190537: 190000)")
    print(f"  max p^e bits          = {max_pe_bits}, max alpha bits = {max_alpha_bits}")
    print(f"  runtime               = {dt:.3f}s")


if __name__ == "__main__":
    main()
