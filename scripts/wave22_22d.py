#!/usr/bin/env python3
"""
Wave 22D — Exact p-Adic Logarithm & 2D Gauss Lattice Certificate Generator
for Unconditional Smooth-Denominator & Prime-Power Exclusion on Frozen Collatz.iter.

For every prime p in [5, pmax] (default pmax = 1009, covering all 167 odd primes
in [5, 1009] and proving P^+(2^S - 3^K) >= 1013 unconditionally):
  1. Computes T20's exact smoothCutoff(P) and B_sq = 2 * S0^2.
  2. Computes m = lcm(ord_p(2), ord_p(3)) | (p - 1).
  3. Finds minimal e >= 2 such that M = p^(e-1) admits a Gauss-reduced basis
     v1 = (x1, y1), v2 = (x2, y2) of the lattice S == alpha * K (mod M) with:
       - x1 * y2 - x2 * y1 = M
       - y_i == alpha * x_i (mod M)
       - A = x1^2 + y1^2 > B_sq  and  M^2 > A * B_sq.
  4. Independently cross-checks alpha against T19's truncated p-adic logarithm
     series on a sample of primes and verifies every single congruence and
     inequality using exact arbitrary-precision integer arithmetic.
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


def smooth_weight(primes: List[int]) -> int:
    return sum(
        2 * (nat_log(3, p) + 1) * (192 * (p - 2) * (p - 1) + 1)
        for p in primes
    )


def smooth_cutoff(primes: List[int]) -> Tuple[int, int, int, int]:
    """Returns (A, L5, m1, S0) matching T20's exact smoothCutoff definition."""
    A = smooth_weight(primes)
    L5 = nat_log(5, A + 20)
    m1 = max(24, 2 * L5 + 8)
    S0 = max(4, A * m1 * m1 + 18 * (2 * m1 + 1) + 1)
    return A, L5, m1, S0


def mult_order(base: int, p: int) -> int:
    m = 1
    cur = base % p
    while cur != 1:
        cur = (cur * base) % p
        m += 1
    return m


def padic_dlog(a: int, b: int, p: int, e: int) -> int:
    """Exact Hensel-lifted discrete logarithm alpha in [0, p^(e-1)) solving
    a^alpha == b (mod p^e) for a == 1 (mod p), a != 1 (mod p^2), b == 1 (mod p)."""
    assert (a - 1) % p == 0 and (b - 1) % p == 0
    u = ((a - 1) // p) % p
    assert u != 0, f"Wieferich prime encountered at p={p}"
    u_inv = pow(u, -1, p)
    alpha = 0
    mod_cur = p
    for k in range(e - 1):
        mod_next = mod_cur * p
        lhs = pow(a, alpha, mod_next)
        diff = ((b - lhs) // mod_cur) % p
        digit = (diff * u_inv) % p
        alpha += digit * (p ** k)
        mod_cur = mod_next
    pe = p ** e
    assert pow(a, alpha, pe) == b % pe
    return alpha


def padic_log_mod_series(p: int, e: int, x: int) -> int:
    """Direct T19-style truncated p-adic logarithm log_p(x) mod p^e for x == 1 (mod p)."""
    pe = p ** e
    t = (x - 1) % pe
    assert t % p == 0
    total = 0
    t_pow = t
    # Terms j = 1 .. 2e are more than sufficient since v_p(t^j / j) >= j - log_p(j) >= e
    for j in range(1, 2 * e + 2):
        # Extract v_p(j)
        vj = 0
        j_unit = j
        while j_unit % p == 0:
            j_unit //= p
            vj += 1
        # Compute t^j / j modulo p^e using p^(e + vj) precision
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
        # Nearest integer to dot / n1
        q = (2 * dot + n1) // (2 * n1) if dot >= 0 else -((-2 * dot + n1) // (2 * n1))
        if q == 0:
            break
        x2 -= q * x1
        y2 -= q * y1
    return (x1, y1), (x2, y2)


@dataclass
class PrimeCert:
    p: int
    log3p: int
    m: int
    e: int
    a: int
    b: int
    alpha: int
    x1: int
    y1: int
    x2: int
    y2: int


def build_cert_for_prime(p: int, B_sq: int, verify_series: bool = False) -> PrimeCert:
    m = math.lcm(mult_order(2, p), mult_order(3, p))
    log3p = nat_log(3, p)
    assert 3 ** log3p <= p < 3 ** (log3p + 1)
    # Initial guess for e so M = p^(e-1) >= 4 * B_sq
    e = max(2, math.ceil(math.log(4 * B_sq, p)) + 1)
    while True:
        M = p ** (e - 1)
        pe = p ** e
        a = pow(2, m, pe)
        b = pow(3, m, pe)
        assert a > 1 and a % p == 1 and (a - 1) % (p * p) != 0, f"Wieferich failure at p={p}"
        alpha = padic_dlog(a, b, p, e)
        if verify_series:
            l2 = padic_log_mod_series(p, e, a)
            l3 = padic_log_mod_series(p, e, b)
            assert l2 % p == 0 and l3 % p == 0
            l2_red = (l2 // p) % M
            l3_red = (l3 // p) % M
            alpha_series = (l3_red * pow(l2_red, -1, M)) % M
            assert alpha == alpha_series, f"Series mismatch at p={p}"
        (x1, y1), (x2, y2) = gauss_reduce_2d((1, alpha), (0, M))
        assert x1 * y2 - x2 * y1 == M
        assert (y1 - alpha * x1) % M == 0
        assert (y2 - alpha * x2) % M == 0
        A = x1 * x1 + y1 * y1
        if A > B_sq and M * M > A * B_sq:
            return PrimeCert(p=p, log3p=log3p, m=m, e=e, a=a, b=b, alpha=alpha,
                             x1=x1, y1=y1, x2=x2, y2=y2)
        e += 1


def generate_certificates(pmax: int) -> Tuple[List[PrimeCert], int, int, int, int, int]:
    primes = [p for p in range(5, pmax + 1) if is_prime(p)]
    A, L5, m1, S0 = smooth_cutoff(primes)
    B_sq = 2 * S0 * S0
    certs: List[PrimeCert] = []
    for idx, p in enumerate(primes):
        certs.append(build_cert_for_prime(p, B_sq, verify_series=(idx < 10)))
    return certs, A, L5, m1, S0, B_sq


def emit_lean_certs(certs: List[PrimeCert]) -> str:
    lines = ["def primeCerts1009 : List PrimeCert := ["]
    for i, c in enumerate(certs):
        comma = "," if i + 1 < len(certs) else ""
        lines.append(
            f"  ⟨{c.p}, {c.log3p}, {c.m}, {c.e}, {c.a}, {c.b}, {c.alpha}, "
            f"{c.x1}, {c.y1}, {c.x2}, {c.y2}⟩{comma}"
        )
    lines.append("]")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 22D p-adic Gauss lattice certificate generator")
    parser.add_argument("--pmax", type=int, default=1009, help="Largest odd prime in P (default: 1009)")
    parser.add_argument("--emit-lean", action="store_true", help="Emit Lean certificate list")
    args = parser.parse_args()

    t0 = time.time()
    certs, A, L5, m1, S0, B_sq = generate_certificates(args.pmax)
    dt = time.time() - t0

    next_prime = next(q for q in range(args.pmax + 1, args.pmax + 100) if is_prime(q))
    exp_sum = sum((c.log3p + 1) * (c.e - 1) for c in certs)
    max_pe_bits = max((c.p ** c.e).bit_length() for c in certs)
    max_alpha_bits = max(c.alpha.bit_length() for c in certs)

    if args.emit_lean:
        print(emit_lean_certs(certs))
        return

    print(f"Wave 22D Certificate Audit (pmax = {args.pmax}, |P| = {len(certs)}, next prime = {next_prime})")
    print(f"  smoothWeight A       = {A}")
    print(f"  Nat.log 5 (A + 20)   = {L5}")
    print(f"  m1                   = {m1}")
    print(f"  smoothCutoff S0      = {S0} ({S0.bit_length()} bits)")
    print(f"  B_sq = 2 * S0^2      = {B_sq} ({B_sq.bit_length()} bits)")
    print(f"  sum (log3 p + 1)(e-1)= {exp_sum} (budget from K >= 190537: 190000; ratio {190000 / exp_sum:.1f}x)")
    print(f"  max p^e bit length   = {max_pe_bits} bits")
    print(f"  max alpha bit length = {max_alpha_bits} bits")
    print(f"  generation + audit   = {dt:.3f}s")
    print("\nSample certificates (p <= 23 and p = 137, 1009):")
    for c in certs:
        if c.p <= 23 or c.p in (137, 139, 509, 1009):
            A_norm = c.x1 * c.x1 + c.y1 * c.y1
            M = c.p ** (c.e - 1)
            lb = min(A_norm, (M * M) // A_norm)
            print(
                f"  p={c.p:4d} (mod24={c.p%24:2d}): m={c.m:4d}, e={c.e:2d}, "
                f"min_norm_lb/B_sq = {lb / B_sq:.2f}x, v1=({c.x1}, {c.y1})"
            )


if __name__ == "__main__":
    main()
