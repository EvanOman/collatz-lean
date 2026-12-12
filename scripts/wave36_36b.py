#!/usr/bin/env python3
"""
Wave 36B exact integer/rational verification script.

Independently verifies every finite exact arithmetic and combinatorial claim underlying
Collatz/Wave36/CycleFinitenessBarriersAndConwayBoundary.lean:
  1. All 8 classic control cycles across 3n + 1, 3n - 1, 3n + 5, and 5n + 1
     (plus additional control cycles): exact Q_q(a), D = 2^S - q^K, reduced
     denominator b(a) = |D| / gcd(|D|, Q_q(a)), rotation identity, and b(a) | |d|.
  2. The (48, 77) strict Raney counterexample to Q <= K * 3^{K-1} (confirming
     ceilS(48) = 77, strict Raney, primitivity, 48 * 3^47 < Q < 2 * 48 * 3^47).
  3. The (20, 32) non-cyclic <2, 3> mod 65 counterexample (ceilS(20) = 32,
     65 | 2^32 - 3^20, |<2, 3>| = 48 while max element order = 12).
  4. The absolute-Fourier energy barrier exponent (1 - H_2(p) - log_2(1 + (1 - 2p)^4)) / 2
     = 0.021638... > 1/50 at p = log_2(2) / log_2(3) = log(2)/log(3), plus exact rational
     certification of 17 * ((1 + (131/500)^4) / 2)^100 <= (63/100)^63 * (37/100)^37.
  5. Switch-carry equation 3*x_{j+1} - 4*x_j = m*c_j, nonzero carry |x| >= m/7,
     carry-vector injectivity, and full mod-m residue coverage by switch words.
  6. Exact Bernstein Basin(1) parity-vector characterization on n = 1..200.
  7. De Mol's 3-symbol, deletion-2 tag system (a -> cy, c -> a, y -> aaa): exact
     step-count unary transitions on n = 2..500, halting at [a], and Basin(1) match.
  8. Complete negative-drift modulus-2 affine map parameter sweep across all five
     (a, c) pairs with a, c >= 1 and a*c < 4.
"""

from fractions import Fraction
import math


def cyc_q(q: int, a: list[int]) -> int:
    """Q_q(a) = sum_{j < K} q^{K - 1 - j} * 2^{S_j}."""
    k = len(a)
    total = 0
    s = 0
    for j, aj in enumerate(a):
        total += (q ** (k - 1 - j)) * (1 << s)
        s += aj
    return total


def cyc_d(q: int, a: list[int]) -> int:
    return (1 << sum(a)) - q ** len(a)


def red_denom(q: int, a: list[int]) -> int:
    d_val = abs(cyc_d(q, a))
    q_val = abs(cyc_q(q, a))
    return d_val // math.gcd(d_val, q_val)


def rotate(a: list[int], i: int) -> list[int]:
    i = i % len(a)
    return a[i:] + a[:i]


def ceil_s(k: int) -> int:
    assert k >= 1
    s = (3**k).bit_length()
    if (1 << (s - 1)) > 3**k:
        s -= 1
    assert 3**k < (1 << s) < 2 * (3**k)
    return s


def check_control_cycles() -> None:
    # The 8 primary control cycles + 5 auxiliary cycles across 3n+1, 3n-1, 3n+5, 5n+1
    cycles = [
        ("3n+1 (1)", 3, 1, [2], 1, 1),
        ("3n-1 (5)", 3, -1, [1, 2], 5, 1),
        ("3n-1 (17)", 3, -1, [1, 1, 1, 2, 1, 1, 4], 17, 1),
        ("3n+5 (19)", 3, 5, [1, 1, 3], 19, 5),
        ("3n+5 (23)", 3, 5, [1, 2, 2], 23, 5),
        ("3n+5 (187)", 3, 5, [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5], 187, 5),
        ("5n+1 (13)", 5, 1, [1, 1, 5], 13, 1),
        ("5n+1 (17)", 5, 1, [1, 3, 3], 17, 1),
        # Additional verified control cycles
        ("3n-1 (1)", 3, -1, [1], 1, 1),
        ("3n+5 (1)", 3, 5, [3], 1, 5),
        ("3n+5 (5)", 3, 5, [2], 5, 1),
        ("3n+5 (347)", 3, 5, [1, 1, 1, 1, 3, 1, 1, 1, 1, 2, 2, 4, 1, 2, 1, 2, 2], 347, 5),
        ("5n+1 (1)", 5, 1, [1, 4], 1, 1),
    ]
    for label, q, d, a, x0_exp, b_exp in cycles:
        big_d = cyc_d(q, a)
        big_q = cyc_q(q, a)
        b = red_denom(q, a)
        assert b == b_exp, f"{label}: redDenom {b} != {b_exp}"
        assert abs(d) % b == 0, f"{label}: b={b} does not divide |d|={abs(d)}"
        assert d * big_d > 0, f"{label}: sign mismatch d*D={d * big_d}"
        assert (d * big_q) % big_d == 0
        xs = [(d * cyc_q(q, rotate(a, i))) // big_d for i in range(len(a))]
        assert xs[0] == x0_exp, f"{label}: x0={xs[0]} != {x0_exp}"
        for i, xi in enumerate(xs):
            assert xi > 0 and xi % 2 == 1
            x_next = xs[(i + 1) % len(a)]
            assert q * xi + d == (1 << a[i]) * x_next
    print(f"[PASS] Control cycles verified ({len(cycles)} cycles incl. all 8 primary controls)")


def check_raney48_counterexample() -> None:
    k, s = 48, 77
    assert ceil_s(k) == s
    a = [(77 * (j + 1)) // 48 - (77 * j) // 48 for j in range(48)]
    assert len(a) == 48 and sum(a) == 77
    assert all(v >= 1 for v in a)
    # Strict Raney: K * sum(a[:j]) < j * S for 1 <= j < K
    for j in range(1, k):
        assert k * sum(a[:j]) < j * s, f"Strict Raney failed at j={j}"
    # Primitive: no nontrivial rotation fixes a
    for i in range(1, k):
        assert rotate(a, i) != a
    big_q = cyc_q(3, a)
    lower = k * (3 ** (k - 1))
    upper = 2 * k * (3 ** (k - 1))
    assert lower < big_q < upper, f"Expected {lower} < {big_q} < {upper}"
    ratio = Fraction(big_q, lower)
    print(
        f"[PASS] (48, 77) strict Raney counterexample: "
        f"Q / (48 * 3^47) = {float(ratio):.6f} in (1, 2)"
    )


def check_noncyclic_mod_65() -> None:
    assert ceil_s(20) == 32
    d20 = (1 << 32) - 3**20
    assert d20 % 65 == 0
    # Generate subgroup <2, 3> in (Z/65Z)^*
    sub = {1}
    frontier = [1]
    while frontier:
        cur = frontier.pop()
        for g in (2, 3):
            nxt = (cur * g) % 65
            if nxt not in sub:
                sub.add(nxt)
                frontier.append(nxt)
    assert len(sub) == 48
    max_ord = 0
    for x in sub:
        cur = x
        order = 1
        while cur != 1:
            cur = (cur * x) % 65
            order += 1
        assert 12 % order == 0
        max_ord = max(max_ord, order)
    assert max_ord == 12 < 48
    print(
        f"[PASS] (20, 32) non-cyclic <2, 3> mod 65: "
        f"65 | (2^32 - 3^20), |<2,3>| = {len(sub)}, max element order = {max_ord}"
    )


def check_fourier_exponent() -> None:
    # Exact rational inequality proved in Lean (corridor_entropy_numeric)
    tau2 = Fraction(1 + Fraction(131, 500) ** 4, 2)
    lhs = 17 * (tau2 ** 100)
    rhs = Fraction(63, 100) ** 63 * Fraction(37, 100) ** 37
    assert lhs <= rhs, f"Rational entropy margin failed: {float(lhs)} > {float(rhs)}"

    # Exact limiting exponent at p = log(2)/log(3)
    p = math.log(2.0) / math.log(3.0)
    h2 = -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)
    alpha = (1.0 - h2 - math.log2(1.0 + (1.0 - 2.0 * p) ** 4)) / 2.0
    assert 0.021638 < alpha < 0.021639, f"Unexpected alpha={alpha}"
    assert alpha > 1.0 / 50.0
    print(
        f"[PASS] Absolute-Fourier exponent: alpha = {alpha:.9f} > 1/50 = 0.02, "
        f"exact rational margin ratio = {float(rhs / lhs):.6f} >= 1"
    )


def val_min_abs(x: int, m: int) -> int:
    r = x % m
    return r - m if 2 * r > m else r


def check_switch_carry() -> None:
    moduli = [5, 7, 11, 13, 17, 25, 35, 65]
    for m in moduli:
        assert math.gcd(m, 6) == 1
        inv3 = pow(3, -1, m)
        g = (4 * inv3) % m
        L = 0
        while 4**L < m:
            L += 1
        # Check carry equation, seventh bound, and carry-vector injectivity
        seen_vecs: dict[tuple[int, ...], int] = {}
        for t in range(m):
            xs = [val_min_abs((t * pow(g, j, m)) % m, m) for j in range(L + 2)]
            cs = []
            for j in range(L + 1):
                diff = 3 * xs[j + 1] - 4 * xs[j]
                assert diff % m == 0
                cj = diff // m
                assert -3 <= cj <= 3
                if cj != 0:
                    assert max(abs(xs[j]), abs(xs[j + 1])) * 7 >= m
                cs.append(cj)
            vec = tuple(cs[:L])
            if vec in seen_vecs:
                raise AssertionError(f"Carry vector collision mod {m}: {t} vs {seen_vecs[vec]}")
            seen_vecs[vec] = t
        # Check subset-sum coverage of Z/mZ using geometric orbit g^j
        n_bits = 4 * 2 * (L + 1)
        # Small DP over Z/mZ for subset sums of {g^j : j < n_bits}
        reachable = {0}
        for j in range(n_bits):
            gj = pow(g, j, m)
            reachable = reachable | {(r + gj) % m for r in reachable}
        assert len(reachable) == m, f"Subset sums failed to cover Z/{m}Z"
    print(f"[PASS] Switch-carry injectivity & subset-sum coverage verified for moduli {moduli}")


def shortcut_t(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def collatz_reaches_one(n: int) -> int:
    r = 0
    x = n
    while x != 1:
        x = shortcut_t(x)
        r += 1
    return r


def check_bernstein_basin_one() -> None:
    for n in range(1, 201):
        r = collatz_reaches_one(n)
        # Compute parityVec(r, n), onesCount(r, n), compressedCarry(r, n)
        x = n
        pvec = 0
        ones = 0
        carry = 0
        for i in range(r):
            bit = x % 2
            pvec += bit * (1 << i)
            ones += bit
            if bit == 1:
                carry = 3 * carry + (1 << i)
            x = shortcut_t(x)
        assert x == 1
        # Exact finite-prefix Bernstein equation
        assert (3**ones) * n + carry == (1 << r)
        # 2-adic integrality 3*Phi(n) = z = 3*pvec - 2^r (mod 2^K) through K = r + 12
        z = 3 * pvec - (1 << r)
        cur_pvec = pvec
        cur_x = x
        for j in range(13):
            k_tot = r + j
            assert (3 * cur_pvec - z) % (1 << k_tot) == 0
            bit = cur_x % 2
            assert bit == (j + 1) % 2
            cur_pvec += bit * (1 << k_tot)
            cur_x = shortcut_t(cur_x)
    print("[PASS] Bernstein Basin(1) parity-tail & finite-prefix identities verified on n = 1..200")


DEMOL_PROD = {"a": "cy", "c": "a", "y": "aaa"}


def demol_step(w: str) -> str | None:
    if len(w) < 2:
        return None
    return w[2:] + DEMOL_PROD[w[0]]


def demol_run_to_unary(n: int) -> tuple[int, int]:
    """Run De Mol's 2-tag system from a^n until the next all-'a' word."""
    w = "a" * n
    steps = 0
    while True:
        nxt = demol_step(w)
        assert nxt is not None
        w = nxt
        steps += 1
        if w and all(ch == "a" for ch in w):
            return steps, len(w)


def check_de_mol_tag_system() -> None:
    # Halting at n = 1
    assert demol_step("a") is None
    # Exact unary transitions on n = 2..500
    for n in range(2, 501):
        steps, out_len = demol_run_to_unary(n)
        if n % 2 == 0:
            m = n // 2
            assert steps == 2 * m and out_len == m == shortcut_t(n)
        else:
            m = n // 2
            assert steps == 2 * m + 2 and out_len == 3 * m + 2 == shortcut_t(n)
    # Full halting match on n = 1..100
    for n in range(1, 101):
        w = "a" * n
        while len(w) >= 2:
            nxt = demol_step(w)
            assert nxt is not None
            w = nxt
        assert w == "a"
    print("[PASS] De Mol 3-symbol 2-tag simulation verified on n = 1..500 (halting on 1..100)")


def mod2_map(a: int, b: int, c: int, d: int, n: int) -> int:
    return a * (n // 2) + b if n % 2 == 0 else c * (n // 2) + d


def check_mod2_negative_drift_classification() -> None:
    total_or_collatz = {(1, 0, 1, 1), (1, 0, 2, 2), (2, -1, 1, 1), (1, 0, 3, 2)}
    checked = 0
    obstructed = 0
    for a in range(1, 4):
        for c in range(1, 4):
            if a * c >= 4:
                continue
            for b in range(1 - a, 16):
                for d in range(1, 16):
                    checked += 1
                    # Verify positive-integer preservation on 1..20
                    for n in range(1, 21):
                        assert mod2_map(a, b, c, d, n) >= 1
                    tup = (a, b, c, d)
                    if tup in total_or_collatz:
                        for n in range(1, 101):
                            x = n
                            for _ in range(500):
                                if x == 1:
                                    break
                                x = mod2_map(a, b, c, d, x)
                            assert x == 1, f"{tup} failed to reach 1 from {n}"
                    else:
                        obstructed += 1
                        # Verify explicit obstruction never reaches 1
                        witness_ok = False
                        # Fixed point, 2-cycle, 3-cycle, or invariant ray
                        candidates = [2, 3, 4, 5, 2 * b, 2 * d - 1, d - 1, b + 1, 2 * d - 3]
                        for start in candidates:
                            if start < 2:
                                continue
                            x = start
                            seen = {x}
                            stayed_ge_2 = True
                            for _ in range(40):
                                x = mod2_map(a, b, c, d, x)
                                if x == 1:
                                    stayed_ge_2 = False
                                    break
                                if x in seen:
                                    witness_ok = True
                                    break
                                seen.add(x)
                            if stayed_ge_2 and (witness_ok or x >= start):
                                witness_ok = True
                                break
                        assert witness_ok, f"No obstruction found for {tup}"
    print(
        f"[PASS] Modulus-2 negative-drift classification sweep: "
        f"{checked} admissible tuples checked (3 total + 1 Collatz + {obstructed} obstructed)"
    )


def main() -> None:
    check_control_cycles()
    check_raney48_counterexample()
    check_noncyclic_mod_65()
    check_fourier_exponent()
    check_switch_carry()
    check_bernstein_basin_one()
    check_de_mol_tag_system()
    check_mod2_negative_drift_classification()
    print("ALL WAVE 36B CHECKS PASSED.")


if __name__ == "__main__":
    main()
