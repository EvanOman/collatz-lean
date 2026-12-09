#!/usr/bin/env python3
"""
Wave 11B — High-Precision Analytic Dynamics & Undecidability Boundary Audit

Computes:
1. Exact cycle multipliers 3^K / 2^S for all known Z-cycles (0, 1, -1, -5, -17),
   quantifying the Fatou (attracting, 3n+1) vs Julia (repelling, 3n-1) asymmetry.
2. Exact fixed points mu_1 in (0, 0.5), mu_2 in (1.5, 2.0), mu_3 in (2.0, 2.5),
   and Chamberland's non-integer attracting 2-cycle A_2 = {a_1, a_2} near
   {1.1925319..., 2.1386563...} with its exact multiplier (f^2)'(a_1).
3. High-precision (80-digit Decimal) locations of the first 200 positive
   critical points c_1 < c_2 < ... < c_200 of Chamberland's entire function:
       f(x) = x + 1/4 - ((2x + 1) / 4) * cos(pi * x)
   using bracketed Newton-Raphson with verified sign-change certificates,
   verifying the asymptotic O(1/m) shadowing of every positive integer.
4. Complete orbit census of c_1..c_200 under f: classifying attraction to
   {1, 2}, Chamberland's non-integer cycle A_2, {0}, escape, or undetermined.
5. Schwarzian derivative S_f(x) = f'''/f' - (3/2)(f''/f')^2 audit across [0, 20].
6. Antihydra (BB(6) modulus-2 Collatz-like cryptid) 10,000-step diagnostic.
"""

from __future__ import annotations

import decimal
from decimal import Decimal, getcontext
from fractions import Fraction


# Set 80 decimal digits of precision for arbitrary-precision trig & dynamics
PREC = 80
getcontext().prec = PREC


def compute_pi() -> Decimal:
    """Compute pi to PREC digits via Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)."""
    def atan_inv(m: int) -> Decimal:
        m_dec = Decimal(m)
        m2 = m_dec * m_dec
        term = Decimal(1) / m_dec
        total = term
        k = 1
        eps = Decimal(10) ** (-(PREC - 2))
        while True:
            term = -term / m2
            add = term / Decimal(2 * k + 1)
            if abs(add) < eps:
                break
            total += add
            k += 1
        return total

    return Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))


PI = compute_pi()


def sin_cos_pi(x: Decimal) -> tuple[Decimal, Decimal]:
    """Compute (sin(pi * x), cos(pi * x)) accurately to ~PREC digits by range reduction."""
    n = int(x.to_integral_value(rounding=decimal.ROUND_HALF_EVEN))
    r = x - Decimal(n)  # r in [-0.5, 0.5]
    theta = PI * r
    theta2 = theta * theta
    eps = Decimal(10) ** (-(PREC - 3))

    s_term = theta
    s_val = s_term
    k = 1
    while abs(s_term) >= eps:
        s_term = -s_term * theta2 / Decimal((2 * k) * (2 * k + 1))
        s_val += s_term
        k += 1

    c_term = Decimal(1)
    c_val = c_term
    k = 1
    while abs(c_term) >= eps:
        c_term = -c_term * theta2 / Decimal((2 * k - 1) * (2 * k))
        c_val += c_term
        k += 1

    if n % 2 != 0:
        s_val = -s_val
        c_val = -c_val
    return s_val, c_val


def f_val(x: Decimal) -> Decimal:
    """Chamberland shortcut extension: f(x) = x + 1/4 - ((2x+1)/4) * cos(pi x)."""
    _, c = sin_cos_pi(x)
    return x + Decimal("0.25") - (Decimal(2) * x + Decimal(1)) * c / Decimal(4)


def f_derivs(x: Decimal) -> tuple[Decimal, Decimal, Decimal, Decimal]:
    """Return (f(x), f'(x), f''(x), f'''(x)) at x."""
    s, c = sin_cos_pi(x)
    two_x_p1 = Decimal(2) * x + Decimal(1)
    f0 = x + Decimal("0.25") - two_x_p1 * c / Decimal(4)
    f1 = Decimal(1) - c / Decimal(2) + (PI * two_x_p1 / Decimal(4)) * s
    f2 = PI * s + (PI * PI * two_x_p1 / Decimal(4)) * c
    f3 = (Decimal(3) * PI * PI / Decimal(2)) * c - (PI * PI * PI * two_x_p1 / Decimal(4)) * s
    return f0, f1, f2, f3


def find_root_bracketed(func_and_deriv, a: Decimal, b: Decimal, tol: Decimal) -> Decimal:
    """Safeguarded Newton-bisection root finder on [a, b] where f(a)*f(b) < 0."""
    fa = func_and_deriv(a)[0]
    fb = func_and_deriv(b)[0]
    assert fa * fb < 0, f"Bracket failed: f({a})={fa}, f({b})={fb}"
    lo, hi = a, b
    flo = fa
    x = (lo + hi) / Decimal(2)
    for _ in range(300):
        fx, dfx = func_and_deriv(x)
        if abs(fx) < tol and (hi - lo) < tol:
            return x
        if flo * fx <= 0:
            hi = x
        else:
            lo = x
            flo = fx
        if dfx != 0:
            x_new = x - fx / dfx
            if lo < x_new < hi:
                x = x_new
                continue
        x = (lo + hi) / Decimal(2)
    return (lo + hi) / Decimal(2)


def find_chamberland_a2() -> dict:
    """Solve for Chamberland's non-integer attracting 2-cycle A_2 = {a_1, a_2}."""
    tol = Decimal("1e-60")

    def f2_minus_x(x: Decimal) -> tuple[Decimal, Decimal]:
        fx, dfx, _, _ = f_derivs(x)
        ffx, dffx, _, _ = f_derivs(fx)
        return ffx - x, dffx * dfx - Decimal(1)

    # Also find the repelling 2-cycle separator r_1 between 1 and a_1 (around 1.07..1.18)
    a1 = find_root_bracketed(f2_minus_x, Decimal("1.18"), Decimal("1.21"), tol)
    a2 = f_val(a1)
    assert abs(f_val(a2) - a1) < Decimal("1e-55")
    _, da1, _, _ = f_derivs(a1)
    _, da2, _, _ = f_derivs(a2)
    mult_a2 = da1 * da2

    # Find repelling 2-cycle point r_1 between 1.0 and a_1 separating basin({1,2}) from basin(A_2)
    r1 = find_root_bracketed(f2_minus_x, Decimal("1.01"), Decimal("1.17"), tol)
    r2 = f_val(r1)
    _, dr1, _, _ = f_derivs(r1)
    _, dr2, _, _ = f_derivs(r2)
    mult_r = dr1 * dr2

    return {
        "a1": a1,
        "a2": a2,
        "f_prime_a1": da1,
        "f_prime_a2": da2,
        "multiplier_A2": mult_a2,
        "r1_separator": r1,
        "r2_separator": r2,
        "multiplier_separator": mult_r,
    }


def find_critical_points(num_pairs: int = 100) -> list[dict]:
    """
    Find the first 2*num_pairs positive critical points of Chamberland's f.
    For each m = 0, 1, ..., num_pairs - 1:
      - c_{2m+1} (local max) lies uniquely in (2m + 1, 2m + 1.5)
      - c_{2m+2} (local min) lies uniquely in (2m + 1.5, 2m + 2)
    """
    tol = Decimal("1e-60")
    eps_cert = Decimal("1e-55")
    crits = []

    def g_and_dg(x: Decimal) -> tuple[Decimal, Decimal]:
        _, f1, f2, _ = f_derivs(x)
        return f1, f2

    for m in range(num_pairs):
        a1 = Decimal(2 * m + 1)
        mid = Decimal(2 * m + 1) + Decimal("0.5")
        b2 = Decimal(2 * m + 2)

        c_odd = find_root_bracketed(g_and_dg, a1, mid, tol)
        _, f1_l, _, _ = f_derivs(c_odd - eps_cert)
        _, f1_r, _, _ = f_derivs(c_odd + eps_cert)
        assert f1_l > 0 and f1_r < 0, f"Certification failed for c_{2*m+1}"
        f0_odd, _, f2_odd, _ = f_derivs(c_odd)
        crits.append({
            "index": 2 * m + 1,
            "kind": "local_max",
            "m": m,
            "nearest_int": 2 * m + 1,
            "offset": c_odd - Decimal(2 * m + 1),
            "c": c_odd,
            "f_c": f0_odd,
            "f2_c": f2_odd,
        })

        c_even = find_root_bracketed(g_and_dg, mid, b2, tol)
        _, f1_l2, _, _ = f_derivs(c_even - eps_cert)
        _, f1_r2, _, _ = f_derivs(c_even + eps_cert)
        assert f1_l2 < 0 and f1_r2 > 0, f"Certification failed for c_{2*m+2}"
        f0_even, _, f2_even, _ = f_derivs(c_even)
        crits.append({
            "index": 2 * m + 2,
            "kind": "local_min",
            "m": m,
            "nearest_int": 2 * m + 2,
            "offset": Decimal(2 * m + 2) - c_even,
            "c": c_even,
            "f_c": f0_even,
            "f2_c": f2_even,
        })

    return crits


def track_orbit(
    x0: Decimal,
    a1: Decimal,
    a2: Decimal,
    max_steps: int = 1500,
    escape_bound: Decimal = Decimal("1e30"),
) -> dict:
    """
    Track the orbit of x0 under Chamberland's f using high-precision Decimal.
    Classifies:
      - 'cycle_1_2': attracted to the integer cycle {1, 2}
      - 'cycle_A2': attracted to Chamberland's non-integer cycle A_2 = {a1, a2}
      - 'fixed_0': enters [0, 0.25] (strictly inside immediate basin [0, mu_1) of 0)
      - 'escaped': exceeds escape_bound
      - 'undetermined': still bounded and not attracted within max_steps
    """
    x = x0
    max_val = x
    min_val = x
    for step in range(1, max_steps + 1):
        x = f_val(x)
        if x > max_val:
            max_val = x
        if x < min_val:
            min_val = x
        if x < Decimal("0.25") and x >= Decimal(0):
            return {
                "status": "fixed_0",
                "steps": step,
                "final_x": str(x)[:24],
                "max_val": str(max_val)[:24],
            }
        if abs(x - Decimal(1)) < Decimal("1e-12") or abs(x - Decimal(2)) < Decimal("1e-12"):
            y = f_val(f_val(x))
            if abs(y - x) < Decimal("1e-12"):
                return {
                    "status": "cycle_1_2",
                    "steps": step,
                    "final_x": str(x)[:24],
                    "max_val": str(max_val)[:24],
                }
        if abs(x - a1) < Decimal("1e-12") or abs(x - a2) < Decimal("1e-12"):
            y = f_val(f_val(x))
            if abs(y - x) < Decimal("1e-12"):
                return {
                    "status": "cycle_A2",
                    "steps": step,
                    "final_x": str(x)[:24],
                    "max_val": str(max_val)[:24],
                }
        if x > escape_bound:
            return {
                "status": "escaped",
                "steps": step,
                "final_x": f"{x:.6e}",
                "max_val": f"{max_val:.6e}",
            }
    return {
        "status": "undetermined",
        "steps": max_steps,
        "final_x": str(x)[:24],
        "max_val": str(max_val)[:24],
    }


def check_fixed_points_and_basins() -> dict:
    """Compute exact repelling fixed points mu_1 in (0, 0.5), mu_2 in (1.5, 2.0), mu_3 in (2, 2.5)."""
    tol = Decimal("1e-60")

    def h_and_dh(x: Decimal) -> tuple[Decimal, Decimal]:
        f0, f1, _, _ = f_derivs(x)
        return f0 - x, f1 - Decimal(1)

    mu1 = find_root_bracketed(h_and_dh, Decimal("0.1"), Decimal("0.49"), tol)
    mu2 = find_root_bracketed(h_and_dh, Decimal("1.51"), Decimal("1.99"), tol)
    mu3 = find_root_bracketed(h_and_dh, Decimal("2.01"), Decimal("2.49"), tol)
    _, dmu1, _, _ = f_derivs(mu1)
    _, dmu2, _, _ = f_derivs(mu2)
    _, dmu3, _, _ = f_derivs(mu3)
    return {
        "mu1": str(mu1)[:35],
        "f_prime_mu1": str(dmu1)[:20],
        "mu2": str(mu2)[:35],
        "f_prime_mu2": str(dmu2)[:20],
        "mu3": str(mu3)[:35],
        "f_prime_mu3": str(dmu3)[:20],
    }


def audit_schwarzian(x_max: int = 20, step_num: int = 2000) -> dict:
    """Evaluate S_f(x) = f'''/f' - (3/2)*(f''/f')^2 across [0, x_max]."""
    max_s = None
    max_s_x = None
    positive_samples = []

    dx = Decimal(x_max) / Decimal(step_num)
    for i in range(step_num + 1):
        x = dx * Decimal(i)
        _, f1, f2, f3 = f_derivs(x)
        if abs(f1) < Decimal("1e-6"):
            continue
        sf = (f3 / f1) - Decimal("1.5") * (f2 / f1) ** 2
        if max_s is None or sf > max_s:
            max_s = sf
            max_s_x = x
        if sf >= 0:
            positive_samples.append((str(x)[:12], str(sf)[:16]))

    int_vals = {}
    for n in range(7):
        _, f1, f2, f3 = f_derivs(Decimal(n))
        sf = (f3 / f1) - Decimal("1.5") * (f2 / f1) ** 2
        int_vals[n] = str(sf)[:18]

    return {
        "x_range": [0, x_max],
        "grid_points": step_num + 1,
        "max_S_f_found": str(max_s)[:22],
        "at_x": str(max_s_x)[:14],
        "positive_count": len(positive_samples),
        "integer_values": int_vals,
    }


def audit_integer_cycles() -> list[dict]:
    """Compute exact shortcut & uncompressed multipliers 3^K / 2^S for all known Z-cycles."""
    def T(n: int) -> int:
        return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

    starts = [0, 1, -1, -5, -17]
    results = []
    for n0 in starts:
        orbit = [n0]
        x = T(n0)
        while x != n0:
            orbit.append(x)
            x = T(x)
        S = len(orbit)
        K = sum(1 for v in orbit if v % 2 != 0)
        mult = Fraction(3**K, 2**S)
        prod_deriv = Fraction(1, 1)
        for v in orbit:
            prod_deriv *= Fraction(1, 2) if v % 2 == 0 else Fraction(3, 2)
        assert prod_deriv == mult
        regime = "attracting (Fatou)" if mult < 1 else ("repelling (Julia)" if mult > 1 else "neutral")
        results.append({
            "start": n0,
            "orbit_shortcut": orbit,
            "S_shortcut_steps": S,
            "K_odd_steps": K,
            "exact_multiplier": f"{mult.numerator}/{mult.denominator}",
            "decimal_multiplier": f"{float(mult):.8f}",
            "regime": regime,
        })
    return results


def audit_antihydra(steps: int = 10000) -> dict:
    """Track the BB(6) cryptid Antihydra: a_0 = 8, a_{k+1} = a_k + floor(a_k/2), halt if O > 2E."""
    a = 8
    evens = 0
    odds = 0
    min_margin = 0
    first_10 = []
    for k in range(steps):
        if k < 10:
            first_10.append((a, "E" if a % 2 == 0 else "O"))
        if a % 2 == 0:
            evens += 1
            a = (3 * a) // 2
        else:
            odds += 1
            a = (3 * a - 1) // 2
        margin = 2 * evens - odds
        if margin < min_margin:
            min_margin = margin
    return {
        "steps": steps,
        "evens": evens,
        "odds": odds,
        "odd_fraction": round(odds / steps, 6),
        "final_margin_2E_minus_O": 2 * evens - odds,
        "min_margin_seen": min_margin,
        "final_bit_length": a.bit_length(),
        "first_10": first_10,
    }


def main() -> None:
    print("=== Wave 11B: Chamberland Analytic Extension & Undecidability Boundary Audit ===")
    print(f"Working precision: {PREC} decimal digits; pi = {str(PI)[:35]}...")

    print("\n1. Exact Integer Cycle Multipliers (3n+1 vs 3n-1 Sign Asymmetry):")
    for c in audit_integer_cycles():
        print(
            f"  start={c['start']:>3} | S={c['S_shortcut_steps']:>2}, K={c['K_odd_steps']:>2} "
            f"| mult={c['exact_multiplier']:>10} ({c['decimal_multiplier']}) | {c['regime']}"
        )

    print("\n2. Fixed Points & Chamberland's Non-Integer Attracting 2-Cycle A_2:")
    fp = check_fixed_points_and_basins()
    for k, v in fp.items():
        print(f"  {k}: {v}")
    a2_info = find_chamberland_a2()
    print(f"  A_2 point a1:        {str(a2_info['a1'])[:35]}")
    print(f"  A_2 point a2:        {str(a2_info['a2'])[:35]}")
    print(f"  A_2 multiplier:      {str(a2_info['multiplier_A2'])[:24]}  (|mult| < 1 => ATTRACTING!)")
    print(f"  Separator r1:        {str(a2_info['r1_separator'])[:35]}")
    print(f"  Separator r2:        {str(a2_info['r2_separator'])[:35]}")
    print(f"  Separator mult:      {str(a2_info['multiplier_separator'])[:24]}  (|mult| > 1 => REPELLING!)")

    print("\n3. First 200 Positive Critical Points c_1..c_200 & Orbit Census:")
    crits = find_critical_points(num_pairs=100)
    counts = {"cycle_1_2": 0, "cycle_A2": 0, "fixed_0": 0, "escaped": 0, "undetermined": 0}
    odd_counts = dict(counts)
    even_counts = dict(counts)
    a2_indices = []
    other_indices = []

    orbit_records = []
    for rec in crits:
        orb = track_orbit(rec["c"], a2_info["a1"], a2_info["a2"], max_steps=1500)
        st = orb["status"]
        counts[st] += 1
        if rec["kind"] == "local_max":
            odd_counts[st] += 1
        else:
            even_counts[st] += 1
        if st == "cycle_A2":
            a2_indices.append(rec["index"])
        elif st != "cycle_1_2":
            other_indices.append((rec["index"], st))
        orbit_records.append((rec, orb))

    print(f"  TOTAL (200 critical points):    {counts}")
    print(f"  Local maxima c_{{2m+1}} (100 pts): {odd_counts}")
    print(f"  Local minima c_{{2m+2}} (100 pts): {even_counts}")
    print(f"  All indices attracted to A_2:   {a2_indices}")
    print(f"  Any other non-{{1,2}} indices:    {other_indices}")

    print("\n  First 10 critical points detailed (showing asymptotic O(1/m) integer shadowing):")
    for rec, orb in orbit_records[:10]:
        asymp_const = rec["offset"] * Decimal(2 * rec["nearest_int"] + 1) * PI * PI
        print(
            f"    c_{rec['index']:<3} ({rec['kind']:<9}) = {str(rec['c'])[:16]} | "
            f"|c - n|={str(rec['offset'])[:12]} | pi^2*(2n+1)*|c-n|={str(asymp_const)[:8]} | "
            f"{orb['status']:<9} ({orb['steps']} steps)"
        )

    print("\n  Asymptotic check at m=99 (c_199, c_200):")
    for rec, orb in orbit_records[-2:]:
        asymp_const = rec["offset"] * Decimal(2 * rec["nearest_int"] + 1) * PI * PI
        print(
            f"    c_{rec['index']:<3} ({rec['kind']:<9}) = {str(rec['c'])[:16]} | "
            f"|c - n|={str(rec['offset'])[:12]} | pi^2*(2n+1)*|c-n|={str(asymp_const)[:8]} | "
            f"{orb['status']:<9} ({orb['steps']} steps)"
        )

    print("\n4. Schwarzian Derivative S_f(x) Audit on [0, 20]:")
    schw = audit_schwarzian(x_max=20, step_num=2000)
    print(f"  max S_f(x) found: {schw['max_S_f_found']} at x = {schw['at_x']}")
    print(f"  positive S_f(x) grid count: {schw['positive_count']}")
    print(f"  S_f at integers 0..6: {schw['integer_values']}")

    print("\n5. Antihydra (BB(6) modulus-2 Collatz-like cryptid) 10,000-step check:")
    ah = audit_antihydra(steps=10000)
    print(
        f"  steps={ah['steps']}, evens={ah['evens']}, odds={ah['odds']} "
        f"(odd_frac={ah['odd_fraction']}), final 2E-O={ah['final_margin_2E_minus_O']}, "
        f"min_margin={ah['min_margin_seen']}, final_bits={ah['final_bit_length']}"
    )
    print(f"  first 10 terms: {ah['first_10']}")


if __name__ == "__main__":
    main()
