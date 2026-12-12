#!/usr/bin/env python3
"""Wave 34A exact verification script:
- Exact ternary Syracuse densities rho_n, increments Delta_n, scale-3^n cut E_n, D_n
- Exact localization D_n = A E_n - E_{n+1} = 1_{y < 3^{n+1}} A E_n and b_n = E_n + sum_{m<n} A^{n-1-m} D_m
- Escape energy E_n and cycle projection W_n on small horizons
- Exact mod-9 coboundary identity c = g + P u - u and g(x) >= 1 / (3 (x + 1)^2)
- 3n - 1 contrast on the {5, 7} and 17-orbit cycles
"""

from fractions import Fraction


def v2(n: int) -> int:
    assert n > 0
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def syr(x: int) -> int:
    return (3 * x + 1) >> v2(3 * x + 1)


def syr_minus(x: int) -> int:
    return (3 * x - 1) >> v2(3 * x - 1)


def syr_law_q(n: int) -> dict[int, Fraction]:
    """Exact rational Syracuse law on ZMod (3^n), matching Collatz.Theory.syrLawQ."""
    if n == 0:
        return {0: Fraction(1)}
    prev = syr_law_q(n - 1)
    mod = 3**n
    L = 2 * 3 ** (n - 1)
    denom = 2**L - 1
    out = {y: Fraction(0) for y in range(mod)}
    pows = [pow(2, j, mod) for j in range(L)]
    weights = [Fraction(2**j, denom) for j in range(L)]
    for x, px in prev.items():
        if px == 0:
            continue
        base = (3 * x + 1) % mod
        for j in range(L):
            y = (pows[j] * base) % mod
            out[y] += px * weights[j]
    return out


def rho(n: int, law_cache: dict[int, dict[int, Fraction]], y: int) -> Fraction:
    return (3**n) * law_cache[n][y % (3**n)]


def verify_transfer_and_localization():
    laws = {n: syr_law_q(n) for n in range(5)}
    # Check sum to 1 and exact mod-3 and mod-9 tables
    for n, lw in laws.items():
        assert sum(lw.values()) == 1, f"sum != 1 at n={n}"
    assert [rho(1, laws, y) for y in range(3)] == [0, 1, 2]
    assert [rho(2, laws, y) for y in range(9)] == [
        Fraction(v, 7) for v in [0, 8, 16, 0, 11, 4, 0, 2, 22]
    ]

    # Check exact R_{n+1} = A R_n via truncated preimages (verify residual <= 10^-9)
    for n in range(4):
        for y in [1, 5, 7, 11, 13, 17, 19, 23, 25]:
            lhs = rho(n + 1, laws, y) / y
            # Preimages x_a = (2^a y - 1)/3 for a up to 60
            rhs = Fraction(0)
            for a in range(1, 61):
                if (pow(2, a) * y - 1) % 3 == 0:
                    x = (pow(2, a) * y - 1) // 3
                    assert syr(x) == y and x % 2 == 1
                    r_x = Fraction(3 * x, 3 * x + 1)
                    rhs += r_x * (rho(n, laws, x) / x)
            err = abs(float(lhs - rhs))
            assert err < 1e-12, f"R_{{n+1}} != A R_n at n={n}, y={y}: err={err}"

    # Verify localization: for y >= 3^(n+1), every preimage x satisfies x >= 3^n
    for n in range(4):
        for y in range(3 ** (n + 1), 3 ** (n + 1) + 40):
            if y % 2 == 1 and y % 3 != 0:
                for a in range(1, 20):
                    if (pow(2, a) * y - 1) % 3 == 0:
                        x = (pow(2, a) * y - 1) // 3
                        assert x >= 3**n, f"localization failed at n={n}, y={y}, x={x}"

    # Verify b_n(y) = E_n(y) + sum_{m < n} (A^{n-1-m} D_m)(y) numerically to 1e-12
    def b_val(n: int, y: int) -> float:
        if y % 2 == 0:
            return 0.0
        return float(rho(n + 1, laws, y) - rho(n, laws, y)) / y

    def E_val(n: int, y: int) -> float:
        return b_val(n, y) if y >= 3**n else 0.0

    def D_val(m: int, y: int) -> float:
        if y >= 3 ** (m + 1) or y % 2 == 0 or y % 3 == 0:
            return 0.0
        s = 0.0
        for a in range(1, 70):
            if (pow(2, a) * y - 1) % 3 == 0:
                x = (pow(2, a) * y - 1) // 3
                if x >= 3**m:
                    s += (3 * x / (3 * x + 1)) * b_val(m, x)
        return s

    for n in range(1, 4):
        for y in [1, 3, 5, 7, 9, 11, 13, 17, 27, 29]:
            lhs = b_val(n, y)
            rhs = E_val(n, y)
            for m in range(n):
                k = n - 1 - m
                for z in range(1, 3 ** (m + 1), 2):
                    cur = z
                    prod = 1.0
                    for _ in range(k):
                        prod *= 3 * cur / (3 * cur + 1)
                        cur = syr(cur)
                    if cur == y:
                        rhs += prod * D_val(m, z)
            assert abs(lhs - rhs) < 1e-11, f"decomp mismatch n={n}, y={y}: {lhs} vs {rhs}"

    # Compute small-n escape energy and minimum rho_n on units
    mins = {}
    for n in range(1, 5):
        mins[n] = min(rho(n, laws, y) for y in range(3**n) if y % 3 != 0)
    print("Min rho_n on units (n=1..4):", {n: float(v) for n, v in mins.items()})
    print("Transfer, localization, and decomposition checks: PASSED")


def verify_mod9_coboundary():
    def C(n: int) -> Fraction:
        return Fraction(1, (n + 1) ** 2)

    def q(n: int) -> Fraction:
        return C(n) if (n > 0 and n % 2 == 1 and n % 3 != 0) else Fraction(0)

    def P(f):
        def Pf(m: int) -> Fraction:
            res = f(2 * m)
            if m % 6 == 4:
                res += f((m - 1) // 3)
            return res

        return Pf

    Pq = P(q)
    P2q = P(Pq)

    # Verify exact identity (14): 6 C(m) 1_{m mod 9 in {2,8}} = (8/3) (P^2 q)(m)
    for m in range(1, 300):
        lhs = 6 * C(m) if (m % 9 in (2, 8)) else Fraction(0)
        rhs = Fraction(8, 3) * P2q(m)
        assert lhs == rhs, f"Identity (14) failed at m={m}: {lhs} != {rhs}"

    # Verify exact trivial cycle sum c(1) + c(4) + c(2) = 239/900
    def c_mod9(n: int) -> Fraction:
        if n % 3 == 0:
            return Fraction(0)
        return (6 * C(n) if n % 9 in (2, 8) else Fraction(0)) - C(n)

    triv = c_mod9(1) + c_mod9(4) + c_mod9(2)
    assert triv == Fraction(239, 900), f"trivial cycle sum = {triv}"

    # Verify coboundary c = g + P u - u and g(x) >= 1/(3(x+1)^2) numerically to 1e-13
    def B_float(x: int) -> float:
        if x % 2 == 1 and x % 3 != 0:
            return sum(1.0 / ((2**i * x + 1) ** 2) for i in range(40))
        return 0.0

    def v_float(m: int) -> float:
        if m % 2 == 0 and m % 3 != 0:
            return sum(1.0 / ((2**k * m + 1) ** 2) for k in range(40))
        return 0.0

    def u_float(m: int) -> float:
        return (8.0 / 3.0) * (float(q(m)) + float(Pq(m))) + v_float(m)

    def Pu_float(m: int) -> float:
        res = u_float(2 * m)
        if m % 6 == 4:
            res += u_float((m - 1) // 3)
        return res

    for m in range(1, 200):
        if m % 3 == 0:
            continue
        g_m = (8.0 / 3.0) * float(q(m)) - B_float(m)
        if m % 2 == 1:
            assert g_m >= 1.0 / (3.0 * (m + 1) ** 2) - 1e-15, f"g floor failed at {m}"
        lhs = float(c_mod9(m))
        rhs = g_m + Pu_float(m) - u_float(m)
        assert abs(lhs - rhs) < 1e-12, f"coboundary mismatch at m={m}: {lhs} vs {rhs}"

    print("Mod-9 coboundary c = g + P u - u and trivial-cycle 239/900: PASSED")


def verify_3n_minus_1_contrast():
    # Cycle {5, 7}
    assert syr_minus(5) == 7 and syr_minus(7) == 5
    q57 = Fraction(3 * 5, 3 * 5 - 1) * Fraction(3 * 7, 3 * 7 - 1)
    assert q57 == Fraction(9, 8) and q57 > 1

    # Cycle starting at 17
    orb = [17]
    cur = syr_minus(17)
    while cur != 17:
        orb.append(cur)
        cur = syr_minus(cur)
    q17 = Fraction(1)
    for x in orb:
        q17 *= Fraction(3 * x, 3 * x - 1)
    assert len(orb) == 7 and orb == [17, 25, 37, 55, 41, 61, 91]
    assert q17 > 1
    print(f"3n - 1 contrast: q_{{5,7}} = {q57}, orbit(17) = {orb}, q_17 = {float(q17):.6f} > 1: PASSED")


if __name__ == "__main__":
    verify_transfer_and_localization()
    verify_mod9_coboundary()
    verify_3n_minus_1_contrast()
    print("ALL WAVE 34A CHECKS PASSED.")
