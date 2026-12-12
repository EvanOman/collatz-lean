#!/usr/bin/env python3
"""Wave 33B exact verification script.

Verifies:
1. Explicit 11-rule Collatz SRS coverage witness: 466019 -> 6377291
   (20 compressed shortcut steps, 291 literal rewrite steps, all 11 tags 0..10).
2. 99 (mod 128) single-step 6-swap-tag coverage + 14-odd-step leading-tag coverage.
3. Exact weighted variation Koopman recurrence W(U_sigma F) = (1/4) W(F) + M_sigma(F).
4. Hilbert defect valuation parity v_p(D^2 + rad(D) C^2) = min(2 v_p(D), 1 + 2 v_p(C)).
5. Explicit 3n + 5 187-cycle (K=17, S=27, D=5077565, gcd(C,D)=D/5) + all-r reciprocal identity.
6. Nonlinear ternary transfer p_k reflection symmetry, second-moment lower bound >= 2/3 + k/8,
   and transported -1 singularities q_j = -1 + (1/2)(3/2)^j with p_{r-1}(q_j) >= (1/2)(3/2)^{r-1}.
"""

from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------------------
# 1. Exact 11-rule Collatz SRS (matching Collatz.Wave2.Rewriting & Wave4.Matrices)
# ---------------------------------------------------------------------------

def to_canon_word(n: int) -> list[tuple[str, int]]:
    assert n >= 1
    w: list[tuple[str, int]] = []
    while n > 1:
        w.append(("bin", n % 2))
        n //= 2
    return w


def word_value(w: list[tuple[str, int]]) -> int:
    v = 1
    for kind, d in reversed(w):
        if kind == "bin":
            v = 2 * v + d
        else:
            v = 3 * v + d
    return v


def lead(j: int) -> list[tuple[str, int]]:
    if j == 0:
        return [("bin", 1)]
    if j == 1:
        return [("bin", 0), ("bin", 0)]
    assert j == 2
    return [("bin", 1), ("bin", 0)]


def canon_step_with_tags(w: list[tuple[str, int]]) -> tuple[list[tuple[str, int]], list[int]]:
    """Perform one canonical shortcut step from an all-binary word, returning (next_word, tags)."""
    assert all(k == "bin" for k, _ in w) and len(w) > 0
    if w[0] == ("bin", 0):
        return w[1:], [0]
    assert w[0] == ("bin", 1)
    tags = [1]
    cur = [("ter", 2)] + w[1:]
    # Push the single ternary digit to the end
    pos = 0
    while True:
        assert cur[pos][0] == "ter"
        j = cur[pos][1]
        if pos + 1 == len(cur):
            tags.append(8 + j)
            cur = cur[:pos] + lead(j)
            break
        assert cur[pos + 1][0] == "bin"
        i = cur[pos + 1][1]
        tags.append(2 + 3 * i + j)
        low_bit = (3 * i + j) % 2
        carry = (3 * i + j) // 2
        cur = cur[:pos] + [("bin", low_bit), ("ter", carry)] + cur[pos + 2 :]
        pos += 1
    return cur, tags


def verify_srs_witness() -> None:
    n = 466019
    w = to_canon_word(n)
    assert word_value(w) == n
    all_tags: list[int] = []
    for _ in range(20):
        w, tags = canon_step_with_tags(w)
        all_tags.extend(tags)
    assert word_value(w) == 6377291, f"got {word_value(w)}"
    assert len(all_tags) == 291, f"got {len(all_tags)} rewrite steps"
    assert set(all_tags) == set(range(11)), f"missing tags: {set(range(11)) - set(all_tags)}"
    print(f"[PASS] SRS witness 466019 -> 6377291: 20 shortcut steps, {len(all_tags)} rewrite steps, all 11 tags")

    # Verify 99 (mod 128) fires tags 1 and 2..7 in one step, then tag 0 after 2 odd steps
    for t in [1, 2, 5, 17]:
        x = 99 + 128 * t
        w1, tags1 = canon_step_with_tags(to_canon_word(x))
        assert {1, 2, 3, 4, 5, 6, 7}.issubset(set(tags1)), f"missing swap tags for t={t}: {tags1}"
        w2, tags2 = canon_step_with_tags(w1)
        w3, tags3 = canon_step_with_tags(w2)
        assert 0 in tags3

    # Verify 14 consecutive odd steps from any N0 >= 100 with N0 == -1 (mod 2^14) fires tags 8, 9, 10
    for base in [100, 101, 137, 255, 500, 1024]:
        x = base * (1 << 14) - 1
        w = to_canon_word(x)
        seen = set()
        for _ in range(14):
            assert x % 2 == 1
            w, tags = canon_step_with_tags(w)
            seen.update(tags)
            x = (3 * x + 1) // 2
        assert {8, 9, 10}.issubset(seen), f"missing leading tags for base={base}: {seen}"
    print("[PASS] 99 mod 128 + 14-odd-step universal 11-rule firing verified")


# ---------------------------------------------------------------------------
# 2. Weighted Variation Koopman Identity
# ---------------------------------------------------------------------------

def koopman_step(sigma: bool, a: list[Fraction]) -> list[Fraction]:
    c = 2 if sigma else 1
    out_len = 2 * len(a) + 2
    out = [Fraction(0)] * out_len
    for n in range(out_len):
        if n % 2 == 0:
            idx = n // 2
            out[n] = a[idx] if idx < len(a) else Fraction(0)
        else:
            idx = 3 * (n // 2) + c
            out[n] = a[idx] if idx < len(a) else Fraction(0)
    return out


def weighted_var(a: list[Fraction]) -> Fraction:
    s = Fraction(0)
    for m in range(len(a)):
        a_m = a[m]
        a_mp1 = a[m + 1] if m + 1 < len(a) else Fraction(0)
        s += (a_mp1 - a_m) ** 2 / (2 * m + 1)
    return s


def mismatch_term(sigma: bool, a: list[Fraction]) -> Fraction:
    c = 2 if sigma else 1
    s = Fraction(0)
    for m in range(len(a)):
        p = Fraction(1, 4 * m + 1)
        q = Fraction(1, 4 * m + 3)
        a_m = a[m]
        a_mp1 = a[m + 1] if m + 1 < len(a) else Fraction(0)
        idx = 3 * m + c
        a_3 = a[idx] if idx < len(a) else Fraction(0)
        b = (p * a_m + q * a_mp1) / (p + q)
        s += (p + q) * (a_3 - b) ** 2
    return s


def verify_weighted_variation() -> None:
    samples = [
        [Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(3, 5), Fraction(-2, 7), Fraction(4), Fraction(1, 3), Fraction(0), Fraction(2, 9)],
    ]
    for a in samples:
        for sigma in [True, False]:
            lhs = weighted_var(koopman_step(sigma, a))
            rhs = Fraction(1, 4) * weighted_var(a) + mismatch_term(sigma, a)
            assert lhs == rhs, f"Mismatch: {lhs} != {rhs}"
    print("[PASS] Exact weighted variation Koopman identity W(U_sigma F) = (1/4)W(F) + M_sigma(F)")


# ---------------------------------------------------------------------------
# 3. Hilbert Defect Valuation Parity & 3n+5 187-Cycle & Reciprocal Identity
# ---------------------------------------------------------------------------

def v_p(p: int, n: int) -> int:
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def prime_factors(n: int) -> list[int]:
    res = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            res.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        res.append(n)
    return res


def verify_hilbert_and_187_cycle() -> None:
    # Check Hilbert defect valuation parity on several (D, C) pairs
    for D in [15, 45, 75, 105, 5077565]:
        pf = prime_factors(D)
        rad = 1
        for p in pf:
            rad *= p
        for C in [1, 3, 5, 15, 45, 189900931]:
            A = D * D + rad * C * C
            for p in pf:
                assert v_p(p, A) == min(2 * v_p(p, D), 1 + 2 * v_p(p, C))
            all_even = all(v_p(p, A) % 2 == 0 for p in pf)
            assert all_even == (C % D == 0)

    # 3n+5 187-cycle
    xs = []
    a_seq = []
    y = 187
    for _ in range(17):
        xs.append(y)
        z = 3 * y + 5
        a = (z & -z).bit_length() - 1
        a_seq.append(a)
        y = z >> a
    assert y == 187
    K = len(a_seq)
    S = sum(a_seq)
    assert K == 17 and S == 27
    D = (1 << S) - 3**K
    assert D == 5077565
    # Compute C(w)
    s_acc = 0
    C = 0
    for j in range(K):
        C += 3 ** (K - 1 - j) * (1 << s_acc)
        s_acc += a_seq[j]
    assert C == 189900931
    assert 5 * C == 187 * D
    assert gcd(C, D) == D // 5 == 1015513

    # Verify all-r reciprocal power identity for r = 1, 2, 3, 5
    for r in [1, 2, 3, 5]:
        lhs = sum(Fraction((1 << (r * a_seq[i])) - 3**r, xs[i] ** r) for i in range(K))
        rhs = sum(
            Fraction((3 * xs[i] + 5) ** r - (3 * xs[i]) ** r, (xs[i] ** r) * (xs[(i + 1) % K] ** r))
            for i in range(K)
        )
        assert lhs == rhs
    print(f"[PASS] Hilbert defect valuation parity & 3n+5 187-cycle (a={a_seq}, D={D}, C={C}, gcd={gcd(C,D)})")


# ---------------------------------------------------------------------------
# 4. Nonlinear Ternary Transfer p_k
# ---------------------------------------------------------------------------

def transfer_step(f: list[Fraction], sign_plus: bool) -> list[Fraction]:
    N = len(f)  # 3^{k+1}
    N_next = 3 * N
    P = 2 * N
    denom = Fraction(2**P - 1)
    out = [Fraction(0)] * N_next
    target_mod3 = 1 if sign_plus else 2
    for y in range(N_next):
        s = Fraction(0)
        for a in range(1, P + 1):
            val = (1 << a) * y
            if val % 3 == target_mod3:
                pre = ((val - 1) // 3 if sign_plus else (val + 1) // 3) % N
                w = Fraction(3 * (1 << (P - a)), denom)
                s += w * f[pre]
        unit_ind = Fraction(1) if y % 3 != 0 else Fraction(0)
        out[y] = max(unit_ind, s)
    return out


def verify_pk() -> None:
    p_plus = [Fraction(0), Fraction(1), Fraction(1)]
    p_minus = [Fraction(0), Fraction(1), Fraction(1)]
    for k in range(4):
        N = 3 ** (k + 1)
        # Reflection symmetry p_k^+(y) = p_k^-(-y)
        for y in range(N):
            assert p_plus[y] == p_minus[(-y) % N]
        # Second moment lower bound >= 2/3 + k/8
        m2 = sum(v * v for v in p_plus) / N
        bound = Fraction(2, 3) + Fraction(k, 8)
        assert m2 >= bound, f"k={k}: {float(m2)} < {float(bound)}"
        # Transported -1 singularities for r = k + 1
        r = k + 1
        inv2 = pow(2, -1, N)
        for j in range(r - 1):
            qj = (-1 + inv2 * pow(3 * inv2, j, N)) % N
            lb = Fraction(1, 2) * Fraction(3, 2) ** k
            assert p_plus[qj] >= lb, f"k={k}, j={j}: {float(p_plus[qj])} < {float(lb)}"
        print(f"  k={k}: M2={float(m2):.6f} >= {float(bound):.6f}, reflection & {max(0, r-1)} singularities OK")
        if k < 3:
            p_plus = transfer_step(p_plus, True)
            p_minus = transfer_step(p_minus, False)
    print("[PASS] Nonlinear ternary transfer p_k symmetry, M2 >= 2/3 + k/8, and transported singularities")


if __name__ == "__main__":
    verify_srs_witness()
    verify_weighted_variation()
    verify_hilbert_and_187_cycle()
    verify_pk()
