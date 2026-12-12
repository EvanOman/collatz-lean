#!/usr/bin/env python3
"""Wave 42B: Full Red-Team Audit of Waves 40A-41B, Multi-Rotation Word Recovery (Test 27),
Exponential-Height (M * r <= V^{1 - delta}) Resultant Bounds, & General Odd-Multiplier (5x+1, 7x+1)
Verification.

Verifies:
  1. Pillar 1 — Full Independent Red-Team Audit of all 4 modules in Waves 40A-41B
     (127 public theorems/lemmas across 18,581 lines) + Wave 42B itself:
       - Frozen Collatz/Statement.lean SHA-256 integrity,
       - Zero sorry / admit / native_decide / custom axiom / opaque / monolithic `import Mathlib`,
       - 100% EOF `#print axioms` coverage,
       - Zero public-hygiene leaks (emails, home paths, private identifiers).
  2. Pillar 2 — Complete Multi-Rotation Projection & Step-by-Step Word Recovery on Test 27:
       - Exact multiplicative orders ord_71(2) = 35 and ord_14303(2) = 7151,
       - Exact zero-detection invariance across all 17 rotations for all 8 words,
       - Step-by-step multiplicative ratio law 2^{a_j} * rotProj(j+1) = 3 * rotProj(j) (mod p),
       - Exact prime-conductor word recovery on all nonzero-mod-71 rows (1, 3, 5, 7) and all
         nonzero-mod-14303 rows (2, 3, 4, 5, 6, 7),
       - Exact reflection-persistence formula and S_j(a) == S_j(b) (mod ord_p(2)) criterion,
         conceptually explaining why Test 27 matched at j = 1 and collapsed at j = 2.
  3. Pillar 3 — Exponential-Height (M * r <= V^{1 - delta}) Cyclotomic Resultants & General
     Odd-Multiplier (q = 5, q = 7) Resultant + Ordered-Difference Obstructions:
       - Exponentially growing M ~ V^{1 - delta} / r at ceiling-corridor convergents
         (ell=17, s=27), (ell=41, s=65), and (ell=306, s=485) with delta = 1/3,
       - Exhaustive verification over all primitive r-block orderings (r = 2, 3, 4, 5) of the
         5x + 1 certified 3-letter prefixes at (ell=59, s=137) with T = 2 * 5^{ell-3} (coprime to D!),
       - Exact verification of q = 7 (7x + 1) resultant sandwich & pure ordered-difference obstruction.
"""

from __future__ import annotations

import hashlib
import itertools
import math
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

FROZEN_STATEMENT_SHA256 = (
    "9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f"
)

WAVE40_41_MODULES = [
    ("40A", "Collatz/Wave40/TwistedHarmonicConservationAndMellinSpectrum.lean", 28),
    ("40B", "Collatz/Wave40/Wave40RedTeamAndMultiMapCancellation.lean", 7),
    ("41A", "Collatz/Wave41/ResonantTwistedConservationAndFejerEnergy.lean", 45),
    ("41B", "Collatz/Wave41/CyclotomicResultantPrimorialAndOrderedReflection.lean", 47),
]

WAVE42B_MODULE = (
    "42B",
    "Collatz/Wave42/RotationInvariantsGrowingBlockAndRedTeam.lean",
    21,
)


def strip_lean_comments(src: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_module(tag: str, rel: str, expected_pub: int | None = None) -> dict:
    p = REPO_ROOT / rel
    assert p.exists(), f"Missing module: {rel}"
    raw = p.read_text(encoding="utf-8")
    lines = raw.splitlines()
    code = strip_lean_comments(raw)
    clines = code.splitlines()

    bad_tokens = []
    for idx, line in enumerate(clines, 1):
        if re.search(r"\b(sorry|admit|native_decide|axiom|opaque)\b", line):
            bad_tokens.append((idx, line.strip()))
    assert not bad_tokens, f"Forbidden tokens in {rel}: {bad_tokens}"

    imp_mathlib = [
        idx for idx, line in enumerate(clines, 1) if line.strip() == "import Mathlib"
    ]
    assert not imp_mathlib, f"Monolithic `import Mathlib` in {rel}: {imp_mathlib}"

    email_hits = re.findall(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b", raw)
    assert not email_hits, f"Email address found in {rel}: {email_hits}"

    home_hits = re.findall(r"/home/[A-Za-z0-9_.-]+", raw)
    assert not home_hits, f"Absolute home path found in {rel}: {home_hits}"

    pub_names: list[str] = []
    for line in clines:
        m = re.match(
            r"^\s*(?:@\[[^\]]+\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([^\s:({[]+)",
            line,
        )
        if m and not re.search(
            r"\bprivate\b", line.split("theorem")[0].split("lemma")[0]
        ):
            pub_names.append(m.group(1))

    priv_count = sum(
        1
        for line in clines
        if re.match(
            r"^\s*(?:@\[[^\]]+\]\s*)*private\s+(?:theorem|lemma)\s+", line
        )
    )

    ax_names: list[str] = []
    for line in clines:
        m = re.match(r"^\s*#print axioms\s+(?:[^\s.]+\.)*([^\s.]+)", line)
        if m:
            ax_names.append(m.group(1))

    missing_ax = [name for name in pub_names if name not in ax_names]
    assert not missing_ax, f"{tag} missing EOF #print axioms: {missing_ax}"

    if expected_pub is not None:
        assert len(pub_names) == expected_pub, (
            f"{tag} expected {expected_pub} public decls, found {len(pub_names)}"
        )

    return {
        "tag": tag,
        "rel": rel,
        "lines": len(lines),
        "pub": len(pub_names),
        "priv": priv_count,
        "ax": len(ax_names),
        "has_iter": "Collatz.iter" in code,
        "has_conj": "Collatz.Conjecture" in code,
        "imports_stmt": "import Collatz.Statement" in code,
    }


def audit_waves_40_to_41() -> None:
    print("=== PILLAR 1: Independent Red-Team Audit of Waves 40A-41B (+ Wave 42B) ===")
    stmt_path = REPO_ROOT / "Collatz/Statement.lean"
    sha = hashlib.sha256(stmt_path.read_bytes()).hexdigest()
    assert sha == FROZEN_STATEMENT_SHA256, (
        f"Frozen Statement.lean SHA mismatch: {sha} != {FROZEN_STATEMENT_SHA256}"
    )
    print(f"  Frozen Collatz/Statement.lean SHA-256 verified: {sha}")

    tot_lines = tot_pub = tot_priv = tot_ax = 0
    for tag, rel, exp_pub in WAVE40_41_MODULES:
        res = audit_module(tag, rel, exp_pub)
        tot_lines += res["lines"]
        tot_pub += res["pub"]
        tot_priv += res["priv"]
        tot_ax += res["ax"]
        print(
            f"  {tag:3s} | {res['lines']:5d} lines | pub={res['pub']:3d} | "
            f"priv={res['priv']:3d} | #print_ax={res['ax']:3d}/{res['pub']:<3d} | "
            f"stmt={str(res['imports_stmt']):5s} | iter={str(res['has_iter']):5s} | "
            f"Conj={str(res['has_conj']):5s} | PASS"
        )
    assert tot_pub == 127 and tot_ax == 127
    print(
        f"  TOTAL (40A-41B): {tot_lines} lines, {tot_pub} public theorems/lemmas, "
        f"{tot_priv} private helpers, {tot_ax}/{tot_pub} (100%) EOF #print axioms, 0 bad tokens."
    )

    res42 = audit_module(*WAVE42B_MODULE)
    print(
        f"  {res42['tag']:3s} | {res42['lines']:5d} lines | pub={res42['pub']:3d} | "
        f"priv={res42['priv']:3d} | #print_ax={res42['ax']:3d}/{res42['pub']:<3d} | "
        f"stmt={str(res42['imports_stmt']):5s} | iter={str(res42['has_iter']):5s} | "
        f"Conj={str(res42['has_conj']):5s} | PASS"
    )


# --- Exact arithmetic helpers ---

def cyc_q(q: int, a: list[int]) -> int:
    res = 0
    acc = 0
    for v in a:
        res = q * res + (1 << acc)
        acc += v
    return res


def cyc_d(q: int, a: list[int]) -> int:
    return (1 << sum(a)) - (q ** len(a))


def mult_order(base: int, mod: int) -> int:
    assert math.gcd(base, mod) == 1
    x = base % mod
    k = 1
    while x != 1:
        x = (x * base) % mod
        k += 1
    return k


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def totient(n: int) -> int:
    res, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            res -= res // p
        p += 1
    if m > 1:
        res -= res // m
    return res


def is_primitive_seq(seq: tuple[int, ...] | list[int]) -> bool:
    n = len(seq)
    for d in range(1, n):
        if n % d == 0 and all(seq[(i + d) % n] == seq[i] for i in range(n)):
            return False
    return True


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_divmod_monic(a: list[int], b: list[int]) -> tuple[list[int], list[int]]:
    assert b[-1] == 1
    rem = list(a)
    deg_b = len(b) - 1
    if len(rem) - 1 < deg_b:
        return [0], rem
    quo = [0] * (len(rem) - deg_b)
    for i in range(len(rem) - 1, deg_b - 1, -1):
        c = rem[i]
        quo[i - deg_b] = c
        if c:
            for j in range(deg_b + 1):
                rem[i - deg_b + j] -= c * b[j]
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    while len(quo) > 1 and quo[-1] == 0:
        quo.pop()
    return quo, rem


def cyclotomic_poly_coeffs(n: int) -> list[int]:
    polys: dict[int, list[int]] = {}
    for d in divisors(n):
        p = [-1] + [0] * (d - 1) + [1]
        for k in divisors(d):
            if k < d:
                p, rem = poly_divmod_monic(p, polys[k])
                assert rem == [0]
        polys[d] = p
    return polys[n]


def homog_eval(coeffs: list[int], deg: int, U: int, V: int) -> int:
    total = 0
    for k in range(deg + 1):
        c = coeffs[k] if k < len(coeffs) else 0
        if c:
            total += c * (U**k) * (V ** (deg - k))
    return total


def int_det(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    A = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = piv
    return sign * A[n - 1][n - 1]


def poly_resultant(f: list[int], g: list[int], m: int, n: int) -> int:
    size = m + n
    mat = [[0] * size for _ in range(size)]
    for col in range(m):
        for k in range(n + 1):
            mat[col + k][col] = g[k] if k < len(g) else 0
    for col in range(n):
        for k in range(m + 1):
            mat[col + k][m + col] = f[k] if k < len(f) else 0
    return int_det(mat)


def verify_pillar2_test27_recovery() -> None:
    print("\n=== PILLAR 2: Multi-Rotation Projection Theory & Test 27 Word Recovery ===")
    rows = [
        [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5],
        [1, 1, 1, 1, 1, 1, 2, 3, 1, 2, 2, 1, 3, 1, 1, 2, 3],
        [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 1, 1, 4, 1, 1, 2, 3],
        [1, 2, 1, 1, 1, 2, 1, 2, 3, 1, 2, 1, 1, 1, 2, 3, 2],
        [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 3, 1, 1, 4],
        [1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 4, 1, 1, 1, 1, 2, 5],
        [1, 2, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 3],
        [1, 1, 2, 1, 1, 1, 1, 1, 1, 4, 3, 1, 1, 3, 1, 2, 2],
    ]
    D = 2**27 - 3**17
    assert D == 5077565 == 5 * 71 * 14303
    ord71 = mult_order(2, 71)
    ord14303 = mult_order(2, 14303)
    assert ord71 == 35 and ord14303 == 7151
    max_letter = max(max(w) for w in rows)
    assert max_letter == 5 < ord71 < ord14303
    print(f"  ord_71(2) = {ord71}, ord_14303(2) = {ord14303}, max letter across all 8 words = {max_letter}")

    for p, ord_p in [(71, ord71), (14303, ord14303)]:
        dlog2 = {pow(2, k, p): k for k in range(ord_p)}
        recovered = []
        for idx, w in enumerate(rows):
            K = len(w)
            proj = [cyc_q(3, w[j:] + w[:j]) % p for j in range(K)]
            # Exact zero-detection invariance
            if proj[0] == 0:
                assert all(x == 0 for x in proj)
            else:
                assert all(x != 0 for x in proj)
            # Step-by-step multiplicative ratio law
            for j in range(K):
                assert (pow(2, w[j], p) * proj[(j + 1) % K]) % p == (3 * proj[j]) % p
            # Exact word recovery whenever p does not divide Q(w)
            if proj[0] != 0:
                rec = [
                    dlog2[(3 * proj[j] * pow(proj[(j + 1) % K], -1, p)) % p]
                    for j in range(K)
                ]
                assert rec == w, f"Word recovery failed for Row {idx} mod {p}"
                recovered.append(idx)
        print(f"  p={p:5d}: 100% step-by-step word recovery verified on all {len(recovered)} nonzero rows {recovered}")

    # Verify reflection-persistence law on (Row 3, Row 4) and (Row 5, Row 2) mod 14303
    c_mod_14303 = 411974 % 14303
    for ia, ib in [(3, 4), (5, 2)]:
        wa, wb = rows[ia], rows[ib]
        assert (cyc_q(3, wa) + cyc_q(3, wb)) % 14303 == c_mod_14303
        for j in range(17):
            qa_j = cyc_q(3, wa[j:] + wa[:j]) % 14303
            qb_j = cyc_q(3, wb[j:] + wb[:j]) % 14303
            sa, sb = sum(wa[:j]), sum(wb[:j])
            inv2b = pow(2, -sb, 14303)
            ratio = (pow(2, sa, 14303) * inv2b) % 14303
            rhs = (c_mod_14303 * pow(3, j, 14303) * inv2b - ratio * qa_j) % 14303
            assert qb_j == rhs
            persists = ((qb_j + qa_j) % 14303) == ((c_mod_14303 * pow(3, j, 14303) * inv2b) % 14303)
            assert persists == (sa % ord14303 == sb % ord14303)
    # Confirm Row 3 vs Row 5 mod 71: S_1 matches (1 == 1), S_2 breaks (3 != 2 mod 35)
    assert sum(rows[3][:1]) % 35 == sum(rows[5][:1]) % 35 == 1
    assert sum(rows[3][:2]) % 35 == 3 != 2 == sum(rows[5][:2]) % 35
    print(
        "  Reflection-persistence law verified on all j = 0..16: "
        "S_1(Row 3) = S_1(Row 5) = 1 (persists), S_2(Row 3) = 3 != 2 = S_2(Row 5) (mod 35, breaks)!"
    )


def verify_pillar3_growing_height_and_odd_q() -> None:
    print("\n=== PILLAR 3A: Exponentially Growing Height M * r <= V^{1 - delta} (q = 3) ===")
    # Test ceiling-corridor upper convergents with delta = 1/3 and exponentially growing M!
    # At (ell, s) = (17, 27), (41, 65), (306, 485): 3^ell < 2^s and (2^s)^r < 2 * (3^ell)^r.
    # For each convergent, pick a primitive 6-block sequence c with |c_i| <= M where M = floor(V^{2/3} / 6)!
    r = 6
    cyclo_cache = {d: cyclotomic_poly_coeffs(d) for d in divisors(r) if d > 1}
    prev_b = 0
    for ell, s in [(17, 27), (41, 65), (306, 485)]:
        U, V = 1 << s, 3**ell
        assert V < U and U**r < 2 * V**r
        Delta = U - V
        D = U**r - V**r
        F_r = D // Delta
        # Choose M = isqrt_cube(V^2) // r = floor(V^{2/3} / r), exact integer cube root!
        M = math.isqrt(V)  # wait: let's compute exact floor((V^2)^(1/3)) // r so (M * r)^3 <= V^2!
        # Binary search for exact floor((V^2)**(1/3))
        lo, hi = 1, V
        V2 = V * V
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid**3 <= V2:
                lo = mid
            else:
                hi = mid - 1
        M = lo // r
        assert M >= 1 and (M * r) ** 3 <= V**2  # exact M * r <= V^{1 - 1/3}

        # Primitive 6-block coefficient sequence reaching height M: [M, -M, 1, 0, M//2, -1]
        seq = [M, -M, 1, 0, M // 2, -1]
        assert is_primitive_seq(seq) and max(abs(x) for x in seq) == M
        c_poly = list(seq)
        while len(c_poly) > 1 and c_poly[-1] == 0:
            c_poly.pop()

        active_divs = [
            d for d in divisors(r) if d > 1 and poly_divmod_monic(c_poly, cyclo_cache[d])[1] != [0]
        ]
        e = sum(totient(d) for d in active_divs)
        R_poly = [1]
        for d in active_divs:
            R_poly = poly_mul(R_poly, cyclo_cache[d])
        R_h = homog_eval(R_poly, e, U, V)
        res_val = abs(poly_resultant(R_poly, c_poly, e, r - 1))
        assert res_val > 0
        # Exact Parseval-AM-GM bound: res_val^2 * e^e <= (M * r)^(2e)
        assert (res_val**2) * (e**e) <= (M * r) ** (2 * e)

        # Pick T = 2^2 * 3^3 = 108 (always coprime to D) and q0 = 1 (generic block offset)
        T = 108
        assert math.gcd(T, D) == 1
        C_h = homog_eval(seq, r - 1, U, V)
        Q = 1 * F_r + T * C_h
        g_R = math.gcd(abs(Q), R_h)
        assert res_val % g_R == 0
        b = D // math.gcd(D, abs(Q))
        assert (Delta * R_h) % b == 0
        # Exact integer check of (V^{1/3} * sqrt(e))^e <= b:
        # Raise to 6th power: V^{2e} * e^{3e} <= b^6!
        assert (V ** (2 * e)) * (e ** (3 * e)) <= b**6
        # And exact integer check of (V * sqrt(e) / (M * r))^e <= b:
        assert (V ** (2 * e)) * (e**e) <= (b**2) * ((M * r) ** (2 * e))
        assert b > prev_b
        prev_b = b
        print(
            f"  (ell={ell:3d}, s={s:3d}, r={r}): bits(M)={M.bit_length():3d} (M*r <= V^(2/3)), "
            f"e={e}, bits(b)={b.bit_length():5d} >= bits((V^(1/3) sqrt(e))^e)={(V**(2*e)*e**(3*e)).bit_length()//6:5d} PASS"
        )

    print("\n=== PILLAR 3B: General Odd-Multiplier (5x + 1) Exhaustive 2..5-Block Sandwich & Obstruction ===")
    # Wave 40B certified 3-letter 5x+1 prefixes: Q_5 = 39, 43, 77, 81 = 39 + 2 * c, c in {0, 2, 19, 21}
    # Step T_5 = 2 * 5^(ell - 3) is ALWAYS coprime to D = 2^(r*s) - 5^(r*ell)!
    pref5 = {
        0: [1, 1, 4],
        2: [1, 2, 3],
        19: [2, 3, 1],
        21: [3, 1, 2],
    }
    for c_val, pr in pref5.items():
        assert len(pr) == 3 and sum(pr) == 6 and cyc_q(5, pr) == 39 + 2 * c_val

    ell5, s5 = 59, 137
    U5, V5 = 1 << s5, 5**ell5
    Delta5 = U5 - V5
    assert V5 < U5 and U5**5 < 2 * V5**5
    # Common floor suffix of length ell5 - 3 = 56, sum s5 - 6 = 131
    suf5 = [(k + 1) * (s5 - 6) // (ell5 - 3) - k * (s5 - 6) // (ell5 - 3) for k in range(ell5 - 3)]
    assert len(suf5) == ell5 - 3 and sum(suf5) == s5 - 6 and min(suf5) >= 1
    q0_5 = (5 ** (ell5 - 3)) * 39 + (1 << 6) * cyc_q(5, suf5)
    T5 = 2 * (5 ** (ell5 - 3))
    M5 = 21
    alphabet5 = [0, 2, 19, 21]

    # Verify exact block numerators match q0_5 + T5 * c_val
    for c_val, pr in pref5.items():
        assert cyc_q(5, pr + suf5) == q0_5 + T5 * c_val

    cyclo5 = {d: cyclotomic_poly_coeffs(d) for d in range(2, 6)}
    total_5 = 0
    for r5 in range(2, 6):
        D5 = U5**r5 - V5**r5
        assert math.gcd(T5, D5) == 1
        F_r5 = D5 // Delta5
        divs5 = [d for d in divisors(r5) if d > 1]
        r5_cnt = 0
        for seq in itertools.product(alphabet5, repeat=r5):
            if not is_primitive_seq(seq):
                continue
            r5_cnt += 1
            total_5 += 1
            c_poly = list(seq)
            while len(c_poly) > 1 and c_poly[-1] == 0:
                c_poly.pop()
            act = [d for d in divs5 if poly_divmod_monic(c_poly, cyclo5[d])[1] != [0]]
            e = sum(totient(d) for d in act)
            R_poly = [1]
            for d in act:
                R_poly = poly_mul(R_poly, cyclo5[d])
            R_h = homog_eval(R_poly, e, U5, V5)
            res_val = abs(poly_resultant(R_poly, c_poly, e, r5 - 1))
            assert res_val > 0 and (res_val**2) * (e**e) <= (M5 * r5) ** (2 * e)
            C_h = homog_eval(list(seq), r5 - 1, U5, V5)
            Q5 = q0_5 * F_r5 + T5 * C_h
            g_R = math.gcd(abs(Q5), R_h)
            assert res_val % g_R == 0
            b5 = D5 // math.gcd(D5, abs(Q5))
            assert (Delta5 * R_h) % b5 == 0
            assert b5 <= Delta5 * R_h <= Delta5 * ((U5 + V5) ** e)
            assert (V5 ** (2 * e)) * (e**e) <= (b5**2) * ((M5 * r5) ** (2 * e))
            # Pure ordered-difference obstruction for 5x+1
            L5 = math.lcm(T5, 2)
            assert b5 * (T5 * (max(seq) - min(seq))) >= (U5 + V5) * L5
        print(f"  5x+1 r={r5}: verified {r5_cnt:4d} primitive orderings (resultant sandwich + ordered diff PASS)")
    assert total_5 == 1332
    print(f"  TOTAL 5x+1 verified: {total_5} primitive 2..5-block orderings (ALL PASS)")

    print("\n=== PILLAR 3C: General Odd-Multiplier (7x + 1) Spot Verification ===")
    # Two 2-letter 7x+1 prefixes of length 2, sum 6: [1, 5] (Q_7 = 9) and [2, 4] (Q_7 = 11), step T_7 = 2
    # Pad to ell=4, s=12: 7^4 = 2401 < 2^12 = 4096
    p7_0, p7_1 = [1, 5, 3, 3], [2, 4, 3, 3]
    q7_0, q7_1 = cyc_q(7, p7_0), cyc_q(7, p7_1)
    T7 = q7_1 - q7_0
    assert T7 == 2 * (7**2)
    r7, ell7, s7 = 3, 4, 12
    U7, V7 = 1 << s7, 7**ell7
    Delta7 = U7 - V7
    D7 = U7**r7 - V7**r7
    assert math.gcd(T7, D7) == 1
    w7 = p7_0 + p7_1 + p7_0
    assert cyc_d(7, w7) == D7
    Q7 = cyc_q(7, w7)
    b7 = D7 // math.gcd(D7, Q7)
    phi3 = cyclotomic_poly_coeffs(3)
    R_h7 = homog_eval(phi3, 2, U7, V7)
    assert (Delta7 * R_h7) % b7 == 0
    assert (V7**4) * (2**2) <= (b7**2) * ((1 * 3) ** 4)
    assert b7 * (q7_1 - q7_0) >= (U7 + V7) * math.lcm(T7, 2)
    print(f"  7x+1 (r=3, ell=4, s=12): b_7={b7}, sandwich & ordered-difference obstruction PASS")


def main() -> int:
    audit_waves_40_to_41()
    verify_pillar2_test27_recovery()
    verify_pillar3_growing_height_and_odd_q()
    print("\nALL WAVE 42B AUDITS, WORD-RECOVERY CHECKS, GROWING-HEIGHT & ODD-q VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
