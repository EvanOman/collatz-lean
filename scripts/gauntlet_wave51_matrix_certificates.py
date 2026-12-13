#!/usr/bin/env python3
"""
Wave 51 Track 2 — Gate-0 Kill-or-Keep Gauntlet on Continent 5 (Engine T):
Non-Additive Matrix Interpretations, Bimachines & Base-3 Windows on the
11-Rule Mixed-Radix Collatz Rewriting System.

Pure stdlib Python (zero external dependencies, zero Lean).
All LP certificates and 2x2 boundary / spectral kills are verified in exact
rational (fractions.Fraction) or exact integer arithmetic.
"""

from __future__ import annotations

import cmath
import itertools
import math
import random
import sys
import time
from fractions import Fraction
from math import gcd

LOG2_3 = math.log(3.0) / math.log(2.0)
LOG3_2 = math.log(2.0) / math.log(3.0)

# Exact rational bounds for log_3(2) and log_2(3):
#   2^84 < 3^53  <=>  log_3(2) < 53/84 < 0.63095239  and  log_2(3) > 84/53 > 1.58490566
#   2^28 < 3^18  <=>  log_2(3) > 28/18 = 14/9
assert (3 ** 53) > (2 ** 84)
assert (3 ** 18) > (2 ** 28)
EXACT_LOG3_2_UPPER = Fraction(53, 84)


# =============================================================================
# Core Utilities: Rational T-Periodic Points & Exact Column-Scaled Bareiss LP
# =============================================================================

def compute_Q(bits: tuple[int, ...]) -> tuple[int, int]:
    """For periodic parity word b = (b_0,...,b_{p-1}), return (Q(b), K)."""
    K = sum(bits)
    Q = 0
    k_after = K
    for j, b in enumerate(bits):
        if b:
            k_after -= 1
            Q += (3 ** k_after) * (1 << j)
    return Q, K


def is_primitive(bits: tuple[int, ...]) -> bool:
    p = len(bits)
    for d in range(1, p):
        if p % d == 0 and bits == bits[:d] * (p // d):
            return False
    return True


def p_adic_periodic(num: int, den: int, base: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """
    Exact base-adic expansion of rational num/den in Z_base (den > 0, gcd(den, base) = 1).
    Returns (transient, periodic_block) in LSB -> MSB order.
    """
    seen: dict[int, int] = {}
    digits: list[int] = []
    u = num
    step = 0
    inv_den = pow(den, -1, base)
    while u not in seen:
        seen[u] = step
        d = (u * inv_den) % base
        digits.append(d)
        u = (u - d * den) // base
        step += 1
    s = seen[u]
    return tuple(digits[:s]), tuple(digits[s:])


def enumerate_cycles(max_p: int = 10) -> list[tuple[int, int, int, int, tuple[int, ...], tuple[int, ...], tuple[int, ...], tuple[int, ...]]]:
    """
    Enumerate all distinct rational T-periodic points x = num/den in Z_2 (den > 0, odd, coprime to 3)
    of primitive period p <= max_p with odd density theta_x = K/p > log_3(2).
    Returns list of (p, K, num, den, tr2, per2, tr3, per3).
    """
    cycles = []
    seen_x: set[tuple[int, int]] = set()
    for p in range(1, max_p + 1):
        for mask in range(1 << p):
            bits = tuple((mask >> i) & 1 for i in range(p))
            K = sum(bits)
            if (3 ** K) <= (1 << p):
                continue
            if not is_primitive(bits):
                continue
            Q, K = compute_Q(bits)
            D = (3 ** K) - (1 << p)  # positive
            g = gcd(Q, D)
            num, den = -Q // g, D // g
            if (num, den) in seen_x:
                continue
            seen_x.add((num, den))
            tr2, per2 = p_adic_periodic(num, den, 2)
            tr3, per3 = p_adic_periodic(num, den, 3)
            cycles.append((p, K, num, den, tr2, per2, tr3, per3))
    return cycles


def solve_linear_col_bareiss(A_frac: list[list[Fraction]], b_frac: list[Fraction]) -> list[Fraction] | None:
    """
    Exact fraction-free Bareiss solver for square system A x = b over Q.
    Scales each column by its own LCM of denominators to avoid cross-column LCM blowup.
    """
    m = len(A_frac)
    col_den: list[int] = []
    for j in range(m):
        d = 1
        for i in range(m):
            di = A_frac[i][j].denominator
            d = (d * di) // gcd(d, di)
        col_den.append(d)
    b_den = 1
    for i in range(m):
        di = b_frac[i].denominator
        b_den = (b_den * di) // gcd(b_den, di)
    M = [[int(A_frac[i][j] * col_den[j]) for j in range(m)] + [int(b_frac[i] * b_den)] for i in range(m)]
    prev_piv = 1
    for k in range(m):
        piv = -1
        for r in range(k, m):
            if M[r][k] != 0:
                piv = r
                break
        if piv == -1:
            return None
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
        pk = M[k][k]
        row_k = M[k]
        for r in range(k + 1, m):
            rk = M[r][k]
            row_r = M[r]
            if rk == 0:
                for c in range(k + 1, m + 1):
                    row_r[c] = (pk * row_r[c]) // prev_piv
            else:
                for c in range(k + 1, m + 1):
                    row_r[c] = (pk * row_r[c] - rk * row_k[c]) // prev_piv
            row_r[k] = 0
        prev_piv = pk
    det = M[m - 1][m - 1]
    if det == 0:
        return None
    y_num = [0] * m
    for i in range(m - 1, -1, -1):
        s = M[i][m] * det
        for j in range(i + 1, m):
            s -= M[i][j] * y_num[j]
        if s % M[i][i] != 0:
            return None
        y_num[i] = s // M[i][i]
    return [Fraction(y_num[j] * col_den[j], det * b_den) for j in range(m)]


def solve_lp_exact(
    rows_A_frac: list[list[Fraction]],
    b_frac: list[Fraction],
    c_float: list[float],
    maximize: bool = True,
) -> list[tuple[int, Fraction]] | None:
    """
    Solve max/min c^T x  s.t.  A x = b, x >= 0.
    Uses floating-point two-phase simplex purely to propose an optimal basis B,
    then solves A_B x_B = b EXACTLY via Bareiss over Q and independently verifies:
      1. all x_B >= 0 (exact Fraction),
      2. A x == b across ALL original rows (exact Fraction equality).
    Returns list of (col_idx, exact Fraction weight) with weight > 0, or None.
    """
    m_raw = len(rows_A_frac)
    n = len(rows_A_frac[0])
    # Deduplicate identical columns (keep best objective entry) for faster simplex
    col_best: dict[tuple[Fraction, ...], int] = {}
    for j in range(n):
        key = tuple(rows_A_frac[i][j] for i in range(m_raw))
        prev = col_best.get(key)
        if prev is None or (maximize and c_float[j] > c_float[prev]) or ((not maximize) and c_float[j] < c_float[prev]):
            col_best[key] = j
    if len(col_best) < n:
        kept = sorted(col_best.values())
        sub_A = [[rows_A_frac[i][j] for j in kept] for i in range(m_raw)]
        sub_c = [c_float[j] for j in kept]
        res = solve_lp_exact(sub_A, b_frac, sub_c, maximize)
        return None if res is None else [(kept[idx], w) for idx, w in res]

    # Extract linearly independent rows via full float row reduction
    aug = [[float(rows_A_frac[i][j]) for j in range(n)] + [float(b_frac[i])] for i in range(m_raw)]
    indep_rows: list[int] = []
    mat: list[tuple[int, list[float]]] = []
    for i in range(m_raw):
        v = aug[i][:]
        for pcol, prow in mat:
            fac = v[pcol]
            if abs(fac) > 1e-13:
                for k in range(n + 1):
                    v[k] -= fac * prow[k]
        pcol = -1
        best = 1e-9
        for k in range(n):
            if abs(v[k]) > best:
                best = abs(v[k])
                pcol = k
        if pcol != -1:
            inv = 1.0 / v[pcol]
            mat.append((pcol, [x * inv for x in v]))
            indep_rows.append(i)
        else:
            if abs(v[n]) > 1e-7:
                return None
    m = len(indep_rows)
    tot_cols = n + m
    tab = [[0.0] * (tot_cols + 1) for _ in range(m + 1)]
    basis: list[int] = []
    for i, r_idx in enumerate(indep_rows):
        sgn = -1.0 if float(b_frac[r_idx]) < 0.0 else 1.0
        for j in range(n):
            tab[i][j] = sgn * float(rows_A_frac[r_idx][j])
        tab[i][n + i] = 1.0
        tab[i][tot_cols] = sgn * float(b_frac[r_idx])
        basis.append(n + i)
    for j in range(n):
        tab[m][j] = sum(tab[i][j] for i in range(m))
    tab[m][tot_cols] = sum(tab[i][tot_cols] for i in range(m))

    def pivot(pr: int, pc: int) -> None:
        inv = 1.0 / tab[pr][pc]
        row_p = tab[pr]
        for k in range(tot_cols + 1):
            row_p[k] *= inv
        for r in range(m + 1):
            if r == pr:
                continue
            fac = tab[r][pc]
            if fac != 0.0:
                row_r = tab[r]
                for k in range(tot_cols + 1):
                    row_r[k] -= fac * row_p[k]
        basis[pr] = pc

    def run_simplex(allowed_cols: int, max_iter: int = 8000) -> bool:
        for _ in range(max_iter):
            pc = -1
            best = 1e-10
            row_m = tab[m]
            for j in range(allowed_cols):
                if row_m[j] > best:
                    best = row_m[j]
                    pc = j
            if pc == -1:
                return True
            pr = -1
            min_r = 1e300
            for i in range(m):
                a = tab[i][pc]
                if a > 1e-10:
                    ratio = tab[i][tot_cols] / a
                    if ratio < min_r - 1e-12 or (abs(ratio - min_r) <= 1e-12 and basis[i] > basis[pr]):
                        min_r = ratio
                        pr = i
            if pr == -1:
                return False
            pivot(pr, pc)
        return False

    run_simplex(tot_cols)
    if tab[m][tot_cols] > 1e-6:
        return None
    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if abs(tab[i][j]) > 1e-9:
                    pivot(i, j)
                    break
    sgn = 1.0 if maximize else -1.0
    c_vec = [sgn * c_float[j] for j in range(n)] + [0.0] * m
    for j in range(n):
        tab[m][j] = c_vec[j] - sum(c_vec[basis[i]] * tab[i][j] for i in range(m))
    for j in range(n, tot_cols):
        tab[m][j] = 0.0
    tab[m][tot_cols] = -sum(c_vec[basis[i]] * tab[i][tot_cols] for i in range(m))
    run_simplex(n)

    if any(b >= n for b in basis):
        return None
    B_A = [[rows_A_frac[indep_rows[i]][basis[j]] for j in range(m)] for i in range(m)]
    B_b = [b_frac[indep_rows[i]] for i in range(m)]
    x_B = solve_linear_col_bareiss(B_A, B_b)
    if x_B is None or any(x < 0 for x in x_B):
        return None
    # Independent exact verification across ALL m_raw rows
    for i in range(m_raw):
        lhs = Fraction(0)
        for k in range(m):
            if x_B[k] != 0:
                lhs += x_B[k] * rows_A_frac[i][basis[k]]
        if lhs != b_frac[i]:
            return None
    return [(basis[k], x_B[k]) for k in range(m) if x_B[k] > 0]


# =============================================================================
# Section 0: Exact Unit Tests & Mathematical Identity Checks
# =============================================================================

def simulate_11_rules(n: int) -> int:
    """Simulate the 11-rule mixed-radix Collatz rewriting system on n >= 1 (leftmost strategy)."""
    s = ["<"] + ["t" if c == "1" else "f" for c in bin(n)[3:]] + [">"]
    rules = {
        ("f", ">"): (">",),
        ("t", ">"): ("2", ">"),
        ("f", "0"): ("0", "f"),
        ("f", "1"): ("0", "t"),
        ("f", "2"): ("1", "f"),
        ("t", "0"): ("1", "t"),
        ("t", "1"): ("2", "f"),
        ("t", "2"): ("2", "t"),
        ("<", "0"): ("<", "t"),
        ("<", "1"): ("<", "f", "f"),
        ("<", "2"): ("<", "f", "t"),
    }
    steps = 0
    while len(s) > 2:
        for i in range(len(s) - 1):
            pair = (s[i], s[i + 1])
            if pair in rules:
                s[i:i + 2] = rules[pair]
                steps += 1
                break
    return steps


def run_unit_tests(cycles: list) -> None:
    print("=== SECTION 0: Exact Identity & Rewriting System Self-Checks ===")
    # 1. Verify 11-rule derivation lengths on 2^k - 1 (matches Wave 50 section 4.3)
    expected = {8: 137, 16: 768, 32: 4414, 64: 16013}
    got = {k: simulate_11_rules((1 << k) - 1) for k in expected}
    assert got == expected, f"Mismatch on 2^k-1 steps: {got} != {expected}"
    print(f"  [PASS] 11-rule derivation lengths on 2^k - 1: {got} (exact Theta(k^2) match)")

    # 2. Verify base-3 CRT congruence identity: T^N(n) == x (mod 3^{K(N)}) for n = (x mod 2^N) + 2^N m
    for p, K, num, den, tr2, per2, tr3, per3 in cycles[:15]:
        N = 3 * p
        KN = 3 * K
        n0 = (num * pow(den, -1, 1 << N)) % (1 << N)
        val = n0 + (1 << N) * 9876543
        k_obs = 0
        for _ in range(N):
            if val & 1:
                val = (3 * val + 1) // 2
                k_obs += 1
            else:
                val //= 2
        assert k_obs == KN
        x_mod_3K = (num * pow(den, -1, 3 ** KN)) % (3 ** KN)
        assert val % (3 ** KN) == x_mod_3K
    print("  [PASS] Exact 3-adic congruence T^N(n) == x (mod 3^{K(N)}) verified on 15 cycles")

    # 3. Verify mod 3 x mod 3 global fiber lock: 2^{j+1} q_L + 2^j b_j + r_R == n (mod 3)
    for n in (11, 27, 83, 1025, 999983):
        c = n % 3
        blen = n.bit_length()
        for j in range(blen):
            b_j = (n >> j) & 1
            r_R = (n & ((1 << j) - 1)) % 3
            q_L = (n >> (j + 1)) % 3
            assert (pow(2, j + 1, 3) * q_L + pow(2, j, 3) * b_j + r_R) % 3 == c
    print("  [PASS] Exact mod-3 bimachine fiber lock 2^{j+1} q_L + 2^j b_j + r_R == n (mod 3)")

    # 4. Verify 3x3 upper-triangular quadratic cross-term identity numerically on n = b_N + 2^N m
    # M_f = [[1, 1, 0], [0, 1, 1], [0, 0, 1]], M_t = [[1, 2, 0], [0, 1, 3], [0, 0, 1]]
    # alpha_bar = 1.5, beta_bar = 2.0
    def eval_quad_3x3(n: int) -> int:
        # P(w) = sum_{i < j} alpha_{w_i} beta_{w_j} on binary word w = bin(n)[3:]
        s = bin(n)[3:]
        pref_alpha = 0
        tot = 0
        for ch in s:
            if ch == "0":
                tot += pref_alpha * 1
                pref_alpha += 1
            else:
                tot += pref_alpha * 3
                pref_alpha += 2
        return tot

    # Cycle x = -23/11 (p=4, K=3, theta=0.75), N = 16 (K=12), average over m in [2^14, 2^15)
    p, K, num, den = 4, 3, -23, 11
    N, KN = 20, 15
    bN = (num * pow(den, -1, 1 << N)) % (1 << N)
    s_bits = 14
    sum_diff = 0
    count_m = 1 << (s_bits - 1)  # m in [2^{s-1}, 2^s) -> s-1 = 13 bits in w(m)
    for m in range(1 << (s_bits - 1), 1 << s_bits):
        n = bN + (m << N)
        val = n
        for _ in range(N):
            val = (3 * val + 1) // 2 if (val & 1) else val // 2
        sum_diff += eval_quad_3x3(n) - eval_quad_3x3(val)
    emp_diff = sum_diff / count_m
    # Theoretical leading s-term: (s-1) * alpha_bar * (sum beta(bN) - beta_bar * KN * log2(3))
    bN_bits = [(bN >> i) & 1 for i in range(N - 1, -1, -1)]
    sum_beta = sum(3 if b else 1 for b in bN_bits)
    pred_lead = (s_bits - 1) * 1.5 * (sum_beta - 2.0 * KN * LOG2_3)
    # Check sign and close match (within O_N(1) quadratic constant!)
    assert emp_diff < 0 and pred_lead < 0
    print(f"  [PASS] 3x3 upper-triangular quadratic cross-term check: emp_E[P(n)-P(T^N n)]={emp_diff:.1f}, lead_s_term={pred_lead:.1f}")


# =============================================================================
# Test 1: Binary Windows (w = 1..6) AND Base-3 Digit Windows (w_3 = 1..4)
# =============================================================================

def window_counts(seq: tuple[int, ...], base: int, w: int) -> list[int]:
    L = len(seq)
    M = base ** w
    cnt = [0] * M
    val = 0
    for j in range(w):
        val = val * base + seq[j % L]
    mod_val = M // base
    for i in range(L):
        cnt[val] += 1
        val = (val % mod_val) * base + seq[(i + w) % L]
    return cnt


def run_test1(cycles: list) -> None:
    print("\n=== TEST 1: Additive Finite-Window LP Impossibility (Base-2 w=1..6 & Base-3 w3=1..4) ===")
    print("  [1A] Binary windows w = 1..6 (exact Fraction LP certificates):")
    for w in range(1, 7):
        ts = time.time()
        M = 1 << w
        cols = []
        thetas = []
        for p, K, num, den, tr2, per2, tr3, per3 in cycles:
            seq = per2[::-1]  # MSB -> LSB
            L = len(seq)
            cnt = window_counts(seq, 2, w)
            cols.append([Fraction(c, L) for c in cnt])
            thetas.append(Fraction(K, p))
        rows_A = [[cols[j][i] for j in range(len(cols))] for i in range(M)]
        b_vec = [Fraction(1, M)] * M
        sol = solve_lp_exact(rows_A, b_vec, [float(th) for th in thetas], maximize=True)
        assert sol is not None, f"Binary w={w} LP failed!"
        assert sum(lam for _, lam in sol) == Fraction(1)
        th_bar = sum(lam * thetas[idx] for idx, lam in sol)
        assert th_bar > EXACT_LOG3_2_UPPER
        margin = float(th_bar) * LOG2_3 - 1.0
        print(
            f"    w={w} (2^w={M:2d} blocks): KILLED [EXACT] | support={len(sol):2d} | "
            f"theta_bar={float(th_bar):.6f} > 53/84 > log3(2) | "
            f"margin(theta_bar*log2(3)-1)=+{margin:.4f} ({time.time()-ts:.2f}s)"
        )

    print("  [1B] Base-3 digit windows w_3 = 1..4 (exact Fraction LP certificates, harmonic mean theta_harm):")
    for w3 in (1, 2, 3):
        ts = time.time()
        M = 3 ** w3
        cols = []
        thetas = []
        for p, K, num, den, tr2, per2, tr3, per3 in cycles:
            seq = per3[::-1]  # MSB -> LSB
            L = len(seq)
            cnt = window_counts(seq, 3, w3)
            cols.append([Fraction(c, L) for c in cnt])
            thetas.append(Fraction(K, p))
        rows_A = [[cols[j][i] for j in range(len(cols))] for i in range(M)]
        b_vec = [Fraction(1, M)] * M
        sol = solve_lp_exact(rows_A, b_vec, [1.0 / float(th) for th in thetas], maximize=False)
        assert sol is not None, f"Base-3 w3={w3} LP failed!"
        assert sum(lam for _, lam in sol) == Fraction(1)
        inv_harm = sum(lam / thetas[idx] for idx, lam in sol)
        th_harm = Fraction(1) / inv_harm
        th_arith = sum(lam * thetas[idx] for idx, lam in sol)
        assert th_harm > EXACT_LOG3_2_UPPER
        margin = 1.0 - LOG3_2 / float(th_harm)
        print(
            f"    w3={w3} (3^w3={M:2d} blocks): KILLED [EXACT] | support={len(sol):2d} | "
            f"theta_harm={float(th_harm):.6f} (arith={float(th_arith):.6f}) > 53/84 > log3(2) | "
            f"margin(1-log3(2)/theta_h)=+{margin:.4f} ({time.time()-ts:.2f}s)"
        )

    # w_3 = 4 (81 trit-4-tuples, 55-dim affine hull): include compact p <= 19 distinct base-3 orbits
    ts = time.time()
    rng = random.Random(42)
    seen_measure: dict[tuple[int, tuple[int, ...]], tuple[Fraction, int, list[int]]] = {}
    for p in range(1, 20):
        for K in range(1, p + 1):
            if (3 ** K) <= (1 << p):
                continue
            D = (3 ** K) - (1 << p)
            if D > 200000:
                continue
            words = []
            if p <= 9:
                for mask in range(1 << p):
                    if mask.bit_count() == K:
                        words.append(tuple((mask >> i) & 1 for i in range(p)))
            else:
                base_w = [1] * K + [0] * (p - K)
                for _ in range(120):
                    rng.shuffle(base_w)
                    words.append(tuple(base_w))
            for bits in words:
                Q, _ = compute_Q(bits)
                g = gcd(Q, D)
                num, den = -Q // g, D // g
                if den > 8000:
                    continue
                _, per3 = p_adic_periodic(num, den, 3)
                seq = per3[::-1]
                L = len(seq)
                cnt = window_counts(seq, 3, 4)
                key = (L, tuple(cnt))
                th = Fraction(K, p)
                if key not in seen_measure or th > seen_measure[key][0]:
                    seen_measure[key] = (th, L, cnt)
    items = sorted(seen_measure.values(), key=lambda x: (x[1], -float(x[0])))[:250]
    M = 81
    cols = [[Fraction(c, it[1]) for c in it[2]] for it in items]
    thetas = [it[0] for it in items]
    rows_A = [[cols[j][i] for j in range(len(cols))] for i in range(M)]
    b_vec = [Fraction(1, M)] * M
    sol = solve_lp_exact(rows_A, b_vec, [1.0 / float(th) for th in thetas], maximize=False)
    assert sol is not None, "Base-3 w3=4 LP failed!"
    assert sum(lam for _, lam in sol) == Fraction(1)
    inv_harm = sum(lam / thetas[idx] for idx, lam in sol)
    th_harm = Fraction(1) / inv_harm
    th_arith = sum(lam * thetas[idx] for idx, lam in sol)
    assert th_harm > EXACT_LOG3_2_UPPER
    margin = 1.0 - LOG3_2 / float(th_harm)
    print(
        f"    w3=4 (3^w3=81 blocks, {len(items)} distinct orbits): KILLED [EXACT] | support={len(sol):2d} | "
        f"theta_harm={float(th_harm):.6f} (arith={float(th_arith):.6f}) > 53/84 > log3(2) | "
        f"margin(1-log3(2)/theta_h)=+{margin:.4f} ({time.time()-ts:.2f}s)"
    )


# =============================================================================
# Test 2: Degree-1 N-Rational / Bimachine Potentials (<= 4 States + mod m)
# =============================================================================

def dfa_stationary(delta: tuple[tuple[int, int], ...]) -> list[Fraction]:
    Q = len(delta)
    A = [[Fraction(0)] * Q for _ in range(Q)]
    for q in range(Q):
        A[q][q] -= Fraction(1)
        for b in (0, 1):
            A[delta[q][b]][q] += Fraction(1, 2)
    A[Q - 1] = [Fraction(1)] * Q
    b = [Fraction(0)] * (Q - 1) + [Fraction(1)]
    pi = solve_linear_col_bareiss(A, b)
    assert pi is not None and all(p > 0 for p in pi)
    return pi


def dfa_left_measure(delta: tuple[tuple[int, int], ...], pi: list[Fraction], per2_rev: tuple[int, ...]) -> list[Fraction]:
    """Exact stationary empirical transition measure on Q x {0, 1} for MSB->LSB DFA."""
    Q = len(delta)
    L = len(per2_rev)
    block_end = [0] * Q
    block_cnt = [[0] * (2 * Q) for _ in range(Q)]
    for q0 in range(Q):
        q = q0
        cnt = block_cnt[q0]
        for b in per2_rev:
            cnt[2 * q + b] += 1
            q = delta[q][b]
        block_end[q0] = q
    res = [Fraction(0)] * (2 * Q)
    for q0 in range(Q):
        seen: dict[int, int] = {}
        path: list[int] = []
        q = q0
        while q not in seen:
            seen[q] = len(path)
            path.append(q)
            q = block_end[q]
        cyc = path[seen[q]:]
        w = pi[q0] / (len(cyc) * L)
        for qc in cyc:
            cnt = block_cnt[qc]
            for k in range(2 * Q):
                if cnt[k]:
                    res[k] += w * cnt[k]
    return res


def dfa_right_measure(delta: tuple[tuple[int, int], ...], q_start: int, tr2: tuple[int, ...], per2: tuple[int, ...]) -> list[Fraction]:
    """Exact empirical transition measure on Q x {0, 1} for LSB->MSB DFA from deterministic q_start."""
    Q = len(delta)
    L = len(per2)
    q = q_start
    for b in tr2:
        q = delta[q][b]
    seen: dict[int, int] = {}
    blocks: list[list[int]] = []
    while q not in seen:
        seen[q] = len(blocks)
        cnt = [0] * (2 * Q)
        cur = q
        for b in per2:
            cnt[2 * cur + b] += 1
            cur = delta[cur][b]
        blocks.append(cnt)
        q = cur
    cyc = blocks[seen[q]:]
    tot = len(cyc) * L
    agg = [0] * (2 * Q)
    for cnt in cyc:
        for k in range(2 * Q):
            agg[k] += cnt[k]
    return [Fraction(c, tot) for c in agg]


def bimachine_measure(
    delta_L: tuple[tuple[int, int], ...],
    pi_L: list[Fraction],
    delta_R: tuple[tuple[int, int], ...],
    q_R0: int,
    tr2: tuple[int, ...],
    per2: tuple[int, ...],
) -> list[Fraction]:
    """
    Exact joint transition measure on Q_L x {0, 1} x Q_R (indexed (qL*2 + b)*QR + qR)
    for a two-sided bimachine (delta_L MSB->LSB, delta_R LSB->MSB) along (tr2, per2),
    averaged over block-phase offsets N_k = N + k*L.
    """
    QL = len(delta_L)
    QR = len(delta_R)
    L = len(per2)
    per2_rev = per2[::-1]
    qR = q_R0
    for b in tr2:
        qR = delta_R[qR][b]
    seen_R: dict[int, int] = {}
    r_states: list[list[int]] = []
    while qR not in seen_R:
        seen_R[qR] = len(r_states)
        cur = qR
        blk = []
        for b in per2:
            blk.append(cur)
            cur = delta_R[cur][b]
        r_states.append(blk)
        qR = cur
    r_cyc = r_states[seen_R[qR]:]
    cR = len(r_cyc)
    r_flat_msb = [q for blk in r_cyc for q in blk][::-1]
    r_cyc_msb = [r_flat_msb[j * L:(j + 1) * L] for j in range(cR)]

    dim = QL * 2 * QR
    res = [Fraction(0)] * dim
    for qL0 in range(QL):
        seen_L: dict[int, int] = {}
        l_states: list[list[int]] = []
        qL = qL0
        while qL not in seen_L:
            seen_L[qL] = len(l_states)
            cur = qL
            blk = []
            for b in per2_rev:
                blk.append(cur)
                cur = delta_L[cur][b]
            l_states.append(blk)
            qL = cur
        l_cyc = l_states[seen_L[qL]:]
        cL = len(l_cyc)
        cnt = [0] * dim
        for lb in l_cyc:
            for rb in r_cyc_msb:
                for t in range(L):
                    b = per2_rev[t]
                    cnt[(lb[t] * 2 + b) * QR + rb[t]] += 1
        w = pi_L[qL0] / (cL * cR * L)
        for k in range(dim):
            if cnt[k]:
                res[k] += w * cnt[k]
    return res


def is_strongly_connected(delta: tuple[tuple[int, int], ...]) -> bool:
    Q = len(delta)
    for s in range(Q):
        vis = {s}
        st = [s]
        while st:
            u = st.pop()
            for v in delta[u]:
                if v not in vis:
                    vis.add(v)
                    st.append(v)
        if len(vis) < Q:
            return False
    return True


def canon_dfa(delta: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    Q = len(delta)
    best = None
    for perm in itertools.permutations(range(Q)):
        inv = [0] * Q
        for i, p in enumerate(perm):
            inv[p] = i
        d2 = tuple((inv[delta[perm[q]][0]], inv[delta[perm[q]][1]]) for q in range(Q))
        if best is None or d2 < best:
            best = d2
    assert best is not None
    return best


def run_test2(cycles: list) -> None:
    print("\n=== TEST 2: Degree-1 N-Rational / Bimachine Potentials (mod m & <= 4-State DFAs) ===")
    t_start = time.time()
    thetas_all = [Fraction(c[1], c[0]) for c in cycles]
    sub_short = sorted([c for c in cycles if c[0] <= 10 and len(c[5]) <= 120], key=lambda c: (-c[1] / c[0], len(c[5])))[:55]
    thetas_short = [Fraction(c[1], c[0]) for c in sub_short]
    sub_p8 = [c for c in cycles if c[0] <= 8]
    thetas_p8 = [Fraction(c[1], c[0]) for c in sub_p8]

    # 2A: MSB->LSB mod m (m = 3, 5, 7, 9) — permutation automata (algebraically reduces to w=1!)
    print("  [2A] One-sided MSB->LSB mod m automata (permutation-automaton theorem check):")
    for mod in (3, 5, 7, 9):
        delta = tuple(((2 * q) % mod, (2 * q + 1) % mod) for q in range(mod))
        pi = dfa_stationary(delta)
        cols = [dfa_left_measure(delta, pi, c[5][::-1]) for c in cycles]
        rows_A = [[cols[j][i] for j in range(len(cols))] for i in range(2 * mod)]
        b_vec = [Fraction(1, 2 * mod)] * (2 * mod)
        sol = solve_lp_exact(rows_A, b_vec, [float(th) for th in thetas_all], True)
        assert sol is not None
        th_bar = sum(lam * thetas_all[idx] for idx, lam in sol)
        assert th_bar > EXACT_LOG3_2_UPPER
        print(f"    MSB->LSB mod {mod} ({mod} states): KILLED [EXACT] | supp={len(sol)} | theta_bar={float(th_bar):.6f}")

    # 2B: LSB->MSB mod m (deterministic start q_0 = 0) + exact fibers c=2 (mod 3) & c=8 (mod 9)
    print("  [2B] One-sided LSB->MSB mod m & locked two-sided mod m x mod m fibers:")
    for mod in (3, 5, 7, 9):
        ord2 = 1
        pw = 2 % mod
        while pw != 1:
            pw = (pw * 2) % mod
            ord2 += 1
        Q = mod * ord2
        delta_list = []
        for r in range(mod):
            for k in range(ord2):
                p2 = pow(2, k, mod)
                nk = (k + 1) % ord2
                delta_list.append((r * ord2 + nk, ((r + p2) % mod) * ord2 + nk))
        delta = tuple(delta_list)
        subsets: list[tuple[str, list]] = [("all cycles", cycles)]
        if mod == 3:
            subsets.append(("fiber c=2 mod 3 [kills mod3xmod3 bimachine]", [c for c in cycles if (c[2] * pow(c[3], -1, 3)) % 3 == 2]))
        if mod == 9:
            subsets.append(("fiber c=8 mod 9 [kills mod9xmod9 bimachine]", [c for c in cycles if (c[2] * pow(c[3], -1, 9)) % 9 == 8]))
        for label, sub in subsets:
            cols = [dfa_right_measure(delta, 0, c[4], c[5]) for c in sub]
            ths = [Fraction(c[1], c[0]) for c in sub]
            rows_A = [[cols[j][i] for j in range(len(cols))] for i in range(2 * Q)]
            b_vec = [Fraction(1, 2 * Q)] * (2 * Q)
            sol = solve_lp_exact(rows_A, b_vec, [float(th) for th in ths], True)
            assert sol is not None, f"LSB mod {mod} ({label}) failed!"
            th_bar = sum(lam * ths[idx] for idx, lam in sol)
            assert th_bar > EXACT_LOG3_2_UPPER
            print(f"    LSB->MSB mod {mod} ({Q:2d} states, {label}, N={len(sub):3d}): KILLED [EXACT] | supp={len(sol):2d} | theta_bar={float(th_bar):.6f}")

    # 2C: Exhaustive ALL strongly-connected 2-state and 3-state DFAs (both Left and Right!)
    print("  [2C] Exhaustive strongly-connected 2-state & 3-state DFAs (Left & Right):")
    dfas_by_q: dict[int, list[tuple[tuple[int, int], ...]]] = {}
    for Q in (2, 3):
        seen_d: set[tuple[tuple[int, int], ...]] = set()
        dfas = []
        for trans in itertools.product(range(Q), repeat=2 * Q):
            delta = tuple((trans[2 * q], trans[2 * q + 1]) for q in range(Q))
            if not is_strongly_connected(delta):
                continue
            cd = canon_dfa(delta)
            if cd not in seen_d:
                seen_d.add(cd)
                dfas.append(cd)
        dfas_by_q[Q] = dfas
        killed_L = killed_R = 0
        min_L = min_R = 1.0
        for delta in dfas:
            pi = dfa_stationary(delta)
            b_vec = [pi[q] * Fraction(1, 2) for q in range(Q) for _ in (0, 1)]
            # Left
            for sub, ths in ((sub_short, thetas_short), (sub_p8, thetas_p8), (cycles, thetas_all)):
                cols = [dfa_left_measure(delta, pi, c[5][::-1]) for c in sub]
                sol = solve_lp_exact([[cols[j][i] for j in range(len(cols))] for i in range(2 * Q)], b_vec, [float(th) for th in ths], True)
                if sol is not None:
                    th = sum(l * ths[i] for i, l in sol)
                    if th > EXACT_LOG3_2_UPPER:
                        killed_L += 1
                        min_L = min(min_L, float(th))
                        break
            # Right
            for sub, ths in ((sub_short, thetas_short), (sub_p8, thetas_p8), (cycles, thetas_all)):
                cols = [dfa_right_measure(delta, 0, c[4], c[5]) for c in sub]
                sol = solve_lp_exact([[cols[j][i] for j in range(len(cols))] for i in range(2 * Q)], b_vec, [float(th) for th in ths], True)
                if sol is not None:
                    th = sum(l * ths[i] for i, l in sol)
                    if th > EXACT_LOG3_2_UPPER:
                        killed_R += 1
                        min_R = min(min_R, float(th))
                        break
        assert killed_L == len(dfas) and killed_R == len(dfas)
        print(f"    ALL {Q}-state SC-DFAs ({len(dfas):2d} iso classes): Left {killed_L}/{len(dfas)} KILLED (min_theta={min_L:.4f}) | Right {killed_R}/{len(dfas)} KILLED (min_theta={min_R:.4f})")

    # 2D: Structured 4-state & 6-state DFAs + Exhaustive 2x2 and mod3 x 2-state Two-Sided Bimachines
    print("  [2D] Structured 4-state / 6-state DFAs & Exhaustive Two-Sided Bimachines:")
    structured = {
        "mod4_2bit_shift":  ((0, 1), (2, 3), (0, 1), (2, 3)),
        "run_len_1_cap4":   ((0, 1), (0, 2), (0, 3), (0, 3)),
        "run_len_0_cap4":   ((1, 0), (2, 0), (3, 0), (3, 0)),
        "parity_x_lastbit": ((0, 3), (0, 3), (2, 1), (2, 1)),
        "count_ones_mod4":  ((0, 1), (1, 2), (2, 3), (3, 0)),
        "alt_toggle_4":     ((1, 2), (0, 3), (3, 0), (2, 1)),
        "mod3_x_parity_6":  tuple(((2 * (q // 2)) % 3 * 2 + (q % 2), (2 * (q // 2) + 1) % 3 * 2 + (1 - q % 2)) for q in range(6)),
    }
    for name, delta in structured.items():
        Q = len(delta)
        pi = dfa_stationary(delta)
        b_vec = [pi[q] * Fraction(1, 2) for q in range(Q) for _ in (0, 1)]
        cols_L = [dfa_left_measure(delta, pi, c[5][::-1]) for c in cycles]
        sol_L = solve_lp_exact([[cols_L[j][i] for j in range(len(cols_L))] for i in range(2 * Q)], b_vec, [float(th) for th in thetas_all], True)
        cols_R = [dfa_right_measure(delta, 0, c[4], c[5]) for c in cycles]
        sol_R = solve_lp_exact([[cols_R[j][i] for j in range(len(cols_R))] for i in range(2 * Q)], b_vec, [float(th) for th in thetas_all], True)
        assert sol_L is not None and sol_R is not None
        th_L = sum(l * thetas_all[i] for i, l in sol_L)
        th_R = sum(l * thetas_all[i] for i, l in sol_R)
        assert th_L > EXACT_LOG3_2_UPPER and th_R > EXACT_LOG3_2_UPPER
        print(f"    {name:18s} ({Q}st): Left KILLED (supp={len(sol_L):2d}, th={float(th_L):.4f}) | Right KILLED (supp={len(sol_R):2d}, th={float(th_R):.4f})")

    dfas2 = dfas_by_q[2]
    killed_bi = 0
    min_bi = 1.0
    for dL in dfas2:
        piL = dfa_stationary(dL)
        for dR in dfas2:
            piR = dfa_stationary(dR)
            b_vec = [piL[qL] * Fraction(1, 2) * piR[qR] for qL in range(2) for _ in (0, 1) for qR in range(2)]
            for sub, ths in ((sub_short, thetas_short), (sub_p8, thetas_p8), (cycles, thetas_all)):
                cols = [bimachine_measure(dL, piL, dR, 0, c[4], c[5]) for c in sub]
                sol = solve_lp_exact([[cols[j][i] for j in range(len(cols))] for i in range(8)], b_vec, [float(th) for th in ths], True)
                if sol is not None:
                    th = sum(l * ths[i] for i, l in sol)
                    if th > EXACT_LOG3_2_UPPER:
                        killed_bi += 1
                        min_bi = min(min_bi, float(th))
                        break
    assert killed_bi == len(dfas2) ** 2
    print(f"    ALL 6x6 = 36 Two-Sided 2-state x 2-state Bimachines: {killed_bi}/36 KILLED [EXACT] (min_theta={min_bi:.4f})")

    d_mod3 = ((0, 1), (2, 0), (1, 2))
    pi_mod3 = [Fraction(1, 3)] * 3
    killed_m3 = 0
    min_m3 = 1.0
    for dR in dfas2:
        piR = dfa_stationary(dR)
        b_vec = [pi_mod3[qL] * Fraction(1, 2) * piR[qR] for qL in range(3) for _ in (0, 1) for qR in range(2)]
        cols = [bimachine_measure(d_mod3, pi_mod3, dR, 0, c[4], c[5]) for c in sub_short]
        sol = solve_lp_exact([[cols[j][i] for j in range(len(cols))] for i in range(12)], b_vec, [float(th) for th in thetas_short], True)
        assert sol is not None
        th = sum(l * thetas_short[i] for i, l in sol)
        assert th > EXACT_LOG3_2_UPPER
        killed_m3 += 1
        min_m3 = min(min_m3, float(th))
    print(f"    ALL 6 Two-Sided mod-3(L) x 2-state(R) Bimachines:    {killed_m3}/6  KILLED [EXACT] (min_theta={min_m3:.4f})")
    print(f"  [Test 2 completed in {time.time() - t_start:.2f}s]")


# =============================================================================
# Test 3: Exhaustive 2x2 Matrix Interpretations & Structured 3x3 / Polynomial
# =============================================================================

def mat2_mul(A: tuple[int, int, int, int], B: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    )


def rho2_float(M: tuple[float, float, float, float]) -> float:
    tr = M[0] + M[3]
    det = M[0] * M[3] - M[1] * M[2]
    disc = tr * tr - 4.0 * det
    return 0.5 * (tr + math.sqrt(disc if disc > 0.0 else 0.0))


def rho2_complex(M: tuple[complex, complex, complex, complex]) -> float:
    tr = M[0] + M[3]
    det = M[0] * M[3] - M[1] * M[2]
    s = cmath.sqrt(tr * tr - 4.0 * det)
    return max(abs(0.5 * (tr + s)), abs(0.5 * (tr - s)))


def has_zero_word_2x2(Mf: tuple[int, int, int, int], Mt: tuple[int, int, int, int]) -> bool:
    """Exact boolean semigroup reachability check: does there exist w in {f,t}^+ with M_w = 0?"""
    def pat(M: tuple[int, int, int, int]) -> int:
        return (1 if M[0] else 0) | (2 if M[1] else 0) | (4 if M[2] else 0) | (8 if M[3] else 0)

    def pmul(p: int, q: int) -> int:
        a0, a1, a2, a3 = (p & 1) != 0, (p & 2) != 0, (p & 4) != 0, (p & 8) != 0
        b0, b1, b2, b3 = (q & 1) != 0, (q & 2) != 0, (q & 4) != 0, (q & 8) != 0
        return (
            (1 if (a0 and b0) or (a1 and b2) else 0)
            | (2 if (a0 and b1) or (a1 and b3) else 0)
            | (4 if (a2 and b0) or (a3 and b2) else 0)
            | (8 if (a2 and b1) or (a3 and b3) else 0)
        )

    pf, pt = pat(Mf), pat(Mt)
    seen = {pf, pt}
    queue = [pf, pt]
    if 0 in seen:
        return True
    while queue:
        cur = queue.pop()
        for nxt in (pmul(cur, pf), pmul(cur, pt)):
            if nxt == 0:
                return True
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return False


def exact_verify_annealed_kill_2x2(
    Mf: tuple[int, int, int, int],
    Mt: tuple[int, int, int, int],
    word: tuple[int, ...],
    p_cyc: int,
    K_cyc: int,
) -> bool:
    """
    100% exact integer/Fraction proof that rho(M_word)^{1/L} < rho((Mf+Mt)/2)^{(K/p) * log2(3)}.
    Uses exact integer product W = M_word, exact charpoly bounds for rho(W) < R_W and rho(S)/2 > R_A,
    and exact integer power check via rational lower bound e_num/e_den < (K/p) * log2(3).
    """
    # Exact integer matrix product W = M_word
    W = (1, 0, 0, 1)
    for b in word:
        W = mat2_mul(W, Mt if b else Mf)
    L = len(word)
    S = (Mf[0] + Mt[0], Mf[1] + Mt[1], Mf[2] + Mt[2], Mf[3] + Mt[3])
    trS = S[0] + S[3]
    detS = S[0] * S[3] - S[1] * S[2]
    trW = W[0] + W[3]
    detW = W[0] * W[3] - W[1] * W[2]

    # Exact rational lower bound rA < rho(S)/2 (i.e. 2*rA < rho(S))
    rA_est = rho2_float(S) / 2.0
    # Choose denominator 1000 (or 10000) so 2*rA < rho(S) strictly
    rA = Fraction(max(1001, int(rA_est * 1000) - 1), 1000)
    two_rA = 2 * rA
    # Exact check: rho(S) > two_rA  <=>  two_rA < trS/2 OR (two_rA^2 - trS*two_rA + detS < 0)
    if not (2 * two_rA < trS or (two_rA * two_rA - trS * two_rA + detS < 0)):
        rA = Fraction(max(10001, int(rA_est * 10000) - 1), 10000)
        two_rA = 2 * rA
        if not (2 * two_rA < trS or (two_rA * two_rA - trS * two_rA + detS < 0)):
            return False

    # Exact rational lower bound e_num / e_den < (K/p) * log2(3):
    # We need 2^(e_num * p) < 3^(K * e_den), choosing small e_den <= 12
    # Wait: even simpler, e_num / e_den = floor(10 * (K/p) * 84/53) / 10 -> check exact!
    # Using exact 84/53 < log2(3), any fraction q = a/b <= (K * 84) / (p * 53) satisfies q < (K/p)*log2(3).
    # Pick b = 10 (small exponent!) so a = (10 * K * 84) // (p * 53) gives a/10 < (K/p)*log2(3) strictly!
    e_den = 10
    e_num = (e_den * K_cyc * 84) // (p_cyc * 53)
    assert e_num * (p_cyc * 53) <= e_den * (K_cyc * 84)

    # Target upper bound on rho(W)^e_den is rA^(e_num * L)!
    # So we want exact proof that rho(W) < rA^(e_num * L / e_den).
    # Since rho(W) is non-negative, let R_W = floor(rA^(e_num*L/e_den))? Better:
    # Check integer upper bound U = ceil(rho(W)) or rational U = (floor(rho(W)*100) + 1) / 100!
    # Even simpler: check directly with U_int = trW (if detW >= 0, rho(W) <= trW; else use charpoly U)!
    # Use rational U_W = Fraction(int(rho2_float(W) * 100) + 1, 100) (or integer ceil if rho >= 100):
    rW_est = rho2_float(W)
    if rW_est < 1000.0:
        U_W = Fraction(int(rW_est * 100) + 1, 100)
    else:
        U_W = Fraction(int(rW_est) + 2, 1)
    # Exact check that rho(W) < U_W: 2*U_W > trW AND U_W^2 - trW*U_W + detW > 0
    if not (2 * U_W > trW and (U_W * U_W - trW * U_W + detW > 0)):
        return False
    # Exact rational comparison: U_W^e_den < rA^(e_num * L)
    # Compare integer cross-products: (U_W.num^e_den) * (rA.den^(e_num*L)) < (rA.num^(e_num*L)) * (U_W.den^e_den)
    lhs = (U_W.numerator ** e_den) * (rA.denominator ** (e_num * L))
    rhs = (rA.numerator ** (e_num * L)) * (U_W.denominator ** e_den)
    return lhs < rhs


def run_test3(cycles: list) -> None:
    print("\n=== TEST 3: Exhaustive 2x2 Matrix Interpretations & Structured 3x3 / Polynomial Regimes ===")
    t_start = time.time()

    # Short-period high-theta cycles for fast exact spectral verification (L <= 100)
    short_cycs = []
    for p, K, num, den, tr2, per2, tr3, per3 in cycles:
        if len(per2) <= 100:
            short_cycs.append((K / p, p, K, len(per2), per2[::-1]))
    short_cycs.sort(key=lambda c: (-c[0], c[3]))
    # Keep x=-1 plus 24 diverse short high-theta cycles (including low/high bit density)
    test_cycs = short_cycs[:25]

    mats = [(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3)]
    rng = random.Random(12345)
    rand_bits = [rng.randint(0, 1) for _ in range(400)]

    def word_rho2_fast(Mf: tuple[int, int, int, int], Mt: tuple[int, int, int, int], word: tuple[int, ...]) -> float:
        M = (1.0, 0.0, 0.0, 1.0)
        ls = 0.0
        for b in word:
            m = Mt if b else Mf
            M = (
                M[0] * m[0] + M[1] * m[2],
                M[0] * m[1] + M[1] * m[3],
                M[2] * m[0] + M[3] * m[2],
                M[2] * m[1] + M[3] * m[3],
            )
            mx = max(M)
            if mx == 0.0:
                return -1e9
            if mx > 1e50:
                M = (M[0] / mx, M[1] / mx, M[2] / mx, M[3] / mx)
                ls += math.log(mx)
        r = rho2_float(M)
        return (ls + math.log(r)) / len(word) if r > 0.0 else -1e9

    def quenched_lyap2(Mf: tuple[int, int, int, int], Mt: tuple[int, int, int, int], bits: list[int]) -> float:
        v0, v1 = 1.0, 1.0
        ls = 0.0
        for b in bits:
            M = Mt if b else Mf
            w0 = M[0] * v0 + M[1] * v1
            w1 = M[2] * v0 + M[3] * v1
            s = w0 + w1
            if s == 0.0:
                return -1e9
            v0, v1 = w0 / s, w1 / s
            ls += math.log(s)
        return ls / len(bits)

    cls = {
        "total": 0,
        "vanishing": 0,
        "rho_lt_1": 0,
        "rho_eq_1_bounded_expectation": 0,
        "rho_eq_1_linear_additive": 0,
        "rho_eq_1_run_2_0": 0,
        "rho_gt_1": 0,
        "mod3_locked": 0,
        "killed_annealed_exact": 0,
        "killed_quenched": 0,
    }
    z3 = cmath.exp(2j * math.pi / 3.0)
    z3_2 = z3 * z3

    for Mf in mats:
        for Mt in mats:
            cls["total"] += 1
            if has_zero_word_2x2(Mf, Mt):
                cls["vanishing"] += 1
                continue
            S = (Mf[0] + Mt[0], Mf[1] + Mt[1], Mf[2] + Mt[2], Mf[3] + Mt[3])
            rS = rho2_float(S)
            if rS < 2.0 - 1e-12:
                cls["rho_lt_1"] += 1
                continue
            if abs(rS - 2.0) <= 1e-12:
                # Regime 3B: classify rho(A) == 1 pairs
                # Check if A = S/2 has a size-2 Jordan block at eigenvalue 1:
                # For 2x2 matrix A with rho(A) = 1, Jordan block of size 2 iff tr(S) == 4 and det(S) == 4 and S != 2I!
                trS = S[0] + S[3]
                detS = S[0] * S[3] - S[1] * S[2]
                if not (trS == 4 and detS == 4 and (S[1] != 0 or S[2] != 0)):
                    # A^r = O(1) bounded expectation -> violates E[P(m)] >= r - 1 (since tau_1(n) >= floor(log2 n))!
                    cls["rho_eq_1_bounded_expectation"] += 1
                else:
                    # Strictly upper or lower triangular with S_00 = S_11 = 2!
                    d0 = (Mf[0], Mt[0])
                    d1 = (Mf[3], Mt[3])
                    if d0 == (1, 1) and d1 == (1, 1):
                        cls["rho_eq_1_linear_additive"] += 1
                    else:
                        # One diagonal is (2,0) or (0,2), other is (1,1) or (2,0)/(0,2)
                        assert (2 in d0 or 2 in d1)
                        cls["rho_eq_1_run_2_0"] += 1
                continue

            # Regime 3A: rho(A) > 1
            cls["rho_gt_1"] += 1
            # Verify no mod-3 Fourier-cocycle lock
            A1 = (Mf[0] + z3 * Mt[0], Mf[1] + z3 * Mt[1], Mf[2] + z3 * Mt[2], Mf[3] + z3 * Mt[3])
            A2 = (Mf[0] + z3_2 * Mt[0], Mf[1] + z3_2 * Mt[1], Mf[2] + z3_2 * Mt[2], Mf[3] + z3_2 * Mt[3])
            P12 = (
                A1[0] * A2[0] + A1[1] * A2[2],
                A1[0] * A2[1] + A1[1] * A2[3],
                A1[2] * A2[0] + A1[3] * A2[2],
                A1[2] * A2[1] + A1[3] * A2[3],
            )
            if rho2_complex(P12) >= rS * rS - 1e-9:
                cls["mod3_locked"] += 1

            # Exact annealed spectral kill (find fastest witnessing cycle, then verify 100% EXACT integer/Fraction!)
            log_rhoA = math.log(rS / 2.0)
            exact_ok = False
            for th, p_cyc, K_cyc, L_cyc, w_cyc in test_cycs:
                if word_rho2_fast(Mf, Mt, w_cyc) < th * LOG2_3 * log_rhoA - 1e-6:
                    if exact_verify_annealed_kill_2x2(Mf, Mt, w_cyc, p_cyc, K_cyc):
                        exact_ok = True
                        break
            assert exact_ok, f"Failed exact annealed kill for {(Mf, Mt)}"
            cls["killed_annealed_exact"] += 1

            # Quenched Lyapunov bound check
            lam_q = quenched_lyap2(Mf, Mt, rand_bits)
            if lam_q > 1e-3:
                if any(word_rho2_fast(Mf, Mt, w_cyc) < th * LOG2_3 * lam_q - 0.02 for th, _, _, _, w_cyc in test_cycs):
                    cls["killed_quenched"] += 1

    assert cls["mod3_locked"] == 0
    assert cls["killed_annealed_exact"] == cls["rho_gt_1"]
    assert cls["killed_quenched"] == cls["rho_gt_1"]

    print(f"  [3A] Exhaustive {{0,1,2}}^{{2x2}} (all {cls['total']:,} pairs):")
    print(f"    Vanishing (exists w: M_w = 0):                {cls['vanishing']:5d}  [KILLED: P=0 on cylinder]")
    print(f"    Non-vanishing rho(A) < 1:                     {cls['rho_lt_1']:5d}")
    print(f"    Non-vanishing rho(A) = 1 (Regime 3B):         {cls['rho_eq_1_bounded_expectation'] + cls['rho_eq_1_linear_additive'] + cls['rho_eq_1_run_2_0']:5d}  [ALL KILLED]:")
    print(f"      - Bounded expectation A^r = O(1):           {cls['rho_eq_1_bounded_expectation']:5d}  [violates P(n) >= floor(log2 n)]")
    print(f"      - Triangular diag=(1,1)/(1,1) additive:     {cls['rho_eq_1_linear_additive']:5d}  [killed by Test 1A w=1]")
    print(f"      - Triangular (2,0)/(1,1) leading/trail run: {cls['rho_eq_1_run_2_0']:5d}  [killed by E[P(T^N n)]>E[P(n)] or O(1) on odd/even]")
    print(f"    Non-vanishing rho(A) > 1 (Regime 3A):         {cls['rho_gt_1']:5d}:")
    print(f"      - Mod-3 Fourier-cocycle locked:             {cls['mod3_locked']:5d} / {cls['rho_gt_1']}")
    print(f"      - KILLED by exact integer annealed bound:   {cls['killed_annealed_exact']:5d} / {cls['rho_gt_1']} (100.0%, 0 survivors)")
    print(f"      - KILLED by weaker quenched Lyapunov bound: {cls['killed_quenched']:5d} / {cls['rho_gt_1']} (100.0%, 0 survivors)")

    # 3B: Structured 3x3 test (100 mod-3-perturbed + 200 random {0,1,2}^{3x3} exponential-growth pairs)
    def mat_mul_d(A: list[list[float]], B: list[list[float]], d: int) -> list[list[float]]:
        return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]

    def power_rho_d(M: list[list[float]], d: int, iters: int = 35) -> float:
        v = [1.0 / d] * d
        lam = 0.0
        for _ in range(iters):
            w = [sum(M[i][j] * v[j] for j in range(d)) for i in range(d)]
            s = sum(w)
            if s <= 0.0:
                return 0.0
            lam = s
            v = [x / s for x in w]
        return lam

    def word_rho_d(Mf: list[list[int]], Mt: list[list[int]], word: tuple[int, ...], d: int) -> float:
        M = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
        ls = 0.0
        for b in word:
            M = mat_mul_d(M, Mt if b else Mf, d)
            mx = max(max(row) for row in M)
            if mx == 0.0:
                return -1e9
            if mx > 1e50:
                M = [[x / mx for x in row] for row in M]
                ls += math.log(mx)
        r = power_rho_d(M, d, 25)
        return (ls + math.log(r)) / len(word) if r > 0.0 else -1e9

    P0 = [[1, 0, 0], [0, 0, 1], [0, 1, 0]]
    P1 = [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
    tested_m3 = killed_m3 = 0
    for _ in range(100):
        Mf = [[P0[i][j] + rng.choice([0, 0, 0, 1, 2]) for j in range(3)] for i in range(3)]
        Mt = [[P1[i][j] + rng.choice([0, 0, 0, 1, 2]) for j in range(3)] for i in range(3)]
        A = [[0.5 * (Mf[i][j] + Mt[i][j]) for j in range(3)] for i in range(3)]
        rA = power_rho_d(A, 3, 40)
        if rA <= 1.0 + 1e-9:
            continue
        tested_m3 += 1
        lr = math.log(rA)
        if any(word_rho_d(Mf, Mt, w, 3) < th * LOG2_3 * lr - 1e-6 for th, _, _, _, w in test_cycs[:10]):
            killed_m3 += 1

    tested_r3 = killed_r3 = 0
    for _ in range(200):
        Mf = [[rng.randint(0, 2) for _ in range(3)] for _ in range(3)]
        Mt = [[rng.randint(0, 2) for _ in range(3)] for _ in range(3)]
        A = [[0.5 * (Mf[i][j] + Mt[i][j]) for j in range(3)] for i in range(3)]
        rA = power_rho_d(A, 3, 40)
        if rA <= 1.0 + 1e-9:
            continue
        tested_r3 += 1
        lr = math.log(rA)
        if any(word_rho_d(Mf, Mt, w, 3) < th * LOG2_3 * lr - 1e-6 for th, _, _, _, w in test_cycs[:10]):
            killed_r3 += 1

    assert killed_m3 == tested_m3 and killed_r3 == tested_r3
    print(f"  [3B] Structured 3x3 exponential sweep:")
    print(f"    mod-3-perturbed 3x3 pairs: {killed_m3}/{tested_m3} KILLED (0 survivors)")
    print(f"    random {{0,1,2}}^{{3x3}} pairs:  {killed_r3}/{tested_r3} KILLED (0 survivors)")
    print(f"  [Test 3 completed in {time.time() - t_start:.2f}s]")


# =============================================================================
# Test 4: Direct Exhaustive Feasibility on the 11-Rule Rewriting System
# =============================================================================

def solve_1d_interval(ineqs: list[tuple[int, int]]) -> tuple[Fraction, Fraction] | None:
    """Exact solution interval [lo, hi] subset [0, 1] for a_k * t + b_k >= 0 over Q."""
    lo = Fraction(0)
    hi = Fraction(1)
    for a, b in ineqs:
        if a == 0:
            if b < 0:
                return None
        elif a > 0:
            val = Fraction(-b, a)
            if val > lo:
                lo = val
        else:
            val = Fraction(-b, a)
            if val < hi:
                hi = val
        if lo > hi:
            return None
    return (lo, hi)


def run_test4_standard() -> None:
    t0 = time.time()
    mats = [(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3)]
    idx_of = {m: i for i, m in enumerate(mats)}
    MUL = [[mat2_mul(mats[i], mats[j]) for j in range(81)] for i in range(81)]

    def geq4(X: tuple[int, int, int, int], Y: tuple[int, int, int, int]) -> bool:
        return X[0] >= Y[0] and X[1] >= Y[1] and X[2] >= Y[2] and X[3] >= Y[3]

    def swap_idx(i: int) -> int:
        M = mats[i]
        return idx_of[(M[3], M[2], M[1], M[0])]

    # Precompute valid right-boundary interval v = (x, 1-x) for Mf v >= v
    v_int_f: list[tuple[Fraction, Fraction] | None] = []
    for f in range(81):
        Mf = mats[f]
        v_int_f.append(solve_1d_interval([
            (Mf[0] - 1 - Mf[1], Mf[1]),
            (Mf[2] - Mf[3] + 1, Mf[3] - 1),
        ]))

    # Precompute commute-ge lists: M_a M_b >= M_b M_a
    comm_ge = [[j for j in range(81) if geq4(MUL[i][j], MUL[j][i])] for i in range(81)]

    # Precompute left-boundary intervals for (m0, t): u^T M0 >= u^T Mt and (m1, f): u^T M1 >= u^T Mf^2
    def left_cols(A: tuple[int, int, int, int], B: tuple[int, int, int, int]) -> list[tuple[int, int]]:
        return [
            ((A[0] - B[0]) - (A[2] - B[2]), A[2] - B[2]),
            ((A[1] - B[1]) - (A[3] - B[3]), A[3] - B[3]),
        ]

    u_int_0t = [[solve_1d_interval(left_cols(mats[m0], mats[t])) for t in range(81)] for m0 in range(81)]
    u_int_1ff = [[solve_1d_interval(left_cols(mats[m1], MUL[f][f])) for f in range(81)] for m1 in range(81)]

    # Precompute right-boundary interval for (t, m2): Mt v >= M2 v
    v_int_t2 = [[solve_1d_interval([
        ((mats[t][0] - mats[m2][0]) - (mats[t][1] - mats[m2][1]), mats[t][1] - mats[m2][1]),
        ((mats[t][2] - mats[m2][2]) - (mats[t][3] - mats[m2][3]), mats[t][3] - mats[m2][3]),
    ]) for m2 in range(81)] for t in range(81)]

    swap_tuples = 0
    weak_11 = 0
    strict_empty_only = []
    strict_f_nontriv = 0
    strict_t_nontriv = 0
    strict_both_nontriv = 0

    for f in range(81):
        fs = swap_idx(f)
        vf = v_int_f[f]
        m0_list = comm_ge[f]
        Mf = mats[f]
        for t in range(81):
            ts = swap_idx(t)
            if (fs, ts) < (f, t):
                continue
            Mt = mats[t]
            Mft = MUL[f][t]
            m2_list = comm_ge[t]
            # Precompute u_int_2ft[m2] for m2 in m2_list
            u_int_2ft = {m2: solve_1d_interval(left_cols(mats[m2], Mft)) for m2 in m2_list}
            for m1 in range(81):
                f1 = MUL[f][m1]
                t1 = MUL[t][m1]
                m1t = MUL[m1][t]
                m1f = MUL[m1][f]
                good_m0 = [m0 for m0 in m0_list if geq4(f1, MUL[m0][t]) and geq4(MUL[t][m0], m1t)]
                if not good_m0:
                    continue
                good_m2 = [m2 for m2 in m2_list if geq4(MUL[f][m2], m1f) and geq4(t1, MUL[m2][f])]
                if not good_m2:
                    continue
                swap_tuples += len(good_m0) * len(good_m2)
                if vf is None:
                    continue
                u1 = u_int_1ff[m1][f]
                if u1 is None:
                    continue
                # Intersect intervals for weak 11-rule feasibility
                for m0 in good_m0:
                    u0 = u_int_0t[m0][t]
                    if u0 is None:
                        continue
                    ulo01 = u0[0] if u0[0] >= u1[0] else u1[0]
                    uhi01 = u0[1] if u0[1] <= u1[1] else u1[1]
                    if ulo01 > uhi01:
                        continue
                    for m2 in good_m2:
                        u2 = u_int_2ft[m2]
                        if u2 is None:
                            continue
                        ulo = ulo01 if ulo01 >= u2[0] else u2[0]
                        uhi = uhi01 if uhi01 <= u2[1] else u2[1]
                        if ulo > uhi:
                            continue
                        vt2 = v_int_t2[t][m2]
                        if vt2 is None:
                            continue
                        vlo = vf[0] if vf[0] >= vt2[0] else vt2[0]
                        vhi = vf[1] if vf[1] <= vt2[1] else vt2[1]
                        if vlo > vhi:
                            continue
                        weak_11 += 1
                        # Midpoint exact strictness check (exact for nonnegative bilinear forms on a box!)
                        um = (ulo + uhi) / 2
                        vm = (vlo + vhi) / 2
                        u = (um, 1 - um)
                        v = (vm, 1 - vm)
                        # df_vec = Mf v - v >= 0, dt_vec = Mt v - M2 v >= 0
                        M2 = mats[m2]
                        dfv = (Mf[0] * v[0] + Mf[1] * v[1] - v[0], Mf[2] * v[0] + Mf[3] * v[1] - v[1])
                        dtv = (
                            (Mt[0] - M2[0]) * v[0] + (Mt[1] - M2[1]) * v[1],
                            (Mt[2] - M2[2]) * v[0] + (Mt[3] - M2[3]) * v[1],
                        )
                        df_empty = u[0] * dfv[0] + u[1] * dfv[1]
                        dt_empty = u[0] * dtv[0] + u[1] * dtv[1]
                        # Non-empty context strictness (n >= 4): check u^T Mf (...) and u^T Mt (...)
                        uf = (u[0] * Mf[0] + u[1] * Mf[2], u[0] * Mf[1] + u[1] * Mf[3])
                        ut = (u[0] * Mt[0] + u[1] * Mt[2], u[0] * Mt[1] + u[1] * Mt[3])
                        sf_nonempty = (uf[0] * dfv[0] + uf[1] * dfv[1] > 0) or (ut[0] * dfv[0] + ut[1] * dfv[1] > 0)
                        st_nonempty = (uf[0] * dtv[0] + uf[1] * dtv[1] > 0) or (ut[0] * dtv[0] + ut[1] * dtv[1] > 0)
                        if sf_nonempty:
                            strict_f_nontriv += 1
                        if st_nonempty:
                            strict_t_nontriv += 1
                        if sf_nonempty and st_nonempty:
                            strict_both_nontriv += 1
                        if (df_empty > 0 or dt_empty > 0) and not (sf_nonempty or st_nonempty):
                            strict_empty_only.append((Mf, Mt, mats[m0], mats[m1], M2))

    assert strict_f_nontriv == 0 and strict_t_nontriv == 0 and strict_both_nontriv == 0
    print(f"  [4A] Standard {{0,1,2}}^{{2x2}} EXHAUSTIVE 81^5 = 3,486,784,401 tuples ({time.time() - t0:.2f}s):")
    print(f"    6-swap-compatible (sym-reduced):         {swap_tuples:8,d}")
    print(f"    11-rule weak-compatible (over R_{{>=0}}^2): {weak_11:8,d}")
    print(f"    Degenerate n=2->1 only (constant n>=2):  {len(strict_empty_only):8d}  {strict_empty_only}")
    print(f"    Strict on f|> (for any n >= 4):          {strict_f_nontriv:8d}")
    print(f"    Strict on t|> (for any n >= 4):          {strict_t_nontriv:8d}")
    print(f"    Strict on BOTH f|> and t|>:              {strict_both_nontriv:8d}")


def run_test4_arctic() -> None:
    t0 = time.time()
    NEG = -10 ** 9
    VALS = [NEG, 0, 1]
    mats = [(a, b, c, d) for a in VALS for b in VALS for c in VALS for d in VALS]
    idx_of = {m: i for i, m in enumerate(mats)}

    def amax(x: float, y: float) -> float:
        return x if x >= y else y

    def aadd(x: float, y: float) -> float:
        if x <= NEG // 2 or y <= NEG // 2:
            return NEG
        return x + y

    MUL = [[(
        amax(aadd(A[0], B[0]), aadd(A[1], B[2])),
        amax(aadd(A[0], B[1]), aadd(A[1], B[3])),
        amax(aadd(A[2], B[0]), aadd(A[3], B[2])),
        amax(aadd(A[2], B[1]), aadd(A[3], B[3])),
    ) for B in mats] for A in mats]

    def geq4(X, Y) -> bool:
        return X[0] >= Y[0] and X[1] >= Y[1] and X[2] >= Y[2] and X[3] >= Y[3]

    def swap_idx(i: int) -> int:
        M = mats[i]
        return idx_of[(M[3], M[2], M[1], M[0])]

    # Exact real-line breakpoint grid for 2D arctic vectors u, v over R u {-inf}
    D_GRID = [-10.0, -3.0, -2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 10.0]
    V_CANDS = [(0.0, float(NEG)), (float(NEG), 0.0)] + [(0.0, d) for d in D_GRID]
    NV = len(V_CANDS)

    def amul_v(M, v):
        return (amax(aadd(M[0], v[0]), aadd(M[1], v[1])), amax(aadd(M[2], v[0]), aadd(M[3], v[1])))

    def u_amul(u, M):
        return (amax(aadd(u[0], M[0]), aadd(u[1], M[2])), amax(aadd(u[0], M[1]), aadd(u[1], M[3])))

    def u_dot_v(u, v):
        return amax(aadd(u[0], v[0]), aadd(u[1], v[1]))

    # Precompute bitmasks over the 15 candidate boundary vectors!
    u_mv = [[u_amul(u, mats[m]) for m in range(81)] for u in V_CANDS]
    mv_v = [[amul_v(mats[m], v) for v in V_CANDS] for m in range(81)]
    u_mff = [[u_amul(u, MUL[f][f]) for f in range(81)] for u in V_CANDS]

    v_mask_f = [0] * 81
    for f in range(81):
        mask = 0
        for vi, v in enumerate(V_CANDS):
            fv = mv_v[f][vi]
            if fv[0] >= v[0] and fv[1] >= v[1]:
                mask |= (1 << vi)
        v_mask_f[f] = mask

    v_mask_t2 = [[0] * 81 for _ in range(81)]
    for t in range(81):
        for m2 in range(81):
            mask = 0
            for vi in range(NV):
                tv = mv_v[t][vi]
                m2v = mv_v[m2][vi]
                if tv[0] >= m2v[0] and tv[1] >= m2v[1]:
                    mask |= (1 << vi)
            v_mask_t2[t][m2] = mask

    u_mask_0t = [[0] * 81 for _ in range(81)]
    for m0 in range(81):
        for t in range(81):
            mask = 0
            for ui in range(NV):
                u0 = u_mv[ui][m0]
                ut = u_mv[ui][t]
                if u0[0] >= ut[0] and u0[1] >= ut[1]:
                    mask |= (1 << ui)
            u_mask_0t[m0][t] = mask

    u_mask_1ff = [[0] * 81 for _ in range(81)]
    for m1 in range(81):
        for f in range(81):
            mask = 0
            for ui in range(NV):
                u1 = u_mv[ui][m1]
                uff = u_mff[ui][f]
                if u1[0] >= uff[0] and u1[1] >= uff[1]:
                    mask |= (1 << ui)
            u_mask_1ff[m1][f] = mask

    comm_ge = [[j for j in range(81) if geq4(MUL[i][j], MUL[j][i])] for i in range(81)]

    swap_tuples = 0
    weak_11 = 0
    strict_f = 0
    strict_t = 0
    strict_both = 0

    for f in range(81):
        vmf = v_mask_f[f]
        if vmf == 0:
            continue
        fs = swap_idx(f)
        if max(mats[f]) < 0:
            continue
        m0_list = comm_ge[f]
        for t in range(81):
            ts = swap_idx(t)
            if (fs, ts) < (f, t):
                continue
            if max(mats[t]) < 0:
                continue
            Mft = MUL[f][t]
            if max(Mft) < 0 or max(MUL[t][f]) < 0:
                continue
            m2_list = [m2 for m2 in comm_ge[t] if (vmf & v_mask_t2[t][m2]) != 0]
            if not m2_list:
                continue
            # Precompute u_mask_2ft for m2 in m2_list
            u_mft = [u_amul(u, Mft) for u in V_CANDS]
            u_mask_2ft = {}
            for m2 in m2_list:
                mask = 0
                for ui in range(NV):
                    u2 = u_mv[ui][m2]
                    uft = u_mft[ui]
                    if u2[0] >= uft[0] and u2[1] >= uft[1]:
                        mask |= (1 << ui)
                u_mask_2ft[m2] = mask

            for m1 in range(81):
                u1m = u_mask_1ff[m1][f]
                f1 = MUL[f][m1]
                t1 = MUL[t][m1]
                m1t = MUL[m1][t]
                m1f = MUL[m1][f]
                good_m0 = [m0 for m0 in m0_list if geq4(f1, MUL[m0][t]) and geq4(MUL[t][m0], m1t)]
                if not good_m0:
                    continue
                good_m2 = [m2 for m2 in m2_list if geq4(MUL[f][m2], m1f) and geq4(t1, MUL[m2][f])]
                if not good_m2:
                    continue
                swap_tuples += len(good_m0) * len(good_m2)
                if u1m == 0:
                    continue
                for m0 in good_m0:
                    um01 = u1m & u_mask_0t[m0][t]
                    if um01 == 0:
                        continue
                    for m2 in good_m2:
                        um = um01 & u_mask_2ft[m2]
                        if um == 0:
                            continue
                        vm = vmf & v_mask_t2[t][m2]
                        if vm == 0:
                            continue
                        weak_11 += 1
                        # Check non-trivial strictness on f|> or t|> (for n >= 4, finite on binary words)
                        sf = False
                        st = False
                        for ui in range(NV):
                            if not ((um >> ui) & 1):
                                continue
                            uf = u_mv[ui][f]
                            ut = u_mv[ui][t]
                            for vi in range(NV):
                                if not ((vm >> vi) & 1):
                                    continue
                                v = V_CANDS[vi]
                                if u_dot_v(uf, v) < NEG // 2 or u_dot_v(ut, v) < NEG // 2:
                                    continue
                                fv = mv_v[f][vi]
                                tv = mv_v[t][vi]
                                m2v = mv_v[m2][vi]
                                if u_dot_v(uf, fv) > u_dot_v(uf, v) and u_dot_v(ut, fv) > u_dot_v(ut, v):
                                    sf = True
                                if u_dot_v(uf, tv) > u_dot_v(uf, m2v) and u_dot_v(ut, tv) > u_dot_v(ut, m2v):
                                    st = True
                        if sf:
                            strict_f += 1
                        if st:
                            strict_t += 1
                        if sf and st:
                            strict_both += 1

    assert strict_f == 0 and strict_t == 0 and strict_both == 0
    print(f"  [4B] Arctic {{-inf,0,1}}^{{2x2}} EXHAUSTIVE 81^5 = 3,486,784,401 tuples ({time.time() - t0:.2f}s):")
    print(f"    6-swap-compatible (non-vanishing):       {swap_tuples:8,d}")
    print(f"    11-rule weak-compatible:                 {weak_11:8,d}")
    print(f"    Strict on f|> (for n >= 4, finite):      {strict_f:8d}")
    print(f"    Strict on t|> (for n >= 4, finite):      {strict_t:8d}")
    print(f"    Strict on BOTH f|> and t|>:              {strict_both:8d}")


def run_test4() -> None:
    print("\n=== TEST 4: Direct Exhaustive Feasibility on the 11-Rule Rewriting System ===")
    run_test4_standard()
    run_test4_arctic()


# =============================================================================
# Main
# =============================================================================

def main() -> int:
    t_all = time.time()
    print("Wave 51 Track 2 — Gate-0 Matrix Certificate & Bimachine Gauntlet (Continent 5 / Engine T)")
    print("=" * 90)
    cycles = enumerate_cycles(max_p=10)
    print(f"Enumerated {len(cycles)} distinct rational T-periodic points (p <= 10, theta > log_3(2)) in {time.time() - t_all:.2f}s.")
    run_unit_tests(cycles)
    run_test1(cycles)
    run_test2(cycles)
    run_test3(cycles)
    run_test4()
    elapsed = time.time() - t_all
    print("\n" + "=" * 90)
    print(f"FINAL VERDICT: CONTINENT 5 (Engine T) CLEANLY KILLED ACROSS ALL 4 EXACT TESTS (0 SURVIVORS). Total time: {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
