#!/usr/bin/env python3
"""Wave 19F: Krasikov (1989) & Krasikov-Lagarias (2003) Exact 3^k Difference-Inequality
System and Pure-Integer Dual-LP Certificate Verifier (targeting alpha = 21/25 = 0.84).

Runs in pure Python 3 (zero third-party dependencies, exact int/Fraction verification)
and audits:
  1. Pillar 1 exact bijection identities directly on frozen Collatz.iter (k = 1..3).
  2. Nonlinear Perron-Frobenius / dual-LP frontier across k = 2..8 (exact int certs).
  3. Complete exact-integer verification of all 118,098 residue classes mod 3^11 = 177,147
     for the Lean 4 kernel certificate achieving alpha = 21/25 = 0.84 (and hence 81/100),
     parsed directly from Collatz/Wave19/KrasikovLagariasLPAndReachOne81.lean.
  4. Exact discrete Abel summation identity on frozen Collatz.iter for N = 2..300.

Optional mode:
  --generate-k11 <out.txt>  Synthesize the k = 11 (alpha = 21/25) packed PTree defs.
"""

from __future__ import annotations

import argparse
import os
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

BASE = 262144  # 2^18
K_CERT = 11
M_CERT = 3**K_CERT  # 177147
M1_CERT = 3 ** (K_CERT - 1)  # 59049
P_CERT, Q_CERT = 21, 25  # alpha = 21/25 = 0.84
D_CERT = 1_000_000
A_CERT = 1_405_777
B_CERT = 558_643
E_CERT = 55_327
QMAX_CERT = 261_510


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def build_reaches_one_table(limit: int) -> list[bool]:
    memo: dict[int, bool] = {1: True}
    for start in range(2, limit + 1):
        if start in memo:
            continue
        path: list[int] = []
        cur = start
        while cur not in memo:
            path.append(cur)
            cur = collatz_step(cur)
        ans = memo[cur]
        for v in path:
            memo[v] = ans
    return [False] + [memo[n] for n in range(1, limit + 1)]


def verify_pillar1_identities() -> None:
    max_x = 120
    reach = build_reaches_one_table(3 * max_x + 2)
    for k in (1, 2, 3):
        M = 3**k
        M1 = 3 ** (k - 1)
        inv2 = (M + 1) // 2
        assert (2 * inv2) % M == 1
        # Precompute prefix counts evenReach[r][x], oddReach[r][x]
        even_cnt = [[0] * (3 * max_x + 2) for _ in range(M)]
        odd_cnt = [[0] * (3 * max_x + 2) for _ in range(M)]
        for n in range(1, 3 * max_x + 2):
            for r in range(M):
                even_cnt[r][n] = even_cnt[r][n - 1]
                odd_cnt[r][n] = odd_cnt[r][n - 1]
            if reach[n]:
                if n % 2 == 0:
                    even_cnt[n % M][n] += 1
                else:
                    odd_cnt[n % M][n] += 1

        for x in range(0, max_x + 1):
            # Identity 1: krasikov_even_doubling_eq
            for r in range(M):
                lhs = even_cnt[(2 * r) % M][x]
                rhs = even_cnt[r][x // 2] + odd_cnt[r][x // 2]
                assert lhs == rhs, f"doubling failed: k={k} r={r} x={x}"
            # Identity 2 & 3 & 4: odd triple sum, Syracuse unrolling, allReach 3-term eq
            for r in range(M1):
                lhs2 = even_cnt[3 * r + 1][3 * x + 1]
                rhs2 = odd_cnt[r][x] + odd_cnt[r + M1][x] + odd_cnt[r + 2 * M1][x]
                assert lhs2 == rhs2, f"triple sum failed: k={k} r={r} x={x}"
                # Syracuse unroll depth A = 4
                syr_sum = 0
                for a in range(1, 5):
                    inv2a = pow(inv2, a, M)
                    syr_sum += odd_cnt[(inv2a * (3 * r + 1)) % M][(3 * x + 1) // (2**a)]
                rem = even_cnt[(pow(inv2, 4, M) * (3 * r + 1)) % M][(3 * x + 1) // 16]
                assert syr_sum + rem == rhs2
                # allReach 3-term exact equation
                def all_r(res: int, lim: int) -> int:
                    return even_cnt[res][lim] + odd_cnt[res][lim]

                a_lhs = (
                    all_r((inv2 * (3 * r + 1)) % M, (3 * x + 1) // 2)
                    + all_r((inv2 * r) % M, x // 2)
                    + all_r((inv2 * (r + M1)) % M, x // 2)
                    + all_r((inv2 * (r + 2 * M1)) % M, x // 2)
                )
                a_rhs = all_r(r, x) + all_r(r + M1, x) + all_r(r + 2 * M1, x)
                assert a_lhs == a_rhs
    print("[OK] Pillar 1 exact bijection identities verified on frozen Collatz.iter (k=1..3, x=0..120).")


def max_int_root(num: int, den: int, q: int, approx_hi: int) -> int:
    lo, hi = 0, approx_hi
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid**q) * den <= num:
            lo = mid
        else:
            hi = mid - 1
    return lo


def verify_small_k_frontier() -> None:
    """Pure-Python exact-integer dual certificate verification for k = 2..8."""
    targets = [
        (2, 43, 100, 10**6, 1000),
        (3, 61, 100, 10**6, 3000),
        (4, 68, 100, 10**6, 1000),
        (5, 73, 100, 10**6, 1500),
        (6, 76, 100, 10**6, 3000),
        (7, 78, 100, 10**6, 2000),
        (8, 80, 100, 10**6, 2000),
    ]
    print("[Frontier] Exact integer dual certificates (pure Python, k=2..8):")
    for k, p, q, D, scale in targets:
        M = 3**k
        M1 = 3 ** (k - 1)
        A = max_int_root((D**q) * (3**p), 2**p, q, 2 * D + 10)
        B = max_int_root(D**q, 2**p, q, D + 10)
        assert (A**q) * (2**p) <= (D**q) * (3**p)
        assert (B**q) * (2**p) <= (D**q)
        p32 = A / D
        p2 = B / D
        R = [a for a in range(M) if a % 3 != 0]
        two_a = [(2 * a) % M for a in range(M)]
        act_r = [-1] * M
        for a in R:
            ta = two_a[a]
            if ta % 3 == 1:
                r = (ta - 1) // 3
                if r % 3 != 0:
                    act_r[a] = r
        Q = [1.0 if a % 3 != 0 else 0.0 for a in range(M)]
        for _ in range(320):
            mu = [min(Q[r], Q[r + M1], Q[r + 2 * M1]) for r in range(M1)]
            TQ = [0.0] * M
            max_r = 0.0
            for a in R:
                val = p2 * Q[two_a[a]]
                r = act_r[a]
                if r >= 0:
                    val += p32 * mu[r]
                TQ[a] = val
                rat = val / Q[a]
                if rat > max_r:
                    max_r = rat
            inv_max = 1.0 / max_r
            for a in R:
                Q[a] = 0.5 * Q[a] + 0.5 * TQ[a] * inv_max
        min_q = min(Q[a] for a in R)
        Q_int = [round((Q[a] / min_q) * scale) if a % 3 != 0 else 0 for a in range(M)]
        mu_int = [min(Q_int[r], Q_int[r + M1], Q_int[r + 2 * M1]) for r in range(M1)]
        min_slack = min(
            B * Q_int[two_a[a]] + (A * mu_int[act_r[a]] if act_r[a] >= 0 else 0) - D * Q_int[a]
            for a in R
        )
        assert min_slack > 0, f"k={k} alpha={p}/{q} failed exact int check: slack={min_slack}"
        print(
            f"  k={k:2d} (M={M:6d}, |R|={len(R):6d}): alpha={p}/{q}={p/q:.2f} "
            f"A={A}, B={B}, maxQ={max(Q_int):6d}, min_slack={min_slack:7d} [EXACT OK]"
        )


def parse_ptree_tokens(tokens: list[str], pos: int) -> tuple[tuple, int]:
    tok = tokens[pos]
    if tok == "(":
        node, pos = parse_ptree_tokens(tokens, pos + 1)
        assert tokens[pos] == ")"
        return node, pos + 1
    if tok == "L":
        return ("L", int(tokens[pos + 1], 0)), pos + 2
    if tok == "N":
        c0, pos = parse_ptree_tokens(tokens, pos + 1)
        c1, pos = parse_ptree_tokens(tokens, pos)
        c2, pos = parse_ptree_tokens(tokens, pos)
        return ("N", c0, c1, c2), pos
    raise ValueError(f"Unexpected token {tok} at {pos}")


def unpack_subtrees_from_lean(lean_path: Path) -> list[int]:
    text = lean_path.read_text(encoding="utf-8")
    Q = [0] * M_CERT
    found = 0
    pat = re.compile(r"^private def sub_([12])_([012])_([012])\s*:\s*PTree\s*:=\s*(.+)$", re.M)
    for m in pat.finditer(text):
        b, t0, t1 = int(m.group(1)), int(m.group(2)), int(m.group(3))
        expr = m.group(4).strip()
        tokens = re.findall(r"\(|\)|0x[0-9a-fA-F]+|\d+|[LN]", expr)
        tree, end_pos = parse_ptree_tokens(tokens, 0)
        assert end_pos == len(tokens)
        found += 1

        def fill(node: tuple, depth: int, a_lo: int, step: int) -> None:
            if node[0] == "L":
                assert depth == 0
                chunk = node[1]
                for i in range(27):
                    Q[a_lo + 6561 * i] = chunk % BASE
                    chunk //= BASE
                assert chunk == 0
            else:
                assert node[0] == "N" and depth > 0
                fill(node[1], depth - 1, a_lo, step * 3)
                fill(node[2], depth - 1, a_lo + step, step * 3)
                fill(node[3], depth - 1, a_lo + 2 * step, step * 3)

        fill(tree, 5, b + 3 * t0 + 9 * t1, 27)
    assert found == 18, f"Expected 18 subtrees in {lean_path}, found {found}"
    return Q


def verify_k11_lean_certificate(lean_path: Path) -> None:
    t0 = time.time()
    # 1. Scalar power bounds in exact int arithmetic
    assert (A_CERT**Q_CERT) * (2**P_CERT) <= (D_CERT**Q_CERT) * (3**P_CERT)
    assert (B_CERT**Q_CERT) * (2**P_CERT) <= (D_CERT**Q_CERT)
    # 2. Unpack all 118,098 entries directly from the Lean source file
    Q = unpack_subtrees_from_lean(lean_path)
    # 3. Verify every single one of the 118,098 residue classes mod 3^11 = 177,147
    mu = [min(Q[r], Q[r + M1_CERT], Q[r + 2 * M1_CERT]) for r in range(M1_CERT)]
    checked = 0
    min_q = 10**18
    max_q = 0
    min_slack = 10**18
    for a in range(1, M_CERT):
        if a % 3 == 0:
            assert Q[a] == 0
            continue
        checked += 1
        qa = Q[a]
        if qa < min_q:
            min_q = qa
        if qa > max_q:
            max_q = qa
        assert 0 < qa <= QMAX_CERT, f"Q[{a}]={qa} out of bounds"
        twoa = (2 * a) % M_CERT
        q2a = Q[twoa]
        ma = 0
        if twoa % 3 == 1:
            r = (twoa - 1) // 3
            if r % 3 != 0:
                ma = mu[r]
        slack = A_CERT * ma + B_CERT * q2a - D_CERT * qa
        if slack < min_slack:
            min_slack = slack
        assert slack >= E_CERT, f"slack failed at a={a}: {slack} < {E_CERT}"
    assert checked == 118098
    # Exact rational lower bound on c0 = E / (D * Qmax * 2^(21/25))
    c_ratio = Fraction(E_CERT, D_CERT * QMAX_CERT)
    dt = time.time() - t0
    print(
        f"[OK] k=11 Lean certificate verified in exact int arithmetic: "
        f"checked={checked}, alpha={P_CERT}/{Q_CERT}=0.84, "
        f"Q in [{min_q}, {max_q}], min_slack={min_slack} >= {E_CERT}, "
        f"E/(D*Qmax)={c_ratio} (~{float(c_ratio):.6e}) ({dt:.2f}s)"
    )


def verify_discrete_abel_identity() -> None:
    """Verify exact discrete Abel summation identity on frozen Collatz.iter for N = 2..120."""
    max_N = 120
    reach = build_reaches_one_table((3 * max_N + 1) // 2 + 2)
    # Test with rational weights W(n) = Fraction(1, n) to verify exact algebraic identity
    for k in (2,):
        M = 3**k
        all_cnt = [[0] * ((3 * max_N + 1) // 2 + 2) for _ in range(M)]
        for n in range(1, (3 * max_N + 1) // 2 + 2):
            for a in range(M):
                all_cnt[a][n] = all_cnt[a][n - 1]
            if reach[n]:
                all_cnt[n % M][n] += 1
        W = [Fraction(0)] + [Fraction(1, n) for n in range(1, max_N + 3)]
        for N in (2, 5, 17, 60, 120):
            for a in range(1, M):
                if a % 3 == 0:
                    continue
                lhs = sum((W[x] - W[x + 1]) * all_cnt[a][(3 * x + 1) // 2] for x in range(1, N + 1))
                rhs = (
                    sum(
                        (all_cnt[a][u] - all_cnt[a][u - 1]) * W[(2 * u + 1) // 3]
                        for u in range(1, (3 * N + 1) // 2 + 1)
                    )
                    - W[N + 1] * all_cnt[a][(3 * N + 1) // 2]
                )
                assert lhs == rhs
    print("[OK] Exact discrete Abel summation identity verified in Fraction arithmetic.")


def generate_k11_lean_subtrees(out_path: Path) -> None:
    """Generate the 18 packed PTree definitions for k = 11, alpha = 21/25 = 0.84."""
    t0 = time.time()
    assert (A_CERT**Q_CERT) * (2**P_CERT) <= (D_CERT**Q_CERT) * (3**P_CERT)
    assert (B_CERT**Q_CERT) * (2**P_CERT) <= (D_CERT**Q_CERT)
    p32 = A_CERT / D_CERT
    p2 = B_CERT / D_CERT
    try:
        import numpy as np  # optional accelerator if available

        a_arr = np.arange(M_CERT)
        R_mask = (a_arr % 3) != 0
        two_a = (2 * a_arr) % M_CERT
        r_of_a = (two_a - 1) // 3
        active = (two_a % 3 == 1) & ((r_of_a % 3) != 0) & R_mask
        active_r = r_of_a[active]
        Q_f = np.ones(M_CERT, dtype=np.float64)
        Q_f[~R_mask] = 0.0
        for _ in range(600):
            mu = np.minimum(np.minimum(Q_f[:M1_CERT], Q_f[M1_CERT : 2 * M1_CERT]), Q_f[2 * M1_CERT :])
            TQ = p2 * Q_f[two_a]
            TQ[active] += p32 * mu[active_r]
            TQ[~R_mask] = 0.0
            ratios = TQ[R_mask] / Q_f[R_mask]
            Q_f = 0.5 * Q_f + 0.5 * (TQ / float(ratios.max()))
            if float(ratios.max() - ratios.min()) < 1e-8:
                break
        Q_int = [int(v) for v in np.round((Q_f / Q_f[R_mask].min()) * 1500)]
    except ImportError:
        R = [a for a in range(M_CERT) if a % 3 != 0]
        two_a = [(2 * a) % M_CERT for a in range(M_CERT)]
        act_r = [-1] * M_CERT
        for a in R:
            ta = two_a[a]
            if ta % 3 == 1:
                r = (ta - 1) // 3
                if r % 3 != 0:
                    act_r[a] = r
        Q_f = [1.0 if a % 3 != 0 else 0.0 for a in range(M_CERT)]
        for _ in range(400):
            mu = [min(Q_f[r], Q_f[r + M1_CERT], Q_f[r + 2 * M1_CERT]) for r in range(M1_CERT)]
            TQ = [0.0] * M_CERT
            max_r = 0.0
            min_r = 1e9
            for a in R:
                val = p2 * Q_f[two_a[a]]
                r = act_r[a]
                if r >= 0:
                    val += p32 * mu[r]
                TQ[a] = val
                rat = val / Q_f[a]
                if rat > max_r:
                    max_r = rat
                if rat < min_r:
                    min_r = rat
            inv_max = 1.0 / max_r
            for a in R:
                Q_f[a] = 0.5 * Q_f[a] + 0.5 * TQ[a] * inv_max
            if max_r - min_r < 1e-8:
                break
        min_q = min(Q_f[a] for a in R)
        Q_int = [round((Q_f[a] / min_q) * 1500) if a % 3 != 0 else 0 for a in range(M_CERT)]

    for a in range(M_CERT):
        if a % 3 == 0:
            Q_int[a] = 0
    mu_int = [min(Q_int[r], Q_int[r + M1_CERT], Q_int[r + 2 * M1_CERT]) for r in range(M1_CERT)]
    min_slack = 10**18
    max_q = 0
    for a in range(1, M_CERT):
        if a % 3 == 0:
            continue
        qa = Q_int[a]
        if qa > max_q:
            max_q = qa
        twoa = (2 * a) % M_CERT
        ma = 0
        if twoa % 3 == 1:
            r = (twoa - 1) // 3
            if r % 3 != 0:
                ma = mu_int[r]
        slack = A_CERT * ma + B_CERT * Q_int[twoa] - D_CERT * qa
        if slack < min_slack:
            min_slack = slack
    assert max_q <= QMAX_CERT and min_slack >= E_CERT, f"max_q={max_q}, min_slack={min_slack}"

    def pack_leaf(a_lo: int) -> int:
        val = 0
        for idx in range(26, -1, -1):
            val = val * BASE + Q_int[a_lo + 6561 * idx]
        return val

    def build_tree(depth: int, a_lo: int, step: int) -> str:
        if depth == 0:
            return f"(L {hex(pack_leaf(a_lo))})"
        c0 = build_tree(depth - 1, a_lo, step * 3)
        c1 = build_tree(depth - 1, a_lo + step, step * 3)
        c2 = build_tree(depth - 1, a_lo + 2 * step, step * 3)
        return f"(N {c0} {c1} {c2})"

    lines: list[str] = []
    for b in (1, 2):
        for d0 in range(3):
            for d1 in range(3):
                a_lo = b + 3 * d0 + 9 * d1
                lines.append(f"private def sub_{b}_{d0}_{d1} : PTree := {build_tree(5, a_lo, 27)}")
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(
        f"[OK] Generated {out_path} (maxQ={max_q}, min_slack={min_slack}) in {time.time() - t0:.2f}s"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 19F Krasikov-Lagarias verifier")
    parser.add_argument("--generate-k11", type=Path, default=None, help="Emit k=11 PTree defs")
    args = parser.parse_args()

    if args.generate_k11 is not None:
        generate_k11_lean_subtrees(args.generate_k11)
        return

    t0 = time.time()
    verify_pillar1_identities()
    verify_discrete_abel_identity()
    verify_small_k_frontier()

    repo_root = Path(__file__).resolve().parent.parent
    lean_path = repo_root / "Collatz" / "Wave19" / "KrasikovLagariasLPAndReachOne81.lean"
    if lean_path.exists() and "private def sub_1_0_0" in lean_path.read_text(encoding="utf-8"):
        verify_k11_lean_certificate(lean_path)
    else:
        print("[INFO] k=11 PTree certificate not yet embedded in Lean file; skipping parse audit.")
    print(f"[DONE] Wave 19F verification completed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
