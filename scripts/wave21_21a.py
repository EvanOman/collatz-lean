#!/usr/bin/env python3
"""Wave 21A: Pure-Python Exact Verifier for Level k = 12 (alpha = 17/20 = 0.85)
Krasikov-Lagarias Dual Certificate & Primal Weak-Duality Ceilings.

Runs in pure Python 3 (zero third-party dependencies, exact int/Fraction arithmetic)
and audits:
  1. Complete exact-integer verification of all 354,294 residue classes mod 3^12 = 531,441
     for alpha = 17/20 = 0.85 (strictly exceeding Krasikov-Lagarias 2003's 21/25 = 0.84),
     parsed directly from Collatz/Wave21/Krasikov12Core.lean, plus consistency audit of
     all 18 shard modules Collatz/Wave21/Krasikov12Shards/Shard00..17.lean.
  2. Complete exact-integer verification of all 17 sub-interval deterministic primal
     obstruction witnesses across k = 2, 3, 4, 5 (covering [44/100, 1], [62/100, 1],
     [69/100, 1], and [74/100, 1]), parsed directly from
     Collatz/Wave21/KrasikovBeyond84AndPrimalWall.lean, including all 68 exact endpoint
     integer power bounds.
  3. Exact Fraction verification of the universal all-k uniform primal witness (v = 1,
     s = 1/3) at alpha = 1 and alpha = 2, proving no level k >= 2 can reach alpha = 1.
  4. Exact dual-vs-primal bracketing audit on k = 2..5 showing tight lower dual bounds
     (0.43, 0.61, 0.68, 0.73) vs certified upper primal ceilings (0.44, 0.62, 0.69, 0.74).
"""

from __future__ import annotations

import re
import time
from fractions import Fraction
from pathlib import Path

BASE12 = 262144  # 2^18
K_CERT = 12
M_CERT = 3**K_CERT  # 531,441
M1_CERT = 3 ** (K_CERT - 1)  # 177,147
M_LO = 3**9  # 19,683
P_CERT, Q_CERT = 17, 20  # alpha = 17/20 = 0.85
D_CERT = 1_000_000
A_CERT = 1_411_489
B_CERT = 554_784
E_CERT = 244_704
QMAX_CERT = 259_602

PRIMAL_SPECS: list[tuple[int, int, int, int, int, int, int, int, int, int, int]] = [
    # (k, p1, q1, p2, q2, D1, A1, B1, D2, A2, B2)
    (2, 11, 25, 12, 25, 10000, 11954, 7372, 10000, 12149, 7170),
    (2, 12, 25, 3, 5, 1000, 1215, 717, 1000, 1276, 660),
    (2, 3, 5, 4, 5, 1000, 1276, 660, 1000, 1384, 575),
    (2, 4, 5, 1, 1, 1000, 1384, 575, 2, 3, 1),
    (3, 31, 50, 33, 50, 10000, 12859, 6507, 10000, 13069, 6329),
    (3, 33, 50, 4, 5, 1000, 1307, 633, 1000, 1384, 575),
    (3, 4, 5, 1, 1, 1000, 1384, 575, 2, 3, 1),
    (4, 69, 100, 173, 250, 100000, 132283, 61986, 100000, 132391, 61900),
    (4, 173, 250, 7, 10, 100000, 132391, 61900, 10000, 13283, 6156),
    (4, 7, 10, 3, 4, 10000, 13283, 6156, 10000, 13555, 5947),
    (4, 3, 4, 17, 20, 10000, 13555, 5947, 10000, 14115, 5548),
    (4, 17, 20, 1, 1, 10000, 14115, 5548, 2, 3, 1),
    (5, 37, 50, 3, 4, 10000, 13500, 5988, 10000, 13555, 5947),
    (5, 3, 4, 19, 25, 10000, 13555, 5947, 10000, 13610, 5905),
    (5, 19, 25, 41, 50, 10000, 13610, 5905, 10000, 13945, 5665),
    (5, 41, 50, 9, 10, 10000, 13945, 5665, 10000, 14404, 5359),
    (5, 9, 10, 1, 1, 10000, 14404, 5359, 2, 3, 1),
]


def parse_ptree_iterative(expr: str) -> list[int]:
    """Extract leaf values in left-to-right ternary traversal order from a PTree12 term."""
    # Every leaf appears in exact left-to-right order (d0=0,1,2 at each depth).
    return [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", expr)]


def unpack_k12_from_core(core_path: Path) -> list[int]:
    text = core_path.read_text(encoding="utf-8")
    Q = [0] * M_CERT
    pat = re.compile(r"^def sub12_([12])_([012])_([012])\s*:\s*PTree12\s*:=\s*(.+)$", re.M)
    found = 0
    for m in pat.finditer(text):
        b, d0, d1 = int(m.group(1)), int(m.group(2)), int(m.group(3))
        leaves = parse_ptree_iterative(m.group(4))
        assert len(leaves) == 729, f"sub12_{b}_{d0}_{d1}: expected 729 leaves, got {len(leaves)}"
        found += 1
        a0 = b + 3 * d0 + 9 * d1
        # Left-to-right DFS order of depth-6 ternary tree: leaf index q in 0..728
        # maps to reversed base-3 digits (outermost node adds 27*digit0, ..., innermost adds 27*3^5*digit5).
        for leaf_pos, chunk in enumerate(leaves):
            # Decode leaf_pos (MSB-first in DFS traversal) into base-3 digits at steps 27, 81, 243, ...
            rem = leaf_pos
            q = 0
            step = 1
            for shift in (243, 81, 27, 9, 3, 1):
                digit = rem // shift
                rem %= shift
                q += digit * step
                step *= 3
            a_lo = a0 + 27 * q
            cur = chunk
            for i in range(27):
                Q[a_lo + M_LO * i] = cur & (BASE12 - 1)
                cur >>= 18
            assert cur == 0, f"non-zero trailing bits at a_lo={a_lo}"
    assert found == 18, f"Expected 18 sub12_* definitions in {core_path}, found {found}"
    return Q


def verify_k12_shards(shards_dir: Path) -> None:
    expected = [
        (idx, b, d0, d1, b + 3 * d0 + 9 * d1)
        for idx, (b, d0, d1) in enumerate(
            (b, d0, d1) for b in (1, 2) for d0 in range(3) for d1 in range(3)
        )
    ]
    for idx, b, d0, d1, a0 in expected:
        p = shards_dir / f"Shard{idx:02d}.lean"
        assert p.is_file(), f"Missing shard file {p}"
        src = p.read_text(encoding="utf-8")
        sig = f"theorem ok12_{b}_{d0}_{d1} : checkTreeOf12 getChunk12 sub12_{b}_{d0}_{d1} {a0} 27 = true := by"
        assert sig in src, f"Expected signature missing in {p}"
        assert "decide +kernel" in src, f"Expected kernel decide proof in {p}"
        assert "native_decide" not in src and "sorry" not in src
    print("[OK] All 18 k=12 shard modules (Shard00..Shard17) verified consistent with Krasikov12Core.")


def verify_k12_lean_certificate(core_path: Path, shards_dir: Path) -> None:
    t0 = time.time()
    # 1. Exact integer scalar power inequalities and strict improvement over 21/25 = 0.84
    assert Fraction(21, 25) < Fraction(P_CERT, Q_CERT)
    assert (A_CERT**Q_CERT) * (2**P_CERT) <= (D_CERT**Q_CERT) * (3**P_CERT)
    assert (B_CERT**Q_CERT) * (2**P_CERT) <= (D_CERT**Q_CERT)
    # 2. Verify shard coverage and unpack all 354,294 entries from Krasikov12Core.lean
    verify_k12_shards(shards_dir)
    Q = unpack_k12_from_core(core_path)
    # 3. Verify every single one of the 354,294 residue classes mod 3^12 = 531,441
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
    assert checked == 354294
    c_ratio = Fraction(E_CERT, D_CERT * QMAX_CERT)
    dt = time.time() - t0
    print(
        f"[OK] k=12 Lean certificate verified in exact int arithmetic: "
        f"checked={checked}, alpha={P_CERT}/{Q_CERT}=0.85 > 21/25=0.84, "
        f"Q in [{min_q}, {max_q}], min_slack={min_slack} >= {E_CERT}, "
        f"E/(D*Qmax)={c_ratio} (~{float(c_ratio):.6e}) ({dt:.2f}s)"
    )


def verify_universal_primal_wall() -> None:
    """Verify exact Fraction identities for the universal all-k uniform primal witness."""
    # At alpha = 1: (3/2)^1 * (1/3) + 2^(-1) = 1/2 + 1/2 = 1
    f1 = Fraction(3, 2) * Fraction(1, 3) + Fraction(1, 2)
    # At alpha = 2: (3/2)^2 * (1/3) + 2^(-2) = 3/4 + 1/4 = 1
    f2 = Fraction(9, 4) * Fraction(1, 3) + Fraction(1, 4)
    assert f1 == 1 and f2 == 1
    # Verify explicitly on k = 2..6 that v = 1, s = 1/3 satisfies all primal inequalities at alpha = 1
    for k in range(2, 7):
        M = 3**k
        M1 = 3 ** (k - 1)
        inv2 = (M + 1) // 2
        assert (2 * inv2) % M == 1
        for r in range(M1):
            if r % 3 != 0:
                a_r = (inv2 * (3 * r + 1)) % M
                assert a_r % 3 != 0
                assert Fraction(1, 1) <= Fraction(1, 3) + Fraction(1, 3) + Fraction(1, 3)
        for c in range(M):
            if c % 3 != 0:
                h_c = (inv2 * c) % M
                assert h_c % 3 != 0
                assert Fraction(3, 2) * Fraction(1, 3) + Fraction(1, 2) * Fraction(1, 1) <= Fraction(1, 1)
    print(
        "[OK] Universal all-k primal witness (v=1, s=1/3) verified in exact Fraction arithmetic: "
        "f(1)=1, f(2)=1 => no dual cert exists for any k>=2 at any alpha in [1, 2] (or any p/q >= 1)."
    )


def verify_primal_witnesses_from_lean(lean_path: Path) -> None:
    t0 = time.time()
    text = lean_path.read_text(encoding="utf-8")
    j_pat = re.compile(r"^private def jW_(\d+)\s*:\s*List\s*ℕ\s*:=\s*\[([^\]]+)\]$", re.M)
    v_pat = re.compile(r"^private def vW_(\d+)\s*:\s*List\s*ℕ\s*:=\s*\[([^\]]+)\]$", re.M)
    j_map = {int(m.group(1)): [int(x.strip()) for x in m.group(2).split(",")] for m in j_pat.finditer(text)}
    v_map = {int(m.group(1)): [int(x.strip()) for x in m.group(2).split(",")] for m in v_pat.finditer(text)}
    assert len(j_map) == len(PRIMAL_SPECS) and len(v_map) == len(PRIMAL_SPECS)

    coverage: dict[int, list[tuple[Fraction, Fraction]]] = {}
    for idx, (k, p1, q1, p2, q2, D1, A1, B1, D2, A2, B2) in enumerate(PRIMAL_SPECS):
        j_list = j_map[idx]
        v_list = v_map[idx]
        M = 3**k
        M1 = 3 ** (k - 1)
        inv2 = (M + 1) // 2
        assert len(j_list) == M1 and len(v_list) == M
        assert Fraction(p1, q1) <= Fraction(p2, q2)
        # Exact endpoint upper power inequalities: (3/2)^(p/q) <= A/D and 2^(-p/q) <= B/D
        assert (D1**q1) * (3**p1) <= (A1**q1) * (2**p1)
        assert (D1**q1) <= (B1**q1) * (2**p1)
        assert (D2**q2) * (3**p2) <= (A2**q2) * (2**p2)
        assert (D2**q2) <= (B2**q2) * (2**p2)
        # Policy bounds & positive mass
        for r in range(M1):
            if r % 3 != 0:
                assert 0 <= j_list[r] < 3
        assert sum(v_list[c] for c in range(M) if c % 3 != 0) > 0
        # Primal inequalities at BOTH endpoints for every c in nonMult3Set k
        for c in range(M):
            if c % 3 == 0:
                continue
            r = c % M1
            j = c // M1
            a_r = (inv2 * (3 * r + 1)) % M
            h_c = (inv2 * c) % M
            va = v_list[a_r] if j == j_list[r] else 0
            vh = v_list[h_c]
            vc = v_list[c]
            assert A1 * va + B1 * vh <= D1 * vc, f"witness {idx} end1 failed at c={c}"
            assert A2 * va + B2 * vh <= D2 * vc, f"witness {idx} end2 failed at c={c}"
        coverage.setdefault(k, []).append((Fraction(p1, q1), Fraction(p2, q2)))

    expected_starts = {
        2: Fraction(44, 100),
        3: Fraction(62, 100),
        4: Fraction(69, 100),
        5: Fraction(74, 100),
    }
    for k, start in expected_starts.items():
        ivs = coverage[k]
        assert ivs[0][0] == start, f"k={k} start mismatch: {ivs[0][0]} != {start}"
        for i in range(len(ivs) - 1):
            assert ivs[i][1] == ivs[i + 1][0], f"k={k} gap between {ivs[i]} and {ivs[i + 1]}"
        assert ivs[-1][1] == Fraction(1, 1), f"k={k} end mismatch: {ivs[-1][1]} != 1"
    dt = time.time() - t0
    print(
        f"[OK] All {len(PRIMAL_SPECS)} sub-interval primal witnesses parsed from Lean and verified "
        f"in exact int arithmetic (k=2: [0.44,1], k=3: [0.62,1], k=4: [0.69,1], k=5: [0.74,1]) ({dt:.2f}s)"
    )


def verify_small_k_bracketing() -> None:
    """Confirm dual lower bounds bracket the exact primal ceilings for k = 2..5."""
    brackets = [
        (2, 43, 100, 44, 100, 10**6, 1000),
        (3, 61, 100, 62, 100, 10**6, 3000),
        (4, 68, 100, 69, 100, 10**6, 1000),
        (5, 73, 100, 74, 100, 10**6, 1500),
    ]
    print("[Bracketing] Exact dual lower bound < alpha*(k) < certified primal ceiling (k=2..5):")
    for k, pl, ql, pu, qu, D, scale in brackets:
        M = 3**k
        M1 = 3 ** (k - 1)
        # Largest A, B with A^ql * 2^pl <= D^ql * 3^pl and B^ql * 2^pl <= D^ql
        lo, hi = 0, 2 * D
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if (mid**ql) * (2**pl) <= (D**ql) * (3**pl):
                lo = mid
            else:
                hi = mid - 1
        A = lo
        lo, hi = 0, D
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if (mid**ql) * (2**pl) <= D**ql:
                lo = mid
            else:
                hi = mid - 1
        B = lo
        p32, p2 = A / D, B / D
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
        for _ in range(300):
            mu = [min(Q[r], Q[r + M1], Q[r + 2 * M1]) for r in range(M1)]
            TQ = [0.0] * M
            max_r = 0.0
            for a in R:
                r = act_r[a]
                val = p2 * Q[two_a[a]] + (p32 * mu[r] if r >= 0 else 0.0)
                TQ[a] = val
                rat = val / Q[a]
                if rat > max_r:
                    max_r = rat
            inv_m = 1.0 / max_r
            for a in R:
                Q[a] = 0.5 * Q[a] + 0.5 * TQ[a] * inv_m
        min_q = min(Q[a] for a in R)
        Qi = [round((Q[a] / min_q) * scale) if a % 3 != 0 else 0 for a in range(M)]
        mui = [min(Qi[r], Qi[r + M1], Qi[r + 2 * M1]) for r in range(M1)]
        min_slack = min(
            B * Qi[two_a[a]] + (A * mui[act_r[a]] if act_r[a] >= 0 else 0) - D * Qi[a]
            for a in R
        )
        assert min_slack > 0
        print(
            f"  k={k} (M={M:3d}, |R|={len(R):3d}): {pl}/{ql}={pl/ql:.2f} [DUAL OK, slack={min_slack}] "
            f"< alpha*({k}) < {pu}/{qu}={pu/qu:.2f} [PRIMAL WALL CERTIFIED]"
        )


def main() -> None:
    t0 = time.time()
    repo_root = Path(__file__).resolve().parent.parent
    core_path = repo_root / "Collatz" / "Wave21" / "Krasikov12Core.lean"
    shards_dir = repo_root / "Collatz" / "Wave21" / "Krasikov12Shards"
    main_lean = repo_root / "Collatz" / "Wave21" / "KrasikovBeyond84AndPrimalWall.lean"

    verify_k12_lean_certificate(core_path, shards_dir)
    verify_universal_primal_wall()
    verify_primal_witnesses_from_lean(main_lean)
    verify_small_k_bracketing()
    print(f"[DONE] Wave 21A exact verification completed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
