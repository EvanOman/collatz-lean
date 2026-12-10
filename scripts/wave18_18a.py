#!/usr/bin/env python3
"""Wave 18A: Compressed m = 73 corridor verification, Lean certificate generator,
and Pillar 2 density-form cycle obstruction exact checker.

Usage:
  python3 scripts/wave18_18a.py                  run self-test, Pillar 2 checks & C mirror summary
  python3 scripts/wave18_18a.py --emit-lean      print the generated Lean certificate block
  python3 scripts/wave18_18a.py --update-lean    rewrite the certificate block in the Lean module
  python3 scripts/wave18_18a.py --bench          run full C ablation benchmark (<= 2 min)

Pure Python 3 standard library only; exact integer/rational arithmetic; < 15s, < 100 MiB RAM.
"""

from __future__ import annotations

import argparse
import math
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "Collatz" / "Wave18" / "SeventyThreeCorridorAndDensity.lean"
C_FILE = ROOT / "scripts" / "wave18_18a.c"

RAW_FLOOR = 6174023680       # Wave 17D unconditional raw floor
NEW_FLOOR = 6250000000       # Wave 18A raised in-file corridor floor
OLD_CEILING = 2**36          # Wave 17D ceiling (68,719,476,736)
NEW_CEILING = 45757000000    # Wave 18A tightened reciprocal-sum ceiling
LEAF_BUDGET = 6000           # cost units per kernel leaf (nodes + solo_steps / 2)
SHARD_FILE_BUDGET = 400000   # Wave 17B shard budget reference

BEGIN = "-- BEGIN GENERATED CERTIFICATE (scripts/wave18_18a.py --update-lean)"
END = "-- END GENERATED CERTIFICATE"

THRESHOLD_BITS = (34, 35, 36, 38, 42, 49, 84)
MASKS = (3, 7, 15, 31, 63, 127, 2047)
FUEL = 200
SOLO_FUEL = 600
SOLO_MAX = 4


# --------------------------------------------------------------------------------------
# Pure-Python 1-to-1 mirror of `Collatz.Wave18.SeventyThreeCorridorAndDensity.scan73`
# --------------------------------------------------------------------------------------


def band_mask_73(w: int) -> int:
    for bits, mask in zip(THRESHOLD_BITS, MASKS):
        if w < (1 << bits):
            return mask
    return 0


def z_of_73(r: int) -> int:
    if r % 4 != 0:
        return 0
    if r % 8 != 0:
        return 1 << 34
    if r % 16 != 0:
        return 1 << 35
    if r % 32 != 0:
        return 1 << 36
    if r % 64 != 0:
        return 1 << 38
    if r % 128 != 0:
        return 1 << 42
    if r % 2048 != 0:
        return 1 << 49
    return 1 << 84


def take_73(r: int, mask: int) -> int:
    return r - (1 << ((r & mask).bit_length() - 1))


def nat_log2(x: int) -> int:
    return 0 if x <= 1 else x.bit_length() - 1


def inv_pow2_fast(u: int, p2: int, t: int) -> int:
    if t <= 3:
        return u
    inv = u
    for _ in range(3):
        inv = (inv * (p2 + 2 - (u * inv) % p2)) % p2
    return inv


def guess_t(w1: int, z: int) -> int:
    q = (2 * z) // w1
    if q <= 1:
        return 1 if 3 * w1 <= 4 * z else 0
    t = (nat_log2(q) * 17) // 10
    return 28 if t > 28 else t


class Stats:
    def __init__(self) -> None:
        self.nodes = 0
        self.solo_steps = 0
        self.jumps = 0
        self.jump_kills = 0
        self.mod3_kills = 0


def solo73(a: int, b: int, prev: bool, r: int, z: int, st: Stats) -> bool:
    if a % 3 == 0:
        st.mod3_kills += 1
        return True
    for _ in range(SOLO_FUEL):
        st.solo_steps += 1
        if b % 2 == 0:
            b //= 2
            if b < z or b < a:
                return True
            prev = False
            continue
        if not prev:
            mask = band_mask_73(b)
            if r & mask == 0:
                return mask != 0
            r = take_73(r, mask)
            z = z_of_73(r)
        b = (3 * b + 1) // 2
        prev = True
    return False


def step73(a: int, m: int, b: int, sh: int, cnt: int, prev: bool, r: int, z: int,
           fuel: int, st: Stats) -> bool:
    if b % 2 == 0:
        b2 = b // 2
        w = b2 + sh * (cnt - 1)
        if w < z:
            return True
        if (b2 < a) if sh <= m else (w < a + m * (cnt - 1)):
            return True
        return node73(a, m, b2, sh, cnt, False, r, z, fuel, st)
    if prev:
        return node73(a, m, (3 * b + 1) // 2, 3 * sh, cnt, True, r, z, fuel, st)
    w = b + 2 * sh * (cnt - 1)
    mask = band_mask_73(w)
    if r & mask == 0:
        return mask != 0
    r2 = take_73(r, mask)
    z2 = z_of_73(r2)
    w1 = w + 1
    t = guess_t(w1, z2)
    if t > 0 and sh % 2 == 1:
        p2 = 1 << t
        p3 = 3**t
        if p3 * w1 <= 2 * p2 * z2:
            u = (b + 1) // 2
            inv = inv_pow2_fast(sh % p2, p2, t)
            j0 = (p2 - (u * inv) % p2) % p2
            if (u + sh * j0) % p2 == 0:
                st.jumps += 1
                if cnt <= j0:
                    st.jump_kills += 1
                    return True
                p3n = 3 * p3
                b_start = b + 2 * sh * j0
                b_new = ((b_start + 1) // (2 * p2)) * p3n - 1
                cnt_new = (cnt - 1 - j0) // p2 + 1
                return node73(a + m * j0, m * p2, b_new, sh * p3n, cnt_new, True, r2, z2, fuel, st)
    return node73(a, m, (3 * b + 1) // 2, 3 * sh, cnt, True, r2, z2, fuel, st)


def node73(a: int, m: int, b: int, s: int, cnt: int, prev: bool, r: int, z: int,
           fuel: int, st: Stats) -> bool:
    if fuel == 0:
        return False
    st.nodes += 1
    if cnt <= SOLO_MAX:
        return all(solo73(a + m * j, b + s * j, prev, r, z, st) for j in reversed(range(cnt)))
    if s % 2 == 1:
        return step73(a, 2 * m, b, s, (cnt + 1) // 2, prev, r, z, fuel - 1, st) and step73(
            a + m, 2 * m, b + s, s, cnt // 2, prev, r, z, fuel - 1, st
        )
    return step73(a, m, b, s // 2, cnt, prev, r, z, fuel - 1, st)


def shard73(lo: int, hi: int, modulus: int, c: int, st: Stats) -> bool:
    if not c + 1 <= modulus:
        return False
    qlo = (lo + (modulus - 1) - c) // modulus
    qhi = (hi + (modulus - 1) - c) // modulus
    a = c + modulus * qlo
    return node73(a, modulus, a, modulus, max(0, qhi - qlo), False, 2047, 0, FUEL, st)


# --------------------------------------------------------------------------------------
# C mirror wrapper
# --------------------------------------------------------------------------------------


def build_c(tmp: Path) -> Path:
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None:
        raise SystemExit("No C compiler found")
    exe = tmp / "wave18_18a"
    subprocess.run([cc, "-O2", "-o", str(exe), str(C_FILE)], check=True)
    return exe


def c_plan(exe: Path, lo: int, hi: int, budget: int) -> list[tuple[int, int, int, int, int]]:
    out = subprocess.run(
        [str(exe), "plan", str(lo), str(hi), str(budget)],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    rows = []
    for line in out.splitlines():
        modulus, c, cost, ok, nodes, solo_steps = (int(t) for t in line.split())
        if ok != 1:
            raise SystemExit(f"class {c} mod {modulus} is NOT dead!")
        rows.append((modulus, c, cost, nodes, solo_steps))
    return rows


# --------------------------------------------------------------------------------------
# Lean certificate generation
# --------------------------------------------------------------------------------------


def cover_term(leaves: dict[tuple[int, int], int], modulus: int, c: int, depth: int) -> str:
    if (modulus, c) in leaves:
        return f"(shard73_sound leaf_{leaves[(modulus, c)]})"
    pad = "\n" + "  " * (depth + 2)
    return (
        f"(class73_split (M := {modulus}) (c := {c})"
        f"{pad}{cover_term(leaves, 2 * modulus, c, depth + 1)}"
        f"{pad}{cover_term(leaves, 2 * modulus, c + modulus, depth + 1)})"
    )


def lean_block(rows: list[tuple[int, int, int, int, int]]) -> str:
    lines = [BEGIN, ""]
    leaves = {}
    for i, (modulus, c, _cost, _nodes, _solo) in enumerate(rows):
        leaves[(modulus, c)] = i
        lines.append(
            f"private theorem leaf_{i} : shard73 {RAW_FLOOR} {NEW_FLOOR} {modulus} {c} = true := by"
        )
        lines.append("  decide +kernel")
    lines.append("")
    lines.append(f"private theorem floor73_cover : ClassEmpty73 {RAW_FLOOR} {NEW_FLOOR} 2 1 :=")
    lines.append("  " + cover_term(leaves, 2, 1, 0))
    lines.append("")
    lines.append(END)
    return "\n".join(lines)


# --------------------------------------------------------------------------------------
# Exact mathematical verifications for Pillar 1 ceiling & Pillar 2 density laws
# --------------------------------------------------------------------------------------


def verify_pillar1_ceiling() -> None:
    """Verify exact reciprocal-sum ceiling < 45,757,000,000 for m = 73."""
    unit = Fraction(1, 2**49)
    # Exact logGap(630138897, 397573379) > 59584.58 / 2^49
    gap_lo = Fraction(5958458, 100) * unit
    # If all 73 valleys >= M in [2^35, 2^36):
    # <= 4 in [M, 2^36), <= 1 in [2^36, 2^38), <= 1 in [2^38, 2^42),
    # <= 1 in [2^42, 2^49), <= 4 in [2^49, 2^84), 62 >= 2^84
    tail = (
        Fraction(1, 2**36)
        + Fraction(1, 2**38)
        + Fraction(1, 2**42)
        + 4 * Fraction(1, 2**49)
        + 62 * Fraction(1, 2**84)
    )
    need = gap_lo - tail
    exact_ceil = Fraction(4, 1) / need
    rhs_at_new_ceil = Fraction(4, NEW_CEILING) + tail
    assert rhs_at_new_ceil < gap_lo, "NEW_CEILING does not beat logGap!"
    print(
        f"Pillar 1 tight ceiling: exact={float(exact_ceil):.1f}, proved={NEW_CEILING:,} "
        f"(saves {OLD_CEILING - NEW_CEILING:,} = {100*(OLD_CEILING-NEW_CEILING)/(OLD_CEILING-RAW_FLOOR):.2f}% of corridor)"
    )


def verify_pillar2_density() -> None:
    """Verify Pillar 2 9-decimal pinning, defect-balance constants, and 3n+d countermodels."""
    ln2 = math.log(2)
    ln3 = math.log(3)
    log2_3 = ln3 / ln2
    gap_hi = 2.0 / ((7 * RAW_FLOOR - 1) * ln2)
    assert 15849625007 / 10**10 < log2_3
    assert log2_3 + gap_hi < 15849625008 / 10**10
    assert gap_hi < 1e-10

    # Verify nonpos defect bound: 4 * 3^k <= 3 * 2^(k+l) for all k,l in [1..40] with defectZ <= 0
    checked_pairs = 0
    for k in range(1, 41):
        for l in range(1, 41):
            dz = 2 * 3**k - 2**k - 2**(k + l)
            if dz <= 0:
                assert 4 * 3**k <= 3 * 2**(k + l), f"failed at {(k, l)}"
                checked_pairs += 1
            else:
                assert k >= 2, f"pos defect with k=1 at {(k, l)}"
    # Verify rational defect-balance coefficients
    c_neg = math.log(4 / 3) / math.log(3 / 2)
    c_pos = math.log(2) / math.log(3 / 2)
    err_k = 2.0 / ((7 * RAW_FLOOR - 1) * math.log(3 / 2))
    assert c_neg > 70951129 / 10**8
    assert c_pos > 170951129 / 10**8
    assert err_k < 12 / 10**8

    # Verify 3n+d countermodels (Wave 16D Test #2)
    def verify_dpath(d: int, x0: int, word: list[tuple[int, int]]) -> tuple[int, int]:
        x = x0
        for k, l in word:
            assert (x + d) % (2**k) == 0
            a = (x + d) // (2**k)
            assert (3**k * a - d) % (2**l) == 0
            y = (3**k * a - d) // (2**l)
            assert y % 2 == 1
            x = y
        assert x == x0
        return sum(k for k, _ in word), sum(k + l for k, l in word)

    models = [
        (5, 23, [(2, 1), (1, 1)]),
        (13, 319, [(2, 1), (2, 1), (1, 1)]),
        (5, 187, [(6, 1), (3, 1), (2, 1), (1, 2), (1, 1), (4, 4)]),
        (199, 139, [(1, 2), (2, 1), (1, 5), (2, 1)]),
        (439, 149, [(2, 2), (2, 1), (1, 2), (1, 2)]),
        (5063, 13601, [(3, 3), (4, 1), (2, 2), (2, 1), (1, 2), (2, 1)]),
    ]
    for d, x0, w in models:
        k_tot, s_tot = verify_dpath(d, x0, w)
        assert 10**10 * s_tot >= 15849625008 * k_tot, f"3n+{d} unexpectedly passed pinning!"
    print(
        f"Pillar 2 verified: log2(3) in (1.5849625007, 1.5849625008), gap_hi={gap_hi:.3e}, "
        f"{checked_pairs} nonpos-defect pairs checked, {len(models)} 3n+d countermodels verified"
    )


def selftest(rows: list[tuple[int, int, int, int, int]]) -> None:
    sample = sorted(rows, key=lambda r: r[2])
    picks = sample[:4] + sample[len(sample) // 2 : len(sample) // 2 + 4] + sample[-2:]
    for modulus, c, _cost, c_nodes, c_solo in picks:
        st = Stats()
        ok = shard73(RAW_FLOOR, NEW_FLOOR, modulus, c, st)
        if not ok or st.nodes != c_nodes or st.solo_steps != c_solo:
            raise SystemExit(
                f"Python/C mismatch on {c} mod {modulus}: "
                f"py=({ok},{st.nodes},{st.solo_steps}) c=(1,{c_nodes},{c_solo})"
            )
    print(f"Python/C 1-to-1 mirror self-test PASSED on {len(picks)} leaves (exact node & solo match)")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--emit-lean", action="store_true")
    ap.add_argument("--update-lean", action="store_true")
    ap.add_argument("--bench", action="store_true")
    args = ap.parse_args()

    verify_pillar1_ceiling()
    verify_pillar2_density()

    with tempfile.TemporaryDirectory() as td:
        exe = build_c(Path(td))
        if args.bench:
            subprocess.run([str(exe), "bench"], check=True)
            return

        rows = c_plan(exe, RAW_FLOOR, NEW_FLOOR, LEAF_BUDGET)
        selftest(rows)
        total_cost = sum(r[2] for r in rows)
        print(
            f"In-file certificate [{RAW_FLOOR:,}, {NEW_FLOOR:,}): "
            f"{len(rows)} leaves, total cost {total_cost:,}, worst {max(r[2] for r in rows):,}"
        )

        # Quick measure of residual [NEW_FLOOR, NEW_CEILING)
        res = subprocess.run(
            [str(exe), "count", str(NEW_FLOOR), str(NEW_CEILING), "1", "2", "1"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout.strip()
        print("Residual compressed scan:", res)

        block = lean_block(rows)
        if args.emit_lean:
            print(block)
        elif args.update_lean:
            text = LEAN_FILE.read_text(encoding="utf-8")
            i0 = text.index(BEGIN)
            i1 = text.index(END) + len(END)
            LEAN_FILE.write_text(text[:i0] + block + text[i1:], encoding="utf-8")
            print(f"Updated certificate block in {LEAN_FILE.relative_to(ROOT)}")
        elif LEAN_FILE.is_file():
            text = LEAN_FILE.read_text(encoding="utf-8")
            if BEGIN in text and END in text:
                cur = text[text.index(BEGIN) : text.index(END) + len(END)]
                if cur != block:
                    raise SystemExit("Lean certificate block is out of sync! Run --update-lean.")
                print("Lean certificate block sync check: IN SYNC")


if __name__ == "__main__":
    main()
