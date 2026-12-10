#!/usr/bin/env python3
"""Wave 16A: the corridor of the minimal valley of a 72-circuit cycle.

Wave 14A pinned a nontrivial closed path with at most 72 circuits to the exponent pair
(K, S) = (397573379, 630138897) and proved its valley profile: at most 1, 2, 3, 4, 5, 6, 10
valleys lie below 2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84, and one valley lies below 2^35.
The minimal valley n therefore lies in [4563410944, 2^35), and the valleys following n are
determined by n, are at least n, and respect the caps.  This script measures both prongs of
the remaining gap in exact integer arithmetic and maintains the kernel certificate of
`Collatz/Wave16/SeventyTwoUnconditional.lean`.

  python3 scripts/wave16_16a.py                  measurements, self-test, sync check
  python3 scripts/wave16_16a.py --emit-lean      print the generated certificate block
  python3 scripts/wave16_16a.py --update-lean    rewrite the block inside the Lean file
  python3 scripts/wave16_16a.py --emit-shards DIR
        write import-free Lean files whose kernel checks cover the residual window
        [NEW_FLOOR, 2^35) with the same checker definitions (out-of-tree verification)

The fast exact mirror of the Lean checker is `scripts/wave16_16a.c` (compiled on the fly
with the system C compiler); a slow pure-Python mirror cross-checks it on sample classes.
Everything is exact integer or rational arithmetic; memory stays far below 1 GiB.
"""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "Collatz" / "Wave16" / "SeventyTwoUnconditional.lean"
C_FILE = ROOT / "scripts" / "wave16_16a.c"

RAW_FLOOR = 4563410944  # Wave 9A kernel raw floor
CEILING = 2**35  # Wave 14A: one valley lies below 2^35
NEW_FLOOR = 5000000000  # corridor floor certified inside the Lean file
LEAF_BUDGET = 6000  # cost units per kernel leaf (class nodes + solo steps / 2)
SHARD_LEAF_BUDGET = 8000
SHARD_FILE_BUDGET = 400000

BEGIN = "-- BEGIN GENERATED CERTIFICATE (scripts/wave16_16a.py --update-lean)"
END = "-- END GENERATED CERTIFICATE"

THRESHOLD_BITS = (34, 35, 36, 38, 42, 49, 84)
CAPS = (1, 2, 3, 4, 5, 6, 10)
MASKS = (1, 3, 7, 15, 31, 63, 1023)
FUEL = 200
SOLO_FUEL = 600


# --------------------------------------------------------------------------------------
# Pure-Python mirror of `Collatz.Wave16A.scan` (same order of evaluation as the Lean file)
# --------------------------------------------------------------------------------------


def band_mask(w: int) -> int:
    for bits, mask in zip(THRESHOLD_BITS, MASKS):
        if w < (1 << bits):
            return mask
    return 0


def z_of(r: int) -> int:
    for bit, bits in ((1, None), (2, 34), (4, 35), (8, 36), (16, 38), (32, 42)):
        if r & bit:
            return 0 if bits is None else 1 << bits
    return (1 << 49) if r & 960 else (1 << 84)


def take(r: int, mask: int) -> int:
    return r - (1 << ((r & mask).bit_length() - 1))


class Stats:
    def __init__(self) -> None:
        self.nodes = 0
        self.solo_steps = 0


def solo(a: int, b: int, prev: bool, r: int, z: int, st: Stats) -> bool:
    for _ in range(SOLO_FUEL):
        st.solo_steps += 1
        if b % 2 == 0:
            b //= 2
            if b < z or b < a:
                return True
            prev = False
            continue
        if not prev:
            mask = band_mask(b)
            if r & mask == 0:
                return mask != 0
            r = take(r, mask)
            z = z_of(r)
        b = (3 * b + 1) // 2
        prev = True
    return False


def step(a: int, m: int, b: int, sh: int, cnt: int, prev: bool, r: int, z: int, fuel: int,
         st: Stats) -> bool:
    if b % 2 == 0:
        b2 = b // 2
        w = b2 + sh * (cnt - 1)
        if w < z:
            return True
        if (b2 < a) if sh <= m else (w < a + m * (cnt - 1)):
            return True
        return node(a, m, b2, sh, cnt, False, r, z, fuel, st)
    if prev:
        return node(a, m, (3 * b + 1) // 2, 3 * sh, cnt, True, r, z, fuel, st)
    mask = band_mask(b + 2 * sh * (cnt - 1))
    if r & mask == 0:
        return mask != 0
    r2 = take(r, mask)
    return node(a, m, (3 * b + 1) // 2, 3 * sh, cnt, True, r2, z_of(r2), fuel, st)


def node(a: int, m: int, b: int, s: int, cnt: int, prev: bool, r: int, z: int, fuel: int,
         st: Stats) -> bool:
    if fuel == 0:
        return False
    st.nodes += 1
    if cnt <= 1:
        return all(solo(a + m * j, b + s * j, prev, r, z, st) for j in reversed(range(cnt)))
    if s % 2 == 1:
        return step(a, 2 * m, b, s, (cnt + 1) // 2, prev, r, z, fuel - 1, st) and step(
            a + m, 2 * m, b + s, s, cnt // 2, prev, r, z, fuel - 1, st
        )
    return step(a, m, b, s // 2, cnt, prev, r, z, fuel - 1, st)


def shard(lo: int, hi: int, modulus: int, c: int, st: Stats) -> bool:
    """`Collatz.Wave16A.shard lo hi modulus c`."""
    if not c + 1 <= modulus:
        return False
    qlo = (lo + (modulus - 1) - c) // modulus
    qhi = (hi + (modulus - 1) - c) // modulus
    a = c + modulus * qlo
    return node(a, modulus, a, modulus, max(0, qhi - qlo), False, 1023, 0, FUEL, st)


# --------------------------------------------------------------------------------------
# The C mirror
# --------------------------------------------------------------------------------------


def build_c(tmp: Path) -> Path | None:
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None:
        return None
    exe = tmp / "wave16_16a"
    subprocess.run([cc, "-O2", "-o", str(exe), str(C_FILE)], check=True)
    return exe


def c_plan(exe: Path, lo: int, hi: int, budget: int) -> list[tuple[int, int, int, int, int]]:
    """Adaptive partition of the odd n in [lo, hi): rows (M, c, cost, class_nodes, solo)."""
    out = subprocess.run(
        [str(exe), "plan", str(lo), str(hi), str(budget)], check=True, capture_output=True,
        text=True,
    ).stdout
    rows = []
    for line in out.splitlines():
        modulus, c, cost, ok, nodes, solo_steps = (int(t) for t in line.split())
        if ok != 1:
            raise SystemExit(f"class {c} mod {modulus} is NOT dead: the corridor is open")
        rows.append((modulus, c, cost, nodes, solo_steps))
    return rows


def c_count(exe: Path, lo: int, hi: int) -> str:
    return subprocess.run(
        [str(exe), "count", str(lo), str(hi), "6"], check=True, capture_output=True, text=True
    ).stdout.strip()


# --------------------------------------------------------------------------------------
# Lean generation
# --------------------------------------------------------------------------------------


def cover_term(leaves: dict[tuple[int, int], int], modulus: int, c: int, depth: int) -> str:
    """Proof term of `ClassEmpty lo hi modulus c` from the leaves."""
    if (modulus, c) in leaves:
        return f"(shard_sound leaf_{leaves[(modulus, c)]})"
    pad = "\n" + "  " * (depth + 2)
    return (
        f"(class_split (M := {modulus}) (c := {c})"
        f"{pad}{cover_term(leaves, 2 * modulus, c, depth + 1)}"
        f"{pad}{cover_term(leaves, 2 * modulus, c + modulus, depth + 1)})"
    )


def lean_block(rows: list[tuple[int, int, int, int, int]]) -> str:
    lines = [BEGIN, ""]
    leaves = {}
    for i, (modulus, c, _cost, _nodes, _solo) in enumerate(rows):
        leaves[(modulus, c)] = i
        lines.append(
            f"private theorem leaf_{i} : shard {RAW_FLOOR} {NEW_FLOOR} {modulus} {c} = true := by"
        )
        lines.append("  decide +kernel")
    lines.append("")
    lines.append(
        f"private theorem floor_cover : ClassEmpty {RAW_FLOOR} {NEW_FLOOR} 2 1 :="
    )
    lines.append("  " + cover_term(leaves, 2, 1, 0).replace("\n", "\n"))
    lines.append("")
    lines.append(END)
    return "\n".join(lines)


def current_block() -> str:
    text = LEAN_FILE.read_text()
    return text[text.index(BEGIN): text.index(END) + len(END)]


def checker_source() -> str:
    """The checker definitions of the Lean file, with core `Nat` only (no imports)."""
    text = LEAN_FILE.read_text()
    block = text[text.index("/-! ## The checker"): text.index("/-! ## Soundness -/")]
    return "namespace Collatz.Wave16A\n\n" + block.replace("ℕ", "Nat")


def emit_shards(exe: Path, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    rows = c_plan(exe, NEW_FLOOR, CEILING, SHARD_LEAF_BUDGET)
    header = checker_source()
    files: list[list[tuple[int, int, int, int, int]]] = [[]]
    load = 0
    for row in rows:
        if load + row[2] > SHARD_FILE_BUDGET and files[-1]:
            files.append([])
            load = 0
        files[-1].append(row)
        load += row[2]
    manifest = []
    for i, chunk in enumerate(files):
        body = [header]
        for j, (modulus, c, cost, _nodes, _solo) in enumerate(chunk):
            body.append(
                f"theorem leaf_{i}_{j} : shard {NEW_FLOOR} {CEILING} {modulus} {c} = true := by"
                " decide +kernel"
            )
            manifest.append(f"{i} {modulus} {c} {cost}")
        body.append("\nend Collatz.Wave16A")
        (out_dir / f"Shard{i:03d}.lean").write_text("\n".join(body) + "\n")
    (out_dir / "MANIFEST.txt").write_text("\n".join(manifest) + "\n")
    total = sum(r[2] for r in rows)
    print(f"wrote {len(files)} shard files, {len(rows)} leaves, total cost {total}")
    print(f"check each one with:  lean {out_dir}/ShardNNN.lean   (no imports needed)")


# --------------------------------------------------------------------------------------
# Measurements
# --------------------------------------------------------------------------------------


def prong_one() -> None:
    """Exact reciprocal-sum bookkeeping for the ceiling (Wave 14A inputs)."""
    unit = Fraction(1, 2**49)
    gap_lo = 59584 * unit  # Wave 14A: the log gap of (K, S) exceeds 59584 / 2^49
    # sorted valleys v3..v10 are at least 2^35, 2^36, 2^38, 2^42, 2^49 (four times);
    # the other 62 are at least 2^84
    tail = (Fraction(1, 2**35) + Fraction(1, 2**36) + Fraction(1, 2**38) + Fraction(1, 2**42)
            + 4 * Fraction(1, 2**49) + 62 * Fraction(1, 2**84))
    need = gap_lo - tail  # 1/v1 + 1/v2 must exceed this
    print("Prong 1 (ceiling), in units of 2^-49:")
    print(f"  log gap lower bound          {float(gap_lo / unit):.2f}")
    print(f"  valleys v3..v72 contribute   <= {float(tail / unit):.6f}")
    print(f"  so 1/v1 + 1/v2 must exceed   {float(need / unit):.6f}")
    both = 2 / need  # v1 = v2 = n >= 2^34
    print(f"  n >= 2^34 forces n < 2/need = {float(both):.1f} = 2^35 * {float(both / 2**35):.6f}")
    below = 2 * Fraction(1, 2**34) / unit
    print(f"  n <  2^34 is not constrained: 1/n + 2^-34 > {float(below):.0f} already")
    print("  => the reciprocal sum alone lowers the ceiling by 0.19% only; the count caps")
    print("     and the determinism of the valleys after n are the stronger constraint.")


def selftest(exe: Path, rows: list[tuple[int, int, int, int, int]]) -> None:
    sample = sorted(rows, key=lambda r: r[2])
    sample = sample[:3] + sample[len(sample) // 2: len(sample) // 2 + 3]
    for modulus, c, _cost, nodes, solo_steps in sample:
        st = Stats()
        ok = shard(RAW_FLOOR, NEW_FLOOR, modulus, c, st)
        if not ok or st.nodes != nodes or st.solo_steps != solo_steps:
            raise SystemExit(f"Python/C mirror mismatch on class {c} mod {modulus}")
    print(f"self-test: Python mirror agrees with the C mirror on {len(sample)} leaves")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--emit-lean", action="store_true")
    ap.add_argument("--update-lean", action="store_true")
    ap.add_argument("--emit-shards", metavar="DIR")
    args = ap.parse_args()

    sys.setrecursionlimit(10000)
    with tempfile.TemporaryDirectory() as tmp:
        exe = build_c(Path(tmp))
        if exe is None:
            raise SystemExit("no C compiler found (cc/gcc/clang)")
        if args.emit_shards:
            emit_shards(exe, Path(args.emit_shards))
            return
        rows = c_plan(exe, RAW_FLOOR, NEW_FLOOR, LEAF_BUDGET)
        block = lean_block(rows)
        if args.emit_lean:
            print(block)
            return
        if args.update_lean:
            text = LEAN_FILE.read_text()
            start, stop = text.index(BEGIN), text.index(END) + len(END)
            LEAN_FILE.write_text(text[:start] + block + text[stop:])
            print(f"wrote {len(rows)} leaves into {LEAN_FILE.relative_to(ROOT)}")
            return

        prong_one()
        print()
        print("Prong 2 (corridor of the minimal valley), exact C mirror of the Lean checker:")
        print("  " + c_count(exe, RAW_FLOOR, NEW_FLOOR))
        print("  " + c_count(exe, NEW_FLOOR, CEILING))
        print("  " + c_count(exe, RAW_FLOOR, CEILING))
        print("  failed_classes=0 means: no odd n in the window survives the corridor.")
        print()
        cost = sum(r[2] for r in rows)
        print(f"in-file certificate [{RAW_FLOOR}, {NEW_FLOOR}): {len(rows)} leaves, cost {cost}, "
              f"largest leaf {max(r[2] for r in rows)}")
        selftest(exe, rows)
        if current_block() == block:
            print("sync: the certificate block of the Lean file matches this script")
        else:
            raise SystemExit("sync: the Lean certificate block is STALE (run --update-lean)")


if __name__ == "__main__":
    main()
