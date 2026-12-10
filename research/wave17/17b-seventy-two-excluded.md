# Wave 17B — Unconditional In-Repo 72-Circuit Exclusion (`≥ 73` Circuits)

## Verdict

**`m ≤ 72` is now unconditionally excluded inside this repository, kernel-verified by Lean 4 with zero external axioms.**

Every nontrivial positive Collatz cycle has **at least 73 maximal circuits** — five full circuits past the classical Simons–de Weger bound of 68 and one full circuit past Wave 13A's 71.

| Milestone | Unconditional circuit bound | Status |
|---|---|---|
| Simons–de Weger (2005) | `≤ 68` excluded (`≥ 69` circuits) | Classical benchmark |
| Wave 13A (`GlobalCutCouplingAndSignAsymmetry.lean`) | `≤ 71` excluded (`≥ 72` circuits) | Verified in-repo |
| Wave 16A (`SeventyTwoUnconditional.lean`) | `m = 72` reduced to `CorridorEmpty 5000000000 (2 ^ 35)` | Conditional on residual window |
| **Wave 17B (`SeventyTwoExcluded.lean`)** | **`≤ 72` excluded (`≥ 73` circuits)** | **Unconditional, kernel-verified in-repo** |

## Packaging Architecture

Wave 17B executes Wave 16A's exact three-part in-repo packaging blueprint without duplicating mathematics or modifying any existing verified file:

1. **`Collatz/Wave17/SeventyTwoCore.lean`** (~160 lines, **zero imports**):
   - Extracts the pure core `Nat`/`Bool` corridor checker (`bandMask`, `zOf`, `take`, `solo`, `soloAll`, `node`, `scan`, `shardQ`, `shard`, and helpers) verbatim from `Collatz/Wave16/SeventyTwoUnconditional.lean`.
   - Compiles in **2.12 s** wall time, **829,864 kB (0.791 GiB)** peak RSS, zero warnings.
2. **`Collatz/Wave17/SeventyTwoShards/Shard00.lean` .. `Shard54.lean`** (**55 shard modules**, generated deterministically by `scripts/wave17_17b_shards.py`):
   - Each module imports **only** `Collatz.Wave17.SeventyTwoCore` (zero Mathlib imports, zero duplicated definitions).
   - Together they kernel-verify all **5,008 leaves** (`leaf_0` .. `leaf_5007`, total checker cost `21,620,606`, exact odd-residue density `1/2`) of the adaptive odd-residue partition of `[5000000000, 2^35)` using `by decide +kernel`.
3. **`Collatz/Wave17/SeventyTwoExcluded.lean`** (assembly module):
   - Imports `Collatz.Wave16.SeventyTwoUnconditional` and all 55 shard modules `Collatz.Wave17.SeventyTwoShards.Shard00 .. Shard54`.
   - Proves the structural equality bridge `core_shard_eq : Collatz.Wave17.SeventyTwoCore.shard lo hi M c = Collatz.Wave16A.shard lo hi M c` without unfolding the fuel bounds `200`/`600`, yielding `core_shard_sound`.
   - Reassembles all 5,008 leaves via hierarchical `Wave16A.class_split` helper theorems (outlining subtrees of `16..128` leaves so every declaration elaborates rapidly) and `Wave16A.corridor_of_class` into `corridor_residual_5B_to_2_35`.
   - Closes the unconditional exclusion via `Wave16A.seventy_two_of_residual_corridor` and lifts it to `Collatz.iter` via `Collatz.Theory.periodic_circuit_decomposition`.

## Public Theorems (`Collatz.Wave17.SeventyTwoExcluded`)

All 5 public theorems are checked by `#print axioms` at EOF and depend strictly on `[propext, Classical.choice, Quot.sound]`:

| Theorem | Statement | Axioms |
|---|---|---|
| `corridor_residual_5B_to_2_35` | `Collatz.Wave16A.CorridorEmpty 5000000000 (2 ^ 35)` | `[propext, Classical.choice, Quot.sound]` |
| `seventy_two_circuits_excluded` | `CircuitPath x cs x → cs ≠ [] → cs.length ≤ 72 → x = 1` | `[propext, Classical.choice, Quot.sound]` |
| `min_nontrivial_cycle_circuits_ge_73` | `CircuitPath x cs x → cs ≠ [] → x ≠ 1 → 73 ≤ cs.length` | `[propext, Classical.choice, Quot.sound]` |
| `collatz_no_nontrivial_cycle_le_72_circuits` | `0 < n → 0 < p → Collatz.iter p n = n → (∀ k, Collatz.iter k n ≠ 1) → ∃ i v cs, i < p ∧ v = Collatz.iter i n ∧ (∀ j, v ≤ Collatz.iter j n) ∧ CircuitPath v cs v ∧ circuitTicks cs = p ∧ 73 ≤ cs.length` | `[propext, Classical.choice, Quot.sound]` |
| `collatz_iter_reaches_one_of_le_72_circuits` | `CircuitPath (Collatz.iter i n) cs (Collatz.iter i n) → cs ≠ [] → cs.length ≤ 72 → ∃ k, Collatz.iter k n = 1` | `[propext, Classical.choice, Quot.sound]` |

## Verification & Performance Evidence

All builds were executed inside `systemd-run --user --scope -p MemoryMax=12G` with `LEAN_NUM_THREADS=3` for the 55 shards (in batches of 3 shards).

### Core & 55-Shard Kernel Compilation

| Metric | Measured value |
|---|---|
| `Collatz.Wave17.SeventyTwoCore` build | `2.12 s` wall, `829,864 kB` (`0.791 GiB`) peak RSS, exit 0 |
| Shard modules compiled & verified | **55 of 55** (`Shard00` .. `Shard54`), exit 0, zero warnings |
| Total kernel-verified leaves | **5,008** (`leaf_0` .. `leaf_5007`), density exactly `1/2` |
| Total wall time across all 55 shards (3-shard batches) | **824.32 s** (`13.74 min`) |
| Sum of per-shard build times | **2,211.21 s** (`2,205.83 s` user + `107.19 s` sys = `2,313.02 s` CPU) |
| Fastest / slowest shard | `Shard54`: **16.0 s** / `Shard03` & `Shard04`: **44.0 s** |
| Max peak RSS across all shard batches | **845,360 kB** (`825.5 MiB` = `0.806 GiB`, well under `900 MB`) |

### Assembly Module Verification (`Collatz/Wave17/SeventyTwoExcluded.lean`)

Single-file verification command:

```bash
systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v \
  lake env lean Collatz/Wave17/SeventyTwoExcluded.lean
```

| Check | Result |
|---|---|
| `lake env lean Collatz/Wave17/SeventyTwoExcluded.lean` | Exit 0, zero warnings, **6.99 s** wall (`12.13 s` user + `2.73 s` sys), **7,112,204 kB** (`6.78 GiB`) peak RSS |
| `lake build --no-ansi Collatz.Wave17.SeventyTwoExcluded` | Exit 0, zero warnings, **5.6 s** module build (`11.81 s` total wall), **7,133,348 kB** (`6.80 GiB`) peak RSS |
| `python3 scripts/wave17_17b_shards.py --check` | `sync OK: 55 shards, 5008 leaves, total cost 21620606, density 1/2` |
| `sorry` / `admit` / custom `axiom` / `native_decide` | **0** across all 57 new Lean files |
| `#print axioms` audit (5 public theorems) | All strictly `[propext, Classical.choice, Quot.sound]` |
| `Collatz/Statement.lean` SHA-256 | Verified unchanged |

## Files Owned by Wave 17B

* `Collatz/Wave17/SeventyTwoCore.lean`
* `Collatz/Wave17/SeventyTwoShards/Shard00.lean` .. `Collatz/Wave17/SeventyTwoShards/Shard54.lean`
* `Collatz/Wave17/SeventyTwoExcluded.lean`
* `scripts/wave17_17b_shards.py`
* `research/wave17/17b-seventy-two-excluded.md`
