# Wave 18B — Unconditional In-Repo 73-Circuit Exclusion (`≥ 74` Circuits)

## Verdict

**`m ≤ 73` is now unconditionally excluded inside this repository, kernel-verified by Lean 4 with zero external axioms.**

Every nontrivial positive Collatz cycle has **at least 74 maximal circuits** — six full circuits past the classical Simons–de Weger bound of 68 and one full circuit past Wave 17B's unconditional 72-circuit exclusion.

| Milestone | Unconditional circuit bound | Status |
|---|---|---|
| Simons–de Weger (2005) | `≤ 68` excluded (`≥ 69` circuits) | Classical benchmark |
| Wave 13A (`GlobalCutCouplingAndSignAsymmetry.lean`) | `≤ 71` excluded (`≥ 72` circuits) | Verified in-repo |
| Wave 17B (`SeventyTwoExcluded.lean`) | `≤ 72` excluded (`≥ 73` circuits) | Verified in-repo |
| Wave 18A (`SeventyThreeCorridorAndDensity.lean`) | `m = 73` reduced to `CorridorEmpty73 6250000000 45757000000` | Conditional on residual window |
| **Wave 18B (`SeventyThreeExcluded.lean`)** | **`≤ 73` excluded (`≥ 74` circuits)** | **Unconditional, kernel-verified in-repo** |

## Packaging Architecture

Wave 18B executes Wave 18A's exact compressed `m = 73` packaging blueprint following Wave 17B's import-free shard architecture, without duplicating mathematics or modifying any existing verified file:

1. **`Collatz/Wave18/SeventyThreeCore.lean`** (216 lines, **zero imports**):
   - Extracts the pure core `Nat`/`Bool` compressed 11-slot corridor checker (`bandMask73`, `zOf73`, `take73`, `solo73`, `soloMod3`, `soloAll73`, `invPow2Fast`, `guessT`, `jumpExec`, `jumpCheck`, `tryJumpP`, `node73`, `scan73`, `shardQ73`, `shard73`, and helpers) verbatim from `Collatz/Wave18/SeventyThreeCorridorAndDensity.lean`.
   - Compiles in **318 ms** module build (`2.11 s` wall), **830,360 kB (0.792 GiB)** peak RSS, zero warnings.
2. **`Collatz/Wave18/SeventyThreeShards/Shard000.lean` .. `Shard148.lean`** (**149 shard modules**, generated deterministically by `scripts/wave18_18b_shards.py` from `scripts/wave18_18a.c`'s adaptive odd-residue planner):
   - Each module imports **only** `Collatz.Wave18.SeventyThreeCore` (zero Mathlib imports, zero duplicated definitions).
   - Together they kernel-verify all **13,572 leaves** (`leaf_0` .. `leaf_13571`, total compressed checker cost `58,986,710`, worst leaf cost `7,999`, exact odd-residue density `1/2`, zero failures) of the adaptive odd-residue partition of `[6250000000, 45757000000)` using `by decide +kernel`.
3. **`Collatz/Wave18/SeventyThreeExcluded.lean`** (assembly module, 27,851 lines):
   - Imports `Collatz.Wave18.SeventyThreeCorridorAndDensity` and all 149 shard modules `Collatz.Wave18.SeventyThreeShards.Shard000 .. Shard148`.
   - Proves the structural equality bridge `core_shard73_eq : Collatz.Wave18.SeventyThreeCore.shard73 lo hi M c = Collatz.Wave18.SeventyThreeCorridorAndDensity.shard73 lo hi M c` without unfolding the fuel bounds `200`/`600`, yielding `core_shard73_sound`.
   - Reassembles all 13,572 leaves via hierarchical `class73_split` helper theorems (outlining subtrees of `16..128` leaves) and `corridor73_of_class` into `corridor73_residual_6250M_to_45757M`.
   - Closes the unconditional exclusion via `seventy_three_of_residual_corridor` and lifts it directly to frozen `Collatz.iter` via `Collatz.Theory.periodic_circuit_decomposition`.

## Public Theorems (`Collatz.Wave18.SeventyThreeExcluded`)

All 5 public theorems are checked by `#print axioms` at EOF and depend strictly on `[propext, Classical.choice, Quot.sound]`:

| Theorem | Statement | Axioms |
|---|---|---|
| `corridor73_residual_6250M_to_45757M` | `CorridorEmpty73 6250000000 45757000000` | `[propext, Classical.choice, Quot.sound]` |
| `seventy_three_circuits_excluded` | `CircuitPath x cs x → cs ≠ [] → cs.length ≤ 73 → x = 1` | `[propext, Classical.choice, Quot.sound]` |
| `min_nontrivial_cycle_circuits_ge_74` | `CircuitPath x cs x → cs ≠ [] → x ≠ 1 → 74 ≤ cs.length` | `[propext, Classical.choice, Quot.sound]` |
| `collatz_no_nontrivial_cycle_le_73_circuits` | `0 < n → 0 < p → Collatz.iter p n = n → (∀ k, Collatz.iter k n ≠ 1) → ∃ i v cs, i < p ∧ v = Collatz.iter i n ∧ (∀ j, v ≤ Collatz.iter j n) ∧ CircuitPath v cs v ∧ circuitTicks cs = p ∧ 74 ≤ cs.length` | `[propext, Classical.choice, Quot.sound]` |
| `collatz_iter_reaches_one_of_le_73_circuits` | `CircuitPath (Collatz.iter i n) cs (Collatz.iter i n) → cs ≠ [] → cs.length ≤ 73 → ∃ k, Collatz.iter k n = 1` | `[propext, Classical.choice, Quot.sound]` |

## Verification & Performance Evidence

All builds were executed inside `systemd-run --user --scope -p MemoryMax=12G` with `LEAN_NUM_THREADS=3` for the 149 shards (built in bounded sequential batches of 12–14 shards after the `Shard000` benchmark).

### Core & 149-Shard Kernel Compilation

| Metric | Measured value |
|---|---|
| `Collatz.Wave18.SeventyThreeCore` build | `0.32 s` module (`2.11 s` wall), `830,360 kB` (`0.792 GiB`) peak RSS, exit 0 |
| Shard modules compiled & verified | **149 of 149** (`Shard000` .. `Shard148`), exit 0, zero warnings |
| Total kernel-verified leaves | **13,572** (`leaf_0` .. `leaf_13571`), cost `58,986,710`, density exactly `1/2` |
| Total wall time across all 149 shards (`LEAN_NUM_THREADS=3`) | **3,019.42 s** (`50.32 min`) |
| Sum of per-shard build times | **8,294.00 s** (mean `55.66 s`; `8,133.22 s` user + `373.96 s` sys = `8,507.18 s` CPU) |
| Fastest / slowest shard | `Shard148`: **16.0 s** / `Shard013`, `Shard014`, `Shard015`: **67.0 s** |
| Max peak RSS across all shard batches | **871,464 kB** (`851.04 MiB` = `0.831 GiB`, under `900 MB`) |

### Assembly Module Verification (`Collatz/Wave18/SeventyThreeExcluded.lean`)

Single-file verification command:

```bash
systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v \
  lake env lean Collatz/Wave18/SeventyThreeExcluded.lean
```

| Check | Result |
|---|---|
| `lake env lean Collatz/Wave18/SeventyThreeExcluded.lean` | Exit 0, zero warnings, **8.49 s** wall (`26.18 s` user + `3.01 s` sys), **7,431,368 kB** (`7.09 GiB`) peak RSS |
| `lake build --no-ansi Collatz.Wave18.SeventyThreeExcluded` | Exit 0, zero warnings, **7.8 s** module build (`13.91 s` total wall), **7,478,624 kB** (`7.13 GiB`) peak RSS |
| `python3 scripts/wave18_18b_shards.py --check` | `sync OK: 149 shards, 13572 leaves, total cost 58986710, density 1/2` |
| `sorry` / `admit` / custom `axiom` / `native_decide` | **0** across all 151 new Lean files |
| `#print axioms` audit (5 public theorems) | All strictly `[propext, Classical.choice, Quot.sound]` |
| `Collatz/Statement.lean`, `Collatz.lean`, `research/LEDGER.md`, `SeventyThreeCorridorAndDensity.lean` | Verified completely untouched |

## Files Owned by Wave 18B

* `Collatz/Wave18/SeventyThreeCore.lean`
* `Collatz/Wave18/SeventyThreeShards/Shard000.lean` .. `Collatz/Wave18/SeventyThreeShards/Shard148.lean`
* `Collatz/Wave18/SeventyThreeExcluded.lean`
* `scripts/wave18_18b_shards.py`
* `research/wave18/18b-seventy-three-excluded.md`
