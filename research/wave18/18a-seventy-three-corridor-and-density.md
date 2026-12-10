# Wave 18A — Compressed `m = 73` Corridor Checker & First Density-Form Cycle Obstructions

## Executive Verdict

Wave 18A delivers two fully verified, axiom-clean positive advances in [`Collatz/Wave18/SeventyThreeCorridorAndDensity.lean`](../../Collatz/Wave18/SeventyThreeCorridorAndDensity.lean) (**23 public theorems**, zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero warnings, **69.45 s** wall time, **7.41 GiB** peak RSS):

1. **Pillar 1 — Compressed `m = 73` Corridor Engine, Tight Ceiling `45.757B` & In-File Raised Floor `6.25B`:**
   - Proves the universal mod-3 valley law (`valley_mod_three_ne_zero`: `v % 3 ≠ 0` for every valley of every closed circuit path) and the mod-12 minimal-valley law (`minimal_valley_mod_twelve`: `n % 12 ∈ {7, 11}` for every minimal valley of every nontrivial cycle).
   - Tightens Wave 17D's `m = 73` minimal-valley ceiling from `2^36 = 68,719,476,736` down to **`45,757,000,000`** (`seventy_three_low_valley_tight`), cutting **`22,962,476,736` (`36.71%`)** off the top of the corridor by pure reciprocal-sum arithmetic before scanning begins.
   - Formalizes and proves sound a compressed 11-slot corridor checker (`scan73`, `shard73`) combining:
     - **O(1) multi-bit valley jumps (`tryJumpP`)** certified by `3^t (w + 1) ≤ 2^(t+1) Z` and exact mod-`2^t` congruence checking (jumping up to `23` bits in one step and bulk-killing classes when `cnt ≤ j0`),
     - **O(1) mod-3 leaf filtering (`soloMod3`)** killing `1/3` of all solo leaves without duplicating the upper 2-adic tree, and
     - **kernel-optimal `SOLO_MAX = 4`**.
   - Compresses the full `m = 73` corridor cost from Wave 17D's **`167,567,433`** (`99,861,999` nodes, `135,410,869` solo steps) down to **`58,766,043`** (`21,196,520` nodes, `75,139,047` solo steps) — a **`2.85×` total cost reduction** and **`4.71×` reduction in class nodes** (with **zero failures** verified by exact `unsigned __int128` C scan).
   - Certifies **`corridor73_floor_certificate`** (`CorridorEmpty73 6174023680 6250000000`, 138 kernel-verified leaves), raising the unconditional in-file 73-circuit valley floor from `6,174,023,680` to **`6,250,000,000`** (`seventy_three_valley_floor_raised`) and reducing unconditional `≥ 74` circuits to the residual window `[6,250,000,000, 45,757,000,000)` (`seventy_three_of_residual_corridor`, `seventy_three_of_residual_scan`: **149** shards at Wave 17B's 400K shard budget vs ~420 naively).

2. **Pillar 2 — First Density-Form Global Cycle Obstructions (All Arbitrary Circuit Words):**
   - Directly answers Wave 16D Acceptance Tests #1 and #2 by proving genuinely **`O(K)` density-form global laws** valid for **ALL arbitrary circuit words** (no flatness, bounded-rise, or bounded-`r`/`q` restriction), anchored to `raw_floor_6174023680` (`X₀ = 6,174,023,680`) and `universal_logGap_two_sevenths_bound` (`2 K / (7 X₀ - 1)`):
     - **9-decimal step-ratio & average-fall pinning** (`cycle_step_ratio_tight_pinning`, `cycle_fall_ratio_tight_pinning`): `15849625007 * K < 10^10 * S < 15849625008 * K` (`log₂ 3 < S/K < log₂ 3 + 10⁻¹⁰`).
     - **Circuit-density cap** (`cycle_circuit_density_upper`): `m / K < 0.5849625008` (average rise `K / m > 1.709511`).
     - **Master defect-balance law** (`cycle_defect_balance_law`, `cycle_pos_defect_rise_density_lower`): `m_neg · log(4/3) + m_pos · log 2 < K_pos · log(3/2) + 2 K / (7 X₀ - 1)`, yielding `70951129 * m_neg + 170951129 * m_pos < 10^8 * K_pos + 12 * K`.
     - **Arbitrary-word generalization of Wave 16D's `0.4146 K` bound** (`cycle_high_rise_density_lower`): over **`41.50374992%`** of all odd steps in EVERY nontrivial cycle must belong to circuits of rise height `k_i ≥ 2`.
     - **High-fall density cap** (`cycle_high_fall_density_upper`): `m + (L₀ - 1) · #{c : c.fall ≥ L₀} < 0.5849625008 · K` for all `L₀ ≥ 2`.
     - **Trivial-vs-high-rise forcing** (`cycle_trivial_vs_high_rise_density`): `m₁ / K ≥ 0.17` forces rises of height `k_i ≥ 3` (`∑ (k_i - 2) > 0`), and `m₁ / K ≥ 0.4151` simultaneously forces `K_pos > 0.2945 K`, `K_{≥ 2} > 0.4150 K`, and `∑ (k_i - 2) > 0.2451 K`.
     - **Flat-word 9-decimal density pinning** (`cycle_flat_exact_densities`): pins both `(2, 1)` and `(1, 1)` densities to 9 decimal places on any flat cycle.
     - **Explicit `d = 1` vs `3n + d` separation** (`cycle_d_specificity_3n_plus_5_and_13`): kernel-checked `DPath 5` (`x = 23`, `S/K = 5/3`, flat with `33.3%` `(1, 1)` circuits) and `DPath 13` (`x = 319`, `S/K = 8/5`) cycles violate the 9-decimal pinning and density bounds verbatim.

---

## Owned Files

- [`Collatz/Wave18/SeventyThreeCorridorAndDensity.lean`](../../Collatz/Wave18/SeventyThreeCorridorAndDensity.lean) — Lean 4 module (2,444 lines, 23 public theorems, targeted imports only).
- [`scripts/wave18_18a.c`](../../scripts/wave18_18a.c) — exact `unsigned __int128` 1-to-1 mirror of `scan73`/`shard73` with overflow guards, ablation benchmark, and adaptive leaf planner.
- [`scripts/wave18_18a.py`](../../scripts/wave18_18a.py) — pure-Python 1-to-1 mirror, Python–C cross-check, Pillar 1/2 exact verifier, and Lean certificate sync tool.
- [`research/wave18/18a-seventy-three-corridor-and-density.md`](18a-seventy-three-corridor-and-density.md) — this report.

---

## Pillar 1 — Compressed `m = 73` Corridor Analysis & Ablation

### Why Naive Root Mod-12 Splitting Fails and Leaf Mod-3 + O(1) Valley Jump Succeeds

Two subtle empirical discoveries from exact C + Lean kernel profiling shaped the final checker:

1. **Mod-3 filter belongs at the leaves, not at the root:** Splitting the search at the root into `n ≡ 7, 11 (mod 12)` creates *two* independent binary 2-adic trees (`7 mod 12` and `11 mod 12`) that both traverse the entire upper 2-adic tree (`depth 0..32`), actually *increasing* total cost (`167.57M → 169.38M`). Filtering `a % 3 == 0` inside `soloMod3` instead preserves a *single* upper 2-adic tree while still eliminating `1/3` of all solo leaves in O(1) (`-14.5M` cost).
2. **94% of all corridor kills are dead-threshold (`Z`) kills:** Once low slots are consumed, `Z` jumps to `2^38, 2^42, 2^49`. On any arrival with `3^t (w + 1) ≤ 2^(t+1) Z`, every surviving member of the class must satisfy `2^(t+1) ∣ b + 2·sh·j + 1`, which has a unique residue `j ≡ j₀ (mod 2^t)` when `sh` is odd. Our certified O(1) jump rule `tryJumpP` verifies `3^t (w + 1) ≤ 2^(t+1) Z` and `(u + sh·j₀) % 2^t = 0` at runtime (so soundness requires zero Newton-inversion verification), bulk-killing the entire class whenever `cnt ≤ j₀` (`3.99M` instant bulk kills across the residual corridor!) or advancing `t + 1` odd steps and thinning `m ↦ m·2^t` in one step (up to `t = 23`).
3. **Bit-step `solo` beats `ctz` circuit-step `solo` inside Lean's actual kernel:** While a `ctz`-based circuit-step `solo` reduces C cost further to `30.66M`, direct `--profile` benchmarking inside Lean's kernel showed that `Nat.xor + Nat.log2 + Nat.shiftRight + Nat.pow 3` adds more WHNF reduction overhead per step than 3 plain `Nat.div`/`Nat.mul` steps (`3.63 s` vs `2.80 s` on `27 mod 2048` over `[35B, 45.757B)`). The Lean checker therefore uses kernel-optimal bit-step `solo` with `SOLO_MAX = 4` and O(1) `tryJumpP` + `soloMod3`.

### Exact C Ablation Benchmark (`scripts/wave18_18a.c bench`)

| Configuration | Window | `ok` | Total Cost (`nodes + solo/2`) | Class Nodes | Solo Steps | Jumps (Bulk Kills) | Mod-3 Kills | Max Depth | C Time |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0. Wave 17D naive baseline | `[6.174B, 2^36)` | 1 | `167,567,433` | `99,861,999` | `135,410,869` | `0 (0)` | `0` | 36 | 3.86 s |
| 1. + Tight ceiling `45.757B` | `[6.174B, 45.757B)` | 1 | `107,730,170` | `64,092,188` | `87,275,964` | `0 (0)` | `0` | 36 | 2.44 s |
| 2. + Leaf mod-3 (`smax = 1`) | `[6.174B, 45.757B)` | 1 | `93,186,185` | `64,092,188` | `58,187,995` | `0 (0)` | `7,380,537` | 36 | 2.36 s |
| 3. + O(1) Valley Jump (`smax = 1`) | `[6.174B, 45.757B)` | 1 | `61,849,621` | `38,701,209` | `46,296,825` | `10,400,181 (8,910,682)` | `4,409,573` | 36 | 1.95 s |
| **4. + `smax = 4` (Wave 18A Lean checker)** | **`[6.174B, 45.757B)`** | **1** | **`58,766,043`** | **`21,196,520`** | **`75,139,047`** | **`5,310,177 (3,991,260)`** | **`7,291,119`** | **34** | **1.58 s** |
| 5. In-file kernel certificate | `[6.174B, 6.25B)` | 1 | `398,242` (138 leaves) | `118,865` | `555,651` | `21,123 (10,116)` | `46,900` | 25 | 0.01 s |
| 6. Residual for Wave 18B | `[6.25B, 45.757B)` | 1 | `58,719,130` | `21,124,400` | `75,189,460` | `5,290,170 (3,973,557)` | `7,293,802` | 34 | 1.60 s |

### Roadmap to Unconditional `≥ 74` Circuits (Wave 18B)

Using the exact adaptive mod-64 partition (`budget = 8,000`, `400K` cost/shard matching Wave 17B's import-free shard architecture):
- **Residual window:** `[6,250,000,000, 45,757,000,000)` (`CorridorEmpty73 6250000000 45757000000`)
- **Leaves:** `13,592` (`worst = 7,999`, `total_cost = 58,986,762`, `fails = 0`)
- **Import-free shards:** **`149` shard modules** (down from ~420 naively — **`2.82×` fewer shards**), each compiling in `< 60 s` and `< 1 GiB` RAM, reassembled via `shard73_sound`, `class73_split`, and `seventy_three_of_residual_corridor` to close `m = 73` unconditionally.

---

## Pillar 2 — First Density-Form Global Cycle Obstructions

| Theorem | Exact Statement (ALL Nontrivial Cycles `CircuitPath x cs x`, `cs ≠ []`, `x ≠ 1`) | Wave 16D Test |
|---|---|---|
| `cycle_step_ratio_tight_pinning` | `15849625007 * K < 10^10 * S < 15849625008 * K` and `log₂ 3 < S/K < log₂ 3 + 10⁻¹⁰` | Tests #1 & #2 |
| `cycle_fall_ratio_tight_pinning` | `5849625007 * K < 10^10 * F < 5849625008 * K` | Test #1 |
| `cycle_circuit_density_upper` | `10^10 * m < 5849625008 * K` (`m / K < 0.5850`, average rise `> 1.7095`) | Test #1 |
| `cycle_defect_balance_law` | `m_neg · log(4/3) + m_pos · log 2 < K_pos · log(3/2) + 2 K / (7 · 6174023680 - 1)` | Test #1 |
| `cycle_pos_defect_rise_density_lower` | `70951129 * m_neg + 170951129 * m_pos < 10^8 * K_pos + 12 * K` | Test #1 |
| `cycle_high_rise_density_lower` | `4150374992 * K < 10^10 * K_{≥ 2}` (`> 41.5037%` odd steps in rises `k_i ≥ 2`, arbitrary words) | Test #1 |
| `cycle_high_fall_density_upper` | `10^10 * (m + (L₀ - 1) * #{c : c.fall ≥ L₀}) < 5849625008 * K` for all `L₀ ≥ 2` | Test #1 |
| `cycle_trivial_vs_high_rise_density` | `m₁ / K ≥ 0.17 ⇒ ∑(k_i - 2) > 0`; `m₁ / K ≥ 0.4151 ⇒ K_pos > 0.2945 K ∧ K_{≥ 2} > 0.4150 K ∧ ∑(k_i - 2) > 0.2451 K` | Test #1 |
| `cycle_flat_exact_densities` | On `FlatWord cs`: `0.4150374992 < b/K < 0.4150374993` and `0.1699250014 < a/K < 0.1699250016` | Test #1 |
| `cycle_d_specificity_3n_plus_5_and_13` | `DPath 5 23 [(2,1),(1,1)] 23` (`S/K = 5/3`, `m₁/K = 1/3`, `riseExcessAboveTwo = 0`) and `DPath 13 319 [(2,1),(2,1),(1,1)] 319` (`S/K = 8/5`) both violate the 9-decimal pinning & density bounds | Test #2 |

---

## Verification Evidence

- **Single-file Lean verification (never `lake build`):**
  ```
  systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v \
    lake env lean Collatz/Wave18/SeventyThreeCorridorAndDensity.lean
  ```
  - Exit status: **0** (zero errors, zero warnings)
  - Elapsed wall time: **69.45 s** (`<= 90 s` cap)
  - Peak RSS: **7,765,216 KiB = 7.41 GiB** (`<= 8 GiB` cap)
  - Imports: `Collatz.Wave17.OddFloor190537AndSeventyThree`, `Collatz.Wave17.MultiSwapCorridorAndEscapeDensity`, `Collatz.Wave16.SeventyTwoUnconditional` (zero monolithic `import Mathlib`)
  - All 23 public theorems have EOF `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`.
- **Python verification (`timeout 30 /usr/bin/time -v python3 scripts/wave18_18a.py`):**
  - Exit status: **0**, wall time **1.96 s**, peak RSS **31.6 MiB**.
  - Pure-Python mirror agrees bit-for-bit (`nodes` and `solo_steps`) with `scripts/wave18_18a.c` on 10 sampled leaves, and the 138-leaf Lean certificate block is confirmed `IN SYNC`.
- **Frozen statement & hygiene:** `Collatz/Statement.lean`, `Collatz.lean`, `research/LEDGER.md`, and all prior verified modules untouched; zero local absolute paths, emails, or internal session identifiers in any owned file.
