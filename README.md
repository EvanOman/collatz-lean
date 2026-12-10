# collatz-lean

**A Lean 4 + Mathlib4 formal research program on the Collatz conjecture: 5,213 kernel-checked public theorems across 107 primary modules (+ 215 zero-import shard files = 322 Lean files).**

> **Epistemic Status: `Collatz.Conjecture` remains OPEN.**
> Nothing in this repository proves or disproves the Collatz conjecture. Every result is classified transparently into kernel-verified Lean theorems, exact-arithmetic computational evidence, formalized proof barriers, and open bottlenecks.

---

## Frozen Canonical Target

All theorems target the unmodified canonical statement in [`Collatz/Statement.lean`](Collatz/Statement.lean) (**SHA-256:** `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`):

```lean
namespace Collatz

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

def Conjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat, iter k n = 1

end Collatz
```

**Trust Policy:** Every public theorem is checked by the Lean `v4.36.0` kernel (`lake build`) with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms** — every EOF `#print axioms` check uses only subsets of the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

---

## Headline Verified Milestones

### 1. Unconditional & Conditional Cycle Exclusions
- **Unconditional 73-circuit exclusion (`≥ 74` maximal circuits, zero external axioms!):** `seventy_three_circuits_excluded`, `min_nontrivial_cycle_circuits_ge_74`, and `collatz_no_nontrivial_cycle_le_73_circuits` ([`Collatz/Wave18/SeventyThreeExcluded.lean`](Collatz/Wave18/SeventyThreeExcluded.lean)) unconditionally exclude every nontrivial positive cycle with `≤ 73` maximal circuits — **6 full circuits past Simons–de Weger (2005, 68 circuits)** completely inside Lean's kernel via Wave 17D's `6,174,023,680` SWAR SIMD floor & unique `m = 73` pinning to `(397,573,379, 630,138,897)` + Wave 18A's compressed jump-rule/mod-3 checker (`< 45.757B` ceiling, floor `6.25B`) + 149 import-free shards (`13,572` `decide +kernel` leaves), extending Wave 17B's unconditional 72-circuit exclusion (`seventy_two_circuits_excluded`, [`Collatz/Wave17/SeventyTwoExcluded.lean`](Collatz/Wave17/SeventyTwoExcluded.lean)).
- **Conditional Bařina `2^71` ceiling `116` & unconditional unbounded floors `87`/`136`:** `hundred_sixteen_of_raw_two_pow_71` excludes `≤ 116` circuits conditional on Bařina's `2^71` verification floor ([`Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean`](Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean)); unconditionally (no convergence hypothesis, all valleys to `∞`), T16/17A's overlapping-window potential excludes `≤ 87` circuits above `2^71` (`t17_one_sided_floor_71`) and `≤ 136` above `2^100` (`t17_one_sided_floor_100`, [`Collatz/Wave17/ThreeCircuitWindowAndSixPert.lean`](Collatz/Wave17/ThreeCircuitWindowAndSixPert.lean)).
- **Raney global-balance multi-perturbation exclusions (`1 ≤ r ≤ 17` unconditional; `1 ≤ r ≤ 43` under Bařina `2^71`!):** Using Raney's cyclic prefix-sum lemma + self-damped global balance `2^S > 3^K`, `raney_all_sign_classes_no_cycle_le_17` unconditionally excludes ALL `2^r` sign classes for every `1 ≤ r ≤ 17` (`262,142` classes, plus arbitrary-position `q ≤ 9` caps `3,184..80`, [`Wave17/OddFloor190537AndSeventyThree.lean`](Collatz/Wave17/OddFloor190537AndSeventyThree.lean)), and under `RawFloor 71` extends to ALL **`1 ≤ r ≤ 43` (`> 17.59 trillion` sign classes!)** (`raney_all_sign_classes_no_cycle_of_barina`, [`Wave18/EscapeDriftAndUniversalMultiSwap.lean`](Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean)).
- **Universal Christoffel cocycle algebra, exponential `t`-swap obstructions, global density laws & `3n + 1` vs. `5n + 1` escape-drift separation:** `christoffel_all_circuit_pairs_le_72000_no_cycle` excludes all distinct two-circuit Christoffel alphabets `≤ 72,000` to `∞`; Wave 17E & 18C prove additive `t`-swap obstructions covering exponential `2^{0.2905 m}` flat families and universal smooth two-circuit alphabets (incl. non-flat `{(3,2),(4,2)}`); Wave 18A & 18C prove 9-decimal `S/K` pinning, `> 41.5037%` high-rise density (`k_i ≥ 2`) on ALL cycles and escaping orbits (`escaping_3n1_high_rise_density_lower`, separated cleanly from `⟨1,1⟩`-only expanding `5n + 1` chains via `five_n_plus_one_escape_drift_separation`), and `max_rise ≥ ⌈190,537 / m⌉` (`m ≤ 73 ⇒ max_rise ≥ 2,611`).

### 2. Standalone Theory Tower ([`Collatz/Theory/`](Collatz/Theory/), 18 modules, 977 public theorems)
- **Cobham's 1969 Theorem from scratch in Lean 4:** `cobham_theorem` & `cobham_theorem_general` for all multiplicatively independent bases `p, k ≥ 2` via Kronecker density, Hansel's syndeticity, and Morse–Hedlund overlap periodicity ([`Collatz/Theory/CobhamTheorem.lean`](Collatz/Theory/CobhamTheorem.lean)), yielding unconditional all-base Collatz automaticity equivalences (`conjecture_iff_kAutomatic_unconditional`).
- **From-scratch unconditional 3-log Baker-type lower bound (threshold collapsed `n = 1740 → 295`):** `three_log_baker_unconditional` (`|m log 2 + log e - k log 3 - log d| ≥ 2^(-(42,000,000 n^8 H^3))`) proved via resultant-based planar zero estimates (`planar_zero_estimate`, `exists_eliminant`) and two-variable Schwarz interpolation determinants ([`Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean`](Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean)), with its first admissible bit length collapsed from `n = 1,740` down to `n = 295` via exponent-one CF windows (`three_log_baker_window_sharp`, [`Collatz/Theory/PrimeCancellationPadeAndPairWall.lean`](Collatz/Theory/PrimeCancellationPadeAndPairWall.lean)).
- **Effective two-log bounds, Padé separation & overlapping-window potential (`2.3759`):** All-height optimal-prefactor `log(4/3)/K^{8.89}` (no PNT), `1/(82 K)` CF window up to `K ≤ 10^{105}`, Weak-PNT `C / K^{8.1}`, Laurent–Mignotte–Nesterenko determinant, two-sided moving-shift Padé `M^{6.8}`, and T16's overlapping-window potential `Φ(h, c)` breaking the `2.3958` pair-factor wall to `2.37591396` ([`EffectiveLinearFormsAndPade.lean`](Collatz/Theory/EffectiveLinearFormsAndPade.lean), [`SymmetricPadeAndThreeVarDet.lean`](Collatz/Theory/SymmetricPadeAndThreeVarDet.lean), [`PrimeCancellationPadeAndPairWall.lean`](Collatz/Theory/PrimeCancellationPadeAndPairWall.lean)).
- **Tao's Theorem 1.3 & Krasikov–Lagarias `0.84` on both `3n+1` and `3n-1`:** Full kernel-verified Terence Tao Theorem 1.3 (`tao_theorem_1_3`, [`Collatz/Wave7/TaoFullTheorem13.lean`](Collatz/Wave7/TaoFullTheorem13.lean)) and Krasikov–Lagarias exponent `21/25 = 0.84` (`krasikov_lagarias_root_explicit`, [`Collatz/Theory/KrasikovLagariasLP.lean`](Collatz/Theory/KrasikovLagariasLP.lean)) — together with the exact mirrored theorems for `3n-1` ([`Collatz/Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)).

### 3. Formalized Barriers & Red-Team Elimination Filter
Every research wave includes an adversarial Red-Team track that formally kills blind or insufficient proof routes inside Lean so future contributors don't rediscover dead ends:
- **`four_property_route_sealed`** ([`Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)): Positivity + modular root irreducibility + Tao's Theorem 1.3 + Krasikov–Lagarias `0.84` all hold simultaneously on `3n - 1` (which has nontrivial cycles `5` and `17`).
- **`no_residue_filter_separates`** ([`Wave12/Wave12RedTeam.lean`](Collatz/Wave12/Wave12RedTeam.lean)) & **`finite_depth_root_tree_blind`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Finite-modulus residue filters and finite-depth backward root-tree invariants cannot separate `3n + 1` from non-coalescing maps.
- **`kAutomatic_iff_trivial_indicator`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Automaticity of `Basin(1)` is exact but circular as a search route — an automaton exists iff it is the trivial positivity indicator.
- **`crt_gap_filter_systematic_failure` & `three_log_height_exponent_wall_large`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Quotient-gap CRT filters are blind on the convergent-close flat-word corridor, and naive 3-log bounds hit height exponent `κ ≥ 405` (vs. `κ < 11.1` needed to beat the pair wall).
- **`fixed_r_blind_to_flat_corridor`, `christoffel_exponentially_sparse` & `overlap_ceiling_below_116`** ([`Wave16/Wave16RedTeam.lean`](Collatz/Wave16/Wave16RedTeam.lean)): Fixed-`r`/`q` exclusions miss linear-density corridors (`q ≥ 0.4146 K`), Christoffel words are one orbit per signature (`≤ m` vs `2^Ω(m)` flat words) with coprimality broken 1 swap away for infinitely many `K`, and pairwise/3-circuit overlap chains at `μ ≥ 5.44` stop strictly below `116` at `2^71` (`t16_three_log_bit_loss_wall` also pins T15/T16 3-log loss `> 2^96` bits).

See [`docs/STATUS.md`](docs/STATUS.md) and [`research/wave16/16d-redteam.md`](research/wave16/16d-redteam.md) for the full module catalog, Elimination Filter table, and open PR roadmap.

---

## Repository Map

```text
collatz-lean/
├── Collatz.lean                 # Root Lake library reaching all 322 Lean files (107 primary + 215 shard files)
├── Collatz/
│   ├── Statement.lean           # Frozen canonical Collatz.Conjecture target
│   ├── Basic.lean               # Base namespace entry
│   ├── Theory/                  # 18 reusable Lean 4 + Mathlib4 theory modules (T1–T16, T14C, L1)
│   ├── Wave1/ .. Wave18/        # 87 primary wave modules + 215 zero-import corridor/SIMD shard files
│   └── Contrib/<Handle>/Wave<k>/# Collision-free namespace for external contributor & agent waves
├── docs/
│   └── STATUS.md                # Full module index, Elimination Filter & Open PR Targets
├── research/
│   ├── README.md                # Guide to research write-ups & epistemic status tags
│   ├── LEDGER.md                # Core chronological wave-by-wave research & proof ledger
│   ├── CONTRIB_LEDGER.md        # Append-only ledger for external Contrib waves (conflict-free)
│   ├── theory/                  # Technical reports for Theory tracks T1–T16 & T14C
│   ├── wave1/ .. wave17/        # Core wave research reports & red-team audits
│   ├── contrib/<handle>/wave<k>/# External contributor wave reports & red-team audits
│   └── literature/              # Audited 2019–2026 literature survey
├── scripts/
│   ├── README.md                # Guide to exact-arithmetic Python/C scripts & CI audit
│   ├── ci_audit.py              # Fast static + axiom verification script (stdlib only)
│   └── *.py, *.c                # Reproducible exact integer/rational verification scripts
├── .github/workflows/           # Lean build + axiom audit CI & lint CI
├── CONTRIBUTING.md              # PR requirements for human contributors
├── AGENTS.md                    # Concise contract for PR-submitting coding agents
└── LICENSE                      # MIT License
```

---

## Quick Start

**Prerequisites:** [`elan`](https://github.com/leanprover/elan) (manages Lean `v4.36.0` automatically from [`lean-toolchain`](lean-toolchain)), Python 3.10+.

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 olean cache (avoids rebuilding Mathlib from source)
lake exe cache get

# 2. Run fast static & hygiene checks (< 2s)
python3 scripts/ci_audit.py --check-links

# 3. Build and kernel-verify all 94 modules (~2 min with prebuilt Mathlib cache)
lake build

# 4. Single-file verification (fast iteration when working on one module)
lake env lean Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean
```

> **Memory note:** Checking a single module that imports Mathlib typically uses 6–9 GiB RSS; a full parallel `lake build` uses up to ~16–18 GiB RSS. On Linux systems with limited RAM, consider wrapping builds in `systemd-run --user --scope -p MemoryMax=18G lake build`.

---

## Contributing (Humans & AI Coding Agents Welcome)

Pull requests that add kernel-checked Lean 4 theorems, close open targets, sharpen existing bounds, or formalize new proof barriers are warmly welcomed from both human mathematicians and autonomous coding agents:

1. **Read the current frontier & killed routes first:** [`docs/STATUS.md`](docs/STATUS.md) lists every module, the complete **Elimination Filter** of dead-end proof mechanisms, and concrete **High-Leverage Open PR Targets**.
2. **Use the collision-free wave workflow (`Collatz/Contrib/`):**
   - Run orthogonal tracks in tension (positive proof, permanent theory, control-map disproof, and mandatory red-team), place modules under `Collatz/Contrib/<Handle>/Wave<k>/`, register imports in [`Collatz.lean`](Collatz.lean), and log a row in [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md). Merged `Contrib` waves are reconciled into core waves, `docs/STATUS.md`, and `research/LEDGER.md` via our Two-Stage Reconciliation Protocol.
   - Humans: [`CONTRIBUTING.md`](CONTRIBUTING.md)
   - Coding agents & multi-agent teams: [`AGENTS.md`](AGENTS.md)
3. **Pass CI before opening a PR:** `python3 scripts/ci_audit.py --check-links` and clean `lake env lean <your_module>` / `lake build` with zero `sorry`, zero warnings, targeted Mathlib imports, and standard-only `#print axioms`.

---

## License & Upstream Attributions

- Repository code and documentation are released under the [MIT License](LICENSE).
- Selected proofs include Apache-2.0 licensed upstream ideas/adaptations with explicit attribution notices preserved in their respective modules and reports (including Trevor Morris's `tao-collatz` in Wave 7B and Justin Alick / Lee Marshall's `collatz-m-cycles` notice in Theory T5).
