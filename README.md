# collatz-lean

**A Lean 4 + Mathlib4 formal research program on the Collatz conjecture: 5,659 kernel-checked public theorems across 125 primary modules (+ 234 zero-import/pure-core shard files = 359 Lean files).**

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
- **Unconditional 73-circuit exclusion (`≥ 74` maximal circuits) & `m = 74` unique pinning (zero external axioms):** `seventy_three_circuits_excluded`, `min_nontrivial_cycle_circuits_ge_74`, and `collatz_no_nontrivial_cycle_le_73_circuits` ([`Collatz/Wave18/SeventyThreeExcluded.lean`](Collatz/Wave18/SeventyThreeExcluded.lean)) unconditionally exclude every nontrivial positive cycle with `≤ 73` maximal circuits — **6 full circuits past Simons–de Weger (2005, 68 circuits)** completely inside Lean's kernel via Wave 17D's `6,174,023,680` SWAR SIMD floor + Wave 18A's compressed jump-rule/mod-3 checker (`< 45.757B` ceiling, floor `6.25B`) + 149 import-free shards (`13,572` `decide +kernel` leaves); Wave 18D (`seventy_four_exponents_pinned`, [`Wave18/SeventyFourPinningAndEscapeDecay.lean`](Collatz/Wave18/SeventyFourPinningAndEscapeDecay.lean)) uniquely pins `m = 74` to `(397,573,379, 630,138,897)` (proving `q_21` first enters at `m = 75`).
- **Frozen `Collatz.iter` Eliahou (1993) / Hercher (2023) cycle-length bounds (`≥ 492,531` unconditional; `≥ 186.26B` under `RawFloor 71`):** Zero-flatness/zero-circuit-count cycle period bounds directly on frozen `Collatz.iter`: `unconditional_frozen_cycle_length_ge_492531` (`K ≥ 190,537`, `S ≥ 301,994`, `L ≥ 492,531`) and `eliahou_hercher_barina_cycle_length_ge_186_billion` (`K ≥ 72.05B`, `S ≥ 114.20B`, **`L ≥ 186,265,759,595`**, uniquely pinned below `q_23 = 137.5B`, [`Wave19/EliahouHercherCyclesAndThreeNPlusD.lean`](Collatz/Wave19/EliahouHercherCyclesAndThreeNPlusD.lean)).
- **Conditional Bařina `2^71` ceiling `116`, unbounded floors `87`/`136`, & Raney `1 ≤ r ≤ 17` / `43`:** `hundred_sixteen_of_raw_two_pow_71` ([`Wave14/ThreeCircuitCouplingAndSeventyTwo.lean`](Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean)); T16/17A overlapping-window potential unbounded floors `87` above `2^71` & `136` above `2^100` ([`Wave17/ThreeCircuitWindowAndSixPert.lean`](Collatz/Wave17/ThreeCircuitWindowAndSixPert.lean)); Raney global-balance all-sign closures `1 ≤ r ≤ 17` (`262,142` classes unconditional, [`Wave17/OddFloor190537AndSeventyThree.lean`](Collatz/Wave17/OddFloor190537AndSeventyThree.lean)) and `1 ≤ r ≤ 43` (`> 17.59T` classes under `RawFloor 71`, [`Wave18/EscapeDriftAndUniversalMultiSwap.lean`](Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean)) — both hitting the exact theoretical Raney ceiling `r ≤ 2 log₂(K₀ + 1) + 1` proved in Wave 17F.
- **NEW WORLD RECORD — Surpassed Krasikov–Lagarias (2003)'s `0.84` to `π_1(N) ≥ c · N^{17/20}` (`N^{0.85}`) directly on frozen `Collatz.iter`:** `krasikov_lagarias_reach_one_power_lower_bound_85` & `krasikov_lagarias_beyond_84_reach_one` ([`Wave21/KrasikovBeyond84AndPrimalWall.lean`](Collatz/Wave21/KrasikovBeyond84AndPrimalWall.lean)) kernel-certify all **`354,294`** non-multiple-of-3 residue classes modulo `3^{12} = 531,441` (18 pure-core shards, zero `native_decide`, zero external axioms) alongside the exact primal weak-duality ceiling `krasikov_lp_all_k_strictly_below_one` proving NO `3^k` LP at any `k ≥ 2` can reach `α = 1`.
- **Full Terras (1976), Full Korec (1994), Almost-All Bounded Peak Glides, Lagarias–Bernstein–Böhm–Sontacchi, Conway (1972) & Tao (2022) `ℤ₃` Fourier Foundations:** Directly on frozen `Collatz.iter` with zero measure theory: Terras (`≤ 3 N^{23/24}`), full Korec (`∀ 3^q < 2^{2p}`, explicit `4/5`: `≤ 8 N^{24999/25000}`), exact Syracuse independence (`E = Var = 2K`), two-sided `(3/4)^K` vs `(5/4)^K` drift LLN, and almost-all bounded peak glides (`≤ n^{1+ε}` at every intermediate step before dropping `< n^{4/5}`, [`Wave19/TerrasKorecPowerSavingAndEnvelopes.lean`](Collatz/Wave19/TerrasKorecPowerSavingAndEnvelopes.lean), [`Wave21/SyracuseConcentrationAndBoundedGlides.lean`](Collatz/Wave21/SyracuseConcentrationAndBoundedGlides.lean)); zero-Baker all-`m` exclusions through `q_7 = (306, 485)` & `K ≤ 970` + `< 2M` prime anatomy of `D(q_7)..D(q_21)` ([`Wave21/HigherConvergentsAndStubbornPrimes.lean`](Collatz/Wave21/HigherConvergentsAndStubbornPrimes.lean)); Böhm–Sontacchi equivalence & 5 certified `ℤ`-cycles ([`Wave19/TwoAdicConjugacyAndBohmSontacchi.lean`](Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean)); Conway 4-prime `CounterMachine → FRACTRAN → GenCollatz` reach-1 simulation ([`Wave19/ConwayFractranAndStoppingBounds.lean`](Collatz/Wave19/ConwayFractranAndStoppingBounds.lean)); and Tao `ℤ₃` projective measure (`L^∞ ≤ (2/3)^m`, `L^2 ≤ (5/9)^m`), exact Eq. (6.1) cube-root-of-unity fiber-folding, uniform spectral gaps `≤ 1/√3` (`m ≥ 1`), `≤ 1/7` (`m ≥ 2`), `≤ 1/15` (`m ≥ 3`), `≤ 1/31` (`m ≥ 4`), & two-stage log-weight transfer ([`Wave20/TaoThreeAdicMeasureAndFourier.lean`](Collatz/Wave20/TaoThreeAdicMeasureAndFourier.lean), [`Wave20/SyracusePushforwardAndSpectralGap.lean`](Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean), [`Wave21/TaoPrimitiveDecayAndRenewal.lean`](Collatz/Wave21/TaoPrimitiveDecayAndRenewal.lean)).

### 2. Standalone Theory Tower ([`Collatz/Theory/`](Collatz/Theory/), 21 modules, 1,151 public theorems)
- **Cobham's 1969 Theorem from scratch in Lean 4:** `cobham_theorem` & `cobham_theorem_general` for all multiplicatively independent bases `p, k ≥ 2` via Kronecker density, Hansel's syndeticity, and Morse–Hedlund overlap periodicity ([`Collatz/Theory/CobhamTheorem.lean`](Collatz/Theory/CobhamTheorem.lean)), yielding unconditional all-base Collatz automaticity equivalences (`conjecture_iff_kAutomatic_unconditional`).
- **From-scratch unconditional 3-log Baker-type lower bound (exponent collapsed `2.236 × 10¹⁷×` across T15 → T17 → T18!):** T18 ([`Collatz/Theory/SharperZeroEstimateAndFeldman.lean`](Collatz/Theory/SharperZeroEstimateAndFeldman.lean), 99 theorems) formalizes a full 3D tri-homogeneous Bézout zero estimate on `ℙ¹ × ℙ¹ × ℙ¹` via Krull's height theorem + reusable Feldman binomial polynomials, collapsing the exponent from `42M n^8 H^3` (T15) → `63.6M n^3 H` (T17) → **`1,980,000 n^2 H`** (T18, first admissible `n = 1,740 → 295 → 128 → 76`, `log₂ E = 35.41`), with cap-free and all-`m` upgrades and honest Lean floor-gap walls (`t18_bit_loss_wall`).
- **Exact `p`-adic logarithm & linear-form valuation theory + `62.5%` prime-power denominator exclusion:** T19 ([`Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean`](Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean)) proves pure `ℤ / p^N ℤ` logarithm homomorphism & valuation isometry, exact `p`-adic linear-form valuation laws, and unconditional zero-floor/zero-Baker exclusion of all square denominators, even prime powers, and `5/8` (`62.5%`) of all odd prime-power denominators (`{1, 7, 11, 17, 19} mod 24`) on frozen `Collatz.iter`.
- **Effective two-log bounds, Padé separation & overlapping-window potential (`2.3759`):** All-height optimal-prefactor `log(4/3)/K^{8.89}` (no PNT), `1/(82 K)` CF window up to `K ≤ 10^{105}`, Weak-PNT `C / K^{8.1}`, Laurent–Mignotte–Nesterenko determinant, two-sided moving-shift Padé `M^{6.8}`, and T16's overlapping-window potential `Φ(h, c)` breaking the `2.3958` pair-factor wall to `2.37591396` ([`EffectiveLinearFormsAndPade.lean`](Collatz/Theory/EffectiveLinearFormsAndPade.lean), [`SymmetricPadeAndThreeVarDet.lean`](Collatz/Theory/SymmetricPadeAndThreeVarDet.lean), [`PrimeCancellationPadeAndPairWall.lean`](Collatz/Theory/PrimeCancellationPadeAndPairWall.lean)).
- **Tao's Theorem 1.3 & Krasikov–Lagarias `0.84` on both `3n+1` and `3n-1`:** Full kernel-verified Terence Tao Theorem 1.3 (`tao_theorem_1_3`, [`Collatz/Wave7/TaoFullTheorem13.lean`](Collatz/Wave7/TaoFullTheorem13.lean)) and Krasikov–Lagarias exponent `21/25 = 0.84` (`krasikov_lagarias_root_explicit`, [`Collatz/Theory/KrasikovLagariasLP.lean`](Collatz/Theory/KrasikovLagariasLP.lean)) — together with the exact mirrored theorems for `3n-1` ([`Collatz/Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)).

### 3. Formalized Barriers & Red-Team Elimination Filter
Every research wave includes an adversarial Red-Team track that formally kills blind, vacuous, or insufficient proof routes inside Lean so future contributors don't rediscover dead ends:
- **`four_property_route_sealed`** ([`Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)): Positivity + modular root irreducibility + Tao's Theorem 1.3 + Krasikov–Lagarias `0.84` all hold simultaneously on `3n - 1` (which has nontrivial cycles `5` and `17`).
- **`no_residue_filter_separates`** ([`Wave12/Wave12RedTeam.lean`](Collatz/Wave12/Wave12RedTeam.lean)), **`every_nat_two_adic_limit_of_rational_cycles`** ([`Wave19/TwoAdicConjugacyAndBohmSontacchi.lean`](Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean)) & **`finite_depth_root_tree_blind`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Finite-modulus residue filters, finite `2`-adic congruences (every `n ∈ ℕ` is a `2`-adic limit of positive rational `3n + 1` cycles), and finite-depth root trees cannot separate `3n + 1` from cycling/non-coalescing maps.
- **`kAutomatic_iff_trivial_indicator`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)) & **`korec_cylinder_entropy_wall`** ([`Wave20/SyracusePushforwardAndSpectralGap.lean`](Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean)): Automaticity of `Basin(1)` is circular as a search route, and pure `2`-adic cylinders hit an exact information-theoretic wall at `n^{log₂(3)/2}`.
- **`fixed_r_blind_to_flat_corridor`, `christoffel_exponentially_sparse` & `overlap_ceiling_below_116`** ([`Wave16/Wave16RedTeam.lean`](Collatz/Wave16/Wave16RedTeam.lean)): Fixed-`r`/`q` exclusions miss linear-density corridors (`q ≥ 0.4146 K`), Christoffel words are exponentially sparse, and pairwise/3-circuit overlap chains at `μ ≥ 5.44` stop strictly below `116` at `2^71`.
- **Wave 17F Vacuity & Scaling Audit (`13`-Test Acceptance Filter, [`Wave17/Wave17RedTeam.lean`](Collatz/Wave17/Wave17RedTeam.lean)):** Proved `raney_logarithmic_r_ceiling` (`r ≤ 2 log₂(K₀ + 1) + 1`), caught three sign-only vacuous `hunbal` no-cycle corollaries in Wave 17C/17E (`multi_swap_unbalanced_v_hypotheses_unsatisfiable`, `convergent_pairs_are_silent` — explicitly excluded from our cycle-exclusion tally!), proved `17E`'s qualitative escape structure is `(d+2)n+1`-general (`five_n_plus_one_escape_analogs`), and quantified the corridor shard wall (`m = 76` costs `229` CPU-h); T17's `t17_bit_loss_wall` also proves 3-log Baker still sits `7.5 × 10^{12}×` above the `2^71` floor.

See [`docs/STATUS.md`](docs/STATUS.md) and [`research/wave17/17f-redteam.md`](research/wave17/17f-redteam.md) for the full module catalog, Elimination Filter table, and open PR roadmap.

---

## Repository Map

```text
collatz-lean/
├── Collatz.lean                 # Root Lake library reaching all 359 Lean files (125 primary + 234 shard files)
├── Collatz/
│   ├── Statement.lean           # Frozen canonical Collatz.Conjecture target
│   ├── Basic.lean               # Base namespace entry
│   ├── Theory/                  # 21 reusable Lean 4 + Mathlib4 theory modules (T1–T19, T14C, L1; 1,151 thms)
│   ├── Wave1/ .. Wave21/        # 102 primary wave modules + 234 zero-import/pure-core shard files
│   └── Contrib/<Handle>/Wave<k>/# Collision-free namespace for external contributor & agent waves
├── docs/
│   └── STATUS.md                # Full module index, Elimination Filter & Open PR Targets
├── research/
│   ├── README.md                # Guide to research write-ups & epistemic status tags
│   ├── LEDGER.md                # Core chronological wave-by-wave research & proof ledger
│   ├── CONTRIB_LEDGER.md        # Append-only ledger for external Contrib waves (conflict-free)
│   ├── theory/                  # Technical reports for Theory tracks T1–T19 & T14C
│   ├── wave1/ .. wave21/        # Core wave research reports & red-team audits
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

# 3. Build and kernel-verify all 125 primary modules (+ 234 shards)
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
