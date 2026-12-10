# collatz-lean

**A Lean 4 + Mathlib4 formal research program on the Collatz conjecture: 4,826 kernel-checked public theorems across 94 modules (~164k lines of Lean).**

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
- **71-circuit exclusion (`≥ 72` maximal circuits, zero external axioms):** `seventy_one_circuit_exclusion` ([`Collatz/Wave13/GlobalCutCouplingAndSignAsymmetry.lean`](Collatz/Wave13/GlobalCutCouplingAndSignAsymmetry.lean)) unconditionally excludes every nontrivial positive cycle with `≤ 71` maximal circuits — surpassing Simons–de Weger (2005, 68 circuits) completely inside Lean's kernel using a kernel-verified raw descent floor `> 4.56 × 10⁹` (`Collatz/Wave9/SimonsDeWegerAndCoupling.lean`).
- **`m = 72` single-pair pinning & Bařina `2^71` ceiling `116`:** `seventy_two_exponents_pinned` pins any hypothetical `≤ 72`-circuit cycle to the single exponent pair `(K, S) = (397,573,379, 630,138,897)` with valley `< 2^35`, and `hundred_sixteen_of_raw_two_pow_71` excludes `≤ 116` circuits conditional on Bařina's `2^71` verification floor ([`Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean`](Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean)).
- **Unconditional multi-perturbation exclusions:** `two_perturbation_no_cycle` (`r = 2`), `three_perturbation_no_cycle` (`r = 3`, all 8 sign classes), `single_pos_defect_no_cycle_le_fifteen` (`1 ≤ r ≤ 15`), and `four_perturbation_all_pos_no_cycle` ([`Collatz/Wave15/MultiPerturbationExclusion.lean`](Collatz/Wave15/MultiPerturbationExclusion.lean)).
- **All-`K` Christoffel/Sturmian flat-word exclusion to `∞` & bounded-rise ceilings:** Via the `{2,3}`-smooth cocycle determinant `det = -2^X · 3^Y` (`christoffel_det_smooth`), every Christoffel/Sturmian flat word, cyclic rotation, and periodic power is excluded to `∞` with zero floor and zero Baker bounds (`christoffel_flat_rotation_no_cycle`, `christoffel_flat_power_no_cycle`). For arbitrary flat words over `{(1,1), (2,1)}`, unconditional `K ≥ 79,335` (`m ≥ 46,408`) and Bařina `2^71` `K ≥ 72,057,431,991` (`m ≥ 42.15B` flat circuits) ([`Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean`](Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean)).

### 2. Standalone Theory Tower ([`Collatz/Theory/`](Collatz/Theory/), 17 modules, 924 public theorems)
- **Cobham's 1969 Theorem from scratch in Lean 4:** `cobham_theorem` & `cobham_theorem_general` for all multiplicatively independent bases `p, k ≥ 2` via Kronecker density, Hansel's syndeticity, and Morse–Hedlund overlap periodicity ([`Collatz/Theory/CobhamTheorem.lean`](Collatz/Theory/CobhamTheorem.lean)), yielding unconditional all-base Collatz automaticity equivalences (`conjecture_iff_kAutomatic_unconditional`).
- **From-scratch unconditional 3-log Baker-type lower bound:** `three_log_baker_unconditional` (`|m log 2 + log e - k log 3 - log d| ≥ 2^(-(42,000,000 n^8 H^3))` above threshold) proved via resultant-based planar zero estimates (`planar_zero_estimate`, `exists_eliminant`) and two-variable Schwarz interpolation determinants ([`Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean`](Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean), [`Collatz/Theory/SymmetricPadeAndThreeVarDet.lean`](Collatz/Theory/SymmetricPadeAndThreeVarDet.lean)).
- **Effective two-log bounds & Padé smooth separation:** All-height optimal-prefactor `log(4/3)/K^{8.89}` (no PNT), `1/(82 K)` continued-fraction window up to `K ≤ 10^{105}`, Weak-PNT `C / K^{8.1}`, Laurent–Mignotte–Nesterenko interpolation determinant, and two-sided moving-shift Padé separation `M^{6.8}` ([`EffectiveLinearFormsAndPade.lean`](Collatz/Theory/EffectiveLinearFormsAndPade.lean), [`SymmetricPadeAndThreeVarDet.lean`](Collatz/Theory/SymmetricPadeAndThreeVarDet.lean), [`RhinWuTwoLogAndHermitePade.lean`](Collatz/Theory/RhinWuTwoLogAndHermitePade.lean)).
- **Tao's Theorem 1.3 & Krasikov–Lagarias `0.84` on both `3n+1` and `3n-1`:** Full kernel-verified Terence Tao Theorem 1.3 (`tao_theorem_1_3`, [`Collatz/Wave7/TaoFullTheorem13.lean`](Collatz/Wave7/TaoFullTheorem13.lean)) and Krasikov–Lagarias exponent `21/25 = 0.84` (`krasikov_lagarias_root_explicit`, [`Collatz/Theory/KrasikovLagariasLP.lean`](Collatz/Theory/KrasikovLagariasLP.lean)) — together with the exact mirrored theorems for `3n-1` ([`Collatz/Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)).

### 3. Formalized Barriers & Red-Team Elimination Filter
Every research wave included an adversarial Red-Team track that formally kills blind or insufficient proof routes inside Lean so future contributors don't rediscover dead ends:
- **`four_property_route_sealed`** ([`Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)): Positivity + modular root irreducibility + Tao's Theorem 1.3 + Krasikov–Lagarias `0.84` all hold simultaneously on `3n - 1` (which has nontrivial cycles `5` and `17`).
- **`no_residue_filter_separates`** ([`Wave12/Wave12RedTeam.lean`](Collatz/Wave12/Wave12RedTeam.lean)) & **`finite_depth_root_tree_blind`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Finite-modulus residue filters and finite-depth backward root-tree invariants cannot separate `3n + 1` from non-coalescing maps.
- **`kAutomatic_iff_trivial_indicator`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Automaticity of `Basin(1)` is exact but circular as a search route — an automaton exists iff it is the trivial positivity indicator.
- **`crt_gap_filter_systematic_failure` & `three_log_height_exponent_wall_large`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Quotient-gap CRT filters are blind on the convergent-close flat-word corridor, and naive 3-log bounds hit height exponent `κ ≥ 405` (vs. `κ < 11.1` needed to beat the pair wall).
- **`four_perturbation_alternating_barrier`** ([`Wave15/MultiPerturbationExclusion.lean`](Collatz/Wave15/MultiPerturbationExclusion.lean)): Exact Perron spectral barrier (`log₂(3/2)·(1 + √2) > 1.41 > 1`) blocking pure per-cut Method-B coupling on `r = 4` alternating `(-, +, -, +)`.

See [`docs/STATUS.md`](docs/STATUS.md) for the complete 94-module catalog, full Elimination Filter table, and open PR roadmap.

---

## Repository Map

```text
collatz-lean/
├── Collatz.lean                 # Root Lake library importing all 94 modules
├── Collatz/
│   ├── Statement.lean           # Frozen canonical Collatz.Conjecture target
│   ├── Basic.lean               # Base namespace entry
│   ├── Theory/                  # 17 reusable Lean 4 + Mathlib4 theory modules (T1–T15, T14C, L1)
│   ├── Wave1/ .. Wave15/        # 75 core research, cycle-exclusion, density, forcing & red-team modules
│   └── Contrib/<Handle>/Wave<k>/# Collision-free namespace for external contributor & agent waves
├── docs/
│   └── STATUS.md                # Full 94-module index, Elimination Filter & Open PR Targets
├── research/
│   ├── README.md                # Guide to research write-ups & epistemic status tags
│   ├── LEDGER.md                # Core chronological wave-by-wave research & proof ledger
│   ├── CONTRIB_LEDGER.md        # Append-only ledger for external Contrib waves (conflict-free)
│   ├── theory/                  # Technical reports for Theory tracks T1–T15 & T14C
│   ├── wave1/ .. wave15/        # Core wave research reports & red-team audits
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
