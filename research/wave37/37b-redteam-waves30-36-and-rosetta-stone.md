# Wave 37B: Adversarial Red-Team Audit of Waves 30A–36B, Master Global-Equivalences Rosetta Stone, & Tests 18–20

- **Lean module:** `Collatz/Wave37/Wave37RedTeamAndRosettaStone.lean` (`15` public theorems, `5,712` lines, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, all `15/15` EOF `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, build time `2m08.77s`, peak RSS `8,387,280 KiB` (`8.00 GiB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Python verification:** `scripts/wave37_37b.py` (exact `int`/`Fraction`/`Decimal` audit & countermodel simulator, exit code `0`, `0` failures)
- **Audit Scope:** All `13` Lean modules shipped across Waves 30A–36B (`64,731` total lines, `572` public theorems/lemmas, `931` private helper theorems/lemmas, `393` EOF `#print axioms` lines), anchored against frozen `Collatz/Statement.lean` (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## 1. Executive Audit Verdict

**Overall Soundness Verdict: SOUND (`13/13` modules, `572/572` public theorems/lemmas verified with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`/`opaque`, ZERO monolithic `import Mathlib`, and frozen `Collatz/Statement.lean` untouched).**

Alongside the full adversarial audit of Waves 30A–36B, Wave 37B delivers four permanent formal milestones inside Lean 4:

1. **Master Global-Equivalences Rosetta Stone (Directly on Frozen `Collatz.Conjecture`):**
   - `collatz_global_equivalences_rosetta_stone`: a single **9-way `List.TFAE`** uniting frozen `Collatz.Conjecture` with every kernel-verified global characterization shipped across Waves 33A, 34A, 35A, 35B, and 36B.
   - `collatz_no_divergence_rosetta_stone`: a parallel **6-way `List.TFAE`** for the complete No-Divergence half (`∀ n > 0, BddAbove (Set.range (Collatz.iter · n))`).
   - `collatz_no_nontrivial_cycles_rosetta_stone`: a parallel **4-way `List.TFAE`** for the complete No-Nontrivial-Cycles half.
2. **Closing Wave 35B's Conditional Caveat — Test 19 (`quintic_syracuse_entropy_floor_unconditional`):**
   - Wave 35B proved its `5x + 1` fine-scale TV floor only conditionally on three abstract entropy hypotheses (`quintic_syracuse_entropy_floor_of_entropy_inequalities`).
   - Wave 37B constructs the actual finite quintic Syracuse offset distribution `quinticPMF n` on `ZMod (5 ^ n)`, proves unconditionally `H_n ≤ n log 4`, the chord bound `log 5 - (H_{n+1} - H_n) ≤ (5 log 5 / 8) τ_n^(5)`, and transfer antitonicity `τ_{n+1}^(5) ≤ τ_n^(5)`, closing Wave 35B's caveat with the **100% unconditional strictly positive floor**:
     $$\forall n \in \mathbb{N}, \qquad \tau_n^{(5)} \;\ge\; \frac{8 \log(5/4)}{5 \log 5} \;\approx\; 0.2218350142 > 0.$$
3. **Test 18 — Martingale Moment & Scalar-Conservation Barrier (`martingale_moment_conservation_barrier`):**
   - Constructs an explicit sequence of nonnegative `3^n`-periodic mean-`1` ternary-martingale densities `martRho n` agreeing with the true Syracuse density `syrDensity n` through depth `13` (where `Γ_13 < 0` by Wave 35A's `gammaDefect_thirteen_neg`), satisfying exponential fine-scale `L^1` decay (`≤ C · (1/2)^n`), uniform finite `L^q` bounds for **every** `q ≥ 1`, and the exact scalar conservation law `Γ̃_n = D̃_n - (1/2) log(4/3)` — **yet converging to a strictly negative limit `lim_{n → ∞} Γ̃_n < 0`!**
   - Permanently seals every proof strategy relying solely on ternary martingale structure, nonnegativity, Haar mean `1`, fine-scale `L^1` decay, uniform `L^q` moment bounds, and scalar conservation.
4. **Test 20 — Decoupled Coalescing Phase-Flow Countermodel (`decoupled_phase_flow_countermodel`):**
   - Constructs an explicit aperiodic, synchronously coalescing phase-flow dynamical system `DecoupledNode` (unrolling the negative `-5 → -7 → -5` cycle into a forward ray while decoupling its parity schedule from the ternary residue coordinate) that satisfies **every** local phase-slice rigidity law simultaneously: exact Syracuse inverse-fiber transfer at every node, `P(t - 1) - P(t) = q(t)`, `∑_{t ∈ ℤ} |q(t)| < ∞`, `P(t) → 0` (`∑_{t ≥ 0} P(t) < ∞`), `P(-m) → F > 0`, universal step-ratio bounds `2/7 ≤ P(t - 1) / P(t) ≤ 11/7`, and universal atom cap `μ_t({u}) ≤ 3/4`.
   - Formally proves that purely local phase-flow rigidity cannot rule out divergence without the simultaneous diagonal integer embedding coupling the binary and ternary coordinates.

---

## 2. Pillar 1 — Module-by-Module Red-Team Audit of Waves 30A–36B

### 2.1 Complete 13-Module Audit Scoreboard

Automated audit via `scripts/wave37_37b.py` inspected all 13 modules shipped since Wave 29R:

| Wave | Module | Lines | Public Thms/Lemmas | Private Helpers | EOF `#print axioms` | `sorry`/`admit`/`native_decide`/Custom Ax | `import Mathlib` | Frozen Anchor (`Collatz.*`) | Sound? |
|---|---|---:|---:|---:|---:|---|---|---|---|
| **30A** | `Wave30/ModularCycleDivisibilityAndClusterSuppression.lean` | 3,961 | 31 | 45 | 23 *(8 omitted)* | 0 / 0 / 0 / 0 | No | Yes (`Collatz.iter`) | **PASS** |
| **31A** | `Wave31/UniversalResidueMultiplicityAndCycleMass.lean` | 3,923 | 22 | 39 | 22 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.iter`) | **PASS** |
| **31B** | `Wave31/DivergentSummabilityAndAffineDefects.lean` | 3,953 | 15 | 58 | 15 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.Conjecture`) | **PASS** |
| **32A** | `Wave32/TernaryBlockSeparationAndSubquadraticCycles.lean` | 5,199 | 13 | 83 | 13 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.iter`) | **PASS** |
| **32B** | `Wave32/SuperpolynomialKrasikovAndCoalescence.lean` | 7,279 | 128 | 10 | **0** *(all omitted)* | 0 / 0 / 0 / 0 | No | Yes (`Collatz.iter`) | **PASS** *(hygiene gap)* |
| **33A** | `Wave33/GlobalPotentialAndModNineEquivalences.lean` | 3,147 | 26 | 51 | 26 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.Conjecture`) | **PASS** |
| **33B** | `Wave33/GlobalBarriersAndExactContraction.lean` | 4,205 | 24 | 112 | 24 | 0 / 0 / 0 / 0 | No | Standalone barriers | **PASS** *(see §2.2.5)* |
| **34A** | `Wave34/DecoupledEscapeEnergyAndCycleProjection.lean` | 7,233 | 42 | 122 | 42 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.Conjecture`) | **PASS** |
| **34B** | `Wave34/UniversalCRTReconstructionAndHarmonicRigidity.lean` | 5,440 | 74 | 50 | 31 *(43 omitted)* | 0 / 0 / 0 / 0 | No | Yes (`Collatz.Conjecture`) | **PASS** |
| **35A** | `Wave35/RootArrivalSaturationAndPairTrichotomy.lean` | 11,155 | 55 | 166 | 55 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.Conjecture`) | **PASS** |
| **35B** | `Wave35/ArithmeticOperatorElectricalAndCyclePoly.lean` | 2,335 | 32 | 70 | 32 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.Conjecture`) | **PASS** *(caveat closed in 37B)* |
| **36A** | `Wave36/DivergentLogDensityAndThreeCoordinateRigidity.lean` | 3,317 | 49 | 35 | 49 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.iter`) | **PASS** *(see §2.2.4)* |
| **36B** | `Wave36/CycleFinitenessBarriersAndConwayBoundary.lean` | 3,584 | 61 | 90 | 61 | 0 / 0 / 0 / 0 | No | Yes (`Collatz.Conjecture`) | **PASS** |
| **Total** | **13 modules (Waves 30A–36B)** | **64,731** | **572** | **931** | **393** | **0 / 0 / 0 / 0** | **0** | **12/13 direct, 1 standalone** | **ALL SOUND** |

### 2.2 Honest Red-Team Findings Across Waves 30A–36B

Every theorem across all 13 modules is kernel-sound and free of forbidden axioms or weakened conjecture statements. Our adversarial audit identified **six concrete precision, hygiene, and scope findings**:

1. **Exact Public Theorem Tally (`572` public theorems/lemmas vs approximate `619`):**
   - Counting top-level non-`private` `theorem` and `lemma` declarations across the 13 modules yields **`572` public theorems/lemmas** (plus `931` `private` helpers). Earlier summary counts around `619` included auxiliary `def`s / internal lemmas in some modules.
2. **EOF `#print axioms` Coverage Gaps in 3 Modules (`Wave32B`, `Wave30A`, `Wave34B`):**
   - `Wave32/SuperpolynomialKrasikovAndCoalescence.lean` contains **0/128** EOF `#print axioms` declarations inside the file (its accompanying note relied on a standalone audit run rather than in-file EOF `#print axioms`).
   - `Wave30/ModularCycleDivisibilityAndClusterSuppression.lean` omits `8/31` auxiliary public lemmas from its EOF `#print axioms` block (`23/31` printed).
   - `Wave34/UniversalCRTReconstructionAndHarmonicRigidity.lean` omits `43/74` auxiliary public lemmas from its EOF `#print axioms` block (`31/74` printed).
   - All `13/13` modules contain zero `sorry`, `admit`, `native_decide`, or custom `axiom`/`opaque` declarations, and Wave 37B explicitly imports Waves 33A, 34A, 35A, 35B, and 36B and audits all 15 of its own public theorems (`15/15` EOF `#print axioms`).
3. **Wave 35B Conditional Quintic Entropy Floor — NOW 100% CLOSED IN WAVE 37B:**
   - In `Wave35/ArithmeticOperatorElectricalAndCyclePoly.lean`, `quintic_syracuse_entropy_floor_of_entropy_inequalities` established `8 log(5/4) / (5 log 5) ≤ τ_n` only **conditionally** on abstract sequences `H, τ : ℕ → ℝ` supplied with external hypotheses `hup` (`H_n ≤ n log 4`), `hstep` (`log 5 - (H_{n+1} - H_n) ≤ (5 log 5 / 8) τ_n`), and `hanti` (`Antitone τ`).
   - Wave 37B Pillar 2 constructs the actual finite quintic Syracuse distribution `quinticPMF n` on `ZMod (5 ^ n)`, proves all three inequalities unconditionally from first principles, and upgrades the floor to `quintic_syracuse_entropy_floor_unconditional` with **zero hypotheses**.
4. **Wave 36A Bounded-Discrepancy Hypothesis on Slice-Entropy Equivalence (Still Conditional in Lean):**
   - In `Wave36/DivergentLogDensityAndThreeCoordinateRigidity.lean`, `positive_phase_summable_iff_finite_slice_entropy_of_bounded_discrepancy` proves `∑_{t ≥ 0} P_B(t) < ∞ ↔ H(μ_0) < ∞` **under an explicit hypothesis `hdisc`** assuming uniform bounded logarithmic discrepancy `|M_0(X) - log(4/3) A(X)| ≤ C`.
   - Proving `hdisc` unconditionally from Wave 32B's joint affine mixing estimate (eliminating the bounded-discrepancy assumption in Lean) remains an honest, open formalization task.
5. **Wave 33B Standalone Barrier Anchor Note:**
   - `Wave33/GlobalBarriersAndExactContraction.lean` does not directly reference `Collatz.iter` or `Collatz.Conjecture`. This is intentional and mathematically accurate for a pure barrier module (all-base synchronous-automatic SRS impossibility, Hilbert defect parity and `3n+5`'s `187`-cycle countermodel, ternary transfer second-moment linear blowup, and exact contraction), while its sibling `Wave33A` anchors the mod-9 global equivalence directly to frozen `Collatz.Conjecture`.
6. **Non-Vacuity of Global Equivalences Confirmed:**
   - Every one of the 9 global equivalences in Pillar 1 is anchored directly to the untouched frozen `Collatz.Conjecture` in `Collatz/Statement.lean` (`∀ n : ℕ, 0 < n → ∃ k : ℕ, Collatz.iter k n = 1`), with zero quantifier weakening, zero hidden domain restrictions, and zero auxiliary definitions replacing `Collatz.iter`.

---

## 3. Pillar 1B — Master Global-Equivalences Rosetta Stone

Wave 37B kernel-verifies all four Rosetta Stone theorems directly on frozen `Collatz.Conjecture` and `Collatz.iter`:

### 3.1 Nine-Way Global Rosetta Stone (`collatz_global_equivalences_rosetta_stone`)

`List.TFAE` proves pairwise equivalence among all nine statements:

| # | Global Characterization | Originating Wave / Theorem |
|---|---|---|
| 1 | Frozen **`Collatz.Conjecture`** (`∀ n > 0, ∃ k, Collatz.iter k n = 1`) | `Collatz/Statement.lean` |
| 2 | **Mod-9 Signed Sublinear Flow:** `∀ ε > 0, ∃ H_0, ∀ H ≥ H_0, ∀ f` finite subharmonic, `6 B(f) - M(f) ≤ ε H` | Wave 33A (`mod9_signed_sublinear_iff_conjecture`) |
| 3 | **Decoupled `ℓ²` Escape-Energy + Cycle-Projection Vanishing:** `escapeEnergy n → 0 ∧ cycleProjEnergy n → 0` | Wave 34A (`collatz_conjecture_iff_escape_and_cycle_energy_vanish`) |
| 4 | **Single-Scalar Root-Arrival Saturation:** `rootArrivalMass n → (1 / 2) log(4 / 3)` | Wave 35A (`root_arrival_saturation_iff_conjecture`) |
| 5 | **Pair-Collision Sublinear Growth:** `pairCollisionSum n / n → 0` | Wave 35A (`collatz_conjecture_iff_pair_collision_sublinear`) |
| 6 | **Pair-Collision First-Difference Vanishing:** `pairCollisionSum (n + 1) - pairCollisionSum n → 0` | Wave 35A (`collatz_conjecture_iff_pair_collision_diff_vanishes`) |
| 7 | **Stopping-Time-Free Arithmetic Operators:** `B_arith` and `J_arith` both have trivial kernels (`ker B = {0} ∧ ker J = {0}`) | Wave 35B (`combined_arithmetic_operators_iff_conjecture`) |
| 8 | **Electrical-Network Poincaré Inequality:** `∃ C > 0, ∀ f` finitely supported with `f 1 = 0`, `‖f‖_∞² ≤ C · E_elec(f)` | Wave 35B (`electrical_poincare_iff_conjecture`) |
| 9 | **De Mol's 3-Symbol, Deletion-2 Tag System Halting:** every valid initial `a^n` word halts under De Mol's tag system | Wave 36B (`collatz_conjecture_iff_de_mol_tag_halting`) |

### 3.2 Six-Way No-Divergence Rosetta Stone (`collatz_no_divergence_rosetta_stone`)

`List.TFAE` proves pairwise equivalence among all six No-Divergence characterizations:
1. Frozen No-Divergence: `∀ n > 0, BddAbove (Set.range (fun k => Collatz.iter k n))`,
2. Escape-energy vanishing: `Tendsto escapeEnergy atTop (nhds 0)` (Wave 34A),
3. Harmonic-defect vanishing: `Tendsto gammaDefect atTop (nhds 0)` (Wave 35A),
4. Root-arrival / escape-mass vanishing: `Tendsto escapeEnergyJ atTop (nhds 0)` (Wave 35A),
5. Trivial harmonic-operator kernel: `∀ h, (∀ x, B_arith h x = 0) → h = 0` (Wave 35B),
6. Aperiodic `liminf` vanishing: every positive odd aperiodic `x` satisfies `∀ ε > 0, ∀ N, ∃ t ≥ N, syrLimit (syrOdd x t) / (syrOdd x t : ℝ) < ε` (Wave 35A).

### 3.3 Four-Way No-Nontrivial-Cycles Rosetta Stone (`collatz_no_nontrivial_cycles_rosetta_stone`)

`List.TFAE` proves pairwise equivalence among all four No-Nontrivial-Cycles characterizations:
1. Frozen No-Nontrivial-Cycles: `∀ x > 0, (∃ k > 0, Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4`,
2. Cycle-projection energy vanishing: `Tendsto cycleProjEnergy atTop (nhds 0)` (Wave 34A),
3. Cycle-defect vanishing: `Tendsto lambdaDefect atTop (nhds 0)` (Wave 35A),
4. Trivial cycle-operator kernel: `∀ f, (∀ x, J_arith f x = 0) → f = 0` (Wave 35B).

---

## 4. Pillar 2 — Test 19: Unconditional Quintic (`5x + 1`) Syracuse Entropy Floor

For the quintic Syracuse map `U_5(x) = (5x + 1) / 2^{v_2(5x + 1)}`, define the exact finite offset probability mass function `quinticPMF n : ZMod (5 ^ n) → ℝ` recursively by `quinticPMF 0 _ = 1` and
$$\mu_{n+1}^{(5)}(r) \;=\; \sum_{a \ge 1} 2^{-a} \, \mu_n^{(5)}\!\left(\frac{2^a r - 1}{5}\right)$$
(formalized via exact `Mod (5^n)` lifting and geometric period grouping of `2^a mod 5^{n+1}`), with normalized density `ρ_n^{(5)}(r) = 5^n μ_n^{(5)}(r)`, Shannon entropy `H_n = -∑_r μ_n^{(5)}(r) log μ_n^{(5)}(r)`, and fine-scale TV error `τ_n^{(5)} = 5^{-(n+1)} ∑_r |ρ_{n+1}^{(5)}(r) - ρ_n^{(5)}(r)|`.

Wave 37B proves four unconditional theorems directly on `quinticPMF`:

1. **`quinticPMF_nonneg_and_sum_one` & `quinticPMF_marginal` & `quinticDensity_one_values`:**
   - Exact probability measure (`μ_n^{(5)} ≥ 0`, `∑ μ_n^{(5)} = 1`), exact projective marginal consistency (`∑_{lift} μ_{n+1}^{(5)} = μ_n^{(5)}`), and exact depth-`1` density vector `ρ_1^{(5)} = (0, 1/3, 2/3, 8/3, 4/3)` on `ZMod 5`.
2. **`quintic_offset_entropy_le_n_log_four`:**
   - Proves `H_n ≤ n · log 4` for all `n : ℕ` by induction via `H_{n+1} ≤ H_n + H(\text{Geom}(1/2)) = H_n + 2 log 2 = H_n + log 4` (splitting each fiber over the `4 · 5^n` residue classes of `a mod (4 · 5^n)` using the geometric entropy identity `-∑_{a ≥ 1} 2^{-a} log(2^{-a}) = log 4`).
3. **`quintic_conditional_entropy_tv_chord_bound`:**
   - Proves `log 5 - (H_{n+1} - H_n) ≤ (5 log 5 / 8) · τ_n^{(5)}` for all `n : ℕ` via the elementary convex chord bound `u log u ≤ ((5 log 5) / 4) · max(u - 1, 0)` on `[0, 5]` applied to conditional density ratios `u = ρ_{n+1}^{(5)}(r) / ρ_n^{(5)}(r)` together with `∑_r μ_n^{(5)}(r) max(u - 1, 0) = (1 / 2) τ_n^{(5)}`.
4. **`quintic_tv_antitone` & `quintic_syracuse_entropy_floor_unconditional`:**
   - Proves `τ_{n+1}^{(5)} ≤ τ_n^{(5)}` (by `L^1` contraction of the quintic transfer operator) and combines all three bounds with Wave 35B's `entropy_deficit_cesaro_floor` to obtain **100% unconditionally**:
     $$0 \;<\; \frac{8 \log(5 / 4)}{5 \log 5} \;\le\; \tau_n^{(5)} \qquad \forall n \in \mathbb{N}.$$

**Exact numerical table (`scripts/wave37_37b.py`, exact `Fraction` arithmetic through `5^4 = 625`):**

| Depth `n` | Modulus `5^n` | `H_n` | `n log 4` | `log 5 - (H_{n+1} - H_n)` | `(5 log 5 / 8) τ_n^{(5)}` | `τ_n^{(5)}` | Unconditional Floor `8 log(5/4)/(5 log 5)` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | `1` | `0.000000` | `0.000000` | `0.472521` | `0.804719` | `0.800000` | `0.221835` |
| `1` | `5` | `1.136917` | `1.386294` | `0.343836` | `0.729980` | `0.725699` | `0.221835` |
| `2` | `25` | `2.402519` | `2.772589` | `0.317538` | `0.702704` | `0.698583` | `0.221835` |
| `3` | `125` | `3.694419` | `4.158883` | `0.301206` | `0.683283` | `0.679276` | `0.221835` |

> **Structural Meaning (Test 19):** For `3x + 1`, Wave 32B / Wave 34A prove `τ_n^{(3)} → 0` summably (`∑_n τ_n^{(3)} < ∞`). For `5x + 1`, `τ_n^{(5)}` is bounded strictly away from `0` by `0.221835` at **every** depth `n`! This permanently certifies that fine-scale `p`-adic mixing genuinely separates `3x + 1` from `5x + 1` — and simultaneously explains why Tao's ternary mixing proof cannot port to `5x + 1`.

---

## 5. Pillar 3 — Tests 18 & 20 of the Elimination Filter

### 5.1 Test 18: Martingale Moment & Scalar-Conservation Barrier (`martingale_moment_conservation_barrier`)

Using Wave 35A's kernel-verified `gammaDefect_thirteen_neg` (`Γ_{13} = D_{13} - (1/2) log(4/3) < 0`) and our explicit 10-term lower bound `syrDensity_thirteen_one_ge_one_tenth` (`ρ_{13}(1) ≥ 17 · 3^{13} / 2^{28} ≈ 0.100968 > 1/10`), we construct an explicit recursive family `martRho n : ℕ → ℝ` agreeing with `syrDensity n` for all `n ≤ 13` and evolving for `n ≥ 13` by adding zero-mean primitive ternary bumps `martBump` concentrated on pairwise disjoint prefix-free `3`-adic cylinders (`code27 j`, with cubic lower bound and quintic upper bound on target integers `targetY (j + 1)`).

At every step `n ≥ 13`, the bump amplitudes are chosen so that:
- the exact scalar conservation law holds verbatim:
  $$\lim_{X \to \infty} \sum_{\substack{x < X \\ x \text{ odd}}} \frac{\tilde\rho_{n+1}(x) - \tilde\rho_n(x)}{x} \;=\; -\tilde\Gamma_n \;=\; -\!\left(\tilde D_n - \tfrac{1}{2}\log\tfrac{4}{3}\right),$$
- the negative defect `δ_n = -Γ̃_n > 0` shrinks by at most `O(j^{-3})` per step across epoch `j` of length `L_j = O(j)`, so `∏_{n ≥ 15} (1 - r_n) > 0` and **`lim_{n → ∞} Γ̃_n = -inf_n δ_n < 0` strictly!**
- every `3^n`-periodic density stays nonnegative with Haar mean `1` and exact ternary martingale projection,
- fine-scale `L^1` increments decay exponentially (`≤ C · (1/2)^n`),
- and every `L^q` moment (`1 ≤ q < ∞`) remains uniformly bounded (`∀ q ≥ 1, ∃ C_q, ∀ n, 3^{-n} ∑_{r < 3^n} \tilde\rho_n(r)^q ≤ C_q`), because epoch-`j` spikes grow polynomially (`O(j^{12})`) on cylinders of exponentially shrinking Haar measure `3^{-martEpochStart j} ≤ 3^{-10 j}`!

> **What Test 18 Kills:** Any proof attempt claiming `Γ_n → 0` (No-Divergence) purely from `{nonnegativity, 3^n-periodicity, Haar mean 1, ternary martingale property, exponential L^1 fine-scale decay, uniform L^q bounds for all q ≥ 1, exact scalar conservation Γ_n = D_n - (1/2) log(4/3)}` is **formally refuted inside Lean 4**.

### 5.2 Test 20: Decoupled Coalescing Phase-Flow Countermodel (`decoupled_phase_flow_countermodel`)

Define the inductive state space `DecoupledNode`:
- `ray s` (`s : ℕ`): unrolled negative cycle `-5 → -7 → -5` at phase `s`, with alternating mod-`3` residues `1, 2, 1, 2, ...` and weights `rayWeight s = (if s % 2 = 0 then 1 else 2/3) · (8/9)^{⌊s/2⌋}`.
- `branch s j k x`: odd integers `x` sitting `k + 1` steps upstream of `ray s` along off-ray branch `(s, j)` rooted at cyclic mod-`3` seed `decSeed s j ∈ {1, 3, 5}` (`syrOdd x k = decSeed s j`), weighted by exact Syracuse inverse-transfer weights `branchRootWeight s j · 3^k / 2^{∑_{i < k} syrVal(syrOdd x i)}`.

Wave 37B proves ALL local phase-slice rigidity laws simultaneously for the actual `tsum` slice mass `decSliceMass t = ∑'_{u ∈ S_t} decWeight u` and signed mass `decSignedMass t = ∑'_{u ∈ S_t} (decResFactor u - 1) · decWeight u`:
1. Forward invariance, exact `+1` phase advance, strict aperiodicity (`decStep^[m] u ≠ u` for `m > 0`), and **synchronous coalescence** (`decPhase u = decPhase v ⇒ ∃ m, decStep^[m] u = decStep^[m] v`).
2. Strictly positive weights satisfying the **exact Syracuse inverse-fiber weight identity** at every valid node `u` (factor `0, 1, 2` according to `decRes u ∈ ZMod 3`).
3. **Exact slice conservation & absolute summability:** `P(t - 1) - P(t) = q(t)` for all `t ∈ ℤ`, and `∑_{t ∈ ℤ} |q(t)| < ∞`.
4. **Forward summable decay + strictly positive backward escape floor:** `∑_{t ≥ 0} P(t) < ∞`, `P(t) → 0` as `t → +∞`, and `∃ F > 0, P(-m) → F` as `m → +∞` (numerically `P(-10) ≈ 1.869`, `P(0) ≈ 2.980`, `P(20) ≈ 0.918`, `P(60) ≈ 0.087`).
5. **Universal two-sided step-ratio bounds:** `2 / 7 ≤ P(t - 1) / P(t) ≤ 11 / 7` for **every** `t ∈ ℤ` (exact `(16, 4, 1)/21` cyclic hull, including the exact `11/7` grouped-sibling ratio at positive odd `t`!).
6. **Universal atom cap:** `μ_t({u}) = decWeight u / decSliceMass t ≤ 3 / 4` for **every** valid node `u` on every slice `t ∈ ℤ` (proved via the geometric sibling sequence `syrSib x (r + 1) = 4 · syrSib x r + 1`).

> **What Test 20 Kills:** Any prospective No-Divergence proof that uses only local inverse-transfer operators, synchronous coalescence, scalar phase-slice masses, `∑ |q(t)| < ∞`, forward decay / backward escape limits, `[2/7, 11/7]` step-ratio rigidity, and the `3/4` atom cap — without forcing the **simultaneous diagonal positive-integer embedding** coupling the `2`-adic parity coordinate and the `3`-adic residue coordinate — is **formally refuted inside Lean 4**.

---

## 6. Updated 20-Test Elimination Filter (Tests 1–20)

Every future Collatz proof proposal must clear **all 20 kernel-verified barrier gates**:

| Test # | Sealed / Refuted Mechanism | Core Barrier Reason | Canonical Lean Witness |
|---:|---|---|---|
| **1** | Four-property density route (`positivity + irreducibility + Tao 1.3 + KL 0.84`) | Holds verbatim on `3n - 1` (cycles `5, 17`) | `Wave12`: `four_property_route_sealed` |
| **2** | Pure finite-quotient / `2`-adic / Mahler spectral gaps | `3n + 1`, `3n - 1`, `3n + 5` share conjugate transfer operators & Mahler spectra | `Wave10`: `two_adic_sign_involution_conjugacy` |
| **3** | Finite-modulus residue filters & fixed-horizon joining | Blind to cycling `3n + d` maps; no bounded joining horizon | `Wave12RedTeam`: `no_residue_filter_separates` |
| **4** | Finite-depth backward root-tree invariants | Matches non-coalescing graft fixing `c > max(B, 2^71)` | `Wave14RedTeam`: `finite_depth_root_tree_blind` |
| **5** | Nontrivial `k`-automata for `Basin(1)` | Circular: `IsKAutomatic k collatzInd` holds iff trivial indicator | `Wave14RedTeam`: `kAutomatic_iff_trivial_indicator` |
| **6** | Base-6 local CA / blind Lyapunov ranks | Zero-carry locality holds verbatim on `3n - 1` and `5n + 1` | `Wave10RedTeam`: `locality_barrier` |
| **7** | Chamberland Fatou/Julia sign asymmetry alone | `f(x) + λ sin(πx)` flips positive/negative cycle stability at `λπ ≈ 2.075` | `Wave11RedTeam`: `perturbed_fatou_julia_sign_reversal` |
| **8** | Naive ABC triple & single-block Ideal Waring | T8 two-log beats naive ABC by `10^{8169}×`; Waring blind to `3n+5`/`3n+13` | `Wave11/12RedTeam`: `waring_blind_countermodels` |
| **9** | Quotient-gap CRT filter & small-prime evasion | Silent on convergent-close flat corridor; `D ≡ 1 (mod p)` evasion | `Wave14RedTeam`: `crt_gap_filter_systematic_failure` |
| **10** | Reset-color / bounded-lookahead / all-base sync-automatic SRS | `27 → 890` trace kills reset-color; no base-`b` sync-automatic SRS order | `Wave5/33B`: `no_sync_auto_all_base_srs` |
| **11** | Matveev-shape 3-log, pure Method-B `r=4`, fixed-base scalar envelopes | Perron `> 1.41`; finite circuit ceilings even at `2^71` | `Wave14/15`: `three_log_no_gain_over_pair_wall` |
| **12** | Raney all-sign closure, fixed-`r`/`q`, & vacuous `hunbal` exclusions | Logarithmic Raney ceiling `r ≤ 2 log₂(K₀+1) + 1`; unimodularity empties `hunbal` | `Wave16/17RedTeam`: `raney_logarithmic_r_ceiling` |
| **13** | Qualitative `2`-adic escape, Korec `log₂(3)/2` wall, sublinear KL LP (`α < 1`) | Rational `2`-adic density; `3n - 1` has `N^{0.86}` basins; all `3^k` LP `< 1` | `Wave19/22`: `krasikov_lp_all_k_strictly_below_one_real` |
| **14** | Carry-free `𝔽_2[t]` / parity-vector & Monks AP sufficiency alone | `𝔽_2[t]` `3n+b` cycles without divergence; AP transitivity holds on `3n-1`/`5n+1` | `Wave22`: `carry_blindness_barrier`, `ap_sufficiency_basin_mixing_barrier` |
| **15** | Non-overlap critical-drift `S_K/K → log₂ 3` & `Γ_n ≥ 0` / subcritical `ℓ²(n^α)` | `Γ_{13} < 0`; `B` has zero gap on `ℓ²(n^α)` (`α ≤ 1`); finite-support Hardy trap | `Wave35A/B`: `gammaDefect_thirteen_neg`, `subcritical_weighted_l2_no_gap` |
| **16** | Dual-Vise sublinear Raney excursions (`T_0 = o(K)`), absolute Fourier, small-CRT sieves | Full entropy `H(K/S)` survives (`q_21`/`q_43` shutoff); `‖f̂‖_1 ≥ 2^{S/50}`; `log m log log m = o(K)` equidistribution | `Wave29R/36B`: `dual_vise_full_entropy_survival_wall`, `absolute_fourier_exponential_barrier` |
| **17** | `5n + 1` Benford / Sturmian / low-complexity divergence mirror & `c_∞ = ∞` wall | Finite-`c_∞` `5n + 1` orbits mirror Benford/Sturmian verbatim; global Sturmian breaks at `c_∞ = ∞` | `Wave29R`: `five_n_plus_one_benford_and_sturmian_mirror_barrier` |
| **18** *(NEW)* | **Martingale + Haar-mean-`1` + exponential `L^1` + all-`L^q` moments + scalar conservation** | Explicit `3^n`-periodic nonnegative ternary martingale agreeing through depth `13` has `∀ q ≥ 1, sup_n ⟨ρ̃_n^q⟩ < ∞` and `Γ̃_n = D̃_n - C_3`, yet `lim Γ̃_n < 0` | `Wave37B`: `martingale_moment_conservation_barrier` |
| **19** *(NEW — Unconditional)* | **Unconditional `5x + 1` Fine-Scale Mixing / Entropy-Deficit Wall** | Actual quintic Syracuse offset distribution on `ZMod (5^n)` obeys `H_n ≤ n log 4`, chord bound, and antitonicity, forcing `τ_n^(5) ≥ 8 log(5/4)/(5 log 5) > 0` for all `n` | `Wave37B`: `quintic_syracuse_entropy_floor_unconditional` |
| **20** *(NEW)* | **Purely Local Coalescing Phase-Flow Rigidity (Decoupled Binary/Ternary Coordinates)** | Explicit `DecoupledNode` unrolling `-5 → -7 → -5` satisfies exact inverse-transfer, synchronous coalescence, `P(t-1) - P(t) = q(t)`, `∑ |q(t)| < ∞`, `P(t) → 0`, `P(-m) → F > 0`, `2/7 ≤ P(t-1)/P(t) ≤ 11/7`, and `μ_t({u}) ≤ 3/4` | `Wave37B`: `decoupled_phase_flow_countermodel` |

### Strategic Takeaway for Waves 38+

Tests 18, 19, and 20 narrow the surviving attack surface to sharp, non-evasive structural mechanisms:
- **On Divergence:** Tests 18 and 20 prove that *neither* purely ternary moment/conservation inequalities on `ρ_n` *nor* purely local phase-slice laws on `(P(t), q(t), μ_t)` can close `Γ_n → 0`. A genuine No-Divergence proof must exploit the **coupled diagonal integer constraint** simultaneously binding the `2`-adic parity schedule, the `3`-adic residue coordinate, and the positive Archimedean integer height `x ∈ ℕ` (such as Wave 36A's three-coordinate ratio lock `Q(x)/Q(y) ∈ 2^ℤ` coupled with unconditional bounded logarithmic discrepancy and slice-entropy divergence `H(μ_0) = ∞`, or Wave 35B's global electrical Poincaré inequality on the actual integer graph).
- **On Cycles:** Alongside Test 16 (`Wave29R`/`Wave36B`), every surviving cycle reduction must couple exact divisibility `D ∣ C(w)` across global arithmetic invariants (e.g., Wave 35B's `ker J = {0}` or Wave 33A's mod-9 sublinear flow) rather than small-modulus CRT or unweighted `L^1` Fourier inversion.

---

## 7. Wave 37B Formalized Theorem Inventory (`Collatz/Wave37/Wave37RedTeamAndRosettaStone.lean`)

All `15` public theorems compile with `0` errors, `0` warnings, and strictly `[propext, Classical.choice, Quot.sound]`:

| # | Public Theorem | Pillar | What It Formally Proves |
|---:|---|---|---|
| 1 | `collatz_global_equivalences_rosetta_stone` | Pillar 1 | 9-way `List.TFAE` directly uniting frozen `Collatz.Conjecture` with Waves 33A, 34A, 35A (×3), 35B (×2), and 36B |
| 2 | `collatz_no_divergence_rosetta_stone` | Pillar 1 | 6-way `List.TFAE` for the complete No-Divergence half on frozen `Collatz.iter` |
| 3 | `collatz_no_nontrivial_cycles_rosetta_stone` | Pillar 1 | 4-way `List.TFAE` for the complete No-Nontrivial-Cycles half on frozen `Collatz.iter` |
| 4 | `collatz_rosetta_stone_decoupled_bridge` | Pillar 1 | Direct conjunction packaging No-Divergence + No-Cycles split and all eight `Collatz.Conjecture ↔ P_i` equivalences |
| 5 | `quinticPMF_nonneg_and_sum_one` | Pillar 2 | Actual quintic offset law `quinticPMF n` on `ZMod (5^n)` is nonnegative and sums to `1` |
| 6 | `quinticPMF_marginal` | Pillar 2 | Projective marginal consistency `∑_{lift} quinticPMF (n + 1) = quinticPMF n` |
| 7 | `quinticDensity_one_values` | Pillar 2 | Exact depth-`1` quintic density values `ρ_1^{(5)} = (0, 1/3, 2/3, 8/3, 4/3)` |
| 8 | `quintic_offset_entropy_le_n_log_four` | Pillar 2 (Test 19) | Unconditional Shannon entropy upper bound `H_n ≤ n · log 4` |
| 9 | `quintic_conditional_entropy_tv_chord_bound` | Pillar 2 (Test 19) | Unconditional chord bound `log 5 - (H_{n+1} - H_n) ≤ (5 log 5 / 8) · τ_n^{(5)}` |
| 10 | `quintic_tv_antitone` | Pillar 2 (Test 19) | Unconditional transfer-operator `L^1` contraction `τ_m^{(5)} ≤ τ_n^{(5)}` for `n ≤ m` |
| 11 | `quintic_syracuse_entropy_floor_unconditional` | Pillar 2 (Test 19) | 100% unconditional strictly positive floor `∀ n, 8 log(5/4)/(5 log 5) ≤ quinticFineScaleTV n`, closing Wave 35B's caveat |
| 12 | `syrDensity_thirteen_one_ge_one_tenth` | Pillar 3A (Test 18) | Explicit 10-term certificate `1/10 ≤ 17 · 3^{13} / 2^{28} ≤ syrDensity 13 1` |
| 13 | `martingale_moment_conservation_barrier` | Pillar 3A (Test 18) | Explicit ternary-martingale countermodel with depth-`13` agreement, Haar mean `1`, exponential `L^1` decay, uniform `L^q` bounds (`∀ q ≥ 1`), and exact scalar conservation, yet `lim Γ̃_n < 0` |
| 14 | `decoupled_phase_flow_countermodel` | Pillar 3B (Test 20) | Explicit `DecoupledNode` coalescing countermodel satisfying exact inverse transfer, `P(t-1) - P(t) = q(t)`, `∑ |q(t)| < ∞`, `P(t) → 0`, `P(-m) → F > 0`, `2/7 ≤ P(t-1)/P(t) ≤ 11/7`, and `μ_t({u}) ≤ 3/4` |
| 15 | `wave37b_rosetta_stone_and_tests_18_to_20_master` | Capstone | Single axiom-clean synthesis theorem packaging Pillars 1, 2, and 3 |

---

## 8. Verification Log

- **Lean verification:**
  ```bash
  systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 \
    /usr/bin/time -f "ELAPSED=%E MAX_RSS_KB=%M" \
    lake env lean Collatz/Wave37/Wave37RedTeamAndRosettaStone.lean
  ```
  - Exit status: `0`
  - Line count: `5,712` lines (`15` public theorems)
  - Elapsed wall-clock time: `2:08.77`
  - Peak RSS: `8,387,280 KiB` (`8.00 GiB`, strictly `< 9 GiB`)
  - Errors / warnings: `0` / `0`
  - `#print axioms` on all `15/15` public theorems: strictly `[propext, Classical.choice, Quot.sound]`
- **Python verification:**
  ```bash
  python3 scripts/wave37_37b.py
  ```
  - Exit status: `0` (all 13 Wave 30A–36B module audits + frozen `Statement.lean` SHA-256 check + exact numerical verifications of Tests 18, 19, and 20 passed)
