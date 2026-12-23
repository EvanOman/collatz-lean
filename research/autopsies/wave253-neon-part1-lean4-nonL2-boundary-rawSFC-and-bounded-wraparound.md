# Wave 253 Lean 4.36.0 Formalization Summary: `Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay`

## Overview & Build Verification

- **Module namespace:** `Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay`
- **Target module path:** `Collatz/Wave253/NonL2BoundaryAndBoundedWraparoundDecay.lean`
- **Imports:** `Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier`, `Collatz.Wave250.UnconditionalLowerNatDensityB1Pos`
- **Pure-analytic status:** 100% unconditional, zero numerical grid bins, zero computational search tables
- **Metrics:**
  - **LOC:** `3,990`
  - **Public `theorem`s (headline):** `17`
  - **Helper `lemma`s:** `66`
  - **Definitions (`def` / `noncomputable def`):** `23`
- **Compiler verification:** Lean 4.36.0 (`lake env lean`)
  - **Exit code:** `0`
  - **Errors:** `0`
  - **Warnings:** `0`
  - **Compile time:** `53.643s` real (`2m14.918s` user, `3.986s` sys)
  - **Forbidden tokens (`sorry`, `admit`, `native_decide`, custom `axiom`):** `0`
  - **Public hygiene:** `PUB_HYGIENE_CLEAN`

---

## Part 1: Unconditional All-Odd-`q ≥ 3` Non-`L^2` Theorem Through the Critical Boundary & Exponential Raw-`SFC` Disproof

Using `syrDistBiased q ρ m` from `Wave 252A`, the rescaled `L^2` energy is defined as
`syrL2Sq q ρ m := (q : ℝ) ^ m * ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m y) ^ 2`, with centered excess `syrL2Excess q ρ m := syrL2Sq q ρ m - 1` and affine self-correlation `syrAffineCorr q ρ m r`.

| # | Headline Theorem | Line | Statement Summary |
|---|---|---|---|
| 1 | `lemma_syrL2Sq_mono` | 219 | Martingale / conditional-expectation Jensen monotonicity: `syrL2Sq q ρ m ≤ syrL2Sq q ρ (m + 1)` for all odd `q`, `ρ ∈ (0, 1)`, `m : ℕ`. |
| 2 | `lemma_syrL2Sq_cyclic_recurrence` | 626 | Exact spatial cyclic recurrence: `syrL2Excess q ρ (m + 1) = α * syrL2Excess q ρ m + α * ∑' r : ℕ, 2 * (1 - ρ) ^ ((r + 1) * d) * syrAffineCorr q ρ m (r + 1)` where `α = q * ρ / (2 - ρ)` and `d = ordTwo q`. |
| 3 | `lemma_syrL2Sq_exact_diagonal_lower_bound` | 908 | Nonnegativity of affine self-correlations (`0 ≤ syrAffineCorr q ρ m r` for `r ≥ 1`), giving the sharp diagonal lower bound `α * syrL2Excess q ρ m ≤ syrL2Excess q ρ (m + 1)`. |
| 4 | `theorem_biased_non_L2_strict_subcritical` | 934 | For every odd `q ≥ 3` and every `ρ ∈ (2 / (q + 1), 1)` (`α > 1`), `∃ c > 0, ∀ m ≥ 1, c * α ^ m ≤ syrL2Excess q ρ m` and `Tendsto (syrL2Sq q ρ) atTop atTop`. |
| 5 | `theorem_biased_non_L2_critical_boundary` | 1182 | **Exact critical boundary** `ρ = 2 / (q + 1)` (`s = (q + 1) / 2`, `α = 1`, including Collatz `q = 3, ρ = 1/2`): via finitary orthogonal projection at `r = q^k` (`q^k ∣ tShift q (q^k)`, giving `2 * K_k - K_m ≤ J_m(q^k)` for all `m ≥ k`), `Tendsto (syrL2Sq q (2 / ((q : ℝ) + 1))) atTop atTop`. |
| 6 | `theorem_biased_non_L2_all_subcritical_and_critical` | 1261 | Unified theorem: for every odd `q ≥ 3` and every `ρ ∈ [2 / (q + 1), 1)`, `Tendsto (syrL2Sq q ρ) atTop atTop` (`μ_q^{(ρ)} ∉ L^2(ℤ_q)`). |
| 7 | `lemma_fixedSum_shared_prefix_lower_bound` | 1443 | Unconditional shared-prefix Cauchy–Schwarz lower bound on `fixedSumRawL2Sq q ρ r A N` for all odd `q ≥ 3`, `N ≥ r`, `1 ≤ j < r`, `j ≤ A₁ ≤ A - (r - j)`. |
| 8 | `theorem_raw_SFC_exponential_blowup` | 2025 | For every odd `q ≥ 3` and every `s ∈ (s_crit(q), (q + 1) / 2)` (so `ρ = 1 / s`), there exist `c > 0`, `c₁ > 0`, `r₀` such that for all `r ≥ r₀` and `N ≥ r`, `c * r ^ (-5/2) * exp (c₁ * r) ≤ fixedSumRawL2Sq q (1 / s) r (Nat.floor (s * r)) N`. |
| 9 | `corollary_raw_SFC_disproved` | 2358 | Unconditional disproof of every polynomial bound `C * r ^ B` on `fixedSumRawL2Sq q (1 / s) r (Nat.floor (s * r)) r` for all odd `q ≥ 3` and all `s ∈ (s_crit(q), (q + 1) / 2)`. |

---

## Part 2: Deterministic 2-Step Tail Hits, Zero-Wraparound-on-`{1, 2, 3}`, & Unconditional Bounded-Wraparound Exponential Decay

For any `m : ℕ`, `u : ℤ` (`¬ (3 ∣ u)`), and `b : Fin m → ℕ+`, the exact `3`-adic Fourier walk is `walkV m u b t := symMod (u * (invTwoZ (m - t)) ^ S_t) (3 ^ (m - t))`, `walkY m u b t := walkV m u b t / 3 ^ (m - t)`, integer wraparound `wrapK m u b i := (2 ^ b_i * v_{i+1} - v_i) / 3 ^ (m - 1 - i)` obeying `2 ^ b_i * y_{i+1} - 3 * y_i = k_i`, and `wrapCount m u b := #{t ∈ [1, m - 2] : k_t ≠ 0}` under the i.i.d. `Geom(1/2)` product law `geomProb`.

| # | Headline Theorem | Line | Statement Summary |
|---|---|---|---|
| 10 | `theorem_deterministic_two_step_tail_hits` | 2600 | For every `m ≥ 2`, `3 ∤ u`, and `b : Fin m → ℕ+`: `|walkY m u b (m - 1)| = 1 / 3`, `|wrapK m u b ⟨m - 1, _⟩| = 1`, and `1 / 9 ≤ |walkY m u b (m - 2)|` (`> 1 / 12`), proving both final steps are 100% deterministic hits. |
| 11 | `theorem_zero_wraparound_on_123` | 2642 | Whenever `|walkY m u b i| < 1 / 12`, `|walkY m u b (i + 1)| < 1 / 12`, and `(b i : ℕ) ≤ 3`, `wrapK m u b i = 0` identically and `2 ^ (b i) * y_{i+1} = 3 * y_i` exact in `ℝ`. |
| 12 | `theorem_telescoping_wraparound_identity` | 2674 | Exact telescoping identity: `-walkV m u b 0 = ∑ i : Fin m, 3 ^ (m - 1 - i) * 2 ^ S_i * wrapK m u b i` (and exact `-symMod u (3 ^ m)` form). |
| 13 | `theorem_telescoping_wraparound_identity_sym` | 2717 | Symmetric-range corollary: whenever `-(3 ^ m) < 2 * u < 3 ^ m`, `-u = ∑ i : Fin m, 3 ^ (m - 1 - i) * 2 ^ S_i * wrapK m u b i`. |
| 14 | `theorem_hit_independent_zero_wraparound_segment_cap` | 2732 | On every zero-wraparound interval `[a, c)` (`a ≤ c ≤ m - 2`, `∀ i ∈ [a, c), wrapK = 0`): `2 ^ (S_c - S_a) * v_c = v_a` in `ℤ`, `2 ^ (S_c - S_a + 1) < 3 ^ (m - a)`, and `S_c - S_a < (m - a) * log₂ 3 - 1`. |
| 15 | `theorem_cSeq_pos_and_strictAnti` | 2947 | For the exact closed-form rate sequence `cSeq 0 = IGeom (log₂ 3)`, `cSeq (r + 1) = cSeq r - log₂ 3 * log ((1 + exp (cSeq r)) / 2)`: `0 < cSeq r`, `cSeq (r + 1) ≤ cSeq r / 4`, `cSeq (r + 1) < cSeq r`, and `cSeq r ≤ cSeq 0 / 4 ^ r` for every `r : ℕ`. |
| 16 | `theorem_unconditional_zero_wraparound_exp_decay` | 3440 | Proved via exact Negative-Binomial binomial-tail identity + Harmonic-Pascal majorant (`L ≥ 5`) + exact finite checks (`m = 2..6`): `1 / 20 < cSeq 0` and for every `m ≥ 3`, `3 ∤ u`, `geomProb m (wrapCount m u · = 0) ≤ exp (-cSeq 0 * (m - 2))`. |
| 17 | `theorem_unconditional_bounded_wraparound_exp_decay` | 3909 | Proved via exact `r`-subset splitting at `i₁ = T.min'`, Markov MGF at `t = 2 / (1 + exp (cSeq r))` canceling `L₀` identically, and union bound over `Finset.powersetCard r`: for every `r : ℕ`, `m ≥ r + 3`, `3 ∤ u`, `geomProb m (wrapCount m u · = r) ≤ choose (m - 2) r * 2 ^ r * exp (-cSeq r * (m - r - 2))`. |

---

## Exact `#print axioms` Output (All 17 Headline Theorems)

```text
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_syrL2Sq_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_syrL2Sq_cyclic_recurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_syrL2Sq_exact_diagonal_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_biased_non_L2_strict_subcritical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_biased_non_L2_critical_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_biased_non_L2_all_subcritical_and_critical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_fixedSum_shared_prefix_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_raw_SFC_exponential_blowup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.corollary_raw_SFC_disproved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_deterministic_two_step_tail_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_zero_wraparound_on_123' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_telescoping_wraparound_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_telescoping_wraparound_identity_sym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_hit_independent_zero_wraparound_segment_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_cSeq_pos_and_strictAnti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_unconditional_zero_wraparound_exp_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_unconditional_bounded_wraparound_exp_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
