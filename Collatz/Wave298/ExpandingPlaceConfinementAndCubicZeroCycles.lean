import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 298, Module 2: Expanding-Embedding Confinement (`Prop U` / `Prop U′`) & Unconditional
# Zero Nonzero Cycles on Cubic `ℤ[β]` (`Cor C3`) with Sharp `ℤ[√3]` Contrast

This module formalizes `cycle-algebra` Wave 294-CA-8 (`Prop U`, `Prop U′`, `Cor C3`; independently
cross-refereed by `operator-atlas` and `polynomial-higher-dim`) in complete, self-contained,
zero-axiom Lean 4:

1. **`theorem_propU_expanding_embedding_confinement`**:
   Over ANY commutative ring `O` with an embedding `s : O →+* ℂ` where `0 < ‖s π‖ < 1`
   (`c := 1 / ‖s π‖ > 1`, `r* := c / (p * c - 1)` for `p ≥ 2`):
   - strict escape `r* < ‖s z‖ → ‖s z‖ < ‖s (T z)‖`;
   - uniform confinement `‖s (T^[t] z)‖ ≤ r*` along every periodic orbit;
   - archimedean lower bound `1 ≤ |r (T^[t] z)| * r* ^ e` for every nonzero periodic point whenever
     `1 ≤ |r w| * ‖s w‖ ^ e` on `O \ {0}`.
2. **`theorem_propU_prime_cycle_shell_and_minimum_bounds`**:
   For ANY nonzero cycle `T^[S] z = z` (`S ≥ 1`) with `1 < |r π|`:
   - `K ≥ 1` odd steps and exact cycle product `(r π) ^ S = p ^ K * ∏_{t odd} (1 + 1 / (p * r (z_t)))`;
   - minimum bounds (handling BOTH positive and negative `r(z_t)` branches):
     `|r π| ^ S ≤ (p + 1 / m) ^ K`, `Δ ≤ (1 + 1 / (p * m)) ^ K - 1`, and
     `m * (p * Real.log (1 + Δ)) ≤ K` where `Δ = ||r π|^S / p^K - 1|`;
   - **General Zero-Cycle Criterion**: if `p + r* ^ e < |r π|`, then NO nonzero cycle exists for
     any period `S ≥ 1`.
3. **`theorem_cubic_Zbeta_structure_and_exact_norm_product`**:
   Constructs the cubic order `ℤ[β]` (`β³ = 2 β² + 3 β + 2`, `π = 1 + β`, norm `2`), exact
   Collatz map `T_cubic p`, real embedding `rBeta`, complex embedding `sBeta`, and integer norm
   `normBeta`, proving:
   - `4.152 < rBeta piBeta < 4.153` and `‖sBeta piBeta‖ ^ 2 = 2 / rBeta piBeta` (`0.6939 < ‖sBeta piBeta‖ < 0.6941`);
   - exact algebraic product identity `|(normBeta z : ℝ)| = |rBeta z| * ‖sBeta z‖ ^ 2`;
   - `z ≠ 0 → 1 ≤ |(normBeta z : ℝ)|` (via mod-`5` irreducibility descent on `normBeta`).
4. **`theorem_corC3_cubic_Zbeta_p3_zero_nonzero_cycles_and_quad_contrast`**:
   - **Corollary C3:** On cubic `ℤ[β]` with `π = 1 + β` and `p = 3`, there are **ZERO nonzero cycles**
     for ALL periods `S ≥ 1` (`∀ z ≠ 0, ∀ S ≥ 1, (T_cubic 3)^[S] z ≠ z`).
   - **Sharpness Contrast on `ℤ[√3]`, `p = 3`:** Constructs `QuadZSqrt3` (`π = 1 + √3`, norm `-2`),
     proves Proposition U confinement for all periodic points, AND exhibits the exact nonzero fixed
     point `z₀ = -2 - √3` (`T_quad 3 z₀ = z₀`).

**Honest scope note:** These are algebraic control-ring theorems (`ℤ[β]` and `ℤ[√3]`); they do **not**
exclude integer Collatz cycles and `Collatz.Conjecture` remains **OPEN**.
-/

set_option maxHeartbeats 600000

namespace Collatz.Wave298.ExpandingPlaceConfinementAndCubicZeroCycles

open scoped BigOperators

/-! ============================================================================================
## SECTION 1 — PROPOSITION U (EXPANDING-EMBEDDING CONFINEMENT)
============================================================================================ -/

/-- **Headline Theorem 1 (`theorem_propU_expanding_embedding_confinement`):**
For ANY commutative ring `O`, ring homomorphism `s : O →+* ℂ`, element `π : O` with
`0 < ‖s π‖ < 1`, integer `p ≥ 2`, and map `T : O → O` satisfying `π * T z = z ∨ π * T z = p * z + 1`:
setting `c := 1 / ‖s π‖` and `r* := c / (p * c - 1)`:
1. `1 < c`, `0 < r*`, and `r* < ‖s z‖ → ‖s z‖ < ‖s (T z)‖` (strict escape).
2. Every periodic point `T^[S] z = z` (`S ≥ 1`) satisfies `‖s (T^[t] z)‖ ≤ r*` for all `t`.
3. If `T 0 = 0`, `r : O →+* ℝ`, and `e : ℕ` satisfy `∀ w ≠ 0, 1 ≤ |r w| * ‖s w‖ ^ e`, then every
   nonzero periodic point `z ≠ 0` (`T^[S] z = z`, `S ≥ 1`) satisfies
   `1 ≤ |r (T^[t] z)| * r* ^ e` for all `t`. -/
theorem theorem_propU_expanding_embedding_confinement
    {O : Type*} [CommRing O] (s : O →+* ℂ) (π : O) (p : ℕ) (hp : 2 ≤ p)
    (T : O → O) (hT : ∀ z : O, π * T z = z ∨ π * T z = (p : O) * z + 1)
    (hspi_pos : 0 < ‖s π‖) (hspi_lt1 : ‖s π‖ < 1) :
    let c : ℝ := 1 / ‖s π‖
    let rstar : ℝ := c / ((p : ℝ) * c - 1)
    (1 < c ∧ 0 < rstar) ∧
    (∀ z : O, rstar < ‖s z‖ → ‖s z‖ < ‖s (T z)‖) ∧
    (∀ (z : O) (S : ℕ), 1 ≤ S → T^[S] z = z → ∀ t : ℕ, ‖s (T^[t] z)‖ ≤ rstar) ∧
    (∀ (r : O →+* ℝ) (e : ℕ), T 0 = 0 → (∀ w : O, w ≠ 0 → 1 ≤ |r w| * ‖s w‖ ^ e) →
      ∀ (z : O) (S : ℕ), z ≠ 0 → 1 ≤ S → T^[S] z = z →
        ∀ t : ℕ, 1 ≤ |r (T^[t] z)| * rstar ^ e) := by
  intro c rstar
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hc_gt1 : 1 < c := by
    dsimp only [c]
    rw [one_lt_div hspi_pos]
    exact hspi_lt1
  have hden_pos : 0 < (p : ℝ) * c - 1 := by nlinarith
  have hrstar_pos : 0 < rstar := div_pos (by linarith) hden_pos
  have hescape : ∀ z : O, rstar < ‖s z‖ → ‖s z‖ < ‖s (T z)‖ := by
    intro z hz
    have hz_pos : 0 < ‖s z‖ := lt_trans hrstar_pos hz
    have hmul : ((p : ℝ) * c - 1) * ‖s z‖ > c := by
      have h1 := (div_lt_iff₀ hden_pos).mp hz
      linarith
    rcases hT z with hev | hodd
    · have hnorm : ‖s π‖ * ‖s (T z)‖ = ‖s z‖ := by
        rw [← norm_mul, ← map_mul, hev]
      have hTz : ‖s (T z)‖ = c * ‖s z‖ := by
        dsimp only [c]
        field_simp [ne_of_gt hspi_pos]
        linarith
      rw [hTz]
      nlinarith
    · have hnorm : ‖s π‖ * ‖s (T z)‖ = ‖(p : ℂ) * s z + 1‖ := by
        rw [← norm_mul, ← map_mul, hodd, map_add, map_mul, map_natCast, map_one]
      have htri : (p : ℝ) * ‖s z‖ - 1 ≤ ‖(p : ℂ) * s z + 1‖ := by
        have h1 : ‖(p : ℂ) * s z‖ ≤ ‖(p : ℂ) * s z + 1‖ + ‖(-1 : ℂ)‖ := by
          have := norm_add_le ((p : ℂ) * s z + 1) (-1 : ℂ)
          simpa using this
        have h2 : ‖(p : ℂ) * s z‖ = (p : ℝ) * ‖s z‖ := by
          rw [norm_mul, Complex.norm_natCast]
        have h3 : ‖(-1 : ℂ)‖ = 1 := by simp
        linarith
      have hTz_ge : c * ((p : ℝ) * ‖s z‖ - 1) ≤ ‖s (T z)‖ := by
        have h1 : ‖s π‖ * (c * ((p : ℝ) * ‖s z‖ - 1)) ≤ ‖s π‖ * ‖s (T z)‖ := by
          have hc_mul : ‖s π‖ * c = 1 := by
            dsimp only [c]; field_simp [ne_of_gt hspi_pos]
          calc ‖s π‖ * (c * ((p : ℝ) * ‖s z‖ - 1))
              = (‖s π‖ * c) * ((p : ℝ) * ‖s z‖ - 1) := by ring
            _ = (p : ℝ) * ‖s z‖ - 1 := by rw [hc_mul, one_mul]
            _ ≤ ‖(p : ℂ) * s z + 1‖ := htri
            _ = ‖s π‖ * ‖s (T z)‖ := hnorm.symm
        exact le_of_mul_le_mul_left h1 hspi_pos
      linarith
  have hper_le : ∀ (z : O) (S : ℕ), 1 ≤ S → T^[S] z = z → ∀ t : ℕ, ‖s (T^[t] z)‖ ≤ rstar := by
    intro z S hS1 hper t
    by_contra hgt
    push Not at hgt
    -- Induction: for all `k ≥ 1`, `rstar < ‖s (T^[t] z)‖ < ‖s (T^[t + k] z)‖`.
    have hstrict : ∀ k : ℕ, 1 ≤ k → ‖s (T^[t] z)‖ < ‖s (T^[t + k] z)‖ := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          rw [show t + (0 + 1) = t + 1 by omega, Function.iterate_succ_apply']
          exact hescape _ hgt
        | succ k' =>
          have hprev := ih (by omega)
          have hgt' : rstar < ‖s (T^[t + (k' + 1)] z)‖ := lt_trans hgt hprev
          have hnext := hescape _ hgt'
          rw [show t + (k' + 1 + 1) = (t + (k' + 1)) + 1 by omega, Function.iterate_succ_apply']
          exact lt_trans hprev hnext
    have hS := hstrict S hS1
    have hcyc : T^[t + S] z = T^[t] z := by
      rw [Function.iterate_add_apply, hper]
    rw [hcyc] at hS
    exact lt_irrefl _ hS
  refine ⟨⟨hc_gt1, hrstar_pos⟩, hescape, hper_le, ?_⟩
  intro r e hT0 hnorm_lb z S hz_ne hS1 hper t
  have hzero_stay : ∀ k : ℕ, T^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hT0]
  have hTz_ne : T^[t] z ≠ 0 := by
    intro h0
    have hmul : ∀ q : ℕ, T^[q * S] z = z := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    have hrem : (t + 1) * S ≥ t := by nlinarith
    have h1 : T^[(t + 1) * S] z = T^[(t + 1) * S - t] (T^[t] z) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrem]
    rw [hmul (t + 1), h0, hzero_stay] at h1
    exact hz_ne h1
  have h1 := hnorm_lb (T^[t] z) hTz_ne
  have hs_le : ‖s (T^[t] z)‖ ≤ rstar := hper_le z S hS1 hper t
  have hpow_le : ‖s (T^[t] z)‖ ^ e ≤ rstar ^ e :=
    pow_le_pow_left₀ (norm_nonneg _) hs_le e
  exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))

/-! ============================================================================================
## SECTION 2 — PROPOSITION U′ (SHELL / MINIMUM BOUNDS & GENERAL ZERO-CYCLE CRITERION)
============================================================================================ -/

private lemma bernoulli_sub {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (1 - ((k : ℝ) + 1) * u) ≤ (1 - (k : ℝ) * u) * (1 - u) := by
      have : (1 - (k : ℝ) * u) * (1 - u) - (1 - ((k : ℝ) + 1) * u) = (k : ℝ) * u ^ 2 := by ring
      have hsq : 0 ≤ (k : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)
      linarith
    exact le_trans h2 h1

private lemma bernoulli_add {u : ℝ} (hu0 : 0 ≤ u) :
    ∀ k : ℕ, 1 + (k : ℝ) * u ≤ (1 + u) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 + (k : ℝ) * u) * (1 + u) ≤ (1 + u) ^ k * (1 + u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 + ((k : ℝ) + 1) * u ≤ (1 + (k : ℝ) * u) * (1 + u) := by
      have : (1 + (k : ℝ) * u) * (1 + u) - (1 + ((k : ℝ) + 1) * u) = (k : ℝ) * u ^ 2 := by ring
      have hsq : 0 ≤ (k : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)
      linarith
    exact le_trans h2 h1

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := le_trans hfa hle_a
    calc f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hle_a hps_nn
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left hps_le hga

/-- **Headline Theorem 2 (`theorem_propU_prime_cycle_shell_and_minimum_bounds`):**
Over ANY commutative ring `O` with real embedding `r : O →+* ℝ`, `1 < |r π|`, `p ≥ 2`, `T 0 = 0`,
`∀ w ≠ 0, r w ≠ 0`, and odd/even step specification `isOdd`:
1. For every nonzero cycle `z ≠ 0`, `T^[S] z = z` (`S ≥ 1`), with `oddSet := (Finset.range S).filter (fun t => isOdd (T^[t] z))` and `K := oddSet.card`:
   - `1 ≤ K` and `K ≤ S`;
   - exact cycle product identity `(r π) ^ S = (p : ℝ) ^ K * ∏ t ∈ oddSet, (1 + 1 / ((p : ℝ) * r (T^[t] z)))`;
   - for any positive lower bound `m > 0` with `∀ t ∈ oddSet, m ≤ |r (T^[t] z)|` and
     `Δ := |(|r π| ^ S / (p : ℝ) ^ K) - 1|`:
     `|r π| ^ S ≤ ((p : ℝ) + 1 / m) ^ K`, `Δ ≤ (1 + 1 / ((p : ℝ) * m)) ^ K - 1`, and
     `m * ((p : ℝ) * Real.log (1 + Δ)) ≤ (K : ℝ)` (covering both positive and negative `r(z_t)`!).
2. **General Zero-Cycle Criterion:** If in addition `s : O →+* ℂ` has `0 < ‖s π‖ < 1`,
   `∀ w ≠ 0, 1 ≤ |r w| * ‖s w‖ ^ e`, and `(p : ℝ) + ((1 / ‖s π‖) / ((p : ℝ) * (1 / ‖s π‖) - 1)) ^ e < |r π|`,
   then **NO nonzero cycle exists** for ANY period `S ≥ 1`! -/
theorem theorem_propU_prime_cycle_shell_and_minimum_bounds
    {O : Type*} [CommRing O] (r : O →+* ℝ) (π : O) (p : ℕ) (hp : 2 ≤ p)
    (T : O → O) (isOdd : O → Prop) [DecidablePred isOdd]
    (hT0 : T 0 = 0)
    (hTev : ∀ z : O, ¬ isOdd z → π * T z = z)
    (hTodd : ∀ z : O, isOdd z → π * T z = (p : O) * z + 1)
    (hr_inj : ∀ w : O, w ≠ 0 → r w ≠ 0)
    (hrpi_gt1 : 1 < |r π|) :
    (∀ (z : O) (S : ℕ), z ≠ 0 → 1 ≤ S → T^[S] z = z →
      let oddSet := (Finset.range S).filter (fun t => isOdd (T^[t] z))
      let K := oddSet.card
      1 ≤ K ∧ K ≤ S ∧
      (r π) ^ S = (p : ℝ) ^ K * ∏ t ∈ oddSet, (1 + 1 / ((p : ℝ) * r (T^[t] z))) ∧
      (∀ m : ℝ, 0 < m → (∀ t ∈ oddSet, m ≤ |r (T^[t] z)|) →
        let Δ := |(|r π| ^ S / (p : ℝ) ^ K) - 1|
        |r π| ^ S ≤ ((p : ℝ) + 1 / m) ^ K ∧
        Δ ≤ (1 + 1 / ((p : ℝ) * m)) ^ K - 1 ∧
        m * ((p : ℝ) * Real.log (1 + Δ)) ≤ (K : ℝ))) ∧
    (∀ (s : O →+* ℂ) (e : ℕ), 0 < ‖s π‖ → ‖s π‖ < 1 →
      (∀ w : O, w ≠ 0 → 1 ≤ |r w| * ‖s w‖ ^ e) →
      (p : ℝ) + ((1 / ‖s π‖) / ((p : ℝ) * (1 / ‖s π‖) - 1)) ^ e < |r π| →
      ∀ (z : O) (S : ℕ), z ≠ 0 → 1 ≤ S → T^[S] z ≠ z) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hpart1 : ∀ (z : O) (S : ℕ), z ≠ 0 → 1 ≤ S → T^[S] z = z →
      let oddSet := (Finset.range S).filter (fun t => isOdd (T^[t] z))
      let K := oddSet.card
      1 ≤ K ∧ K ≤ S ∧
      (r π) ^ S = (p : ℝ) ^ K * ∏ t ∈ oddSet, (1 + 1 / ((p : ℝ) * r (T^[t] z))) ∧
      (∀ m : ℝ, 0 < m → (∀ t ∈ oddSet, m ≤ |r (T^[t] z)|) →
        let Δ := |(|r π| ^ S / (p : ℝ) ^ K) - 1|
        |r π| ^ S ≤ ((p : ℝ) + 1 / m) ^ K ∧
        Δ ≤ (1 + 1 / ((p : ℝ) * m)) ^ K - 1 ∧
        m * ((p : ℝ) * Real.log (1 + Δ)) ≤ (K : ℝ)) := by
    intro z S hz_ne hS1 hper oddSet K
    have hzero_stay : ∀ k : ℕ, T^[k] 0 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, hT0]
    have hTz_ne : ∀ t : ℕ, T^[t] z ≠ 0 := by
      intro t h0
      have hmul : ∀ q : ℕ, T^[q * S] z = z := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
      have hrem : (t + 1) * S ≥ t := by nlinarith
      have h1 : T^[(t + 1) * S] z = T^[(t + 1) * S - t] (T^[t] z) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrem]
      rw [hmul (t + 1), h0, hzero_stay] at h1
      exact hz_ne h1
    have hrTz_ne : ∀ t : ℕ, r (T^[t] z) ≠ 0 := fun t => hr_inj _ (hTz_ne t)
    have hK_le : K ≤ S := le_trans (Finset.card_filter_le _ _) (by simp)
    -- Step-by-step product identity over `t ∈ Finset.range S`.
    have hstep : ∀ t ∈ Finset.range S,
        r π * r (T^[t + 1] z) =
          r (T^[t] z) * (if isOdd (T^[t] z) then (p : ℝ) * (1 + 1 / ((p : ℝ) * r (T^[t] z))) else 1) := by
      intro t _
      rw [Function.iterate_succ_apply', ← map_mul]
      by_cases ho : isOdd (T^[t] z)
      · rw [hTodd _ ho, map_add, map_mul, map_natCast, map_one]
        simp only [ho, ↓reduceIte]
        have hr0 : r (T^[t] z) ≠ 0 := hrTz_ne t
        field_simp [ne_of_gt hp_pos, hr0]
      · rw [hTev _ ho]
        simp only [ho, ↓reduceIte, mul_one]
    have hprod_eq : ∏ t ∈ Finset.range S, (r π * r (T^[t + 1] z)) =
        ∏ t ∈ Finset.range S,
          (r (T^[t] z) * (if isOdd (T^[t] z) then (p : ℝ) * (1 + 1 / ((p : ℝ) * r (T^[t] z))) else 1)) :=
      Finset.prod_congr rfl hstep
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib] at hprod_eq
    have hshift : ∏ t ∈ Finset.range S, r (T^[t + 1] z) = ∏ t ∈ Finset.range S, r (T^[t] z) := by
      have hS_eq : S = (S - 1) + 1 := by omega
      conv_lhs => rw [hS_eq, Finset.prod_range_succ]
      conv_rhs => rw [hS_eq, Finset.prod_range_succ']
      have hlast : T^[(S - 1) + 1] z = T^[0] z := by rw [← hS_eq, hper]; rfl
      rw [hlast, mul_comm]
    have hprod_ne : ∏ t ∈ Finset.range S, r (T^[t] z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => hrTz_ne t
    rw [hshift] at hprod_eq
    have hfactor_eq : (r π) ^ S =
        ∏ t ∈ Finset.range S, (if isOdd (T^[t] z) then (p : ℝ) * (1 + 1 / ((p : ℝ) * r (T^[t] z))) else 1) :=
      mul_right_cancel₀ hprod_ne (by linarith)
    have hprod_filter :
        ∏ t ∈ Finset.range S, (if isOdd (T^[t] z) then (p : ℝ) * (1 + 1 / ((p : ℝ) * r (T^[t] z))) else 1) =
        (p : ℝ) ^ K * ∏ t ∈ oddSet, (1 + 1 / ((p : ℝ) * r (T^[t] z))) := by
      rw [← Finset.prod_filter]
      change ∏ t ∈ oddSet, ((p : ℝ) * (1 + 1 / ((p : ℝ) * r (T^[t] z)))) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcycle_id : (r π) ^ S = (p : ℝ) ^ K * ∏ t ∈ oddSet, (1 + 1 / ((p : ℝ) * r (T^[t] z))) := by
      rw [hfactor_eq, hprod_filter]
    have hK_ge1 : 1 ≤ K := by
      by_contra hK0
      have hKe : K = 0 := by omega
      have hodd_emp : oddSet = ∅ := Finset.card_eq_zero.mp hKe
      rw [hKe, hodd_emp, pow_zero, Finset.prod_empty, mul_one] at hcycle_id
      have habs := congrArg abs hcycle_id
      rw [abs_pow, abs_one] at habs
      have hgt1 : 1 < |r π| ^ S := one_lt_pow₀ hrpi_gt1 (by omega)
      linarith
    refine ⟨hK_ge1, hK_le, hcycle_id, ?_⟩
    intro m hm_pos hm_le Δ
    have hpm_pos : 0 < (p : ℝ) * m := mul_pos hp_pos hm_pos
    have hratio_abs : |r π| ^ S / (p : ℝ) ^ K =
        ∏ t ∈ oddSet, |1 + 1 / ((p : ℝ) * r (T^[t] z))| := by
      have habs := congrArg abs hcycle_id
      rw [abs_pow, abs_mul, abs_pow, abs_of_pos hp_pos, Finset.abs_prod] at habs
      rw [habs, mul_div_cancel_left₀ _ (by positivity)]
    have hterm_ub : ∀ t ∈ oddSet, |1 + 1 / ((p : ℝ) * r (T^[t] z))| ≤ 1 + 1 / ((p : ℝ) * m) := by
      intro t ht
      have h1 : |1 + 1 / ((p : ℝ) * r (T^[t] z))| ≤ |1| + |1 / ((p : ℝ) * r (T^[t] z))| :=
        abs_add_le _ _
      rw [abs_one, abs_div, abs_one, abs_mul, abs_of_pos hp_pos] at h1
      have h2 : 1 / ((p : ℝ) * |r (T^[t] z)|) ≤ 1 / ((p : ℝ) * m) :=
        one_div_le_one_div_of_le hpm_pos (mul_le_mul_of_nonneg_left (hm_le t ht) hp_pos.le)
      linarith
    have hratio_ub : |r π| ^ S / (p : ℝ) ^ K ≤ (1 + 1 / ((p : ℝ) * m)) ^ K := by
      rw [hratio_abs]
      calc ∏ t ∈ oddSet, |1 + 1 / ((p : ℝ) * r (T^[t] z))|
          ≤ ∏ _t ∈ oddSet, (1 + 1 / ((p : ℝ) * m)) :=
            prod_le_prod_of_nonneg oddSet (fun t _ => abs_nonneg _) hterm_ub
        _ = (1 + 1 / ((p : ℝ) * m)) ^ K := by rw [Finset.prod_const]
    have hpiS_ub : |r π| ^ S ≤ ((p : ℝ) + 1 / m) ^ K := by
      have h1 : |r π| ^ S ≤ (1 + 1 / ((p : ℝ) * m)) ^ K * (p : ℝ) ^ K :=
        (div_le_iff₀ (show (0 : ℝ) < (p : ℝ) ^ K by positivity)).mp hratio_ub
      have h2 : (1 + 1 / ((p : ℝ) * m)) ^ K * (p : ℝ) ^ K = ((p : ℝ) + 1 / m) ^ K := by
        rw [← mul_pow]
        congr 1
        field_simp [ne_of_gt hp_pos, ne_of_gt hm_pos]
      linarith
    have hΔ_nn : 0 ≤ Δ := abs_nonneg _
    have hΔ_bd_and_log : Δ ≤ (1 + 1 / ((p : ℝ) * m)) ^ K - 1 ∧ m * ((p : ℝ) * Real.log (1 + Δ)) ≤ (K : ℝ) := by
      by_cases hge1 : 1 ≤ |r π| ^ S / (p : ℝ) ^ K
      · -- Upper branch (`|r π|^S ≥ p^K`)
        have hΔ_eq : Δ = |r π| ^ S / (p : ℝ) ^ K - 1 := abs_of_nonneg (by linarith)
        have h1 : Δ ≤ (1 + 1 / ((p : ℝ) * m)) ^ K - 1 := by linarith
        have hlog1 : Real.log (1 + Δ) ≤ (K : ℝ) * Real.log (1 + 1 / ((p : ℝ) * m)) := by
          have hle : 1 + Δ ≤ (1 + 1 / ((p : ℝ) * m)) ^ K := by linarith
          have hlg := Real.log_le_log (by linarith) hle
          rwa [Real.log_pow] at hlg
        have hlog2 : Real.log (1 + 1 / ((p : ℝ) * m)) ≤ 1 / ((p : ℝ) * m) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((p : ℝ) * m) by positivity)
          linarith
        have hlog3 : Real.log (1 + Δ) ≤ (K : ℝ) / ((p : ℝ) * m) := by
          calc Real.log (1 + Δ) ≤ (K : ℝ) * Real.log (1 + 1 / ((p : ℝ) * m)) := hlog1
            _ ≤ (K : ℝ) * (1 / ((p : ℝ) * m)) := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg K)
            _ = (K : ℝ) / ((p : ℝ) * m) := by ring
        have hlog4 : m * ((p : ℝ) * Real.log (1 + Δ)) ≤ (K : ℝ) := by
          have := (le_div_iff₀ hpm_pos).mp hlog3
          linarith
        exact ⟨h1, hlog4⟩
      · -- Lower branch (`|r π|^S < p^K`): `1 - Δ ≥ 1 - K / (p * m)`, so `Δ ≤ K / (p * m)`.
        push Not at hge1
        have hΔ_eq : Δ = 1 - |r π| ^ S / (p : ℝ) ^ K := by
          dsimp only [Δ]
          rw [abs_of_neg (by linarith)]
          ring
        have hΔ_le_lin : Δ ≤ (K : ℝ) / ((p : ℝ) * m) := by
          by_cases hu1 : 1 / ((p : ℝ) * m) ≤ 1
          · have hterm_lb : ∀ t ∈ oddSet, 1 - 1 / ((p : ℝ) * m) ≤ |1 + 1 / ((p : ℝ) * r (T^[t] z))| := by
              intro t ht
              have h1 : |1| - |1 / ((p : ℝ) * r (T^[t] z))| ≤ |1 + 1 / ((p : ℝ) * r (T^[t] z))| := by
                have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(1 / ((p : ℝ) * r (T^[t] z))))
                simpa [sub_neg_eq_add, abs_neg] using this
              rw [abs_one, abs_div, abs_one, abs_mul, abs_of_pos hp_pos] at h1
              have h2 : 1 / ((p : ℝ) * |r (T^[t] z)|) ≤ 1 / ((p : ℝ) * m) :=
                one_div_le_one_div_of_le hpm_pos (mul_le_mul_of_nonneg_left (hm_le t ht) hp_pos.le)
              linarith
            have hratio_lb : (1 - 1 / ((p : ℝ) * m)) ^ K ≤ |r π| ^ S / (p : ℝ) ^ K := by
              rw [hratio_abs]
              calc (1 - 1 / ((p : ℝ) * m)) ^ K
                  = ∏ _t ∈ oddSet, (1 - 1 / ((p : ℝ) * m)) := by rw [Finset.prod_const]
                _ ≤ ∏ t ∈ oddSet, |1 + 1 / ((p : ℝ) * r (T^[t] z))| :=
                    prod_le_prod_of_nonneg oddSet (fun _ _ => by linarith) hterm_lb
            have hbern := bernoulli_sub (show (0 : ℝ) ≤ 1 / ((p : ℝ) * m) by positivity) hu1 K
            have hKmul : (K : ℝ) * (1 / ((p : ℝ) * m)) = (K : ℝ) / ((p : ℝ) * m) := by ring
            linarith
          · push Not at hu1
            have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
            have hΔ_lt1 : Δ ≤ 1 := by
              have : (0 : ℝ) ≤ |r π| ^ S / (p : ℝ) ^ K := by positivity
              linarith
            have h1le : (1 : ℝ) ≤ (K : ℝ) * (1 / ((p : ℝ) * m)) := by nlinarith
            have hKmul : (K : ℝ) * (1 / ((p : ℝ) * m)) = (K : ℝ) / ((p : ℝ) * m) := by ring
            linarith
        have hbern_add := bernoulli_add (show (0 : ℝ) ≤ 1 / ((p : ℝ) * m) by positivity) K
        have hKmul : (K : ℝ) * (1 / ((p : ℝ) * m)) = (K : ℝ) / ((p : ℝ) * m) := by ring
        have h1 : Δ ≤ (1 + 1 / ((p : ℝ) * m)) ^ K - 1 := by linarith
        have hlog_le : Real.log (1 + Δ) ≤ Δ := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Δ by linarith)
          linarith
        have hlog4 : m * ((p : ℝ) * Real.log (1 + Δ)) ≤ (K : ℝ) := by
          have h2 : Real.log (1 + Δ) ≤ (K : ℝ) / ((p : ℝ) * m) := le_trans hlog_le hΔ_le_lin
          have h3 := (le_div_iff₀ hpm_pos).mp h2
          linarith
        exact ⟨h1, hlog4⟩
    exact ⟨hpiS_ub, hΔ_bd_and_log.1, hΔ_bd_and_log.2⟩
  refine ⟨hpart1, ?_⟩
  -- Part 2: General Zero-Cycle Criterion (`p + r*^e < |r π|`)
  intro s e hspi_pos hspi_lt1 hnorm_lb hcrit z S hz_ne hS1 hper
  have hT_disj : ∀ w : O, π * T w = w ∨ π * T w = (p : O) * w + 1 := fun w => by
    by_cases ho : isOdd w
    · exact Or.inr (hTodd w ho)
    · exact Or.inl (hTev w ho)
  obtain ⟨⟨_, hrstar_pos⟩, _, _, hlb_r⟩ :=
    theorem_propU_expanding_embedding_confinement s π p hp T hT_disj hspi_pos hspi_lt1
  set rstar : ℝ := (1 / ‖s π‖) / ((p : ℝ) * (1 / ‖s π‖) - 1)
  have hrstar_e_pos : 0 < rstar ^ e := pow_pos hrstar_pos e
  obtain ⟨hK1, hKS, _, hbounds⟩ := hpart1 z S hz_ne hS1 hper
  set m : ℝ := 1 / rstar ^ e
  have hm_pos : 0 < m := div_pos one_pos hrstar_e_pos
  have hm_le : ∀ t ∈ (Finset.range S).filter (fun t => isOdd (T^[t] z)), m ≤ |r (T^[t] z)| := by
    intro t _
    have h1 : 1 ≤ |r (T^[t] z)| * rstar ^ e := hlb_r r e hT0 hnorm_lb z S hz_ne hS1 hper t
    exact (div_le_iff₀ hrstar_e_pos).mpr (by linarith)
  have hpiS_le := (hbounds m hm_pos hm_le).1
  have h1m_eq : 1 / m = rstar ^ e := one_div_one_div (rstar ^ e)
  rw [h1m_eq] at hpiS_le
  have hpow_lt : ((p : ℝ) + rstar ^ e) ^ ((Finset.range S).filter (fun t => isOdd (T^[t] z))).card <
      |r π| ^ ((Finset.range S).filter (fun t => isOdd (T^[t] z))).card :=
    pow_lt_pow_left₀ hcrit (by positivity) (by omega)
  have hpow_le : |r π| ^ ((Finset.range S).filter (fun t => isOdd (T^[t] z))).card ≤ |r π| ^ S :=
    pow_le_pow_right₀ hrpi_gt1.le hKS
  linarith

/-! ============================================================================================
## SECTION 3 — CUBIC ORDER `ℤ[β]` (`β³ = 2β² + 3β + 2`, `π = 1 + β`), NORM PRODUCT, & MOD-5 DESCENT
============================================================================================ -/

/-- Elements `a + b β + c β²` of the cubic order `ℤ[β]` where `β³ = 2 β² + 3 β + 2`. -/
@[ext]
structure CubicZBeta where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

namespace CubicZBeta

def zero : CubicZBeta := ⟨0, 0, 0⟩
def one : CubicZBeta := ⟨1, 0, 0⟩
def beta : CubicZBeta := ⟨0, 1, 0⟩
def piBeta : CubicZBeta := ⟨1, 1, 0⟩

def add (x y : CubicZBeta) : CubicZBeta := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def neg (x : CubicZBeta) : CubicZBeta := ⟨-x.a, -x.b, -x.c⟩
def mul (x y : CubicZBeta) : CubicZBeta :=
  ⟨ x.a * y.a + 2 * (x.b * y.c + x.c * y.b) + 4 * (x.c * y.c),
    x.a * y.b + x.b * y.a + 3 * (x.b * y.c + x.c * y.b) + 8 * (x.c * y.c),
    x.a * y.c + x.b * y.b + x.c * y.a + 2 * (x.b * y.c + x.c * y.b) + 7 * (x.c * y.c) ⟩

instance : Zero CubicZBeta := ⟨zero⟩
instance : One CubicZBeta := ⟨one⟩
instance : Add CubicZBeta := ⟨add⟩
instance : Neg CubicZBeta := ⟨neg⟩
instance : Sub CubicZBeta := ⟨fun x y => add x (neg y)⟩
instance : Mul CubicZBeta := ⟨mul⟩

private lemma add_def (x y : CubicZBeta) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
private lemma neg_def (x : CubicZBeta) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
private lemma sub_def (x y : CubicZBeta) : x - y = ⟨x.a + -y.a, x.b + -y.b, x.c + -y.c⟩ := rfl
private lemma mul_def (x y : CubicZBeta) : x * y = mul x y := rfl
private lemma zero_a : (0 : CubicZBeta).a = 0 := rfl
private lemma zero_b : (0 : CubicZBeta).b = 0 := rfl
private lemma zero_c : (0 : CubicZBeta).c = 0 := rfl
private lemma one_a : (1 : CubicZBeta).a = 1 := rfl
private lemma one_b : (1 : CubicZBeta).b = 0 := rfl
private lemma one_c : (1 : CubicZBeta).c = 0 := rfl

instance : CommRing CubicZBeta where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp [add_def] <;> ring
  zero := zero
  zero_add x := by ext <;> simp [add_def, zero_a, zero_b, zero_c]
  add_zero x := by ext <;> simp [add_def, zero_a, zero_b, zero_c]
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp [add_def, neg_def, zero_a, zero_b, zero_c]
  add_comm x y := by ext <;> simp [add_def] <;> ring
  mul := (· * ·)
  left_distrib x y z := by ext <;> simp [add_def, mul_def, mul] <;> ring
  right_distrib x y z := by ext <;> simp [add_def, mul_def, mul] <;> ring
  zero_mul x := by ext <;> simp [mul_def, mul, zero_a, zero_b, zero_c]
  mul_zero x := by ext <;> simp [mul_def, mul, zero_a, zero_b, zero_c]
  mul_assoc x y z := by ext <;> simp [mul_def, mul] <;> ring
  one := one
  one_mul x := by ext <;> simp [mul_def, mul, one_a, one_b, one_c]
  mul_one x := by ext <;> simp [mul_def, mul, one_a, one_b, one_c]
  mul_comm x y := by ext <;> simp [mul_def, mul] <;> ring
  natCast n := ⟨n, 0, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp [add_def, one_a, one_b, one_c]
  intCast n := ⟨n, 0, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    change (⟨Int.negSucc n, 0, 0⟩ : CubicZBeta) = -⟨(n + 1 : ℕ), 0, 0⟩
    ext <;> simp [neg_def]
    omega

private lemma natCast_def (n : ℕ) : (n : CubicZBeta) = ⟨n, 0, 0⟩ := rfl

/-- Exact field norm `N_{ℚ(β)/ℚ}(a + b β + c β²) ∈ ℤ`. -/
def normBeta (z : CubicZBeta) : ℤ :=
  z.a ^ 3 + 2 * z.a ^ 2 * z.b + 10 * z.a ^ 2 * z.c - 3 * z.a * z.b ^ 2 -
    12 * z.a * z.b * z.c + z.a * z.c ^ 2 + 2 * z.b ^ 3 + 4 * z.b ^ 2 * z.c -
    6 * z.b * z.c ^ 2 + 4 * z.c ^ 3

/-- Parity predicate for `ℤ[β] / (π) ≅ ℤ/2ℤ`: `π ∤ z` iff `a + b + c` is odd. -/
def isOddBeta (z : CubicZBeta) : Bool :=
  decide ((z.a + z.b + z.c) % 2 ≠ 0)

/-- Exact quotient by `π = 1 + β` when `2 ∣ (a + b + c)` (using `π * (-3β + β²) = 2`). -/
def divPiBeta (z : CubicZBeta) : CubicZBeta :=
  ⟨z.b - z.c, (-3 * z.a + 3 * z.b - z.c) / 2, (z.a - z.b + z.c) / 2⟩

/-- Exact Collatz map `T_p` on `ℤ[β]` for odd `p`: `z / π` if `π ∣ z`, else `(p * z + 1) / π`. -/
def T_cubic (p : ℕ) (z : CubicZBeta) : CubicZBeta :=
  if isOddBeta z then divPiBeta ((p : CubicZBeta) * z + 1) else divPiBeta z

private lemma piBeta_mul_divPiBeta {z : CubicZBeta} (heven : (z.a + z.b + z.c) % 2 = 0) :
    piBeta * divPiBeta z = z := by
  ext <;> simp [mul_def, mul, piBeta, divPiBeta] <;> omega

private lemma T_cubic_zero (p : ℕ) : T_cubic p 0 = 0 := by
  ext <;> simp [T_cubic, isOddBeta, divPiBeta, zero_a, zero_b, zero_c]

private lemma T_cubic_even (p : ℕ) {z : CubicZBeta} (h : ¬ (isOddBeta z = true)) :
    piBeta * T_cubic p z = z := by
  have hev : (z.a + z.b + z.c) % 2 = 0 := by
    simp only [isOddBeta, decide_eq_true_eq, not_not] at h
    exact h
  simp only [T_cubic, h, Bool.false_eq_true, ↓reduceIte]
  exact piBeta_mul_divPiBeta hev

private lemma T_cubic_odd {p : ℕ} (hp_odd : p % 2 = 1) {z : CubicZBeta} (h : isOddBeta z = true) :
    piBeta * T_cubic p z = (p : CubicZBeta) * z + 1 := by
  have hodd : (z.a + z.b + z.c) % 2 ≠ 0 := by
    simpa [isOddBeta] using h
  simp only [T_cubic, h, ↓reduceIte]
  apply piBeta_mul_divPiBeta
  have hpZ : ((p : ℤ) % 2) = 1 := by exact_mod_cast hp_odd
  have ha : ((p : CubicZBeta) * z + 1).a = (p : ℤ) * z.a + 1 := by
    rw [natCast_def]; simp [add_def, mul_def, mul, one_a]
  have hb : ((p : CubicZBeta) * z + 1).b = (p : ℤ) * z.b := by
    rw [natCast_def]; simp [add_def, mul_def, mul, one_b]
  have hc : ((p : CubicZBeta) * z + 1).c = (p : ℤ) * z.c := by
    rw [natCast_def]; simp [add_def, mul_def, mul, one_c]
  rw [ha, hb, hc]
  have hfac : (p : ℤ) * z.a + 1 + (p : ℤ) * z.b + (p : ℤ) * z.c =
      (p : ℤ) * (z.a + z.b + z.c) + 1 := by ring
  rw [hfac, Int.add_emod, Int.mul_emod, hpZ]
  omega

/-- Mod-5 irreducibility certificate: `normBeta(a, b, c) ≡ 0 (mod 5)` iff `5 ∣ a, b, c`. -/
private def checkNormMod5 : Bool :=
  (List.range 5).all fun a =>
    (List.range 5).all fun b =>
      (List.range 5).all fun c =>
        let ai : ℤ := a
        let bi : ℤ := b
        let ci : ℤ := c
        let n : ℤ := normBeta ⟨ai, bi, ci⟩
        if n % 5 == 0 then a == 0 && b == 0 && c == 0 else true

private theorem checkNormMod5_ok : checkNormMod5 = true := by decide

private lemma normBeta_mod5_zero {z : CubicZBeta} (h5 : normBeta z % 5 = 0) :
    5 ∣ z.a ∧ 5 ∣ z.b ∧ 5 ∣ z.c := by
  have ha_lt : (z.a % 5).toNat < 5 := by omega
  have hb_lt : (z.b % 5).toNat < 5 := by omega
  have hc_lt : (z.c % 5).toNat < 5 := by omega
  have hall1 := List.all_eq_true.mp checkNormMod5_ok _ (List.mem_range.mpr ha_lt)
  have hall2 := List.all_eq_true.mp hall1 _ (List.mem_range.mpr hb_lt)
  have hall3 := List.all_eq_true.mp hall2 _ (List.mem_range.mpr hc_lt)
  have ha_eq : ((z.a % 5).toNat : ℤ) = z.a % 5 := Int.toNat_of_nonneg (by omega)
  have hb_eq : ((z.b % 5).toNat : ℤ) = z.b % 5 := Int.toNat_of_nonneg (by omega)
  have hc_eq : ((z.c % 5).toNat : ℤ) = z.c % 5 := Int.toNat_of_nonneg (by omega)
  have hmod_eq : normBeta ⟨z.a % 5, z.b % 5, z.c % 5⟩ % 5 = normBeta z % 5 := by
    have hdiff : 5 ∣ (normBeta z - normBeta ⟨z.a % 5, z.b % 5, z.c % 5⟩) := by
      have hqa : z.a = 5 * (z.a / 5) + z.a % 5 := by omega
      have hqb : z.b = 5 * (z.b / 5) + z.b % 5 := by omega
      have hqc : z.c = 5 * (z.c / 5) + z.c % 5 := by omega
      set qa := z.a / 5; set ra := z.a % 5
      set qb := z.b / 5; set rb := z.b % 5
      set qc := z.c / 5; set rc := z.c % 5
      rw [show normBeta z = normBeta ⟨5 * qa + ra, 5 * qb + rb, 5 * qc + rc⟩ by
        congr 1; ext <;> [exact hqa; exact hqb; exact hqc]]
      unfold normBeta
      refine ⟨25 * qa ^ 3 + 15 * qa ^ 2 * ra + 3 * qa * ra ^ 2 +
          50 * qa ^ 2 * qb + 20 * qa * qb * ra + 2 * qb * ra ^ 2 +
          10 * qa ^ 2 * rb + 4 * qa * ra * rb +
          250 * qa ^ 2 * qc + 100 * qa * qc * ra + 10 * qc * ra ^ 2 +
          50 * qa ^ 2 * rc + 20 * qa * ra * rc -
          75 * qa * qb ^ 2 - 30 * qa * qb * rb - 3 * qa * rb ^ 2 -
          15 * qb ^ 2 * ra - 6 * qb * ra * rb -
          300 * qa * qb * qc - 60 * qa * qb * rc - 60 * qa * qc * rb -
          12 * qa * rb * rc - 60 * qb * qc * ra - 12 * qb * ra * rc - 12 * qc * ra * rb +
          25 * qa * qc ^ 2 + 10 * qa * qc * rc + qa * rc ^ 2 + 5 * qc ^ 2 * ra + 2 * qc * ra * rc +
          50 * qb ^ 3 + 30 * qb ^ 2 * rb + 6 * qb * rb ^ 2 +
          100 * qb ^ 2 * qc + 40 * qb * qc * rb + 4 * qc * rb ^ 2 +
          20 * qb ^ 2 * rc + 8 * qb * rb * rc -
          150 * qb * qc ^ 2 - 60 * qb * qc * rc - 6 * qb * rc ^ 2 -
          30 * qc ^ 2 * rb - 12 * qc * rb * rc +
          100 * qc ^ 3 + 60 * qc ^ 2 * rc + 12 * qc * rc ^ 2, ?_⟩
      ring
    omega
  dsimp only at hall3
  rw [ha_eq, hb_eq, hc_eq, hmod_eq, h5] at hall3
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hall3
  refine ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
    Int.dvd_of_emod_eq_zero (by omega)⟩

private lemma normBeta_eq_zero_iff (z : CubicZBeta) : normBeta z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    -- Infinite descent on `z.a.natAbs + z.b.natAbs + z.c.natAbs` using mod-5 divisibility.
    suffices h : ∀ N : ℕ, ∀ w : CubicZBeta, w.a.natAbs + w.b.natAbs + w.c.natAbs ≤ N →
        normBeta w = 0 → w = 0 from h _ z le_rfl hz
    intro N
    induction N with
    | zero =>
      intro w hle _
      exact CubicZBeta.ext (by rw [zero_a]; omega) (by rw [zero_b]; omega) (by rw [zero_c]; omega)
    | succ N ih =>
      intro w hle hnw
      by_cases hw0 : w = 0
      · exact hw0
      · obtain ⟨ha5, hb5, hc5⟩ := normBeta_mod5_zero (z := w) (by rw [hnw]; norm_num)
        obtain ⟨a', ha'⟩ := ha5
        obtain ⟨b', hb'⟩ := hb5
        obtain ⟨c', hc'⟩ := hc5
        let w' : CubicZBeta := ⟨a', b', c'⟩
        have hnw' : normBeta w' = 0 := by
          have hscale : normBeta w = 125 * normBeta w' := by
            unfold normBeta; dsimp only [w']; rw [ha', hb', hc']; ring
          omega
        have hpos : 0 < w.a.natAbs + w.b.natAbs + w.c.natAbs := by
          by_contra h0
          apply hw0
          exact CubicZBeta.ext (by rw [zero_a]; omega) (by rw [zero_b]; omega) (by rw [zero_c]; omega)
        have hlt : w'.a.natAbs + w'.b.natAbs + w'.c.natAbs ≤ N := by
          have h1 : w.a.natAbs = 5 * a'.natAbs := by rw [ha', Int.natAbs_mul]; rfl
          have h2 : w.b.natAbs = 5 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
          have h3 : w.c.natAbs = 5 * c'.natAbs := by rw [hc', Int.natAbs_mul]; rfl
          dsimp only [w']; omega
        have hw'0 : w' = 0 := ih w' hlt hnw'
        have ha0 : a' = 0 := congrArg CubicZBeta.a hw'0
        have hb0 : b' = 0 := congrArg CubicZBeta.b hw'0
        have hc0 : c' = 0 := congrArg CubicZBeta.c hw'0
        exact CubicZBeta.ext (by rw [zero_a, ha', ha0]; ring)
          (by rw [zero_b, hb', hb0]; ring) (by rw [zero_c, hc', hc0]; ring)
  · intro h; rw [h]; rfl

/-! ### Real and Complex Embeddings of `ℤ[β]` via Intermediate Value Theorem -/

private def cubicPolyR (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2 - 3 * x - 2

private lemma exists_real_root_beta :
    ∃ β : ℝ, 3.152 < β ∧ β < 3.153 ∧ β ^ 3 = 2 * β ^ 2 + 3 * β + 2 := by
  have hcont : ContinuousOn cubicPolyR (Set.Icc (3.152 : ℝ) 3.153) := by
    unfold cubicPolyR; fun_prop
  have hlo : cubicPolyR 3.152 < 0 := by unfold cubicPolyR; norm_num
  have hhi : 0 < cubicPolyR 3.153 := by unfold cubicPolyR; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (cubicPolyR 3.152) (cubicPolyR 3.153) := ⟨hlo.le, hhi.le⟩
  obtain ⟨β, ⟨hβ1, hβ2⟩, hβ0⟩ :=
    intermediate_value_Icc (by norm_num : (3.152 : ℝ) ≤ 3.153) hcont h0_mem
  have hne1 : β ≠ 3.152 := fun h => by rw [h] at hβ0; linarith
  have hne2 : β ≠ 3.153 := fun h => by rw [h] at hβ0; linarith
  refine ⟨β, lt_of_le_of_ne hβ1 hne1.symm, lt_of_le_of_ne hβ2 hne2, ?_⟩
  unfold cubicPolyR at hβ0
  linarith

/-- Chosen real root `β_r ∈ (3.152, 3.153)` of `X³ - 2 X² - 3 X - 2 = 0`. -/
noncomputable def betaReal : ℝ := Classical.choose exists_real_root_beta

private lemma betaReal_spec :
    3.152 < betaReal ∧ betaReal < 3.153 ∧ betaReal ^ 3 = 2 * betaReal ^ 2 + 3 * betaReal + 2 :=
  Classical.choose_spec exists_real_root_beta

/-- Real embedding `rBeta : ℤ[β] →+* ℝ` sending `β ↦ betaReal`. -/
noncomputable def rBeta : CubicZBeta →+* ℝ where
  toFun z := (z.a : ℝ) + (z.b : ℝ) * betaReal + (z.c : ℝ) * betaReal ^ 2
  map_one' := by simp [one_a, one_b, one_c]
  map_zero' := by simp [zero_a, zero_b, zero_c]
  map_add' x y := by simp [add_def]; ring
  map_mul' x y := by
    have h3 : betaReal ^ 3 = 2 * betaReal ^ 2 + 3 * betaReal + 2 := betaReal_spec.2.2
    have h4 : betaReal ^ 4 = 7 * betaReal ^ 2 + 8 * betaReal + 4 := by
      calc betaReal ^ 4 = betaReal * betaReal ^ 3 := by ring
        _ = betaReal * (2 * betaReal ^ 2 + 3 * betaReal + 2) := by rw [h3]
        _ = 2 * betaReal ^ 3 + 3 * betaReal ^ 2 + 2 * betaReal := by ring
        _ = 2 * (2 * betaReal ^ 2 + 3 * betaReal + 2) + 3 * betaReal ^ 2 + 2 * betaReal := by rw [h3]
        _ = 7 * betaReal ^ 2 + 8 * betaReal + 4 := by ring
    simp only [mul_def, mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination
      ((x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ)) * h3.symm +
      ((x.c : ℝ) * (y.c : ℝ)) * h4.symm

/-- Imaginary-part radicand `3 β_r² - 4 β_r - 16 > 0` for the complex conjugate roots of `X³ - 2X² - 3X - 2`. -/
noncomputable def betaDiscPos : ℝ := 3 * betaReal ^ 2 - 4 * betaReal - 16

private lemma betaDiscPos_pos : 0 < betaDiscPos := by
  have ⟨h1, h2, _⟩ := betaReal_spec
  unfold betaDiscPos
  nlinarith

/-- Explicit complex root `β_c = (-(β_r - 2) + i √(3 β_r² - 4 β_r - 16)) / 2` of `X³ - 2X² - 3X - 2 = 0`. -/
noncomputable def betaComplex : ℂ :=
  ⟨-(betaReal - 2) / 2, Real.sqrt betaDiscPos / 2⟩

private lemma betaComplex_cubed :
    betaComplex ^ 3 = 2 * betaComplex ^ 2 + 3 * betaComplex + 2 := by
  have h3 := betaReal_spec.2.2
  have hsq : (Real.sqrt betaDiscPos) ^ 2 = betaDiscPos := Real.sq_sqrt betaDiscPos_pos.le
  have hD : betaDiscPos = 3 * betaReal ^ 2 - 4 * betaReal - 16 := rfl
  have hu2 : (Real.sqrt betaDiscPos) ^ 2 = 3 * betaReal ^ 2 - 4 * betaReal - 16 := by rw [hsq, hD]
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, betaComplex]
    linear_combination ((3 * betaReal - 2) / 8) * hu2 + h3
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, betaComplex]
    linear_combination -(Real.sqrt betaDiscPos / 8) * hu2

/-- Complex embedding `sBeta : ℤ[β] →+* ℂ` sending `β ↦ betaComplex`. -/
noncomputable def sBeta : CubicZBeta →+* ℂ where
  toFun z := (z.a : ℂ) + (z.b : ℂ) * betaComplex + (z.c : ℂ) * betaComplex ^ 2
  map_one' := by simp [one_a, one_b, one_c]
  map_zero' := by simp [zero_a, zero_b, zero_c]
  map_add' x y := by simp [add_def]; ring
  map_mul' x y := by
    have h3 : betaComplex ^ 3 = 2 * betaComplex ^ 2 + 3 * betaComplex + 2 := betaComplex_cubed
    have h4 : betaComplex ^ 4 = 7 * betaComplex ^ 2 + 8 * betaComplex + 4 := by
      calc betaComplex ^ 4 = betaComplex * betaComplex ^ 3 := by ring
        _ = betaComplex * (2 * betaComplex ^ 2 + 3 * betaComplex + 2) := by rw [h3]
        _ = 2 * betaComplex ^ 3 + 3 * betaComplex ^ 2 + 2 * betaComplex := by ring
        _ = 2 * (2 * betaComplex ^ 2 + 3 * betaComplex + 2) + 3 * betaComplex ^ 2 + 2 * betaComplex := by rw [h3]
        _ = 7 * betaComplex ^ 2 + 8 * betaComplex + 4 := by ring
    simp only [mul_def, mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination
      ((x.b : ℂ) * (y.c : ℂ) + (x.c : ℂ) * (y.b : ℂ)) * h3.symm +
      ((x.c : ℂ) * (y.c : ℂ)) * h4.symm

/-- Exact algebraic product identity: `(normBeta z : ℝ) = rBeta z * ‖sBeta z‖ ^ 2`. -/
private lemma normBeta_eq_rBeta_mul_normSq_sBeta (z : CubicZBeta) :
    (normBeta z : ℝ) = rBeta z * ‖sBeta z‖ ^ 2 := by
  have h3 := betaReal_spec.2.2
  have hsq : (Real.sqrt betaDiscPos) ^ 2 = betaDiscPos := Real.sq_sqrt betaDiscPos_pos.le
  have hD : betaDiscPos = 3 * betaReal ^ 2 - 4 * betaReal - 16 := rfl
  rw [Complex.sq_norm]
  -- Expand `Complex.normSq (sBeta z)` into real and imaginary parts.
  set a : ℝ := (z.a : ℝ)
  set b : ℝ := (z.b : ℝ)
  set c : ℝ := (z.c : ℝ)
  set t : ℝ := betaReal
  set u : ℝ := Real.sqrt betaDiscPos
  have hu2 : u ^ 2 = 3 * t ^ 2 - 4 * t - 16 := by rw [hsq, hD]
  have hre : (sBeta z).re = a + b * (-(t - 2) / 2) + c * (((-(t - 2) / 2) ^ 2 - (u / 2) ^ 2)) := by
    simp only [sBeta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, sq, Complex.add_re,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, betaComplex]
    dsimp only [a, b, c, t, u]; ring
  have him : (sBeta z).im = b * (u / 2) + c * (2 * (-(t - 2) / 2) * (u / 2)) := by
    simp only [sBeta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, sq, Complex.add_im,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, betaComplex]
    dsimp only [a, b, c, t, u]; ring
  have hns : Complex.normSq (sBeta z) = (sBeta z).re ^ 2 + (sBeta z).im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have hr : rBeta z = a + b * t + c * t ^ 2 := rfl
  have hn : (normBeta z : ℝ) =
      a ^ 3 + 2 * a ^ 2 * b + 10 * a ^ 2 * c - 3 * a * b ^ 2 -
      12 * a * b * c + a * c ^ 2 + 2 * b ^ 3 + 4 * b ^ 2 * c -
      6 * b * c ^ 2 + 4 * c ^ 3 := by
    unfold normBeta; dsimp only [a, b, c]; push_cast; ring
  rw [hn, hr, hns, hre, him]
  -- Eliminate `u^2` and `t^3` via `linear_combination`!
  have hu4 : u ^ 4 = (3 * t ^ 2 - 4 * t - 16) ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]
  have ht4 : t ^ 4 = 7 * t ^ 2 + 8 * t + 4 := by
    calc t ^ 4 = t * t ^ 3 := by ring
      _ = t * (2 * t ^ 2 + 3 * t + 2) := by rw [h3]
      _ = 2 * t ^ 3 + 3 * t ^ 2 + 2 * t := by ring
      _ = 2 * (2 * t ^ 2 + 3 * t + 2) + 3 * t ^ 2 + 2 * t := by rw [h3]
      _ = 7 * t ^ 2 + 8 * t + 4 := by ring
  have ht5 : t ^ 5 = 22 * t ^ 2 + 25 * t + 14 := by
    calc t ^ 5 = t * t ^ 4 := by ring
      _ = t * (7 * t ^ 2 + 8 * t + 4) := by rw [ht4]
      _ = 7 * t ^ 3 + 8 * t ^ 2 + 4 * t := by ring
      _ = 7 * (2 * t ^ 2 + 3 * t + 2) + 8 * t ^ 2 + 4 * t := by rw [h3]
      _ = 22 * t ^ 2 + 25 * t + 14 := by ring
  have ht6 : t ^ 6 = 69 * t ^ 2 + 80 * t + 44 := by
    calc t ^ 6 = t * t ^ 5 := by ring
      _ = t * (22 * t ^ 2 + 25 * t + 14) := by rw [ht5]
      _ = 22 * t ^ 3 + 25 * t ^ 2 + 14 * t := by ring
      _ = 22 * (2 * t ^ 2 + 3 * t + 2) + 25 * t ^ 2 + 14 * t := by rw [h3]
      _ = 69 * t ^ 2 + 80 * t + 44 := by ring
  -- First eliminate `u ^ 2` and `u ^ 4`, then eliminate `t ^ 3..t ^ 6`!
  have hstep1 :
      (a + b * t + c * t ^ 2) *
        ((a + b * (-(t - 2) / 2) + c * ((-(t - 2) / 2) ^ 2 - (u / 2) ^ 2)) ^ 2 +
          (b * (u / 2) + c * (2 * (-(t - 2) / 2) * (u / 2))) ^ 2) =
      (a + b * t + c * t ^ 2) *
        ((a + b * (-(t - 2) / 2) + c * ((-(t - 2) / 2) ^ 2 - (3 * t ^ 2 - 4 * t - 16) / 4)) ^ 2 +
          (b + c * (-(t - 2))) ^ 2 * ((3 * t ^ 2 - 4 * t - 16) / 4)) := by
    have h1 : (u / 2) ^ 2 = (3 * t ^ 2 - 4 * t - 16) / 4 := by rw [div_pow, hu2]; norm_num
    have h2 : (b * (u / 2) + c * (2 * (-(t - 2) / 2) * (u / 2))) ^ 2 =
        (b + c * (-(t - 2))) ^ 2 * (u / 2) ^ 2 := by ring
    rw [h2, h1]
  rw [hstep1]
  -- Simplify the rational polynomial in `t` using `t^3, t^4, t^5, t^6`:
  have hpoly :
      (a + b * t + c * t ^ 2) *
        ((a + b * (-(t - 2) / 2) + c * ((-(t - 2) / 2) ^ 2 - (3 * t ^ 2 - 4 * t - 16) / 4)) ^ 2 +
          (b + c * (-(t - 2))) ^ 2 * ((3 * t ^ 2 - 4 * t - 16) / 4)) -
      (a ^ 3 + 2 * a ^ 2 * b + 10 * a ^ 2 * c - 3 * a * b ^ 2 -
        12 * a * b * c + a * c ^ 2 + 2 * b ^ 3 + 4 * b ^ 2 * c -
        6 * b * c ^ 2 + 4 * c ^ 3) =
      (t ^ 3 - 2 * t ^ 2 - 3 * t - 2) *
        (c ^ 3 * t ^ 3 - 2 * c ^ 3 * t ^ 2 - 3 * c ^ 3 * t +
         (2 * c ^ 3 - 3 * b * c ^ 2 + 2 * b ^ 2 * c + b ^ 3 - 4 * a * c ^ 2 - 3 * a * b * c)) := by
    ring
  have hzero : t ^ 3 - 2 * t ^ 2 - 3 * t - 2 = 0 := by linarith
  rw [hzero, zero_mul] at hpoly
  linarith

end CubicZBeta

/-- **Headline Theorem 3 (`theorem_cubic_Zbeta_structure_and_exact_norm_product`):**
Complete exact arithmetic and archimedean certification of the cubic order `ℤ[β]`
(`β³ = 2 β² + 3 β + 2`, `π = 1 + β`):
1. `4.152 < rBeta piBeta < 4.153`.
2. `‖sBeta piBeta‖ ^ 2 = 2 / rBeta piBeta`, hence `0.6939 < ‖sBeta piBeta‖ < 0.6941`.
3. Exact product identity: `|(normBeta z : ℝ)| = |rBeta z| * ‖sBeta z‖ ^ 2` for ALL `z : CubicZBeta`.
4. Nonvanishing & norm floor: for ALL `z ≠ 0`, `rBeta z ≠ 0` and `1 ≤ |rBeta z| * ‖sBeta z‖ ^ 2`. -/
theorem theorem_cubic_Zbeta_structure_and_exact_norm_product :
    (4.152 < CubicZBeta.rBeta CubicZBeta.piBeta ∧ CubicZBeta.rBeta CubicZBeta.piBeta < 4.153) ∧
    (‖CubicZBeta.sBeta CubicZBeta.piBeta‖ ^ 2 = 2 / CubicZBeta.rBeta CubicZBeta.piBeta ∧
      0.6939 < ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ ∧ ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ < 0.6941) ∧
    (∀ z : CubicZBeta, |(CubicZBeta.normBeta z : ℝ)| = |CubicZBeta.rBeta z| * ‖CubicZBeta.sBeta z‖ ^ 2) ∧
    (∀ z : CubicZBeta, z ≠ 0 → CubicZBeta.rBeta z ≠ 0 ∧ 1 ≤ |CubicZBeta.rBeta z| * ‖CubicZBeta.sBeta z‖ ^ 2) := by
  have ⟨hβ1, hβ2, _⟩ := CubicZBeta.betaReal_spec
  have hrpi_eq : CubicZBeta.rBeta CubicZBeta.piBeta = 1 + CubicZBeta.betaReal := by
    simp [CubicZBeta.rBeta, CubicZBeta.piBeta]
  have hrpi_lo : 4.152 < CubicZBeta.rBeta CubicZBeta.piBeta := by linarith
  have hrpi_hi : CubicZBeta.rBeta CubicZBeta.piBeta < 4.153 := by linarith
  have hnorm_pi : CubicZBeta.normBeta CubicZBeta.piBeta = 2 := by
    unfold CubicZBeta.normBeta CubicZBeta.piBeta; norm_num
  have hprod_pi := CubicZBeta.normBeta_eq_rBeta_mul_normSq_sBeta CubicZBeta.piBeta
  rw [hnorm_pi] at hprod_pi
  have hspi_sq : ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ ^ 2 = 2 / CubicZBeta.rBeta CubicZBeta.piBeta := by
    have hpos : 0 < CubicZBeta.rBeta CubicZBeta.piBeta := by linarith
    field_simp [ne_of_gt hpos]
    push_cast at hprod_pi
    linarith
  have hspi_lo : 0.6939 < ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ := by
    have hsq_gt : (0.6939 : ℝ) ^ 2 < ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ ^ 2 := by
      rw [hspi_sq, lt_div_iff₀ (by linarith : (0 : ℝ) < CubicZBeta.rBeta CubicZBeta.piBeta)]
      nlinarith
    nlinarith [norm_nonneg (CubicZBeta.sBeta CubicZBeta.piBeta)]
  have hspi_hi : ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ < 0.6941 := by
    have hsq_lt : ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ ^ 2 < (0.6941 : ℝ) ^ 2 := by
      rw [hspi_sq, div_lt_iff₀ (by linarith : (0 : ℝ) < CubicZBeta.rBeta CubicZBeta.piBeta)]
      nlinarith
    nlinarith [norm_nonneg (CubicZBeta.sBeta CubicZBeta.piBeta)]
  have habs_prod : ∀ z : CubicZBeta,
      |(CubicZBeta.normBeta z : ℝ)| = |CubicZBeta.rBeta z| * ‖CubicZBeta.sBeta z‖ ^ 2 := by
    intro z
    rw [CubicZBeta.normBeta_eq_rBeta_mul_normSq_sBeta z, abs_mul,
      abs_of_nonneg (sq_nonneg ‖CubicZBeta.sBeta z‖)]
  have hnz : ∀ z : CubicZBeta, z ≠ 0 →
      CubicZBeta.rBeta z ≠ 0 ∧ 1 ≤ |CubicZBeta.rBeta z| * ‖CubicZBeta.sBeta z‖ ^ 2 := by
    intro z hz
    have hnorm_ne : CubicZBeta.normBeta z ≠ 0 := mt (CubicZBeta.normBeta_eq_zero_iff z).mp hz
    have h1 : (1 : ℝ) ≤ |(CubicZBeta.normBeta z : ℝ)| := by
      have : (1 : ℤ) ≤ |CubicZBeta.normBeta z| := by
        rcases lt_or_gt_of_ne hnorm_ne with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast this
    rw [habs_prod z] at h1
    refine ⟨?_, h1⟩
    intro hr0
    rw [hr0, abs_zero, zero_mul] at h1
    linarith
  exact ⟨⟨hrpi_lo, hrpi_hi⟩, ⟨hspi_sq, hspi_lo, hspi_hi⟩, habs_prod, hnz⟩

/-! ============================================================================================
## SECTION 4 — REAL QUADRATIC CONTRAST `ℤ[√3]` & HEADLINE THEOREM 4 (COROLLARY C3)
============================================================================================ -/

/-- Elements `a + b √3` of the real quadratic ring `ℤ[√3]`. -/
@[ext]
structure QuadZSqrt3 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace QuadZSqrt3

def zero : QuadZSqrt3 := ⟨0, 0⟩
def one : QuadZSqrt3 := ⟨1, 0⟩
def piQuad : QuadZSqrt3 := ⟨1, 1⟩

def add (x y : QuadZSqrt3) : QuadZSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : QuadZSqrt3) : QuadZSqrt3 := ⟨-x.a, -x.b⟩
def mul (x y : QuadZSqrt3) : QuadZSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero QuadZSqrt3 := ⟨zero⟩
instance : One QuadZSqrt3 := ⟨one⟩
instance : Add QuadZSqrt3 := ⟨add⟩
instance : Neg QuadZSqrt3 := ⟨neg⟩
instance : Sub QuadZSqrt3 := ⟨fun x y => add x (neg y)⟩
instance : Mul QuadZSqrt3 := ⟨mul⟩

private lemma add_def (x y : QuadZSqrt3) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
private lemma neg_def (x : QuadZSqrt3) : -x = ⟨-x.a, -x.b⟩ := rfl
private lemma mul_def (x y : QuadZSqrt3) : x * y = mul x y := rfl
private lemma zero_a : (0 : QuadZSqrt3).a = 0 := rfl
private lemma zero_b : (0 : QuadZSqrt3).b = 0 := rfl
private lemma one_a : (1 : QuadZSqrt3).a = 1 := rfl
private lemma one_b : (1 : QuadZSqrt3).b = 0 := rfl

instance : CommRing QuadZSqrt3 where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp [add_def] <;> ring
  zero := zero
  zero_add x := by ext <;> simp [add_def, zero_a, zero_b]
  add_zero x := by ext <;> simp [add_def, zero_a, zero_b]
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp [add_def, neg_def, zero_a, zero_b]
  add_comm x y := by ext <;> simp [add_def] <;> ring
  mul := (· * ·)
  left_distrib x y z := by ext <;> simp [add_def, mul_def, mul] <;> ring
  right_distrib x y z := by ext <;> simp [add_def, mul_def, mul] <;> ring
  zero_mul x := by ext <;> simp [mul_def, mul, zero_a, zero_b]
  mul_zero x := by ext <;> simp [mul_def, mul, zero_a, zero_b]
  mul_assoc x y z := by ext <;> simp [mul_def, mul] <;> ring
  one := one
  one_mul x := by ext <;> simp [mul_def, mul, one_a, one_b]
  mul_one x := by ext <;> simp [mul_def, mul, one_a, one_b]
  mul_comm x y := by ext <;> simp [mul_def, mul] <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp [add_def, one_a, one_b]
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    change (⟨Int.negSucc n, 0⟩ : QuadZSqrt3) = -⟨(n + 1 : ℕ), 0⟩
    ext <;> simp [neg_def]
    omega

private lemma natCast_def (n : ℕ) : (n : QuadZSqrt3) = ⟨n, 0⟩ := rfl

def isOddQuad (z : QuadZSqrt3) : Bool := decide ((z.a + z.b) % 2 ≠ 0)

/-- Exact quotient by `π = 1 + √3` when `2 ∣ (a + b)` (using `(1 + √3)(-1 + √3) = 2`). -/
def divPiQuad (z : QuadZSqrt3) : QuadZSqrt3 := ⟨(3 * z.b - z.a) / 2, (z.a - z.b) / 2⟩

def T_quad (p : ℕ) (z : QuadZSqrt3) : QuadZSqrt3 :=
  if isOddQuad z then divPiQuad ((p : QuadZSqrt3) * z + 1) else divPiQuad z

/-- Conjugate embedding `sQuad : ℤ[√3] →+* ℂ` sending `√3 ↦ -√3` (`|sQuad(1+√3)| = √3 - 1 ≈ 0.7321`). -/
noncomputable def sQuad : QuadZSqrt3 →+* ℂ where
  toFun z := (z.a : ℂ) - (z.b : ℂ) * (Real.sqrt 3 : ℂ)
  map_one' := by simp [one_a, one_b]
  map_zero' := by simp [zero_a, zero_b]
  map_add' x y := by simp [add_def]; ring
  map_mul' x y := by
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [mul_def, mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((x.b : ℂ) * (y.b : ℂ)) * hsq

private lemma piQuad_mul_divPiQuad {z : QuadZSqrt3} (hev : (z.a + z.b) % 2 = 0) :
    piQuad * divPiQuad z = z := by
  ext <;> simp [mul_def, mul, piQuad, divPiQuad] <;> omega

private lemma T_quad_step (z : QuadZSqrt3) :
    piQuad * T_quad 3 z = z ∨ piQuad * T_quad 3 z = (3 : QuadZSqrt3) * z + 1 := by
  by_cases ho : isOddQuad z = true
  · right
    have hodd : (z.a + z.b) % 2 ≠ 0 := by simpa [isOddQuad] using ho
    simp only [T_quad, ho, ↓reduceIte]
    apply piQuad_mul_divPiQuad
    have ha : (((3 : ℕ) : QuadZSqrt3) * z + 1).a = 3 * z.a + 1 := by
      rw [natCast_def]; simp [add_def, mul_def, mul, one_a]
    have hb : (((3 : ℕ) : QuadZSqrt3) * z + 1).b = 3 * z.b := by
      rw [natCast_def]; simp [add_def, mul_def, mul, one_b]
    rw [ha, hb]
    omega
  · left
    have hev : (z.a + z.b) % 2 = 0 := by
      simp only [isOddQuad, decide_eq_true_eq, not_not] at ho; exact ho
    simp only [T_quad, ho, Bool.false_eq_true, ↓reduceIte]
    exact piQuad_mul_divPiQuad hev

end QuadZSqrt3

/-- **Headline Theorem 4 (`theorem_corC3_cubic_Zbeta_p3_zero_nonzero_cycles_and_quad_contrast`):**
1. **Corollary C3 (Unconditional Zero Nonzero Cycles on Cubic `ℤ[β]`, `p = 3`):**
   Every periodic point of `T_cubic 3` on `ℤ[β]` is `0`:
   `∀ z : CubicZBeta, z ≠ 0 → ∀ S : ℕ, 1 ≤ S → (CubicZBeta.T_cubic 3)^[S] z ≠ z`.
2. **Sharpness Contrast on `ℤ[√3]`, `p = 3`:**
   - Every periodic point `z` of `T_quad 3` satisfies Proposition U confinement
     `‖sQuad ((T_quad 3)^[t] z)‖ ≤ (1 / ‖sQuad piQuad‖) / (3 * (1 / ‖sQuad piQuad‖) - 1)`;
   - Yet `z₀ := -2 - √3 = ⟨-2, -1⟩ ≠ 0` is an exact nonzero fixed point (`T_quad 3 z₀ = z₀`),
     demonstrating that the `r(π) > p + r* ^ e` threshold of Corollary C3 is sharp. -/
theorem theorem_corC3_cubic_Zbeta_p3_zero_nonzero_cycles_and_quad_contrast :
    (∀ (z : CubicZBeta) (S : ℕ), z ≠ 0 → 1 ≤ S → (CubicZBeta.T_cubic 3)^[S] z ≠ z) ∧
    (∀ (z : QuadZSqrt3) (S : ℕ), 1 ≤ S → (QuadZSqrt3.T_quad 3)^[S] z = z →
      ∀ t : ℕ, ‖QuadZSqrt3.sQuad ((QuadZSqrt3.T_quad 3)^[t] z)‖ ≤
        (1 / ‖QuadZSqrt3.sQuad QuadZSqrt3.piQuad‖) /
          ((3 : ℝ) * (1 / ‖QuadZSqrt3.sQuad QuadZSqrt3.piQuad‖) - 1)) ∧
    ((⟨-2, -1⟩ : QuadZSqrt3) ≠ 0 ∧ QuadZSqrt3.T_quad 3 ⟨-2, -1⟩ = ⟨-2, -1⟩) := by
  obtain ⟨⟨hrpi_lo, _⟩, ⟨_, hspi_lo, hspi_hi⟩, _, hnz⟩ :=
    theorem_cubic_Zbeta_structure_and_exact_norm_product
  have hrpi_gt1 : 1 < |CubicZBeta.rBeta CubicZBeta.piBeta| := by
    rw [abs_of_pos (by linarith)]; linarith
  have hspi_pos : 0 < ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ := by linarith
  have hspi_lt1 : ‖CubicZBeta.sBeta CubicZBeta.piBeta‖ < 1 := by linarith
  -- Verify `3 + r*^2 < 4.152 < |rBeta piBeta|`.
  have hcrit : (3 : ℝ) +
      ((1 / ‖CubicZBeta.sBeta CubicZBeta.piBeta‖) /
        ((3 : ℝ) * (1 / ‖CubicZBeta.sBeta CubicZBeta.piBeta‖) - 1)) ^ 2 <
      |CubicZBeta.rBeta CubicZBeta.piBeta| := by
    set x := ‖CubicZBeta.sBeta CubicZBeta.piBeta‖
    have hrstar_eq : (1 / x) / ((3 : ℝ) * (1 / x) - 1) = 1 / (3 - x) := by
      have hx0 : x ≠ 0 := ne_of_gt hspi_pos
      have h3x : 3 - x ≠ 0 := by linarith
      field_simp [hx0, h3x]
    rw [hrstar_eq, abs_of_pos (by linarith)]
    have h1 : 1 / (3 - x) < 0.4337 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h2 : (1 / (3 - x)) ^ 2 < (0.4337 : ℝ) ^ 2 := by
      have hpos : 0 < 1 / (3 - x) := div_pos one_pos (by linarith)
      nlinarith
    nlinarith
  have hC3 : ∀ (z : CubicZBeta) (S : ℕ), z ≠ 0 → 1 ≤ S → (CubicZBeta.T_cubic 3)^[S] z ≠ z := by
    have hU' := (theorem_propU_prime_cycle_shell_and_minimum_bounds
      CubicZBeta.rBeta CubicZBeta.piBeta 3 (by norm_num)
      (CubicZBeta.T_cubic 3) (fun w => CubicZBeta.isOddBeta w = true)
      (CubicZBeta.T_cubic_zero 3)
      (fun w hw => CubicZBeta.T_cubic_even 3 hw)
      (fun w hw => CubicZBeta.T_cubic_odd (by norm_num) hw)
      (fun w hw => (hnz w hw).1) hrpi_gt1).2
    exact hU' CubicZBeta.sBeta 2 hspi_pos hspi_lt1 (fun w hw => (hnz w hw).2) hcrit
  -- Real quadratic `ℤ[√3]` confinement + fixed point `-2 - √3`.
  have hsq3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
    have : (1.732 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsq3_hi : Real.sqrt 3 < (1.733 : ℝ) := by
    have : (3 : ℝ) < (1.733 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsQuad_pi : ‖QuadZSqrt3.sQuad QuadZSqrt3.piQuad‖ = Real.sqrt 3 - 1 := by
    have h1 : QuadZSqrt3.sQuad QuadZSqrt3.piQuad = ((1 - Real.sqrt 3 : ℝ) : ℂ) := by
      simp [QuadZSqrt3.sQuad, QuadZSqrt3.piQuad]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hq_pos : 0 < ‖QuadZSqrt3.sQuad QuadZSqrt3.piQuad‖ := by rw [hsQuad_pi]; linarith
  have hq_lt1 : ‖QuadZSqrt3.sQuad QuadZSqrt3.piQuad‖ < 1 := by rw [hsQuad_pi]; linarith
  have hquad_conf :=
    (theorem_propU_expanding_embedding_confinement
      QuadZSqrt3.sQuad QuadZSqrt3.piQuad 3 (by norm_num)
      (QuadZSqrt3.T_quad 3) QuadZSqrt3.T_quad_step hq_pos hq_lt1).2.2.1
  have hfp_ne : (⟨-2, -1⟩ : QuadZSqrt3) ≠ 0 := by decide
  have hfp_eq : QuadZSqrt3.T_quad 3 ⟨-2, -1⟩ = ⟨-2, -1⟩ := by
    decide
  exact ⟨hC3, hquad_conf, hfp_ne, hfp_eq⟩

end Collatz.Wave298.ExpandingPlaceConfinementAndCubicZeroCycles

#print axioms Collatz.Wave298.ExpandingPlaceConfinementAndCubicZeroCycles.theorem_propU_expanding_embedding_confinement
#print axioms Collatz.Wave298.ExpandingPlaceConfinementAndCubicZeroCycles.theorem_propU_prime_cycle_shell_and_minimum_bounds
#print axioms Collatz.Wave298.ExpandingPlaceConfinementAndCubicZeroCycles.theorem_cubic_Zbeta_structure_and_exact_norm_product
#print axioms Collatz.Wave298.ExpandingPlaceConfinementAndCubicZeroCycles.theorem_corC3_cubic_Zbeta_p3_zero_nonzero_cycles_and_quad_contrast
