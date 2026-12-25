import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Wave 267 — Zero-BDG Short-Interval Haar Reduction, Unconditional `(H1)` Closure & `SOL` Toeplitz
# Positivity, Multi-Prime Adelic Ergodicity, & Sturmian Ergodic-Optimization Cycle Bounds

This standalone module (`Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound`) formalizes
12 top-level theorems across three pillars, 100% unconditionally (zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms, zero floating-point grid bins, standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` only):

1. **Pillar 1 — Zero-BDG Short-Interval Haar Reduction, Conditional Bit-Run Independence,
   Universal Odd-`q` 2-Step Kill, & Primitive `3`-Adic Witness:**
   - `theorem_period_2pow_haar_reduction`
   - `theorem_amgm_degree1_cosine_majorant`
   - `theorem_conditional_odd_multiplier_bitrun_independence`
   - `theorem_universal_odd_q_zero_penalty_2step_kill`
   - `theorem_universal_primitive_3adic_witness`

2. **Pillar 2 — Zero-`(H1)` ESS Partition Drop, Product-Exp Equivalence, Exact `L = 2` Difference
   Kernel, Exact `L = 4` Toeplitz Positivity, LTE `2^L`-Fiber Orthogonality, & Exact
   `∑ E_tilde = L * 4^(L - 1)`:**
   - `theorem_ess_partition_drop_and_zero_H1_split`
   - `theorem_sol_L2_difference_kernel_and_alt_indefiniteness`
   - `theorem_sol_L4_toeplitz_positivity_and_lte_fiber_orthogonality`
   - `theorem_sol_exact_coherent_energy_sum`

3. **Pillar 3 — `Ω_1` Scaling Conjugacy, Multi-Prime Affine-Translation Ergodicity & `L^2`
   Isometry, & Sturmian Telescoping + `m`-Valley + Koksma–Hlawka Cycle Bound:**
   - `theorem_omega1_scaling_conjugacy_3x_plus_c`
   - `theorem_multiprime_affine_translation_ergodicity_and_l2_isometry`
   - `theorem_sturmian_cycle_telescoping_and_m_valley_bound`
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound

open scoped BigOperators
open Classical
open MeasureTheory Filter Topology

/-! ============================================================================================
## PILLAR 1 — ZERO-BDG SHORT-INTERVAL HAAR REDUCTION, BIT-RUN INDEPENDENCE,
## UNIVERSAL ODD-`q` 2-STEP KILL, & PRIMITIVE `3`-ADIC WITNESS
============================================================================================ -/

section Pillar1ZeroBDGHaar

/-- Lifting The Exponent for base `3` and prime `2`: for every `k ≥ 1`, there exists an odd `t`
such that `3^(2^k) = 1 + 2^(k + 2) * t`. -/
private lemma lte_three_two_pow (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ, Odd t ∧ 3 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * t := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨1, ⟨0, by norm_num⟩, by norm_num⟩
  | succ m hm ih =>
    rcases ih with ⟨t, ⟨u, rfl⟩, hpow⟩
    refine ⟨(2 * u + 1) + 2 ^ (m + 1) * (2 * u + 1) ^ 2, ?_, ?_⟩
    · refine ⟨u + 2 ^ m * (2 * u + 1) ^ 2, ?_⟩
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      rw [this]; ring
    · calc
        3 ^ (2 ^ (m + 1)) = (3 ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        _ = (1 + 2 ^ (m + 2) * (2 * u + 1)) ^ 2 := by rw [hpow]
        _ = 1 + 2 * 2 ^ (m + 2) * (2 * u + 1) +
              (2 ^ (m + 2)) ^ 2 * (2 * u + 1) ^ 2 := by ring
        _ = 1 + 2 ^ (m + 1 + 2) * ((2 * u + 1) + 2 ^ (m + 1) * (2 * u + 1) ^ 2) := by
          have h1 : 2 * 2 ^ (m + 2) = 2 ^ (m + 1 + 2) := by
            rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring
          have h2 : (2 ^ (m + 2)) ^ 2 = 2 ^ (m + 1 + 2) * 2 ^ (m + 1) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [h1, h2]; ring

/-- Exact multiplicative order of `3` modulo `2^E` is `2^(E - 2)` for every `E ≥ 3`. -/
private lemma orderOf_three_zmod_two_pow (E : ℕ) (hE : 3 ≤ E) :
    orderOf (3 : ZMod (2 ^ E)) = 2 ^ (E - 2) := by
  have hne0 : 2 ^ E ≠ 0 := by positivity
  have : NeZero (2 ^ E) := ⟨hne0⟩
  by_cases hE3 : E = 3
  · subst hE3
    have hpow2 : (3 : ZMod (2 ^ 3)) ^ 2 = 1 := by decide
    have hpow1 : (3 : ZMod (2 ^ 3)) ^ 1 ≠ 1 := by decide
    have hdvd : orderOf (3 : ZMod (2 ^ 3)) ∣ 2 := orderOf_dvd_of_pow_eq_one hpow2
    have hpos : 0 < orderOf (3 : ZMod (2 ^ 3)) := by
      rw [orderOf_pos_iff]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hpow2⟩
    have hle : orderOf (3 : ZMod (2 ^ 3)) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hne1 : orderOf (3 : ZMod (2 ^ 3)) ≠ 1 := by
      intro h1
      have : (3 : ZMod (2 ^ 3)) ^ 1 = 1 := by
        simpa [h1] using pow_orderOf_eq_one (3 : ZMod (2 ^ 3))
      exact hpow1 this
    omega
  · have hE4 : 4 ≤ E := by omega
    have hpow_eq : (3 : ZMod (2 ^ E)) ^ (2 ^ (E - 2)) = 1 := by
      rcases lte_three_two_pow (E - 2) (by omega) with ⟨t, _, h3⟩
      have hcast : ((3 ^ (2 ^ (E - 2)) : ℕ) : ZMod (2 ^ E)) = 1 := by
        rw [h3, show E - 2 + 2 = E by omega, Nat.cast_add, Nat.cast_mul,
            ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
      simpa using hcast
    have hhalf_ne : (3 : ZMod (2 ^ E)) ^ (2 ^ (E - 3)) ≠ 1 := by
      rcases lte_three_two_pow (E - 3) (by omega) with ⟨t, ⟨u, rfl⟩, h3⟩
      intro heq
      have hcast : ((3 ^ (2 ^ (E - 3)) : ℕ) : ZMod (2 ^ E)) = ((1 : ℕ) : ZMod (2 ^ E)) := by
        simpa using heq
      rw [ZMod.natCast_eq_natCast_iff, h3, show E - 3 + 2 = E - 1 by omega] at hcast
      have hdvd : 2 ^ E ∣ 2 ^ (E - 1) * (2 * u + 1) := by
        have h := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 2 ^ (E - 1) * (2 * u + 1))).mp hcast.symm
        simpa using h
      have h2E : 2 ^ E = 2 ^ (E - 1) * 2 := by
        rw [← pow_succ, show E - 1 + 1 = E by omega]
      rw [h2E] at hdvd
      have h2dvd : 2 ∣ 2 * u + 1 :=
        (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (E - 1))).mp hdvd
      omega
    have hdvd : orderOf (3 : ZMod (2 ^ E)) ∣ 2 ^ (E - 2) :=
      orderOf_dvd_of_pow_eq_one hpow_eq
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hjle, hj⟩
    by_cases hjeq : j = E - 2
    · rw [hj, hjeq]
    · have hjlt : j ≤ E - 3 := by omega
      have hdiv : orderOf (3 : ZMod (2 ^ E)) ∣ 2 ^ (E - 3) := by
        rw [hj]
        exact Nat.pow_dvd_pow 2 hjlt
      exact absurd (orderOf_dvd_iff_pow_eq_one.mp hdiv) hhalf_ne

private lemma coprime_three_two_pow (E : ℕ) : Nat.Coprime 3 (2 ^ E) :=
  Nat.Coprime.pow_right E (by decide : Nat.Coprime 3 2)

private lemma zmod_three_mul_inv (E : ℕ) :
    (3 : ZMod (2 ^ E)) * (3 : ZMod (2 ^ E))⁻¹ = 1 := by
  have hne : 2 ^ E ≠ 0 := by positivity
  have : NeZero (2 ^ E) := ⟨hne⟩
  simpa using ZMod.coe_mul_inv_eq_one 3 (coprime_three_two_pow E)

private lemma zmod_inv_three_pow_eq_one (E : ℕ) (hE : 3 ≤ E) :
    ((3 : ZMod (2 ^ E))⁻¹) ^ (2 ^ (E - 2)) = 1 := by
  have h3 : (3 : ZMod (2 ^ E)) ^ (2 ^ (E - 2)) = 1 := by
    rw [← orderOf_three_zmod_two_pow E hE]
    exact pow_orderOf_eq_one _
  have hmul : (3 : ZMod (2 ^ E)) ^ (2 ^ (E - 2)) * ((3 : ZMod (2 ^ E))⁻¹) ^ (2 ^ (E - 2)) = 1 := by
    rw [← mul_pow, zmod_three_mul_inv E, one_pow]
  rwa [h3, one_mul] at hmul

private lemma zmod_unit_val_odd (E : ℕ) (hE : 1 ≤ E) (z : ZMod (2 ^ E))
    (hz : ∃ w : ZMod (2 ^ E), z * w = 1) : z.val % 2 = 1 := by
  rcases hz with ⟨w, hzw⟩
  have hne : 2 ^ E ≠ 0 := by positivity
  have : NeZero (2 ^ E) := ⟨hne⟩
  have h2dvd : 2 ∣ 2 ^ E := dvd_pow_self 2 (by omega)
  have hlt : 1 < 2 ^ E := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  have hval : (z.val * w.val) % 2 ^ E = 1 := by
    have h1 : (z * w).val = (1 : ZMod (2 ^ E)).val := congrArg ZMod.val hzw
    rw [ZMod.val_mul, ZMod.val_one'' (by omega : 2 ^ E ≠ 1)] at h1
    exact h1
  have hmod2 : (z.val * w.val) % 2 = 1 := by
    have := congrArg (· % 2) hval
    rw [Nat.mod_mod_of_dvd _ h2dvd] at this
    simpa using this
  rw [Nat.mul_mod] at hmod2
  rcases Nat.mod_two_eq_zero_or_one z.val with h | h
  · simp [h] at hmod2
  · exact h

/-- **Theorem 1 (Wave 266C — Exact Period-`2^(E-2)` Haar Reduction).**
1. Exact Lifting-The-Exponent multiplicative order `orderOf (3 : ZMod (2^E)) = 2^(E - 2)` for all `E ≥ 3`.
2. Exact multiplicity-`≤ 2` Haar domination: for every `E ≥ 3`, `H ≥ 1` with `2^(E - 2) ≤ H < 2^(E - 1)`,
   every interval `[K_0, K_0 + H_K)` with `H_K ≤ H`, and every nonnegative `F : ZMod (2^E) → ℝ`,
   `∑ k ∈ Finset.range H_K, F (-(3 : ZMod (2^E))⁻¹ ^ (K_0 + k)) ≤ 4 * H * ((∑ z ∈ oddResidues, F z) / 2^(E - 1))`. -/
theorem theorem_period_2pow_haar_reduction :
    (∀ E : ℕ, 3 ≤ E → orderOf (3 : ZMod (2 ^ E)) = 2 ^ (E - 2)) ∧
    (∀ (E H K₀ H_K : ℕ), 3 ≤ E → 2 ^ (E - 2) ≤ H → H < 2 ^ (E - 1) → H_K ≤ H →
      ∀ F : ZMod (2 ^ E) → ℝ, (∀ z, 0 ≤ F z) →
      ∑ k ∈ Finset.range H_K, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) ≤
        4 * (H : ℝ) *
          ((∑ z ∈ (Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1)), F z) /
            (2 ^ (E - 1) : ℝ))) := by
  refine ⟨orderOf_three_zmod_two_pow, ?_⟩
  intro E H K₀ H_K hE hHlo hHhi hHK F hFnn
  have hne : 2 ^ E ≠ 0 := by positivity
  have : NeZero (2 ^ E) := ⟨hne⟩
  set P : ℕ := 2 ^ (E - 2) with hP_def
  set oddSet : Finset (ZMod (2 ^ E)) :=
    Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1)
  have h2P : 2 ^ (E - 1) = 2 * P := by
    rw [hP_def, show E - 1 = (E - 2) + 1 by omega, pow_succ]; ring
  have hHK_le_2P : H_K ≤ 2 * P := by omega
  -- Step 1: Extend range `H_K` to `2 * P` using nonnegativity of `F`.
  have hstep1 :
      ∑ k ∈ Finset.range H_K, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) ≤
        ∑ k ∈ Finset.range (2 * P), F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hHK_le_2P) ?_
    intro k _ _
    exact hFnn _
  -- Step 2: Period `P` doubles the sum over `Finset.range P`.
  have hper : ∀ k : ℕ,
      -((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + (P + k)) = -((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k) := by
    intro k
    congr 1
    rw [show K₀ + (P + k) = (K₀ + k) + P by omega, pow_add,
        zmod_inv_three_pow_eq_one E hE, mul_one]
  have hstep2 :
      ∑ k ∈ Finset.range (2 * P), F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) =
        2 * ∑ k ∈ Finset.range P, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
    rw [show 2 * P = P + P by omega, Finset.sum_range_add]
    have hshift :
        ∑ k ∈ Finset.range P, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + (P + k))) =
          ∑ k ∈ Finset.range P, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hper k]
    rw [hshift]; ring
  -- Step 3: One full period `k ∈ Finset.range P` injects into `oddSet`.
  let φ : ℕ → ZMod (2 ^ E) := fun k => -((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)
  have hinj : Set.InjOn φ (Finset.range P : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk1 : k₁ < P := Finset.mem_range.mp hk₁
    have hk2 : k₂ < P := Finset.mem_range.mp hk₂
    have hpow_eq : ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₁) = ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₂) :=
      neg_inj.mp heq
    -- Multiply both sides by `3^(K₀ + k₁)` and `3^(K₀ + k₂)` to compare powers of `3`.
    have h3eq : (3 : ZMod (2 ^ E)) ^ k₁ = (3 : ZMod (2 ^ E)) ^ k₂ := by
      have hmul := congrArg (fun z => (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) * (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) * z) hpow_eq
      have hcancel : ∀ n : ℕ, (3 : ZMod (2 ^ E)) ^ n * ((3 : ZMod (2 ^ E))⁻¹) ^ n = 1 := fun n => by
        rw [← mul_pow, zmod_three_mul_inv E, one_pow]
      have hL : (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) * (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) *
          ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₁) = (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) := by
        calc (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) * (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) *
              ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₁)
            = ((3 : ZMod (2 ^ E)) ^ (K₀ + k₁) * ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₁)) *
                (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) := by ring
          _ = (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) := by rw [hcancel, one_mul]
      have hR : (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) * (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) *
          ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₂) = (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) := by
        calc (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) * (3 : ZMod (2 ^ E)) ^ (K₀ + k₂) *
              ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₂)
            = (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) *
                ((3 : ZMod (2 ^ E)) ^ (K₀ + k₂) * ((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k₂)) := by ring
          _ = (3 : ZMod (2 ^ E)) ^ (K₀ + k₁) := by rw [hcancel, mul_one]
      rw [hL, hR] at hmul
      -- Cancel `3^K₀` using `(3⁻¹)^K₀`.
      have hK := congrArg (fun z => ((3 : ZMod (2 ^ E))⁻¹) ^ K₀ * z) hmul
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc] at hK
      have hinvK : ((3 : ZMod (2 ^ E))⁻¹) ^ K₀ * (3 : ZMod (2 ^ E)) ^ K₀ = 1 := by
        rw [mul_comm, hcancel]
      rw [hinvK, one_mul, one_mul] at hK
      exact hK.symm
    -- Use `orderOf (3 : ZMod (2^E)) = P`.
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
    · exact (this hk₂ hk₁ heq.symm hk2 hk1 hpow_eq.symm h3eq.symm (by omega)).symm
    have hdiff_pow : (3 : ZMod (2 ^ E)) ^ (k₂ - k₁) = 1 := by
      have h1 := congrArg (fun z => ((3 : ZMod (2 ^ E))⁻¹) ^ k₁ * z) h3eq
      have hcancel : ((3 : ZMod (2 ^ E))⁻¹) ^ k₁ * (3 : ZMod (2 ^ E)) ^ k₁ = 1 := by
        rw [← mul_pow, mul_comm, zmod_three_mul_inv E, one_pow]
      rw [hcancel, show k₂ = k₁ + (k₂ - k₁) by omega, pow_add, ← mul_assoc, hcancel, one_mul] at h1
      exact h1.symm
    have hdvd : P ∣ (k₂ - k₁) := by
      rw [hP_def, ← orderOf_three_zmod_two_pow E hE]
      exact orderOf_dvd_of_pow_eq_one hdiff_pow
    have hdiff_lt : k₂ - k₁ < P := by omega
    have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdiff_lt
    omega
  have hsub : (Finset.range P).image φ ⊆ oddSet := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine zmod_unit_val_odd E (by omega) (φ k) ⟨-((3 : ZMod (2 ^ E)) ^ (K₀ + k)), ?_⟩
    dsimp only [φ]
    rw [neg_mul_neg, ← mul_pow, mul_comm, zmod_three_mul_inv E, one_pow]
  have hstep3 :
      ∑ k ∈ Finset.range P, F (φ k) ≤ ∑ z ∈ oddSet, F z := by
    rw [← Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hFnn z)
  -- Step 4: Combine with `2^(E - 1) = 2 * P ≤ 2 * H` ⇒ `2 ≤ 4 * H / 2^(E - 1)`.
  have hSnn : 0 ≤ ∑ z ∈ oddSet, F z := Finset.sum_nonneg fun z _ => hFnn z
  have h2E1_pos : (0 : ℝ) < (2 ^ (E - 1) : ℝ) := by positivity
  have h2E1_le : (2 ^ (E - 1) : ℝ) ≤ 2 * (H : ℝ) := by
    have hnat : 2 ^ (E - 1) ≤ 2 * H := by rw [h2P]; omega
    exact_mod_cast hnat
  have hcoeff : (2 : ℝ) ≤ 4 * (H : ℝ) / (2 ^ (E - 1) : ℝ) := by
    rw [le_div_iff₀ h2E1_pos]
    linarith
  calc
    ∑ k ∈ Finset.range H_K, F (φ k)
        ≤ 2 * ∑ k ∈ Finset.range P, F (φ k) := by linarith [hstep1, hstep2]
    _ ≤ 2 * ∑ z ∈ oddSet, F z := by linarith [hstep3]
    _ ≤ (4 * (H : ℝ) / (2 ^ (E - 1) : ℝ)) * ∑ z ∈ oddSet, F z :=
          mul_le_mul_of_nonneg_right hcoeff hSnn
    _ = 4 * (H : ℝ) * ((∑ z ∈ oddSet, F z) / (2 ^ (E - 1) : ℝ)) := by ring

/-- **Theorem 2 (Wave 266C — AM-GM Degree-1 Cosine Majorant).**
For every real `x`, `|cos(π x)| ≤ 1 / √2 + (1 / (2 √2)) * cos(2 π x)`. -/
theorem theorem_amgm_degree1_cosine_majorant (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤
      1 / Real.sqrt 2 + (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * x) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos2 : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
    have h := Real.cos_two_mul (Real.pi * x)
    have hmul : 2 * (Real.pi * x) = 2 * Real.pi * x := by ring
    rw [hmul] at h
    exact h
  have habs_sq : |Real.cos (Real.pi * x)| ^ 2 = Real.cos (Real.pi * x) ^ 2 := sq_abs _
  rw [hcos2, ← habs_sq]
  set t : ℝ := |Real.cos (Real.pi * x)|
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2_sq]
  have hdiff :
      1 / Real.sqrt 2 + (1 / (2 * Real.sqrt 2)) * (2 * t ^ 2 - 1) - t =
        (1 / Real.sqrt 2) * (t - 1 / Real.sqrt 2) ^ 2 := by
    field_simp [hsq2_pos.ne']
    ring_nf
    rw [hsq3, hsq2_sq]
    ring
  have hnn : 0 ≤ (1 / Real.sqrt 2) * (t - 1 / Real.sqrt 2) ^ 2 := by positivity
  linarith

/-- All bits of `N` in the half-open bit interval `[a, b)` are identical. -/
def allBitsEqual (N a b : ℕ) : Prop :=
  ∀ k : ℕ, a ≤ k → k < b → (N / 2 ^ k) % 2 = (N / 2 ^ a) % 2

/-- Slice characterization of `allBitsEqual`: for `a < b`, all bits of `N` in `[a, b)` agree
iff `(N / 2^a) % 2^(b - a) ∈ {0, 2^(b - a) - 1}`. -/
private lemma allBitsEqual_iff_slice (N a b : ℕ) (hab : a < b) :
    allBitsEqual N a b ↔
      (N / 2 ^ a) % 2 ^ (b - a) = 0 ∨ (N / 2 ^ a) % 2 ^ (b - a) = 2 ^ (b - a) - 1 := by
  set L : ℕ := b - a with hL_def
  set M : ℕ := (N / 2 ^ a) % 2 ^ L with hM_def
  have hLpos : 0 < L := by omega
  have hMlt : M < 2 ^ L := Nat.mod_lt _ (by positivity)
  have hbit : ∀ j : ℕ, j < L → (N / 2 ^ (a + j)) % 2 = (M / 2 ^ j) % 2 := by
    intro j hj
    have hdiv : N / 2 ^ (a + j) = (N / 2 ^ a) / 2 ^ j := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    have hsplit : N / 2 ^ a = (N / 2 ^ a) % 2 ^ L + 2 ^ L * ((N / 2 ^ a) / 2 ^ L) := by
      have := Nat.mod_add_div (N / 2 ^ a) (2 ^ L)
      omega
    have hpowL : 2 ^ L = 2 ^ j * 2 ^ (L - j) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
    have hdiv1 : (N / 2 ^ a) / 2 ^ j =
        (M + 2 ^ j * (2 ^ (L - j) * ((N / 2 ^ a) / 2 ^ L))) / 2 ^ j := by
      rw [← mul_assoc, ← hpowL, hM_def, ← hsplit]
    rw [hdiv, hdiv1, Nat.add_mul_div_left _ _ (by positivity)]
    have h2dvd : 2 ∣ 2 ^ (L - j) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨c, hc⟩
    rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
  -- Helper: any `x < 2^n` with all bits `< n` equal to `0` is `0`, and equal to `1` is `2^n - 1`.
  have hzero_bits : ∀ (n x : ℕ), x < 2 ^ n → (∀ j < n, (x / 2 ^ j) % 2 = 0) → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx _; omega
    | succ n ih =>
      intro x hx hbits
      have h0 : x % 2 = 0 := by simpa using hbits 0 (by omega)
      have hdiv_lt : x / 2 < 2 ^ n := by
        rw [pow_succ'] at hx; omega
      have hdiv_bits : ∀ j < n, ((x / 2) / 2 ^ j) % 2 = 0 := by
        intro j hj
        have := hbits (j + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
      have hdiv0 : x / 2 = 0 := ih (x / 2) hdiv_lt hdiv_bits
      omega
  have hone_bits : ∀ (n x : ℕ), x < 2 ^ n → (∀ j < n, (x / 2 ^ j) % 2 = 1) → x = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => intro x hx _; omega
    | succ n ih =>
      intro x hx hbits
      have h0 : x % 2 = 1 := by simpa using hbits 0 (by omega)
      have hdiv_lt : x / 2 < 2 ^ n := by
        rw [pow_succ'] at hx; omega
      have hdiv_bits : ∀ j < n, ((x / 2) / 2 ^ j) % 2 = 1 := by
        intro j hj
        have := hbits (j + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
      have hdiv1 : x / 2 = 2 ^ n - 1 := ih (x / 2) hdiv_lt hdiv_bits
      have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [pow_succ']
      omega
  have hbits_all_one : ∀ (n j : ℕ), j < n → ((2 ^ n - 1) / 2 ^ j) % 2 = 1 := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      cases j with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        rw [pow_succ']
        omega
      | succ j =>
        have hstep : (2 ^ (n + 1) - 1) / 2 ^ (j + 1) = ((2 ^ (n + 1) - 1) / 2) / 2 ^ j := by
          rw [pow_succ' 2 j, Nat.div_div_eq_div_mul]
        have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
          rw [pow_succ']; omega
        rw [hstep, hdiv]
        exact ih j (by omega)
  constructor
  · intro hall
    have hbit0 : (M / 2 ^ 0) % 2 = (N / 2 ^ a) % 2 := by
      have := hbit 0 hLpos
      simpa using this.symm
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ a) with h0 | h1
    · left
      refine hzero_bits L M hMlt fun j hj => ?_
      rw [← hbit j hj, hall (a + j) (by omega) (by omega), h0]
    · right
      refine hone_bits L M hMlt fun j hj => ?_
      rw [← hbit j hj, hall (a + j) (by omega) (by omega), h1]
  · intro hor k hka hkb
    have hjlt : k - a < L := by omega
    have hkeq : k = a + (k - a) := by omega
    have hbit0 : (N / 2 ^ a) % 2 = (M / 2 ^ 0) % 2 := by
      simpa using hbit 0 hLpos
    rw [hkeq, hbit (k - a) hjlt, hbit0]
    rcases hor with hM0 | hM1
    · simp [hM0]
    · rw [hM1, hbits_all_one L (k - a) hjlt, hbits_all_one L 0 hLpos]

/-- Auxiliary lemma: `allBitsEqual N a b` depends only on `N % 2^b`. -/
private lemma allBitsEqual_congr_mod (N₁ N₂ a b : ℕ) (hab : a < b)
    (hmod : N₁ % 2 ^ b = N₂ % 2 ^ b) :
    allBitsEqual N₁ a b ↔ allBitsEqual N₂ a b := by
  rw [allBitsEqual_iff_slice N₁ a b hab, allBitsEqual_iff_slice N₂ a b hab]
  have hslice : ∀ N : ℕ, (N / 2 ^ a) % 2 ^ (b - a) = (N % 2 ^ b) / 2 ^ a := by
    intro N
    have hb : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
    rw [hb, Nat.mod_mul_right_div_self]
  rw [hslice N₁, hslice N₂, hmod]

/-- For any odd `m`, any `c : ℕ`, and any `L ≥ 2`, the affine map `v ↦ (c + m * v) % 2^L`
hits `{0, 2^L - 1}` for exactly `2` elements `v ∈ Finset.range (2^L)`. -/
private lemma card_odd_affine_hits_two (c m L : ℕ) (hm : Odd m) (hL : 2 ≤ L) :
    ((Finset.range (2 ^ L)).filter (fun v =>
      (c + m * v) % 2 ^ L = 0 ∨ (c + m * v) % 2 ^ L = 2 ^ L - 1)).card = 2 := by
  have hcop : Nat.Coprime m (2 ^ L) := by
    rcases hm with ⟨k, rfl⟩
    exact Nat.Coprime.pow_right L (by
      rw [Nat.coprime_comm]
      exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega))
  have hne : 2 ^ L ≠ 0 := by positivity
  have : NeZero (2 ^ L) := ⟨hne⟩
  let f : ℕ → ℕ := fun v => (c + m * v) % 2 ^ L
  have hbij : Set.BijOn f (Finset.range (2 ^ L) : Set ℕ) (Finset.range (2 ^ L) : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁ < 2 ^ L := Finset.mem_range.mp hv₁
      have h2 : v₂ < 2 ^ L := Finset.mem_range.mp hv₂
      have hz : ((c + m * v₁ : ℕ) : ZMod (2 ^ L)) = ((c + m * v₂ : ℕ) : ZMod (2 ^ L)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
      push_cast at hz
      have hmv : (m : ZMod (2 ^ L)) * (v₁ : ZMod (2 ^ L)) =
          (m : ZMod (2 ^ L)) * (v₂ : ZMod (2 ^ L)) := add_left_cancel hz
      have hinv : (m : ZMod (2 ^ L))⁻¹ * (m : ZMod (2 ^ L)) = 1 := by
        rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one m hcop
      have hvz : (v₁ : ZMod (2 ^ L)) = (v₂ : ZMod (2 ^ L)) := by
        have := congrArg ((m : ZMod (2 ^ L))⁻¹ * ·) hmv
        simpa [← mul_assoc, hinv] using this
      have hmod : v₁ % 2 ^ L = v₂ % 2 ^ L := (ZMod.natCast_eq_natCast_iff v₁ v₂ (2 ^ L)).mp hvz
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    · intro y hy
      have hylt : y < 2 ^ L := Finset.mem_range.mp hy
      let vz : ZMod (2 ^ L) := (m : ZMod (2 ^ L))⁻¹ * ((y : ZMod (2 ^ L)) - (c : ZMod (2 ^ L)))
      refine ⟨vz.val, Finset.mem_range.mpr vz.val_lt, ?_⟩
      have hz : ((c + m * vz.val : ℕ) : ZMod (2 ^ L)) = (y : ZMod (2 ^ L)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have hmul : (m : ZMod (2 ^ L)) * (m : ZMod (2 ^ L))⁻¹ = 1 :=
          ZMod.coe_mul_inv_eq_one m hcop
        calc (c : ZMod (2 ^ L)) + (m : ZMod (2 ^ L)) *
              ((m : ZMod (2 ^ L))⁻¹ * ((y : ZMod (2 ^ L)) - (c : ZMod (2 ^ L))))
            = (c : ZMod (2 ^ L)) + ((m : ZMod (2 ^ L)) * (m : ZMod (2 ^ L))⁻¹) *
                ((y : ZMod (2 ^ L)) - (c : ZMod (2 ^ L))) := by ring
          _ = (y : ZMod (2 ^ L)) := by rw [hmul, one_mul]; ring
      have hmod : (c + m * vz.val) % 2 ^ L = y % 2 ^ L :=
        (ZMod.natCast_eq_natCast_iff (c + m * vz.val) y (2 ^ L)).mp hz
      rwa [Nat.mod_eq_of_lt hylt] at hmod
  -- Image of filtered set under `f` equals `{0, 2^L - 1}`.
  let S := (Finset.range (2 ^ L)).filter (fun v => f v = 0 ∨ f v = 2 ^ L - 1)
  have himg : S.image f = ({0, 2 ^ L - 1} : Finset ℕ) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hy
      have hylt : y < 2 ^ L := by
        have h4 : 4 ≤ 2 ^ L := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
        rcases hy with rfl | rfl <;> omega
      rcases hbij.surjOn (Finset.mem_range.mpr hylt) with ⟨v, hv, hfv⟩
      exact ⟨v, ⟨hv, by rwa [hfv]⟩, hfv⟩
  have hcard_img : (S.image f).card = S.card :=
    Finset.card_image_of_injOn (hbij.injOn.mono (Finset.filter_subset _ _))
  rw [← hcard_img, himg, Finset.card_pair]
  have h4 : 4 ≤ 2 ^ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  omega

/-- **Theorem 3 (Wave 266C — Exact Conditional Odd-Multiplier Bit-Run Independence).**
For any base bit position `n_b`, block width `W`, fixed lower bits `u`, any `r` ordered disjoint
bit intervals `[a_j, b_j) ⊆ [n_b, n_b + W)` of length `L_j = b_j - a_j ≥ 2`, and arbitrary odd
multipliers `m_j`, the exact cardinality of `v ∈ [0, 2^W)` for which every `m_j * (u + 2^n_b * v)`
has all bits equal on `[a_j, b_j)` is `2^(W - ∑ j, (b_j - a_j - 1))`. -/
theorem theorem_conditional_odd_multiplier_bitrun_independence :
    ∀ (r : ℕ) (n_b W u : ℕ) (a b m : Fin r → ℕ),
      (∀ j : Fin r, n_b ≤ a j) →
      (∀ j : Fin r, a j + 2 ≤ b j) →
      (∀ j : Fin r, b j ≤ n_b + W) →
      (∀ i j : Fin r, i < j → b i ≤ a j) →
      (∀ j : Fin r, Odd (m j)) →
      ((Finset.range (2 ^ W)).filter (fun v =>
        ∀ j : Fin r, allBitsEqual (m j * (u + 2 ^ n_b * v)) (a j) (b j))).card =
        2 ^ (W - ∑ j : Fin r, (b j - a j - 1)) := by
  intro r
  induction r with
  | zero =>
    intro n_b W u a b m _ _ _ _ _
    simp
  | succ r ih =>
    intro n_b W u a b m hlo hlen hhi hord hodd
    let jLast : Fin (r + 1) := Fin.last r
    let a' : Fin r → ℕ := fun j => a j.castSucc
    let b' : Fin r → ℕ := fun j => b j.castSucc
    let m' : Fin r → ℕ := fun j => m j.castSucc
    set W' : ℕ := a jLast - n_b
    set L : ℕ := b jLast - a jLast
    set Wtail : ℕ := n_b + W - b jLast
    have ha_last_ge : n_b ≤ a jLast := hlo jLast
    have hL_ge2 : 2 ≤ L := by have := hlen jLast; omega
    have hb_last_le : b jLast ≤ n_b + W := hhi jLast
    have hW_eq : W = W' + L + Wtail := by omega
    have hprev_hi : ∀ j : Fin r, b' j ≤ n_b + W' := fun j => by
      dsimp only [b', W']
      have hlt : j.castSucc < jLast := Fin.castSucc_lt_last j
      have := hord j.castSucc jLast hlt
      omega
    -- Inductive hypothesis on the first `r` intervals inside width `W'`.
    have hIH := ih n_b W' u a' b' m'
      (fun j => hlo j.castSucc)
      (fun j => hlen j.castSucc)
      hprev_hi
      (fun i j hij => hord i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun j => hodd j.castSucc)
    -- Sum of `(b j - a j - 1)` over the first `r` intervals is `≤ W'`.
    have hsum_le_W' : ∀ (k : ℕ) (hk : k ≤ r),
        ∑ j : Fin k, (b ⟨j.val, by omega⟩ - a ⟨j.val, by omega⟩) ≤
          if h0 : k = 0 then 0 else b ⟨k - 1, by omega⟩ - n_b := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                   Nat.add_sub_cancel, Fin.val_last, Fin.val_castSucc]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
          have h1 := hlo ⟨0, by omega⟩
          have h2 := hlen ⟨0, by omega⟩
          omega
        · have hprev := ihk (by omega)
          simp only [hk0, ↓reduceDIte] at hprev
          have hstep : b ⟨k - 1, by omega⟩ ≤ a ⟨k, by omega⟩ :=
            hord ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by show k - 1 < k; omega)
          have h1 := hlo ⟨k - 1, by omega⟩
          have h2 := hlen ⟨k - 1, by omega⟩
          have h3 := hlen ⟨k, by omega⟩
          omega
    have hsum_prev_le : ∑ j : Fin r, (b' j - a' j - 1) ≤ W' := by
      have h1 : ∑ j : Fin r, (b' j - a' j - 1) ≤ ∑ j : Fin r, (b' j - a' j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 := hsum_le_W' r le_rfl
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp only [hr0, ↓reduceDIte] at h2
        have hstep : b ⟨r - 1, by omega⟩ ≤ a jLast :=
          hord ⟨r - 1, by omega⟩ jLast (by show r - 1 < r; omega)
        have hlo0 := hlo ⟨r - 1, by omega⟩
        have hlen0 := hlen ⟨r - 1, by omega⟩
        have heq_sum : ∑ j : Fin r, (b' j - a' j) =
            ∑ j : Fin r, (b ⟨j.val, by omega⟩ - a ⟨j.val, by omega⟩) := rfl
        omega
    -- Biject `v ∈ range (2^W)` with triples `(vlo, vmid, vhi)`.
    let P_all : ℕ → Prop := fun v =>
      ∀ j : Fin (r + 1), allBitsEqual (m j * (u + 2 ^ n_b * v)) (a j) (b j)
    let P_prev : ℕ → Prop := fun vlo =>
      ∀ j : Fin r, allBitsEqual (m' j * (u + 2 ^ n_b * vlo)) (a' j) (b' j)
    let P_last : ℕ → ℕ → Prop := fun vlo vmid =>
      (((m jLast * (u + 2 ^ n_b * vlo)) / 2 ^ (a jLast) + m jLast * vmid) % 2 ^ L = 0 ∨
       ((m jLast * (u + 2 ^ n_b * vlo)) / 2 ^ (a jLast) + m jLast * vmid) % 2 ^ L = 2 ^ L - 1)
    let pack : (ℕ × ℕ) × ℕ → ℕ :=
      fun ⟨⟨vlo, vmid⟩, vhi⟩ => vlo + 2 ^ W' * vmid + 2 ^ (W' + L) * vhi
    let dom :=
      (((Finset.range (2 ^ W')).filter P_prev).sigma fun vlo =>
        (Finset.range (2 ^ L)).filter (P_last vlo)) ×ˢ Finset.range (2 ^ Wtail)
    -- Show `pack` bijects `dom` onto `(Finset.range (2^W)).filter P_all`.
    have hpack_card :
        ((Finset.range (2 ^ W)).filter P_all).card = dom.card := by
      refine Finset.card_bij (fun (p : (Σ _ : ℕ, ℕ) × ℕ) _ => pack ((p.1.1, p.1.2), p.2))
        ?_ ?_ ?_ |>.symm
      · intro ⟨⟨vlo, vmid⟩, vhi⟩ hp
        simp only [dom, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
                   Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨hvlo_lt, hvlo_P⟩, ⟨hvmid_lt, hvmid_P⟩⟩, hvhi_lt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · dsimp only [pack]
          have h1 : vlo + 2 ^ W' * vmid < 2 ^ (W' + L) := by
            rw [pow_add]
            have hstep : vlo + 2 ^ W' * vmid < 2 ^ W' + 2 ^ W' * vmid := by omega
            have hstep2 : 2 ^ W' + 2 ^ W' * vmid = 2 ^ W' * (vmid + 1) := by ring
            have hstep3 : 2 ^ W' * (vmid + 1) ≤ 2 ^ W' * 2 ^ L :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          rw [hW_eq]
          have hstep : vlo + 2 ^ W' * vmid + 2 ^ (W' + L) * vhi <
              2 ^ (W' + L) + 2 ^ (W' + L) * vhi := by omega
          have hstep2 : 2 ^ (W' + L) + 2 ^ (W' + L) * vhi = 2 ^ (W' + L) * (vhi + 1) := by ring
          have hstep3 : 2 ^ (W' + L) * (vhi + 1) ≤ 2 ^ (W' + L) * 2 ^ Wtail :=
            Nat.mul_le_mul_left _ (by omega)
          have hstep4 : 2 ^ (W' + L) * 2 ^ Wtail = 2 ^ (W' + L + Wtail) := (pow_add 2 (W' + L) Wtail).symm
          omega
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · -- `j = jLast`
            rw [allBitsEqual_iff_slice _ (a jLast) (b jLast) (by omega)]
            have hpow_a : 2 ^ n_b * 2 ^ W' = 2 ^ (a jLast) := by
              rw [← pow_add, show n_b + W' = a jLast by omega]
            have hpow_b : 2 ^ n_b * 2 ^ (W' + L) = 2 ^ (a jLast) * 2 ^ L := by
              rw [pow_add, ← mul_assoc, hpow_a]
            have hexp :
                m jLast * (u + 2 ^ n_b * pack ((vlo, vmid), vhi)) =
                  m jLast * (u + 2 ^ n_b * vlo) +
                    2 ^ (a jLast) * (m jLast * vmid + 2 ^ L * (m jLast * vhi)) := by
              dsimp only [pack]
              calc m jLast * (u + 2 ^ n_b * (vlo + 2 ^ W' * vmid + 2 ^ (W' + L) * vhi))
                  = m jLast * (u + 2 ^ n_b * vlo) +
                      (2 ^ n_b * 2 ^ W') * (m jLast * vmid) +
                      (2 ^ n_b * 2 ^ (W' + L)) * (m jLast * vhi) := by ring
                _ = m jLast * (u + 2 ^ n_b * vlo) +
                      2 ^ (a jLast) * (m jLast * vmid + 2 ^ L * (m jLast * vhi)) := by
                    rw [hpow_a, hpow_b]; ring
            rw [hexp, Nat.add_mul_div_left _ _ (by positivity), ← add_assoc,
                Nat.add_mul_mod_self_left]
            exact hvmid_P
          · -- `j = k.castSucc`
            intro k
            have hdiv_pow : 2 ^ (b' k) ∣ 2 ^ (n_b + W') :=
              Nat.pow_dvd_pow 2 (hprev_hi k)
            have hmod :
                (m' k * (u + 2 ^ n_b * pack ((vlo, vmid), vhi))) % 2 ^ (b' k) =
                  (m' k * (u + 2 ^ n_b * vlo)) % 2 ^ (b' k) := by
              rcases hdiv_pow with ⟨q, hq⟩
              have hexp :
                  m' k * (u + 2 ^ n_b * pack ((vlo, vmid), vhi)) =
                    m' k * (u + 2 ^ n_b * vlo) +
                      2 ^ (b' k) * (q * (m' k * (vmid + 2 ^ L * vhi))) := by
                dsimp only [pack]
                have h2 : 2 ^ n_b * (2 ^ W' * vmid + 2 ^ (W' + L) * vhi) =
                    2 ^ (n_b + W') * (vmid + 2 ^ L * vhi) := by
                  rw [pow_add, pow_add]; ring
                calc m' k * (u + 2 ^ n_b * (vlo + 2 ^ W' * vmid + 2 ^ (W' + L) * vhi))
                    = m' k * (u + 2 ^ n_b * vlo) +
                        m' k * (2 ^ n_b * (2 ^ W' * vmid + 2 ^ (W' + L) * vhi)) := by ring
                  _ = m' k * (u + 2 ^ n_b * vlo) +
                        2 ^ (b' k) * (q * (m' k * (vmid + 2 ^ L * vhi))) := by
                      rw [h2, hq]; ring
              rw [hexp, Nat.add_mul_mod_self_left]
            exact (allBitsEqual_congr_mod _ _ (a' k) (b' k) (by dsimp only [a', b']; have := hlen k.castSucc; omega)
              hmod).mpr (hvlo_P k)
      · intro ⟨⟨vlo₁, vmid₁⟩, vhi₁⟩ hp₁ ⟨⟨vlo₂, vmid₂⟩, vhi₂⟩ hp₂ heq
        simp only [dom, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
                   Finset.mem_range] at hp₁ hp₂
        rcases hp₁ with ⟨⟨⟨hlo1, _⟩, ⟨hmid1, _⟩⟩, hhi1⟩
        rcases hp₂ with ⟨⟨⟨hlo2, _⟩, ⟨hmid2, _⟩⟩, hhi2⟩
        dsimp only [pack] at heq
        have hlo_eq : vlo₁ = vlo₂ := by
          have h1 := congrArg (· % 2 ^ W') heq
          rw [show vlo₁ + 2 ^ W' * vmid₁ + 2 ^ (W' + L) * vhi₁ =
                vlo₁ + 2 ^ W' * (vmid₁ + 2 ^ L * vhi₁) by rw [pow_add]; ring,
              show vlo₂ + 2 ^ W' * vmid₂ + 2 ^ (W' + L) * vhi₂ =
                vlo₂ + 2 ^ W' * (vmid₂ + 2 ^ L * vhi₂) by rw [pow_add]; ring,
              Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hlo1, Nat.mod_eq_of_lt hlo2] at h1
          exact h1
        subst hlo_eq
        have hrest : vmid₁ + 2 ^ L * vhi₁ = vmid₂ + 2 ^ L * vhi₂ := by
          have h1 : 2 ^ W' * (vmid₁ + 2 ^ L * vhi₁) = 2 ^ W' * (vmid₂ + 2 ^ L * vhi₂) := by
            have hL1 : vlo₁ + 2 ^ W' * vmid₁ + 2 ^ (W' + L) * vhi₁ =
                vlo₁ + 2 ^ W' * (vmid₁ + 2 ^ L * vhi₁) := by rw [pow_add]; ring
            have hL2 : vlo₁ + 2 ^ W' * vmid₂ + 2 ^ (W' + L) * vhi₂ =
                vlo₁ + 2 ^ W' * (vmid₂ + 2 ^ L * vhi₂) := by rw [pow_add]; ring
            omega
          exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
        have hmid_eq : vmid₁ = vmid₂ := by
          have := congrArg (· % 2 ^ L) hrest
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
               Nat.mod_eq_of_lt hmid1, Nat.mod_eq_of_lt hmid2] at this
        subst hmid_eq
        have hhi_eq : vhi₁ = vhi₂ :=
          Nat.eq_of_mul_eq_mul_left (by positivity) (by omega : 2 ^ L * vhi₁ = 2 ^ L * vhi₂)
        subst hhi_eq
        rfl
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_range] at hv
        rcases hv with ⟨hv_lt, hv_P⟩
        set vlo : ℕ := v % 2 ^ W'
        set vmid : ℕ := (v / 2 ^ W') % 2 ^ L
        set vhi : ℕ := v / 2 ^ (W' + L)
        have hpack_eq : pack ((vlo, vmid), vhi) = v := by
          dsimp only [pack]
          have h1 : v = vlo + 2 ^ W' * (v / 2 ^ W') := (Nat.mod_add_div v (2 ^ W')).symm
          have h2 : v / 2 ^ W' = vmid + 2 ^ L * ((v / 2 ^ W') / 2 ^ L) :=
            (Nat.mod_add_div (v / 2 ^ W') (2 ^ L)).symm
          have h3 : (v / 2 ^ W') / 2 ^ L = vhi := by
            rw [Nat.div_div_eq_div_mul, ← pow_add]
          rw [h3] at h2
          calc vlo + 2 ^ W' * vmid + 2 ^ (W' + L) * vhi
              = vlo + 2 ^ W' * (vmid + 2 ^ L * vhi) := by rw [pow_add]; ring
            _ = vlo + 2 ^ W' * (v / 2 ^ W') := by rw [← h2]
            _ = v := h1.symm
        refine ⟨(⟨vlo, vmid⟩, vhi), ?_, hpack_eq⟩
        simp only [dom, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
                   Finset.mem_range]
        refine ⟨⟨⟨Nat.mod_lt _ (by positivity), ?_⟩,
                 ⟨Nat.mod_lt _ (by positivity), ?_⟩⟩, ?_⟩
        · intro k
          have hdiv_pow : 2 ^ (b' k) ∣ 2 ^ (n_b + W') := Nat.pow_dvd_pow 2 (hprev_hi k)
          have hmod :
              (m' k * (u + 2 ^ n_b * vlo)) % 2 ^ (b' k) =
                (m' k * (u + 2 ^ n_b * v)) % 2 ^ (b' k) := by
            rcases hdiv_pow with ⟨q, hq⟩
            have hexp :
                m' k * (u + 2 ^ n_b * v) =
                  m' k * (u + 2 ^ n_b * vlo) +
                    2 ^ (b' k) * (q * (m' k * (vmid + 2 ^ L * vhi))) := by
              rw [← hpack_eq]; dsimp only [pack]
              have h2 : 2 ^ n_b * (2 ^ W' * vmid + 2 ^ (W' + L) * vhi) =
                  2 ^ (n_b + W') * (vmid + 2 ^ L * vhi) := by
                rw [pow_add, pow_add]; ring
              calc m' k * (u + 2 ^ n_b * (vlo + 2 ^ W' * vmid + 2 ^ (W' + L) * vhi))
                  = m' k * (u + 2 ^ n_b * vlo) +
                      m' k * (2 ^ n_b * (2 ^ W' * vmid + 2 ^ (W' + L) * vhi)) := by ring
                _ = m' k * (u + 2 ^ n_b * vlo) +
                      2 ^ (b' k) * (q * (m' k * (vmid + 2 ^ L * vhi))) := by
                    rw [h2, hq]; ring
            rw [hexp, Nat.add_mul_mod_self_left]
          exact (allBitsEqual_congr_mod _ _ (a' k) (b' k) (by dsimp only [a', b']; have := hlen k.castSucc; omega)
            hmod).mpr (hv_P k.castSucc)
        · have hlast := (allBitsEqual_iff_slice _ (a jLast) (b jLast) (by omega)).mp (hv_P jLast)
          have hpow_a : 2 ^ n_b * 2 ^ W' = 2 ^ (a jLast) := by
            rw [← pow_add, show n_b + W' = a jLast by omega]
          have hpow_b : 2 ^ n_b * 2 ^ (W' + L) = 2 ^ (a jLast) * 2 ^ L := by
            rw [pow_add, ← mul_assoc, hpow_a]
          have hexp :
              m jLast * (u + 2 ^ n_b * v) =
                m jLast * (u + 2 ^ n_b * vlo) +
                  2 ^ (a jLast) * (m jLast * vmid + 2 ^ L * (m jLast * vhi)) := by
            rw [← hpack_eq]; dsimp only [pack]
            calc m jLast * (u + 2 ^ n_b * (vlo + 2 ^ W' * vmid + 2 ^ (W' + L) * vhi))
                = m jLast * (u + 2 ^ n_b * vlo) +
                    (2 ^ n_b * 2 ^ W') * (m jLast * vmid) +
                    (2 ^ n_b * 2 ^ (W' + L)) * (m jLast * vhi) := by ring
              _ = m jLast * (u + 2 ^ n_b * vlo) +
                    2 ^ (a jLast) * (m jLast * vmid + 2 ^ L * (m jLast * vhi)) := by
                  rw [hpow_a, hpow_b]; ring
          rw [hexp, Nat.add_mul_div_left _ _ (by positivity), ← add_assoc,
              Nat.add_mul_mod_self_left] at hlast
          exact hlast
        · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show Wtail + (W' + L) = W by omega]
          exact hv_lt
    -- Compute `dom.card` using `card_odd_affine_hits_two` and `hIH`.
    have hdom_card :
        dom.card = 2 ^ (W' - ∑ j : Fin r, (b' j - a' j - 1)) * 2 * 2 ^ Wtail := by
      rw [Finset.card_product, Finset.card_sigma, Finset.card_range]
      have hinner : ∀ vlo ∈ (Finset.range (2 ^ W')).filter P_prev,
          ((Finset.range (2 ^ L)).filter (P_last vlo)).card = 2 := fun vlo _ =>
        card_odd_affine_hits_two ((m jLast * (u + 2 ^ n_b * vlo)) / 2 ^ (a jLast))
          (m jLast) L (hodd jLast) hL_ge2
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hIH]
    rw [hpack_card, hdom_card, Fin.sum_univ_castSucc]
    calc
      2 ^ (W' - ∑ j : Fin r, (b' j - a' j - 1)) * 2 * 2 ^ Wtail
          = 2 ^ (W' - ∑ j : Fin r, (b' j - a' j - 1) + 1 + Wtail) := by
            rw [pow_add, pow_add, pow_one]
      _ = 2 ^ (W - (∑ j : Fin r, (b' j - a' j - 1) + (L - 1))) := by
            congr 1; omega

/-- 4-term Binomial lower tail `∑_{j=0}^3 C(n, j) p^j (1 - p)^(n - j)`. -/
noncomputable def binomTail3 (n : ℕ) (p : ℝ) : ℝ :=
  (1 - p) ^ n + (n : ℝ) * p * (1 - p) ^ (n - 1) +
    ((n.choose 2 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ (n - 2) +
    ((n.choose 3 : ℕ) : ℝ) * p ^ 3 * (1 - p) ^ (n - 3)

/-- Exact identity `1 - ∑_{j=4}^n C(n, j) p^j (1 - p)^(n - j) = binomTail3 n p` for `n ≥ 4`. -/
private lemma one_sub_binom_ge4_eq_tail3 (n : ℕ) (hn : 4 ≤ n) (p : ℝ) :
    1 - ∑ j ∈ Finset.Icc 4 n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) =
      binomTail3 n p := by
  have hfull : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
    calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
        = ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
      _ = 1 := by simp
  have hsplit : Finset.range (n + 1) = Finset.range 4 ∪ Finset.Icc 4 n := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range 4) (Finset.Icc 4 n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hfull
  have hhead :
      ∑ j ∈ Finset.range 4, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = binomTail3 n p := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
               Nat.choose_one_right, Nat.sub_zero, pow_zero, pow_one, Nat.cast_one, one_mul,
               mul_one, binomTail3]
  linarith

/-- `binomTail3 n` is antitone on `[0, 1]` for every `n ≥ 4` (telescoping derivative). -/
private lemma binomTail3_antitoneOn (n : ℕ) (hn : 4 ≤ n) :
    AntitoneOn (binomTail3 n) (Set.Icc (0 : ℝ) 1) := by
  have hderiv : ∀ p : ℝ, HasDerivAt (binomTail3 n)
      (-((n : ℝ) * ((n - 1).choose 3 : ℝ) * p ^ 3 * (1 - p) ^ (n - 4))) p := by
    intro p
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    have hpow : ∀ k : ℕ, 1 ≤ k →
        HasDerivAt (fun x : ℝ => (1 - x) ^ k) (-(k : ℝ) * (1 - p) ^ (k - 1)) p := fun k hk => by
      have h := hd1.pow k
      exact h.congr_deriv (by ring)
    have ht0 : HasDerivAt (fun x : ℝ => (1 - x) ^ n) (-(n : ℝ) * (1 - p) ^ (n - 1)) p :=
      hpow n (by omega)
    have ht1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x * (1 - x) ^ (n - 1))
        ((n : ℝ) * (1 - p) ^ (n - 1) -
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p * (1 - p) ^ (n - 2)) p := by
      have h := ((hasDerivAt_id p).const_mul (n : ℝ)).mul (hpow (n - 1) (by omega))
      rw [show n - 1 - 1 = n - 2 by omega] at h
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp; ring)
    have ht2 : HasDerivAt (fun x : ℝ => ((n.choose 2 : ℕ) : ℝ) * x ^ 2 * (1 - x) ^ (n - 2))
        (2 * ((n.choose 2 : ℕ) : ℝ) * p * (1 - p) ^ (n - 2) -
          ((n.choose 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ (n - 3)) p := by
      have h := (((hasDerivAt_pow 2 p).const_mul ((n.choose 2 : ℕ) : ℝ))).mul
        (hpow (n - 2) (by omega))
      rw [show n - 2 - 1 = n - 3 by omega] at h
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp; ring)
    have ht3 : HasDerivAt (fun x : ℝ => ((n.choose 3 : ℕ) : ℝ) * x ^ 3 * (1 - x) ^ (n - 3))
        (3 * ((n.choose 3 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ (n - 3) -
          ((n.choose 3 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * p ^ 3 * (1 - p) ^ (n - 4)) p := by
      have h := (((hasDerivAt_pow 3 p).const_mul ((n.choose 3 : ℕ) : ℝ))).mul
        (hpow (n - 3) (by omega))
      rw [show n - 3 - 1 = n - 4 by omega] at h
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp; ring)
    have hsum := ((ht0.add ht1).add ht2).add ht3
    have hc2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hc3 : 3 * n.choose 3 = n.choose 2 * (n - 2) := by
      have h1 := Nat.choose_succ_right_eq n 2
      linarith
    have hc3' : n.choose 3 * (n - 3) = n * (n - 1).choose 3 := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) 3
      have h2 := Nat.choose_succ_right_eq n 3
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1] at h1
      linarith
    have hc2r : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hc2
    have hc3r : (3 : ℝ) * (n.choose 3 : ℝ) = (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast hc3
    have hc3r' : (n.choose 3 : ℝ) * ((n - 3 : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose 3 : ℝ) := by
      exact_mod_cast hc3'
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [binomTail3])).congr_deriv ?_
    calc
      -(n : ℝ) * (1 - p) ^ (n - 1) +
            ((n : ℝ) * (1 - p) ^ (n - 1) -
              (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p * (1 - p) ^ (n - 2)) +
            (2 * (n.choose 2 : ℝ) * p * (1 - p) ^ (n - 2) -
              (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ (n - 3)) +
            (3 * (n.choose 3 : ℝ) * p ^ 2 * (1 - p) ^ (n - 3) -
              (n.choose 3 : ℝ) * ((n - 3 : ℕ) : ℝ) * p ^ 3 * (1 - p) ^ (n - 4))
          = -((n.choose 3 : ℝ) * ((n - 3 : ℕ) : ℝ) * p ^ 3 * (1 - p) ^ (n - 4)) := by
            linear_combination
              (p * (1 - p) ^ (n - 2)) * hc2r + (p ^ 2 * (1 - p) ^ (n - 3)) * hc3r
      _ = -((n : ℝ) * ((n - 1).choose 3 : ℝ) * p ^ 3 * (1 - p) ^ (n - 4)) := by
            rw [hc3r']
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
  · exact (Differentiable.continuous (fun p => (hderiv p).differentiableAt)).continuousOn
  · exact fun p _ => (hderiv p).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    rw [(hderiv p).deriv]
    have h1 : 0 ≤ p := hp.1.le
    have h2 : 0 ≤ 1 - p := by linarith [hp.2]
    have h3 : 0 ≤ (n : ℝ) * ((n - 1).choose 3 : ℝ) * p ^ 3 * (1 - p) ^ (n - 4) := by positivity
    linarith

/-- Exact algebraic form of `binomTail3 n (2 / n)` for `n ≥ 4`. -/
private lemma binomTail3_two_div_eq (n : ℕ) (hn : 4 ≤ n) :
    binomTail3 n (2 / (n : ℝ)) =
      (1 - 2 / (n : ℝ)) ^ (n - 2) *
        (19 / 3 - 34 / (3 * (n : ℝ)) + 4 / (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hr : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hr
    linarith
  have hc3 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have h : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.choose_succ_right_eq n 2
      have h2 : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      nlinarith
    have hr : (6 : ℝ) * (n.choose 3 : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hr
    norm_num at hr
    linarith
  set q : ℝ := 1 - 2 / (n : ℝ)
  have hpow0 : q ^ n = q ^ (n - 2) * q ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have hpow1 : q ^ (n - 1) = q ^ (n - 2) * q := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hpow3 : q ^ (n - 2) = q ^ (n - 3) * q := by
    rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
  have hterm3 : (n.choose 3 : ℝ) * (2 / (n : ℝ)) ^ 3 * q ^ (n - 3) =
      q ^ (n - 2) * ((4 / 3 : ℝ) * (1 - 1 / (n : ℝ))) := by
    rw [hc3, hpow3]
    have hq_def : q = ((n : ℝ) - 2) / (n : ℝ) := by
      dsimp only [q]; field_simp [hn_ne]
    rw [hq_def]
    field_simp [hn_ne]
    ring
  unfold binomTail3
  change q ^ n + (n : ℝ) * (2 / (n : ℝ)) * q ^ (n - 1) +
    (n.choose 2 : ℝ) * (2 / (n : ℝ)) ^ 2 * q ^ (n - 2) +
    (n.choose 3 : ℝ) * (2 / (n : ℝ)) ^ 3 * q ^ (n - 3) =
    q ^ (n - 2) * (19 / 3 - 34 / (3 * (n : ℝ)) + 4 / (n : ℝ) ^ 2)
  rw [hpow0, hpow1, hc2, hterm3]
  dsimp only [q]
  field_simp [hn_ne]
  ring

/-- Elementary quadratic log bound `log(1 - t) ≤ -t - t^2 / 2` for `t ∈ [0, 1)`. -/
private lemma log_one_sub_le_neg_sub_sq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 - t) ≤ -t - t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u => Real.log (1 - u) + u + u ^ 2 / 2
  have hf_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (-(u ^ 2) / (1 - u)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u :=
      hd1.log h1u
    have hpoly : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + u) u := by
      have h1 := hasDerivAt_id u
      have h2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
        (by simp)
    have hsum := hlog.add hpoly
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [f, add_assoc])).congr_deriv ?_
    field_simp [h1u]; ring
  have hanti : AntitoneOn f (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun u hu => (hf_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 ht1⟩).continuousAt.continuousWithinAt
    · exact fun u hu =>
        (hf_deriv u ⟨(interior_subset hu).1, lt_of_le_of_lt (interior_subset hu).2 ht1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(interior_subset hu).1, lt_of_le_of_lt (interior_subset hu).2 ht1⟩
      rw [(hf_deriv u hu').deriv]
      have hpos : 0 < 1 - u := by linarith [hu'.2]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) hpos.le
  have hle : f t ≤ f 0 := hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp only [f] at hle
  simp only [sub_zero, Real.log_one, zero_add, zero_pow (by decide : 2 ≠ 0), zero_div] at hle
  linarith

/-- Smooth envelope `g(x) = exp((x - 2) * log(1 - 2 / x)) * (19/3 - 34/(3x) + 4/x^2)` is
antitone on `[11, ∞)`. -/
private lemma env_g_antitoneOn :
    AntitoneOn
      (fun x : ℝ => Real.exp ((x - 2) * Real.log (1 - 2 / x)) *
        (19 / 3 - 34 / (3 * x) + 4 / x ^ 2))
      (Set.Ici (11 : ℝ)) := by
  let L : ℝ → ℝ := fun x =>
    (x - 2) * Real.log (1 - 2 / x) + Real.log (19 / 3 - 34 / (3 * x) + 4 / x ^ 2)
  have hpoly_pos : ∀ x : ℝ, 11 ≤ x → 0 < 19 / 3 - 34 / (3 * x) + 4 / x ^ 2 := fun x hx => by
    have hxpos : 0 < x := by linarith
    have hnum : 0 < 19 * x ^ 2 - 34 * x + 12 := by nlinarith
    have heq : 19 / 3 - 34 / (3 * x) + 4 / x ^ 2 = (19 * x ^ 2 - 34 * x + 12) / (3 * x ^ 2) := by
      field_simp [hxpos.ne']; ring
    rw [heq]; positivity
  have hL_deriv : ∀ x : ℝ, 11 ≤ x →
      HasDerivAt L
        (Real.log (1 - 2 / x) + 2 / x +
          (34 * x - 24) / (x * (19 * x ^ 2 - 34 * x + 12))) x := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have hxne : x ≠ 0 := hxpos.ne'
    have h12x : 1 - 2 / x ≠ 0 := by
      have : 2 / x < 1 := by rw [div_lt_one hxpos]; linarith
      linarith
    have hd_arg : HasDerivAt (fun t : ℝ => 1 - 2 / t) (2 / x ^ 2) x := by
      have h := ((hasDerivAt_inv hxne).const_mul (2 : ℝ)).const_sub (1 : ℝ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [div_eq_mul_inv])).congr_deriv ?_
      field_simp [hxne]
    have hd_term1 : HasDerivAt (fun t : ℝ => (t - 2) * Real.log (1 - 2 / t))
        (Real.log (1 - 2 / x) + 2 / x) x := by
      have h := ((hasDerivAt_id x).sub_const 2).mul (hd_arg.log h12x)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      simp only [id_eq]
      have hxm2 : x - 2 ≠ 0 := by linarith
      field_simp [hxne, h12x, hxm2]
    have hd_q : HasDerivAt (fun t : ℝ => 19 / 3 - 34 / (3 * t) + 4 / t ^ 2)
        (34 / (3 * x ^ 2) - 8 / x ^ 3) x := by
      have h1 : HasDerivAt (fun t : ℝ => (34 / 3 : ℝ) * t⁻¹) (-((34 / 3 : ℝ) * (x ^ 2)⁻¹)) x := by
        simpa [mul_neg] using (hasDerivAt_inv hxne).const_mul (34 / 3 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (4 : ℝ) * (t ^ 2)⁻¹) (-8 / x ^ 3) x := by
        have hp := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hxne)
        have hm := hp.const_mul (4 : ℝ)
        refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
        norm_num
        field_simp [hxne]
        ring
      have hcomb := (h1.const_sub (19 / 3 : ℝ)).add h2
      refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [div_eq_mul_inv]; ring)).congr_deriv ?_
      field_simp [hxne]; ring
    have hqpos := hpoly_pos x hx
    have hd_term2 : HasDerivAt (fun t : ℝ => Real.log (19 / 3 - 34 / (3 * t) + 4 / t ^ 2))
        ((34 * x - 24) / (x * (19 * x ^ 2 - 34 * x + 12))) x := by
      have h := hd_q.log hqpos.ne'
      refine h.congr_deriv ?_
      have hden : 19 * x ^ 2 - 34 * x + 12 ≠ 0 := by nlinarith
      field_simp [hxne, hden]; ring
    exact (hd_term1.add hd_term2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hL_anti : AntitoneOn L (Set.Ici (11 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 11) ?_ ?_ ?_
    · exact fun x hx => (hL_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hL_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx11 : 11 ≤ x := interior_subset hx
      rw [(hL_deriv x hx11).deriv]
      have hxpos : 0 < x := by linarith
      have hlog : Real.log (1 - 2 / x) ≤ -(2 / x) - (2 / x) ^ 2 / 2 :=
        log_one_sub_le_neg_sub_sq (2 / x) (by positivity) (by rw [div_lt_one hxpos]; linarith)
      have hsq2 : (2 / x) ^ 2 / 2 = 2 / x ^ 2 := by ring
      have hden_pos : 0 < x ^ 2 * (19 * x ^ 2 - 34 * x + 12) := by
        have : 0 < 19 * x ^ 2 - 34 * x + 12 := by nlinarith
        positivity
      have hneg : -(2 / x ^ 2) + (34 * x - 24) / (x * (19 * x ^ 2 - 34 * x + 12)) ≤ 0 := by
        have h1 : 19 * x ^ 2 - 34 * x + 12 ≠ 0 := by nlinarith
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hxpos.ne'
        have heq :
            -(2 / x ^ 2) + (34 * x - 24) / (x * (19 * x ^ 2 - 34 * x + 12)) =
              -(4 * x ^ 2 - 44 * x + 24) / (x ^ 2 * (19 * x ^ 2 - 34 * x + 12)) := by
          rw [eq_div_iff (mul_ne_zero hx2 h1), add_mul, neg_mul]
          have hA : 2 / x ^ 2 * (x ^ 2 * (19 * x ^ 2 - 34 * x + 12)) =
              2 * (19 * x ^ 2 - 34 * x + 12) := by
            field_simp [hx2]
          have hB : (34 * x - 24) / (x * (19 * x ^ 2 - 34 * x + 12)) *
              (x ^ 2 * (19 * x ^ 2 - 34 * x + 12)) = (34 * x - 24) * x := by
            rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hxpos.ne' h1)]; ring
          rw [hA, hB]; ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le
      linarith
  intro x hx y hy hxy
  have hLx : Real.exp (L x) = Real.exp ((x - 2) * Real.log (1 - 2 / x)) *
      (19 / 3 - 34 / (3 * x) + 4 / x ^ 2) := by
    dsimp only [L]
    rw [Real.exp_add, Real.exp_log (hpoly_pos x hx)]
  have hLy : Real.exp (L y) = Real.exp ((y - 2) * Real.log (1 - 2 / y)) *
      (19 / 3 - 34 / (3 * y) + 4 / y ^ 2) := by
    dsimp only [L]
    rw [Real.exp_add, Real.exp_log (hpoly_pos y hy)]
  dsimp only
  rw [← hLx, ← hLy]
  exact Real.exp_le_exp.mpr (hL_anti hx hy hxy)

/-- Helper: `ρ_*(p)^2` is antitone on `[0, 2/3]` because `p^2 * (1 - p)` is monotone on `[0, 2/3]`. -/
private lemma rhoStar_sq_antitoneOn :
    AntitoneOn (fun p : ℝ => (1 - (1 / 2 : ℝ) * p ^ 2 * (1 - p)) ^ 2) (Set.Icc (0 : ℝ) (2 / 3)) := by
  intro a ha b hb hab
  have h1 : a ^ 2 * (1 - a) ≤ b ^ 2 * (1 - b) := by
    have hdiff : b ^ 2 * (1 - b) - a ^ 2 * (1 - a) =
        (b - a) * (a + b - (a ^ 2 + a * b + b ^ 2)) := by ring
    have hfac : 0 ≤ a + b - (a ^ 2 + a * b + b ^ 2) := by
      -- Since `0 ≤ a ≤ b ≤ 2/3`, `a^2 + ab + b^2 ≤ (2/3)a + (2/3)b + ...`; exact check:
      -- `a + b - (a^2 + ab + b^2) = a(1 - a - b/2) + b(1 - b - a/2) ≥ 0` because `a + b/2 ≤ 1` and `b + a/2 ≤ 1`!
      have hba1 : a + b / 2 ≤ 1 := by linarith [ha.2, hb.2]
      have hba2 : b + a / 2 ≤ 1 := by linarith [ha.2, hb.2]
      nlinarith [ha.1, hb.1]
    nlinarith
  have hrho_b : 0 ≤ 1 - (1 / 2 : ℝ) * b ^ 2 * (1 - b) := by nlinarith [hb.1, hb.2]
  have hrho_a : 1 - (1 / 2 : ℝ) * b ^ 2 * (1 - b) ≤ 1 - (1 / 2 : ℝ) * a ^ 2 * (1 - a) := by
    linarith
  nlinarith

/-- Unified exact-rational certifier for `q ∈ {3, 5, 7, 9, 11, 13, 15}`:
given `q^a < 2^b` and `2^d < q^c`, proves `⌊2*θ + 1⌋₊ = n` and `1 - p_kill(q) < ρ_*^2`. -/
private lemma odd_q_small_kill (q n a b c d : ℕ)
    (hq : 3 ≤ q) (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hlo : q ^ a < 2 ^ b) (hhi : 2 ^ d < q ^ c)
    (hphi_le : (c : ℝ) / (d : ℝ) ≤ 2 / 3)
    (hfloor_lo : (n : ℝ) ≤ 2 / ((c : ℝ) / (d : ℝ)) + 1)
    (hfloor_hi : 2 / ((a : ℝ) / (b : ℝ)) + 1 < (n : ℝ) + 1)
    (hcert : binomTail3 n ((a : ℝ) / (b : ℝ)) <
      (1 - (1 / 2 : ℝ) * ((c : ℝ) / (d : ℝ)) ^ 2 * (1 - (c : ℝ) / (d : ℝ))) ^ 2) :
    let θ := Real.log (q : ℝ) / Real.log 2
    let p_c := 1 / θ
    let q_3 := 2 * p_c ^ 2 * (1 - p_c)
    let ρ := 1 - q_3 / 4
    let m := ⌊2 * θ + 1⌋₊
    1 - ∑ j ∈ Finset.Icc 4 m, (m.choose j : ℝ) * p_c ^ j * (1 - p_c) ^ (m - j) < ρ ^ 2 := by
  intro θ p_c q_3 ρ m
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hθ_pos : 0 < θ := div_pos hlogq_pos hlog2_pos
  have hpc_eq : p_c = Real.log 2 / Real.log (q : ℝ) := by
    dsimp only [p_c, θ]; rw [one_div, inv_div]
  have hplo_lt : (a : ℝ) / (b : ℝ) < p_c := by
    have hpow : ((q : ℝ) ^ a) < ((2 : ℝ) ^ b) := by exact_mod_cast hlo
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [hpc_eq, div_lt_div_iff₀ (by positivity) hlogq_pos]
    linarith
  have hpc_lt_phi : p_c < (c : ℝ) / (d : ℝ) := by
    have hpow : ((2 : ℝ) ^ d) < ((q : ℝ) ^ c) := by exact_mod_cast hhi
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [hpc_eq, div_lt_div_iff₀ hlogq_pos (by positivity)]
    linarith
  have hplo_pos : 0 < (a : ℝ) / (b : ℝ) := by positivity
  have hpc_pos : 0 < p_c := lt_trans hplo_pos hplo_lt
  have hphi_pos : 0 < (c : ℝ) / (d : ℝ) := lt_trans hpc_pos hpc_lt_phi
  have hθ_inv : θ = 1 / p_c := by dsimp only [p_c]; rw [one_div_one_div]
  have hm_eq : m = n := by
    dsimp only [m]
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · calc (n : ℝ) ≤ 2 / ((c : ℝ) / (d : ℝ)) + 1 := hfloor_lo
        _ ≤ 2 / p_c + 1 := by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hpc_pos hpc_lt_phi.le
          linarith
        _ = 2 * θ + 1 := by rw [hθ_inv]; ring
    · calc 2 * θ + 1 = 2 / p_c + 1 := by rw [hθ_inv]; ring
        _ < 2 / ((a : ℝ) / (b : ℝ)) + 1 := by
          have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hplo_pos hplo_lt
          linarith
        _ < (n : ℝ) + 1 := hfloor_hi
  rw [hm_eq, one_sub_binom_ge4_eq_tail3 n hn p_c]
  have htail_le : binomTail3 n p_c ≤ binomTail3 n ((a : ℝ) / (b : ℝ)) :=
    binomTail3_antitoneOn n hn ⟨hplo_pos.le, by linarith⟩ ⟨hpc_pos.le, by linarith⟩ hplo_lt.le
  have hrho_ge :
      (1 - (1 / 2 : ℝ) * ((c : ℝ) / (d : ℝ)) ^ 2 * (1 - (c : ℝ) / (d : ℝ))) ^ 2 ≤ ρ ^ 2 := by
    have hρ_eq : ρ = 1 - (1 / 2 : ℝ) * p_c ^ 2 * (1 - p_c) := by dsimp only [ρ, q_3]; ring
    rw [hρ_eq]
    exact rhoStar_sq_antitoneOn ⟨hpc_pos.le, by linarith⟩ ⟨hphi_pos.le, hphi_le⟩ hpc_lt_phi.le
  linarith

/-- **Theorem 4 (Wave 266C — Universal Odd-`q` Zero-Penalty 2-Step Kill).**
For EVERY odd integer `q ≥ 3` (`q = 2 * m + 3`), setting `θ = log q / log 2`, `p_c = 1 / θ`,
`q_3 = 2 p_c^2 (1 - p_c)`, `ρ_* = 1 - q_3 / 4`, and `n = ⌊2 θ + 1⌋₊`, the 2-step kill probability
`p_kill(q) = ∑_{j=4}^n C(n, j) p_c^j (1 - p_c)^(n - j)` satisfies `1 - p_kill(q) < ρ_*^2`. -/
theorem theorem_universal_odd_q_zero_penalty_2step_kill (m : ℕ) :
    let q : ℕ := 2 * m + 3
    let θ : ℝ := Real.log (q : ℝ) / Real.log 2
    let p_c : ℝ := 1 / θ
    let q_3 : ℝ := 2 * p_c ^ 2 * (1 - p_c)
    let ρ_star : ℝ := 1 - q_3 / 4
    let n : ℕ := ⌊2 * θ + 1⌋₊
    let p_kill : ℝ := ∑ j ∈ Finset.Icc 4 n, (n.choose j : ℝ) * p_c ^ j * (1 - p_c) ^ (n - j)
    1 - p_kill < ρ_star ^ 2 := by
  by_cases hsmall : m ≤ 6
  · dsimp only
    generalize hq_def : 2 * m + 3 = q
    interval_cases m
    · have hq3 : q = 3 := by omega
      subst hq3
      exact odd_q_small_kill 3 4 5 8 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold binomTail3; norm_num [Nat.choose])
    · have hq5 : q = 5 := by omega
      subst hq5
      exact odd_q_small_kill 5 5 3 7 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold binomTail3; norm_num [Nat.choose])
    · have hq7 : q = 7 := by omega
      subst hq7
      exact odd_q_small_kill 7 6 6 17 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold binomTail3; norm_num [Nat.choose])
    · have hq9 : q = 9 := by omega
      subst hq9
      exact odd_q_small_kill 9 7 3 10 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold binomTail3; norm_num [Nat.choose])
    · have hq11 : q = 11 := by omega
      subst hq11
      exact odd_q_small_kill 11 7 13 45 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold binomTail3; norm_num [Nat.choose])
    · have hq13 : q = 13 := by omega
      subst hq13
      exact odd_q_small_kill 13 8 4 15 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold binomTail3; norm_num [Nat.choose])
    · have hq15 : q = 15 := by omega
      subst hq15
      exact odd_q_small_kill 15 8 11 43 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold binomTail3; norm_num [Nat.choose])
  · intro q θ p_c q_3 ρ_star n p_kill -- Universal asymptotic case: `q ≥ 17`, `θ > 4`, `p_c < 1/4`, `n ≥ 9`.
    have hq17 : 17 ≤ q := by dsimp only [q]; omega
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hθ_gt4 : 4 < θ := by
      dsimp only [θ]
      rw [lt_div_iff₀ hlog2_pos]
      have h16 : (2 : ℝ) ^ (4 : ℕ) < (q : ℝ) := by
        have : 16 < q := by omega
        exact_mod_cast this
      have hlog := Real.log_lt_log (by positivity) h16
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith
    have hpc_pos : 0 < p_c := by dsimp only [p_c]; positivity
    have hpc_lt : p_c < 1 / 4 := by
      dsimp only [p_c]
      exact (one_div_lt_one_div (by linarith) (by norm_num)).mpr hθ_gt4
    have hn_ge9 : 9 ≤ n := by
      dsimp only [n]
      exact Nat.le_floor (by norm_num; linarith)
    have hn_gt : 2 * θ < (n : ℝ) := by
      have h := Nat.lt_floor_add_one (2 * θ + 1)
      have hn_def : (n : ℝ) = ((⌊2 * θ + 1⌋₊ : ℕ) : ℝ) := rfl
      linarith
    have h2n_lt_pc : 2 / (n : ℝ) < p_c := by
      dsimp only [p_c]
      rw [div_lt_div_iff₀ (by positivity) (by linarith)]
      linarith
    -- Lower bound `ρ_star^2 > 15/16` since `0 < p_c < 1/4`.
    have hrho_lb : (15 / 16 : ℝ) < ρ_star ^ 2 := by
      have hρ_eq : ρ_star = 1 - (1 / 2 : ℝ) * p_c ^ 2 * (1 - p_c) := by
        dsimp only [ρ_star, q_3]; ring
      rw [hρ_eq]
      have hp2 : p_c ^ 2 * (1 - p_c) < 1 / 16 := by nlinarith
      nlinarith
    -- Upper bound `1 - p_kill = binomTail3 n p_c ≤ binomTail3 n (2/n) < 15/16`.
    have h1sub : 1 - p_kill = binomTail3 n p_c :=
      one_sub_binom_ge4_eq_tail3 n (by omega) p_c
    have htail_le : binomTail3 n p_c ≤ binomTail3 n (2 / (n : ℝ)) := by
      refine binomTail3_antitoneOn n (by omega) ?_ ⟨hpc_pos.le, by linarith⟩ h2n_lt_pc.le
      refine ⟨by positivity, ?_⟩
      have hn1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      exact (div_le_one (by positivity)).mpr hn1
    have htail_lt : binomTail3 n (2 / (n : ℝ)) < 15 / 16 := by
      rw [binomTail3_two_div_eq n (by omega)]
      by_cases hn9 : n = 9
      · rw [hn9]; norm_num
      · by_cases hn10 : n = 10
        · rw [hn10]; norm_num
        · have hn11 : 11 ≤ n := by omega
          have h12n_pos : 0 < 1 - 2 / (n : ℝ) := by
            have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
            have : 2 / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr this
            linarith
          have hexp_n : (1 - 2 / (n : ℝ)) ^ (n - 2) =
              Real.exp (((n : ℝ) - 2) * Real.log (1 - 2 / (n : ℝ))) := by
            rw [← Real.rpow_natCast (1 - 2 / (n : ℝ)) (n - 2), Real.rpow_def_of_pos h12n_pos,
                Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, mul_comm]
          have hexp_11 : (1 - 2 / (11 : ℝ)) ^ (9 : ℕ) =
              Real.exp (((11 : ℝ) - 2) * Real.log (1 - 2 / (11 : ℝ))) := by
            rw [← Real.rpow_natCast (1 - 2 / (11 : ℝ)) 9, Real.rpow_def_of_pos (by norm_num)]
            norm_num; ring_nf
          rw [hexp_n]
          have hle11 := env_g_antitoneOn (by norm_num : (11 : ℝ) ∈ Set.Ici 11)
            (show (11 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn11)
            (show (11 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn11)
          dsimp only at hle11
          rw [← hexp_11] at hle11
          have h11_lt : (1 - 2 / (11 : ℝ)) ^ (9 : ℕ) *
              (19 / 3 - 34 / (3 * (11 : ℝ)) + 4 / (11 : ℝ) ^ 2) < 15 / 16 := by norm_num
          linarith
    linarith

/-- **Theorem 5 (Wave 266C — Universal Primitive `3`-Adic Witness).**
For EVERY `s ≥ 10`, EVERY `E : ℕ` with `3 * 2^E < 3^s`, and EVERY odd `z_0 : ℕ`, there exists
a primitive frequency `ξ : ℕ` with `0 < ξ < 3^s`, `¬ (3 ∣ ξ)`, and `(ξ + z_0 * 3^s) % 2^E = 0`
(i.e. `-ξ * 3^{-s} ≡ z_0 (mod 2^E)`). -/
theorem theorem_universal_primitive_3adic_witness (s E z₀ : ℕ)
    (_hs : 10 ≤ s) (hE : 3 * 2 ^ E < 3 ^ s) (hz₀ : Odd z₀) :
    ∃ ξ : ℕ, 0 < ξ ∧ ξ < 3 ^ s ∧ ¬ (3 ∣ ξ) ∧ (ξ + z₀ * 3 ^ s) % 2 ^ E = 0 := by
  by_cases hE0 : E = 0
  · subst hE0
    refine ⟨1, by omega, by omega, by omega, by simp [Nat.mod_one]⟩
  · have h2dvd : 2 ∣ 2 ^ E := dvd_pow_self 2 hE0
    have hprod_odd : Odd (z₀ * 3 ^ s) := hz₀.mul (Odd.pow ⟨1, by norm_num⟩)
    set rem : ℕ := (z₀ * 3 ^ s) % 2 ^ E
    have hrem_lt : rem < 2 ^ E := Nat.mod_lt _ (by positivity)
    have hrem_pos : 0 < rem := by
      rcases hprod_odd with ⟨k, hk⟩
      have hmod2 : rem % 2 = 1 := by
        dsimp only [rem]
        rw [Nat.mod_mod_of_dvd _ h2dvd, hk]
        omega
      omega
    set r₀ : ℕ := 2 ^ E - rem
    have hr0_pos : 0 < r₀ := by omega
    have hr0_lt : r₀ < 2 ^ E := by omega
    have hmod_r0 : (r₀ + z₀ * 3 ^ s) % 2 ^ E = 0 := by
      have hdiv : z₀ * 3 ^ s = rem + 2 ^ E * ((z₀ * 3 ^ s) / 2 ^ E) :=
        (Nat.mod_add_div _ _).symm
      rw [hdiv, show r₀ + (rem + 2 ^ E * ((z₀ * 3 ^ s) / 2 ^ E)) =
            2 ^ E * (1 + (z₀ * 3 ^ s) / 2 ^ E) by rw [mul_add, mul_one]; omega]
      exact Nat.mul_mod_right _ _
    by_cases h3r0 : 3 ∣ r₀
    · refine ⟨r₀ + 2 ^ E, by omega, by omega, ?_, ?_⟩
      · intro h3add
        have h3pow : 3 ∣ 2 ^ E := (Nat.dvd_add_right h3r0).mp h3add
        have hcop : Nat.Coprime 3 (2 ^ E) := coprime_three_two_pow E
        have h31 : 3 ∣ 1 := by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd (dvd_refl 3) h3pow
        omega
      · rw [show r₀ + 2 ^ E + z₀ * 3 ^ s = (r₀ + z₀ * 3 ^ s) + 2 ^ E * 1 by ring,
            Nat.add_mul_mod_self_left]
        exact hmod_r0
    · exact ⟨r₀, hr0_pos, by omega, h3r0, hmod_r0⟩

end Pillar1ZeroBDGHaar

/-! ============================================================================================
## PILLAR 2 — ZERO-`(H1)` ESS PARTITION DROP, `L = 2` DIFFERENCE KERNEL, `L = 4` TOEPLITZ
## POSITIVITY, LTE `2^L`-FIBER ORTHOGONALITY, & EXACT COHERENT ENERGY SUM
============================================================================================ -/

section Pillar2SOLAndH1Closure

/-- Generic quadratic Cauchy–Schwarz inequality for nonnegative functions on any measure space. -/
private lemma integral_sqrt_mul_le_sqrt_mul_sqrt
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (g h : α → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hg_int : Integrable g μ) (hh_int : Integrable h μ)
    (hgh_int : Integrable (fun x => Real.sqrt (g x * h x)) μ) :
    ∫ x, Real.sqrt (g x * h x) ∂μ ≤ Real.sqrt (∫ x, g x ∂μ) * Real.sqrt (∫ x, h x ∂μ) := by
  set A : ℝ := ∫ x, g x ∂μ
  set B : ℝ := ∫ x, Real.sqrt (g x * h x) ∂μ
  set C : ℝ := ∫ x, h x ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg hg_nn
  have hB_nn : 0 ≤ B := integral_nonneg fun x => Real.sqrt_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg hh_nn
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hpt : ∀ x : α, 0 ≤ t ^ 2 * g x - 2 * t * Real.sqrt (g x * h x) + h x := by
      intro x
      have hsq : (t * Real.sqrt (g x) - Real.sqrt (h x)) ^ 2 =
          t ^ 2 * g x - 2 * t * Real.sqrt (g x * h x) + h x := by
        rw [sub_sq, mul_pow, Real.sq_sqrt (hg_nn x), Real.sq_sqrt (hh_nn x),
            Real.sqrt_mul (hg_nn x)]
        ring
      rw [← hsq]
      exact sq_nonneg _
    have hnn := integral_nonneg (μ := μ) hpt
    have hadd : ∫ x, (t ^ 2 * g x - 2 * t * Real.sqrt (g x * h x) + h x) ∂μ =
        (∫ x, (t ^ 2 * g x - 2 * t * Real.sqrt (g x * h x)) ∂μ) + ∫ x, h x ∂μ :=
      integral_add ((hg_int.const_mul (t ^ 2)).sub (hgh_int.const_mul (2 * t))) hh_int
    have hsub : ∫ x, (t ^ 2 * g x - 2 * t * Real.sqrt (g x * h x)) ∂μ =
        (∫ x, t ^ 2 * g x ∂μ) - ∫ x, 2 * t * Real.sqrt (g x * h x) ∂μ :=
      integral_sub (hg_int.const_mul (t ^ 2)) (hgh_int.const_mul (2 * t))
    rw [hadd, hsub, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hB2_le : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad ((C + 1) / (2 * B))
        rw [hA0] at hq
        have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
        linarith
      rw [hA0, hB0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hA0]; ring
      rw [hsimp] at hq
      have hdiv : B ^ 2 / A ≤ C := by linarith
      have hmul := (div_le_iff₀ hA_pos).mp hdiv
      linarith
  calc
    B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_nn).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2_le
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA_nn C

/-- **Theorem 6 (Wave 266B — ESS Partition Drop, Two-Sided Product-Exp Bound, & Zero-`(H1)` Split).**
1. *(Partition-Count Drop):* Any finite list of block sizes `r_i ≥ 2` summing to `2 * k` with at
   least one `r_a ≥ 3` satisfies `r.length + 1 ≤ k`.
2. *(Product-Exp Equivalence):* For every `x ∈ [-1/2, 1/2]`, `exp(-x - x^2) ≤ 1 - x ≤ exp(-x)`.
3. *(Zero-`(H1)` Markov + Cauchy–Schwarz Split):* On any probability space `(α, μ)`, if `f ≥ 0`,
   `∫ f dμ = 1`, `W ≥ 0`, `exp(-2 ε Y - δ) ≤ W`, and `∫ (2 ε Y)^(2k) dμ ≤ M`, then
   `∫ √f dμ ≤ √M + exp((1 + δ) / 2) * √(∫ W * f dμ)`. -/
theorem theorem_ess_partition_drop_and_zero_H1_split :
    -- (a) ESS non-pairing partition-count drop
    (∀ (k : ℕ) (r : List ℕ),
      r.sum = 2 * k → (∀ x ∈ r, 2 ≤ x) → (∃ x ∈ r, 3 ≤ x) → r.length + 1 ≤ k) ∧
    -- (b) Exact two-sided product-to-exponential inequality on `[-1/2, 1/2]`
    (∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → x ≤ 1 / 2 →
      Real.exp (-x - x ^ 2) ≤ 1 - x ∧ 1 - x ≤ Real.exp (-x)) ∧
    -- (c) Exact zero-`(H1)` Markov + Cauchy–Schwarz split on any probability space
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (k : ℕ) (ε δ M : ℝ) (Y f W : α → ℝ),
      Measurable Y →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ = 1) →
      (∀ x, 0 ≤ W x) → (∀ x, Real.exp (-2 * ε * Y x - δ) ≤ W x) →
      Integrable f μ →
      Integrable (fun x => Real.sqrt (f x)) μ →
      Integrable (fun x => (2 * ε * Y x) ^ (2 * k)) μ →
      Integrable (fun x => W x * f x) μ →
      Integrable (fun x => Real.sqrt (W x * f x)) μ →
      (∫ x, (2 * ε * Y x) ^ (2 * k) ∂μ ≤ M) →
      ∫ x, Real.sqrt (f x) ∂μ ≤
        Real.sqrt M + Real.exp ((1 + δ) / 2) * Real.sqrt (∫ x, W x * f x ∂μ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Partition drop
    intro k r hsum hge2 ⟨x₀, hx₀, hx₀3⟩
    have haux : ∀ l : List ℕ, (∀ y ∈ l, 2 ≤ y) → (∃ y ∈ l, 3 ≤ y) → 2 * l.length + 1 ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _ ⟨_, hmem, _⟩; cases hmem
      | cons a tl ih =>
        intro hall ⟨y, hy, hy3⟩
        simp only [List.length_cons, List.sum_cons]
        have ha2 : 2 ≤ a := hall a List.mem_cons_self
        have htl2 : ∀ z ∈ tl, 2 ≤ z := fun z hz => hall z (List.mem_cons_of_mem a hz)
        have htl_sum : 2 * tl.length ≤ tl.sum := by
          clear ih hy hy3 ha2 hall
          induction tl with
          | nil => simp
          | cons b t2 ih2 =>
            simp only [List.length_cons, List.sum_cons]
            have hb2 : 2 ≤ b := htl2 b List.mem_cons_self
            have ht2 := ih2 (fun z hz => htl2 z (List.mem_cons_of_mem b hz))
            omega
        rcases List.mem_cons.mp hy with rfl | hytl
        · omega
        · have := ih htl2 ⟨y, hytl, hy3⟩
          omega
    have hbound := haux r hge2 ⟨x₀, hx₀, hx₀3⟩
    omega
  · -- (b) Product-exp inequality on `[-1/2, 1/2]`
    intro x hlo hhi
    constructor
    · -- `exp(-x - x^2) ≤ 1 - x` via `φ(t) = (1 - t) * exp(t + t^2) ≥ φ(0) = 1`.
      let φ : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (t * (1 - 2 * t) * Real.exp (t + t ^ 2)) t := by
        intro t
        have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun u : ℝ => Real.exp (u + u ^ 2))
            (Real.exp (t + t ^ 2) * (1 + 2 * t)) t := by
          have hp : HasDerivAt (fun u : ℝ => u + u ^ 2) (1 + 2 * t) t :=
            (((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
          exact hp.exp
        exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
      have hφ_ge1 : 1 ≤ φ x := by
        by_cases hx0 : 0 ≤ x
        · have hmono : MonotoneOn φ (Set.Icc 0 (1 / 2)) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
              (Differentiable.continuous (fun t => (hφ_deriv t).differentiableAt)).continuousOn
              (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
            intro t ht
            rw [interior_Icc] at ht
            rw [(hφ_deriv t).deriv]
            exact mul_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) (Real.exp_pos _).le
          have h := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hhi⟩ hx0
          simpa [φ] using h
        · have hanti : AntitoneOn φ (Set.Icc (-(1 / 2)) 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0)
              (Differentiable.continuous (fun t => (hφ_deriv t).differentiableAt)).continuousOn
              (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
            intro t ht
            rw [interior_Icc] at ht
            rw [(hφ_deriv t).deriv]
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith [ht.2])) (Real.exp_pos _).le
          have h := hanti ⟨hlo, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
          simpa [φ] using h
      have hexp_pos : 0 < Real.exp (x + x ^ 2) := Real.exp_pos _
      calc
        Real.exp (-x - x ^ 2)
            = Real.exp (-x - x ^ 2) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-x - x ^ 2) * ((1 - x) * Real.exp (x + x ^ 2)) :=
            mul_le_mul_of_nonneg_left hφ_ge1 (Real.exp_pos _).le
        _ = (1 - x) * (Real.exp (-x - x ^ 2) * Real.exp (x + x ^ 2)) := by ring
        _ = 1 - x := by rw [← Real.exp_add]; simp
    · linarith [Real.add_one_le_exp (-x)]
  · -- (c) Zero-`(H1)` Markov + Cauchy–Schwarz split
    intro α _ μ _ k ε δ M Y f W hY_meas hf_nn hf_int1 hW_nn hW_lb
      hf_int hsqrtf_int hY2k_int hWf_int hsqrtWf_int hM
    let A : Set α := {x : α | (1 : ℝ) < 2 * ε * Y x}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const (hY_meas.const_mul (2 * ε))
    -- Split the integral over `A` and `Aᶜ`.
    rw [← integral_add_compl hA_meas hsqrtf_int]
    -- Part 1: On `A`, Cauchy–Schwarz + Markov gives `∫_A √f ≤ √M`.
    have hpartA : ∫ x in A, Real.sqrt (f x) ∂μ ≤ Real.sqrt M := by
      have h1 : Integrable (fun _ : α => (1 : ℝ)) (μ.restrict A) := integrable_const 1
      have hcs := integral_sqrt_mul_le_sqrt_mul_sqrt (μ.restrict A)
        (fun _ => (1 : ℝ)) f (fun _ => zero_le_one) hf_nn h1 hf_int.integrableOn
        (by
          have h1f : (fun x => Real.sqrt (1 * f x)) = fun x => Real.sqrt (f x) := by
            ext x; rw [one_mul]
          rw [h1f]; exact hsqrtf_int.integrableOn)
      simp only [one_mul] at hcs
      have hA_le_M : ∫ _ in A, (1 : ℝ) ∂μ ≤ M := by
        have hstep1 : ∫ _ in A, (1 : ℝ) ∂μ ≤ ∫ x in A, (2 * ε * Y x) ^ (2 * k) ∂μ := by
          refine setIntegral_mono_on h1 hY2k_int.integrableOn hA_meas fun x hx => ?_
          have hx1 : (1 : ℝ) ≤ 2 * ε * Y x := le_of_lt hx
          exact one_le_pow₀ hx1
        have hstep2 : ∫ x in A, (2 * ε * Y x) ^ (2 * k) ∂μ ≤
            ∫ x, (2 * ε * Y x) ^ (2 * k) ∂μ := by
          refine setIntegral_le_integral hY2k_int (Eventually.of_forall fun x => ?_)
          show (0 : ℝ) ≤ (2 * ε * Y x) ^ (2 * k)
          rw [pow_mul]
          exact pow_nonneg (sq_nonneg _) k
        linarith
      have hfA_le1 : ∫ x in A, f x ∂μ ≤ 1 := by
        calc ∫ x in A, f x ∂μ
            ≤ ∫ x, f x ∂μ := setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
          _ = 1 := hf_int1
      calc
        ∫ x in A, Real.sqrt (f x) ∂μ
            ≤ Real.sqrt (∫ _ in A, (1 : ℝ) ∂μ) * Real.sqrt (∫ x in A, f x ∂μ) := hcs
        _ ≤ Real.sqrt M * Real.sqrt 1 :=
            mul_le_mul (Real.sqrt_le_sqrt hA_le_M) (Real.sqrt_le_sqrt hfA_le1)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt M := by simp
    -- Part 2: On `Aᶜ`, `√f ≤ exp((1 + δ)/2) * √(W * f)` and Cauchy–Schwarz gives the second term.
    have hpartAc : ∫ x in Aᶜ, Real.sqrt (f x) ∂μ ≤
        Real.exp ((1 + δ) / 2) * Real.sqrt (∫ x, W x * f x ∂μ) := by
      have hpt : ∀ x ∈ Aᶜ,
          Real.sqrt (f x) ≤ Real.exp ((1 + δ) / 2) * Real.sqrt (W x * f x) := by
        intro x hx
        have hxle : 2 * ε * Y x ≤ 1 := not_lt.mp hx
        have h1le : (1 : ℝ) ≤ Real.exp (1 + δ) * W x := by
          calc (1 : ℝ) = Real.exp (1 + δ) * Real.exp (-1 - δ) := by
                rw [← Real.exp_add]; simp [sub_eq_add_neg]; ring_nf; simp
            _ ≤ Real.exp (1 + δ) * Real.exp (-2 * ε * Y x - δ) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
            _ ≤ Real.exp (1 + δ) * W x :=
                mul_le_mul_of_nonneg_left (hW_lb x) (Real.exp_pos _).le
        have hfle : f x ≤ Real.exp (1 + δ) * (W x * f x) := by
          calc f x = 1 * f x := (one_mul _).symm
            _ ≤ (Real.exp (1 + δ) * W x) * f x := mul_le_mul_of_nonneg_right h1le (hf_nn x)
            _ = Real.exp (1 + δ) * (W x * f x) := by ring
        calc Real.sqrt (f x)
            ≤ Real.sqrt (Real.exp (1 + δ) * (W x * f x)) := Real.sqrt_le_sqrt hfle
          _ = Real.sqrt (Real.exp (1 + δ)) * Real.sqrt (W x * f x) :=
              Real.sqrt_mul (Real.exp_pos _).le _
          _ = Real.exp ((1 + δ) / 2) * Real.sqrt (W x * f x) := by
              congr 1
              rw [show Real.exp (1 + δ) = Real.exp ((1 + δ) / 2) ^ 2 by
                    rw [sq, ← Real.exp_add]; congr 1; ring,
                  Real.sqrt_sq (Real.exp_pos _).le]
      have hstep1 : ∫ x in Aᶜ, Real.sqrt (f x) ∂μ ≤
          Real.exp ((1 + δ) / 2) * ∫ x in Aᶜ, Real.sqrt (W x * f x) ∂μ := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hsqrtf_int.integrableOn
          (hsqrtWf_int.integrableOn.const_mul _) hA_meas.compl hpt
      have h1 : Integrable (fun _ : α => (1 : ℝ)) (μ.restrict Aᶜ) := integrable_const 1
      have hcs := integral_sqrt_mul_le_sqrt_mul_sqrt (μ.restrict Aᶜ)
        (fun _ => (1 : ℝ)) (fun x => W x * f x)
        (fun _ => zero_le_one) (fun x => mul_nonneg (hW_nn x) (hf_nn x))
        h1 hWf_int.integrableOn
        (by
          have h1wf : (fun x => Real.sqrt (1 * (W x * f x))) = fun x => Real.sqrt (W x * f x) := by
            ext x; rw [one_mul]
          rw [h1wf]; exact hsqrtWf_int.integrableOn)
      simp only [one_mul] at hcs
      have hAc_le1 : ∫ _ in Aᶜ, (1 : ℝ) ∂μ ≤ 1 := by
        calc ∫ _ in Aᶜ, (1 : ℝ) ∂μ
            ≤ ∫ _ : α, (1 : ℝ) ∂μ :=
              setIntegral_le_integral (integrable_const 1) (Eventually.of_forall fun _ => zero_le_one)
          _ = 1 := by simp
      have hWf_le : ∫ x in Aᶜ, W x * f x ∂μ ≤ ∫ x, W x * f x ∂μ :=
        setIntegral_le_integral hWf_int (Eventually.of_forall fun x => mul_nonneg (hW_nn x) (hf_nn x))
      have hstep2 : ∫ x in Aᶜ, Real.sqrt (W x * f x) ∂μ ≤ Real.sqrt (∫ x, W x * f x ∂μ) := by
        calc ∫ x in Aᶜ, Real.sqrt (W x * f x) ∂μ
            ≤ Real.sqrt (∫ _ in Aᶜ, (1 : ℝ) ∂μ) * Real.sqrt (∫ x in Aᶜ, W x * f x ∂μ) := hcs
          _ ≤ Real.sqrt 1 * Real.sqrt (∫ x, W x * f x ∂μ) :=
              mul_le_mul (Real.sqrt_le_sqrt hAc_le1) (Real.sqrt_le_sqrt hWf_le)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (∫ x, W x * f x ∂μ) := by simp
      exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)
    linarith

/-- Complex unit character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

private lemma eChar_add (s t : ℝ) : eChar (s + t) = eChar s * eChar t := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eChar_conj (t : ℝ) : starRingEnd ℂ (eChar t) = eChar (-t) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_eChar : Continuous eChar := by
  unfold eChar
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

private lemma eChar_re (t : ℝ) : (eChar t).re = Real.cos (2 * Real.pi * t) := by
  unfold eChar
  rw [Complex.exp_ofReal_mul_I_re]

private lemma integral_eChar_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, eChar ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [eChar]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (c * u) / c) (eChar ((k : ℝ) * t)) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      rw [mul_div_cancel_right₀ _ hc] at h2
      convert h2 using 1
      unfold eChar
      dsimp only [c]
      congr 1; push_cast; ring
    have hint : IntervalIntegrable (fun t : ℝ => eChar ((k : ℝ) * t)) volume 0 1 :=
      (continuous_eChar.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
    have h1 : Complex.exp c = 1 := by
      dsimp only [c]
      have : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h1]

private lemma integral_cos_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * t) = if k = 0 then 1 else 0 := by
  have hfun : (fun t : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      fun t : ℝ => (eChar ((k : ℝ) * t)).re := by
    ext t; rw [eChar_re]; ring_nf
  rw [hfun]
  have hint : IntervalIntegrable (fun t : ℝ => eChar ((k : ℝ) * t)) volume 0 1 :=
    (continuous_eChar.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hre : (∫ t in (0 : ℝ)..1, (eChar ((k : ℝ) * t)).re) =
      (∫ t in (0 : ℝ)..1, eChar ((k : ℝ) * t)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hint)
  rw [hre, integral_eChar_int k]
  split_ifs <;> simp

private lemma integral_cos_mul_re_eChar (m n : ℤ) (c : ℂ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c * eChar ((n : ℝ) * θ)).re) =
      if m = n ∨ m = -n then c.re else 0 := by
  -- Express integrand as `Re(c * (e((n+m)θ) + e((n-m)θ)))`.
  have hpt : ∀ θ : ℝ,
      Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c * eChar ((n : ℝ) * θ)).re) =
        (c * eChar (((n + m : ℤ) : ℝ) * θ) + c * eChar (((n - m : ℤ) : ℝ) * θ)).re := by
    intro θ
    have hcos : ((Real.cos (2 * Real.pi * (m : ℝ) * θ) : ℝ) : ℂ) =
        (eChar ((m : ℝ) * θ) + eChar (-((m : ℝ) * θ))) / 2 := by
      apply Complex.ext
      · rw [Complex.ofReal_re, Complex.div_ofNat_re, Complex.add_re, eChar_re, eChar_re,
            show 2 * Real.pi * -((m : ℝ) * θ) = -(2 * Real.pi * ((m : ℝ) * θ)) by ring,
            Real.cos_neg]
        ring_nf
      · rw [Complex.ofReal_im, Complex.div_ofNat_im, Complex.add_im]
        unfold eChar
        rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
            show 2 * Real.pi * -((m : ℝ) * θ) = -(2 * Real.pi * ((m : ℝ) * θ)) by ring,
            Real.sin_neg]
        ring
    have hre1 : Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c * eChar ((n : ℝ) * θ)).re) =
        (2 * ((Real.cos (2 * Real.pi * (m : ℝ) * θ) : ℝ) : ℂ) * (c * eChar ((n : ℝ) * θ))).re := by
      have h2c : (2 : ℂ) * ((Real.cos (2 * Real.pi * (m : ℝ) * θ) : ℝ) : ℂ) =
          ((2 * Real.cos (2 * Real.pi * (m : ℝ) * θ) : ℝ) : ℂ) := by push_cast; ring
      rw [h2c, Complex.re_ofReal_mul]
      ring
    rw [hre1, hcos]
    congr 1
    have h1 : eChar ((m : ℝ) * θ) * eChar ((n : ℝ) * θ) = eChar (((n + m : ℤ) : ℝ) * θ) := by
      rw [← eChar_add]; congr 1; push_cast; ring
    have h2 : eChar (-((m : ℝ) * θ)) * eChar ((n : ℝ) * θ) = eChar (((n - m : ℤ) : ℝ) * θ) := by
      rw [← eChar_add]; congr 1; push_cast; ring
    calc
      2 * ((eChar ((m : ℝ) * θ) + eChar (-((m : ℝ) * θ))) / 2) * (c * eChar ((n : ℝ) * θ))
          = c * (eChar ((m : ℝ) * θ) * eChar ((n : ℝ) * θ)) +
              c * (eChar (-((m : ℝ) * θ)) * eChar ((n : ℝ) * θ)) := by ring
      _ = c * eChar (((n + m : ℤ) : ℝ) * θ) + c * eChar (((n - m : ℤ) : ℝ) * θ) := by
          rw [h1, h2]
  simp_rw [hpt]
  have hint_k : ∀ k : ℤ, IntervalIntegrable (fun θ : ℝ => c * eChar ((k : ℝ) * θ)) volume 0 1 :=
    fun k => (continuous_const.mul
      (continuous_eChar.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hsum_int := (hint_k (n + m)).add (hint_k (n - m))
  have hre : (∫ θ in (0 : ℝ)..1,
      (c * eChar (((n + m : ℤ) : ℝ) * θ) + c * eChar (((n - m : ℤ) : ℝ) * θ)).re) =
      (∫ θ in (0 : ℝ)..1,
        (c * eChar (((n + m : ℤ) : ℝ) * θ) + c * eChar (((n - m : ℤ) : ℝ) * θ))).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hsum_int)
  rw [hre, intervalIntegral.integral_add (hint_k (n + m)) (hint_k (n - m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_eChar_int (n + m), integral_eChar_int (n - m)]
  by_cases hmn : m = n
  · subst hmn
    have h2m : m + m ≠ 0 := by omega
    simp [h2m]
  · by_cases hmn' : m = -n
    · subst hmn'
      have h0 : n + -n = 0 := add_neg_cancel n
      have h2n : n - -n ≠ 0 := by omega
      rw [h0, ite_eq_left rfl, ite_eq_right h2n]
      simp
    · have h1 : n + m ≠ 0 := by omega
      have h2 : n - m ≠ 0 := by omega
      simp [hmn, hmn', h1, h2]

/-- Exact 2-step `SOL` transfer operator `(U_u^{(2)}(θ) x)_s` on `x : ℕ → ℂ`. -/
noncomputable def solU2 (u : ℂ) (θ : ℝ) (x : ℕ → ℂ) (s : ℕ) : ℂ :=
  ((1 + ‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ *
    (x s +
     (if 1 ≤ s then
       u * (eChar (-(2 * (3 : ℝ) ^ (s - 1) * θ)) + eChar (-((3 : ℝ) ^ (s - 1) * θ))) * x (s - 1)
      else 0) +
     (if 2 ≤ s then
       u ^ 2 * eChar (-(5 * (3 : ℝ) ^ (s - 2) * θ)) * x (s - 2)
      else 0))

/-- Squared `ℓ^2` norm `‖U_u^{(2)}(θ) x‖_2^2` for `x` supported on `Finset.range N`. -/
noncomputable def solU2NormSq (u : ℂ) (θ : ℝ) (N : ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ s ∈ Finset.range (N + 2), ‖solU2 u θ x s‖ ^ 2

/-- Unique-factorization disjointness of `{m * 3^k : m ∈ {1, 2, 5}, k : ℕ}`. -/
private lemma freq_3pow_eq_iff (m₁ m₂ : ℕ) (hm₁ : ¬ 3 ∣ m₁) (hm₂ : ¬ 3 ∣ m₂) (k₁ k₂ : ℕ) :
    m₁ * 3 ^ k₁ = m₂ * 3 ^ k₂ ↔ m₁ = m₂ ∧ k₁ = k₂ := by
  constructor
  · intro heq
    have hk : k₁ = k₂ := by
      by_contra hne
      wlog hlt : k₁ < k₂ generalizing m₁ m₂ k₁ k₂
      · exact this m₂ m₁ hm₂ hm₁ k₂ k₁ heq.symm (Ne.symm hne) (by omega)
      have hdiv : 3 ^ k₁ * m₁ = 3 ^ k₁ * (m₂ * 3 ^ (k₂ - k₁)) := by
        calc 3 ^ k₁ * m₁ = m₁ * 3 ^ k₁ := mul_comm _ _
          _ = m₂ * 3 ^ k₂ := heq
          _ = m₂ * (3 ^ k₁ * 3 ^ (k₂ - k₁)) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          _ = 3 ^ k₁ * (m₂ * 3 ^ (k₂ - k₁)) := by ring
      have hm1 : m₁ = m₂ * 3 ^ (k₂ - k₁) := Nat.eq_of_mul_eq_mul_left (by positivity) hdiv
      have h3dvd : 3 ∣ m₁ := by
        rw [hm1]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) m₂
      exact hm₁ h3dvd
    subst hk
    exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) heq, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Exact Fourier expansion of `solU2NormSq u θ N x`. -/
private lemma solU2NormSq_fourier (u : ℂ) (θ : ℝ) (N : ℕ) (x : ℕ → ℂ)
    (hsupp : ∀ k, N ≤ k → x k = 0) :
    let A : ℝ := 1 + ‖u‖ ^ 2
    let z : ℕ → ℂ := fun k => starRingEnd ℂ u * x (k + 1) * starRingEnd ℂ (x k)
    let c1 : ℕ → ℂ := fun k =>
      ((‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) / (A ^ 2 : ℂ) +
      (z k + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z k)) / (A ^ 2 : ℂ)
    let c2 : ℕ → ℂ := fun k => z k / (A : ℂ)
    let c5 : ℕ → ℂ := fun k => (starRingEnd ℂ u) ^ 2 * x (k + 2) * starRingEnd ℂ (x k) / (A ^ 2 : ℂ)
    solU2NormSq u θ N x =
      (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) +
      ∑ k ∈ Finset.range N,
        (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)).re +
         2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)).re +
         2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)).re) := by
  intro A z c1 c2 c5
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hA2_ne : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hA_ne
  let a : ℕ → ℂ := fun s => x s
  let b : ℕ → ℂ := fun s => if 1 ≤ s then
    u * (eChar (-(2 * (3 : ℝ) ^ (s - 1) * θ)) + eChar (-((3 : ℝ) ^ (s - 1) * θ))) * x (s - 1) else 0
  let d : ℕ → ℂ := fun s => if 2 ≤ s then
    u ^ 2 * eChar (-(5 * (3 : ℝ) ^ (s - 2) * θ)) * x (s - 2) else 0
  have hnormC : ((A ^ 2 * solU2NormSq u θ N x : ℝ) : ℂ) =
      ∑ s ∈ Finset.range (N + 2), ((‖a s + b s + d s‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]; congr 1
    unfold solU2NormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold solU2
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hA_pos.le, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hA_pos.ne'), one_mul]
  have hu_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * starRingEnd ℂ u := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hterm : ∀ s : ℕ, ((‖a s + b s + d s‖ ^ 2 : ℝ) : ℂ) =
      ((‖a s‖ ^ 2 + ‖b s‖ ^ 2 + ‖d s‖ ^ 2 : ℝ) : ℂ) +
      (a s * starRingEnd ℂ (b s) + starRingEnd ℂ (a s * starRingEnd ℂ (b s))) +
      (b s * starRingEnd ℂ (d s) + starRingEnd ℂ (b s * starRingEnd ℂ (d s))) +
      (a s * starRingEnd ℂ (d s) + starRingEnd ℂ (a s * starRingEnd ℂ (d s))) := fun s => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_add, ← Complex.mul_conj, map_add,
               map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hsum_a : ∑ s ∈ Finset.range (N + 2), ((‖a s‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range N, ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [a, hsupp N le_rfl, hsupp (N + 1) (by omega)]
  have hsum_d : ∑ s ∈ Finset.range (N + 2), ((‖d s‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range N, ((‖u‖ ^ 4 * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [d, show ¬ (2 ≤ (0 : ℕ)) by decide, show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte,
               norm_zero, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega), show k + 1 + 1 - 2 = k by omega,
        norm_mul, norm_mul, norm_pow, norm_eChar, mul_one, mul_pow, ← pow_mul]
  have hsum_b : ∑ s ∈ Finset.range (N + 2), ((‖b s‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range N,
        (((2 * ‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) +
         ((‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) *
           (eChar (((3 ^ k : ℕ) : ℝ) * θ) + eChar (-(((3 ^ k : ℕ) : ℝ) * θ)))) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [b, show ¬ (1 ≤ (0 : ℕ)) by decide, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0),
               Complex.ofReal_zero, add_zero, show N + 1 - 1 = N by omega, hsupp N le_rfl,
               mul_zero, ite_self]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega), show k + 1 - 1 = k by omega,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_mul, map_add, eChar_conj]
    have h1 : eChar (-(2 * (3 : ℝ) ^ k * θ)) * eChar (2 * (3 : ℝ) ^ k * θ) = 1 := by
      rw [← eChar_add]; simp [eChar_zero]
    have h2 : eChar (-((3 : ℝ) ^ k * θ)) * eChar ((3 : ℝ) ^ k * θ) = 1 := by
      rw [← eChar_add]; simp [eChar_zero]
    have h3 : eChar (-(2 * (3 : ℝ) ^ k * θ)) * eChar ((3 : ℝ) ^ k * θ) =
        eChar (-(((3 ^ k : ℕ) : ℝ) * θ)) := by
      rw [← eChar_add]; congr 1; push_cast; ring
    have h4 : eChar (-((3 : ℝ) ^ k * θ)) * eChar (2 * (3 : ℝ) ^ k * θ) =
        eChar (((3 ^ k : ℕ) : ℝ) * θ) := by
      rw [← eChar_add]; congr 1; push_cast; ring
    have hneg1 : -(-(2 * (3 : ℝ) ^ k * θ)) = 2 * (3 : ℝ) ^ k * θ := by ring
    have hneg2 : -(-((3 : ℝ) ^ k * θ)) = (3 : ℝ) ^ k * θ := by ring
    rw [hneg1, hneg2]
    push_cast
    calc
      u * (eChar (-(2 * (3 : ℝ) ^ k * θ)) + eChar (-((3 : ℝ) ^ k * θ))) * x k *
        (starRingEnd ℂ u * (eChar (2 * (3 : ℝ) ^ k * θ) + eChar ((3 : ℝ) ^ k * θ)) *
          starRingEnd ℂ (x k))
          = (u * starRingEnd ℂ u) * (x k * starRingEnd ℂ (x k)) *
              (eChar (-(2 * (3 : ℝ) ^ k * θ)) * eChar (2 * (3 : ℝ) ^ k * θ) +
               eChar (-((3 : ℝ) ^ k * θ)) * eChar ((3 : ℝ) ^ k * θ) +
               eChar (-(2 * (3 : ℝ) ^ k * θ)) * eChar ((3 : ℝ) ^ k * θ) +
               eChar (-((3 : ℝ) ^ k * θ)) * eChar (2 * (3 : ℝ) ^ k * θ)) := by ring
      _ = (u * starRingEnd ℂ u) * (x k * starRingEnd ℂ (x k)) *
            (1 + 1 + eChar (-(((3 ^ k : ℕ) : ℝ) * θ)) + eChar (((3 ^ k : ℕ) : ℝ) * θ)) := by
            rw [h1, h2, h3, h4]
      _ = _ := by rw [← hu_sq, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hsum_ab : ∑ s ∈ Finset.range (N + 2), a s * starRingEnd ℂ (b s) =
      ∑ k ∈ Finset.range N,
        z k * (eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ) + eChar (((3 ^ k : ℕ) : ℝ) * θ)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [a, b, show ¬ (1 ≤ (0 : ℕ)) by decide, ↓reduceIte, map_zero, mul_zero, add_zero,
               hsupp (N + 1) (by omega), zero_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega), show k + 1 - 1 = k by omega]
    simp only [map_mul, map_add, eChar_conj, z]
    have hneg1 : -(-(2 * (3 : ℝ) ^ k * θ)) = ((2 * 3 ^ k : ℕ) : ℝ) * θ := by push_cast; ring
    have hneg2 : -(-((3 : ℝ) ^ k * θ)) = ((3 ^ k : ℕ) : ℝ) * θ := by push_cast; ring
    rw [hneg1, hneg2]; ring
  have hsum_bd : ∑ s ∈ Finset.range (N + 2), b s * starRingEnd ℂ (d s) =
      ∑ k ∈ Finset.range N,
        ((‖u‖ ^ 2 : ℝ) : ℂ) * z k *
          (eChar (-(((3 ^ k : ℕ) : ℝ) * θ)) + eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [b, d, show ¬ (2 ≤ (0 : ℕ)) by decide, show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte,
               map_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
        show k + 1 + 1 - 2 = k by omega]
    simp only [map_mul, map_pow, eChar_conj, z]
    have hneg : -(-(5 * (3 : ℝ) ^ k * θ)) = 5 * (3 : ℝ) ^ k * θ := by ring
    rw [hneg]
    have h1 : eChar (-(2 * (3 : ℝ) ^ (k + 1) * θ)) * eChar (5 * (3 : ℝ) ^ k * θ) =
        eChar (-(((3 ^ k : ℕ) : ℝ) * θ)) := by
      rw [← eChar_add]; congr 1; rw [pow_succ]; push_cast; ring
    have h2 : eChar (-((3 : ℝ) ^ (k + 1) * θ)) * eChar (5 * (3 : ℝ) ^ k * θ) =
        eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ) := by
      rw [← eChar_add]; congr 1; rw [pow_succ]; push_cast; ring
    calc
      u * (eChar (-(2 * (3 : ℝ) ^ (k + 1) * θ)) + eChar (-((3 : ℝ) ^ (k + 1) * θ))) * x (k + 1) *
        ((starRingEnd ℂ u) ^ 2 * eChar (5 * (3 : ℝ) ^ k * θ) * starRingEnd ℂ (x k))
          = (u * starRingEnd ℂ u) * (starRingEnd ℂ u * x (k + 1) * starRingEnd ℂ (x k)) *
              (eChar (-(2 * (3 : ℝ) ^ (k + 1) * θ)) * eChar (5 * (3 : ℝ) ^ k * θ) +
               eChar (-((3 : ℝ) ^ (k + 1) * θ)) * eChar (5 * (3 : ℝ) ^ k * θ)) := by ring
      _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ u * x (k + 1) * starRingEnd ℂ (x k)) *
            (eChar (-(((3 ^ k : ℕ) : ℝ) * θ)) + eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)) := by
            rw [← hu_sq, h1, h2]
  have hsum_ad : ∑ s ∈ Finset.range (N + 2), a s * starRingEnd ℂ (d s) =
      ∑ k ∈ Finset.range N,
        (starRingEnd ℂ u) ^ 2 * x (k + 2) * starRingEnd ℂ (x k) *
          eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [a, d, show ¬ (2 ≤ (0 : ℕ)) by decide, show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte,
               map_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega), show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 = k + 2 by omega]
    simp only [map_mul, map_pow, eChar_conj]
    have hneg : -(-(5 * (3 : ℝ) ^ k * θ)) = ((5 * 3 ^ k : ℕ) : ℝ) * θ := by push_cast; ring
    rw [hneg]; ring
  -- Combine all sums and take `.re`.
  have hC : ((A ^ 2 * solU2NormSq u θ N x : ℝ) : ℂ) =
      ∑ k ∈ Finset.range N,
        (((A ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) +
         (((A ^ 2 : ℝ) : ℂ) * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)) +
          starRingEnd ℂ (((A ^ 2 : ℝ) : ℂ) * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)))) +
         (((A ^ 2 : ℝ) : ℂ) * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)) +
          starRingEnd ℂ (((A ^ 2 : ℝ) : ℂ) * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)))) +
         (((A ^ 2 : ℝ) : ℂ) * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)) +
          starRingEnd ℂ (((A ^ 2 : ℝ) : ℂ) * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ))))) := by
    rw [hnormC]
    simp_rw [hterm, Finset.sum_add_distrib, Complex.ofReal_add, Finset.sum_add_distrib, ← map_sum]
    rw [hsum_a, hsum_b, hsum_d, hsum_ab, hsum_bd, hsum_ad]
    simp only [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hAc1 : ((A ^ 2 : ℝ) : ℂ) * c1 k =
        ((‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) + (z k + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z k)) := by
      dsimp only [c1]
      rw [mul_add, Complex.ofReal_pow, mul_div_cancel₀ _ hA2_ne, mul_div_cancel₀ _ hA2_ne]
    have hAc2 : ((A ^ 2 : ℝ) : ℂ) * c2 k = (A : ℂ) * z k := by
      dsimp only [c2]
      rw [Complex.ofReal_pow, sq, mul_assoc, mul_div_cancel₀ _ hA_ne]
    have hAc5 : ((A ^ 2 : ℝ) : ℂ) * c5 k =
        (starRingEnd ℂ u) ^ 2 * x (k + 2) * starRingEnd ℂ (x k) := by
      dsimp only [c5]
      rw [Complex.ofReal_pow, mul_div_cancel₀ _ hA2_ne]
    have hAc1e : ((A ^ 2 : ℝ) : ℂ) * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)) =
        (((‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) + (z k + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z k))) *
          eChar (((3 ^ k : ℕ) : ℝ) * θ) := by rw [← mul_assoc, hAc1]
    have hAc2e : ((A ^ 2 : ℝ) : ℂ) * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)) =
        ((A : ℂ) * z k) * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ) := by rw [← mul_assoc, hAc2]
    have hAc5e : ((A ^ 2 : ℝ) : ℂ) * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)) =
        ((starRingEnd ℂ u) ^ 2 * x (k + 2) * starRingEnd ℂ (x k)) *
          eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ) := by rw [← mul_assoc, hAc5]
    rw [hAc1e, hAc2e, hAc5e]
    have hneg_neg : -(-(((3 ^ k : ℕ) : ℝ) * θ)) = ((3 ^ k : ℕ) : ℝ) * θ := by ring
    have hA_def : (A : ℂ) = 1 + ((‖u‖ ^ 2 : ℝ) : ℂ) := by dsimp only [A]; push_cast; ring
    have hA2_def : ((A ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) =
        ((‖x k‖ ^ 2 : ℝ) : ℂ) + ((2 * ‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) +
        ((‖u‖ ^ 4 * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [A]; push_cast; ring
    have hconj_ab :
        starRingEnd ℂ (z k * (eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ) + eChar (((3 ^ k : ℕ) : ℝ) * θ))) =
        starRingEnd ℂ (z k) * (eChar (-(((2 * 3 ^ k : ℕ) : ℝ) * θ)) + eChar (-(((3 ^ k : ℕ) : ℝ) * θ))) := by
      rw [map_mul, map_add, eChar_conj, eChar_conj]
    have hconj_bd :
        starRingEnd ℂ (((‖u‖ ^ 2 : ℝ) : ℂ) * z k *
          (eChar (-(((3 ^ k : ℕ) : ℝ) * θ)) + eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ))) =
        ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z k) *
          (eChar (((3 ^ k : ℕ) : ℝ) * θ) + eChar (-(((2 * 3 ^ k : ℕ) : ℝ) * θ))) := by
      rw [map_mul, map_mul, map_add, Complex.conj_ofReal, eChar_conj, eChar_conj, hneg_neg]
    have hconj_c1 :
        starRingEnd ℂ ((((‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) +
          (z k + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z k))) * eChar (((3 ^ k : ℕ) : ℝ) * θ)) =
        (((‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) +
          (starRingEnd ℂ (z k) + ((‖u‖ ^ 2 : ℝ) : ℂ) * z k)) * eChar (-(((3 ^ k : ℕ) : ℝ) * θ)) := by
      simp only [map_mul, map_add, Complex.conj_ofReal, eChar_conj,
                 RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hconj_c2 :
        starRingEnd ℂ (((A : ℂ) * z k) * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)) =
        ((A : ℂ) * starRingEnd ℂ (z k)) * eChar (-(((2 * 3 ^ k : ℕ) : ℝ) * θ)) := by
      rw [map_mul, map_mul, Complex.conj_ofReal, eChar_conj]
    rw [hconj_ab, hconj_bd, hconj_c1, hconj_c2, hA_def, hA2_def]
    ring
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.add_re, Complex.conj_re,
             Complex.re_ofReal_mul] at hre
  have hdiv : A ^ 2 * solU2NormSq u θ N x =
      A ^ 2 * ((∑ k ∈ Finset.range N, ‖x k‖ ^ 2) +
        ∑ k ∈ Finset.range N,
          (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)).re +
           2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)).re +
           2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)).re)) := by
    rw [hre, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hA_pos.ne') hdiv

/-- Continuity of a finite sum of real-valued functions. -/
private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Interval integrability of a finite sum of real-valued functions. -/
private lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of interval integrals over a finite sum. -/
private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert hx
    have hrem : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
          (intervalIntegrable_finset_sum_real s f hrem),
        ih hrem, Finset.sum_insert hx]

/-- Interval integrability of an open-ray indicator `if u < t then f t else 0`. -/
private lemma intervalIntegrable_indicator_Ioi {a b u : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => if u < t then f t else 0) volume a b := by
  have hfun : (fun t => if u < t then f t else 0) = Set.indicator (Set.Ioi u) f := by
    ext t; simp [Set.indicator]
  rw [hfun]
  exact ⟨hf.1.indicator measurableSet_Ioi, hf.2.indicator measurableSet_Ioi⟩

/-- **Theorem 7 (Wave 266B — Exact `L = 2` Difference Kernel & Alternating-Vector Indefiniteness).**
1. For ALL `u : ℂ`, EVERY finitely supported `x : ℕ → ℂ` (`∀ k ≥ N, x k = 0`), and EVERY `j : ℕ`,
   with `p = 1 / (1 + ‖u‖^2)` and `q = ‖u‖^2 / (1 + ‖u‖^2)`:
   `∫ θ in 0..1, (cos(2π 3^j θ) - cos(2π 2·3^j θ)) * ‖U_u^{(2)}(θ) x‖_2^2 = p * q * ‖x j‖^2`.
2. For every `W ≥ 3` and `x_j = (-1)^j / √W` (`0 ≤ j < W`), the `L = 2` tridiagonal form equals
   `(1/4) ∑ |x_j|^2 + (1/2) ∑ Re(x_j conj(x_{j+1})) = -1/4 + 1 / (2 W) < 0`. -/
theorem theorem_sol_L2_difference_kernel_and_alt_indefiniteness :
    -- (a) Exact L = 2 off-diagonal-annihilating difference kernel
    (∀ (u : ℂ) (N : ℕ) (x : ℕ → ℂ), (∀ k, N ≤ k → x k = 0) → ∀ j : ℕ,
      let p : ℝ := 1 / (1 + ‖u‖ ^ 2)
      let q : ℝ := ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)
      (∫ θ in (0 : ℝ)..1,
        (Real.cos (2 * Real.pi * (3 : ℝ) ^ j * θ) -
         Real.cos (2 * Real.pi * 2 * (3 : ℝ) ^ j * θ)) * solU2NormSq u θ N x) =
        p * q * ‖x j‖ ^ 2) ∧
    -- (b) Exact alternating-vector indefiniteness at u = 1
    (∀ W : ℕ, 3 ≤ W →
      let xAlt : ℕ → ℂ := fun j =>
        if j < W then (((-1 : ℝ) ^ j / Real.sqrt (W : ℝ) : ℝ) : ℂ) else 0
      (1 / 4 : ℝ) * (∑ j ∈ Finset.range W, ‖xAlt j‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ j ∈ Finset.range (W - 1), (xAlt j * starRingEnd ℂ (xAlt (j + 1))).re) =
        -(1 / 4 : ℝ) + 1 / (2 * (W : ℝ)) ∧
      -(1 / 4 : ℝ) + 1 / (2 * (W : ℝ)) < 0) := by
  constructor
  · intro u N x hsupp j p q
    set A : ℝ := 1 + ‖u‖ ^ 2
    let z : ℕ → ℂ := fun k => starRingEnd ℂ u * x (k + 1) * starRingEnd ℂ (x k)
    let c1 : ℕ → ℂ := fun k =>
      ((‖u‖ ^ 2 * ‖x k‖ ^ 2 : ℝ) : ℂ) / (A ^ 2 : ℂ) +
      (z k + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z k)) / (A ^ 2 : ℂ)
    let c2 : ℕ → ℂ := fun k => z k / (A : ℂ)
    let c5 : ℕ → ℂ := fun k => (starRingEnd ℂ u) ^ 2 * x (k + 2) * starRingEnd ℂ (x k) / (A ^ 2 : ℂ)
    -- Compute `∫ cos(2π m θ) * solU2NormSq` for `m = 3^j` and `m = 2 * 3^j`.
    have hmode : ∀ (m : ℕ), 0 < m →
        (∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * θ) * solU2NormSq u θ N x) =
        ∑ k ∈ Finset.range N,
          ((if m = 3 ^ k then (c1 k).re else 0) +
           (if m = 2 * 3 ^ k then (c2 k).re else 0) +
           (if m = 5 * 3 ^ k then (c5 k).re else 0)) := by
      intro m hm
      have hfun : (fun θ : ℝ => Real.cos (2 * Real.pi * (m : ℝ) * θ) * solU2NormSq u θ N x) =
          fun θ : ℝ =>
            (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) * Real.cos (2 * Real.pi * (m : ℝ) * θ) +
            ∑ k ∈ Finset.range N,
              (Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)).re) +
               Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)).re) +
               Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)).re)) := by
        ext θ
        rw [solU2NormSq_fourier u θ N x hsupp, mul_add]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c1, c2, c5, z, A]; ring
      rw [hfun]
      have hcont_cos : Continuous (fun θ : ℝ => Real.cos (2 * Real.pi * (m : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hcont_term : ∀ (c : ℂ) (n : ℕ), Continuous (fun θ : ℝ =>
          Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c * eChar (((n : ℕ) : ℝ) * θ)).re)) :=
        fun c n => hcont_cos.mul (continuous_const.mul
          (Complex.continuous_re.comp (continuous_const.mul
            (continuous_eChar.comp (continuous_const.mul continuous_id)))))
      have hint1 : IntervalIntegrable
          (fun θ : ℝ => (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) * Real.cos (2 * Real.pi * (m : ℝ) * θ))
          volume 0 1 := (continuous_const.mul hcont_cos).intervalIntegrable 0 1
      have hint_k : ∀ k ∈ Finset.range N, IntervalIntegrable (fun θ : ℝ =>
          Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)).re) +
          Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)).re) +
          Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)).re))
          volume 0 1 := fun k _ =>
        (((hcont_term (c1 k) (3 ^ k)).add (hcont_term (c2 k) (2 * 3 ^ k))).add
          (hcont_term (c5 k) (5 * 3 ^ k))).intervalIntegrable 0 1
      have hint_sum : IntervalIntegrable (fun θ : ℝ =>
          ∑ k ∈ Finset.range N,
            (Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)).re) +
             Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)).re) +
             Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)).re)))
          volume 0 1 := intervalIntegrable_finset_sum_real (Finset.range N) _ hint_k
      rw [intervalIntegral.integral_add hint1 hint_sum,
          intervalIntegral.integral_const_mul,
          show (∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * θ)) =
            ∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((m : ℤ) : ℝ) * θ) by push_cast; rfl,
          integral_cos_int (m : ℤ), ite_eq_right (Int.natCast_ne_zero.mpr hm.ne'), mul_zero, zero_add,
          intervalIntegral_finset_sum_real (Finset.range N) _ hint_k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi1 : IntervalIntegrable _ volume 0 1 := (hcont_term (c1 k) (3 ^ k)).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable _ volume 0 1 := (hcont_term (c2 k) (2 * 3 ^ k)).intervalIntegrable 0 1
      have hi5 : IntervalIntegrable _ volume 0 1 := (hcont_term (c5 k) (5 * 3 ^ k)).intervalIntegrable 0 1
      have h125 :
          (∫ t in (0 : ℝ)..1,
            (Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * t)).re) +
             Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * t)).re)) +
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * t)).re)) =
          (∫ t in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * t)).re) +
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * t)).re)) +
          (∫ t in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * t)).re)) :=
        intervalIntegral.integral_add (hi1.add hi2) hi5
      have h12 :
          (∫ t in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * t)).re) +
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * t)).re)) =
          (∫ t in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * t)).re)) +
          (∫ t in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * t)).re)) :=
        intervalIntegral.integral_add hi1 hi2
      rw [h125, h12]
      have heval : ∀ (n : ℕ) (c : ℂ), 0 < n →
          (∫ θ in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (m : ℝ) * θ) * (2 * (c * eChar (((n : ℕ) : ℝ) * θ)).re)) =
          if m = n then c.re else 0 := by
        intro n c hn
        have h := integral_cos_mul_re_eChar (m : ℤ) (n : ℤ) c
          (Int.natCast_ne_zero.mpr hm.ne') (Int.natCast_ne_zero.mpr hn.ne')
        simp only [Int.cast_natCast] at h
        rw [h]
        have heq_iff : ((m : ℤ) = (n : ℤ) ∨ (m : ℤ) = -(n : ℤ)) ↔ m = n := by omega
        exact if_congr heq_iff rfl rfl
      rw [heval (3 ^ k) (c1 k) (by positivity),
          heval (2 * 3 ^ k) (c2 k) (by positivity),
          heval (5 * 3 ^ k) (c5 k) (by positivity)]
    have hcont_norm : Continuous (fun θ : ℝ => solU2NormSq u θ N x) := by
      have hfun : (fun θ : ℝ => solU2NormSq u θ N x) = fun θ : ℝ =>
          (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) +
          ∑ k ∈ Finset.range N,
            (2 * (c1 k * eChar (((3 ^ k : ℕ) : ℝ) * θ)).re +
             2 * (c2 k * eChar (((2 * 3 ^ k : ℕ) : ℝ) * θ)).re +
             2 * (c5 k * eChar (((5 * 3 ^ k : ℕ) : ℝ) * θ)).re) :=
        funext fun θ => solU2NormSq_fourier u θ N x hsupp
      rw [hfun]
      have hc : ∀ (c : ℂ) (n : ℕ), Continuous (fun θ : ℝ => 2 * (c * eChar (((n : ℕ) : ℝ) * θ)).re) :=
        fun c n => continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
          (continuous_eChar.comp (continuous_const.mul continuous_id))))
      exact continuous_const.add (continuous_finset_sum_real (Finset.range N) _ fun k _ =>
        ((hc (c1 k) (3 ^ k)).add (hc (c2 k) (2 * 3 ^ k))).add (hc (c5 k) (5 * 3 ^ k)))
    have hint_a : IntervalIntegrable
        (fun θ : ℝ => Real.cos (2 * Real.pi * (3 : ℝ) ^ j * θ) * solU2NormSq u θ N x) volume 0 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcont_norm).intervalIntegrable 0 1
    have hint_b : IntervalIntegrable
        (fun θ : ℝ => Real.cos (2 * Real.pi * 2 * (3 : ℝ) ^ j * θ) * solU2NormSq u θ N x) volume 0 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcont_norm).intervalIntegrable 0 1
    have hsub_fun :
        (fun θ : ℝ => (Real.cos (2 * Real.pi * (3 : ℝ) ^ j * θ) -
           Real.cos (2 * Real.pi * 2 * (3 : ℝ) ^ j * θ)) * solU2NormSq u θ N x) =
        fun θ : ℝ =>
          Real.cos (2 * Real.pi * (3 : ℝ) ^ j * θ) * solU2NormSq u θ N x -
          Real.cos (2 * Real.pi * 2 * (3 : ℝ) ^ j * θ) * solU2NormSq u θ N x := by
      ext θ; ring
    rw [hsub_fun, intervalIntegral.integral_sub hint_a hint_b]
    have hcast1 : (fun θ : ℝ => Real.cos (2 * Real.pi * (3 : ℝ) ^ j * θ) * solU2NormSq u θ N x) =
        fun θ : ℝ => Real.cos (2 * Real.pi * ((3 ^ j : ℕ) : ℝ) * θ) * solU2NormSq u θ N x := by
      ext θ; push_cast; rfl
    have hcast2 : (fun θ : ℝ => Real.cos (2 * Real.pi * 2 * (3 : ℝ) ^ j * θ) * solU2NormSq u θ N x) =
        fun θ : ℝ => Real.cos (2 * Real.pi * ((2 * 3 ^ j : ℕ) : ℝ) * θ) * solU2NormSq u θ N x := by
      ext θ; push_cast; ring_nf
    rw [hcast1, hcast2, hmode (3 ^ j) (by positivity), hmode (2 * 3 ^ j) (by positivity),
        ← Finset.sum_sub_distrib]
    have hterm_eq : ∀ k : ℕ,
        ((if 3 ^ j = 3 ^ k then (c1 k).re else 0) +
         (if 3 ^ j = 2 * 3 ^ k then (c2 k).re else 0) +
         (if 3 ^ j = 5 * 3 ^ k then (c5 k).re else 0)) -
        ((if 2 * 3 ^ j = 3 ^ k then (c1 k).re else 0) +
         (if 2 * 3 ^ j = 2 * 3 ^ k then (c2 k).re else 0) +
         (if 2 * 3 ^ j = 5 * 3 ^ k then (c5 k).re else 0)) =
        if k = j then p * q * ‖x j‖ ^ 2 else 0 := by
      intro k
      have h12 : 3 ^ j ≠ 2 * 3 ^ k := by
        intro h
        have := (freq_3pow_eq_iff 1 2 (by decide) (by decide) j k).mp (by simpa using h)
        omega
      have h15 : 3 ^ j ≠ 5 * 3 ^ k := by
        intro h
        have := (freq_3pow_eq_iff 1 5 (by decide) (by decide) j k).mp (by simpa using h)
        omega
      have h21 : 2 * 3 ^ j ≠ 3 ^ k := by
        intro h
        have := (freq_3pow_eq_iff 2 1 (by decide) (by decide) j k).mp (by simpa using h)
        omega
      have h25 : 2 * 3 ^ j ≠ 5 * 3 ^ k := by
        intro h
        have := (freq_3pow_eq_iff 2 5 (by decide) (by decide) j k).mp (by simpa using h)
        omega
      have h11 : 3 ^ j = 3 ^ k ↔ k = j := by
        constructor
        · intro h
          exact ((freq_3pow_eq_iff 1 1 (by decide) (by decide) j k).mp (by simpa using h)).2.symm
        · rintro rfl; rfl
      have h22 : 2 * 3 ^ j = 2 * 3 ^ k ↔ k = j := by
        constructor
        · intro h
          exact ((freq_3pow_eq_iff 2 2 (by decide) (by decide) j k).mp h).2.symm
        · rintro rfl; rfl
      simp only [h12, h15, h21, h25, h11, h22, ↓reduceIte, add_zero, zero_add]
      split_ifs with hkj
      · subst hkj
        -- Compute `(c1 k).re - (c2 k).re = p * q * ‖x k‖^2`.
        have hc1_re : (c1 k).re = ‖u‖ ^ 2 * ‖x k‖ ^ 2 / A ^ 2 + (z k).re / A := by
          dsimp only [c1]
          rw [← Complex.ofReal_pow, Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re,
              Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re]
          have hA_pos : 0 < A := by dsimp only [A]; positivity
          have hA_eq : 1 + ‖u‖ ^ 2 = A := rfl
          field_simp [hA_pos.ne']
          linear_combination -((z k).re * A) * hA_eq
        have hc2_re : (c2 k).re = (z k).re / A := by
          dsimp only [c2]
          rw [Complex.div_ofReal_re]
        rw [hc1_re, hc2_re]
        dsimp only [p, q, A]
        have hA_pos : 0 < 1 + ‖u‖ ^ 2 := by positivity
        field_simp [hA_pos.ne']
        ring
      · ring
    simp_rw [hterm_eq]
    by_cases hjN : j < N
    · rw [Finset.sum_ite_eq' (Finset.range N) j]
      simp [hjN]
    · rw [Finset.sum_ite_eq' (Finset.range N) j]
      simp [hjN, hsupp j (by omega)]
  · -- (b) Alternating vector indefiniteness at u = 1
    intro W hW xAlt
    have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
    have hnorm : ∀ j ∈ Finset.range W, ‖xAlt j‖ ^ 2 = 1 / (W : ℝ) := by
      intro j hj
      have hjlt : j < W := Finset.mem_range.mp hj
      dsimp only [xAlt]
      rw [ite_eq_left hjlt, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          show ((-1 : ℝ) ^ j) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          Real.sq_sqrt hWpos.le]
    have hcross : ∀ j ∈ Finset.range (W - 1),
        (xAlt j * starRingEnd ℂ (xAlt (j + 1))).re = -(1 / (W : ℝ)) := by
      intro j hj
      have hjlt : j < W - 1 := Finset.mem_range.mp hj
      dsimp only [xAlt]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), Complex.conj_ofReal, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← sq, show ((-1 : ℝ) ^ j) ^ 2 = 1 by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
      calc
        ((-1 : ℝ) ^ j / Real.sqrt (W : ℝ)) * ((-1 : ℝ) ^ (j + 1) / Real.sqrt (W : ℝ))
            = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1)) / (Real.sqrt (W : ℝ) ^ 2) := by ring
        _ = -(1 / (W : ℝ)) := by rw [hsign, Real.sq_sqrt hWpos.le]; ring
    rw [Finset.sum_congr rfl hnorm, Finset.sum_congr rfl hcross,
        Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_one]
    constructor
    · field_simp [hWpos.ne']; ring
    · have hW3 : (3 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      have hlt : 1 / (2 * (W : ℝ)) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith

/-- Discrete roots-of-unity cosine sum vanishes whenever `N ∤ m`. -/
private lemma sum_cos_fiber_eq_zero_of_not_dvd (N : ℕ) (hN : 0 < N) (m : ℤ) (hndvd : ¬ ((N : ℤ) ∣ m))
    (θ₀ : ℝ) :
    ∑ r ∈ Finset.range N, Real.cos (2 * Real.pi * (m : ℝ) * (θ₀ + (r : ℝ)) / (N : ℝ)) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set ζ : ℂ := eChar ((m : ℝ) / (N : ℝ))
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ, eChar] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hre_eq : (2 * Real.pi * ((m : ℝ) / (N : ℝ))) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                 Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
                 Complex.im_ofNat] at him
      linarith
    have hm_eq : (m : ℝ) = (k : ℝ) * (N : ℝ) := by
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hdiv : (m : ℝ) / (N : ℝ) = (k : ℝ) := by
        apply mul_left_cancel₀ hpi
        linarith
      exact (div_eq_iff hNpos.ne').mp hdiv
    have hm_int : m = (N : ℤ) * k := by
      have : (m : ℝ) = (((N : ℤ) * k : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    exact hndvd ⟨k, hm_int⟩
  have hζ_pow : ζ ^ N = 1 := by
    dsimp only [ζ, eChar]
    rw [← Complex.exp_nat_mul]
    have hexp : (N : ℂ) * ((((2 * Real.pi * ((m : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hNne]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hgeom : ∑ r ∈ Finset.range N, ζ ^ r = 0 := by
    have h := geom_sum_mul ζ N
    rw [hζ_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hterm : ∀ r : ℕ,
      Real.cos (2 * Real.pi * (m : ℝ) * (θ₀ + (r : ℝ)) / (N : ℝ)) =
        (eChar ((m : ℝ) * θ₀ / (N : ℝ)) * ζ ^ r).re := by
    intro r
    have hpow : ζ ^ r = eChar ((m : ℝ) * (r : ℝ) / (N : ℝ)) := by
      dsimp only [ζ, eChar]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow, ← eChar_add, eChar_re]
    congr 1; ring
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, hgeom, mul_zero, Complex.zero_re]

/-- `8 ∤ (3^k + 1)` for every `k : ℕ`, since `3^k % 8 ∈ {1, 3}`. -/
private lemma eight_not_dvd_three_pow_add_one (k : ℕ) : ¬ (8 ∣ 3 ^ k + 1) := by
  have hmod : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num
  intro hdvd
  have := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.add_mod] at this
  rcases hmod with h | h <;> rw [h] at this <;> omega

/-- **Theorem 8 (Wave 266B — Exact `L = 4` Toeplitz Positivity & LTE `2^L`-Fiber Orthogonality).**
1. *(Exact 5-Diagonal Toeplitz Positivity via Discrete SOS):* For EVERY finitely supported
   `x : ℤ → ℂ` (supported on `S : Finset ℤ`),
   `(1/2) ∑ |x_j|^2 + (5/16) ∑ Re(x_j conj(x_{j+1})) + (1/16) ∑ Re(x_j conj(x_{j+2})) ≥ (1/4) ∑ |x_j|^2`.
2. *(Exact LTE `2^L`-Fiber `Y^2`-Orthogonality):* For every `L ≥ 2`, every `I ⊆ Finset.range (2^(L - 2))`,
   and every `θ₀ : ℝ`,
   `(1 / 2^L) * ∑ r ∈ Finset.range (2^L), (∑ s ∈ I, cos(2π 3^s (θ₀ + r) / 2^L))^2 = I.card / 2`. -/
theorem theorem_sol_L4_toeplitz_positivity_and_lte_fiber_orthogonality :
    -- (a) Exact 5-diagonal Toeplitz positivity on finitely supported `x : ℤ → ℂ`
    (∀ (S : Finset ℤ) (x : ℤ → ℂ), (∀ j, j ∉ S → x j = 0) →
      (1 / 4 : ℝ) * (∑ j ∈ S, ‖x j‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∑ j ∈ S, ‖x j‖ ^ 2) +
        (5 / 16 : ℝ) * (∑ j ∈ S, (x j * starRingEnd ℂ (x (j + 1))).re) +
        (1 / 16 : ℝ) * (∑ j ∈ S, (x j * starRingEnd ℂ (x (j + 2))).re)) ∧
    -- (b) Exact LTE `2^L`-fiber `Y^2`-orthogonality for `I ⊆ Finset.range (2^(L - 2))`
    (∀ (L : ℕ), 2 ≤ L → ∀ (I : Finset ℕ), I ⊆ Finset.range (2 ^ (L - 2)) → ∀ θ₀ : ℝ,
      (1 / (2 ^ L : ℝ)) *
        (∑ r ∈ Finset.range (2 ^ L),
          (∑ s ∈ I, Real.cos (2 * Real.pi * (3 : ℝ) ^ s * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) ^ 2) =
        (I.card : ℝ) / 2) := by
  constructor
  · -- (a) Exact discrete SOS identity over `T = S ∪ (S - 1) ∪ (S - 2)`
    intro S x hsupp
    let T : Finset ℤ := S ∪ S.image (· - 1) ∪ S.image (· - 2)
    have hST : S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
    have hshift0 : ∑ j ∈ T, ‖x j‖ ^ 2 = ∑ j ∈ S, ‖x j‖ ^ 2 := by
      refine (Finset.sum_subset hST ?_).symm
      intro j _ hjS; simp [hsupp j hjS]
    have hshift1 : ∑ j ∈ T, ‖x (j + 1)‖ ^ 2 = ∑ j ∈ S, ‖x j‖ ^ 2 := by
      have hsub : S.image (· - 1) ⊆ T :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have h1 : ∑ j ∈ T, ‖x (j + 1)‖ ^ 2 = ∑ j ∈ S.image (· - 1), ‖x (j + 1)‖ ^ 2 := by
        refine (Finset.sum_subset hsub ?_).symm
        intro j _ hjimg
        have hnotS : j + 1 ∉ S := by
          intro hmem
          exact hjimg (Finset.mem_image.mpr ⟨j + 1, hmem, by ring⟩)
        simp [hsupp (j + 1) hnotS]
      rw [h1, Finset.sum_image (fun a _ b _ h => by linarith)]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hshift2 : ∑ j ∈ T, ‖x (j + 2)‖ ^ 2 = ∑ j ∈ S, ‖x j‖ ^ 2 := by
      have hsub : S.image (· - 2) ⊆ T := Finset.subset_union_right
      have h1 : ∑ j ∈ T, ‖x (j + 2)‖ ^ 2 = ∑ j ∈ S.image (· - 2), ‖x (j + 2)‖ ^ 2 := by
        refine (Finset.sum_subset hsub ?_).symm
        intro j _ hjimg
        have hnotS : j + 2 ∉ S := by
          intro hmem
          exact hjimg (Finset.mem_image.mpr ⟨j + 2, hmem, by ring⟩)
        simp [hsupp (j + 2) hnotS]
      rw [h1, Finset.sum_image (fun a _ b _ h => by linarith)]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hcross01 : ∑ j ∈ T, (x j * starRingEnd ℂ (x (j + 1))).re =
        ∑ j ∈ S, (x j * starRingEnd ℂ (x (j + 1))).re := by
      refine (Finset.sum_subset hST ?_).symm
      intro j _ hjS; simp [hsupp j hjS]
    have hcross12 : ∑ j ∈ T, (x (j + 1) * starRingEnd ℂ (x (j + 2))).re =
        ∑ j ∈ S, (x j * starRingEnd ℂ (x (j + 1))).re := by
      have hsub : S.image (· - 1) ⊆ T :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have h1 : ∑ j ∈ T, (x (j + 1) * starRingEnd ℂ (x (j + 2))).re =
          ∑ j ∈ S.image (· - 1), (x (j + 1) * starRingEnd ℂ (x (j + 2))).re := by
        refine (Finset.sum_subset hsub ?_).symm
        intro j _ hjimg
        have hnotS : j + 1 ∉ S := fun hmem => hjimg (Finset.mem_image.mpr ⟨j + 1, hmem, by ring⟩)
        simp [hsupp (j + 1) hnotS]
      rw [h1, Finset.sum_image (fun a _ b _ h => by linarith)]
      refine Finset.sum_congr rfl fun j _ => by
        have : j - 1 + 1 = j := by ring
        have : j - 1 + 2 = j + 1 := by ring
        simp [‹j - 1 + 1 = j›, ‹j - 1 + 2 = j + 1›]
    have hcross02 : ∑ j ∈ T, (x j * starRingEnd ℂ (x (j + 2))).re =
        ∑ j ∈ S, (x j * starRingEnd ℂ (x (j + 2))).re := by
      refine (Finset.sum_subset hST ?_).symm
      intro j _ hjS; simp [hsupp j hjS]
    -- Pointwise norm expansions for `‖a + 2b + c‖^2` and `‖a + b‖^2`.
    have hsq3 : ∀ a b c : ℂ, ‖a + 2 * b + c‖ ^ 2 =
        ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + ‖c‖ ^ 2 +
        4 * (a * starRingEnd ℂ b).re + 4 * (b * starRingEnd ℂ c).re +
        2 * (a * starRingEnd ℂ c).re := by
      intro a b c
      have h : ((‖a + 2 * b + c‖ ^ 2 : ℝ) : ℂ) =
          (a + 2 * b + c) * starRingEnd ℂ (a + 2 * b + c) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, map_add, map_mul, map_ofNat] at hre
      rw [hre]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
                 Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
                 Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hsq2 : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * starRingEnd ℂ b).re := by
      intro a b
      have h : ((‖a + b‖ ^ 2 : ℝ) : ℂ) = (a + b) * starRingEnd ℂ (a + b) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, map_add] at hre
      rw [hre]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
                 Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hsos_nn : 0 ≤ (1 / 32 : ℝ) * (∑ j ∈ T, ‖x j + 2 * x (j + 1) + x (j + 2)‖ ^ 2) +
        (1 / 32 : ℝ) * (∑ j ∈ T, ‖x j + x (j + 1)‖ ^ 2) := by
      have h1 : 0 ≤ ∑ j ∈ T, ‖x j + 2 * x (j + 1) + x (j + 2)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ j ∈ T, ‖x j + x (j + 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hsos_eq :
        (1 / 32 : ℝ) * (∑ j ∈ T, ‖x j + 2 * x (j + 1) + x (j + 2)‖ ^ 2) +
        (1 / 32 : ℝ) * (∑ j ∈ T, ‖x j + x (j + 1)‖ ^ 2) =
        (1 / 4 : ℝ) * (∑ j ∈ S, ‖x j‖ ^ 2) +
        (5 / 16 : ℝ) * (∑ j ∈ S, (x j * starRingEnd ℂ (x (j + 1))).re) +
        (1 / 16 : ℝ) * (∑ j ∈ S, (x j * starRingEnd ℂ (x (j + 2))).re) := by
      simp_rw [hsq3, hsq2, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hshift0, hshift1, hshift2, hcross01, hcross12, hcross02]
      ring
    linarith
  · -- (b) Exact LTE `2^L`-fiber `Y^2`-orthogonality
    intro L hL I hI θ₀
    have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    -- Expand square and exchange sums: `∑_r (∑_s cos)^2 = ∑_{a∈I} ∑_{b∈I} (1/2) ∑_r (cos(diff) + cos(sum))`.
    have hexp : ∀ r : ℕ,
        (∑ s ∈ I, Real.cos (2 * Real.pi * (3 : ℝ) ^ s * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) ^ 2 =
        ∑ a ∈ I, ∑ b ∈ I, (1 / 2 : ℝ) *
          (Real.cos (2 * Real.pi * (((3 ^ a : ℤ) - (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) +
           Real.cos (2 * Real.pi * (((3 ^ a : ℤ) + (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) := by
      intro r
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hprod :
          Real.cos (2 * Real.pi * (3 : ℝ) ^ a * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) *
          Real.cos (2 * Real.pi * (3 : ℝ) ^ b * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) =
          (Real.cos (2 * Real.pi * (3 : ℝ) ^ a * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) +
                     2 * Real.pi * (3 : ℝ) ^ b * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) +
           Real.cos (2 * Real.pi * (3 : ℝ) ^ a * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) -
                     2 * Real.pi * (3 : ℝ) ^ b * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) / 2 := by
        rw [Real.cos_add, Real.cos_sub]; ring
      rw [hprod]
      have h1 : 2 * Real.pi * (3 : ℝ) ^ a * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) +
          2 * Real.pi * (3 : ℝ) ^ b * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) =
          2 * Real.pi * (((3 ^ a : ℤ) + (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) := by
        push_cast; ring
      have h2 : 2 * Real.pi * (3 : ℝ) ^ a * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) -
          2 * Real.pi * (3 : ℝ) ^ b * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) =
          2 * Real.pi * (((3 ^ a : ℤ) - (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ) := by
        push_cast; ring
      rw [h1, h2]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ I,
        ∑ r ∈ Finset.range (2 ^ L), ∑ b ∈ I, (1 / 2 : ℝ) *
          (Real.cos (2 * Real.pi * (((3 ^ a : ℤ) - (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) +
           Real.cos (2 * Real.pi * (((3 ^ a : ℤ) + (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) =
        (2 ^ L : ℝ) / 2 := by
      intro a ha
      rw [Finset.sum_comm]
      have ha_lt : a < 2 ^ (L - 2) := Finset.mem_range.mp (hI ha)
      have hb_eval : ∀ b ∈ I,
          ∑ r ∈ Finset.range (2 ^ L), (1 / 2 : ℝ) *
            (Real.cos (2 * Real.pi * (((3 ^ a : ℤ) - (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) +
             Real.cos (2 * Real.pi * (((3 ^ a : ℤ) + (3 ^ b : ℤ) : ℤ) : ℝ) * (θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) =
          if b = a then (2 ^ L : ℝ) / 2 else 0 := by
        intro b hb
        have hb_lt : b < 2 ^ (L - 2) := Finset.mem_range.mp (hI hb)
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        -- Show `2^L ∤ (3^a + 3^b)` always.
        have hsum_ndvd : ¬ (((2 ^ L : ℕ) : ℤ) ∣ ((3 ^ a : ℤ) + (3 ^ b : ℤ))) := by
          intro hdvd
          have hnat : 2 ^ L ∣ 3 ^ a + 3 ^ b := Int.ofNat_dvd.mp (by exact_mod_cast hdvd)
          by_cases hL2 : L = 2
          · subst hL2
            have ha0 : a = 0 := by omega
            have hb0 : b = 0 := by omega
            subst ha0; subst hb0; norm_num at hnat
          · have h8dvd : 8 ∣ 3 ^ a + 3 ^ b :=
              dvd_trans (show 8 ∣ 2 ^ L from by
                rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
                exact Nat.pow_dvd_pow 2 (by omega)) hnat
            wlog hab : a ≤ b generalizing a b
            · exact this b hb hb_lt a ha ha_lt (by simpa [add_comm] using hdvd)
                (by simpa [add_comm] using hnat) (by simpa [add_comm] using h8dvd) (by omega)
            have hfac : 3 ^ a + 3 ^ b = 3 ^ a * (3 ^ (b - a) + 1) := by
              rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hab]; ring
            rw [hfac] at h8dvd
            have hcop : Nat.Coprime 8 (3 ^ a) :=
              Nat.Coprime.pow_right a (by decide : Nat.Coprime 8 3)
            exact eight_not_dvd_three_pow_add_one (b - a) (hcop.dvd_of_dvd_mul_left h8dvd)
        have hcos_sum0 := sum_cos_fiber_eq_zero_of_not_dvd (2 ^ L) (by positivity)
          ((3 ^ a : ℤ) + (3 ^ b : ℤ)) hsum_ndvd θ₀
        rw [show ((2 ^ L : ℕ) : ℝ) = (2 ^ L : ℝ) by push_cast; rfl] at hcos_sum0
        rw [hcos_sum0, add_zero]
        by_cases hba : b = a
        · subst hba
          simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
                     Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
          push_cast; ring
        · simp only [hba, ↓reduceIte]
          -- Show `2^L ∤ (3^a - 3^b)` using `orderOf (3 : ZMod (2^L)) = 2^(L - 2)`.
          have hdiff_ndvd : ¬ (((2 ^ L : ℕ) : ℤ) ∣ ((3 ^ a : ℤ) - (3 ^ b : ℤ))) := by
            clear hsum_ndvd hcos_sum0
            intro hdvd
            have hL3 : 3 ≤ L := by
              by_contra hlt
              have hL2 : L = 2 := by omega
              subst hL2; omega
            have hmod : ((3 ^ a : ℕ) : ZMod (2 ^ L)) = ((3 ^ b : ℕ) : ZMod (2 ^ L)) := by
              rw [← sub_eq_zero]
              have hcast : (((3 ^ a : ℤ) - (3 ^ b : ℤ) : ℤ) : ZMod (2 ^ L)) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
              simpa using hcast
            wlog hab : a < b generalizing a b
            · exact this b hb hb_lt a ha ha_lt (Ne.symm hba)
                (by simpa [neg_sub] using dvd_neg.mpr hdvd) hmod.symm (by omega)
            have hpow_eq : (3 : ZMod (2 ^ L)) ^ a = (3 : ZMod (2 ^ L)) ^ b := by
              simpa using hmod
            have hdiff_pow : (3 : ZMod (2 ^ L)) ^ (b - a) = 1 := by
              have hmul := congrArg (((3 : ZMod (2 ^ L))⁻¹) ^ a * ·) hpow_eq
              have hcancel : ((3 : ZMod (2 ^ L))⁻¹) ^ a * (3 : ZMod (2 ^ L)) ^ a = 1 := by
                rw [← mul_pow, mul_comm, zmod_three_mul_inv L, one_pow]
              rw [hcancel, show b = a + (b - a) by omega, pow_add, ← mul_assoc, hcancel, one_mul] at hmul
              exact hmul.symm
            have hord := orderOf_dvd_of_pow_eq_one hdiff_pow
            rw [orderOf_three_zmod_two_pow L hL3] at hord
            have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hord (by omega)
            omega
          have hcos_diff0 := sum_cos_fiber_eq_zero_of_not_dvd (2 ^ L) (by positivity)
            ((3 ^ a : ℤ) - (3 ^ b : ℤ)) hdiff_ndvd θ₀
          rw [show ((2 ^ L : ℕ) : ℝ) = (2 ^ L : ℝ) by push_cast; rfl] at hcos_diff0
          rw [hcos_diff0, mul_zero]
      rw [Finset.sum_congr rfl hb_eval, Finset.sum_ite_eq' I a, ite_eq_left ha]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    field_simp [h2L_pos.ne']

/-- Exact word-collision energy `E_tilde L w = ∑_{k < L, w k = true} 2^(L - 1 - k) * 3^(popcount prefix k)`. -/
def wordEnergy (L : ℕ) (w : Fin L → Bool) : ℕ :=
  ∑ k : Fin L,
    if w k then
      2 ^ (L - 1 - k.val) * 3 ^ ((Finset.univ.filter (fun i : Fin L => i < k ∧ w i = true)).card)
    else 0

/-- Exact head-bit recurrence for `wordEnergy`:
`wordEnergy (L + 1) (Fin.cons false tail) = wordEnergy L tail`,
`wordEnergy (L + 1) (Fin.cons true tail) = 2^L + 3 * wordEnergy L tail`. -/
private lemma wordEnergy_cons (L : ℕ) (b : Bool) (tail : Fin L → Bool) :
    wordEnergy (L + 1) (Fin.cons b tail) =
      if b then 2 ^ L + 3 * wordEnergy L tail else wordEnergy L tail := by
  unfold wordEnergy
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.cons_succ]
  have hzero_filter :
      (Finset.univ.filter (fun i : Fin (L + 1) =>
        i < 0 ∧ (Fin.cons b tail : Fin (L + 1) → Bool) i = true)) = ∅ := by
    ext i; simp
  rw [hzero_filter, Finset.card_empty, pow_zero, mul_one]
  -- Evaluate the tail sum for both `b = false` and `b = true`.
  have hcard_succ : ∀ k : Fin L,
      (Finset.univ.filter (fun i : Fin (L + 1) =>
        i < k.succ ∧ (Fin.cons b tail : Fin (L + 1) → Bool) i = true)).card =
        (if b then 1 else 0) +
        (Finset.univ.filter (fun i : Fin L => i < k ∧ tail i = true)).card := by
    intro k
    let S := Finset.univ.filter (fun i : Fin (L + 1) =>
      i < k.succ ∧ (Fin.cons b tail : Fin (L + 1) → Bool) i = true)
    let T := Finset.univ.filter (fun i : Fin L => i < k ∧ tail i = true)
    have hsplit : S = (if b then {0} else ∅) ∪ T.image Fin.succ := by
      ext i
      refine Fin.cases ?_ ?_ i
      · cases b <;> simp [S, T, Fin.succ_ne_zero]
      · intro j
        cases b <;> simp [S, T, Fin.succ_lt_succ_iff]
    have hdisj : Disjoint (if b then ({0} : Finset (Fin (L + 1))) else ∅) (T.image Fin.succ) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases Finset.mem_image.mp hi2 with ⟨j, _, rfl⟩
      split_ifs at hi1
      · exact Fin.succ_ne_zero j (Finset.mem_singleton.mp hi1)
      · exact Finset.notMem_empty _ hi1
    change S.card = (if b then 1 else 0) + T.card
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective T (Fin.succ_injective L)]
    cases b <;> simp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcard_succ k]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Fin.val_succ,
               show L - (k.val + 1) = L - 1 - k.val by omega]
  · simp only [↓reduceIte]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcard_succ k]
    simp only [↓reduceIte, Fin.val_succ, show L - (k.val + 1) = L - 1 - k.val by omega]
    cases tail k
    · simp
    · simp only [↓reduceIte]
      rw [pow_add, pow_one]; ring

/-- **Theorem 9 (Wave 266B Barrier 3C — Exact Coherent Energy Sum).**
For every `L ≥ 1`, `∑_{w ∈ {0, 1}^L} E_tilde L w = L * 4^(L - 1)`. -/
theorem theorem_sol_exact_coherent_energy_sum (L : ℕ) (hL : 1 ≤ L) :
    ∑ w : Fin L → Bool, wordEnergy L w = L * 4 ^ (L - 1) := by
  have hstep : ∀ m : ℕ,
      ∑ w : Fin (m + 1) → Bool, wordEnergy (m + 1) w =
        4 * (∑ w : Fin m → Bool, wordEnergy m w) + 4 ^ m := by
    intro m
    let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
    have hsum_eq :
        ∑ w : Fin (m + 1) → Bool, wordEnergy (m + 1) w =
          ∑ p : Bool × (Fin m → Bool), wordEnergy (m + 1) (e p) :=
      (Equiv.sum_comp e (fun w => wordEnergy (m + 1) w)).symm
    rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue :
        ∑ tail : Fin m → Bool, wordEnergy (m + 1) (e (true, tail)) =
          4 ^ m + 3 * ∑ tail : Fin m → Bool, wordEnergy m tail := by
      have hpt : ∀ tail : Fin m → Bool,
          wordEnergy (m + 1) (e (true, tail)) = 2 ^ m + 3 * wordEnergy m tail := fun tail => by
        simpa [e] using wordEnergy_cons m true tail
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
               Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      have h4 : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
      rw [h4]
    have hfalse :
        ∑ tail : Fin m → Bool, wordEnergy (m + 1) (e (false, tail)) =
          ∑ tail : Fin m → Bool, wordEnergy m tail := by
      refine Finset.sum_congr rfl fun tail _ => ?_
      simpa [e] using wordEnergy_cons m false tail
    rw [htrue, hfalse]
    ring
  induction L, hL using Nat.le_induction with
  | base =>
    rw [hstep 0]
    have h0 : ∑ w : Fin 0 → Bool, wordEnergy 0 w = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [wordEnergy]
    rw [h0]; norm_num
  | succ m hm ih =>
    rw [hstep m, ih]
    have h4 : 4 * (m * 4 ^ (m - 1)) = m * 4 ^ m := by
      calc 4 * (m * 4 ^ (m - 1)) = m * (4 * 4 ^ (m - 1)) := by ring
        _ = m * 4 ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
    rw [h4, show m + 1 - 1 = m by omega]
    ring

end Pillar2SOLAndH1Closure

/-! ============================================================================================
## PILLAR 3 — `Ω_1` SCALING CONJUGACY, MULTI-PRIME AFFINE-TRANSLATION ERGODICITY & `L^2`
## ISOMETRY, & STURMIAN TELESCOPING + `m`-VALLEY + KOKSMA–HLAWKA CYCLE BOUND
============================================================================================ -/

section Pillar3Omega1MultiPrimeSturmian

/-- Unit-cut killed Syracuse Markov operator `P_{3, c}^{[R₀, ∞)} φ x`. -/
noncomputable def P_killed (c R₀ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) *
    (if R₀ ≤ (3 * x + c) / (2 : ℝ) ^ (a + 1) then φ ((3 * x + c) / (2 : ℝ) ^ (a + 1)) else 0)

/-- **Theorem 10 (Wave 266D — Exact `Ω_1` Scaling Conjugacy `P_{3, c}^{[1, ∞)} ≅ P_{3, +1}^{[1/c, ∞)}`).**
For every real `c > 0`, `x ≥ 1`, and `φ : ℝ → ℝ`,
`P_killed c 1 (fun y => φ (y / c)) x = P_killed 1 (1 / c) φ (x / c)`. -/
theorem theorem_omega1_scaling_conjugacy_3x_plus_c (c x : ℝ) (hc : 0 < c) (_hx : 1 ≤ x)
    (φ : ℝ → ℝ) :
    P_killed c 1 (fun y => φ (y / c)) x = P_killed 1 (1 / c) φ (x / c) := by
  unfold P_killed
  refine tsum_congr fun a => ?_
  have harg : (3 * x + c) / (2 : ℝ) ^ (a + 1) / c = (3 * (x / c) + 1) / (2 : ℝ) ^ (a + 1) := by
    field_simp [hc.ne']
  have hcond : (1 : ℝ) ≤ (3 * x + c) / (2 : ℝ) ^ (a + 1) ↔
      1 / c ≤ (3 * (x / c) + 1) / (2 : ℝ) ^ (a + 1) := by
    rw [← harg]
    exact (div_le_div_iff_of_pos_right hc).symm
  congr 1
  by_cases h : (1 : ℝ) ≤ (3 * x + c) / (2 : ℝ) ^ (a + 1)
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
    dsimp only; rw [harg]
  · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h)]

/-- Multi-prime affine branch `f_a(u) = (2^a)⁻¹ * (3 * u + c)` on `ZMod (p^r)`. -/
noncomputable def mpBranch (p r : ℕ) (c : ℤ) (a : ℕ) (u : ZMod (p ^ r)) : ZMod (p ^ r) :=
  ((2 : ZMod (p ^ r)) ^ a)⁻¹ * (3 * u + (c : ZMod (p ^ r)))

/-- Inverse multi-prime affine branch `f_a⁻¹(v) = 3⁻¹ * (2^a * v - c)` on `ZMod (p^r)`. -/
noncomputable def mpBranchInv (p r : ℕ) (c : ℤ) (a : ℕ) (v : ZMod (p ^ r)) : ZMod (p ^ r) :=
  (3 : ZMod (p ^ r))⁻¹ * ((2 : ZMod (p ^ r)) ^ a * v - (c : ZMod (p ^ r)))

/-- Multi-prime Syracuse Markov operator `M_{3, c}^{(p^r)} φ u = ∑' a, (1/2)^(a+1) * φ (f_{a+1} u)`. -/
noncomputable def mpMarkovOp (p r : ℕ) (c : ℤ) (φ : ZMod (p ^ r) → ℝ) (u : ZMod (p ^ r)) : ℝ :=
  ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * φ (mpBranch p r c (a + 1) u)

private lemma zmod_coprime_prime_pow (p r k : ℕ) (hp : Nat.Prime p) (hkp : ¬ p ∣ k) :
    Nat.Coprime k (p ^ r) := by
  exact Nat.Coprime.pow_right r (hp.coprime_iff_not_dvd.mpr hkp).symm

private lemma tsum_half_succ : (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1)) = 1 := by
  have hgeom : (∑' a : ℕ, (1 / 2 : ℝ) ^ a) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hshift : (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1)) = (1 / 2 : ℝ) * ∑' a : ℕ, (1 / 2 : ℝ) ^ a := by
    rw [← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [pow_succ']
  rw [hshift, hgeom]; norm_num

/-- **Theorem 11 (Wave 266D — Multi-Prime Affine-Translation Ergodicity & Exact `L^2` Isometry).**
For every odd prime `p ≥ 5`, `r ≥ 1`, and `c : ℤ`:
1. Exact fixed point `f_1 (-c) = -c` on `ZMod (p^r)`.
2. With `h = f_1 ∘ f_2⁻¹` (`u ↦ 2 u`) and `g = f_2⁻¹ ∘ f_1` (`u ↦ 2 u + 3⁻¹ c`),
   `(h⁻¹ ∘ g) u = u + 6⁻¹ c` (exact pure affine translation!).
3. If `(p : ℤ) ∣ c`, the ideal `{u : ZMod (p^r) | p ∣ u.val}` is strictly `f_a`-invariant for all `a ≥ 1`.
4. Exact 1-step `L^2` isometry: `M_{3, c}^{(p^r)}` maps `φ₀ = δ_0 - p^{-r} 1` identically to
   `ψ₀ = δ_{-c/3} - p^{-r} 1`, preserving `∑ u, (·)^2 = 1 - p^{-r} > 0` (exact norm ratio `= 1`). -/
theorem theorem_multiprime_affine_translation_ergodicity_and_l2_isometry
    (p r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (c : ℤ) :
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let f := mpBranch p r c
    let finv := mpBranchInv p r c
    let h : ZMod (p ^ r) → ZMod (p ^ r) := fun u => f 1 (finv 2 u)
    let hinv : ZMod (p ^ r) → ZMod (p ^ r) := fun u => (2 : ZMod (p ^ r))⁻¹ * u
    let g : ZMod (p ^ r) → ZMod (p ^ r) := fun u => finv 2 (f 1 u)
    let u₀ : ZMod (p ^ r) := -(3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r))
    let φ₀ : ZMod (p ^ r) → ℝ := fun u => (if u = 0 then 1 else 0) - 1 / ((p ^ r : ℕ) : ℝ)
    let ψ₀ : ZMod (p ^ r) → ℝ := fun u => (if u = u₀ then 1 else 0) - 1 / ((p ^ r : ℕ) : ℝ)
    -- (a) Exact fixed point `f_1(-c) = -c`
    (f 1 (-(c : ZMod (p ^ r))) = -(c : ZMod (p ^ r))) ∧
    -- (b) Exact pure affine translation `(h⁻¹ ∘ g) u = u + 6⁻¹ c`
    ((∀ u, h u = 2 * u) ∧ (∀ u, h (hinv u) = u ∧ hinv (h u) = u) ∧
     (∀ u, g u = 2 * u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r))) ∧
     (∀ u, hinv (g u) = u + (6 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)))) ∧
    -- (c) Strict `f_a`-invariance of `{u | p ∣ u.val}` when `p ∣ c`
    (((p : ℤ) ∣ c) → ∀ (a : ℕ) (u : ZMod (p ^ r)), 1 ≤ a → p ∣ u.val → p ∣ (f a u).val) ∧
    -- (d) Exact 1-step `L^2` isometry `M φ₀ = ψ₀` with identical positive `L^2` norms
    ((∀ u, mpMarkovOp p r c φ₀ u = ψ₀ u) ∧
     (∑ u : ZMod (p ^ r), (mpMarkovOp p r c φ₀ u) ^ 2 = ∑ u : ZMod (p ^ r), (φ₀ u) ^ 2) ∧
     (0 < ∑ u : ZMod (p ^ r), (φ₀ u) ^ 2)) := by
  intro _ f finv h hinv g u₀ φ₀ ψ₀
  have hpr_pos : 0 < p ^ r := by positivity
  have hcop2 : Nat.Coprime 2 (p ^ r) :=
    zmod_coprime_prime_pow p r 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
  have hcop3 : Nat.Coprime 3 (p ^ r) :=
    zmod_coprime_prime_pow p r 3 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
  have hcop6 : Nat.Coprime 6 (p ^ r) :=
    zmod_coprime_prime_pow p r 6 hp (fun hd => by
      have hp6 : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
      interval_cases p
      · omega
      · exact absurd hp (by decide))
  have h2inv : (2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 2 hcop2
  have h3inv : (3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 3 hcop3
  have h6inv : (6 : ZMod (p ^ r)) * (6 : ZMod (p ^ r))⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 6 hcop6
  have h2pow_inv : ∀ a : ℕ, ((2 : ZMod (p ^ r)) ^ a) * ((2 : ZMod (p ^ r)) ^ a)⁻¹ = 1 := by
    intro a
    have hcop : Nat.Coprime (2 ^ a) (p ^ r) := hcop2.pow_left a
    have h := ZMod.coe_mul_inv_eq_one (2 ^ a) hcop
    simpa using h
  have h6eq : (6 : ZMod (p ^ r))⁻¹ = (2 : ZMod (p ^ r))⁻¹ * (3 : ZMod (p ^ r))⁻¹ := by
    have hprod : (6 : ZMod (p ^ r)) * ((2 : ZMod (p ^ r))⁻¹ * (3 : ZMod (p ^ r))⁻¹) = 1 := by
      calc (6 : ZMod (p ^ r)) * ((2 : ZMod (p ^ r))⁻¹ * (3 : ZMod (p ^ r))⁻¹)
          = ((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) *
            ((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) := by ring
        _ = 1 := by rw [h2inv, h3inv, one_mul]
    calc (6 : ZMod (p ^ r))⁻¹
        = (6 : ZMod (p ^ r))⁻¹ * 1 := (mul_one _).symm
      _ = (6 : ZMod (p ^ r))⁻¹ * ((6 : ZMod (p ^ r)) * ((2 : ZMod (p ^ r))⁻¹ * (3 : ZMod (p ^ r))⁻¹)) := by
          rw [hprod]
      _ = ((6 : ZMod (p ^ r)) * (6 : ZMod (p ^ r))⁻¹) * ((2 : ZMod (p ^ r))⁻¹ * (3 : ZMod (p ^ r))⁻¹) := by
          ring
      _ = (2 : ZMod (p ^ r))⁻¹ * (3 : ZMod (p ^ r))⁻¹ := by rw [h6inv, one_mul]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · -- (a) `f 1 (-c) = -c`
    dsimp only [f, mpBranch]
    rw [pow_one]
    calc (2 : ZMod (p ^ r))⁻¹ * (3 * -(c : ZMod (p ^ r)) + (c : ZMod (p ^ r)))
        = -(((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * (c : ZMod (p ^ r))) := by ring
      _ = -(c : ZMod (p ^ r)) := by rw [h2inv, one_mul]
  · -- (b1) `h u = 2 * u`
    intro u
    dsimp only [h, f, finv, mpBranch, mpBranchInv]
    rw [pow_one]
    calc (2 : ZMod (p ^ r))⁻¹ *
          (3 * ((3 : ZMod (p ^ r))⁻¹ * ((2 : ZMod (p ^ r)) ^ 2 * u - (c : ZMod (p ^ r)))) +
            (c : ZMod (p ^ r)))
        = (2 : ZMod (p ^ r))⁻¹ *
          (((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) *
            ((2 : ZMod (p ^ r)) ^ 2 * u - (c : ZMod (p ^ r))) + (c : ZMod (p ^ r))) := by ring
      _ = ((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * (2 * u) := by rw [h3inv, one_mul]; ring
      _ = 2 * u := by rw [h2inv, one_mul]
  · -- (b2) `h (hinv u) = u ∧ hinv (h u) = u`
    intro u
    have hhu : ∀ v, h v = 2 * v := fun v => by
      dsimp only [h, f, finv, mpBranch, mpBranchInv]
      rw [pow_one]
      calc (2 : ZMod (p ^ r))⁻¹ *
            (3 * ((3 : ZMod (p ^ r))⁻¹ * ((2 : ZMod (p ^ r)) ^ 2 * v - (c : ZMod (p ^ r)))) +
              (c : ZMod (p ^ r)))
          = (2 : ZMod (p ^ r))⁻¹ *
            (((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) *
              ((2 : ZMod (p ^ r)) ^ 2 * v - (c : ZMod (p ^ r))) + (c : ZMod (p ^ r))) := by ring
        _ = ((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * (2 * v) := by rw [h3inv, one_mul]; ring
        _ = 2 * v := by rw [h2inv, one_mul]
    rw [hhu, hhu]
    dsimp only [hinv]
    constructor
    · calc 2 * ((2 : ZMod (p ^ r))⁻¹ * u) = ((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * u := by ring
        _ = u := by rw [h2inv, one_mul]
    · calc (2 : ZMod (p ^ r))⁻¹ * (2 * u) = ((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * u := by ring
        _ = u := by rw [h2inv, one_mul]
  · -- (b3) `g u = 2 * u + 3⁻¹ * c`
    intro u
    dsimp only [g, f, finv, mpBranch, mpBranchInv]
    rw [pow_one]
    calc (3 : ZMod (p ^ r))⁻¹ *
          ((2 : ZMod (p ^ r)) ^ 2 * ((2 : ZMod (p ^ r))⁻¹ * (3 * u + (c : ZMod (p ^ r)))) -
            (c : ZMod (p ^ r)))
        = (3 : ZMod (p ^ r))⁻¹ *
          (((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * (2 * (3 * u + (c : ZMod (p ^ r)))) -
            (c : ZMod (p ^ r))) := by ring
      _ = ((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) * (2 * u) +
            (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [h2inv, one_mul]; ring
      _ = 2 * u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [h3inv, one_mul]
  · -- (b4) `hinv (g u) = u + 6⁻¹ * c`
    intro u
    have hgu : g u = 2 * u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by
      dsimp only [g, f, finv, mpBranch, mpBranchInv]
      rw [pow_one]
      calc (3 : ZMod (p ^ r))⁻¹ *
            ((2 : ZMod (p ^ r)) ^ 2 * ((2 : ZMod (p ^ r))⁻¹ * (3 * u + (c : ZMod (p ^ r)))) -
              (c : ZMod (p ^ r)))
          = (3 : ZMod (p ^ r))⁻¹ *
            (((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * (2 * (3 * u + (c : ZMod (p ^ r)))) -
              (c : ZMod (p ^ r))) := by ring
        _ = ((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) * (2 * u) +
              (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [h2inv, one_mul]; ring
        _ = 2 * u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [h3inv, one_mul]
    rw [hgu]
    dsimp only [hinv]
    calc (2 : ZMod (p ^ r))⁻¹ * (2 * u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)))
        = ((2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹) * u +
            ((2 : ZMod (p ^ r))⁻¹ * (3 : ZMod (p ^ r))⁻¹) * (c : ZMod (p ^ r)) := by ring
      _ = u + (6 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [h2inv, one_mul, ← h6eq]
  · -- (c) Ideal `{u | p ∣ u.val}` is strictly `f_a`-invariant when `p ∣ c`
    intro hpc a u _ hu
    rcases hpc with ⟨kc, rfl⟩
    rcases hu with ⟨ku, hku⟩
    have hu_eq : u = (p : ZMod (p ^ r)) * (ku : ZMod (p ^ r)) := by
      rw [← ZMod.natCast_zmod_val u, hku]; push_cast; rfl
    have hfa : f a u = (p : ZMod (p ^ r)) *
        (((2 : ZMod (p ^ r)) ^ a)⁻¹ * (3 * (ku : ZMod (p ^ r)) + (kc : ZMod (p ^ r)))) := by
      dsimp only [f, mpBranch]
      rw [hu_eq]; push_cast; ring
    set w : ZMod (p ^ r) :=
      ((2 : ZMod (p ^ r)) ^ a)⁻¹ * (3 * (ku : ZMod (p ^ r)) + (kc : ZMod (p ^ r)))
    have hval : (f a u).val = (p * w.val) % p ^ r := by
      rw [hfa, ZMod.val_mul]
      have hp_lt : p ≤ p ^ r := Nat.le_self_pow (by omega) p
      by_cases hr1 : r = 1
      · subst hr1
        have hp0 : (p : ZMod (p ^ 1)) = 0 := by
          have h1 : ((p ^ 1 : ℕ) : ZMod (p ^ 1)) = 0 := ZMod.natCast_self (p ^ 1)
          simpa [pow_one] using h1
        rw [hp0, ZMod.val_zero, zero_mul, Nat.zero_mod]
        exact (Nat.mod_eq_zero_of_dvd ⟨w.val, by simp⟩).symm
      · have hplt : p < p ^ r := by
          calc p = p ^ 1 := (pow_one p).symm
            _ < p ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [ZMod.val_natCast_of_lt hplt]
    rw [hval]
    have hp_dvd_pr : p ∣ p ^ r := dvd_pow_self p (by omega)
    exact Nat.dvd_mod_iff hp_dvd_pr |>.mpr (dvd_mul_right p w.val)
  · -- (d1) `M φ₀ u = ψ₀ u`
    intro u
    unfold mpMarkovOp
    have hiff : ∀ a : ℕ, mpBranch p r c (a + 1) u = 0 ↔ u = u₀ := by
      intro a
      unfold mpBranch
      constructor
      · intro h0
        have h3uc : 3 * u + (c : ZMod (p ^ r)) = 0 := by
          have hmul := congrArg (((2 : ZMod (p ^ r)) ^ (a + 1)) * ·) h0
          rw [mul_zero, ← mul_assoc, h2pow_inv (a + 1), one_mul] at hmul
          exact hmul
        have hmul3 := congrArg ((3 : ZMod (p ^ r))⁻¹ * ·) h3uc
        rw [mul_zero] at hmul3
        have hstep : (3 : ZMod (p ^ r))⁻¹ * (3 * u + (c : ZMod (p ^ r))) =
            u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by
          calc (3 : ZMod (p ^ r))⁻¹ * (3 * u + (c : ZMod (p ^ r)))
              = ((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) * u +
                  (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by ring
            _ = u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [h3inv, one_mul]
        rw [hstep] at hmul3
        dsimp only [u₀]
        calc u = u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) -
                  (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by ring
          _ = -(3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [hmul3]; ring
      · rintro rfl
        dsimp only [u₀]
        have h0 : 3 * (-(3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r))) + (c : ZMod (p ^ r)) = 0 := by
          calc 3 * (-(3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r))) + (c : ZMod (p ^ r))
              = -(((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) * (c : ZMod (p ^ r))) +
                  (c : ZMod (p ^ r)) := by ring
            _ = 0 := by rw [h3inv, one_mul, neg_add_cancel]
        rw [h0, mul_zero]
    have hcongr : (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * φ₀ (mpBranch p r c (a + 1) u)) =
        (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1)) * ψ₀ u := by
      rw [← tsum_mul_right]
      refine tsum_congr fun a => ?_
      dsimp only [φ₀, ψ₀]
      simp only [hiff a]
    rw [hcongr, tsum_half_succ, one_mul]
  · -- (d2) `∑ (M φ₀ u)^2 = ∑ (φ₀ u)^2`
    have hM_eq : ∀ u, mpMarkovOp p r c φ₀ u = ψ₀ u := by
      intro u
      unfold mpMarkovOp
      have hiff : ∀ a : ℕ, mpBranch p r c (a + 1) u = 0 ↔ u = u₀ := by
        intro a
        unfold mpBranch
        constructor
        · intro h0
          have h3uc : 3 * u + (c : ZMod (p ^ r)) = 0 := by
            have hmul := congrArg (((2 : ZMod (p ^ r)) ^ (a + 1)) * ·) h0
            rw [mul_zero, ← mul_assoc, h2pow_inv (a + 1), one_mul] at hmul
            exact hmul
          have hmul3 := congrArg ((3 : ZMod (p ^ r))⁻¹ * ·) h3uc
          rw [mul_zero] at hmul3
          have hstep : (3 : ZMod (p ^ r))⁻¹ * (3 * u + (c : ZMod (p ^ r))) =
              u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by
            calc (3 : ZMod (p ^ r))⁻¹ * (3 * u + (c : ZMod (p ^ r)))
                = ((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) * u +
                    (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by ring
              _ = u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [h3inv, one_mul]
          rw [hstep] at hmul3
          dsimp only [u₀]
          calc u = u + (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) -
                    (3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by ring
            _ = -(3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r)) := by rw [hmul3]; ring
        · rintro rfl
          dsimp only [u₀]
          have h0 : 3 * (-(3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r))) + (c : ZMod (p ^ r)) = 0 := by
            calc 3 * (-(3 : ZMod (p ^ r))⁻¹ * (c : ZMod (p ^ r))) + (c : ZMod (p ^ r))
                = -(((3 : ZMod (p ^ r)) * (3 : ZMod (p ^ r))⁻¹) * (c : ZMod (p ^ r))) +
                    (c : ZMod (p ^ r)) := by ring
              _ = 0 := by rw [h3inv, one_mul, neg_add_cancel]
          rw [h0, mul_zero]
      have hcongr : (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * φ₀ (mpBranch p r c (a + 1) u)) =
          (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1)) * ψ₀ u := by
        rw [← tsum_mul_right]
        refine tsum_congr fun a => ?_
        dsimp only [φ₀, ψ₀]
        simp only [hiff a]
      rw [hcongr, tsum_half_succ, one_mul]
    simp_rw [hM_eq]
    -- Translation bijection `u ↦ u + u₀` preserves the sum of squares.
    refine Fintype.sum_equiv (Equiv.addRight u₀).symm _ _ fun u => ?_
    dsimp only [φ₀, ψ₀, Equiv.addRight_symm_apply]
    have heq : (u = u₀) ↔ (u + (-u₀) = 0) := by
      constructor <;> intro h
      · rw [h, add_neg_cancel]
      · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
    simp [heq]
  · -- (d3) `0 < ∑ (φ₀ u)^2` (explicitly `= 1 - 1 / p^r > 0`)
    have hNge5 : (5 : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by
      have : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      exact_mod_cast this
    have h0_pos : 0 < (φ₀ 0) ^ 2 := by
      dsimp only [φ₀]
      simp only [↓reduceIte]
      have : 0 < 1 - 1 / ((p ^ r : ℕ) : ℝ) := by
        have : 1 / ((p ^ r : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        linarith
      positivity
    exact lt_of_lt_of_le h0_pos
      (Finset.single_le_sum (fun u _ => sq_nonneg (φ₀ u)) (Finset.mem_univ 0))

/-- Exact 1D Koksma–Hlawka identity for `f(u) = 2^(-u)` on `[0, 1]`:
for any `u : Fin K → ℝ` in `[0, 1)` with star discrepancy `≤ D`,
`(1 / K) * ∑ j, 2^(-u j) ≤ 1 / (2 * log 2) + D / 2`. -/
private lemma koksma_hlawka_two_neg_pow (K : ℕ) (hK : 1 ≤ K) (u : Fin K → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j < 1) (D : ℝ)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |((Finset.univ.filter (fun j : Fin K => u j < t)).card : ℝ) / (K : ℝ) - t| ≤ D) :
    (∑ j : Fin K, (2 : ℝ) ^ (-(u j))) / (K : ℝ) ≤ 1 / (2 * Real.log 2) + D / 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Derivative of `-2^(-t)` is `log 2 * 2^(-t)`.
  have hderiv_pow : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => -((2 : ℝ) ^ (-s))) (Real.log 2 * (2 : ℝ) ^ (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Real.exp ((-s) * Real.log 2))
        (Real.exp ((-t) * Real.log 2) * (-Real.log 2)) t := by
      have ha : HasDerivAt (fun s : ℝ => (-s) * Real.log 2) (-Real.log 2) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const (Real.log 2))
      exact ha.exp
    have hfun : (fun s : ℝ => -((2 : ℝ) ^ (-s))) =
        fun s : ℝ => -Real.exp ((-s) * Real.log 2) := by
      ext s; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; congr 1; ring
    rw [hfun]
    convert h1.neg using 1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hcont_w : Continuous (fun t : ℝ => Real.log 2 * (2 : ℝ) ^ (-t)) :=
    continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl (by norm_num)))
  -- For each `j`, `2^(-u j) = 1/2 + ∫ t in 0..1, if u j < t then log 2 * 2^(-t) else 0`.
  have hrep : ∀ j : Fin K,
      (2 : ℝ) ^ (-(u j)) = (1 / 2 : ℝ) +
        ∫ t in (0 : ℝ)..1, (if u j < t then Real.log 2 * (2 : ℝ) ^ (-t) else 0) := by
    intro j
    have hint_u1 : IntervalIntegrable (fun t : ℝ => Real.log 2 * (2 : ℝ) ^ (-t)) volume (u j) 1 :=
      hcont_w.intervalIntegrable (u j) 1
    have hftc : ∫ t in (u j)..1, Real.log 2 * (2 : ℝ) ^ (-t) = (2 : ℝ) ^ (-(u j)) - 1 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_pow t) hint_u1]
      rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]
      ring
    -- Split `∫_0^1 = ∫_0^{u j} + ∫_{u j}^1` on the indicator integrand.
    have hind_int : ∀ a b : ℝ,
        IntervalIntegrable (fun t : ℝ => if u j < t then Real.log 2 * (2 : ℝ) ^ (-t) else 0)
          volume a b := fun a b =>
      intervalIntegrable_indicator_Ioi (hcont_w.intervalIntegrable a b)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hind_int 0 (u j)) (hind_int (u j) 1)
    have hleft0 : ∫ t in (0 : ℝ)..(u j),
        (if u j < t then Real.log 2 * (2 : ℝ) ^ (-t) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le (hu0 j)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hnot : ¬ (u j < t) := not_lt.mpr ht.2
      simp [hnot]
    have hright : ∫ t in (u j)..1,
        (if u j < t then Real.log 2 * (2 : ℝ) ^ (-t) else 0) =
        ∫ t in (u j)..1, Real.log 2 * (2 : ℝ) ^ (-t) := by
      rw [intervalIntegral.integral_of_le (hu1 j).le, intervalIntegral.integral_of_le (hu1 j).le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      exact ite_eq_left ht.1
    rw [← hsplit, hleft0, zero_add, hright, hftc]
    ring
  -- Average `hrep j` over `j : Fin K`.
  have havg :
      (∑ j : Fin K, (2 : ℝ) ^ (-(u j))) / (K : ℝ) =
        (1 / 2 : ℝ) + ∫ t in (0 : ℝ)..1,
          (((Finset.univ.filter (fun j : Fin K => u j < t)).card : ℝ) / (K : ℝ)) *
            (Real.log 2 * (2 : ℝ) ^ (-t)) := by
    have hind_int : ∀ j : Fin K,
        IntervalIntegrable (fun t : ℝ => if u j < t then Real.log 2 * (2 : ℝ) ^ (-t) else 0)
          volume 0 1 := fun j =>
      intervalIntegrable_indicator_Ioi (hcont_w.intervalIntegrable 0 1)
    have hsum_rep : ∑ j : Fin K, (2 : ℝ) ^ (-(u j)) =
        (K : ℝ) * (1 / 2 : ℝ) +
          ∫ t in (0 : ℝ)..1, ∑ j : Fin K, (if u j < t then Real.log 2 * (2 : ℝ) ^ (-t) else 0) := by
      simp_rw [hrep]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, intervalIntegral_finset_sum_real Finset.univ _ (fun j _ => hind_int j)]
    rw [hsum_rep, add_div, mul_div_cancel_left₀ _ hKpos.ne', ← intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_div_right_comm]
  rw [havg]
  -- Bound integrand pointwise on `[0, 1]` by `(t + D) * (log 2 * 2^(-t))`.
  have hint_lhs : IntervalIntegrable (fun t : ℝ =>
      (((Finset.univ.filter (fun j : Fin K => u j < t)).card : ℝ) / (K : ℝ)) *
        (Real.log 2 * (2 : ℝ) ^ (-t))) volume 0 1 := by
    have hfun : (fun t : ℝ =>
        (((Finset.univ.filter (fun j : Fin K => u j < t)).card : ℝ) / (K : ℝ)) *
          (Real.log 2 * (2 : ℝ) ^ (-t))) =
        fun t : ℝ => (∑ j : Fin K, (if u j < t then Real.log 2 * (2 : ℝ) ^ (-t) else 0)) / (K : ℝ) := by
      ext t
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_div_right_comm]
    rw [hfun]
    exact (intervalIntegrable_finset_sum_real Finset.univ _ (fun j _ =>
      intervalIntegrable_indicator_Ioi (hcont_w.intervalIntegrable 0 1))).div_const (K : ℝ)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => (t + D) * (Real.log 2 * (2 : ℝ) ^ (-t))) volume 0 1 :=
    ((continuous_id.add continuous_const).mul hcont_w).intervalIntegrable 0 1
  have hmono :
      (∫ t in (0 : ℝ)..1,
        (((Finset.univ.filter (fun j : Fin K => u j < t)).card : ℝ) / (K : ℝ)) *
          (Real.log 2 * (2 : ℝ) ^ (-t))) ≤
      ∫ t in (0 : ℝ)..1, (t + D) * (Real.log 2 * (2 : ℝ) ^ (-t)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs fun t ht => ?_
    have hDt := (abs_le.mp (hD t ht)).2
    have hw_nn : 0 ≤ Real.log 2 * (2 : ℝ) ^ (-t) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hw_nn
  -- Evaluate `∫_0^1 (t + D) * (log 2 * 2^(-t)) dt = 1 / (2 log 2) - 1/2 + D / 2`.
  have hrhs_eval :
      (∫ t in (0 : ℝ)..1, (t + D) * (Real.log 2 * (2 : ℝ) ^ (-t))) =
        1 / (2 * Real.log 2) - 1 / 2 + D / 2 := by
    let F : ℝ → ℝ := fun t => -((t + D) * (2 : ℝ) ^ (-t)) - (2 : ℝ) ^ (-t) / Real.log 2
    have hF_deriv : ∀ t : ℝ, HasDerivAt F ((t + D) * (Real.log 2 * (2 : ℝ) ^ (-t))) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (s + D) * (-((2 : ℝ) ^ (-s))))
          (1 * (-((2 : ℝ) ^ (-t))) + (t + D) * (Real.log 2 * (2 : ℝ) ^ (-t))) t :=
        ((hasDerivAt_id t).add_const D).mul (hderiv_pow t)
      have h2 : HasDerivAt (fun s : ℝ => (-((2 : ℝ) ^ (-s))) / Real.log 2)
          ((Real.log 2 * (2 : ℝ) ^ (-t)) / Real.log 2) t :=
        (hderiv_pow t).div_const (Real.log 2)
      have hfun : F = fun s : ℝ => (s + D) * (-((2 : ℝ) ^ (-s))) + (-((2 : ℝ) ^ (-s))) / Real.log 2 := by
        ext s; dsimp only [F]; ring
      rw [hfun]
      convert h1.add h2 using 1
      rw [mul_div_cancel_left₀ _ hlog2_pos.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t) hint_rhs]
    dsimp only [F]
    rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num,
        show (2 : ℝ) ^ (-(0 : ℝ)) = 1 by norm_num,
        div_div]
    have hinv : (1 : ℝ) / Real.log 2 = 2 * (1 / (2 * Real.log 2)) := by
      have h := mul_div_mul_left (1 : ℝ) (Real.log 2) (by norm_num : (2 : ℝ) ≠ 0)
      simp only [mul_one] at h
      rw [mul_one_div, h]
    rw [hinv]
    ring
  linarith

/-- **Theorem 12 (Wave 266D — Sturmian Cycle Telescoping, Koksma–Hlawka Bound, & Sharp `m`-Valley Bound).**
For ANY positive integer `3x + 1` cycle `x : Fin K → ℕ` (`K ≥ 1`, `∀ j, 1 ≤ x j`,
`∀ j, 3 * x j + 1 = 2^(a j) * x (j + 1)`, `1 ≤ a j`, `S = ∑ a j`, `Λ = S * log 2 - K * log 3`,
`x_min = x 0 ≤ x j`):
1. *(Exact Telescoping Identity & Positivity of `Λ`):* `Λ > 0`, and for every `j : Fin K`,
   `v_j = log(x_j / x_min) / log 2 = j * (log 3 / log 2) - A_j + δ_j` with `0 ≤ δ_j ≤ Λ / log 2`.
2. *(Exact Sturmian Koksma–Hlawka Bound):* If `{j * log_2 3}_{j < K}` has star discrepancy `≤ D`,
   `x_min ≤ (K / (3 * Λ)) * (1 / (2 * log 2) + D + 3 * Λ / (2 * log 2))`.
3. *(Exact Sharp `m`-Valley Bound):* Letting `m = #{j : Fin K | 2 ≤ a j ∧ a (next j) = 1}` be
   the number of rise–descent circuits, whenever `2 ≤ x_min`, we have `1 ≤ m`, the sharp exact
   Simons–de Weger bound `Λ < m * log((x_min + 1) / (x_min - 1))`, and `(x_min : ℝ) - 1 < 2 * m / Λ`
   (i.e. `x_min < 2 * m / Λ + 1`, noting `coth(Λ/(2m)) > 2m/Λ` is the exact sharp limit!). -/
theorem theorem_sturmian_cycle_telescoping_and_m_valley_bound
    (K : ℕ) (hK : 1 ≤ K) (x a : Fin K → ℕ)
    (hx_pos : ∀ j : Fin K, 1 ≤ x j)
    (ha_pos : ∀ j : Fin K, 1 ≤ a j)
    (hcyc : ∀ j : Fin K,
      3 * x j + 1 = 2 ^ (a j) * x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩)
    (hmin : ∀ j : Fin K, x ⟨0, by omega⟩ ≤ x j) :
    let nextIdx : Fin K → Fin K := fun j => ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩
    let x_min : ℕ := x ⟨0, by omega⟩
    let S : ℕ := ∑ j : Fin K, a j
    let Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
    let A : Fin K → ℕ := fun j => ∑ r : Fin j.val, a ⟨r.val, lt_trans r.isLt j.isLt⟩
    let δ : Fin K → ℝ := fun j =>
      ∑ r : Fin j.val,
        Real.log (1 + 1 / (3 * (x ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℝ))) / Real.log 2
    let v : Fin K → ℝ := fun j => Real.log ((x j : ℝ) / (x_min : ℝ)) / Real.log 2
    let θ : ℝ := Real.log 3 / Real.log 2
    let m : ℕ := (Finset.univ.filter (fun j : Fin K => 2 ≤ a j ∧ a (nextIdx j) = 1)).card
    -- (a) Positivity of `Λ` and exact telescoping identity
    (0 < Λ ∧
     ∀ j : Fin K,
       v j = (j.val : ℝ) * θ - (A j : ℝ) + δ j ∧ 0 ≤ δ j ∧ δ j ≤ Λ / Real.log 2) ∧
    -- (b) Exact Sturmian Koksma–Hlawka bound
    (∀ D : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |((Finset.univ.filter (fun j : Fin K => Int.fract ((j.val : ℝ) * θ) < t)).card : ℝ) /
            (K : ℝ) - t| ≤ D) →
      (x_min : ℝ) ≤
        ((K : ℝ) / (3 * Λ)) * (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2))) ∧
    -- (c) Exact sharp `m`-valley bound for `x_min ≥ 2`
    (2 ≤ x_min →
      1 ≤ m ∧
      Λ < (m : ℝ) * Real.log (((x_min : ℝ) + 1) / ((x_min : ℝ) - 1)) ∧
      (x_min : ℝ) - 1 < 2 * (m : ℝ) / Λ) := by
  intro nextIdx x_min S Λ A δ v θ m
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_rpos : ∀ j : Fin K, (0 : ℝ) < (x j : ℝ) := fun j => by
    exact_mod_cast (by have := hx_pos j; omega : 0 < x j)
  have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := hx_rpos ⟨0, by omega⟩
  -- Step-by-step log identity for each `j : Fin K`.
  have hstep_log : ∀ j : Fin K,
      Real.log (x (nextIdx j) : ℝ) - Real.log (x j : ℝ) =
        Real.log 3 - (a j : ℝ) * Real.log 2 + Real.log (1 + 1 / (3 * (x j : ℝ))) := by
    intro j
    have hcast : (3 * (x j : ℝ) + 1) = (2 : ℝ) ^ (a j) * (x (nextIdx j) : ℝ) := by
      exact_mod_cast hcyc j
    have hfac : 3 * (x j : ℝ) + 1 = 3 * (x j : ℝ) * (1 + 1 / (3 * (x j : ℝ))) := by
      have h3x : 3 * (x j : ℝ) ≠ 0 := (mul_pos (by norm_num) (hx_rpos j)).ne'
      rw [mul_add, mul_one, mul_one_div_cancel h3x]
    have hlog := congrArg Real.log hcast
    have h3xj_ne : 3 * (x j : ℝ) ≠ 0 := (mul_pos (by norm_num) (hx_rpos j)).ne'
    have h1p_ne : 1 + 1 / (3 * (x j : ℝ)) ≠ 0 :=
      (add_pos zero_lt_one (div_pos zero_lt_one (mul_pos (by norm_num) (hx_rpos j)))).ne'
    rw [hfac, Real.log_mul h3xj_ne h1p_ne,
        Real.log_mul (by norm_num) (hx_rpos j).ne',
        Real.log_mul (by positivity) (hx_rpos (nextIdx j)).ne',
        Real.log_pow] at hlog
    linarith
  -- Telescoping over `Fin n` for `0 ≤ n ≤ K`.
  have htele_range : ∀ (n : ℕ) (hn : n ≤ K),
      Real.log (x ⟨n % K, Nat.mod_lt _ (by omega)⟩ : ℝ) - Real.log (x_min : ℝ) =
        (n : ℝ) * Real.log 3 -
          (∑ r : Fin n, (a ⟨r.val, lt_of_lt_of_le r.isLt hn⟩ : ℝ)) * Real.log 2 +
          ∑ r : Fin n, Real.log (1 + 1 / (3 * (x ⟨r.val, lt_of_lt_of_le r.isLt hn⟩ : ℝ))) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [x_min]
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hnlt : n < K := by omega
      have hmod_n : n % K = n := Nat.mod_eq_of_lt hnlt
      have hstep := hstep_log ⟨n, hnlt⟩
      dsimp only [nextIdx] at hstep
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      simp only [hmod_n] at hprev
      push_cast
      linarith
  -- Exact identity `Λ = ∑ j : Fin K, log(1 + 1 / (3 * x j))`.
  have hΛ_eq_sum : Λ = ∑ j : Fin K, Real.log (1 + 1 / (3 * (x j : ℝ))) := by
    have hK0 := htele_range K le_rfl
    have hfin0 : (⟨K % K, Nat.mod_lt K (by omega)⟩ : Fin K) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.mod_self K)
    rw [hfin0] at hK0
    simp only [x_min, sub_self] at hK0
    have hsum_a : ∑ r : Fin K, (a ⟨r.val, lt_of_lt_of_le r.isLt le_rfl⟩ : ℝ) = (S : ℝ) := by
      dsimp only [S]
      rw [Nat.cast_sum]
    have hsum_log :
        ∑ r : Fin K, Real.log (1 + 1 / (3 * (x ⟨r.val, lt_of_lt_of_le r.isLt le_rfl⟩ : ℝ))) =
          ∑ j : Fin K, Real.log (1 + 1 / (3 * (x j : ℝ))) := by
      refine Finset.sum_congr rfl fun r _ => rfl
    rw [hsum_a, hsum_log] at hK0
    dsimp only [Λ]
    linarith
  have hΛ_pos : 0 < Λ := by
    rw [hΛ_eq_sum]
    have hterm_pos : ∀ j : Fin K, 0 < Real.log (1 + 1 / (3 * (x j : ℝ))) := fun j =>
      Real.log_pos (by have := hx_rpos j; linarith [show (0 : ℝ) < 1 / (3 * (x j : ℝ)) by positivity])
    exact Finset.sum_pos (fun j _ => hterm_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- Part (a): exact telescoping identity and bounds on `δ j`.
  have hpartA : ∀ j : Fin K,
      v j = (j.val : ℝ) * θ - (A j : ℝ) + δ j ∧ 0 ≤ δ j ∧ δ j ≤ Λ / Real.log 2 := by
    intro j
    have ht := htele_range j.val (le_of_lt j.isLt)
    have hmod : j.val % K = j.val := Nat.mod_eq_of_lt j.isLt
    simp only [hmod, Fin.eta] at ht
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [v, θ, A, δ]
      rw [Real.log_div (hx_rpos j).ne' hxmin_pos.ne', ht, Nat.cast_sum, ← Finset.sum_div]
      field_simp [hlog2_pos.ne']
    · dsimp only [δ]
      refine Finset.sum_nonneg fun r _ => ?_
      have h1 : 0 ≤ Real.log (1 + 1 / (3 * (x ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℝ))) :=
        Real.log_nonneg (by
          have := hx_rpos ⟨r.val, lt_trans r.isLt j.isLt⟩
          have : (0 : ℝ) < 1 / (3 * (x ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℝ)) := by positivity
          linarith)
      exact div_nonneg h1 hlog2_pos.le
    · dsimp only [δ]
      rw [← Finset.sum_div, hΛ_eq_sum]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      let emb : Fin j.val ↪ Fin K :=
        ⟨fun r => ⟨r.val, lt_trans r.isLt j.isLt⟩,
         fun (r₁ r₂ : Fin j.val) h => Fin.ext (congrArg (fun z : Fin K => z.val) h)⟩
      calc
        ∑ r : Fin j.val, Real.log (1 + 1 / (3 * (x (emb r) : ℝ)))
            = ∑ i ∈ Finset.univ.map emb, Real.log (1 + 1 / (3 * (x i : ℝ))) :=
              (Finset.sum_map Finset.univ emb (fun i => Real.log (1 + 1 / (3 * (x i : ℝ))))).symm
        _ ≤ ∑ i : Fin K, Real.log (1 + 1 / (3 * (x i : ℝ))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
              exact Real.log_nonneg (by
                have := hx_rpos i
                have : (0 : ℝ) < 1 / (3 * (x i : ℝ)) := by positivity
                linarith)
  refine ⟨⟨hΛ_pos, hpartA⟩, ?_, ?_⟩
  · -- Part (b): Exact Sturmian Koksma–Hlawka bound
    intro D hD
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    -- First connect `Λ` to `∑ j, 2^(-v j)` via `log(1 + t) ≤ t` and `2^(-v j) = x_min / x j`.
    have hpow_v : ∀ j : Fin K, (2 : ℝ) ^ (-(v j)) = (x_min : ℝ) / (x j : ℝ) := by
      intro j
      dsimp only [v]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp : Real.log 2 * -(Real.log ((x j : ℝ) / (x_min : ℝ)) / Real.log 2) =
          Real.log ((x_min : ℝ) / (x j : ℝ)) := by
        rw [Real.log_div (hx_rpos j).ne' hxmin_pos.ne',
            Real.log_div hxmin_pos.ne' (hx_rpos j).ne']
        field_simp [hlog2_pos.ne']
        ring
      rw [hexp, Real.exp_log (div_pos hxmin_pos (hx_rpos j))]
    have hΛ_le_sumv : Λ ≤ (1 / (3 * (x_min : ℝ))) * ∑ j : Fin K, (2 : ℝ) ^ (-(v j)) := by
      rw [hΛ_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hpow_v j]
      have hlog_le : Real.log (1 + 1 / (3 * (x j : ℝ))) ≤ 1 / (3 * (x j : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos
          (by have := hx_rpos j; positivity : (0 : ℝ) < 1 + 1 / (3 * (x j : ℝ)))
        linarith
      calc Real.log (1 + 1 / (3 * (x j : ℝ)))
          ≤ 1 / (3 * (x j : ℝ)) := hlog_le
        _ = 1 / (3 * (x_min : ℝ)) * ((x_min : ℝ) / (x j : ℝ)) := by
            field_simp [hxmin_pos.ne', (hx_rpos j).ne']
    -- Bound `(∑ j, 2^(-v j)) / K ≤ 1 / (2 log 2) + D + 3 * Λ / (2 log 2)`.
    have hD_nn : 0 ≤ D := le_trans (abs_nonneg _) (hD 0 ⟨le_rfl, zero_le_one⟩)
    set ε : ℝ := Λ / Real.log 2
    have hε_pos : 0 < ε := div_pos hΛ_pos hlog2_pos
    have havg_bound :
        (∑ j : Fin K, (2 : ℝ) ^ (-(v j))) / (K : ℝ) ≤
          1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2) := by
      by_cases hε1 : 1 ≤ ε
      · -- Trivial regime `ε ≥ 1`: every term `2^(-v j) = x_min / x j ≤ 1`, while `3ε/2 ≥ 3/2 > 1`.
        have hle1 : (∑ j : Fin K, (2 : ℝ) ^ (-(v j))) / (K : ℝ) ≤ 1 := by
          rw [div_le_one hKpos]
          calc ∑ j : Fin K, (2 : ℝ) ^ (-(v j))
              ≤ ∑ _ : Fin K, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [hpow_v j, div_le_one (hx_rpos j)]
                exact_mod_cast hmin j
            _ = (K : ℝ) := by simp
        have h32 : (1 : ℝ) ≤ 3 * Λ / (2 * Real.log 2) := by
          have : 3 * Λ / (2 * Real.log 2) = 3 * ε / 2 := by dsimp only [ε]; ring
          linarith
        have hpos1 : 0 ≤ 1 / (2 * Real.log 2) := by positivity
        linarith
      · -- Main regime `0 < ε < 1`: Koksma–Hlawka + wraparound indicator bound.
        have hε_lt1 : ε < 1 := not_le.mp hε1
        let u : Fin K → ℝ := fun j => Int.fract ((j.val : ℝ) * θ)
        have hkh := koksma_hlawka_two_neg_pow K hK u
          (fun j => Int.fract_nonneg _) (fun j => Int.fract_lt_one _) D hD
        -- Pointwise wraparound comparison:
        -- `2^(-v j) ≤ 2^(-u j) + if ¬ (u j < 1 - ε) then 1/2 else 0`.
        have hpt_cmp : ∀ j : Fin K,
            (2 : ℝ) ^ (-(v j)) ≤
              (2 : ℝ) ^ (-(u j)) + (if u j < 1 - ε then (0 : ℝ) else 1 / 2) := by
          intro j
          rcases hpartA j with ⟨hv_eq, hδ0, hδ_le⟩
          have hv_nn : 0 ≤ v j := by
            dsimp only [v]
            refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
            rw [one_le_div hxmin_pos]
            exact_mod_cast hmin j
          have hv_ge_fract : Int.fract (v j) ≤ v j := by
            rw [Int.fract]
            have hfl : (0 : ℝ) ≤ (⌊v j⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hv_nn
            linarith
          have hpow_fr : (2 : ℝ) ^ (-(v j)) ≤ (2 : ℝ) ^ (-(Int.fract (v j))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hfract_eq : Int.fract (v j) = Int.fract (u j + δ j) := by
            rw [hv_eq, show (j.val : ℝ) * θ - (A j : ℝ) + δ j =
                  ((j.val : ℝ) * θ + δ j) + ((-(A j : ℤ) : ℤ) : ℝ) by push_cast; ring,
                Int.fract_add_intCast]
            dsimp only [u]
            have hsub : (j.val : ℝ) * θ + δ j =
                (Int.fract ((j.val : ℝ) * θ) + δ j) + ((⌊(j.val : ℝ) * θ⌋ : ℤ) : ℝ) := by
              rw [Int.fract]; ring
            rw [hsub, Int.fract_add_intCast]
          by_cases hlt : u j < 1 - ε
          · rw [ite_eq_left hlt, add_zero]
            have hsum_nn : 0 ≤ u j + δ j := add_nonneg (Int.fract_nonneg _) hδ0
            have hsum_lt1 : u j + δ j < 1 := by linarith
            have hfr_id : Int.fract (u j + δ j) = u j + δ j :=
              Int.fract_eq_self.mpr ⟨hsum_nn, hsum_lt1⟩
            calc (2 : ℝ) ^ (-(v j))
                ≤ (2 : ℝ) ^ (-(Int.fract (v j))) := hpow_fr
              _ = (2 : ℝ) ^ (-(u j + δ j)) := by rw [hfract_eq, hfr_id]
              _ ≤ (2 : ℝ) ^ (-(u j)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          · rw [ite_eq_right hlt]
            have hv1 : (2 : ℝ) ^ (-(v j)) ≤ 1 := by
              calc (2 : ℝ) ^ (-(v j)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 1 := by norm_num
            have hu_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(u j)) := by
              calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
                _ ≤ (2 : ℝ) ^ (-(u j)) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Int.fract_lt_one ((j.val : ℝ) * θ)])
            linarith
        -- Sum pointwise comparison and bound wraparound count via `hD (1 - ε)`.
        have hsum_cmp :
            (∑ j : Fin K, (2 : ℝ) ^ (-(v j))) / (K : ℝ) ≤
              (∑ j : Fin K, (2 : ℝ) ^ (-(u j))) / (K : ℝ) +
              (1 / 2 : ℝ) * (1 - ((Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card : ℝ) / (K : ℝ)) := by
          have h1 : ∑ j : Fin K, (2 : ℝ) ^ (-(v j)) ≤
              (∑ j : Fin K, (2 : ℝ) ^ (-(u j))) +
                ∑ j : Fin K, (if u j < 1 - ε then (0 : ℝ) else 1 / 2) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ => hpt_cmp j
          have hcard_compl :
              ∑ j : Fin K, (if u j < 1 - ε then (0 : ℝ) else (1 / 2 : ℝ)) =
                (1 / 2 : ℝ) * ((K : ℝ) - ((Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card : ℝ)) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
            have hadd_card :
                (Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card +
                (Finset.univ.filter (fun j : Fin K => ¬ u j < 1 - ε)).card = K := by
              rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
            have hcast : ((Finset.univ.filter (fun j : Fin K => ¬ u j < 1 - ε)).card : ℝ) =
                (K : ℝ) - ((Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card : ℝ) := by
              have : ((Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card : ℝ) +
                  ((Finset.univ.filter (fun j : Fin K => ¬ u j < 1 - ε)).card : ℝ) = (K : ℝ) := by
                exact_mod_cast hadd_card
              linarith
            rw [hcast]; ring
          rw [hcard_compl] at h1
          have hdiv := div_le_div_of_nonneg_right h1 hKpos.le
          rw [add_div] at hdiv
          have h2 : (1 / 2 : ℝ) * ((K : ℝ) - ((Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card : ℝ)) / (K : ℝ) =
              (1 / 2 : ℝ) * (1 - ((Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card : ℝ) / (K : ℝ)) := by
            field_simp [hKpos.ne']
          linarith
        have hD_eps := (abs_le.mp (hD (1 - ε) ⟨by linarith, by linarith⟩)).1
        have hwrap : 1 - ((Finset.univ.filter (fun j : Fin K => u j < 1 - ε)).card : ℝ) / (K : ℝ) ≤ ε + D := by
          linarith
        have h3eps : ε / 2 ≤ 3 * Λ / (2 * Real.log 2) := by
          have : 3 * Λ / (2 * Real.log 2) = 3 * ε / 2 := by dsimp only [ε]; ring
          linarith
        linarith
    -- Rearrange `Λ ≤ (K / (3 * x_min)) * RHS` into `x_min ≤ (K / (3 * Λ)) * RHS`.
    have hΛ_bound : Λ ≤ ((K : ℝ) / (3 * (x_min : ℝ))) *
        (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2)) := by
      have hmul := mul_le_mul_of_nonneg_left havg_bound (by positivity : (0 : ℝ) ≤ (K : ℝ) / (3 * (x_min : ℝ)))
      have hsimp : ((K : ℝ) / (3 * (x_min : ℝ))) * ((∑ j : Fin K, (2 : ℝ) ^ (-(v j))) / (K : ℝ)) =
          (1 / (3 * (x_min : ℝ))) * ∑ j : Fin K, (2 : ℝ) ^ (-(v j)) := by
        field_simp [hKpos.ne', hxmin_pos.ne']
      linarith
    have h3x : (0 : ℝ) < 3 * (x_min : ℝ) := by positivity
    have h3Λ : (0 : ℝ) < 3 * Λ := by positivity
    have hcross : 3 * (x_min : ℝ) * Λ ≤
        (K : ℝ) * (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2)) := by
      have h := (le_div_iff₀ h3x).mp (by
        calc Λ ≤ (K : ℝ) * (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2)) / (3 * (x_min : ℝ)) := by
              linarith [show ((K : ℝ) / (3 * (x_min : ℝ))) *
                  (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2)) =
                (K : ℝ) * (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2)) / (3 * (x_min : ℝ)) by ring])
      linarith
    rw [show ((K : ℝ) / (3 * Λ)) * (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2)) =
          (K : ℝ) * (1 / (2 * Real.log 2) + D + 3 * Λ / (2 * Real.log 2)) / (3 * Λ) by ring,
        le_div_iff₀ h3Λ]
    linarith
  · -- Part (c): Exact sharp `m`-valley bound via cyclic potential `ψ(j)`
    intro hxmin2
    have hx_ge2 : ∀ j : Fin K, 2 ≤ x j := fun j => le_trans hxmin2 (hmin j)
    have hnext_bij : Function.Bijective nextIdx := by
      refine (Fintype.bijective_iff_injective_and_card nextIdx).mpr ⟨?_, rfl⟩
      intro i j hij
      have hval : (i.val + 1) % K = (j.val + 1) % K := congrArg Fin.val hij
      apply Fin.ext
      by_cases hi : i.val + 1 < K <;> by_cases hj : j.val + 1 < K
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
      · have hjK : j.val + 1 = K := by omega
        rw [Nat.mod_eq_of_lt hi, hjK, Nat.mod_self] at hval; omega
      · have hiK : i.val + 1 = K := by omega
        rw [hiK, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
      · omega
    -- Show there exists at least one rise (`a j = 1`) and at least one descent (`2 ≤ a j`).
    have hex_rise : ∃ j : Fin K, a j = 1 := by
      by_contra hall
      push Not at hall
      have hge2 : ∀ j : Fin K, 2 ≤ a j := fun j => by have := ha_pos j; have := hall j; omega
      have hsum_ineq : ∀ j : Fin K, 4 * x (nextIdx j) ≤ 3 * x j + 1 := fun j => by
        have h4 : 4 ≤ 2 ^ (a j) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (a j) := Nat.pow_le_pow_right (by norm_num) (hge2 j)
        have hc : 3 * x j + 1 = 2 ^ (a j) * x (nextIdx j) := hcyc j
        have hmul : 4 * x (nextIdx j) ≤ 2 ^ (a j) * x (nextIdx j) := Nat.mul_le_mul_right _ h4
        omega
      have hsum4 : 4 * ∑ j : Fin K, x (nextIdx j) ≤ 3 * (∑ j : Fin K, x j) + K := by
        calc 4 * ∑ j : Fin K, x (nextIdx j)
            = ∑ j : Fin K, 4 * x (nextIdx j) := by rw [Finset.mul_sum]
          _ ≤ ∑ j : Fin K, (3 * x j + 1) := Finset.sum_le_sum fun j _ => hsum_ineq j
          _ = 3 * (∑ j : Fin K, x j) + K := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_one]
      have hperm : ∑ j : Fin K, x (nextIdx j) = ∑ j : Fin K, x j :=
        Fintype.sum_bijective nextIdx hnext_bij _ _ (fun _ => rfl)
      rw [hperm] at hsum4
      have hsum2K : 2 * K ≤ ∑ j : Fin K, x j := by
        calc 2 * K = ∑ _ : Fin K, 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
          _ ≤ ∑ j : Fin K, x j := Finset.sum_le_sum fun j _ => hx_ge2 j
      omega
    have hex_desc : ∃ j : Fin K, 2 ≤ a j := by
      by_contra hall
      push Not at hall
      have ha1 : ∀ j : Fin K, a j = 1 := fun j => by have := ha_pos j; have := hall j; omega
      have hS_eq : S = K := by
        dsimp only [S]
        simp [ha1]
      have hlog32 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
      have hΛ_neg : Λ < 0 := by
        dsimp only [Λ]
        rw [hS_eq]
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        nlinarith
      linarith
    -- From existence of both a rise and a descent, there is a peak (`a j = 1 ∧ 2 ≤ a (nextIdx j)`)
    -- AND a valley (`2 ≤ a j ∧ a (nextIdx j) = 1`).
    have hex_valley : ∃ j : Fin K, 2 ≤ a j ∧ a (nextIdx j) = 1 := by
      rcases hex_desc with ⟨j₀, hj₀⟩
      by_contra hno
      push Not at hno
      have hall_ge2 : ∀ t : ℕ, 2 ≤ a ((nextIdx^[t]) j₀) := by
        intro t
        induction t with
        | zero => simpa using hj₀
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          have hne1 := hno ((nextIdx^[t]) j₀) ih
          have hpos := ha_pos (nextIdx ((nextIdx^[t]) j₀))
          omega
      rcases hex_rise with ⟨j₁, hj₁⟩
      have hiter : ∀ t : ℕ, ((nextIdx^[t]) j₀).val = (j₀.val + t) % K := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt j₀.isLt]
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          dsimp only [nextIdx]
          rw [ih, Nat.mod_add_mod, add_assoc]
      set t := (j₁.val + K - j₀.val) % K
      have hhit : (nextIdx^[t]) j₀ = j₁ := by
        apply Fin.ext
        rw [hiter t, Nat.add_mod_mod, show j₀.val + (j₁.val + K - j₀.val) = j₁.val + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j₁.isLt]
      have := hall_ge2 t
      rw [hhit, hj₁] at this
      omega
    have hex_peak : ∃ j : Fin K, a j = 1 ∧ 2 ≤ a (nextIdx j) := by
      rcases hex_rise with ⟨j₀, hj₀⟩
      by_contra hno
      push Not at hno
      have hall_eq1 : ∀ t : ℕ, a ((nextIdx^[t]) j₀) = 1 := by
        intro t
        induction t with
        | zero => simpa using hj₀
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          have hlt2 := hno ((nextIdx^[t]) j₀) ih
          have hpos := ha_pos (nextIdx ((nextIdx^[t]) j₀))
          omega
      rcases hex_desc with ⟨j₁, hj₁⟩
      have hiter : ∀ t : ℕ, ((nextIdx^[t]) j₀).val = (j₀.val + t) % K := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt j₀.isLt]
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          dsimp only [nextIdx]
          rw [ih, Nat.mod_add_mod, add_assoc]
      set t := (j₁.val + K - j₀.val) % K
      have hhit : (nextIdx^[t]) j₀ = j₁ := by
        apply Fin.ext
        rw [hiter t, Nat.add_mod_mod, show j₀.val + (j₁.val + K - j₀.val) = j₁.val + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j₁.isLt]
      have := hall_eq1 t
      rw [hhit] at this
      omega
    have hm_pos : 1 ≤ m := by
      rcases hex_valley with ⟨jv, hjv⟩
      exact Finset.one_le_card.mpr ⟨jv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩⟩
    -- Define the cyclic potential `ψ(j)` and prove the exact product bound `exp(Λ) < ((x_min + 1)/(x_min - 1))^m`.
    let ψ : Fin K → ℝ := fun j =>
      if a j = 1 then ((x j : ℝ) + 1) / (x j : ℝ) else ((x j : ℝ) - 1) / (x j : ℝ)
    have hψ_pos : ∀ j : Fin K, 0 < ψ j := fun j => by
      dsimp only [ψ]
      have hx2 : (2 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx_ge2 j
      split_ifs
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    set R : ℝ := ((x_min : ℝ) + 1) / ((x_min : ℝ) - 1)
    have hxmin2_r : (2 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin2
    have hR_pos : 0 < R := div_pos (by linarith) (by linarith)
    -- Key algebraic step inequalities for each `j : Fin K`.
    have hstep_le : ∀ j : Fin K,
        1 + 1 / (3 * (x j : ℝ)) ≤
          (if 2 ≤ a j ∧ a (nextIdx j) = 1 then R else 1) * (ψ j / ψ (nextIdx j)) := by
      intro j
      have hxj : (2 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx_ge2 j
      have hxn : (2 : ℝ) ≤ (x (nextIdx j) : ℝ) := by exact_mod_cast hx_ge2 (nextIdx j)
      have hxj_pos : 0 < (x j : ℝ) := by linarith
      have hxn_pos : 0 < (x (nextIdx j) : ℝ) := by linarith
      have hxj1_pos : 0 < (x j : ℝ) - 1 := by linarith
      have hxn1_pos : 0 < (x (nextIdx j) : ℝ) - 1 := by linarith
      by_cases haj : a j = 1
      · -- Rise step: `3 * x j + 1 = 2 * x (nextIdx j)`
        have hrise : 3 * (x j : ℝ) + 1 = 2 * (x (nextIdx j) : ℝ) := by
          have h := hcyc j; rw [haj, pow_one] at h; exact_mod_cast h
        have hnot_val : ¬ (2 ≤ a j ∧ a (nextIdx j) = 1) := by omega
        rw [ite_eq_right hnot_val, one_mul]
        dsimp only [ψ]
        rw [ite_eq_left haj]
        have hrise_id : 1 + 1 / (3 * (x j : ℝ)) =
            (((x j : ℝ) + 1) / (x j : ℝ)) / (((x (nextIdx j) : ℝ) + 1) / (x (nextIdx j) : ℝ)) := by
          field_simp [hxj_pos.ne', hxn_pos.ne', show (x (nextIdx j) : ℝ) + 1 ≠ 0 by linarith]
          nlinarith [hrise]
        by_cases han : a (nextIdx j) = 1
        · rw [ite_eq_left han, hrise_id]
        · rw [ite_eq_right han, hrise_id]
          have hden_le : ((x (nextIdx j) : ℝ) - 1) / (x (nextIdx j) : ℝ) ≤
              ((x (nextIdx j) : ℝ) + 1) / (x (nextIdx j) : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hxn_pos.le
          exact div_le_div_of_nonneg_left (by positivity) (div_pos hxn1_pos hxn_pos) hden_le
      · -- Descent step: `3 * x j + 1 ≥ 4 * x (nextIdx j)`
        have haj2 : 2 ≤ a j := by have := ha_pos j; omega
        have hdesc : 4 * (x (nextIdx j) : ℝ) ≤ 3 * (x j : ℝ) + 1 := by
          have h4 : 4 ≤ 2 ^ (a j) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (a j) := Nat.pow_le_pow_right (by norm_num) haj2
          have hc : 3 * x j + 1 = 2 ^ (a j) * x (nextIdx j) := hcyc j
          have hnat : 4 * x (nextIdx j) ≤ 3 * x j + 1 := by
            have := Nat.mul_le_mul_right (x (nextIdx j)) h4; omega
          exact_mod_cast hnat
        have hdesc_le : 1 + 1 / (3 * (x j : ℝ)) ≤
            (((x j : ℝ) - 1) / (x j : ℝ)) / (((x (nextIdx j) : ℝ) - 1) / (x (nextIdx j) : ℝ)) := by
          rw [div_div_div_eq, ← sub_nonneg]
          have heq :
              (((x j : ℝ) - 1) * (x (nextIdx j) : ℝ)) / ((x j : ℝ) * ((x (nextIdx j) : ℝ) - 1)) -
                (1 + 1 / (3 * (x j : ℝ))) =
              (3 * (x j : ℝ) + 1 - 4 * (x (nextIdx j) : ℝ)) /
                (3 * (x j : ℝ) * ((x (nextIdx j) : ℝ) - 1)) := by
            field_simp [hxj_pos.ne', hxn1_pos.ne']; ring
          rw [heq]
          exact div_nonneg (by linarith) (by nlinarith)
        dsimp only [ψ]
        rw [ite_eq_right haj]
        by_cases han : a (nextIdx j) = 1
        · rw [ite_eq_left ⟨haj2, han⟩, ite_eq_left han]
          have hratio_le : ((x (nextIdx j) : ℝ) + 1) / ((x (nextIdx j) : ℝ) - 1) ≤ R := by
            dsimp only [R]
            have hle : (x_min : ℝ) ≤ (x (nextIdx j) : ℝ) := by exact_mod_cast hmin (nextIdx j)
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
          have hmul_eq :
              R * ((((x j : ℝ) - 1) / (x j : ℝ)) / (((x (nextIdx j) : ℝ) + 1) / (x (nextIdx j) : ℝ))) ≥
              (((x j : ℝ) - 1) / (x j : ℝ)) / (((x (nextIdx j) : ℝ) - 1) / (x (nextIdx j) : ℝ)) := by
            have hrew :
                (((x j : ℝ) - 1) / (x j : ℝ)) / (((x (nextIdx j) : ℝ) - 1) / (x (nextIdx j) : ℝ)) =
                (((x (nextIdx j) : ℝ) + 1) / ((x (nextIdx j) : ℝ) - 1)) *
                  ((((x j : ℝ) - 1) / (x j : ℝ)) / (((x (nextIdx j) : ℝ) + 1) / (x (nextIdx j) : ℝ))) := by
              field_simp [hxj_pos.ne', hxn_pos.ne', hxn1_pos.ne',
                          show (x (nextIdx j) : ℝ) + 1 ≠ 0 by linarith]
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hratio_le
              (div_nonneg (div_nonneg hxj1_pos.le hxj_pos.le) (by positivity))
          linarith
        · rw [ite_eq_right (by tauto), one_mul, ite_eq_right han]
          exact hdesc_le
    -- Strict inequality at the peak `jp` (`a jp = 1 ∧ 2 ≤ a (nextIdx jp)`).
    rcases hex_peak with ⟨jp, hjp1, hjp2⟩
    have hstep_lt_peak :
        1 + 1 / (3 * (x jp : ℝ)) <
          (if 2 ≤ a jp ∧ a (nextIdx jp) = 1 then R else 1) * (ψ jp / ψ (nextIdx jp)) := by
      have hxj : (2 : ℝ) ≤ (x jp : ℝ) := by exact_mod_cast hx_ge2 jp
      have hxn : (2 : ℝ) ≤ (x (nextIdx jp) : ℝ) := by exact_mod_cast hx_ge2 (nextIdx jp)
      have hxj_pos : 0 < (x jp : ℝ) := by linarith
      have hxn_pos : 0 < (x (nextIdx jp) : ℝ) := by linarith
      have hxn1_pos : 0 < (x (nextIdx jp) : ℝ) - 1 := by linarith
      have hrise : 3 * (x jp : ℝ) + 1 = 2 * (x (nextIdx jp) : ℝ) := by
        have h := hcyc jp; rw [hjp1, pow_one] at h; exact_mod_cast h
      have hnot_val : ¬ (2 ≤ a jp ∧ a (nextIdx jp) = 1) := by omega
      have hnot1 : a (nextIdx jp) ≠ 1 := by omega
      rw [ite_eq_right hnot_val, one_mul]
      dsimp only [ψ]
      rw [ite_eq_left hjp1, ite_eq_right hnot1]
      have hrise_id : 1 + 1 / (3 * (x jp : ℝ)) =
          (((x jp : ℝ) + 1) / (x jp : ℝ)) / (((x (nextIdx jp) : ℝ) + 1) / (x (nextIdx jp) : ℝ)) := by
        field_simp [hxj_pos.ne', hxn_pos.ne', show (x (nextIdx jp) : ℝ) + 1 ≠ 0 by linarith]
        nlinarith [hrise]
      rw [hrise_id]
      have hden_lt : ((x (nextIdx jp) : ℝ) - 1) / (x (nextIdx jp) : ℝ) <
          ((x (nextIdx jp) : ℝ) + 1) / (x (nextIdx jp) : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hxn_pos
      exact div_lt_div_of_pos_left (by positivity) (div_pos hxn1_pos hxn_pos) hden_lt
    -- Multiply over all `j : Fin K` by peeling off the peak `jp`!
    have hprod_lt :
        ∏ j : Fin K, (1 + 1 / (3 * (x j : ℝ))) <
          ∏ j : Fin K, ((if 2 ≤ a j ∧ a (nextIdx j) = 1 then R else 1) * (ψ j / ψ (nextIdx j))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jp),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jp)]
      have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase jp, (1 + 1 / (3 * (x j : ℝ))) :=
        Finset.prod_pos fun j _ => by have := hx_rpos j; positivity
      have hprod_le_nonneg : ∀ (s : Finset (Fin K)) (f g : Fin K → ℝ),
          (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
        intro s f g
        induction s using Finset.induction_on with
        | empty => intros; simp
        | insert y s hy ih =>
          intro hf hfg
          rw [Finset.prod_insert hy, Finset.prod_insert hy]
          have hfy : 0 ≤ f y := hf y (Finset.mem_insert_self y s)
          have hgy : 0 ≤ g y := le_trans hfy (hfg y (Finset.mem_insert_self y s))
          have hrem_nn : 0 ≤ ∏ i ∈ s, f i :=
            Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
          have hrem_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
               (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
          exact mul_le_mul (hfg y (Finset.mem_insert_self y s)) hrem_le hrem_nn hgy
      have hrest_le :
          ∏ j ∈ Finset.univ.erase jp, (1 + 1 / (3 * (x j : ℝ))) ≤
          ∏ j ∈ Finset.univ.erase jp,
            ((if 2 ≤ a j ∧ a (nextIdx j) = 1 then R else 1) * (ψ j / ψ (nextIdx j))) :=
        hprod_le_nonneg _ _ _ (fun j _ => by have := hx_rpos j; positivity) (fun j _ => hstep_le j)
      have hpeak_pos : 0 <
          (if 2 ≤ a jp ∧ a (nextIdx jp) = 1 then R else 1) * (ψ jp / ψ (nextIdx jp)) :=
        lt_trans (by have := hx_rpos jp; positivity) hstep_lt_peak
      calc
        (1 + 1 / (3 * (x jp : ℝ))) * ∏ j ∈ Finset.univ.erase jp, (1 + 1 / (3 * (x j : ℝ)))
            < ((if 2 ≤ a jp ∧ a (nextIdx jp) = 1 then R else 1) * (ψ jp / ψ (nextIdx jp))) *
              ∏ j ∈ Finset.univ.erase jp, (1 + 1 / (3 * (x j : ℝ))) :=
              mul_lt_mul_of_pos_right hstep_lt_peak hrest_pos
        _ ≤ ((if 2 ≤ a jp ∧ a (nextIdx jp) = 1 then R else 1) * (ψ jp / ψ (nextIdx jp))) *
              ∏ j ∈ Finset.univ.erase jp,
                ((if 2 ≤ a j ∧ a (nextIdx j) = 1 then R else 1) * (ψ j / ψ (nextIdx j))) :=
              mul_le_mul_of_nonneg_left hrest_le hpeak_pos.le
    -- Evaluate the RHS product: `∏ (if valley then R else 1) = R^m` and `∏ (ψ j / ψ (nextIdx j)) = 1`.
    have hprod_ψ : ∏ j : Fin K, (ψ j / ψ (nextIdx j)) = 1 := by
      rw [Finset.prod_div_distrib]
      have hperm : ∏ j : Fin K, ψ (nextIdx j) = ∏ j : Fin K, ψ j :=
        Fintype.prod_bijective nextIdx hnext_bij _ _ (fun _ => rfl)
      rw [hperm]
      exact div_self (Finset.prod_ne_zero_iff.mpr fun j _ => (hψ_pos j).ne')
    have hprod_R : ∏ j : Fin K, (if 2 ≤ a j ∧ a (nextIdx j) = 1 then R else 1) = R ^ m := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hexp_Λ : Real.exp Λ = ∏ j : Fin K, (1 + 1 / (3 * (x j : ℝ))) := by
      rw [hΛ_eq_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact Real.exp_log (by have := hx_rpos j; positivity)
    rw [Finset.prod_mul_distrib, hprod_R, hprod_ψ, mul_one, ← hexp_Λ] at hprod_lt
    have hΛ_lt_mlog : Λ < (m : ℝ) * Real.log R := by
      have hlog := Real.log_lt_log (Real.exp_pos Λ) hprod_lt
      rwa [Real.log_exp, Real.log_pow] at hlog
    have hlin : (x_min : ℝ) - 1 < 2 * (m : ℝ) / Λ := by
      have hlogR_le : Real.log R ≤ 2 / ((x_min : ℝ) - 1) := by
        dsimp only [R]
        have hxm1_pos : 0 < (x_min : ℝ) - 1 := by linarith
        have hreq : ((x_min : ℝ) + 1) / ((x_min : ℝ) - 1) = 1 + 2 / ((x_min : ℝ) - 1) := by
          field_simp [hxm1_pos.ne']; ring
        rw [hreq]
        have h := Real.log_le_sub_one_of_pos
          (add_pos (by norm_num : (0 : ℝ) < 1) (div_pos (by norm_num : (0 : ℝ) < 2) hxm1_pos))
        linarith
      have hΛ_lt_2m : Λ < 2 * (m : ℝ) / ((x_min : ℝ) - 1) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        calc Λ < (m : ℝ) * Real.log R := hΛ_lt_mlog
          _ ≤ (m : ℝ) * (2 / ((x_min : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlogR_le hm_nn
          _ = 2 * (m : ℝ) / ((x_min : ℝ) - 1) := by ring
      rw [lt_div_iff₀ hΛ_pos]
      have hmul := (lt_div_iff₀ (show 0 < (x_min : ℝ) - 1 by linarith)).mp hΛ_lt_2m
      linarith
    exact ⟨hm_pos, hΛ_lt_mlog, hlin⟩

end Pillar3Omega1MultiPrimeSturmian

end Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound

/-! ============================================================================================
## MANDATORY AXIOM VERIFICATION (ALL 12 TOP-LEVEL PUBLIC THEOREMS)
============================================================================================ -/

#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_period_2pow_haar_reduction
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_amgm_degree1_cosine_majorant
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_conditional_odd_multiplier_bitrun_independence
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_universal_odd_q_zero_penalty_2step_kill
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_universal_primitive_3adic_witness
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_ess_partition_drop_and_zero_H1_split
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_sol_L2_difference_kernel_and_alt_indefiniteness
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_sol_L4_toeplitz_positivity_and_lte_fiber_orthogonality
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_sol_exact_coherent_energy_sum
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_omega1_scaling_conjugacy_3x_plus_c
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_multiprime_affine_translation_ergodicity_and_l2_isometry
#print axioms Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_sturmian_cycle_telescoping_and_m_valley_bound

