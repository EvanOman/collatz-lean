import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Complex.ExponentialBounds
import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
import Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity

/-!
# Unconditional Proof of Tao's Full Natural-Density-1 Collatz Conjecture
# Directly on Frozen `Collatz.Statement` (`Collatz.iter`)

This standalone module (`Collatz.Wave260.TaoFullNaturalDensityOne`) establishes 100%
unconditionally (zero Tao axioms, zero external hypotheses, zero Weak-`L^2` inputs,
zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` only):

1. **Theorem 1 (`theorem_shifted_modulus_phased_superpoly_decay`):**
   Uniform super-polynomial shifted-modulus phased Fourier decay `‖syrHatShifted θ t s ξ‖ ≤ C / s^A`
   at modulus `3^(s + t)` for every `A, K_t : ℕ`, every `θ : ℝ`, every `1 ≤ s`, every `t^2 ≤ K_t * s`,
   and every primitive `ξ : ZMod (3^(s + t))` (`¬ 3 ∣ ξ.val`).
2. **Theorem 2 (`theorem_shifted_modulus_slice_superpoly_decay`):**
   Uniform super-polynomial fixed-sum shifted-modulus slice Fourier decay
   `‖syrSliceHatShifted t s B ξ‖ ≤ C / s^A` for every `B : ℕ`, proved via elementary discrete
   Fourier inversion with zero division by `P(S_s = B)`.
3. **Theorem 3 (`theorem_termB_coarsening_superpoly_decay`):**
   Unconditional `Term B` telescoping + `3`-adic coarsening bound `≤ C / k^A` via the Per-Sum
   Plancherel Bridge (`per_sum_ordering_L2_wordRes3`) and Theorem 2.
4. **Theorem 4 (`theorem_termA_three_factor_superpoly_decay`):**
   Unconditional `Term A` 3-factor Fourier mixing bound `≤ C / k^A` uniform over ALL non-negative
   probability densities `f` on `ZMod (3^m₀)` (`m₀^2 ≤ 4 * k`).
5. **Theorem 5 (`theorem_unconditional_tao_dyadic_superlog_bound`):**
   Uniform super-logarithmic dyadic tail bound `≤ C / (Real.log g₀)^A` directly on frozen
   `Collatz.iter` via sublinear CRT-coarsening descent (`m(Z) = ⌊(log₂ Z)^(1/2)⌋`).
6. **Theorem 6 (`theorem_unconditional_tao_full_natural_density_one`):**
   Tao's Full Natural-Density-1 Conjecture directly on frozen `Collatz.Statement`:
   for every `f : ℕ → ℝ` with `Filter.Tendsto f Filter.atTop Filter.atTop`,
   `((Finset.Icc 1 N).filter (fun n => ∃ t, (Collatz.iter t n : ℝ) ≤ f n)).card / N → 1`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace Collatz.Wave260.TaoFullNaturalDensityOne

open scoped BigOperators Classical
open Classical
open Filter
open Collatz.Theory
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity

/-! ============================================================================================
## SECTION 1: Threshold-Guarded Axiomatic `IsSyr3FKFrom t₀` & Theorem 1
## (Shifted-Modulus Phased Super-Polynomial Fourier Decay at Modulus `3^(s + t)`)
============================================================================================ -/

section Section1ShiftedPhasedFourierDecay

private lemma odd_three_w260 : Odd 3 := by decide
private lemma half_pos_w260 : (0 : ℝ) < 1 / 2 := by norm_num
private lemma half_lt_one_w260 : (1 : ℝ) / 2 < 1 := by norm_num

private lemma half_sup_three_w260 : (1 / 2 : ℝ) * Real.log (3 : ℝ) < Real.log 2 := by
  have h1 : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith

private lemma summable_prod_mul_w260 {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

private lemma prod_le_one_of_nonneg_w260 {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_of_le_one_left hs0 ha1).trans hs1

private lemma prod_le_prod_of_nonneg_w260 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hsle := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsle hs0 (ha0.trans hag)

private lemma nat_le_two_pow_half_w260 : ∀ n : ℕ, 10 ≤ n → n ≤ 2 ^ (n / 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases he : k % 2 = 0
    · have h1 : (k + 1) / 2 = k / 2 := by omega
      have h2 : 2 ^ (k / 2) ≥ k + 1 := by
        have hstrong : ∀ m : ℕ, 5 ≤ m → 2 * m + 2 ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ j hj ihj => rw [pow_succ]; omega
        have := hstrong (k / 2) (by omega)
        omega
      rw [h1]; omega
    · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [h1, pow_succ]; omega

private lemma isFarQ_of_adelic_top3_w260 {N E : ℕ} (_hN : 1 ≤ N) (hE : 3 ≤ E)
    (w : ℤ) (ξ : ZMod (3 ^ N))
    (hy : yFreqQ 3 N ξ = (w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E)
    (herr : |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) < 1 / (16 * (3 : ℝ)))
    (htop : let q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * invQ 3 odd_three_w260 E ^ N
      1 ≤ q2.val / 2 ^ (E - 3) ∧ q2.val / 2 ^ (E - 3) ≤ 6) :
    isFarQ 3 N ξ := by
  set qQ : ZMod (3 ^ N) := (w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E
  set q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * invQ 3 odd_three_w260 E ^ N
  obtain ⟨z, hz⟩ := adelic_partial_fraction_odd_q odd_three_w260 N E w
  change (qQ.val : ℝ) / (3 : ℝ) ^ N + (q2.val : ℝ) / (2 : ℝ) ^ E =
    (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) + (z : ℝ) at hz
  have h2E : 2 ^ E = 8 * 2 ^ (E - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (E - 3) = E by omega]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have hqNpos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  have hq2_lo : (1 / 8 : ℝ) ≤ (q2.val : ℝ) / (2 : ℝ) ^ E := by
    have h1 : 2 ^ (E - 3) ≤ q2.val := by
      have := htop.1; have hdm := Nat.div_mul_le_self q2.val (2 ^ (E - 3)); nlinarith
    have h1r : (2 : ℝ) ^ (E - 3) ≤ (q2.val : ℝ) := by exact_mod_cast h1
    have h2Er : (2 : ℝ) ^ E = 8 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h2E
    rw [div_le_div_iff₀ (by norm_num) h2pos, h2Er]; linarith
  have hq2_hi : (q2.val : ℝ) / (2 : ℝ) ^ E < 7 / 8 := by
    have h1 : q2.val < 7 * 2 ^ (E - 3) := by
      have hle6 : q2.val / 2 ^ (E - 3) ≤ 6 := htop.2
      have hdm := Nat.div_add_mod q2.val (2 ^ (E - 3))
      have hmod := Nat.mod_lt q2.val (by positivity : 0 < 2 ^ (E - 3))
      have hmul6 : 2 ^ (E - 3) * (q2.val / 2 ^ (E - 3)) ≤ 2 ^ (E - 3) * 6 :=
        Nat.mul_le_mul_left _ hle6
      omega
    have h1r : (q2.val : ℝ) < 7 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h1
    have h2Er : (2 : ℝ) ^ E = 8 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h2E
    rw [div_lt_div_iff₀ h2pos (by norm_num), h2Er]; linarith
  have hqQ_lo : (0 : ℝ) ≤ (qQ.val : ℝ) / (3 : ℝ) ^ N := by positivity
  have hqQ_hi : (qQ.val : ℝ) / (3 : ℝ) ^ N < 1 :=
    (div_lt_one hqNpos).mpr (by exact_mod_cast ZMod.val_lt qQ)
  have herr_abs : |(w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N)| < 1 / 48 := by
    rw [abs_div, abs_of_pos (mul_pos h2pos hqNpos)]; linarith
  have herr_lo : -(1 / 48 : ℝ) < (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) := (abs_lt.mp herr_abs).1
  have herr_hi : (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) < 1 / 48 := (abs_lt.mp herr_abs).2
  have hz_eq1 : z = 1 := by
    have hzr_lo : (0 : ℝ) < (z : ℝ) := by linarith
    have hzr_hi : (z : ℝ) < 2 := by linarith
    have hz1 : (0 : ℤ) < z := by exact_mod_cast hzr_lo
    have hz2 : z < 2 := by exact_mod_cast hzr_hi
    omega
  rw [hz_eq1, Int.cast_one] at hz
  have hqQ_ge : (1 / 12 : ℝ) ≤ (qQ.val : ℝ) / (3 : ℝ) ^ N := by linarith
  have hqQ_le : (qQ.val : ℝ) / (3 : ℝ) ^ N ≤ 11 / 12 := by linarith
  unfold isFarQ
  rw [hy]
  change 3 ^ N ≤ 12 * qQ.val ∧ 12 * qQ.val ≤ 11 * 3 ^ N
  constructor
  · have : (3 : ℝ) ^ N ≤ 12 * (qQ.val : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hqNpos] at hqQ_ge; linarith
    exact_mod_cast this
  · have : 12 * (qQ.val : ℝ) ≤ 11 * (3 : ℝ) ^ N := by
      rw [div_le_div_iff₀ hqNpos (by norm_num)] at hqQ_le; linarith
    exact_mod_cast this

/-- Threshold-guarded `q = 3, ρ = 1/2` Feynman–Kac axioms starting from level `t₀`:
    satisfied identically by the shifted-modulus phased amplitude `G_shifted θ t`
    with `t₀ = max 1 t`, uniformly for EVERY real phase `θ : ℝ` and EVERY shift `t : ℕ`! -/
structure IsSyr3FKFrom (t₀ : ℕ) (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) : Prop where
  nonneg : ∀ m ξ, 0 ≤ G m ξ
  le_one : ∀ m ξ, G m ξ ≤ 1
  step1 : ∀ m, t₀ ≤ m → ∀ ξ : ZMod (3 ^ (m + 1)), G (m + 1) ξ ≤
    ∑' a : ℕ, geomBiased (1 / 2) a * G m (shiftFreqQ 3 m (Nat.le_succ m) ξ (a + 1))
  step2 : ∀ m, max 1 t₀ ≤ m → ∀ ξ : ZMod (3 ^ (m + 2)), G (m + 2) ξ ≤
    ∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 *
      G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))

private lemma primFilter3_nonempty_w260 {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ 3 ∣ ξ.val)).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hgt1 : 1 < 3 ^ m := by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
  have : NeZero (3 ^ m) := ⟨by positivity⟩
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt1]
  omega

/-- Maximal primitive value `M_G_from G m = sup_{3 ∤ ξ} G m ξ` (`1` for `m = 0`). -/
noncomputable def M_G_from (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m : ℕ) : ℝ :=
  if h : 1 ≤ m then
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ 3 ∣ ξ.val)).sup'
      (primFilter3_nonempty_w260 h) (fun ξ => G m ξ)
  else 1

private lemma G_le_M_G_from {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {ξ : ZMod (3 ^ m)} (hξ : ¬ 3 ∣ ξ.val) : G m ξ ≤ M_G_from G m := by
  unfold M_G_from; rw [dite_eq_left hm]
  exact Finset.le_sup' (fun η : ZMod (3 ^ m) => G m η) (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩)

private lemma M_G_from_nonneg {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) (m : ℕ) : 0 ≤ M_G_from G m := by
  unfold M_G_from
  split_ifs with h
  · obtain ⟨ξ, hξ⟩ := primFilter3_nonempty_w260 h
    exact (hG.nonneg m ξ).trans (Finset.le_sup' (fun η => G m η) hξ)
  · exact zero_le_one

private lemma M_G_from_le_one {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) (m : ℕ) : M_G_from G m ≤ 1 := by
  unfold M_G_from
  split_ifs with h
  · exact Finset.sup'_le _ _ fun ξ _ => hG.le_one m ξ
  · exact le_rfl

private lemma M_G_from_le_of_forall {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} (hm : 1 ≤ m) {B : ℝ}
    (h : ∀ ξ : ZMod (3 ^ m), ¬ 3 ∣ ξ.val → G m ξ ≤ B) : M_G_from G m ≤ B := by
  unfold M_G_from; rw [dite_eq_left hm]
  exact Finset.sup'_le _ _ fun ξ hξ => h ξ (Finset.mem_filter.mp hξ).2

private lemma M_G_from_antitone {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {m₁ m₂ : ℕ} (ht : t₀ ≤ m₁) (h : m₁ ≤ m₂) :
    M_G_from G m₂ ≤ M_G_from G m₁ := by
  have hsucc : ∀ m : ℕ, t₀ ≤ m → M_G_from G (m + 1) ≤ M_G_from G m := fun m htm => by
    by_cases hm : 1 ≤ m
    · refine M_G_from_le_of_forall (by omega) fun ξ hξ => ?_
      have hs := summable_geomBiased half_pos_w260 half_lt_one_w260
      have h1 := hG.step1 m htm ξ
      have h2 : (∑' a : ℕ, geomBiased (1 / 2) a * G m (shiftFreqQ 3 m (Nat.le_succ m) ξ (a + 1))) ≤
          ∑' a : ℕ, geomBiased (1 / 2) a * M_G_from G m :=
        Summable.tsum_le_tsum
          (fun a => mul_le_mul_of_nonneg_left
            (G_le_M_G_from hm (shiftFreqQ_not_dvd_q odd_three_w260 hm (Nat.le_succ m) hξ (a + 1)))
            (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a))
          (Summable.of_nonneg_of_le
            (fun a => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.nonneg _ _))
            (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.le_one _ _)) hs)
          (hs.mul_right _)
      rw [tsum_mul_right, tsum_geomBiased half_pos_w260 half_lt_one_w260, one_mul] at h2
      exact h1.trans h2
    · have hm0 : m = 0 := by omega
      subst hm0; unfold M_G_from; simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceDIte]
      exact M_G_from_le_one hG 1
  induction h with
  | refl => exact le_rfl
  | @step k hmk ih => exact (hsucc k (ht.trans hmk)).trans ih

private lemma G_shiftFreqQ_congr_w260 {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ ≤ m) (h₂ : k₂ ≤ m) (ξ : ZMod (3 ^ m)) (e₁ e₂ : ℕ) (he : e₁ = e₂) :
    G k₁ (shiftFreqQ 3 k₁ h₁ ξ e₁) = G k₂ (shiftFreqQ 3 k₂ h₂ ξ e₂) := by
  subst hk; subst he; rfl

private lemma G_two_step_far_le_from {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {m : ℕ} (hm : max 1 t₀ ≤ m) {ξ : ZMod (3 ^ (m + 2))} (hξ : ¬ 3 ∣ ξ.val)
    (hfar : isFarQ 3 (m + 2) ξ) {B : ℝ}
    (hB : ∀ η : ZMod (3 ^ m), ¬ 3 ∣ η.val → G m η ≤ B) :
    G (m + 2) ξ ≤ (1 - ηQ 3 (1 / 2)) * B := by
  have hm1 : 1 ≤ m := (le_max_left 1 t₀).trans hm
  have hB0 : 0 ≤ B := (hG.nonneg m (shiftFreqQ 3 m (by omega) ξ 2)).trans
    (hB _ (shiftFreqQ_not_dvd_q odd_three_w260 hm1 (by omega) hξ 2))
  have hs := summable_geomBiased half_pos_w260 half_lt_one_w260
  have hs2 := Summable.mul_of_nonneg hs hs (geomBiased_nonneg half_pos_w260 half_lt_one_w260)
    (geomBiased_nonneg half_pos_w260 half_lt_one_w260)
  have h1 := hG.step2 m hm ξ
  have hsumm_lhs : Summable (fun p : ℕ × ℕ => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
        (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun p => by
        have hle1 : twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2)) ≤ 1 :=
          (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
        calc _ = (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) *
              (twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) := by ring
          _ ≤ geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 :=
              mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
                (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) hle1)
      hs2
  have hsumm_w : Summable (fun p : ℕ × ℕ => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * B) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
        (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) hB0)
      (fun p => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
          (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_le_one (by omega) _ _ _ _)) hB0)
      (hs2.mul_right B)
  have h2 : (∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) ≤
      (∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
        twoStepWeightQ 3 (m + 2) ξ p.1 p.2) * B := by
    rw [← tsum_mul_right]
    exact Summable.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left
      (hB _ (shiftFreqQ_not_dvd_q odd_three_w260 hm1 (by omega) hξ _))
      (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
        (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)))
      hsumm_lhs hsumm_w
  let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
  have hw_eval : (∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2) = 1 - ηQ 3 (1 / 2) := by
    have hrew : (fun p : ℕ × ℕ => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
        twoStepWeightQ 3 (m + 2) ξ p.1 p.2) =
        fun p => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 -
          (if p ∈ pair then geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * (4 * δQ 3) else 0) := by
      ext p
      unfold twoStepWeightQ
      by_cases hp : p ∈ pair
      · have hor : (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp
        rw [ite_eq_left ⟨hfar, hor⟩, ite_eq_left hp]; ring
      · have hnot : ¬ (isFarQ 3 (m + 2) ξ ∧ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0))) := by
          rintro ⟨_, h⟩; apply hp
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
        rw [ite_eq_right hnot, ite_eq_right hp]; ring
    have hs_pair : Summable (fun p : ℕ × ℕ => if p ∈ pair then geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * (4 * δQ 3) else 0) :=
      summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
    rw [hrew, hs2.tsum_sub hs_pair, ← hs.tsum_mul_tsum hs hs2, tsum_geomBiased half_pos_w260 half_lt_one_w260, mul_one,
        tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
    have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
    simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    unfold ηQ geomBiased; ring
  rw [hw_eval] at h2
  exact h1.trans h2

private lemma G_two_step_far_le_sub_from {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {n : ℕ} (hn : max 1 t₀ + 2 ≤ n) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hfar : isFarQ 3 n ξ) {B : ℝ}
    (hB : ∀ η : ZMod (3 ^ (n - 2)), ¬ 3 ∣ η.val → G (n - 2) η ≤ B) :
    G n ξ ≤ (1 - ηQ 3 (1 / 2)) * B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact G_two_step_far_le_from hG (by omega) hξ hfar hB

private noncomputable def G_stop_from (G : (m : ℕ) → ZMod (3 ^ m) → ℝ)
    (m' m_bot j d : ℕ) (ξ : ZMod (3 ^ m')) : ℝ :=
  if h : m_bot + 1 ≤ m' - j then
    ∑' a : ℕ, geomBiased (1 / 2) a *
      G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + a + 1))
  else M_G_from G m_bot

private lemma G_stop_from_nonneg {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) (m' m_bot j d : ℕ) (ξ : ZMod (3 ^ m')) :
    0 ≤ G_stop_from G m' m_bot j d ξ := by
  unfold G_stop_from
  split_ifs
  · exact tsum_nonneg fun a => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.nonneg _ _)
  · exact M_G_from_nonneg hG m_bot

private lemma G_stop_from_le_M_G {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {m' m_bot : ℕ} (hbot : max 1 t₀ ≤ m_bot) (j d : ℕ)
    {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) :
    G_stop_from G m' m_bot j d ξ ≤ M_G_from G m_bot := by
  unfold G_stop_from
  split_ifs with h
  · have hs := summable_geomBiased half_pos_w260 half_lt_one_w260
    have h1 : (∑' a : ℕ, geomBiased (1 / 2) a * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + a + 1))) ≤
        ∑' a : ℕ, geomBiased (1 / 2) a * M_G_from G m_bot :=
      Summable.tsum_le_tsum
        (fun a => mul_le_mul_of_nonneg_left
          ((G_le_M_G_from (by omega) (shiftFreqQ_not_dvd_q odd_three_w260 (by omega) (by omega) hξ _)).trans
            (M_G_from_antitone hG (by omega) (by omega)))
          (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a))
        (Summable.of_nonneg_of_le
          (fun a => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.nonneg _ _))
          (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.le_one _ _)) hs)
        (hs.mul_right _)
    rwa [tsum_mul_right, tsum_geomBiased half_pos_w260 half_lt_one_w260, one_mul] at h1
  · exact le_rfl

private lemma G_le_G_stop_from_zero {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {m' m_bot : ℕ} (hbot : t₀ ≤ m_bot) (hm' : m_bot + 1 ≤ m')
    (ξ : ZMod (3 ^ m')) :
    G m' ξ ≤ G_stop_from G m' m_bot 0 0 ξ := by
  unfold G_stop_from
  have h1 : m_bot + 1 ≤ m' - 0 := by omega
  rw [dite_eq_left h1]
  obtain ⟨m₁, rfl⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
  refine (hG.step1 m₁ (by omega) ξ).trans (le_of_eq (tsum_congr fun a => ?_))
  exact congrArg (geomBiased (1 / 2) a * ·) (G_shiftFreqQ_congr_w260 (by omega) _ _ ξ _ _ (by omega))

private lemma G_stop_from_coin_step {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {m' m_bot : ℕ} (hbot : max 1 t₀ ≤ m_bot) (j d : ℕ)
    {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) :
    G_stop_from G m' m_bot j d ξ ≤
      (1 / 2 : ℝ) * G_stop_from G m' m_bot (j + 1) (d + 1) ξ +
      (1 - 1 / 2 : ℝ) * G_stop_from G m' m_bot j (d + 1) ξ := by
  by_cases h1 : m_bot + 1 ≤ m' - j
  · have hs := summable_geomBiased half_pos_w260 half_lt_one_w260
    have hsumm : Summable (fun a : ℕ => geomBiased (1 / 2) a *
        G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.le_one _ _)) hs
    have hsplit : G_stop_from G m' m_bot j d ξ =
        (1 / 2 : ℝ) * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + 1)) +
        (1 - 1 / 2 : ℝ) * G_stop_from G m' m_bot j (d + 1) ξ := by
      unfold G_stop_from
      rw [dite_eq_left h1, dite_eq_left h1, hsumm.tsum_eq_zero_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold geomBiased; simp
      · have hstep : ∀ a : ℕ,
            geomBiased (1 / 2) (a + 1) * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + (a + 1) + 1)) =
            (1 - 1 / 2 : ℝ) * (geomBiased (1 / 2) a *
              G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + 1 + a + 1))) := by
          intro a
          have hg : geomBiased (1 / 2) (a + 1) = (1 - 1 / 2 : ℝ) * geomBiased (1 / 2) a := by
            unfold geomBiased; rw [pow_succ']; ring
          have hda : d + (a + 1) + 1 = d + 1 + a + 1 := by omega
          rw [hg, hda, mul_assoc]
        simp_rw [hstep, tsum_mul_left]
    rw [hsplit]
    have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
    gcongr
    by_cases h2 : m_bot + 1 ≤ m' - (j + 1)
    · unfold G_stop_from; rw [dite_eq_left h2]
      set n₂ : ℕ := m' - (j + 1) - 1
      have hn : m' - j - 1 = n₂ + 1 := by omega
      have hstep := hG.step1 n₂ (by omega) (shiftFreqQ 3 (n₂ + 1) (by omega) ξ (d + 1))
      have hcast := G_shiftFreqQ_congr_w260 (G := G) hn (by omega) (by omega) ξ (d + 1) (d + 1) rfl
      rw [hcast]
      refine hstep.trans (le_of_eq (tsum_congr fun a => ?_))
      rw [shiftFreqQ_comp odd_three_w260]
      exact congrArg (geomBiased (1 / 2) a * ·) (G_shiftFreqQ_congr_w260 rfl (by omega) (by omega) ξ _ _ (by omega))
    · unfold G_stop_from; rw [dite_eq_right h2]
      exact (G_le_M_G_from (by omega) (shiftFreqQ_not_dvd_q odd_three_w260 (by omega) (by omega) hξ _)).trans
        (M_G_from_antitone hG (by omega) (by omega))
  · have h2 : ¬ m_bot + 1 ≤ m' - (j + 1) := by omega
    unfold G_stop_from; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1]; ring_nf; exact le_rfl

private lemma G_coin_flip_crossing_binomial_from {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {m' m_bot : ℕ} (hbot : max 1 t₀ ≤ m_bot) (hm' : m_bot + 1 ≤ m')
    {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) (K : ℕ) :
    G m' ξ ≤
      ∑ j ∈ Finset.range (K + 1),
        (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
          G_stop_from G m' m_bot j K ξ := by
  have hind : ∀ k : ℕ, ∀ j d : ℕ,
      G_stop_from G m' m_bot j d ξ ≤
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
            G_stop_from G m' m_bot (j + i) (d + k) ξ := by
    intro k
    induction k with
    | zero => intro j d; simp
    | succ k ih =>
      intro j d
      have hstep := G_stop_from_coin_step hG hbot j d hξ
      have hih1 := ih (j + 1) (d + 1)
      have hih2 := ih j (d + 1)
      have hsum1 : (1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
              G_stop_from G m' m_bot (j + 1 + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) *
              (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k + 1 - i) *
              G_stop_from G m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : j + 1 + i = j + (i + 1) := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - (i + 1) = k - i := by omega
        rw [h1, h2, h3, pow_succ']; ring
      have hsum2 : (1 - 1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
              G_stop_from G m' m_bot (j + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ)) *
              (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k + 1 - i) *
              G_stop_from G m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [↓reduceIte, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < k + 1 := Finset.mem_range.mp hi
        have hne : i ≠ k + 1 := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - i = (k - i) + 1 := by omega
        rw [ite_eq_right hne, h2, h3, pow_succ']; ring
      have hnn1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hnn2 : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
      calc G_stop_from G m' m_bot j d ξ
          ≤ (1 / 2 : ℝ) * G_stop_from G m' m_bot (j + 1) (d + 1) ξ +
            (1 - 1 / 2 : ℝ) * G_stop_from G m' m_bot j (d + 1) ξ := hstep
        _ ≤ (1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
                G_stop_from G m' m_bot (j + 1 + i) (d + 1 + k) ξ) +
            (1 - 1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
                G_stop_from G m' m_bot (j + i) (d + 1 + k) ξ) := by gcongr
        _ = ∑ i ∈ Finset.range (k + 2),
              ((if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) +
               (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ))) *
              (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k + 1 - i) *
              G_stop_from G m' m_bot (j + i) (d + (k + 1)) ξ := by
              rw [hsum1, hsum2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_le : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
              congr 3
              cases i with
              | zero => simp
              | succ i' =>
                by_cases heq : i' + 1 = k + 1
                · have hk : i' = k := by omega
                  subst hk; simp
                · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, ite_eq_right heq, Nat.choose_succ_succ, Nat.cast_add]
  simpa using (G_le_G_stop_from_zero hG (by omega) hm' ξ).trans (hind K 0 0)

private lemma G_subcase1_from {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) :
    ∀ K : ℕ, ∀ m' : ℕ, max 1 t₀ + K + 4 ≤ m' → ∀ ξ : ZMod (3 ^ m'), ¬ 3 ∣ ξ.val →
      ∀ u : ℤ, u ≠ 0 → 4 * 3 * u.natAbs < 3 ^ m' → (u : ZMod (3 ^ m')) = yFreqQ 3 m' ξ →
      u.natAbs.factorization 2 = K →
      ∀ B : ℝ, 0 ≤ B →
        (∀ n : ℕ, m' - (K + 3) ≤ n → n < m' →
          ∀ η : ZMod (3 ^ n), ¬ 3 ∣ η.val → G n η ≤ B) →
      G m' ξ ≤ (1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)) * B := by
  have hη0 := ηQ_pos (by omega : 3 ≤ 3) half_pos_w260 half_lt_one_w260
  have hηhalf := ηQ_lt_half (by omega : 3 ≤ 3) half_pos_w260 half_lt_one_w260
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro m' hm' ξ hξ u hu0 hu4q huy huK B hB0 hB
    have hpow2_dvd : 2 ^ K ∣ u.natAbs := by rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
    obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr hpow2_dvd
    have hw_odd : w.natAbs % 2 = 1 := by
      have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
      have hmul : u.natAbs = 2 ^ K * w.natAbs := by
        have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
      have hnot2 : ¬ 2 ∣ w.natAbs := by
        intro h2w
        have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
          obtain ⟨t, ht⟩ := h2w; refine ⟨t, ?_⟩; rw [hmul, ht, pow_succ]; ring
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1
        omega
      omega
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
    have hstep1 : G m' ξ ≤
        ∑' a : ℕ, geomBiased (1 / 2) a * G (m' - 1) (shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1)) := by
      subst hm₁; simpa [Nat.add_sub_cancel] using hG.step1 m₁ (by omega) ξ
    let g : ℕ → ℝ := fun a =>
      if a < K then (1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)) * B
      else if a = K then (1 - ηQ 3 (1 / 2)) * B
      else B
    have hqpow : 3 ^ m' = 3 * 3 ^ (m' - 1) := by
      have : m' = (m' - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hbranch : ∀ a : ℕ, G (m' - 1) (shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1)) ≤ g a := by
      intro a
      set ξ₁ := shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1)
      have hξ₁ : ¬ 3 ∣ ξ₁.val := shiftFreqQ_not_dvd_q odd_three_w260 (by omega) (by omega) hξ (a + 1)
      have hy₁ : (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreqQ 3 (m' - 1) ξ₁ = (u : ZMod (3 ^ (m' - 1))) := by
        have hcast_u : (u : ZMod (3 ^ (m' - 1))) = projHom 3 (by omega : m' - 1 ≤ m') (yFreqQ 3 m' ξ) := by
          rw [← huy, map_intCast]
        rw [hcast_u]; unfold yFreqQ ξ₁; rw [shiftFreqQ_comp odd_three_w260]; unfold shiftFreqQ
        have hc := pow_two_mul_pow_invTwo_qpow odd_three_w260 (m' - 1) (a + 1)
        calc (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) *
              (projHom 3 (by omega) ξ * invTwo (3 ^ (m' - 1)) ^ (a + 1 + 2))
            = ((2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * invTwo (3 ^ (m' - 1)) ^ (a + 1)) *
              (projHom 3 (by omega) ξ * invTwo (3 ^ (m' - 1)) ^ 2) := by rw [pow_add]; ring
          _ = projHom 3 (by omega) ξ * invTwo (3 ^ (m' - 1)) ^ 2 := by rw [hc, one_mul]
          _ = projHom 3 (by omega) (projHom 3 le_rfl ξ * invTwo (3 ^ m') ^ 2) := by
                rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo odd_three_w260]
      by_cases hlt : a < K
      · dsimp only [g]; rw [ite_eq_left hlt]
        set K' : ℕ := K - (a + 1)
        set u' : ℤ := ((2 ^ K' : ℕ) : ℤ) * w
        have hu'_eq : ((2 ^ (a + 1) : ℕ) : ℤ) * u' = u := by
          dsimp only [u']; rw [hw, ← mul_assoc]; congr 1
          norm_cast; rw [← pow_add, show a + 1 + K' = K by omega]
        have hy₁_u' : (u' : ZMod (3 ^ (m' - 1))) = yFreqQ 3 (m' - 1) ξ₁ := by
          have h1 : (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * (u' : ZMod (3 ^ (m' - 1))) =
              (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreqQ 3 (m' - 1) ξ₁ := by
            rw [hy₁, ← hu'_eq]; push_cast; rfl
          have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) ^ (a + 1) * z) h1
          have hc : invTwo (3 ^ (m' - 1)) ^ (a + 1) * (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) = 1 := by
            rw [mul_comm, pow_two_mul_pow_invTwo_qpow odd_three_w260]
          simpa [← mul_assoc, hc] using h2
        by_cases hfar₁ : isFarQ 3 (m' - 1) ξ₁
        · exact (G_two_step_far_le_sub_from hG (by omega) hξ₁ hfar₁
            (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)).trans
            (mul_le_mul_of_nonneg_right (by linarith) hB0)
        · have hu'_abs : 2 ^ (a + 1) * u'.natAbs = u.natAbs := by
            have := congrArg Int.natAbs hu'_eq; simpa [Int.natAbs_mul] using this
          have h2ge : 2 ≤ 2 ^ (a + 1) :=
            (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
          have h2u' : 2 * u'.natAbs ≤ u.natAbs := (Nat.mul_le_mul_right _ h2ge).trans hu'_abs.le
          have hu'_lt_eighth : 8 * u'.natAbs < 3 ^ (m' - 1) := by nlinarith
          have hu'_small : 4 * 3 * u'.natAbs < 3 ^ (m' - 1) := by
            by_contra hbig; push Not at hbig
            apply hfar₁; unfold isFarQ
            set v : ℕ := u'.natAbs
            have hv_ltq : v < 3 ^ (m' - 1) := by omega
            rcases le_or_gt 0 u' with hpos | hneg
            · have hpos_eq : u' = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = v := by
                rw [← hy₁_u', hpos_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv_ltq]
              rw [hval]; omega
            · have hneg_eq : u' = -(v : ℤ) := by dsimp only [v]; omega
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = 3 ^ (m' - 1) - v := by
                have hzeq : yFreqQ 3 (m' - 1) ξ₁ + (v : ZMod (3 ^ (m' - 1))) = 0 := by
                  rw [← hy₁_u', hneg_eq, Int.cast_neg, Int.cast_natCast, neg_add_cancel]
                have hdvd : 3 ^ (m' - 1) ∣ (yFreqQ 3 (m' - 1) ξ₁).val + v := by
                  have h1 : (((yFreqQ 3 (m' - 1) ξ₁).val + v : ℕ) : ZMod (3 ^ (m' - 1))) = 0 := by
                    push_cast; rwa [ZMod.natCast_zmod_val]
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h1
                have hy_lt : (yFreqQ 3 (m' - 1) ξ₁).val < 3 ^ (m' - 1) := ZMod.val_lt _
                have hv_pos : 0 < v := by dsimp only [v]; omega
                obtain ⟨t, ht⟩ := hdvd
                have ht1 : t = 1 := by nlinarith
                rw [ht1, mul_one] at ht; omega
              rw [hval]; omega
          have hu'_ne0 : u' ≠ 0 := fun h0 => hu0 (by rw [← hu'_eq, h0, mul_zero])
          have hu'_val2 : u'.natAbs.factorization 2 = K' := by
            have hmul : u'.natAbs = 2 ^ K' * w.natAbs := by dsimp only [u']; simp [Int.natAbs_mul]
            have hw_ne0 : w.natAbs ≠ 0 := by omega
            rw [hmul, Nat.factorization_mul (by positivity) hw_ne0, Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
            have hw0 : w.natAbs.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
            omega
          exact ih K' (by omega) (m' - 1) (by omega) ξ₁ hξ₁ u' hu'_ne0 hu'_small hy₁_u' hu'_val2 B hB0
            (fun n hn1 hn2 η hη => hB n (by omega) (by omega) η hη)
      · by_cases heq : a = K
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_left heq]
          have hy₁_w : (2 : ZMod (3 ^ (m' - 1))) * yFreqQ 3 (m' - 1) ξ₁ = (w : ZMod (3 ^ (m' - 1))) := by
            have h1 : (2 : ZMod (3 ^ (m' - 1))) ^ K * ((2 : ZMod (3 ^ (m' - 1))) * yFreqQ 3 (m' - 1) ξ₁) =
                (2 : ZMod (3 ^ (m' - 1))) ^ K * (w : ZMod (3 ^ (m' - 1))) := by
              have hlhs : (2 : ZMod (3 ^ (m' - 1))) ^ K * ((2 : ZMod (3 ^ (m' - 1))) * yFreqQ 3 (m' - 1) ξ₁) =
                  (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreqQ 3 (m' - 1) ξ₁ := by rw [heq, pow_succ']; ring
              rw [hlhs, hy₁, hw]; push_cast; rfl
            have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) ^ K * z) h1
            have hc : invTwo (3 ^ (m' - 1)) ^ K * (2 : ZMod (3 ^ (m' - 1))) ^ K = 1 := by
              rw [mul_comm, pow_two_mul_pow_invTwo_qpow odd_three_w260]
            simpa [← mul_assoc, hc] using h2
          have hw_small : 4 * w.natAbs < 3 ^ (m' - 1) := by
            have hmul : u.natAbs = 2 ^ K * w.natAbs := by
              have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
            have hwle : w.natAbs ≤ u.natAbs := by
              calc w.natAbs = 1 * w.natAbs := (one_mul _).symm
                _ ≤ 2 ^ K * w.natAbs := Nat.mul_le_mul_right _ (Nat.one_le_pow K 2 (by decide))
                _ = u.natAbs := hmul.symm
            nlinarith
          have hfar₁ : isFarQ 3 (m' - 1) ξ₁ := by
            unfold isFarQ
            have hqodd : 3 ^ (m' - 1) % 2 = 1 := Nat.odd_iff.mp odd_three_w260.pow
            set v : ℕ := w.natAbs
            rcases le_or_gt 0 w with hpos | hneg
            · have hpos_eq : w = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              set t : ℕ := (3 ^ (m' - 1) + v) / 2
              have ht_lt : t < 3 ^ (m' - 1) := by omega
              have h2t : 2 * t = 3 ^ (m' - 1) + v := by omega
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = t := by
                have heq_z : yFreqQ 3 (m' - 1) ξ₁ = (t : ZMod (3 ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (3 ^ (m' - 1))) * (t : ZMod (3 ^ (m' - 1))) = (w : ZMod (3 ^ (m' - 1))) := by
                    have : ((2 * t : ℕ) : ZMod (3 ^ (m' - 1))) = (v : ZMod (3 ^ (m' - 1))) := by
                      rw [h2t]; push_cast
                      have hq0 : ((3 : ZMod (3 ^ (m' - 1))) ^ (m' - 1)) = 0 := by
                        exact_mod_cast ZMod.natCast_self (3 ^ (m' - 1))
                      rw [hq0, zero_add]
                    push_cast at this; rwa [hpos_eq, Int.cast_natCast]
                  have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) * z) (hy₁_w.trans h1.symm)
                  have hc : invTwo (3 ^ (m' - 1)) * 2 = 1 := by rw [mul_comm, two_mul_invTwo_qpow odd_three_w260]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]; omega
            · have hneg_eq : w = -(v : ℤ) := by dsimp only [v]; omega
              set t : ℕ := (3 ^ (m' - 1) - v) / 2
              have ht_lt : t < 3 ^ (m' - 1) := by omega
              have h2t : 2 * t + v = 3 ^ (m' - 1) := by omega
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = t := by
                have heq_z : yFreqQ 3 (m' - 1) ξ₁ = (t : ZMod (3 ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (3 ^ (m' - 1))) * (t : ZMod (3 ^ (m' - 1))) = (w : ZMod (3 ^ (m' - 1))) := by
                    have : ((2 * t + v : ℕ) : ZMod (3 ^ (m' - 1))) = 0 := by rw [h2t, ZMod.natCast_self]
                    push_cast at this; rw [hneg_eq, Int.cast_neg, Int.cast_natCast]
                    exact eq_of_sub_eq_zero (by linear_combination this)
                  have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) * z) (hy₁_w.trans h1.symm)
                  have hc : invTwo (3 ^ (m' - 1)) * 2 = 1 := by rw [mul_comm, two_mul_invTwo_qpow odd_three_w260]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]; omega
          exact G_two_step_far_le_sub_from hG (by omega) hξ₁ hfar₁
            (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_right heq]
          exact hB (m' - 1) (by omega) (by omega) ξ₁ hξ₁
    have hg_le : ∀ a : ℕ, 0 ≤ g a ∧ g a ≤ B := fun a => by
      dsimp only [g]; split_ifs
      · exact ⟨mul_nonneg (by linarith) hB0, mul_le_of_le_one_left hB0 (by linarith)⟩
      · exact ⟨mul_nonneg (by linarith) hB0, mul_le_of_le_one_left hB0 (by linarith)⟩
      · exact ⟨hB0, le_rfl⟩
    have hs := summable_geomBiased half_pos_w260 half_lt_one_w260
    have hsumm_lhs : Summable (fun a : ℕ => geomBiased (1 / 2) a * G (m' - 1) (shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.le_one _ _)) hs
    have hsumm_rhs : Summable (fun a : ℕ => geomBiased (1 / 2) a * g a) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hg_le a).1)
        (fun a => mul_le_mul_of_nonneg_left (hg_le a).2 (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a))
        (hs.mul_right B)
    have hsum_g : ∑' a : ℕ, geomBiased (1 / 2) a * g a = (1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)) * B := by
      have hrew : (fun a : ℕ => geomBiased (1 / 2) a * g a) =
          fun a => geomBiased (1 / 2) a * B -
            ((if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) +
             (if a = K then geomBiased (1 / 2) a * (ηQ 3 (1 / 2) * B) else 0)) := by
        ext a; dsimp only [g]
        by_cases h1 : a < K
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega : a ≠ K)]; ring
        · by_cases h2 : a = K
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
      have hs1 : Summable (fun a : ℕ => if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range K) (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha))
      have hs2 : Summable (fun a : ℕ => if a = K then geomBiased (1 / 2) a * (ηQ 3 (1 / 2) * B) else 0) :=
        summable_of_ne_finset_zero (s := {K}) (fun a ha => ite_eq_right (by simpa using ha))
      rw [hrew, (hs.mul_right B).tsum_sub (hs1.add hs2), hs1.tsum_add hs2,
        tsum_mul_right, tsum_geomBiased half_pos_w260 half_lt_one_w260, one_mul,
        tsum_eq_sum (s := Finset.range K) (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha)),
        tsum_eq_sum (s := {K}) (fun a ha => ite_eq_right (by simpa using ha))]
      have hrange : ∑ a ∈ Finset.range K, (if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) =
          (1 - (1 - 1 / 2 : ℝ) ^ K) * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) := by
        have hcongr : ∑ a ∈ Finset.range K, (if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) =
            (∑ a ∈ Finset.range K, geomBiased (1 / 2) a) * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_range.mp ha)]
        rw [hcongr]
        have hgeom : ∑ a ∈ Finset.range K, geomBiased (1 / 2) a = 1 - (1 - 1 / 2 : ℝ) ^ K := by
          have hpull : ∑ a ∈ Finset.range K, geomBiased (1 / 2) a = (1 / 2 : ℝ) * ∑ a ∈ Finset.range K, (1 - 1 / 2 : ℝ) ^ a := by
            rw [Finset.mul_sum]; rfl
          rw [hpull, geom_sum_eq (by norm_num : (1 - 1 / 2 : ℝ) ≠ 1)]; ring
        rw [hgeom]
      rw [hrange]; simp only [Finset.sum_singleton, ↓reduceIte]; unfold geomBiased; ring
    exact hstep1.trans ((Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hbranch a)
      (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a)) hsumm_lhs hsumm_rhs).trans hsum_g.le)

private lemma G_k_step_le_from {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) :
    ∀ k : ℕ, ∀ n : ℕ, t₀ + k ≤ n → ∀ ξ : ZMod (3 ^ n),
      G n ξ ≤ ∑' u : Fin k → ℕ, wordWeightB (1 / 2) u *
        G (n - k) (shiftFreqQ 3 (n - k) (by omega) ξ (wordSumN u)) := by
  intro k
  induction k with
  | zero =>
    intro n _ ξ
    rw [tsum_fintype]; simp only [Finset.univ_unique, Finset.sum_singleton, wordWeightB, wordSumN,
      Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, one_mul]
    rw [G_shiftFreqQ_congr_w260 (G := G) (by omega : n - 0 = n) _ le_rfl ξ 0 0 rfl, shiftFreqQ_zero]
  | succ k ih =>
    intro n hkn ξ
    obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    have h1 := hG.step1 n₁ (by omega) ξ
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    have hsumm_u : Summable (fun u : Fin (k + 1) → ℕ => wordWeightB (1 / 2) u *
        G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN u))) :=
      Summable.of_nonneg_of_le
        (fun u => mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u) (hG.nonneg _ _))
        (fun u => mul_le_of_le_one_right (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u) (hG.le_one _ _))
        (summable_wordWeightB half_pos_w260 half_lt_one_w260 (k + 1))
    have hsumm_e : Summable (fun c : ℕ × (Fin k → ℕ) => wordWeightB (1 / 2) (e c) *
        G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e c)))) :=
      (e.summable_iff (f := fun u : Fin (k + 1) → ℕ => wordWeightB (1 / 2) u *
        G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN u)))).mpr hsumm_u
    rw [← e.tsum_eq, hsumm_e.tsum_prod]
    refine h1.trans (Summable.tsum_le_tsum (fun a => ?_)
      (Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a) (hG.le_one _ _))
        (summable_geomBiased half_pos_w260 half_lt_one_w260))
      (Summable.of_nonneg_of_le
        (fun a => tsum_nonneg fun w => mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 _) (hG.nonneg _ _))
        (fun a => by
          calc ∑' w : Fin k → ℕ, wordWeightB (1 / 2) (e (a, w)) * _
              ≤ ∑' w : Fin k → ℕ, geomBiased (1 / 2) a * wordWeightB (1 / 2) w :=
                Summable.tsum_le_tsum (fun w => by
                  rw [show wordWeightB (1 / 2) (e (a, w)) = geomBiased (1 / 2) a * wordWeightB (1 / 2) w from wordWeightB_cons _ a w]
                  exact mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a)
                    (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 w)) (hG.le_one _ _))
                  (hsumm_e.prod_factor a) ((summable_wordWeightB half_pos_w260 half_lt_one_w260 k).mul_left _)
            _ = geomBiased (1 / 2) a := by rw [tsum_mul_left, tsum_wordWeightB half_pos_w260 half_lt_one_w260 k, mul_one])
        (summable_geomBiased half_pos_w260 half_lt_one_w260)))
    have hih := ih n₁ (by omega) (shiftFreqQ 3 n₁ (Nat.le_succ n₁) ξ (a + 1))
    calc geomBiased (1 / 2) a * G n₁ (shiftFreqQ 3 n₁ (Nat.le_succ n₁) ξ (a + 1))
        ≤ geomBiased (1 / 2) a * ∑' w : Fin k → ℕ, wordWeightB (1 / 2) w *
            G (n₁ - k) (shiftFreqQ 3 (n₁ - k) (by omega) (shiftFreqQ 3 n₁ (Nat.le_succ n₁) ξ (a + 1)) (wordSumN w)) :=
          mul_le_mul_of_nonneg_left hih (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a)
      _ = ∑' w : Fin k → ℕ, wordWeightB (1 / 2) (e (a, w)) *
            G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e (a, w)))) := by
          rw [← tsum_mul_left]; refine tsum_congr fun w => ?_
          change geomBiased (1 / 2) a * (wordWeightB (1 / 2) w * _) =
            wordWeightB (1 / 2) (Fin.cons a w) * G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (Fin.cons a w)))
          rw [wordWeightB_cons, wordSumN_cons, shiftFreqQ_comp odd_three_w260, mul_assoc]
          congr 2; exact G_shiftFreqQ_congr_w260 (by omega) _ _ ξ _ _ (by omega)

private lemma G_four_step_le_from {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) {n : ℕ} (hn : max 1 t₀ + 4 ≤ n) (ξ : ZMod (3 ^ n)) :
    G n ξ ≤ ∑' u : Fin 4 → ℕ, wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) *
      G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h2 := hG.step2 m (by omega) ξ
  let e : (ℕ × ℕ) × (Fin 2 → ℕ) ≃ (Fin 4 → ℕ) :=
    { toFun := fun ⟨⟨a, b⟩, w⟩ => Fin.cons a (Fin.cons b w)
      invFun := fun u => ((u 0, u 1), fun i => u i.succ.succ)
      left_inv := fun ⟨⟨a, b⟩, w⟩ => Prod.ext (Prod.ext rfl rfl) (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hsumm_u : Summable (fun u : Fin 4 → ℕ => wordWeightB (1 / 2) u * twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u))) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u)
        (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun u => by
        have h1 : twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
            G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u)) ≤ 1 :=
          (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
        calc _ = wordWeightB (1 / 2) u * (twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
              G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u))) := by ring
          _ ≤ wordWeightB (1 / 2) u := mul_le_of_le_one_right (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u) h1)
      (summable_wordWeightB half_pos_w260 half_lt_one_w260 4)
  have hsumm_e : Summable (fun c : (ℕ × ℕ) × (Fin 2 → ℕ) => wordWeightB (1 / 2) (e c) *
      twoStepWeightQ 3 (m + 2) ξ (e c 0) (e c 1) *
      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e c)))) :=
    (e.summable_iff (f := fun u : Fin 4 → ℕ => wordWeightB (1 / 2) u *
      twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u)))).mpr hsumm_u
  rw [← e.tsum_eq, hsumm_e.tsum_prod]
  have hs := summable_geomBiased half_pos_w260 half_lt_one_w260
  have hs2 := Summable.mul_of_nonneg hs hs (geomBiased_nonneg half_pos_w260 half_lt_one_w260)
    (geomBiased_nonneg half_pos_w260 half_lt_one_w260)
  refine h2.trans (Summable.tsum_le_tsum (fun p => ?_)
    (Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
        (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun p => by
        have h1 : twoStepWeightQ 3 (m + 2) ξ p.1 p.2 *
            G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2)) ≤ 1 :=
          (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
        calc _ = (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) *
              (twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) := by ring
          _ ≤ geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 :=
              mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
                (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) h1) hs2)
    (Summable.of_nonneg_of_le
      (fun p => tsum_nonneg fun w => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 _)
        (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun p => by
        calc ∑' w : Fin 2 → ℕ, wordWeightB (1 / 2) (e (p, w)) * twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
              G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w))))
            ≤ ∑' w : Fin 2 → ℕ, (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) * wordWeightB (1 / 2) w :=
              Summable.tsum_le_tsum (fun w => by
                have hw : wordWeightB (1 / 2) (e (p, w)) =
                    geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * wordWeightB (1 / 2) w := by
                  change wordWeightB (1 / 2) (Fin.cons p.1 (Fin.cons p.2 w)) = _
                  rw [wordWeightB_cons, wordWeightB_cons, mul_assoc]
                have h1 : twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
                    G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w)))) ≤ 1 :=
                  (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
                calc _ = wordWeightB (1 / 2) (e (p, w)) * (twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
                      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w))))) := by ring
                  _ ≤ wordWeightB (1 / 2) (e (p, w)) := mul_le_of_le_one_right (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 _) h1
                  _ = _ := hw)
                (hsumm_e.prod_factor p) ((summable_wordWeightB half_pos_w260 half_lt_one_w260 2).mul_left _)
          _ = geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 := by
              rw [tsum_mul_left, tsum_wordWeightB half_pos_w260 half_lt_one_w260 2, mul_one]) hs2))
  have hk := G_k_step_le_from hG 2 m (by omega) (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))
  calc geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * twoStepWeightQ 3 (m + 2) ξ p.1 p.2 *
        G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))
      ≤ (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * twoStepWeightQ 3 (m + 2) ξ p.1 p.2) *
        ∑' w : Fin 2 → ℕ, wordWeightB (1 / 2) w *
          G (m - 2) (shiftFreqQ 3 (m - 2) (by omega) (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2)) (wordSumN w)) :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
          (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _))
    _ = ∑' w : Fin 2 → ℕ, wordWeightB (1 / 2) (e (p, w)) * twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
          G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w)))) := by
        rw [← tsum_mul_left]; refine tsum_congr fun w => ?_
        have hw : wordWeightB (1 / 2) (e (p, w)) =
            geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * wordWeightB (1 / 2) w := by
          change wordWeightB (1 / 2) (Fin.cons p.1 (Fin.cons p.2 w)) = _
          rw [wordWeightB_cons, wordWeightB_cons, mul_assoc]
        have hs' : wordSumN (e (p, w)) = (p.1 + p.2 + 2) + wordSumN w := by
          change wordSumN (Fin.cons p.1 (Fin.cons p.2 w)) = _
          rw [wordSumN_cons, wordSumN_cons]; omega
        rw [hw, shiftFreqQ_comp odd_three_w260]
        have he0 : e (p, w) 0 = p.1 := rfl
        have he1 : e (p, w) 1 = p.2 := rfl
        rw [he0, he1, G_shiftFreqQ_congr_w260 (G := G) (by omega : m - 2 = m + 2 - 4) (by omega) (by omega) ξ _ _ hs'.symm]; ring

private lemma G_blocks_le_from {t₀ : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG : IsSyr3FKFrom t₀ G) :
    ∀ L : ℕ, ∀ n m_bot : ℕ, max 1 t₀ ≤ m_bot → m_bot + 4 * L ≤ n →
      ∀ ξ : ZMod (3 ^ n), ¬ 3 ∣ ξ.val →
      G n ξ ≤ ∑' v : Fin L → (Fin 4 → ℕ),
        blockWeightB (1 / 2) v *
          (∏ i : Fin L, twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          M_G_from G m_bot := by
  intro L
  induction L with
  | zero =>
    intro n m_bot hbot hle ξ hξ
    rw [tsum_fintype]; simp only [Finset.univ_unique, Finset.sum_singleton, blockWeightB,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul]
    exact (G_le_M_G_from (by omega) hξ).trans (M_G_from_antitone hG (by omega) (by omega))
  | succ L ih =>
    intro n m_bot hbot hle ξ hξ
    have h4 := G_four_step_le_from hG (by omega : max 1 t₀ + 4 ≤ n) ξ
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    have hsumm_v : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeightB (1 / 2) v *
          (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          M_G_from G m_bot) :=
      Summable.of_nonneg_of_le
        (fun v => mul_nonneg (mul_nonneg (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 v)
          (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_from_nonneg hG m_bot))
        (fun v => mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 v)
            (prod_le_one_of_nonneg_w260 _ _ (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)
              (fun i _ => twoStepWeightQ_le_one (by omega) _ _ _ _))) (M_G_from_nonneg hG m_bot))
        ((summable_blockWeightB half_pos_w260 half_lt_one_w260 (L + 1)).mul_right _)
    have hsumm_e : Summable (fun c : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeightB (1 / 2) (e c) *
          (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e c) i)) (e c i 0) (e c i 1)) *
          M_G_from G m_bot) :=
      (e.summable_iff (f := fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeightB (1 / 2) v *
          (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          M_G_from G m_bot)).mpr hsumm_v
    rw [← e.tsum_eq, hsumm_e.tsum_prod]
    have hstep_u : ∀ u : Fin 4 → ℕ,
        wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) *
          G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) ≤
        ∑' v : Fin L → (Fin 4 → ℕ),
          blockWeightB (1 / 2) (e (u, v)) *
            (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
              (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
              (e (u, v) i 0) (e (u, v) i 1)) * M_G_from G m_bot := by
      intro u
      have hih := ih (n - 4) m_bot hbot (by omega) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u))
        (shiftFreqQ_not_dvd_q odd_three_w260 (by omega) (by omega) hξ _)
      calc wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) *
            G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u))
          ≤ wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) * _ :=
            mul_le_mul_of_nonneg_left hih (mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u)
              (twoStepWeightQ_nonneg (by omega) _ _ _ _))
        _ = ∑' v : Fin L → (Fin 4 → ℕ), _ := by
            rw [← tsum_mul_left]; refine tsum_congr fun v => ?_
            let wv : Fin (L + 1) → (Fin 4 → ℕ) := Fin.cons (α := fun _ => Fin 4 → ℕ) u v
            change (wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1)) * _ =
              blockWeightB (1 / 2) wv *
                (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
                  (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN wv i))
                  (wv i 0) (wv i 1)) * M_G_from G m_bot
            rw [show blockWeightB (1 / 2) wv = wordWeightB (1 / 2) u * blockWeightB (1 / 2) v from blockWeightB_cons _ u v,
              Fin.prod_univ_succ]
            simp only [wv, Fin.val_zero, blockPrefixSumN_cons_zero, Fin.cons_zero, Fin.cons_succ]
            have h0 : twoStepWeightQ 3 (n - 4 * 0) (shiftFreqQ 3 (n - 4 * 0) (by omega) ξ 0) (u 0) (u 1) =
                twoStepWeightQ 3 n ξ (u 0) (u 1) := by
              have hcongr0 : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n),
                  twoStepWeightQ 3 k₁ (shiftFreqQ 3 k₁ h₁ ξ 0) (u 0) (u 1) =
                  twoStepWeightQ 3 k₂ (shiftFreqQ 3 k₂ h₂ ξ 0) (u 0) (u 1) := by
                intro k₁ k₂ hk _ _; subst hk; rfl
              rw [hcongr0 (by omega : n - 4 * 0 = n) (by omega) le_rfl, shiftFreqQ_zero]
            have hprod_eq : ∏ i : Fin L, twoStepWeightQ 3 (n - 4 - 4 * i.val)
                  (shiftFreqQ 3 (n - 4 - 4 * i.val) (by omega)
                    (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) (blockPrefixSumN v i)) (v i 0) (v i 1) =
                ∏ i : Fin L, twoStepWeightQ 3 (n - 4 * i.succ.val)
                  (shiftFreqQ 3 (n - 4 * i.succ.val) (by omega) ξ
                    (blockPrefixSumN (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) i.succ)) (v i 0) (v i 1) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [shiftFreqQ_comp odd_three_w260, blockPrefixSumN_cons_succ]
              have hsub : n - 4 - 4 * i.val = n - 4 * i.succ.val := by simp [Fin.val_succ]; omega
              have hcongr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (e : ℕ) (a b : ℕ),
                  twoStepWeightQ 3 k₁ (shiftFreqQ 3 k₁ h₁ ξ e) a b =
                  twoStepWeightQ 3 k₂ (shiftFreqQ 3 k₂ h₂ ξ e) a b := by
                intro k₁ k₂ hk _ _ _ _ _; subst hk; rfl
              exact hcongr hsub (by omega) (by omega) _ _ _
            rw [h0, hprod_eq]; ring
    exact h4.trans (Summable.tsum_le_tsum hstep_u
      (Summable.of_nonneg_of_le
        (fun u => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u)
          (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
        (fun u => by
          have h1 : twoStepWeightQ 3 n ξ (u 0) (u 1) *
              G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) ≤ 1 :=
            (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
          calc _ = wordWeightB (1 / 2) u * (twoStepWeightQ 3 n ξ (u 0) (u 1) *
                G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u))) := by ring
            _ ≤ wordWeightB (1 / 2) u := mul_le_of_le_one_right (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u) h1)
        (summable_wordWeightB half_pos_w260 half_lt_one_w260 4))
      (Summable.of_nonneg_of_le
        (fun u => tsum_nonneg fun v => mul_nonneg (mul_nonneg (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 _)
          (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_from_nonneg hG m_bot))
        (fun u => by
          calc ∑' v : Fin L → (Fin 4 → ℕ), blockWeightB (1 / 2) (e (u, v)) * _ * M_G_from G m_bot
              ≤ ∑' v : Fin L → (Fin 4 → ℕ), (wordWeightB (1 / 2) u * M_G_from G m_bot) * blockWeightB (1 / 2) v :=
                Summable.tsum_le_tsum (fun v => by
                  have hw : blockWeightB (1 / 2) (e (u, v)) = wordWeightB (1 / 2) u * blockWeightB (1 / 2) v := blockWeightB_cons _ u v
                  have hp : (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
                      (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
                      (e (u, v) i 0) (e (u, v) i 1)) ≤ 1 :=
                    prod_le_one_of_nonneg_w260 Finset.univ
                      (fun i : Fin (L + 1) => twoStepWeightQ 3 (n - 4 * i.val)
                        (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
                        (e (u, v) i 0) (e (u, v) i 1))
                      (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)
                      (fun i _ => twoStepWeightQ_le_one (by omega) _ _ _ _)
                  calc blockWeightB (1 / 2) (e (u, v)) * _ * M_G_from G m_bot
                      ≤ blockWeightB (1 / 2) (e (u, v)) * M_G_from G m_bot :=
                        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 _) hp)
                          (M_G_from_nonneg hG m_bot)
                    _ = (wordWeightB (1 / 2) u * M_G_from G m_bot) * blockWeightB (1 / 2) v := by rw [hw]; ring)
                  (hsumm_e.prod_factor u) ((summable_blockWeightB half_pos_w260 half_lt_one_w260 L).mul_left _)
            _ = wordWeightB (1 / 2) u * M_G_from G m_bot := by rw [tsum_mul_left, tsum_blockWeightB half_pos_w260 half_lt_one_w260, mul_one])
        ((summable_wordWeightB half_pos_w260 half_lt_one_w260 4).mul_right (M_G_from G m_bot))))

set_option maxHeartbeats 2000000 in
/-- Uniform threshold-guarded single-block contraction for EVERY `IsSyr3FKFrom t₀` family `G`
    whenever `D * t₀ ≤ m` (all constants `D, B_min, C₁, c_star` are 100% independent of `t₀` and `G`!). -/
private theorem G_block_contraction_from :
    ∃ (D B_min : ℕ) (C₁ c_star : ℝ), 10 ≤ D ∧ 0 < C₁ ∧ 0 < c_star ∧
      ∀ (t₀ : ℕ) (G : (m : ℕ) → ZMod (3 ^ m) → ℝ), IsSyr3FKFrom t₀ G →
        ∀ m : ℕ, B_min ≤ Nat.log 2 m → D * t₀ ≤ m →
          M_G_from G m ≤ C₁ * Real.exp (-c_star * Real.log (m : ℝ)) * M_G_from G (m / D) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hqpos : (0 : ℝ) < (3 : ℝ) := by norm_num
  have hv0 : 3 ≤ v0 3 := v0_ge_three odd_three_w260 (by omega)
  have hη0 := ηQ_pos (by omega : 3 ≤ 3) half_pos_w260 half_lt_one_w260
  have hηhalf := ηQ_lt_half (by omega : 3 ≤ 3) half_pos_w260 half_lt_one_w260
  set W0 : ℕ := 2 * (v0 3 + 4)
  set β : ℝ := ((1 / 2 : ℝ) + Real.log 2 / Real.log (3 : ℝ)) / 2
  have hρ_lt_log : (1 / 2 : ℝ) < Real.log 2 / Real.log (3 : ℝ) := (lt_div_iff₀ hlogq).mpr half_sup_three_w260
  have hρβ : (1 / 2 : ℝ) < β := by dsimp only [β]; linarith
  have hβ_lt_log : β < Real.log 2 / Real.log (3 : ℝ) := by dsimp only [β]; linarith
  have hlog2_lt_logq : Real.log 2 < Real.log (3 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have hβ1 : β < 1 := by have : Real.log 2 / Real.log (3 : ℝ) < 1 := (div_lt_one hlogq).mpr hlog2_lt_logq; linarith
  set α_gap : ℝ := Real.log 2 - β * Real.log (3 : ℝ)
  have hα_pos : 0 < α_gap := by dsimp only [α_gap]; have := (lt_div_iff₀ hlogq).mp hβ_lt_log; linarith
  obtain ⟨r_tail, hr_tail0, hr_tail1, htail_bound⟩ := biased_binom_upper_tail half_pos_w260 hρβ hβ1
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (4 * Real.log 2 / α_gap)
  set D : ℕ := max 10 D₀
  have hD10 : 10 ≤ D := le_max_left _ _
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_gap : (4 : ℝ) / (D : ℝ) ≤ α_gap / Real.log 2 := by
    have hDgt : 4 * Real.log 2 / α_gap < (D : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast le_max_right 10 D₀)
    rw [div_le_div_iff₀ hDpos hlog2]; have := (div_lt_iff₀ hα_pos).mp hDgt; linarith
  have hbase_t : 0 < (2 - (1 / 2 : ℝ)) / 2 ∧ (2 - (1 / 2 : ℝ)) / 2 < 1 := by norm_num
  obtain ⟨B₀, hB₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hbase_t.2
  set B_sum : ℕ := max 4 B₀
  have hBsum4 : 4 ≤ B_sum := le_max_left _ _
  have hBsum_pow : ((2 - (1 / 2 : ℝ)) / 2) ^ B_sum * 2 ≤ 1 / 2 := by
    have h1 : ((2 - (1 / 2 : ℝ)) / 2) ^ B_sum ≤ ((2 - (1 / 2 : ℝ)) / 2) ^ B₀ :=
      pow_le_pow_of_le_one hbase_t.1.le hbase_t.2.le (le_max_right 4 B₀)
    linarith
  set C_L : ℕ := 16 * B_sum + 10
  have hCL_pos : 1 ≤ C_L := by dsimp only [C_L]; omega
  set q_act : ℝ := 1 - 3 / 4 * ηQ 3 (1 / 2)
  set r_sub1 : ℝ := 1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)
  set r_base : ℝ := max (max r_sub1 q_act) (1 / 2)
  have hr_base_ge_half : (1 / 2 : ℝ) ≤ r_base := le_max_right _ _
  have hr_base_pos : 0 < r_base := by linarith
  have hr_base_lt1 : r_base < 1 := by
    dsimp only [r_base, r_sub1, q_act]; rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨by nlinarith, by linarith⟩, by norm_num⟩
  have hqact_le : q_act ≤ r_base := (le_max_right _ _).trans (le_max_left _ _)
  have hrsub1_le : r_sub1 ≤ r_base := (le_max_left _ _).trans (le_max_left _ _)
  have h1subη_le : 1 - ηQ 3 (1 / 2) ≤ r_base := (by dsimp only [r_sub1]; linarith : 1 - ηQ 3 (1 / 2) ≤ r_sub1).trans hrsub1_le
  obtain ⟨N_tail, hN_tail⟩ := exists_pow_lt_of_lt_one hr_base_pos hr_tail1
  obtain ⟨N_err1, hN_err1⟩ := exists_nat_gt ((5 * Real.log (3 : ℝ) + Real.log 4) / α_gap)
  obtain ⟨N_err2, hN_err2⟩ := exists_nat_gt (1 / (8 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
  set L_min : ℕ := max (max 20 (1 + W0)) (max (2 * N_tail + 2) (max (2 * N_err1 + 2) (2 * N_err2 + 2)))
  have hLmin_20 : 20 ≤ L_min := (le_max_left _ _).trans (le_max_left _ _)
  have hLmin_W0 : 1 + W0 ≤ L_min := (le_max_right _ _).trans (le_max_left _ _)
  set c_star : ℝ := -Real.log r_base / ((5 * (C_L : ℝ)) * Real.log 2)
  have hlogr_neg : Real.log r_base < 0 := Real.log_neg hr_base_pos hr_base_lt1
  have hc_pos : 0 < c_star := div_pos (by linarith) (by positivity)
  set C₁ : ℝ := 5 * r_base⁻¹ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  set B_min : ℕ := max 1000 (max (4 * C_L * L_min + 20) (8 * (D + W0 + 3 + 100)))
  refine ⟨D, B_min, C₁, c_star, hD10, hC₁_pos, hc_pos, fun t₀ G hG m hm ht₀ => ?_⟩
  have hbot_t₀ : t₀ ≤ m / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact ht₀)
  have hsubcase2 : ∀ {m' : ℕ},
      (2 * D ≤ m) → (m - m / (2 * D) ≤ m') → (m' ≤ m) →
      ∀ {ξ : ZMod (3 ^ m')}, ¬ 3 ∣ ξ.val →
      ∀ {u : ℤ}, u ≠ 0 → 4 * 3 * u.natAbs < 3 ^ m' → (u : ZMod (3 ^ m')) = yFreqQ 3 m' ξ →
      ∀ {K : ℕ}, u.natAbs.factorization 2 = K →
      (L_min ≤ Nat.log 2 K / C_L) →
      (1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ m / D) →
      G m' ξ ≤ 4 * r_base ^ (Nat.log 2 K / C_L) * M_G_from G (m / D) := by
    intro m' hm_2D hm'_lo hm'_hi ξ hξ u hu0 hu4q huy K huK hL_ge hL_small
    set m_bot : ℕ := m / D
    have hbot1 : max 1 t₀ ≤ m_bot := by
      have h1 : 1 ≤ m_bot := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      exact max_le h1 hbot_t₀
    set L : ℕ := Nat.log 2 K / C_L
    have hL_ge20 : 20 ≤ L := hLmin_20.trans hL_ge
    have hL_W0 : 1 + W0 ≤ L := hLmin_W0.trans hL_ge
    have hK_pos : 0 < K := by
      by_contra h0; have : K = 0 := by omega
      subst this; simp [L] at hL_ge20
    have h2powL_le_K : 2 ^ (C_L * L) ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (Nat.log 2 K) C_L)).trans (Nat.pow_log_le_self 2 (by omega))
    have h2L_le_K : 2 ^ L ≤ K := (Nat.pow_le_pow_right (by decide) (by nlinarith : L ≤ C_L * L)).trans h2powL_le_K
    have hpow2_dvd : 2 ^ K ∣ u.natAbs := by rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
    obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr hpow2_dvd
    have hmul_abs : u.natAbs = 2 ^ K * w.natAbs := by
      have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
    have hw_odd : w.natAbs % 2 = 1 := by
      have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
      have hnot2 : ¬ 2 ∣ w.natAbs := by
        intro h2w
        have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
          obtain ⟨t, ht⟩ := h2w; refine ⟨t, ?_⟩; rw [hmul_abs, ht, pow_succ]; ring
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1; omega
      omega
    have h2K_lt_qm' : 2 ^ K < 3 ^ m' := by
      have hw_pos : 1 ≤ w.natAbs := by omega
      have h2le : 2 ^ K ≤ u.natAbs := by rw [hmul_abs]; exact Nat.le_mul_of_pos_right _ hw_pos
      omega
    have hK_log_lt : (K : ℝ) * Real.log 2 < (m' : ℝ) * Real.log (3 : ℝ) := by
      have h1 : ((2 : ℝ) ^ K) < ((3 : ℝ) ^ m') := by exact_mod_cast h2K_lt_qm'
      have h2 := Real.log_lt_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow] at h2
    have hm_bot_lt : m_bot + 1 ≤ m' := by
      have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
      have hdiv2 : 10 * (m / D) ≤ m :=
        (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
      have h2m : 2 ≤ m / D := by
        have h1 := Nat.div_le_div_right (c := D) hm_2D
        rw [Nat.mul_div_cancel _ (by omega)] at h1; exact h1
      dsimp only [m_bot]; omega
    have hcoin := G_coin_flip_crossing_binomial_from hG hbot1 hm_bot_lt hξ K
    let Sgood := (Finset.range (K + 1)).filter (fun j : ℕ => (j : ℝ) ≤ β * (K : ℝ))
    let Sbad := (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ))
    have hsplit_j : ∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop_from G m' m_bot j K ξ =
        (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop_from G m' m_bot j K ξ) +
        (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop_from G m' m_bot j K ξ) := by
      have hdisj : Disjoint Sgood Sbad := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
      have hunion : Sgood ∪ Sbad = Finset.range (K + 1) := by
        ext j; simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (j : ℝ) (β * (K : ℝ)) with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hbad_j : ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
          G_stop_from G m' m_bot j K ξ ≤ r_tail ^ K * M_G_from G m_bot := by
      calc _ ≤ ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * M_G_from G m_bot :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (G_stop_from_le_M_G hG hbot1 j K hξ) (by positivity)
        _ = (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j)) * M_G_from G m_bot :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ r_tail ^ K * M_G_from G m_bot := mul_le_mul_of_nonneg_right (htail_bound K) (M_G_from_nonneg hG m_bot)
    set n_post : ℕ := 1 + W0 + 4 * L
    set E_cap : ℕ := B_sum * n_post
    set M : ℕ := 2 ^ (E_cap - v0 3 + 1)
    have : NeZero M := ⟨by dsimp only [M]; positivity⟩
    have hEcap_ge : v0 3 + 6 ≤ E_cap := by dsimp only [E_cap, n_post, W0]; nlinarith
    have hM_ge2 : 2 ≤ M := (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hj_depth : ∀ j ∈ Sgood, m_bot + n_post ≤ m' - j := by
      intro j hj
      have hjβ : (j : ℝ) ≤ β * (K : ℝ) := (Finset.mem_filter.mp hj).2
      have hj_real : (j : ℝ) ≤ (1 - 4 / (D : ℝ)) * (m' : ℝ) := by
        have h1 : β * (K : ℝ) * Real.log 2 ≤ β * ((m' : ℝ) * Real.log (3 : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK_log_lt.le (by linarith)
        have h2 : (j : ℝ) * Real.log 2 ≤ (β * Real.log (3 : ℝ)) * (m' : ℝ) := by
          calc (j : ℝ) * Real.log 2 ≤ (β * (K : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hjβ hlog2.le
            _ ≤ β * ((m' : ℝ) * Real.log (3 : ℝ)) := h1
            _ = (β * Real.log (3 : ℝ)) * (m' : ℝ) := by ring
        have h3 : β * Real.log (3 : ℝ) ≤ (1 - 4 / (D : ℝ)) * Real.log 2 := by
          have := (div_le_div_iff₀ hDpos hlog2).mp hD_gap
          have h4le : 4 * Real.log 2 / (D : ℝ) ≤ α_gap := (div_le_iff₀ hDpos).mpr (by linarith)
          have h4D : (4 / (D : ℝ)) * Real.log 2 = 4 * Real.log 2 / (D : ℝ) := by ring
          dsimp only [α_gap] at h4le; linarith
        exact le_of_mul_le_mul_right (h2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m'])) hlog2
      have hm'_real : ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) ≤ (m' : ℝ) := by
        have hdiv : ((m / (2 * D) : ℕ) : ℝ) ≤ (m : ℝ) / (2 * (D : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self m (2 * D)
        have hr : (m : ℝ) ≤ (m' : ℝ) + ((m / (2 * D) : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m' + m / (2 * D))
        linarith
      have hdiff_real : (2 : ℝ) * (m : ℝ) / (D : ℝ) ≤ (m' : ℝ) - (j : ℝ) := by
        have h1 : (4 / (D : ℝ)) * (m' : ℝ) ≤ (m' : ℝ) - (j : ℝ) := by linarith
        have h2 : (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) ≤ (4 / (D : ℝ)) * (m' : ℝ) :=
          mul_le_mul_of_nonneg_left hm'_real (by positivity)
        have h3 : (2 : ℝ) * (m : ℝ) / (D : ℝ) ≤ (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) := by
          have hDge10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
          have heq : (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) - 2 * (m : ℝ) / (D : ℝ) =
              2 * (m : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) ^ 2) := by field_simp [hDpos.ne']; ring
          have hpos_num : 0 ≤ 2 * (m : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) ^ 2) :=
            div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
          linarith
        linarith
      have hmbot_real : ((m_bot : ℕ) : ℝ) ≤ (m : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hDpos]; exact_mod_cast Nat.div_mul_le_self m D
      have hnpost_real : ((n_post : ℕ) : ℝ) ≤ (m : ℝ) / (D : ℝ) :=
        le_trans (by exact_mod_cast hL_small : (n_post : ℝ) ≤ (m_bot : ℝ)) hmbot_real
      have htot_real : ((m_bot + n_post + j : ℕ) : ℝ) ≤ (m' : ℝ) := by
        have h2m : (2 : ℝ) * (m : ℝ) / (D : ℝ) = (m : ℝ) / (D : ℝ) + (m : ℝ) / (D : ℝ) := by ring
        push_cast; linarith only [hdiff_real, h2m, hmbot_real, hnpost_real]
      have htot_nat : m_bot + n_post + j ≤ m' := by exact_mod_cast htot_real
      omega
    set w₀ : ZMod (2 ^ E_cap) := (w : ZMod (2 ^ E_cap)) * invQ 3 odd_three_w260 E_cap ^ (m' - 1)
    have hw₀_odd : w₀.val % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ E_cap := dvd_pow_self 2 (by omega)
      let f2 : ZMod (2 ^ E_cap) →+* ZMod 2 := ZMod.castHom h2dvd (ZMod 2)
      have hf_inv : f2 (invQ 3 odd_three_w260 E_cap) = 1 := by
        have h1 := congrArg f2 (q_mul_invQ odd_three_w260 E_cap)
        rw [map_mul, map_natCast, map_one, Nat.cast_ofNat, show (3 : ZMod 2) = 1 by decide, one_mul] at h1; exact h1
      have hf_w : f2 (w : ZMod (2 ^ E_cap)) = 1 := by
        rw [map_intCast]; set v : ℕ := w.natAbs with hv_def
        have hv1 : (v : ZMod 2) = 1 := by
          rw [← Nat.mod_add_div v 2, hw_odd]; push_cast
          rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul, add_zero]
        have : (w : ZMod 2) = (v : ZMod 2) := by
          rcases le_or_gt 0 w with h | h
          · rw [← Int.natAbs_of_nonneg h, Int.cast_natCast]
          · have hwv : w = -(v : ℤ) := by dsimp only [v]; omega
            rw [hwv, Int.cast_neg, Int.cast_natCast, hv1]; decide
        rw [this, hv1]
      have hf_w0 : f2 w₀ = 1 := by dsimp only [w₀]; rw [map_mul, map_pow, hf_w, hf_inv, one_pow, mul_one]
      have hval2 : (w₀.val : ZMod 2) = 1 := by rwa [← ZMod.natCast_zmod_val w₀, map_natCast] at hf_w0
      have := congrArg ZMod.val hval2; rwa [ZMod.val_natCast] at this
    let PostType := ℕ × (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ))
    let postWeight : PostType → ℝ := fun p => geomBiased (1 / 2) p.1 * wordWeightB (1 / 2) p.2.1 * blockWeightB (1 / 2) p.2.2
    let postSum : PostType → ℕ := fun p => (p.1 + 1) + wordSumN p.2.1 + blockSumN p.2.2
    let postBox : Finset PostType :=
      (Finset.range (E_cap + 1)) ×ˢ
      ((sumWordBoxN W0 E_cap) ×ˢ (Fintype.piFinset (fun _ : Fin L => sumWordBoxN 4 E_cap)))
    let goodBox : Finset PostType := postBox.filter (fun p => postSum p ≤ E_cap)
    have hmem_postBox : ∀ p : PostType, postSum p ≤ E_cap → p ∈ postBox := by
      rintro ⟨r, u0, v⟩ hp; dsimp only [postBox, postSum] at hp ⊢
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]; dsimp only
      refine ⟨by omega, mem_sumWordBoxN_of_le (by omega), fun i => mem_sumWordBoxN_of_le ?_⟩
      have hle : wordSumN (v i) ≤ blockSumN v :=
        Finset.single_le_sum (f := fun t : Fin L => wordSumN (v t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hpostWeight_nonneg : ∀ p : PostType, 0 ≤ postWeight p := fun p =>
      mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 p.1)
        (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 p.2.1))
        (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 p.2.2)
    have hsumm_post_mgf : ∀ {t : ℝ}, 0 ≤ t → (1 - (1 / 2 : ℝ)) * t < 1 →
        Summable (fun p : PostType => postWeight p * t ^ postSum p) ∧
        ∑' p : PostType, postWeight p * t ^ postSum p = ((1 / 2 : ℝ) * t / (1 - (1 - 1 / 2 : ℝ) * t)) ^ n_post := by
      intro t ht0 ht
      obtain ⟨h1s, h1v⟩ := summable_geomBiased_mul_pow half_pos_w260 half_lt_one_w260 ht0 ht
      obtain ⟨hWs, hWv⟩ := summable_wordWeightB_mul_pow half_pos_w260 half_lt_one_w260 ht0 ht W0
      obtain ⟨hLs, hLv⟩ := summable_blockWeightB_mul_pow half_pos_w260 half_lt_one_w260 ht0 ht L
      have h23s := summable_prod_mul_w260 (fun u0 : Fin W0 → ℕ => wordWeightB (1 / 2) u0 * t ^ wordSumN u0)
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB (1 / 2) v * t ^ blockSumN v) hWs hLs
        (fun u0 => mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u0) (pow_nonneg ht0 _))
        (fun v => mul_nonneg (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 v) (pow_nonneg ht0 _))
      have h123s := summable_prod_mul_w260 (fun r : ℕ => geomBiased (1 / 2) r * t ^ (r + 1))
        (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          (wordWeightB (1 / 2) p.1 * t ^ wordSumN p.1) * (blockWeightB (1 / 2) p.2 * t ^ blockSumN p.2)) h1s h23s
        (fun r => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 r) (pow_nonneg ht0 _))
        (fun p => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 p.1) (pow_nonneg ht0 _))
          (mul_nonneg (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 p.2) (pow_nonneg ht0 _)))
      have hrew : (fun p : PostType => postWeight p * t ^ postSum p) =
          fun p => (geomBiased (1 / 2) p.1 * t ^ (p.1 + 1)) *
            ((wordWeightB (1 / 2) p.2.1 * t ^ wordSumN p.2.1) * (blockWeightB (1 / 2) p.2.2 * t ^ blockSumN p.2.2)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight, postSum]; rw [pow_add, pow_add]; ring
      rw [hrew]; refine ⟨h123s, ?_⟩
      rw [← h1s.tsum_mul_tsum h23s h123s, ← hWs.tsum_mul_tsum hLs h23s, h1v, hWv, hLv, ← pow_add, ← pow_succ']
      congr 1; dsimp only [n_post]; omega
    have hsumm_post : Summable postWeight := by
      simpa using (hsumm_post_mgf (t := 1) (by norm_num) (by norm_num)).1
    have htsum_post : ∑' p : PostType, postWeight p = 1 := by
      have h := (hsumm_post_mgf (t := 1) (by norm_num) (by norm_num)).2
      simp only [one_pow, mul_one] at h; rw [h]; norm_num
    have hpost_tail : (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) ≤ (1 / 2 : ℝ) ^ n_post := by
      set t : ℝ := 4 / 3
      obtain ⟨hts, htv⟩ := hsumm_post_mgf (t := t) (by norm_num) (by norm_num)
      have hbase2 : (1 / 2 : ℝ) * t / (1 - (1 - 1 / 2 : ℝ) * t) = 2 := by dsimp only [t]; norm_num
      rw [hbase2] at htv
      have hmark : ∀ p : PostType, (if E_cap < postSum p then postWeight p else 0) ≤
          ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * (postWeight p * t ^ postSum p) := by
        intro p; by_cases h : E_cap < postSum p
        · rw [ite_eq_left h]
          have hpow : t ^ E_cap ≤ t ^ postSum p := pow_le_pow_right₀ (by norm_num) h.le
          have hc : ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ E_cap = 1 := by
            rw [← mul_pow]; dsimp only [t]; norm_num
          have h1 : 1 ≤ ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ postSum p := by
            calc (1 : ℝ) = ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ E_cap := hc.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
          calc postWeight p = 1 * postWeight p := (one_mul _).symm
            _ ≤ (((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ postSum p) * postWeight p :=
                mul_le_mul_of_nonneg_right h1 (hpostWeight_nonneg p)
            _ = _ := by ring
        · rw [ite_eq_right h]; exact mul_nonneg (by positivity) (mul_nonneg (hpostWeight_nonneg p) (by positivity))
      have hsumm_ite : Summable (fun p : PostType => if E_cap < postSum p then postWeight p else 0) :=
        Summable.of_nonneg_of_le (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
          (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p) hsumm_post
      calc (∑' p : PostType, if E_cap < postSum p then postWeight p else 0)
          ≤ ∑' p : PostType, ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * (postWeight p * t ^ postSum p) :=
            Summable.tsum_le_tsum hmark hsumm_ite (hts.mul_left _)
        _ = ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * (2 : ℝ) ^ n_post := by rw [tsum_mul_left, htv]
        _ = (((2 - (1 / 2 : ℝ)) / 2) ^ B_sum * 2) ^ n_post := by dsimp only [E_cap]; rw [pow_mul, ← mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ n_post := pow_le_pow_left₀ (by positivity) hBsum_pow n_post
    let blockExp : PostType → Fin L → ℕ := fun p i => (p.1 + 1) + wordSumN p.2.1 + blockPrefixSumN p.2.2 i
    let gPost : PostType → ℕ → ℝ := fun p j =>
      ∏ i : Fin L,
        if isActiveBlockN (p.2.2 i) ∧
          (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                2 ^ (blockExp p i - 3) ∧
           ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                2 ^ (blockExp p i - 3) ≤ 6)
        then 1 - 4 * δQ 3 else 1
    have hgPost_nonneg : ∀ p j, 0 ≤ gPost p j := fun p j =>
      Finset.prod_nonneg fun i _ => by split_ifs; linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]; norm_num
    have hgPost_le_one : ∀ p j, gPost p j ≤ 1 := fun p j =>
      prod_le_one_of_nonneg_w260 _ _ (fun i _ => by split_ifs; linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]; norm_num)
        (fun i _ => by split_ifs; linarith [δQ_pos (by omega : 3 ≤ 3)]; exact le_rfl)
    have herr_small : ∀ j ∈ Sgood, ∀ p ∈ goodBox, ∀ i : Fin L,
        |(w : ℝ)| / ((2 : ℝ) ^ blockExp p i * (3 : ℝ) ^ (m' - j - 1 - W0 - 4 * i.val)) < 1 / (16 * (3 : ℝ)) := by
      intro j hj p _ i
      have hjβ : (j : ℝ) ≤ β * (K : ℝ) := (Finset.mem_filter.mp hj).2
      have hj_d := hj_depth j hj
      set N := m' - j - 1 - W0 - 4 * i.val
      set E := blockExp p i
      have hm'eq : m' = N + (j + (1 + W0 + 4 * i.val)) := by
        dsimp only [N, n_post] at *; have := i.isLt; omega
      have hw_bound : 4 * (3 : ℝ) * (2 : ℝ) ^ K * |(w : ℝ)| < (3 : ℝ) ^ m' := by
        have hnat : 4 * 3 * 2 ^ K * w.natAbs < 3 ^ m' := by rw [mul_assoc, ← hmul_abs]; exact hu4q
        have hr : ((4 * 3 * 2 ^ K * w.natAbs : ℕ) : ℝ) < ((3 ^ m' : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr
        have hwabs : ((w.natAbs : ℕ) : ℝ) = |(w : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hwabs] at hr; linarith
      have h1_le_2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
      have hfrac : |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) <
          (1 / (4 * (3 : ℝ))) * ((3 : ℝ) ^ (1 + W0 + 4 * i.val) * ((3 : ℝ) ^ j / (2 : ℝ) ^ K)) := by
        have h1 : |(w : ℝ)| < (3 : ℝ) ^ m' / (4 * (3 : ℝ) * (2 : ℝ) ^ K) :=
          (lt_div_iff₀ (by positivity)).mpr (by linarith)
        calc |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N)
            < ((3 : ℝ) ^ m' / (4 * (3 : ℝ) * (2 : ℝ) ^ K)) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) :=
              div_lt_div_of_pos_right h1 (by positivity)
          _ ≤ ((3 : ℝ) ^ m' / (4 * (3 : ℝ) * (2 : ℝ) ^ K)) / (1 * (3 : ℝ) ^ N) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right h1_le_2E (by positivity))
          _ = _ := by
              rw [hm'eq, pow_add, pow_add (3 : ℝ) j (1 + W0 + 4 * i.val)]
              have hqN : (3 : ℝ) ^ N ≠ 0 := by positivity
              have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
              field_simp [hqN, h2K]
      have hqj_2K : (3 : ℝ) ^ j / (2 : ℝ) ^ K ≤ Real.exp (-α_gap * (K : ℝ)) := by
        have hlhs : (3 : ℝ) ^ j / (2 : ℝ) ^ K = Real.exp ((j : ℝ) * Real.log (3 : ℝ) - (K : ℝ) * Real.log 2) := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hqpos, Real.exp_log (by norm_num)]
        rw [hlhs]; refine Real.exp_le_exp.mpr ?_
        have h1 : (j : ℝ) * Real.log (3 : ℝ) ≤ (β * (K : ℝ)) * Real.log (3 : ℝ) :=
          mul_le_mul_of_nonneg_right hjβ hlogq.le
        dsimp only [α_gap]; linarith
      have hprod_lt : (3 : ℝ) ^ (1 + W0 + 4 * i.val) * Real.exp (-α_gap * (K : ℝ)) ≤ 1 / 4 := by
        have hi5L : 1 + W0 + 4 * i.val ≤ 5 * L := by have := i.isLt; omega
        have hqpow : (3 : ℝ) ^ (1 + W0 + 4 * i.val) ≤ (3 : ℝ) ^ (5 * L) := pow_le_pow_right₀ (by norm_num) hi5L
        have h5L_exp : (3 : ℝ) ^ (5 * L) * Real.exp (-α_gap * (K : ℝ)) =
            Real.exp ((5 * L : ℕ) * Real.log (3 : ℝ) - α_gap * (K : ℝ)) := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hqpos, neg_mul, Real.exp_neg, div_eq_mul_inv]
        have hK_ge_L2 : L * 2 ^ (L / 2) ≤ K := by
          have h1 := nat_le_two_pow_half_w260 L (by omega)
          have h2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          exact ((Nat.mul_le_mul_right _ h1).trans h2).trans h2L_le_K
        have hN1_le : N_err1 ≤ 2 ^ (L / 2) := by
          have h1 : 2 * N_err1 + 2 ≤ L_min := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          exact (by omega : N_err1 ≤ L / 2).trans Nat.lt_two_pow_self.le
        have harg_le : ((5 * L : ℕ) : ℝ) * Real.log (3 : ℝ) - α_gap * (K : ℝ) ≤ -Real.log 4 := by
          have h1 : (5 * Real.log (3 : ℝ) + Real.log 4) / α_gap < ((2 ^ (L / 2) : ℕ) : ℝ) :=
            lt_of_lt_of_le hN_err1 (by exact_mod_cast hN1_le)
          have h2 : 5 * Real.log (3 : ℝ) + Real.log 4 < α_gap * ((2 ^ (L / 2) : ℕ) : ℝ) := by linarith [(div_lt_iff₀ hα_pos).mp h1]
          have h3 : (5 * Real.log (3 : ℝ) + Real.log 4) * (L : ℝ) ≤ α_gap * ((L : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg L)]
          have h4 : (L : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_L2
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
          push_cast; nlinarith
        calc (3 : ℝ) ^ (1 + W0 + 4 * i.val) * Real.exp (-α_gap * (K : ℝ))
            ≤ (3 : ℝ) ^ (5 * L) * Real.exp (-α_gap * (K : ℝ)) := mul_le_mul_of_nonneg_right hqpow (Real.exp_pos _).le
          _ = Real.exp (((5 * L : ℕ) : ℝ) * Real.log (3 : ℝ) - α_gap * (K : ℝ)) := h5L_exp
          _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr harg_le
          _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have hcombine := (mul_le_mul_of_nonneg_left hqj_2K (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (1 + W0 + 4 * i.val))).trans hprod_lt
      linarith [mul_le_mul_of_nonneg_left hcombine (by norm_num : (0 : ℝ) ≤ 1 / (4 * (3 : ℝ)))]
    have hgood_j : ∀ j ∈ Sgood,
        G_stop_from G m' m_bot j K ξ ≤ ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j) * M_G_from G m_bot := by
      intro j hj
      have hj_d := hj_depth j hj
      unfold G_stop_from; rw [dite_eq_left (by dsimp only [n_post] at hj_d; omega : m_bot + 1 ≤ m' - j)]
      let fFull : PostType → ℝ := fun p =>
        postWeight p *
          (∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega) ξ (K + blockExp p i))
            (p.2.2 i 0) (p.2.2 i 1)) * M_G_from G m_bot
      have hfFull_le : ∀ p : PostType, fFull p ≤ postWeight p * M_G_from G m_bot := fun p => by
        dsimp only [fFull]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hpostWeight_nonneg p)
          (prod_le_one_of_nonneg_w260 _ _ (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)
            (fun i _ => twoStepWeightQ_le_one (by omega) _ _ _ _))) (M_G_from_nonneg hG m_bot)
      have hsumm_fFull : Summable fFull :=
        Summable.of_nonneg_of_le
          (fun p => mul_nonneg (mul_nonneg (hpostWeight_nonneg p)
            (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_from_nonneg hG m_bot))
          hfFull_le (hsumm_post.mul_right _)
      have hunroll : ∑' r : ℕ, geomBiased (1 / 2) r *
            G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) ≤ ∑' p : PostType, fFull p := by
        rw [hsumm_fFull.tsum_prod]
        have hstep_r : ∀ r : ℕ,
            geomBiased (1 / 2) r * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) ≤
            ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, p) := by
          intro r
          have hW := G_k_step_le_from hG W0 (m' - j - 1) (by dsimp only [n_post] at hj_d; omega)
            (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1))
          have hsumm_q : Summable (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) => fFull (r, p)) :=
            hsumm_fFull.comp_injective (fun q₁ q₂ h => by injection h)
          rw [hsumm_q.tsum_prod]
          calc geomBiased (1 / 2) r * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1))
              ≤ geomBiased (1 / 2) r * _ := mul_le_mul_of_nonneg_left hW (geomBiased_nonneg half_pos_w260 half_lt_one_w260 r)
            _ = ∑' u0 : Fin W0 → ℕ, geomBiased (1 / 2) r * (wordWeightB (1 / 2) u0 *
                  G (m' - j - 1 - W0) (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                    (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))) := tsum_mul_left.symm
            _ ≤ ∑' u0 : Fin W0 → ℕ, ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
                have hsumm_u0_rhs : Summable (fun u0 : Fin W0 → ℕ => ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)) := by
                  refine Summable.of_nonneg_of_le
                    (fun u0 => tsum_nonneg fun v => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
                      (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_from_nonneg hG m_bot))
                    (fun u0 => by
                      calc ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)
                          ≤ ∑' v : Fin L → (Fin 4 → ℕ), (geomBiased (1 / 2) r * M_G_from G m_bot * wordWeightB (1 / 2) u0) *
                              blockWeightB (1 / 2) v :=
                            Summable.tsum_le_tsum (fun v => (hfFull_le (r, u0, v)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                              (hsumm_q.prod_factor u0) ((summable_blockWeightB half_pos_w260 half_lt_one_w260 L).mul_left _)
                        _ = geomBiased (1 / 2) r * M_G_from G m_bot * wordWeightB (1 / 2) u0 := by
                            rw [tsum_mul_left, tsum_blockWeightB half_pos_w260 half_lt_one_w260, mul_one])
                    ((summable_wordWeightB half_pos_w260 half_lt_one_w260 W0).mul_left _)
                refine Summable.tsum_le_tsum (fun u0 => ?_)
                  ((Summable.of_nonneg_of_le
                    (fun u0 => mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u0) (hG.nonneg _ _))
                    (fun u0 => mul_le_of_le_one_right (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u0) (hG.le_one _ _))
                    (summable_wordWeightB half_pos_w260 half_lt_one_w260 W0)).mul_left _) hsumm_u0_rhs
                have hbl := G_blocks_le_from hG L (m' - j - 1 - W0) m_bot hbot1 (by dsimp only [n_post] at hj_d; omega)
                  (shiftFreqQ 3 (m' - j - 1 - W0) (by omega) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                  (shiftFreqQ_not_dvd_q odd_three_w260 (by dsimp only [n_post] at hj_d; omega) (by omega)
                    (shiftFreqQ_not_dvd_q odd_three_w260 (by dsimp only [n_post] at hj_d; omega) (by omega) hξ _) _)
                calc geomBiased (1 / 2) r * (wordWeightB (1 / 2) u0 *
                      G (m' - j - 1 - W0) (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                        (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0)))
                    ≤ (geomBiased (1 / 2) r * wordWeightB (1 / 2) u0) * ∑' v : Fin L → (Fin 4 → ℕ),
                        blockWeightB (1 / 2) v *
                          (∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
                            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega)
                              (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                                (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                              (blockPrefixSumN v i)) (v i 0) (v i 1)) * M_G_from G m_bot := by
                      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hbl
                        (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 r) (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 u0))
                  _ = ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
                      rw [← tsum_mul_left]; refine tsum_congr fun v => ?_
                      dsimp only [fFull, postWeight, blockExp]
                      have hprod_eq : ∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
                            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega)
                              (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                                (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                              (blockPrefixSumN v i)) (v i 0) (v i 1) =
                          ∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
                            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega) ξ
                              (K + (r + 1 + wordSumN u0 + blockPrefixSumN v i))) (v i 0) (v i 1) := by
                        refine Finset.prod_congr rfl fun i _ => ?_
                        rw [shiftFreqQ_comp odd_three_w260, shiftFreqQ_comp odd_three_w260]
                        have he : K + r + 1 + (wordSumN u0 + blockPrefixSumN v i) = K + (r + 1 + wordSumN u0 + blockPrefixSumN v i) := by omega
                        rw [he]
                      rw [hprod_eq]; ring
        refine Summable.tsum_le_tsum hstep_r
          (Summable.of_nonneg_of_le
            (fun r => mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 r) (hG.nonneg _ _))
            (fun r => mul_le_of_le_one_right (geomBiased_nonneg half_pos_w260 half_lt_one_w260 r) (hG.le_one _ _))
            (summable_geomBiased half_pos_w260 half_lt_one_w260))
          (Summable.of_nonneg_of_le
            (fun r => tsum_nonneg fun p => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
              (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_from_nonneg hG m_bot))
            (fun r => by
              have h23s := summable_prod_mul_w260 (wordWeightB (1 / 2) (k := W0)) (blockWeightB (1 / 2) (L := L))
                (summable_wordWeightB half_pos_w260 half_lt_one_w260 W0) (summable_blockWeightB half_pos_w260 half_lt_one_w260 L)
                (wordWeightB_nonneg half_pos_w260 half_lt_one_w260) (blockWeightB_nonneg half_pos_w260 half_lt_one_w260)
              calc ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, p)
                  ≤ ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)),
                      (geomBiased (1 / 2) r * M_G_from G m_bot) * (wordWeightB (1 / 2) p.1 * blockWeightB (1 / 2) p.2) :=
                    Summable.tsum_le_tsum (fun p => (hfFull_le (r, p)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                      (hsumm_fFull.prod_factor r) (h23s.mul_left _)
                _ = geomBiased (1 / 2) r * M_G_from G m_bot := by
                    rw [tsum_mul_left, ← (summable_wordWeightB half_pos_w260 half_lt_one_w260 W0).tsum_mul_tsum
                      (summable_blockWeightB half_pos_w260 half_lt_one_w260 L) h23s,
                      tsum_wordWeightB half_pos_w260 half_lt_one_w260 W0, tsum_blockWeightB half_pos_w260 half_lt_one_w260, mul_one, mul_one])
            ((summable_geomBiased half_pos_w260 half_lt_one_w260).mul_right (M_G_from G m_bot)))
      have hpt_good : ∀ p ∈ goodBox, fFull p ≤ postWeight p * gPost p j * M_G_from G m_bot := by
        intro p hp
        have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
        dsimp only [fFull, gPost]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hpostWeight_nonneg p)) (M_G_from_nonneg hG m_bot)
        refine prod_le_prod_of_nonneg_w260 _ _ _ (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _) (fun i _ => ?_)
        set N := m' - j - 1 - W0 - 4 * i.val
        set E := blockExp p i
        have hE_lo : v0 3 + 6 ≤ E := by dsimp only [E, blockExp, W0]; have := wordSumN_ge_len p.2.1; omega
        have hE_le : E ≤ E_cap := by
          have := blockPrefixSumN_le_blockSumN p.2.2 i; dsimp only [E, blockExp, postSum] at *; omega
        by_cases hcond : isActiveBlockN (p.2.2 i) ∧
            (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ∧
             ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ≤ 6)
        · rw [ite_eq_left hcond]
          have hy_eq : yFreqQ 3 N (shiftFreqQ 3 N (by omega) ξ (K + E)) = (w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E := by
            unfold yFreqQ; rw [shiftFreqQ_comp odd_three_w260]
            have h1 : shiftFreqQ 3 N (by omega) ξ (K + E + 2) =
                projHom 3 (by omega : N ≤ m') (yFreqQ 3 m' ξ) * invTwo (3 ^ N) ^ (K + E) := by
              unfold yFreqQ shiftFreqQ
              rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo odd_three_w260, mul_assoc, ← pow_add,
                show 2 + (K + E) = K + E + 2 by omega]
            rw [h1, ← huy, hw, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast, map_intCast, pow_add]
            have hc := pow_two_mul_pow_invTwo_qpow odd_three_w260 N K
            calc ((2 ^ K : ℕ) : ZMod (3 ^ N)) * (w : ZMod (3 ^ N)) * (invTwo (3 ^ N) ^ K * invTwo (3 ^ N) ^ E)
                = ((2 : ZMod (3 ^ N)) ^ K * invTwo (3 ^ N) ^ K) * ((w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E) := by push_cast; ring
              _ = _ := by rw [hc, one_mul]
          have hq2_val : ((w : ZMod (2 ^ E)) * invQ 3 odd_three_w260 E ^ N).val =
              (3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E := by
            let π : ZMod (2 ^ E_cap) →+* ZMod (2 ^ E) := ZMod.castHom (Nat.pow_dvd_pow 2 hE_le) (ZMod (2 ^ E))
            have hzeq : (w : ZMod (2 ^ E)) * invQ 3 odd_three_w260 E ^ N =
                ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) := by
              have hpi : π ((3 : ZMod (2 ^ E_cap)) ^ j * w₀) =
                  (3 : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) * invQ 3 odd_three_w260 E ^ (m' - 1) := by
                dsimp only [w₀]; rw [map_mul, map_pow, map_ofNat, map_mul, map_intCast, map_pow, cast_invQ_two odd_three_w260 hE_le]; ring
              have hval_cast : ((((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) =
                  π ((3 : ZMod (2 ^ E_cap)) ^ j * w₀) := by
                conv_rhs => rw [← ZMod.natCast_zmod_val ((3 : ZMod (2 ^ E_cap)) ^ j * w₀)]
                rw [map_natCast]
              push_cast; rw [hval_cast, hpi]
              have hm'1 : m' - 1 = (W0 + 4 * i.val + j) + N := by dsimp only [N, n_post] at *; have := i.isLt; omega
              rw [hm'1, pow_add (invQ 3 odd_three_w260 E) (W0 + 4 * i.val + j) N]
              have hc : (3 : ZMod (2 ^ E)) ^ (W0 + 4 * i.val + j) * invQ 3 odd_three_w260 E ^ (W0 + 4 * i.val + j) = 1 := by
                simpa [Nat.cast_ofNat] using pow_q_mul_pow_invQ odd_three_w260 E (W0 + 4 * i.val + j)
              calc (w : ZMod (2 ^ E)) * invQ 3 odd_three_w260 E ^ N
                  = ((3 : ZMod (2 ^ E)) ^ (W0 + 4 * i.val + j) * invQ 3 odd_three_w260 E ^ (W0 + 4 * i.val + j)) *
                    ((w : ZMod (2 ^ E)) * invQ 3 odd_three_w260 E ^ N) := by rw [hc, one_mul]
                _ = (3 : ZMod (2 ^ E)) ^ (W0 + 4 * i.val) *
                    ((3 : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) *
                      (invQ 3 odd_three_w260 E ^ (W0 + 4 * i.val + j) * invQ 3 odd_three_w260 E ^ N)) := by
                    rw [pow_add (3 : ZMod (2 ^ E)) (W0 + 4 * i.val) j]; ring
            rw [hzeq, ZMod.val_natCast]
          have hfar_i : isFarQ 3 N (shiftFreqQ 3 N (by omega) ξ (K + E)) :=
            isFarQ_of_adelic_top3_w260 (by dsimp only [N, n_post] at *; have := i.isLt; omega) (by omega)
              w _ hy_eq (herr_small j hj p hp i) (by dsimp only; rw [hq2_val]; exact hcond.2)
          unfold twoStepWeightQ; rw [ite_eq_left ⟨hfar_i, hcond.1⟩]
        · rw [ite_eq_right hcond]; exact twoStepWeightQ_le_one (by omega) _ _ _ _
      have hsplit_p : ∑' p : PostType, fFull p ≤
          (∑ p ∈ goodBox, postWeight p * gPost p j) * M_G_from G m_bot +
          (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) * M_G_from G m_bot := by
        have hs1 : Summable (fun p : PostType => if p ∈ goodBox then fFull p else 0) :=
          summable_of_ne_finset_zero (s := goodBox) (fun p hp => ite_eq_right hp)
        have hs2 : Summable (fun p : PostType => if p ∈ goodBox then 0 else fFull p) :=
          Summable.of_nonneg_of_le
            (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (hpostWeight_nonneg p)
              (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_from_nonneg hG m_bot))
            (fun p => by split_ifs; exact mul_nonneg (hpostWeight_nonneg p) (M_G_from_nonneg hG m_bot); exact hfFull_le p)
            (hsumm_post.mul_right _)
        have hadd : fFull = fun p => (if p ∈ goodBox then fFull p else 0) + (if p ∈ goodBox then 0 else fFull p) := by
          ext p; split_ifs <;> simp
        have htsum_eq : ∑' p : PostType, fFull p =
            (∑ p ∈ goodBox, fFull p) + ∑' p : PostType, if p ∈ goodBox then 0 else fFull p := by
          conv_lhs => rw [hadd]
          rw [hs1.tsum_add hs2]; congr 1
          rw [tsum_eq_sum (s := goodBox) (f := fun p => if p ∈ goodBox then fFull p else 0) (fun p hp => ite_eq_right hp)]
          exact Finset.sum_congr rfl fun p hp => ite_eq_left hp
        rw [htsum_eq]; refine add_le_add ?_ ?_
        · rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt_good
        · rw [← tsum_mul_right]
          refine Summable.tsum_le_tsum (fun p => ?_) hs2
            ((Summable.of_nonneg_of_le (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
              (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p) hsumm_post).mul_right _)
          by_cases hpg : p ∈ goodBox
          · rw [ite_eq_left hpg]; split_ifs
            · exact mul_nonneg (hpostWeight_nonneg p) (M_G_from_nonneg hG m_bot)
            · simp
          · rw [ite_eq_right hpg]
            have hgt : E_cap < postSum p := by
              by_contra hle; push Not at hle; exact hpg (Finset.mem_filter.mpr ⟨hmem_postBox p hle, hle⟩)
            rw [ite_eq_left hgt]; exact hfFull_le p
      calc _ ≤ ∑' p : PostType, fFull p := hunroll
        _ ≤ _ := hsplit_p
        _ ≤ (∑ p ∈ goodBox, postWeight p * gPost p j) * M_G_from G m_bot + (1 / 2 : ℝ) ^ n_post * M_G_from G m_bot :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hpost_tail (M_G_from_nonneg hG m_bot))
        _ = _ := by ring
    have hsum_P_le1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) ≤ 1 := by
      have hall : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) = 1 := by
        have hbin := add_pow (1 / 2 : ℝ) (1 - 1 / 2 : ℝ) K
        rw [show (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) = 1 by norm_num, one_pow] at hbin
        exact (Finset.sum_congr rfl fun j _ => by ring).trans hbin.symm
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hall.le
    have havg_p : ∀ p ∈ goodBox,
        ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j ≤
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) +
          Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
      intro p hp
      have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
      have hper : ∀ j : ℕ, gPost p j = gPost p ((j : ZMod M).val) := by
        intro j; dsimp only [gPost]
        have hqpow : (3 : ZMod (2 ^ E_cap)) ^ j = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) := by
          have hnat : j = (j : ZMod M).val + M * (j / M) := by rw [ZMod.val_natCast]; exact (Nat.mod_add_div j M).symm
          have hM1 : (3 : ZMod (2 ^ E_cap)) ^ M = 1 := powQ_mod_two_pow_period odd_three_w260 (by omega) (by omega)
          calc (3 : ZMod (2 ^ E_cap)) ^ j = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val + M * (j / M)) := by rw [← hnat]
            _ = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) * ((3 : ZMod (2 ^ E_cap)) ^ M) ^ (j / M) := by
                rw [pow_add, pow_mul (3 : ZMod (2 ^ E_cap)) M (j / M)]
            _ = _ := by rw [hM1, one_pow, mul_one]
        rw [hqpow]
      have hgroup : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j =
          ∑ a : ZMod M, binomModDistBiased K M (1 / 2) a * gPost p a.val := by
        unfold binomModDistBiased; simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
          (g := fun j : ℕ => (j : ZMod M)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j hj => by rw [hper j, (Finset.mem_filter.mp hj).2]
      let act : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => isActiveBlockN (p.2.2 i))
      let s : ℕ := act.card
      let emb : Fin s ↪o Fin L := act.orderEmbOfFin rfl
      have hprod_act : ∀ j : ℕ, gPost p j =
          ∏ t : Fin s,
            (if 1 ≤ ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                  2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ∧
                 ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                  2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ≤ 6
             then 1 - 4 * δQ 3 else 1) := by
        intro j; dsimp only [gPost]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlockN (p.2.2 i))]
        have hnot1 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlockN (p.2.2 i)),
            (if isActiveBlockN (p.2.2 i) ∧
                (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
                 ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6)
             then 1 - 4 * δQ 3 else 1) = 1 :=
          Finset.prod_eq_one fun i hi => ite_eq_right fun h => (Finset.mem_filter.mp hi).2 h.1
        rw [hnot1, mul_one]
        have hact_eq : ∏ i ∈ act, (if isActiveBlockN (p.2.2 i) ∧
              (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
               ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6)
            then 1 - 4 * δQ 3 else 1) =
            ∏ i ∈ act, (if 1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
               ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6
            then 1 - 4 * δQ 3 else 1) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hact := (Finset.mem_filter.mp hi).2
          by_cases h2 : 1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
              ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6
          · rw [ite_eq_left ⟨hact, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
        rw [hact_eq]; symm
        refine Finset.prod_bij (fun t _ => emb t) (fun t _ => Finset.orderEmbOfFin_mem act rfl t)
          (fun _ _ _ _ h => emb.injective h)
          (fun i hi => by
            have hmem : i ∈ Set.range (act.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
            obtain ⟨t, rfl⟩ := hmem
            exact ⟨t, Finset.mem_univ t, rfl⟩)
          (fun _ _ => rfl)
      have hunif_avg : (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val =
          ∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1 := by
        have hsum_range : ∑ a : ZMod M, gPost p a.val = ∑ j ∈ Finset.range M, gPost p j :=
          Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
            (fun _ _ _ _ h => ZMod.val_injective M h)
            (fun j hj => ⟨(j : ZMod M), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩)
            (fun _ _ => rfl)
        rw [hsum_range]; simp_rw [hprod_act]
        have hL13 := lemma_universal_odd_q_fresh_bits odd_three_w260 (by omega : 3 ≤ 3) (s := s) (E_max := E_cap)
          (by omega) w₀ hw₀_odd (fun t => blockExp p (emb t)) (fun t => 3 ^ (W0 + 4 * (emb t).val))
          (fun t => ⟨by dsimp only [blockExp, W0]; have := wordSumN_ge_len p.2.1; omega,
            by dsimp only [blockExp, postSum] at *; have := blockPrefixSumN_le_blockSumN p.2.2 (emb t); omega⟩)
          (fun t₁ t₂ hlt => by dsimp only [blockExp]; have := blockPrefixSumN_gap p.2.2 (emb.strictMono hlt); omega)
          (fun t => by
            have heven : W0 + 4 * (emb t).val = 2 * (W0 / 2 + 2 * (emb t).val) := by dsimp only [W0]; omega
            rw [heven, pow_mul, Nat.pow_mod, show (3 ^ 2) % 8 = 1 by decide, one_pow]; rfl)
        have hM_cast : (M : ℝ) = (2 : ℝ) ^ (E_cap - v0 3 + 1) := by dsimp only [M]; push_cast; rfl
        have hL13' : ((2 : ℝ) ^ (E_cap - v0 3 + 1))⁻¹ * ∑ x ∈ Finset.range M,
            ∏ t : Fin s,
              (if 1 ≤ ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ x * w₀).val) %
                    2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ∧
                  ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ x * w₀).val) %
                    2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ≤ 6
               then 1 - 4 * δQ 3 else 1) = (1 - 3 * δQ 3) ^ s := by
          simpa only [M, Nat.cast_ofNat] using hL13
        rw [hM_cast, hL13', ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlockN (p.2.2 i))]
        have h1 : ∏ i ∈ act, (if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) = (1 - 3 * δQ 3) ^ s := by
          rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2), Finset.prod_const]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlockN (p.2.2 i)),
            (if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) = 1 :=
          Finset.prod_eq_one fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
        change (1 - 3 * δQ 3) ^ s = (∏ i ∈ act, _) * _; rw [h1, h2, mul_one]
      have htv := lemma_biased_binomial_mod_M_fourier_tv (K := K) (M := M) half_pos_w260 half_lt_one_w260 (by omega) hM_ge2
      calc _ ≤ ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              mul_nonneg (by positivity) (hgPost_nonneg p j)
        _ = ∑ a : ZMod M, binomModDistBiased K M (1 / 2) a * gPost p a.val := hgroup
        _ = (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val +
            ∑ a : ZMod M, (binomModDistBiased K M (1 / 2) a - (M : ℝ)⁻¹) * gPost p a.val := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) +
            ∑ a : ZMod M, |binomModDistBiased K M (1 / 2) a - (M : ℝ)⁻¹| := by
            rw [hunif_avg]; refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_)
            exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hgPost_nonneg p a.val)).trans
              (mul_le_of_le_one_right (abs_nonneg _) (hgPost_le_one p a.val))
        _ ≤ _ := by linarith
    have hsum_goodBox_le1 : ∑ p ∈ goodBox, postWeight p ≤ 1 :=
      (Summable.sum_le_tsum goodBox (fun p _ => hpostWeight_nonneg p) hsumm_post).trans htsum_post.le
    have hsum_active_le : ∑ p ∈ goodBox, postWeight p *
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) ≤ q_act ^ L := by
      obtain ⟨hLs, hLv⟩ := tsum_blockWeightB_active_prod half_pos_w260 half_lt_one_w260
        (α := 1 - 3 * δQ 3) (by linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]) (by linarith [δQ_pos (by omega : 3 ≤ 3)]) L
      have hqact_eq : 1 - 2 * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) * (1 - (1 - 3 * δQ 3)) = q_act := by
        dsimp only [q_act, ηQ]; ring
      rw [hqact_eq] at hLv
      have h23 := summable_prod_mul_w260 (wordWeightB (1 / 2) (k := W0))
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB (1 / 2) v * ∏ i : Fin L, if isActiveBlockN (v i) then 1 - 3 * δQ 3 else 1)
        (summable_wordWeightB half_pos_w260 half_lt_one_w260 W0) hLs (wordWeightB_nonneg half_pos_w260 half_lt_one_w260)
        (fun v => mul_nonneg (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 v)
          (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]))
      have h123 := summable_prod_mul_w260 (geomBiased (1 / 2))
        (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          wordWeightB (1 / 2) p.1 * (blockWeightB (1 / 2) p.2 * ∏ i : Fin L, if isActiveBlockN (p.2 i) then 1 - 3 * δQ 3 else 1))
        (summable_geomBiased half_pos_w260 half_lt_one_w260) h23 (geomBiased_nonneg half_pos_w260 half_lt_one_w260)
        (fun p => mul_nonneg (wordWeightB_nonneg half_pos_w260 half_lt_one_w260 p.1)
          (mul_nonneg (blockWeightB_nonneg half_pos_w260 half_lt_one_w260 p.2)
            (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)])))
      have hrew : (fun p : PostType => postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) =
          fun p => geomBiased (1 / 2) p.1 * (wordWeightB (1 / 2) p.2.1 * (blockWeightB (1 / 2) p.2.2 *
            ∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight]; ring
      have hprod_s : Summable (fun p : PostType => postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) := by
        rwa [hrew]
      have htsum_val : ∑' p : PostType, postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) = q_act ^ L := by
        rw [hrew, ← (summable_geomBiased half_pos_w260 half_lt_one_w260).tsum_mul_tsum h23 h123,
          ← (summable_wordWeightB half_pos_w260 half_lt_one_w260 W0).tsum_mul_tsum hLs h23,
          tsum_geomBiased half_pos_w260 half_lt_one_w260, tsum_wordWeightB half_pos_w260 half_lt_one_w260 W0, one_mul, one_mul, hLv]
      exact (Summable.sum_le_tsum goodBox (fun p _ => mul_nonneg (hpostWeight_nonneg p)
        (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)])) hprod_s).trans htsum_val.le
    have hmain : G m' ξ ≤
        (r_tail ^ K + (1 / 2 : ℝ) ^ n_post +
         Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) +
         q_act ^ L) * M_G_from G m_bot := by
      have hgood_sum : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop_from G m' m_bot j K ξ ≤
          ((1 / 2 : ℝ) ^ n_post + Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) +
           q_act ^ L) * M_G_from G m_bot := by
        have h1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop_from G m' m_bot j K ξ ≤
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
              ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j)) * M_G_from G m_bot := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj => ?_
          rw [mul_assoc ((Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j))]
          exact mul_le_mul_of_nonneg_left (hgood_j j hj) (by positivity)
        have h2 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
              ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j) =
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j)) * (1 / 2 : ℝ) ^ n_post +
            ∑ p ∈ goodBox, postWeight p *
              (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
        have h3 : ∑ p ∈ goodBox, postWeight p *
              (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j) ≤
            q_act ^ L + Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
          calc _ ≤ ∑ p ∈ goodBox, postWeight p *
                  ((∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) +
                   Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (havg_p p hp) (hpostWeight_nonneg p)
            _ = (∑ p ∈ goodBox, postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) +
                (∑ p ∈ goodBox, postWeight p) *
                  (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            _ ≤ q_act ^ L + 1 *
                  (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)) :=
                add_le_add hsum_active_le (mul_le_mul_of_nonneg_right hsum_goodBox_le1 (by positivity))
            _ = _ := by ring
        have h4 : (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j)) * (1 / 2 : ℝ) ^ n_post ≤
            (1 / 2 : ℝ) ^ n_post := by simpa using mul_le_mul_of_nonneg_right hsum_P_le1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n_post)
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [h2, h3, h4]) (M_G_from_nonneg hG m_bot))
      calc G m' ξ ≤ _ := hcoin
        _ = _ := hsplit_j
        _ ≤ _ := add_le_add hgood_sum hbad_j
        _ = _ := by ring
    have herr1 : r_tail ^ K ≤ r_base ^ L := by
      have hN_le_K : N_tail * L ≤ K := by
        have h1 := nat_le_two_pow_half_w260 L (by omega)
        have h2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hNt : N_tail ≤ L / 2 := by
          have : 2 * N_tail + 2 ≤ L_min := (le_max_left _ _).trans (le_max_right _ _); omega
        exact ((Nat.mul_le_mul (hNt.trans Nat.lt_two_pow_self.le) h1).trans h2).trans h2L_le_K
      calc r_tail ^ K ≤ r_tail ^ (N_tail * L) := pow_le_pow_of_le_one hr_tail0.le hr_tail1.le hN_le_K
        _ = (r_tail ^ N_tail) ^ L := pow_mul r_tail N_tail L
        _ ≤ r_base ^ L := pow_le_pow_left₀ (pow_nonneg hr_tail0.le _) hN_tail.le L
    have herr2 : (1 / 2 : ℝ) ^ n_post ≤ r_base ^ L :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [n_post]; omega : L ≤ n_post)).trans
        (pow_le_pow_left₀ (by norm_num) hr_base_ge_half L)
    have herr3 : Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) ≤
        r_base ^ L := by
      have hEcap_le : E_cap ≤ 5 * B_sum * L := by
        dsimp only [E_cap, n_post]
        calc B_sum * (1 + W0 + 4 * L) ≤ B_sum * (5 * L) := Nat.mul_le_mul_left B_sum (by omega)
          _ = 5 * B_sum * L := by ring
      have hM_le : M ≤ 2 ^ (5 * B_sum * L) := by dsimp only [M]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hM2_le : M ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2) ≤ K := by
        have hCL_ineq : 10 * B_sum * L + (5 * B_sum + 1) * L + L / 2 ≤ C_L * L := by
          have h1 : 10 * B_sum * L + (5 * B_sum + 1) * L = (15 * B_sum + 1) * L := by ring
          have h2 : L / 2 ≤ L := Nat.div_le_self L 2
          have h3 : (15 * B_sum + 1) * L + L = (15 * B_sum + 2) * L := by ring
          have h4 : (15 * B_sum + 2) * L ≤ C_L * L := Nat.mul_le_mul_right L (by dsimp only [C_L]; omega)
          omega
        calc M ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2)
            ≤ (2 ^ (5 * B_sum * L)) ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM_le 2))
          _ = 2 ^ (10 * B_sum * L + (5 * B_sum + 1) * L + L / 2) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (C_L * L) := Nat.pow_le_pow_right (by decide) hCL_ineq
          _ ≤ K := h2powL_le_K
      have hN2_le : 1 ≤ 8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ) := by
        have hLhalf : N_err2 ≤ L / 2 := by
          have : 2 * N_err2 + 2 ≤ L_min := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)); omega
        have h1 : 1 / (8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)) < ((2 ^ (L / 2) : ℕ) : ℝ) :=
          lt_of_lt_of_le hN_err2 (by exact_mod_cast hLhalf.trans Nat.lt_two_pow_self.le)
        linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 8 * (1 / 2) * (1 - 1 / 2))).mp h1]
      have hexp_arg : -(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2 ≤ -(2 : ℝ) ^ ((5 * B_sum + 1) * L) := by
        have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by exact_mod_cast (by positivity : 0 < M ^ 2)
        have hK_r : (M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L) * ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hM2_le
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hM2_pos]
        calc (2 : ℝ) ^ ((5 * B_sum + 1) * L) * (M : ℝ) ^ 2
            = 1 * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L)) := by ring
          _ ≤ (8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ)) * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L)) :=
              mul_le_mul_of_nonneg_right hN2_le (by positivity)
          _ = 8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L) * ((2 ^ (L / 2) : ℕ) : ℝ)) := by ring
          _ ≤ 8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hK_r (by norm_num)
      have hsqrt_le : Real.sqrt ((M : ℝ) - 1) ≤ (2 : ℝ) ^ (5 * B_sum * L) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        have h1 : Real.sqrt ((M : ℝ) - 1) ≤ (M : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        exact h1.trans (by exact_mod_cast hM_le)
      have hexp_inv : Real.exp (-(2 : ℝ) ^ ((5 * B_sum + 1) * L)) ≤ ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp ((2 : ℝ) ^ ((5 * B_sum + 1) * L))])
      have h2inv : (2 : ℝ) ^ (5 * B_sum * L) * ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ = (1 / 2 : ℝ) ^ L := by
        rw [one_div, inv_pow, show (2 : ℝ) ^ ((5 * B_sum + 1) * L) = (2 : ℝ) ^ (5 * B_sum * L) * (2 : ℝ) ^ L by rw [← pow_add]; congr 1; ring]
        field_simp [(by positivity : (2 : ℝ) ^ (5 * B_sum * L) ≠ 0), (by positivity : (2 : ℝ) ^ L ≠ 0)]
      calc Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ (5 * B_sum * L) * Real.exp (-(2 : ℝ) ^ ((5 * B_sum + 1) * L)) :=
            mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
        _ ≤ (2 : ℝ) ^ (5 * B_sum * L) * ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = (1 / 2 : ℝ) ^ L := h2inv
        _ ≤ r_base ^ L := pow_le_pow_left₀ (by norm_num) hr_base_ge_half L
    have herr4 : q_act ^ L ≤ r_base ^ L := pow_le_pow_left₀ (by dsimp only [q_act]; linarith only [hη0, hηhalf]) hqact_le L
    exact hmain.trans (mul_le_mul_of_nonneg_right (by linarith only [herr1, herr2, herr3, herr4]) (M_G_from_nonneg hG m_bot))
  set b : ℕ := Nat.log 2 m
  have hb_ge1000 : 1000 ≤ b := (le_max_left _ _).trans hm
  have hb_big : 8 * (D + W0 + 3 + 100) ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm_ne0 : m ≠ 0 := by intro h0; subst h0; simp [b] at hb_ge1000
  have h2b_le : 2 ^ b ≤ m := Nat.pow_log_le_self 2 hm_ne0
  have hm_lt : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hb_le_qpow : b ≤ 2 ^ (b / 4 + 2) := by
    have h1 := nat_le_two_pow_half_w260 (b / 2) (by omega)
    rw [show b / 2 / 2 = b / 4 by omega] at h1
    have hpow : 2 ^ (b / 4 + 2) = 4 * 2 ^ (b / 4) := by rw [pow_add]; norm_num; ring
    omega
  have hm_2D : 2 * D ≤ m := (by omega : 2 * D ≤ b).trans (Nat.lt_two_pow_self.le.trans h2b_le)
  set K_thr : ℕ := Nat.sqrt (Nat.sqrt m)
  set J : ℕ := b
  set ε₂ : ℝ := 4 * r_base ^ (Nat.log 2 K_thr / C_L)
  have hε₂_nonneg : 0 ≤ ε₂ := by positivity
  have hlogKthr_ge : b ≤ 4 * Nat.log 2 K_thr + 4 := by
    have h1 : m < (K_thr + 1) ^ 4 := by
      have hs1 : m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
      have hs2 : Nat.sqrt m + 1 ≤ (K_thr + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
      calc m < (Nat.sqrt m + 1) ^ 2 := hs1
        _ ≤ ((K_thr + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs2 2
        _ = (K_thr + 1) ^ 4 := by rw [← pow_mul]
    have h3 : 2 ^ b < 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by
      calc 2 ^ b ≤ m := h2b_le
        _ < (K_thr + 1) ^ 4 := h1
        _ ≤ (2 ^ (Nat.log 2 K_thr + 1)) ^ 4 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) K_thr) 4
        _ = 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by rw [← pow_mul, mul_comm]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3; omega
  have hLmin_Kthr : L_min ≤ Nat.log 2 K_thr / C_L := by
    have hb_CL : 4 * C_L * L_min + 20 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
    have h1 : 4 * (C_L * L_min) + 20 ≤ b := by rw [← mul_assoc]; exact hb_CL
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hL_small_all : ∀ K : ℕ, 2 ^ K < 3 ^ m → 1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ m / D := by
    intro K h2Km
    have hK_lt_qm : K < 3 * m := by
      have hq_le : 3 ^ m ≤ (2 ^ 3) ^ m := Nat.pow_le_pow_left (by decide) m
      have hpow : 2 ^ K < 2 ^ (3 * m) := by rw [pow_mul]; exact h2Km.trans_le hq_le
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hK_lt_2b : K < 2 ^ (2 * b) := by
      calc K < 3 * m := hK_lt_qm
        _ ≤ 2 ^ 3 * 2 ^ (b + 1) := Nat.mul_le_mul (by decide) hm_lt.le
        _ = 2 ^ (3 + (b + 1)) := (pow_add 2 3 (b + 1)).symm
        _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlogK_le : Nat.log 2 K ≤ 2 * b := (Nat.log_mono_right hK_lt_2b.le).trans (Nat.log_pow (by decide) _).le
    have hdiv_le : Nat.log 2 K / C_L ≤ 2 * b := (Nat.div_le_self _ _).trans hlogK_le
    have hmul_le : D * (1 + W0 + 4 * (Nat.log 2 K / C_L)) ≤ m := by
      have h1 : 1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ 10 * b := by omega
      have h2 : D * (10 * b) ≤ 16 * (b * b) := by
        calc D * (10 * b) ≤ b * (10 * b) := Nat.mul_le_mul_right _ (by omega : D ≤ b)
          _ = 10 * (b * b) := by ring
          _ ≤ 16 * (b * b) := Nat.mul_le_mul_right _ (by decide)
      have h3 : 16 * (b * b) ≤ 2 ^ (b / 2 + 8) := by
        have hbb : b * b ≤ 2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2) := Nat.mul_le_mul hb_le_qpow hb_le_qpow
        have hpow : 16 * (2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2)) ≤ 2 ^ (b / 2 + 8) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.mul_le_mul_left 16 hbb).trans hpow
      exact ((Nat.mul_le_mul_left D h1).trans (h2.trans h3)).trans
        ((Nat.pow_le_pow_right (by decide) (by omega : b / 2 + 8 ≤ b)).trans h2b_le)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul_le)
  have hstage : ∀ j : ℕ, ∀ t : ℕ, t + j * (K_thr + 4) ≤ m / (2 * D) →
      ∀ ξ : ZMod (3 ^ (m - t)), ¬ 3 ∣ ξ.val →
        G (m - t) ξ ≤ (r_base ^ j + ε₂) * M_G_from G (m / D) := by
    intro j; induction j with
    | zero =>
      intro t ht ξ hξ
      have hmbot_le : m / D ≤ m - t := by
        have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
        have hdiv2 : 10 * (m / D) ≤ m :=
          (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
        omega
      have h1 : G (m - t) ξ ≤ M_G_from G (m / D) :=
        (G_le_M_G_from (by have : 1 ≤ m / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega) hξ).trans
          (M_G_from_antitone hG hbot_t₀ hmbot_le)
      exact h1.trans (by rw [pow_zero]; nlinarith only [M_G_from_nonneg hG (m / D), hε₂_nonneg])
    | succ j ih =>
      intro t ht ξ hξ
      have hm'_lo : m - m / (2 * D) ≤ m - t := by omega
      have hm'_hi : m - t ≤ m := Nat.sub_le m t
      have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
      have hdiv2 : 10 * (m / D) ≤ m :=
        (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
      have hmbot_ge2 : 2 ≤ m / D := by
        have h1 := Nat.div_le_div_right (c := D) hm_2D
        rw [Nat.mul_div_cancel _ (by omega)] at h1; exact h1
      have hmt_ge4 : max 1 t₀ + 4 ≤ m - t := by omega
      by_cases hfar : isFarQ 3 (m - t) ξ
      · have hsub0 : G (m - t) ξ ≤ (1 - ηQ 3 (1 / 2)) * ((r_base ^ j + ε₂) * M_G_from G (m / D)) :=
          G_two_step_far_le_sub_from hG (by omega) hξ hfar (fun η hη => by
            have hsub : m - t - 2 = m - (t + 2) := by omega
            have ht2 : t + 2 + j * (K_thr + 4) ≤ m / (2 * D) := by rw [Nat.succ_mul] at ht; omega
            have hih := ih (t + 2) ht2; rw [← hsub] at hih; exact hih η hη)
        have hle : (1 - ηQ 3 (1 / 2)) * ((r_base ^ j + ε₂) * M_G_from G (m / D)) ≤
            (r_base ^ (j + 1) + ε₂) * M_G_from G (m / D) := by
          have h2 : r_base * (r_base ^ j + ε₂) ≤ r_base ^ (j + 1) + ε₂ := by rw [pow_succ']; nlinarith only [hr_base_lt1, hε₂_nonneg]
          have h3 : (1 - ηQ 3 (1 / 2)) * (r_base ^ j + ε₂) ≤ r_base * (r_base ^ j + ε₂) :=
            mul_le_mul_of_nonneg_right h1subη_le (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg)
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h3.trans h2) (M_G_from_nonneg hG (m / D))
        exact hsub0.trans hle
      · obtain ⟨u, hu0, hu4q, huy⟩ := signed_rep_of_not_isFarQ odd_three_w260 (by omega) (by omega) hξ hfar
        set K : ℕ := u.natAbs.factorization 2
        by_cases hK : K ≤ K_thr
        · have hm'_ge : max 1 t₀ + K + 4 ≤ m - t := by
            have hK4 : K_thr + 4 ≤ m / (2 * D) := by
              have : 1 * (K_thr + 4) ≤ (j + 1) * (K_thr + 4) := Nat.mul_le_mul_right _ (by omega); omega
            omega
          have hsub1 : G (m - t) ξ ≤ r_sub1 * ((r_base ^ j + ε₂) * M_G_from G (m / D)) :=
            G_subcase1_from hG K (m - t) hm'_ge ξ hξ u hu0 hu4q huy rfl
              ((r_base ^ j + ε₂) * M_G_from G (m / D))
              (mul_nonneg (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg) (M_G_from_nonneg hG (m / D)))
              (fun n hn1 hn2 η hη => by
                set t' := m - n
                have ht'eq : m - t' = n := by dsimp only [t']; omega
                have ht'_le : t' + j * (K_thr + 4) ≤ m / (2 * D) := by rw [Nat.succ_mul] at ht; dsimp only [t'] at *; omega
                have hih := ih t' ht'_le; rw [ht'eq] at hih; exact hih η hη)
          rw [← mul_assoc] at hsub1
          exact hsub1.trans (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hrsub1_le (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg)).trans
              (by rw [pow_succ']; nlinarith only [hr_base_lt1, hε₂_nonneg])) (M_G_from_nonneg hG (m / D)))
        · push Not at hK
          have h2Km : 2 ^ K < 3 ^ m := by
            have h2K_le_u : 2 ^ K ≤ u.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hu0) (Nat.ordProj_dvd u.natAbs 2)
            have hqm_mono : 3 ^ (m - t) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t)
            omega
          have hL_ge : L_min ≤ Nat.log 2 K / C_L := hLmin_Kthr.trans (Nat.div_le_div_right (Nat.log_mono_right hK.le))
          have hsub2 := hsubcase2 hm_2D hm'_lo hm'_hi hξ hu0 hu4q huy rfl hL_ge (hL_small_all K h2Km)
          have hpow_le : r_base ^ (Nat.log 2 K / C_L) ≤ r_base ^ (Nat.log 2 K_thr / C_L) :=
            pow_le_pow_of_le_one hr_base_pos.le hr_base_lt1.le (Nat.div_le_div_right (Nat.log_mono_right hK.le))
          have h1 : 4 * r_base ^ (Nat.log 2 K / C_L) * M_G_from G (m / D) ≤ ε₂ * M_G_from G (m / D) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (M_G_from_nonneg hG (m / D))
          have h2 : ε₂ * M_G_from G (m / D) ≤ (r_base ^ (j + 1) + ε₂) * M_G_from G (m / D) :=
            mul_le_mul_of_nonneg_right (by linarith only [pow_nonneg hr_base_pos.le (j + 1)]) (M_G_from_nonneg hG (m / D))
          exact hsub2.trans (h1.trans h2)
  have hJ_depth : 0 + J * (K_thr + 4) ≤ m / (2 * D) := by
    have hKthr_le : K_thr ≤ 2 ^ (b / 4 + 2) := by
      have hs1 : Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := (Nat.sqrt_lt'.mpr (by
        calc m < 2 ^ (b + 1) := hm_lt
          _ ≤ 2 ^ (2 * (b / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ (b / 2 + 1)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega)).le
      exact (Nat.sqrt_lt'.mpr (by
        calc Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := hs1
          _ < 2 ^ (b / 2 + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          _ ≤ 2 ^ (2 * (b / 4 + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ (b / 4 + 2)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega)).le
    have h4_le : 4 ≤ 2 ^ (b / 4 + 2) := (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul : 2 * D * (b * (K_thr + 4)) ≤ m := by
      have hprod1 : 2 * D * b ≤ 2 ^ (b / 2 + 4) := by
        have h1 : 2 * D * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
        have h2 : b * b ≤ 2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2) := Nat.mul_le_mul hb_le_qpow hb_le_qpow
        exact (h1.trans h2).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      have hprod2 : K_thr + 4 ≤ 2 ^ (b / 4 + 3) := by
        have h2p : 2 ^ (b / 4 + 3) = 2 * 2 ^ (b / 4 + 2) := by rw [pow_succ']
        omega
      calc 2 * D * (b * (K_thr + 4)) = (2 * D * b) * (K_thr + 4) := by ring
        _ ≤ 2 ^ (b / 2 + 4) * 2 ^ (b / 4 + 3) := Nat.mul_le_mul hprod1 hprod2
        _ = 2 ^ (b / 2 + 4 + (b / 4 + 3)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ m := h2b_le
    rw [zero_add]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp only [J]; rw [mul_comm]; exact hmul)
  refine M_G_from_le_of_forall (by omega) fun ξ hξ => ?_
  have hJ_bound : G m ξ ≤ (r_base ^ J + ε₂) * M_G_from G (m / D) := by
    have := hstage J 0 hJ_depth (cast (by simp) ξ) (by simpa using hξ); simpa using this
  have hlogm_le : Real.log (m : ℝ) / Real.log 2 ≤ (J : ℝ) + 1 := by
    rw [div_le_iff₀ hlog2]
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_lt : (m : ℝ) < (2 : ℝ) ^ (J + 1))
    rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1]
  have hexp_ge : Real.log (m : ℝ) / (5 * (C_L : ℝ) * Real.log 2) ≤ ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + 2 := by
    have hJ_real : (J : ℝ) ≤ 4 * (Nat.log 2 K_thr : ℝ) + 4 := by exact_mod_cast hlogKthr_ge
    have hdiv_real : (Nat.log 2 K_thr : ℝ) ≤ (C_L : ℝ) * ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + (C_L : ℝ) := by
      have : Nat.log 2 K_thr ≤ C_L * (Nat.log 2 K_thr / C_L) + C_L := by
        have := Nat.div_add_mod (Nat.log 2 K_thr) C_L
        have := Nat.mod_lt (Nat.log 2 K_thr) (by omega : 0 < C_L); omega
      exact_mod_cast this
    have hCL_ge1 : (1 : ℝ) ≤ (C_L : ℝ) := by exact_mod_cast hCL_pos
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.log (m : ℝ) ≤ ((J : ℝ) + 1) * Real.log 2 := (div_le_iff₀ hlog2).mp hlogm_le
    have h2 : (J : ℝ) + 1 ≤ 5 * (C_L : ℝ) * (((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + 2) := by
      have hK_nn : (0 : ℝ) ≤ ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hJ_real, hdiv_real, hCL_ge1, hK_nn]
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hlog2.le]
  have hr_exp : r_base ^ (Nat.log 2 K_thr / C_L) ≤ r_base⁻¹ ^ 2 * Real.exp (-c_star * Real.log (m : ℝ)) := by
    have hrhs : Real.exp (-c_star * Real.log (m : ℝ)) =
        Real.exp ((Real.log (m : ℝ) / (5 * (C_L : ℝ) * Real.log 2)) * Real.log r_base) := by
      congr 1; dsimp only [c_star]; ring
    rw [hrhs, show r_base ^ (Nat.log 2 K_thr / C_L) = Real.exp (((Nat.log 2 K_thr / C_L : ℕ) : ℝ) * Real.log r_base) by
        rw [Real.exp_nat_mul, Real.exp_log hr_base_pos],
      show r_base⁻¹ ^ 2 = Real.exp (-2 * Real.log r_base) by
        rw [inv_pow, show (-2 : ℝ) * Real.log r_base = -((2 : ℕ) * Real.log r_base) by push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr_base_pos],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hexp_ge, hlogr_neg])
  have hrJ_le : r_base ^ J ≤ r_base ^ (Nat.log 2 K_thr / C_L) :=
    pow_le_pow_of_le_one hr_base_pos.le hr_base_lt1.le
      ((Nat.div_le_self _ _).trans (Nat.log_mono_right ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))))
  exact hJ_bound.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₁, ε₂]; linarith only [hrJ_le, hr_exp]) (M_G_from_nonneg hG (m / D)))

/-- Threshold-guarded quasi-polynomial decay for ANY `IsSyr3FKFrom t₀` family `G`:
    `G m ξ ≤ exp(c_qp * ((log (max M₀ (2 * D * t₀)))^2 - (log m)^2))` uniformly in `t₀, G, m, ξ`! -/
theorem theorem_axiomatic_syr3_from_quasipoly_decay :
    ∃ (D M₀ : ℕ) (c_qp : ℝ), 10 ≤ D ∧ 2 ≤ M₀ ∧ 0 < c_qp ∧
      ∀ (t₀ : ℕ) (G : (m : ℕ) → ZMod (3 ^ m) → ℝ), IsSyr3FKFrom t₀ G →
        ∀ m : ℕ, 2 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ 3 ∣ ξ.val →
          G m ξ ≤ Real.exp (c_qp * ((Real.log ((max M₀ (2 * D * t₀) : ℕ) : ℝ)) ^ 2 - (Real.log (m : ℝ)) ^ 2)) := by
  obtain ⟨D, B_min, C₁, c_star, hD10, hC₁, hc_star, hblock⟩ := G_block_contraction_from
  set c₁ : ℝ := c_star / 2
  have hc₁ : 0 < c₁ := half_pos hc_star
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, B_min ≤ Nat.log 2 N₁ := ⟨2 ^ B_min, by rw [Nat.log_pow (by decide : 1 < 2)]⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log (max C₁ 1) / c₁))
  set M₀ : ℕ := max (max N₁ (2 * D)) (max N₀ 2)
  have hM₀_log : B_min ≤ Nat.log 2 M₀ := hN₁.trans (Nat.log_mono_right ((le_max_left _ _).trans (le_max_left _ _)))
  have hM₀_2D : 2 * D ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hM₀_N₀ : N₀ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀_2 : 2 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  set a : ℝ := Real.log (2 * (D : ℝ))
  have ha_pos : 0 < a := Real.log_pos (by
    have hD10r : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
    linarith)
  set c_qp : ℝ := c₁ / (2 * a)
  have hc_qp : 0 < c_qp := div_pos hc₁ (by positivity)
  refine ⟨D, M₀, c_qp, hD10, hM₀_2, hc_qp, fun t₀ G hG m hm ξ hξ => ?_⟩
  set Mt : ℕ := max M₀ (2 * D * t₀)
  have hMt_M₀ : M₀ ≤ Mt := le_max_left _ _
  have hMt_t₀ : 2 * D * t₀ ≤ Mt := le_max_right _ _
  have hM_bound : ∀ n : ℕ, 2 ≤ n →
      M_G_from G n ≤ Real.exp (c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log (n : ℝ)) ^ 2)) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn2
      by_cases hbig : Mt ≤ n
      · have hn_M₀ : M₀ ≤ n := hMt_M₀.trans hbig
        have hn_2D : 2 * D ≤ n := hM₀_2D.trans hn_M₀
        have hn_Dt₀ : D * t₀ ≤ n := by
          have : D * t₀ ≤ 2 * D * t₀ := by nlinarith
          exact this.trans (hMt_t₀.trans hbig)
        have hn'_ge2 : 2 ≤ n / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hih := ih (n / D) (Nat.div_lt_self (by omega) (by omega)) hn'_ge2
        have hb := hblock t₀ G hG n (hM₀_log.trans (Nat.log_mono_right hn_M₀)) hn_Dt₀
        have hC_kill : C₁ * Real.exp (-c₁ * Real.log (n : ℝ)) ≤ 1 := by
          have hn_gt : Real.exp (Real.log (max C₁ 1) / c₁) < (n : ℝ) :=
            lt_of_lt_of_le hN₀ (by exact_mod_cast (hM₀_N₀.trans hn_M₀))
          have hlog_gt : Real.log (max C₁ 1) / c₁ < Real.log (n : ℝ) := by
            have := Real.log_lt_log (Real.exp_pos _) hn_gt; rwa [Real.log_exp] at this
          have hmul : Real.log (max C₁ 1) < c₁ * Real.log (n : ℝ) := by linarith [(div_lt_iff₀ hc₁).mp hlog_gt]
          have hC_le : C₁ ≤ Real.exp (c₁ * Real.log (n : ℝ)) :=
            (le_max_left C₁ 1).trans (by
              have h := Real.exp_le_exp.mpr hmul.le
              rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1))] at h)
          have h1 := mul_le_mul_of_nonneg_right hC_le (Real.exp_pos (-c₁ * Real.log (n : ℝ))).le
          rwa [← Real.exp_add, show c₁ * Real.log (n : ℝ) + -c₁ * Real.log (n : ℝ) = 0 by ring, Real.exp_zero] at h1
        have hstep : M_G_from G n ≤ Real.exp (-c₁ * Real.log (n : ℝ)) * M_G_from G (n / D) := by
          have hsplit_exp : C₁ * Real.exp (-c_star * Real.log (n : ℝ)) =
              (C₁ * Real.exp (-c₁ * Real.log (n : ℝ))) * Real.exp (-c₁ * Real.log (n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [c₁]; ring
          rw [hsplit_exp] at hb
          exact hb.trans (by
            calc _ ≤ 1 * Real.exp (-c₁ * Real.log (n : ℝ)) * M_G_from G (n / D) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_kill (Real.exp_pos _).le) (M_G_from_nonneg hG _)
              _ = _ := by rw [one_mul])
        have hlog_ge : Real.log (n : ℝ) - a ≤ Real.log ((n / D : ℕ) : ℝ) := by
          have hn2D : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := by
            have hnat : n ≤ (n / D) * (2 * D) := by
              have hdm := Nat.div_add_mod n D
              have hmod := Nat.mod_lt n (by omega : 0 < D)
              have hge1 : 1 ≤ n / D := by omega
              nlinarith
            rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have h1 := Real.log_le_log (by positivity) hn2D; rwa [Real.log_div hn_pos.ne' (by positivity)] at h1
        have hdiff_nn : 0 ≤ Real.log (n : ℝ) - a := by
          have := Real.log_le_log (by positivity) (by exact_mod_cast hn_2D : (2 * (D : ℝ)) ≤ (n : ℝ))
          dsimp only [a]; linarith
        have hsq_le := pow_le_pow_left₀ hdiff_nn hlog_ge 2
        have hexp_le : -c₁ * Real.log (n : ℝ) + c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log ((n / D : ℕ) : ℝ)) ^ 2) ≤
            c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log (n : ℝ)) ^ 2) := by
          have h2a : 2 * a * c_qp = c₁ := by dsimp only [c_qp]; field_simp [ha_pos.ne']
          nlinarith [sq_nonneg a]
        calc M_G_from G n ≤ Real.exp (-c₁ * Real.log (n : ℝ)) * M_G_from G (n / D) := hstep
          _ ≤ Real.exp (-c₁ * Real.log (n : ℝ)) * Real.exp (c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log ((n / D : ℕ) : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = Real.exp (-c₁ * Real.log (n : ℝ) + c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log ((n / D : ℕ) : ℝ)) ^ 2)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log (n : ℝ)) ^ 2)) := Real.exp_le_exp.mpr hexp_le
      · push Not at hbig
        have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (Mt : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hbig.le)) 2
        exact (M_G_from_le_one hG n).trans (Real.one_le_exp (mul_nonneg hc_qp.le (sub_nonneg.mpr hsq_le)))
  exact (G_le_M_G_from (by omega) hξ).trans (hM_bound m hm)

/-- Disambiguated alias for `eReal (t) = exp(2 π i t)`. -/
private noncomputable abbrev eR_w260 (t : ℝ) : ℂ :=
  Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal t

/-- Shifted-modulus phased `s`-step Syracuse Fourier transform at modulus `3^(s + t)`. -/
noncomputable def syrHatShifted (θ : ℝ) (t s : ℕ) (ξ : ZMod (3 ^ (s + t))) : ℂ :=
  ∑' w : Fin s → ℕ,
    ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR_w260 (θ * (wordSum0 w : ℝ)) *
      eQ 3 (s + t) (ξ * wordRes3 (s + t) w)

private lemma summable_syrHatShifted_term (θ : ℝ) (t s : ℕ) (ξ : ZMod (3 ^ (s + t))) :
    Summable (fun w : Fin s → ℕ =>
      ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR_w260 (θ * (wordSum0 w : ℝ)) *
        eQ 3 (s + t) (ξ * wordRes3 (s + t) w)) := by
  refine Summable.of_norm_bounded (g := fun w : Fin s → ℕ => ((2 : ℝ) ^ wordSum0 w)⁻¹)
    (summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) s).1 fun w => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_eReal, norm_eQ, mul_one, mul_one]

lemma norm_syrHatShifted_le_one (θ : ℝ) (t s : ℕ) (ξ : ZMod (3 ^ (s + t))) :
    ‖syrHatShifted θ t s ξ‖ ≤ 1 := by
  have hs := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) s
  have h1 : ‖syrHatShifted θ t s ξ‖ ≤ ∑' w : Fin s → ℕ,
      ‖((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR_w260 (θ * (wordSum0 w : ℝ)) *
        eQ 3 (s + t) (ξ * wordRes3 (s + t) w)‖ :=
    norm_tsum_le_tsum_norm (summable_syrHatShifted_term θ t s ξ).norm
  have h2 : (∑' w : Fin s → ℕ,
      ‖((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR_w260 (θ * (wordSum0 w : ℝ)) *
        eQ 3 (s + t) (ξ * wordRes3 (s + t) w)‖) = ∑' w : Fin s → ℕ, ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
    tsum_congr fun w => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_eReal, norm_eQ, mul_one, mul_one]
  rw [h2, hs.2] at h1
  norm_num at h1; exact h1

private lemma eQ_three_mul_wordRes3_w260 {m r : ℕ} (ξ : ZMod (3 ^ (m + 1))) (w : Fin r → ℕ) :
    eQ 3 (m + 1) (3 * ξ * wordRes3 (m + 1) w) =
      eQ 3 m (projHom 3 (Nat.le_succ m) ξ * wordRes3 m w) := by
  have hcast : (3 : ZMod (3 ^ (m + 1))) * ξ * wordRes3 (m + 1) w =
      ((3 : ℕ) : ZMod (3 ^ (m + 1))) * (ξ * wordRes3 (m + 1) w) := by simp [Nat.cast_ofNat]; ring
  rw [hcast, eQ_q_mul]
  congr 1
  unfold wordRes3
  rw [map_mul, map_mul, map_natCast, map_pow, projHom_invTwo odd_three_w260]

lemma syrHatShifted_succ (θ : ℝ) (t s : ℕ) (ξ : ZMod (3 ^ ((s + 1) + t))) :
    syrHatShifted θ t (s + 1) ξ =
      ∑' a : ℕ, (geomBiased (1 / 2) a : ℂ) * eR_w260 (θ * ((a + 1 : ℕ) : ℝ)) *
        eQ 3 ((s + 1) + t) (ξ * invTwo (3 ^ ((s + 1) + t)) ^ (a + 1)) *
        syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (a + 1)) := by
  let e := Fin.consEquiv (fun _ : Fin (s + 1) => ℕ)
  unfold syrHatShifted
  rw [← e.tsum_eq]
  have hs_e : Summable (fun p : ℕ × (Fin s → ℕ) =>
      ((((2 : ℝ) ^ wordSum0 (e p))⁻¹ : ℝ) : ℂ) * eR_w260 (θ * (wordSum0 (e p) : ℝ)) *
        eQ 3 ((s + 1) + t) (ξ * wordRes3 ((s + 1) + t) (e p))) :=
    (e.summable_iff (f := fun w : Fin (s + 1) → ℕ =>
      ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR_w260 (θ * (wordSum0 w : ℝ)) *
        eQ 3 ((s + 1) + t) (ξ * wordRes3 ((s + 1) + t) w))).mpr (summable_syrHatShifted_term θ t (s + 1) ξ)
  rw [hs_e.tsum_prod]
  refine tsum_congr fun a => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  change ((((2 : ℝ) ^ wordSum0 (Fin.cons a w))⁻¹ : ℝ) : ℂ) *
      eR_w260 (θ * (wordSum0 (Fin.cons a w) : ℝ)) *
      eQ 3 ((s + 1) + t) (ξ * wordRes3 ((s + 1) + t) (Fin.cons a w)) = _
  have hsum : wordSum0 (Fin.cons a w) = (a + 1) + wordSum0 w := by
    unfold wordSum0; rw [Fin.sum_univ_succ]; simp
  have hgeom : geomBiased (1 / 2) a = ((2 : ℝ) ^ (a + 1))⁻¹ := by
    unfold geomBiased; rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, pow_succ']; ring
  have hpow : ((((2 : ℝ) ^ wordSum0 (Fin.cons a w))⁻¹ : ℝ) : ℂ) =
      (geomBiased (1 / 2) a : ℂ) * ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) := by
    rw [hsum, pow_add, mul_inv, hgeom]; push_cast; rfl
  have hph : eR_w260 (θ * (wordSum0 (Fin.cons a w) : ℝ)) =
      eR_w260 (θ * ((a + 1 : ℕ) : ℝ)) * eR_w260 (θ * (wordSum0 w : ℝ)) := by
    rw [hsum, Nat.cast_add, mul_add]; exact eReal_add _ _
  have hst : (s + 1) + t = (s + t) + 1 := by omega
  have heq_char : eQ 3 ((s + 1) + t) (ξ * wordRes3 ((s + 1) + t) (Fin.cons a w)) =
      eQ 3 ((s + 1) + t) (ξ * invTwo (3 ^ ((s + 1) + t)) ^ (a + 1)) *
      eQ 3 (s + t) (shiftFreqQ 3 (s + t) (by omega) ξ (a + 1) * wordRes3 (s + t) w) := by
    rw [wordRes3_cons]
    have hmul : ξ * (invTwo (3 ^ ((s + 1) + t)) ^ (a + 1) * (1 + 3 * wordRes3 ((s + 1) + t) w)) =
        ξ * invTwo (3 ^ ((s + 1) + t)) ^ (a + 1) +
        3 * (ξ * invTwo (3 ^ ((s + 1) + t)) ^ (a + 1)) * wordRes3 ((s + 1) + t) w := by
      ring
    rw [hmul, eQ_add]
    congr 1
    -- Rewrite `(s + 1) + t` as `(s + t) + 1` via `Nat.succ_add`
    have h1 : ∀ {m : ℕ} (hm : m = (s + t) + 1) (η : ZMod (3 ^ m)),
        eQ 3 m (3 * (η * invTwo (3 ^ m) ^ (a + 1)) * wordRes3 m w) =
          eQ 3 (s + t) (shiftFreqQ 3 (s + t) (by omega) η (a + 1) * wordRes3 (s + t) w) := by
      intro m hm η; subst hm
      rw [eQ_three_mul_wordRes3_w260]
      congr 2; unfold shiftFreqQ
      rw [map_mul, map_pow, projHom_invTwo odd_three_w260]
    exact h1 hst ξ
  rw [hpow, hph, heq_char]; ring

lemma norm_syrHatShifted_one_step_le (θ : ℝ) (t s : ℕ) (ξ : ZMod (3 ^ ((s + 1) + t))) :
    ‖syrHatShifted θ t (s + 1) ξ‖ ≤
      ∑' a : ℕ, geomBiased (1 / 2) a *
        ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (a + 1))‖ := by
  rw [syrHatShifted_succ]
  have hs : Summable (fun a : ℕ =>
      ‖(geomBiased (1 / 2) a : ℂ) * eR_w260 (θ * ((a + 1 : ℕ) : ℝ)) *
        eQ 3 ((s + 1) + t) (ξ * invTwo (3 ^ ((s + 1) + t)) ^ (a + 1)) *
        syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (a + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      (summable_geomBiased half_pos_w260 half_lt_one_w260)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a),
        norm_eReal, norm_eQ, mul_one, mul_one]
    exact mul_le_of_le_one_right (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a)
      (norm_syrHatShifted_le_one θ t s _)
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr fun a => ?_))
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 a),
      norm_eReal, norm_eQ, mul_one, mul_one]

lemma norm_syrHatShifted_two_step_le (θ : ℝ) (t s : ℕ) (ξ : ZMod (3 ^ ((s + 2) + t))) :
    ‖syrHatShifted θ t (s + 2) ξ‖ ≤
      ∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
        twoStepWeightQ 3 ((s + 2) + t) ξ p.1 p.2 *
        ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (p.1 + p.2 + 2))‖ := by
  let term : ℕ × ℕ → ℂ := fun p =>
    (geomBiased (1 / 2) p.1 : ℂ) * (geomBiased (1 / 2) p.2 : ℂ) *
      eR_w260 (θ * ((p.1 + p.2 + 2 : ℕ) : ℝ)) *
      eQ 3 ((s + 2) + t) (ξ * invTwo (3 ^ ((s + 2) + t)) ^ (p.1 + 1)) *
      eQ 3 ((s + 1) + t) (shiftFreqQ 3 ((s + 1) + t) (by omega) ξ (p.1 + 1) * invTwo (3 ^ ((s + 1) + t)) ^ (p.2 + 1)) *
      syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (p.1 + p.2 + 2))
  have hnorm_term : ∀ p : ℕ × ℕ, ‖term p‖ = geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (p.1 + p.2 + 2))‖ := by
    intro p; dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 p.1),
        Real.norm_of_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 p.2),
        norm_eReal, norm_eQ, norm_eQ, mul_one, mul_one, mul_one]
  have hs := summable_geomBiased half_pos_w260 half_lt_one_w260
  have hs2 := Summable.mul_of_nonneg hs hs (geomBiased_nonneg half_pos_w260 half_lt_one_w260)
    (geomBiased_nonneg half_pos_w260 half_lt_one_w260)
  have hsumm_term_norm : Summable (fun p : ℕ × ℕ => ‖term p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => by
        rw [hnorm_term p]
        exact mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
          (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (norm_syrHatShifted_le_one θ t s _)) hs2
  have hsumm_term : Summable term := hsumm_term_norm.of_norm
  have htwo_eq : syrHatShifted θ t (s + 2) ξ = ∑' p : ℕ × ℕ, term p := by
    rw [syrHatShifted_succ θ t (s + 1) ξ, hsumm_term.tsum_prod]
    refine tsum_congr fun a => ?_
    rw [syrHatShifted_succ θ t s, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    dsimp only [term]
    have hph : eR_w260 (θ * ((a + 1 : ℕ) : ℝ)) * eR_w260 (θ * ((b + 1 : ℕ) : ℝ)) =
        eR_w260 (θ * ((a + b + 2 : ℕ) : ℝ)) := by
      rw [show eR_w260 (θ * ((a + 1 : ℕ) : ℝ)) * eR_w260 (θ * ((b + 1 : ℕ) : ℝ)) =
            eR_w260 (θ * ((a + 1 : ℕ) : ℝ) + θ * ((b + 1 : ℕ) : ℝ)) from (eReal_add _ _).symm]
      congr 1; push_cast; ring
    rw [shiftFreqQ_comp odd_three_w260]
    have hsum_ab : a + 1 + (b + 1) = a + b + 2 := by omega
    rw [hsum_ab, ← hph]; ring
  rw [htwo_eq]
  by_cases hfar : isFarQ 3 ((s + 2) + t) ξ
  · let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
    have hsplit : ∑' p : ℕ × ℕ, term p = (term (0, 1) + term (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then term p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2' : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else term p) :=
        Summable.of_norm_bounded (g := fun p => ‖term p‖) hsumm_term_norm
          (fun p => by split_ifs <;> [simp; exact le_rfl])
      have hadd : term = fun p => (if p ∈ pair then term p else 0) + (if p ∈ pair then 0 else term p) := by
        ext p; split_ifs <;> simp
      conv_lhs => rw [hadd]
      rw [hs1.tsum_add hs2', tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    have hchar_lift : ∀ a b : ℕ,
        eQ 3 ((s + 1) + t) (shiftFreqQ 3 ((s + 1) + t) (by omega) ξ (a + 1) * invTwo (3 ^ ((s + 1) + t)) ^ (b + 1)) =
          eQ 3 ((s + 2) + t) (3 * ξ * invTwo (3 ^ ((s + 2) + t)) ^ (a + b + 2)) := by
      intro a b
      have haux : ∀ {m : ℕ} (hm : m = ((s + 1) + t) + 1) (η : ZMod (3 ^ m)),
          eQ 3 ((s + 1) + t) (shiftFreqQ 3 ((s + 1) + t) (by omega) η (a + 1) * invTwo (3 ^ ((s + 1) + t)) ^ (b + 1)) =
            eQ 3 m (3 * η * invTwo (3 ^ m) ^ (a + b + 2)) := by
        intro m hm η; subst hm
        have h1 : (3 : ZMod (3 ^ (((s + 1) + t) + 1))) * η * invTwo (3 ^ (((s + 1) + t) + 1)) ^ (a + b + 2) =
            ((3 : ℕ) : ZMod (3 ^ (((s + 1) + t) + 1))) *
              (η * invTwo (3 ^ (((s + 1) + t) + 1)) ^ (a + 1) * invTwo (3 ^ (((s + 1) + t) + 1)) ^ (b + 1)) := by
          rw [show a + b + 2 = (a + 1) + (b + 1) by omega,
              pow_add (invTwo (3 ^ (((s + 1) + t) + 1))) (a + 1) (b + 1), Nat.cast_ofNat]; ring
        rw [h1, eQ_q_mul]; congr 1; unfold shiftFreqQ
        rw [map_mul, map_mul, map_pow, map_pow, projHom_invTwo odd_three_w260]
      exact haux (by omega) ξ
    have hpair_eq : term (0, 1) + term (1, 0) =
        (((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) : ℝ) : ℂ) * eR_w260 (θ * ((3 : ℕ) : ℝ)) *
          eQ 3 ((s + 2) + t) (3 * ξ * invTwo (3 ^ ((s + 2) + t)) ^ 3) *
          eQ 3 ((s + 2) + t) (ξ * invTwo (3 ^ ((s + 2) + t)) ^ 2) *
          ((1 : ℂ) + eQ 3 ((s + 2) + t) (yFreqQ 3 ((s + 2) + t) ξ)) *
          syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ 3) := by
      dsimp only [term]
      rw [hchar_lift 0 1, hchar_lift 1 0]
      have hg01 : (geomBiased (1 / 2) 0 : ℂ) * (geomBiased (1 / 2) 1 : ℂ) =
          (((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) : ℝ) : ℂ) := by unfold geomBiased; push_cast; ring
      have hg10 : (geomBiased (1 / 2) 1 : ℂ) * (geomBiased (1 / 2) 0 : ℂ) =
          (((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) : ℝ) : ℂ) := by unfold geomBiased; push_cast; ring
      rw [hg01, hg10]
      have hinv_split : ξ * invTwo (3 ^ ((s + 2) + t)) ^ 1 =
          ξ * invTwo (3 ^ ((s + 2) + t)) ^ 2 + yFreqQ 3 ((s + 2) + t) ξ := by
        unfold yFreqQ shiftFreqQ
        rw [projHom_rfl, pow_one]
        have h2 : (2 : ZMod (3 ^ ((s + 2) + t))) * invTwo (3 ^ ((s + 2) + t)) ^ 2 = invTwo (3 ^ ((s + 2) + t)) := by
          rw [sq, ← mul_assoc, two_mul_invTwo_qpow odd_three_w260, one_mul]
        calc ξ * invTwo (3 ^ ((s + 2) + t)) = ξ * (2 * invTwo (3 ^ ((s + 2) + t)) ^ 2) := by rw [h2]
          _ = ξ * invTwo (3 ^ ((s + 2) + t)) ^ 2 + ξ * invTwo (3 ^ ((s + 2) + t)) ^ 2 := by ring
      rw [show (0 + 1 : ℕ) = 1 by rfl, show (1 + 1 : ℕ) = 2 by rfl,
          show (0 + 1 + 2 : ℕ) = 3 by rfl, hinv_split, eQ_add]
      ring
    have hcos_le : |Real.cos (Real.pi * ((yFreqQ 3 ((s + 2) + t) ξ).val : ℝ) / (3 : ℝ) ^ ((s + 2) + t))| ≤ 1 - 4 * δQ 3 := by
      have hfar' : 3 ^ ((s + 2) + t) ≤ 12 * (yFreqQ 3 ((s + 2) + t) ξ).val ∧
          12 * (yFreqQ 3 ((s + 2) + t) ξ).val ≤ 11 * 3 ^ ((s + 2) + t) := hfar
      have hqmpos : (0 : ℝ) < (3 : ℝ) ^ ((s + 2) + t) := by positivity
      have hlo : Real.pi / 12 ≤ Real.pi * ((yFreqQ 3 ((s + 2) + t) ξ).val : ℝ) / (3 : ℝ) ^ ((s + 2) + t) := by
        rw [div_le_div_iff₀ (by norm_num) hqmpos]
        have h1 : (3 : ℝ) ^ ((s + 2) + t) ≤ 12 * ((yFreqQ 3 ((s + 2) + t) ξ).val : ℝ) := by exact_mod_cast hfar'.1
        nlinarith [Real.pi_pos]
      have hhi : Real.pi * ((yFreqQ 3 ((s + 2) + t) ξ).val : ℝ) / (3 : ℝ) ^ ((s + 2) + t) ≤ Real.pi - Real.pi / 12 := by
        have h1 : 12 * ((yFreqQ 3 ((s + 2) + t) ξ).val : ℝ) ≤ 11 * (3 : ℝ) ^ ((s + 2) + t) := by exact_mod_cast hfar'.2
        rw [show Real.pi - Real.pi / 12 = 11 * Real.pi / 12 by ring, div_le_div_iff₀ hqmpos (by norm_num)]
        nlinarith [Real.pi_pos]
      rw [one_sub_four_δQ_eq 3, show (4 : ℝ) * (3 : ℕ) = 12 by norm_num, abs_le]
      constructor
      · have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hhi
        rwa [Real.cos_pi_sub] at h1
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlo
    have hpair_norm : ‖term (0, 1) + term (1, 0)‖ ≤
        geomBiased (1 / 2) 0 * geomBiased (1 / 2) 1 * twoStepWeightQ 3 ((s + 2) + t) ξ 0 1 *
          ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ 3)‖ +
        geomBiased (1 / 2) 1 * geomBiased (1 / 2) 0 * twoStepWeightQ 3 ((s + 2) + t) ξ 1 0 *
          ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ 3)‖ := by
      rw [hpair_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2 * (1 - 1 / 2)),
          norm_eReal, norm_eQ, norm_eQ, mul_one, mul_one, mul_one]
      have he1 : ‖(1 : ℂ) + eQ 3 ((s + 2) + t) (yFreqQ 3 ((s + 2) + t) ξ)‖ =
          2 * |Real.cos (Real.pi * ((yFreqQ 3 ((s + 2) + t) ξ).val : ℝ) / (3 : ℝ) ^ ((s + 2) + t))| := by
        unfold eQ; rw [eReal_one_add_norm, mul_div_assoc]; rfl
      rw [he1]
      have hw01 : twoStepWeightQ 3 ((s + 2) + t) ξ 0 1 = 1 - 4 * δQ 3 := ite_eq_left ⟨hfar, Or.inl ⟨rfl, rfl⟩⟩
      have hw10 : twoStepWeightQ 3 ((s + 2) + t) ξ 1 0 = 1 - 4 * δQ 3 := ite_eq_left ⟨hfar, Or.inr ⟨rfl, rfl⟩⟩
      rw [hw01, hw10]
      have hg01 : geomBiased (1 / 2) 0 * geomBiased (1 / 2) 1 = (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) := by unfold geomBiased; norm_num
      have hg10 : geomBiased (1 / 2) 1 * geomBiased (1 / 2) 0 = (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) := by unfold geomBiased; norm_num
      rw [hg01, hg10]
      nlinarith [norm_nonneg (syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ 3))]
    let rhs : ℕ × ℕ → ℝ := fun p => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 ((s + 2) + t) ξ p.1 p.2 * ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (p.1 + p.2 + 2))‖
    have hsumm_rhs : Summable rhs :=
      Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
          (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (norm_nonneg _))
        (fun p => by
          have h1 : twoStepWeightQ 3 ((s + 2) + t) ξ p.1 p.2 *
              ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (p.1 + p.2 + 2))‖ ≤ 1 :=
            (mul_le_of_le_one_left (norm_nonneg _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans
              (norm_syrHatShifted_le_one θ t s _)
          calc rhs p = (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) *
                (twoStepWeightQ 3 ((s + 2) + t) ξ p.1 p.2 *
                  ‖syrHatShifted θ t s (shiftFreqQ 3 (s + t) (by omega) ξ (p.1 + p.2 + 2))‖) := by dsimp only [rhs]; ring
            _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
                (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) h1) hs2
    have hrhs_split : ∑' p : ℕ × ℕ, rhs p = (rhs (0, 1) + rhs (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then rhs p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2' : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else rhs p) :=
        Summable.of_nonneg_of_le (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (mul_nonneg
          (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _) (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _))
          (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (norm_nonneg _))
          (fun p => by split_ifs; exact mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)
            (geomBiased_nonneg half_pos_w260 half_lt_one_w260 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (norm_nonneg _); exact le_rfl) hsumm_rhs
      have hadd : rhs = fun p => (if p ∈ pair then rhs p else 0) + (if p ∈ pair then 0 else rhs p) := by
        ext p; split_ifs <;> simp
      conv_lhs => rw [hadd]
      rw [hs1.tsum_add hs2', tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    have hrest : ‖∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p‖ ≤ ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hs_norm : Summable (fun p : ℕ × ℕ => ‖if p ∈ pair then (0 : ℂ) else term p‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by split_ifs <;> [simp; exact le_rfl]) hsumm_term_norm
      refine (norm_tsum_le_tsum_norm hs_norm).trans (le_of_eq (tsum_congr fun p => ?_))
      by_cases hp : p ∈ pair
      · simp [hp]
      · rw [ite_eq_right hp, ite_eq_right hp, hnorm_term p]
        have hnot : ¬ (isFarQ 3 ((s + 2) + t) ξ ∧ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0))) := by
          rintro ⟨_, h⟩; apply hp
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
        dsimp only [rhs]; unfold twoStepWeightQ; rw [ite_eq_right hnot, mul_one]
    rw [hsplit, hrhs_split]
    exact (norm_add_le _ _).trans (add_le_add hpair_norm hrest)
  · refine (norm_tsum_le_tsum_norm hsumm_term_norm).trans (le_of_eq (tsum_congr fun p => ?_))
    rw [hnorm_term p]
    have h1 : twoStepWeightQ 3 ((s + 2) + t) ξ p.1 p.2 = 1 := ite_eq_right (fun h => hfar h.1)
    rw [h1, mul_one]

/-- Shifted-modulus phased amplitude `G_shifted θ t m ξ = ‖syrHatShifted θ t (m - t) ξ‖` for `m ≥ t`,
    and `1` for `m < t`. -/
noncomputable def G_shifted (θ : ℝ) (t : ℕ) (m : ℕ) (ξ : ZMod (3 ^ m)) : ℝ :=
  if h : t ≤ m then
    ‖syrHatShifted θ t (m - t) (cast (congrArg (fun k => ZMod (3 ^ k)) (by omega)) ξ)‖
  else 1

lemma G_shifted_add (θ : ℝ) (t s : ℕ) (ξ : ZMod (3 ^ (s + t))) :
    G_shifted θ t (s + t) ξ = ‖syrHatShifted θ t s ξ‖ := by
  unfold G_shifted
  have h : t ≤ s + t := Nat.le_add_left t s
  rw [dite_eq_left h]
  have hcast : ∀ {a b : ℕ} (hab : a = b) (η : ZMod (3 ^ (a + t))),
      ‖syrHatShifted θ t b (cast (congrArg (fun k => ZMod (3 ^ k)) (by omega)) η)‖ =
        ‖syrHatShifted θ t a η‖ := by
    intro a b hab η; subst hab; rfl
  exact hcast (by omega) ξ

lemma isSyr3FKFrom_G_shifted (θ : ℝ) (t : ℕ) : IsSyr3FKFrom (max 1 t) (G_shifted θ t) where
  nonneg m ξ := by unfold G_shifted; split_ifs <;> [exact norm_nonneg _; exact zero_le_one]
  le_one m ξ := by unfold G_shifted; split_ifs <;> [exact norm_syrHatShifted_le_one θ t _ _; exact le_rfl]
  step1 m hm ξ := by
    set s : ℕ := m - t
    have hm_eq : m = s + t := by dsimp only [s]; omega
    have haux : ∀ {m' : ℕ} (hm' : m' = s + t) (η : ZMod (3 ^ (m' + 1))),
        G_shifted θ t (m' + 1) η ≤
          ∑' a : ℕ, geomBiased (1 / 2) a * G_shifted θ t m' (shiftFreqQ 3 m' (Nat.le_succ m') η (a + 1)) := by
      intro m' hm' η; subst hm'
      have h1 : ∀ {k : ℕ} (hk : k = (s + 1) + t) (ζ : ZMod (3 ^ k)),
          G_shifted θ t k ζ ≤
            ∑' a : ℕ, geomBiased (1 / 2) a * G_shifted θ t (s + t) (shiftFreqQ 3 (s + t) (by omega) ζ (a + 1)) := by
        intro k hk ζ; subst hk
        rw [G_shifted_add]
        simp_rw [G_shifted_add]
        exact norm_syrHatShifted_one_step_le θ t s ζ
      exact h1 (by omega) η
    exact haux hm_eq ξ
  step2 m hm ξ := by
    set s : ℕ := m - t
    have hm_eq : m = s + t := by dsimp only [s]; omega
    have haux : ∀ {m' : ℕ} (hm' : m' = s + t) (η : ZMod (3 ^ (m' + 2))),
        G_shifted θ t (m' + 2) η ≤
          ∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
            twoStepWeightQ 3 (m' + 2) η p.1 p.2 *
            G_shifted θ t m' (shiftFreqQ 3 m' (by omega) η (p.1 + p.2 + 2)) := by
      intro m' hm' η; subst hm'
      have h1 : ∀ {k : ℕ} (hk : k = (s + 2) + t) (ζ : ZMod (3 ^ k)),
          G_shifted θ t k ζ ≤
            ∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
              twoStepWeightQ 3 k ζ p.1 p.2 *
              G_shifted θ t (s + t) (shiftFreqQ 3 (s + t) (by omega) ζ (p.1 + p.2 + 2)) := by
        intro k hk ζ; subst hk
        rw [G_shifted_add]
        simp_rw [G_shifted_add]
        exact norm_syrHatShifted_two_step_le θ t s ζ
      exact h1 (by omega) η
    exact haux hm_eq ξ

private lemma quasipoly_to_superpoly_w260 {A K_t D M₀ t s : ℕ} {c_qp val : ℝ}
    (hM₀_2 : 2 ≤ M₀) (hc_qp : 0 < c_qp) (hs : 1 ≤ s) (hts : t ^ 2 ≤ K_t * s)
    (hsmall : max 4 (max (M₀ ^ 2) ((2 * D * (K_t + 1)) ^ 4)) ≤ s)
    (hqp : val ≤ Real.exp (c_qp * ((Real.log ((max M₀ (2 * D * max 1 t) : ℕ) : ℝ)) ^ 2 -
        (Real.log ((s + t : ℕ) : ℝ)) ^ 2))) :
    val ≤ max (((max 4 (max (M₀ ^ 2) ((2 * D * (K_t + 1)) ^ 4)) : ℕ) : ℝ) ^ A)
      (Real.exp ((A : ℝ) ^ 2 / (4 * ((7 / 16 : ℝ) * c_qp)))) / (s : ℝ) ^ A := by
  set K_lin : ℕ := 2 * D * (K_t + 1)
  set S_cut : ℕ := max 4 (max (M₀ ^ 2) (K_lin ^ 4))
  set c_eff : ℝ := (7 / 16 : ℝ) * c_qp
  have hc_eff : 0 < c_eff := by positivity
  set C_big : ℝ := Real.exp ((A : ℝ) ^ 2 / (4 * c_eff))
  set C : ℝ := max ((S_cut : ℝ) ^ A) C_big
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  set m : ℕ := s + t
  have hm_ge_s : s ≤ m := Nat.le_add_right s t
  have hm_ge2 : 2 ≤ m := by have : 4 ≤ S_cut := le_max_left _ _; omega
  set Mt : ℕ := max M₀ (2 * D * max 1 t)
  have hMt_pow : Mt ^ 4 ≤ m ^ 3 := by
    have hM0_le : M₀ ^ 4 ≤ m ^ 3 := by
      have hM02 : M₀ ^ 2 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsmall
      have hM02m : M₀ ^ 2 ≤ m := hM02.trans hm_ge_s
      have h4 : M₀ ^ 4 = M₀ ^ 2 * M₀ ^ 2 := by ring
      have hm1 : 1 ≤ m := by omega
      calc M₀ ^ 4 = M₀ ^ 2 * M₀ ^ 2 := h4
        _ ≤ m * m := Nat.mul_le_mul hM02m hM02m
        _ = m ^ 2 * 1 := by ring
        _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm1
        _ = m ^ 3 := by ring
    have ht_le : (2 * D * max 1 t) ^ 4 ≤ m ^ 3 := by
      have hK4 : K_lin ^ 4 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsmall
      have hmax_sq : (max 1 t) ^ 2 ≤ (K_t + 1) * s := by
        rcases le_or_gt 1 t with h1 | h1
        · rw [max_eq_right h1]; nlinarith
        · have ht0 : t = 0 := by omega
          subst ht0; simp only [max_eq_left (Nat.zero_le 1), one_pow]; nlinarith
      have hmax4 : (max 1 t) ^ 4 ≤ (K_t + 1) ^ 2 * s ^ 2 := by
        have : (max 1 t) ^ 4 = ((max 1 t) ^ 2) ^ 2 := by ring
        rw [this]
        calc ((max 1 t) ^ 2) ^ 2 ≤ ((K_t + 1) * s) ^ 2 := Nat.pow_le_pow_left hmax_sq 2
          _ = (K_t + 1) ^ 2 * s ^ 2 := by ring
      have h2D_le : (2 * D) ^ 4 * (K_t + 1) ^ 2 ≤ K_lin ^ 4 := by
        dsimp only [K_lin]; rw [mul_pow (2 * D) (K_t + 1) 4]
        have h1 : (K_t + 1) ^ 2 ≤ (K_t + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        exact Nat.mul_le_mul_left _ h1
      calc (2 * D * max 1 t) ^ 4 = (2 * D) ^ 4 * (max 1 t) ^ 4 := by ring
        _ ≤ (2 * D) ^ 4 * ((K_t + 1) ^ 2 * s ^ 2) := Nat.mul_le_mul_left _ hmax4
        _ = ((2 * D) ^ 4 * (K_t + 1) ^ 2) * s ^ 2 := by ring
        _ ≤ K_lin ^ 4 * s ^ 2 := Nat.mul_le_mul_right _ h2D_le
        _ ≤ s * s ^ 2 := Nat.mul_le_mul_right _ hK4
        _ = s ^ 3 := by ring
        _ ≤ m ^ 3 := Nat.pow_le_pow_left hm_ge_s 3
    dsimp only [Mt]
    rcases le_total M₀ (2 * D * max 1 t) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  have hMt_pos : (0 : ℝ) < (Mt : ℝ) := by exact_mod_cast (by omega : 0 < Mt)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_Mt : Real.log (Mt : ℝ) ≤ (3 / 4 : ℝ) * Real.log (m : ℝ) := by
    have h1 : ((Mt : ℝ) ^ 4) ≤ ((m : ℝ) ^ 3) := by exact_mod_cast hMt_pow
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2; linarith only [h2]
  have hlog_Mt_nn : 0 ≤ Real.log (Mt : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Mt))
  have hsq_diff : (Real.log (Mt : ℝ)) ^ 2 - (Real.log (m : ℝ)) ^ 2 ≤ -(7 / 16 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ hlog_Mt_nn hlog_Mt 2
    nlinarith only [hsq]
  have hsq_comp : -c_eff * (Real.log (m : ℝ)) ^ 2 ≤ (A : ℝ) ^ 2 / (4 * c_eff) - (A : ℝ) * Real.log (m : ℝ) := by
    have hid : (A : ℝ) ^ 2 / (4 * c_eff) - (A : ℝ) * Real.log (m : ℝ) - (-c_eff * (Real.log (m : ℝ)) ^ 2) =
        (2 * c_eff * Real.log (m : ℝ) - (A : ℝ)) ^ 2 / (4 * c_eff) := by field_simp [hc_eff.ne']; ring
    have hnn : 0 ≤ (2 * c_eff * Real.log (m : ℝ) - (A : ℝ)) ^ 2 / (4 * c_eff) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith only [hid, hnn]
  have hexp_mA : Real.exp (-(A : ℝ) * Real.log (m : ℝ)) = ((m : ℝ) ^ A)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  calc val
      ≤ Real.exp (c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log (m : ℝ)) ^ 2)) := hqp
    _ ≤ Real.exp (-c_eff * (Real.log (m : ℝ)) ^ 2) :=
        Real.exp_le_exp.mpr (by dsimp only [c_eff]; nlinarith only [hc_qp, hsq_diff])
    _ ≤ Real.exp ((A : ℝ) ^ 2 / (4 * c_eff) + -(A : ℝ) * Real.log (m : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [hsq_comp])
    _ = C_big / (m : ℝ) ^ A := by
        dsimp only [C_big]; rw [Real.exp_add, hexp_mA, ← div_eq_mul_inv]
    _ ≤ C / (m : ℝ) ^ A := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ C / (s : ℝ) ^ A := div_le_div_of_nonneg_left hC_pos.le (by positivity)
        (pow_le_pow_left₀ hs_pos.le (by exact_mod_cast hm_ge_s) A)

/-- **Theorem 1 (`theorem_shifted_modulus_phased_superpoly_decay`):**
    100% unconditional uniform super-polynomial shifted-modulus phased Fourier decay at
    modulus `3^(s + t)`: for every `A, K_t : ℕ`, there exists `C > 0` such that for EVERY
    phase `θ : ℝ`, EVERY `1 ≤ s`, EVERY shift `t` with `t^2 ≤ K_t * s`, and EVERY primitive
    frequency `ξ : ZMod (3^(s + t))` (`¬ 3 ∣ ξ.val`),
    `‖syrHatShifted θ t s ξ‖ ≤ C / s^A`. -/
theorem theorem_shifted_modulus_phased_superpoly_decay (A K_t : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (θ : ℝ) (t s : ℕ), 1 ≤ s → t ^ 2 ≤ K_t * s →
        ∀ ξ : ZMod (3 ^ (s + t)), ¬ 3 ∣ ξ.val →
          ‖syrHatShifted θ t s ξ‖ ≤ C / (s : ℝ) ^ A := by
  obtain ⟨D, M₀, c_qp, _hD10, hM₀_2, hc_qp, hqp⟩ := theorem_axiomatic_syr3_from_quasipoly_decay
  let S_cut : ℕ := max 4 (max (M₀ ^ 2) ((2 * D * (K_t + 1)) ^ 4))
  let C : ℝ := max ((S_cut : ℝ) ^ A) (Real.exp ((A : ℝ) ^ 2 / (4 * ((7 / 16 : ℝ) * c_qp))))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C, hC_pos, fun θ t s hs hts ξ hξ => ?_⟩
  by_cases hsmall : s < S_cut
  · have hs_le : (s : ℝ) ^ A ≤ (S_cut : ℝ) ^ A :=
      pow_le_pow_left₀ (Nat.cast_nonneg s) (by exact_mod_cast hsmall.le) A
    have h1_le : 1 ≤ C / (s : ℝ) ^ A := by
      rw [one_le_div (by exact_mod_cast (by positivity : 0 < s ^ A))]
      exact hs_le.trans (le_max_left _ _)
    exact (norm_syrHatShifted_le_one θ t s ξ).trans h1_le
  · push Not at hsmall
    have hm_ge2 : 2 ≤ s + t := by
      have : 4 ≤ S_cut := le_max_left _ _; omega
    have hqp_val : ‖syrHatShifted θ t s ξ‖ ≤
        Real.exp (c_qp * ((Real.log ((max M₀ (2 * D * max 1 t) : ℕ) : ℝ)) ^ 2 - (Real.log ((s + t : ℕ) : ℝ)) ^ 2)) := by
      have h := hqp (max 1 t) (G_shifted θ t) (isSyr3FKFrom_G_shifted θ t) (s + t) hm_ge2 ξ hξ
      rwa [G_shifted_add] at h
    exact quasipoly_to_superpoly_w260 hM₀_2 hc_qp hs hts hsmall hqp_val

end Section1ShiftedPhasedFourierDecay

/-! ============================================================================================
## SECTION 2: Theorem 2 — Unnormalized Fixed-Sum Shifted-Modulus Slice Fourier Decay
## (Elementary Discrete Fourier Inversion — ZERO Division by `P(S_s = B)`!)
============================================================================================ -/

section Section2ShiftedSliceFourierDecay

/-- Unnormalized fixed-sum `s`-step Syracuse slice Fourier transform at shifted modulus `3^(s + t)`:
    `syrSliceHatShifted t s B ξ = ∑_{w : Fin s → ℕ, wordSum0 w = B} 2^{-B} eQ 3 (s+t) (ξ * wordRes3 (s+t) w)`. -/
noncomputable def syrSliceHatShifted (t s B : ℕ) (ξ : ZMod (3 ^ (s + t))) : ℂ :=
  ∑' w : Fin s → ℕ,
    if wordSum0 w = B then
      ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w)
    else 0

/-- Finite-sum representation of `syrSliceHatShifted` over `sliceFinset s B`. -/
lemma syrSliceHatShifted_eq_sum (t s B : ℕ) (ξ : ZMod (3 ^ (s + t))) :
    syrSliceHatShifted t s B ξ =
      ∑ w ∈ sliceFinset s B,
        ((((2 : ℝ) ^ B)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w) := by
  unfold syrSliceHatShifted
  rw [tsum_eq_sum (s := sliceFinset s B) (fun w hw => ite_eq_right (fun heq => hw (mem_sliceFinset_iff.mpr heq)))]
  refine Finset.sum_congr rfl fun w hw => ?_
  have heq : wordSum0 w = B := mem_sliceFinset_iff.mp hw
  rw [ite_eq_left heq, heq]

/-- Discrete root-of-unity orthogonality on `Finset.range N`. -/
private lemma discrete_fourier_ortho_w260 {N : ℕ} (hN : 1 ≤ N) (d : ℤ) :
    ((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N, eR_w260 ((j : ℝ) * (d : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ d then 1 else 0 := by
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set ζ : ℂ := eR_w260 ((d : ℝ) / (N : ℝ))
  have hpow : ∀ j : ℕ, eR_w260 ((j : ℝ) * (d : ℝ) / (N : ℝ)) = ζ ^ j := fun j => by
    dsimp only [ζ]; unfold eR_w260 Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hd : (N : ℤ) ∣ d
  · rw [ite_eq_left hd]
    obtain ⟨k, rfl⟩ := hd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hdiv : (((N : ℤ) * k : ℤ) : ℝ) / (N : ℝ) = (k : ℝ) := by push_cast; field_simp [hNpos.ne']
      rw [hdiv, show (k : ℝ) = 0 + (k : ℤ) by simp]
      exact (eReal_add_int 0 k).trans eReal_zero
    simp [hζ1, hNne]
  · rw [ite_eq_right hd]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1; unfold eR_w260 Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : 2 * Real.pi * ((d : ℝ) / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have h2 : (((2 * Real.pi * ((d : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
            ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
          push_cast at hk ⊢; linear_combination hk
        exact_mod_cast mul_right_cancel₀ hI h2
      have hdk : (d : ℝ) = (N : ℝ) * (k : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have h1 : (d : ℝ) / (N : ℝ) = (k : ℝ) := mul_left_cancel₀ hpi (by linarith)
        linarith [(div_eq_iff hNpos.ne').mp h1]
      have hdk_int : d = (N : ℤ) * k := by exact_mod_cast hdk
      exact hd ⟨k, hdk_int⟩
    have hζN : ζ ^ N = 1 := by
      rw [← hpow N]
      have hdiv : (N : ℝ) * (d : ℝ) / (N : ℝ) = 0 + (d : ℤ) := by field_simp [hNpos.ne']; ring
      rw [hdiv]
      exact (eReal_add_int 0 d).trans eReal_zero
    rw [geom_sum_eq hζ_ne1, hζN, sub_self, zero_div, mul_zero]

/-- Elementary discrete Fourier inversion for shifted-modulus fixed-sum slices:
    if `∀ θ, ‖syrHatShifted θ t s ξ‖ ≤ Bnd`, then `∀ B, ‖syrSliceHatShifted t s B ξ‖ ≤ Bnd`! -/
lemma norm_syrSliceHatShifted_le_of_phased_le {t s : ℕ} {ξ : ZMod (3 ^ (s + t))} {Bnd : ℝ}
    (hB : ∀ θ : ℝ, ‖syrHatShifted θ t s ξ‖ ≤ Bnd) (B : ℕ) :
    ‖syrSliceHatShifted t s B ξ‖ ≤ Bnd := by
  have hbound_N : ∀ N : ℕ, B + 1 ≤ N →
      ‖syrSliceHatShifted t s B ξ‖ ≤ Bnd + (3 : ℝ) ^ s * ((2 / 3 : ℝ) ^ N) := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let avg : ℂ := ((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N,
      eR_w260 (-((j : ℝ) * (B : ℝ) / (N : ℝ))) * syrHatShifted ((j : ℝ) / (N : ℝ)) t s ξ
    have havg_le : ‖avg‖ ≤ Bnd := by
      dsimp only [avg]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 : ‖∑ j ∈ Finset.range N, eR_w260 (-((j : ℝ) * (B : ℝ) / (N : ℝ))) *
          syrHatShifted ((j : ℝ) / (N : ℝ)) t s ξ‖ ≤ ∑ _j ∈ Finset.range N, Bnd := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_eReal, one_mul]; exact hB _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      calc (N : ℝ)⁻¹ * ‖_‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Bnd) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Bnd := by field_simp [hNpos.ne']
    have havg_eq : avg = ∑' w : Fin s → ℕ,
        if (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B : ℤ)) then
          ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w)
        else 0 := by
      dsimp only [avg, syrHatShifted]
      have hterm_s : ∀ j ∈ Finset.range N, Summable (fun w : Fin s → ℕ =>
          eR_w260 (-((j : ℝ) * (B : ℝ) / (N : ℝ))) *
            (((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR_w260 (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) *
              eQ 3 (s + t) (ξ * wordRes3 (s + t) w))) := fun j _ =>
        (summable_syrHatShifted_term ((j : ℝ) / (N : ℝ)) t s ξ).mul_left _
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum hterm_s, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      have hfactor : (∑ j ∈ Finset.range N, eR_w260 (-((j : ℝ) * (B : ℝ) / (N : ℝ))) *
            (((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR_w260 (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) *
              eQ 3 (s + t) (ξ * wordRes3 (s + t) w))) =
          (∑ j ∈ Finset.range N, eR_w260 ((j : ℝ) * (((wordSum0 w : ℤ) - (B : ℤ) : ℤ) : ℝ) / (N : ℝ))) *
            (((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        have hph : eR_w260 (-((j : ℝ) * (B : ℝ) / (N : ℝ))) * eR_w260 (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) =
            eR_w260 ((j : ℝ) * (((wordSum0 w : ℤ) - (B : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
          rw [show eR_w260 (-((j : ℝ) * (B : ℝ) / (N : ℝ))) * eR_w260 (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) =
                eR_w260 (-((j : ℝ) * (B : ℝ) / (N : ℝ)) + ((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) from (eReal_add _ _).symm]
          congr 1; push_cast; ring
        rw [← hph]; ring
      rw [hfactor, ← mul_assoc, discrete_fourier_ortho_w260 hN1]
      split_ifs <;> simp
    have hs_div : Summable (fun w : Fin s → ℕ =>
        if (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B : ℤ)) then
          ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w) else 0) :=
      Summable.of_norm_bounded (g := fun w : Fin s → ℕ => ((2 : ℝ) ^ wordSum0 w)⁻¹)
        (summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) s).1 fun w => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
          · simp
    have hs_sl : Summable (fun w : Fin s → ℕ =>
        if wordSum0 w = B then ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w) else 0) :=
      Summable.of_norm_bounded (g := fun w : Fin s → ℕ => ((2 : ℝ) ^ wordSum0 w)⁻¹)
        (summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) s).1 fun w => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
          · simp
    have hdiff_le : ‖avg - syrSliceHatShifted t s B ξ‖ ≤ (3 : ℝ) ^ s * ((2 / 3 : ℝ) ^ N) := by
      rw [havg_eq, syrSliceHatShifted, ← hs_div.tsum_sub hs_sl]
      have hs43 := summable_and_tsum_inv_pow_wordSum0 (s := 4 / 3) (by norm_num) s
      have hterm_le : ∀ w : Fin s → ℕ,
          ‖(if (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B : ℤ)) then
              ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w) else 0) -
           (if wordSum0 w = B then
              ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w) else 0)‖ ≤
          ((2 / 3 : ℝ) ^ N) * ((4 / 3 : ℝ) ^ wordSum0 w)⁻¹ := by
        intro w
        by_cases heq : wordSum0 w = B
        · have hd : (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B : ℤ)) := by rw [heq, sub_self]; exact dvd_zero _
          rw [ite_eq_left hd, ite_eq_left heq, sub_self, norm_zero]; positivity
        · rw [ite_eq_right heq, sub_zero]
          by_cases hd : (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B : ℤ))
          · rw [ite_eq_left hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
            have hgeN : N ≤ wordSum0 w := by
              obtain ⟨k, hk⟩ := hd
              have hk_pos : 1 ≤ k := by
                by_contra hlt; push Not at hlt
                have hk0 : k ≤ 0 := by omega
                rcases eq_or_lt_of_le hk0 with rfl | hneg
                · omega
                · have hk_neg1 : k ≤ -1 := by omega
                  have hN_int : (0 : ℤ) < (N : ℤ) := by omega
                  have hprod : (N : ℤ) * k ≤ -(N : ℤ) := by nlinarith
                  omega
              have hN_int : (0 : ℤ) < (N : ℤ) := by omega
              have hprod : (N : ℤ) ≤ (N : ℤ) * k := by nlinarith
              omega
            have hpow_le : (3 / 2 : ℝ) ^ N ≤ (3 / 2 : ℝ) ^ wordSum0 w := pow_le_pow_right₀ (by norm_num) hgeN
            have hinv : ((2 : ℝ) ^ wordSum0 w)⁻¹ = ((3 / 2 : ℝ) ^ wordSum0 w)⁻¹ * ((4 / 3 : ℝ) ^ wordSum0 w)⁻¹ := by
              rw [← mul_inv, ← mul_pow]; norm_num
            rw [hinv]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (2 / 3 : ℝ) ^ N = ((3 / 2 : ℝ) ^ N)⁻¹ := by rw [← inv_pow]; norm_num
            rw [this]
            exact inv_anti₀ (by positivity) hpow_le
          · rw [ite_eq_right hd, norm_zero]; positivity
      have hs_diff : Summable (fun w : Fin s → ℕ =>
          ‖(if (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B : ℤ)) then
              ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w) else 0) -
           (if wordSum0 w = B then
              ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (ξ * wordRes3 (s + t) w) else 0)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hs43.1.mul_left _)
      calc ‖∑' w : Fin s → ℕ, _‖ ≤ ∑' w : Fin s → ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs_diff
        _ ≤ ∑' w : Fin s → ℕ, ((2 / 3 : ℝ) ^ N) * ((4 / 3 : ℝ) ^ wordSum0 w)⁻¹ :=
            Summable.tsum_le_tsum hterm_le hs_diff (hs43.1.mul_left _)
        _ = ((2 / 3 : ℝ) ^ N) * (((4 / 3 : ℝ) - 1)⁻¹ ^ s) := by rw [tsum_mul_left, hs43.2]
        _ = (3 : ℝ) ^ s * ((2 / 3 : ℝ) ^ N) := by norm_num; ring
    have htri : ‖syrSliceHatShifted t s B ξ‖ ≤ ‖avg‖ + ‖avg - syrSliceHatShifted t s B ξ‖ := by
      have : syrSliceHatShifted t s B ξ = avg - (avg - syrSliceHatShifted t s B ξ) := by ring
      calc ‖syrSliceHatShifted t s B ξ‖ = ‖avg - (avg - syrSliceHatShifted t s B ξ)‖ := by conv_lhs => rw [this]
        _ ≤ ‖avg‖ + ‖avg - syrSliceHatShifted t s B ξ‖ := norm_sub_le _ _
    linarith
  by_contra hlt; push Not at hlt
  set ε : ℝ := ‖syrSliceHatShifted t s B ξ‖ - Bnd
  have hε_pos : 0 < ε := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ s))
    (by norm_num : (2 / 3 : ℝ) < 1)
  set N : ℕ := max (B + 1) N₀
  have h1 := hbound_N N (le_max_left _ _)
  have hpow : (2 / 3 : ℝ) ^ N ≤ (2 / 3 : ℝ) ^ N₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
  have h2 : (3 : ℝ) ^ s * ((2 / 3 : ℝ) ^ N) < ε := by
    calc (3 : ℝ) ^ s * ((2 / 3 : ℝ) ^ N) ≤ (3 : ℝ) ^ s * ((2 / 3 : ℝ) ^ N₀) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ < (3 : ℝ) ^ s * (ε / (3 : ℝ) ^ s) := mul_lt_mul_of_pos_left hN₀ (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  linarith

/-- **Theorem 2 (`theorem_shifted_modulus_slice_superpoly_decay`):**
    100% unconditional uniform super-polynomial fixed-sum shifted-modulus slice Fourier decay
    at modulus `3^(s + t)`: for every `A, K_t : ℕ`, there exists `C > 0` such that for EVERY
    `1 ≤ s`, EVERY shift `t` with `t^2 ≤ K_t * s`, EVERY sum `B : ℕ`, and EVERY primitive
    frequency `ξ : ZMod (3^(s + t))` (`¬ 3 ∣ ξ.val`),
    `‖syrSliceHatShifted t s B ξ‖ ≤ C / s^A`. -/
theorem theorem_shifted_modulus_slice_superpoly_decay (A K_t : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t s B : ℕ), 1 ≤ s → t ^ 2 ≤ K_t * s →
        ∀ ξ : ZMod (3 ^ (s + t)), ¬ 3 ∣ ξ.val →
          ‖syrSliceHatShifted t s B ξ‖ ≤ C / (s : ℝ) ^ A := by
  obtain ⟨C, hC, hph⟩ := theorem_shifted_modulus_phased_superpoly_decay A K_t
  exact ⟨C, hC, fun t s B hs hts ξ hξ =>
    norm_syrSliceHatShifted_le_of_phased_le (fun θ => hph θ t s hs hts ξ hξ) B⟩

end Section2ShiftedSliceFourierDecay


private lemma sliceProb_nonneg_w260 (q B : ℕ) : 0 ≤ sliceProb q B :=
  Finset.sum_nonneg fun _ _ => by positivity

/-! ============================================================================================
## SECTION 3: Harmonic Analysis on `ZMod (3^N)`, Per-Sum `L^2`, NegBin Tails, & Theorem 3 (`Term B`)
============================================================================================ -/

section Section3HarmonicAndTermB

/-- Normalized `L^1` norm on `ZMod (3^N)`. -/
noncomputable def l1Norm (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), |f x|

/-- Normalized `L^2` norm squared on `ZMod (3^N)`. -/
noncomputable def l2NormSq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (f x) ^ 2

/-- Level-`N` Fourier transform on `ZMod (3^N)` using `eQ 3 N`. -/
noncomputable def fourier3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) : ℂ :=
  ((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod (3 ^ N), (f x : ℂ) * eQ 3 N (ξ * x)

/-- Conditional expectation `E[f | F_m]` from `ZMod (3^N)` onto `ZMod (3^m)` (`m ≤ N`). -/
noncomputable def condExp3 {m N : ℕ} (h : m ≤ N) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ m)) : ℝ :=
  ((3 : ℝ) ^ (N - m))⁻¹ *
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => projHom 3 h x = y), f x

lemma l1Norm_nonneg (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : 0 ≤ l1Norm N f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma l2NormSq_nonneg (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : 0 ≤ l2NormSq N f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma l1Norm_add_le (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) :
    l1Norm N (fun x => f x + g x) ≤ l1Norm N f + l1Norm N g := by
  unfold l1Norm
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => abs_add_le (f x) (g x)) (by positivity)

lemma l1Norm_sub_le (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) :
    l1Norm N (fun x => f x - g x) ≤ l1Norm N f + l1Norm N g := by
  have h := l1Norm_add_le N f (fun x => -g x)
  have hneg : l1Norm N (fun x => -g x) = l1Norm N g := by unfold l1Norm; simp_rw [abs_neg]
  simpa [sub_eq_add_neg, hneg] using h

lemma l1Norm_sum_le {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → ZMod (3 ^ N) → ℝ) :
    l1Norm N (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l1Norm N (f i) := by
  unfold l1Norm
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma l1Norm_smul (N : ℕ) (c : ℝ) (f : ZMod (3 ^ N) → ℝ) :
    l1Norm N (fun x => c * f x) = |c| * l1Norm N f := by
  unfold l1Norm
  simp_rw [abs_mul, ← Finset.mul_sum]; ring

lemma l1Norm_le_sqrt_l2NormSq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    l1Norm N f ≤ Real.sqrt (l2NormSq N f) := by
  rw [Real.le_sqrt (l1Norm_nonneg N f) (l2NormSq_nonneg N f)]
  unfold l1Norm l2NormSq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (ZMod (3 ^ N))))
    (f := fun _ => (1 : ℝ)) (g := fun x => |f x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  calc (((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), |f x|) ^ 2
      = (((3 : ℝ) ^ N)⁻¹) ^ 2 * (∑ x : ZMod (3 ^ N), |f x|) ^ 2 := mul_pow _ _ 2
    _ ≤ (((3 : ℝ) ^ N)⁻¹) ^ 2 * (((3 ^ N : ℕ) : ℝ) * ∑ x : ZMod (3 ^ N), (f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (f x) ^ 2 := by push_cast; field_simp [h3pos.ne']

lemma norm_fourier3_le_l1Norm (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) :
    ‖fourier3 N f ξ‖ ≤ l1Norm N f := by
  unfold fourier3 l1Norm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)) (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eQ, mul_one]

/-- Character orthogonality on `ZMod (3^N)`: `∑ ξ : ZMod (3^N), eQ 3 N (ξ * z) = if z = 0 then 3^N else 0`. -/
lemma sum_eQ_three_pow_w260 (N : ℕ) (z : ZMod (3 ^ N)) :
    ∑ ξ : ZMod (3 ^ N), eQ 3 N (ξ * z) = if z = 0 then ((3 : ℂ) ^ N) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, ↓reduceIte]
    have h0 : eQ 3 N 0 = 1 := by
      unfold eQ; simp [eReal_zero]
    simp only [h0, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · rw [ite_eq_right hz]
    have hne : eQ 3 N z ≠ 1 := by
      intro h1
      unfold eQ Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.eReal Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have hre : 2 * Real.pi * ((z.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have h2 : (((2 * Real.pi * ((z.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
            ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
          push_cast at hk ⊢; linear_combination hk
        exact_mod_cast mul_right_cancel₀ hI h2
      have hdiv : (z.val : ℝ) / ((3 ^ N : ℕ) : ℝ) = (k : ℝ) := mul_left_cancel₀ hpi (by linarith)
      have hz_lt : z.val < 3 ^ N := ZMod.val_lt z
      have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
      have h0 : (0 : ℝ) < (k : ℝ) := by rw [← hdiv]; positivity
      have hlt1 : (k : ℝ) < 1 := by
        rw [← hdiv, div_lt_one (by positivity)]; exact_mod_cast hz_lt
      have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
      have hk1 : k < 1 := by exact_mod_cast hlt1
      omega
    have hshift : eQ 3 N z * ∑ ξ : ZMod (3 ^ N), eQ 3 N (ξ * z) =
        ∑ ξ : ZMod (3 ^ N), eQ 3 N (ξ * z) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod (3 ^ N))) _ _ fun ξ => ?_
      change eQ 3 N z * eQ 3 N (ξ * z) = eQ 3 N ((1 + ξ) * z)
      rw [add_mul, one_mul, eQ_add]
    have hmul : (eQ 3 N z - 1) * ∑ ξ : ZMod (3 ^ N), eQ 3 N (ξ * z) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Exact Parseval identity on `ZMod (3^N)`: `l2NormSq N f = ∑ ξ, ‖fourier3 N f ξ‖^2`. -/
lemma parseval_zmod3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    l2NormSq N f = ∑ ξ : ZMod (3 ^ N), ‖fourier3 N f ξ‖ ^ 2 := by
  have hconj_eQ : ∀ z : ZMod (3 ^ N), starRingEnd ℂ (eQ 3 N z) = eQ 3 N (-z) := fun z => by
    have h1 : eQ 3 N z * eQ 3 N (-z) = 1 := by
      rw [← eQ_add, add_neg_cancel]
      unfold eQ; simp [eReal_zero]
    have h2 : eQ 3 N z * starRingEnd ℂ (eQ 3 N z) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eQ]; norm_num
    have hne : eQ 3 N z ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact mul_left_cancel₀ hne (h2.trans h1.symm)
  have hC : ((∑ ξ : ZMod (3 ^ N), ‖fourier3 N f ξ‖ ^ 2 : ℝ) : ℂ) = ((l2NormSq N f : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ ξ : ZMod (3 ^ N), (‖fourier3 N f ξ‖ : ℂ) ^ 2 =
        fourier3 N f ξ * starRingEnd ℂ (fourier3 N f ξ) := fun ξ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hterm]
    unfold fourier3
    have hexp : ∀ ξ : ZMod (3 ^ N),
        ((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) * (∑ x : ZMod (3 ^ N), (f x : ℂ) * eQ 3 N (ξ * x)) *
          starRingEnd ℂ (((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) * ∑ y : ZMod (3 ^ N), (f y : ℂ) * eQ 3 N (ξ * y)) =
        ((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) ^ 2 *
          ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N), (f x : ℂ) * (f y : ℂ) * eQ 3 N (ξ * (x - y)) := by
      intro ξ
      rw [map_mul, Complex.conj_ofReal, map_sum]
      have hprod : (∑ x : ZMod (3 ^ N), (f x : ℂ) * eQ 3 N (ξ * x)) *
            (∑ y : ZMod (3 ^ N), starRingEnd ℂ ((f y : ℂ) * eQ 3 N (ξ * y))) =
          ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N), (f x : ℂ) * (f y : ℂ) * eQ 3 N (ξ * (x - y)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, hconj_eQ]
        have hsub : eQ 3 N (ξ * x) * eQ 3 N (-(ξ * y)) = eQ 3 N (ξ * (x - y)) := by
          rw [← eQ_add]; congr 1; ring
        calc (f x : ℂ) * eQ 3 N (ξ * x) * ((f y : ℂ) * eQ 3 N (-(ξ * y)))
            = (f x : ℂ) * (f y : ℂ) * (eQ 3 N (ξ * x) * eQ 3 N (-(ξ * y))) := by ring
          _ = _ := by rw [hsub]
      calc _ = ((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) ^ 2 *
            ((∑ x : ZMod (3 ^ N), (f x : ℂ) * eQ 3 N (ξ * x)) *
              (∑ y : ZMod (3 ^ N), starRingEnd ℂ ((f y : ℂ) * eQ 3 N (ξ * y)))) := by ring
        _ = _ := by rw [hprod]
    simp_rw [hexp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod (3 ^ N),
        ∑ ξ : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N), (f x : ℂ) * (f y : ℂ) * eQ 3 N (ξ * (x - y)) =
          (f x : ℂ) ^ 2 * ((3 : ℂ) ^ N) := by
      intro x
      rw [Finset.sum_comm]
      have hy : ∀ y : ZMod (3 ^ N),
          ∑ ξ : ZMod (3 ^ N), (f x : ℂ) * (f y : ℂ) * eQ 3 N (ξ * (x - y)) =
            if y = x then (f x : ℂ) ^ 2 * ((3 : ℂ) ^ N) else 0 := by
        intro y
        rw [← Finset.mul_sum, sum_eQ_three_pow_w260]
        by_cases hxy : y = x
        · subst hxy; simp [sq]
        · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          rw [ite_eq_right hne, ite_eq_right hxy, mul_zero]
      simp_rw [hy]; simp
    simp_rw [hinner, ← Finset.sum_mul]
    unfold l2NormSq
    push_cast
    have h3ne : (3 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    field_simp [h3ne]
  exact_mod_cast hC.symm

/-- Exact cardinality of every fiber of `projHom 3 h : ZMod (3^N) → ZMod (3^m)` (`m ≤ N`). -/
lemma card_projHom_fiber_w260 {m N : ℕ} (h : m ≤ N) (y : ZMod (3 ^ m)) :
    (Finset.univ.filter (fun x : ZMod (3 ^ N) => projHom 3 h x = y)).card = 3 ^ (N - m) := by
  let f : ℕ → ZMod (3 ^ N) := fun q => ((y.val + q * 3 ^ m : ℕ) : ZMod (3 ^ N))
  have hpow : 3 ^ m * 3 ^ (N - m) = 3 ^ N := by rw [← pow_add, Nat.add_sub_of_le h]
  have hy_lt : y.val < 3 ^ m := ZMod.val_lt y
  have hproj_iff : ∀ x : ZMod (3 ^ N), projHom 3 h x = y ↔ x.val % 3 ^ m = y.val := by
    intro x
    constructor
    · intro hx
      have hv := congrArg ZMod.val hx
      rwa [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at hv
    · intro hx
      apply ZMod.val_injective (3 ^ m)
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast, hx]
  have hbij : (Finset.univ.filter (fun x : ZMod (3 ^ N) => projHom 3 h x = y)).card =
      (Finset.range (3 ^ (N - m))).card := by
    symm
    refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
    · intro q hq
      have hq' : q < 3 ^ (N - m) := Finset.mem_range.mp hq
      have hlt : y.val + q * 3 ^ m < 3 ^ N := by nlinarith
      rw [Finset.mem_filter, hproj_iff]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' : q₁ < 3 ^ (N - m) := Finset.mem_range.mp hq₁
      have hq₂' : q₂ < 3 ^ (N - m) := Finset.mem_range.mp hq₂
      have hlt₁ : y.val + q₁ * 3 ^ m < 3 ^ N := by nlinarith
      have hlt₂ : y.val + q₂ * 3 ^ m < 3 ^ N := by nlinarith
      have hv := congrArg ZMod.val heq
      dsimp only [f] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hv
      have h3m_pos : 0 < 3 ^ m := by positivity
      exact Nat.eq_of_mul_eq_mul_right h3m_pos (by omega)
    · intro x hx
      have hmod : x.val % 3 ^ m = y.val := (hproj_iff x).mp (Finset.mem_filter.mp hx).2
      have hq_lt : x.val / 3 ^ m < 3 ^ (N - m) := by
        have hx_lt : x.val < 3 ^ m * 3 ^ (N - m) := by rw [hpow]; exact ZMod.val_lt x
        exact Nat.div_lt_of_lt_mul hx_lt
      refine ⟨x.val / 3 ^ m, Finset.mem_range.mpr hq_lt, ?_⟩
      dsimp only [f]
      apply ZMod.val_injective (3 ^ N)
      have hdiv : y.val + x.val / 3 ^ m * 3 ^ m = x.val := by
        rw [← hmod, mul_comm]; exact Nat.mod_add_div x.val (3 ^ m)
      rw [hdiv, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  rw [hbij, Finset.card_range]

lemma avg_pullback_w260 {m N : ℕ} (h : m ≤ N) (g : ZMod (3 ^ m) → ℝ) :
    ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), g (projHom 3 h x) =
      ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), g y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := projHom 3 h) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ y : ZMod (3 ^ m),
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => projHom 3 h x = y),
        g (projHom 3 h x) = (3 : ℝ) ^ (N - m) * g y := fun y => by
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
        Finset.sum_const, card_projHom_fiber_w260 h y, nsmul_eq_mul]; push_cast; rfl
  simp_rw [hfib, ← Finset.mul_sum]
  have hpow : (3 : ℝ) ^ N = (3 : ℝ) ^ m * (3 : ℝ) ^ (N - m) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [hpow]
  have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
  have h3nm : (3 : ℝ) ^ (N - m) ≠ 0 := by positivity
  field_simp

lemma l1Norm_pullback {m N : ℕ} (h : m ≤ N) (g : ZMod (3 ^ m) → ℝ) :
    l1Norm N (fun x => g (projHom 3 h x)) = l1Norm m g :=
  avg_pullback_w260 h (fun y => |g y|)

lemma l1Norm_condExp3_le {m N : ℕ} (h : m ≤ N) (f : ZMod (3 ^ N) → ℝ) :
    l1Norm m (condExp3 h f) ≤ l1Norm N f := by
  unfold l1Norm condExp3
  have hpow : (3 : ℝ) ^ N = (3 : ℝ) ^ m * (3 : ℝ) ^ (N - m) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := projHom 3 h) (fun _ _ => Finset.mem_univ _) (fun x => |f x|)]
  have hstep : ∑ y : ZMod (3 ^ m),
        |((3 : ℝ) ^ (N - m))⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => projHom 3 h x = y), f x| ≤
      ((3 : ℝ) ^ (N - m))⁻¹ * ∑ y : ZMod (3 ^ m),
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => projHom 3 h x = y), |f x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), _
      ≤ ((3 : ℝ) ^ m)⁻¹ * (((3 : ℝ) ^ (N - m))⁻¹ * _) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = ((3 : ℝ) ^ N)⁻¹ * _ := by rw [hpow, mul_inv, mul_assoc]

lemma condExp3_nonneg {m N : ℕ} (h : m ≤ N) {f : ZMod (3 ^ N) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (y : ZMod (3 ^ m)) : 0 ≤ condExp3 h f y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

lemma avg_condExp3 {m N : ℕ} (h : m ≤ N) (f : ZMod (3 ^ N) → ℝ) :
    ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), condExp3 h f y =
      ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), f x := by
  unfold condExp3
  rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := projHom 3 h) (fun _ _ => Finset.mem_univ _) f]
  have hpow : (3 : ℝ) ^ N = (3 : ℝ) ^ m * (3 : ℝ) ^ (N - m) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [hpow, mul_inv, mul_assoc]

lemma condExp3_rfl (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    condExp3 (le_refl N) f x = f x := by
  unfold condExp3
  simp only [Nat.sub_self, pow_zero, inv_one, one_mul, projHom_rfl]
  rw [Finset.filter_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x), Finset.sum_singleton]

lemma condExp3_comp {m₁ m₂ N : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ N) (f : ZMod (3 ^ N) → ℝ)
    (z : ZMod (3 ^ m₁)) :
    condExp3 h₁ (condExp3 h₂ f) z = condExp3 (h₁.trans h₂) f z := by
  unfold condExp3
  rw [← Finset.mul_sum]
  have hpow : ((3 : ℝ) ^ (m₂ - m₁))⁻¹ * ((3 : ℝ) ^ (N - m₂))⁻¹ = ((3 : ℝ) ^ (N - m₁))⁻¹ := by
    rw [← mul_inv, ← pow_add]; congr 2; omega
  rw [← mul_assoc, hpow]
  congr 1
  symm
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun x : ZMod (3 ^ N) => projHom 3 (h₁.trans h₂) x = z))
    (t := Finset.univ.filter (fun y : ZMod (3 ^ m₂) => projHom 3 h₁ y = z)) (g := projHom 3 h₂)]
  · refine Finset.sum_congr rfl fun y hy => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hx => hx.2
    · intro hx; exact ⟨by rw [← projHom_comp_w h₁ h₂, hx, (Finset.mem_filter.mp hy).2], hx⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [projHom_comp_w]; exact hx.2⟩

lemma condExp3_const {m N : ℕ} (h : m ≤ N) (c : ℝ) (y : ZMod (3 ^ m)) :
    condExp3 h (fun _ => c) y = c := by
  unfold condExp3
  rw [Finset.sum_const, card_projHom_fiber_w260 h y, nsmul_eq_mul]
  push_cast; field_simp [(by positivity : (3 : ℝ) ^ (N - m) ≠ 0)]

/-- Fiber character sum vanishes on every 3-element fiber of `projHom 3 (Nat.le_succ m)` when `¬ 3 ∣ ξ.val`. -/
lemma fiber_char_sum_eq_zero_w260 (m : ℕ) {ξ : ZMod (3 ^ (m + 1))} (hξ : ¬ 3 ∣ ξ.val)
    (y : ZMod (3 ^ m)) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => projHom 3 (Nat.le_succ m) x = y),
      eQ 3 (m + 1) (ξ * x) = 0 := by
  let f : ℕ → ZMod (3 ^ (m + 1)) := fun q => ((y.val + q * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  have hy_lt : y.val < 3 ^ m := ZMod.val_lt y
  have hproj_iff : ∀ x : ZMod (3 ^ (m + 1)),
      projHom 3 (Nat.le_succ m) x = y ↔ x.val % 3 ^ m = y.val := fun x => by
    constructor
    · intro hx; have hv := congrArg ZMod.val hx; rwa [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at hv
    · intro hx; apply ZMod.val_injective (3 ^ m); rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast, hx]
  have hsum_range : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => projHom 3 (Nat.le_succ m) x = y),
        eQ 3 (m + 1) (ξ * x) =
      ∑ q ∈ Finset.range 3, eQ 3 (m + 1) (ξ * f q) := by
    symm
    refine Finset.sum_bij (fun q _ => f q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      have hq' : q < 3 := Finset.mem_range.mp hq
      have hlt : y.val + q * 3 ^ m < 3 ^ (m + 1) := by rw [pow_succ]; nlinarith
      rw [Finset.mem_filter, hproj_iff]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' : q₁ < 3 := Finset.mem_range.mp hq₁
      have hq₂' : q₂ < 3 := Finset.mem_range.mp hq₂
      have hlt₁ : y.val + q₁ * 3 ^ m < 3 ^ (m + 1) := by rw [pow_succ]; nlinarith
      have hlt₂ : y.val + q₂ * 3 ^ m < 3 ^ (m + 1) := by rw [pow_succ]; nlinarith
      have hv := congrArg ZMod.val heq; dsimp only [f] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hv
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ m) (by omega)
    · intro x hx
      have hmod : x.val % 3 ^ m = y.val := (hproj_iff x).mp (Finset.mem_filter.mp hx).2
      have hq_lt : x.val / 3 ^ m < 3 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact ZMod.val_lt x)
      refine ⟨x.val / 3 ^ m, Finset.mem_range.mpr hq_lt, ?_⟩
      dsimp only [f]; apply ZMod.val_injective (3 ^ (m + 1))
      have hdiv : y.val + x.val / 3 ^ m * 3 ^ m = x.val := by rw [← hmod, mul_comm]; exact Nat.mod_add_div x.val (3 ^ m)
      rw [hdiv, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  rw [hsum_range]
  set ω : ℂ := Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal ((ξ.val : ℝ) / 3)
  have hterm : ∀ q : ℕ, eQ 3 (m + 1) (ξ * f q) = eQ 3 (m + 1) (ξ * (y.val : ZMod (3 ^ (m + 1)))) * ω ^ q := by
    intro q; dsimp only [f]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, eQ_add]
    congr 1
    have hre : ξ * ((q : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m) =
        ((ξ.val * q * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hre, eQ_natCast_w]
    dsimp only [ω]
    unfold Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
    rw [← Complex.exp_nat_mul]; congr 1
    push_cast; rw [pow_succ (3 : ℂ) m]
    have h3m : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp
  simp_rw [hterm, ← Finset.mul_sum]
  have hω_ne1 : ω ≠ 1 := by
    intro h1; dsimp only [ω] at h1
    unfold Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have hre : 2 * Real.pi * ((ξ.val : ℝ) / 3) = (k : ℝ) * (2 * Real.pi) := by
      have h2 : (((2 * Real.pi * ((ξ.val : ℝ) / 3) : ℝ) : ℂ) * Complex.I) =
          ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by push_cast at hk ⊢; linear_combination hk
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
    have hdiv : (ξ.val : ℝ) / 3 = (k : ℝ) := mul_left_cancel₀ hpi (by linarith)
    have hint : (ξ.val : ℤ) = 3 * k := by exact_mod_cast (by linarith : (ξ.val : ℝ) = 3 * (k : ℝ))
    exact hξ ⟨k.toNat, by omega⟩
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    unfold Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
    rw [← Complex.exp_nat_mul]
    rw [show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (((ξ.val : ℝ) / 3 : ℝ) : ℂ)) =
        (ξ.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_eq_one_iff]
    exact ⟨(ξ.val : ℤ), by push_cast; ring⟩
  rw [geom_sum_eq hω_ne1, hω3, sub_self, zero_div, mul_zero]

/-- Pullback of any level-`m` function has vanishing primitive Fourier coefficients at level `m + 1`. -/
lemma fourier3_pullback_eq_zero_of_not_dvd_three (m : ℕ) (g : ZMod (3 ^ m) → ℝ)
    {ξ : ZMod (3 ^ (m + 1))} (hξ : ¬ 3 ∣ ξ.val) :
    fourier3 (m + 1) (fun x => g (projHom 3 (Nat.le_succ m) x)) ξ = 0 := by
  unfold fourier3
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := projHom 3 (Nat.le_succ m)) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ y : ZMod (3 ^ m),
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => projHom 3 (Nat.le_succ m) x = y),
        (g (projHom 3 (Nat.le_succ m) x) : ℂ) * eQ 3 (m + 1) (ξ * x) = 0 := fun y => by
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], ← Finset.mul_sum,
        fiber_char_sum_eq_zero_w260 m hξ y, mul_zero]
  rw [Finset.sum_eq_zero fun y _ => hfib y, mul_zero]

/-- Martingale difference `f - condExp3 f ∘ proj` has vanishing Fourier coefficients whenever `3 ∣ ξ.val`. -/
lemma fourier3_sub_condExp3_eq_zero_of_dvd_three (m : ℕ) (f : ZMod (3 ^ (m + 1)) → ℝ)
    {ξ : ZMod (3 ^ (m + 1))} (h3 : 3 ∣ ξ.val) :
    fourier3 (m + 1) (fun x => f x - condExp3 (Nat.le_succ m) f (projHom 3 (Nat.le_succ m) x)) ξ = 0 := by
  obtain ⟨k, hk⟩ := h3
  have hξ_eq : ξ = ((3 : ℕ) : ZMod (3 ^ (m + 1))) * (k : ZMod (3 ^ (m + 1))) := by
    rw [← ZMod.natCast_zmod_val ξ, hk]; push_cast; rfl
  unfold fourier3
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := projHom 3 (Nat.le_succ m)) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ y : ZMod (3 ^ m),
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => projHom 3 (Nat.le_succ m) x = y),
        ((f x - condExp3 (Nat.le_succ m) f (projHom 3 (Nat.le_succ m) x) : ℝ) : ℂ) * eQ 3 (m + 1) (ξ * x) = 0 := by
    intro y
    have hchar : ∀ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => projHom 3 (Nat.le_succ m) x = y),
        eQ 3 (m + 1) (ξ * x) = eQ 3 m ((k : ZMod (3 ^ m)) * y) := fun x hx => by
      rw [hξ_eq, mul_assoc, eQ_q_mul, map_mul, map_natCast, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl fun x hx => by rw [hchar x hx, (Finset.mem_filter.mp hx).2], ← Finset.sum_mul]
    have hsum0 : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => projHom 3 (Nat.le_succ m) x = y),
        ((f x - condExp3 (Nat.le_succ m) f y : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sum]
      norm_cast
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_projHom_fiber_w260 (Nat.le_succ m) y, nsmul_eq_mul]
      unfold condExp3
      rw [show m + 1 - m = 1 by omega, pow_one]
      push_cast; field_simp; ring
    rw [hsum0, zero_mul]
  rw [Finset.sum_eq_zero fun y _ => hfib y, mul_zero]

/-- Unnormalized prefix slice density `nuUnnorm N r A` on `ZMod (3^N)`. -/
noncomputable def nuUnnorm (N r A : ℕ) (x : ZMod (3 ^ N)) : ℝ :=
  (3 : ℝ) ^ N * ∑ u ∈ sliceFinset r A, if wordRes3 N u = x then ((2 : ℝ) ^ A)⁻¹ else 0

lemma fourier3_nuUnnorm (N r A : ℕ) (ξ : ZMod (3 ^ N)) :
    fourier3 N (nuUnnorm N r A) ξ =
      ∑ u ∈ sliceFinset r A, ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) * eQ 3 N (ξ * wordRes3 N u) := by
  unfold fourier3 nuUnnorm
  have h1 : ∀ x : ZMod (3 ^ N),
      (((3 : ℝ) ^ N * ∑ u ∈ sliceFinset r A, if wordRes3 N u = x then ((2 : ℝ) ^ A)⁻¹ else 0 : ℝ) : ℂ) *
        eQ 3 N (ξ * x) =
      ((3 : ℂ) ^ N) * ∑ u ∈ sliceFinset r A,
        if wordRes3 N u = x then ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) * eQ 3 N (ξ * x) else 0 := fun x => by
    push_cast; rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hc : ((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) * ((3 : ℂ) ^ N) = 1 := by
    push_cast; exact inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
  rw [hc, one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => by
    rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]

private lemma card_mul_pred_le_two_sum_w260 (K : Finset ℕ) :
    K.card * (K.card - 1) ≤ 2 * ∑ k ∈ K, k := by
  have h : ∀ m : ℕ, ∀ S : Finset ℕ, S.card = m → m * (m - 1) ≤ 2 * ∑ k ∈ S, k := by
    intro m
    induction m with
    | zero => intro S _; simp
    | succ m ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set M := S.max' hne
      have hM : M ∈ S := Finset.max'_mem S hne
      set S' := S.erase M
      have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hM, hS]; omega
      have hsub : S' ⊆ Finset.range M := fun x hx => Finset.mem_range.mpr
        (lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx))
      have hm_le_M : m ≤ M := by
        calc m = S'.card := hS'_card.symm
          _ ≤ (Finset.range M).card := Finset.card_le_card hsub
          _ = M := Finset.card_range M
      have hih := ih S' hS'_card
      have hsum : ∑ k ∈ S, k = M + ∑ k ∈ S', k := (Finset.add_sum_erase S id hM).symm
      rw [hsum]
      cases m with
      | zero => simp
      | succ m' => simp only [Nat.add_sub_cancel] at hih ⊢; nlinarith
  exact h K.card K rfl

/-- Exact Per-Sum Ordering `L^2` Bound for `nuUnnorm N r A` at ANY modulus `3^N` (including `N > r`)! -/
lemma per_sum_ordering_L2_wordRes3 (N r A : ℕ) :
    l2NormSq N (nuUnnorm N r A) ≤
      2 * (∑ u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A)) +
      (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * (∑ _u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹) := by
  let fiber : ZMod (3 ^ N) → Finset (Fin r → ℕ) := fun x =>
    (sliceFinset r A).filter (fun u => wordRes3 N u = x)
  have hnu_eq : ∀ x : ZMod (3 ^ N), nuUnnorm N r A x = (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * ((fiber x).card : ℝ) := by
    intro x; unfold nuUnnorm; dsimp only [fiber]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hcard_sq : ∀ x : ZMod (3 ^ N),
      ((fiber x).card : ℝ) ^ 2 ≤
        2 * (∑ u ∈ fiber x, (wordNum3 u : ℝ)) / (3 : ℝ) ^ N + ((fiber x).card : ℝ) := by
    intro x
    have hinj : Set.InjOn (fun u : Fin r → ℕ => wordNum3 u / 3 ^ N) (fiber x : Set (Fin r → ℕ)) := by
      intro u₁ hu₁ u₂ hu₂ hdiv
      have hS₁ : wordSum0 u₁ = A := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hu₁).1
      have hS₂ : wordSum0 u₂ = A := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hu₂).1
      have hY₁ : wordRes3 N u₁ = x := (Finset.mem_filter.mp hu₁).2
      have hY₂ : wordRes3 N u₂ = x := (Finset.mem_filter.mp hu₂).2
      have hmod_eq : (wordNum3 u₁ : ZMod (3 ^ N)) = (wordNum3 u₂ : ZMod (3 ^ N)) := by
        have h1 : wordRes3 N u₁ = wordRes3 N u₂ := hY₁.trans hY₂.symm
        unfold wordRes3 at h1; rw [hS₁, hS₂] at h1
        have h2 := congrArg (fun z => (2 : ZMod (3 ^ N)) ^ A * z) h1
        have hc := pow_two_mul_pow_invTwo_qpow odd_three_w260 N A
        calc (wordNum3 u₁ : ZMod (3 ^ N))
            = ((2 : ZMod (3 ^ N)) ^ A * invTwo (3 ^ N) ^ A) * (wordNum3 u₁ : ZMod (3 ^ N)) := by rw [hc, one_mul]
          _ = (2 : ZMod (3 ^ N)) ^ A * ((wordNum3 u₁ : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ A) := by ring
          _ = (2 : ZMod (3 ^ N)) ^ A * ((wordNum3 u₂ : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ A) := h2
          _ = ((2 : ZMod (3 ^ N)) ^ A * invTwo (3 ^ N) ^ A) * (wordNum3 u₂ : ZMod (3 ^ N)) := by ring
          _ = (wordNum3 u₂ : ZMod (3 ^ N)) := by rw [hc, one_mul]
      have hrem : wordNum3 u₁ % 3 ^ N = wordNum3 u₂ % 3 ^ N := by
        have := congrArg ZMod.val hmod_eq; rwa [ZMod.val_natCast, ZMod.val_natCast] at this
      have hCeq : wordNum3 u₁ = wordNum3 u₂ := by
        dsimp only at hdiv
        have h1 := Nat.div_add_mod (wordNum3 u₁) (3 ^ N)
        have h2 := Nat.div_add_mod (wordNum3 u₂) (3 ^ N)
        rw [← h1, ← h2, hdiv, hrem]
      exact wordNum3_inj_of_wordSum0_eq (hS₁.trans hS₂.symm) hCeq
    let K : Finset ℕ := (fiber x).image (fun u => wordNum3 u / 3 ^ N)
    have hKcard : K.card = (fiber x).card := Finset.card_image_of_injOn hinj
    have hKsum : ∑ k ∈ K, k = ∑ u ∈ fiber x, wordNum3 u / 3 ^ N := Finset.sum_image hinj
    have hnat : (fiber x).card * (fiber x).card ≤ 2 * (∑ u ∈ fiber x, wordNum3 u / 3 ^ N) + (fiber x).card := by
      have hord := card_mul_pred_le_two_sum_w260 K
      rw [hKcard, hKsum] at hord
      cases h : (fiber x).card with
      | zero => simp
      | succ n => rw [h] at hord; simp only [Nat.add_sub_cancel] at hord; nlinarith
    have hr : ((fiber x).card : ℝ) ^ 2 ≤
        2 * (∑ u ∈ fiber x, ((wordNum3 u / 3 ^ N : ℕ) : ℝ)) + ((fiber x).card : ℝ) := by
      have hcast : (((fiber x).card * (fiber x).card : ℕ) : ℝ) ≤
          ((2 * (∑ u ∈ fiber x, wordNum3 u / 3 ^ N) + (fiber x).card : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; rwa [sq]
    have hdiv_le : ∑ u ∈ fiber x, ((wordNum3 u / 3 ^ N : ℕ) : ℝ) ≤
        (∑ u ∈ fiber x, (wordNum3 u : ℝ)) / (3 : ℝ) ^ N := by
      rw [Finset.sum_div]; refine Finset.sum_le_sum fun u _ => ?_
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (wordNum3 u) (3 ^ N)
    rw [mul_div_assoc]; linarith
  unfold l2NormSq
  rw [Finset.mul_sum]
  have hpt : ∀ x : ZMod (3 ^ N),
      ((3 : ℝ) ^ N)⁻¹ * (nuUnnorm N r A x) ^ 2 ≤
        2 * (∑ u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A)) +
        (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * (∑ _u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹) := by
    intro x; rw [hnu_eq x]
    have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
    have h1 : ((3 : ℝ) ^ N)⁻¹ * ((3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * ((fiber x).card : ℝ)) ^ 2 =
        (3 : ℝ) ^ N * (((2 : ℝ) ^ A)⁻¹) ^ 2 * ((fiber x).card : ℝ) ^ 2 := by field_simp [h3ne]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (hcard_sq x) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ N * (((2 : ℝ) ^ A)⁻¹) ^ 2)
    have hrhs : (3 : ℝ) ^ N * (((2 : ℝ) ^ A)⁻¹) ^ 2 *
          (2 * (∑ u ∈ fiber x, (wordNum3 u : ℝ)) / (3 : ℝ) ^ N + ((fiber x).card : ℝ)) =
        2 * (∑ u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A)) +
        (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * (∑ _u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹) := by
      have hsum1 : ∑ u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A) =
          (((2 : ℝ) ^ A)⁻¹) ^ 2 * ∑ u ∈ fiber x, (wordNum3 u : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      have hsum2 : ∑ _u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹ = ((2 : ℝ) ^ A)⁻¹ * ((fiber x).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum1, hsum2]; field_simp [h3ne]
    exact h2.trans (le_of_eq hrhs)
  calc ∑ x : ZMod (3 ^ N), ((3 : ℝ) ^ N)⁻¹ * (nuUnnorm N r A x) ^ 2
      ≤ ∑ x : ZMod (3 ^ N), (2 * (∑ u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A)) +
          (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * (∑ _u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹)) := Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * (∑ x : ZMod (3 ^ N), ∑ u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A)) +
        (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * (∑ x : ZMod (3 ^ N), ∑ _u ∈ fiber x, ((2 : ℝ) ^ A)⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
        congr 2
        · exact Finset.sum_fiberwise_of_maps_to (s := sliceFinset r A) (t := Finset.univ)
            (g := wordRes3 N) (fun _ _ => Finset.mem_univ _) _
        · exact Finset.sum_fiberwise_of_maps_to (s := sliceFinset r A) (t := Finset.univ)
            (g := wordRes3 N) (fun _ _ => Finset.mem_univ _) _

lemma l2NormSq_nuUnnorm_le_of_three_pow_le {N r A : ℕ} (h32 : 3 ^ N ≤ 2 ^ A) :
    l2NormSq N (nuUnnorm N r A) ≤ 2 * (r : ℝ) + 1 := by
  have h1 := per_sum_ordering_L2_wordRes3 N r A
  have hexp := summable_and_tsum_wordNum3_exp r
  have hsum_rbo : ∑ u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A) ≤ (r : ℝ) / 3 := by
    have hcongr : ∑ u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A) =
        ∑ u ∈ sliceFinset r A, ((2 : ℝ) ^ wordSum0 u)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ wordSum0 u) :=
      Finset.sum_congr rfl fun u hu => by rw [mem_sliceFinset_iff.mp hu]
    rw [hcongr, ← hexp.2]
    exact Summable.sum_le_tsum (sliceFinset r A) (fun u _ => by positivity) hexp.1
  have hprob : ∑ _u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹ ≤ 1 := by
    have h2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) r
    have hcongr : ∑ _u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹ =
        ∑ u ∈ sliceFinset r A, ((2 : ℝ) ^ wordSum0 u)⁻¹ :=
      Finset.sum_congr rfl fun u hu => by rw [mem_sliceFinset_iff.mp hu]
    rw [hcongr]
    have hle := Summable.sum_le_tsum (sliceFinset r A) (fun u _ => by positivity) h2.1
    rw [h2.2] at hle; norm_num at hle; exact hle
  have hratio : (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast h32
  have hprod : (3 : ℝ) ^ N * ((2 : ℝ) ^ A)⁻¹ * (∑ _u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹) ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hprob).trans hratio
  linarith [Nat.cast_nonneg (α := ℝ) r]

/-- Sum of `sliceProb r A` over any `Finset ℕ` is `≤ 1`. -/
lemma sum_sliceProb_le_one (r : ℕ) (S : Finset ℕ) : ∑ A ∈ S, sliceProb r A ≤ 1 := by
  have h2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) r
  have hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (sliceFinset r A) (sliceFinset r B) := by
    intro A _ B _ hne
    rw [Finset.disjoint_left]
    intro u huA huB
    exact hne ((mem_sliceFinset_iff.mp huA).symm.trans (mem_sliceFinset_iff.mp huB))
  have heq : ∑ A ∈ S, sliceProb r A = ∑ u ∈ S.biUnion (sliceFinset r), ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold sliceProb
    exact Finset.sum_congr rfl fun u hu => by rw [mem_sliceFinset_iff.mp hu]
  rw [heq]
  have hle := Summable.sum_le_tsum (S.biUnion (sliceFinset r)) (fun u _ => by positivity) h2.1
  rw [h2.2] at hle; norm_num at hle; exact hle

/-- Helper: `(a ^ (c * k / 20) * b ^ k) = ((a^c * b^20) ^ (1 / 20)) ^ k`. -/
private lemma rpow20_combine {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c k : ℕ) :
    a ^ ((c : ℝ) * (k : ℝ) / 20) * b ^ k = ((a ^ c * b ^ (20 : ℕ)) ^ (1 / 20 : ℝ)) ^ k := by
  have hbase : 0 < a ^ c * b ^ (20 : ℕ) := by positivity
  have h20 : (a ^ ((c : ℝ) * (k : ℝ) / 20) * b ^ k) ^ (20 : ℕ) =
      (((a ^ c * b ^ (20 : ℕ)) ^ (1 / 20 : ℝ)) ^ k) ^ (20 : ℕ) := by
    have hb20 : (((a ^ c * b ^ (20 : ℕ)) ^ (1 / 20 : ℝ)) ^ k) ^ (20 : ℕ) = (a ^ c * b ^ (20 : ℕ)) ^ k := by
      rw [← pow_mul, mul_comm k 20, pow_mul]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
    rw [hb20, mul_pow, mul_pow, ← pow_mul a c k, ← pow_mul b k 20, ← pow_mul b 20 k, mul_comm k 20]
    rw [← Real.rpow_natCast (a ^ ((c : ℝ) * (k : ℝ) / 20)), ← Real.rpow_mul ha.le]
    have harg : (c : ℝ) * (k : ℝ) / 20 * ((20 : ℕ) : ℝ) = ((c * k : ℕ) : ℝ) := by push_cast; ring
    rw [harg, Real.rpow_natCast]
  exact (pow_left_inj₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp h20

/-- Elementary exponential lower tail for `wordSum0`:
    `∑_{A : 20 * A ≤ 37 * r} sliceProb r A ≤ ρ_185 ^ r` with `ρ_185 < 1`! -/
lemma sliceProb_lower_tail_185 :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (r : ℕ) (M : ℕ),
        ∑ A ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r), sliceProb r A ≤ ρ ^ r := by
  set ρ : ℝ := ((10 / 9 : ℝ) ^ (37 : ℕ) * (9 / 11 : ℝ) ^ (20 : ℕ)) ^ ((1 / 20 : ℝ))
  have hbase_pos : 0 < (10 / 9 : ℝ) ^ (37 : ℕ) * (9 / 11 : ℝ) ^ (20 : ℕ) := by positivity
  have hbase_lt1 : (10 / 9 : ℝ) ^ (37 : ℕ) * (9 / 11 : ℝ) ^ (20 : ℕ) < 1 := by norm_num
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hbase_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt1 (by norm_num)
  refine ⟨ρ, hρ_pos, hρ_lt1, fun r M => ?_⟩
  have h20 := summable_and_tsum_inv_pow_wordSum0 (s := 20 / 9) (by norm_num) r
  have hmark : ∀ A ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r),
      sliceProb r A ≤ (10 / 9 : ℝ) ^ ((37 : ℝ) * (r : ℝ) / 20) *
        ∑ u ∈ sliceFinset r A, ((20 / 9 : ℝ) ^ wordSum0 u)⁻¹ := by
    intro A hA
    have hAle : 20 * A ≤ 37 * r := (Finset.mem_filter.mp hA).2
    have hAle_r : (A : ℝ) ≤ (37 : ℝ) * (r : ℝ) / 20 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : A * 20 ≤ 37 * r)
    unfold sliceProb
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have huA : wordSum0 u = A := mem_sliceFinset_iff.mp hu
    rw [huA]
    have hinv : ((2 : ℝ) ^ A)⁻¹ = (10 / 9 : ℝ) ^ A * ((20 / 9 : ℝ) ^ A)⁻¹ := by
      rw [show (20 / 9 : ℝ) = (10 / 9 : ℝ) * 2 by norm_num, mul_pow, mul_inv]
      field_simp [(by positivity : (2 : ℝ) ^ A ≠ 0), (by positivity : (10 / 9 : ℝ) ^ A ≠ 0)]
    rw [hinv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hAle_r
  have hdisj : ∀ A ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r),
      ∀ B ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r), A ≠ B →
      Disjoint (sliceFinset r A) (sliceFinset r B) := by
    intro A _ B _ hne; rw [Finset.disjoint_left]; intro u huA huB
    exact hne ((mem_sliceFinset_iff.mp huA).symm.trans (mem_sliceFinset_iff.mp huB))
  have hsum_u : ∑ A ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r),
        ∑ u ∈ sliceFinset r A, ((20 / 9 : ℝ) ^ wordSum0 u)⁻¹ ≤ (9 / 11 : ℝ) ^ r := by
    rw [← Finset.sum_biUnion hdisj]
    have hle := Summable.sum_le_tsum
      (((Finset.range M).filter (fun A => 20 * A ≤ 37 * r)).biUnion (sliceFinset r))
      (fun _ _ => by positivity) h20.1
    rw [h20.2] at hle
    have h911 : ((20 / 9 : ℝ) - 1)⁻¹ = 9 / 11 := by norm_num
    rwa [h911] at hle
  calc ∑ A ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r), sliceProb r A
      ≤ ∑ A ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r),
          (10 / 9 : ℝ) ^ ((37 : ℝ) * (r : ℝ) / 20) * ∑ u ∈ sliceFinset r A, ((20 / 9 : ℝ) ^ wordSum0 u)⁻¹ :=
        Finset.sum_le_sum hmark
    _ = (10 / 9 : ℝ) ^ ((37 : ℝ) * (r : ℝ) / 20) *
          ∑ A ∈ (Finset.range M).filter (fun A => 20 * A ≤ 37 * r),
            ∑ u ∈ sliceFinset r A, ((20 / 9 : ℝ) ^ wordSum0 u)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (10 / 9 : ℝ) ^ ((37 : ℝ) * (r : ℝ) / 20) * (9 / 11 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ = ρ ^ r := by simpa only [ρ, Nat.cast_ofNat] using rpow20_combine (by norm_num : (0 : ℝ) < 10 / 9) (by norm_num : (0 : ℝ) < 9 / 11) 37 r

/-- Elementary exponential tail outside the linear window `[195/100 * k, 205/100 * k]`:
    `1 - ∑_{195 k ≤ 100 S ≤ 205 k} sliceProb k S ≤ 2 * ρ_lin ^ k` with `ρ_lin < 1`! -/
lemma sliceProb_outside_linear_window :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        1 - ∑ S ∈ (Finset.range (3 * k + 1)).filter (fun S => 195 * k ≤ 100 * S ∧ 100 * S ≤ 205 * k),
            sliceProb k S ≤ 2 * ρ ^ k := by
  set b_lo : ℝ := (50 / 49 : ℝ) ^ (39 : ℕ) * (49 / 51 : ℝ) ^ (20 : ℕ)
  set b_hi : ℝ := (50 / 51 : ℝ) ^ (41 : ℕ) * (51 / 49 : ℝ) ^ (20 : ℕ)
  have hb_lo_pos : 0 < b_lo := by positivity
  have hb_lo_lt1 : b_lo < 1 := by dsimp only [b_lo]; norm_num
  have hb_hi_pos : 0 < b_hi := by positivity
  have hb_hi_lt1 : b_hi < 1 := by dsimp only [b_hi]; norm_num
  set ρ : ℝ := max (b_lo ^ (1 / 20 : ℝ)) (b_hi ^ (1 / 20 : ℝ))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos hb_lo_pos _) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (Real.rpow_lt_one hb_lo_pos.le hb_lo_lt1 (by norm_num))
    (Real.rpow_lt_one hb_hi_pos.le hb_hi_lt1 (by norm_num))
  refine ⟨ρ, hρ_pos, hρ_lt1, fun k => ?_⟩
  have h2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) k
  have h2_val : ∑' u : Fin k → ℕ, ((2 : ℝ) ^ wordSum0 u)⁻¹ = 1 := by rw [h2.2]; norm_num
  let G : Finset ℕ := (Finset.range (3 * k + 1)).filter (fun S => 195 * k ≤ 100 * S ∧ 100 * S ≤ 205 * k)
  have hG_disj : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (sliceFinset k A) (sliceFinset k B) := by
    intro A _ B _ hne; rw [Finset.disjoint_left]; intro u huA huB
    exact hne ((mem_sliceFinset_iff.mp huA).symm.trans (mem_sliceFinset_iff.mp huB))
  have hG_eq : ∑ S ∈ G, sliceProb k S =
      ∑' u : Fin k → ℕ, if 195 * k ≤ 100 * wordSum0 u ∧ 100 * wordSum0 u ≤ 205 * k
        then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0 := by
    have hmem : ∀ u : Fin k → ℕ, u ∈ G.biUnion (sliceFinset k) ↔
        195 * k ≤ 100 * wordSum0 u ∧ 100 * wordSum0 u ≤ 205 * k := fun u => by
      simp only [Finset.mem_biUnion, mem_sliceFinset_iff, G, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨S, ⟨_, hlo, hhi⟩, rfl⟩; exact ⟨hlo, hhi⟩
      · rintro ⟨hlo, hhi⟩; exact ⟨wordSum0 u, ⟨by omega, hlo, hhi⟩, rfl⟩
    rw [tsum_eq_sum (s := G.biUnion (sliceFinset k)) (fun u hu => ite_eq_right (fun h => hu ((hmem u).mpr h)))]
    rw [Finset.sum_biUnion hG_disj]
    refine Finset.sum_congr rfl fun S hS => ?_
    unfold sliceProb
    refine Finset.sum_congr rfl fun u hu => ?_
    have huS : wordSum0 u = S := mem_sliceFinset_iff.mp hu
    have hScond := (Finset.mem_filter.mp hS).2
    rw [ite_eq_left (by rw [huS]; exact hScond), huS]
  have hcomp : 1 - ∑ S ∈ G, sliceProb k S =
      ∑' u : Fin k → ℕ, if ¬ (195 * k ≤ 100 * wordSum0 u ∧ 100 * wordSum0 u ≤ 205 * k)
        then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0 := by
    rw [hG_eq, ← h2_val]
    have hs1 : Summable (fun u : Fin k → ℕ =>
        if 195 * k ≤ 100 * wordSum0 u ∧ 100 * wordSum0 u ≤ 205 * k then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [exact le_rfl; positivity]) h2.1
    rw [← h2.1.tsum_sub hs1]
    refine tsum_congr fun u => by split_ifs <;> ring
  rw [hcomp]
  have hs_lo := summable_and_tsum_inv_pow_wordSum0 (s := 100 / 49) (by norm_num) k
  have hs_hi := summable_and_tsum_inv_pow_wordSum0 (s := 100 / 51) (by norm_num) k
  have hpt : ∀ u : Fin k → ℕ,
      (if ¬ (195 * k ≤ 100 * wordSum0 u ∧ 100 * wordSum0 u ≤ 205 * k) then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) ≤
      (50 / 49 : ℝ) ^ ((39 : ℝ) * (k : ℝ) / 20) * ((100 / 49 : ℝ) ^ wordSum0 u)⁻¹ +
      (50 / 51 : ℝ) ^ ((41 : ℝ) * (k : ℝ) / 20) * ((100 / 51 : ℝ) ^ wordSum0 u)⁻¹ := by
    intro u
    by_cases hcond : 195 * k ≤ 100 * wordSum0 u ∧ 100 * wordSum0 u ≤ 205 * k
    · rw [ite_eq_right (not_not.mpr hcond)]; positivity
    · rw [ite_eq_left hcond]
      by_cases hlo : 100 * wordSum0 u < 195 * k
      · have hle : (wordSum0 u : ℝ) ≤ (39 : ℝ) * (k : ℝ) / 20 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : wordSum0 u * 20 ≤ 39 * k)
        have hinv : ((2 : ℝ) ^ wordSum0 u)⁻¹ = (50 / 49 : ℝ) ^ wordSum0 u * ((100 / 49 : ℝ) ^ wordSum0 u)⁻¹ := by
          rw [show (100 / 49 : ℝ) = (50 / 49 : ℝ) * 2 by norm_num, mul_pow, mul_inv]
          field_simp [(by positivity : (50 / 49 : ℝ) ^ wordSum0 u ≠ 0), (by positivity : (2 : ℝ) ^ wordSum0 u ≠ 0)]
        have h1 : ((2 : ℝ) ^ wordSum0 u)⁻¹ ≤ (50 / 49 : ℝ) ^ ((39 : ℝ) * (k : ℝ) / 20) * ((100 / 49 : ℝ) ^ wordSum0 u)⁻¹ := by
          rw [hinv]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        linarith [show 0 ≤ (50 / 51 : ℝ) ^ ((41 : ℝ) * (k : ℝ) / 20) * ((100 / 51 : ℝ) ^ wordSum0 u)⁻¹ by positivity]
      · have hhi : (41 : ℝ) * (k : ℝ) / 20 ≤ (wordSum0 u : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : 41 * k ≤ wordSum0 u * 20)
        have hinv : ((2 : ℝ) ^ wordSum0 u)⁻¹ = (50 / 51 : ℝ) ^ wordSum0 u * ((100 / 51 : ℝ) ^ wordSum0 u)⁻¹ := by
          rw [show (100 / 51 : ℝ) = (50 / 51 : ℝ) * 2 by norm_num, mul_pow, mul_inv]
          field_simp [(by positivity : (50 / 51 : ℝ) ^ wordSum0 u ≠ 0), (by positivity : (2 : ℝ) ^ wordSum0 u ≠ 0)]
        have h1 : ((2 : ℝ) ^ wordSum0 u)⁻¹ ≤ (50 / 51 : ℝ) ^ ((41 : ℝ) * (k : ℝ) / 20) * ((100 / 51 : ℝ) ^ wordSum0 u)⁻¹ := by
          rw [hinv]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hhi
        linarith [show 0 ≤ (50 / 49 : ℝ) ^ ((39 : ℝ) * (k : ℝ) / 20) * ((100 / 49 : ℝ) ^ wordSum0 u)⁻¹ by positivity]
  have hs_lhs : Summable (fun u : Fin k → ℕ =>
      if ¬ (195 * k ≤ 100 * wordSum0 u ∧ 100 * wordSum0 u ≤ 205 * k) then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) :=
    h2.1.of_nonneg_of_le
      (fun u => by split_ifs <;> positivity)
      (fun u => by split_ifs <;> first | exact le_rfl | positivity)
  have hsum_le := Summable.tsum_le_tsum hpt hs_lhs ((hs_lo.1.mul_left _).add (hs_hi.1.mul_left _))
  rw [(hs_lo.1.mul_left _).tsum_add (hs_hi.1.mul_left _), tsum_mul_left, tsum_mul_left, hs_lo.2, hs_hi.2] at hsum_le
  have hterm1 : (50 / 49 : ℝ) ^ ((39 : ℝ) * (k : ℝ) / 20) * ((100 / 49 : ℝ) - 1)⁻¹ ^ k ≤ ρ ^ k := by
    have h49 : ((100 / 49 : ℝ) - 1)⁻¹ = 49 / 51 := by norm_num
    rw [h49, show (50 / 49 : ℝ) ^ ((39 : ℝ) * (k : ℝ) / 20) * (49 / 51 : ℝ) ^ k = (b_lo ^ (1 / 20 : ℝ)) ^ k from by
      simpa only [b_lo, Nat.cast_ofNat] using rpow20_combine (by norm_num : (0 : ℝ) < 50 / 49) (by norm_num : (0 : ℝ) < 49 / 51) 39 k]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) k
  have hterm2 : (50 / 51 : ℝ) ^ ((41 : ℝ) * (k : ℝ) / 20) * ((100 / 51 : ℝ) - 1)⁻¹ ^ k ≤ ρ ^ k := by
    have h51 : ((100 / 51 : ℝ) - 1)⁻¹ = 51 / 49 := by norm_num
    rw [h51, show (50 / 51 : ℝ) ^ ((41 : ℝ) * (k : ℝ) / 20) * (51 / 49 : ℝ) ^ k = (b_hi ^ (1 / 20 : ℝ)) ^ k from by
      simpa only [b_hi, Nat.cast_ofNat] using rpow20_combine (by norm_num : (0 : ℝ) < 50 / 51) (by norm_num : (0 : ℝ) < 51 / 49) 41 k]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) k
  linarith

/-- Helper: exponential decay `ρ^n ≤ C / n^A` for any `0 < ρ < 1` and `A : ℕ`. -/
lemma exp_decay_le_inv_pow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ρ ^ n ≤ C / (n : ℝ) ^ A := by
  set α : ℝ := -Real.log ρ
  have hα : 0 < α := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  set C : ℝ := ((A.factorial : ℝ) / α ^ A)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun n hn => ?_⟩
  have hρ_eq : ρ ^ n = (Real.exp (α * (n : ℝ)))⁻¹ := by
    rw [← Real.exp_neg, show -(α * (n : ℝ)) = (n : ℝ) * Real.log ρ by dsimp only [α]; ring,
        Real.exp_nat_mul, Real.exp_log hρ0]
  rw [hρ_eq, le_div_iff₀ (by exact_mod_cast (by positivity : 0 < n ^ A))]
  have hpow_le : (α * (n : ℝ)) ^ A / (A.factorial : ℝ) ≤ Real.exp (α * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (α * (n : ℝ)) (by positivity) A
  rw [mul_pow] at hpow_le
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (A.factorial : ℝ))).mp hpow_le
  have hαA : 0 < α ^ A := by positivity
  dsimp only [C]
  rw [mul_comm, div_mul_eq_mul_div, le_div_iff₀ hαA]
  nlinarith

/-- Unnormalized fixed-sum `k`-step Syracuse density `hSliceUnnorm k S` on `ZMod (3^k)`. -/
noncomputable def hSliceUnnorm (k S : ℕ) (x : ZMod (3 ^ k)) : ℝ :=
  nuUnnorm k k S x

lemma hSliceUnnorm_nonneg (k S : ℕ) (x : ZMod (3 ^ k)) : 0 ≤ hSliceUnnorm k S x := by
  unfold hSliceUnnorm nuUnnorm
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)

lemma avg_hSliceUnnorm (k S : ℕ) :
    ((3 : ℝ) ^ k)⁻¹ * ∑ x : ZMod (3 ^ k), hSliceUnnorm k S x = sliceProb k S := by
  unfold hSliceUnnorm nuUnnorm sliceProb
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => by
    rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]

/-- Exact projection of `wordRes3` from `3^N` to `3^m` (`m ≤ N`). -/
lemma projHom_wordRes3_w260 {m N r : ℕ} (h : m ≤ N) (w : Fin r → ℕ) :
    projHom 3 h (wordRes3 N w) = wordRes3 m w := by
  unfold wordRes3
  rw [map_mul, map_natCast, map_pow, projHom_invTwo odd_three_w260]

/-- `wordRes3 j (wordAppend u v) = wordRes3 j u` whenever `u : Fin j → ℕ`! -/
lemma wordRes3_append_prefix (j q : ℕ) (u : Fin j → ℕ) (v : Fin q → ℕ) :
    wordRes3 j (wordAppend u v) = wordRes3 j u := by
  rw [wordRes3_append]
  have h3j : (3 : ZMod (3 ^ j)) ^ j = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ j)
  rw [h3j, zero_mul, zero_mul, add_zero]

/-- Exact conditional expectation of `hSliceUnnorm k S` at depth `j ≤ k`! -/
lemma condExp3_hSliceUnnorm_eq_sum {j k : ℕ} (hjk : j ≤ k) (S : ℕ) (y : ZMod (3 ^ j)) :
    condExp3 hjk (hSliceUnnorm k S) y =
      ∑ T ∈ Finset.range (S + 1), sliceProb (k - j) (S - T) * hSliceUnnorm j T y := by
  unfold condExp3 hSliceUnnorm nuUnnorm
  have hpow : ((3 : ℝ) ^ (k - j))⁻¹ * (3 : ℝ) ^ k = (3 : ℝ) ^ j := by
    have hk : (3 : ℝ) ^ k = (3 : ℝ) ^ j * (3 : ℝ) ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
    rw [hk]; field_simp [(by positivity : (3 : ℝ) ^ (k - j) ≠ 0)]
  rw [← Finset.mul_sum, ← mul_assoc, hpow, Finset.sum_comm]
  have hLHS : ∑ w ∈ sliceFinset k S,
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => projHom 3 hjk x = y),
          (if wordRes3 k w = x then ((2 : ℝ) ^ S)⁻¹ else 0) =
      ∑ w ∈ sliceFinset k S, if wordRes3 j w = y then ((2 : ℝ) ^ S)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_ite_eq]
    by_cases hmem : wordRes3 k w ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => projHom 3 hjk x = y)
    · have hy : wordRes3 j w = y := by
        rw [← projHom_wordRes3_w260 hjk w]; exact (Finset.mem_filter.mp hmem).2
      rw [ite_eq_left hmem, ite_eq_left hy]
    · have hy : wordRes3 j w ≠ y := fun heq => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [projHom_wordRes3_w260 hjk w]; exact heq⟩)
      rw [ite_eq_right hmem, ite_eq_right hy]
  rw [hLHS]
  have hk_eq : j + (k - j) = k := Nat.add_sub_of_le hjk
  have haux : ∀ {k' : ℕ} (hk' : j + (k - j) = k'),
      (3 : ℝ) ^ j * ∑ w ∈ sliceFinset k' S, (if wordRes3 j w = y then ((2 : ℝ) ^ S)⁻¹ else 0) =
        ∑ T ∈ Finset.range (S + 1),
          sliceProb (k - j) (S - T) * ((3 : ℝ) ^ j * ∑ u ∈ sliceFinset j T, if wordRes3 j u = y then ((2 : ℝ) ^ T)⁻¹ else 0) := by
    intro k' hk'; subst hk'
    have hrhs : ∑ T ∈ Finset.range (S + 1),
          sliceProb (k - j) (S - T) * ((3 : ℝ) ^ j * ∑ u ∈ sliceFinset j T, if wordRes3 j u = y then ((2 : ℝ) ^ T)⁻¹ else 0) =
        (3 : ℝ) ^ j * ∑ T ∈ Finset.range (S + 1), ∑ p ∈ sliceFinset j T ×ˢ sliceFinset (k - j) (S - T),
          if wordRes3 j p.1 = y then ((2 : ℝ) ^ S)⁻¹ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTle : T ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
      unfold sliceProb
      rw [Finset.sum_product, mul_left_comm, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [← mul_inv, ← pow_add, add_comm, Nat.add_sub_of_le hTle]
      · simp
    rw [hrhs]; congr 1
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun w _ => ⟨wordSum0 (wordPrefix w), (wordPrefix w, wordSuffix w)⟩) ?_ ?_ ?_ ?_
    · intro w hw
      have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw
      have hsplit := wordSum0_split w
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_sliceFinset_iff, mem_sliceFinset_iff]
      dsimp only
      refine ⟨by omega, rfl, by omega⟩
    · intro w₁ _ w₂ _ heq
      have h1 : wordPrefix w₁ = wordPrefix w₂ := congrArg (fun x => x.2.1) heq
      have h2 : wordSuffix w₁ = wordSuffix w₂ := congrArg (fun x => x.2.2) heq
      ext i
      refine Fin.addCases (fun a => congrFun h1 a) (fun b => congrFun h2 b) i
    · rintro ⟨T, ⟨u, v⟩⟩ hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_sliceFinset_iff, mem_sliceFinset_iff] at hp
      refine ⟨wordAppend u v, mem_sliceFinset_iff.mpr ?_, ?_⟩
      · rw [wordSum0_wordAppend, hp.2.1, hp.2.2]; omega
      · have hp1 : wordPrefix (wordAppend u v) = u := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
        have hp2 : wordSuffix (wordAppend u v) = v := by ext i; simp [wordSuffix, wordAppend, Fin.append_right]
        ext <;> simp [hp1, hp2, hp.2.1]
    · intro w _
      have hw_eq : w = wordAppend (wordPrefix w) (wordSuffix w) := by
        ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [wordPrefix, wordSuffix, wordAppend]
      conv_lhs => rw [hw_eq, wordRes3_append_prefix]
  exact haux hk_eq

/-- Exact character reduction `eQ 3 (r + s) (3^r * z) = eQ 3 s (projHom 3 _ z)`. -/
lemma eQ_three_pow_mul_w260 (r s : ℕ) (z : ZMod (3 ^ (r + s))) :
    eQ 3 (r + s) ((3 : ZMod (3 ^ (r + s))) ^ r * z) = eQ 3 s (projHom 3 (by omega : s ≤ r + s) z) := by
  induction r with
  | zero =>
    have haux : ∀ {m : ℕ} (hm : m = s) (ζ : ZMod (3 ^ m)),
        eQ 3 m ((3 : ZMod (3 ^ m)) ^ 0 * ζ) = eQ 3 s (projHom 3 (by omega : s ≤ m) ζ) := by
      intro m hm ζ; subst hm; simp [projHom_rfl]
    exact haux (zero_add s) z
  | succ r ih =>
    have haux : ∀ {m : ℕ} (hm : m = (r + s) + 1) (ζ : ZMod (3 ^ m)),
        eQ 3 m ((3 : ZMod (3 ^ m)) ^ (r + 1) * ζ) = eQ 3 s (projHom 3 (by omega : s ≤ m) ζ) := by
      intro m hm ζ; subst hm
      have hcast : (3 : ZMod (3 ^ ((r + s) + 1))) ^ (r + 1) * ζ =
          ((3 : ℕ) : ZMod (3 ^ ((r + s) + 1))) * ((3 : ZMod (3 ^ ((r + s) + 1))) ^ r * ζ) := by
        rw [pow_succ' (3 : ZMod (3 ^ ((r + s) + 1))) r, mul_assoc]; simp
      rw [hcast, eQ_q_mul, map_mul, map_pow, map_ofNat, ih, projHom_comp_w]
    exact haux (by omega) z

/-- Unnormalized 2-way convolution slice `convUnnorm r s A B` on `ZMod (3^(r + s))`. -/
noncomputable def convUnnorm (r s A B : ℕ) (x : ZMod (3 ^ (r + s))) : ℝ :=
  (3 : ℝ) ^ (r + s) *
    ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B,
      if wordRes3 (r + s) (wordAppend u v) = x then ((2 : ℝ) ^ (A + B))⁻¹ else 0

lemma l1Norm_convUnnorm (r s A B : ℕ) :
    l1Norm (r + s) (convUnnorm r s A B) = sliceProb r A * sliceProb s B := by
  unfold l1Norm convUnnorm sliceProb
  have hnn : ∀ x : ZMod (3 ^ (r + s)),
      |((3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B,
          if wordRes3 (r + s) (wordAppend u v) = x then ((2 : ℝ) ^ (A + B))⁻¹ else 0)| =
      (3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B,
          if wordRes3 (r + s) (wordAppend u v) = x then ((2 : ℝ) ^ (A + B))⁻¹ else 0 := fun x =>
    abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
  simp_rw [hnn, ← Finset.mul_sum, ← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity), one_mul, Finset.sum_comm]
  have hinner : ∀ u ∈ sliceFinset r A,
      ∑ x : ZMod (3 ^ (r + s)), ∑ v ∈ sliceFinset s B,
        (if wordRes3 (r + s) (wordAppend u v) = x then ((2 : ℝ) ^ (A + B))⁻¹ else 0) =
      ((2 : ℝ) ^ A)⁻¹ * ∑ _v ∈ sliceFinset s B, ((2 : ℝ) ^ B)⁻¹ := by
    intro u _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _), pow_add, mul_inv]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]

/-- Exact 2-way Fourier factorization of `convUnnorm r s A B`! -/
lemma fourier3_convUnnorm (r s A B : ℕ) (ξ : ZMod (3 ^ (r + s))) :
    fourier3 (r + s) (convUnnorm r s A B) ξ =
      fourier3 (r + s) (nuUnnorm (r + s) r A) ξ *
        syrSliceHatShifted 0 s B (shiftFreqQ 3 s (by omega) ξ A) := by
  rw [fourier3_nuUnnorm, syrSliceHatShifted_eq_sum]
  unfold fourier3 convUnnorm
  have h1 : ∀ x : ZMod (3 ^ (r + s)),
      (((3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B,
          if wordRes3 (r + s) (wordAppend u v) = x then ((2 : ℝ) ^ (A + B))⁻¹ else 0 : ℝ) : ℂ) *
        eQ 3 (r + s) (ξ * x) =
      ((3 : ℂ) ^ (r + s)) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B,
        if wordRes3 (r + s) (wordAppend u v) = x then ((((2 : ℝ) ^ (A + B))⁻¹ : ℝ) : ℂ) * eQ 3 (r + s) (ξ * x) else 0 := fun x => by
    push_cast; rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hc : ((((3 : ℝ) ^ (r + s))⁻¹ : ℝ) : ℂ) * ((3 : ℂ) ^ (r + s)) = 1 := by
    push_cast; exact inv_mul_cancel₀ (pow_ne_zero (r + s) (by norm_num))
  rw [hc, one_mul, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huA : wordSum0 u = A := mem_sliceFinset_iff.mp hu
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
  have hchar : eQ 3 (r + s) (ξ * wordRes3 (r + s) (wordAppend u v)) =
      eQ 3 (r + s) (ξ * wordRes3 (r + s) u) *
        eQ 3 s (shiftFreqQ 3 s (by omega) ξ A * wordRes3 s v) := by
    rw [wordRes3_append, huA, mul_add, eQ_add]
    congr 1
    have hre : ξ * ((3 : ZMod (3 ^ (r + s))) ^ r * invTwo (3 ^ (r + s)) ^ A * wordRes3 (r + s) v) =
        (3 : ZMod (3 ^ (r + s))) ^ r * (ξ * invTwo (3 ^ (r + s)) ^ A * wordRes3 (r + s) v) := by ring
    rw [hre, eQ_three_pow_mul_w260]
    congr 1
    rw [map_mul, map_mul, map_pow, projHom_invTwo odd_three_w260, projHom_wordRes3_w260]
    rfl
  have hpow : ((((2 : ℝ) ^ (A + B))⁻¹ : ℝ) : ℂ) =
      ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ B)⁻¹ : ℝ) : ℂ) := by
    rw [pow_add, mul_inv]; push_cast; rfl
  rw [hchar, hpow]
  change _ = ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) * eQ 3 (r + s) (ξ * wordRes3 (r + s) u) *
    (((((2 : ℝ) ^ B)⁻¹ : ℝ) : ℂ) * eQ 3 s (shiftFreqQ 3 s (by omega) ξ A * wordRes3 s v))
  ring

/-- Decomposition of `hSliceUnnorm (r + s) T` as `∑ A ∈ range (T + 1), convUnnorm r s A (T - A)`. -/
lemma hSliceUnnorm_eq_sum_convUnnorm (r s T : ℕ) (x : ZMod (3 ^ (r + s))) :
    hSliceUnnorm (r + s) T x = ∑ A ∈ Finset.range (T + 1), convUnnorm r s A (T - A) x := by
  unfold hSliceUnnorm nuUnnorm convUnnorm
  rw [← Finset.mul_sum]; congr 1
  have hrew : ∑ A ∈ Finset.range (T + 1), ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s (T - A),
        (if wordRes3 (r + s) (wordAppend u v) = x then ((2 : ℝ) ^ (A + (T - A)))⁻¹ else 0) =
      ∑ A ∈ Finset.range (T + 1), ∑ p ∈ sliceFinset r A ×ˢ sliceFinset s (T - A),
        (if wordRes3 (r + s) (wordAppend p.1 p.2) = x then ((2 : ℝ) ^ T)⁻¹ else 0) := by
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAT : A ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => by rw [Nat.add_sub_of_le hAT]
  rw [hrew, Finset.sum_sigma']
  refine Finset.sum_bij (fun w _ => ⟨wordSum0 (wordPrefix w), (wordPrefix w, wordSuffix w)⟩) ?_ ?_ ?_ ?_
  · intro w hw
    have hwT : wordSum0 w = T := mem_sliceFinset_iff.mp hw
    have hsp := wordSum0_split w
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_sliceFinset_iff, mem_sliceFinset_iff]
    dsimp only
    exact ⟨by omega, rfl, by omega⟩
  · intro w₁ _ w₂ _ heq
    have h1 : wordPrefix w₁ = wordPrefix w₂ := congrArg (fun p => p.2.1) heq
    have h2 : wordSuffix w₁ = wordSuffix w₂ := congrArg (fun p => p.2.2) heq
    ext i; refine Fin.addCases (fun a => congrFun h1 a) (fun b => congrFun h2 b) i
  · rintro ⟨A, ⟨u, v⟩⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_sliceFinset_iff, mem_sliceFinset_iff] at hp
    refine ⟨wordAppend u v, mem_sliceFinset_iff.mpr (by rw [wordSum0_wordAppend, hp.2.1, hp.2.2]; omega), ?_⟩
    have hp1 : wordPrefix (wordAppend u v) = u := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
    have hp2 : wordSuffix (wordAppend u v) = v := by ext i; simp [wordSuffix, wordAppend, Fin.append_right]
    ext <;> simp [hp1, hp2, hp.2.1]
  · intro w _
    have hw_eq : w = wordAppend (wordPrefix w) (wordSuffix w) := by
      ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [wordPrefix, wordSuffix, wordAppend]
    conv_lhs => rw [hw_eq]

/-- Key single-slice `L^1` oscillation bound for `convUnnorm r (s + 1) A B` via Parseval + Theorem 2! -/
lemma l1Norm_convUnnorm_diff_le (r s A B : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ η : ZMod (3 ^ (s + 1)), ¬ 3 ∣ η.val → ‖syrSliceHatShifted 0 (s + 1) B η‖ ≤ M) :
    l1Norm (r + (s + 1)) (fun x =>
      convUnnorm r (s + 1) A B x -
        condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A B)
          (projHom 3 (Nat.le_succ (r + s)) x)) ≤
      M * Real.sqrt (l2NormSq (r + (s + 1)) (nuUnnorm (r + (s + 1)) r A)) := by
  let g : ZMod (3 ^ (r + (s + 1))) → ℝ := fun x =>
    convUnnorm r (s + 1) A B x -
      condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A B) (projHom 3 (Nat.le_succ (r + s)) x)
  have h1 : l1Norm (r + (s + 1)) g ≤ Real.sqrt (l2NormSq (r + (s + 1)) g) :=
    l1Norm_le_sqrt_l2NormSq (r + (s + 1)) g
  have h2 : l2NormSq (r + (s + 1)) g ≤ M ^ 2 * l2NormSq (r + (s + 1)) (nuUnnorm (r + (s + 1)) r A) := by
    rw [parseval_zmod3 (r + (s + 1)) g, parseval_zmod3 (r + (s + 1)) (nuUnnorm (r + (s + 1)) r A), Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    by_cases h3 : 3 ∣ ξ.val
    · have h0 : fourier3 (r + (s + 1)) g ξ = 0 :=
        fourier3_sub_condExp3_eq_zero_of_dvd_three (r + s) (convUnnorm r (s + 1) A B) h3
      rw [h0, norm_zero, zero_pow (by decide)]; positivity
    · have hfg : fourier3 (r + (s + 1)) g ξ = fourier3 (r + (s + 1)) (convUnnorm r (s + 1) A B) ξ := by
        have hsub : fourier3 (r + (s + 1)) g ξ = fourier3 (r + (s + 1)) (convUnnorm r (s + 1) A B) ξ -
            fourier3 (r + (s + 1)) (fun x => condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A B)
              (projHom 3 (Nat.le_succ (r + s)) x)) ξ := by
          unfold fourier3 g
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun x _ => by push_cast; ring
        have h0 : fourier3 (r + (s + 1)) (fun x => condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A B)
              (projHom 3 (Nat.le_succ (r + s)) x)) ξ = 0 :=
          fourier3_pullback_eq_zero_of_not_dvd_three (r + s) (condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A B)) h3
        rw [hsub, h0, sub_zero]
      rw [hfg, fourier3_convUnnorm r (s + 1) A B ξ, norm_mul, mul_pow]
      have hη : ¬ 3 ∣ (shiftFreqQ 3 (s + 1) (by omega) ξ A).val :=
        shiftFreqQ_not_dvd_q odd_three_w260 (by omega) (by omega) h3 A
      have hbd : ‖syrSliceHatShifted 0 (s + 1) B (shiftFreqQ 3 (s + 1) (by omega) ξ A)‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM _ hη) 2
      rw [mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
  calc l1Norm (r + (s + 1)) g ≤ Real.sqrt (l2NormSq (r + (s + 1)) g) := h1
    _ ≤ Real.sqrt (M ^ 2 * l2NormSq (r + (s + 1)) (nuUnnorm (r + (s + 1)) r A)) := Real.sqrt_le_sqrt h2
    _ = M * Real.sqrt (l2NormSq (r + (s + 1)) (nuUnnorm (r + (s + 1)) r A)) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]

/-- Non-dependent wrapper for `condExp3 h (hSliceUnnorm k S)` (`0` when `j > k`). -/
noncomputable def hSliceProj (k S j : ℕ) : ZMod (3 ^ j) → ℝ :=
  if h : j ≤ k then condExp3 h (hSliceUnnorm k S) else fun _ => 0

lemma hSliceProj_eq {k S j : ℕ} (h : j ≤ k) :
    hSliceProj k S j = condExp3 h (hSliceUnnorm k S) := by
  unfold hSliceProj; exact dite_eq_left h

/-- **Theorem 3 (`theorem_termB_coarsening_superpoly_decay`):**
    100% unconditional super-polynomial `Term B` coarsening bound for every fixed-sum slice `S ≤ 3 * k`
    and every coarsening depth `m' ∈ [√k / 2, k]`! -/
theorem theorem_termB_coarsening_superpoly_decay
    (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k m' S : ℕ) (hmk : m' ≤ k), 1 ≤ m' → k ≤ 4 * m' ^ 2 → S ≤ 3 * k →
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤
          C / (k : ℝ) ^ A := by
  set A' : ℕ := 2 * (A + 5)
  obtain ⟨C_sl, hC_sl, hsl⟩ := theorem_shifted_modulus_slice_superpoly_decay A' 0
  obtain ⟨ρ, hρ0, hρ1, htail⟩ := sliceProb_lower_tail_185
  obtain ⟨C_exp, hC_exp, hexp⟩ := exp_decay_le_inv_pow hρ0 hρ1 (2 * (A + 2))
  set K_cut : ℕ := 4 * 48 ^ 2 + 100
  set C_step : ℝ := (24 : ℝ) ^ A' * C_sl * 64 + 2 * (16 : ℝ) ^ (A + 2) * C_exp
  set C : ℝ := max (2 * (K_cut : ℝ) ^ A) C_step
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun k m' S hmk hm'1 hkm' hSk => ?_⟩
  by_cases hsmall : k < K_cut
  · have hk1 : 1 ≤ k := hm'1.trans hmk
    have hl1_le2 : l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤ 2 := by
      have h1 : l1Norm k (hSliceUnnorm k S) ≤ 1 := by
        have hnn : l1Norm k (hSliceUnnorm k S) = ((3 : ℝ) ^ k)⁻¹ * ∑ x : ZMod (3 ^ k), hSliceUnnorm k S x := by
          unfold l1Norm; congr 1; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hSliceUnnorm_nonneg k S x)
        rw [hnn, avg_hSliceUnnorm]
        have := sum_sliceProb_le_one k {S}; simpa using this
      have h2 : l1Norm k (fun x => condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤ 1 := by
        rw [l1Norm_pullback]; exact (l1Norm_condExp3_le hmk _).trans h1
      exact (l1Norm_sub_le k _ _).trans (by linarith)
    have h2le : 2 ≤ C / (k : ℝ) ^ A := by
      rw [le_div_iff₀ (by exact_mod_cast (by positivity : 0 < k ^ A))]
      calc 2 * (k : ℝ) ^ A ≤ 2 * (K_cut : ℝ) ^ A :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) A) (by norm_num)
        _ ≤ C := le_max_left _ _
    exact hl1_le2.trans h2le
  · push Not at hsmall
    have hm'48 : 48 ≤ m' := by
      by_contra hlt; push Not at hlt
      have : 4 * m' ^ 2 < 4 * 48 ^ 2 := by nlinarith
      dsimp only [K_cut] at hsmall; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    -- Step 1: Martingale telescoping from `m'` to `k` using `hSliceProj`!
    have htele : l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤
        ∑ j ∈ Finset.Ico m' k,
          l1Norm (j + 1) (fun y => hSliceProj k S (j + 1) y - hSliceProj k S j (projHom 3 (Nat.le_succ j) y)) := by
      have hind : ∀ n : ℕ, ∀ hmn : m' ≤ n, n ≤ k →
          l1Norm n (fun x => hSliceProj k S n x - hSliceProj k S m' (projHom 3 hmn x)) ≤
          ∑ j ∈ Finset.Ico m' n,
            l1Norm (j + 1) (fun y => hSliceProj k S (j + 1) y - hSliceProj k S j (projHom 3 (Nat.le_succ j) y)) := by
        intro n hmn hnk
        induction n, hmn using Nat.le_induction with
        | base =>
          simp only [projHom_rfl, sub_self, l1Norm, abs_zero, Finset.sum_const_zero, mul_zero,
            Finset.Ico_self, Finset.sum_empty, le_rfl]
        | succ n hmn ih =>
          rw [Finset.sum_Ico_succ_top hmn]
          have hsplit : ∀ x : ZMod (3 ^ (n + 1)),
              hSliceProj k S (n + 1) x - hSliceProj k S m' (projHom 3 (Nat.le_succ_of_le hmn) x) =
              (hSliceProj k S (n + 1) x - hSliceProj k S n (projHom 3 (Nat.le_succ n) x)) +
              (hSliceProj k S n (projHom 3 (Nat.le_succ n) x) -
                hSliceProj k S m' (projHom 3 hmn (projHom 3 (Nat.le_succ n) x))) := fun x => by
            rw [projHom_comp_w]; ring
          simp_rw [hsplit]
          refine (l1Norm_add_le (n + 1) _ _).trans ?_
          have hpb := l1Norm_pullback (Nat.le_succ n)
            (fun z => hSliceProj k S n z - hSliceProj k S m' (projHom 3 hmn z))
          rw [hpb]
          linarith [ih (by omega)]
      have htop := hind k hmk le_rfl
      rw [hSliceProj_eq le_rfl, hSliceProj_eq hmk] at htop
      simpa [condExp3_rfl] using htop
    -- Step 2: Bound each single martingale step `j ∈ [m', k)` by `C_step / k^(A + 1)`!
    have hstep : ∀ j ∈ Finset.Ico m' k,
        l1Norm (j + 1) (fun y => hSliceProj k S (j + 1) y - hSliceProj k S j (projHom 3 (Nat.le_succ j) y)) ≤
          C_step / (k : ℝ) ^ (A + 1) := by
      intro j hj
      have hj_lo : m' ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_hi : j < k := (Finset.mem_Ico.mp hj).2
      rw [hSliceProj_eq (by omega : j + 1 ≤ k), hSliceProj_eq (by omega : j ≤ k)]
      set N : ℕ := j + 1
      set s : ℕ := j / 12
      set r : ℕ := N - (s + 1)
      have hN_eq : r + (s + 1) = N := by dsimp only [N, s, r]; omega
      have hN_ge48 : 48 ≤ N := by omega
      have hs1_ge : 1 ≤ s + 1 := by omega
      have hexp_y : ∀ y : ZMod (3 ^ N),
          condExp3 (by omega : N ≤ k) (hSliceUnnorm k S) y -
            condExp3 (by omega : j ≤ k) (hSliceUnnorm k S) (projHom 3 (Nat.le_succ j) y) =
          ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
            (hSliceUnnorm N T y - condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y)) := by
        intro y
        rw [condExp3_hSliceUnnorm_eq_sum (by omega : N ≤ k) S y]
        have hce : condExp3 (by omega : j ≤ k) (hSliceUnnorm k S) (projHom 3 (Nat.le_succ j) y) =
            ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
              condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y) := by
          rw [← condExp3_comp (Nat.le_succ j) (by omega : N ≤ k) (hSliceUnnorm k S)]
          unfold condExp3
          rw [Finset.sum_congr rfl fun x _ => condExp3_hSliceUnnorm_eq_sum (by omega : N ≤ k) S x,
              Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]; ring
        rw [hce, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun T _ => by ring
      simp_rw [hexp_y]
      have htri_T : l1Norm N (fun y => ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
            (hSliceUnnorm N T y - condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y))) ≤
          ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
            l1Norm N (fun y => hSliceUnnorm N T y - condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y)) := by
        refine (l1Norm_sum_le _ N _).trans (Finset.sum_le_sum fun T _ => ?_)
        rw [l1Norm_smul, abs_of_nonneg (sliceProb_nonneg_w260 _ _)]
      have hT_bound : ∀ T ∈ Finset.range (S + 1),
          l1Norm N (fun y => hSliceUnnorm N T y - condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y)) ≤
            ((S + 1 : ℕ) : ℝ) * (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) +
            2 * ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), sliceProb r A_p := by
        intro T hT
        have hTle : T ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
        have haux : ∀ {j' : ℕ} (hj' : j' = r + s),
            l1Norm (j' + 1) (fun y => hSliceUnnorm (j' + 1) T y -
              condExp3 (Nat.le_succ j') (hSliceUnnorm (j' + 1) T) (projHom 3 (Nat.le_succ j') y)) ≤
              ((S + 1 : ℕ) : ℝ) * (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) +
              2 * ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), sliceProb r A_p := by
          intro j' hj'; subst hj'
          have hdecomp : ∀ y : ZMod (3 ^ (r + (s + 1))),
              hSliceUnnorm (r + (s + 1)) T y -
                condExp3 (Nat.le_succ (r + s)) (hSliceUnnorm (r + (s + 1)) T) (projHom 3 (Nat.le_succ (r + s)) y) =
              ∑ A_p ∈ Finset.range (T + 1),
                (convUnnorm r (s + 1) A_p (T - A_p) y -
                  condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A_p (T - A_p))
                    (projHom 3 (Nat.le_succ (r + s)) y)) := by
            intro y
            rw [hSliceUnnorm_eq_sum_convUnnorm r (s + 1) T y]
            have hce_sum : condExp3 (Nat.le_succ (r + s)) (hSliceUnnorm (r + (s + 1)) T)
                  (projHom 3 (Nat.le_succ (r + s)) y) =
                ∑ A_p ∈ Finset.range (T + 1),
                  condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A_p (T - A_p))
                    (projHom 3 (Nat.le_succ (r + s)) y) := by
              unfold condExp3
              rw [Finset.sum_congr rfl fun x _ => hSliceUnnorm_eq_sum_convUnnorm r (s + 1) T x,
                  Finset.sum_comm, Finset.mul_sum]
              rfl
            rw [hce_sum, Finset.sum_sub_distrib]
          rw [show (fun y => hSliceUnnorm (r + s + 1) T y -
                condExp3 (Nat.le_succ (r + s)) (hSliceUnnorm (r + s + 1) T) (projHom 3 (Nat.le_succ (r + s)) y)) =
              fun y => ∑ A_p ∈ Finset.range (T + 1),
                (convUnnorm r (s + 1) A_p (T - A_p) y -
                  condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A_p (T - A_p))
                    (projHom 3 (Nat.le_succ (r + s)) y)) from funext hdecomp]
          refine (l1Norm_sum_le _ _ _).trans ?_
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (T + 1)) (fun A_p => 33 * (r + (s + 1)) ≤ 20 * A_p)]
          refine add_le_add ?_ ?_
          · have hgood : ∀ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 33 * (r + (s + 1)) ≤ 20 * A_p),
                l1Norm (r + (s + 1)) (fun y => convUnnorm r (s + 1) A_p (T - A_p) y -
                  condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A_p (T - A_p))
                    (projHom 3 (Nat.le_succ (r + s)) y)) ≤
                (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) := by
              intro A_p hAp
              have h33 : 33 * (r + (s + 1)) ≤ 20 * A_p := (Finset.mem_filter.mp hAp).2
              have h32 : 3 ^ (r + (s + 1)) ≤ 2 ^ A_p := by
                have h20 : (3 ^ (r + (s + 1))) ^ 20 ≤ (2 ^ A_p) ^ 20 := by
                  rw [← pow_mul, ← pow_mul, mul_comm (r + (s + 1)) 20, pow_mul]
                  calc (3 ^ 20) ^ (r + (s + 1)) ≤ (2 ^ 33) ^ (r + (s + 1)) := Nat.pow_le_pow_left (by norm_num) _
                    _ = 2 ^ (33 * (r + (s + 1))) := by rw [← pow_mul]
                    _ ≤ 2 ^ (20 * A_p) := Nat.pow_le_pow_right (by decide) h33
                    _ = 2 ^ (A_p * 20) := by rw [mul_comm]
                exact (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp h20
              have h1 := l1Norm_convUnnorm_diff_le r s A_p (T - A_p) (by positivity)
                (fun η hη => hsl 0 (s + 1) (T - A_p) hs1_ge (by simp) η hη)
              exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (l2NormSq_nuUnnorm_le_of_three_pow_le h32)) (by positivity))
            calc ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 33 * (r + (s + 1)) ≤ 20 * A_p), _
                ≤ ∑ _A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 33 * (r + (s + 1)) ≤ 20 * A_p),
                    (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) := Finset.sum_le_sum hgood
              _ = (((Finset.range (T + 1)).filter (fun A_p => 33 * (r + (s + 1)) ≤ 20 * A_p)).card : ℝ) *
                    ((C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((S + 1 : ℕ) : ℝ) * (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) := by
                  rw [mul_assoc ((S + 1 : ℕ) : ℝ)]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have hcard : ((Finset.range (T + 1)).filter (fun A_p => 33 * (r + (s + 1)) ≤ 20 * A_p)).card ≤ S + 1 :=
                    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
                  exact_mod_cast hcard
          · have hsub : (Finset.range (T + 1)).filter (fun A_p => ¬ 33 * (r + (s + 1)) ≤ 20 * A_p) ⊆
                (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r) := by
              intro A_p hAp
              simp only [Finset.mem_filter] at hAp ⊢
              refine ⟨hAp.1, ?_⟩
              have hlt : 20 * A_p < 33 * (r + (s + 1)) := by omega
              dsimp only [r, s, N] at *; omega
            have hbad_pt : ∀ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => ¬ 33 * (r + (s + 1)) ≤ 20 * A_p),
                l1Norm (r + (s + 1)) (fun y => convUnnorm r (s + 1) A_p (T - A_p) y -
                  condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A_p (T - A_p))
                    (projHom 3 (Nat.le_succ (r + s)) y)) ≤ 2 * sliceProb r A_p := by
              intro A_p _
              have htri := l1Norm_sub_le (r + (s + 1)) (convUnnorm r (s + 1) A_p (T - A_p))
                (fun y => condExp3 (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A_p (T - A_p))
                  (projHom 3 (Nat.le_succ (r + s)) y))
              rw [l1Norm_pullback] at htri
              have hce := l1Norm_condExp3_le (Nat.le_succ (r + s)) (convUnnorm r (s + 1) A_p (T - A_p))
              change l1Norm (r + s) _ ≤ l1Norm (r + (s + 1)) _ at hce
              have hl1c := l1Norm_convUnnorm r (s + 1) A_p (T - A_p)
              have hp1 : sliceProb (s + 1) (T - A_p) ≤ 1 := by
                have := sum_sliceProb_le_one (s + 1) {T - A_p}; simpa using this
              have hle : sliceProb r A_p * sliceProb (s + 1) (T - A_p) ≤ sliceProb r A_p :=
                mul_le_of_le_one_right (sliceProb_nonneg_w260 _ _) hp1
              linarith
            calc ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => ¬ 33 * (r + (s + 1)) ≤ 20 * A_p), _
                ≤ ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => ¬ 33 * (r + (s + 1)) ≤ 20 * A_p), (2 * sliceProb r A_p) :=
                  Finset.sum_le_sum hbad_pt
              _ ≤ ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), (2 * sliceProb r A_p) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by norm_num) (sliceProb_nonneg_w260 _ _)
              _ = 2 * ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), sliceProb r A_p :=
                  (Finset.mul_sum _ _ _).symm
        exact haux (by dsimp only [r, s, N]; omega)
      have hprob_sum_le1 : ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) ≤ 1 := by
        have hinj : Set.InjOn (fun T => S - T) (Finset.range (S + 1) : Set ℕ) := fun a ha b hb h => by
          have ha' : a ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hb' : b ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          dsimp only at h; omega
        rw [← Finset.sum_image hinj]
        exact sum_sliceProb_le_one (k - N) _
      have hmain_j : ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
            l1Norm N (fun y => hSliceUnnorm N T y - condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y)) ≤
          ((S + 1 : ℕ) : ℝ) * (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r := by
        calc _ ≤ ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
              (((S + 1 : ℕ) : ℝ) * (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r) :=
              Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left
                ((hT_bound T hT).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail r (T + 1)) (by norm_num))))
                (sliceProb_nonneg_w260 _ _)
          _ = (∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T)) * _ := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hprob_sum_le1 (by positivity)
          _ = _ := one_mul _
      have hm'_le_12s : m' ≤ 12 * (s + 1) := by dsimp only [s]; omega
      have hk_le_s2 : (k : ℝ) ≤ (24 : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 := by
        have hnat : k ≤ 24 ^ 2 * (s + 1) ^ 2 := by
          calc k ≤ 4 * m' ^ 2 := hkm'
            _ ≤ 4 * (12 * (s + 1)) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm'_le_12s 2)
            _ = 24 ^ 2 * (s + 1) ^ 2 := by ring
        exact_mod_cast hnat
      have hk_pow_le_s : (k : ℝ) ^ (A + 5) ≤ (24 : ℝ) ^ A' * ((s + 1 : ℕ) : ℝ) ^ A' := by
        have h1 := pow_le_pow_left₀ hk_pos.le hk_le_s2 (A + 5)
        rw [mul_pow, ← pow_mul, ← pow_mul] at h1
        have h2 : 2 * (A + 5) = A' := rfl
        rwa [h2] at h1
      have hterm1 : ((S + 1 : ℕ) : ℝ) * (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1) ≤
          ((24 : ℝ) ^ A' * C_sl * 64) / (k : ℝ) ^ (A + 1) := by
        have hS1 : ((S + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ 4 * k)
        have hsqrt : Real.sqrt (2 * (r : ℝ) + 1) ≤ 4 * (k : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [r, N]; omega : r ≤ k)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          nlinarith
        have hinv_s : (((s + 1 : ℕ) : ℝ) ^ A')⁻¹ ≤ (24 : ℝ) ^ A' / (k : ℝ) ^ (A + 5) := by
          rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
          linarith
        have hk4_le : (k : ℝ) ^ 2 / (k : ℝ) ^ (A + 5) ≤ 1 / (k : ℝ) ^ (A + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow5 : (k : ℝ) ^ (A + 5) = (k : ℝ) ^ (A + 1) * (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
            rw [← pow_add, ← pow_add]
          rw [hpow5]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
          have hle := mul_le_mul_of_nonneg_left hk1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (A + 1) * (k : ℝ) ^ 2)
          linarith
        calc ((S + 1 : ℕ) : ℝ) * (C_sl / ((s + 1 : ℕ) : ℝ) ^ A') * Real.sqrt (2 * (r : ℝ) + 1)
            ≤ (4 * (k : ℝ)) * (C_sl * ((24 : ℝ) ^ A' / (k : ℝ) ^ (A + 5))) * (4 * (k : ℝ)) := by
              rw [div_eq_mul_inv C_sl]
              refine mul_le_mul (mul_le_mul hS1 (mul_le_mul_of_nonneg_left hinv_s hC_sl.le) (by positivity) (by positivity))
                hsqrt (Real.sqrt_nonneg _) (by positivity)
          _ = ((24 : ℝ) ^ A' * C_sl * 16) * ((k : ℝ) ^ 2 / (k : ℝ) ^ (A + 5)) := by ring
          _ ≤ ((24 : ℝ) ^ A' * C_sl * 64) * (1 / (k : ℝ) ^ (A + 1)) := by
              have h16 : (24 : ℝ) ^ A' * C_sl * 16 ≤ (24 : ℝ) ^ A' * C_sl * 64 := by
                have : (0 : ℝ) ≤ (24 : ℝ) ^ A' * C_sl := by positivity
                linarith
              exact mul_le_mul h16 hk4_le (by positivity) (by positivity)
          _ = ((24 : ℝ) ^ A' * C_sl * 64) / (k : ℝ) ^ (A + 1) := by ring
      have hterm2 : 2 * ρ ^ r ≤ (2 * (16 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 1) := by
        have hr_ge : 1 ≤ r := by dsimp only [r, s, N]; omega
        have hm'_le_2r : m' ≤ 2 * r := by dsimp only [r, s, N]; omega
        have hk_le_16r2 : (k : ℝ) ≤ 16 * (r : ℝ) ^ 2 := by
          have hnat : k ≤ 16 * r ^ 2 := by
            calc k ≤ 4 * m' ^ 2 := hkm'
              _ ≤ 4 * (2 * r) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm'_le_2r 2)
              _ = 16 * r ^ 2 := by ring
          exact_mod_cast hnat
        have hk_le_r : (k : ℝ) ^ (A + 2) ≤ (16 : ℝ) ^ (A + 2) * (r : ℝ) ^ (2 * (A + 2)) := by
          have h1 := pow_le_pow_left₀ hk_pos.le hk_le_16r2 (A + 2)
          rwa [mul_pow, ← pow_mul] at h1
        have h1 := hexp r hr_ge
        have hinv_r : ((r : ℝ) ^ (2 * (A + 2)))⁻¹ ≤ (16 : ℝ) ^ (A + 2) / (k : ℝ) ^ (A + 2) := by
          rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hpow_le : (k : ℝ) ^ (A + 1) ≤ (k : ℝ) ^ (A + 2) := pow_le_pow_right₀ hk1 (by omega)
        calc 2 * ρ ^ r ≤ 2 * (C_exp / (r : ℝ) ^ (2 * (A + 2))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 2 * (C_exp * ((r : ℝ) ^ (2 * (A + 2)))⁻¹) := by rw [div_eq_mul_inv]
          _ ≤ 2 * (C_exp * ((16 : ℝ) ^ (A + 2) / (k : ℝ) ^ (A + 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_r hC_exp.le) (by norm_num)
          _ = (2 * (16 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 2) := by ring
          _ ≤ (2 * (16 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      calc l1Norm N _ ≤ _ := htri_T
        _ ≤ _ := hmain_j
        _ ≤ ((24 : ℝ) ^ A' * C_sl * 64) / (k : ℝ) ^ (A + 1) + (2 * (16 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 1) :=
            add_le_add hterm1 hterm2
        _ = C_step / (k : ℝ) ^ (A + 1) := by dsimp only [C_step]; ring
    calc l1Norm k _ ≤ ∑ j ∈ Finset.Ico m' k, _ := htele
      _ ≤ ∑ _j ∈ Finset.Ico m' k, (C_step / (k : ℝ) ^ (A + 1)) := Finset.sum_le_sum hstep
      _ = ((Finset.Ico m' k).card : ℝ) * (C_step / (k : ℝ) ^ (A + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (C_step / (k : ℝ) ^ (A + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (Finset.Ico m' k).card ≤ k := by rw [Nat.card_Ico]; omega
          exact_mod_cast this
      _ = C_step / (k : ℝ) ^ A := by rw [pow_succ']; field_simp [hk_pos.ne']
      _ ≤ C / (k : ℝ) ^ A := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end Section3HarmonicAndTermB

/-! ============================================================================================
## SECTION 4: Theorem 4 — Unconditional `Term A` 3-Factor Fourier Mixing (ALL Densities `f`!)
============================================================================================ -/

section Section4TermAThreeFactorMixing

/-- Exact `k`-step pushed-forward `3`-adic residue in `ZMod (3^(k + m₀))`:
    `pushRes k m₀ w n₀ = wordRes3 (k + m₀) w + 3^k * 2^{-wordSum0 w} * n₀`. -/
def pushRes (k m₀ : ℕ) (w : Fin k → ℕ) (n₀ : ZMod (3 ^ m₀)) : ZMod (3 ^ (k + m₀)) :=
  wordRes3 (k + m₀) w +
    (3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w * (n₀.val : ZMod (3 ^ (k + m₀)))

/-- Unnormalized fixed-sum `k`-step Syracuse transfer operator `P_unnorm k S m₀ f` on `ZMod (3^(k + m₀))`. -/
noncomputable def P_unnorm (k S m₀ : ℕ) (f : ZMod (3 ^ m₀) → ℝ) (x : ZMod (3 ^ (k + m₀))) : ℝ :=
  (3 : ℝ) ^ k * ∑ w ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ *
    ∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then f n₀ else 0

/-- Unnormalized 2-way split operator `Q_unnorm r s A B t d` on `ZMod (3^((r + s) + t))`. -/
noncomputable def Q_unnorm (r s A B t : ℕ) (d : ZMod (3 ^ t) → ℝ) (x : ZMod (3 ^ ((r + s) + t))) : ℝ :=
  (3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((2 : ℝ) ^ (A + B))⁻¹ *
    ∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend u v) n₀ = x then d n₀ else 0

lemma pushRes_proj_k (k m₀ : ℕ) (w : Fin k → ℕ) (n₀ : ZMod (3 ^ m₀)) :
    projHom 3 (by omega : k ≤ k + m₀) (pushRes k m₀ w n₀) = wordRes3 k w := by
  unfold pushRes
  rw [map_add, projHom_wordRes3_w260, map_mul, map_mul, map_pow, map_ofNat]
  have h3k : (3 : ZMod (3 ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ k)
  rw [h3k, zero_mul, zero_mul, add_zero]

lemma pushRes_inj (k m₀ : ℕ) (w : Fin k → ℕ) : Function.Injective (pushRes k m₀ w) := by
  intro n₁ n₂ heq
  unfold pushRes at heq
  have h1 := add_left_cancel heq
  have h2 := congrArg (fun z => (2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * z) h1
  have hc := pow_two_mul_pow_invTwo_qpow odd_three_w260 (k + m₀) (wordSum0 w)
  have h3 : (3 : ZMod (3 ^ (k + m₀))) ^ k * (n₁.val : ZMod (3 ^ (k + m₀))) =
      (3 : ZMod (3 ^ (k + m₀))) ^ k * (n₂.val : ZMod (3 ^ (k + m₀))) := by
    calc (3 : ZMod (3 ^ (k + m₀))) ^ k * (n₁.val : ZMod (3 ^ (k + m₀)))
        = ((2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * invTwo (3 ^ (k + m₀)) ^ wordSum0 w) *
            ((3 : ZMod (3 ^ (k + m₀))) ^ k * (n₁.val : ZMod (3 ^ (k + m₀)))) := by rw [hc, one_mul]
      _ = (2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w *
            ((3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w * (n₁.val : ZMod (3 ^ (k + m₀)))) := by ring
      _ = (2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w *
            ((3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w * (n₂.val : ZMod (3 ^ (k + m₀)))) := h2
      _ = ((2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * invTwo (3 ^ (k + m₀)) ^ wordSum0 w) *
            ((3 : ZMod (3 ^ (k + m₀))) ^ k * (n₂.val : ZMod (3 ^ (k + m₀)))) := by ring
      _ = (3 : ZMod (3 ^ (k + m₀))) ^ k * (n₂.val : ZMod (3 ^ (k + m₀))) := by rw [hc, one_mul]
  have hdiff : ((3 ^ (k + m₀) : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) * ((n₁.val : ℤ) - (n₂.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [mul_sub, sub_eq_zero]; exact h3
  have hdvd : ((3 ^ m₀ : ℕ) : ℤ) ∣ (n₁.val : ℤ) - (n₂.val : ℤ) := by
    rw [pow_add, Nat.cast_mul] at hdiff
    exact (mul_dvd_mul_iff_left (by positivity : ((3 ^ k : ℕ) : ℤ) ≠ 0)).mp hdiff
  have hz : (n₁.val : ZMod (3 ^ m₀)) = (n₂.val : ZMod (3 ^ m₀)) := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ m₀)).mpr hdvd
    push_cast at h0; exact sub_eq_zero.mp h0
  simpa [ZMod.natCast_zmod_val] using hz

lemma pushRes_surj_fiber (k m₀ : ℕ) (w : Fin k → ℕ) (x : ZMod (3 ^ (k + m₀)))
    (hx : projHom 3 (by omega : k ≤ k + m₀) x = wordRes3 k w) :
    ∃ n₀ : ZMod (3 ^ m₀), pushRes k m₀ w n₀ = x := by
  let fib : Finset (ZMod (3 ^ (k + m₀))) :=
    Finset.univ.filter (fun z => projHom 3 (by omega : k ≤ k + m₀) z = wordRes3 k w)
  have hsub : Finset.univ.image (pushRes k m₀ w) ⊆ fib := by
    intro z hz
    obtain ⟨n₀, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pushRes_proj_k k m₀ w n₀⟩
  have hcard : (Finset.univ.image (pushRes k m₀ w)).card = fib.card := by
    rw [Finset.card_image_of_injective _ (pushRes_inj k m₀ w), Finset.card_univ, ZMod.card,
        card_projHom_fiber_w260, Nat.add_sub_cancel_left]
  have heq : Finset.univ.image (pushRes k m₀ w) = fib := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hx_mem : x ∈ Finset.univ.image (pushRes k m₀ w) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨n₀, _, hn₀⟩ := Finset.mem_image.mp hx_mem
  exact ⟨n₀, hn₀⟩

lemma pushRes_proj_tm {k t m₀ : ℕ} (htm : t ≤ m₀) (w : Fin k → ℕ) (n₀ : ZMod (3 ^ m₀)) :
    projHom 3 (by omega : k + t ≤ k + m₀) (pushRes k m₀ w n₀) =
      pushRes k t w (projHom 3 htm n₀) := by
  unfold pushRes
  rw [map_add, projHom_wordRes3_w260, map_mul, map_mul, map_pow, map_pow, map_ofNat,
      projHom_invTwo odd_three_w260, map_natCast]
  congr 1
  -- Show `3^k * (n₀.val : ZMod (3^(k+t))) = 3^k * ((projHom 3 htm n₀).val : ZMod (3^(k+t)))`!
  have hmod : (projHom 3 htm n₀).val = n₀.val % 3 ^ t := by
    conv_lhs => rw [← ZMod.natCast_zmod_val n₀, map_natCast, ZMod.val_natCast]
  have hdiv := Nat.div_add_mod n₀.val (3 ^ t)
  have hnat : 3 ^ k * n₀.val = 3 ^ (k + t) * (n₀.val / 3 ^ t) + 3 ^ k * (n₀.val % 3 ^ t) := by
    calc 3 ^ k * n₀.val = 3 ^ k * (3 ^ t * (n₀.val / 3 ^ t) + n₀.val % 3 ^ t) := by rw [hdiv]
      _ = (3 ^ k * 3 ^ t) * (n₀.val / 3 ^ t) + 3 ^ k * (n₀.val % 3 ^ t) := by ring
      _ = 3 ^ (k + t) * (n₀.val / 3 ^ t) + 3 ^ k * (n₀.val % 3 ^ t) := by rw [← pow_add]
  have hz := congrArg (fun a : ℕ => (a : ZMod (3 ^ (k + t)))) hnat
  have h0 : ((3 ^ (k + t) : ℕ) : ZMod (3 ^ (k + t))) = 0 := ZMod.natCast_self _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h0, zero_mul, zero_add] at hz
  rw [hmod]; push_cast at hz ⊢
  calc (3 : ZMod (3 ^ (k + t))) ^ k * invTwo (3 ^ (k + t)) ^ wordSum0 w * (n₀.val : ZMod (3 ^ (k + t)))
      = invTwo (3 ^ (k + t)) ^ wordSum0 w * ((3 : ZMod (3 ^ (k + t))) ^ k * (n₀.val : ZMod (3 ^ (k + t)))) := by ring
    _ = invTwo (3 ^ (k + t)) ^ wordSum0 w * ((3 : ZMod (3 ^ (k + t))) ^ k * ((n₀.val % 3 ^ t : ℕ) : ZMod (3 ^ (k + t)))) := by rw [hz]
    _ = _ := by ring

/-- Exact identity `P_unnorm k S m₀ (fun _ => 1) x = hSliceUnnorm k S (projHom 3 _ x)`. -/
lemma P_unnorm_one (k S m₀ : ℕ) (x : ZMod (3 ^ (k + m₀))) :
    P_unnorm k S m₀ (fun _ => 1) x = hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) := by
  unfold P_unnorm hSliceUnnorm nuUnnorm
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hx : wordRes3 k w = projHom 3 (by omega : k ≤ k + m₀) x
  · rw [ite_eq_left hx]
    obtain ⟨n₀, hn₀⟩ := pushRes_surj_fiber k m₀ w x hx.symm
    have hsum1 : (∑ n : ZMod (3 ^ m₀), if pushRes k m₀ w n = x then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single n₀]
      · exact ite_eq_left hn₀
      · intro n _ hne; exact ite_eq_right fun h => hne (pushRes_inj k m₀ w (h.trans hn₀.symm))
      · intro h; exact absurd (Finset.mem_univ n₀) h
    rw [hsum1, mul_one]
  · rw [ite_eq_right hx]
    have hsum0 : (∑ n : ZMod (3 ^ m₀), if pushRes k m₀ w n = x then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun n _ => ite_eq_right fun h => hx (by rw [← h, pushRes_proj_k])
    rw [hsum0, mul_zero]

/-- Pullback compatibility: `P_unnorm k S m₀ (g ∘ proj) x = P_unnorm k S t g (proj x)` for `t ≤ m₀`! -/
lemma P_unnorm_pullback {k S t m₀ : ℕ} (htm : t ≤ m₀) (g : ZMod (3 ^ t) → ℝ)
    (x : ZMod (3 ^ (k + m₀))) :
    P_unnorm k S m₀ (fun y => g (projHom 3 htm y)) x =
      P_unnorm k S t g (projHom 3 (by omega : k + t ≤ k + m₀) x) := by
  unfold P_unnorm
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  by_cases hx : projHom 3 (by omega : k ≤ k + m₀) x = wordRes3 k w
  · obtain ⟨n₀, hn₀⟩ := pushRes_surj_fiber k m₀ w x hx
    have hproj : pushRes k t w (projHom 3 htm n₀) = projHom 3 (by omega : k + t ≤ k + m₀) x := by
      rw [← pushRes_proj_tm htm w n₀, hn₀]
    rw [Finset.sum_eq_single n₀]
    · rw [ite_eq_left hn₀, Finset.sum_eq_single (projHom 3 htm n₀)]
      · rw [ite_eq_left hproj]
      · intro z _ hne; exact ite_eq_right fun h => hne (pushRes_inj k t w (h.trans hproj.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro n _ hne; exact ite_eq_right fun h => hne (pushRes_inj k m₀ w (h.trans hn₀.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hl : (∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then g (projHom 3 htm n₀) else 0) = 0 :=
      Finset.sum_eq_zero fun n₀ _ => ite_eq_right fun h => hx (by rw [← h, pushRes_proj_k])
    have hr : (∑ z : ZMod (3 ^ t), if pushRes k t w z = projHom 3 (by omega : k + t ≤ k + m₀) x then g z else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hx (by
        have h1 := congrArg (projHom 3 (by omega : k ≤ k + t)) h
        rw [pushRes_proj_k, projHom_comp_w] at h1; exact h1.symm)
    rw [hl, hr]

lemma P_unnorm_add (k S m₀ : ℕ) (f g : ZMod (3 ^ m₀) → ℝ) (x : ZMod (3 ^ (k + m₀))) :
    P_unnorm k S m₀ (fun y => f y + g y) x = P_unnorm k S m₀ f x + P_unnorm k S m₀ g x := by
  unfold P_unnorm
  have h1 : ∀ w ∈ sliceFinset k S,
      (∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then f n₀ + g n₀ else 0) =
      (∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then f n₀ else 0) +
      (∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then g n₀ else 0) := fun w _ => by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n₀ _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun w hw => by rw [h1 w hw, mul_add], Finset.sum_add_distrib, mul_add]

lemma P_unnorm_sum {ι : Type*} (s : Finset ι) (k S m₀ : ℕ) (f : ι → ZMod (3 ^ m₀) → ℝ)
    (x : ZMod (3 ^ (k + m₀))) :
    P_unnorm k S m₀ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, P_unnorm k S m₀ (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp [P_unnorm]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [P_unnorm_add, ih]

lemma P_unnorm_eq_sum_Q_unnorm (r s S t : ℕ) (d : ZMod (3 ^ t) → ℝ) (x : ZMod (3 ^ ((r + s) + t))) :
    P_unnorm (r + s) S t d x = ∑ A ∈ Finset.range (S + 1), Q_unnorm r s A (S - A) t d x := by
  unfold P_unnorm Q_unnorm
  conv_rhs => rw [← Finset.mul_sum]
  congr 1
  have hrew : ∑ A ∈ Finset.range (S + 1), ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s (S - A),
        ((2 : ℝ) ^ (A + (S - A)))⁻¹ * (∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend u v) n₀ = x then d n₀ else 0) =
      ∑ A ∈ Finset.range (S + 1), ∑ p ∈ sliceFinset r A ×ˢ sliceFinset s (S - A),
        ((2 : ℝ) ^ S)⁻¹ * (∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend p.1 p.2) n₀ = x then d n₀ else 0) := by
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAS : A ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => by rw [Nat.add_sub_of_le hAS]
  rw [hrew, Finset.sum_sigma']
  refine Finset.sum_bij (fun w _ => ⟨wordSum0 (wordPrefix w), (wordPrefix w, wordSuffix w)⟩) ?_ ?_ ?_ ?_
  · intro w hw
    have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw
    have hsp := wordSum0_split w
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_sliceFinset_iff, mem_sliceFinset_iff]
    dsimp only
    exact ⟨by omega, rfl, by omega⟩
  · intro w₁ _ w₂ _ heq
    have h1 : wordPrefix w₁ = wordPrefix w₂ := congrArg (fun p => p.2.1) heq
    have h2 : wordSuffix w₁ = wordSuffix w₂ := congrArg (fun p => p.2.2) heq
    ext i; refine Fin.addCases (fun a => congrFun h1 a) (fun b => congrFun h2 b) i
  · rintro ⟨A, ⟨u, v⟩⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_sliceFinset_iff, mem_sliceFinset_iff] at hp
    refine ⟨wordAppend u v, mem_sliceFinset_iff.mpr (by rw [wordSum0_wordAppend, hp.2.1, hp.2.2]; omega), ?_⟩
    have hp1 : wordPrefix (wordAppend u v) = u := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
    have hp2 : wordSuffix (wordAppend u v) = v := by ext i; simp [wordSuffix, wordAppend, Fin.append_right]
    ext <;> simp [hp1, hp2, hp.2.1]
  · intro w _
    have hw_eq : w = wordAppend (wordPrefix w) (wordSuffix w) := by
      ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [wordPrefix, wordSuffix, wordAppend]
    conv_lhs => rw [hw_eq]

/-- Trivial `L^1` contraction bound for `Q_unnorm r s A B t d`. -/
lemma l1Norm_Q_unnorm_le (r s A B t : ℕ) (d : ZMod (3 ^ t) → ℝ) :
    l1Norm ((r + s) + t) (Q_unnorm r s A B t d) ≤ sliceProb r A * sliceProb s B * l1Norm t d := by
  unfold l1Norm Q_unnorm sliceProb
  have hpt : ∀ x : ZMod (3 ^ ((r + s) + t)),
      |(3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((2 : ℝ) ^ (A + B))⁻¹ *
          ∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend u v) n₀ = x then d n₀ else 0| ≤
      (3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((2 : ℝ) ^ (A + B))⁻¹ *
          ∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend u v) n₀ = x then |d n₀| else 0 := by
    intro x
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n₀ _ => ?_)) (by positivity)
    split_ifs <;> simp
  have hpow : ((3 : ℝ) ^ ((r + s) + t))⁻¹ * (3 : ℝ) ^ (r + s) = ((3 : ℝ) ^ t)⁻¹ := by
    rw [pow_add, mul_inv]; field_simp [(by positivity : (3 : ℝ) ^ (r + s) ≠ 0)]
  calc ((3 : ℝ) ^ ((r + s) + t))⁻¹ * ∑ x : ZMod (3 ^ ((r + s) + t)), _
      ≤ ((3 : ℝ) ^ ((r + s) + t))⁻¹ * ∑ x : ZMod (3 ^ ((r + s) + t)),
          ((3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((2 : ℝ) ^ (A + B))⁻¹ *
            ∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend u v) n₀ = x then |d n₀| else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    _ = ((3 : ℝ) ^ t)⁻¹ * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((2 : ℝ) ^ (A + B))⁻¹ *
          ∑ n₀ : ZMod (3 ^ t), ∑ x : ZMod (3 ^ ((r + s) + t)),
            if pushRes (r + s) t (wordAppend u v) n₀ = x then |d n₀| else 0 := by
        rw [← Finset.mul_sum, ← mul_assoc, hpow]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (∑ _u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹) * (∑ _v ∈ sliceFinset s B, ((2 : ℝ) ^ B)⁻¹) *
          (((3 : ℝ) ^ t)⁻¹ * ∑ n₀ : ZMod (3 ^ t), |d n₀|) := by
        have hcol : ∀ u v, (∑ n₀ : ZMod (3 ^ t), ∑ x : ZMod (3 ^ ((r + s) + t)),
              if pushRes (r + s) t (wordAppend u v) n₀ = x then |d n₀| else 0) =
            ∑ n₀ : ZMod (3 ^ t), |d n₀| := fun u v =>
          Finset.sum_congr rfl fun n₀ _ => by rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        simp_rw [hcol, pow_add, mul_inv]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **EXACT 3-FACTOR FOURIER IDENTITY (`fourier3_Q_unnorm`):**
    `widehat{Q_{r, s; A, B} d}(ξ) = widehat{nu_{r, A}^{(r+s+t)}}(ξ) * syrSliceHatShifted t s B (2^{-A} ξ) * widehat{d}(2^{-(A+B)} ξ)`! -/
lemma fourier3_Q_unnorm (r s A B t : ℕ) (d : ZMod (3 ^ t) → ℝ) (ξ : ZMod (3 ^ ((r + s) + t))) :
    fourier3 ((r + s) + t) (Q_unnorm r s A B t d) ξ =
      fourier3 ((r + s) + t) (nuUnnorm ((r + s) + t) r A) ξ *
        syrSliceHatShifted t s B (shiftFreqQ 3 (s + t) (by omega) ξ A) *
        fourier3 t d (shiftFreqQ 3 t (by omega) ξ (A + B)) := by
  rw [fourier3_nuUnnorm, syrSliceHatShifted_eq_sum]
  unfold fourier3 Q_unnorm
  have h1 : ∀ x : ZMod (3 ^ ((r + s) + t)),
      (((3 : ℝ) ^ (r + s) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((2 : ℝ) ^ (A + B))⁻¹ *
          ∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend u v) n₀ = x then d n₀ else 0 : ℝ) : ℂ) *
        eQ 3 ((r + s) + t) (ξ * x) =
      ((3 : ℂ) ^ (r + s)) * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((((2 : ℝ) ^ (A + B))⁻¹ : ℝ) : ℂ) *
        ∑ n₀ : ZMod (3 ^ t), if pushRes (r + s) t (wordAppend u v) n₀ = x then (d n₀ : ℂ) * eQ 3 ((r + s) + t) (ξ * x) else 0 := fun x => by
    push_cast; rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun n₀ _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hpow : ((((3 : ℝ) ^ ((r + s) + t))⁻¹ : ℝ) : ℂ) * ((3 : ℂ) ^ (r + s)) = ((((3 : ℝ) ^ t)⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [pow_add, mul_inv]
    have h3rs : (3 : ℂ) ^ (r + s) ≠ 0 := pow_ne_zero (r + s) (by norm_num)
    field_simp [h3rs]
  rw [hpow, Finset.sum_comm]
  have hswap : (∑ u ∈ sliceFinset r A, ∑ x : ZMod (3 ^ ((r + s) + t)),
        ∑ v ∈ sliceFinset s B, ((((2 : ℝ) ^ (A + B))⁻¹ : ℝ) : ℂ) *
          ∑ n₀ : ZMod (3 ^ t), (if pushRes (r + s) t (wordAppend u v) n₀ = x then (d n₀ : ℂ) * eQ 3 ((r + s) + t) (ξ * x) else 0)) =
      ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((((2 : ℝ) ^ (A + B))⁻¹ : ℝ) : ℂ) *
        ∑ n₀ : ZMod (3 ^ t), (d n₀ : ℂ) * eQ 3 ((r + s) + t) (ξ * pushRes (r + s) t (wordAppend u v) n₀) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n₀ _ => by
      rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
  rw [hswap]
  have hchar : ∀ u ∈ sliceFinset r A, ∀ v ∈ sliceFinset s B, ∀ n₀ : ZMod (3 ^ t),
      eQ 3 ((r + s) + t) (ξ * pushRes (r + s) t (wordAppend u v) n₀) =
      eQ 3 ((r + s) + t) (ξ * wordRes3 ((r + s) + t) u) *
      eQ 3 (s + t) (shiftFreqQ 3 (s + t) (by omega) ξ A * wordRes3 (s + t) v) *
      eQ 3 t (shiftFreqQ 3 t (by omega) ξ (A + B) * n₀) := by
    intro u hu v hv n₀
    have huA : wordSum0 u = A := mem_sliceFinset_iff.mp hu
    have hvB : wordSum0 v = B := mem_sliceFinset_iff.mp hv
    have huv : wordSum0 (wordAppend u v) = A + B := by rw [wordSum0_wordAppend, huA, hvB]
    unfold pushRes
    rw [huv, wordRes3_append, huA, mul_add, mul_add, eQ_add, eQ_add]
    congr 1
    · congr 1
      have hre : ξ * ((3 : ZMod (3 ^ ((r + s) + t))) ^ r * invTwo (3 ^ ((r + s) + t)) ^ A * wordRes3 ((r + s) + t) v) =
          (3 : ZMod (3 ^ ((r + s) + t))) ^ r * (ξ * invTwo (3 ^ ((r + s) + t)) ^ A * wordRes3 ((r + s) + t) v) := by ring
      have haux : ∀ {M : ℕ} (hM : M = r + (s + t)) (η : ZMod (3 ^ M)),
          eQ 3 M ((3 : ZMod (3 ^ M)) ^ r * (η * invTwo (3 ^ M) ^ A * wordRes3 M v)) =
          eQ 3 (s + t) (shiftFreqQ 3 (s + t) (by omega) η A * wordRes3 (s + t) v) := by
        intro M hM η; subst hM
        rw [eQ_three_pow_mul_w260, map_mul, map_mul, map_pow, projHom_invTwo odd_three_w260, projHom_wordRes3_w260]
        rfl
      rw [hre]; exact haux (by omega) ξ
    · have hre : ξ * ((3 : ZMod (3 ^ ((r + s) + t))) ^ (r + s) * invTwo (3 ^ ((r + s) + t)) ^ (A + B) *
            (n₀.val : ZMod (3 ^ ((r + s) + t)))) =
          (3 : ZMod (3 ^ ((r + s) + t))) ^ (r + s) *
            (ξ * invTwo (3 ^ ((r + s) + t)) ^ (A + B) * (n₀.val : ZMod (3 ^ ((r + s) + t)))) := by ring
      rw [hre, eQ_three_pow_mul_w260, map_mul, map_mul, map_pow, map_natCast,
          projHom_invTwo odd_three_w260, ZMod.natCast_zmod_val]
      rfl
  have hinner : ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset s B, ((((2 : ℝ) ^ (A + B))⁻¹ : ℝ) : ℂ) *
        ∑ n₀ : ZMod (3 ^ t), (d n₀ : ℂ) * eQ 3 ((r + s) + t) (ξ * pushRes (r + s) t (wordAppend u v) n₀) =
      (∑ u ∈ sliceFinset r A, ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) * eQ 3 ((r + s) + t) (ξ * wordRes3 ((r + s) + t) u)) *
      (∑ v ∈ sliceFinset s B, ((((2 : ℝ) ^ B)⁻¹ : ℝ) : ℂ) * eQ 3 (s + t) (shiftFreqQ 3 (s + t) (by omega) ξ A * wordRes3 (s + t) v)) *
      (∑ n₀ : ZMod (3 ^ t), (d n₀ : ℂ) * eQ 3 t (shiftFreqQ 3 t (by omega) ξ (A + B) * n₀)) := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₀ _ => ?_
    rw [hchar u hu v hv n₀, pow_add, mul_inv]; push_cast; ring
  rw [hinner]; ring

/-- If `3 ∣ ξ.val` and `1 ≤ t ≤ N`, then `3 ∣ (shiftFreqQ 3 t _ ξ e).val`. -/
lemma dvd_three_shiftFreqQ {t N : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) {ξ : ZMod (3 ^ N)}
    (h3 : 3 ∣ ξ.val) (e : ℕ) : 3 ∣ (shiftFreqQ 3 t htN ξ e).val := by
  have hdvd3t : 3 ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  let f : ZMod (3 ^ t) →+* ZMod 3 := ZMod.castHom hdvd3t (ZMod 3)
  rw [← ZMod.natCast_eq_zero_iff]
  have hf_eq : f (shiftFreqQ 3 t htN ξ e) = ((shiftFreqQ 3 t htN ξ e).val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (shiftFreqQ 3 t htN ξ e)]
    rw [map_natCast]
  rw [← hf_eq]
  unfold shiftFreqQ
  rw [map_mul]
  have hproj0 : f (projHom 3 htN ξ) = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
    rw [map_natCast, map_natCast, ZMod.natCast_eq_zero_iff]
    exact h3
  rw [hproj0, zero_mul]

/-- **Theorem 4 (`theorem_termA_three_factor_superpoly_decay`):**
    100% unconditional super-polynomial `Term A` 3-factor Fourier mixing bound uniform over ALL
    non-negative probability densities `f` on `ZMod (3^m₀)` (`m₀^2 ≤ 4 * k`, `S ≤ 3 * k`)! -/
theorem theorem_termA_three_factor_superpoly_decay
    (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k m₀ S : ℕ), 1 ≤ k → m₀ ^ 2 ≤ 4 * k → S ≤ 3 * k →
        ∀ f : ZMod (3 ^ m₀) → ℝ, (∀ y, 0 ≤ f y) →
          ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
          l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) ≤ C / (k : ℝ) ^ A := by
  set A' : ℕ := A + 4
  obtain ⟨C_sl, hC_sl, hsl⟩ := theorem_shifted_modulus_slice_superpoly_decay A' 100
  obtain ⟨ρ, hρ0, hρ1, htail⟩ := sliceProb_lower_tail_185
  obtain ⟨C_exp, hC_exp, hexp⟩ := exp_decay_le_inv_pow hρ0 hρ1 (A + 2)
  set K_cut : ℕ := 5000
  set C_step : ℝ := (24 : ℝ) ^ A' * C_sl * 32 + 4 * (2 : ℝ) ^ (A + 2) * C_exp
  set C : ℝ := max (2 * (K_cut : ℝ) ^ A) (2 * C_step)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun k m₀ S hk1 hm₀ hSk f hf0 hfavg => ?_⟩
  have hl1_f : l1Norm m₀ f = 1 := by
    unfold l1Norm
    rw [Finset.sum_congr rfl fun y _ => abs_of_nonneg (hf0 y), hfavg]
  have hl1_fsub1 : l1Norm m₀ (fun y => f y - 1) ≤ 2 := by
    have h1 : l1Norm m₀ (fun _ => (1 : ℝ)) = 1 := by
      unfold l1Norm; simp only [abs_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ (by positivity)
    exact (l1Norm_sub_le m₀ f (fun _ => 1)).trans (by linarith)
  by_cases hsmall : k < K_cut
  · -- For small `k`, use the trivial `L^1` bound `l1Norm (k + m₀) (P_unnorm k S m₀ g) ≤ sliceProb k S * l1Norm m₀ g ≤ 2`!
    have hl1_P : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) ≤ 2 := by
      have h0 := P_unnorm_eq_sum_Q_unnorm k 0 S m₀ (fun y => f y - 1)
      rw [show P_unnorm k S m₀ (fun y => f y - 1) =
          fun x => ∑ A_p ∈ Finset.range (S + 1), Q_unnorm k 0 A_p (S - A_p) m₀ (fun y => f y - 1) x from funext h0]
      refine (l1Norm_sum_le _ _ _).trans ?_
      have hsum_le : ∑ A_p ∈ Finset.range (S + 1), l1Norm ((k + 0) + m₀) (Q_unnorm k 0 A_p (S - A_p) m₀ (fun y => f y - 1)) ≤
          ∑ A_p ∈ Finset.range (S + 1), sliceProb k A_p * l1Norm m₀ (fun y => f y - 1) := by
        refine Finset.sum_le_sum fun A_p _ => ?_
        have h1 := l1Norm_Q_unnorm_le k 0 A_p (S - A_p) m₀ (fun y => f y - 1)
        have hp1 : sliceProb 0 (S - A_p) ≤ 1 := by
          have := sum_sliceProb_le_one 0 {S - A_p}; rwa [Finset.sum_singleton] at this
        have h2 : sliceProb k A_p * sliceProb 0 (S - A_p) ≤ sliceProb k A_p :=
          mul_le_of_le_one_right (sliceProb_nonneg_w260 _ _) hp1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (l1Norm_nonneg _ _))
      rw [← Finset.sum_mul] at hsum_le
      have hp_le1 := sum_sliceProb_le_one k (Finset.range (S + 1))
      exact hsum_le.trans ((mul_le_of_le_one_left (l1Norm_nonneg _ _) hp_le1).trans hl1_fsub1)
    have h2le : 2 ≤ C / (k : ℝ) ^ A := by
      rw [le_div_iff₀ (by exact_mod_cast (by positivity : 0 < k ^ A))]
      calc 2 * (k : ℝ) ^ A ≤ 2 * (K_cut : ℝ) ^ A :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) A) (by norm_num)
        _ ≤ C := le_max_left _ _
    exact hl1_P.trans h2le
  · push Not at hsmall
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    -- Non-dependent martingale sequence `fProj t = condExp3 _ f` (`t ≤ m₀`)
    let fProj : (t : ℕ) → ZMod (3 ^ t) → ℝ := fun t =>
      if h : t ≤ m₀ then condExp3 h f else fun _ => 0
    have hfProj0 : ∀ y : ZMod (3 ^ 0), fProj 0 y = 1 := fun y => by
      dsimp only [fProj]; rw [dite_eq_left (Nat.zero_le m₀)]
      unfold condExp3
      have hall : Finset.univ.filter (fun x : ZMod (3 ^ m₀) => projHom 3 (Nat.zero_le m₀) x = y) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ZMod.val_injective (3 ^ 0) (by have h1 := ZMod.val_lt (projHom 3 (Nat.zero_le m₀) x); have h2 := ZMod.val_lt y; omega)
      rw [hall, Nat.sub_zero, hfavg]
    -- Step 1: Telescope `f - 1 = ∑_{t ∈ range m₀} d_{t + 1} ∘ proj`!
    let dt : (t : ℕ) → ZMod (3 ^ (t + 1)) → ℝ := fun t x =>
      fProj (t + 1) x - fProj t (projHom 3 (Nat.le_succ t) x)
    have htele_f : ∀ y : ZMod (3 ^ m₀),
        f y - 1 = ∑ t ∈ Finset.range m₀,
          if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0 := by
      have hind : ∀ n : ℕ, n ≤ m₀ → ∀ z : ZMod (3 ^ n),
          fProj n z - 1 = ∑ t ∈ Finset.range n,
            if h : t + 1 ≤ n then dt t (projHom 3 h z) else 0 := by
        intro n
        induction n with
        | zero => intro _ z; simp [hfProj0 z]
        | succ n ih =>
          intro hn1 z
          rw [Finset.sum_range_succ, dite_eq_left le_rfl, projHom_rfl]
          have hcongr : ∑ t ∈ Finset.range n, (if h : t + 1 ≤ n + 1 then dt t (projHom 3 h z) else 0) =
              ∑ t ∈ Finset.range n, if h : t + 1 ≤ n then dt t (projHom 3 h (projHom 3 (Nat.le_succ n) z)) else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' : t < n := Finset.mem_range.mp ht
            rw [dite_eq_left (by omega : t + 1 ≤ n + 1), dite_eq_left (by omega : t + 1 ≤ n), projHom_comp_w]
          rw [hcongr, ← ih (by omega) (projHom 3 (Nat.le_succ n) z)]
          dsimp only [dt]; ring
      intro y
      have h := hind m₀ le_rfl y
      dsimp only [fProj] at h; rw [dite_eq_left le_rfl, condExp3_rfl] at h
      exact h
    have hP_tele : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) ≤
        ∑ t ∈ Finset.range m₀, l1Norm (k + (t + 1)) (P_unnorm k S (t + 1) (dt t)) := by
      have hfun : (fun y => f y - 1) = fun y => ∑ t ∈ Finset.range m₀, if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0 :=
        funext htele_f
      rw [hfun, show P_unnorm k S m₀ (fun y => ∑ t ∈ Finset.range m₀, if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0) =
          fun x => ∑ t ∈ Finset.range m₀, P_unnorm k S m₀ (fun y => if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0) x from
        funext fun x => P_unnorm_sum (Finset.range m₀) k S m₀ (fun t y => if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0) x]
      refine (l1Norm_sum_le _ _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have hrew : (fun y => if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0) =
          fun y => dt t (projHom 3 ht1 y) := funext fun y => dite_eq_left ht1
      rw [hrew]
      have hpull : P_unnorm k S m₀ (fun y => dt t (projHom 3 ht1 y)) =
          fun x => P_unnorm k S (t + 1) (dt t) (projHom 3 (by omega : k + (t + 1) ≤ k + m₀) x) :=
        funext fun x => P_unnorm_pullback ht1 (dt t) x
      rw [hpull, l1Norm_pullback (by omega : k + (t + 1) ≤ k + m₀)]
    -- Step 2: Bound each `t ∈ range m₀` term by `C_step / k^(A + 1)`!
    have hdt_l1 : ∀ t ∈ Finset.range m₀, l1Norm (t + 1) (dt t) ≤ 2 := by
      intro t ht
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have h1 : l1Norm (t + 1) (fProj (t + 1)) ≤ 1 := by
        dsimp only [fProj]; rw [dite_eq_left ht1]
        exact (l1Norm_condExp3_le ht1 f).trans hl1_f.le
      have h2 : l1Norm (t + 1) (fun x => fProj t (projHom 3 (Nat.le_succ t) x)) ≤ 1 := by
        rw [l1Norm_pullback]; dsimp only [fProj]; rw [dite_eq_left (by omega : t ≤ m₀)]
        exact (l1Norm_condExp3_le (by omega) f).trans hl1_f.le
      exact (l1Norm_sub_le (t + 1) _ _).trans (by linarith)
    have hdt_zero : ∀ t ∈ Finset.range m₀, ∀ ξ : ZMod (3 ^ (t + 1)), 3 ∣ ξ.val →
        fourier3 (t + 1) (dt t) ξ = 0 := by
      intro t ht ξ h3
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have hce_eq : fProj t = condExp3 (Nat.le_succ t) (fProj (t + 1)) := by
        ext z; dsimp only [fProj]
        rw [dite_eq_left (by omega : t ≤ m₀), dite_eq_left ht1, condExp3_comp]
      have hdt_eq : dt t = fun x => fProj (t + 1) x - condExp3 (Nat.le_succ t) (fProj (t + 1)) (projHom 3 (Nat.le_succ t) x) := by
        ext x; dsimp only [dt]; rw [hce_eq]
      rw [hdt_eq]
      exact fourier3_sub_condExp3_eq_zero_of_dvd_three t (fProj (t + 1)) h3
    set s : ℕ := k / 12
    set r : ℕ := k - s
    have hrs : r + s = k := by dsimp only [r, s]; omega
    have hs_ge1 : 1 ≤ s := by dsimp only [s, K_cut] at *; omega
    have hstep_t : ∀ t ∈ Finset.range m₀,
        l1Norm (k + (t + 1)) (P_unnorm k S (t + 1) (dt t)) ≤ C_step / (k : ℝ) ^ (A + 1) := by
      intro t ht
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have ht_sq : (t + 1) ^ 2 ≤ 100 * s := by
        have h1 : (t + 1) ^ 2 ≤ 4 * k := (Nat.pow_le_pow_left ht1 2).trans hm₀
        have h2 : 4 * k ≤ 100 * s := by dsimp only [s, K_cut] at *; omega
        exact h1.trans h2
      have h32t : 32 * (t + 1) ≤ k := by
        have h1 : (32 * (t + 1)) ^ 2 ≤ k ^ 2 := by
          have h2 : (t + 1) ^ 2 ≤ 4 * k := (Nat.pow_le_pow_left ht1 2).trans hm₀
          have h3 : 4 * 32 ^ 2 ≤ k := by dsimp only [K_cut] at hsmall; omega
          calc (32 * (t + 1)) ^ 2 = 32 ^ 2 * (t + 1) ^ 2 := by ring
            _ ≤ 32 ^ 2 * (4 * k) := Nat.mul_le_mul_left _ h2
            _ = (4 * 32 ^ 2) * k := by ring
            _ ≤ k * k := Nat.mul_le_mul_right k h3
            _ = k ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      have haux : ∀ {k' : ℕ} (hk' : r + s = k'),
          l1Norm (k' + (t + 1)) (P_unnorm k' S (t + 1) (dt t)) ≤
            ((S + 1 : ℕ) : ℝ) * (2 * (C_sl / (s : ℝ) ^ A')) * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r := by
        intro k' hk'; subst hk'
        rw [show P_unnorm (r + s) S (t + 1) (dt t) =
            fun x => ∑ A_p ∈ Finset.range (S + 1), Q_unnorm r s A_p (S - A_p) (t + 1) (dt t) x from
          funext (P_unnorm_eq_sum_Q_unnorm r s S (t + 1) (dt t))]
        refine (l1Norm_sum_le _ _ _).trans ?_
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (S + 1)) (fun A_p => 33 * (r + s) ≤ 20 * A_p)]
        refine add_le_add ?_ ?_
        · -- Good `A_p`: `33 * (r + s) ≤ 20 * A_p` → `3^(r + s + (t + 1)) ≤ 2^A_p`!
          have hgood : ∀ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 33 * (r + s) ≤ 20 * A_p),
              l1Norm ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t)) ≤
                (2 * (C_sl / (s : ℝ) ^ A')) * Real.sqrt (2 * (r : ℝ) + 1) := by
            intro A_p hAp
            have h33 : 33 * (r + s) ≤ 20 * A_p := (Finset.mem_filter.mp hAp).2
            have h32 : 3 ^ ((r + s) + (t + 1)) ≤ 2 ^ A_p := by
              have h20 : (3 ^ ((r + s) + (t + 1))) ^ 20 ≤ (2 ^ A_p) ^ 20 := by
                rw [← pow_mul, ← pow_mul, mul_comm ((r + s) + (t + 1)) 20, pow_mul]
                calc (3 ^ 20) ^ ((r + s) + (t + 1)) ≤ (2 ^ 32) ^ ((r + s) + (t + 1)) := Nat.pow_le_pow_left (by norm_num) _
                  _ = 2 ^ (32 * ((r + s) + (t + 1))) := by rw [← pow_mul]
                  _ ≤ 2 ^ (33 * (r + s)) := Nat.pow_le_pow_right (by decide) (by omega)
                  _ ≤ 2 ^ (20 * A_p) := Nat.pow_le_pow_right (by decide) h33
                  _ = 2 ^ (A_p * 20) := by rw [mul_comm]
              exact (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp h20
            set M : ℝ := 2 * (C_sl / (s : ℝ) ^ A')
            have hM0 : 0 ≤ M := by positivity
            have hL2 : l2NormSq ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t)) ≤
                M ^ 2 * l2NormSq ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p) := by
              rw [parseval_zmod3, parseval_zmod3, Finset.mul_sum]
              refine Finset.sum_le_sum fun ξ _ => ?_
              rw [fourier3_Q_unnorm r s A_p (S - A_p) (t + 1) (dt t) ξ]
              by_cases h3 : 3 ∣ ξ.val
              · have hd3 : 3 ∣ (shiftFreqQ 3 (t + 1) (by omega) ξ (A_p + (S - A_p))).val :=
                  dvd_three_shiftFreqQ (by omega) (by omega) h3 _
                rw [hdt_zero t ht _ hd3, mul_zero, norm_zero, zero_pow (by decide)]; positivity
              · rw [norm_mul, norm_mul, mul_pow, mul_pow]
                have hη : ¬ 3 ∣ (shiftFreqQ 3 (s + (t + 1)) (by omega) ξ A_p).val :=
                  shiftFreqQ_not_dvd_q odd_three_w260 (by omega) (by omega) h3 A_p
                have hbd1 : ‖syrSliceHatShifted (t + 1) s (S - A_p) (shiftFreqQ 3 (s + (t + 1)) (by omega) ξ A_p)‖ ≤
                    C_sl / (s : ℝ) ^ A' := hsl (t + 1) s (S - A_p) hs_ge1 ht_sq _ hη
                have hbd2 : ‖fourier3 (t + 1) (dt t) (shiftFreqQ 3 (t + 1) (by omega) ξ (A_p + (S - A_p)))‖ ≤ 2 :=
                  (norm_fourier3_le_l1Norm _ _ _).trans (hdt_l1 t ht)
                have hprod_le : (‖syrSliceHatShifted (t + 1) s (S - A_p) (shiftFreqQ 3 (s + (t + 1)) (by omega) ξ A_p)‖ *
                      ‖fourier3 (t + 1) (dt t) (shiftFreqQ 3 (t + 1) (by omega) ξ (A_p + (S - A_p)))‖) ^ 2 ≤ M ^ 2 := by
                  refine pow_le_pow_left₀ (by positivity) ?_ 2
                  dsimp only [M]; linarith [mul_le_mul hbd1 hbd2 (norm_nonneg _) (by positivity)]
                rw [mul_pow] at hprod_le
                calc ‖fourier3 ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p) ξ‖ ^ 2 *
                      ‖syrSliceHatShifted (t + 1) s (S - A_p) (shiftFreqQ 3 (s + (t + 1)) (by omega) ξ A_p)‖ ^ 2 *
                      ‖fourier3 (t + 1) (dt t) (shiftFreqQ 3 (t + 1) (by omega) ξ (A_p + (S - A_p)))‖ ^ 2
                    = ‖fourier3 ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p) ξ‖ ^ 2 *
                      (‖syrSliceHatShifted (t + 1) s (S - A_p) (shiftFreqQ 3 (s + (t + 1)) (by omega) ξ A_p)‖ ^ 2 *
                       ‖fourier3 (t + 1) (dt t) (shiftFreqQ 3 (t + 1) (by omega) ξ (A_p + (S - A_p)))‖ ^ 2) := by ring
                  _ ≤ ‖fourier3 ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p) ξ‖ ^ 2 * M ^ 2 :=
                      mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
                  _ = M ^ 2 * ‖fourier3 ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p) ξ‖ ^ 2 := by ring
            calc l1Norm ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t))
                ≤ Real.sqrt (l2NormSq ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t))) :=
                  l1Norm_le_sqrt_l2NormSq _ _
              _ ≤ Real.sqrt (M ^ 2 * l2NormSq ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p)) :=
                  Real.sqrt_le_sqrt hL2
              _ = M * Real.sqrt (l2NormSq ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p)) := by
                  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]
              _ ≤ M * Real.sqrt (2 * (r : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (l2NormSq_nuUnnorm_le_of_three_pow_le h32)) hM0
          calc ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 33 * (r + s) ≤ 20 * A_p), _
              ≤ ∑ _A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 33 * (r + s) ≤ 20 * A_p),
                  (2 * (C_sl / (s : ℝ) ^ A')) * Real.sqrt (2 * (r : ℝ) + 1) := Finset.sum_le_sum hgood
            _ = (((Finset.range (S + 1)).filter (fun A_p => 33 * (r + s) ≤ 20 * A_p)).card : ℝ) *
                  ((2 * (C_sl / (s : ℝ) ^ A')) * Real.sqrt (2 * (r : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((S + 1 : ℕ) : ℝ) * (2 * (C_sl / (s : ℝ) ^ A')) * Real.sqrt (2 * (r : ℝ) + 1) := by
                rw [mul_assoc ((S + 1 : ℕ) : ℝ)]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hcard : ((Finset.range (S + 1)).filter (fun A_p => 33 * (r + s) ≤ 20 * A_p)).card ≤ S + 1 :=
                  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
                exact_mod_cast hcard
        · -- Bad `A_p`: `20 * A_p < 33 * (r + s)` → `20 * A_p ≤ 37 * r`!
          have hsub : (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p) ⊆
              (Finset.range (S + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r) := by
            intro A_p hAp; simp only [Finset.mem_filter] at hAp ⊢
            refine ⟨hAp.1, ?_⟩
            have hlt : 20 * A_p < 33 * (r + s) := by omega
            dsimp only [r, s, K_cut] at *; omega
          have hbad : ∀ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p),
              l1Norm ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t)) ≤ 2 * sliceProb r A_p := by
            intro A_p _
            have h1 := l1Norm_Q_unnorm_le r s A_p (S - A_p) (t + 1) (dt t)
            have hp1 : sliceProb s (S - A_p) ≤ 1 := by
              have := sum_sliceProb_le_one s {S - A_p}; rwa [Finset.sum_singleton] at this
            have h2 : sliceProb r A_p * sliceProb s (S - A_p) ≤ sliceProb r A_p :=
              mul_le_of_le_one_right (sliceProb_nonneg_w260 _ _) hp1
            calc _ ≤ sliceProb r A_p * sliceProb s (S - A_p) * l1Norm (t + 1) (dt t) := h1
              _ ≤ sliceProb r A_p * 2 := mul_le_mul h2 (hdt_l1 t ht) (l1Norm_nonneg _ _) (sliceProb_nonneg_w260 _ _)
              _ = 2 * sliceProb r A_p := by ring
          calc ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p), _
              ≤ ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p), (2 * sliceProb r A_p) :=
                Finset.sum_le_sum hbad
            _ ≤ ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), (2 * sliceProb r A_p) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by norm_num) (sliceProb_nonneg_w260 _ _)
            _ = 2 * ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), sliceProb r A_p := (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * ρ ^ r := mul_le_mul_of_nonneg_left (htail r (S + 1)) (by norm_num)
      have hmain := haux hrs
      -- Bound both terms by `C_step / k^(A + 1)` using `k ≤ 24 * s` and `k ≤ 2 * r`!
      have hk_24s : (k : ℝ) ≤ 24 * (s : ℝ) := by exact_mod_cast (by dsimp only [s, K_cut] at *; omega : k ≤ 24 * s)
      have hterm1 : ((S + 1 : ℕ) : ℝ) * (2 * (C_sl / (s : ℝ) ^ A')) * Real.sqrt (2 * (r : ℝ) + 1) ≤
          ((24 : ℝ) ^ A' * C_sl * 32) / (k : ℝ) ^ (A + 1) := by
        have hS1 : ((S + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ 4 * k)
        have hsqrt : Real.sqrt (2 * (r : ℝ) + 1) ≤ 4 * (k : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [r]; omega : r ≤ k)
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith
        have hpow_s : (k : ℝ) ^ A' ≤ (24 : ℝ) ^ A' * (s : ℝ) ^ A' := by
          have h1 := pow_le_pow_left₀ hk_pos.le hk_24s A'
          rwa [mul_pow] at h1
        have hinv_s : ((s : ℝ) ^ A')⁻¹ ≤ (24 : ℝ) ^ A' / (k : ℝ) ^ A' := by
          rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
        have hk2_le : (k : ℝ) ^ 2 / (k : ℝ) ^ A' ≤ 1 / (k : ℝ) ^ (A + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow4 : (k : ℝ) ^ A' = (k : ℝ) ^ (A + 1) * (k : ℝ) ^ 2 * (k : ℝ) := by
            dsimp only [A']; rw [← pow_add, ← pow_succ]
          rw [hpow4]
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hle := mul_le_mul_of_nonneg_left hk1r (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (A + 1) * (k : ℝ) ^ 2)
          linarith
        calc ((S + 1 : ℕ) : ℝ) * (2 * (C_sl / (s : ℝ) ^ A')) * Real.sqrt (2 * (r : ℝ) + 1)
            ≤ (4 * (k : ℝ)) * (2 * (C_sl * ((24 : ℝ) ^ A' / (k : ℝ) ^ A'))) * (4 * (k : ℝ)) := by
              rw [div_eq_mul_inv C_sl]
              refine mul_le_mul (mul_le_mul hS1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_s hC_sl.le) (by norm_num))
                (by positivity) (by positivity)) hsqrt (Real.sqrt_nonneg _) (by positivity)
          _ = ((24 : ℝ) ^ A' * C_sl * 32) * ((k : ℝ) ^ 2 / (k : ℝ) ^ A') := by ring
          _ ≤ ((24 : ℝ) ^ A' * C_sl * 32) * (1 / (k : ℝ) ^ (A + 1)) :=
              mul_le_mul_of_nonneg_left hk2_le (by positivity)
          _ = ((24 : ℝ) ^ A' * C_sl * 32) / (k : ℝ) ^ (A + 1) := by ring
      have hterm2 : 2 * ρ ^ r ≤ (4 * (2 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 1) := by
        have hr1 : 1 ≤ r := by dsimp only [r, s, K_cut] at *; omega
        have hk_2r : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by dsimp only [r, s, K_cut] at *; omega : k ≤ 2 * r)
        have hpow_r : (k : ℝ) ^ (A + 2) ≤ (2 : ℝ) ^ (A + 2) * (r : ℝ) ^ (A + 2) := by
          have h1 := pow_le_pow_left₀ hk_pos.le hk_2r (A + 2); rwa [mul_pow] at h1
        have hinv_r : ((r : ℝ) ^ (A + 2))⁻¹ ≤ (2 : ℝ) ^ (A + 2) / (k : ℝ) ^ (A + 2) := by
          rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hpow_le : (k : ℝ) ^ (A + 1) ≤ (k : ℝ) ^ (A + 2) := pow_le_pow_right₀ hk1r (by omega)
        calc 2 * ρ ^ r ≤ 2 * (C_exp / (r : ℝ) ^ (A + 2)) := mul_le_mul_of_nonneg_left (hexp r hr1) (by norm_num)
          _ = 2 * (C_exp * ((r : ℝ) ^ (A + 2))⁻¹) := by rw [div_eq_mul_inv]
          _ ≤ 2 * (C_exp * ((2 : ℝ) ^ (A + 2) / (k : ℝ) ^ (A + 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_r hC_exp.le) (by norm_num)
          _ = (2 * (2 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 2) := by ring
          _ ≤ (4 * (2 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 1) := by
              have h24 : 2 * (2 : ℝ) ^ (A + 2) * C_exp ≤ 4 * (2 : ℝ) ^ (A + 2) * C_exp := by
                have : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 2) * C_exp := by positivity
                linarith
              exact (div_le_div_of_nonneg_right h24 (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
      calc l1Norm (k + (t + 1)) (P_unnorm k S (t + 1) (dt t))
          ≤ _ := hmain
        _ ≤ ((24 : ℝ) ^ A' * C_sl * 32) / (k : ℝ) ^ (A + 1) + (4 * (2 : ℝ) ^ (A + 2) * C_exp) / (k : ℝ) ^ (A + 1) :=
            add_le_add hterm1 hterm2
        _ = C_step / (k : ℝ) ^ (A + 1) := by dsimp only [C_step]; ring
    -- Step 3: Sum over `t ∈ range m₀` (`m₀ ≤ 2 * k`)!
    have hm₀_le_2k : (m₀ : ℝ) ≤ 2 * (k : ℝ) := by
      have hnat : m₀ ≤ 2 * k := by
        have h1 : m₀ ^ 2 ≤ (2 * k) ^ 2 := by
          calc m₀ ^ 2 ≤ 4 * k := hm₀
            _ ≤ 4 * k * k := Nat.le_mul_of_pos_right _ (by omega)
            _ = (2 * k) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      exact_mod_cast hnat
    calc l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1))
        ≤ ∑ t ∈ Finset.range m₀, l1Norm (k + (t + 1)) (P_unnorm k S (t + 1) (dt t)) := hP_tele
      _ ≤ ∑ _t ∈ Finset.range m₀, (C_step / (k : ℝ) ^ (A + 1)) := Finset.sum_le_sum hstep_t
      _ = (m₀ : ℝ) * (C_step / (k : ℝ) ^ (A + 1)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (k : ℝ)) * (C_step / (k : ℝ) ^ (A + 1)) := mul_le_mul_of_nonneg_right hm₀_le_2k (by positivity)
      _ = (2 * C_step) / (k : ℝ) ^ A := by rw [pow_succ']; field_simp [hk_pos.ne']
      _ ≤ C / (k : ℝ) ^ A := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end Section4TermAThreeFactorMixing


section Section5And6TaoFullNaturalDensityOne

/-!
# Section 5: Syracuse Word CRT, 1-Epoch `badProb` Contraction, Bucket-Index Induction & Theorem 5
-/

/-- `k`-step 0-indexed Syracuse valuation word matching `wordNum3` and `wordRes3` identically:
    `syrWord 0 n = Fin.elim0`, `syrWord (k + 1) n = Fin.snoc (syrWord k (syrStep n)) (syrExp n - 1)`. -/
def syrWord : (k : ℕ) → ℕ → (Fin k → ℕ)
  | 0, _ => Fin.elim0
  | k + 1, n => Fin.snoc (syrWord k (syrStep n)) (syrExp n - 1)

lemma wordSum0_syrWord (k n : ℕ) (hn : n % 2 = 1) :
    wordSum0 (syrWord k n) = (syrPath k n).sum := by
  induction k generalizing n with
  | zero =>
    unfold syrWord syrPath wordSum0; simp
  | succ k ih =>
    simp only [syrWord, syrPath, List.sum_cons, wordSum0_fin_snoc]
    have hpos : 0 < syrExp n := syrExp_pos hn
    rw [ih (syrStep n) (syrStep_odd n)]
    omega

lemma wordNum3_syrWord (k n : ℕ) (hn : n % 2 = 1) :
    wordNum3 (syrWord k n) = syrOffset (syrPath k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [syrWord, syrPath, syrOffset, syrPath_length, wordNum3_snoc]
    have hpos : 0 < syrExp n := syrExp_pos hn
    rw [Nat.sub_add_cancel hpos, ih (syrStep n) (syrStep_odd n)]
    ring

/-- Cleared-denominator affine identity directly in terms of `syrWord`, `wordSum0`, `wordNum3`. -/
lemma syrAffine_syrWord (k n : ℕ) (hn : n % 2 = 1) :
    2 ^ wordSum0 (syrWord k n) * syrIter k n = 3 ^ k * n + wordNum3 (syrWord k n) := by
  rw [wordSum0_syrWord k n hn, wordNum3_syrWord k n hn]
  exact syrAffine k n

/-- Deterministic universal upper bound `wordNum3 w < 3 ^ k * 2 ^ wordSum0 w` for ALL words `w`. -/
lemma wordNum3_lt_three_pow_mul_two_pow {k : ℕ} (w : Fin k → ℕ) :
    wordNum3 w < 3 ^ k * 2 ^ wordSum0 w := by
  induction k with
  | zero =>
    have hw : w = Fin.elim0 := funext fun i => i.elim0
    subst hw
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [wordNum3_zero, h0]; norm_num
  | succ k ih =>
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
    conv_lhs => rw [hw, wordNum3_snoc]
    conv_rhs => rw [hw, wordSum0_fin_snoc]
    have hih := ih (Fin.init w)
    have h2pos : 0 < 2 ^ (w (Fin.last k) + 1) := by positivity
    have h1 : 2 ^ (w (Fin.last k) + 1) * wordNum3 (Fin.init w) <
        2 ^ (w (Fin.last k) + 1) * (3 ^ k * 2 ^ wordSum0 (Fin.init w)) :=
      Nat.mul_lt_mul_of_pos_left hih h2pos
    have h2 : 3 ^ k ≤ 3 ^ k * 2 ^ (wordSum0 (Fin.init w) + (w (Fin.last k) + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h3 : 2 ^ (w (Fin.last k) + 1) * (3 ^ k * 2 ^ wordSum0 (Fin.init w)) =
        3 ^ k * 2 ^ (wordSum0 (Fin.init w) + (w (Fin.last k) + 1)) := by
      rw [pow_add]; ring
    have h4 : 3 ^ (k + 1) * 2 ^ (wordSum0 (Fin.init w) + (w (Fin.last k) + 1)) =
        3 * (3 ^ k * 2 ^ (wordSum0 (Fin.init w) + (w (Fin.last k) + 1))) := by
      rw [pow_succ']; ring
    omega

/-- Exact `2`-adic congruence characterization of `syrWord k n = w`! -/
lemma syrWord_eq_iff (k : ℕ) (w : Fin k → ℕ) {n : ℕ} (hn : n % 2 = 1) :
    syrWord k n = w ↔ (3 ^ k * n + wordNum3 w) % 2 ^ (wordSum0 w + 1) = 2 ^ wordSum0 w := by
  induction k generalizing n with
  | zero =>
    have hw : w = Fin.elim0 := funext fun i => i.elim0
    subst hw
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    simp only [syrWord, wordNum3_zero, h0, pow_zero, one_mul, add_zero, zero_add, pow_one, hn]
  | succ k ih =>
    set u : Fin k → ℕ := Fin.init w
    set a : ℕ := w (Fin.last k)
    have hw : w = Fin.snoc u a := (Fin.snoc_init_self w).symm
    have hS : wordSum0 w = wordSum0 u + (a + 1) := by rw [hw, wordSum0_fin_snoc]
    have hN : wordNum3 w = 2 ^ (a + 1) * wordNum3 u + 3 ^ k := by rw [hw, wordNum3_snoc]
    have hexp_pos : 0 < syrExp n := syrExp_pos hn
    have hsplit_eq : syrWord (k + 1) n = w ↔ syrWord k (syrStep n) = u ∧ syrExp n = a + 1 := by
      constructor
      · intro h
        have h1 : Fin.snoc (α := fun _ => ℕ) (syrWord k (syrStep n)) (syrExp n - 1) =
            Fin.snoc (α := fun _ => ℕ) u a := by rwa [← hw]
        have hu : syrWord k (syrStep n) = u := by
          have := congrArg Fin.init h1; simpa using this
        have ha : syrExp n - 1 = a := by
          have := congrFun h1 (Fin.last k); simpa using this
        exact ⟨hu, by omega⟩
      · rintro ⟨hu, ha⟩
        rw [hw, syrWord, hu, show syrExp n - 1 = a by omega]
    rw [hsplit_eq, hS, hN]
    have hlin : 3 ^ (k + 1) * n + (2 ^ (a + 1) * wordNum3 u + 3 ^ k) =
        3 ^ k * (3 * n + 1) + 2 ^ (a + 1) * wordNum3 u := by
      rw [pow_succ]; ring
    rw [hlin]
    constructor
    · rintro ⟨hu, ha⟩
      have hfac : 3 * n + 1 = 2 ^ (a + 1) * syrStep n := by rw [← ha, syrStep_factor]
      rw [hfac]
      have hfact2 : 3 ^ k * (2 ^ (a + 1) * syrStep n) + 2 ^ (a + 1) * wordNum3 u =
          2 ^ (a + 1) * (3 ^ k * syrStep n + wordNum3 u) := by ring
      rw [hfact2, show wordSum0 u + (a + 1) + 1 = (a + 1) + (wordSum0 u + 1) by omega,
          pow_add 2 (a + 1) (wordSum0 u + 1), Nat.mul_mod_mul_left,
          (ih u (syrStep_odd n)).mp hu, pow_add 2 (wordSum0 u) (a + 1), mul_comm]
    · intro hmod
      -- First deduce `syrExp n = a + 1`!
      set e : ℕ := syrExp n
      set m : ℕ := syrStep n
      have hm_odd : m % 2 = 1 := syrStep_odd n
      have h3n1 : 3 * n + 1 = 2 ^ e * m := (syrStep_factor n).symm
      have he_eq : e = a + 1 := by
        cases k with
        | zero =>
          have hu0 : u = Fin.elim0 := funext fun i => i.elim0
          have hSu0 : wordSum0 u = 0 := by rw [hu0]; unfold wordSum0; simp
          have hNu0 : wordNum3 u = 0 := by rw [hu0]; rfl
          rw [hSu0, hNu0, h3n1] at hmod
          simp only [pow_zero, one_mul, mul_zero, add_zero, zero_add] at hmod
          have hdvd1 : 2 ^ (a + 1) ∣ 2 ^ e * m := by
            have h1 : (2 ^ e * m) % 2 ^ (a + 1) = 0 := by
              have := congrArg (· % 2 ^ (a + 1)) hmod
              rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.mod_self] at this
              exact this
            exact Nat.dvd_of_mod_eq_zero h1
          have hndvd2 : ¬ 2 ^ (a + 2) ∣ 2 ^ e * m := by
            intro h
            have h0 := Nat.mod_eq_zero_of_dvd h
            rw [hmod] at h0
            have hpos : 0 < 2 ^ (a + 1) := by positivity
            omega
          have h1 : a + 1 ≤ e := by
            by_contra hlt
            push Not at hlt
            have hd2 : 2 ^ (e + 1) ∣ 2 ^ e * m := (Nat.pow_dvd_pow 2 (by omega)).trans hdvd1
            obtain ⟨z, hz⟩ := hd2
            rw [pow_succ, mul_assoc] at hz
            have hm2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hz
            omega
          have h2 : e ≤ a + 1 := by
            by_contra hlt
            push Not at hlt
            exact hndvd2 ((Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_right (2 ^ e) m))
          omega
        | succ k' =>
          have hSu_ge1 : 1 ≤ wordSum0 u := by
            have := wordSum0_ge_len u; omega
          have hNu_odd : wordNum3 u % 2 = 1 := Nat.odd_iff.mp (wordNum3_odd (by omega) u)
          have h3_odd : 3 ^ (k' + 1) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
          -- Since `a + 2 ≤ wordSum0 u + (a + 1)`, `2 ^ (a + 2)` divides the LHS!
          have hdvd_a2 : 2 ^ (a + 2) ∣ 3 ^ (k' + 1) * (2 ^ e * m) + 2 ^ (a + 1) * wordNum3 u := by
            have h1 : (3 ^ (k' + 1) * (2 ^ e * m) + 2 ^ (a + 1) * wordNum3 u) % 2 ^ (a + 2) = 0 := by
              rw [← h3n1]
              have := congrArg (· % 2 ^ (a + 2)) hmod
              rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
                  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))] at this
              exact this
            exact Nat.dvd_of_mod_eq_zero h1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · -- `e < a + 1`: `2^(e + 1)` divides LHS, impossible since `3^(k'+1) * m` is odd!
            have hdvd_e1 : 2 ^ (e + 1) ∣ 3 ^ (k' + 1) * (2 ^ e * m) + 2 ^ (a + 1) * wordNum3 u :=
              (Nat.pow_dvd_pow 2 (by omega)).trans hdvd_a2
            have hterm2 : 2 ^ (e + 1) ∣ 2 ^ (a + 1) * wordNum3 u :=
              dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
            have hterm1 : 2 ^ (e + 1) ∣ 3 ^ (k' + 1) * (2 ^ e * m) :=
              (Nat.dvd_add_left hterm2).mp hdvd_e1
            obtain ⟨z, hz⟩ := hterm1
            have hz' : 2 ^ e * (3 ^ (k' + 1) * m) = 2 ^ e * (2 * z) := by
              calc 2 ^ e * (3 ^ (k' + 1) * m) = 3 ^ (k' + 1) * (2 ^ e * m) := by ring
                _ = 2 ^ (e + 1) * z := hz
                _ = 2 ^ e * (2 * z) := by rw [pow_succ]; ring
            have heq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hz'
            have hodd : (3 ^ (k' + 1) * m) % 2 = 1 := by rw [Nat.mul_mod, h3_odd, hm_odd]
            omega
          · -- `e > a + 1`: `2^(a + 2)` divides `3^(k'+1) * 2^e * m`, hence divides `2^(a+1) * wordNum3 u`, impossible!
            have hterm1 : 2 ^ (a + 2) ∣ 3 ^ (k' + 1) * (2 ^ e * m) :=
              dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _) _
            have hterm2 : 2 ^ (a + 2) ∣ 2 ^ (a + 1) * wordNum3 u :=
              (Nat.dvd_add_right hterm1).mp hdvd_a2
            obtain ⟨z, hz⟩ := hterm2
            have hz' : 2 ^ (a + 1) * wordNum3 u = 2 ^ (a + 1) * (2 * z) := by
              rw [hz, pow_succ]; ring
            have heq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a + 1)) hz'
            omega
      -- Now `e = a + 1`, cancel `2 ^ (a + 1)` from `hmod` and apply `ih`!
      refine ⟨(ih u hm_odd).mpr ?_, he_eq⟩
      rw [h3n1, he_eq] at hmod
      have hfact2 : 3 ^ k * (2 ^ (a + 1) * m) + 2 ^ (a + 1) * wordNum3 u =
          2 ^ (a + 1) * (3 ^ k * m + wordNum3 u) := by ring
      rw [hfact2, show wordSum0 u + (a + 1) + 1 = (a + 1) + (wordSum0 u + 1) by omega,
          pow_add 2 (a + 1) (wordSum0 u + 1), Nat.mul_mod_mul_left,
          pow_add 2 (wordSum0 u) (a + 1), mul_comm (2 ^ wordSum0 u)] at hmod
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a + 1)) hmod

/-- Exact residue of `syrIter k n` in `ZMod (3 ^ (k + m₀))`: equals `pushRes k m₀ (syrWord k n) (n : ZMod (3^m₀))`! -/
lemma syrIter_zmod_eq_pushRes (k m₀ n : ℕ) (hn : n % 2 = 1) :
    (syrIter k n : ZMod (3 ^ (k + m₀))) =
      pushRes k m₀ (syrWord k n) (n : ZMod (3 ^ m₀)) := by
  set w := syrWord k n
  set S := wordSum0 w
  have haff : 2 ^ S * syrIter k n = 3 ^ k * n + wordNum3 w := syrAffine_syrWord k n hn
  have hcast : ((2 : ZMod (3 ^ (k + m₀))) ^ S) * (syrIter k n : ZMod (3 ^ (k + m₀))) =
      (3 : ZMod (3 ^ (k + m₀))) ^ k * (n : ZMod (3 ^ (k + m₀))) + (wordNum3 w : ZMod (3 ^ (k + m₀))) := by
    have := congrArg (fun a : ℕ => (a : ZMod (3 ^ (k + m₀)))) haff
    push_cast at this; exact this
  have hc := pow_two_mul_pow_invTwo_qpow odd_three_w260 (k + m₀) S
  have h1 : (syrIter k n : ZMod (3 ^ (k + m₀))) =
      (wordNum3 w : ZMod (3 ^ (k + m₀))) * invTwo (3 ^ (k + m₀)) ^ S +
        (3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ S * (n : ZMod (3 ^ (k + m₀))) := by
    calc (syrIter k n : ZMod (3 ^ (k + m₀)))
        = ((2 : ZMod (3 ^ (k + m₀))) ^ S * invTwo (3 ^ (k + m₀)) ^ S) * (syrIter k n : ZMod (3 ^ (k + m₀))) := by
            rw [hc, one_mul]
      _ = ((2 : ZMod (3 ^ (k + m₀))) ^ S * (syrIter k n : ZMod (3 ^ (k + m₀)))) * invTwo (3 ^ (k + m₀)) ^ S := by ring
      _ = ((3 : ZMod (3 ^ (k + m₀))) ^ k * (n : ZMod (3 ^ (k + m₀))) + (wordNum3 w : ZMod (3 ^ (k + m₀)))) *
            invTwo (3 ^ (k + m₀)) ^ S := by rw [hcast]
      _ = _ := by ring
  rw [h1]
  unfold pushRes wordRes3
  congr 1
  -- Show `3^k * (n : ZMod (3^(k + m₀))) = 3^k * ((n : ZMod (3^m₀)).val : ZMod (3^(k + m₀)))`!
  have hmod : (n : ZMod (3 ^ m₀)).val = n % 3 ^ m₀ := ZMod.val_natCast (3 ^ m₀) n
  have hdiv : 3 ^ k * n = 3 ^ (k + m₀) * (n / 3 ^ m₀) + 3 ^ k * (n % 3 ^ m₀) := by
    conv_lhs => rw [← Nat.div_add_mod n (3 ^ m₀)]
    rw [mul_add, ← mul_assoc, ← pow_add]
  have hdivz : ((3 ^ k * n : ℕ) : ZMod (3 ^ (k + m₀))) =
      ((3 ^ (k + m₀) * (n / 3 ^ m₀) + 3 ^ k * (n % 3 ^ m₀) : ℕ) : ZMod (3 ^ (k + m₀))) :=
    congrArg Nat.cast hdiv
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hdivz
  rw [hmod]
  push_cast at hdivz ⊢
  calc (3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ S * (n : ZMod (3 ^ (k + m₀)))
      = invTwo (3 ^ (k + m₀)) ^ S * ((3 : ZMod (3 ^ (k + m₀))) ^ k * (n : ZMod (3 ^ (k + m₀)))) := by ring
    _ = invTwo (3 ^ (k + m₀)) ^ S * ((3 : ZMod (3 ^ (k + m₀))) ^ k * ((n % 3 ^ m₀ : ℕ) : ZMod (3 ^ (k + m₀)))) := by
        rw [hdivz]
    _ = _ := by ring

/-- Unique odd residue `r₀ = syrResidueMod2 k w < 2 ^ (wordSum0 w + 1)` realizing `syrWord k n = w`. -/
noncomputable def syrResidueMod2 (k : ℕ) (w : Fin k → ℕ) : ℕ :=
  let M := 2 ^ (wordSum0 w + 1)
  have hcop : Nat.Coprime (3 ^ k) M := (show Nat.Coprime 3 2 by decide).pow k (wordSum0 w + 1)
  let u3 : (ZMod M)ˣ := ZMod.unitOfCoprime (3 ^ k) hcop
  (↑(u3⁻¹) * ((2 ^ wordSum0 w : ZMod M) - (wordNum3 w : ZMod M))).val

lemma syrResidueMod2_lt (k : ℕ) (w : Fin k → ℕ) :
    syrResidueMod2 k w < 2 ^ (wordSum0 w + 1) := by
  unfold syrResidueMod2
  exact ZMod.val_lt _

lemma syrResidueMod2_spec (k : ℕ) (w : Fin k → ℕ) :
    (3 ^ k * syrResidueMod2 k w + wordNum3 w) % 2 ^ (wordSum0 w + 1) = 2 ^ wordSum0 w := by
  set S := wordSum0 w
  set M := 2 ^ (S + 1)
  have hcop : Nat.Coprime (3 ^ k) M := (show Nat.Coprime 3 2 by decide).pow k (S + 1)
  let u3 : (ZMod M)ˣ := ZMod.unitOfCoprime (3 ^ k) hcop
  have hval : ((3 ^ k * syrResidueMod2 k w + wordNum3 w : ℕ) : ZMod M) = ((2 ^ S : ℕ) : ZMod M) := by
    have hr : (syrResidueMod2 k w : ZMod M) = ↑(u3⁻¹) * ((2 ^ S : ZMod M) - (wordNum3 w : ZMod M)) := by
      unfold syrResidueMod2; exact ZMod.natCast_zmod_val _
    push_cast
    rw [hr]
    have hu3 : ((3 : ZMod M) ^ k) = (u3 : ZMod M) := by
      dsimp only [u3]; rw [ZMod.coe_unitOfCoprime]; push_cast; rfl
    rw [hu3, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have hv := congrArg ZMod.val hval
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self S))] at hv
  exact hv

lemma syrResidueMod2_odd (k : ℕ) (w : Fin k → ℕ) :
    syrResidueMod2 k w % 2 = 1 := by
  have hsp := syrResidueMod2_spec k w
  have hmod2 : (3 ^ k * syrResidueMod2 k w + wordNum3 w) % 2 = 2 ^ wordSum0 w % 2 := by
    have := congrArg (· % 2) hsp
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))] at this
  have h3_odd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  cases k with
  | zero =>
    have hw : w = Fin.elim0 := funext fun i => i.elim0
    subst hw
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [wordNum3_zero, h0] at hmod2; simp at hmod2; exact hmod2
  | succ k' =>
    have hS1 : 1 ≤ wordSum0 w := by have := wordSum0_ge_len w; omega
    have hNu : wordNum3 w % 2 = 1 := Nat.odd_iff.mp (wordNum3_odd (by omega) w)
    have h2S : 2 ^ wordSum0 w % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [h2S, Nat.add_mod, Nat.mul_mod, h3_odd, hNu] at hmod2
    omega

/-- Exact equivalence: `n % 2 = 1 ∧ syrWord k n = w ↔ n % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w`! -/
lemma odd_and_syrWord_eq_iff (k : ℕ) (w : Fin k → ℕ) (n : ℕ) :
    (n % 2 = 1 ∧ syrWord k n = w) ↔ n % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w := by
  set S := wordSum0 w
  set M := 2 ^ (S + 1)
  have hsp := syrResidueMod2_spec k w
  have hro := syrResidueMod2_odd k w
  have hrlt := syrResidueMod2_lt k w
  constructor
  · rintro ⟨hn, hw⟩
    have h1 := (syrWord_eq_iff k w hn).mp hw
    have hcop : Nat.Coprime (3 ^ k) M := (show Nat.Coprime 3 2 by decide).pow k (S + 1)
    let u3 : (ZMod M)ˣ := ZMod.unitOfCoprime (3 ^ k) hcop
    have hzeq : ((3 ^ k * n + wordNum3 w : ℕ) : ZMod M) = ((3 ^ k * syrResidueMod2 k w + wordNum3 w : ℕ) : ZMod M) := by
      have h1' : (3 ^ k * n + wordNum3 w) % M = 2 ^ S := h1
      have hsp' : (3 ^ k * syrResidueMod2 k w + wordNum3 w) % M = 2 ^ S := hsp
      rw [← ZMod.natCast_mod, h1', ← hsp', ZMod.natCast_mod]
    have hzeq2 : (u3 : ZMod M) * (n : ZMod M) = (u3 : ZMod M) * (syrResidueMod2 k w : ZMod M) := by
      push_cast at hzeq
      have hu3 : ((3 : ZMod M) ^ k) = (u3 : ZMod M) := by
        dsimp only [u3]; rw [ZMod.coe_unitOfCoprime]; push_cast; rfl
      rw [← hu3]
      exact add_right_cancel hzeq
    have hnz : (n : ZMod M) = (syrResidueMod2 k w : ZMod M) := by
      have := congrArg (fun z => (↑(u3⁻¹) : ZMod M) * z) hzeq2
      simpa [← mul_assoc] using this
    have hv := congrArg ZMod.val hnz
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hrlt] at hv
  · intro hmod
    have hn : n % 2 = 1 := by
      have := congrArg (· % 2) hmod
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), hro] at this
      exact this
    refine ⟨hn, (syrWord_eq_iff k w hn).mpr ?_⟩
    rw [Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mod_eq_of_lt hrlt, ← Nat.mul_mod, ← Nat.add_mod, hsp]

/-! ### Dyadic Odd Intervals, Model Domains, Weights, and `badProb` -/

/-- Bad-orbit predicate directly on frozen `Collatz.iter`: odd `n` whose entire Collatz orbit stays strictly above `g₀`. -/
def B_bad (g₀ n : ℕ) : Prop :=
  n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n

lemma collatz_iter_add_w260 (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

/-- Forward invariance of `B_bad g₀` under `syrIter k`! -/
lemma B_bad_syrIter {g₀ k n : ℕ} (h : B_bad g₀ n) : B_bad g₀ (syrIter k n) := by
  refine ⟨syrIter_odd k n h.1, fun t => ?_⟩
  rw [syrIter_eq_iter k n h.1, ← collatz_iter_add_w260]
  exact h.2 _

/-- Odd integers in `[⌈Z⌉, ⌈2 * Z⌉)`. -/
noncomputable def oddIco (Z : ℝ) : Finset ℕ :=
  (Finset.Ico (Nat.ceil Z) (Nat.ceil (2 * Z))).filter (fun n => n % 2 = 1)

/-- First odd integer `≥ ⌈Z⌉`. -/
noncomputable def nStart (Z : ℝ) : ℕ :=
  if Nat.ceil Z % 2 = 1 then Nat.ceil Z else Nat.ceil Z + 1

lemma nStart_odd (Z : ℝ) : nStart Z % 2 = 1 := by
  unfold nStart; split_ifs with h <;> omega

lemma nStart_ge_ceil (Z : ℝ) : Nat.ceil Z ≤ nStart Z := by
  unfold nStart; split_ifs <;> omega

lemma nStart_le_ceil_add_one (Z : ℝ) : nStart Z ≤ Nat.ceil Z + 1 := by
  unfold nStart; split_ifs <;> omega

lemma oddIco_eq_image (Z : ℝ) :
    oddIco Z = (Finset.range (oddIco Z).card).image (fun j => nStart Z + 2 * j) := by
  set L : ℕ := if nStart Z < Nat.ceil (2 * Z) then (Nat.ceil (2 * Z) - nStart Z + 1) / 2 else 0
  have hodd := nStart_odd Z
  have hge := nStart_ge_ceil Z
  have hle := nStart_le_ceil_add_one Z
  have heq : oddIco Z = (Finset.range L).image (fun j => nStart Z + 2 * j) := by
    ext n
    simp only [oddIco, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hn⟩
      have hns_le_n : nStart Z ≤ n := by unfold nStart at *; split_ifs at * <;> omega
      have hns_lt : nStart Z < Nat.ceil (2 * Z) := by omega
      refine ⟨(n - nStart Z) / 2, ?_, by omega⟩
      dsimp only [L]; rw [ite_eq_left hns_lt]; omega
    · rintro ⟨j, hj, rfl⟩
      dsimp only [L] at hj
      split_ifs at hj with hns_lt
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · omega
  have hcard : (oddIco Z).card = L := by
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  rw [hcard]; exact heq

lemma oddIco_card_bounds {Z : ℝ} (hZ : 2 ≤ Z) :
    Z / 2 - 2 ≤ ((oddIco Z).card : ℝ) ∧ ((oddIco Z).card : ℝ) ≤ Z / 2 + 2 := by
  set L : ℕ := if nStart Z < Nat.ceil (2 * Z) then (Nat.ceil (2 * Z) - nStart Z + 1) / 2 else 0
  have hge := nStart_ge_ceil Z
  have hle := nStart_le_ceil_add_one Z
  have hZ0 : 0 ≤ Z := by linarith
  have hc1_lo : Z ≤ (Nat.ceil Z : ℝ) := Nat.le_ceil Z
  have hc1_hi : (Nat.ceil Z : ℝ) < Z + 1 := Nat.ceil_lt_add_one hZ0
  have hc2_lo : 2 * Z ≤ (Nat.ceil (2 * Z) : ℝ) := Nat.le_ceil (2 * Z)
  have hc2_hi : (Nat.ceil (2 * Z) : ℝ) < 2 * Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hns_lt : nStart Z < Nat.ceil (2 * Z) := by
    have : (nStart Z : ℝ) < (Nat.ceil (2 * Z) : ℝ) := by
      have : (nStart Z : ℝ) ≤ (Nat.ceil Z : ℝ) + 1 := by exact_mod_cast hle
      linarith
    exact_mod_cast this
  have hcard : (oddIco Z).card = (Nat.ceil (2 * Z) - nStart Z + 1) / 2 := by
    have h1 := oddIco_eq_image Z
    have heq : oddIco Z = (Finset.range L).image (fun j => nStart Z + 2 * j) := by
      ext n
      simp only [oddIco, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      have hodd := nStart_odd Z
      constructor
      · rintro ⟨⟨h1, h2⟩, hn⟩
        have hns_le_n : nStart Z ≤ n := by unfold nStart at *; split_ifs at * <;> omega
        refine ⟨(n - nStart Z) / 2, ?_, by omega⟩
        dsimp only [L]; rw [ite_eq_left hns_lt]; omega
      · rintro ⟨j, hj, rfl⟩
        dsimp only [L] at hj; rw [ite_eq_left hns_lt] at hj
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    dsimp only [L]; rw [ite_eq_left hns_lt]
  rw [hcard]
  have h2m : 2 * ((Nat.ceil (2 * Z) - nStart Z + 1) / 2) ≤ Nat.ceil (2 * Z) - nStart Z + 1 :=
    Nat.mul_div_le _ 2
  have h2m' : Nat.ceil (2 * Z) - nStart Z ≤ 2 * ((Nat.ceil (2 * Z) - nStart Z + 1) / 2) := by omega
  have hsub_real : ((Nat.ceil (2 * Z) - nStart Z : ℕ) : ℝ) = (Nat.ceil (2 * Z) : ℝ) - (nStart Z : ℝ) := by
    rw [Nat.cast_sub hns_lt.le]
  have hns_lo : (Nat.ceil Z : ℝ) ≤ (nStart Z : ℝ) := by exact_mod_cast hge
  have hns_hi : (nStart Z : ℝ) ≤ (Nat.ceil Z : ℝ) + 1 := by exact_mod_cast hle
  have hr1 : (2 : ℝ) * (((Nat.ceil (2 * Z) - nStart Z + 1) / 2 : ℕ) : ℝ) ≤
      (Nat.ceil (2 * Z) : ℝ) - (nStart Z : ℝ) + 1 := by
    rw [← hsub_real]; exact_mod_cast h2m
  have hr2 : (Nat.ceil (2 * Z) : ℝ) - (nStart Z : ℝ) ≤
      (2 : ℝ) * (((Nat.ceil (2 * Z) - nStart Z + 1) / 2 : ℕ) : ℝ) := by
    rw [← hsub_real]; exact_mod_cast h2m'
  constructor <;> linarith

/-- Complete `3^m₀`-residue blocks inside `oddIco Z`. -/
noncomputable def M_per (Z : ℝ) (m₀ : ℕ) : ℕ :=
  (oddIco Z).card / 3 ^ m₀

/-- Truncated model domain consisting of `M_per Z m₀` complete `3^m₀`-blocks inside `oddIco Z`. -/
noncomputable def modelDomain (Z : ℝ) (m₀ : ℕ) : Finset ℕ :=
  (Finset.range (M_per Z m₀ * 3 ^ m₀)).image (fun j => nStart Z + 2 * j)

/-- Exact weight `modelWeight Z m₀ f n` of `n ∈ modelDomain Z m₀`. -/
noncomputable def modelWeight (Z : ℝ) (m₀ : ℕ) (f : ZMod (3 ^ m₀) → ℝ) (n : ℕ) : ℝ :=
  f (n : ZMod (3 ^ m₀)) / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)

/-- Weighted probability of `B_bad g₀` on `modelDomain Z m₀` under density `f`. -/
noncomputable def badProb (g₀ : ℕ) (Z : ℝ) (m₀ : ℕ) (f : ZMod (3 ^ m₀) → ℝ) : ℝ :=
  ∑ n ∈ modelDomain Z m₀, if B_bad g₀ n then modelWeight Z m₀ f n else 0

/-- Count of `B_bad g₀` elements in `modelDomain Z M` with residue `x : ZMod (3 ^ M)`. -/
noncomputable def countBad (g₀ : ℕ) (Z : ℝ) (M : ℕ) (x : ZMod (3 ^ M)) : ℕ :=
  ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x ∧ B_bad g₀ n)).card

lemma modelDomain_subset_oddIco (Z : ℝ) (m₀ : ℕ) :
    modelDomain Z m₀ ⊆ oddIco Z := by
  rw [oddIco_eq_image Z]
  refine Finset.image_subset_image (Finset.range_mono ?_)
  exact Nat.div_mul_le_self _ _

lemma modelDomain_zero_eq_oddIco (Z : ℝ) :
    modelDomain Z 0 = oddIco Z := by
  unfold modelDomain M_per
  simp only [pow_zero, Nat.div_one, mul_one]
  exact (oddIco_eq_image Z).symm

lemma modelDomain_subset_of_le {Z : ℝ} {m' M : ℕ} (h : m' ≤ M) :
    modelDomain Z M ⊆ modelDomain Z m' := by
  unfold modelDomain
  refine Finset.image_subset_image (Finset.range_mono ?_)
  have h1 : M_per Z M * 3 ^ M ≤ (oddIco Z).card := Nat.div_mul_le_self _ _
  have h2 : M_per Z M * 3 ^ M = (M_per Z M * 3 ^ (M - m')) * 3 ^ m' := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  have h3 : M_per Z M * 3 ^ (M - m') ≤ M_per Z m' :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [← h2]; exact h1)
  rw [h2]
  exact Nat.mul_le_mul_right (3 ^ m') h3

lemma modelDomain_card (Z : ℝ) (m₀ : ℕ) :
    (modelDomain Z m₀).card = M_per Z m₀ * 3 ^ m₀ := by
  unfold modelDomain
  rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

lemma mem_modelDomain_bounds {Z : ℝ} {m₀ n : ℕ} (hn : n ∈ modelDomain Z m₀) :
    n % 2 = 1 ∧ Z ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Z := by
  have hodd : n ∈ oddIco Z := modelDomain_subset_oddIco Z m₀ hn
  simp only [oddIco, Finset.mem_filter, Finset.mem_Ico] at hodd
  refine ⟨hodd.2, (Nat.le_ceil Z).trans (by exact_mod_cast hodd.1.1), ?_⟩
  by_contra hge
  push Not at hge
  have hce : Nat.ceil (2 * Z) ≤ n := Nat.ceil_le.mpr hge
  omega

/-- Exact count of elements in `modelDomain Z m₀` with residue `y : ZMod (3^m₀)` is `M_per Z m₀`! -/
lemma card_modelDomain_residue (Z : ℝ) (m₀ : ℕ) (y : ZMod (3 ^ m₀)) :
    ((modelDomain Z m₀).filter (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y)).card = M_per Z m₀ := by
  unfold modelDomain
  set j₀ : ℕ := (invTwo (3 ^ m₀) * (y - (nStart Z : ZMod (3 ^ m₀)))).val
  have hj₀_lt : j₀ < 3 ^ m₀ := ZMod.val_lt _
  have hiff : ∀ j : ℕ, ((nStart Z + 2 * j : ℕ) : ZMod (3 ^ m₀)) = y ↔ j % 3 ^ m₀ = j₀ := fun j => by
    have h2inv : (2 : ZMod (3 ^ m₀)) * invTwo (3 ^ m₀) = 1 := by
      have := pow_two_mul_pow_invTwo_qpow odd_three_w260 m₀ 1
      simpa using this
    constructor
    · intro h
      have h1 : (j : ZMod (3 ^ m₀)) = invTwo (3 ^ m₀) * (y - (nStart Z : ZMod (3 ^ m₀))) := by
        push_cast at h
        have hsub : (2 : ZMod (3 ^ m₀)) * (j : ZMod (3 ^ m₀)) = y - (nStart Z : ZMod (3 ^ m₀)) := by
          linear_combination h
        calc (j : ZMod (3 ^ m₀)) = ((2 : ZMod (3 ^ m₀)) * invTwo (3 ^ m₀)) * (j : ZMod (3 ^ m₀)) := by rw [h2inv, one_mul]
          _ = invTwo (3 ^ m₀) * ((2 : ZMod (3 ^ m₀)) * (j : ZMod (3 ^ m₀))) := by ring
          _ = _ := by rw [hsub]
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast] at hv
    · intro h
      have hjz : (j : ZMod (3 ^ m₀)) = invTwo (3 ^ m₀) * (y - (nStart Z : ZMod (3 ^ m₀))) := by
        rw [← ZMod.natCast_mod, h]
        exact ZMod.natCast_zmod_val _
      push_cast; rw [hjz]
      calc (nStart Z : ZMod (3 ^ m₀)) + 2 * (invTwo (3 ^ m₀) * (y - (nStart Z : ZMod (3 ^ m₀))))
          = (nStart Z : ZMod (3 ^ m₀)) + ((2 : ZMod (3 ^ m₀)) * invTwo (3 ^ m₀)) * (y - (nStart Z : ZMod (3 ^ m₀))) := by ring
        _ = y := by rw [h2inv, one_mul]; ring
  have hbij : ((Finset.range (M_per Z m₀ * 3 ^ m₀)).image (fun j => nStart Z + 2 * j)).filter
        (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y) =
      (Finset.range (M_per Z m₀)).image (fun q => nStart Z + 2 * (q * 3 ^ m₀ + j₀)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hy⟩
      have hjm := (hiff j).mp hy
      refine ⟨j / 3 ^ m₀, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hj
      · congr 1; congr 1; rw [mul_comm, ← hjm, Nat.div_add_mod]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨q * 3 ^ m₀ + j₀, ?_, rfl⟩, (hiff _).mpr ?_⟩
      · calc q * 3 ^ m₀ + j₀ < q * 3 ^ m₀ + 3 ^ m₀ := by omega
          _ = (q + 1) * 3 ^ m₀ := by ring
          _ ≤ M_per Z m₀ * 3 ^ m₀ := Nat.mul_le_mul_right _ (by omega)
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj₀_lt]
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
    have h1 : a * 3 ^ m₀ = b * 3 ^ m₀ := by omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ m₀) h1), Finset.card_range]

lemma countBad_le_M_per (g₀ : ℕ) (Z : ℝ) (M : ℕ) (x : ZMod (3 ^ M)) :
    countBad g₀ Z M x ≤ M_per Z M := by
  unfold countBad
  calc ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x ∧ B_bad g₀ n)).card
      ≤ ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x)).card :=
        Finset.card_le_card (fun n hn => by
          simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
    _ = M_per Z M := card_modelDomain_residue Z M x

/-- Exact total weight on `modelDomain Z m₀` is `1` whenever `1 ≤ M_per Z m₀` and `avg f = 1`! -/
lemma sum_modelWeight_eq_one {Z : ℝ} {m₀ : ℕ} (hM : 1 ≤ M_per Z m₀)
    {f : ZMod (3 ^ m₀) → ℝ} (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1) :
    ∑ n ∈ modelDomain Z m₀, modelWeight Z m₀ f n = 1 := by
  unfold modelWeight
  rw [← Finset.sum_div]
  have hpart : ∑ n ∈ modelDomain Z m₀, f (n : ZMod (3 ^ m₀)) =
      ∑ y : ZMod (3 ^ m₀), ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y), f (n : ZMod (3 ^ m₀)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ m₀))) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  have hfib : ∀ y : ZMod (3 ^ m₀),
      ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y), f (n : ZMod (3 ^ m₀)) =
        (M_per Z m₀ : ℝ) * f y := fun y => by
    have hc : ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y), f (n : ZMod (3 ^ m₀)) =
        ∑ _n ∈ (modelDomain Z m₀).filter (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y), f y :=
      Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
    rw [hc, Finset.sum_const, card_modelDomain_residue Z m₀ y, nsmul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum]
  have hMpos : (0 : ℝ) < (M_per Z m₀ : ℝ) := by exact_mod_cast (by omega : 0 < M_per Z m₀)
  have hsum_f : ∑ y : ZMod (3 ^ m₀), f y = (3 : ℝ) ^ m₀ := by
    have := congrArg (fun t => (3 : ℝ) ^ m₀ * t) hfavg
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at this
  rw [hsum_f]; push_cast
  exact div_self (by positivity)

lemma badProb_le_one {g₀ : ℕ} {Z : ℝ} {m₀ : ℕ} (hM : 1 ≤ M_per Z m₀)
    {f : ZMod (3 ^ m₀) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1) :
    badProb g₀ Z m₀ f ≤ 1 := by
  unfold badProb
  have hle : ∑ n ∈ modelDomain Z m₀, (if B_bad g₀ n then modelWeight Z m₀ f n else 0) ≤
      ∑ n ∈ modelDomain Z m₀, modelWeight Z m₀ f n :=
    Finset.sum_le_sum fun n _ => by
      split_ifs
      · exact le_rfl
      · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
  exact hle.trans (sum_modelWeight_eq_one hM hfavg).le

lemma badProb_nonneg {g₀ : ℕ} {Z : ℝ} {m₀ : ℕ} {f : ZMod (3 ^ m₀) → ℝ} (hf0 : ∀ y, 0 ≤ f y) :
    0 ≤ badProb g₀ Z m₀ f := by
  unfold badProb
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma badProb_eq_zero_of_le_half {g₀ : ℕ} {Z : ℝ} {m₀ : ℕ} {f : ZMod (3 ^ m₀) → ℝ}
    (hZ : Z ≤ (g₀ : ℝ) / 2) : badProb g₀ Z m₀ f = 0 := by
  unfold badProb
  refine Finset.sum_eq_zero fun n hn => ?_
  have hnb : ¬ B_bad g₀ n := by
    intro hb
    have hlt := (mem_modelDomain_bounds hn).2.2
    have h0 := hb.2 0
    simp only [Collatz.iter] at h0
    have : (g₀ : ℝ) < (n : ℝ) := by exact_mod_cast h0
    linarith
  exact ite_eq_right hnb

/-- At most 1 element of `oddIco Z' \ modelDomain Z' M` has residue `x : ZMod (3^M)`. -/
lemma card_oddIco_sdiff_modelDomain_residue_le_one (Z' : ℝ) (M : ℕ) (x : ZMod (3 ^ M)) :
    ((oddIco Z' \ modelDomain Z' M).filter (fun m : ℕ => (m : ZMod (3 ^ M)) = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_sdiff] at hm₁ hm₂
  rw [oddIco_eq_image Z'] at hm₁ hm₂
  unfold modelDomain at hm₁ hm₂
  simp only [Finset.mem_image, Finset.mem_range] at hm₁ hm₂
  obtain ⟨⟨⟨j₁, hj₁_lt, rfl⟩, hj₁_not⟩, hx₁⟩ := hm₁
  obtain ⟨⟨⟨j₂, hj₂_lt, rfl⟩, hj₂_not⟩, hx₂⟩ := hm₂
  have hj₁_ge : M_per Z' M * 3 ^ M ≤ j₁ := by
    by_contra hlt; exact hj₁_not ⟨j₁, by omega, rfl⟩
  have hj₂_ge : M_per Z' M * 3 ^ M ≤ j₂ := by
    by_contra hlt; exact hj₂_not ⟨j₂, by omega, rfl⟩
  have hrem : (oddIco Z').card < M_per Z' M * 3 ^ M + 3 ^ M := by
    unfold M_per
    have h := Nat.div_add_mod (oddIco Z').card (3 ^ M)
    have hm := Nat.mod_lt (oddIco Z').card (by positivity : 0 < 3 ^ M)
    rw [mul_comm] at h; omega
  have h2inv : (2 : ZMod (3 ^ M)) * invTwo (3 ^ M) = 1 := by
    have := pow_two_mul_pow_invTwo_qpow odd_three_w260 M 1; simpa using this
  have hjeq : (j₁ : ZMod (3 ^ M)) = (j₂ : ZMod (3 ^ M)) := by
    have h := hx₁.trans hx₂.symm
    push_cast at h
    have h2 : (2 : ZMod (3 ^ M)) * (j₁ : ZMod (3 ^ M)) = (2 : ZMod (3 ^ M)) * (j₂ : ZMod (3 ^ M)) := by
      linear_combination h
    calc (j₁ : ZMod (3 ^ M)) = ((2 : ZMod (3 ^ M)) * invTwo (3 ^ M)) * (j₁ : ZMod (3 ^ M)) := by rw [h2inv, one_mul]
      _ = invTwo (3 ^ M) * ((2 : ZMod (3 ^ M)) * (j₁ : ZMod (3 ^ M))) := by ring
      _ = invTwo (3 ^ M) * ((2 : ZMod (3 ^ M)) * (j₂ : ZMod (3 ^ M))) := by rw [h2]
      _ = ((2 : ZMod (3 ^ M)) * invTwo (3 ^ M)) * (j₂ : ZMod (3 ^ M)) := by ring
      _ = (j₂ : ZMod (3 ^ M)) := by rw [h2inv, one_mul]
  have hmod := congrArg ZMod.val hjeq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hmod
  have hd : j₁ = j₂ := by
    have h1 : (j₁ - M_per Z' M * 3 ^ M) < 3 ^ M := by omega
    have h2 : (j₂ - M_per Z' M * 3 ^ M) < 3 ^ M := by omega
    have hm1 : j₁ % 3 ^ M = j₁ - M_per Z' M * 3 ^ M := by
      conv_lhs => rw [show j₁ = M_per Z' M * 3 ^ M + (j₁ - M_per Z' M * 3 ^ M) by omega]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1]
    have hm2 : j₂ % 3 ^ M = j₂ - M_per Z' M * 3 ^ M := by
      conv_lhs => rw [show j₂ = M_per Z' M * 3 ^ M + (j₂ - M_per Z' M * 3 ^ M) by omega]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h2]
    omega
  rw [hd]

/-- Overhang `[⌈2 * Z'⌉, ⌈2 * Z' + 3^k⌉)` has AT MOST 1 odd element per residue `x : ZMod (3^(k + m₀))`! -/
lemma card_overhang_residue_le_one (Z' : ℝ) (_hZ' : 0 ≤ Z') (k m₀ : ℕ) (x : ZMod (3 ^ (k + m₀))) :
    ((Finset.Ico (Nat.ceil (2 * Z')) (Nat.ceil (2 * Z' + (3 : ℝ) ^ k))).filter
      (fun m : ℕ => m % 2 = 1 ∧ (m : ZMod (3 ^ (k + m₀))) = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
  have hce_le : Nat.ceil (2 * Z' + (3 : ℝ) ^ k) ≤ Nat.ceil (2 * Z') + 3 ^ k := by
    apply Nat.ceil_le.mpr
    have := Nat.le_ceil (2 * Z')
    push_cast; linarith
  have hstep : ∀ a b : ℕ, a ≤ b → b < a + 2 * 3 ^ (k + m₀) →
      a % 2 = 1 → b % 2 = 1 → (a : ZMod (3 ^ (k + m₀))) = (b : ZMod (3 ^ (k + m₀))) → a = b := by
    intro a b hab hlt ha hb hzeq
    have h2 : 2 ∣ (b - a) := Nat.dvd_of_mod_eq_zero (by omega)
    have h3 : 3 ^ (k + m₀) ∣ (b - a) := by
      have hz0 : ((b - a : ℕ) : ZMod (3 ^ (k + m₀))) = 0 := by
        rw [Nat.cast_sub hab, hzeq, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz0
    have hcop : Nat.Coprime 2 (3 ^ (k + m₀)) := (show Nat.Coprime 2 3 by decide).pow_right _
    have h23 : 2 * 3 ^ (k + m₀) ∣ (b - a) := hcop.mul_dvd_of_dvd_of_dvd h2 h3
    obtain ⟨q, hq⟩ := h23
    have hq0 : q = 0 := by
      by_contra hne
      have : 2 * 3 ^ (k + m₀) ≤ b - a := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hq0, mul_zero] at hq
    omega
  have h3le : 3 ^ k ≤ 3 ^ (k + m₀) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right k m₀)
  rcases le_total m₁ m₂ with h12 | h21
  · exact hstep m₁ m₂ h12 (by omega) hm₁.2.1 hm₂.2.1 (hm₁.2.2.trans hm₂.2.2.symm)
  · exact (hstep m₂ m₁ h21 (by omega) hm₂.2.1 hm₁.2.1 (hm₂.2.2.trans hm₁.2.2.symm)).symm

/-- **CORE 1-WORD CRT UPPER BOUND (`card_word_bad_le`):**
    For EVERY `w ∈ sliceFinset k S` and `y : ZMod (3 ^ m₀)`:
    `#{n ∈ modelDomain Z m₀ | syrWord k n = w ∧ (n : ZMod (3^m₀)) = y ∧ B_bad g₀ n} ≤ countBad g₀ Z' (k + m₀) (pushRes k m₀ w y) + 2`! -/
lemma card_word_bad_le {g₀ k S m₀ : ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    {w : Fin k → ℕ} (hw : w ∈ sliceFinset k S) (y : ZMod (3 ^ m₀)) :
    let Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
    ((modelDomain Z m₀).filter
      (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_bad g₀ n)).card ≤
      countBad g₀ Z' (k + m₀) (pushRes k m₀ w y) + 2 := by
  intro Z'
  have hZ'0 : 0 ≤ Z' := by positivity
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw
  set A_set := (modelDomain Z m₀).filter
    (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_bad g₀ n)
  set x : ZMod (3 ^ (k + m₀)) := pushRes k m₀ w y
  set B1 := (modelDomain Z' (k + m₀)).filter (fun m : ℕ => (m : ZMod (3 ^ (k + m₀))) = x ∧ B_bad g₀ m)
  set B2 := (oddIco Z' \ modelDomain Z' (k + m₀)).filter (fun m : ℕ => (m : ZMod (3 ^ (k + m₀))) = x)
  set B3 := (Finset.Ico (Nat.ceil (2 * Z')) (Nat.ceil (2 * Z' + (3 : ℝ) ^ k))).filter
    (fun m : ℕ => m % 2 = 1 ∧ (m : ZMod (3 ^ (k + m₀))) = x)
  have hinj : Set.InjOn (syrIter k) (A_set : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, A_set, Finset.mem_filter] at hn₁ hn₂
    have ha1 := syrAffine_syrWord k n₁ hn₁.2.2.2.1
    have ha2 := syrAffine_syrWord k n₂ hn₂.2.2.2.1
    rw [hn₁.2.1, hwS] at ha1
    rw [hn₂.2.1, hwS, ← heq] at ha2
    have hmul : 3 ^ k * n₁ = 3 ^ k * n₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ k) hmul
  have hsub : A_set.image (syrIter k) ⊆ B1 ∪ (B2 ∪ B3) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    simp only [A_set, Finset.mem_filter] at hn
    obtain ⟨hn_dom, hnw, hny, hnbad⟩ := hn
    have ⟨hn_odd, hn_lo, hn_hi⟩ := mem_modelDomain_bounds hn_dom
    have hm_bad : B_bad g₀ (syrIter k n) := B_bad_syrIter hnbad
    have hm_res : (syrIter k n : ZMod (3 ^ (k + m₀))) = x := by
      rw [syrIter_zmod_eq_pushRes k m₀ n hn_odd, hnw, hny]
    have haff := syrAffine_syrWord k n hn_odd
    rw [hnw, hwS] at haff
    have hm_real : (syrIter k n : ℝ) = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) + (wordNum3 w : ℝ) / (2 : ℝ) ^ S := by
      have h1 : (2 : ℝ) ^ S * (syrIter k n : ℝ) = (3 : ℝ) ^ k * (n : ℝ) + (wordNum3 w : ℝ) := by
        exact_mod_cast haff
      field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]
      linarith
    have hnum_lt : (wordNum3 w : ℝ) / (2 : ℝ) ^ S < (3 : ℝ) ^ k := by
      rw [div_lt_iff₀ (by positivity)]
      have hlt := wordNum3_lt_three_pow_mul_two_pow w
      rw [hwS] at hlt
      exact_mod_cast hlt
    have hm_ge : Nat.ceil Z' ≤ syrIter k n := by
      refine Nat.ceil_le.mpr ?_
      have h1 : Z' ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_lo (by positivity)
      have h2 : (0 : ℝ) ≤ (wordNum3 w : ℝ) / (2 : ℝ) ^ S := by positivity
      linarith
    have hm_lt_hi : syrIter k n < Nat.ceil (2 * Z' + (3 : ℝ) ^ k) := by
      have hlt_r : (syrIter k n : ℝ) < 2 * Z' + (3 : ℝ) ^ k := by
        have h1 : ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) < 2 * Z' := by
          dsimp only [Z']
          calc ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ)
              < ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (2 * Z) := mul_lt_mul_of_pos_left hn_hi (by positivity)
            _ = 2 * (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) := by ring
        linarith
      exact_mod_cast lt_of_lt_of_le hlt_r (Nat.le_ceil _)
    simp only [Finset.mem_union]
    by_cases hm_in : syrIter k n < Nat.ceil (2 * Z')
    · have hm_ico : syrIter k n ∈ oddIco Z' :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_ge, hm_in⟩, hm_bad.1⟩
      by_cases hm_md : syrIter k n ∈ modelDomain Z' (k + m₀)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hm_md, hm_res, hm_bad⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm_ico, hm_md⟩, hm_res⟩))
    · push Not at hm_in
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_in, hm_lt_hi⟩, hm_bad.1, hm_res⟩))
  calc A_set.card = (A_set.image (syrIter k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (B1 ∪ (B2 ∪ B3)).card := Finset.card_le_card hsub
    _ ≤ B1.card + (B2 ∪ B3).card := Finset.card_union_le _ _
    _ ≤ B1.card + (B2.card + B3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ countBad g₀ Z' (k + m₀) x + (1 + 1) :=
        Nat.add_le_add_left (Nat.add_le_add
          (card_oddIco_sdiff_modelDomain_residue_le_one Z' (k + m₀) x)
          (card_overhang_residue_le_one Z' hZ'0 k m₀ x)) _

/-- **CORE 1-WORD CRT LOWER BOUND (`card_word_total_ge`):**
    For EVERY `w ∈ sliceFinset k S` and `y : ZMod (3 ^ m₀)`:
    `#{n ∈ modelDomain Z m₀ | syrWord k n = w ∧ (n : ZMod (3^m₀)) = y} ≥ M_per Z m₀ / 2 ^ S`! -/
lemma card_word_total_ge {k S m₀ : ℕ} (Z : ℝ)
    {w : Fin k → ℕ} (hw : w ∈ sliceFinset k S) (y : ZMod (3 ^ m₀)) :
    M_per Z m₀ / 2 ^ S ≤
      ((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card := by
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw
  set r₀ := syrResidueMod2 k w
  have hr₀_odd : r₀ % 2 = 1 := syrResidueMod2_odd k w
  have hr₀_lt : r₀ < 2 ^ (S + 1) := by rw [← hwS]; exact syrResidueMod2_lt k w
  have hns_odd : nStart Z % 2 = 1 := nStart_odd Z
  -- Step 1: Residue `a₀ < 2^S` such that `(nStart Z + 2 * j) % 2^(S + 1) = r₀ ↔ j % 2^S = a₀`.
  set diff2 : ℕ := (r₀ + 2 ^ (S + 1) - nStart Z % 2 ^ (S + 1)) % 2 ^ (S + 1)
  have hdiff2_even : diff2 % 2 = 0 := by
    have h2dvd : 2 ∣ 2 ^ (S + 1) := dvd_pow_self 2 (by omega)
    have hns_mod_odd : (nStart Z % 2 ^ (S + 1)) % 2 = 1 := by
      rwa [Nat.mod_mod_of_dvd _ h2dvd]
    have hns_mod_lt : nStart Z % 2 ^ (S + 1) < 2 ^ (S + 1) := Nat.mod_lt _ (by positivity)
    dsimp only [diff2]
    rw [Nat.mod_mod_of_dvd _ h2dvd]
    have h2S1_even : 2 ^ (S + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    omega
  set a₀ : ℕ := diff2 / 2
  have ha₀_lt : a₀ < 2 ^ S := by
    dsimp only [a₀]
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have ha₀_spec : ∀ j : ℕ, j % 2 ^ S = a₀ → (nStart Z + 2 * j) % 2 ^ (S + 1) = r₀ := by
    intro j hj
    have h2a : 2 * a₀ = diff2 := by dsimp only [a₀]; omega
    have h2j : (2 * j) % 2 ^ (S + 1) = diff2 := by
      rw [pow_succ', Nat.mul_mod_mul_left, hj, h2a]
    rw [Nat.add_mod, h2j]
    have hns_mod_lt : nStart Z % 2 ^ (S + 1) < 2 ^ (S + 1) := Nat.mod_lt _ (by positivity)
    dsimp only [diff2]
    rw [Nat.add_mod_mod, show nStart Z % 2 ^ (S + 1) + (r₀ + 2 ^ (S + 1) - nStart Z % 2 ^ (S + 1)) =
      r₀ + 2 ^ (S + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr₀_lt]
  -- Step 2: Residue `b₀ < 3^m₀` such that `((nStart Z + 2 * j : ℕ) : ZMod (3^m₀)) = y ↔ j % 3^m₀ = b₀`.
  set b₀ : ℕ := (invTwo (3 ^ m₀) * (y - (nStart Z : ZMod (3 ^ m₀)))).val
  have hb₀_lt : b₀ < 3 ^ m₀ := ZMod.val_lt _
  have hb₀_spec : ∀ j : ℕ, j % 3 ^ m₀ = b₀ → ((nStart Z + 2 * j : ℕ) : ZMod (3 ^ m₀)) = y := by
    intro j hj
    have h2inv : (2 : ZMod (3 ^ m₀)) * invTwo (3 ^ m₀) = 1 := by
      have := pow_two_mul_pow_invTwo_qpow odd_three_w260 m₀ 1; simpa using this
    have hjz : (j : ZMod (3 ^ m₀)) = invTwo (3 ^ m₀) * (y - (nStart Z : ZMod (3 ^ m₀))) := by
      rw [← ZMod.natCast_mod, hj]; exact ZMod.natCast_zmod_val _
    push_cast; rw [hjz]
    calc (nStart Z : ZMod (3 ^ m₀)) + 2 * (invTwo (3 ^ m₀) * (y - (nStart Z : ZMod (3 ^ m₀))))
        = (nStart Z : ZMod (3 ^ m₀)) + ((2 : ZMod (3 ^ m₀)) * invTwo (3 ^ m₀)) * (y - (nStart Z : ZMod (3 ^ m₀))) := by ring
      _ = y := by rw [h2inv, one_mul]; ring
  -- Step 3: CRT solution `j₀ < 2^S * 3^m₀` with `j₀ % 2^S = a₀` and `j₀ % 3^m₀ = b₀`.
  have hcop : Nat.Coprime (2 ^ S) (3 ^ m₀) := (show Nat.Coprime 2 3 by decide).pow S m₀
  let crt := Nat.chineseRemainder hcop a₀ b₀
  set j₀ : ℕ := crt.val % (2 ^ S * 3 ^ m₀)
  have hj₀_lt : j₀ < 2 ^ S * 3 ^ m₀ := Nat.mod_lt _ (by positivity)
  have hj₀_a : j₀ % 2 ^ S = a₀ := by
    dsimp only [j₀]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), crt.property.1, Nat.mod_eq_of_lt ha₀_lt]
  have hj₀_b : j₀ % 3 ^ m₀ = b₀ := by
    dsimp only [j₀]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _), crt.property.2, Nat.mod_eq_of_lt hb₀_lt]
  -- Step 4: Inject `Finset.range (M_per Z m₀ / 2 ^ S)` into the filtered set!
  let emb : ℕ → ℕ := fun q => nStart Z + 2 * (q * (2 ^ S * 3 ^ m₀) + j₀)
  have hinj : Function.Injective emb := fun q₁ q₂ h => by
    dsimp only [emb] at h
    have h1 : q₁ * (2 ^ S * 3 ^ m₀) = q₂ * (2 ^ S * 3 ^ m₀) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ S * 3 ^ m₀) h1
  have hsub : (Finset.range (M_per Z m₀ / 2 ^ S)).image emb ⊆
      (modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y) := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    have hq_lt : q < M_per Z m₀ / 2 ^ S := Finset.mem_range.mp hq
    set j : ℕ := q * (2 ^ S * 3 ^ m₀) + j₀
    have hj_lt : j < M_per Z m₀ * 3 ^ m₀ := by
      calc q * (2 ^ S * 3 ^ m₀) + j₀ < q * (2 ^ S * 3 ^ m₀) + 2 ^ S * 3 ^ m₀ := by omega
        _ = (q + 1) * (2 ^ S * 3 ^ m₀) := by ring
        _ ≤ (M_per Z m₀ / 2 ^ S) * (2 ^ S * 3 ^ m₀) := Nat.mul_le_mul_right _ (by omega)
        _ = ((M_per Z m₀ / 2 ^ S) * 2 ^ S) * 3 ^ m₀ := by ring
        _ ≤ M_per Z m₀ * 3 ^ m₀ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hj_a : j % 2 ^ S = a₀ := by
      dsimp only [j]
      rw [show q * (2 ^ S * 3 ^ m₀) = (q * 3 ^ m₀) * 2 ^ S by ring,
          Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hj₀_a]
    have hj_b : j % 3 ^ m₀ = b₀ := by
      dsimp only [j]
      rw [show q * (2 ^ S * 3 ^ m₀) = (q * 2 ^ S) * 3 ^ m₀ by ring,
          Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hj₀_b]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, ?_, hb₀_spec j hj_b⟩
    have h2mod : (nStart Z + 2 * j) % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w := by
      rw [hwS]; exact ha₀_spec j hj_a
    exact ((odd_and_syrWord_eq_iff k w (nStart Z + 2 * j)).mpr h2mod).2
  calc M_per Z m₀ / 2 ^ S = ((Finset.range (M_per Z m₀ / 2 ^ S)).image emb).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- Nonemptiness of `sliceFinset k S` whenever `k ≤ S` and `1 ≤ k` → `0 < sliceProb k S`! -/
lemma sliceProb_pos_of_le {k S : ℕ} (hk : 1 ≤ k) (h : k ≤ S) : 0 < sliceProb k S := by
  let w : Fin k → ℕ := fun i => if i.val = 0 then S - k else 0
  have hw_sum : wordSum0 w = S := by
    unfold wordSum0
    have hsplit : ∑ i : Fin k, (w i + 1) = (∑ i : Fin k, w i) + ∑ _i : Fin k, 1 := Finset.sum_add_distrib
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h0 : ∑ i : Fin k, w i = S - k := by
      rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp [w]
      · intro i _ hne
        have : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
        simp [w, this]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [h0]; omega
  have hw_mem : w ∈ sliceFinset k S := mem_sliceFinset_iff.mpr hw_sum
  unfold sliceProb
  have hsingle : ((2 : ℝ) ^ S)⁻¹ ≤ ∑ _u ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ :=
    Finset.single_le_sum (f := fun _ => ((2 : ℝ) ^ S)⁻¹) (fun _ _ => by positivity) hw_mem
  exact lt_of_lt_of_le (by positivity) hsingle

/-- Elementary `log2` function `log2 x := Real.log x / Real.log 2`. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log2_pos_of_gt_one {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

lemma log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul hx.ne' hy.ne', add_div]

lemma log2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2; rw [Real.log_div hx.ne' hy.ne', sub_div]

lemma log2_pow {x : ℝ} (n : ℕ) : log2 (x ^ n) = (n : ℝ) * log2 x := by
  unfold log2; rw [Real.log_pow, mul_div_assoc]

lemma log2_two : log2 2 = 1 := by
  unfold log2; exact div_self (Real.log_pos (by norm_num)).ne'

lemma log2_two_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [log2_pow, log2_two, mul_one]

lemma log2_three_bounds : (19 / 12 : ℝ) < log2 3 ∧ log2 3 < (8 / 5 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · unfold log2; rw [div_lt_div_iff₀ (by norm_num) hl2]
    have h1 : Real.log ((2 : ℝ) ^ (19 : ℕ)) < Real.log ((3 : ℝ) ^ (12 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  · unfold log2; rw [div_lt_div_iff₀ hl2 (by norm_num)]
    have h1 : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith

lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (log2 x) = x := by
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hx]

lemma pow_le_rpow_two_of_le {a : ℝ} {b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma two_pow_le_of_le_log2 {n : ℕ} {x : ℝ} (hx : 0 < x) (h : (n : ℝ) ≤ log2 x) :
    (2 : ℝ) ^ n ≤ x := by
  rw [← two_rpow_log2 hx, ← Real.rpow_natCast]
  exact pow_le_rpow_two_of_le h

lemma three_pow_le_rpow_two (n : ℕ) : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * (n : ℝ)) := by
  have h1 : (3 : ℝ) ≤ (2 : ℝ) ^ (8 / 5 : ℝ) := by
    have hlog := log2_three_bounds.2
    rw [← two_rpow_log2 (by norm_num : (0 : ℝ) < 3)]
    exact pow_le_rpow_two_of_le hlog.le
  calc (3 : ℝ) ^ n ≤ ((2 : ℝ) ^ (8 / 5 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
    _ = (2 : ℝ) ^ ((8 / 5 : ℝ) * (n : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- Exponentially small power of `2` beats any inverse power of `L`: `(2 : ℝ) ^ (-c * L) ≤ C / L ^ A`. -/
lemma two_rpow_neg_le_inv_pow {c : ℝ} (hc : 0 < c) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → (2 : ℝ) ^ (-c * L) ≤ C / L ^ A := by
  set α : ℝ := c * Real.log 2
  have hα : 0 < α := mul_pos hc (Real.log_pos (by norm_num))
  set C : ℝ := (A.factorial : ℝ) / α ^ A
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun L hL => ?_⟩
  have h1 : (2 : ℝ) ^ (-c * L) = (Real.exp (α * L))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1; dsimp only [α]; ring
  rw [h1]
  have hexp_ge : (α * L) ^ A / (A.factorial : ℝ) ≤ Real.exp (α * L) :=
    Real.pow_div_factorial_le_exp (α * L) (by positivity) A
  have hLpos : 0 < L ^ A := by positivity
  have hnum_pos : 0 < (α * L) ^ A / (A.factorial : ℝ) := by positivity
  calc (Real.exp (α * L))⁻¹ ≤ ((α * L) ^ A / (A.factorial : ℝ))⁻¹ :=
        inv_anti₀ hnum_pos hexp_ge
    _ = C / L ^ A := by
        dsimp only [C]; rw [mul_pow, inv_div]; field_simp [hα.ne', hLpos.ne']

private lemma P_unnorm_sub_hSlice (k S m₀ : ℕ) (f : ZMod (3 ^ m₀) → ℝ) (x : ZMod (3 ^ (k + m₀))) :
    P_unnorm k S m₀ f x - hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) =
      P_unnorm k S m₀ (fun y => f y - 1) x := by
  unfold P_unnorm hSliceUnnorm nuUnnorm
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hx : wordRes3 k w = projHom 3 (by omega : k ≤ k + m₀) x
  · rw [ite_eq_left hx]
    have hsum1 : (∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then (1 : ℝ) else 0) = 1 := by
      have hsurj : ∃ n₀ : ZMod (3 ^ m₀), pushRes k m₀ w n₀ = x := by
        have hdif : (projHom 3 (by omega : k ≤ k + m₀)) (x - wordRes3 (k + m₀) w) = 0 := by
          rw [map_sub, show projHom 3 (by omega : k ≤ k + m₀) (wordRes3 (k + m₀) w) = wordRes3 k w from by
            unfold wordRes3; rw [map_mul, map_pow, map_natCast, projHom_invTwo odd_three_w260], hx, sub_self]
        have h3k_dvd : 3 ^ k ∣ (x - wordRes3 (k + m₀) w).val := by
          have h0 : ((x - wordRes3 (k + m₀) w).val : ZMod (3 ^ k)) = 0 := by
            have := hdif; unfold projHom at this
            rwa [← ZMod.natCast_zmod_val (x - wordRes3 (k + m₀) w), map_natCast] at this
          exact (ZMod.natCast_eq_zero_iff _ _).mp h0
        obtain ⟨q, hq⟩ := h3k_dvd
        refine ⟨((2 : ZMod (3 ^ m₀)) ^ wordSum0 w * (q : ZMod (3 ^ m₀))), ?_⟩
        unfold pushRes
        have hmod : (((2 : ZMod (3 ^ m₀)) ^ wordSum0 w * (q : ZMod (3 ^ m₀))).val : ZMod (3 ^ (k + m₀))) *
            (3 : ZMod (3 ^ (k + m₀))) ^ k =
            ((2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * (q : ZMod (3 ^ (k + m₀)))) * (3 : ZMod (3 ^ (k + m₀))) ^ k := by
          have hlt := ZMod.val_lt ((2 : ZMod (3 ^ m₀)) ^ wordSum0 w * (q : ZMod (3 ^ m₀)))
          have hcong : (((2 : ZMod (3 ^ m₀)) ^ wordSum0 w * (q : ZMod (3 ^ m₀))).val : ZMod (3 ^ m₀)) =
              ((2 ^ wordSum0 w * q : ℕ) : ZMod (3 ^ m₀)) := by
            rw [ZMod.natCast_zmod_val]; push_cast; rfl
          have hdiv : (2 ^ wordSum0 w * q) % 3 ^ m₀ = ((2 : ZMod (3 ^ m₀)) ^ wordSum0 w * (q : ZMod (3 ^ m₀))).val := by
            have := congrArg ZMod.val hcong; rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at this; exact this.symm
          have hnat : 3 ^ k * (2 ^ wordSum0 w * q) =
              3 ^ (k + m₀) * ((2 ^ wordSum0 w * q) / 3 ^ m₀) + 3 ^ k * ((2 ^ wordSum0 w * q) % 3 ^ m₀) := by
            conv_lhs => rw [← Nat.div_add_mod (2 ^ wordSum0 w * q) (3 ^ m₀)]
            rw [mul_add, ← mul_assoc, ← pow_add]
          have hcz := congrArg (fun a : ℕ => (a : ZMod (3 ^ (k + m₀)))) hnat
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, hdiv] at hcz
          push_cast at hcz ⊢; linear_combination -hcz
        have h2c := pow_two_mul_pow_invTwo_qpow odd_three_w260 (k + m₀) (wordSum0 w)
        have hxq : (x - wordRes3 (k + m₀) w) = (3 : ZMod (3 ^ (k + m₀))) ^ k * (q : ZMod (3 ^ (k + m₀))) := by
          rw [← ZMod.natCast_zmod_val (x - wordRes3 (k + m₀) w), hq]; push_cast; rfl
        calc wordRes3 (k + m₀) w + (3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w *
              (((2 : ZMod (3 ^ m₀)) ^ wordSum0 w * (q : ZMod (3 ^ m₀))).val : ZMod (3 ^ (k + m₀)))
            = wordRes3 (k + m₀) w + invTwo (3 ^ (k + m₀)) ^ wordSum0 w *
                ((((2 : ZMod (3 ^ m₀)) ^ wordSum0 w * (q : ZMod (3 ^ m₀))).val : ZMod (3 ^ (k + m₀))) *
                  (3 : ZMod (3 ^ (k + m₀))) ^ k) := by ring
          _ = wordRes3 (k + m₀) w + invTwo (3 ^ (k + m₀)) ^ wordSum0 w *
                (((2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * (q : ZMod (3 ^ (k + m₀)))) *
                  (3 : ZMod (3 ^ (k + m₀))) ^ k) := by rw [hmod]
          _ = wordRes3 (k + m₀) w + ((2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * invTwo (3 ^ (k + m₀)) ^ wordSum0 w) *
                ((3 : ZMod (3 ^ (k + m₀))) ^ k * (q : ZMod (3 ^ (k + m₀)))) := by ring
          _ = wordRes3 (k + m₀) w + (x - wordRes3 (k + m₀) w) := by rw [h2c, one_mul, ← hxq]
          _ = x := add_sub_cancel _ _
      obtain ⟨n₀, hn₀⟩ := hsurj
      have hinj_p : Function.Injective (pushRes k m₀ w) := fun a b hab => by
        unfold pushRes at hab
        have h1 : (3 : ZMod (3 ^ (k + m₀))) ^ k * (a.val : ZMod (3 ^ (k + m₀))) =
            (3 : ZMod (3 ^ (k + m₀))) ^ k * (b.val : ZMod (3 ^ (k + m₀))) := by
          have hsub : (3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w * (a.val : ZMod (3 ^ (k + m₀))) =
              (3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w * (b.val : ZMod (3 ^ (k + m₀))) :=
            add_left_cancel hab
          have hc := pow_two_mul_pow_invTwo_qpow odd_three_w260 (k + m₀) (wordSum0 w)
          calc (3 : ZMod (3 ^ (k + m₀))) ^ k * (a.val : ZMod (3 ^ (k + m₀)))
              = (2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w *
                  ((3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w * (a.val : ZMod (3 ^ (k + m₀)))) := by
                calc _ = ((2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * invTwo (3 ^ (k + m₀)) ^ wordSum0 w) *
                      ((3 : ZMod (3 ^ (k + m₀))) ^ k * (a.val : ZMod (3 ^ (k + m₀)))) := by rw [hc, one_mul]
                  _ = _ := by ring
            _ = (2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w *
                  ((3 : ZMod (3 ^ (k + m₀))) ^ k * invTwo (3 ^ (k + m₀)) ^ wordSum0 w * (b.val : ZMod (3 ^ (k + m₀)))) := by rw [hsub]
            _ = ((2 : ZMod (3 ^ (k + m₀))) ^ wordSum0 w * invTwo (3 ^ (k + m₀)) ^ wordSum0 w) *
                  ((3 : ZMod (3 ^ (k + m₀))) ^ k * (b.val : ZMod (3 ^ (k + m₀)))) := by ring
            _ = _ := by rw [hc, one_mul]
        have hd : (3 ^ k * a.val : ℕ) % 3 ^ (k + m₀) = (3 ^ k * b.val : ℕ) % 3 ^ (k + m₀) := by
          have h1' : ((3 ^ k * a.val : ℕ) : ZMod (3 ^ (k + m₀))) = ((3 ^ k * b.val : ℕ) : ZMod (3 ^ (k + m₀))) := by
            push_cast; exact h1
          have hv := congrArg ZMod.val h1'
          rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
        rw [pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hd
        have hlt1 := ZMod.val_lt a; have hlt2 := ZMod.val_lt b
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hd
        exact ZMod.val_injective (3 ^ m₀) (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ k) hd)
      rw [Finset.sum_eq_single n₀]
      · exact ite_eq_left hn₀
      · intro n _ hne; exact ite_eq_right fun h => hne (hinj_p (h.trans hn₀.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsub_sum : (∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then f n₀ else 0) - 1 =
        ∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then f n₀ - 1 else 0 := by
      conv_lhs => rw [← hsum1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n₀ _ => by split_ifs <;> ring
    rw [← hsub_sum]; ring
  · rw [ite_eq_right hx]
    have h0 : ∀ g : ZMod (3 ^ m₀) → ℝ,
        (∑ n₀ : ZMod (3 ^ m₀), if pushRes k m₀ w n₀ = x then g n₀ else 0) = 0 := fun g =>
      Finset.sum_eq_zero fun n₀ _ => ite_eq_right fun h => hx (by
        have hp := congrArg (projHom 3 (by omega : k ≤ k + m₀)) h
        unfold pushRes wordRes3 at hp
        rw [map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, map_ofNat,
            projHom_invTwo odd_three_w260,
            show ((3 : ZMod (3 ^ k)) ^ k) = 0 from by
              have := ZMod.natCast_self (3 ^ k); push_cast at this; exact this] at hp
        simpa [wordRes3] using hp)
    rw [h0 f, h0 (fun y => f y - 1)]; ring

/-- Single-slice `S` CRT + mixing + coarsening step (cleanly factored out for fast elaboration). -/
private lemma one_epoch_single_S_le
    {g₀ k m₀ m' S : ℕ} {Z E_mix : ℝ}
    (hZ_pos : 0 < Z) (hL_ge : (100000 : ℝ) ≤ log2 Z)
    (hk1 : 1 ≤ k) (hkS : k ≤ S) (hm'_le_k : m' ≤ k)
    (h3m0_div_Z : (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(99 / 100 : ℝ) * log2 Z))
    (h2S3m0 : (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z))
    (hL'_lo : (79 / 100 : ℝ) * log2 Z ≤ log2 (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z))
    (h3km0 : (3 : ℝ) ^ (k + m₀) / (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z))
    {f : ZMod (3 ^ m₀) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1)
    (hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ))
    (hMix : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) +
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k x)) ≤ E_mix) :
    let Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
    (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
      if B_bad g₀ n then modelWeight Z m₀ f n else 0) ≤
    sliceProb k S * badProb g₀ Z' m' (fun z => (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z) +
      (E_mix + 28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z)) := by
  intro Z'
  set L : ℝ := log2 Z
  have hZ_2L : (2 : ℝ) ^ L = Z := two_rpow_log2 hZ_pos
  have h2_005_gt : (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := by
    have h1 : (10 : ℝ) ≤ (1 / 20 : ℝ) * L := by linarith only [hL_ge]
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
      _ ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := pow_le_rpow_two_of_le h1
  have hZ_ge_1000 : (1000 : ℝ) ≤ Z := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := h2_005_gt
      _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith only [hL_ge])
      _ = Z := hZ_2L
  have hodd_Z := oddIco_card_bounds (by linarith only [hZ_ge_1000] : (2 : ℝ) ≤ Z)
  have hZ'_pos : 0 < Z' := by dsimp only [Z']; positivity
  have hZ'_ge_1000 : (1000 : ℝ) ≤ Z' := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (log2 Z') := pow_le_rpow_two_of_le (by linarith only [hL_ge, hL'_lo])
      _ = Z' := two_rpow_log2 hZ'_pos
  have hodd_Z' := oddIco_card_bounds (by linarith only [hZ'_ge_1000] : (2 : ℝ) ≤ Z')
  have hε : (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤ 1 / 1000 := by
    rw [show -(1 / 20 : ℝ) * L = -((1 / 20 : ℝ) * L) by ring, Real.rpow_neg (by norm_num),
        show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
    exact h2_005_gt
  have hε0 : 0 ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by positivity
  have h3km0_small : (3 : ℝ) ^ (k + m₀) ≤ Z' / 8 := by
    calc (3 : ℝ) ^ (k + m₀) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := (div_le_iff₀ hZ'_pos).mp h3km0
      _ ≤ (1 / 1000 : ℝ) * Z' := mul_le_mul_of_nonneg_right hε hZ'_pos.le
      _ ≤ Z' / 8 := by linarith only [hZ'_pos]
  set D_old : ℝ := ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)
  set D_new : ℝ := ((M_per Z' (k + m₀) * 3 ^ (k + m₀) : ℕ) : ℝ)
  set D_co : ℝ := ((M_per Z' m' * 3 ^ m' : ℕ) : ℝ)
  have hM'_lo : Z' / 4 ≤ D_new := by
    have hrem : (oddIco Z').card < M_per Z' (k + m₀) * 3 ^ (k + m₀) + 3 ^ (k + m₀) := by
      unfold M_per
      have h := Nat.div_add_mod (oddIco Z').card (3 ^ (k + m₀))
      have hm := Nat.mod_lt (oddIco Z').card (by positivity : 0 < 3 ^ (k + m₀))
      rw [mul_comm] at h; omega
    have hrem_r : ((oddIco Z').card : ℝ) ≤ D_new + (3 : ℝ) ^ (k + m₀) := by
      have : ((oddIco Z').card : ℝ) < D_new + (3 : ℝ) ^ (k + m₀) := by dsimp only [D_new]; exact_mod_cast hrem
      linarith only [this]
    linarith only [hodd_Z'.1, hrem_r, h3km0_small, hZ'_ge_1000]
  have hM'_pos : 1 ≤ M_per Z' (k + m₀) := by
    by_contra h0
    have hM0 : M_per Z' (k + m₀) = 0 := by omega
    have hD0 : D_new = 0 := by dsimp only [D_new]; rw [hM0, zero_mul, Nat.cast_zero]
    linarith only [hM'_lo, hD0, hZ'_pos]
  have hM'_hi : D_new ≤ Z' / 2 + 2 := by
    have hle : D_new ≤ ((oddIco Z').card : ℝ) := by
      dsimp only [D_new]; unfold M_per; exact_mod_cast Nat.div_mul_le_self (oddIco Z').card (3 ^ (k + m₀))
    linarith only [hle, hodd_Z'.2]
  have hDold_pos : 0 < D_old := by linarith only [hMper_lo, hZ_pos]
  have hDnew_pos : 0 < D_new := by linarith only [hM'_lo, hZ'_pos]
  have hratio_le : D_new / D_old ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
    have hrem_old : Z / 2 - 2 - (3 : ℝ) ^ m₀ ≤ D_old := by
      have hrem : (oddIco Z).card < M_per Z m₀ * 3 ^ m₀ + 3 ^ m₀ := by
        unfold M_per
        have h := Nat.div_add_mod (oddIco Z).card (3 ^ m₀)
        have hm := Nat.mod_lt (oddIco Z).card (by positivity : 0 < 3 ^ m₀)
        rw [mul_comm] at h; omega
      have : ((oddIco Z).card : ℝ) ≤ D_old + (3 : ℝ) ^ m₀ := by
        have : ((oddIco Z).card : ℝ) < D_old + (3 : ℝ) ^ m₀ := by dsimp only [D_old]; exact_mod_cast hrem
        linarith only [this]
      linarith only [this, hodd_Z.1]
    have hDold_ge : (Z / 2) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) ≤ D_old := by
      have h3m : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z := by
        have h1 := (div_le_iff₀ hZ_pos).mp h3m0_div_Z
        exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_rpow_two_of_le (by linarith only [hL_ge])) hZ_pos.le)
      have h2z : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z := by
        rw [← hZ_2L, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) := pow_le_rpow_two_of_le (by linarith only [hL_ge])
        linarith only [this]
      linarith only [hrem_old, h3m, h2z]
    have hDnew_le : D_new ≤ (Z' / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
      have h2z' : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
        have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
          rw [← two_rpow_log2 hZ'_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + log2 Z') := pow_le_rpow_two_of_le (by linarith only [hL_ge, hL'_lo])
        linarith only [h1]
      linarith only [hM'_hi, h2z']
    rw [div_le_iff₀ hDold_pos]
    have hZ'_eq : Z' / 2 = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (Z / 2) := by dsimp only [Z']; ring
    calc D_new ≤ (Z' / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := hDnew_le
      _ = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((Z / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L))) := by rw [hZ'_eq]; ring
      _ ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
            ((Z / 2) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsc : 1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤
              (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
            nlinarith only [hε, hε0]
          have hmul := mul_le_mul_of_nonneg_left hsc (by linarith only [hZ_pos] : 0 ≤ Z / 2)
          linarith only [hmul]
      _ ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * D_old) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDold_ge (by positivity)) (by positivity)
      _ = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * D_old := by ring
  have hsum_f : ∑ y : ZMod (3 ^ m₀), f y = (3 : ℝ) ^ m₀ := by
    have := congrArg (fun t => (3 : ℝ) ^ m₀ * t) hfavg
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at this
  have hcrt_step :
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_bad g₀ n then modelWeight Z m₀ f n else 0) ≤
      (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
        (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new)) +
      8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    have hfib : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
          if B_bad g₀ n then modelWeight Z m₀ f n else 0) =
        ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_bad g₀ n)).card : ℝ) *
            (f y / D_old) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := syrWord k) (t := sliceFinset k S)
        (fun n hn => mem_sliceFinset_iff.mpr (Finset.mem_filter.mp hn).2)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ m₀))) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter]
      have hflt : ((((modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S)).filter (fun n => syrWord k n = w)).filter
            (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y)).filter (fun n => B_bad g₀ n) =
          (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_bad g₀ n) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h3, h4, h5⟩,
          fun ⟨h1, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, by rw [h3, mem_sliceFinset_iff.mp hw]⟩, h3⟩, h4⟩, h5⟩⟩
      rw [hflt]
      have hconst : ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_bad g₀ n),
            modelWeight Z m₀ f n =
          ∑ _n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_bad g₀ n),
            (f y / D_old) :=
        Finset.sum_congr rfl fun n hn => by unfold modelWeight; rw [(Finset.mem_filter.mp hn).2.2.1]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    have hle_sum : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_bad g₀ n)).card : ℝ) *
            (f y / D_old) ≤
        ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          ((countBad g₀ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) + 2) * (f y / D_old) := by
      refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right ?_ (div_nonneg (hf0 y) hDold_pos.le)
      dsimp only [Z']
      exact_mod_cast card_word_bad_le (g₀ := g₀) hZ_pos.le hw y
    refine hle_sum.trans ?_
    have hsplit2 : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          ((countBad g₀ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) + 2) * (f y / D_old) =
        (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          (countBad g₀ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) * (f y / D_old)) +
        (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀), 2 * (f y / D_old)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsplit2]
    refine add_le_add ?_ ?_
    · have hrew : (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
            (countBad g₀ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) * (f y / D_old)) =
          (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k) *
            ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) := by
        unfold P_unnorm
        have h1 : ∑ x : ZMod (3 ^ (k + m₀)),
              ((3 : ℝ) ^ k * ∑ w ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ *
                ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) =
            (3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹ *
              ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
                f y * ((countBad g₀ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) / D_new) := by
          have hin : ∀ x : ZMod (3 ^ (k + m₀)),
              ((3 : ℝ) ^ k * ∑ w ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ *
                ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) =
              (3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹ * ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
                if pushRes k m₀ w y = x then f y * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) else 0 := fun x => by
            rw [mul_assoc ((3 : ℝ) ^ k), Finset.sum_mul]
            have hw_in : ∀ w ∈ sliceFinset k S,
                (((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                  ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) =
                ((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀),
                  if pushRes k m₀ w y = x then f y * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) else 0 := fun w _ => by
              rw [mul_assoc, Finset.sum_mul]; congr 1
              refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl hw_in, ← Finset.mul_sum, ← mul_assoc]
          simp_rw [hin, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        rw [h1]
        have hcancel : (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k) * ((3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹) =
            D_new / D_old := by
          field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0), hDold_pos.ne']
        rw [← mul_assoc, hcancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by field_simp [hDold_pos.ne', hDnew_pos.ne']
      rw [hrew]
      have hP_nonneg : 0 ≤ ∑ x : ZMod (3 ^ (k + m₀)),
          P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) := by
        refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (by positivity)
        unfold P_unnorm
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl]))
      refine mul_le_mul_of_nonneg_right ?_ hP_nonneg
      have hmul := mul_le_mul_of_nonneg_right hratio_le (by positivity : 0 ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ k)
      calc (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k)
          ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
              ((2 : ℝ) ^ S / (3 : ℝ) ^ k) := hmul
        _ = 1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
            field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
    · have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
        have h1 : sliceProb k S ≤ 1 := by
          have := sum_sliceProb_le_one k {S}; simpa using this
        unfold sliceProb at h1
        rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
        exact h1
      have heq : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀), 2 * (f y / D_old) =
          ((sliceFinset k S).card : ℝ) * (2 * (3 : ℝ) ^ m₀ / D_old) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [heq]
      calc ((sliceFinset k S).card : ℝ) * (2 * (3 : ℝ) ^ m₀ / D_old)
          ≤ (2 : ℝ) ^ S * (2 * (3 : ℝ) ^ m₀ / (Z / 4)) :=
            mul_le_mul hcard_le (div_le_div_of_nonneg_left (by positivity) (by linarith only [hZ_pos]) hMper_lo) (by positivity) (by positivity)
        _ = 8 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by ring
        _ ≤ 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := mul_le_mul_of_nonneg_left h2S3m0 (by norm_num)
  let Q : ZMod (3 ^ (k + m₀)) → ℝ := fun x =>
    condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 (by omega : m' ≤ k + m₀) x)
  have hL1_PQ : l1Norm (k + m₀) (fun x => P_unnorm k S m₀ f x - Q x) ≤ E_mix := by
    have hsplit_PQ : ∀ x : ZMod (3 ^ (k + m₀)),
        P_unnorm k S m₀ f x - Q x =
          P_unnorm k S m₀ (fun y => f y - 1) x +
          (hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) -
            condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k (projHom 3 (by omega : k ≤ k + m₀) x))) := fun x => by
      have hP1 := P_unnorm_sub_hSlice k S m₀ f x
      dsimp only [Q]; rw [projHom_comp_w, ← hP1]; ring
    rw [show (fun x => P_unnorm k S m₀ f x - Q x) =
        fun x => P_unnorm k S m₀ (fun y => f y - 1) x +
          (hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) -
            condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k (projHom 3 (by omega : k ≤ k + m₀) x))) from
      funext hsplit_PQ]
    refine (l1Norm_add_le (k + m₀) _ _).trans ?_
    have hpb := l1Norm_pullback (by omega : k ≤ k + m₀)
      (fun z => hSliceUnnorm k S z - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k z))
    rw [hpb]; exact hMix
  have hPQ_diff :
      (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new)) -
      (∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new)) ≤ E_mix := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ x : ZMod (3 ^ (k + m₀)),
            (P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) -
              Q x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new))
        ≤ ∑ x : ZMod (3 ^ (k + m₀)), |P_unnorm k S m₀ f x - Q x| * (((3 : ℝ) ^ (k + m₀))⁻¹) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sub_mul]
          have hcb : (countBad g₀ Z' (k + m₀) x : ℝ) / D_new ≤ ((3 : ℝ) ^ (k + m₀))⁻¹ := by
            rw [div_le_iff₀ hDnew_pos]
            have h1 : (countBad g₀ Z' (k + m₀) x : ℝ) ≤ (M_per Z' (k + m₀) : ℝ) := by
              exact_mod_cast countBad_le_M_per g₀ Z' (k + m₀) x
            dsimp only [D_new]; push_cast
            rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
            exact h1
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (countBad g₀ Z' (k + m₀) x : ℝ) / D_new)]
            exact mul_le_mul_of_nonneg_left hcb (abs_nonneg _))
      _ = l1Norm (k + m₀) (fun x => P_unnorm k S m₀ f x - Q x) := by
          unfold l1Norm; rw [← Finset.sum_mul, mul_comm]
      _ ≤ E_mix := hL1_PQ
  set g_S : ZMod (3 ^ m') → ℝ := fun z => (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z
  have hsp_pos : 0 < sliceProb k S := sliceProb_pos_of_le hk1 hkS
  have hg_nonneg : ∀ z, 0 ≤ g_S z := fun z =>
    mul_nonneg (inv_nonneg.mpr hsp_pos.le) (condExp3_nonneg hm'_le_k (hSliceUnnorm_nonneg k S) z)
  have hg_avg : ((3 : ℝ) ^ m')⁻¹ * ∑ z : ZMod (3 ^ m'), g_S z = 1 := by
    dsimp only [g_S]
    rw [← Finset.mul_sum, mul_left_comm, avg_condExp3 hm'_le_k (hSliceUnnorm k S), avg_hSliceUnnorm]
    exact inv_mul_cancel₀ hsp_pos.ne'
  have hQ_eq : ∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) =
      sliceProb k S * (D_co / D_new) *
        ∑ n ∈ modelDomain Z' (k + m₀), if B_bad g₀ n then modelWeight Z' m' g_S n else 0 := by
    have hQ_g : ∀ x : ZMod (3 ^ (k + m₀)),
        Q x = sliceProb k S * g_S (projHom 3 (by omega : m' ≤ k + m₀) x) := fun x => by
      dsimp only [Q, g_S]
      rw [← mul_assoc, mul_inv_cancel₀ hsp_pos.ne', one_mul]
    have hfib : (∑ n ∈ modelDomain Z' (k + m₀), if B_bad g₀ n then modelWeight Z' m' g_S n else 0) =
        ∑ x : ZMod (3 ^ (k + m₀)),
          (countBad g₀ Z' (k + m₀) x : ℝ) * (g_S (projHom 3 (by omega : m' ≤ k + m₀) x) / D_co) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ (k + m₀))))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      have hflt : ((modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x)).filter (fun n => B_bad g₀ n) =
          (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_bad g₀ n) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [hflt]
      have hconst : ∑ n ∈ (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_bad g₀ n),
            modelWeight Z' m' g_S n =
          ∑ _n ∈ (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_bad g₀ n),
            (g_S (projHom 3 (by omega : m' ≤ k + m₀) x) / D_co) :=
        Finset.sum_congr rfl fun n hn => by
          unfold modelWeight
          have hx := (Finset.mem_filter.mp hn).2.1
          rw [← hx]; unfold projHom; rw [map_natCast]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hDco_pos : 0 < D_co := by
      have hsub : modelDomain Z' (k + m₀) ⊆ modelDomain Z' m' := modelDomain_subset_of_le (by omega)
      have hcard := Finset.card_le_card hsub
      rw [modelDomain_card, modelDomain_card] at hcard
      exact lt_of_lt_of_le hDnew_pos (by dsimp only [D_new, D_co]; exact_mod_cast hcard)
    rw [hQ_g x]
    field_simp [hDnew_pos.ne', hDco_pos.ne']
  have hQ_le_bad :
      ∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) ≤
      sliceProb k S * badProb g₀ Z' m' g_S + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    rw [hQ_eq]
    have hsub_dom : modelDomain Z' (k + m₀) ⊆ modelDomain Z' m' := modelDomain_subset_of_le (by omega)
    have hsum_mono : (∑ n ∈ modelDomain Z' (k + m₀), if B_bad g₀ n then modelWeight Z' m' g_S n else 0) ≤
        badProb g₀ Z' m' g_S := by
      unfold badProb
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_dom fun n _ _ => ?_
      split_ifs
      · unfold modelWeight; exact div_nonneg (hg_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
    have hMco_pos : 1 ≤ M_per Z' m' := by
      have hcard := Finset.card_le_card hsub_dom
      rw [modelDomain_card, modelDomain_card] at hcard
      by_contra h0; have : M_per Z' m' = 0 := by omega
      rw [this, zero_mul] at hcard
      have : 0 < M_per Z' (k + m₀) * 3 ^ (k + m₀) := Nat.mul_pos (by omega) (by positivity)
      omega
    have hbad_le1 : badProb g₀ Z' m' g_S ≤ 1 := badProb_le_one hMco_pos hg_nonneg hg_avg
    have hsp_le1 : sliceProb k S ≤ 1 := by
      have := sum_sliceProb_le_one k {S}; simpa using this
    have hDco_diff : D_co - D_new ≤ (3 : ℝ) ^ (k + m₀) := by
      have hrem : (oddIco Z').card < M_per Z' (k + m₀) * 3 ^ (k + m₀) + 3 ^ (k + m₀) := by
        unfold M_per
        have h := Nat.div_add_mod (oddIco Z').card (3 ^ (k + m₀))
        have hm := Nat.mod_lt (oddIco Z').card (by positivity : 0 < 3 ^ (k + m₀))
        rw [mul_comm] at h; omega
      have h1 : D_co ≤ ((oddIco Z').card : ℝ) := by
        dsimp only [D_co]; unfold M_per; exact_mod_cast Nat.div_mul_le_self (oddIco Z').card (3 ^ m')
      have h2 : ((oddIco Z').card : ℝ) ≤ D_new + (3 : ℝ) ^ (k + m₀) := by
        have : ((oddIco Z').card : ℝ) < D_new + (3 : ℝ) ^ (k + m₀) := by dsimp only [D_new]; exact_mod_cast hrem
        linarith only [this]
      linarith only [h1, h2]
    have hratio_co : D_co / D_new ≤ 1 + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hDnew_pos]
      have h1 : (3 : ℝ) ^ (k + m₀) ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * D_new := by
        calc (3 : ℝ) ^ (k + m₀) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := (div_le_iff₀ hZ'_pos).mp h3km0
          _ = 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * (Z' / 4) := by ring
          _ ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * D_new := mul_le_mul_of_nonneg_left hM'_lo (by positivity)
      linarith only [hDco_diff, h1]
    calc sliceProb k S * (D_co / D_new) *
            (∑ n ∈ modelDomain Z' (k + m₀), if B_bad g₀ n then modelWeight Z' m' g_S n else 0)
        ≤ sliceProb k S * (D_co / D_new) * badProb g₀ Z' m' g_S :=
          mul_le_mul_of_nonneg_left hsum_mono (by positivity)
      _ ≤ sliceProb k S * (1 + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * badProb g₀ Z' m' g_S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_co hsp_pos.le) (badProb_nonneg hg_nonneg)
      _ = sliceProb k S * badProb g₀ Z' m' g_S +
            (sliceProb k S * badProb g₀ Z' m' g_S) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by ring
      _ ≤ sliceProb k S * badProb g₀ Z' m' g_S + 1 * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
          calc sliceProb k S * badProb g₀ Z' m' g_S ≤ 1 * 1 :=
                mul_le_mul hsp_le1 hbad_le1 (badProb_nonneg hg_nonneg) (by norm_num)
            _ = 1 := one_mul 1
      _ = _ := by ring
  have hP_sum_le : ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) ≤ 1 := by
    have hP_sum_eq : ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x = (3 : ℝ) ^ (k + m₀) * sliceProb k S := by
      unfold P_unnorm sliceProb
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hin : ∀ w ∈ sliceFinset k S,
          ∑ x : ZMod (3 ^ (k + m₀)), ((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀),
            (if pushRes k m₀ w y = x then f y else 0) = ((2 : ℝ) ^ S)⁻¹ * (3 : ℝ) ^ m₀ := by
        intro w _
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hcol : ∀ y : ZMod (3 ^ m₀),
            (∑ x : ZMod (3 ^ (k + m₀)), if pushRes k m₀ w y = x then f y else 0) = f y := fun y => by
          rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        simp_rw [hcol, hsum_f]
      rw [Finset.sum_congr rfl hin, ← Finset.sum_mul, pow_add]; ring
    have hsp_le1 : sliceProb k S ≤ 1 := by
      have := sum_sliceProb_le_one k {S}; simpa using this
    calc ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new)
        ≤ ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((3 : ℝ) ^ (k + m₀))⁻¹ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by
            unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl])))
          rw [div_le_iff₀ hDnew_pos]
          have h1 : (countBad g₀ Z' (k + m₀) x : ℝ) ≤ (M_per Z' (k + m₀) : ℝ) := by
            exact_mod_cast countBad_le_M_per g₀ Z' (k + m₀) x
          dsimp only [D_new]; push_cast
          rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
          exact h1
      _ = sliceProb k S := by
          rw [← Finset.sum_mul, hP_sum_eq, mul_comm ((3 : ℝ) ^ (k + m₀)), mul_assoc,
              mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ 1 := hsp_le1
  have hP_nonneg : 0 ≤ ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by
      unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl])))
      (by positivity)
  have h8 : (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
        (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new)) ≤
      (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new)) +
      8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    nlinarith only [hP_sum_le, hP_nonneg, hε0]
  linarith only [hcrt_step, h8, hPQ_diff, hQ_le_bad, hε0]

/-- **THE 1-EPOCH `badProb` CONTRACTION THEOREM (`badProb_one_epoch_contraction`):**
    For EVERY `A : ℕ`, there exists `C_step > 0` such that for every `Z ≥ 2^100000`, every `m₀` with
    `m₀^2 ≤ Nat.floor (log2 Z)`, and every non-negative probability density `f` on `ZMod (3^m₀)`:
    Setting `k := Nat.floor ((9 / 20 : ℝ) * log2 Z)`, `G_k := {S ∈ range (3*k+1) | 195*k ≤ 100*S ≤ 205*k}`,
    `Z_S := (3^k / 2^S) * Z`, `m'_S := Nat.floor (Real.sqrt (log2 Z_S))`, and
    `g_S := (sliceProb k S)⁻¹ * condExp3 _ (hSliceUnnorm k S)`, we have:
    - For every `S ∈ G_k`: `0.79 * log2 Z ≤ log2 Z_S ≤ 0.85 * log2 Z`, `m'_S^2 ≤ Nat.floor (log2 Z_S)`,
      `g_S ≥ 0`, `avg g_S = 1`, AND
    - `badProb g₀ Z m₀ f ≤ (∑ S ∈ G_k, sliceProb k S * badProb g₀ Z_S m'_S g_S) + C_step / (log2 Z)^A`! -/
theorem badProb_one_epoch_contraction
    (A : ℕ) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (g₀ : ℕ) (Z : ℝ), 0 < Z → (100000 : ℝ) ≤ log2 Z →
        ∀ (m₀ : ℕ), m₀ ^ 2 ≤ Nat.floor (log2 Z) →
        ∀ (f : ZMod (3 ^ m₀) → ℝ), (∀ y, 0 ≤ f y) →
          ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
          let k : ℕ := Nat.floor ((9 / 20 : ℝ) * log2 Z)
          let G_k : Finset ℕ := (Finset.range (3 * k + 1)).filter (fun S => 195 * k ≤ 100 * S ∧ 100 * S ≤ 205 * k)
          let Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
          let m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
          (∀ S ∈ G_k, (79 / 100 : ℝ) * log2 Z ≤ log2 (Z_S S) ∧ log2 (Z_S S) ≤ (85 / 100 : ℝ) * log2 Z ∧
            (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) ∧ m'_S S ≤ k) ∧
          badProb g₀ Z m₀ f ≤
            (∑ S ∈ G_k, sliceProb k S *
              (if h : m'_S S ≤ k then
                badProb g₀ (Z_S S) (m'_S S) (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
              else 0)) +
            C_step / (log2 Z) ^ A := by
  obtain ⟨C3, hC3, hT3⟩ := theorem_termB_coarsening_superpoly_decay (A + 2)
  obtain ⟨C4, hC4, hT4⟩ := theorem_termA_three_factor_superpoly_decay (A + 2)
  obtain ⟨ρ, hρ0, hρ1, hW⟩ := sliceProb_outside_linear_window
  obtain ⟨C_rho, hC_rho, hrho_pow⟩ := exp_decay_le_inv_pow hρ0 hρ1 A
  obtain ⟨C_exp2, hC_exp2, hexp2⟩ := two_rpow_neg_le_inv_pow (by norm_num : (0 : ℝ) < 1 / 20) (A + 2)
  set C_step : ℝ := 2 * 3 ^ A * C_rho + 3 ^ (A + 2) * (C3 + C4) + 100 * C_exp2
  have hC_step_pos : 0 < C_step := by positivity
  refine ⟨C_step, hC_step_pos, fun g₀ Z hZ_pos hL_ge m₀ hm₀ f hf0 hfavg => ?_⟩
  set L : ℝ := log2 Z
  have hL_pos : 0 < L := by linarith
  set k : ℕ := Nat.floor ((9 / 20 : ℝ) * L)
  have hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * L := Nat.floor_le (by positivity)
  have hk_gt : (9 / 20 : ℝ) * L - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((9 / 20 : ℝ) * L); linarith
  have hk_ge_L3 : L / 3 ≤ (k : ℝ) := by linarith
  have hk_ge_100 : 40000 ≤ k := by
    have : (40000 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  have hm₀_real : (m₀ : ℝ) ≤ Real.sqrt L := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ L := by
      have h2 : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ) := by exact_mod_cast hm₀
      exact h2.trans (Nat.floor_le hL_pos.le)
    calc (m₀ : ℝ) = Real.sqrt ((m₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt h1
  have hm₀_le_L : (m₀ : ℝ) ≤ (1 / 200 : ℝ) * L := by
    have hsq : ((1 / 200 : ℝ) * L) ^ 2 ≥ L := by nlinarith only [hL_ge]
    have h1 : Real.sqrt L ≤ (1 / 200 : ℝ) * L := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 200 : ℝ) * L)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hm₀_sq_le_4k : m₀ ^ 2 ≤ 4 * k := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ 4 * (k : ℝ) := by
      have h2 : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ) := by exact_mod_cast hm₀
      have h3 : (m₀ : ℝ) ^ 2 ≤ L := h2.trans (Nat.floor_le hL_pos.le)
      linarith
    exact_mod_cast h1
  set G_k : Finset ℕ := (Finset.range (3 * k + 1)).filter (fun S => 195 * k ≤ 100 * S ∧ 100 * S ≤ 205 * k)
  set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
  set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
  -- Basic bounds on `3^m₀`, `oddIco Z`, `M_per Z m₀`
  have h3m0_le : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := by
    calc (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * (m₀ : ℝ)) := three_pow_le_rpow_two m₀
      _ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := pow_le_rpow_two_of_le (by linarith)
  have hZ_2L : (2 : ℝ) ^ L = Z := two_rpow_log2 hZ_pos
  have h3m0_div_Z : (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(99 / 100 : ℝ) * L) := by
    rw [div_le_iff₀ hZ_pos, ← hZ_2L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := h3m0_le
      _ = (2 : ℝ) ^ (-(99 / 100 : ℝ) * L + L) := by congr 1; ring
  have h2_005_gt : (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := by
    have h1 : (10 : ℝ) ≤ (1 / 20 : ℝ) * L := by linarith
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
      _ ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := pow_le_rpow_two_of_le h1
  have hZ_ge_1000 : (1000 : ℝ) ≤ Z := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := h2_005_gt
      _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith)
      _ = Z := hZ_2L
  have hodd_Z := oddIco_card_bounds (by linarith : (2 : ℝ) ≤ Z)
  have hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) := by
    have hrem : (oddIco Z).card < M_per Z m₀ * 3 ^ m₀ + 3 ^ m₀ := by
      unfold M_per
      have h := Nat.div_add_mod (oddIco Z).card (3 ^ m₀)
      have hm := Nat.mod_lt (oddIco Z).card (by positivity : 0 < 3 ^ m₀)
      rw [mul_comm] at h; omega
    have hrem_r : ((oddIco Z).card : ℝ) ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) + (3 : ℝ) ^ m₀ := by
      have : ((oddIco Z).card : ℝ) < ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) + (3 : ℝ) ^ m₀ := by
        exact_mod_cast hrem
      linarith
    have h3m0_small : (3 : ℝ) ^ m₀ ≤ Z / 8 := by
      calc (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := h3m0_le
        _ ≤ Z / 8 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← hZ_2L]
            calc (2 : ℝ) ^ ((1 / 100 : ℝ) * L) * 8 = (2 : ℝ) ^ ((1 / 100 : ℝ) * L) * (2 : ℝ) ^ (3 : ℝ) := by norm_num
              _ = (2 : ℝ) ^ ((1 / 100 : ℝ) * L + 3) := (Real.rpow_add (by norm_num) _ _).symm
              _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith)
    linarith [hodd_Z.1]
  have hMper_pos : 1 ≤ M_per Z m₀ := by
    by_contra h0
    have hM0 : M_per Z m₀ = 0 := by omega
    rw [hM0, zero_mul, Nat.cast_zero] at hMper_lo
    linarith
  have hMper_hi : ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) ≤ Z / 2 + 2 := by
    have hle : ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) ≤ ((oddIco Z).card : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (oddIco Z).card (3 ^ m₀)
    linarith [hodd_Z.2]
  -- Step 1: Verify parameter bounds for EVERY `S ∈ G_k`!
  have hG_params : ∀ S ∈ G_k,
      (79 / 100 : ℝ) * L ≤ log2 (Z_S S) ∧ log2 (Z_S S) ≤ (85 / 100 : ℝ) * L ∧
      (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) ∧ m'_S S ≤ k ∧
      1 ≤ m'_S S ∧ k ≤ 4 * (m'_S S) ^ 2 ∧ S ≤ 3 * k ∧ k ≤ S ∧
      (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ∧
      (3 : ℝ) ^ (k + m₀) / Z_S S ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    intro S hS
    simp only [G_k, Finset.mem_filter, Finset.mem_range] at hS
    obtain ⟨hS_lt, hS_lo, hS_hi⟩ := hS
    have hSk : S ≤ 3 * k := by omega
    have hkS : k ≤ S := by omega
    have hS_lo_r : (39 / 20 : ℝ) * (k : ℝ) ≤ (S : ℝ) := by
      have : (195 : ℝ) * (k : ℝ) ≤ 100 * (S : ℝ) := by exact_mod_cast hS_lo
      linarith
    have hS_hi_r : (S : ℝ) ≤ (41 / 20 : ℝ) * (k : ℝ) := by
      have : 100 * (S : ℝ) ≤ (205 : ℝ) * (k : ℝ) := by exact_mod_cast hS_hi
      linarith
    have hZS_pos : 0 < Z_S S := by dsimp only [Z_S]; positivity
    have hlogZS : log2 (Z_S S) = (k : ℝ) * log2 3 - (S : ℝ) + L := by
      dsimp only [Z_S]
      rw [log2_mul (by positivity) hZ_pos, log2_div (by positivity) (by positivity),
          log2_pow, log2_two_pow]
    have h3b := log2_three_bounds
    have hL'_lo : (79 / 100 : ℝ) * L ≤ log2 (Z_S S) := by
      have h1 : (19 / 12 : ℝ) * (k : ℝ) ≤ (k : ℝ) * log2 3 := by
        rw [mul_comm (19 / 12 : ℝ)]; exact mul_le_mul_of_nonneg_left h3b.1.le (Nat.cast_nonneg k)
      linarith
    have hL'_hi : log2 (Z_S S) ≤ (85 / 100 : ℝ) * L := by
      have h1 : (k : ℝ) * log2 3 ≤ (8 / 5 : ℝ) * (k : ℝ) := by
        rw [mul_comm (8 / 5 : ℝ)]; exact mul_le_mul_of_nonneg_left h3b.2.le (Nat.cast_nonneg k)
      linarith
    have hL'_pos : 0 < log2 (Z_S S) := by linarith
    have hm'_sq_le : (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) := by
      have h1 : ((m'_S S : ℝ)) ≤ Real.sqrt (log2 (Z_S S)) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : ((m'_S S : ℝ)) ^ 2 ≤ log2 (Z_S S) := by
        calc ((m'_S S : ℝ)) ^ 2 ≤ (Real.sqrt (log2 (Z_S S))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = log2 (Z_S S) := Real.sq_sqrt hL'_pos.le
      have h3 : (m'_S S : ℕ) ^ 2 ≤ Nat.floor (log2 (Z_S S)) :=
        Nat.le_floor (by exact_mod_cast h2)
      exact h3
    have hm'_ge_100 : 100 ≤ m'_S S := by
      have h1 : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact Nat.le_floor h1
    have hm'_le_k : m'_S S ≤ k := by
      have h1 : (m'_S S : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (log2 (Z_S S)) ≤ (k : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hL'_hi, hk_ge_L3, hL_ge])
      exact_mod_cast h1.trans h2
    have hk_le_4m'2 : k ≤ 4 * (m'_S S) ^ 2 := by
      have h1 : Real.sqrt (log2 (Z_S S)) - 1 < (m'_S S : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt (log2 (Z_S S))); linarith
      have hsq_ge : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : (m'_S S : ℝ) ≥ (1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S)) := by linarith
      have h3 : ((m'_S S : ℝ)) ^ 2 ≥ (1 / 4 : ℝ) * log2 (Z_S S) := by
        calc ((m'_S S : ℝ)) ^ 2 ≥ ((1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
          _ = (1 / 4 : ℝ) * (Real.sqrt (log2 (Z_S S))) ^ 2 := by ring
          _ = (1 / 4 : ℝ) * log2 (Z_S S) := by rw [Real.sq_sqrt hL'_pos.le]
      have h4 : (k : ℝ) ≤ 4 * ((m'_S S : ℝ)) ^ 2 := by linarith
      exact_mod_cast h4
    have h2S3m0 : (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hZ_pos, ← hZ_2L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (2 : ℝ) ^ S * (3 : ℝ) ^ m₀
          ≤ (2 : ℝ) ^ (S : ℝ) * (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := by
            rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left h3m0_le (by positivity)
        _ = (2 : ℝ) ^ ((S : ℝ) + (1 / 100 : ℝ) * L) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) := pow_le_rpow_two_of_le (by linarith)
    have h3km0 : (3 : ℝ) ^ (k + m₀) / Z_S S ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hZS_pos, ← two_rpow_log2 hZS_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (3 : ℝ) ^ (k + m₀) = (3 : ℝ) ^ k * (3 : ℝ) ^ m₀ := pow_add 3 k m₀
        _ ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 100 : ℝ) * L) :=
            mul_le_mul (three_pow_le_rpow_two k) h3m0_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((8 / 5 : ℝ) * (k : ℝ) + (1 / 100 : ℝ) * L) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + log2 (Z_S S)) := pow_le_rpow_two_of_le (by linarith)
    exact ⟨hL'_lo, hL'_hi, hm'_sq_le, hm'_le_k, by omega, hk_le_4m'2, hSk, hkS, h2S3m0, h3km0⟩
  refine ⟨fun S hS => let p := hG_params S hS; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩, ?_⟩
  -- Step 2: Partition `badProb g₀ Z m₀ f` by `wordSum0 (syrWord k n) ∈ G_k` vs `∉ G_k`!
  have hpart_bad : badProb g₀ Z m₀ f =
      (∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_bad g₀ n then modelWeight Z m₀ f n else 0) +
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
        if B_bad g₀ n then modelWeight Z m₀ f n else 0) := by
    unfold badProb
    rw [← Finset.sum_filter_add_sum_filter_not (modelDomain Z m₀) (fun n => wordSum0 (syrWord k n) ∈ G_k)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => wordSum0 (syrWord k n))
      (fun n hn => (Finset.mem_filter.mp hn).2)]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1; ext n
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hS⟩, h3⟩⟩
  -- Step 3: Bound the `∉ G_k` tail using `card_word_total_ge` + `hWindow`!
  have hnotG_le : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
        if B_bad g₀ n then modelWeight Z m₀ f n else 0) ≤
      2 * ρ ^ k + ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by
    have hdrop : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
          if B_bad g₀ n then modelWeight Z m₀ f n else 0) ≤
        ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k), modelWeight Z m₀ f n :=
      Finset.sum_le_sum fun n _ => by
        split_ifs
        · exact le_rfl
        · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
    have hcomp : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k), modelWeight Z m₀ f n =
        1 - ∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
      have htot := sum_modelWeight_eq_one hMper_pos hfavg
      have hsp := Finset.sum_filter_add_sum_filter_not (modelDomain Z m₀)
        (fun n => wordSum0 (syrWord k n) ∈ G_k) (modelWeight Z m₀ f)
      have hfib : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∈ G_k), modelWeight Z m₀ f n =
          ∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => wordSum0 (syrWord k n))
          (fun n hn => (Finset.mem_filter.mp hn).2)]
        refine Finset.sum_congr rfl fun S hS => ?_
        congr 1; ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hS⟩, h3⟩⟩
      linarith
    have hS_ge : ∀ S ∈ G_k,
        sliceProb k S - 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤
        ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
      intro S hS
      have hfib_w : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n =
          ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
            (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
              (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := syrWord k) (t := sliceFinset k S)
          (fun n hn => mem_sliceFinset_iff.mpr (Finset.mem_filter.mp hn).2)]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ m₀))) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hflt : (((modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S)).filter (fun n => syrWord k n = w)).filter
              (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y) =
            (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y) := by
          ext n; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ => ⟨h1, h3, h4⟩,
            fun ⟨h1, h3, h4⟩ => ⟨⟨⟨h1, by rw [h3, mem_sliceFinset_iff.mp hw]⟩, h3⟩, h4⟩⟩
        rw [hflt]
        have hconst : ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y),
              modelWeight Z m₀ f n =
            ∑ _n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y),
              (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun n hn => by unfold modelWeight; rw [(Finset.mem_filter.mp hn).2.2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hfib_w]
      have hsum_f : ∑ y : ZMod (3 ^ m₀), f y = (3 : ℝ) ^ m₀ := by
        have := congrArg (fun t => (3 : ℝ) ^ m₀ * t) hfavg
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at this
      have hM_pos_r : (0 : ℝ) < (M_per Z m₀ : ℝ) := by exact_mod_cast (by omega : 0 < M_per Z m₀)
      have hlow_w : ∀ w ∈ sliceFinset k S,
          ((2 : ℝ) ^ S)⁻¹ - (M_per Z m₀ : ℝ)⁻¹ ≤
          ∑ y : ZMod (3 ^ m₀),
            (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
              (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) := by
        intro w hw
        have hdiv_ge : (M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1 ≤ ((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) := by
          have h1 : M_per Z m₀ < (M_per Z m₀ / 2 ^ S + 1) * 2 ^ S := by
            have hda := Nat.div_add_mod (M_per Z m₀) (2 ^ S)
            have hml := Nat.mod_lt (M_per Z m₀) (by positivity : 0 < 2 ^ S)
            rw [add_mul, one_mul, mul_comm (M_per Z m₀ / 2 ^ S)]
            omega
          have h2 : (M_per Z m₀ : ℝ) ≤ (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by
            have : (M_per Z m₀ : ℝ) < (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by
              exact_mod_cast h1
            linarith
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          linarith
        have hle_sum : ∑ y : ZMod (3 ^ m₀),
              ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1) * (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) ≤
            ∑ y : ZMod (3 ^ m₀),
              (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
                (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (div_nonneg (hf0 y) (Nat.cast_nonneg _))
          exact hdiv_ge.trans (by exact_mod_cast card_word_total_ge Z hw y)
        refine le_trans ?_ hle_sum
        rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f]; push_cast
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ m₀ := by positivity
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
        field_simp [hM_pos_r.ne', h3pos.ne', h2pos.ne']
        rfl
      have hsum_w := Finset.sum_le_sum hlow_w
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_w
      have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
        have h1 : sliceProb k S ≤ 1 := by
          have := sum_sliceProb_le_one k {S}; simpa using this
        unfold sliceProb at h1
        rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
        exact h1
      have hMinv : (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (3 : ℝ) ^ m₀ / Z := by
        rw [inv_le_iff_one_le_mul₀ hM_pos_r]
        have h1 : Z ≤ 4 * ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀) := by
          push_cast at hMper_lo; linarith only [hMper_lo]
        rw [div_mul_eq_mul_div, le_div_iff₀ hZ_pos]
        linarith only [h1]
      have herr : ((sliceFinset k S).card : ℝ) * (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by
        calc ((sliceFinset k S).card : ℝ) * (M_per Z m₀ : ℝ)⁻¹
            ≤ (2 : ℝ) ^ S * (4 * (3 : ℝ) ^ m₀ / Z) :=
              mul_le_mul hcard_le hMinv (by positivity) (by positivity)
          _ = 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by ring
      have hsp_eq : sliceProb k S = ((sliceFinset k S).card : ℝ) * ((2 : ℝ) ^ S)⁻¹ := by
        unfold sliceProb; rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_w
      linarith only [hsum_w, herr, hsp_eq]
    have hsum_G := Finset.sum_le_sum hS_ge
    rw [Finset.sum_sub_distrib] at hsum_G
    have hw := hW k
    linarith
  -- Step 4: Bound each `S ∈ G_k` term via CRT + Theorems 3 & 4 (`one_epoch_single_S_le`)!
  have hS_upper : ∀ S ∈ G_k,
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_bad g₀ n then modelWeight Z m₀ f n else 0) ≤
      sliceProb k S *
        (if h : m'_S S ≤ k then
          badProb g₀ (Z_S S) (m'_S S) (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
        else 0) +
      ((C3 + C4) / (k : ℝ) ^ (A + 2) + 28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
    intro S hS
    obtain ⟨hL'_lo, _, _, hm'_le_k, hm'_1, hk_4m'2, hSk, hkS, h2S3m0, h3km0⟩ := hG_params S hS
    rw [dite_eq_left hm'_le_k]
    have hMix : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) +
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k x)) ≤
        (C3 + C4) / (k : ℝ) ^ (A + 2) := by
      have h3 := hT3 k (m'_S S) S hm'_le_k hm'_1 hk_4m'2 hSk
      have h4 := hT4 k m₀ S hk1 hm₀_sq_le_4k hSk f hf0 hfavg
      rw [add_div]; linarith only [h3, h4]
    exact one_epoch_single_S_le hZ_pos hL_ge hk1 hkS hm'_le_k h3m0_div_Z h2S3m0 hL'_lo h3km0 hf0 hfavg hMper_lo hMix
  -- Step 5: Sum `hS_upper` over `S ∈ G_k` and combine with `hnotG_le`!
  have hsum_G_upper := Finset.sum_le_sum hS_upper
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_G_upper
  have hGk_card : (G_k.card : ℝ) ≤ 2 * L := by
    have h1 : G_k.card ≤ 3 * k + 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
    have h2 : (G_k.card : ℝ) ≤ 3 * (k : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have htail_sum : ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) ≤ 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    calc ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z)
        ≤ ∑ _S ∈ G_k, (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have h2 := (hG_params S hS).2.2.2.2.2.2.2.2.1
          linarith [show 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z = 4 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) by ring]
      _ = (G_k.card : ℝ) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) :=
          mul_le_mul_of_nonneg_right hGk_card (by positivity)
      _ = 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by ring
  -- Bound each of the 3 error terms by its share of `C_step / L ^ A`!
  have herr1 : 2 * ρ ^ k ≤ 2 * 3 ^ A * C_rho / L ^ A := by
    have h1 := hrho_pow k hk1
    have h2 : (k : ℝ) ^ A ≥ (L / 3) ^ A := pow_le_pow_left₀ (by positivity) hk_ge_L3 A
    calc 2 * ρ ^ k ≤ 2 * (C_rho / (k : ℝ) ^ A) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (C_rho / (L / 3) ^ A) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC_rho.le (by positivity) h2) (by norm_num)
      _ = 2 * 3 ^ A * C_rho / L ^ A := by rw [div_pow]; field_simp [hL_pos.ne']
  have herr2 : (G_k.card : ℝ) * ((C3 + C4) / (k : ℝ) ^ (A + 2)) ≤ 3 ^ (A + 2) * (C3 + C4) / L ^ A := by
    have h2 : (k : ℝ) ^ (A + 2) ≥ (L / 3) ^ (A + 2) := pow_le_pow_left₀ (by positivity) hk_ge_L3 (A + 2)
    have h2L_le : 2 * L ≤ L ^ 2 := by nlinarith only [hL_ge]
    calc (G_k.card : ℝ) * ((C3 + C4) / (k : ℝ) ^ (A + 2))
        ≤ (2 * L) * ((C3 + C4) / (L / 3) ^ (A + 2)) :=
          mul_le_mul hGk_card (div_le_div_of_nonneg_left (by positivity) (by positivity) h2) (by positivity) (by positivity)
      _ ≤ L ^ 2 * ((C3 + C4) / (L / 3) ^ (A + 2)) :=
          mul_le_mul_of_nonneg_right h2L_le (by positivity)
      _ = 3 ^ (A + 2) * (C3 + C4) / L ^ A := by
          rw [div_pow, pow_add L A 2]; field_simp [hL_pos.ne']
  have herr3 : (G_k.card : ℝ) * (28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤
      100 * C_exp2 / L ^ A := by
    have h1 := hexp2 L (by linarith)
    have h2L_le : 64 * L ≤ 100 * L ^ 2 := by nlinarith only [hL_ge]
    calc (G_k.card : ℝ) * (28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)
        ≤ (2 * L) * (28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) :=
          add_le_add (mul_le_mul_of_nonneg_right hGk_card (by positivity)) le_rfl
      _ = 64 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by ring
      _ ≤ (100 * L ^ 2) * (C_exp2 / L ^ (A + 2)) :=
          mul_le_mul h2L_le h1 (by positivity) (by positivity)
      _ = 100 * C_exp2 / L ^ A := by rw [pow_add L A 2]; field_simp [hL_pos.ne']
  have hsum_err :
      (G_k.card : ℝ) * ((C3 + C4) / (k : ℝ) ^ (A + 2) + 28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) +
      (2 * ρ ^ k + ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z)) ≤
      C_step / L ^ A := by
    dsimp only [C_step]
    rw [mul_add, add_div (2 * 3 ^ A * C_rho + 3 ^ (A + 2) * (C3 + C4)), add_div (2 * 3 ^ A * C_rho)]
    linarith only [herr1, herr2, herr3, htail_sum]
  linarith only [hpart_bad, hnotG_le, hsum_G_upper, hsum_err]

/-- Bucket index `bucketIdx g₀ Z`: `0` when `Z ≤ g₀ / 2`, else `⌊log(log2 Z / log2 (g₀/2)) / log(20/17)⌋ + 1`. -/
noncomputable def bucketIdx (g₀ : ℕ) (Z : ℝ) : ℕ :=
  if Z ≤ (g₀ : ℝ) / 2 then 0
  else Nat.floor (Real.log (log2 Z / log2 ((g₀ : ℝ) / 2)) / Real.log (20 / 17 : ℝ)) + 1

/-- Geometric sum helper: `∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j ≤ 20 / 3`. -/
private lemma geom_sum_17_20_le (r : ℕ) :
    ∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j ≤ 20 / 3 := by
  have h := geom_sum_eq (show (17 / 20 : ℝ) ≠ 1 by norm_num) r
  rw [h]
  have hdiv : ((17 / 20 : ℝ) ^ r - 1) / (17 / 20 - 1) = (20 / 3 : ℝ) * (1 - (17 / 20 : ℝ) ^ r) := by ring
  rw [hdiv]
  have h0 : 0 ≤ (17 / 20 : ℝ) ^ r := by positivity
  linarith

/-- **BUCKET-INDEX INDUCTION (`badProb_bucket_induction`):**
    For `A ≥ 1` and `(g₀ : ℝ) / 2 ≥ 2^100000`:
    `badProb g₀ Z m₀ f ≤ C_step * (log2 (g₀/2))^(-A) * ∑ j ∈ Finset.range r, (17 / 20)^j`
    whenever `bucketIdx g₀ Z ≤ r`! -/
theorem badProb_bucket_induction
    {A : ℕ} (hA1 : 1 ≤ A) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (g₀ : ℕ), 2 ≤ g₀ → (100000 : ℝ) ≤ log2 ((g₀ : ℝ) / 2) →
        ∀ (r : ℕ) (Z : ℝ), bucketIdx g₀ Z ≤ r →
          ∀ (m₀ : ℕ), m₀ ^ 2 ≤ Nat.floor (log2 Z) →
          ∀ (f : ZMod (3 ^ m₀) → ℝ), (∀ y, 0 ≤ f y) →
            ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
            badProb g₀ Z m₀ f ≤
              (C_step / (log2 ((g₀ : ℝ) / 2)) ^ A) * ∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j := by
  obtain ⟨C_step, hC_step, h1ep⟩ := badProb_one_epoch_contraction A
  refine ⟨C_step, hC_step, fun g₀ hg₀_ge2 hL0_ge r => ?_⟩
  set L0 : ℝ := log2 ((g₀ : ℝ) / 2)
  have hg₀_pos : 0 < (g₀ : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_ge2
    linarith
  have hL0_pos : 0 < L0 := by linarith
  have hlog2017_pos : 0 < Real.log (20 / 17 : ℝ) := Real.log_pos (by norm_num)
  induction r with
  | zero =>
    intro Z hZ0 m₀ _ f _ _
    have hle : Z ≤ (g₀ : ℝ) / 2 := by
      by_contra hgt
      unfold bucketIdx at hZ0
      rw [ite_eq_right hgt] at hZ0
      omega
    rw [badProb_eq_zero_of_le_half hle, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ r ih =>
    intro Z hZr m₀ hm₀ f hf0 hfavg
    by_cases hle_r : bucketIdx g₀ Z ≤ r
    · calc badProb g₀ Z m₀ f
          ≤ (C_step / L0 ^ A) * ∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j := ih Z hle_r m₀ hm₀ f hf0 hfavg
        _ ≤ (C_step / L0 ^ A) * ∑ j ∈ Finset.range (r + 1), (17 / 20 : ℝ) ^ j := by
            rw [Finset.sum_range_succ]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have hEq : bucketIdx g₀ Z = r + 1 := by omega
      have hZ_gt : ¬ Z ≤ (g₀ : ℝ) / 2 := by
        intro hle; unfold bucketIdx at hEq; rw [ite_eq_left hle] at hEq; omega
      push Not at hZ_gt
      have hZ_pos : 0 < Z := lt_trans hg₀_pos hZ_gt
      have hLZ_gt : L0 < log2 Z := by
        unfold L0 log2
        exact div_lt_div_of_pos_right (Real.log_lt_log hg₀_pos hZ_gt) (Real.log_pos (by norm_num))
      have hLZ_ge_min : (100000 : ℝ) ≤ log2 Z := by linarith
      have hLZ_pos : 0 < log2 Z := by linarith
      have hfl_eq : Nat.floor (Real.log (log2 Z / L0) / Real.log (20 / 17 : ℝ)) = r := by
        unfold bucketIdx at hEq; rw [ite_eq_right (not_le.mpr hZ_gt)] at hEq
        dsimp only [L0]; omega
      have hr_le_log : (r : ℝ) ≤ Real.log (log2 Z / L0) / Real.log (20 / 17 : ℝ) := by
        rw [← hfl_eq]
        exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hLZ_gt.le)) hlog2017_pos.le)
      have hLZ_lower : (20 / 17 : ℝ) ^ r * L0 ≤ log2 Z := by
        have h1 : (r : ℝ) * Real.log (20 / 17 : ℝ) ≤ Real.log (log2 Z / L0) :=
          (le_div_iff₀ hlog2017_pos).mp hr_le_log
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (div_pos hLZ_pos hL0_pos), ← Real.log_pow, Real.exp_log (by positivity)] at h2
        exact (le_div_iff₀ hL0_pos).mp h2
      have hstep_bd : C_step / (log2 Z) ^ A ≤ (C_step / L0 ^ A) * (17 / 20 : ℝ) ^ r := by
        have hpow_ge : ((20 / 17 : ℝ) ^ r * L0) ^ A ≤ (log2 Z) ^ A :=
          pow_le_pow_left₀ (by positivity) hLZ_lower A
        have h1720_pow : ((17 / 20 : ℝ) ^ r) ^ A ≤ (17 / 20 : ℝ) ^ r := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right r (by omega))
        calc C_step / (log2 Z) ^ A
            ≤ C_step / ((20 / 17 : ℝ) ^ r * L0) ^ A :=
              div_le_div_of_nonneg_left hC_step.le (by positivity) hpow_ge
          _ = (C_step / L0 ^ A) * ((17 / 20 : ℝ) ^ r) ^ A := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              have hinv : ((20 / 17 : ℝ) ^ (r * A))⁻¹ = (17 / 20 : ℝ) ^ (r * A) := by
                rw [← inv_pow]; norm_num
              rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv (C_step / L0 ^ A), hinv]
          _ ≤ (C_step / L0 ^ A) * (17 / 20 : ℝ) ^ r :=
              mul_le_mul_of_nonneg_left h1720_pow (by positivity)
      -- Apply the 1-epoch contraction theorem!
      obtain ⟨hGp, h1ep_ineq⟩ := h1ep g₀ Z hZ_pos hLZ_ge_min m₀ hm₀ f hf0 hfavg
      set k : ℕ := Nat.floor ((9 / 20 : ℝ) * log2 Z)
      set G_k : Finset ℕ := (Finset.range (3 * k + 1)).filter (fun S => 195 * k ≤ 100 * S ∧ 100 * S ≤ 205 * k)
      set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
      set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
      have hk1 : 1 ≤ k := by
        have : (1 : ℝ) ≤ (9 / 20 : ℝ) * log2 Z := by linarith
        exact Nat.le_floor this
      have hS_ih : ∀ S ∈ G_k,
          sliceProb k S *
            (if h : m'_S S ≤ k then
              badProb g₀ (Z_S S) (m'_S S) (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
            else 0) ≤
          sliceProb k S * ((C_step / L0 ^ A) * ∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j) := by
        intro S hS
        obtain ⟨hL'_lo, hL'_hi, hm'_sq, hm'_le_k⟩ := hGp S hS
        rw [dite_eq_left hm'_le_k]
        refine mul_le_mul_of_nonneg_left ?_ (sliceProb_nonneg_w260 k S)
        have hS_ge_k : k ≤ S := by
          simp only [G_k, Finset.mem_filter] at hS; omega
        have hsp_pos : 0 < sliceProb k S := sliceProb_pos_of_le hk1 hS_ge_k
        have hg_nn : ∀ z, 0 ≤ (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z := fun z =>
          mul_nonneg (inv_nonneg.mpr hsp_pos.le) (condExp3_nonneg hm'_le_k (hSliceUnnorm_nonneg k S) z)
        have hg_avg : ((3 : ℝ) ^ m'_S S)⁻¹ *
            ∑ z : ZMod (3 ^ m'_S S), (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z = 1 := by
          rw [← Finset.mul_sum, mul_left_comm, avg_condExp3 hm'_le_k (hSliceUnnorm k S), avg_hSliceUnnorm]
          exact inv_mul_cancel₀ hsp_pos.ne'
        -- Show `bucketIdx g₀ (Z_S S) ≤ r`!
        have hbuck' : bucketIdx g₀ (Z_S S) ≤ r := by
          unfold bucketIdx
          split_ifs with hle'
          · exact Nat.zero_le r
          · push Not at hle'
            have hL'_gt : L0 < log2 (Z_S S) := by
              unfold L0 log2
              exact div_lt_div_of_pos_right (Real.log_lt_log hg₀_pos hle') (Real.log_pos (by norm_num))
            have hL'_pos : 0 < log2 (Z_S S) := by linarith
            have hlog_dec : Real.log (log2 (Z_S S) / L0) / Real.log (20 / 17 : ℝ) + 1 ≤
                Real.log (log2 Z / L0) / Real.log (20 / 17 : ℝ) := by
              have h1 : log2 (Z_S S) / L0 ≤ (17 / 20 : ℝ) * (log2 Z / L0) := by
                have := div_le_div_of_nonneg_right hL'_hi hL0_pos.le
                linarith [show (85 / 100 : ℝ) * log2 Z / L0 = (17 / 20 : ℝ) * (log2 Z / L0) by ring]
              have h2 := Real.log_le_log (div_pos hL'_pos hL0_pos) h1
              rw [Real.log_mul (by norm_num) (div_pos hLZ_pos hL0_pos).ne'] at h2
              have hinv : Real.log (17 / 20 : ℝ) = -Real.log (20 / 17 : ℝ) := by
                rw [← Real.log_inv]; norm_num
              rw [hinv] at h2
              have h3 : Real.log (log2 (Z_S S) / L0) / Real.log (20 / 17 : ℝ) ≤
                  (Real.log (log2 Z / L0) - Real.log (20 / 17 : ℝ)) / Real.log (20 / 17 : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hlog2017_pos.le
              rw [sub_div, div_self hlog2017_pos.ne'] at h3
              linarith
            have hlt_r1 : Real.log (log2 (Z_S S) / L0) / Real.log (20 / 17 : ℝ) + 1 < (r : ℝ) + 1 := by
              have hfl_lt := Nat.lt_floor_add_one (Real.log (log2 Z / L0) / Real.log (20 / 17 : ℝ))
              rw [hfl_eq] at hfl_lt
              linarith
            have hfl_lt_r : Nat.floor (Real.log (log2 (Z_S S) / L0) / Real.log (20 / 17 : ℝ)) < r := by
              have : (Nat.floor (Real.log (log2 (Z_S S) / L0) / Real.log (20 / 17 : ℝ)) : ℝ) < (r : ℝ) := by
                have hle_f := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hL'_gt.le)) hlog2017_pos.le)
                linarith
              exact_mod_cast this
            dsimp only [L0] at hfl_lt_r
            omega
        exact ih (Z_S S) hbuck' (m'_S S) hm'_sq _ hg_nn hg_avg
      have hsum_sp_le1 : ∑ S ∈ G_k, sliceProb k S ≤ 1 := sum_sliceProb_le_one k G_k
      calc badProb g₀ Z m₀ f
          ≤ (∑ S ∈ G_k, sliceProb k S *
              (if h : m'_S S ≤ k then
                badProb g₀ (Z_S S) (m'_S S) (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
              else 0)) + C_step / (log2 Z) ^ A := h1ep_ineq
        _ ≤ (∑ S ∈ G_k, sliceProb k S * ((C_step / L0 ^ A) * ∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j)) +
              (C_step / L0 ^ A) * (17 / 20 : ℝ) ^ r := add_le_add (Finset.sum_le_sum hS_ih) hstep_bd
        _ = (∑ S ∈ G_k, sliceProb k S) * ((C_step / L0 ^ A) * ∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j) +
              (C_step / L0 ^ A) * (17 / 20 : ℝ) ^ r := by rw [← Finset.sum_mul]
        _ ≤ 1 * ((C_step / L0 ^ A) * ∑ j ∈ Finset.range r, (17 / 20 : ℝ) ^ j) +
              (C_step / L0 ^ A) * (17 / 20 : ℝ) ^ r :=
            add_le_add (mul_le_mul_of_nonneg_right hsum_sp_le1 (by positivity)) le_rfl
        _ = (C_step / L0 ^ A) * ∑ j ∈ Finset.range (r + 1), (17 / 20 : ℝ) ^ j := by
            rw [one_mul, Finset.sum_range_succ, mul_add]

/-- **Theorem 5 (`theorem_unconditional_tao_dyadic_superlog_bound`):**
    100% UNCONDITIONAL uniform super-logarithmic dyadic decay directly on frozen `Collatz.Statement` (`Collatz.iter`)! -/
theorem theorem_unconditional_tao_dyadic_superlog_bound
    (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g₀ : ℕ, 2 ≤ g₀ → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) /
        (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤
      C / (Real.log (g₀ : ℝ)) ^ A := by
  by_cases hA0 : A = 0
  · subst hA0
    refine ⟨1, by norm_num, fun g₀ _ X _ => ?_⟩
    simp only [pow_zero, div_one]
    have hsub : (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n) ⊆
        (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) :=
      fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    by_cases h0 : ((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card = 0
    · rw [h0, Nat.cast_zero, div_zero]; norm_num
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
      exact_mod_cast Finset.card_le_card hsub
  · have hA1 : 1 ≤ A := by omega
    obtain ⟨C_step, hC_step, hbuck⟩ := badProb_bucket_induction hA1
    set C_small : ℝ := ((100002 : ℝ) * Real.log 2) ^ A
    set C_big : ℝ := (20 / 3 : ℝ) * 2 ^ A * C_step
    set C : ℝ := max C_small C_big
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨C, hC_pos, fun g₀ hg₀ X hX => ?_⟩
    have hlogg_pos : 0 < Real.log (g₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g₀))
    by_cases hg_small : log2 ((g₀ : ℝ) / 2) < (100000 : ℝ)
    · -- Small `g₀`: LHS ≤ 1 ≤ C_small / (log g₀)^A!
      have hlhs_le1 : (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) /
          (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤ 1 := by
        have hsub : (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n) ⊆
            (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) :=
          fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
        by_cases h0 : ((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card = 0
        · rw [h0, Nat.cast_zero, div_zero]; norm_num
        · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
          exact_mod_cast Finset.card_le_card hsub
      have hlog_le : Real.log (g₀ : ℝ) ≤ (100002 : ℝ) * Real.log 2 := by
        have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1 : Real.log ((g₀ : ℝ) / 2) < (100000 : ℝ) * Real.log 2 := by
          unfold log2 at hg_small; exact (div_lt_iff₀ hl2_pos).mp hg_small
        rw [Real.log_div (by exact_mod_cast (by omega : g₀ ≠ 0) : (g₀ : ℝ) ≠ 0) (by norm_num)] at h1
        linarith
      have h1le : 1 ≤ C / (Real.log (g₀ : ℝ)) ^ A := by
        rw [le_div_iff₀ (pow_pos hlogg_pos A), one_mul]
        exact (pow_le_pow_left₀ hlogg_pos.le hlog_le A).trans (le_max_left _ _)
      exact hlhs_le1.trans h1le
    · push Not at hg_small
      -- Exact identification with `badProb g₀ (X : ℝ) 0 (fun _ => 1)`!
      have hodd_eq : oddIco (X : ℝ) = (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) := by
        unfold oddIco
        rw [Nat.ceil_natCast, show (2 : ℝ) * (X : ℝ) = ((2 * X : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
      have hdom_eq : modelDomain (X : ℝ) 0 = (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) := by
        rw [modelDomain_zero_eq_oddIco, hodd_eq]
      have hbad_eq : (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) /
            (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) =
          badProb g₀ (X : ℝ) 0 (fun _ => 1) := by
        unfold badProb modelWeight M_per
        rw [hdom_eq, hodd_eq]
        simp only [pow_zero, Nat.div_one, mul_one, one_div]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        have hflt_eq : (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n) =
            ((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).filter (fun n => B_bad g₀ n) := by
          ext n; simp only [Finset.mem_filter]; simp only [B_bad]; tauto
        rw [hflt_eq]
      rw [hbad_eq]
      have hf0 : ∀ y : ZMod (3 ^ 0), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) y := fun _ => by norm_num
      have hfavg : ((3 : ℝ) ^ 0)⁻¹ * ∑ y : ZMod (3 ^ 0), (1 : ℝ) = 1 := by
        simp [Finset.sum_const]
      have h1 := hbuck g₀ hg₀ hg_small (bucketIdx g₀ (X : ℝ)) (X : ℝ) le_rfl 0 (Nat.zero_le _) (fun _ => 1) hf0 hfavg
      have hgeom := geom_sum_17_20_le (bucketIdx g₀ (X : ℝ))
      -- Compare `log2 ((g₀ : ℝ) / 2)` to `(1 / 2) * Real.log (g₀ : ℝ)`!
      have hL0_ge : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ log2 ((g₀ : ℝ) / 2) := by
        have hg_pos : (0 : ℝ) < (g₀ : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀
          linarith
        have hg_ge4 : (4 : ℝ) ≤ (g₀ : ℝ) := by
          have h2 : (2 : ℝ) ≤ (g₀ : ℝ) / 2 := by
            rw [← two_rpow_log2 hg_pos]
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ (log2 ((g₀ : ℝ) / 2)) := pow_le_rpow_two_of_le (by linarith)
          linarith
        have hsq : Real.sqrt (g₀ : ℝ) ≤ (g₀ : ℝ) / 2 := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
        have hlog_half : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := by
          have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsq
          rw [Real.log_sqrt (by linarith)] at h
          linarith
        have hl2_lt1 : Real.log 2 < 1 := by
          have h := Real.log_two_lt_d9; linarith
        have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2
        calc (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := hlog_half
          _ = Real.log ((g₀ : ℝ) / 2) / 1 := (div_one _).symm
          _ ≤ Real.log ((g₀ : ℝ) / 2) / Real.log 2 :=
              div_le_div_of_nonneg_left (by linarith) hl2_pos hl2_lt1.le
      have hL0_pow : (C_step / (log2 ((g₀ : ℝ) / 2)) ^ A) ≤ (2 ^ A * C_step) / (Real.log (g₀ : ℝ)) ^ A := by
        have hpow_le : ((1 / 2 : ℝ) * Real.log (g₀ : ℝ)) ^ A ≤ (log2 ((g₀ : ℝ) / 2)) ^ A :=
          pow_le_pow_left₀ (by positivity) hL0_ge A
        calc C_step / (log2 ((g₀ : ℝ) / 2)) ^ A
            ≤ C_step / ((1 / 2 : ℝ) * Real.log (g₀ : ℝ)) ^ A :=
              div_le_div_of_nonneg_left hC_step.le (by positivity) hpow_le
          _ = (2 ^ A * C_step) / (Real.log (g₀ : ℝ)) ^ A := by
              rw [mul_pow, one_div_pow]; field_simp [hlogg_pos.ne']
      calc badProb g₀ (X : ℝ) 0 (fun _ => 1)
          ≤ (C_step / (log2 ((g₀ : ℝ) / 2)) ^ A) * ∑ j ∈ Finset.range (bucketIdx g₀ (X : ℝ)), (17 / 20 : ℝ) ^ j := h1
        _ ≤ ((2 ^ A * C_step) / (Real.log (g₀ : ℝ)) ^ A) * (20 / 3 : ℝ) :=
            mul_le_mul hL0_pow hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = C_big / (Real.log (g₀ : ℝ)) ^ A := by dsimp only [C_big]; ring
        _ ≤ C / (Real.log (g₀ : ℝ)) ^ A :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-!
# Section 6: Prefix Lift, Tao's Full Natural-Density-1 Conjecture (Theorem 6), & Corollaries
-/

private lemma collatz_iter_two_pow_mul_w260 (e m : ℕ) :
    Collatz.iter e (2 ^ e * m) = m := by
  induction e with
  | zero => simp [Collatz.iter]
  | succ e ih =>
    rw [pow_succ, mul_right_comm, Collatz.iter, Collatz.step]
    have hev : (2 ^ e * m * 2) % 2 = 0 := by omega
    rw [ite_eq_left hev]
    simpa [Nat.mul_div_cancel _ (by decide : 0 < 2)] using ih

/-- Dyadic-to-prefix density lift on `[1, Z]` (strong induction on `Z`). -/
private lemma dyadic_to_prefix_w260 (P : ℕ → Prop) [DecidablePred P] {δ : ℝ} (_hδ : 0 ≤ δ) :
    ∀ Z : ℕ,
      (∀ W : ℕ, 1 ≤ W → W ≤ Z →
        (((Finset.Ico W (2 * W)).filter P).card : ℝ) ≤ δ * (W : ℝ)) →
      (((Finset.Icc 1 Z).filter P).card : ℝ) ≤ 2 * δ * (Z : ℝ) := by
  intro Z
  induction Z using Nat.strongRecOn with
  | ind Z ih =>
    intro hdy
    by_cases hZ0 : Z = 0
    · subst hZ0; simp
    · have hZ1 : 1 ≤ Z := by omega
      set m : ℕ := Z / 2
      have hm_lt : m < Z := Nat.div_lt_self hZ1 (by decide)
      have hm1_le : m + 1 ≤ Z := by omega
      have hsub : (Finset.Icc 1 Z).filter P ⊆
          (Finset.Icc 1 m).filter P ∪ (Finset.Ico (m + 1) (2 * (m + 1))).filter P := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
        by_cases hnm : n ≤ m
        · exact Or.inl ⟨⟨hn.1.1, hnm⟩, hn.2⟩
        · exact Or.inr ⟨⟨by omega, by dsimp only [m]; omega⟩, hn.2⟩
      have hcard_real : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤
          (((Finset.Icc 1 m).filter P).card : ℝ) +
            (((Finset.Ico (m + 1) (2 * (m + 1))).filter P).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 := ih m hm_lt fun W hW1 hWm => hdy W hW1 (hWm.trans hm_lt.le)
      have h2 := hdy (m + 1) (by omega) hm1_le
      have h3m : (3 * (m : ℝ) + 1) ≤ 2 * (Z : ℝ) := by
        have hnat : 3 * m + 1 ≤ 2 * Z := by dsimp only [m]; omega
        exact_mod_cast hnat
      push_cast at h2
      nlinarith [_hδ]

/-- Even-and-odd lift on `[1, X]` for the threshold predicate `∀ t, g₀ < Collatz.iter t n`. -/
private lemma odd_prefix_to_all_w260 (g₀ : ℕ) {X : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hodd : ∀ Z : ℕ, 1 ≤ Z → Z ≤ X →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t m)).card : ℝ) ≤
        η * (Z : ℝ)) :
    (((Finset.Icc 1 X).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) ≤
      2 * η * (X : ℝ) := by
  classical
  let B : ℕ → Prop := fun n => ∀ t : ℕ, g₀ < Collatz.iter t n
  let fib (e : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m)).image (fun m => 2 ^ e * m)
  have hsub : (Finset.Icc 1 X).filter B ⊆ (Finset.range (Nat.log 2 X + 1)).biUnion fib := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hBn⟩ := hn
    have hn_ne : n ≠ 0 := by omega
    set e : ℕ := n.factorization 2
    have hdvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    set m : ℕ := n / 2 ^ e
    have hmul : 2 ^ e * m = n := Nat.mul_div_cancel' hdvd
    have hm_odd : m % 2 = 1 := by
      by_contra hne
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have h2e1 : 2 ^ (e + 1) ∣ n := by
        obtain ⟨k, hk⟩ := h2m
        exact ⟨k, by rw [← hmul, hk, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn_ne).mp h2e1
      omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
    have h2e_le : 2 ^ e ≤ X := by
      calc 2 ^ e = 2 ^ e * 1 := (mul_one _).symm
        _ ≤ 2 ^ e * m := Nat.mul_le_mul_left _ hm1
        _ = n := hmul
        _ ≤ X := hnX
    have he_lt : e < Nat.log 2 X + 1 := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h2e_le)
    have hm_le : m ≤ X / 2 ^ e := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos e), mul_comm, hmul]; exact hnX
    have hBm : B m := fun t => by
      have hiter : Collatz.iter t m = Collatz.iter (e + t) n := by
        rw [collatz_iter_add_w260, ← hmul, collatz_iter_two_pow_mul_w260]
      rw [hiter]; exact hBn (e + t)
    rw [Finset.mem_biUnion]
    exact ⟨e, Finset.mem_range.mpr he_lt,
      Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hm_odd, hBm⟩, hmul⟩⟩
  have hcard_le : (((Finset.Icc 1 X).filter B).card : ℝ) ≤
      ∑ e ∈ Finset.range (Nat.log 2 X + 1), ((fib e).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfib_le : ∀ e ∈ Finset.range (Nat.log 2 X + 1),
      ((fib e).card : ℝ) ≤ η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e := by
    intro e _
    have h1 : (fib e).card ≤ ((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m)).card :=
      Finset.card_image_le
    by_cases hZ0 : X / 2 ^ e = 0
    · have hemp : (Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m) = ∅ := by rw [hZ0]; simp
      have hcard0 : (fib e).card = 0 := Nat.eq_zero_of_le_zero (by rwa [hemp, Finset.card_empty] at h1)
      rw [hcard0]; simp; positivity
    · have hZ1 : 1 ≤ X / 2 ^ e := Nat.pos_of_ne_zero hZ0
      have h2 := hodd (X / 2 ^ e) hZ1 (Nat.div_le_self X (2 ^ e))
      have hdiv : ((X / 2 ^ e : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ e)
      have h1r : ((fib e).card : ℝ) ≤
          (((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m)).card : ℝ) := by exact_mod_cast h1
      calc ((fib e).card : ℝ)
          ≤ η * ((X / 2 ^ e : ℕ) : ℝ) := h1r.trans h2
        _ ≤ η * ((X : ℝ) / ((2 ^ e : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hdiv hη
        _ = η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e := by push_cast; rw [inv_pow, div_eq_mul_inv]; ring
  have hgeom : ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e ≤ 2 := by
    calc ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e
        ≤ ∑' e : ℕ, (2 : ℝ)⁻¹ ^ e :=
          Summable.sum_le_tsum _ (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
      _ = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)]
          norm_num
  calc (((Finset.Icc 1 X).filter B).card : ℝ)
      ≤ ∑ e ∈ Finset.range (Nat.log 2 X + 1), (η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e) :=
        hcard_le.trans (Finset.sum_le_sum hfib_le)
    _ = η * (X : ℝ) * ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e := (Finset.mul_sum _ _ _).symm
    _ ≤ η * (X : ℝ) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * η * (X : ℝ) := by ring

/-- **Corollary 5B (`corollary_unconditional_tao_prefix_superlog_bound`):**
    Uniform super-logarithmic prefix density bound on `Finset.Icc 1 N` for ALL `g₀ ≥ 2` and `N ≥ 1`! -/
theorem corollary_unconditional_tao_prefix_superlog_bound
    (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g₀ : ℕ, 2 ≤ g₀ → ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) / (N : ℝ) ≤
        C / (Real.log (g₀ : ℝ)) ^ A := by
  classical
  obtain ⟨C₀, hC₀, hdy0⟩ := theorem_unconditional_tao_dyadic_superlog_bound A
  refine ⟨4 * C₀, by positivity, fun g₀ hg₀ N hN => ?_⟩
  have hlogg_pos : 0 < Real.log (g₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g₀))
  set δ : ℝ := C₀ / (Real.log (g₀ : ℝ)) ^ A
  have hδ : 0 ≤ δ := by positivity
  have hodd_prefix : ∀ Z : ℕ, 1 ≤ Z → Z ≤ N →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t m)).card : ℝ) ≤
        (2 * δ) * (Z : ℝ) := by
    intro Z _ _
    refine dyadic_to_prefix_w260 (fun m => m % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t m) hδ Z fun W hW1 _ => ?_
    have hbd := hdy0 g₀ hg₀ W hW1
    have hcard_odd_le : (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card : ℝ) ≤ (W : ℝ) := by
      have h1 : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card ≤ (Finset.Ico W (2 * W)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Ico, show 2 * W - W = W by omega] at h1
      exact_mod_cast h1
    by_cases h0 : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card = 0
    · have hsub : (Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n) ⊆
          (Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1) :=
        fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
      have hnum0 : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n)).card = 0 :=
        Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_le_card hsub)
      rw [hnum0, Nat.cast_zero]; positivity
    · have hpos : (0 : ℝ) < (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      have hmul := (div_le_iff₀ hpos).mp hbd
      exact hmul.trans (mul_le_mul_of_nonneg_left hcard_odd_le hδ)
  have hall := odd_prefix_to_all_w260 g₀ (by positivity : 0 ≤ 2 * δ) hodd_prefix
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hNpos]
  calc (((Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ)
      ≤ 2 * (2 * δ) * (N : ℝ) := hall
    _ = 4 * C₀ / (Real.log (g₀ : ℝ)) ^ A * (N : ℝ) := by dsimp only [δ]; ring

/-- **Theorem 6 (`theorem_unconditional_tao_full_natural_density_one`):**
    **TAO'S FULL NATURAL-DENSITY-1 COLLATZ CONJECTURE — 100% UNCONDITIONAL DIRECTLY ON FROZEN `Collatz.Statement` (`Collatz.iter`)!**
    For EVERY function `f : ℕ → ℝ` with `lim_{n → ∞} f(n) = +∞`, the set of positive integers `n`
    whose Collatz orbit enters `[1, f(n)]` has natural density `1`! -/
theorem theorem_unconditional_tao_full_natural_density_one
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  obtain ⟨C, hC, hbd⟩ := corollary_unconditional_tao_prefix_superlog_bound 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set g₀ : ℕ := max 2 (Nat.ceil (Real.exp (2 * C / ε)) + 1)
  have hg₀_ge2 : 2 ≤ g₀ := le_max_left _ _
  have hlogg_gt : 2 * C / ε < Real.log (g₀ : ℝ) := by
    have h1 : Real.exp (2 * C / ε) < (g₀ : ℝ) := by
      have h2 : Real.exp (2 * C / ε) ≤ (Nat.ceil (Real.exp (2 * C / ε)) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (Real.exp (2 * C / ε)) + 1 : ℕ) : ℝ) ≤ (g₀ : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil (Real.exp (2 * C / ε)) + 1)
      push_cast at h3; linarith
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hC_div_lt : C / Real.log (g₀ : ℝ) < ε / 2 := by
    have hlog_pos : 0 < Real.log (g₀ : ℝ) := lt_trans (by positivity) hlogg_gt
    rw [div_lt_iff₀ hlog_pos]
    have hmul := (div_lt_iff₀ hε).mp hlogg_gt
    linarith
  have hev : ∀ᶠ n in Filter.atTop, (g₀ : ℝ) ≤ f n := hf.eventually (Filter.eventually_ge_atTop (g₀ : ℝ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  set N₁ : ℕ := max 1 (max N₀ (Nat.ceil (2 * (N₀ : ℝ) / ε) + 1))
  refine ⟨N₁, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt : 2 * (N₀ : ℝ) / ε < (N : ℝ) := by
    have h1 : 2 * (N₀ : ℝ) / ε ≤ (Nat.ceil (2 * (N₀ : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 * (N₀ : ℝ) / ε) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans ((le_max_right 1 _).trans hN)
    push_cast at h2; linarith
  have hN0_div_lt : (N₀ : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith
  set good := (Finset.Icc 1 N).filter (fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n)
  set bad := (Finset.Icc 1 N).filter (fun n => ¬ ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n)
  have hsum_card : good.card + bad.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (p := fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n)
    rwa [Nat.card_Icc, show N + 1 - 1 = N by omega] at h
  have hdist : dist ((good.card : ℝ) / (N : ℝ)) 1 = (bad.card : ℝ) / (N : ℝ) := by
    rw [Real.dist_eq]
    have heq : (good.card : ℝ) / (N : ℝ) - 1 = -((bad.card : ℝ) / (N : ℝ)) := by
      have hsr : (good.card : ℝ) + (bad.card : ℝ) = (N : ℝ) := by exact_mod_cast hsum_card
      field_simp [hNpos.ne']; linarith
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  rw [hdist]
  have hbad_sub : bad ⊆ Finset.range N₀ ∪ (Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n) := by
    intro n hn
    simp only [bad, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_range] at hn ⊢
    by_cases hlt : n < N₀
    · exact Or.inl hlt
    · push Not at hlt
      refine Or.inr ⟨hn.1, fun t => ?_⟩
      have hfn : (g₀ : ℝ) ≤ f n := hN₀ n hlt
      have hgt : f n < (Collatz.iter t n : ℝ) := by
        by_contra hle; push Not at hle; exact hn.2 ⟨t, hle⟩
      exact_mod_cast lt_of_le_of_lt hfn hgt
  have hbad_card : (bad.card : ℝ) ≤
      (N₀ : ℝ) + (((Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) := by
    have h1 := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    exact_mod_cast h1
  have hbd1 := hbd g₀ hg₀_ge2 N hN1
  rw [pow_one] at hbd1
  calc (bad.card : ℝ) / (N : ℝ)
      ≤ ((N₀ : ℝ) + (((Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hbad_card hNpos.le
    _ = (N₀ : ℝ) / (N : ℝ) +
          (((Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) / (N : ℝ) :=
        add_div _ _ _
    _ ≤ (N₀ : ℝ) / (N : ℝ) + C / Real.log (g₀ : ℝ) := add_le_add le_rfl hbd1
    _ < ε / 2 + ε / 2 := add_lt_add hN0_div_lt hC_div_lt
    _ = ε := add_halves ε

/-- **Corollary 6B (`corollary_unconditional_tao_log_log_natural_density_one`):**
    Almost all positive integers `n` (in natural density `1`) enter `[1, log (log n)]` under `Collatz.iter`! -/
theorem corollary_unconditional_tao_log_log_natural_density_one :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.log (Real.log (n : ℝ)))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  theorem_unconditional_tao_full_natural_density_one (fun n => Real.log (Real.log (n : ℝ)))
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

end Section5And6TaoFullNaturalDensityOne

end Collatz.Wave260.TaoFullNaturalDensityOne

#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.theorem_axiomatic_syr3_from_quasipoly_decay
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.theorem_shifted_modulus_phased_superpoly_decay
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.theorem_shifted_modulus_slice_superpoly_decay
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.theorem_termB_coarsening_superpoly_decay
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.theorem_termA_three_factor_superpoly_decay
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.badProb_one_epoch_contraction
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.badProb_bucket_induction
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.theorem_unconditional_tao_dyadic_superlog_bound
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.corollary_unconditional_tao_prefix_superlog_bound
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.theorem_unconditional_tao_full_natural_density_one
#print axioms Collatz.Wave260.TaoFullNaturalDensityOne.corollary_unconditional_tao_log_log_natural_density_one
