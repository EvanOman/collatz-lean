import Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary
import Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.Monotone

/-!
# Wave 257 — Zero-Blackwell Weak-`L^2` Goldie Renewal Theorem, Exact `2×2` `L^∞` Bound, Pole-Stripping Refutation, Unweighted `Q_{q, 1/s}^*` Contraction, Exact 4-State Carry Markov Law, & `Mod-768-3^B` Invariance

This standalone module (`Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov`) establishes three
100% unconditional, pure-algebraic / pure-analytic theorem pillars (zero Tao external hypotheses,
zero Blackwell Renewal Theorem black boxes, zero floating-point grid bins, zero numerical hacks,
standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov

open scoped BigOperators
open Classical
open Filter MeasureTheory
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman (h_m_eq_three_pow_mul_syrDist)
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary
open Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity

/-! ### Measure-Theoretic Helpers for Nonnegative `tsum` Integrability -/

private lemma integrable_tsum_of_nonneg_of_summable_integral {α ι : Type*} [MeasurableSpace α]
    [Countable ι] {μ : Measure α} {F : ι → α → ℝ}
    (hF_nn : ∀ i a, 0 ≤ F i a)
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ a, F i a ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hnorm : ∀ i, ∫ a, ‖F i a‖ ∂μ = ∫ a, F i a ∂μ := fun i =>
    integral_congr_ae (Eventually.of_forall fun a => Real.norm_of_nonneg (hF_nn i a))
  have hmeas : AEStronglyMeasurable (fun a => ∑' i, F i a) μ :=
    AEStronglyMeasurable.tsum fun i => (hF_int i).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ) ≤ ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ := by
    calc (∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ)
        ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ := lintegral_mono fun a => by
            rw [Real.eNorm_eq_ofReal (tsum_nonneg fun i => hF_nn i a)]
            by_cases hs : Summable fun i => F i a
            · rw [ENNReal.ofReal_tsum_of_nonneg (fun i => hF_nn i a) hs]
              exact le_of_eq (tsum_congr fun i => (Real.eNorm_eq_ofReal (hF_nn i a)).symm)
            · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
              exact bot_le
      _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
          lintegral_tsum fun i => (hF_int i).aestronglyMeasurable.eNorm
  have hconv : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, F i a ∂μ) := fun i => by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int i), hnorm i]
  refine lt_of_le_of_lt hle ?_
  simp_rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hF_nn i)) hF_sum]
  exact ENNReal.ofReal_lt_top

/-! ============================================================================================
## PILLAR 1A: Exact Finite-Level Transfer & Bonferroni–Tonelli Defect Bounds on `syrDensity 3 (1/2)`
============================================================================================ -/

section Pillar1AFiniteBonferroni

private lemma half_pos : (0 : ℝ) < 1 / 2 := by norm_num
private lemma half_lt_one : (1 : ℝ) / 2 < 1 := by norm_num

/-- Bridge lemma: `syrDensity 3 (1 / 2) m y` equals `Syracuse3Adic.h_m m y` identically. -/
lemma syrDensity_three_half_eq_h_m (m : ℕ) (y : ZMod (3 ^ m)) :
    syrDensity 3 (1 / 2) m y = Syracuse3Adic.h_m m y := by
  unfold syrDensity
  rw [syrDistBiased_half_eq_syrDist]
  simpa using (h_m_eq_three_pow_mul_syrDist m y).symm

lemma syrDensity_three_half_nonneg (m : ℕ) (y : ZMod (3 ^ m)) :
    0 ≤ syrDensity 3 (1 / 2) m y := by
  unfold syrDensity
  exact mul_nonneg (by positivity) (syrDistBiased_nonneg 3 half_pos half_lt_one m y)

lemma syrDensity_three_half_le_three_pow (m : ℕ) (y : ZMod (3 ^ m)) :
    syrDensity 3 (1 / 2) m y ≤ (3 : ℝ) ^ m := by
  unfold syrDensity
  have hsum : ∑ z : ZMod (3 ^ m), syrDistBiased 3 (1 / 2) m z = 1 :=
    sum_syrDistBiased_eq_one 3 half_pos half_lt_one m
  have hle : syrDistBiased 3 (1 / 2) m y ≤ 1 := by
    calc syrDistBiased 3 (1 / 2) m y
        ≤ ∑ z : ZMod (3 ^ m), syrDistBiased 3 (1 / 2) m z :=
          Finset.single_le_sum (f := fun z : ZMod (3 ^ m) => syrDistBiased 3 (1 / 2) m z)
            (fun z _ => syrDistBiased_nonneg 3 half_pos half_lt_one m z) (Finset.mem_univ y)
      _ = 1 := hsum
  calc (3 : ℝ) ^ m * syrDistBiased 3 (1 / 2) m y ≤ (3 : ℝ) ^ m * 1 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (3 : ℝ) ^ m := mul_one _

/-- Finite-level branch summand `W_{a, m+1}(x) = (3 / 2^{a+1}) * (3^m * P_a(x))` on `ZMod (3^(m+1))`. -/
noncomputable def syrBranch (m a : ℕ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  (3 : ℝ) * geomBiased (1 / 2) a * ((3 : ℝ) ^ m * stepPushBiased 3 (1 / 2) m a x)

/-- Pointwise maximum over all branches `M_{m+1}(x) = sup_{a ≥ 0} W_{a, m+1}(x)`. -/
noncomputable def syrMaxBranch (m : ℕ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  ⨆ a : ℕ, syrBranch m a x

/-- Finite-level tail probability `G_m(t) = 3^{-m} #{y ∈ ZMod (3^m) : h_m(y) > t}`. -/
noncomputable def syrTail (m : ℕ) (t : ℝ) : ℝ :=
  ((3 : ℝ) ^ m)⁻¹ *
    ((Finset.univ.filter (fun y : ZMod (3 ^ m) => t < syrDensity 3 (1 / 2) m y)).card : ℝ)

/-- Finite-level max-branch tail `3^{-(m+1)} #{x : M_{m+1}(x) > t}`. -/
noncomputable def syrMaxTail (m : ℕ) (t : ℝ) : ℝ :=
  ((3 : ℝ) ^ (m + 1))⁻¹ *
    ((Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrMaxBranch m x)).card : ℝ)

/-- Exact finite-level renewal defect `D_{m+1}(t) = G_{m+1}(t) - ∑_{a ≥ 0} (1/3) G_m((2^{a+1}/3) t)`. -/
noncomputable def syrDefect (m : ℕ) (t : ℝ) : ℝ :=
  syrTail (m + 1) t - ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t)

/-- Nonnegative excess part `A_{m+1}(t) = G_{m+1}(t) - m_3(M_{m+1} > t)`. -/
noncomputable def syrDefectA (m : ℕ) (t : ℝ) : ℝ :=
  syrTail (m + 1) t - syrMaxTail m t

/-- Nonnegative Bonferroni overlap part `B_{m+1}(t) = ∑_a m_3(W_{a, m+1} > t) - m_3(M_{m+1} > t)`. -/
noncomputable def syrDefectB (m : ℕ) (t : ℝ) : ℝ :=
  (∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t)) - syrMaxTail m t

/-- Rescaled logarithmic renewal function `Z_m(u) = e^{2 u} G_m(e^u)`. -/
noncomputable def syrZ (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (2 * u) * syrTail m (Real.exp u)

/-- Rescaled logarithmic renewal defect `R_{m+1}(u) = e^{2 u} D_{m+1}(e^u)`. -/
noncomputable def syrR (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (2 * u) * syrDefect m (Real.exp u)

/-- Step weight `p_a = 3 / 4^{a + 1}` of the Goldie renewal random walk (`∑_a p_a = 1`). -/
noncomputable def stepWeight (a : ℕ) : ℝ :=
  (3 : ℝ) / (4 : ℝ) ^ (a + 1)

/-- Step displacement `ξ_a = log 3 - (a + 1) log 2` of the Goldie renewal random walk. -/
noncomputable def stepVal (a : ℕ) : ℝ :=
  Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2

lemma stepWeight_nonneg (a : ℕ) : 0 ≤ stepWeight a := by
  unfold stepWeight; positivity

lemma stepWeight_pos (a : ℕ) : 0 < stepWeight a := by
  unfold stepWeight; positivity

lemma summable_stepWeight : Summable stepWeight := by
  have hrew : stepWeight = fun a : ℕ => (3 / 4 : ℝ) * ((1 / 4 : ℝ) ^ a) := by
    ext a; unfold stepWeight; rw [pow_succ', one_div, inv_pow]; ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma tsum_stepWeight : ∑' a : ℕ, stepWeight a = 1 := by
  have hrew : stepWeight = fun a : ℕ => (3 / 4 : ℝ) * ((1 / 4 : ℝ) ^ a) := by
    ext a; unfold stepWeight; rw [pow_succ', one_div, inv_pow]; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma geomBiased_half (a : ℕ) : geomBiased (1 / 2) a = ((2 : ℝ) ^ (a + 1))⁻¹ := by
  unfold geomBiased
  rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, pow_succ']
  ring

lemma syrBranch_nonneg (m a : ℕ) (x : ZMod (3 ^ (m + 1))) : 0 ≤ syrBranch m a x := by
  unfold syrBranch
  exact mul_nonneg (mul_nonneg (by norm_num) (geomBiased_nonneg half_pos half_lt_one a))
    (mul_nonneg (by positivity) (stepPushBiased_nonneg 3 half_pos half_lt_one m a x))

lemma syrBranch_le (m a : ℕ) (x : ZMod (3 ^ (m + 1))) :
    syrBranch m a x ≤ (3 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (a + 1))⁻¹ := by
  unfold syrBranch
  rw [geomBiased_half]
  have hle := stepPushBiased_le_one 3 half_pos half_lt_one m a x
  have h1 : (3 : ℝ) ^ m * stepPushBiased 3 (1 / 2) m a x ≤ (3 : ℝ) ^ m := by
    calc (3 : ℝ) ^ m * stepPushBiased 3 (1 / 2) m a x ≤ (3 : ℝ) ^ m * 1 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (3 : ℝ) ^ m := mul_one _
  calc (3 : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) ^ m * stepPushBiased 3 (1 / 2) m a x)
      ≤ (3 : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹ * (3 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (3 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (a + 1))⁻¹ := by rw [pow_succ']; ring

lemma summable_syrBranch (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    Summable (fun a : ℕ => syrBranch m a x) := by
  have hgeom : Summable (fun a : ℕ => ((3 : ℝ) ^ (m + 1) / 2) * ((1 / 2 : ℝ) ^ a)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun a => syrBranch_nonneg m a x) (fun a => ?_) hgeom
  refine (syrBranch_le m a x).trans_eq ?_
  rw [pow_succ' (2 : ℝ) a, mul_inv, one_div, inv_pow]; ring

lemma syrDensity_succ_eq_tsum_syrBranch (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    syrDensity 3 (1 / 2) (m + 1) x = ∑' a : ℕ, syrBranch m a x := by
  unfold syrDensity syrBranch
  rw [syrDistBiased_succ_eq_tsum (by decide : Odd 3) half_pos half_lt_one m x,
      ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [pow_succ']; ring

lemma bddAbove_syrBranch (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    BddAbove (Set.range (fun a : ℕ => syrBranch m a x)) := by
  refine ⟨(3 : ℝ) ^ (m + 1), ?_⟩
  rintro _ ⟨a, rfl⟩
  have h2 : ((2 : ℝ) ^ (a + 1))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact (syrBranch_le m a x).trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (m + 1)])

lemma syrMaxBranch_nonneg (m : ℕ) (x : ZMod (3 ^ (m + 1))) : 0 ≤ syrMaxBranch m x :=
  (syrBranch_nonneg m 0 x).trans (le_ciSup (bddAbove_syrBranch m x) 0)

lemma syrMaxBranch_le_syrDensity (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    syrMaxBranch m x ≤ syrDensity 3 (1 / 2) (m + 1) x := by
  rw [syrDensity_succ_eq_tsum_syrBranch]
  exact ciSup_le fun a =>
    (summable_syrBranch m x).le_tsum a (fun b _ => syrBranch_nonneg m b x)

lemma lt_syrMaxBranch_iff (m : ℕ) (x : ZMod (3 ^ (m + 1))) (t : ℝ) :
    t < syrMaxBranch m x ↔ ∃ a : ℕ, t < syrBranch m a x := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    exact absurd (ciSup_le hnot) (not_le_of_gt h)
  · rintro ⟨a, ha⟩
    exact lt_of_lt_of_le ha (le_ciSup (bddAbove_syrBranch m x) a)

lemma syrBranch_tail_eq_third_syrTail (m a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((3 : ℝ) ^ (m + 1))⁻¹ *
        ((Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrBranch m a x)).card : ℝ) =
      (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t) := by
  let f : ZMod (3 ^ m) → ZMod (3 ^ (m + 1)) := syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩
  have hf_inj : Function.Injective f := syrStepMap_injective (by decide : Odd 3) m a
  have hval_img : ∀ z : ZMod (3 ^ m),
      syrBranch m a (f z) = ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) * syrDensity 3 (1 / 2) m z := by
    intro z
    unfold syrBranch syrDensity
    rw [stepPushBiased_apply_stepMap (by decide : Odd 3) (1 / 2) m a z, geomBiased_half]
    ring
  have hval_out : ∀ x : ZMod (3 ^ (m + 1)),
      (∀ z : ZMod (3 ^ m), f z ≠ x) → syrBranch m a x = 0 := by
    intro x hx
    unfold syrBranch stepPushBiased
    have h0 : (∑ z : ZMod (3 ^ m),
        if f z = x then syrDistBiased 3 (1 / 2) m z else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => ite_eq_right (hx z)
    rw [h0, mul_zero, mul_zero]
  have hcard :
      (Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrBranch m a x)).card =
        (Finset.univ.filter (fun z : ZMod (3 ^ m) =>
          ((2 : ℝ) ^ (a + 1) / 3) * t < syrDensity 3 (1 / 2) m z)).card := by
    symm
    refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hval_img z]
      have hpos : (0 : ℝ) < (3 : ℝ) / (2 : ℝ) ^ (a + 1) := by positivity
      have hmul := mul_lt_mul_of_pos_left hz.2 hpos
      have hcancel : ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) * (((2 : ℝ) ^ (a + 1) / 3) * t) = t := by
        field_simp
      linarith
    · intro z₁ _ z₂ _ heq
      exact hf_inj heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hex : ∃ z : ZMod (3 ^ m), f z = x := by
        by_contra hnot
        push Not at hnot
        have h0 := hval_out x hnot
        linarith [hx.2]
      rcases hex with ⟨z, rfl⟩
      refine ⟨z, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hval_img z] at hx
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (a + 1) / 3 := by positivity
      have hmul := mul_lt_mul_of_pos_left hx.2 hpos
      have hcancel : ((2 : ℝ) ^ (a + 1) / 3) * (((3 : ℝ) / (2 : ℝ) ^ (a + 1)) * syrDensity 3 (1 / 2) m z) =
          syrDensity 3 (1 / 2) m z := by
        field_simp
      linarith
  unfold syrTail
  rw [hcard, pow_succ', mul_inv]
  ring

lemma syrTail_nonneg (m : ℕ) (t : ℝ) : 0 ≤ syrTail m t := by
  unfold syrTail; positivity

lemma syrTail_le_one (m : ℕ) (t : ℝ) : syrTail m t ≤ 1 := by
  unfold syrTail
  have hcard : (Finset.univ.filter (fun y : ZMod (3 ^ m) => t < syrDensity 3 (1 / 2) m y)).card ≤
      Fintype.card (ZMod (3 ^ m)) :=
    Finset.card_le_univ _
  rw [ZMod.card] at hcard
  have hle : ((Finset.univ.filter (fun y : ZMod (3 ^ m) => t < syrDensity 3 (1 / 2) m y)).card : ℝ) ≤
      (3 : ℝ) ^ m := by exact_mod_cast hcard
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact hle

lemma syrTail_antitone (m : ℕ) : Antitone (syrTail m) := by
  intro t₁ t₂ hle
  unfold syrTail
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : Finset.univ.filter (fun y : ZMod (3 ^ m) => t₂ < syrDensity 3 (1 / 2) m y) ⊆
      Finset.univ.filter (fun y : ZMod (3 ^ m) => t₁ < syrDensity 3 (1 / 2) m y) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, lt_of_le_of_lt hle hy.2⟩
  exact_mod_cast Finset.card_le_card hsub

lemma syrTail_eq_zero_of_ge (m : ℕ) {t : ℝ} (ht : (3 : ℝ) ^ m ≤ t) : syrTail m t = 0 := by
  unfold syrTail
  have hempty : Finset.univ.filter (fun y : ZMod (3 ^ m) => t < syrDensity 3 (1 / 2) m y) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    exact (syrDensity_three_half_le_three_pow m y).trans ht
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

lemma syrBranch_indicator_eventually_zero (m : ℕ) (x : ZMod (3 ^ (m + 1))) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, ∀ a : ℕ, N ≤ a → ¬ (t < syrBranch m a x) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 : ℝ) ^ (m + 1) / t)
  refine ⟨N, fun a ha => ?_⟩
  push Not
  have h2a : ((N : ℝ)) ≤ (2 : ℝ) ^ (a + 1) := by
    have h1 : N ≤ a + 1 := by omega
    have h2 : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
    exact_mod_cast (le_trans h1 h2.le)
  have h3 : (3 : ℝ) ^ (m + 1) < (2 : ℝ) ^ (a + 1) * t := by
    have := (div_lt_iff₀ ht).mp (lt_of_lt_of_le hN h2a)
    linarith
  have hle : (3 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (a + 1))⁻¹ ≤ t := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  exact (syrBranch_le m a x).trans hle

lemma sum_syrBranch_tail_eq_avg_tsum (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t)) =
      ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
        ∑' a : ℕ, if t < syrBranch m a x then (1 : ℝ) else 0 := by
  have hterm : ∀ a : ℕ,
      (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t) =
        ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
          if t < syrBranch m a x then (1 : ℝ) else 0 := by
    intro a
    rw [← syrBranch_tail_eq_third_syrTail m a ht.le]
    congr 1
    rw [Finset.sum_boole]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hsum : ∀ x : ZMod (3 ^ (m + 1)),
      Summable (fun a : ℕ => if t < syrBranch m a x then (1 : ℝ) else 0) := by
    intro x
    obtain ⟨N, hN⟩ := syrBranch_indicator_eventually_zero m x ht
    refine summable_of_ne_finset_zero (s := Finset.range N) fun a ha => ?_
    have hge : N ≤ a := by
      simp only [Finset.mem_range, not_lt] at ha; exact ha
    simp [hN a hge]
  exact Summable.tsum_finsetSum fun x _ => hsum x

/-- Elementary Bonferroni inequality on a finite set:
`(#S - 1)_+ ≤ (1/2) * #{(a, b) ∈ S × S : a ≠ b}`. -/
private lemma bonferroni_card_ineq {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    ((S.card : ℝ) - if S.Nonempty then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) * ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then (1 : ℝ) else 0 := by
  have hdouble : (∑ a ∈ S, ∑ b ∈ S, if a ≠ b then (1 : ℝ) else 0) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have hrow : ∀ a ∈ S, (∑ b ∈ S, if a ≠ b then (1 : ℝ) else 0) = (S.card : ℝ) - 1 := by
      intro a ha
      have h1 : (∑ b ∈ S, if a ≠ b then (1 : ℝ) else 0) +
          (∑ b ∈ S, if a = b then (1 : ℝ) else 0) = (S.card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have : ∀ b ∈ S, (if a ≠ b then (1 : ℝ) else 0) + (if a = b then (1 : ℝ) else 0) = 1 := by
          intro b _; by_cases h : a = b <;> simp [h]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (∑ b ∈ S, if a = b then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro hnot; exact absurd ha hnot
      linarith
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  rw [hdouble]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [ite_eq_left hne]
    rcases Nat.eq_or_lt_of_le hne.card_pos with h1 | h2
    · rw [← h1]; norm_num
    · have hc : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      nlinarith

/-- Pointwise Bonferroni bound for `B_{m+1}(t)` at every `t > 0`. -/
lemma syrDefectB_pointwise_le (m : ℕ) {t : ℝ} (ht : 0 < t) :
    syrDefectB m t ≤
      ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
        (1 / 2 : ℝ) * ∑' p : ℕ × ℕ,
          if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then (1 : ℝ) else 0 := by
  unfold syrDefectB syrMaxTail
  rw [sum_syrBranch_tail_eq_avg_tsum m ht]
  have hmax : ((Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrMaxBranch m x)).card : ℝ) =
      ∑ x : ZMod (3 ^ (m + 1)), if t < syrMaxBranch m x then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [hmax, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  obtain ⟨N, hN⟩ := syrBranch_indicator_eventually_zero m x ht
  set S : Finset ℕ := (Finset.range N).filter (fun a => t < syrBranch m a x)
  have hmem : ∀ a : ℕ, a ∈ S ↔ t < syrBranch m a x := by
    intro a
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hlt
    by_contra hge
    exact hN a (Nat.le_of_not_lt hge) hlt
  have htsum1 : (∑' a : ℕ, if t < syrBranch m a x then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ((hmem a).mp ha)]]
      simp
    · intro a ha
      rw [ite_eq_right (mt (hmem a).mpr ha)]
  have hne_iff : t < syrMaxBranch m x ↔ S.Nonempty := by
    rw [lt_syrMaxBranch_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, (hmem a).mpr ha⟩, fun ⟨a, ha⟩ => ⟨a, (hmem a).mp ha⟩⟩
  have htsum2 :
      (∑' p : ℕ × ℕ,
        if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then (1 : ℝ) else 0) =
      ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then (1 : ℝ) else 0 := by
    rw [tsum_eq_sum (s := S ×ˢ S)]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      have ha' := (hmem a).mp ha
      have hb' := (hmem b).mp hb
      have hmin : t < min (syrBranch m a x) (syrBranch m b x) := lt_min ha' hb'
      by_cases hab : a ≠ b <;> simp [hab, hmin]
    · intro p hp
      rw [Finset.mem_product] at hp
      have hnot : ¬ (t < min (syrBranch m p.1 x) (syrBranch m p.2 x)) := by
        intro hmin
        have h1 : p.1 ∈ S := (hmem p.1).mpr (lt_of_lt_of_le hmin (min_le_left _ _))
        have h2 : p.2 ∈ S := (hmem p.2).mpr (lt_of_lt_of_le hmin (min_le_right _ _))
        exact hp ⟨h1, h2⟩
      simp [hnot]
  rw [htsum1, htsum2, show (if t < syrMaxBranch m x then (1 : ℝ) else 0) =
      if S.Nonempty then (1 : ℝ) else 0 from if_congr hne_iff rfl rfl]
  exact bonferroni_card_ineq S

/-- Elementary exact layer-cake integral on `(0, ∞)`: `∫ t in Ioi 0, (if t < c then 2 * t else 0) = c^2`. -/
lemma integral_Ioi_two_mul_indicator_lt {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ => if t < c then 2 * t else 0) (Set.Ioi 0) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), (if t < c then 2 * t else 0) = c ^ 2 := by
  have hae : (fun t : ℝ => if t < c then 2 * t else 0) =ᵐ[volume.restrict (Set.Ioi 0)]
      (Set.Ioc (0 : ℝ) c).indicator (fun t : ℝ => 2 * t) := by
    have hne : ({c} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioi 0)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton c)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have hpos : Set.Ioi (0 : ℝ) ∈ ae (volume.restrict (Set.Ioi 0)) :=
      self_mem_ae_restrict measurableSet_Ioi
    filter_upwards [hpos, hne] with t ht0 htc
    change t ∈ Set.Ioi (0 : ℝ) at ht0
    change t ≠ c at htc
    by_cases hlt : t < c
    · rw [ite_eq_left hlt, Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) c from ⟨ht0, hlt.le⟩)]
    · rw [ite_eq_right hlt, Set.indicator_of_notMem]
      intro hmem
      exact hlt (lt_of_le_of_ne hmem.2 htc)
  have hint_ind : IntegrableOn ((Set.Ioc (0 : ℝ) c).indicator (fun t : ℝ => 2 * t)) (Set.Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact (continuous_const.mul continuous_id).integrableOn_Ioc
  refine ⟨hint_ind.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hc]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) c, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := fun x _ => by
    convert hasDerivAt_pow 2 x using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).intervalIntegrable 0 c)]
  ring

/-- Elementary exact exponential-substitution integral on `ℝ`:
`∫ u : ℝ, (if Real.exp u < c then Real.exp (2 * u) else 0) = (1 / 2) * c ^ 2`. -/
lemma integral_exp_two_mul_indicator_lt {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun u : ℝ => if Real.exp u < c then Real.exp (2 * u) else 0) volume ∧
    ∫ u : ℝ, (if Real.exp u < c then Real.exp (2 * u) else 0) = (1 / 2 : ℝ) * c ^ 2 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : (fun u : ℝ => if Real.exp u < 0 then Real.exp (2 * u) else 0) = fun _ => 0 := by
      ext u; rw [ite_eq_right (not_lt.mpr (Real.exp_pos u).le)]
    rw [h0]; simp
  · have heq : (fun u : ℝ => if Real.exp u < c then Real.exp (2 * u) else 0) =
        (Set.Iio (Real.log c)).indicator (fun u : ℝ => Real.exp (2 * u)) := by
      ext u
      by_cases h : u < Real.log c
      · rw [Set.indicator_of_mem h, ite_eq_left ((Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log hc_pos))]
      · rw [Set.indicator_of_notMem h, ite_eq_right]
        intro hlt
        have hlg := Real.log_lt_log (Real.exp_pos u) hlt
        rw [Real.log_exp] at hlg
        exact h hlg
    rw [heq]
    have hint_Iic : IntegrableOn (fun u : ℝ => Real.exp (2 * u)) (Set.Iic (Real.log c)) volume := by
      simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) (Real.log c)
    have hint_Iio : IntegrableOn (fun u : ℝ => Real.exp (2 * u)) (Set.Iio (Real.log c)) volume :=
      hint_Iic.mono_set Set.Iio_subset_Iic_self
    refine ⟨(integrable_indicator_iff measurableSet_Iio).mpr hint_Iio, ?_⟩
    rw [integral_indicator measurableSet_Iio,
        Measure.restrict_congr_set Iio_ae_eq_Iic,
        integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) (Real.log c)]
    rw [mul_comm (2 : ℝ) (Real.log c), Real.exp_mul, Real.exp_log hc_pos]
    norm_num; ring

/-- Exact second-moment identity on `ZMod (3^m)`. -/
lemma avg_sq_syrDensity_eq_syrL2Sq (m : ℕ) :
    ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (syrDensity 3 (1 / 2) m y) ^ 2 =
      syrL2Sq 3 (1 / 2) m := by
  have h := syrLpPow_eq_avg_density_rpow 3 half_pos half_lt_one (p := 2) m
  rw [syrLpPow_two_eq_syrL2Sq] at h
  simpa [Real.rpow_two] using h.symm

lemma sum_sq_syrBranch_eq (m a : ℕ) :
    (∑ x : ZMod (3 ^ (m + 1)), (syrBranch m a x) ^ 2) =
      ((3 : ℝ) ^ (m + 1)) * stepWeight a * syrL2Sq 3 (1 / 2) m := by
  unfold syrBranch stepWeight
  have hpow : ∀ x : ZMod (3 ^ (m + 1)),
      ((3 : ℝ) * geomBiased (1 / 2) a * ((3 : ℝ) ^ m * stepPushBiased 3 (1 / 2) m a x)) ^ 2 =
        ((3 : ℝ) ^ (m + 1) * geomBiased (1 / 2) a) ^ 2 * (stepPushBiased 3 (1 / 2) m a x) ^ 2 := by
    intro x; rw [pow_succ']; ring
  simp_rw [hpow, ← Finset.mul_sum]
  have hsp := sum_stepPushBiased_rpow (by decide : Odd 3) (1 / 2) (p := 2) (by norm_num) m a
  simp only [Real.rpow_two] at hsp
  rw [hsp, geomBiased_half]
  unfold syrL2Sq
  have h4 : (4 : ℝ) ^ (a + 1) = ((2 : ℝ) ^ (a + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm (a + 1) 2, pow_mul]; norm_num
  rw [h4, pow_succ']
  field_simp
  ring

lemma summable_sq_syrBranch (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    Summable (fun a : ℕ => (syrBranch m a x) ^ 2) := by
  have h1 := summable_syrBranch m x
  refine Summable.of_nonneg_of_le (fun a => sq_nonneg _) (fun a => ?_)
    (h1.mul_left ((3 : ℝ) ^ (m + 1)))
  have hle : syrBranch m a x ≤ (3 : ℝ) ^ (m + 1) := by
    have h2 : ((2 : ℝ) ^ (a + 1))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact (syrBranch_le m a x).trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (m + 1)])
  nlinarith [syrBranch_nonneg m a x]

/-- Exact diagonal branch second-moment sum. -/
lemma avg_tsum_sq_syrBranch_eq_syrL2Sq (m : ℕ) :
    ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)), ∑' a : ℕ, (syrBranch m a x) ^ 2 =
      syrL2Sq 3 (1 / 2) m := by
  rw [← Summable.tsum_finsetSum fun x _ => summable_sq_syrBranch m x]
  simp_rw [sum_sq_syrBranch_eq, tsum_mul_right, tsum_mul_left, tsum_stepWeight, mul_one]
  field_simp

/-- Generic off-diagonal `ℕ × ℕ` product identity for any summable nonnegative sequence. -/
private lemma tsum_offdiag_eq_sq_sub_diag {f : ℕ → ℝ} (hf : ∀ a, 0 ≤ f a) (hs : Summable f) :
    (∑' p : ℕ × ℕ, if p.1 ≠ p.2 then f p.1 * f p.2 else 0) =
      (∑' a : ℕ, f a) ^ 2 - ∑' a : ℕ, (f a) ^ 2 := by
  have hs2 : Summable (fun p : ℕ × ℕ => f p.1 * f p.2) :=
    Summable.mul_of_nonneg hs hs hf hf
  have hsq : (∑' a : ℕ, f a) ^ 2 = ∑' p : ℕ × ℕ, f p.1 * f p.2 := by
    rw [sq]; exact hs.tsum_mul_tsum hs hs2
  have hdiag_sum : Summable (fun p : ℕ × ℕ => if p.1 = p.2 then f p.1 * f p.2 else 0) :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs; exact mul_nonneg (hf _) (hf _); exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (hf _) (hf _))
      hs2
  have hoff_sum : Summable (fun p : ℕ × ℕ => if p.1 ≠ p.2 then f p.1 * f p.2 else 0) :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs; exact mul_nonneg (hf _) (hf _); exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (hf _) (hf _))
      hs2
  have hsplit : (∑' p : ℕ × ℕ, f p.1 * f p.2) =
      (∑' p : ℕ × ℕ, if p.1 = p.2 then f p.1 * f p.2 else 0) +
      (∑' p : ℕ × ℕ, if p.1 ≠ p.2 then f p.1 * f p.2 else 0) := by
    rw [← hdiag_sum.tsum_add hoff_sum]
    refine tsum_congr fun p => ?_
    by_cases h : p.1 = p.2 <;> simp [h]
  have hdiag_val :
      (∑' p : ℕ × ℕ, if p.1 = p.2 then f p.1 * f p.2 else 0) =
        ∑' a : ℕ, (f a) ^ 2 := by
    rw [hdiag_sum.tsum_prod]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single a]
    · simp [sq]
    · intro b hb; simp [hb.symm]
  linarith

/-- Exact off-diagonal cross-term identity for `syrBranch`. -/
lemma avg_tsum_offdiag_syrBranch_eq_diff (m : ℕ) :
    ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
        ∑' p : ℕ × ℕ, (if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) =
      syrL2Sq 3 (1 / 2) (m + 1) - syrL2Sq 3 (1 / 2) m := by
  have hperx : ∀ x : ZMod (3 ^ (m + 1)),
      (∑' p : ℕ × ℕ, if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) =
        (syrDensity 3 (1 / 2) (m + 1) x) ^ 2 - ∑' a : ℕ, (syrBranch m a x) ^ 2 := by
    intro x
    have h := tsum_offdiag_eq_sq_sub_diag (f := fun a => syrBranch m a x)
      (fun a => syrBranch_nonneg m a x) (summable_syrBranch m x)
    rw [← syrDensity_succ_eq_tsum_syrBranch m x] at h
    exact h
  have hsum_eq :
      (∑ x : ZMod (3 ^ (m + 1)),
          ∑' p : ℕ × ℕ, if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) =
        (∑ x : ZMod (3 ^ (m + 1)), (syrDensity 3 (1 / 2) (m + 1) x) ^ 2) -
          ∑ x : ZMod (3 ^ (m + 1)), ∑' a : ℕ, (syrBranch m a x) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => hperx x
  rw [hsum_eq, mul_sub, avg_sq_syrDensity_eq_syrL2Sq (m + 1), avg_tsum_sq_syrBranch_eq_syrL2Sq m]

/-- Layer-cake integral of `2 * t * syrTail m t` on `(0, ∞)` equals `syrL2Sq 3 (1 / 2) m`. -/
lemma integral_Ioi_two_mul_syrTail (m : ℕ) :
    IntegrableOn (fun t : ℝ => 2 * t * syrTail m t) (Set.Ioi 0) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), 2 * t * syrTail m t = syrL2Sq 3 (1 / 2) m := by
  have hrew : (fun t : ℝ => 2 * t * syrTail m t) =
      fun t => ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
        if t < syrDensity 3 (1 / 2) m y then 2 * t else 0 := by
    ext t; unfold syrTail
    rw [← Finset.sum_boole, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [hrew]
  have hint_y : ∀ y : ZMod (3 ^ m),
      IntegrableOn (fun t : ℝ => if t < syrDensity 3 (1 / 2) m y then 2 * t else 0) (Set.Ioi 0) volume :=
    fun y => (integral_Ioi_two_mul_indicator_lt (syrDensity_three_half_nonneg m y)).1
  refine ⟨(integrable_finsetSum Finset.univ fun y _ => hint_y y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun y _ => hint_y y]
  simp_rw [(integral_Ioi_two_mul_indicator_lt (syrDensity_three_half_nonneg m _)).2]
  exact avg_sq_syrDensity_eq_syrL2Sq m

/-- Exponential-change-of-variables integral of `syrZ m u` on `ℝ` equals `(1/2) * syrL2Sq 3 (1/2) m`. -/
lemma integral_syrZ (m : ℕ) :
    Integrable (syrZ m) volume ∧
    ∫ u : ℝ, syrZ m u = (1 / 2 : ℝ) * syrL2Sq 3 (1 / 2) m := by
  have hrew : syrZ m = fun u => ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
      if Real.exp u < syrDensity 3 (1 / 2) m y then Real.exp (2 * u) else 0 := by
    ext u; unfold syrZ syrTail
    rw [← Finset.sum_boole, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [hrew]
  have hint_y : ∀ y : ZMod (3 ^ m),
      Integrable (fun u : ℝ => if Real.exp u < syrDensity 3 (1 / 2) m y then Real.exp (2 * u) else 0) volume :=
    fun y => (integral_exp_two_mul_indicator_lt (syrDensity_three_half_nonneg m y)).1
  refine ⟨(integrable_finsetSum Finset.univ fun y _ => hint_y y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun y _ => hint_y y]
  simp_rw [(integral_exp_two_mul_indicator_lt (syrDensity_three_half_nonneg m _)).2,
    ← Finset.mul_sum]
  rw [mul_left_comm, avg_sq_syrDensity_eq_syrL2Sq m]

/-- **Pillar 1, Theorem 1 (`theorem_finite_level_bonferroni_defect`):**
Exact finite-level two-sided renewal recurrence and 6-line Bonferroni–Tonelli defect bounds
directly on `syrDensity 3 (1 / 2)` for EVERY level `m : ℕ`. -/
theorem theorem_finite_level_bonferroni_defect (m : ℕ) :
    let E : ℝ := syrL2Sq 3 (1 / 2) (m + 1) - syrL2Sq 3 (1 / 2) m
    (E = pairExcess 3 2 (m + 1)) ∧
    (∀ u : ℝ, syrZ (m + 1) u = (∑' a : ℕ, stepWeight a * syrZ m (u - stepVal a)) + syrR m u) ∧
    (∀ t : ℝ, 0 < t → 0 ≤ syrDefectA m t ∧ 0 ≤ syrDefectB m t ∧
      syrDefect m t = syrDefectA m t - syrDefectB m t) ∧
    (∫ t in Set.Ioi (0 : ℝ), 2 * t * syrDefectB m t ≤ (1 / 2 : ℝ) * E) ∧
    (∫ t in Set.Ioi (0 : ℝ), 2 * t * syrDefectA m t ≤ (3 / 2 : ℝ) * E) ∧
    (∫ t in Set.Ioi (0 : ℝ), 2 * t * syrDefect m t = E) ∧
    Integrable (syrR m) volume ∧
    Integrable (fun u : ℝ => max (syrR m u) 0) volume ∧
    (∫ u : ℝ, |syrR m u| ≤ E) ∧
    (∫ u : ℝ, max (syrR m u) 0 ≤ (3 / 4 : ℝ) * E) := by
  intro E
  -- Part 0: `E = pairExcess 3 2 (m + 1)`
  have hE_eq : E = pairExcess 3 2 (m + 1) := by
    have hrec := theorem_pair_corr_recursion (by decide : Odd 3) (by decide)
      (by norm_num : (1 : ℝ) < 2) m
    have hα : pairAlpha 3 2 = 1 := by unfold pairAlpha; norm_num
    rw [hα, one_mul] at hrec
    dsimp only [E]; linarith
  -- Part 1: Exact finite-level renewal recurrence
  have hrecZ : ∀ u : ℝ, syrZ (m + 1) u =
      (∑' a : ℕ, stepWeight a * syrZ m (u - stepVal a)) + syrR m u := by
    intro u
    unfold syrZ syrR syrDefect
    rw [mul_sub, ← tsum_mul_left]
    have hterm : ∀ a : ℕ,
        Real.exp (2 * u) * ((1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * Real.exp u)) =
          stepWeight a * (Real.exp (2 * (u - stepVal a)) * syrTail m (Real.exp (u - stepVal a))) := by
      intro a
      have hexp1 : Real.exp (u - stepVal a) = ((2 : ℝ) ^ (a + 1) / 3) * Real.exp u := by
        unfold stepVal
        rw [show u - (Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2) =
            u + ((a + 1 : ℕ) : ℝ) * Real.log 2 - Real.log 3 by ring,
            Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num),
            Real.exp_log (by norm_num)]
        ring
      have hexp2 : Real.exp (2 * (u - stepVal a)) =
          ((2 : ℝ) ^ (a + 1) / 3) ^ 2 * Real.exp (2 * u) := by
        rw [show 2 * (u - stepVal a) = (u - stepVal a) + (u - stepVal a) by ring,
            Real.exp_add, hexp1, show 2 * u = u + u by ring, Real.exp_add]
        ring
      rw [hexp1, hexp2]
      unfold stepWeight
      have h4 : (4 : ℝ) ^ (a + 1) = ((2 : ℝ) ^ (a + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm (a + 1) 2, pow_mul]; norm_num
      rw [h4]
      field_simp
    simp_rw [hterm]
    ring
  -- Part 2: Nonnegativity & decomposition on `t > 0`
  have hdecomp : ∀ t : ℝ, 0 < t → 0 ≤ syrDefectA m t ∧ 0 ≤ syrDefectB m t ∧
      syrDefect m t = syrDefectA m t - syrDefectB m t := by
    intro t ht_pos
    refine ⟨?_, ?_, by unfold syrDefect syrDefectA syrDefectB; ring⟩
    · unfold syrDefectA syrTail syrMaxTail
      rw [← mul_sub]
      refine mul_nonneg (by positivity) ?_
      have hsub : Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrMaxBranch m x) ⊆
          Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrDensity 3 (1 / 2) (m + 1) x) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, lt_of_lt_of_le hx.2 (syrMaxBranch_le_syrDensity m x)⟩
      have hle : ((Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrMaxBranch m x)).card : ℝ) ≤
          ((Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrDensity 3 (1 / 2) (m + 1) x)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    · unfold syrDefectB syrMaxTail
      rw [sum_syrBranch_tail_eq_avg_tsum m ht_pos]
      have hmax : ((Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => t < syrMaxBranch m x)).card : ℝ) =
          ∑ x : ZMod (3 ^ (m + 1)), if t < syrMaxBranch m x then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hmax, ← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
      obtain ⟨N, hN⟩ := syrBranch_indicator_eventually_zero m x ht_pos
      have hsum : Summable (fun a : ℕ => if t < syrBranch m a x then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun a ha => by
          simp only [Finset.mem_range, not_lt] at ha; simp [hN a ha]
      by_cases h : t < syrMaxBranch m x
      · rw [ite_eq_left h]
        obtain ⟨a, ha⟩ := (lt_syrMaxBranch_iff m x t).mp h
        have hle := hsum.le_tsum a (fun b _ => by split_ifs <;> norm_num)
        rw [ite_eq_left ha] at hle; linarith
      · rw [ite_eq_right h, sub_zero]
        exact tsum_nonneg fun a => by split_ifs <;> norm_num
  -- Part 3: Integrability and exact values of the `Set.Ioi 0` pieces
  have hint_max_Ioi : IntegrableOn (fun t : ℝ => 2 * t * syrMaxTail m t) (Set.Ioi 0) volume := by
    have hrew : (fun t : ℝ => 2 * t * syrMaxTail m t) =
        fun t => ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
          if t < syrMaxBranch m x then 2 * t else 0 := by
      ext t; unfold syrMaxTail
      rw [← Finset.sum_boole, mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hrew]
    exact (integrable_finsetSum Finset.univ fun x _ =>
      (integral_Ioi_two_mul_indicator_lt (syrMaxBranch_nonneg m x)).1).const_mul _
  have hint_branch_sum_Ioi :
      IntegrableOn (fun t : ℝ => 2 * t * ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t))
        (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), 2 * t * ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t) =
        syrL2Sq 3 (1 / 2) m := by
    let fa : ℕ → ℝ → ℝ := fun a t =>
      if 0 < t then ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
        if t < syrBranch m a x then 2 * t else 0 else 0
    have hfa_ae : ∀ a : ℕ, fa a =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t => ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
          if t < syrBranch m a x then 2 * t else 0 := by
      intro a
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      change 0 < t at ht; dsimp only [fa]; rw [ite_eq_left ht]
    have hfa_nn : ∀ a t, 0 ≤ fa a t := fun a t => by
      dsimp only [fa]
      split_ifs with ht
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by split_ifs <;> linarith)
      · exact le_rfl
    have hfa_int : ∀ a : ℕ, IntegrableOn (fa a) (Set.Ioi 0) volume := fun a =>
      ((integrable_finsetSum Finset.univ fun x _ =>
        (integral_Ioi_two_mul_indicator_lt (syrBranch_nonneg m a x)).1).const_mul _).congr (hfa_ae a).symm
    have hfa_val : ∀ a : ℕ, ∫ t in Set.Ioi (0 : ℝ), fa a t =
        ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)), (syrBranch m a x) ^ 2 := by
      intro a
      rw [integral_congr_ae (hfa_ae a), integral_const_mul,
          integral_finsetSum Finset.univ fun x _ =>
            (integral_Ioi_two_mul_indicator_lt (syrBranch_nonneg m a x)).1]
      simp_rw [(integral_Ioi_two_mul_indicator_lt (syrBranch_nonneg m a _)).2]
    have hsum_val : Summable (fun a : ℕ => ∫ t in Set.Ioi (0 : ℝ), fa a t) := by
      simp_rw [hfa_val, sum_sq_syrBranch_eq]
      have hsimp : (fun a : ℕ => ((3 : ℝ) ^ (m + 1))⁻¹ * (((3 : ℝ) ^ (m + 1)) * stepWeight a * syrL2Sq 3 (1 / 2) m)) =
          fun a => stepWeight a * syrL2Sq 3 (1 / 2) m := by
        ext a; field_simp
      rw [hsimp]; exact summable_stepWeight.mul_right _
    have hsum_norm : Summable (fun a : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖fa a t‖) := by
      have hnorm : (fun a : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖fa a t‖) = fun a => ∫ t in Set.Ioi (0 : ℝ), fa a t := by
        ext a; exact integral_congr_ae (Eventually.of_forall fun t => Real.norm_of_nonneg (hfa_nn a t))
      rw [hnorm]; exact hsum_val
    have hae_eq :
        (fun t : ℝ => 2 * t * ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t))
          =ᵐ[volume.restrict (Set.Ioi 0)] (fun t : ℝ => ∑' a : ℕ, fa a t) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      change 0 < t at ht
      rw [← tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [← syrBranch_tail_eq_third_syrTail m a ht.le]
      dsimp only [fa]; rw [ite_eq_left ht, ← Finset.sum_boole, mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hint_tsum : IntegrableOn (fun t : ℝ => ∑' a : ℕ, fa a t) (Set.Ioi 0) volume :=
      integrable_tsum_of_nonneg_of_summable_integral hfa_nn hfa_int hsum_val
    have hval_tsum : ∫ t in Set.Ioi (0 : ℝ), (∑' a : ℕ, fa a t) = ∑' a : ℕ, ∫ t in Set.Ioi (0 : ℝ), fa a t :=
      (MeasureTheory.integral_tsum_of_summable_integral_norm hfa_int hsum_norm).symm
    refine ⟨hint_tsum.congr hae_eq.symm, ?_⟩
    rw [integral_congr_ae hae_eq, hval_tsum]
    simp_rw [hfa_val, tsum_mul_left]
    rw [Summable.tsum_finsetSum fun x _ => summable_sq_syrBranch m x]
    exact avg_tsum_sq_syrBranch_eq_syrL2Sq m
  -- Exact `∫ 2 t D_{m+1}(t) = E`
  have hint_D_Ioi : ∫ t in Set.Ioi (0 : ℝ), 2 * t * syrDefect m t = E := by
    have hrew : (fun t : ℝ => 2 * t * syrDefect m t) =
        fun t => 2 * t * syrTail (m + 1) t -
          2 * t * ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t) := by
      ext t; unfold syrDefect; ring
    rw [hrew, integral_sub (integral_Ioi_two_mul_syrTail (m + 1)).1 hint_branch_sum_Ioi.1,
        (integral_Ioi_two_mul_syrTail (m + 1)).2, hint_branch_sum_Ioi.2]
  -- Exact Bonferroni upper bound `∫ 2 t B_{m+1}(t) ≤ (1/2) * E`
  have hint_B_Ioi_int : IntegrableOn (fun t : ℝ => 2 * t * syrDefectB m t) (Set.Ioi 0) volume := by
    have hrew : (fun t : ℝ => 2 * t * syrDefectB m t) =
        fun t => 2 * t * (∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t)) -
          2 * t * syrMaxTail m t := by ext t; unfold syrDefectB; ring
    rw [hrew]
    exact hint_branch_sum_Ioi.1.sub hint_max_Ioi
  have hB_Ioi_le : ∫ t in Set.Ioi (0 : ℝ), 2 * t * syrDefectB m t ≤ (1 / 2 : ℝ) * E := by
    let hx : ZMod (3 ^ (m + 1)) → ℕ × ℕ → ℝ → ℝ := fun x p t =>
      if 0 < t ∧ p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0
    have hhx_nn : ∀ x p t, 0 ≤ hx x p t := fun x p t => by
      dsimp only [hx]; split_ifs with h; linarith [h.1]; exact le_rfl
    have hhx_ae : ∀ x p, hx x p =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t => if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0 := by
      intro x p
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      change 0 < t at ht; dsimp only [hx]
      by_cases hp : p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x)
      · rw [ite_eq_left ⟨ht, hp⟩, ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp h.2), ite_eq_right hp]
    have hhx_int : ∀ x p, IntegrableOn (hx x p) (Set.Ioi 0) volume := by
      intro x p
      have hbase : IntegrableOn
          (fun t => if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0)
          (Set.Ioi 0) volume := by
        by_cases hp : p.1 ≠ p.2
        · have heq : (fun t => if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0) =
              fun t => if t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0 := by
            ext t; simp [hp]
          rw [heq]
          exact (integral_Ioi_two_mul_indicator_lt
            (le_min (syrBranch_nonneg m p.1 x) (syrBranch_nonneg m p.2 x))).1
        · have heq : (fun t => if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0) =
              fun _ => 0 := by ext t; simp [hp]
          rw [heq]; exact integrableOn_zero
      exact hbase.congr (hhx_ae x p).symm
    have hhx_val : ∀ x p, ∫ t in Set.Ioi (0 : ℝ), hx x p t ≤
        if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0 := by
      intro x p
      rw [integral_congr_ae (hhx_ae x p)]
      by_cases hp : p.1 ≠ p.2
      · rw [ite_eq_left hp]
        have heq : (fun t => if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0) =
            fun t => if t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0 := by
          ext t; simp [hp]
        rw [heq, (integral_Ioi_two_mul_indicator_lt
          (le_min (syrBranch_nonneg m p.1 x) (syrBranch_nonneg m p.2 x))).2]
        have h1 : min (syrBranch m p.1 x) (syrBranch m p.2 x) ≤ syrBranch m p.1 x := min_le_left _ _
        have h2 : min (syrBranch m p.1 x) (syrBranch m p.2 x) ≤ syrBranch m p.2 x := min_le_right _ _
        have hnn : 0 ≤ min (syrBranch m p.1 x) (syrBranch m p.2 x) :=
          le_min (syrBranch_nonneg m p.1 x) (syrBranch_nonneg m p.2 x)
        rw [sq]; exact mul_le_mul h1 h2 hnn (syrBranch_nonneg m p.1 x)
      · rw [ite_eq_right hp]
        have heq : (fun t => if p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x) then 2 * t else 0) =
            fun _ => 0 := by ext t; simp [hp]
        rw [heq, integral_zero]
    have hsum_off : ∀ x, Summable (fun p : ℕ × ℕ =>
        if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) := by
      intro x
      have hs := summable_syrBranch m x
      have hs2 := Summable.mul_of_nonneg hs hs (fun a => syrBranch_nonneg m a x) (fun a => syrBranch_nonneg m a x)
      exact Summable.of_nonneg_of_le
        (fun p => by split_ifs; exact mul_nonneg (syrBranch_nonneg _ _ _) (syrBranch_nonneg _ _ _); exact le_rfl)
        (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (syrBranch_nonneg _ _ _) (syrBranch_nonneg _ _ _))
        hs2
    have hsum_x : ∀ x, Summable (fun p : ℕ × ℕ => ∫ t in Set.Ioi (0 : ℝ), hx x p t) := fun x =>
      Summable.of_nonneg_of_le (fun p => integral_nonneg (hhx_nn x p)) (hhx_val x) (hsum_off x)
    have hsum_xn : ∀ x, Summable (fun p : ℕ × ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖hx x p t‖) := fun x => by
      have heq : (fun p : ℕ × ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖hx x p t‖) =
          fun p => ∫ t in Set.Ioi (0 : ℝ), hx x p t := by
        ext p; exact integral_congr_ae (Eventually.of_forall fun t => Real.norm_of_nonneg (hhx_nn x p t))
      rw [heq]; exact hsum_x x
    have hHx_int : ∀ x, IntegrableOn (fun t => ∑' p : ℕ × ℕ, hx x p t) (Set.Ioi 0) volume := fun x =>
      integrable_tsum_of_nonneg_of_summable_integral (hhx_nn x) (hhx_int x) (hsum_x x)
    have hHx_val : ∀ x, ∫ t in Set.Ioi (0 : ℝ), (∑' p : ℕ × ℕ, hx x p t) ≤
        ∑' p : ℕ × ℕ, if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0 := fun x => by
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (hhx_int x) (hsum_xn x)]
      exact Summable.tsum_le_tsum (hhx_val x) (hsum_x x) (hsum_off x)
    let U : ℝ → ℝ := fun t => ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
      (1 / 2 : ℝ) * ∑' p : ℕ × ℕ, hx x p t
    have hU_int : IntegrableOn U (Set.Ioi 0) volume :=
      (integrable_finsetSum Finset.univ fun x _ => (hHx_int x).const_mul _).const_mul _
    have hmono_ae : (fun t : ℝ => 2 * t * syrDefectB m t) ≤ᵐ[volume.restrict (Set.Ioi 0)] U := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      change 0 < t at ht
      have hpt := mul_le_mul_of_nonneg_left (syrDefectB_pointwise_le m ht) (by linarith : 0 ≤ 2 * t)
      refine hpt.trans_eq ?_
      dsimp only [U]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1; refine tsum_congr fun p => by
        dsimp only [hx]
        by_cases hp : p.1 ≠ p.2 ∧ t < min (syrBranch m p.1 x) (syrBranch m p.2 x)
        · rw [ite_eq_left hp, ite_eq_left ⟨ht, hp⟩]; ring
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2)]; ring
    calc ∫ t in Set.Ioi (0 : ℝ), 2 * t * syrDefectB m t
        ≤ ∫ t in Set.Ioi (0 : ℝ), U t := integral_mono_ae hint_B_Ioi_int hU_int hmono_ae
      _ = ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
            (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), (∑' p : ℕ × ℕ, hx x p t) := by
          dsimp only [U]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ => (hHx_int x).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun x _ => integral_const_mul _ _
      _ ≤ ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
            (1 / 2 : ℝ) * ∑' p : ℕ × ℕ, if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hHx_val x) (by norm_num)) (by positivity)
      _ = (1 / 2 : ℝ) * E := by
          rw [← Finset.mul_sum, mul_left_comm, avg_tsum_offdiag_syrBranch_eq_diff m]
  -- Exact `∫ 2 t A_{m+1}(t) ≤ (3/2) * E`
  have hA_Ioi_le : ∫ t in Set.Ioi (0 : ℝ), 2 * t * syrDefectA m t ≤ (3 / 2 : ℝ) * E := by
    have hrew : (fun t : ℝ => 2 * t * syrDefectA m t) =
        fun t => 2 * t * syrDefect m t + 2 * t * syrDefectB m t := by
      ext t; unfold syrDefect syrDefectA syrDefectB; ring
    have hint_D : IntegrableOn (fun t : ℝ => 2 * t * syrDefect m t) (Set.Ioi 0) volume := by
      have h1 : (fun t : ℝ => 2 * t * syrDefect m t) =
          fun t => 2 * t * syrTail (m + 1) t -
            2 * t * ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * t) := by
        ext t; unfold syrDefect; ring
      rw [h1]; exact (integral_Ioi_two_mul_syrTail (m + 1)).1.sub hint_branch_sum_Ioi.1
    rw [hrew, integral_add hint_D hint_B_Ioi_int, hint_D_Ioi]
    linarith
  -- Part 4: Exact `ℝ` exponential-substitution integrals for `syrR m`, `|syrR m|`, and `max (syrR m) 0`
  have hint_max_exp : Integrable (fun u : ℝ => Real.exp (2 * u) * syrMaxTail m (Real.exp u)) volume := by
    have hrew : (fun u : ℝ => Real.exp (2 * u) * syrMaxTail m (Real.exp u)) =
        fun u => ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
          if Real.exp u < syrMaxBranch m x then Real.exp (2 * u) else 0 := by
      ext u; unfold syrMaxTail
      rw [← Finset.sum_boole, mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hrew]
    exact (integrable_finsetSum Finset.univ fun x _ =>
      (integral_exp_two_mul_indicator_lt (syrMaxBranch_nonneg m x)).1).const_mul _
  have hint_branch_exp :
      Integrable (fun u : ℝ => Real.exp (2 * u) *
          ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * Real.exp u)) volume ∧
      ∫ u : ℝ, Real.exp (2 * u) *
          ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * Real.exp u) =
        (1 / 2 : ℝ) * syrL2Sq 3 (1 / 2) m := by
    let ga : ℕ → ℝ → ℝ := fun a u =>
      ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
        if Real.exp u < syrBranch m a x then Real.exp (2 * u) else 0
    have hga_nn : ∀ a u, 0 ≤ ga a u := fun a u =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)
    have hga_int : ∀ a : ℕ, Integrable (ga a) volume := fun a =>
      (integrable_finsetSum Finset.univ fun x _ =>
        (integral_exp_two_mul_indicator_lt (syrBranch_nonneg m a x)).1).const_mul _
    have hga_val : ∀ a : ℕ, ∫ u : ℝ, ga a u =
        (1 / 2 : ℝ) * (((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)), (syrBranch m a x) ^ 2) := by
      intro a
      dsimp only [ga]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ =>
        (integral_exp_two_mul_indicator_lt (syrBranch_nonneg m a x)).1]
      simp_rw [(integral_exp_two_mul_indicator_lt (syrBranch_nonneg m a _)).2, ← Finset.mul_sum]
      ring
    have hsum_val : Summable (fun a : ℕ => ∫ u : ℝ, ga a u) := by
      simp_rw [hga_val, sum_sq_syrBranch_eq]
      have hsimp : (fun a : ℕ => (1 / 2 : ℝ) * (((3 : ℝ) ^ (m + 1))⁻¹ *
          (((3 : ℝ) ^ (m + 1)) * stepWeight a * syrL2Sq 3 (1 / 2) m))) =
          fun a => (1 / 2 : ℝ) * (stepWeight a * syrL2Sq 3 (1 / 2) m) := by
        ext a; field_simp
      rw [hsimp]; exact (summable_stepWeight.mul_right _).mul_left _
    have hsum_norm : Summable (fun a : ℕ => ∫ u : ℝ, ‖ga a u‖) := by
      have heq : (fun a : ℕ => ∫ u : ℝ, ‖ga a u‖) = fun a => ∫ u : ℝ, ga a u := by
        ext a; exact integral_congr_ae (Eventually.of_forall fun u => Real.norm_of_nonneg (hga_nn a u))
      rw [heq]; exact hsum_val
    have heq_fn :
        (fun u : ℝ => Real.exp (2 * u) *
            ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * Real.exp u)) =
          fun u : ℝ => ∑' a : ℕ, ga a u := by
      ext u
      rw [← tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [← syrBranch_tail_eq_third_syrTail m a (Real.exp_pos u).le]
      dsimp only [ga]
      rw [← Finset.sum_boole, mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [heq_fn]
    refine ⟨integrable_tsum_of_nonneg_of_summable_integral hga_nn hga_int hsum_val, ?_⟩
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hga_int hsum_norm]
    simp_rw [hga_val, tsum_mul_left]
    rw [Summable.tsum_finsetSum fun x _ => summable_sq_syrBranch m x,
        avg_tsum_sq_syrBranch_eq_syrL2Sq m]
  have hint_R : Integrable (syrR m) volume := by
    have hrew : syrR m = fun u => syrZ (m + 1) u -
        Real.exp (2 * u) * ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * Real.exp u) := by
      ext u; unfold syrR syrZ syrDefect; ring
    rw [hrew]; exact (integral_syrZ (m + 1)).1.sub hint_branch_exp.1
  have hR_val : ∫ u : ℝ, syrR m u = (1 / 2 : ℝ) * E := by
    have hrew : syrR m = fun u => syrZ (m + 1) u -
        Real.exp (2 * u) * ∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * Real.exp u) := by
      ext u; unfold syrR syrZ syrDefect; ring
    rw [hrew, integral_sub (integral_syrZ (m + 1)).1 hint_branch_exp.1,
        (integral_syrZ (m + 1)).2, hint_branch_exp.2]
    dsimp only [E]; ring
  have hint_B_exp : Integrable (fun u : ℝ => Real.exp (2 * u) * syrDefectB m (Real.exp u)) volume := by
    have hrew : (fun u : ℝ => Real.exp (2 * u) * syrDefectB m (Real.exp u)) =
        fun u => Real.exp (2 * u) * (∑' a : ℕ, (1 / 3 : ℝ) * syrTail m (((2 : ℝ) ^ (a + 1) / 3) * Real.exp u)) -
          Real.exp (2 * u) * syrMaxTail m (Real.exp u) := by
      ext u; unfold syrDefectB; ring
    rw [hrew]; exact hint_branch_exp.1.sub hint_max_exp
  have hint_A_exp : Integrable (fun u : ℝ => Real.exp (2 * u) * syrDefectA m (Real.exp u)) volume := by
    have hrew : (fun u : ℝ => Real.exp (2 * u) * syrDefectA m (Real.exp u)) =
        fun u => syrR m u + Real.exp (2 * u) * syrDefectB m (Real.exp u) := by
      ext u; unfold syrR syrDefect syrDefectA syrDefectB; ring
    rw [hrew]; exact hint_R.add hint_B_exp
  have hB_exp_le : ∫ u : ℝ, Real.exp (2 * u) * syrDefectB m (Real.exp u) ≤ (1 / 4 : ℝ) * E := by
    let hx : ZMod (3 ^ (m + 1)) → ℕ × ℕ → ℝ → ℝ := fun x p u =>
      if p.1 ≠ p.2 ∧ Real.exp u < min (syrBranch m p.1 x) (syrBranch m p.2 x) then Real.exp (2 * u) else 0
    have hhx_nn : ∀ x p u, 0 ≤ hx x p u := fun x p u => by
      dsimp only [hx]; split_ifs <;> positivity
    have hhx_int : ∀ x p, Integrable (hx x p) volume := by
      intro x p
      by_cases hp : p.1 ≠ p.2
      · have heq : hx x p = fun u => if Real.exp u < min (syrBranch m p.1 x) (syrBranch m p.2 x) then Real.exp (2 * u) else 0 := by
          ext u; simp [hx, hp]
        rw [heq]
        exact (integral_exp_two_mul_indicator_lt
          (le_min (syrBranch_nonneg m p.1 x) (syrBranch_nonneg m p.2 x))).1
      · have heq : hx x p = fun _ => 0 := by ext u; simp [hx, hp]
        rw [heq]; exact integrable_zero _ _ _
    have hhx_val : ∀ x p, ∫ u : ℝ, hx x p u ≤
        (1 / 2 : ℝ) * (if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) := by
      intro x p
      by_cases hp : p.1 ≠ p.2
      · rw [ite_eq_left hp]
        have heq : hx x p =
            fun u => if Real.exp u < min (syrBranch m p.1 x) (syrBranch m p.2 x) then Real.exp (2 * u) else 0 := by
          ext u; simp [hx, hp]
        rw [heq, (integral_exp_two_mul_indicator_lt
              (le_min (syrBranch_nonneg m p.1 x) (syrBranch_nonneg m p.2 x))).2]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 : min (syrBranch m p.1 x) (syrBranch m p.2 x) ≤ syrBranch m p.1 x := min_le_left _ _
        have h2 : min (syrBranch m p.1 x) (syrBranch m p.2 x) ≤ syrBranch m p.2 x := min_le_right _ _
        have hnn : 0 ≤ min (syrBranch m p.1 x) (syrBranch m p.2 x) :=
          le_min (syrBranch_nonneg m p.1 x) (syrBranch_nonneg m p.2 x)
        rw [sq]; exact mul_le_mul h1 h2 hnn (syrBranch_nonneg m p.1 x)
      · rw [ite_eq_right hp, mul_zero]
        have heq : hx x p = fun _ => 0 := by ext u; simp [hx, hp]
        rw [heq, integral_zero]
    have hsum_off : ∀ x, Summable (fun p : ℕ × ℕ =>
        if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) := by
      intro x
      have hs := summable_syrBranch m x
      have hs2 := Summable.mul_of_nonneg hs hs (fun a => syrBranch_nonneg m a x) (fun a => syrBranch_nonneg m a x)
      exact Summable.of_nonneg_of_le
        (fun p => by split_ifs; exact mul_nonneg (syrBranch_nonneg _ _ _) (syrBranch_nonneg _ _ _); exact le_rfl)
        (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (syrBranch_nonneg _ _ _) (syrBranch_nonneg _ _ _))
        hs2
    have hsum_x : ∀ x, Summable (fun p : ℕ × ℕ => ∫ u : ℝ, hx x p u) := fun x =>
      Summable.of_nonneg_of_le (fun p => integral_nonneg (hhx_nn x p)) (hhx_val x)
        ((hsum_off x).mul_left _)
    have hsum_xn : ∀ x, Summable (fun p : ℕ × ℕ => ∫ u : ℝ, ‖hx x p u‖) := fun x => by
      have heq : (fun p : ℕ × ℕ => ∫ u : ℝ, ‖hx x p u‖) = fun p => ∫ u : ℝ, hx x p u := by
        ext p; exact integral_congr_ae (Eventually.of_forall fun u => Real.norm_of_nonneg (hhx_nn x p u))
      rw [heq]; exact hsum_x x
    have hHx_int : ∀ x, Integrable (fun u => ∑' p : ℕ × ℕ, hx x p u) volume := fun x =>
      integrable_tsum_of_nonneg_of_summable_integral (hhx_nn x) (hhx_int x) (hsum_x x)
    have hHx_val : ∀ x, ∫ u : ℝ, (∑' p : ℕ × ℕ, hx x p u) ≤
        (1 / 2 : ℝ) * ∑' p : ℕ × ℕ, if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0 := fun x => by
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (hhx_int x) (hsum_xn x), ← tsum_mul_left]
      exact Summable.tsum_le_tsum (hhx_val x) (hsum_x x) ((hsum_off x).mul_left _)
    let U : ℝ → ℝ := fun u => ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
      (1 / 2 : ℝ) * ∑' p : ℕ × ℕ, hx x p u
    have hU_int : Integrable U volume :=
      (integrable_finsetSum Finset.univ fun x _ => (hHx_int x).const_mul _).const_mul _
    have hmono : ∀ u : ℝ, Real.exp (2 * u) * syrDefectB m (Real.exp u) ≤ U u := by
      intro u
      have hpt := mul_le_mul_of_nonneg_left (syrDefectB_pointwise_le m (Real.exp_pos u))
        (Real.exp_pos (2 * u)).le
      refine hpt.trans_eq ?_
      dsimp only [U]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1; refine tsum_congr fun p => by dsimp only [hx]; split_ifs <;> ring
    calc ∫ u : ℝ, Real.exp (2 * u) * syrDefectB m (Real.exp u)
        ≤ ∫ u : ℝ, U u := integral_mono hint_B_exp hU_int hmono
      _ = ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
            (1 / 2 : ℝ) * ∫ u : ℝ, (∑' p : ℕ × ℕ, hx x p u) := by
          dsimp only [U]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ => (hHx_int x).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun x _ => integral_const_mul _ _
      _ ≤ ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)),
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑' p : ℕ × ℕ,
              if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hHx_val x) (by norm_num)) (by positivity)
      _ = (1 / 4 : ℝ) * E := by
          have hrew : ∀ x : ZMod (3 ^ (m + 1)),
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑' p : ℕ × ℕ,
                if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0) =
              (1 / 4 : ℝ) * ∑' p : ℕ × ℕ,
                if p.1 ≠ p.2 then syrBranch m p.1 x * syrBranch m p.2 x else 0 := fun _ => by ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [mul_left_comm, avg_tsum_offdiag_syrBranch_eq_diff m]
  have hA_exp_le : ∫ u : ℝ, Real.exp (2 * u) * syrDefectA m (Real.exp u) ≤ (3 / 4 : ℝ) * E := by
    have hrew : (fun u : ℝ => Real.exp (2 * u) * syrDefectA m (Real.exp u)) =
        fun u => syrR m u + Real.exp (2 * u) * syrDefectB m (Real.exp u) := by
      ext u; unfold syrR syrDefect syrDefectA syrDefectB; ring
    rw [hrew, integral_add hint_R hint_B_exp, hR_val]
    linarith
  have hint_R_pos : Integrable (fun u : ℝ => max (syrR m u) 0) volume :=
    hint_R.sup (integrable_zero _ _ _)
  have hR_abs_le : ∫ u : ℝ, |syrR m u| ≤ E := by
    have hpt : ∀ u : ℝ, |syrR m u| ≤
        Real.exp (2 * u) * syrDefectA m (Real.exp u) +
          Real.exp (2 * u) * syrDefectB m (Real.exp u) := by
      intro u
      have hd := hdecomp (Real.exp u) (Real.exp_pos u)
      unfold syrR
      rw [hd.2.2, abs_mul, abs_of_pos (Real.exp_pos (2 * u))]
      have habs : |syrDefectA m (Real.exp u) - syrDefectB m (Real.exp u)| ≤
          syrDefectA m (Real.exp u) + syrDefectB m (Real.exp u) := by
        rw [abs_le]; constructor <;> linarith [hd.1, hd.2.1]
      nlinarith [Real.exp_pos (2 * u)]
    calc ∫ u : ℝ, |syrR m u|
        ≤ ∫ u : ℝ, (Real.exp (2 * u) * syrDefectA m (Real.exp u) +
            Real.exp (2 * u) * syrDefectB m (Real.exp u)) :=
          integral_mono hint_R.abs (hint_A_exp.add hint_B_exp) hpt
      _ = (∫ u : ℝ, Real.exp (2 * u) * syrDefectA m (Real.exp u)) +
            ∫ u : ℝ, Real.exp (2 * u) * syrDefectB m (Real.exp u) :=
          integral_add hint_A_exp hint_B_exp
      _ ≤ (3 / 4 : ℝ) * E + (1 / 4 : ℝ) * E := add_le_add hA_exp_le hB_exp_le
      _ = E := by ring
  have hR_pos_le : ∫ u : ℝ, max (syrR m u) 0 ≤ (3 / 4 : ℝ) * E := by
    have hpt : ∀ u : ℝ, max (syrR m u) 0 ≤ Real.exp (2 * u) * syrDefectA m (Real.exp u) := by
      intro u
      have hd := hdecomp (Real.exp u) (Real.exp_pos u)
      unfold syrR
      rw [hd.2.2]
      refine max_le ?_ (mul_nonneg (Real.exp_pos _).le hd.1)
      nlinarith [Real.exp_pos (2 * u), hd.2.1]
    exact (integral_mono hint_R_pos hint_A_exp hpt).trans hA_exp_le
  exact ⟨hE_eq, hrecZ, hdecomp, hB_Ioi_le, hA_Ioi_le, hint_D_Ioi, hint_R, hint_R_pos,
    hR_abs_le, hR_pos_le⟩

end Pillar1AFiniteBonferroni

/-! ============================================================================================
## PILLAR 1B: Exact Zero-Blackwell Goldie-Smoothing Renewal Theorem (Wave 256B Thm 1B)
============================================================================================ -/

section Pillar1BZeroBlackwellGoldie

/-- Discrete `k`-step random-walk product weight `∏_{i < k} stepWeight (w i)`. -/
noncomputable def walkWeight (k : ℕ) (w : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, stepWeight (w i)

/-- Discrete `k`-step random-walk displacement `S_k(w) = ∑_{i < k} stepVal (w i)`. -/
noncomputable def walkSum (k : ℕ) (w : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k, stepVal (w i)

/-- Discrete renewal potential `U(I) = ∑_{k ≥ 0} P(S_k ∈ I)` on any set `I ⊆ ℝ`. -/
noncomputable def renewalPotential (I : Set ℝ) : ℝ :=
  ∑' k : ℕ, ∑' w : Fin k → ℕ, if walkSum k w ∈ I then walkWeight k w else 0

/-- Goldie exponential smoothing `(\widetilde{F}_1)(u) = ∫_{-∞}^u e^{-(u - v)} F(v) dv`. -/
noncomputable def goldieSmooth (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in Set.Iic u, Real.exp (-(u - v)) * F v

/-- Explicit closed-form Zero-Blackwell Weak-`L^2` constant at `(α, h, λ) = (1, 1, 1/2)`:
`C_G = (9 / 4) * (e / (1 - e^{-1})) * (e^{1/2} / (1 - alphaP 3 (1/2) (3/2))) ≈ 302.6437 < 302.65 < 303`. -/
noncomputable def goldieConst : ℝ :=
  (9 / 4 : ℝ) * (Real.exp 1 / (1 - Real.exp (-1))) *
    (Real.exp (1 / 2) / (1 - alphaP 3 (1 / 2) (3 / 2)))

lemma walkWeight_nonneg (k : ℕ) (w : Fin k → ℕ) : 0 ≤ walkWeight k w :=
  Finset.prod_nonneg fun i _ => stepWeight_nonneg (w i)

/-- Exact single-step exponential-moment formula `stepWeight a * exp(-λ * stepVal a)`. -/
private lemma stepWeight_mul_exp_eq (lam : ℝ) (a : ℕ) :
    stepWeight a * Real.exp (-lam * stepVal a) =
      ((3 : ℝ) ^ (1 - lam) * (2 : ℝ) ^ (lam - 2)) * ((2 : ℝ) ^ (lam - 2)) ^ a := by
  unfold stepWeight stepVal
  have hexp : Real.exp (-lam * (Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2)) =
      (3 : ℝ) ^ (-lam) * (2 : ℝ) ^ (lam * ((a + 1 : ℕ) : ℝ)) := by
    rw [show -lam * (Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2) =
        (-lam) * Real.log 3 + (lam * ((a + 1 : ℕ) : ℝ)) * Real.log 2 by ring,
        Real.exp_add, mul_comm (-lam), mul_comm (lam * _),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hexp]
  have h4 : (4 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (2 * ((a + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (4 : ℝ), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (3 : ℝ) * (3 : ℝ) ^ (-lam) = (3 : ℝ) ^ (1 - lam) := by
    rw [show (3 : ℝ) * (3 : ℝ) ^ (-lam) = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-lam) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num), sub_eq_add_neg]
  have h2a : ((2 : ℝ) ^ (lam - 2)) ^ a = (2 : ℝ) ^ ((lam - 2) * (a : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (lam - 2)) a, ← Real.rpow_mul (by norm_num)]
  have h2tot : (2 : ℝ) ^ (lam * ((a + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (2 * ((a + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (lam - 2) * (2 : ℝ) ^ ((lam - 2) * (a : ℝ)) := by
    rw [← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  rw [h4, h2a]
  calc (3 : ℝ) / (2 : ℝ) ^ (2 * ((a + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ (-lam) * (2 : ℝ) ^ (lam * ((a + 1 : ℕ) : ℝ)))
      = ((3 : ℝ) * (3 : ℝ) ^ (-lam)) * ((2 : ℝ) ^ (lam * ((a + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (2 * ((a + 1 : ℕ) : ℝ))) := by ring
    _ = (3 : ℝ) ^ (1 - lam) * ((2 : ℝ) ^ (lam - 2) * (2 : ℝ) ^ ((lam - 2) * (a : ℝ))) := by rw [h3, h2tot]
    _ = (3 : ℝ) ^ (1 - lam) * (2 : ℝ) ^ (lam - 2) * (2 : ℝ) ^ ((lam - 2) * (a : ℝ)) := by ring

lemma summable_walkWeight_mul_exp (k : ℕ) {lam : ℝ} (_hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Summable (fun w : Fin k → ℕ => walkWeight k w * Real.exp (-lam * walkSum k w)) ∧
    ∑' w : Fin k → ℕ, walkWeight k w * Real.exp (-lam * walkSum k w) =
      (∑' a : ℕ, stepWeight a * Real.exp (-lam * stepVal a)) ^ k := by
  have h1_sum : Summable (fun a : ℕ => stepWeight a * Real.exp (-lam * stepVal a)) := by
    have hrew : (fun a : ℕ => stepWeight a * Real.exp (-lam * stepVal a)) =
        fun a => ((3 : ℝ) ^ (1 - lam) * (2 : ℝ) ^ (lam - 2)) * ((2 : ℝ) ^ (lam - 2)) ^ a :=
      funext (stepWeight_mul_exp_eq lam)
    rw [hrew]
    have hr_lt : (2 : ℝ) ^ (lam - 2) < 1 := by
      have : (2 : ℝ) ^ (lam - 2) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt).mul_left _
  induction k with
  | zero =>
    have huniq : ∀ w : Fin 0 → ℕ, w = Fin.elim0 := fun w => funext fun i => i.elim0
    refine ⟨summable_of_ne_finset_zero (s := {Fin.elim0}) (fun w hw => absurd (huniq w) (by simpa using hw)), ?_⟩
    rw [tsum_eq_single Fin.elim0 (fun w hw => absurd (huniq w) hw)]
    simp [walkWeight, walkSum]
  | succ k ih =>
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
        invFun := fun w => (w 0, Fin.tail w)
        left_inv := fun ⟨a, v⟩ => Prod.ext
          (Fin.cons_zero (α := fun _ => ℕ) a v)
          (funext fun i => Fin.cons_succ (α := fun _ => ℕ) a v i)
        right_inv := fun w => funext fun i => Fin.cases
          (Fin.cons_zero (α := fun _ => ℕ) (w 0) (Fin.tail w))
          (fun j => Fin.cons_succ (α := fun _ => ℕ) (w 0) (Fin.tail w) j) i }
    have hfact : ∀ p : ℕ × (Fin k → ℕ),
        walkWeight (k + 1) (e p) * Real.exp (-lam * walkSum (k + 1) (e p)) =
          (stepWeight p.1 * Real.exp (-lam * stepVal p.1)) *
            (walkWeight k p.2 * Real.exp (-lam * walkSum k p.2)) := by
      rintro ⟨a, v⟩
      change walkWeight (k + 1) (Fin.cons (α := fun _ => ℕ) a v) *
          Real.exp (-lam * walkSum (k + 1) (Fin.cons (α := fun _ => ℕ) a v)) = _
      unfold walkWeight walkSum
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_add, Real.exp_add]; ring
    have hprod : Summable (fun p : ℕ × (Fin k → ℕ) =>
        (stepWeight p.1 * Real.exp (-lam * stepVal p.1)) *
          (walkWeight k p.2 * Real.exp (-lam * walkSum k p.2))) :=
      Summable.mul_of_nonneg
        (f := fun a : ℕ => stepWeight a * Real.exp (-lam * stepVal a))
        (g := fun v : Fin k → ℕ => walkWeight k v * Real.exp (-lam * walkSum k v))
        h1_sum ih.1
        (fun a => mul_nonneg (stepWeight_nonneg a) (Real.exp_pos _).le)
        (fun v => mul_nonneg (walkWeight_nonneg k v) (Real.exp_pos _).le)
    have hsum_e : Summable (fun p : ℕ × (Fin k → ℕ) =>
        walkWeight (k + 1) (e p) * Real.exp (-lam * walkSum (k + 1) (e p))) :=
      hprod.congr fun p => (hfact p).symm
    have hsum_main : Summable (fun w : Fin (k + 1) → ℕ =>
        walkWeight (k + 1) w * Real.exp (-lam * walkSum (k + 1) w)) :=
      (Equiv.summable_iff e (f := fun w => walkWeight (k + 1) w * Real.exp (-lam * walkSum (k + 1) w))).mp hsum_e
    refine ⟨hsum_main, ?_⟩
    have htsum_e :
        (∑' w : Fin (k + 1) → ℕ, walkWeight (k + 1) w * Real.exp (-lam * walkSum (k + 1) w)) =
          ∑' p : ℕ × (Fin k → ℕ), walkWeight (k + 1) (e p) * Real.exp (-lam * walkSum (k + 1) (e p)) :=
      (Equiv.tsum_eq e (fun w => walkWeight (k + 1) w * Real.exp (-lam * walkSum (k + 1) w))).symm
    have htsum_eq : (∑' p : ℕ × (Fin k → ℕ), walkWeight (k + 1) (e p) * Real.exp (-lam * walkSum (k + 1) (e p))) =
        ∑' p : ℕ × (Fin k → ℕ), (stepWeight p.1 * Real.exp (-lam * stepVal p.1)) *
          (walkWeight k p.2 * Real.exp (-lam * walkSum k p.2)) :=
      tsum_congr hfact
    rw [htsum_e, htsum_eq,
        ← h1_sum.tsum_mul_tsum (g := fun v : Fin k → ℕ => walkWeight k v * Real.exp (-lam * walkSum k v)) ih.1 hprod,
        ih.2, pow_succ']

lemma summable_walkWeight (k : ℕ) : Summable (walkWeight k) := by
  have h := (summable_walkWeight_mul_exp k (lam := 0) le_rfl (by norm_num)).1
  simpa using h

lemma tsum_walkWeight (k : ℕ) : ∑' w : Fin k → ℕ, walkWeight k w = 1 := by
  have h := (summable_walkWeight_mul_exp k (lam := 0) le_rfl (by norm_num)).2
  simpa [tsum_stepWeight] using h

lemma alphaP_three_half_lt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    alphaP 3 (1 / 2) p < 1 := by
  have hp0 : 0 < p := by linarith
  have h2p_gt : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith
  have hrew : alphaP 3 (1 / 2) p = (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := by
    unfold alphaP
    have h12 : (1 - (1 / 2 : ℝ)) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    have h12' : ((1 / 2 : ℝ)) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num)]
    rw [h12, h12']
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    have h3cast : ((3 : ℕ) : ℝ) ^ (p - 1) = (3 : ℝ) ^ (p - 1) := by norm_num
    rw [h3cast]
    field_simp [h2p_ne, hden_pos.ne']
  rw [hrew, div_lt_one hden_pos]
  -- Strict convexity of `exp` gives `(1/3)(3/2)^p + (1/2)^p < 1` for `p ∈ (1, 2)`
  have ha : 0 < 2 - p := by linarith
  have hb : 0 < p - 1 := by linarith
  have hab : (2 - p) + (p - 1) = 1 := by ring
  have hl32 : Real.log ((3 : ℝ) / 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hl12 : Real.log ((1 : ℝ) / 2) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have hc1 := strictConvexOn_exp.2 (Set.mem_univ (1 * Real.log ((3 : ℝ) / 2)))
    (Set.mem_univ (2 * Real.log ((3 : ℝ) / 2))) (by intro h; apply hl32; linarith) ha hb hab
  have hc2 := strictConvexOn_exp.2 (Set.mem_univ (1 * Real.log ((1 : ℝ) / 2)))
    (Set.mem_univ (2 * Real.log ((1 : ℝ) / 2))) (by intro h; apply hl12; linarith) ha hb hab
  simp only [smul_eq_mul] at hc1 hc2
  have he1 : Real.exp ((2 - p) * (1 * Real.log ((3 : ℝ) / 2)) + (p - 1) * (2 * Real.log ((3 : ℝ) / 2))) =
      ((3 : ℝ) / 2) ^ p := by
    rw [show (2 - p) * (1 * Real.log ((3 : ℝ) / 2)) + (p - 1) * (2 * Real.log ((3 : ℝ) / 2)) =
        Real.log ((3 : ℝ) / 2) * p by ring, ← Real.rpow_def_of_pos (by norm_num)]
  have he2 : Real.exp ((2 - p) * (1 * Real.log ((1 : ℝ) / 2)) + (p - 1) * (2 * Real.log ((1 : ℝ) / 2))) =
      ((1 : ℝ) / 2) ^ p := by
    rw [show (2 - p) * (1 * Real.log ((1 : ℝ) / 2)) + (p - 1) * (2 * Real.log ((1 : ℝ) / 2)) =
        Real.log ((1 : ℝ) / 2) * p by ring, ← Real.rpow_def_of_pos (by norm_num)]
  have hr1 : Real.exp (1 * Real.log ((3 : ℝ) / 2)) = 3 / 2 ∧
      Real.exp (2 * Real.log ((3 : ℝ) / 2)) = 9 / 4 := by
    constructor
    · rw [one_mul, Real.exp_log (by norm_num)]
    · rw [show (2 : ℝ) * Real.log ((3 : ℝ) / 2) = Real.log ((3 : ℝ) / 2) + Real.log ((3 : ℝ) / 2) by ring,
          Real.exp_add, Real.exp_log (by norm_num)]; norm_num
  have hr2 : Real.exp (1 * Real.log ((1 : ℝ) / 2)) = 1 / 2 ∧
      Real.exp (2 * Real.log ((1 : ℝ) / 2)) = 1 / 4 := by
    constructor
    · rw [one_mul, Real.exp_log (by norm_num)]
    · rw [show (2 : ℝ) * Real.log ((1 : ℝ) / 2) = Real.log ((1 : ℝ) / 2) + Real.log ((1 : ℝ) / 2) by ring,
          Real.exp_add, Real.exp_log (by norm_num)]; norm_num
  rw [he1, hr1.1, hr1.2] at hc1
  rw [he2, hr2.1, hr2.2] at hc2
  have hsum_lt : (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ p + ((1 : ℝ) / 2) ^ p < 1 := by linarith
  have hmul := mul_lt_mul_of_pos_right hsum_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p)
  rw [one_mul, add_mul, mul_assoc, Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) p).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) p).ne'] at hmul
  have h3p : (1 / 3 : ℝ) * (3 : ℝ) ^ p = (3 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
  linarith

lemma alphaP_three_half_three_halves :
    alphaP 3 (1 / 2) (3 / 2) = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) := by
  unfold alphaP
  have h3cast : ((3 : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt 3 := by
    rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]; norm_num
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h12 : ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) = (2 * Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num), h2pow]
  have h1m : (1 - (1 / 2 : ℝ)) ^ ((3 : ℝ) / 2) = (2 * Real.sqrt 2)⁻¹ := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h12]
  rw [h3cast, h12, h1m]
  have h2s_pos : 0 < 2 * Real.sqrt 2 := by positivity
  have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  field_simp [h2s_pos.ne', hden_pos.ne']

/-- Exact closed-form upper bound `goldieConst < 302.65 < 303` (100% pure analytic!). -/
lemma goldieConst_lt : goldieConst < (30265 : ℝ) / 100 ∧ goldieConst < 303 := by
  have he_lo : (27182818283 : ℝ) / 10000000000 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (27182818286 : ℝ) / 10000000000 := by
    linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_half_ub : Real.exp (1 / 2) < (16487213 : ℝ) / 10000000 := by
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have h1_sub_inv_lo : (17182818283 : ℝ) / 27182818283 < 1 - Real.exp (-1) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (10000000000 : ℝ) / 27182818283 := by
      rw [inv_lt_comm₀ he_pos (by norm_num)]
      linarith
    linarith
  have hterm1 : Real.exp 1 / (1 - Real.exp (-1)) < (430026 : ℝ) / 100000 := by
    have hden_pos : 0 < 1 - Real.exp (-1) := by linarith
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hsqrt3_ub : Real.sqrt 3 < (173205081 : ℝ) / 100000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_lb : (141421356 : ℝ) / 100000000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hα_ub : alphaP 3 (1 / 2) (3 / 2) < (9472901 : ℝ) / 10000000 := by
    rw [alphaP_three_half_three_halves, div_lt_iff₀ (by linarith)]
    nlinarith
  have hterm2 : Real.exp (1 / 2) / (1 - alphaP 3 (1 / 2) (3 / 2)) < (312792 : ℝ) / 10000 := by
    have hden_pos : 0 < 1 - alphaP 3 (1 / 2) (3 / 2) := by linarith
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have h1 : goldieConst < (30265 : ℝ) / 100 := by
    unfold goldieConst
    have ht1_pos : 0 < Real.exp 1 / (1 - Real.exp (-1)) := div_pos he_pos (by linarith)
    have ht2_pos : 0 < Real.exp (1 / 2) / (1 - alphaP 3 (1 / 2) (3 / 2)) :=
      div_pos (Real.exp_pos _) (by linarith)
    nlinarith
  exact ⟨h1, by linarith⟩

/-- Prefix of a discrete walk word `w : Fin n → ℕ` of length `k ≤ n`. -/
private def walkPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : Fin n → ℕ) : Fin k → ℕ :=
  fun i => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Suffix of a discrete walk word `w : Fin n → ℕ` after length `k ≤ n`. -/
private def walkSuffix {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : Fin n → ℕ) : Fin (n - k) → ℕ :=
  fun i => w ⟨k + i.1, by omega⟩

/-- First-entry event: `S_k(u) ∈ I` and `S_j(prefix_j u) ∉ I` for all `j < k`. -/
private def firstHit (I : Set ℝ) (k : ℕ) (u : Fin k → ℕ) : Prop :=
  walkSum k u ∈ I ∧ ∀ j : ℕ, (hj : j < k) → walkSum j (walkPrefix j hj.le u) ∉ I

/-- **Pillar 1, Theorem 2 (`theorem_walk_mgf_and_first_entry_potential`):**
Exact MGF contraction & 3-line first-entry stopping-time bound on `renewalPotential`
(Wave 256B Thm 1B Steps 1–2, ZERO `ProbabilityTheory` black boxes):
1. For every `λ ∈ (0, 1)`, `∑' a, stepWeight a * exp(-λ * stepVal a) = alphaP 3 (1/2) (2 - λ) < 1`;
2. `alphaP 3 (1/2) (3/2) = √3 / (2√2 - 1) < 1`;
3. For every `x : ℝ`, `h > 0`, and `λ ∈ (0, 1)`:
   `renewalPotential (Set.Icc x (x + h)) ≤ renewalPotential (Set.Icc (-h) h)` AND
   `renewalPotential (Set.Icc (-h) h) ≤ exp(λ * h) / (1 - alphaP 3 (1/2) (2 - λ))`. -/
theorem theorem_walk_mgf_and_first_entry_potential :
    (∀ lam : ℝ, 0 < lam → lam < 1 →
      (∑' a : ℕ, stepWeight a * Real.exp (-lam * stepVal a) = alphaP 3 (1 / 2) (2 - lam)) ∧
      alphaP 3 (1 / 2) (2 - lam) < 1) ∧
    (alphaP 3 (1 / 2) (3 / 2) = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) ∧
      alphaP 3 (1 / 2) (3 / 2) < 1) ∧
    (∀ (x h lam : ℝ), 0 < h → 0 < lam → lam < 1 →
      renewalPotential (Set.Icc x (x + h)) ≤ renewalPotential (Set.Icc (-h) h) ∧
      renewalPotential (Set.Icc (-h) h) ≤ Real.exp (lam * h) / (1 - alphaP 3 (1 / 2) (2 - lam))) := by
  have hmgf : ∀ lam : ℝ, 0 < lam → lam < 1 →
      (∑' a : ℕ, stepWeight a * Real.exp (-lam * stepVal a) = alphaP 3 (1 / 2) (2 - lam)) ∧
      alphaP 3 (1 / 2) (2 - lam) < 1 := by
    intro lam hlam0 hlam1
    have hrew : (fun a : ℕ => stepWeight a * Real.exp (-lam * stepVal a)) =
        fun a => ((3 : ℝ) ^ (1 - lam) * (2 : ℝ) ^ (lam - 2)) * ((2 : ℝ) ^ (lam - 2)) ^ a :=
      funext (stepWeight_mul_exp_eq lam)
    have hr_lt : (2 : ℝ) ^ (lam - 2) < 1 := by
      have : (2 : ℝ) ^ (lam - 2) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    refine ⟨?_, alphaP_three_half_lt_one (by linarith) (by linarith)⟩
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt]
    unfold alphaP
    have h3cast : ((3 : ℕ) : ℝ) ^ (2 - lam - 1) = (3 : ℝ) ^ (1 - lam) := by
      norm_num; congr 1; ring
    have h12 : ((1 : ℝ) / 2) ^ (2 - lam) = (2 : ℝ) ^ (lam - 2) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
    have h1m : (1 - (1 / 2 : ℝ)) ^ (2 - lam) = (2 : ℝ) ^ (lam - 2) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h12]
    rw [h3cast, h12, h1m]; ring
  -- Helper: Chernoff bound for `renewalPotential (Set.Icc (-h) h)`
  have hchernoff : ∀ (h lam : ℝ), 0 < h → 0 < lam → lam < 1 →
      Summable (fun k : ℕ => ∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0) ∧
      renewalPotential (Set.Icc (-h) h) ≤ Real.exp (lam * h) / (1 - alphaP 3 (1 / 2) (2 - lam)) := by
    intro h lam hh hlam0 hlam1
    set α := alphaP 3 (1 / 2) (2 - lam)
    have hα_nn : 0 ≤ α := (alphaP_pos (by norm_num) half_pos half_lt_one (by linarith)).le
    have hα_lt : α < 1 := (hmgf lam hlam0 hlam1).2
    have hk_le : ∀ k : ℕ,
        (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0) ≤
          Real.exp (lam * h) * α ^ k := by
      intro k
      have hms := summable_walkWeight_mul_exp k hlam0.le hlam1
      have hterm : ∀ w : Fin k → ℕ,
          (if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0) ≤
            Real.exp (lam * h) * (walkWeight k w * Real.exp (-lam * walkSum k w)) := by
        intro w
        by_cases hw : walkSum k w ∈ Set.Icc (-h) h
        · rw [ite_eq_left hw]
          have h1 : 1 ≤ Real.exp (lam * h) * Real.exp (-lam * walkSum k w) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            have hle : walkSum k w ≤ h := hw.2
            nlinarith
          have hm := mul_le_mul_of_nonneg_left h1 (walkWeight_nonneg k w)
          linarith
        · rw [ite_eq_right hw]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (walkWeight_nonneg k w) (Real.exp_pos _).le)
      have hsum_lhs : Summable (fun w : Fin k → ℕ =>
          if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0) :=
        Summable.of_nonneg_of_le (fun w => by split_ifs; exact walkWeight_nonneg k w; exact le_rfl)
          hterm (hms.1.mul_left _)
      calc (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0)
          ≤ ∑' w : Fin k → ℕ, Real.exp (lam * h) * (walkWeight k w * Real.exp (-lam * walkSum k w)) :=
            Summable.tsum_le_tsum hterm hsum_lhs (hms.1.mul_left _)
        _ = Real.exp (lam * h) * (∑' a : ℕ, stepWeight a * Real.exp (-lam * stepVal a)) ^ k := by
            rw [tsum_mul_left, hms.2]
        _ = Real.exp (lam * h) * α ^ k := by rw [(hmgf lam hlam0 hlam1).1]
    have hsum_rhs : Summable (fun k : ℕ => Real.exp (lam * h) * α ^ k) :=
      (summable_geometric_of_lt_one hα_nn hα_lt).mul_left _
    have hsum_lhs : Summable (fun k : ℕ =>
        ∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0) :=
      Summable.of_nonneg_of_le (fun k => tsum_nonneg fun w => by split_ifs; exact walkWeight_nonneg k w; exact le_rfl)
        hk_le hsum_rhs
    refine ⟨hsum_lhs, ?_⟩
    unfold renewalPotential
    have hcongr_ite : (∑' k : ℕ, ∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0) =
        ∑' k : ℕ, ∑' w : Fin k → ℕ, @ite ℝ (walkSum k w ∈ Set.Icc (-h) h) (Classical.propDecidable _) (walkWeight k w) 0 :=
      tsum_congr fun k => tsum_congr fun w => by congr 1
    calc (∑' k : ℕ, ∑' w : Fin k → ℕ, @ite ℝ (walkSum k w ∈ Set.Icc (-h) h) (Classical.propDecidable _) (walkWeight k w) 0)
        = ∑' k : ℕ, ∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (-h) h then walkWeight k w else 0 := hcongr_ite.symm
      _ ≤ ∑' k : ℕ, Real.exp (lam * h) * α ^ k := Summable.tsum_le_tsum hk_le hsum_lhs hsum_rhs
      _ = Real.exp (lam * h) / (1 - α) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hα_nn hα_lt, div_eq_mul_inv]
  -- Helper: 3-line first-entry stopping time bound `U([x, x+h]) ≤ U([-h, h])`
  have hfirst_entry : ∀ (x h lam : ℝ), 0 < h → 0 < lam → lam < 1 →
      renewalPotential (Set.Icc x (x + h)) ≤ renewalPotential (Set.Icc (-h) h) := by
    intro x h lam hh hlam0 hlam1
    set I : Set ℝ := Set.Icc x (x + h)
    let hitProb : ℕ → ℝ := fun k =>
      ∑' u : Fin k → ℕ, if firstHit I k u then walkWeight k u else 0
    let retProb : ℕ → ℝ := fun j =>
      ∑' v : Fin j → ℕ, if walkSum j v ∈ Set.Icc (-h) h then walkWeight j v else 0
    have hhit_nn : ∀ k, 0 ≤ hitProb k := fun k =>
      tsum_nonneg fun u => by split_ifs; exact walkWeight_nonneg k u; exact le_rfl
    have hret_nn : ∀ j, 0 ≤ retProb j := fun j =>
      tsum_nonneg fun v => by split_ifs; exact walkWeight_nonneg j v; exact le_rfl
    have hret_sum : Summable retProb := (hchernoff h lam hh hlam0 hlam1).1
    -- Split `Fin n → ℕ` into `(Fin k → ℕ) × (Fin (n - k) → ℕ)` for `k ≤ n`
    have hsplit_eq : ∀ (n k : ℕ) (hk : k ≤ n),
        ∃ e : ((Fin k → ℕ) × (Fin (n - k) → ℕ)) ≃ (Fin n → ℕ),
          (∀ p, walkPrefix k hk (e p) = p.1 ∧ walkSuffix k hk (e p) = p.2 ∧
            walkWeight n (e p) = walkWeight k p.1 * walkWeight (n - k) p.2 ∧
            walkSum n (e p) = walkSum k p.1 + walkSum (n - k) p.2) := by
      intro n k hk
      let e : ((Fin k → ℕ) × (Fin (n - k) → ℕ)) ≃ (Fin n → ℕ) :=
        { toFun := fun p i =>
            if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩
          invFun := fun w => (walkPrefix k hk w, walkSuffix k hk w)
          left_inv := fun ⟨u, v⟩ => Prod.ext
            (funext fun i => by
              change (if hi : i.1 < k then u ⟨i.1, hi⟩ else v ⟨i.1 - k, by omega⟩) = u i
              rw [dite_eq_left i.2])
            (funext fun j => by
              change (if hi : k + j.1 < k then u ⟨k + j.1, hi⟩ else v ⟨k + j.1 - k, by omega⟩) = v j
              rw [dite_eq_right (by omega : ¬ (k + j.1 < k))]
              congr 1; exact Fin.ext (by dsimp only; omega))
          right_inv := fun w => funext fun i => by
            change (if hi : i.1 < k then w ⟨i.1, lt_of_lt_of_le hi hk⟩ else w ⟨k + (i.1 - k), by omega⟩) = w i
            by_cases hi : i.1 < k
            · rw [dite_eq_left hi]
            · rw [dite_eq_right hi]; congr 1; exact Fin.ext (by dsimp only; omega) }
      refine ⟨e, fun ⟨u, v⟩ => ?_⟩
      have hp1 : walkPrefix k hk (e (u, v)) = u :=
        funext fun i => by
          change (if hi : i.1 < k then u ⟨i.1, hi⟩ else v ⟨i.1 - k, by omega⟩) = u i
          rw [dite_eq_left i.2]
      have hp2 : walkSuffix k hk (e (u, v)) = v :=
        funext fun j => by
          change (if hi : k + j.1 < k then u ⟨k + j.1, hi⟩ else v ⟨k + j.1 - k, by omega⟩) = v j
          rw [dite_eq_right (by omega : ¬ (k + j.1 < k))]
          congr 1; exact Fin.ext (by dsimp only; omega)
      have hn_eq : k + (n - k) = n := Nat.add_sub_cancel' hk
      have hsplit_fin : ∀ (f : Fin n → ℝ),
          (∑ i : Fin n, f i) =
            (∑ i : Fin k, f ⟨i.1, lt_of_lt_of_le i.2 hk⟩) +
            (∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩) := by
        intro f
        rw [← Equiv.sum_comp (finCongr hn_eq) f, Fin.sum_univ_add]
        rfl
      have hsplit_prod : ∀ (f : Fin n → ℝ),
          (∏ i : Fin n, f i) =
            (∏ i : Fin k, f ⟨i.1, lt_of_lt_of_le i.2 hk⟩) *
            (∏ j : Fin (n - k), f ⟨k + j.1, by omega⟩) := by
        intro f
        rw [← Equiv.prod_comp (finCongr hn_eq) f, Fin.prod_univ_add]
        rfl
      refine ⟨hp1, hp2, ?_, ?_⟩
      · unfold walkWeight
        rw [hsplit_prod]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => by
            change stepWeight (walkPrefix k hk (e (u, v)) i) = stepWeight (u i)
            rw [hp1]
        · refine Finset.prod_congr rfl fun j _ => by
            change stepWeight (walkSuffix k hk (e (u, v)) j) = stepWeight (v j)
            rw [hp2]
      · unfold walkSum
        rw [hsplit_fin]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by
            change stepVal (walkPrefix k hk (e (u, v)) i) = stepVal (u i)
            rw [hp1]
        · refine Finset.sum_congr rfl fun j _ => by
            change stepVal (walkSuffix k hk (e (u, v)) j) = stepVal (v j)
            rw [hp2]
    -- Bound `∑_{k=0}^N hitProb k ≤ 1` for every `N`, hence `Summable hitProb` and `∑' k, hitProb k ≤ 1`
    have hhit_partial : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), hitProb k ≤ 1 := by
      intro N
      have hterm : ∀ k ∈ Finset.range (N + 1),
          hitProb k = ∑' w : Fin N → ℕ,
            if hk : k ≤ N then if firstHit I k (walkPrefix k hk w) then walkWeight N w else 0 else 0 := by
        intro k hk_mem
        have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
        obtain ⟨e, he⟩ := hsplit_eq N k hk
        rw [← e.tsum_eq]
        have hrew : (fun p : (Fin k → ℕ) × (Fin (N - k) → ℕ) =>
            if hk' : k ≤ N then if firstHit I k (walkPrefix k hk' (e p)) then walkWeight N (e p) else 0 else 0) =
            fun p => (if firstHit I k p.1 then walkWeight k p.1 else 0) * walkWeight (N - k) p.2 := by
          ext p
          rw [dite_eq_left hk, (he p).1, (he p).2.2.1]
          split_ifs <;> ring
        have hsu : Summable (fun u : Fin k → ℕ => if firstHit I k u then walkWeight k u else 0) :=
          Summable.of_nonneg_of_le (fun u => by split_ifs; exact walkWeight_nonneg k u; exact le_rfl)
            (fun u => by split_ifs; exact le_rfl; exact walkWeight_nonneg k u) (summable_walkWeight k)
        have hsv : Summable (walkWeight (N - k)) := summable_walkWeight (N - k)
        have hprod := Summable.mul_of_nonneg hsu hsv
          (fun u => by split_ifs; exact walkWeight_nonneg k u; exact le_rfl) (walkWeight_nonneg (N - k))
        rw [hrew, ← hsu.tsum_mul_tsum hsv hprod, tsum_walkWeight (N - k), mul_one]
      rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum fun k hk_mem => ?_]
      · rw [← tsum_walkWeight N]
        refine Summable.tsum_le_tsum (fun w => ?_)
          (summable_sum fun k hk_mem => by
            refine Summable.of_nonneg_of_le
              (fun w => by split_ifs; exact walkWeight_nonneg N w; exact le_rfl; exact le_rfl)
              (fun w => by split_ifs; exact le_rfl; exact walkWeight_nonneg N w; exact walkWeight_nonneg N w)
              (summable_walkWeight N))
          (summable_walkWeight N)
        by_cases hex : ∃ k : ℕ, ∃ hk : k ≤ N, firstHit I k (walkPrefix k hk w)
        · rcases hex with ⟨k₀, hk₀, hfh₀⟩
          rw [Finset.sum_eq_single k₀]
          · rw [dite_eq_left hk₀, ite_eq_left hfh₀]
          · intro k hk_mem hne
            have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
            rw [dite_eq_left hk, ite_eq_right]
            intro hfh
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hpref : walkPrefix k hlt.le (walkPrefix k₀ hk₀ w) = walkPrefix k hk w := rfl
              exact hfh₀.2 k hlt (by rw [hpref]; exact hfh.1)
            · have hpref : walkPrefix k₀ hgt.le (walkPrefix k hk w) = walkPrefix k₀ hk₀ w := rfl
              exact hfh.2 k₀ hgt (by rw [hpref]; exact hfh₀.1)
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀)) hnot
        · push Not at hex
          have h0 : (∑ k ∈ Finset.range (N + 1),
              if hk : k ≤ N then if firstHit I k (walkPrefix k hk w) then walkWeight N w else 0 else 0) = 0 :=
            Finset.sum_eq_zero fun k hk_mem => by
              have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
              rw [dite_eq_left hk, ite_eq_right (hex k hk)]
          rw [h0]; exact walkWeight_nonneg N w
      · refine Summable.of_nonneg_of_le
          (fun w => by split_ifs; exact walkWeight_nonneg N w; exact le_rfl; exact le_rfl)
          (fun w => by split_ifs; exact le_rfl; exact walkWeight_nonneg N w; exact walkWeight_nonneg N w)
          (summable_walkWeight N)
    have hhit_sum : Summable hitProb := summable_of_sum_range_le (c := 1) hhit_nn fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact hhit_partial m
    have hhit_le1 : ∑' k : ℕ, hitProb k ≤ 1 :=
      hhit_sum.tsum_le_of_sum_range_le fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          exact hhit_partial m
    -- Convolution bound for each `n : ℕ`: `P(S_n ∈ I) ≤ ∑_{k=0}^n hitProb k * retProb (n - k)`
    have hconv_n : ∀ n : ℕ,
        (∑' w : Fin n → ℕ, if walkSum n w ∈ I then walkWeight n w else 0) ≤
          ∑ k ∈ Finset.range (n + 1), hitProb k * retProb (n - k) := by
      intro n
      have hpt : ∀ w : Fin n → ℕ,
          (if walkSum n w ∈ I then walkWeight n w else 0) ≤
            ∑ k ∈ Finset.range (n + 1),
              if hk : k ≤ n then
                if firstHit I k (walkPrefix k hk w) ∧ walkSum (n - k) (walkSuffix k hk w) ∈ Set.Icc (-h) h then
                  walkWeight n w else 0
              else 0 := by
        intro w
        by_cases hw : walkSum n w ∈ I
        · rw [ite_eq_left hw]
          have hpref_n : walkPrefix n le_rfl w = w := funext fun i => rfl
          have hex : ∃ k : ℕ, ∃ hk : k ≤ n, walkSum k (walkPrefix k hk w) ∈ I :=
            ⟨n, le_rfl, by rwa [hpref_n]⟩
          let k₀ : ℕ := Nat.find hex
          have hk₀_spec := Nat.find_spec hex
          obtain ⟨hk₀, hmem₀⟩ := hk₀_spec
          have hfh₀ : firstHit I k₀ (walkPrefix k₀ hk₀ w) := by
            refine ⟨hmem₀, fun j hj hjm => ?_⟩
            have hpref : walkPrefix j hj.le (walkPrefix k₀ hk₀ w) = walkPrefix j (hj.le.trans hk₀) w := rfl
            rw [hpref] at hjm
            exact Nat.find_min hex hj ⟨hj.le.trans hk₀, hjm⟩
          obtain ⟨e, he⟩ := hsplit_eq n k₀ hk₀
          have hsum_split : walkSum n w = walkSum k₀ (walkPrefix k₀ hk₀ w) + walkSum (n - k₀) (walkSuffix k₀ hk₀ w) := by
            have h1 := (he (e.symm w)).2.2.2
            have he1 : e (e.symm w) = w := e.apply_symm_apply w
            have hp1 : (e.symm w).1 = walkPrefix k₀ hk₀ w := by rw [← (he (e.symm w)).1, he1]
            have hp2 : (e.symm w).2 = walkSuffix k₀ hk₀ w := by rw [← (he (e.symm w)).2.1, he1]
            rwa [he1, hp1, hp2] at h1
          have hsuf_mem : walkSum (n - k₀) (walkSuffix k₀ hk₀ w) ∈ Set.Icc (-h) h := by
            constructor <;> linarith [hw.1, hw.2, hmem₀.1, hmem₀.2]
          calc walkWeight n w
              = if hk : k₀ ≤ n then
                  if firstHit I k₀ (walkPrefix k₀ hk w) ∧ walkSum (n - k₀) (walkSuffix k₀ hk w) ∈ Set.Icc (-h) h then
                    walkWeight n w else 0
                else 0 := by rw [dite_eq_left hk₀, ite_eq_left ⟨hfh₀, hsuf_mem⟩]
            _ ≤ ∑ k ∈ Finset.range (n + 1),
                  if hk : k ≤ n then
                    if firstHit I k (walkPrefix k hk w) ∧ walkSum (n - k) (walkSuffix k hk w) ∈ Set.Icc (-h) h then
                      walkWeight n w else 0
                  else 0 :=
                Finset.single_le_sum
                  (f := fun k => if hk : k ≤ n then
                    if firstHit I k (walkPrefix k hk w) ∧ walkSum (n - k) (walkSuffix k hk w) ∈ Set.Icc (-h) h then
                      walkWeight n w else 0
                  else 0)
                  (fun k _ => by split_ifs; exact walkWeight_nonneg n w; exact le_rfl; exact le_rfl)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀))
        · rw [ite_eq_right hw]
          exact Finset.sum_nonneg fun k _ => by split_ifs; exact walkWeight_nonneg n w; exact le_rfl; exact le_rfl
      have hs_lhs : Summable (fun w : Fin n → ℕ => if walkSum n w ∈ I then walkWeight n w else 0) :=
        Summable.of_nonneg_of_le (fun w => by split_ifs; exact walkWeight_nonneg n w; exact le_rfl)
          (fun w => by split_ifs; exact le_rfl; exact walkWeight_nonneg n w) (summable_walkWeight n)
      have hs_each : ∀ k ∈ Finset.range (n + 1), Summable (fun w : Fin n → ℕ =>
          if hk : k ≤ n then
            if firstHit I k (walkPrefix k hk w) ∧ walkSum (n - k) (walkSuffix k hk w) ∈ Set.Icc (-h) h then
              walkWeight n w else 0
          else 0) := fun k _ =>
        Summable.of_nonneg_of_le
          (fun w => by split_ifs; exact walkWeight_nonneg n w; exact le_rfl; exact le_rfl)
          (fun w => by split_ifs; exact le_rfl; exact walkWeight_nonneg n w; exact walkWeight_nonneg n w)
          (summable_walkWeight n)
      calc (∑' w : Fin n → ℕ, if walkSum n w ∈ I then walkWeight n w else 0)
          ≤ ∑' w : Fin n → ℕ, ∑ k ∈ Finset.range (n + 1),
              if hk : k ≤ n then
                if firstHit I k (walkPrefix k hk w) ∧ walkSum (n - k) (walkSuffix k hk w) ∈ Set.Icc (-h) h then
                  walkWeight n w else 0
              else 0 := Summable.tsum_le_tsum hpt hs_lhs (summable_sum hs_each)
        _ = ∑ k ∈ Finset.range (n + 1), ∑' w : Fin n → ℕ,
              if hk : k ≤ n then
                if firstHit I k (walkPrefix k hk w) ∧ walkSum (n - k) (walkSuffix k hk w) ∈ Set.Icc (-h) h then
                  walkWeight n w else 0
              else 0 := Summable.tsum_finsetSum hs_each
        _ = ∑ k ∈ Finset.range (n + 1), hitProb k * retProb (n - k) := by
            refine Finset.sum_congr rfl fun k hk_mem => ?_
            have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
            obtain ⟨e, he⟩ := hsplit_eq n k hk
            rw [← e.tsum_eq]
            have hrew : (fun p : (Fin k → ℕ) × (Fin (n - k) → ℕ) =>
                if hk' : k ≤ n then
                  if firstHit I k (walkPrefix k hk' (e p)) ∧ walkSum (n - k) (walkSuffix k hk' (e p)) ∈ Set.Icc (-h) h then
                    walkWeight n (e p) else 0
                else 0) =
                fun p => (if firstHit I k p.1 then walkWeight k p.1 else 0) *
                  (if walkSum (n - k) p.2 ∈ Set.Icc (-h) h then walkWeight (n - k) p.2 else 0) := by
              ext p
              rw [dite_eq_left hk, (he p).1, (he p).2.1, (he p).2.2.1]
              by_cases h1 : firstHit I k p.1 <;> by_cases h2 : walkSum (n - k) p.2 ∈ Set.Icc (-h) h <;>
                simp [h1, h2]
            have hsu : Summable (fun u : Fin k → ℕ => if firstHit I k u then walkWeight k u else 0) :=
              Summable.of_nonneg_of_le (fun u => by split_ifs; exact walkWeight_nonneg k u; exact le_rfl)
                (fun u => by split_ifs; exact le_rfl; exact walkWeight_nonneg k u) (summable_walkWeight k)
            have hsv : Summable (fun v : Fin (n - k) → ℕ =>
                if walkSum (n - k) v ∈ Set.Icc (-h) h then walkWeight (n - k) v else 0) :=
              Summable.of_nonneg_of_le (fun v => by split_ifs; exact walkWeight_nonneg _ v; exact le_rfl)
                (fun v => by split_ifs; exact le_rfl; exact walkWeight_nonneg _ v) (summable_walkWeight (n - k))
            have hprod := Summable.mul_of_nonneg hsu hsv
              (fun u => by split_ifs; exact walkWeight_nonneg k u; exact le_rfl)
              (fun v => by split_ifs; exact walkWeight_nonneg _ v; exact le_rfl)
            rw [hrew, ← hsu.tsum_mul_tsum hsv hprod]
    -- Sum over `n < N`: `∑_{n < N} P(S_n ∈ I) ≤ (∑' k, hitProb k) * (∑' j, retProb j) ≤ U([-h, h])`
    have hpartial_le : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (∑' w : Fin n → ℕ, if walkSum n w ∈ I then walkWeight n w else 0) ≤
          renewalPotential (Set.Icc (-h) h) := by
      intro N
      have hstep1 :
          ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), hitProb k * retProb (n - k) ≤
            (∑ k ∈ Finset.range N, hitProb k) * (∑ j ∈ Finset.range N, retProb j) := by
        rw [Finset.sum_mul_sum]
        let f : ℕ × ℕ → ℝ := fun p => hitProb p.1 * retProb p.2
        have hf_nn : ∀ p, 0 ≤ f p := fun p => mul_nonneg (hhit_nn p.1) (hret_nn p.2)
        have hbij : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), hitProb k * retProb (n - k)) =
            ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), f p := by
          rw [Finset.sum_sigma']
          refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
          · intro ⟨n, k⟩ hs
            have h1 : n < N ∧ k < n + 1 := by simpa [Finset.mem_sigma, Finset.mem_range] using hs
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · intro ⟨n₁, k₁⟩ h₁ ⟨n₂, k₂⟩ h₂ heq
            have h1' : n₁ < N ∧ k₁ < n₁ + 1 := by simpa [Finset.mem_sigma, Finset.mem_range] using h₁
            have h2' : n₂ < N ∧ k₂ < n₂ + 1 := by simpa [Finset.mem_sigma, Finset.mem_range] using h₂
            simp only [Prod.mk.injEq] at heq
            have hn : n₁ = n₂ := by omega
            have hk : k₁ = k₂ := heq.1
            subst hn; subst hk; rfl
          · intro ⟨k, j⟩ hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨⟨k + j, k⟩, ?_, ?_⟩
            · rw [Finset.mem_coe, Finset.mem_sigma]; simp only [Finset.mem_range]; omega
            · exact Prod.ext rfl (by dsimp only; omega)
          · intro ⟨n, k⟩ _; rfl
        rw [hbij, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hf_nn p
      calc ∑ n ∈ Finset.range N, (∑' w : Fin n → ℕ, if walkSum n w ∈ I then walkWeight n w else 0)
          ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), hitProb k * retProb (n - k) :=
            Finset.sum_le_sum fun n _ => hconv_n n
        _ ≤ (∑ k ∈ Finset.range N, hitProb k) * (∑ j ∈ Finset.range N, retProb j) := hstep1
        _ ≤ (∑' k : ℕ, hitProb k) * (∑' j : ℕ, retProb j) :=
            mul_le_mul (hhit_sum.sum_le_tsum _ fun k _ => hhit_nn k)
              (hret_sum.sum_le_tsum _ fun j _ => hret_nn j)
              (Finset.sum_nonneg fun j _ => hret_nn j) (tsum_nonneg hhit_nn)
        _ ≤ 1 * (∑' j : ℕ, retProb j) :=
            mul_le_mul_of_nonneg_right hhit_le1 (tsum_nonneg hret_nn)
        _ = renewalPotential (Set.Icc (-h) h) := by
            rw [one_mul]; unfold renewalPotential
            exact tsum_congr fun j => tsum_congr fun v => by congr 1
    have hsum_I : Summable (fun n : ℕ =>
        ∑' w : Fin n → ℕ, if walkSum n w ∈ I then walkWeight n w else 0) :=
      summable_of_sum_range_le
        (fun n => tsum_nonneg fun w => by split_ifs; exact walkWeight_nonneg n w; exact le_rfl)
        hpartial_le
    exact (tsum_congr fun n => tsum_congr fun w => by congr 1).trans_le
      (hsum_I.tsum_le_of_sum_range_le hpartial_le)
  refine ⟨hmgf, ⟨alphaP_three_half_three_halves, alphaP_three_half_lt_one (by norm_num) (by norm_num)⟩,
    fun x h lam hh hlam0 hlam1 => ⟨hfirst_entry x h lam hh hlam0 hlam1, (hchernoff h lam hh hlam0 hlam1).2⟩⟩

/-- DRI upper-sum bound for the Goldie-smoothed nonnegative defect `f_+ = goldieSmooth Rpos`. -/
private lemma goldie_dri_upper_sum
    (Rpos : ℝ → ℝ) (hRpos_nn : ∀ v : ℝ, 0 ≤ Rpos v) (hRpos_int : Integrable Rpos volume)
    {M : ℝ} (hRpos_le : ∫ v : ℝ, Rpos v ≤ M) :
    (∀ u : ℝ, IntegrableOn (fun v : ℝ => Real.exp (-(u - v)) * Rpos v) (Set.Iic u) volume) ∧
    (∀ u : ℝ, 0 ≤ goldieSmooth Rpos u) ∧
    (∀ (m : ℤ) (x : ℝ), (m : ℝ) ≤ x → x ≤ (m : ℝ) + 1 →
      goldieSmooth Rpos x ≤ Real.exp 1 * goldieSmooth Rpos ((m : ℝ) + 1)) ∧
    Summable (fun m : ℤ => Real.exp 1 * goldieSmooth Rpos ((m : ℝ) + 1)) ∧
    ∑' m : ℤ, Real.exp 1 * goldieSmooth Rpos ((m : ℝ) + 1) ≤ (Real.exp 1 / (1 - Real.exp (-1))) * M := by
  let fpos : ℝ → ℝ := fun u => goldieSmooth Rpos u
  have hfpos_nn : ∀ u : ℝ, 0 ≤ fpos u := fun u =>
    setIntegral_nonneg measurableSet_Iic fun v _ => mul_nonneg (Real.exp_pos _).le (hRpos_nn v)
  have hRpos_smooth_int : ∀ u : ℝ, IntegrableOn (fun v : ℝ => Real.exp (-(u - v)) * Rpos v) (Set.Iic u) volume := by
    intro u
    refine (hRpos_int.norm.integrableOn).mono'
      (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).measurable.aestronglyMeasurable).mul
        hRpos_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Iic] with v hv
    change v ≤ u at hv
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hfpos_int_and_eq : Integrable fpos volume ∧ ∫ y : ℝ, fpos y = ∫ v : ℝ, Rpos v := by
    let S_le : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    let K : ℝ × ℝ → ENNReal := fun p =>
      ENNReal.ofReal (S_le.indicator (fun q : ℝ × ℝ => Real.exp (-(q.1 - q.2)) * Rpos q.2) p)
    have hK_meas : AEMeasurable K (volume.prod volume) := by
      have h1 : AEMeasurable (fun q : ℝ × ℝ => Real.exp (-(q.1 - q.2)) * Rpos q.2) (volume.prod volume) :=
        ((Real.continuous_exp.comp (continuous_fst.sub continuous_snd).neg).measurable.aemeasurable).mul
          (hRpos_int.aemeasurable.comp_snd)
      have hset : MeasurableSet S_le := measurableSet_le measurable_snd measurable_fst
      exact ENNReal.measurable_ofReal.comp_aemeasurable (h1.indicator hset)
    have hslice_y : ∀ y : ℝ, ∫⁻ v : ℝ, K (y, v) = ENNReal.ofReal (fpos y) := by
      intro y
      dsimp only [fpos, goldieSmooth, K]
      rw [← integral_indicator measurableSet_Iic,
          ofReal_integral_eq_lintegral_ofReal
            ((integrable_indicator_iff measurableSet_Iic).mpr (hRpos_smooth_int y))
            (Eventually.of_forall fun v => by
              change 0 ≤ (Set.Iic y).indicator (fun v => Real.exp (-(y - v)) * Rpos v) v
              by_cases hv : v ≤ y
              · rw [Set.indicator_of_mem hv]; exact mul_nonneg (Real.exp_pos _).le (hRpos_nn v)
              · rw [Set.indicator_of_notMem hv])]
      refine lintegral_congr fun v => ?_
      by_cases hv : v ≤ y
      · rw [Set.indicator_of_mem (show (y, v) ∈ S_le from hv), Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem (show (y, v) ∉ S_le from hv), Set.indicator_of_notMem hv]
    have hslice_v : ∀ v : ℝ, ∫⁻ y : ℝ, K (y, v) = ENNReal.ofReal (Rpos v) := by
      intro v
      have hfactor : ∀ y : ℝ, K (y, v) =
          ENNReal.ofReal (Rpos v) * ENNReal.ofReal ((Set.Ici v).indicator (fun y => Real.exp (-(y - v))) y) := by
        intro y
        dsimp only [K]
        by_cases hy : v ≤ y
        · rw [Set.indicator_of_mem (show (y, v) ∈ S_le from hy), Set.indicator_of_mem hy,
              ← ENNReal.ofReal_mul (hRpos_nn v), mul_comm]
        · rw [Set.indicator_of_notMem (show (y, v) ∉ S_le from hy), Set.indicator_of_notMem hy,
              ENNReal.ofReal_zero, mul_zero]
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hrew_exp : (fun y : ℝ => Real.exp (-(y - v))) = fun y => Real.exp v * Real.exp (-y) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      have hint_exp : IntegrableOn (fun y : ℝ => Real.exp (-(y - v))) (Set.Ici v) volume ∧
          ∫ y in Set.Ici v, Real.exp (-(y - v)) = 1 := by
        rw [hrew_exp]
        refine ⟨((integrableOn_exp_neg_Ioi v).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _, ?_⟩
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, integral_const_mul,
            integral_exp_neg_Ioi v, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrable_indicator_iff measurableSet_Ici).mpr hint_exp.1)
            (Eventually.of_forall fun y => by
              change 0 ≤ (Set.Ici v).indicator (fun y => Real.exp (-(y - v))) y
              by_cases hy : v ≤ y
              · rw [Set.indicator_of_mem hy]; exact (Real.exp_pos _).le
              · rw [Set.indicator_of_notMem hy]),
          integral_indicator measurableSet_Ici, hint_exp.2, ENNReal.ofReal_one, mul_one]
    have hlint_eq : ∫⁻ y : ℝ, ENNReal.ofReal (fpos y) = ∫⁻ v : ℝ, ENNReal.ofReal (Rpos v) := by
      simp_rw [← hslice_y]
      rw [MeasureTheory.lintegral_lintegral_swap hK_meas]
      simp_rw [hslice_v]
    have hfpos_meas : AEStronglyMeasurable fpos volume := by
      have h1 : AEMeasurable (fun y : ℝ => ∫⁻ v : ℝ, K (y, v)) volume := hK_meas.lintegral_prod_right'
      have h2 : AEMeasurable (fun y : ℝ => ENNReal.ofReal (fpos y)) volume :=
        h1.congr (Eventually.of_forall hslice_y)
      have h3 : AEMeasurable (fun y : ℝ => (ENNReal.ofReal (fpos y)).toReal) volume :=
        ENNReal.measurable_toReal.comp_aemeasurable h2
      have h4 : (fun y : ℝ => (ENNReal.ofReal (fpos y)).toReal) = fpos := by
        ext y; exact ENNReal.toReal_ofReal (hfpos_nn y)
      rw [h4] at h3
      exact h3.aestronglyMeasurable
    have hfpos_fin : HasFiniteIntegral fpos volume := by
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun y => ‖fpos y‖ₑ) = fun y => ENNReal.ofReal (fpos y) := by
        ext y; exact Real.eNorm_eq_ofReal (hfpos_nn y)
      rw [heq, hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hRpos_int (Eventually.of_forall hRpos_nn)]
      exact ENNReal.ofReal_lt_top
    refine ⟨⟨hfpos_meas, hfpos_fin⟩, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal ⟨hfpos_meas, hfpos_fin⟩ (Eventually.of_forall hfpos_nn)
    have h2 := ofReal_integral_eq_lintegral_ofReal hRpos_int (Eventually.of_forall hRpos_nn)
    rw [hlint_eq, ← h2] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hfpos_nn) (integral_nonneg hRpos_nn)).mp h1
  have hfpos_unit_le : ∀ (m : ℤ) (x : ℝ), (m : ℝ) ≤ x → x ≤ (m : ℝ) + 1 →
      fpos x ≤ Real.exp 1 * fpos ((m : ℝ) + 1) := by
    intro m x hmx hxm1
    dsimp only [fpos, goldieSmooth]
    calc ∫ v in Set.Iic x, Real.exp (-(x - v)) * Rpos v
        ≤ ∫ v in Set.Iic ((m : ℝ) + 1), Real.exp (-(x - v)) * Rpos v := by
          have hint_m1 : IntegrableOn (fun v : ℝ => Real.exp (-(x - v)) * Rpos v) (Set.Iic ((m : ℝ) + 1)) volume := by
            have heq : (fun v : ℝ => Real.exp (-(x - v)) * Rpos v) =
                fun v => Real.exp (((m : ℝ) + 1) - x) * (Real.exp (-(((m : ℝ) + 1) - v)) * Rpos v) := by
              ext v; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
            rw [heq]; exact (hRpos_smooth_int ((m : ℝ) + 1)).const_mul _
          exact setIntegral_mono_set hint_m1
            (Eventually.of_forall fun v => mul_nonneg (Real.exp_pos _).le (hRpos_nn v))
            (Eventually.of_forall fun v hv => le_trans hv hxm1)
      _ = Real.exp (((m : ℝ) + 1) - x) * ∫ v in Set.Iic ((m : ℝ) + 1), Real.exp (-(((m : ℝ) + 1) - v)) * Rpos v := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Iic fun v _ => ?_
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp 1 * ∫ v in Set.Iic ((m : ℝ) + 1), Real.exp (-(((m : ℝ) + 1) - v)) * Rpos v :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hfpos_nn _)
  have hfpos_int_cell : ∀ m : ℤ,
      (1 - Real.exp (-1)) * fpos ((m : ℝ) + 1) ≤ ∫ y in Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2), fpos y := by
    intro m
    have hpt : ∀ y ∈ Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2),
        Real.exp (-(y - ((m : ℝ) + 1))) * fpos ((m : ℝ) + 1) ≤ fpos y := by
      intro y hy
      dsimp only [fpos, goldieSmooth]
      rw [← integral_const_mul]
      have hrew : (fun v => Real.exp (-(y - ((m : ℝ) + 1))) * (Real.exp (-(((m : ℝ) + 1) - v)) * Rpos v)) =
          fun v => Real.exp (-(y - v)) * Rpos v := by
        ext v; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hrew]
      exact setIntegral_mono_set (hRpos_smooth_int y)
        (Eventually.of_forall fun v => mul_nonneg (Real.exp_pos _).le (hRpos_nn v))
        (Eventually.of_forall fun v hv => le_trans hv hy.1.le)
    have hcont : IntegrableOn (fun y : ℝ => Real.exp (-(y - ((m : ℝ) + 1))) * fpos ((m : ℝ) + 1))
        (Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2)) volume :=
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).mul continuous_const).integrableOn_Ioc
    calc (1 - Real.exp (-1)) * fpos ((m : ℝ) + 1)
        = (∫ y in ((m : ℝ) + 1)..((m : ℝ) + 2), Real.exp (-(y - ((m : ℝ) + 1)))) * fpos ((m : ℝ) + 1) := by
          congr 1
          have hderiv : ∀ y ∈ Set.uIcc ((m : ℝ) + 1) ((m : ℝ) + 2),
              HasDerivAt (fun t : ℝ => -Real.exp (-(t - ((m : ℝ) + 1)))) (Real.exp (-(y - ((m : ℝ) + 1)))) y := by
            intro y _
            have h1 : HasDerivAt (fun t : ℝ => -(t - ((m : ℝ) + 1))) (-1) y :=
              ((hasDerivAt_id y).sub_const ((m : ℝ) + 1)).neg
            have h2 := h1.exp.neg
            rw [show -(Real.exp (-(y - ((m : ℝ) + 1))) * (-1)) = Real.exp (-(y - ((m : ℝ) + 1))) by ring] at h2
            exact h2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).intervalIntegrable _ _)]
          have he1 : -(((m : ℝ) + 2) - ((m : ℝ) + 1)) = -1 := by ring
          have he2 : -(((m : ℝ) + 1) - ((m : ℝ) + 1)) = 0 := by ring
          rw [he1, he2, Real.exp_zero]; ring
      _ = ∫ y in Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2), Real.exp (-(y - ((m : ℝ) + 1))) * fpos ((m : ℝ) + 1) := by
          rw [intervalIntegral.integral_of_le (by linarith), integral_mul_const]
      _ ≤ ∫ y in Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2), fpos y :=
          setIntegral_mono_on hcont hfpos_int_and_eq.1.integrableOn measurableSet_Ioc hpt
  have hdri_sum :
      Summable (fun m : ℤ => Real.exp 1 * fpos ((m : ℝ) + 1)) ∧
      ∑' m : ℤ, Real.exp 1 * fpos ((m : ℝ) + 1) ≤ (Real.exp 1 / (1 - Real.exp (-1))) * M := by
    have h1m_pos : 0 < 1 - Real.exp (-1) := by
      have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at this; linarith
    have hfin : ∀ F : Finset ℤ,
        ∑ m ∈ F, Real.exp 1 * fpos ((m : ℝ) + 1) ≤ (Real.exp 1 / (1 - Real.exp (-1))) * M := by
      intro F
      have hdisj : Set.PairwiseDisjoint (F : Set ℤ) (fun m => Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2)) := by
        intro m₁ _ m₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hy₁ hy₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
          linarith [hy₁.2, hy₂.1]
        · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hgt)
          linarith [hy₂.2, hy₁.1]
      have hsum_cells :
          ∑ m ∈ F, ∫ y in Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2), fpos y ≤ ∫ y : ℝ, fpos y := by
        rw [← integral_biUnion_finset F (fun m _ => measurableSet_Ioc) hdisj
          (fun m _ => hfpos_int_and_eq.1.integrableOn)]
        exact setIntegral_le_integral hfpos_int_and_eq.1 (Eventually.of_forall hfpos_nn)
      have hsum_step :
          (1 - Real.exp (-1)) * ∑ m ∈ F, fpos ((m : ℝ) + 1) ≤ M := by
        rw [Finset.mul_sum]
        calc ∑ m ∈ F, (1 - Real.exp (-1)) * fpos ((m : ℝ) + 1)
            ≤ ∑ m ∈ F, ∫ y in Set.Ioc ((m : ℝ) + 1) ((m : ℝ) + 2), fpos y :=
              Finset.sum_le_sum fun m _ => hfpos_int_cell m
          _ ≤ ∫ y : ℝ, fpos y := hsum_cells
          _ = ∫ v : ℝ, Rpos v := hfpos_int_and_eq.2
          _ ≤ M := hRpos_le
      rw [← Finset.mul_sum, div_mul_eq_mul_div, le_div_iff₀ h1m_pos]
      nlinarith [Real.exp_pos 1]
    have hsum : Summable (fun m : ℤ => Real.exp 1 * fpos ((m : ℝ) + 1)) :=
      summable_of_sum_le (fun m => mul_nonneg (Real.exp_pos 1).le (hfpos_nn _)) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  exact ⟨hRpos_smooth_int, hfpos_nn, hfpos_unit_le, hdri_sum.1, hdri_sum.2⟩

/-- Potential × DRI bound on the finite-`n` random-walk convolution sum for an abstract DRI function `fpos`. -/
private lemma goldie_walk_dri_sum_le
    (fpos : ℝ → ℝ) (hfpos_nn : ∀ x : ℝ, 0 ≤ fpos x)
    (hfpos_unit_le : ∀ (m : ℤ) (x : ℝ), (m : ℝ) ≤ x → x ≤ (m : ℝ) + 1 →
      fpos x ≤ Real.exp 1 * fpos ((m : ℝ) + 1))
    {B_f : ℝ}
    (hdri_sum : Summable (fun m : ℤ => Real.exp 1 * fpos ((m : ℝ) + 1)) ∧
      ∑' m : ℤ, Real.exp 1 * fpos ((m : ℝ) + 1) ≤ B_f)
    (u : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - walkSum k w)) ≤
      (Real.exp (1 / 2) / (1 - alphaP 3 (1 / 2) (3 / 2))) * B_f := by
  set U_bound : ℝ := Real.exp (1 / 2) / (1 - alphaP 3 (1 / 2) (3 / 2))
  have hpot_le : ∀ m : ℤ,
      renewalPotential (Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ))) ≤ U_bound := by
    intro m
    have h := theorem_walk_mgf_and_first_entry_potential.2.2 (u - (m : ℝ) - 1) 1 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have heq1 : u - (m : ℝ) - 1 + 1 = u - (m : ℝ) := by ring
    have heq2 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    rw [heq1, heq2, mul_one] at h
    exact h.1.trans h.2
  have hpt : ∀ (k : ℕ) (w : Fin k → ℕ),
      walkWeight k w * fpos (u - walkSum k w) ≤
        ∑' m : ℤ, (Real.exp 1 * fpos ((m : ℝ) + 1)) *
          (if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) := by
    intro k w
    set m₀ : ℤ := ⌊u - walkSum k w⌋
    have hm1 : (m₀ : ℝ) ≤ u - walkSum k w := Int.floor_le _
    have hm2 : u - walkSum k w ≤ (m₀ : ℝ) + 1 := (Int.lt_floor_add_one _).le
    have hmem : walkSum k w ∈ Set.Icc (u - (m₀ : ℝ) - 1) (u - (m₀ : ℝ)) := ⟨by linarith, by linarith⟩
    have hsum_m : Summable (fun m : ℤ => (Real.exp 1 * fpos ((m : ℝ) + 1)) *
        (if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0)) :=
      Summable.of_nonneg_of_le
        (fun m => mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
          (by split_ifs; exact walkWeight_nonneg k w; exact le_rfl))
        (fun m => mul_le_mul_of_nonneg_left
          (by split_ifs; exact le_rfl; exact walkWeight_nonneg k w)
          (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _)))
        (hdri_sum.1.mul_right (walkWeight k w))
    calc walkWeight k w * fpos (u - walkSum k w)
        ≤ walkWeight k w * (Real.exp 1 * fpos ((m₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hfpos_unit_le m₀ _ hm1 hm2) (walkWeight_nonneg k w)
      _ = (Real.exp 1 * fpos ((m₀ : ℝ) + 1)) *
            (if walkSum k w ∈ Set.Icc (u - (m₀ : ℝ) - 1) (u - (m₀ : ℝ)) then walkWeight k w else 0) := by
          rw [ite_eq_left hmem]; ring
      _ ≤ ∑' m : ℤ, (Real.exp 1 * fpos ((m : ℝ) + 1)) *
            (if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) :=
          hsum_m.le_tsum m₀ fun m _ =>
            mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
              (by split_ifs; exact walkWeight_nonneg k w; exact le_rfl)
  have hterm_k : ∀ k : ℕ,
      (∑' w : Fin k → ℕ, walkWeight k w * fpos (u - walkSum k w)) ≤
        ∑' m : ℤ, (Real.exp 1 * fpos ((m : ℝ) + 1)) *
          (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) := by
    intro k
    let g : (Fin k → ℕ) → ℤ → ℝ := fun w m =>
      (Real.exp 1 * fpos ((m : ℝ) + 1)) *
        (if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0)
    have hprod_sum : Summable (fun p : (Fin k → ℕ) × ℤ => g p.1 p.2) := by
      have hbig := Summable.mul_of_nonneg (summable_walkWeight k) hdri_sum.1
        (walkWeight_nonneg k) (fun m => mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
      refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
          (by split_ifs; exact walkWeight_nonneg k p.1; exact le_rfl))
        (fun p => by
          dsimp only [g]
          split_ifs
          · exact le_of_eq (mul_comm _ _)
          · rw [mul_zero]; exact mul_nonneg (walkWeight_nonneg k p.1) (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _)))
        hbig
    have hswap_sum : Summable (fun q : ℤ × (Fin k → ℕ) => g q.2 q.1) := by
      have hbig := Summable.mul_of_nonneg hdri_sum.1 (summable_walkWeight k)
        (fun m => mul_nonneg (Real.exp_pos 1).le (hfpos_nn _)) (walkWeight_nonneg k)
      refine Summable.of_nonneg_of_le
        (fun q => mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
          (by split_ifs; exact walkWeight_nonneg k q.2; exact le_rfl))
        (fun q => by
          dsimp only [g]
          split_ifs
          · exact le_rfl
          · rw [mul_zero]; exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _)) (walkWeight_nonneg k q.2))
        hbig
    have hsum_rhs_w : Summable (fun w : Fin k → ℕ => ∑' m : ℤ, g w m) := by
      refine Summable.of_nonneg_of_le
        (fun w => tsum_nonneg fun m => mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
          (by split_ifs; exact walkWeight_nonneg k w; exact le_rfl))
        (fun w => ?_) ((summable_walkWeight k).mul_right (∑' m : ℤ, Real.exp 1 * fpos ((m : ℝ) + 1)))
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun m => ?_)
        (Summable.of_nonneg_of_le
          (fun m => mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
            (by split_ifs; exact walkWeight_nonneg k w; exact le_rfl))
          (fun m => by
            dsimp only [g]
            split_ifs
            · exact le_of_eq (mul_comm _ _)
            · rw [mul_zero]; exact mul_nonneg (walkWeight_nonneg k w) (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _)))
          (hdri_sum.1.mul_left (walkWeight k w)))
        (hdri_sum.1.mul_left _)
      dsimp only [g]
      split_ifs
      · exact le_of_eq (mul_comm _ _)
      · rw [mul_zero]; exact mul_nonneg (walkWeight_nonneg k w) (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
    have hs_lhs : Summable (fun w : Fin k → ℕ => walkWeight k w * fpos (u - walkSum k w)) :=
      Summable.of_nonneg_of_le (fun w => mul_nonneg (walkWeight_nonneg k w) (hfpos_nn _))
        (hpt k) hsum_rhs_w
    calc (∑' w : Fin k → ℕ, walkWeight k w * fpos (u - walkSum k w))
        ≤ ∑' w : Fin k → ℕ, ∑' m : ℤ, g w m :=
          Summable.tsum_le_tsum (hpt k) hs_lhs hsum_rhs_w
      _ = ∑' p : (Fin k → ℕ) × ℤ, g p.1 p.2 := hprod_sum.tsum_prod.symm
      _ = ∑' q : ℤ × (Fin k → ℕ), g q.2 q.1 :=
          (Equiv.prodComm (Fin k → ℕ) ℤ).tsum_eq (fun q : ℤ × (Fin k → ℕ) => g q.2 q.1)
      _ = ∑' m : ℤ, ∑' w : Fin k → ℕ, g w m := hswap_sum.tsum_prod
      _ = ∑' m : ℤ, (Real.exp 1 * fpos ((m : ℝ) + 1)) *
            (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) := by
          refine tsum_congr fun m => tsum_mul_left
  have hsum_m_k : ∀ k : ℕ, Summable (fun m : ℤ => (Real.exp 1 * fpos ((m : ℝ) + 1)) *
      (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0)) := by
    intro k
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
        (tsum_nonneg fun w => by split_ifs; exact walkWeight_nonneg k w; exact le_rfl))
      (fun m => ?_) (hdri_sum.1.mul_right 1)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
    rw [← tsum_walkWeight k]
    exact Summable.tsum_le_tsum (fun w => by split_ifs; exact le_rfl; exact walkWeight_nonneg k w)
      (Summable.of_nonneg_of_le (fun w => by split_ifs; exact walkWeight_nonneg k w; exact le_rfl)
        (fun w => by split_ifs; exact le_rfl; exact walkWeight_nonneg k w) (summable_walkWeight k))
      (summable_walkWeight k)
  have hU_nn : 0 ≤ U_bound := by
    have hαlt : alphaP 3 (1 / 2) (3 / 2) < 1 := theorem_walk_mgf_and_first_entry_potential.2.1.2
    dsimp only [U_bound]; exact div_nonneg (Real.exp_pos _).le (by linarith)
  calc (∑ k ∈ Finset.range n, ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - walkSum k w))
      ≤ ∑ k ∈ Finset.range n, ∑' m : ℤ, (Real.exp 1 * fpos ((m : ℝ) + 1)) *
          (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) :=
        Finset.sum_le_sum fun k _ => hterm_k k
    _ = ∑' m : ℤ, ∑ k ∈ Finset.range n, (Real.exp 1 * fpos ((m : ℝ) + 1)) *
          (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) :=
        (Summable.tsum_finsetSum fun k _ => hsum_m_k k).symm
    _ = ∑' m : ℤ, (Real.exp 1 * fpos ((m : ℝ) + 1)) *
          (∑ k ∈ Finset.range n, ∑' w : Fin k → ℕ,
            if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) := by
        refine tsum_congr fun m => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑' m : ℤ, (Real.exp 1 * fpos ((m : ℝ) + 1)) * U_bound := by
        refine Summable.tsum_le_tsum (fun m => ?_)
          ((summable_sum fun k (_ : k ∈ Finset.range n) => hsum_m_k k).congr
            fun m => (Finset.mul_sum _ _ _).symm)
          (hdri_sum.1.mul_right U_bound)
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))
        have hsum_pot : Summable (fun k : ℕ =>
            ∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) := by
          have hch : ∀ k : ℕ,
              (∑' w : Fin k → ℕ, if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) ≤
                Real.exp ((1 / 2 : ℝ) * (u - (m : ℝ))) * (alphaP 3 (1 / 2) (3 / 2)) ^ k := by
            intro k
            have hms := summable_walkWeight_mul_exp k (lam := 1 / 2) (by norm_num) (by norm_num)
            have ht : ∀ w : Fin k → ℕ,
                (if walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ)) then walkWeight k w else 0) ≤
                  Real.exp ((1 / 2 : ℝ) * (u - (m : ℝ))) * (walkWeight k w * Real.exp (-(1 / 2 : ℝ) * walkSum k w)) := by
              intro w
              by_cases hw : walkSum k w ∈ Set.Icc (u - (m : ℝ) - 1) (u - (m : ℝ))
              · rw [ite_eq_left hw]
                have h1 : 1 ≤ Real.exp ((1 / 2 : ℝ) * (u - (m : ℝ))) * Real.exp (-(1 / 2 : ℝ) * walkSum k w) := by
                  rw [← Real.exp_add, Real.one_le_exp_iff]; linarith [hw.2]
                linarith [mul_le_mul_of_nonneg_left h1 (walkWeight_nonneg k w)]
              · rw [ite_eq_right hw]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (walkWeight_nonneg k w) (Real.exp_pos _).le)
            have h1 := Summable.tsum_le_tsum ht
              (Summable.of_nonneg_of_le (fun w => by split_ifs; exact walkWeight_nonneg k w; exact le_rfl)
                ht (hms.1.mul_left _)) (hms.1.mul_left _)
            rw [tsum_mul_left, hms.2,
                (theorem_walk_mgf_and_first_entry_potential.1 (1 / 2) (by norm_num) (by norm_num)).1,
                show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h1
            exact h1
          exact Summable.of_nonneg_of_le
            (fun k => tsum_nonneg fun w => by split_ifs; exact walkWeight_nonneg k w; exact le_rfl)
            hch ((summable_geometric_of_lt_one
              (alphaP_pos (by norm_num) half_pos half_lt_one (by norm_num)).le
              theorem_walk_mgf_and_first_entry_potential.2.1.2).mul_left _)
        refine (hsum_pot.sum_le_tsum (Finset.range n) fun k _ =>
          tsum_nonneg fun w => by split_ifs; exact walkWeight_nonneg k w; exact le_rfl).trans ?_
        refine le_trans (le_of_eq ?_) (hpot_le m)
        unfold renewalPotential
        exact tsum_congr fun k => tsum_congr fun w => by congr 1
    _ = U_bound * ∑' m : ℤ, Real.exp 1 * fpos ((m : ℝ) + 1) := by rw [tsum_mul_right, mul_comm]
    _ ≤ U_bound * B_f := mul_le_mul_of_nonneg_left hdri_sum.2 hU_nn

/-- **Pillar 1, Theorem 3 (`theorem_zero_blackwell_goldie_weakL2`):**
Historic Zero-Blackwell Goldie-Smoothing Weak-`L^2` Renewal Theorem (Wave 256B Thm 1B):
for ANY nonnegative function `G : ℝ → ℝ` that is antitone on `(0, ∞)` and satisfies
1. `∃ C_p ≥ 0, ∀ t > 0, G t ≤ C_p * t ^ (-(3 : ℝ) / 2)`,
2. `Z u := exp(2 u) * G (exp u)` and `R u := Z u - ∑' a, stepWeight a * Z (u - stepVal a)`,
3. `Integrable R volume` and `∫ u : ℝ, max (R u) 0 ≤ (3 / 4) * E` (`0 ≤ E`),
we have **WITHOUT BLACKWELL'S RENEWAL THEOREM**:
`∀ t > 0, t ^ 2 * G t ≤ goldieConst * E ∧ t ^ 2 * G t ≤ 303 * E` (with `goldieConst < 302.65 < 303`). -/
theorem theorem_zero_blackwell_goldie_weakL2
    (G : ℝ → ℝ) (hG_nn : ∀ t : ℝ, 0 < t → 0 ≤ G t) (hG_anti : AntitoneOn G (Set.Ioi 0))
    {C_p E : ℝ} (_hCp : 0 ≤ C_p) (hE : 0 ≤ E)
    (hG_poly : ∀ t : ℝ, 0 < t → G t ≤ C_p * t ^ (-(3 : ℝ) / 2))
    (hR_int : Integrable (fun u : ℝ => Real.exp (2 * u) * G (Real.exp u) -
      ∑' a : ℕ, stepWeight a * (Real.exp (2 * (u - stepVal a)) * G (Real.exp (u - stepVal a)))) volume)
    (hR_pos_le : ∫ u : ℝ, max (Real.exp (2 * u) * G (Real.exp u) -
      ∑' a : ℕ, stepWeight a * (Real.exp (2 * (u - stepVal a)) * G (Real.exp (u - stepVal a)))) 0 ≤
      (3 / 4 : ℝ) * E) :
    goldieConst < (30265 : ℝ) / 100 ∧
    ∀ t : ℝ, 0 < t → t ^ 2 * G t ≤ goldieConst * E ∧ t ^ 2 * G t ≤ 303 * E := by
  let Z : ℝ → ℝ := fun u => Real.exp (2 * u) * G (Real.exp u)
  let R : ℝ → ℝ := fun u => Z u - ∑' a : ℕ, stepWeight a * Z (u - stepVal a)
  let Rpos : ℝ → ℝ := fun u => max (R u) 0
  have hZ_nn : ∀ u : ℝ, 0 ≤ Z u := fun u => mul_nonneg (Real.exp_pos _).le (hG_nn _ (Real.exp_pos u))
  have hZ_bound : ∀ u : ℝ, Z u ≤ C_p * Real.exp ((1 / 2 : ℝ) * u) := by
    intro u
    have h1 := mul_le_mul_of_nonneg_left (hG_poly (Real.exp u) (Real.exp_pos u)) (Real.exp_pos (2 * u)).le
    refine h1.trans_eq ?_
    rw [← Real.exp_mul, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hG_anti_exp : Antitone (fun u : ℝ => G (Real.exp u)) := fun u₁ u₂ hle =>
    hG_anti (Real.exp_pos u₁) (Real.exp_pos u₂) (Real.exp_le_exp.mpr hle)
  have hZ_meas : Measurable Z :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      hG_anti_exp.measurable
  -- Step 1: Integrability & growth bound of `goldieSmooth Z`
  have hZ_smooth_int : ∀ u : ℝ, IntegrableOn (fun v : ℝ => Real.exp (-(u - v)) * Z v) (Set.Iic u) volume := by
    intro u
    have hdom : IntegrableOn (fun v : ℝ => (C_p * Real.exp (-u)) * Real.exp ((3 / 2 : ℝ) * v)) (Set.Iic u) volume :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 2) u).const_mul _
    refine hdom.mono'
      (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).measurable.mul hZ_meas).aestronglyMeasurable) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Iic] with v _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hZ_nn v))]
    calc Real.exp (-(u - v)) * Z v
        ≤ Real.exp (-(u - v)) * (C_p * Real.exp ((1 / 2 : ℝ) * v)) :=
          mul_le_mul_of_nonneg_left (hZ_bound v) (Real.exp_pos _).le
      _ = (C_p * Real.exp (-u)) * Real.exp ((3 / 2 : ℝ) * v) := by
          rw [show -(u - v) = -u + v by ring, Real.exp_add]
          calc Real.exp (-u) * Real.exp v * (C_p * Real.exp ((1 / 2 : ℝ) * v))
              = (C_p * Real.exp (-u)) * (Real.exp v * Real.exp ((1 / 2 : ℝ) * v)) := by ring
            _ = (C_p * Real.exp (-u)) * Real.exp ((3 / 2 : ℝ) * v) := by
                rw [← Real.exp_add]; congr 2; ring
  have hZ_smooth_nn : ∀ u : ℝ, 0 ≤ goldieSmooth Z u := fun u =>
    setIntegral_nonneg measurableSet_Iic fun v _ => mul_nonneg (Real.exp_pos _).le (hZ_nn v)
  have hZ_smooth_ub : ∀ u : ℝ, goldieSmooth Z u ≤ (2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u) := by
    intro u
    have hdom : IntegrableOn (fun v : ℝ => (C_p * Real.exp (-u)) * Real.exp ((3 / 2 : ℝ) * v)) (Set.Iic u) volume :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 2) u).const_mul _
    calc goldieSmooth Z u
        ≤ ∫ v in Set.Iic u, (C_p * Real.exp (-u)) * Real.exp ((3 / 2 : ℝ) * v) := by
          refine setIntegral_mono_on (hZ_smooth_int u) hdom measurableSet_Iic fun v _ => ?_
          calc Real.exp (-(u - v)) * Z v
              ≤ Real.exp (-(u - v)) * (C_p * Real.exp ((1 / 2 : ℝ) * v)) :=
                mul_le_mul_of_nonneg_left (hZ_bound v) (Real.exp_pos _).le
            _ = (C_p * Real.exp (-u)) * Real.exp ((3 / 2 : ℝ) * v) := by
                rw [show -(u - v) = -u + v by ring, Real.exp_add]
                calc Real.exp (-u) * Real.exp v * (C_p * Real.exp ((1 / 2 : ℝ) * v))
                    = (C_p * Real.exp (-u)) * (Real.exp v * Real.exp ((1 / 2 : ℝ) * v)) := by ring
                  _ = (C_p * Real.exp (-u)) * Real.exp ((3 / 2 : ℝ) * v) := by
                      rw [← Real.exp_add]; congr 2; ring
      _ = (C_p * Real.exp (-u)) * (Real.exp ((3 / 2 : ℝ) * u) / (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 2) u]
      _ = (2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u) := by
          have : Real.exp (-u) * Real.exp ((3 / 2 : ℝ) * u) = Real.exp ((1 / 2 : ℝ) * u) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (C_p * Real.exp (-u)) * (Real.exp ((3 / 2 : ℝ) * u) / (3 / 2 : ℝ))
              = (2 / 3 : ℝ) * C_p * (Real.exp (-u) * Real.exp ((3 / 2 : ℝ) * u)) := by ring
            _ = (2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u) := by rw [this]
  -- Step 2: Smoothed renewal recurrence `goldieSmooth Z u = ∑'_a stepWeight a * goldieSmooth Z (u - stepVal a) + goldieSmooth R u`
  have hR_smooth_int : ∀ u : ℝ, IntegrableOn (fun v : ℝ => Real.exp (-(u - v)) * R v) (Set.Iic u) volume := by
    intro u
    refine (hR_int.norm.integrableOn).mono'
      (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).measurable.aestronglyMeasurable).mul
        hR_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Iic] with v hv
    change v ≤ u at hv
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le1 : Real.exp (-(u - v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le1
  have hsmooth_shift : ∀ (u c : ℝ),
      ∫ v in Set.Iic u, Real.exp (-(u - v)) * Z (v - c) = goldieSmooth Z (u - c) := by
    intro u c
    unfold goldieSmooth
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    have hcomp := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun w : ℝ => (Set.Iic (u - c)).indicator (fun y => Real.exp (-((u - c) - y)) * Z y) w) c
    rw [← hcomp]
    congr 1; ext v
    by_cases hv : v ≤ u
    · have hv' : v - c ≤ u - c := by linarith
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
      congr 2; ring
    · have hv' : ¬ (v - c ≤ u - c) := by linarith
      rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
  have hsmooth_rec : ∀ u : ℝ,
      goldieSmooth Z u = (∑' a : ℕ, stepWeight a * goldieSmooth Z (u - stepVal a)) + goldieSmooth R u := by
    intro u
    let ga : ℕ → ℝ → ℝ := fun a v => Real.exp (-(u - v)) * (stepWeight a * Z (v - stepVal a))
    have hga_nn : ∀ a v, 0 ≤ ga a v := fun a v =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (stepWeight_nonneg a) (hZ_nn _))
    have hga_int : ∀ a : ℕ, IntegrableOn (ga a) (Set.Iic u) volume := by
      intro a
      have heq : ga a = fun v => stepWeight a * (Real.exp (-(u - v)) * Z (v - stepVal a)) := by
        ext v; dsimp only [ga]; ring
      rw [heq]
      have hshift_int : IntegrableOn (fun v => Real.exp (-(u - v)) * Z (v - stepVal a)) (Set.Iic u) volume := by
        rw [← integrable_indicator_iff measurableSet_Iic]
        have h1 : Integrable ((Set.Iic (u - stepVal a)).indicator
            (fun y => Real.exp (-((u - stepVal a) - y)) * Z y)) volume :=
          (integrable_indicator_iff measurableSet_Iic).mpr (hZ_smooth_int (u - stepVal a))
        have h2 := h1.comp_sub_right (stepVal a)
        refine h2.congr (Eventually.of_forall fun v => ?_)
        change (Set.Iic (u - stepVal a)).indicator (fun y => Real.exp (-((u - stepVal a) - y)) * Z y) (v - stepVal a) =
          (Set.Iic u).indicator (fun v => Real.exp (-(u - v)) * Z (v - stepVal a)) v
        by_cases hv : v ≤ u
        · have hv' : v - stepVal a ≤ u - stepVal a := by linarith
          rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]; congr 2; ring
        · have hv' : ¬ (v - stepVal a ≤ u - stepVal a) := by linarith
          rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
      exact hshift_int.const_mul _
    have hga_val : ∀ a : ℕ, ∫ v in Set.Iic u, ga a v = stepWeight a * goldieSmooth Z (u - stepVal a) := by
      intro a
      have heq : ga a = fun v => stepWeight a * (Real.exp (-(u - v)) * Z (v - stepVal a)) := by
        ext v; dsimp only [ga]; ring
      rw [heq, integral_const_mul, hsmooth_shift u (stepVal a)]
    have hsum_ga : Summable (fun a : ℕ => ∫ v in Set.Iic u, ga a v) := by
      simp_rw [hga_val]
      have hmgf_sum := (summable_walkWeight_mul_exp 1 (lam := 1 / 2) (by norm_num) (by norm_num)).1
      have h1_sum : Summable (fun a : ℕ => stepWeight a * Real.exp (-(1 / 2 : ℝ) * stepVal a)) := by
        let e1 : ℕ ≃ (Fin 1 → ℕ) :=
          { toFun := fun a _ => a
            invFun := fun w => w 0
            left_inv := fun _ => rfl
            right_inv := fun w => funext fun i => by fin_cases i; rfl }
        have h := (Equiv.summable_iff e1 (f := fun w => walkWeight 1 w * Real.exp (-(1 / 2 : ℝ) * walkSum 1 w))).mpr hmgf_sum
        refine h.congr fun a => ?_
        simp [e1, walkWeight, walkSum]
      refine Summable.of_nonneg_of_le (fun a => mul_nonneg (stepWeight_nonneg a) (hZ_smooth_nn _))
        (fun a => ?_) (h1_sum.mul_left ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u)))
      have h1 := mul_le_mul_of_nonneg_left (hZ_smooth_ub (u - stepVal a)) (stepWeight_nonneg a)
      refine h1.trans_eq ?_
      rw [show (1 / 2 : ℝ) * (u - stepVal a) = (1 / 2 : ℝ) * u + (-(1 / 2 : ℝ) * stepVal a) by ring,
          Real.exp_add]; ring
    have hsum_ga_norm : Summable (fun a : ℕ => ∫ v in Set.Iic u, ‖ga a v‖) := by
      have heq : (fun a : ℕ => ∫ v in Set.Iic u, ‖ga a v‖) = fun a => ∫ v in Set.Iic u, ga a v := by
        ext a; exact integral_congr_ae (Eventually.of_forall fun v => Real.norm_of_nonneg (hga_nn a v))
      rw [heq]; exact hsum_ga
    have htsum_int : IntegrableOn (fun v : ℝ => ∑' a : ℕ, ga a v) (Set.Iic u) volume :=
      integrable_tsum_of_nonneg_of_summable_integral hga_nn hga_int hsum_ga
    have hsplit_v : ∀ v : ℝ, Real.exp (-(u - v)) * Z v = (∑' a : ℕ, ga a v) + Real.exp (-(u - v)) * R v := by
      intro v; dsimp only [ga, R]; rw [tsum_mul_left]; ring
    calc goldieSmooth Z u
        = ∫ v in Set.Iic u, ((∑' a : ℕ, ga a v) + Real.exp (-(u - v)) * R v) := by
          unfold goldieSmooth; congr 1; ext v; exact hsplit_v v
      _ = (∫ v in Set.Iic u, ∑' a : ℕ, ga a v) + goldieSmooth R u :=
          integral_add htsum_int (hR_smooth_int u)
      _ = (∑' a : ℕ, ∫ v in Set.Iic u, ga a v) + goldieSmooth R u := by
          rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hga_int hsum_ga_norm]
      _ = (∑' a : ℕ, stepWeight a * goldieSmooth Z (u - stepVal a)) + goldieSmooth R u := by
          congr 1; exact tsum_congr hga_val
  -- Step 3: DRI upper-sum bound on `f_+ x = goldieSmooth Rpos x`
  have hRpos_nn : ∀ v : ℝ, 0 ≤ Rpos v := fun v => le_max_right _ _
  have hRpos_int : Integrable Rpos volume := hR_int.sup (integrable_zero _ _ _)
  let fpos : ℝ → ℝ := fun u => goldieSmooth Rpos u
  obtain ⟨hRpos_smooth_int, hfpos_nn, hfpos_unit_le, hdri_sum_s, hdri_sum_le⟩ :=
    goldie_dri_upper_sum Rpos hRpos_nn hRpos_int hR_pos_le
  have hdri_sum : Summable (fun m : ℤ => Real.exp 1 * fpos ((m : ℝ) + 1)) ∧
      ∑' m : ℤ, Real.exp 1 * fpos ((m : ℝ) + 1) ≤ (Real.exp 1 / (1 - Real.exp (-1))) * ((3 / 4 : ℝ) * E) :=
    ⟨hdri_sum_s, hdri_sum_le⟩
  have hR_le_fpos : ∀ u : ℝ, goldieSmooth R u ≤ fpos u := fun u =>
    setIntegral_mono_on (hR_smooth_int u) (hRpos_smooth_int u) measurableSet_Iic fun v _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  -- Step 4: Iterate the smoothed renewal equation `n` times and pass `n → ∞`
  have hiter : ∀ (n : ℕ) (u : ℝ),
      goldieSmooth Z u ≤
        (∑ k ∈ Finset.range n, ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - walkSum k w)) +
          ∑' w : Fin n → ℕ, walkWeight n w * goldieSmooth Z (u - walkSum n w) := by
    intro n
    induction n with
    | zero =>
      intro u
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have huniq : ∀ w : Fin 0 → ℕ, w = Fin.elim0 := fun w => funext fun i => i.elim0
      rw [tsum_eq_single Fin.elim0 (fun w hw => absurd (huniq w) hw)]
      simp [walkWeight, walkSum]
    | succ n ih =>
      intro u
      rw [hsmooth_rec u]
      have hterm_le : ∀ a : ℕ,
          stepWeight a * goldieSmooth Z (u - stepVal a) ≤
            stepWeight a * (∑ k ∈ Finset.range n, ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - stepVal a - walkSum k w)) +
              stepWeight a * (∑' w : Fin n → ℕ, walkWeight n w * goldieSmooth Z (u - stepVal a - walkSum n w)) := by
        intro a
        have := mul_le_mul_of_nonneg_left (ih (u - stepVal a)) (stepWeight_nonneg a)
        linarith
      -- Summability helper for `walkWeight k w * fpos (u - walkSum k w)`
      have hfpos_bdd : ∀ x : ℝ, fpos x ≤ (Real.exp 1 / (1 - Real.exp (-1))) * ((3 / 4 : ℝ) * E) := by
        intro x
        set m : ℤ := ⌊x⌋
        have hm1 : (m : ℝ) ≤ x := Int.floor_le x
        have hm2 : x ≤ (m : ℝ) + 1 := (Int.lt_floor_add_one x).le
        exact (hfpos_unit_le m x hm1 hm2).trans
          ((hdri_sum.1.le_tsum m (fun k _ => mul_nonneg (Real.exp_pos 1).le (hfpos_nn _))).trans hdri_sum.2)
      set B_f : ℝ := (Real.exp 1 / (1 - Real.exp (-1))) * ((3 / 4 : ℝ) * E)
      have hBf_nn : 0 ≤ B_f := by
        have h1m : 0 < 1 - Real.exp (-1) := by
          have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
          rw [Real.exp_zero] at this; linarith
        positivity
      have hsum_wf : ∀ (k : ℕ) (x : ℝ), Summable (fun w : Fin k → ℕ => walkWeight k w * fpos (x - walkSum k w)) :=
        fun k x => Summable.of_nonneg_of_le (fun w => mul_nonneg (walkWeight_nonneg k w) (hfpos_nn _))
          (fun w => mul_le_mul_of_nonneg_left (hfpos_bdd _) (walkWeight_nonneg k w))
          ((summable_walkWeight k).mul_right B_f)
      have hsum_wZ : ∀ (k : ℕ) (x : ℝ), Summable (fun w : Fin k → ℕ => walkWeight k w * goldieSmooth Z (x - walkSum k w)) := by
        intro k x
        have hm := (summable_walkWeight_mul_exp k (lam := 1 / 2) (by norm_num) (by norm_num)).1
        refine Summable.of_nonneg_of_le (fun w => mul_nonneg (walkWeight_nonneg k w) (hZ_smooth_nn _))
          (fun w => ?_) (hm.mul_left ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * x)))
        have h1 := mul_le_mul_of_nonneg_left (hZ_smooth_ub (x - walkSum k w)) (walkWeight_nonneg k w)
        refine h1.trans_eq ?_
        rw [show (1 / 2 : ℝ) * (x - walkSum k w) = (1 / 2 : ℝ) * x + (-(1 / 2 : ℝ) * walkSum k w) by ring,
            Real.exp_add]; ring
      have hsum_aZ : Summable (fun a : ℕ => stepWeight a * goldieSmooth Z (u - stepVal a)) := by
        let e1 : ℕ ≃ (Fin 1 → ℕ) :=
          { toFun := fun a _ => a, invFun := fun w => w 0, left_inv := fun _ => rfl,
            right_inv := fun w => funext fun i => by fin_cases i; rfl }
        have h := (e1.summable_iff (f := fun w => walkWeight 1 w * goldieSmooth Z (u - walkSum 1 w))).mpr (hsum_wZ 1 u)
        exact h.congr fun a => by simp [e1, walkWeight, walkSum]
      have hsum_a_f : ∀ k : ℕ, Summable (fun a : ℕ =>
          stepWeight a * ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - stepVal a - walkSum k w)) := by
        intro k
        refine Summable.of_nonneg_of_le
          (fun a => mul_nonneg (stepWeight_nonneg a) (tsum_nonneg fun w => mul_nonneg (walkWeight_nonneg k w) (hfpos_nn _)))
          (fun a => ?_) (summable_stepWeight.mul_right B_f)
        refine mul_le_mul_of_nonneg_left ?_ (stepWeight_nonneg a)
        calc ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - stepVal a - walkSum k w)
            ≤ ∑' w : Fin k → ℕ, walkWeight k w * B_f :=
              Summable.tsum_le_tsum (fun w => mul_le_mul_of_nonneg_left (hfpos_bdd _) (walkWeight_nonneg k w))
                (hsum_wf k _) ((summable_walkWeight k).mul_right B_f)
          _ = B_f := by rw [tsum_mul_right, tsum_walkWeight k, one_mul]
      have hsum_a_rem : Summable (fun a : ℕ =>
          stepWeight a * ∑' w : Fin n → ℕ, walkWeight n w * goldieSmooth Z (u - stepVal a - walkSum n w)) := by
        have h1_sum : Summable (fun a : ℕ => stepWeight a * Real.exp (-(1 / 2 : ℝ) * stepVal a)) := by
          let e1 : ℕ ≃ (Fin 1 → ℕ) :=
            { toFun := fun a _ => a, invFun := fun w => w 0, left_inv := fun _ => rfl,
              right_inv := fun w => funext fun i => by fin_cases i; rfl }
          have h := (e1.summable_iff (f := fun w => walkWeight 1 w * Real.exp (-(1 / 2 : ℝ) * walkSum 1 w))).mpr
            (summable_walkWeight_mul_exp 1 (lam := 1 / 2) (by norm_num) (by norm_num)).1
          exact h.congr fun a => by simp [e1, walkWeight, walkSum]
        have hmn := summable_walkWeight_mul_exp n (lam := 1 / 2) (by norm_num) (by norm_num)
        refine Summable.of_nonneg_of_le
          (fun a => mul_nonneg (stepWeight_nonneg a) (tsum_nonneg fun w => mul_nonneg (walkWeight_nonneg n w) (hZ_smooth_nn _)))
          (fun a => ?_) (h1_sum.mul_left (((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u)) *
            (∑' a' : ℕ, stepWeight a' * Real.exp (-(1 / 2 : ℝ) * stepVal a')) ^ n))
        have hinner : ∑' w : Fin n → ℕ, walkWeight n w * goldieSmooth Z (u - stepVal a - walkSum n w) ≤
            ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * (u - stepVal a))) *
              (∑' a' : ℕ, stepWeight a' * Real.exp (-(1 / 2 : ℝ) * stepVal a')) ^ n := by
          rw [← hmn.2, ← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun w => ?_) (hsum_wZ n _) (hmn.1.mul_left _)
          have h1 := mul_le_mul_of_nonneg_left (hZ_smooth_ub (u - stepVal a - walkSum n w)) (walkWeight_nonneg n w)
          refine h1.trans_eq ?_
          rw [show (1 / 2 : ℝ) * (u - stepVal a - walkSum n w) =
                (1 / 2 : ℝ) * (u - stepVal a) + (-(1 / 2 : ℝ) * walkSum n w) by ring,
              Real.exp_add]; ring
        have hmul := mul_le_mul_of_nonneg_left hinner (stepWeight_nonneg a)
        refine hmul.trans_eq ?_
        rw [show (1 / 2 : ℝ) * (u - stepVal a) = (1 / 2 : ℝ) * u + (-(1 / 2 : ℝ) * stepVal a) by ring,
            Real.exp_add]; ring
      -- Equiv `ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ)` for folding the first step
      have hfold : ∀ (k : ℕ) (F : ℝ → ℝ),
          (∀ x, 0 ≤ F x) →
          (∀ x, Summable (fun w : Fin k → ℕ => walkWeight k w * F (x - walkSum k w))) →
          Summable (fun w : Fin (k + 1) → ℕ => walkWeight (k + 1) w * F (u - walkSum (k + 1) w)) →
          (∑' a : ℕ, stepWeight a * ∑' w : Fin k → ℕ, walkWeight k w * F (u - stepVal a - walkSum k w)) =
            ∑' w : Fin (k + 1) → ℕ, walkWeight (k + 1) w * F (u - walkSum (k + 1) w) := by
        intro k F _ _ hs_k1
        let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) :=
          { toFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
            invFun := fun w => (w 0, Fin.tail w)
            left_inv := fun ⟨a, v⟩ => Prod.ext
              (Fin.cons_zero (α := fun _ => ℕ) a v)
              (funext fun i => Fin.cons_succ (α := fun _ => ℕ) a v i)
            right_inv := fun w => funext fun i => Fin.cases
              (Fin.cons_zero (α := fun _ => ℕ) (w 0) (Fin.tail w))
              (fun j => Fin.cons_succ (α := fun _ => ℕ) (w 0) (Fin.tail w) j) i }
        rw [← e.tsum_eq]
        have hs_prod : Summable (fun p : ℕ × (Fin k → ℕ) =>
            walkWeight (k + 1) (e p) * F (u - walkSum (k + 1) (e p))) :=
          (e.summable_iff (f := fun w => walkWeight (k + 1) w * F (u - walkSum (k + 1) w))).mpr hs_k1
        rw [hs_prod.tsum_prod]
        refine tsum_congr fun a => ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun v => ?_
        change stepWeight a * (walkWeight k v * F (u - stepVal a - walkSum k v)) =
          walkWeight (k + 1) (Fin.cons (α := fun _ => ℕ) a v) *
            F (u - walkSum (k + 1) (Fin.cons (α := fun _ => ℕ) a v))
        unfold walkWeight walkSum
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [sub_sub, mul_assoc]
      have hsum_split :
          (∑' a : ℕ, stepWeight a * goldieSmooth Z (u - stepVal a)) ≤
            (∑ k ∈ Finset.range n, ∑' w : Fin (k + 1) → ℕ, walkWeight (k + 1) w * fpos (u - walkSum (k + 1) w)) +
              ∑' w : Fin (n + 1) → ℕ, walkWeight (n + 1) w * goldieSmooth Z (u - walkSum (n + 1) w) := by
        have h1 : (∑' a : ℕ, stepWeight a * goldieSmooth Z (u - stepVal a)) ≤
            ∑' a : ℕ, ((∑ k ∈ Finset.range n, stepWeight a * ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - stepVal a - walkSum k w)) +
              stepWeight a * ∑' w : Fin n → ℕ, walkWeight n w * goldieSmooth Z (u - stepVal a - walkSum n w)) := by
          refine Summable.tsum_le_tsum (fun a => ?_) hsum_aZ ((summable_sum fun k _ => hsum_a_f k).add hsum_a_rem)
          rw [← Finset.mul_sum]; exact hterm_le a
        refine h1.trans_eq ?_
        rw [(summable_sum fun k _ => hsum_a_f k).tsum_add hsum_a_rem,
            Summable.tsum_finsetSum fun k _ => hsum_a_f k]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => hfold k fpos hfpos_nn (hsum_wf k) (hsum_wf (k + 1) u)
        · exact hfold n (goldieSmooth Z) hZ_smooth_nn (hsum_wZ n) (hsum_wZ (n + 1) u)
      have hrange_shift :
          (∑ k ∈ Finset.range (n + 1), ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - walkSum k w)) =
            fpos u + ∑ k ∈ Finset.range n, ∑' w : Fin (k + 1) → ℕ, walkWeight (k + 1) w * fpos (u - walkSum (k + 1) w) := by
        rw [Finset.sum_range_succ']
        have h0 : (∑' w : Fin 0 → ℕ, walkWeight 0 w * fpos (u - walkSum 0 w)) = fpos u := by
          have huniq : ∀ w : Fin 0 → ℕ, w = Fin.elim0 := fun w => funext fun i => i.elim0
          rw [tsum_eq_single Fin.elim0 (fun w hw => absurd (huniq w) hw)]
          simp [walkWeight, walkSum]
        rw [h0, add_comm]
      linarith [hR_le_fpos u]
  -- Step 5: Bound the finite-`n` sum uniformly via DRI + first-entry potential, then let `n → ∞`
  have hsmooth_bound : ∀ u : ℝ,
      goldieSmooth Z u ≤
        (3 / 4 : ℝ) * (Real.exp 1 / (1 - Real.exp (-1))) *
          (Real.exp (1 / 2) / (1 - alphaP 3 (1 / 2) (3 / 2))) * E := by
    intro u
    set U_bound : ℝ := Real.exp (1 / 2) / (1 - alphaP 3 (1 / 2) (3 / 2))
    have hsum_le : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, ∑' w : Fin k → ℕ, walkWeight k w * fpos (u - walkSum k w)) ≤
          U_bound * ((Real.exp 1 / (1 - Real.exp (-1))) * ((3 / 4 : ℝ) * E)) :=
      fun n => goldie_walk_dri_sum_le fpos hfpos_nn hfpos_unit_le hdri_sum u n
    -- Remainder bound `≤ (2/3) C_p exp(u/2) * α(3/2)^n → 0`
    have hrem_le : ∀ n : ℕ,
        (∑' w : Fin n → ℕ, walkWeight n w * goldieSmooth Z (u - walkSum n w)) ≤
          ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u)) * (alphaP 3 (1 / 2) (3 / 2)) ^ n := by
      intro n
      have hmn := summable_walkWeight_mul_exp n (lam := 1 / 2) (by norm_num) (by norm_num)
      have ht : ∀ w : Fin n → ℕ,
          walkWeight n w * goldieSmooth Z (u - walkSum n w) ≤
            ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u)) *
              (walkWeight n w * Real.exp (-(1 / 2 : ℝ) * walkSum n w)) := by
        intro w
        have h1 := mul_le_mul_of_nonneg_left (hZ_smooth_ub (u - walkSum n w)) (walkWeight_nonneg n w)
        refine h1.trans_eq ?_
        rw [show (1 / 2 : ℝ) * (u - walkSum n w) = (1 / 2 : ℝ) * u + (-(1 / 2 : ℝ) * walkSum n w) by ring,
            Real.exp_add]; ring
      have h1 := Summable.tsum_le_tsum ht
        (Summable.of_nonneg_of_le (fun w => mul_nonneg (walkWeight_nonneg n w) (hZ_smooth_nn _))
          ht (hmn.1.mul_left _)) (hmn.1.mul_left _)
      rw [tsum_mul_left, hmn.2,
          (theorem_walk_mgf_and_first_entry_potential.1 (1 / 2) (by norm_num) (by norm_num)).1,
          show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h1
      exact h1
    have hbound_n : ∀ n : ℕ,
        goldieSmooth Z u ≤
          U_bound * ((Real.exp 1 / (1 - Real.exp (-1))) * ((3 / 4 : ℝ) * E)) +
            ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u)) * (alphaP 3 (1 / 2) (3 / 2)) ^ n := fun n =>
      (hiter n u).trans (add_le_add (hsum_le n) (hrem_le n))
    have htend : Tendsto (fun n : ℕ =>
        U_bound * ((Real.exp 1 / (1 - Real.exp (-1))) * ((3 / 4 : ℝ) * E)) +
          ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u)) * (alphaP 3 (1 / 2) (3 / 2)) ^ n)
        atTop (nhds (U_bound * ((Real.exp 1 / (1 - Real.exp (-1))) * ((3 / 4 : ℝ) * E)) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
        (alphaP_pos (by norm_num) half_pos half_lt_one (by norm_num)).le
        theorem_walk_mgf_and_first_entry_potential.2.1.2
      simpa using hpow.const_mul ((2 / 3 : ℝ) * C_p * Real.exp ((1 / 2 : ℝ) * u))
    have hlim := ge_of_tendsto htend (Eventually.of_forall hbound_n)
    rw [add_zero] at hlim
    refine hlim.trans_eq ?_
    dsimp only [U_bound]; ring
  -- Step 6: 2-line monotone unsmoothing `Z u ≤ 3 * goldieSmooth Z u`
  have hunsmooth : ∀ u : ℝ, Z u ≤ 3 * goldieSmooth Z u := by
    intro u
    have hlow_int : IntegrableOn (fun v : ℝ => (Z u * Real.exp (-3 * u)) * Real.exp (3 * v)) (Set.Iic u) volume :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3) u).const_mul _
    have hlow_le : ∫ v in Set.Iic u, (Z u * Real.exp (-3 * u)) * Real.exp (3 * v) ≤ goldieSmooth Z u := by
      refine setIntegral_mono_on hlow_int (hZ_smooth_int u) measurableSet_Iic fun v hv => ?_
      change v ≤ u at hv
      have hGv : G (Real.exp u) ≤ G (Real.exp v) := hG_anti_exp hv
      have hZv : Real.exp (-2 * (u - v)) * Z u ≤ Z v := by
        dsimp only [Z]
        have h1 := mul_le_mul_of_nonneg_left hGv (Real.exp_pos (2 * v)).le
        refine le_trans ?_ h1
        rw [← mul_assoc, ← Real.exp_add]
        have : -2 * (u - v) + 2 * u = 2 * v := by ring
        rw [this]
      have h2 := mul_le_mul_of_nonneg_left hZv (Real.exp_pos (-(u - v))).le
      refine le_trans (le_of_eq ?_) h2
      calc (Z u * Real.exp (-3 * u)) * Real.exp (3 * v)
          = (Real.exp (-3 * u) * Real.exp (3 * v)) * Z u := by ring
        _ = Real.exp (-3 * u + 3 * v) * Z u := by rw [← Real.exp_add]
        _ = Real.exp (-(u - v) + -2 * (u - v)) * Z u := by congr 2; ring
        _ = Real.exp (-(u - v)) * (Real.exp (-2 * (u - v)) * Z u) := by rw [Real.exp_add, mul_assoc]
    rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 3) u] at hlow_le
    have hcancel : Real.exp (-3 * u) * Real.exp (3 * u) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hlhs : (Z u * Real.exp (-3 * u)) * (Real.exp (3 * u) / 3) = (1 / 3 : ℝ) * Z u := by
      calc (Z u * Real.exp (-3 * u)) * (Real.exp (3 * u) / 3)
          = (1 / 3 : ℝ) * Z u * (Real.exp (-3 * u) * Real.exp (3 * u)) := by ring
        _ = (1 / 3 : ℝ) * Z u * 1 := by rw [hcancel]
        _ = (1 / 3 : ℝ) * Z u := mul_one _
    linarith
  refine ⟨goldieConst_lt.1, fun t ht => ?_⟩
  have hZ_log : Z (Real.log t) = t ^ 2 * G t := by
    dsimp only [Z]
    rw [Real.exp_log ht, show 2 * Real.log t = Real.log t + Real.log t by ring,
        Real.exp_add, Real.exp_log ht, sq]
  have hbound : t ^ 2 * G t ≤ goldieConst * E := by
    rw [← hZ_log]
    have h1 := hunsmooth (Real.log t)
    have h2 := mul_le_mul_of_nonneg_left (hsmooth_bound (Real.log t)) (by norm_num : (0 : ℝ) ≤ 3)
    refine (h1.trans h2).trans_eq ?_
    unfold goldieConst; ring
  exact ⟨hbound, hbound.trans (mul_le_mul_of_nonneg_right goldieConst_lt.2.le hE)⟩

end Pillar1BZeroBlackwellGoldie

/-! ============================================================================================
## PILLAR 1C: Limit Tail `syrLimitTail`, Doob Maximal Weak-`L^2` Lift, & Uniform Weak-`L^2`
============================================================================================ -/

section Pillar1CUniformWeakL2AndDoobMax

/-- Lower-limit finite-level tail `liminf_{m → ∞} G_m(t)`. -/
noncomputable def syrTailLiminf (t : ℝ) : ℝ :=
  Filter.liminf (fun m : ℕ => syrTail m t) atTop

/-- Right-continuous stationary limit tail `G(t) = sup_{s > t} liminf_{m → ∞} G_m(s)`. -/
noncomputable def syrLimitTail (t : ℝ) : ℝ :=
  sSup (syrTailLiminf '' Set.Ioi t)

/-- Stationary log-scale tail `Z(u) = e^{2u} G(e^u)`. -/
noncomputable def syrLimitZ (u : ℝ) : ℝ :=
  Real.exp (2 * u) * syrLimitTail (Real.exp u)

/-- Stationary log-scale renewal defect `R(u) = Z(u) - ∑' a, (3/4^{a+1}) Z(u - (log 3 - (a+1) log 2))`. -/
noncomputable def syrLimitR (u : ℝ) : ℝ :=
  syrLimitZ u - ∑' a : ℕ, stepWeight a * syrLimitZ (u - stepVal a)

/-- Finite-level Doob maximal function `h_m^*(x) = max_{0 ≤ k ≤ m} h_k(x mod 3^k)` on `ZMod (3^m)`. -/
noncomputable def syrDoobMax (m : ℕ) (x : ZMod (3 ^ m)) : ℝ :=
  (Finset.range (m + 1)).sup'
    (show (Finset.range (m + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩)
    (fun k => syrDensity 3 (1 / 2) k (ZMod.cast x))

/-- Finite-level Doob maximal tail `3^{-m} #{x ∈ ZMod (3^m) : h_m^*(x) > t}`. -/
noncomputable def syrDoobMaxTail (m : ℕ) (t : ℝ) : ℝ :=
  ((3 : ℝ) ^ m)⁻¹ *
    ((Finset.univ.filter (fun x : ZMod (3 ^ m) => t < syrDoobMax m x)).card : ℝ)

private lemma syrTail_markov (m : ℕ) {s : ℝ} (hs : 0 < s) : syrTail m s ≤ 1 / s := by
  unfold syrTail
  set S := Finset.univ.filter (fun y : ZMod (3 ^ m) => s < syrDensity 3 (1 / 2) m y)
  have hsum_le : s * (S.card : ℝ) ≤ (3 : ℝ) ^ m := by
    calc s * (S.card : ℝ)
        = ∑ _y ∈ S, s := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ S, syrDensity 3 (1 / 2) m y :=
          Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.le
      _ ≤ ∑ y : ZMod (3 ^ m), syrDensity 3 (1 / 2) m y :=
          Finset.sum_le_univ_sum_of_nonneg fun y => syrDensity_three_half_nonneg m y
      _ = (3 : ℝ) ^ m := by
          simp_rw [syrDensity_three_half_eq_h_m]
          exact Syracuse3Adic.h_m_sum_eq m
  have hdiv : (S.card : ℝ) ≤ (3 : ℝ) ^ m / s := (le_div_iff₀ hs).mpr (by linarith)
  calc ((3 : ℝ) ^ m)⁻¹ * (S.card : ℝ)
      ≤ ((3 : ℝ) ^ m)⁻¹ * ((3 : ℝ) ^ m / s) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 1 / s := by
        have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h3ne]

private lemma syrTail_bddBelow (t : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (fun m : ℕ => syrTail m t) :=
  ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun m => syrTail_nonneg m t)⟩

private lemma syrTail_bddAbove (t : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ => syrTail m t) :=
  ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun m => syrTail_le_one m t)⟩

private lemma syrTailLiminf_nonneg (t : ℝ) : 0 ≤ syrTailLiminf t :=
  Filter.le_liminf_of_le (syrTail_bddAbove t).isCoboundedUnder_ge
    (Eventually.of_forall fun m => syrTail_nonneg m t)

private lemma syrTailLiminf_le_one (t : ℝ) : syrTailLiminf t ≤ 1 :=
  Filter.liminf_le_of_frequently_le (Frequently.of_forall fun m => syrTail_le_one m t)
    (syrTail_bddBelow t)

private lemma syrTailLiminf_antitone : Antitone syrTailLiminf := by
  intro t₁ t₂ hle
  exact Filter.liminf_le_liminf (Eventually.of_forall fun m => syrTail_antitone m hle)
    (syrTail_bddBelow t₂) (syrTail_bddAbove t₁).isCoboundedUnder_ge

private lemma syrLimitTail_bddAbove (t : ℝ) : BddAbove (syrTailLiminf '' Set.Ioi t) :=
  ⟨1, fun _ ⟨s, _, hs⟩ => hs ▸ syrTailLiminf_le_one s⟩

private lemma syrLimitTail_nonempty (t : ℝ) : (syrTailLiminf '' Set.Ioi t).Nonempty :=
  ⟨syrTailLiminf (t + 1), t + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩

lemma syrLimitTail_nonneg (t : ℝ) : 0 ≤ syrLimitTail t :=
  (syrTailLiminf_nonneg (t + 1)).trans
    (le_csSup (syrLimitTail_bddAbove t) ⟨t + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩)

lemma syrLimitTail_le_one (t : ℝ) : syrLimitTail t ≤ 1 :=
  csSup_le (syrLimitTail_nonempty t) fun _ ⟨s, _, hs⟩ => hs ▸ syrTailLiminf_le_one s

lemma syrLimitTail_antitone : Antitone syrLimitTail := by
  intro t₁ t₂ hle
  exact csSup_le_csSup (syrLimitTail_bddAbove t₁) (syrLimitTail_nonempty t₂)
    (Set.image_mono fun s hs => lt_of_le_of_lt hle hs)

/-- Exact fiber cardinality for `ZMod.cast : ZMod (3^n) → ZMod (3^M)` (`M ≤ n`). -/
private lemma card_cast_fiber3_w257 {M n : ℕ} (hMn : M ≤ n) (z : ZMod (3 ^ M)) :
    (Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z)).card =
      3 ^ (n - M) := by
  let f : ℕ → ZMod (3 ^ n) := fun q => ((z.val + q * 3 ^ M : ℕ) : ZMod (3 ^ n))
  have hpow : 3 ^ M * 3 ^ (n - M) = 3 ^ n := by rw [← pow_add, Nat.add_sub_of_le hMn]
  have hz_lt : z.val < 3 ^ M := ZMod.val_lt z
  have hproj_iff : ∀ y : ZMod (3 ^ n), (ZMod.cast y : ZMod (3 ^ M)) = z ↔ y.val % 3 ^ M = z.val := by
    intro y
    rw [← Syracuse3Adic.proj3_eq_cast hMn]
    have hcast : Syracuse3Adic.proj3 hMn y = (y.val : ZMod (3 ^ M)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
    rw [hcast]
    constructor
    · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast] at this
    · intro h; apply ZMod.val_injective (3 ^ M); rw [ZMod.val_natCast]; exact h
  have hbij : Finset.image f (Finset.range (3 ^ (n - M))) =
      Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, hproj_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hlt : z.val + q * 3 ^ M < 3 ^ n := by
        have : (q + 1) * 3 ^ M ≤ 3 ^ (n - M) * 3 ^ M := Nat.mul_le_mul_right _ (by omega)
        nlinarith [hpow]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz_lt]
    · intro hmod
      refine ⟨y.val / 3 ^ M, ?_, ?_⟩
      · have hylt : y.val < 3 ^ (n - M) * 3 ^ M := by rw [mul_comm, hpow]; exact ZMod.val_lt y
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · have hrec : z.val + (y.val / 3 ^ M) * 3 ^ M = y.val := by
          have := Nat.mod_add_div y.val (3 ^ M); rw [hmod] at this; linarith
        dsimp only [f]; rw [hrec, ZMod.natCast_zmod_val]
  rw [← hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hq₁ hq₂
  have hlt1 : z.val + q₁ * 3 ^ M < 3 ^ n := by
    have : (q₁ + 1) * 3 ^ M ≤ 3 ^ (n - M) * 3 ^ M := Nat.mul_le_mul_right _ (by omega)
    nlinarith [hpow]
  have hlt2 : z.val + q₂ * 3 ^ M < 3 ^ n := by
    have : (q₂ + 1) * 3 ^ M ≤ 3 ^ (n - M) * 3 ^ M := Nat.mul_le_mul_right _ (by omega)
    nlinarith [hpow]
  have hval := congrArg ZMod.val heq
  dsimp only [f] at hval
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (by omega : q₁ * 3 ^ M = q₂ * 3 ^ M)

/-- Pullback of any level-`M` function to level `n ≥ M` preserves Haar average. -/
private lemma avg_pullback_w257 {M n : ℕ} (hMn : M ≤ n) (g : ZMod (3 ^ M) → ℝ) :
    ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), g (ZMod.cast y) =
      ((3 : ℝ) ^ M)⁻¹ * ∑ z : ZMod (3 ^ M), g z := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M))) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ z : ZMod (3 ^ M),
      (∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z),
        g (ZMod.cast y)) = (3 : ℝ) ^ (n - M) * g z := by
    intro z
    calc ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z),
            g (ZMod.cast y)
        = ∑ _y ∈ Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z), g z :=
          Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      _ = ((Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z)).card : ℝ) * g z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (3 : ℝ) ^ (n - M) * g z := by rw [card_cast_fiber3_w257 hMn z]; push_cast; rfl
  simp_rw [hfib, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hpow : (3 : ℝ) ^ M * (3 : ℝ) ^ (n - M) = (3 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hMn]
  have h3M : (3 : ℝ) ^ M ≠ 0 := by positivity
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h3M, h3n]
  linarith [hpow]

/-- Exact Lévy–Cauchy tail comparison from `Syracuse3Adic.oscL1 m n` (`m ≤ n`, `δ > 0`). -/
private lemma syrTail_levy_cauchy {m n : ℕ} (hmn : m ≤ n) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    syrTail n t ≤ syrTail m (t - δ) + Syracuse3Adic.oscL1 m n / δ ∧
    syrTail m (t + δ) ≤ syrTail n t + Syracuse3Adic.oscL1 m n / δ := by
  have htail_ind : ∀ (k : ℕ) (s : ℝ),
      syrTail k s = ((3 : ℝ) ^ k)⁻¹ * ∑ y : ZMod (3 ^ k),
        if s < Syracuse3Adic.h_m k y then (1 : ℝ) else 0 := by
    intro k s
    unfold syrTail
    congr 1
    simp_rw [syrDensity_three_half_eq_h_m]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpull : ∀ s : ℝ,
      syrTail m s = ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n),
        if s < Syracuse3Adic.h_m m (ZMod.cast y) then (1 : ℝ) else 0 := by
    intro s
    rw [htail_ind m s, ← avg_pullback_w257 hmn (fun z => if s < Syracuse3Adic.h_m m z then (1 : ℝ) else 0)]
  constructor
  · rw [htail_ind n t, hpull (t - δ)]
    unfold Syracuse3Adic.oscL1
    rw [mul_div_assoc, ← mul_add, Finset.sum_div, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    by_cases h1 : t < Syracuse3Adic.h_m n y
    · rw [ite_eq_left h1]
      by_cases h2 : t - δ < Syracuse3Adic.h_m m (ZMod.cast y)
      · rw [ite_eq_left h2]
        have : 0 ≤ |Syracuse3Adic.h_m n y - Syracuse3Adic.h_m m (ZMod.cast y)| / δ :=
          div_nonneg (abs_nonneg _) hδ.le
        linarith
      · rw [ite_eq_right h2, zero_add, one_le_div hδ]
        have hdiff : δ < Syracuse3Adic.h_m n y - Syracuse3Adic.h_m m (ZMod.cast y) := by linarith
        exact hdiff.le.trans (le_abs_self _)
    · rw [ite_eq_right h1]
      have hnn1 : 0 ≤ (if t - δ < Syracuse3Adic.h_m m (ZMod.cast y) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hnn2 : 0 ≤ |Syracuse3Adic.h_m n y - Syracuse3Adic.h_m m (ZMod.cast y)| / δ :=
        div_nonneg (abs_nonneg _) hδ.le
      linarith
  · rw [hpull (t + δ), htail_ind n t]
    unfold Syracuse3Adic.oscL1
    rw [mul_div_assoc, ← mul_add, Finset.sum_div, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    by_cases h1 : t + δ < Syracuse3Adic.h_m m (ZMod.cast y)
    · rw [ite_eq_left h1]
      by_cases h2 : t < Syracuse3Adic.h_m n y
      · rw [ite_eq_left h2]
        have : 0 ≤ |Syracuse3Adic.h_m n y - Syracuse3Adic.h_m m (ZMod.cast y)| / δ :=
          div_nonneg (abs_nonneg _) hδ.le
        linarith
      · rw [ite_eq_right h2, zero_add, one_le_div hδ]
        have hdiff : δ < Syracuse3Adic.h_m m (ZMod.cast y) - Syracuse3Adic.h_m n y := by linarith
        calc δ ≤ Syracuse3Adic.h_m m (ZMod.cast y) - Syracuse3Adic.h_m n y := hdiff.le
          _ = -(Syracuse3Adic.h_m n y - Syracuse3Adic.h_m m (ZMod.cast y)) := by ring
          _ ≤ |Syracuse3Adic.h_m n y - Syracuse3Adic.h_m m (ZMod.cast y)| := neg_le_abs _
    · rw [ite_eq_right h1]
      have hnn1 : 0 ≤ (if t < Syracuse3Adic.h_m n y then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hnn2 : 0 ≤ |Syracuse3Adic.h_m n y - Syracuse3Adic.h_m m (ZMod.cast y)| / δ :=
        div_nonneg (abs_nonneg _) hδ.le
      linarith

/-- At every continuity point `t` of `syrLimitTail`, `syrTail m t → syrLimitTail t` unconditionally
(via Wave 250A's unconditional `theorem_unconditional_taoProp114`). -/
private lemma syrTail_tendsto_at_continuous {t : ℝ} (hcont : ContinuousAt syrLimitTail t) :
    Tendsto (fun m : ℕ => syrTail m t) atTop (nhds (syrLimitTail t)) := by
  obtain ⟨C, hC, hosc⟩ := theorem_unconditional_taoProp114
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by linarith)
  set δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  -- Upper bound: `syrTailLiminf (t - δ) ≤ syrLimitTail (t - 2 δ) < syrLimitTail t + ε / 4`
  have hup_lim : syrTailLiminf (t - δ) < syrLimitTail t + ε / 2 := by
    have h1 : syrTailLiminf (t - δ) ≤ syrLimitTail (t - 2 * δ) :=
      le_csSup (syrLimitTail_bddAbove (t - 2 * δ)) ⟨t - δ, Set.mem_Ioi.mpr (by linarith), rfl⟩
    have hdist : dist (t - 2 * δ) t < r := by
      rw [Real.dist_eq, show (t - 2 * δ) - t = -(2 * δ) by ring, abs_neg,
          abs_of_pos (by positivity : 0 < 2 * δ)]
      dsimp only [δ]; linarith
    have h2 : |syrLimitTail (t - 2 * δ) - syrLimitTail t| < ε / 4 := by
      simpa [Real.dist_eq] using hball hdist
    linarith [(abs_lt.mp h2).2]
  have hfreq_up : ∃ᶠ m in atTop, syrTail m (t - δ) < syrLimitTail t + ε / 2 :=
    Filter.frequently_lt_of_liminf_lt (syrTail_bddAbove (t - δ)).isCoboundedUnder_ge hup_lim
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max 1 (2 * C / (ε * δ)))
  have hex_m1 : ∃ m : ℕ, M₁ ≤ m ∧ syrTail m (t - δ) < syrLimitTail t + ε / 2 := by
    rcases (Filter.frequently_atTop.mp hfreq_up) M₁ with ⟨m, hm1, hm2⟩
    exact ⟨m, hm1, hm2⟩
  obtain ⟨m₁, hm₁_ge, hm₁_lt⟩ := hex_m1
  have hm₁_pos : 1 ≤ m₁ := by
    have h1lt : (1 : ℝ) < (M₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM₁
    have : 1 < M₁ := by exact_mod_cast h1lt
    omega
  have hosc_m1 : C / ((m₁ : ℝ) ^ 3 * δ) < ε / 2 := by
    have hm1R : 2 * C / (ε * δ) < (m₁ : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM₁) (by exact_mod_cast hm₁_ge)
    have hm1_gt1 : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_pos
    have hm1_sq : (m₁ : ℝ) ≤ (m₁ : ℝ) ^ 2 := by nlinarith
    have hm1_cube : (m₁ : ℝ) ≤ (m₁ : ℝ) ^ 3 := by rw [pow_succ]; nlinarith
    have hden_pos : 0 < (m₁ : ℝ) ^ 3 * δ := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h2 : 2 * C < (m₁ : ℝ) * (ε * δ) := (div_lt_iff₀ (by positivity)).mp hm1R
    nlinarith
  -- Lower bound: pick `s > t + 2 δ` with `syrLimitTail t - ε / 4 < syrTailLiminf s`
  have hlo_lim : syrLimitTail t - ε / 4 < syrLimitTail (t + 2 * δ) := by
    have hdist : dist (t + 2 * δ) t < r := by
      rw [Real.dist_eq, show (t + 2 * δ) - t = 2 * δ by ring,
          abs_of_pos (by positivity : 0 < 2 * δ)]
      dsimp only [δ]; linarith
    have h2 : |syrLimitTail (t + 2 * δ) - syrLimitTail t| < ε / 4 := by
      simpa [Real.dist_eq] using hball hdist
    linarith [(abs_lt.mp h2).1]
  obtain ⟨y, ⟨s, hs_gt, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup (syrLimitTail_nonempty (t + 2 * δ)) hlo_lim
  have hs_pos : 0 < s - t := by change t + 2 * δ < s at hs_gt; linarith
  have hev_lo : ∀ᶠ m in atTop, syrLimitTail t - ε / 2 < syrTail m s :=
    Filter.eventually_lt_of_lt_liminf (by unfold syrTailLiminf at hy_gt; linarith) (syrTail_bddBelow s)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hev_lo
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt (max 1 (2 * C / (ε * (s - t))))
  set m₂ : ℕ := max M₂ M₃
  have hm₂_pos : 1 ≤ m₂ := by
    have h1lt : (1 : ℝ) < (M₃ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM₃
    have : 1 < M₃ := by exact_mod_cast h1lt
    omega
  have hosc_m2 : C / ((m₂ : ℝ) ^ 3 * (s - t)) < ε / 2 := by
    have hm2R : 2 * C / (ε * (s - t)) < (m₂ : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM₃) (by exact_mod_cast le_max_right M₂ M₃)
    have hm2_ge1 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂_pos
    have hm2_sq : (m₂ : ℝ) ≤ (m₂ : ℝ) ^ 2 := by nlinarith
    have hm2_cube : (m₂ : ℝ) ≤ (m₂ : ℝ) ^ 3 := by rw [pow_succ]; nlinarith
    have hden_pos : 0 < (m₂ : ℝ) ^ 3 * (s - t) := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h2 : 2 * C < (m₂ : ℝ) * (ε * (s - t)) := (div_lt_iff₀ (by positivity)).mp hm2R
    nlinarith
  refine ⟨max m₁ m₂, fun n hn => ?_⟩
  have hn1 : m₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : m₂ ≤ n := le_trans (le_max_right _ _) hn
  have hup_n : syrTail n t < syrLimitTail t + ε := by
    have hc := (syrTail_levy_cauchy hn1 t hδ).1
    have ho : Syracuse3Adic.oscL1 m₁ n / δ ≤ C / ((m₁ : ℝ) ^ 3 * δ) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (hosc m₁ n hm₁_pos hn1) hδ.le
    linarith
  have hlo_n : syrLimitTail t - ε < syrTail n t := by
    have hc := (syrTail_levy_cauchy hn2 t hs_pos).2
    rw [show t + (s - t) = s by ring] at hc
    have ho : Syracuse3Adic.oscL1 m₂ n / (s - t) ≤ C / ((m₂ : ℝ) ^ 3 * (s - t)) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (hosc m₂ n hm₂_pos hn2) hs_pos.le
    have hm2_gt : syrLimitTail t - ε / 2 < syrTail m₂ s := hM₂ m₂ (le_max_left _ _)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Unconditional uniform `L^{3/2}` tail bound on all `syrTail n` (`n ≥ 1`) and `syrLimitTail`,
directly from Wave 250A's unconditional `theorem_unconditional_taoProp114All`. -/
private lemma syrLimitTail_rpow_bound :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t → syrTail n t ≤ C_p * t ^ (-(3 : ℝ) / 2)) ∧
      (∀ t : ℝ, 0 < t → syrLimitTail t ≤ C_p * t ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨K, hK, htail⟩ := Syracuse3Adic.theorem_uniform_tail_bound theorem_unconditional_taoProp114All
    (1 / 2) (by norm_num)
  set C_p : ℝ := max K 1
  have hCp_ge1 : (1 : ℝ) ≤ C_p := le_max_right K 1
  have hCp_nn : 0 ≤ C_p := by linarith
  have hfin : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t → syrTail n t ≤ C_p * t ^ (-(3 : ℝ) / 2) := by
    intro n hn t ht
    by_cases ht1 : 1 ≤ t
    · have h1 := htail n hn t ht1
      have hrew : syrTail n t =
          (((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < Syracuse3Adic.h_m n y)).card : ℝ) / (3 : ℝ) ^ n) := by
        unfold syrTail
        simp_rw [syrDensity_three_half_eq_h_m]
        rw [div_eq_inv_mul]
      rw [hrew]
      have hexp : -((2 : ℝ) - 1 / 2) = -(3 : ℝ) / 2 := by norm_num
      rw [hexp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_pos_of_pos ht _).le)
    · have ht_lt1 : t ≤ 1 := le_of_not_ge ht1
      have hrpow_ge1 : (1 : ℝ) ≤ t ^ (-(3 : ℝ) / 2) := by
        have h1 : t ^ ((3 : ℝ) / 2) ≤ (1 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow ht.le ht_lt1 (by norm_num)
        rw [Real.one_rpow] at h1
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg ht.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ht _)).mpr h1
      calc syrTail n t ≤ 1 := syrTail_le_one n t
        _ ≤ C_p * t ^ (-(3 : ℝ) / 2) := by nlinarith
  have hlim : ∀ t : ℝ, 0 < t → syrLimitTail t ≤ C_p * t ^ (-(3 : ℝ) / 2) := by
    intro t ht
    refine csSup_le (syrLimitTail_nonempty t) ?_
    rintro _ ⟨s, hs, rfl⟩
    change t < s at hs
    have hs_pos : 0 < s := lt_trans ht hs
    have hli : syrTailLiminf s ≤ C_p * s ^ (-(3 : ℝ) / 2) := by
      refine Filter.liminf_le_of_frequently_le ?_ (syrTail_bddBelow s)
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N 1, le_max_left _ _, hfin (max N 1) (le_max_right _ _) s hs_pos⟩
    have hmono : s ^ (-(3 : ℝ) / 2) ≤ t ^ (-(3 : ℝ) / 2) := by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hs_pos.le, Real.rpow_neg ht.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht _) (Real.rpow_le_rpow ht.le hs.le (by norm_num))
    exact hli.trans (mul_le_mul_of_nonneg_left hmono hCp_nn)
  exact ⟨C_p, hCp_nn, hfin, hlim⟩

/-- Exact iterated 3-adic martingale fiber sum: for `k ≤ m` and `z : ZMod (3^k)`,
`∑_{x mod 3^k = z} h_m(x) = 3^{m - k} * h_k(z)`. -/
private lemma syrDensity_martingale_fiber_iter {k m : ℕ} (hkm : k ≤ m) (z : ZMod (3 ^ k)) :
    (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ m) => (ZMod.cast x : ZMod (3 ^ k)) = z),
      syrDensity 3 (1 / 2) m x) = (3 : ℝ) ^ (m - k) * syrDensity 3 (1 / 2) k z := by
  simp_rw [syrDensity_three_half_eq_h_m]
  induction m, hkm using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [Finset.sum_eq_single z]
    · intro x hx hne
      have hcast := (Finset.mem_filter.mp hx).2
      rw [ZMod.cast_id] at hcast
      exact absurd hcast hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, by simp [ZMod.cast_id]⟩) hnot
  | succ m hkm ih =>
    have hcomp : ∀ x : ZMod (3 ^ (m + 1)),
        (ZMod.cast (ZMod.cast x : ZMod (3 ^ m)) : ZMod (3 ^ k)) = (ZMod.cast x : ZMod (3 ^ k)) := by
      intro x
      rw [← Syracuse3Adic.proj3_eq_cast hkm, ← Syracuse3Adic.proj3_eq_cast (Nat.le_succ m),
          ← Syracuse3Adic.proj3_eq_cast (hkm.trans (Nat.le_succ m)), Syracuse3Adic.proj3_comp]
    set S_m := Finset.univ.filter (fun y : ZMod (3 ^ m) => (ZMod.cast y : ZMod (3 ^ k)) = z)
    set S_m1 := Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ k)) = z)
    have hmaps : ∀ x ∈ S_m1, (ZMod.cast x : ZMod (3 ^ m)) ∈ S_m := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [hcomp x]; exact hx.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_eq : ∀ y ∈ S_m,
        (∑ x ∈ S_m1.filter (fun x => (ZMod.cast x : ZMod (3 ^ m)) = y), Syracuse3Adic.h_m (m + 1) x) =
          3 * Syracuse3Adic.h_m m y := by
      intro y hy
      have hfilt : S_m1.filter (fun x => (ZMod.cast x : ZMod (3 ^ m)) = y) =
          Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y) := by
        ext x
        simp only [S_m1, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rw [← hcomp x, h]
          exact (Finset.mem_filter.mp hy).2
      rw [hfilt]
      have hmart := Syracuse3Adic.h_m_martingale_fiber m y
      linarith
    rw [Finset.sum_congr rfl hfib_eq, ← Finset.mul_sum, ih]
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    rw [hsub, pow_succ']; ring

/-- Martingale Jensen monotonicity for `u ↦ max (u - c) 0` (`m ≤ n`). -/
private lemma syrDensity_excess_monotone {m n : ℕ} (hmn : m ≤ n) (c : ℝ) :
    ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m z - c) 0 ≤
      ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), max (syrDensity 3 (1 / 2) n y - c) 0 := by
  have hfib_le : ∀ z : ZMod (3 ^ m),
      (3 : ℝ) ^ (n - m) * max (syrDensity 3 (1 / 2) m z - c) 0 ≤
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ m)) = z),
          max (syrDensity 3 (1 / 2) n y - c) 0 := by
    intro z
    set Fz := Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ m)) = z)
    have hcard : (Fz.card : ℝ) = (3 : ℝ) ^ (n - m) := by
      rw [card_cast_fiber3_w257 hmn z]; push_cast; rfl
    have hsum_eq : (3 : ℝ) ^ (n - m) * (syrDensity 3 (1 / 2) m z - c) =
        ∑ y ∈ Fz, (syrDensity 3 (1 / 2) n y - c) := by
      rw [Finset.sum_sub_distrib, syrDensity_martingale_fiber_iter hmn z,
          Finset.sum_const, nsmul_eq_mul, hcard]; ring
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, hsum_eq]
    exact max_le (Finset.sum_le_sum fun y _ => le_max_left _ _)
      (Finset.sum_nonneg fun y _ => le_max_right _ _)
  have hsum_all : (3 : ℝ) ^ (n - m) * ∑ z : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m z - c) 0 ≤
      ∑ y : ZMod (3 ^ n), max (syrDensity 3 (1 / 2) n y - c) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ m))) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_le_sum fun z _ => hfib_le z
  have hpow : (3 : ℝ) ^ m * (3 : ℝ) ^ (n - m) = (3 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  calc ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m z - c) 0
      = ((3 : ℝ) ^ n)⁻¹ * ((3 : ℝ) ^ (n - m) * ∑ z : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m z - c) 0) := by
        have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
        have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
        rw [← mul_assoc]; congr 1; field_simp [h3m, h3n]; linarith [hpow]
    _ ≤ ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), max (syrDensity 3 (1 / 2) n y - c) 0 :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)

/-- Exact layer-cake identity on `Set.Ioi c`:
`∫ s in Set.Ioi c, syrTail m s = 3^{-m} ∑_y max (h_m(y) - c) 0`. -/
private lemma syrTail_layer_cake_Ioi (m : ℕ) (c : ℝ) :
    ∫ s in Set.Ioi c, syrTail m s =
      ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m y - c) 0 := by
  have hpoint : ∀ a : ℝ,
      IntegrableOn (fun s : ℝ => if s < a then (1 : ℝ) else 0) (Set.Ioi c) volume ∧
      ∫ s in Set.Ioi c, (if s < a then (1 : ℝ) else 0) = max (a - c) 0 := by
    intro a
    by_cases hca : c < a
    · have hrew : Set.EqOn (fun s : ℝ => if s < a then (1 : ℝ) else 0)
          ((Set.Ioo c a).indicator (fun _ => (1 : ℝ))) (Set.Ioi c) := by
        intro s hs
        change c < s at hs
        dsimp only
        by_cases hsa : s < a
        · rw [ite_eq_left hsa, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs, hsa⟩)]
        · rw [ite_eq_right hsa, Set.indicator_of_notMem fun h => hsa (Set.mem_Ioo.mp h).2]
      have hind_int : IntegrableOn ((Set.Ioo c a).indicator (fun _ => (1 : ℝ))) (Set.Ioi c) volume :=
        ((integrable_indicator_iff measurableSet_Ioo).mpr
          (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
      refine ⟨hind_int.congr_fun hrew.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
          setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
          setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
          smul_eq_mul, mul_one, max_eq_left (by linarith)]
    · have hzero : Set.EqOn (fun s : ℝ => if s < a then (1 : ℝ) else 0) (fun _ => (0 : ℝ)) (Set.Ioi c) := by
        intro s hs
        change c < s at hs
        exact ite_eq_right (by linarith)
      refine ⟨(integrableOn_zero (μ := volume) (s := Set.Ioi c)).congr_fun hzero.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, max_eq_right (by linarith)]
  have hfun : syrTail m = fun s => ((3 : ℝ) ^ m)⁻¹ *
      ∑ y : ZMod (3 ^ m), if s < syrDensity 3 (1 / 2) m y then (1 : ℝ) else 0 := by
    ext s; unfold syrTail; congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hfun, integral_const_mul,
      integral_finsetSum Finset.univ fun y _ => (hpoint (syrDensity 3 (1 / 2) m y)).1]
  congr 1
  exact Finset.sum_congr rfl fun y _ => (hpoint (syrDensity 3 (1 / 2) m y)).2

/-- **Pillar 1, Theorem 4 (`theorem_finite_doob_weakL2_lift`):**
Unconditional discrete Doob weak-`L^2` maximal lift on `ZMod (3^m)` (Wave 256B Thm 1C):
1. For EVERY `m : ℕ` and EVERY `t > 0`, `syrTail m t ≤ syrDoobMaxTail m t` and
   `(t / 2) * syrDoobMaxTail m t ≤ ∫ s in Set.Ioi (t / 2), syrTail m s ≤ ∫ s in Set.Ioi (t / 2), syrLimitTail s`.
2. Finite-level weak-`L^2` lift: if `∀ s > 0, s ^ 2 * syrTail m s ≤ C`, then
   `∀ t > 0, t ^ 2 * syrDoobMaxTail m t ≤ 4 * C`.
3. Stationary-to-all-levels weak-`L^2` lift: if `∀ s > 0, s ^ 2 * syrLimitTail s ≤ C`, then
   for **EVERY `m : ℕ` and EVERY `t > 0`**:
   `t ^ 2 * syrTail m t ≤ t ^ 2 * syrDoobMaxTail m t ≤ 4 * C`. -/
theorem theorem_finite_doob_weakL2_lift :
    (∀ (m : ℕ) (t : ℝ), 0 < t →
      syrTail m t ≤ syrDoobMaxTail m t ∧
      (t / 2) * syrDoobMaxTail m t ≤ ∫ s in Set.Ioi (t / 2), syrTail m s ∧
      ∫ s in Set.Ioi (t / 2), syrTail m s ≤ ∫ s in Set.Ioi (t / 2), syrLimitTail s) ∧
    (∀ (m : ℕ) (C : ℝ), 0 ≤ C → (∀ s : ℝ, 0 < s → s ^ 2 * syrTail m s ≤ C) →
      ∀ t : ℝ, 0 < t → t ^ 2 * syrDoobMaxTail m t ≤ 4 * C) ∧
    (∀ (C : ℝ), 0 ≤ C → (∀ s : ℝ, 0 < s → s ^ 2 * syrLimitTail s ≤ C) →
      ∀ (m : ℕ) (t : ℝ), 0 < t →
        t ^ 2 * syrTail m t ≤ t ^ 2 * syrDoobMaxTail m t ∧
        t ^ 2 * syrDoobMaxTail m t ≤ 4 * C) := by
  have htail_le_max : ∀ (m : ℕ) (t : ℝ), syrTail m t ≤ syrDoobMaxTail m t := by
    intro m t
    unfold syrTail syrDoobMaxTail
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, lt_of_lt_of_le hx.2 ?_⟩
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      have hle := Finset.le_sup' (f := fun k => syrDensity 3 (1 / 2) k (ZMod.cast x)) hmem
      exact le_of_eq (by simp [ZMod.cast_id]) |>.trans hle
  -- Step 1: Discrete Doob maximal inequality `(t / 2) * syrDoobMaxTail m t ≤ ∫_{t/2}^∞ syrTail m s ds`
  have hdoob : ∀ (m : ℕ) (t : ℝ), 0 < t →
      (t / 2) * syrDoobMaxTail m t ≤ ∫ s in Set.Ioi (t / 2), syrTail m s := by
    intro m t ht
    rw [syrTail_layer_cake_Ioi m (t / 2)]
    unfold syrDoobMaxTail
    set S : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun x : ZMod (3 ^ m) => t < syrDoobMax m x)
    -- Partition `S` by first hitting level `k ∈ Finset.range (m + 1)`
    let A : ℕ → Finset (ZMod (3 ^ m)) := fun k =>
      Finset.univ.filter (fun x : ZMod (3 ^ m) =>
        t < syrDensity 3 (1 / 2) k (ZMod.cast x) ∧
        ∀ j : ℕ, j < k → syrDensity 3 (1 / 2) j (ZMod.cast x) ≤ t)
    have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) A := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hx₁.2.1, hx₂.2.2 k₁ hlt]
      · linarith [hx₂.2.1, hx₁.2.2 k₂ hgt]
    have hbiUnion : (Finset.range (m + 1)).biUnion A = S := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, A, S, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨k, hk, hgt, _⟩
        exact lt_of_lt_of_le hgt
          (Finset.le_sup' (f := fun k => syrDensity 3 (1 / 2) k (ZMod.cast x)) (Finset.mem_range.mpr hk))
      · intro hsup
        unfold syrDoobMax at hsup
        rw [Finset.lt_sup'_iff] at hsup
        have hex : ∃ k : ℕ, k < m + 1 ∧ t < syrDensity 3 (1 / 2) k (ZMod.cast x) := by
          rcases hsup with ⟨k, hk, hlt⟩
          exact ⟨k, Finset.mem_range.mp hk, hlt⟩
        let k₀ := Nat.find hex
        have hk₀ := Nat.find_spec hex
        refine ⟨k₀, hk₀.1, hk₀.2, fun j hj => ?_⟩
        by_contra hnot
        exact Nat.find_min hex hj ⟨lt_trans hj hk₀.1, lt_of_not_ge hnot⟩
    -- On each `A k` (`k ≤ m`), `t * #(A k) ≤ ∑_{x ∈ A k} h_m(x)` by martingale fibers
    have hAk_le : ∀ k ∈ Finset.range (m + 1),
        t * ((A k).card : ℝ) ≤ ∑ x ∈ A k, syrDensity 3 (1 / 2) m x := by
      intro k hk_mem
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      let B : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun z : ZMod (3 ^ k) =>
        t < syrDensity 3 (1 / 2) k z ∧
        ∀ j : ℕ, j < k → syrDensity 3 (1 / 2) j (ZMod.cast z) ≤ t)
      have hcomp_jk : ∀ {j : ℕ} (hjk : j ≤ k) (x : ZMod (3 ^ m)),
          (ZMod.cast (ZMod.cast x : ZMod (3 ^ k)) : ZMod (3 ^ j)) = (ZMod.cast x : ZMod (3 ^ j)) := by
        intro j hjk x
        rw [← Syracuse3Adic.proj3_eq_cast hjk, ← Syracuse3Adic.proj3_eq_cast hkm,
            ← Syracuse3Adic.proj3_eq_cast (hjk.trans hkm), Syracuse3Adic.proj3_comp]
      have hmaps : ∀ x ∈ A k, (ZMod.cast x : ZMod (3 ^ k)) ∈ B := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, hx.2.1, fun j hj => ?_⟩
        rw [hcomp_jk hj.le x]; exact hx.2.2 j hj
      have hfib_eq : ∀ z ∈ B,
          (A k).filter (fun x => (ZMod.cast x : ZMod (3 ^ k)) = z) =
            Finset.univ.filter (fun x : ZMod (3 ^ m) => (ZMod.cast x : ZMod (3 ^ k)) = z) := by
        intro z hz
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hcast
          refine ⟨⟨by rw [hcast]; exact (Finset.mem_filter.mp hz).2.1, fun j hj => ?_⟩, hcast⟩
          rw [← hcomp_jk hj.le x, hcast]
          exact (Finset.mem_filter.mp hz).2.2 j hj
      have hcard_eq : ((A k).card : ℝ) = ∑ z ∈ B, (3 : ℝ) ^ (m - k) := by
        have h1 : (A k).card = ∑ z ∈ B, ((A k).filter (fun x => (ZMod.cast x : ZMod (3 ^ k)) = z)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
        rw [h1]; push_cast
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [hfib_eq z hz, card_cast_fiber3_w257 hkm z]; push_cast; rfl
      rw [hcard_eq, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [hfib_eq z hz, syrDensity_martingale_fiber_iter hkm z]
      have htz : t < syrDensity 3 (1 / 2) k z := (Finset.mem_filter.mp hz).2.1
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (m - k)]
    have hdoob_sum : t * (S.card : ℝ) ≤ ∑ x ∈ S, syrDensity 3 (1 / 2) m x := by
      rw [← hbiUnion, Finset.card_biUnion hdisj, Finset.sum_biUnion hdisj]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hAk_le
    have hshift_sum : (t / 2) * (S.card : ℝ) ≤
        ∑ x : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m x - t / 2) 0 := by
      calc (t / 2) * (S.card : ℝ)
          = t * (S.card : ℝ) - (t / 2) * (S.card : ℝ) := by ring
        _ ≤ (∑ x ∈ S, syrDensity 3 (1 / 2) m x) - ∑ _x ∈ S, (t / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; linarith
        _ = ∑ x ∈ S, (syrDensity 3 (1 / 2) m x - t / 2) := (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ x ∈ S, max (syrDensity 3 (1 / 2) m x - t / 2) 0 :=
            Finset.sum_le_sum fun x _ => le_max_left _ _
        _ ≤ ∑ x : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m x - t / 2) 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => le_max_right _ _
    calc (t / 2) * (((3 : ℝ) ^ m)⁻¹ * (S.card : ℝ))
        = ((3 : ℝ) ^ m)⁻¹ * ((t / 2) * (S.card : ℝ)) := by ring
      _ ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ x : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m x - t / 2) 0 :=
          mul_le_mul_of_nonneg_left hshift_sum (by positivity)
  -- Step 2: Limit comparison `∫_{t/2}^∞ syrTail m s ≤ ∫_{t/2}^∞ syrLimitTail s` via Jensen + DCT
  have hlim_int_le : ∀ (m : ℕ) (t : ℝ), 0 < t →
      ∫ s in Set.Ioi (t / 2), syrTail m s ≤ ∫ s in Set.Ioi (t / 2), syrLimitTail s := by
    intro m t ht
    obtain ⟨C_p, hCp, hfin_ub, _⟩ := syrLimitTail_rpow_bound
    have hdom_int : IntegrableOn (fun s : ℝ => C_p * s ^ (-(3 : ℝ) / 2)) (Set.Ioi (t / 2)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) (by linarith)).const_mul C_p
    have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable (syrTail n) (volume.restrict (Set.Ioi (t / 2))) :=
      fun n => (syrTail_antitone n).measurable.aestronglyMeasurable
    have hae_conv : ∀ᵐ s ∂(volume.restrict (Set.Ioi (t / 2))),
        Tendsto (fun n : ℕ => syrTail n s) atTop (nhds (syrLimitTail s)) := by
      have hae_all : ∀ᵐ s ∂volume, ContinuousAt syrLimitTail s := by
        filter_upwards [syrLimitTail_antitone.countable_not_continuousAt.ae_notMem volume] with s hs
        by_contra hnot; exact hs hnot
      filter_upwards [ae_restrict_of_ae hae_all] with s hs
      exact syrTail_tendsto_at_continuous hs
    have hae_dom : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Ioi (t / 2))),
        ‖syrTail (n + 1) s‖ ≤ C_p * s ^ (-(3 : ℝ) / 2) := by
      intro n
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
      change t / 2 < s at hs
      rw [Real.norm_of_nonneg (syrTail_nonneg (n + 1) s)]
      exact hfin_ub (n + 1) (Nat.succ_pos n) s (by linarith)
    have hae_conv_shift : ∀ᵐ s ∂(volume.restrict (Set.Ioi (t / 2))),
        Tendsto (fun n : ℕ => syrTail (n + 1) s) atTop (nhds (syrLimitTail s)) := by
      filter_upwards [hae_conv] with s hs
      exact hs.comp (tendsto_add_atTop_nat 1)
    have htend : Tendsto (fun n : ℕ => ∫ s in Set.Ioi (t / 2), syrTail (n + 1) s)
        atTop (nhds (∫ s in Set.Ioi (t / 2), syrLimitTail s)) :=
      tendsto_integral_of_dominated_convergence (fun s => C_p * s ^ (-(3 : ℝ) / 2))
        (fun n => hmeas_n (n + 1)) hdom_int hae_dom hae_conv_shift
    have hev_le : ∀ᶠ n in atTop,
        ∫ s in Set.Ioi (t / 2), syrTail m s ≤ ∫ s in Set.Ioi (t / 2), syrTail (n + 1) s := by
      rw [Filter.eventually_atTop]
      refine ⟨m, fun n hn => ?_⟩
      rw [syrTail_layer_cake_Ioi m (t / 2), syrTail_layer_cake_Ioi (n + 1) (t / 2)]
      exact syrDensity_excess_monotone (by omega) (t / 2)
    exact ge_of_tendsto htend hev_le
  -- Helper: from `∀ s > 0, s^2 * F s ≤ C` and `F` antitone/nonneg, `∫_{t/2}^∞ F s ≤ 2 C / t`
  have hint_weakL2 : ∀ (F : ℝ → ℝ) (hF_nn : ∀ s, 0 ≤ F s) (hF_anti : Antitone F)
      {C : ℝ} (hC : 0 ≤ C) (hF_w2 : ∀ s : ℝ, 0 < s → s ^ 2 * F s ≤ C) {t : ℝ} (ht : 0 < t),
      ∫ s in Set.Ioi (t / 2), F s ≤ 2 * C / t := by
    intro F hF_nn hF_anti C hC hF_w2 t ht
    have hdom_int : IntegrableOn (fun s : ℝ => C * s ^ (-2 : ℝ)) (Set.Ioi (t / 2)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith)).const_mul C
    have hF_int : IntegrableOn F (Set.Ioi (t / 2)) volume := by
      refine hdom_int.mono' hF_anti.measurable.aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
      change t / 2 < s at hs
      have hs0 : 0 < s := by linarith
      rw [Real.norm_of_nonneg (hF_nn s), show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hs0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hs0)]
      linarith [hF_w2 s hs0]
    have hle : ∫ s in Set.Ioi (t / 2), F s ≤ ∫ s in Set.Ioi (t / 2), C * s ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hF_int hdom_int measurableSet_Ioi fun s hs => ?_
      change t / 2 < s at hs
      have hs0 : 0 < s := by linarith
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
          Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hs0)]
      linarith [hF_w2 s hs0]
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith)]
    have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp [ht_ne]
  refine ⟨fun m t ht => ⟨htail_le_max m t, hdoob m t ht, hlim_int_le m t ht⟩, ?_, ?_⟩
  · intro m C hC hFm t ht
    have h1 := (hdoob m t ht).trans (hint_weakL2 (syrTail m) (syrTail_nonneg m) (syrTail_antitone m) hC hFm ht)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * t)
    have ht_ne : t ≠ 0 := ht.ne'
    have hlhs : 2 * t * (t / 2 * syrDoobMaxTail m t) = t ^ 2 * syrDoobMaxTail m t := by ring
    have hrhs : 2 * t * (2 * C / t) = 4 * C := by field_simp [ht_ne]; ring
    linarith
  · intro C hC hFlim m t ht
    refine ⟨mul_le_mul_of_nonneg_left (htail_le_max m t) (sq_nonneg t), ?_⟩
    have h1 := ((hdoob m t ht).trans (hlim_int_le m t ht)).trans
      (hint_weakL2 syrLimitTail syrLimitTail_nonneg syrLimitTail_antitone hC hFlim ht)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * t)
    have ht_ne : t ≠ 0 := ht.ne'
    have hlhs : 2 * t * (t / 2 * syrDoobMaxTail m t) = t ^ 2 * syrDoobMaxTail m t := by ring
    have hrhs : 2 * t * (2 * C / t) = 4 * C := by field_simp [ht_ne]; ring
    linarith

/-- **Pillar 1, Corollary (`corollary_syracuse_uniform_weakL2_of_bounded_Em`):**
**100% Unconditional Zero-Blackwell Weak-`L^2` & Doob Maximal Weak-`L^2` Directly on `syrDensity 3 (1/2)`:**
If `∀ k ≥ 1, pairExcess 3 2 k ≤ E_sup` (`0 ≤ E_sup`), then WITHOUT Blackwell's Renewal Theorem and
WITHOUT any Tao external hypotheses:
1. `goldieConst < 302.65 < 303`,
2. For EVERY `t > 0`, the stationary tail satisfies
   `t ^ 2 * syrLimitTail t ≤ goldieConst * E_sup` (and `≤ 303 * E_sup`),
3. For EVERY finite level `m : ℕ` and EVERY `t > 0`, BOTH `syrDensity 3 (1/2) m` and its
   Doob maximal function `syrDoobMax m` satisfy uniform weak-`L^2`:
   `t ^ 2 * syrTail m t ≤ t ^ 2 * syrDoobMaxTail m t ≤ 4 * (goldieConst * E_sup)` (and `≤ 1212 * E_sup`). -/
theorem corollary_syracuse_uniform_weakL2_of_bounded_Em
    {E_sup : ℝ} (hE_nn : 0 ≤ E_sup)
    (hE_sup : ∀ k : ℕ, 1 ≤ k → pairExcess 3 2 k ≤ E_sup) :
    goldieConst < (30265 : ℝ) / 100 ∧
    (∀ t : ℝ, 0 < t →
      t ^ 2 * syrLimitTail t ≤ goldieConst * E_sup ∧
      t ^ 2 * syrLimitTail t ≤ 303 * E_sup) ∧
    (∀ (m : ℕ) (t : ℝ), 0 < t →
      t ^ 2 * syrTail m t ≤ t ^ 2 * syrDoobMaxTail m t ∧
      t ^ 2 * syrDoobMaxTail m t ≤ 4 * (goldieConst * E_sup) ∧
      t ^ 2 * syrDoobMaxTail m t ≤ 1212 * E_sup) := by
  -- Step 1: Pointwise convergence `syrR m u → syrLimitR u` outside a countable set (hence a.e.)
  have hae_R_conv : ∀ᵐ u ∂volume, Tendsto (fun m : ℕ => syrR m u) atTop (nhds (syrLimitR u)) := by
    let D : Set ℝ := {t : ℝ | ¬ ContinuousAt syrLimitTail t}
    have hD_cnt : D.Countable := syrLimitTail_antitone.countable_not_continuousAt
    let B0 : Set ℝ := Real.exp ⁻¹' D
    have hB0_cnt : B0.Countable := hD_cnt.preimage Real.exp_injective
    let Ba : ℕ → Set ℝ := fun a => (fun u : ℝ => Real.exp (u - stepVal a)) ⁻¹' D
    have hBa_cnt : ∀ a : ℕ, (Ba a).Countable := fun a =>
      hD_cnt.preimage (Real.exp_injective.comp (sub_left_injective))
    have hBad_cnt : (B0 ∪ ⋃ a : ℕ, Ba a).Countable := hB0_cnt.union (Set.countable_iUnion hBa_cnt)
    filter_upwards [hBad_cnt.ae_notMem volume] with u hu
    have hcont0 : ContinuousAt syrLimitTail (Real.exp u) := by
      by_contra hnot; exact hu (Or.inl hnot)
    have hconta : ∀ a : ℕ, ContinuousAt syrLimitTail (Real.exp (u - stepVal a)) := by
      intro a; by_contra hnot; exact hu (Or.inr (Set.mem_iUnion.mpr ⟨a, hnot⟩))
    have hZ_conv : Tendsto (fun m : ℕ => syrZ (m + 1) u) atTop (nhds (syrLimitZ u)) := by
      unfold syrZ syrLimitZ
      exact ((syrTail_tendsto_at_continuous hcont0).comp (tendsto_add_atTop_nat 1)).const_mul _
    have hsum_conv :
        Tendsto (fun m : ℕ => ∑' a : ℕ, stepWeight a * syrZ m (u - stepVal a))
          atTop (nhds (∑' a : ℕ, stepWeight a * syrLimitZ (u - stepVal a))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun a : ℕ => Real.exp u * ((1 / 2 : ℝ) ^ (a + 1)))
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
          Nat.succ_injective).mul_left (Real.exp u))
        (fun a => by
          unfold syrZ syrLimitZ
          exact ((syrTail_tendsto_at_continuous (hconta a)).const_mul _).const_mul _)
        (Eventually.of_forall fun m a => ?_)
      have hnn : 0 ≤ stepWeight a * syrZ m (u - stepVal a) :=
        mul_nonneg (stepWeight_nonneg a) (mul_nonneg (Real.exp_pos _).le (syrTail_nonneg _ _))
      rw [Real.norm_of_nonneg hnn]
      unfold syrZ stepWeight stepVal
      have hmk := syrTail_markov m (Real.exp_pos (u - (Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2)))
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmk (Real.exp_pos (2 * (u - (Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2)))).le)
        (by positivity : 0 ≤ (3 : ℝ) / (4 : ℝ) ^ (a + 1))
      refine h1.trans_eq ?_
      set w : ℝ := u - (Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2)
      have hexp2 : Real.exp (2 * w) * (1 / Real.exp w) = Real.exp w := by
        rw [show 2 * w = w + w by ring, Real.exp_add]
        have hne : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
        field_simp [hne]
      have hexpw : Real.exp w = Real.exp u * ((2 : ℝ) ^ (a + 1) / 3) := by
        dsimp only [w]
        rw [show u - (Real.log 3 - ((a + 1 : ℕ) : ℝ) * Real.log 2) =
              u + (-Real.log 3) + (((a + 1 : ℕ) : ℝ) * Real.log 2) by ring,
            Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3),
            mul_comm (((a + 1 : ℕ) : ℝ)), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.rpow_natCast]
        ring
      rw [hexp2, hexpw]
      have h4 : (4 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (a + 1) := by
        rw [← mul_pow]; norm_num
      rw [h4, one_div, inv_pow]
      have h2ne : (2 : ℝ) ^ (a + 1) ≠ 0 := by positivity
      field_simp [h2ne]
    have hrec_eq : ∀ m : ℕ, syrR m u = syrZ (m + 1) u - ∑' a : ℕ, stepWeight a * syrZ m (u - stepVal a) := by
      intro m
      have hrec := (theorem_finite_level_bonferroni_defect m).2.1 u
      linarith
    simp_rw [hrec_eq]
    exact hZ_conv.sub hsum_conv
  -- Step 2: Fatou transfer of `Integrable syrLimitR` and `∫ max (syrLimitR u) 0 ≤ (3 / 4) * E_sup`
  have hRm_int : ∀ m : ℕ, Integrable (syrR m) volume :=
    fun m => (theorem_finite_level_bonferroni_defect m).2.2.2.2.2.2.1
  have hRm_abs_le : ∀ m : ℕ, ∫ u : ℝ, |syrR m u| ≤ E_sup := fun m =>
    (theorem_finite_level_bonferroni_defect m).2.2.2.2.2.2.2.2.1.trans
      (by
        rw [(theorem_finite_level_bonferroni_defect m).1]
        exact hE_sup (m + 1) (Nat.succ_pos m))
  have hRm_pos_le : ∀ m : ℕ, ∫ u : ℝ, max (syrR m u) 0 ≤ (3 / 4 : ℝ) * E_sup := fun m =>
    (theorem_finite_level_bonferroni_defect m).2.2.2.2.2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_left
        (by rw [(theorem_finite_level_bonferroni_defect m).1]; exact hE_sup (m + 1) (Nat.succ_pos m))
        (by norm_num))
  have hRlim_meas : AEStronglyMeasurable syrLimitR volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hRm_int m).aestronglyMeasurable) hae_R_conv
  have hRlim_eNorm_le : ∫⁻ u : ℝ, ‖syrLimitR u‖ₑ ≤ ENNReal.ofReal E_sup := by
    have hae_en : ∀ᵐ u ∂volume, ‖syrLimitR u‖ₑ = Filter.liminf (fun m : ℕ => ‖syrR m u‖ₑ) atTop := by
      filter_upwards [hae_R_conv] with u hu
      exact ((continuous_eNorm.tendsto _).comp hu).liminf_eq.symm
    calc ∫⁻ u : ℝ, ‖syrLimitR u‖ₑ
        = ∫⁻ u : ℝ, Filter.liminf (fun m : ℕ => ‖syrR m u‖ₑ) atTop := lintegral_congr_ae hae_en
      _ ≤ Filter.liminf (fun m : ℕ => ∫⁻ u : ℝ, ‖syrR m u‖ₑ) atTop :=
          MeasureTheory.lintegral_liminf_le' fun m => (hRm_int m).aestronglyMeasurable.eNorm
      _ ≤ ENNReal.ofReal E_sup := by
          refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hRm_int m)]
          exact ENNReal.ofReal_le_ofReal (hRm_abs_le m)
  have hRlim_int : Integrable syrLimitR volume :=
    ⟨hRlim_meas, (hasFiniteIntegral_iff_eNorm).mpr (lt_of_le_of_lt hRlim_eNorm_le ENNReal.ofReal_lt_top)⟩
  have hRlim_pos_int : Integrable (fun u : ℝ => max (syrLimitR u) 0) volume :=
    hRlim_int.sup (integrable_zero _ _ _)
  have hRlim_pos_le : ∫ u : ℝ, max (syrLimitR u) 0 ≤ (3 / 4 : ℝ) * E_sup := by
    have hae_pos : ∀ᵐ u ∂volume,
        ENNReal.ofReal (max (syrLimitR u) 0) =
          Filter.liminf (fun m : ℕ => ENNReal.ofReal (max (syrR m u) 0)) atTop := by
      filter_upwards [hae_R_conv] with u hu
      have hcont : Continuous (fun x : ℝ => ENNReal.ofReal (max x 0)) :=
        ENNReal.continuous_ofReal.comp (continuous_id.max continuous_const)
      exact ((hcont.tendsto _).comp hu).liminf_eq.symm
    have hlint : ∫⁻ u : ℝ, ENNReal.ofReal (max (syrLimitR u) 0) ≤ ENNReal.ofReal ((3 / 4 : ℝ) * E_sup) := by
      calc ∫⁻ u : ℝ, ENNReal.ofReal (max (syrLimitR u) 0)
          = ∫⁻ u : ℝ, Filter.liminf (fun m : ℕ => ENNReal.ofReal (max (syrR m u) 0)) atTop :=
            lintegral_congr_ae hae_pos
        _ ≤ Filter.liminf (fun m : ℕ => ∫⁻ u : ℝ, ENNReal.ofReal (max (syrR m u) 0)) atTop :=
            MeasureTheory.lintegral_liminf_le' fun m =>
              ENNReal.measurable_ofReal.comp_aemeasurable
                (((hRm_int m).sup (integrable_zero _ _ _)).aemeasurable)
        _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) * E_sup) := by
            refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
            rw [← ofReal_integral_eq_lintegral_ofReal
              (theorem_finite_level_bonferroni_defect m).2.2.2.2.2.2.2.1 (Eventually.of_forall fun u => le_max_right _ _)]
            exact ENNReal.ofReal_le_ofReal (hRm_pos_le m)
    rw [← ofReal_integral_eq_lintegral_ofReal hRlim_pos_int
      (Eventually.of_forall fun u => le_max_right _ _)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  -- Step 3: Apply Zero-Blackwell Goldie Theorem + Doob Maximal Lift
  obtain ⟨C_p, hCp, _, hlim_rpow⟩ := syrLimitTail_rpow_bound
  have hG := theorem_zero_blackwell_goldie_weakL2 syrLimitTail
    (fun t _ => syrLimitTail_nonneg t) (syrLimitTail_antitone.antitoneOn _)
    hCp hE_nn hlim_rpow hRlim_int hRlim_pos_le
  have hC_nn : 0 ≤ goldieConst * E_sup := by
    have hgc_nn : 0 ≤ goldieConst := by
      unfold goldieConst
      have h1m : 0 < 1 - Real.exp (-1) := by
        have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
        rw [Real.exp_zero] at this; linarith
      have hαlt : alphaP 3 (1 / 2) (3 / 2) < 1 := theorem_walk_mgf_and_first_entry_potential.2.1.2
      exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Real.exp_pos 1).le h1m.le))
        (div_nonneg (Real.exp_pos _).le (by linarith))
    exact mul_nonneg hgc_nn hE_nn
  have hdoob := theorem_finite_doob_weakL2_lift.2.2 (goldieConst * E_sup) hC_nn
    (fun s hs => (hG.2 s hs).1)
  refine ⟨hG.1, hG.2, fun m t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hdoob m t ht
  refine ⟨h1, h2, h2.trans ?_⟩
  have h303 : goldieConst ≤ 303 := goldieConst_lt.2.le
  nlinarith

end Pillar1CUniformWeakL2AndDoobMax

/-! ============================================================================================
## PILLAR 1D: 3-Line Refutation of `|y - r|_3^{-1/2}` Pole-Stripping & Exact `2×2` `L^∞` Bound
============================================================================================ -/

section Pillar1DPoleRefutationAndLinfty

/-- **Pillar 1, Theorem 5 (`theorem_refute_pole_stripping_alphaP_lt`):**
3-line analytic refutation of `|y - r|_3^{-1/2}` pole-stripping (Wave 256B Thm 1D):
for EVERY real `p > 2`, the exact Syracuse `L^p` scaling base satisfies
`alphaP 3 (1 / 2) p < (3 : ℝ) ^ (p / 2 - 1)` (strictly below the `|y - r|_3^{-1/2}` pole base). -/
theorem theorem_refute_pole_stripping_alphaP_lt {p : ℝ} (hp : 2 < p) :
    alphaP 3 (1 / 2) p < (3 : ℝ) ^ (p / 2 - 1) := by
  have hp0 : 0 < p := by linarith
  have h2p_gt : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith
  have hrew : alphaP 3 (1 / 2) p = (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := by
    unfold alphaP
    have h12 : (1 - (1 / 2 : ℝ)) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    have h12' : ((1 / 2 : ℝ)) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num)]
    have h3cast : ((3 : ℕ) : ℝ) ^ (p - 1) = (3 : ℝ) ^ (p - 1) := by norm_num
    rw [h12, h12', h3cast]
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    field_simp [h2p_ne, hden_pos.ne']
  rw [hrew, div_lt_iff₀ hden_pos]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (Real.sqrt 3 / 2) ^ p < (Real.sqrt 3 / 2) ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by positivity) (by linarith) hp
  have h2 : ((1 : ℝ) / 2) ^ p < ((1 : ℝ) / 2) ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp
  have hsum_eq : (Real.sqrt 3 / 2) ^ (2 : ℝ) + ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 := by
    rw [Real.rpow_two, Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsum_lt : (Real.sqrt 3 / 2) ^ p + ((1 : ℝ) / 2) ^ p < 1 := by linarith
  have hmul := mul_lt_mul_of_pos_right hsum_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p)
  rw [one_mul, add_mul, Real.div_rpow hsqrt3_pos.le (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) p).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) p).ne'] at hmul
  have h3_half : (Real.sqrt 3) ^ p = (3 : ℝ) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; ring_nf
  rw [h3_half] at hmul
  have h3_split : (3 : ℝ) ^ (p - 1) = (3 : ℝ) ^ (p / 2 - 1) * (3 : ℝ) ^ (p / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [h3_split]
  have h3p_pos : 0 < (3 : ℝ) ^ (p / 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt : (3 : ℝ) ^ (p / 2) < (2 : ℝ) ^ p - 1 := by linarith
  nlinarith

/-- Exact `2×2` `L^∞` spectral radius `λ_max = (18 + √228) / 21 ≈ 1.57617471`. -/
noncomputable def lambdaMax : ℝ :=
  (18 + Real.sqrt 228) / 21

lemma lambdaMax_gt_one : 1 < lambdaMax := by
  unfold lambdaMax
  have h : (15 : ℝ) < Real.sqrt 228 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma lambdaMax_lt : lambdaMax < (16 : ℝ) / 10 := by
  unfold lambdaMax
  have h : Real.sqrt 228 < (151 : ℝ) / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Every `syrStepMap 3 m b z` is coprime to `3` (never `≡ 0 (mod 3)`). -/
private lemma syrStepMap_three_mod_three (m a : ℕ) (z : ZMod (3 ^ m)) :
    ((syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z).val) % 3 = if Even a then 2 else 1 := by
  have h3m1 : Odd (3 ^ (m + 1)) := Odd.pow (by decide)
  have hdef : (2 : ZMod (3 ^ (m + 1))) ^ (a + 1) * syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z =
      1 + 3 * (z.val : ZMod (3 ^ (m + 1))) := by
    change (2 : ZMod (3 ^ (m + 1))) ^ (a + 1) *
        ((invTwo (3 ^ (m + 1))) ^ (a + 1) * (1 + (3 : ZMod (3 ^ (m + 1))) * (z.val : ZMod (3 ^ (m + 1))))) = _
    rw [← mul_assoc, pow_two_mul_pow_invTwo h3m1, one_mul]
  have hdvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
  have hmod3 := congrArg (ZMod.castHom hdvd (ZMod 3)) hdef
  simp only [map_mul, map_pow, map_add, map_one, map_natCast, map_ofNat] at hmod3
  have h30 : (3 : ZMod 3) = 0 := rfl
  rw [h30, zero_mul, add_zero] at hmod3
  have hcast_val : (ZMod.castHom hdvd (ZMod 3)) (syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z) =
      (((syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z).val % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z)]
    rw [map_natCast]
    exact (ZMod.natCast_mod _ 3).symm
  rw [hcast_val] at hmod3
  set r := (syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z).val % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have h2pow : (2 : ZMod 3) ^ (a + 1) = if Even a then 2 else 1 := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_left ⟨k, rfl⟩, show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]
      have : ((2 : ZMod 3) ^ 2) = 1 := by decide
      rw [this, one_pow, one_mul]
    · rw [ite_eq_right (by rintro ⟨j, hj⟩; omega), show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      have : ((2 : ZMod 3) ^ 2) = 1 := by decide
      rw [this, one_pow]
  rw [h2pow] at hmod3
  by_cases he : Even a
  · rw [ite_eq_left he] at hmod3 ⊢
    interval_cases r <;> first | rfl | exact absurd hmod3 (by decide)
  · rw [ite_eq_right he] at hmod3 ⊢
    interval_cases r <;> first | rfl | exact absurd hmod3 (by decide)

/-- If `x = syrStepMap 3 m (a + 1) z` (`m ≥ 1`), then `z.val % 3` is uniquely determined by
`x.val % 9` and `a % 6`. -/
private lemma syrStepMap_three_preimage_mod_three {m : ℕ} (hm : 1 ≤ m) (a : ℕ)
    (z : ZMod (3 ^ m)) (x : ZMod (3 ^ (m + 1)))
    (hx : syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = x) :
    (3 : ZMod 9) * (z.val : ZMod 9) = (2 : ZMod 9) ^ (a + 1) * (x.val : ZMod 9) - 1 := by
  have h3m1 : Odd (3 ^ (m + 1)) := Odd.pow (by decide)
  have hdef : (2 : ZMod (3 ^ (m + 1))) ^ (a + 1) * x =
      1 + 3 * (z.val : ZMod (3 ^ (m + 1))) := by
    rw [← hx]
    change (2 : ZMod (3 ^ (m + 1))) ^ (a + 1) *
        ((invTwo (3 ^ (m + 1))) ^ (a + 1) * (1 + (3 : ZMod (3 ^ (m + 1))) * (z.val : ZMod (3 ^ (m + 1))))) = _
    rw [← mul_assoc, pow_two_mul_pow_invTwo h3m1, one_mul]
  have hdvd9 : 9 ∣ 3 ^ (m + 1) := by
    have : 9 = 3 ^ 2 := by norm_num
    rw [this]; exact pow_dvd_pow 3 (by omega)
  have hmod9 := congrArg (ZMod.castHom hdvd9 (ZMod 9)) hdef
  simp only [map_mul, map_pow, map_add, map_one, map_natCast, map_ofNat] at hmod9
  have hxcast : (ZMod.castHom hdvd9 (ZMod 9)) x = (x.val : ZMod 9) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
  rw [hxcast] at hmod9
  exact eq_sub_of_add_eq' hmod9.symm

/-- Exact period-3 geometric sums for `3 / 2^{6 j + r + 1}`. -/
private lemma tsum_three_div_two_pow_mod6 (r : ℕ) :
    Summable (fun j : ℕ => (3 : ℝ) / (2 : ℝ) ^ (6 * j + r + 1)) ∧
    ∑' j : ℕ, (3 : ℝ) / (2 : ℝ) ^ (6 * j + r + 1) = (32 : ℝ) / (21 * (2 : ℝ) ^ r) := by
  have hrew : (fun j : ℕ => (3 : ℝ) / (2 : ℝ) ^ (6 * j + r + 1)) =
      fun j => ((3 : ℝ) / (2 : ℝ) ^ (r + 1)) * ((1 / 64 : ℝ) ^ j) := by
    ext j
    rw [pow_add, pow_add, pow_mul, show (2 : ℝ) ^ 6 = 64 by norm_num, one_div, inv_pow]
    ring
  rw [hrew]
  refine ⟨(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
  field_simp; norm_num

/-- **Pillar 1, Theorem 6 (`theorem_syrDensity_two_by_two_linfty_bound`):**
Exact `2×2` `L^∞` spectral bound directly on `syrDensity 3 (1 / 2)` (Wave 256B Thm 1C(2)):
with `lambdaMax = (18 + √228) / 21 ≈ 1.57617`:
1. `m ≥ 1 → y.val % 3 = 0 → syrDensity 3 (1 / 2) m y = 0`;
2. `∀ m, ∀ y : ZMod (3^m), syrDensity 3 (1 / 2) m y ≤ 2 * lambdaMax ^ m`. -/
theorem theorem_syrDensity_two_by_two_linfty_bound :
    (∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (3 ^ m), y.val % 3 = 0 → syrDensity 3 (1 / 2) m y = 0) ∧
    (∀ m : ℕ, ∀ y : ZMod (3 ^ m), syrDensity 3 (1 / 2) m y ≤ 2 * lambdaMax ^ m) := by
  have hzero : ∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (3 ^ m), y.val % 3 = 0 → syrDensity 3 (1 / 2) m y = 0 := by
    intro m hm y hy0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [syrDensity_succ_eq_tsum_syrBranch]
    have h0 : ∀ a : ℕ, syrBranch k a y = 0 := by
      intro a
      unfold syrBranch stepPushBiased
      have hsum0 : (∑ z : ZMod (3 ^ k),
          if syrStepMap 3 k ⟨a + 1, Nat.succ_pos a⟩ z = y then syrDistBiased 3 (1 / 2) k z else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ite_eq_right fun heq => ?_
        have hmod := syrStepMap_three_mod_three k a z
        rw [heq, hy0] at hmod
        by_cases he : Even a <;> simp [he] at hmod
      rw [hsum0, mul_zero, mul_zero]
    simp_rw [h0]; exact tsum_zero
  refine ⟨hzero, ?_⟩
  set v₁ : ℝ := 1
  set v₂ : ℝ := (14 + Real.sqrt 228) / 16
  have hsqrt_lb : (15 : ℝ) < Real.sqrt 228 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_ub : Real.sqrt 228 < 16 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hv₁_pos : 0 < v₁ := by norm_num
  have hv₂_pos : 0 < v₂ := by dsimp only [v₂]; linarith
  have hv₂_lt2 : v₂ < 2 := by dsimp only [v₂]; linarith
  have hlam_pos : 0 < lambdaMax := lt_trans (by norm_num) lambdaMax_gt_one
  have heig1 : (4 / 21 : ℝ) * v₁ + (16 / 21 : ℝ) * v₂ = lambdaMax * v₁ := by
    dsimp only [v₁, v₂]; unfold lambdaMax; ring
  have heig2 : (2 / 21 : ℝ) * v₁ + (32 / 21 : ℝ) * v₂ = lambdaMax * v₂ := by
    dsimp only [v₁, v₂]; unfold lambdaMax
    have hsq : Real.sqrt 228 * Real.sqrt 228 = 228 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hv_gap : (5 : ℝ) * v₁ < 4 * v₂ := by dsimp only [v₁, v₂]; linarith
  have hv1_lt_v2 : v₁ < v₂ := by dsimp only [v₁, v₂]; linarith
  have hind : ∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (3 ^ m),
      (y.val % 3 = 1 → syrDensity 3 (1 / 2) m y ≤ v₁ * lambdaMax ^ m) ∧
      (y.val % 3 = 2 → syrDensity 3 (1 / 2) m y ≤ v₂ * lambdaMax ^ m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro y
      have hbd : syrDensity 3 (1 / 2) 1 y =
          ∑' a : ℕ, (3 : ℝ) / (2 : ℝ) ^ (a + 1) * (if (if Even a then 2 else 1) = y.val % 3 then 1 else 0) := by
        rw [syrDensity_succ_eq_tsum_syrBranch]
        refine tsum_congr fun a => ?_
        unfold syrBranch stepPushBiased
        rw [geomBiased_half, pow_zero, one_mul]
        have h0 : ∀ z : ZMod (3 ^ 0), z = 0 := fun z => by
          apply ZMod.val_injective 1; have := ZMod.val_lt z; rw [ZMod.val_zero]; omega
        have hd0 : syrDistBiased 3 (1 / 2) 0 0 = 1 := by
          have hs := sum_syrDistBiased_eq_one 3 half_pos half_lt_one 0
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))] at hs
          · exact hs
          · intro b _ hb; exact absurd (h0 b) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
        · rw [hd0]
          have hmod := syrStepMap_three_mod_three 0 a 0
          have hy_lt : y.val < 3 := by simpa using ZMod.val_lt y
          have hs_lt : (syrStepMap 3 0 ⟨a + 1, Nat.succ_pos a⟩ 0).val < 3 := by
            simpa using ZMod.val_lt _
          have hiff : syrStepMap 3 0 ⟨a + 1, Nat.succ_pos a⟩ 0 = y ↔
              (if Even a then 2 else 1) = y.val % 3 := by
            rw [← hmod, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hs_lt]
            exact ⟨fun h => congrArg ZMod.val h, fun h => ZMod.val_injective 3 h⟩
          by_cases h : syrStepMap 3 0 ⟨a + 1, Nat.succ_pos a⟩ 0 = y
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; ring
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]; ring
        · intro b _ hb; exact absurd (h0 b) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      have hev : (∑' a : ℕ, (3 : ℝ) / (2 : ℝ) ^ (a + 1) * (if (if Even a then 2 else 1) = 1 then 1 else 0)) = 1 := by
        have hsum : (∑' a : ℕ, (3 : ℝ) / (2 : ℝ) ^ (a + 1) * (if (if Even a then 2 else 1) = 1 then 1 else 0)) =
            ∑' k : ℕ, (3 : ℝ) / (2 : ℝ) ^ (2 * k + 2) := by
          refine tsum_eq_tsum_of_ne_zero_bij (fun k => 2 * k.1 + 1) ?_ ?_ ?_
          · intro a b h; dsimp only at h; apply Subtype.ext; omega
          · intro a ha
            simp only [Function.mem_support, ne_eq] at ha
            have hodd : ¬ Even a := by intro he; apply ha; rw [ite_eq_left he]; norm_num
            obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
            refine ⟨⟨k, ?_⟩, rfl⟩
            simp only [Function.mem_support, ne_eq]; positivity
          · intro k
            have hodd : ¬ Even (2 * k.1 + 1) := by rintro ⟨j, hj⟩; omega
            rw [ite_eq_right hodd]; norm_num
        rw [hsum]
        have hrew : (fun k : ℕ => (3 : ℝ) / (2 : ℝ) ^ (2 * k + 2)) =
            fun k => (3 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k) := by
          ext k; rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div, inv_pow]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hodd_sum : (∑' a : ℕ, (3 : ℝ) / (2 : ℝ) ^ (a + 1) * (if (if Even a then 2 else 1) = 2 then 1 else 0)) = 2 := by
        have hsum : (∑' a : ℕ, (3 : ℝ) / (2 : ℝ) ^ (a + 1) * (if (if Even a then 2 else 1) = 2 then 1 else 0)) =
            ∑' k : ℕ, (3 : ℝ) / (2 : ℝ) ^ (2 * k + 1) := by
          refine tsum_eq_tsum_of_ne_zero_bij (fun k => 2 * k.1) ?_ ?_ ?_
          · intro a b h; dsimp only at h; apply Subtype.ext; omega
          · intro a ha
            simp only [Function.mem_support, ne_eq] at ha
            have he : Even a := by by_contra hnot; apply ha; rw [ite_eq_right hnot]; norm_num
            obtain ⟨k, rfl⟩ := he
            refine ⟨⟨k, ?_⟩, by dsimp only; omega⟩
            simp only [Function.mem_support, ne_eq]; positivity
          · intro k
            have he : Even (2 * k.1) := ⟨k.1, by omega⟩
            rw [ite_eq_left he]; norm_num
        rw [hsum]
        have hrew : (fun k : ℕ => (3 : ℝ) / (2 : ℝ) ^ (2 * k + 1)) =
            fun k => (3 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) := by
          ext k; rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div, inv_pow]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      constructor
      · intro hy1; rw [hbd, hy1, hev, pow_one]; dsimp only [v₁]; linarith [lambdaMax_gt_one]
      · intro hy2; rw [hbd, hy2, hodd_sum, pow_one]; dsimp only [v₂]; nlinarith [lambdaMax_gt_one]
    | succ m hm ih =>
      have hbranch_bound : ∀ (y : ZMod (3 ^ (m + 1))) (a : ℕ) (r : ℕ),
          (∀ z : ZMod (3 ^ m), syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y → z.val % 3 = r) →
          syrBranch m a y ≤
            ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) *
              (if r = 1 then v₁ * lambdaMax ^ m else if r = 2 then v₂ * lambdaMax ^ m else 0) := by
        intro y a r hr
        unfold syrBranch stepPushBiased
        rw [geomBiased_half]
        have hsum_le : (3 : ℝ) ^ m * (∑ z : ZMod (3 ^ m),
            if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then syrDistBiased 3 (1 / 2) m z else 0) ≤
            (if r = 1 then v₁ * lambdaMax ^ m else if r = 2 then v₂ * lambdaMax ^ m else 0) := by
          by_cases hex : ∃ z : ZMod (3 ^ m), syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y
          · rcases hex with ⟨z₀, hz₀⟩
            rw [Finset.sum_eq_single z₀]
            · rw [ite_eq_left hz₀]
              change syrDensity 3 (1 / 2) m z₀ ≤ _
              have hzr := hr z₀ hz₀
              by_cases hr1 : r = 1
              · rw [ite_eq_left hr1]; exact (ih z₀).1 (hzr.trans hr1)
              · by_cases hr2 : r = 2
                · rw [ite_eq_right hr1, ite_eq_left hr2]; exact (ih z₀).2 (hzr.trans hr2)
                · rw [ite_eq_right hr1, ite_eq_right hr2]
                  have hr0 : z₀.val % 3 = 0 := by have := Nat.mod_lt z₀.val (by decide : 0 < 3); omega
                  rw [hzero m hm z₀ hr0]
            · intro z _ hne
              exact ite_eq_right fun heq => hne (syrStepMap_injective (by decide : Odd 3) m a (heq.trans hz₀.symm))
            · intro hnot; exact absurd (Finset.mem_univ z₀) hnot
          · push Not at hex
            have h0 : (∑ z : ZMod (3 ^ m),
                if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then syrDistBiased 3 (1 / 2) m z else 0) = 0 :=
              Finset.sum_eq_zero fun z _ => ite_eq_right (hex z)
            rw [h0, mul_zero]
            split_ifs <;> positivity
        calc (3 : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) ^ m * ∑ z : ZMod (3 ^ m),
                if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then syrDistBiased 3 (1 / 2) m z else 0)
            ≤ (3 : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹ *
                (if r = 1 then v₁ * lambdaMax ^ m else if r = 2 then v₂ * lambdaMax ^ m else 0) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) *
                (if r = 1 then v₁ * lambdaMax ^ m else if r = 2 then v₂ * lambdaMax ^ m else 0) := by ring
      have hsplit6 : ∀ (f : ℕ → ℝ), Summable f →
          ∑' a : ℕ, f a = ∑ r ∈ Finset.range 6, ∑' j : ℕ, f (6 * j + r) := by
        intro f hf
        let e : (Fin 6 × ℕ) ≃ ℕ :=
          { toFun := fun p => 6 * p.2 + p.1.1
            invFun := fun n => (⟨n % 6, Nat.mod_lt n (by decide)⟩, n / 6)
            left_inv := fun ⟨⟨r, hr⟩, j⟩ => Prod.ext (Fin.ext (by dsimp only; omega)) (by dsimp only; omega)
            right_inv := fun n => by dsimp only; omega }
        rw [← e.tsum_eq]
        have hf' : Summable (fun p : Fin 6 × ℕ => f (e p)) := (e.summable_iff (f := f)).mpr hf
        rw [hf'.tsum_prod, tsum_fintype]
        change ∑ b : Fin 6, ∑' c : ℕ, f (6 * c + b.1) = _
        rw [Fin.sum_univ_eq_sum_range (fun r => ∑' j : ℕ, f (6 * j + r)) 6]
      have hpre_mod : ∀ (y : ZMod (3 ^ (m + 1))) (a : ℕ) (z : ZMod (3 ^ m)),
          syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y →
          ((3 : ZMod 9) * ((z.val % 3 : ℕ) : ZMod 9) : ZMod 9) =
            (2 : ZMod 9) ^ (a % 6 + 1) * ((y.val % 9 : ℕ) : ZMod 9) - 1 := by
        intro y a z hz
        have h9 := syrStepMap_three_preimage_mod_three hm a z y hz
        have h2_6 : (2 : ZMod 9) ^ 6 = 1 := by decide
        have h2a : (2 : ZMod 9) ^ (a + 1) = (2 : ZMod 9) ^ (a % 6 + 1) := by
          have ha : a + 1 = 6 * (a / 6) + (a % 6 + 1) := by omega
          rw [ha, pow_add, pow_mul, h2_6, one_pow, one_mul]
        have h3z : (3 : ZMod 9) * (z.val : ZMod 9) = (3 : ZMod 9) * ((z.val % 3 : ℕ) : ZMod 9) := by
          have hdiv : z.val = 3 * (z.val / 3) + z.val % 3 := (Nat.div_add_mod z.val 3).symm
          have hcast : (z.val : ZMod 9) = 3 * ((z.val / 3 : ℕ) : ZMod 9) + ((z.val % 3 : ℕ) : ZMod 9) := by
            conv_lhs => rw [hdiv]
            push_cast; rfl
          rw [hcast]
          have h90 : (9 : ZMod 9) = 0 := rfl
          calc (3 : ZMod 9) * (3 * ((z.val / 3 : ℕ) : ZMod 9) + ((z.val % 3 : ℕ) : ZMod 9))
              = (9 : ZMod 9) * ((z.val / 3 : ℕ) : ZMod 9) + (3 : ZMod 9) * ((z.val % 3 : ℕ) : ZMod 9) := by ring
            _ = (3 : ZMod 9) * ((z.val % 3 : ℕ) : ZMod 9) := by rw [h90, zero_mul, zero_add]
        have hy9 : (y.val : ZMod 9) = ((y.val % 9 : ℕ) : ZMod 9) := (ZMod.natCast_mod y.val 9).symm
        rw [← h3z, h9, h2a, hy9]
      intro y
      set q9 := y.val % 9
      have hq9_lt : q9 < 9 := Nat.mod_lt y.val (by decide)
      have hy3 : y.val % 3 = q9 % 3 := by omega
      have hclass_zero : ∀ r : ℕ, r < 6 →
          (∀ k : Fin 3, (3 : ZMod 9) * (k.1 : ZMod 9) ≠ (2 : ZMod 9) ^ (r + 1) * (q9 : ZMod 9) - 1) →
          ∑' j : ℕ, syrBranch m (6 * j + r) y = 0 := by
        intro r hr hno
        have h0 : ∀ j : ℕ, syrBranch m (6 * j + r) y = 0 := by
          intro j
          unfold syrBranch stepPushBiased
          have hsum0 : (∑ z : ZMod (3 ^ m),
              if syrStepMap 3 m ⟨6 * j + r + 1, Nat.succ_pos _⟩ z = y then syrDistBiased 3 (1 / 2) m z else 0) = 0 := by
            refine Finset.sum_eq_zero fun z _ => ite_eq_right fun heq => ?_
            have hpm := hpre_mod y (6 * j + r) z heq
            have hmod : (6 * j + r) % 6 = r := by omega
            rw [hmod] at hpm
            exact hno ⟨z.val % 3, Nat.mod_lt _ (by decide)⟩ hpm
          rw [hsum0, mul_zero, mul_zero]
        simp_rw [h0]; exact tsum_zero
      have hclass_val : ∀ (r c : ℕ), r < 6 → c < 3 →
          (∀ k : Fin 3, (3 : ZMod 9) * (k.1 : ZMod 9) = (2 : ZMod 9) ^ (r + 1) * (q9 : ZMod 9) - 1 → k.1 = c) →
          ∑' j : ℕ, syrBranch m (6 * j + r) y ≤
            ((32 : ℝ) / (21 * (2 : ℝ) ^ r)) *
              (if c = 1 then v₁ * lambdaMax ^ m else if c = 2 then v₂ * lambdaMax ^ m else 0) := by
        intro r c hr hc huniq
        have hsum_f : Summable (fun j : ℕ => syrBranch m (6 * j + r) y) :=
          (summable_syrBranch m y).comp_injective (fun j₁ j₂ h => by omega)
        have hterm : ∀ j : ℕ, syrBranch m (6 * j + r) y ≤
            ((3 : ℝ) / (2 : ℝ) ^ (6 * j + r + 1)) *
              (if c = 1 then v₁ * lambdaMax ^ m else if c = 2 then v₂ * lambdaMax ^ m else 0) := by
          intro j
          refine hbranch_bound y (6 * j + r) c fun z hz => ?_
          have hpm := hpre_mod y (6 * j + r) z hz
          have hmod : (6 * j + r) % 6 = r := by omega
          rw [hmod] at hpm
          exact huniq ⟨z.val % 3, Nat.mod_lt _ (by decide)⟩ hpm
        have hgeom := tsum_three_div_two_pow_mod6 r
        calc ∑' j : ℕ, syrBranch m (6 * j + r) y
            ≤ ∑' j : ℕ, ((3 : ℝ) / (2 : ℝ) ^ (6 * j + r + 1)) *
                (if c = 1 then v₁ * lambdaMax ^ m else if c = 2 then v₂ * lambdaMax ^ m else 0) :=
              Summable.tsum_le_tsum hterm hsum_f (hgeom.1.mul_right _)
          _ = ((32 : ℝ) / (21 * (2 : ℝ) ^ r)) *
                (if c = 1 then v₁ * lambdaMax ^ m else if c = 2 then v₂ * lambdaMax ^ m else 0) := by
              rw [tsum_mul_right, hgeom.2]
      have hdecomp6 : syrDensity 3 (1 / 2) (m + 1) y =
          (∑' j : ℕ, syrBranch m (6 * j + 0) y) +
          (∑' j : ℕ, syrBranch m (6 * j + 1) y) +
          (∑' j : ℕ, syrBranch m (6 * j + 2) y) +
          (∑' j : ℕ, syrBranch m (6 * j + 3) y) +
          (∑' j : ℕ, syrBranch m (6 * j + 4) y) +
          (∑' j : ℕ, syrBranch m (6 * j + 5) y) := by
        rw [syrDensity_succ_eq_tsum_syrBranch, hsplit6 _ (summable_syrBranch m y)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hlm_pos : 0 < lambdaMax ^ m := pow_pos hlam_pos m
      constructor
      · intro hy1
        have hq1 : q9 = 1 ∨ q9 = 4 ∨ q9 = 7 := by omega
        rcases hq1 with hq | hq | hq <;> rw [hdecomp6, pow_succ']
        · have c0 := hclass_zero 0 (by decide) (by rw [hq]; decide)
          have c2 := hclass_zero 2 (by decide) (by rw [hq]; decide)
          have c4 := hclass_zero 4 (by decide) (by rw [hq]; decide)
          have c1 := hclass_val 1 1 (by decide) (by decide) (by rw [hq]; decide)
          have c3 := hclass_val 3 2 (by decide) (by decide) (by rw [hq]; decide)
          have c5 := hclass_val 5 0 (by decide) (by decide) (by rw [hq]; decide)
          simp only [ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 2 by decide, mul_zero] at c1 c3 c5
          have h1 : (32 : ℝ) / (21 * 2 ^ 1) = 16 / 21 := by norm_num
          have h3 : (32 : ℝ) / (21 * 2 ^ 3) = 4 / 21 := by norm_num
          rw [h1] at c1; rw [h3] at c3
          nlinarith
        · have c0 := hclass_zero 0 (by decide) (by rw [hq]; decide)
          have c2 := hclass_zero 2 (by decide) (by rw [hq]; decide)
          have c4 := hclass_zero 4 (by decide) (by rw [hq]; decide)
          have c1 := hclass_val 1 2 (by decide) (by decide) (by rw [hq]; decide)
          have c3 := hclass_val 3 0 (by decide) (by decide) (by rw [hq]; decide)
          have c5 := hclass_val 5 1 (by decide) (by decide) (by rw [hq]; decide)
          simp only [ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 2 by decide, mul_zero] at c1 c3 c5
          have h1 : (32 : ℝ) / (21 * 2 ^ 1) = 16 / 21 := by norm_num
          have h5 : (32 : ℝ) / (21 * 2 ^ 5) = 1 / 21 := by norm_num
          rw [h1] at c1; rw [h5] at c5
          nlinarith
        · have c0 := hclass_zero 0 (by decide) (by rw [hq]; decide)
          have c2 := hclass_zero 2 (by decide) (by rw [hq]; decide)
          have c4 := hclass_zero 4 (by decide) (by rw [hq]; decide)
          have c1 := hclass_val 1 0 (by decide) (by decide) (by rw [hq]; decide)
          have c3 := hclass_val 3 1 (by decide) (by decide) (by rw [hq]; decide)
          have c5 := hclass_val 5 2 (by decide) (by decide) (by rw [hq]; decide)
          simp only [ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 2 by decide, mul_zero] at c1 c3 c5
          have h3 : (32 : ℝ) / (21 * 2 ^ 3) = 4 / 21 := by norm_num
          have h5 : (32 : ℝ) / (21 * 2 ^ 5) = 1 / 21 := by norm_num
          rw [h3] at c3; rw [h5] at c5
          nlinarith
      · intro hy2
        have hq2 : q9 = 2 ∨ q9 = 5 ∨ q9 = 8 := by omega
        rcases hq2 with hq | hq | hq <;> rw [hdecomp6, pow_succ']
        · have c1 := hclass_zero 1 (by decide) (by rw [hq]; decide)
          have c3 := hclass_zero 3 (by decide) (by rw [hq]; decide)
          have c5 := hclass_zero 5 (by decide) (by rw [hq]; decide)
          have c0 := hclass_val 0 1 (by decide) (by decide) (by rw [hq]; decide)
          have c2 := hclass_val 2 2 (by decide) (by decide) (by rw [hq]; decide)
          have c4 := hclass_val 4 0 (by decide) (by decide) (by rw [hq]; decide)
          simp only [ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 2 by decide, mul_zero] at c0 c2 c4
          have h0 : (32 : ℝ) / (21 * 2 ^ 0) = 32 / 21 := by norm_num
          have h2 : (32 : ℝ) / (21 * 2 ^ 2) = 8 / 21 := by norm_num
          rw [h0] at c0; rw [h2] at c2
          nlinarith
        · have c1 := hclass_zero 1 (by decide) (by rw [hq]; decide)
          have c3 := hclass_zero 3 (by decide) (by rw [hq]; decide)
          have c5 := hclass_zero 5 (by decide) (by rw [hq]; decide)
          have c0 := hclass_val 0 0 (by decide) (by decide) (by rw [hq]; decide)
          have c2 := hclass_val 2 1 (by decide) (by decide) (by rw [hq]; decide)
          have c4 := hclass_val 4 2 (by decide) (by decide) (by rw [hq]; decide)
          simp only [ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 2 by decide, mul_zero] at c0 c2 c4
          have h2 : (32 : ℝ) / (21 * 2 ^ 2) = 8 / 21 := by norm_num
          have h4 : (32 : ℝ) / (21 * 2 ^ 4) = 2 / 21 := by norm_num
          rw [h2] at c2; rw [h4] at c4
          nlinarith
        · have c1 := hclass_zero 1 (by decide) (by rw [hq]; decide)
          have c3 := hclass_zero 3 (by decide) (by rw [hq]; decide)
          have c5 := hclass_zero 5 (by decide) (by rw [hq]; decide)
          have c0 := hclass_val 0 2 (by decide) (by decide) (by rw [hq]; decide)
          have c2 := hclass_val 2 0 (by decide) (by decide) (by rw [hq]; decide)
          have c4 := hclass_val 4 1 (by decide) (by decide) (by rw [hq]; decide)
          simp only [ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 2 by decide, mul_zero] at c0 c2 c4
          have h0 : (32 : ℝ) / (21 * 2 ^ 0) = 32 / 21 := by norm_num
          have h4 : (32 : ℝ) / (21 * 2 ^ 4) = 2 / 21 := by norm_num
          rw [h0] at c0; rw [h4] at c4
          nlinarith
  intro m y
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one]
    exact (syrDensity_three_half_le_three_pow 0 y).trans (by norm_num)
  · have hmod := Nat.mod_lt y.val (by decide : 0 < 3)
    have hcases : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [hzero m hm y h0]; positivity
    · exact ((hind m hm y).1 h1).trans (by nlinarith [pow_pos hlam_pos m])
    · exact ((hind m hm y).2 h2).trans (by nlinarith [pow_pos hlam_pos m])

end Pillar1DPoleRefutationAndLinfty

/-! ============================================================================================
## PILLAR 2: 2-Line Unweighted `Q_{q, 1/s}^*` Contraction for All Odd `q ≥ 3` & `s > q - 1`
============================================================================================ -/

section Pillar2BiasedQContraction

/-- Exact pole-saddle integral `M_q(α, s) = q^{1 - α} / (1 + s * (2^{1 - α} - 1))`. -/
noncomputable def poleSaddleM (q : ℕ) (α s : ℝ) : ℝ :=
  (q : ℝ) ^ (1 - α) / (1 + s * ((2 : ℝ) ^ (1 - α) - 1))

/-- Single-step term `b` (`b ≥ 0`, representing exponent `b + 1 ≥ 1`) of the continuum adjoint
`(Q_{q, 1/s}^* ψ)(x)` on `(-η, η)`. -/
noncomputable def biasedQAdjointTerm (q : ℕ) (s η : ℝ) (ψ : ℝ → ℝ) (x : ℝ) (b : ℕ) : ℝ :=
  (1 / s) * (1 - 1 / s) ^ b * ((q : ℝ) / (2 : ℝ) ^ (b + 1)) *
    ∑' k : ℤ, if |((q : ℝ) * x + (k : ℝ)) / (2 : ℝ) ^ (b + 1)| < η then
      ψ (((q : ℝ) * x + (k : ℝ)) / (2 : ℝ) ^ (b + 1))
    else 0

/-- Exact continuum Lebesgue adjoint `(Q_{q, 1/s}^* ψ)(x)` on `(-η, η)`. -/
noncomputable def biasedQAdjoint (q : ℕ) (s η : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' b : ℕ, biasedQAdjointTerm q s η ψ x b

/-- **Pillar 2, Theorem 1 (`theorem_poleSaddleM_eval_and_threshold`):**
Exact series representation and unweighted `α = 0` threshold for `poleSaddleM q α s`. -/
theorem theorem_poleSaddleM_eval_and_threshold {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : 1 < s) :
    (∀ α : ℝ, α < 1 →
      (q : ℝ) ^ (1 - α) * (1 / s) *
          ∑' b : ℕ, (1 - 1 / s) ^ b * (2 : ℝ) ^ ((α - 1) * ((b + 1 : ℕ) : ℝ)) =
        poleSaddleM q α s) ∧
    poleSaddleM q 0 s = (q : ℝ) / (s + 1) ∧
    (poleSaddleM q 0 s < 1 ↔ (q : ℝ) - 1 < s) := by
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 - 1 / s := by
    have : 1 / s < 1 := (div_lt_one hs_pos).mpr hs; linarith
  have h1s_lt1 : 1 - 1 / s < 1 := by
    have : 0 < 1 / s := by positivity
    linarith
  have hval0 : poleSaddleM q 0 s = (q : ℝ) / (s + 1) := by
    unfold poleSaddleM
    rw [sub_zero, Real.rpow_one, Real.rpow_one]
    ring
  refine ⟨?_, hval0, ?_⟩
  · intro α hα
    set r : ℝ := (1 - 1 / s) * (2 : ℝ) ^ (α - 1)
    have h2m_pos : 0 < (2 : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h2m_lt1 : (2 : ℝ) ^ (α - 1) < 1 := by
      have : (2 : ℝ) ^ (α - 1) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    have hr_nn : 0 ≤ r := mul_nonneg h1s_pos.le h2m_pos.le
    have hr_lt1 : r < 1 := by dsimp only [r]; nlinarith
    have hrew : (fun b : ℕ => (1 - 1 / s) ^ b * (2 : ℝ) ^ ((α - 1) * ((b + 1 : ℕ) : ℝ))) =
        fun b => (2 : ℝ) ^ (α - 1) * r ^ b := by
      ext b
      dsimp only [r]
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (α - 1)) b, ← Real.rpow_mul (by norm_num),
          ← mul_assoc, mul_comm ((2 : ℝ) ^ (α - 1)), mul_assoc, ← Real.rpow_add (by norm_num)]
      congr 2; push_cast; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
    unfold poleSaddleM
    have h2inv : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add (by norm_num), show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    have hden_pos : 0 < 1 + s * ((2 : ℝ) ^ (1 - α) - 1) := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (by linarith)
      nlinarith
    have h1r_ne : 1 - r ≠ 0 := by linarith
    have hkey : s * (1 - r) * (2 : ℝ) ^ (1 - α) = 1 + s * ((2 : ℝ) ^ (1 - α) - 1) := by
      dsimp only [r]
      have hsub : s * (1 - (1 - 1 / s) * (2 : ℝ) ^ (α - 1)) = s - (s - 1) * (2 : ℝ) ^ (α - 1) := by
        field_simp [hs_pos.ne']
      rw [hsub]
      calc (s - (s - 1) * (2 : ℝ) ^ (α - 1)) * (2 : ℝ) ^ (1 - α)
          = s * (2 : ℝ) ^ (1 - α) - (s - 1) * ((2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1)) := by ring
        _ = s * (2 : ℝ) ^ (1 - α) - (s - 1) * 1 := by rw [h2inv]
        _ = 1 + s * ((2 : ℝ) ^ (1 - α) - 1) := by ring
    have h2p_ne : (2 : ℝ) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2m_eq : (2 : ℝ) ^ (α - 1) = ((2 : ℝ) ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    rw [h2m_eq]
    field_simp [hs_pos.ne', h1r_ne, hden_pos.ne', h2p_ne]
    nlinarith [hkey]
  · rw [hval0, div_lt_one (by linarith)]
    constructor <;> intro h <;> linarith

/-- Elementary lattice-point counting bound in an open real interval `(L, R)`:
`#{k : ℤ | L < k ∧ k < R} ≤ (R - L) + 1`. -/
private lemma tsum_int_open_interval_le {L R : ℝ} (hLR : L ≤ R) :
    (∑' k : ℤ, if L < (k : ℝ) ∧ (k : ℝ) < R then (1 : ℝ) else 0) ≤ (R - L) + 1 := by
  set a : ℤ := ⌊L⌋ + 1
  set b : ℤ := ⌈R⌉ - 1
  have hsub : ∀ k : ℤ, L < (k : ℝ) ∧ (k : ℝ) < R → k ∈ Finset.Icc a b := by
    intro k ⟨hkL, hkR⟩
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have : ⌊L⌋ < k := Int.floor_lt.mpr hkL
      omega
    · have : k < ⌈R⌉ := Int.lt_ceil.mpr hkR
      omega
  have htsum : (∑' k : ℤ, if L < (k : ℝ) ∧ (k : ℝ) < R then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.Icc a b, if L < (k : ℝ) ∧ (k : ℝ) < R then (1 : ℝ) else 0 := by
    refine tsum_eq_sum fun k hk => ?_
    exact ite_eq_right fun h => hk (hsub k h)
  rw [htsum]
  set S : Finset ℤ := (Finset.Icc a b).filter (fun k => L < (k : ℝ) ∧ (k : ℝ) < R)
  have hcard_eq : (∑ k ∈ Finset.Icc a b, if L < (k : ℝ) ∧ (k : ℝ) < R then (1 : ℝ) else 0) =
      (S.card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hcard_eq]
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.card_empty, Nat.cast_zero]; linarith
  · set k₁ : ℤ := S.min' hne
    set k₂ : ℤ := S.max' hne
    have hk₁_mem : k₁ ∈ S := Finset.min'_mem S hne
    have hk₂_mem : k₂ ∈ S := Finset.max'_mem S hne
    have hk₁_L : L < (k₁ : ℝ) := (Finset.mem_filter.mp hk₁_mem).2.1
    have hk₂_R : (k₂ : ℝ) < R := (Finset.mem_filter.mp hk₂_mem).2.2
    have hS_sub : S ⊆ Finset.Icc k₁ k₂ := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hcard_le : S.card ≤ (Finset.Icc k₁ k₂).card := Finset.card_le_card hS_sub
    have hIcc_card : ((Finset.Icc k₁ k₂).card : ℝ) = ((k₂ - k₁ : ℤ) : ℝ) + 1 := by
      have hk12 : k₁ ≤ k₂ := Finset.min'_le S k₂ hk₂_mem
      rw [Int.card_Icc]
      have hnn : 0 ≤ k₂ + 1 - k₁ := by omega
      have hcast : (((k₂ + 1 - k₁).toNat : ℤ) : ℝ) = ((k₂ + 1 - k₁ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast, hcast]
      push_cast; ring
    have hle_r : (S.card : ℝ) ≤ ((Finset.Icc k₁ k₂).card : ℝ) := by exact_mod_cast hcard_le
    rw [hIcc_card, Int.cast_sub] at hle_r
    linarith

/-- **Pillar 2, Theorem 2 (`theorem_unweighted_biased_Q_contraction`):**
2-line pure-analytic unweighted `Q_{q, 1/s}^*` contraction (Wave 256D Thm 1C):
for EVERY odd `q ≥ 3`, EVERY `s > q - 1`, and EVERY `η ∈ (0, (1 - q / (s + 1)) / (2 * q))`,
the exact continuum adjoint `(Q_{q, 1/s}^* 1)(x)` is uniformly bounded by
`2 * q * η + q / (s + 1) < 1` for EVERY `x ∈ (-η, η)`. -/
theorem theorem_unweighted_biased_Q_contraction {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    {s η : ℝ} (hs : (q : ℝ) - 1 < s) (hη0 : 0 < η)
    (hη1 : η < (1 - (q : ℝ) / (s + 1)) / (2 * (q : ℝ))) :
    (∀ x : ℝ, x ∈ Set.Ioo (-η) η →
      0 ≤ biasedQAdjoint q s η (fun _ => 1) x ∧
      biasedQAdjoint q s η (fun _ => 1) x ≤ 2 * (q : ℝ) * η + (q : ℝ) / (s + 1)) ∧
    2 * (q : ℝ) * η + (q : ℝ) / (s + 1) < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hs1 : 1 < s := by
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 - 1 / s := by
    have : 1 / s < 1 := (div_lt_one hs_pos).mpr hs1; linarith
  have h1s_lt1 : 1 - 1 / s < 1 := by
    have : 0 < 1 / s := by positivity
    linarith
  have hstrict : 2 * (q : ℝ) * η + (q : ℝ) / (s + 1) < 1 := by
    have h2q : 0 < 2 * (q : ℝ) := by positivity
    have hmul := (lt_div_iff₀ h2q).mp hη1
    linarith
  refine ⟨fun x _ => ?_, hstrict⟩
  have hterm_nn : ∀ b : ℕ, 0 ≤ biasedQAdjointTerm q s η (fun _ => 1) x b := fun b =>
    mul_nonneg (by positivity) (tsum_nonneg fun k => by split_ifs <;> norm_num)
  have hterm_le : ∀ b : ℕ, biasedQAdjointTerm q s η (fun _ => 1) x b ≤
      (2 * (q : ℝ) * η) * ((1 / s) * (1 - 1 / s) ^ b) +
        ((q : ℝ) * (1 / s)) * ((1 - 1 / s) ^ b * (2 : ℝ) ^ ((0 - 1 : ℝ) * ((b + 1 : ℕ) : ℝ))) := by
    intro b
    unfold biasedQAdjointTerm
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ (b + 1) := by positivity
    have hiff : ∀ k : ℤ,
        (|((q : ℝ) * x + (k : ℝ)) / (2 : ℝ) ^ (b + 1)| < η) ↔
          (-(2 : ℝ) ^ (b + 1) * η - (q : ℝ) * x < (k : ℝ) ∧
            (k : ℝ) < (2 : ℝ) ^ (b + 1) * η - (q : ℝ) * x) := by
      intro k
      rw [abs_div, abs_of_pos h2b_pos, div_lt_iff₀ h2b_pos, abs_lt]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have htsum_le :
        (∑' k : ℤ, if |((q : ℝ) * x + (k : ℝ)) / (2 : ℝ) ^ (b + 1)| < η then (1 : ℝ) else 0) ≤
          2 * η * (2 : ℝ) ^ (b + 1) + 1 := by
      have heq : (fun k : ℤ => if |((q : ℝ) * x + (k : ℝ)) / (2 : ℝ) ^ (b + 1)| < η then (1 : ℝ) else 0) =
          fun k : ℤ => if -(2 : ℝ) ^ (b + 1) * η - (q : ℝ) * x < (k : ℝ) ∧
            (k : ℝ) < (2 : ℝ) ^ (b + 1) * η - (q : ℝ) * x then (1 : ℝ) else 0 := by
        ext k; exact if_congr (hiff k) rfl rfl
      rw [heq]
      have hLR : -(2 : ℝ) ^ (b + 1) * η - (q : ℝ) * x ≤ (2 : ℝ) ^ (b + 1) * η - (q : ℝ) * x := by
        nlinarith
      refine (tsum_int_open_interval_le hLR).trans_eq ?_
      ring
    have hcoeff_nn : 0 ≤ (1 / s) * (1 - 1 / s) ^ b * ((q : ℝ) / (2 : ℝ) ^ (b + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htsum_le hcoeff_nn
    refine hmul.trans_eq ?_
    have h2pow : (2 : ℝ) ^ ((0 - 1 : ℝ) * ((b + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (b + 1))⁻¹ := by
      rw [zero_sub, neg_one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [h2pow]
    field_simp [h2b_pos.ne']
  have hs_geom1 : Summable (fun b : ℕ => (2 * (q : ℝ) * η) * ((1 / s) * (1 - 1 / s) ^ b)) :=
    ((summable_geometric_of_lt_one h1s_pos.le h1s_lt1).mul_left (1 / s)).mul_left _
  have hs_geom2 : Summable (fun b : ℕ =>
      ((q : ℝ) * (1 / s)) * ((1 - 1 / s) ^ b * (2 : ℝ) ^ ((0 - 1 : ℝ) * ((b + 1 : ℕ) : ℝ)))) := by
    have hrew : (fun b : ℕ => (1 - 1 / s) ^ b * (2 : ℝ) ^ ((0 - 1 : ℝ) * ((b + 1 : ℕ) : ℝ))) =
        fun b => (1 / 2 : ℝ) * (((1 - 1 / s) / 2) ^ b) := by
      ext b
      rw [zero_sub, neg_one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast,
          div_pow, pow_succ']
      ring
    exact (((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left (1 / 2 : ℝ)).congr
      (fun b => (congrFun hrew b).symm)).mul_left _
  have hs_lhs : Summable (fun b : ℕ => biasedQAdjointTerm q s η (fun _ => 1) x b) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le (hs_geom1.add hs_geom2)
  refine ⟨tsum_nonneg hterm_nn, ?_⟩
  unfold biasedQAdjoint
  calc ∑' b : ℕ, biasedQAdjointTerm q s η (fun _ => 1) x b
      ≤ ∑' b : ℕ, ((2 * (q : ℝ) * η) * ((1 / s) * (1 - 1 / s) ^ b) +
          ((q : ℝ) * (1 / s)) * ((1 - 1 / s) ^ b * (2 : ℝ) ^ ((0 - 1 : ℝ) * ((b + 1 : ℕ) : ℝ)))) :=
        Summable.tsum_le_tsum hterm_le hs_lhs (hs_geom1.add hs_geom2)
    _ = (2 * (q : ℝ) * η) * ((1 / s) * ∑' b : ℕ, (1 - 1 / s) ^ b) +
          ((q : ℝ) * (1 / s)) * ∑' b : ℕ, (1 - 1 / s) ^ b * (2 : ℝ) ^ ((0 - 1 : ℝ) * ((b + 1 : ℕ) : ℝ)) := by
        rw [hs_geom1.tsum_add hs_geom2, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ = 2 * (q : ℝ) * η + (q : ℝ) / (s + 1) := by
        have h1 : (1 / s) * ∑' b : ℕ, (1 - 1 / s) ^ b = 1 := by
          rw [tsum_geometric_of_lt_one h1s_pos.le h1s_lt1]
          field_simp [hs_pos.ne']; ring
        have h2 := (theorem_poleSaddleM_eval_and_threshold hq.pos hs1).1 0 (by norm_num)
        rw [sub_zero, Real.rpow_one, (theorem_poleSaddleM_eval_and_threshold hq.pos hs1).2.1] at h2
        rw [h1, mul_one, h2]

end Pillar2BiasedQContraction

/-! ============================================================================================
## PILLAR 3: Exact 4-State `3x + 1` Carry Markov Stationary Law & `Mod-768-3^B` Invariance
============================================================================================ -/

section Pillar3CarryMarkovAndMod768

/-- Exact `4×4` rational transition matrix `T_carry` for binary multiplication `3x + 1 = x + (2x + 1)`
on states `0 ↦ (0, 0), 1 ↦ (0, 1), 2 ↦ (1, 0), 3 ↦ (1, 1)` (ordered `(x_{j-1}, c_j)`). -/
def carryMat : Fin 4 → Fin 4 → ℚ
  | 0, 0 => 1 / 2
  | 0, 2 => 1 / 2
  | 1, 0 => 1 / 2
  | 1, 3 => 1 / 2
  | 2, 0 => 1 / 2
  | 2, 3 => 1 / 2
  | 3, 1 => 1 / 2
  | 3, 3 => 1 / 2
  | _, _ => 0

/-- Exact stationary distribution `π = (1/3, 1/6, 1/6, 1/3)` of `carryMat`. -/
def carryPi : Fin 4 → ℚ
  | 0 => 1 / 3
  | 1 => 1 / 6
  | 2 => 1 / 6
  | 3 => 1 / 3

/-- Exact binary carry-update step `(x_{j-1}, c_j) ↦ (x_j, ⌊(x_j + x_{j-1} + c_j) / 2⌋)`. -/
def carryNextState (s : Fin 4) (bit : Bool) : Fin 4 :=
  ⟨2 * (if bit then 1 else 0) + ((if bit then 1 else 0) + s.1 / 2 + s.1 % 2) / 2, by
    cases bit <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩

/-- Left vector-matrix multiplication `(v * T)_j = ∑_i v_i T_{i, j}`. -/
def carryStepMul (v : Fin 4 → ℚ) (j : Fin 4) : ℚ :=
  ∑ i : Fin 4, v i * carryMat i j

/-- **Pillar 3, Theorem 1 (`theorem_carry_markov_stationary_law`):**
Exact 4-state `3x + 1` carry Markov stationary law (Wave 256D Thm 2B). -/
theorem theorem_carry_markov_stationary_law :
    (∀ i : Fin 4, ∑ j : Fin 4, carryMat i j = 1) ∧
    (∀ i j : Fin 4, carryMat i j =
      ((if carryNextState i false = j then (1 : ℚ) else 0) +
       (if carryNextState i true = j then (1 : ℚ) else 0)) / 2) ∧
    (∑ i : Fin 4, carryPi i = 1) ∧
    (∀ v : Fin 4 → ℚ, (carryStepMul v = v ∧ ∑ i : Fin 4, v i = 1) ↔ v = carryPi) ∧
    (carryPi 1 + carryPi 3 = 1 / 2) ∧
    (carryPi 2 * carryMat 2 3 = 1 / 12) ∧
    ((carryPi 1 + carryPi 3) / (carryPi 2 * carryMat 2 3) = 6) ∧
    (∀ L1 L3 : ℚ, L1 = 1 + (1 / 2) * L3 ∧ L3 = 1 + (1 / 2) * L1 + (1 / 2) * L3 →
      L1 = 4 ∧ L3 = 6) ∧
    (carryPi 0 + carryPi 3 = 2 / 3 ∧ carryPi 1 + carryPi 2 = 1 / 3) ∧
    ((carryPi 0 + carryPi 3) * 2 + (carryPi 1 + carryPi 2) * 3 = 7 / 3) ∧
    ((2 / 3 : ℝ) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) +
      (1 / 3 : ℝ) * (1 + ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) = 7 / 3) := by
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, carryMat i j = 1 := by
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, carryMat]
  have hmatch : ∀ i j : Fin 4, carryMat i j =
      ((if carryNextState i false = j then (1 : ℚ) else 0) +
       (if carryNextState i true = j then (1 : ℚ) else 0)) / 2 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [carryMat, carryNextState]
  have hsum_pi : ∑ i : Fin 4, carryPi i = 1 := by
    norm_num [Fin.sum_univ_four, carryPi]
  have hstat_pi : carryStepMul carryPi = carryPi := by
    funext j; fin_cases j <;> norm_num [carryStepMul, Fin.sum_univ_four, carryPi, carryMat]
  have huniq : ∀ v : Fin 4 → ℚ, (carryStepMul v = v ∧ ∑ i : Fin 4, v i = 1) ↔ v = carryPi := by
    intro v
    constructor
    · rintro ⟨hv, hsum⟩
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      have h2 := congrFun hv 2
      have h3 := congrFun hv 3
      simp only [carryStepMul, Fin.sum_univ_four, carryMat] at h0 h1 h2 h3
      simp only [Fin.sum_univ_four] at hsum
      have hv0 : v 0 = 1 / 3 := by linarith
      have hv1 : v 1 = 1 / 6 := by linarith
      have hv2 : v 2 = 1 / 6 := by linarith
      have hv3 : v 3 = 1 / 3 := by linarith
      funext i; fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
      · exact hv3
    · rintro rfl; exact ⟨hstat_pi, hsum_pi⟩
  have hgeom_mean : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = 2 := by
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (1 / 2 : ℝ) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
      ext k; rw [pow_succ', one_div, inv_pow]; push_cast; ring
    have hval1 : ∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k = 4 := by
      have h1 := tsum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      have h2 := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have heq : (fun k : ℕ => ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) =
          fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by ext k; ring
      rw [heq, (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable.tsum_add
          (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)), h1, h2]
      norm_num
    rw [hrew, tsum_mul_left, hval1]; norm_num
  refine ⟨hrow, hmatch, hsum_pi, huniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [carryPi]
  · norm_num [carryPi, carryMat]
  · norm_num [carryPi, carryMat]
  · intro L1 L3 ⟨h1, h3⟩; constructor <;> linarith
  · constructor <;> norm_num [carryPi]
  · norm_num [carryPi]
  · rw [hgeom_mean]; norm_num

/-- `O(1)`-offset periodic counterfamily `Mod-768-3^B` on `x ≡ 5 (mod 6)`. -/
def mod768Offset (B x : ℕ) : ℕ :=
  if x % 12 = 5 then 1 + 2 * 3 ^ B else 1

/-- Single Syracuse step of `Mod-768-3^B` on the escaping `x ≡ 5 (mod 6)` trap. -/
def mod768Step (B x : ℕ) : ℕ :=
  (3 * x + mod768Offset B x) / 2

/-- **Pillar 3, Theorem 2 (`theorem_mod768_3B_invariance_and_escape`):**
Exact algebraic invariance, `a(x) = 1` escape lock, universal `(3/2)^n` divergence, and
exact depth-`B` `3`-adic past-factor preservation of `Mod-768-3^B` (Wave 256D Thm 2A). -/
theorem theorem_mod768_3B_invariance_and_escape {B : ℕ} (hB : 1 ≤ B) (x : ℕ) (hx : x % 6 = 5) :
    (mod768Offset B x ≡ 1 [MOD 3 ^ B] ∧ mod768Offset B x ≤ 1 + 2 * 3 ^ B) ∧
    ((3 * x + mod768Offset B x) % 4 = 2 ∧
      2 * mod768Step B x = 3 * x + mod768Offset B x ∧
      mod768Step B x % 6 = 5) ∧
    (∀ n : ℕ, ((mod768Step B)^[n] x) % 6 = 5 ∧
      3 ^ n * x ≤ 2 ^ n * ((mod768Step B)^[n] x) ∧
      (1 ≤ n → 3 ^ n * x < 2 ^ n * ((mod768Step B)^[n] x)) ∧
      (∀ m : ℕ, m ≤ B → m ≤ n →
        (((mod768Step B)^[n] x : ℕ) : ZMod (3 ^ m)) =
          wordResidue 3 (3 ^ m) (fun _ : Fin m => (1 : ℕ+)))) := by
  have h3B_mod3 : 3 ^ B % 3 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
    rw [pow_succ]; omega
  have h3B_mod2 : 3 ^ B % 2 = 1 := by
    induction B with
    | zero => omega
    | succ k _ =>
      have : Odd (3 ^ (k + 1)) := Odd.pow (by decide)
      rcases this with ⟨t, ht⟩; omega
  have h3B_mod6 : 3 ^ B % 6 = 3 := by omega
  have hstep_all : ∀ y : ℕ, y % 6 = 5 →
      (mod768Offset B y ≡ 1 [MOD 3 ^ B] ∧ mod768Offset B y ≤ 1 + 2 * 3 ^ B) ∧
      (3 * y + mod768Offset B y) % 4 = 2 ∧
      2 * mod768Step B y = 3 * y + mod768Offset B y ∧
      mod768Step B y % 6 = 5 := by
    intro y hy
    have hmod_off : mod768Offset B y ≡ 1 [MOD 3 ^ B] := by
      unfold mod768Offset
      split_ifs
      · change (1 + 2 * 3 ^ B) % 3 ^ B = 1 % 3 ^ B
        rw [Nat.add_mul_mod_self_right]
      · rfl
    have hle_off : mod768Offset B y ≤ 1 + 2 * 3 ^ B := by
      unfold mod768Offset; split_ifs <;> omega
    have hy12 : y % 12 = 5 ∨ y % 12 = 11 := by omega
    rcases hy12 with h5 | h11
    · have hoff : mod768Offset B y = 1 + 2 * 3 ^ B := ite_eq_left h5
      have h4 : (3 * y + mod768Offset B y) % 4 = 2 := by rw [hoff]; omega
      have h2 : 2 * mod768Step B y = 3 * y + mod768Offset B y := by
        unfold mod768Step; omega
      have h6 : mod768Step B y % 6 = 5 := by
        unfold mod768Step; rw [hoff]; omega
      exact ⟨⟨hmod_off, hle_off⟩, h4, h2, h6⟩
    · have hoff : mod768Offset B y = 1 := ite_eq_right (by omega)
      have h4 : (3 * y + mod768Offset B y) % 4 = 2 := by rw [hoff]; omega
      have h2 : 2 * mod768Step B y = 3 * y + mod768Offset B y := by
        unfold mod768Step; omega
      have h6 : mod768Step B y % 6 = 5 := by
        unfold mod768Step; rw [hoff]; omega
      exact ⟨⟨hmod_off, hle_off⟩, h4, h2, h6⟩
  have hx_step := hstep_all x hx
  have htrap : ∀ n : ℕ, ((mod768Step B)^[n] x) % 6 = 5 := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep_all _ ih).2.2.2
  have hgrowth : ∀ n : ℕ,
      3 ^ n * x ≤ 2 ^ n * ((mod768Step B)^[n] x) ∧
      (1 ≤ n → 3 ^ n * x < 2 ^ n * ((mod768Step B)^[n] x)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hst := (hstep_all _ (htrap n)).2.2.1
      have hoff_pos : 1 ≤ mod768Offset B ((mod768Step B)^[n] x) := by
        unfold mod768Offset; split_ifs <;> omega
      have hlt : 3 ^ (n + 1) * x < 2 ^ (n + 1) * mod768Step B ((mod768Step B)^[n] x) := by
        calc 3 ^ (n + 1) * x = 3 * (3 ^ n * x) := by rw [pow_succ']; ring
          _ ≤ 3 * (2 ^ n * ((mod768Step B)^[n] x)) := Nat.mul_le_mul_left 3 ih.1
          _ < 2 ^ n * (3 * ((mod768Step B)^[n] x) + mod768Offset B ((mod768Step B)^[n] x)) := by
              have h2pos : 0 < 2 ^ n := by positivity
              nlinarith
          _ = 2 ^ n * (2 * mod768Step B ((mod768Step B)^[n] x)) := by rw [hst]
          _ = 2 ^ (n + 1) * mod768Step B ((mod768Step B)^[n] x) := by rw [pow_succ']; ring
      exact ⟨hlt.le, fun _ => hlt⟩
  have hones_wordResidue : ∀ m : ℕ,
      wordResidue 3 (3 ^ m) (fun _ : Fin m => (1 : ℕ+)) = (-1 : ZMod (3 ^ m)) := by
    intro m
    rw [wordResidue_eq_iff (Odd.pow (by decide : Odd 3))]
    have hsum_ones : wordTotalSum (fun _ : Fin m => (1 : ℕ+)) = m := by
      unfold wordTotalSum; simp
    have hnum_ones : ∀ k : ℕ, wordNum 3 (fun _ : Fin k => (1 : ℕ+)) + 2 ^ k = 3 ^ k := by
      intro k
      induction k with
      | zero => simp [wordNum]
      | succ k ih =>
        have htail : Fin.tail (fun _ : Fin (k + 1) => (1 : ℕ+)) = (fun _ : Fin k => (1 : ℕ+)) := by
          ext i; rfl
        have hwn : wordNum 3 (fun _ : Fin (k + 1) => (1 : ℕ+)) =
            2 ^ k + 3 * wordNum 3 (fun _ : Fin k => (1 : ℕ+)) := by
          have haff := syrWordMap_eq_affine 3 (fun _ : Fin (k + 1) => (1 : ℕ+)) 0
          have haff_k := syrWordMap_eq_affine 3 (fun _ : Fin k => (1 : ℕ+)) 0
          unfold wordEndpoint at haff haff_k
          have hs1 : wordTotalSum (fun _ : Fin (k + 1) => (1 : ℕ+)) = k + 1 := by
            unfold wordTotalSum; simp
          have hs0 : wordTotalSum (fun _ : Fin k => (1 : ℕ+)) = k := by
            unfold wordTotalSum; simp
          rw [hs1, mul_zero, zero_add] at haff
          rw [hs0, mul_zero, zero_add] at haff_k
          have hstep_map : syrWordMap 3 (fun _ : Fin (k + 1) => (1 : ℕ+)) 0 =
              (3 * syrWordMap 3 (fun _ : Fin k => (1 : ℕ+)) 0 + 1) / 2 := by
            simp only [syrWordMap, syrGen, htail, PNat.val_ofNat, pow_one]
            push_cast; ring
          rw [haff, haff_k] at hstep_map
          have hq : (wordNum 3 (fun _ : Fin (k + 1) => (1 : ℕ+)) : ℚ) =
              (2 : ℚ) ^ k + 3 * (wordNum 3 (fun _ : Fin k => (1 : ℕ+)) : ℚ) := by
            have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
            rw [pow_succ'] at hstep_map
            field_simp [h2k] at hstep_map
            linarith
          exact_mod_cast hq
        rw [hwn, pow_succ', pow_succ']; linarith
    rw [hsum_ones]
    have hcast : ((wordNum 3 (fun _ : Fin m => (1 : ℕ+)) + 2 ^ m : ℕ) : ZMod (3 ^ m)) =
        ((3 ^ m : ℕ) : ZMod (3 ^ m)) := congrArg (fun k : ℕ => (k : ZMod (3 ^ m))) (hnum_ones m)
    push_cast at hcast
    rw [show (3 : ZMod (3 ^ m)) ^ m = 0 from by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ m)] at hcast
    calc (wordNum 3 (fun _ : Fin m => (1 : ℕ+)) : ZMod (3 ^ m))
        = -(2 : ZMod (3 ^ m)) ^ m := eq_of_sub_eq_zero (by linear_combination hcast)
      _ = (2 : ZMod (3 ^ m)) ^ m * (-1) := by ring
  have hcongr_step : ∀ k m : ℕ, m ≤ B →
      2 * (((mod768Step B)^[k + 1] x : ℕ) : ZMod (3 ^ m)) =
        3 * (((mod768Step B)^[k] x : ℕ) : ZMod (3 ^ m)) + 1 := by
    intro k m hmB
    rw [Function.iterate_succ_apply']
    have hst := hstep_all _ (htrap k)
    have hdvd : 3 ^ m ∣ 3 ^ B := pow_dvd_pow 3 hmB
    have hmod_m : mod768Offset B ((mod768Step B)^[k] x) ≡ 1 [MOD 3 ^ m] :=
      hst.1.1.of_dvd hdvd
    have hoff_zmod : (mod768Offset B ((mod768Step B)^[k] x) : ZMod (3 ^ m)) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_m
      simpa using this
    have hcast := congrArg (fun t : ℕ => (t : ZMod (3 ^ m))) hst.2.2.1
    push_cast at hcast
    rw [hoff_zmod] at hcast
    exact hcast
  have hpast : ∀ n m : ℕ, m ≤ B → m ≤ n →
      (((mod768Step B)^[n] x : ℕ) : ZMod (3 ^ m)) =
        wordResidue 3 (3 ^ m) (fun _ : Fin m => (1 : ℕ+)) := by
    intro n m hmB hmn
    rw [hones_wordResidue m]
    have hind_k : ∀ k : ℕ, k ≤ n →
        (2 : ZMod (3 ^ m)) ^ k * ((((mod768Step B)^[n] x : ℕ) : ZMod (3 ^ m)) + 1) =
          (3 : ZMod (3 ^ m)) ^ k * ((((mod768Step B)^[n - k] x : ℕ) : ZMod (3 ^ m)) + 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk1 : k ≤ n := by omega
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hcs := hcongr_step (n - (k + 1)) m hmB
        rw [← hsub] at hcs
        have hstep_plus1 : 2 * ((((mod768Step B)^[n - k] x : ℕ) : ZMod (3 ^ m)) + 1) =
            3 * ((((mod768Step B)^[n - (k + 1)] x : ℕ) : ZMod (3 ^ m)) + 1) := by
          linear_combination hcs
        calc (2 : ZMod (3 ^ m)) ^ (k + 1) * ((((mod768Step B)^[n] x : ℕ) : ZMod (3 ^ m)) + 1)
            = 2 * ((2 : ZMod (3 ^ m)) ^ k * ((((mod768Step B)^[n] x : ℕ) : ZMod (3 ^ m)) + 1)) := by
                rw [pow_succ']; ring
          _ = 2 * ((3 : ZMod (3 ^ m)) ^ k * ((((mod768Step B)^[n - k] x : ℕ) : ZMod (3 ^ m)) + 1)) := by
                rw [ih hk1]
          _ = (3 : ZMod (3 ^ m)) ^ k * (2 * ((((mod768Step B)^[n - k] x : ℕ) : ZMod (3 ^ m)) + 1)) := by ring
          _ = (3 : ZMod (3 ^ m)) ^ k * (3 * ((((mod768Step B)^[n - (k + 1)] x : ℕ) : ZMod (3 ^ m)) + 1)) := by
                rw [hstep_plus1]
          _ = (3 : ZMod (3 ^ m)) ^ (k + 1) * ((((mod768Step B)^[n - (k + 1)] x : ℕ) : ZMod (3 ^ m)) + 1) := by
                rw [pow_succ']; ring
    have hkey := hind_k m hmn
    have h3m0 : (3 : ZMod (3 ^ m)) ^ m = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ m)
    rw [h3m0, zero_mul] at hkey
    have hmul_inv := congrArg (fun w : ZMod (3 ^ m) => (invTwo (3 ^ m)) ^ m * w) hkey
    rw [← mul_assoc, pow_invTwo_mul_pow_two (Odd.pow (by decide : Odd 3)), one_mul, mul_zero] at hmul_inv
    exact eq_neg_of_add_eq_zero_left hmul_inv
  exact ⟨hx_step.1, hx_step.2, fun n => ⟨htrap n, (hgrowth n).1, (hgrowth n).2, fun m hmB hmn => hpast n m hmB hmn⟩⟩

end Pillar3CarryMarkovAndMod768

end Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov
