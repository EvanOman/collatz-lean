import Collatz.Wave26.RaneyExcursionTypicalWordCycles
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Wave 27A — Exponential Raney-Excursion Tail, Sharpened Universal Constant (`C ≤ 94`) & Linear-Threshold Entropy Drop

This module upgrades Wave 26A (`Collatz.Wave26.RaneyExcursionTypicalWordCycles`) along four pillars,
reusing Wave 26A's binary parity-word spaces (`BinWord`, `CompBin`, `ValidCompBin`, `DiscLevel`,
`excursionPot`), exact Raney-rotation cycle bridge (`realizesBinWord_excursionPot_lower`),
first-passage DP bound (`first_passage_level_bound`), and analytic tail (`tail_level_bound`)
without duplicating proofs:

1. **Pure-`Finset` Lyapunov Exponential Supermartingale (`λ = 7 / 50`) & Exponential Tail:**
   Using the 2-term dyadic Lyapunov potential `Φ(x) = 1 - (57/100)·2^{-x} + (1/25)·4^{-x}` (`x ≥ 0`)
   and a completely elementary backward induction over `Fin m → Bool` (ZERO measure theory, ZERO
   Stirling asymptotics, ZERO coprimality), coupled with a pure-algebraic Chebyshev-mode lower bound
   on the binomial mode `Nat.choose S K · (K/S)^K · ((S-K)/S)^{S-K} ≥ 1 / (3 √S)`, we prove:
   - `excursionPot_exp_moment_le`:
     `∑ b ∈ CompBin S K, Real.exp ((7/50) * excursionPot S K b) ≤ 3 * S * √S * choose (S - 1) (K - 1)`
   - `excursionPot_exponential_tail`:
     `|{b ∈ CompBin S K : T ≤ excursionPot S K b}| ≤ 3 * S * √S * exp(-(7/50) * T) * choose (S - 1) (K - 1)`
   - `excursionPot_all_moments_le`: all higher moments `E[excursionPot^m]` for every `m : ℕ`.
2. **Sharpened Universal First-Moment Constant (`C_universal = 94`, down from `105`):**
   Refining Wave 26A's summation-by-parts grid to `1/16`-dyadic steps (`L ≤ 246`, `d ≥ 25` tail)
   lowers the universal constant from `105` to `94` (`excursionPot_sum_le_94`), pushing `RawFloor 71`
   strictly past the `50%` Test-14 threshold at **`q_37` (`4.64 quintillion` odd steps)**.
3. **Upgraded Test-14 Exclusions on Frozen `Collatz.iter`:**
   - **Unconditional (`x_min ≥ 6,174,023,681`):** crushes surviving fractions at `q_11` (`≤ 10^{-4050}`),
     `q_13` (`≤ 10^{-60}`), `q_13 + q_11` (`≤ 10^{-4120}`), `q_15 + q_13` (`≤ 10^{-72}`), and lifts
     **`q_15` (`10.78M` odd steps)** from `53.5%` / `0%` to **`≥ 99.39%` of `CompBin` and `≥ 98.36%`
     of valley-anchored `ValidCompBin`**!
   - **Under `RawFloor 71` (`x_min ≥ 2^{71} + 1`):** crushes `q_21..q_35` to `≤ 10^{-36}` .. `≤ 10^{-4.3×10^9}`,
     crushes non-convergent `q_37 + q_35` (`5.03 quintillion`) to `≤ 10^{-45}`, and achieves a **new
     record convergent Test-14 pass at `q_37` (`4.64 quintillion` odd steps, `≥ 50.7%` excluded)**.
4. **Linear-Threshold (`T = ε K`) Exponential Entropy Drop & Honest Dual-Vise Wall:**
   Proves an explicit exponential entropy drop `≤ exp(-(7/100) ε K) * choose (S - 1) (K - 1)` for
   words with `excursionPot ≥ ε K`, alongside the honest shutoff wall (`T ≤ 1 → ExcludedCompBin = ∅`,
   instantiated at unconditional `q_21`) and Christoffel survival wall (`excursionPot > K / 2`).
-/

namespace Collatz.Wave27.ExponentialRaneyExcursionTail

open Collatz
open Collatz.Theory
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15D
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave26.RaneyExcursionTypicalWordCycles

/-! ## Section 1: Pure-`Finset` Lyapunov Exponential Supermartingale (`λ = 7 / 50`) -/

section LyapunovSupermartingale

/-- Nonpositive-discrepancy Raney compositions: `b ∈ CompBin S K` with `binDisc S K b t ≤ 0`
for all `0 ≤ t ≤ S` (equivalently `maxBinDisc S K b = 0`). -/
def RaneyNonpos (S K : ℕ) : Finset (Fin S → Bool) :=
  (CompBin S K).filter (fun b => ∀ t : Fin (S + 1), binDisc S K b t.1 ≤ 0)

lemma mem_raneyNonpos_iff {S K : ℕ} {b : Fin S → Bool} :
    b ∈ RaneyNonpos S K ↔ b ∈ CompBin S K ∧ ∀ t : ℕ, t ≤ S → binDisc S K b t ≤ 0 := by
  simp only [RaneyNonpos, Finset.mem_filter]
  constructor
  · rintro ⟨hb, hall⟩
    exact ⟨hb, fun t ht => hall ⟨t, Nat.lt_succ_of_le ht⟩⟩
  · rintro ⟨hb, hall⟩
    exact ⟨hb, fun t => hall t.1 (Nat.lt_succ_iff.mp t.2)⟩

/-- Exact formula for `excursionPot` on `RaneyNonpos S K`: since `maxBinDisc = 0`,
`excursionPot S K w = ∑_{t : w t = true} 2 ^ (binDisc S K w t / K)`. -/
lemma maxBinDisc_eq_zero_of_mem_raneyNonpos {S K : ℕ} (hS : 0 < S)
    {w : Fin S → Bool} (hw : w ∈ RaneyNonpos S K) :
    maxBinDisc S K w = 0 := by
  rw [mem_raneyNonpos_iff] at hw
  rw [maxBinDisc_eq_sup' hS]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun t _ => hw.2 t.1 (le_of_lt t.2)
  · have h0 : binDisc S K w 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
    rw [← h0]
    exact Finset.le_sup' (f := fun t : Fin S => binDisc S K w t.1) (Finset.mem_univ ⟨0, hS⟩)

/-- **Coprimality-Free Raney Surjection Bound (`sum_compBin_le_mul_raneyNonpos`):**
For EVERY `1 ≤ K ≤ S` and EVERY nonnegative rotation-invariant function `f : (Fin S → Bool) → ℝ`,
`∑ b ∈ CompBin S K, f b ≤ K * ∑ w ∈ RaneyNonpos S K, f w`. -/
theorem sum_compBin_le_mul_raneyNonpos {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    (f : (Fin S → Bool) → ℝ)
    (hf_nn : ∀ b ∈ CompBin S K, 0 ≤ f b)
    (hf_rot : ∀ b ∈ BinWord S K, ∀ u : Fin S, f (rotBin u b) = f b) :
    ∑ b ∈ CompBin S K, f b ≤ (K : ℝ) * ∑ w ∈ RaneyNonpos S K, f w := by
  have hS : 0 < S := by omega
  let P : Finset ((Fin S → Bool) × Fin S) :=
    (RaneyNonpos S K ×ˢ (Finset.univ : Finset (Fin S))).filter (fun p => p.1 p.2 = true)
  have hRHS : (K : ℝ) * ∑ w ∈ RaneyNonpos S K, f w = ∑ p ∈ P, f p.1 := by
    rw [Finset.mul_sum]
    have hinner : ∀ w ∈ RaneyNonpos S K,
        (K : ℝ) * f w = ∑ _u ∈ Finset.univ.filter (fun u : Fin S => w u = true), f w := by
      intro w hw
      rw [mem_raneyNonpos_iff, mem_compBin_iff hS] at hw
      rw [Finset.sum_const, nsmul_eq_mul]
      change (K : ℝ) * f w = (onesCount w : ℝ) * f w
      rw [hw.1.1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨hx.1, hx.2⟩
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨w, u⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      refine ⟨⟨w, u⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, hp.2⟩
    · intro x _; rfl
  rw [hRHS]
  have hex : ∀ b : Fin S → Bool, ∃ r : Fin S,
      b ∈ CompBin S K → b r = true ∧ rotBin r b ∈ RaneyNonpos S K := by
    intro b
    by_cases hb : b ∈ CompBin S K
    · have hbW : b ∈ BinWord S K := by
        rw [mem_compBin_iff hS] at hb; exact mem_binWord_iff.mpr hb.1
      obtain ⟨r, hr_true, hrot_comp, hnonpos, _⟩ := exists_raney_nonpos_rotation hK hKS hbW
      exact ⟨r, fun _ => ⟨hr_true, mem_raneyNonpos_iff.mpr ⟨hrot_comp, hnonpos⟩⟩⟩
    · exact ⟨⟨0, hS⟩, fun h => absurd h hb⟩
  let rOf : (Fin S → Bool) → Fin S := fun b => Classical.choose (hex b)
  let φ : (Fin S → Bool) → (Fin S → Bool) × Fin S := fun b =>
    (rotBin (rOf b) b, ⟨(S - (rOf b).1) % S, Nat.mod_lt _ hS⟩)
  have hmaps : ∀ b ∈ CompBin S K, φ b ∈ P := by
    intro b hb
    have hr := Classical.choose_spec (hex b) hb
    simp only [φ, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨hr.2, ?_⟩
    change b ⟨((rOf b).1 + (S - (rOf b).1) % S) % S, _⟩ = true
    have hidx0 : ((rOf b).1 + (S - (rOf b).1) % S) % S = 0 := by
      have hr2 := (rOf b).2
      by_cases hr0 : (rOf b).1 = 0
      · simp [hr0]
      · have hmod : (S - (rOf b).1) % S = S - (rOf b).1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show (rOf b).1 + (S - (rOf b).1) = S by omega, Nat.mod_self]
    have hfin0 : (⟨((rOf b).1 + (S - (rOf b).1) % S) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ :=
      Fin.ext hidx0
    rw [hfin0]
    exact ((mem_compBin_iff hS).mp hb).2
  have hinj : Set.InjOn φ ↑(CompBin S K) := by
    intro b₁ _ b₂ _ heq
    have h1 : rotBin (rOf b₁) b₁ = rotBin (rOf b₂) b₂ := congrArg Prod.fst heq
    have h2 : (S - (rOf b₁).1) % S = (S - (rOf b₂).1) % S := congrArg (fun p => p.2.1) heq
    have hr_eq : rOf b₁ = rOf b₂ := by
      have hr1 := (rOf b₁).2; have hr2 := (rOf b₂).2
      ext
      by_cases z1 : (rOf b₁).1 = 0 <;> by_cases z2 : (rOf b₂).1 = 0
      · omega
      · rw [z1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [z2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    rw [← hr_eq] at h1
    let inv : Fin S := ⟨(S - (rOf b₁).1) % S, Nat.mod_lt _ hS⟩
    have hback := congrArg (rotBin inv) h1
    rw [rotBin_add, rotBin_add] at hback
    have hidx0 : ((rOf b₁).1 + inv.1) % S = 0 := by
      dsimp only [inv]; have hr1 := (rOf b₁).2
      by_cases z1 : (rOf b₁).1 = 0
      · simp [z1]
      · have hmod : (S - (rOf b₁).1) % S = S - (rOf b₁).1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show (rOf b₁).1 + (S - (rOf b₁).1) = S by omega, Nat.mod_self]
    have hfin0 : (⟨((rOf b₁).1 + inv.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext hidx0
    rw [hfin0, rotBin_zero hS, rotBin_zero hS] at hback
    exact hback
  have hval : ∀ b ∈ CompBin S K, f b = f (φ b).1 := by
    intro b hb
    have hbW : b ∈ BinWord S K := mem_binWord_iff.mpr ((mem_compBin_iff hS).mp hb).1
    exact (hf_rot b hbW (rOf b)).symm
  classical
  calc ∑ b ∈ CompBin S K, f b
      = ∑ b ∈ CompBin S K, f (φ b).1 := Finset.sum_congr rfl hval
    _ = ∑ p ∈ (CompBin S K).image φ, f p.1 :=
        (Finset.sum_image (f := fun p : (Fin S → Bool) × Fin S => f p.1)
          (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ p ∈ P, f p.1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
          exact hmaps b hb
        · intro p hp _
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
          exact hf_nn p.1 ((mem_raneyNonpos_iff.mp hp.1).1)

/-- Two-term dyadic Lyapunov potential `Φ(x) = 1 - (57/100)·2^{-x} + (1/25)·4^{-x}` on `x ≥ 0`
(and `0` on `x < 0`), certifying the supermartingale rate `λ = 7 / 50 = 0.14`. -/
noncomputable def lyapunovPhi (x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 - (57 / 100 : ℝ) * (2 : ℝ) ^ (-x) + (1 / 25 : ℝ) * (4 : ℝ) ^ (-x)
  else 0

private lemma lyapunovPhi_nonneg (x : ℝ) : 0 ≤ lyapunovPhi x := by
  unfold lyapunovPhi
  split_ifs with hx
  · have hu_pos : 0 < (2 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) _
    have hu_le1 : (2 : ℝ) ^ (-x) ≤ 1 := by
      have : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      simpa using this
    have h4 : (4 : ℝ) ^ (-x) = ((2 : ℝ) ^ (-x)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    rw [h4]
    nlinarith
  · exact le_refl 0

private lemma lyapunovPhi_zero : lyapunovPhi 0 = 47 / 100 := by
  unfold lyapunovPhi
  simp only [le_refl, ↓reduceIte, neg_zero, Real.rpow_zero]
  norm_num

private lemma exp_le_quad_on_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 7 / 100) :
    Real.exp t ≤ 1 + t + (53 / 100 : ℝ) * t ^ 2 := by
  have hbd := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; linarith) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  rw [abs_of_nonneg ht0] at hbd
  have hle := (abs_sub_le_iff.mp hbd).1
  norm_num [Nat.factorial] at hle
  have hcube : t ^ 3 = t * t ^ 2 := by ring
  rw [hcube] at hle
  nlinarith [sq_nonneg t]

private lemma exp_seven_fiftieths_le : Real.exp (7 / 50 : ℝ) ≤ 11503 / 10000 := by
  have hbd := Real.exp_bound (x := (7 / 50 : ℝ)) (n := 4)
    (by norm_num) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  have hle := (abs_sub_le_iff.mp hbd).1
  norm_num [Nat.factorial] at hle
  linarith

private lemma two_rpow_neg_alpha_ge {α : ℝ} (hα : α ≤ 585 / 1000) :
    (6666 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-α) := by
  have hmono : (2 : ℝ) ^ (-(585 / 1000 : ℝ)) ≤ (2 : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine le_trans ?_ hmono
  have hN : 6666 ^ 200 * 2 ^ 117 ≤ 10000 ^ 200 := by decide +kernel
  have hR : (6666 : ℝ) ^ 200 * (2 : ℝ) ^ 117 ≤ (10000 : ℝ) ^ 200 := by exact_mod_cast hN
  have hpow : ((6666 / 10000 : ℝ)) ^ (200 : ℕ) ≤ ((2 : ℝ) ^ (-(585 / 1000 : ℝ))) ^ (200 : ℕ) := by
    have hrhs : ((2 : ℝ) ^ (-(585 / 1000 : ℝ))) ^ (200 : ℕ) = 1 / (2 : ℝ) ^ 117 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(585 / 1000 : ℝ) * ((200 : ℕ) : ℝ) = -((117 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div]
    rw [hrhs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hR]
  exact le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) (by positivity) hpow

/-- **One-Step Lyapunov Supermartingale Inequality (`lyapunov_step_ineq`):**
For EVERY `(K, S)` in the Collatz corridor `1 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K`,
with `p = K / S`, `q = (S - K) / S`, `α = (S - K) / K`, and EVERY `x ≥ 0`:
`p * exp((7/50) * 2^{-x}) * Φ(x + α) + q * Φ(x - 1) ≤ Φ(x)`. -/
theorem lyapunov_step_ineq {S K : ℕ} (hK : 1 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    {x : ℝ} (hx : 0 ≤ x) :
    ((K : ℝ) / (S : ℝ)) * Real.exp ((7 / 50 : ℝ) * (2 : ℝ) ^ (-x)) *
      lyapunovPhi (x + ((S : ℝ) - (K : ℝ)) / (K : ℝ)) +
    (((S : ℝ) - (K : ℝ)) / (S : ℝ)) * lyapunovPhi (x - 1) ≤
      lyapunovPhi x := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hloR : 1584 * (K : ℝ) ≤ 1000 * (S : ℝ) := by exact_mod_cast hlo
  have hhiR : 1000 * (S : ℝ) ≤ 1585 * (K : ℝ) := by exact_mod_cast hhi
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set q : ℝ := ((S : ℝ) - (K : ℝ)) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hpq : p + q = 1 := by
    dsimp only [p, q]; field_simp [ne_of_gt hSR]; ring
  have hp_lo : (1000 / 1585 : ℝ) ≤ p := by
    dsimp only [p]; rw [div_le_div_iff₀ (by norm_num) hSR]; linarith only [hhiR]
  have hp_hi : p ≤ (1000 / 1584 : ℝ) := by
    dsimp only [p]; rw [div_le_div_iff₀ hSR (by norm_num)]; linarith only [hloR]
  have hα_lo : (584 / 1000 : ℝ) ≤ α := by
    dsimp only [α]; rw [div_le_div_iff₀ (by norm_num) hKR]; linarith only [hloR]
  have hα_hi : α ≤ (585 / 1000 : ℝ) := by
    dsimp only [α]; rw [div_le_div_iff₀ hKR (by norm_num)]; linarith only [hhiR]
  have hα_nn : 0 ≤ α := by linarith only [hα_lo]
  set u : ℝ := (2 : ℝ) ^ (-x)
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu_le1 : u ≤ 1 := by
    have : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa [u] using this
  have hr_ge : (6666 / 10000 : ℝ) ≤ r := two_rpow_neg_alpha_ge hα_hi
  have hr_le1 : r ≤ 1 := by
    have : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa [r] using this
  have h4_eq : ∀ y : ℝ, (4 : ℝ) ^ (-y) = ((2 : ℝ) ^ (-y)) ^ 2 := fun y => by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  have hphi_x : lyapunovPhi x = 1 - (57 / 100 : ℝ) * u + (1 / 25 : ℝ) * u ^ 2 := by
    unfold lyapunovPhi; simp only [hx, ↓reduceIte, h4_eq]; rfl
  have hphi_xa : lyapunovPhi (x + α) =
      1 - (57 / 100 : ℝ) * (r * u) + (1 / 25 : ℝ) * (r * u) ^ 2 := by
    unfold lyapunovPhi
    have hxa : 0 ≤ x + α := by linarith only [hx, hα_nn]
    simp only [hxa, ↓reduceIte, h4_eq]
    have h2add : (2 : ℝ) ^ (-(x + α)) = r * u := by
      rw [show -(x + α) = -α + -x by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [h2add]
  -- Monotonicity of `1 - (57/100)*z + (1/25)*z^2` in `z ∈ [0, 1]`: decreasing!
  have hphi_xa_le : lyapunovPhi (x + α) ≤
      1 - (57 / 100 : ℝ) * ((6666 / 10000 : ℝ) * u) + (1 / 25 : ℝ) * ((6666 / 10000 : ℝ) * u) ^ 2 := by
    rw [hphi_xa]
    have hdiff :
        (1 - (57 / 100 : ℝ) * ((6666 / 10000 : ℝ) * u) + (1 / 25 : ℝ) * ((6666 / 10000 : ℝ) * u) ^ 2) -
        (1 - (57 / 100 : ℝ) * (r * u) + (1 / 25 : ℝ) * (r * u) ^ 2) =
        (r - 6666 / 10000) * u * (57 / 100 - (1 / 25) * (r + 6666 / 10000) * u) := by ring
    have hfac1 : 0 ≤ r - 6666 / 10000 := by linarith only [hr_ge]
    have hfac2 : 0 ≤ 57 / 100 - (1 / 25 : ℝ) * (r + 6666 / 10000) * u := by nlinarith
    have hmul : 0 ≤ (r - 6666 / 10000) * u * (57 / 100 - (1 / 25) * (r + 6666 / 10000) * u) :=
      mul_nonneg (mul_nonneg hfac1 (le_of_lt hu_pos)) hfac2
    linarith only [hdiff, hmul]
  have hphi_xa_nn : 0 ≤ lyapunovPhi (x + α) := lyapunovPhi_nonneg _
  by_cases hx1 : 1 ≤ x
  · -- Branch 1: `x ≥ 1`, so `u = 2^{-x} ≤ 1/2` and `lyapunovPhi (x - 1)` is active.
    have hu_half : u ≤ 1 / 2 := by
      have hle : u ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]; norm_num
      exact le_trans hle (le_of_eq h2m1)
    have hphi_xm1 : lyapunovPhi (x - 1) =
        1 - (57 / 100 : ℝ) * (2 * u) + (1 / 25 : ℝ) * (2 * u) ^ 2 := by
      unfold lyapunovPhi
      have hx1' : 0 ≤ x - 1 := by linarith only [hx1]
      simp only [hx1', ↓reduceIte, h4_eq]
      have h2sub : (2 : ℝ) ^ (-(x - 1)) = 2 * u := by
        rw [show -(x - 1) = 1 + -x by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_one]
      rw [h2sub]
    have hexp_le : Real.exp ((7 / 50 : ℝ) * u) ≤
        1 + (7 / 50 : ℝ) * u + (53 / 100 : ℝ) * ((7 / 50 : ℝ) * u) ^ 2 :=
      exp_le_quad_on_small (by positivity) (by linarith only [hu_half])
    set r0 : ℝ := 6666 / 10000
    set c1 : ℝ := 7 / 50
    set c2 : ℝ := (53 / 100 : ℝ) * (7 / 50 : ℝ) ^ 2
    have hstep1 : p * Real.exp ((7 / 50 : ℝ) * u) * lyapunovPhi (x + α) ≤
        p * (1 + c1 * u + c2 * u ^ 2) * (1 - (57 / 100 : ℝ) * (r0 * u) + (1 / 25 : ℝ) * (r0 * u) ^ 2) := by
      have hp_nn : 0 ≤ p := by linarith only [hp_lo]
      have he_nn : 0 ≤ 1 + c1 * u + c2 * u ^ 2 := by positivity
      have h1 : p * Real.exp ((7 / 50 : ℝ) * u) * lyapunovPhi (x + α) ≤
          p * (1 + c1 * u + c2 * u ^ 2) * lyapunovPhi (x + α) := by
        have := mul_le_mul_of_nonneg_left hexp_le hp_nn
        have hsq : (53 / 100 : ℝ) * ((7 / 50 : ℝ) * u) ^ 2 = c2 * u ^ 2 := by dsimp only [c2]; ring
        rw [hsq] at this
        exact mul_le_mul_of_nonneg_right this hphi_xa_nn
      exact le_trans h1 (mul_le_mul_of_nonneg_left hphi_xa_le (mul_nonneg hp_nn he_nn))
    -- Now reduce to polynomial positivity on `u ∈ (0, 1/2]` and `p ∈ [1000/1585, 1000/1584]`!
    rw [hphi_x, hphi_xm1]
    have hq_eq : q = 1 - p := by linarith only [hpq]
    suffices hpoly :
        p * (1 + c1 * u + c2 * u ^ 2) * (1 - (57 / 100 : ℝ) * (r0 * u) + (1 / 25 : ℝ) * (r0 * u) ^ 2) +
        (1 - p) * (1 - (57 / 100 : ℝ) * (2 * u) + (1 / 25 : ℝ) * (2 * u) ^ 2) ≤
        1 - (57 / 100 : ℝ) * u + (1 / 25 : ℝ) * u ^ 2 by
      rw [← hq_eq] at hpoly
      linarith only [hstep1, hpoly]
    set a0 : ℝ := -(p * (c1 - (57 / 100 : ℝ) * r0) - 2 * (1 - p) * (57 / 100 : ℝ) + (57 / 100 : ℝ))
    set a1 : ℝ := -(p * (c2 - c1 * (57 / 100 : ℝ) * r0 + (1 / 25 : ℝ) * r0 ^ 2) +
        4 * (1 - p) * (1 / 25 : ℝ) - (1 / 25 : ℝ))
    set a2 : ℝ := -(p * (c1 * (1 / 25 : ℝ) * r0 ^ 2 - c2 * (57 / 100 : ℝ) * r0))
    set a3 : ℝ := -(p * c2 * (1 / 25 : ℝ) * r0 ^ 2)
    have hfac :
        (1 - (57 / 100 : ℝ) * u + (1 / 25 : ℝ) * u ^ 2) -
        (p * (1 + c1 * u + c2 * u ^ 2) * (1 - (57 / 100 : ℝ) * (r0 * u) + (1 / 25 : ℝ) * (r0 * u) ^ 2) +
         (1 - p) * (1 - (57 / 100 : ℝ) * (2 * u) + (1 / 25 : ℝ) * (2 * u) ^ 2)) =
        u * (a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3) := by
      dsimp only [a0, a1, a2, a3]; ring
    have ha1_neg : a1 ≤ 0 := by
      have ha1_eq : a1 = -(3 / 25 : ℝ) + p * ((4 : ℝ) / 25 - (c2 - c1 * (57 / 100 : ℝ) * r0 + (1 / 25 : ℝ) * r0 ^ 2)) := by
        dsimp only [a1]; ring
      have hk : ((4 : ℝ) / 25 - (c2 - c1 * (57 / 100 : ℝ) * r0 + (1 / 25 : ℝ) * r0 ^ 2)) ≤ 186 / 1000 := by
        dsimp only [c1, c2, r0]; norm_num
      have hmul : p * ((4 : ℝ) / 25 - (c2 - c1 * (57 / 100 : ℝ) * r0 + (1 / 25 : ℝ) * r0 ^ 2)) ≤
          (1000 / 1584 : ℝ) * (186 / 1000 : ℝ) := by
        have hp_nn : 0 ≤ p := by linarith only [hp_lo]
        exact le_trans (mul_le_mul_of_nonneg_left hk hp_nn) (mul_le_mul_of_nonneg_right hp_hi (by norm_num))
      linarith only [ha1_eq, hmul]
    have ha2_nn : 0 ≤ a2 := by
      have hk : (0 : ℝ) ≤ -(c1 * (1 / 25 : ℝ) * r0 ^ 2 - c2 * (57 / 100 : ℝ) * r0) := by
        dsimp only [c1, c2, r0]; norm_num
      have ha2_eq : a2 = p * (-(c1 * (1 / 25 : ℝ) * r0 ^ 2 - c2 * (57 / 100 : ℝ) * r0)) := by
        dsimp only [a2]; ring
      rw [ha2_eq]; exact mul_nonneg (by linarith only [hp_lo]) hk
    have ha3_neg : a3 ≤ 0 := by
      have hk : (0 : ℝ) ≤ c2 * (1 / 25 : ℝ) * r0 ^ 2 := by dsimp only [c2, r0]; positivity
      have ha3_eq : a3 = -(p * (c2 * (1 / 25 : ℝ) * r0 ^ 2)) := by dsimp only [a3]; ring
      rw [ha3_eq]; exact neg_nonpos.mpr (mul_nonneg (by linarith only [hp_lo]) hk)
    have hsum_pos : 0 ≤ a0 + a1 * (1 / 2 : ℝ) + a3 * (1 / 8 : ℝ) := by
      have hKp_num :
          ((7 / 50 : ℝ) - (57 / 100 : ℝ) * (6666 / 10000 : ℝ)) + 2 * (57 / 100 : ℝ) +
          (1 / 2 : ℝ) * ((53 / 100 : ℝ) * (7 / 50 : ℝ) ^ 2 -
            (7 / 50 : ℝ) * (57 / 100 : ℝ) * (6666 / 10000 : ℝ) +
            (1 / 25 : ℝ) * (6666 / 10000 : ℝ) ^ 2 - 4 * (1 / 25 : ℝ)) +
          (1 / 8 : ℝ) * ((53 / 100 : ℝ) * (7 / 50 : ℝ) ^ 2 * (1 / 25 : ℝ) * (6666 / 10000 : ℝ) ^ 2) ≤
          8076 / 10000 := by norm_num
      have heq : a0 + a1 * (1 / 2 : ℝ) + a3 * (1 / 8 : ℝ) =
          (51 / 100 : ℝ) - p *
            (((7 / 50 : ℝ) - (57 / 100 : ℝ) * (6666 / 10000 : ℝ)) + 2 * (57 / 100 : ℝ) +
            (1 / 2 : ℝ) * ((53 / 100 : ℝ) * (7 / 50 : ℝ) ^ 2 -
              (7 / 50 : ℝ) * (57 / 100 : ℝ) * (6666 / 10000 : ℝ) +
              (1 / 25 : ℝ) * (6666 / 10000 : ℝ) ^ 2 - 4 * (1 / 25 : ℝ)) +
            (1 / 8 : ℝ) * ((53 / 100 : ℝ) * (7 / 50 : ℝ) ^ 2 * (1 / 25 : ℝ) * (6666 / 10000 : ℝ) ^ 2)) := by
        dsimp only [a0, a1, a3, c1, c2, r0]; ring
      have hp_nn : 0 ≤ p := by linarith only [hp_lo]
      have hmul := le_trans (mul_le_mul_of_nonneg_left hKp_num hp_nn)
        (mul_le_mul_of_nonneg_right hp_hi (by norm_num : (0 : ℝ) ≤ 8076 / 10000))
      have hfin : (1000 / 1584 : ℝ) * (8076 / 10000 : ℝ) ≤ 51 / 100 := by norm_num
      linarith only [heq, hmul, hfin]
    have hcubic_nn : 0 ≤ a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 := by
      have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
      have hu3_le : u ^ 3 ≤ 1 / 8 := by
        have h := pow_le_pow_left₀ (le_of_lt hu_pos) hu_half 3
        norm_num at h
        exact h
      have h1 : a1 * (1 / 2 : ℝ) ≤ a1 * u := by nlinarith only [ha1_neg, hu_half]
      have h2 : 0 ≤ a2 * u ^ 2 := mul_nonneg ha2_nn hu2_nn
      have h3 : a3 * (1 / 8 : ℝ) ≤ a3 * u ^ 3 := by nlinarith only [ha3_neg, hu3_le]
      linarith only [h1, h2, h3, hsum_pos]
    have hmul : 0 ≤ u * (a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3) :=
      mul_nonneg (le_of_lt hu_pos) hcubic_nn
    linarith only [hfac, hmul]
  · -- Branch 2: `0 ≤ x < 1`, so `x - 1 < 0` and `lyapunovPhi (x - 1) = 0`.
    have hphi_xm1 : lyapunovPhi (x - 1) = 0 := by
      unfold lyapunovPhi; simp only [show ¬ (0 ≤ x - 1) by linarith only [hx1], ↓reduceIte]
    rw [hphi_xm1, mul_zero, add_zero, hphi_x]
    have hexp_le : Real.exp ((7 / 50 : ℝ) * u) ≤ 11503 / 10000 :=
      le_trans (Real.exp_le_exp.mpr (by nlinarith)) exp_seven_fiftieths_le
    set r0 : ℝ := 6666 / 10000
    set e0 : ℝ := 11503 / 10000
    have hp_nn : 0 ≤ p := by linarith only [hp_lo]
    have hstep1 : p * Real.exp ((7 / 50 : ℝ) * u) * lyapunovPhi (x + α) ≤
        p * e0 * (1 - (57 / 100 : ℝ) * (r0 * u) + (1 / 25 : ℝ) * (r0 * u) ^ 2) := by
      have h1 : p * Real.exp ((7 / 50 : ℝ) * u) * lyapunovPhi (x + α) ≤
          p * e0 * lyapunovPhi (x + α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hp_nn) hphi_xa_nn
      exact le_trans h1 (mul_le_mul_of_nonneg_left hphi_xa_le (by positivity))
    set q0 : ℝ := 1 - p * e0
    set q1 : ℝ := -(57 / 100 : ℝ) + p * e0 * (57 / 100 : ℝ) * r0
    set q2 : ℝ := (1 / 25 : ℝ) - p * e0 * (1 / 25 : ℝ) * r0 ^ 2
    have hfac :
        (1 - (57 / 100 : ℝ) * u + (1 / 25 : ℝ) * u ^ 2) -
        p * e0 * (1 - (57 / 100 : ℝ) * (r0 * u) + (1 / 25 : ℝ) * (r0 * u) ^ 2) =
        (q0 + q1 + q2) + (1 - u) * (-q1 - q2 * (1 + u)) := by
      dsimp only [q0, q1, q2]; ring
    have hq_end : 0 ≤ q0 + q1 + q2 := by
      set C_e : ℝ := e0 * (1 - (57 / 100 : ℝ) * r0 + (1 / 25 : ℝ) * r0 ^ 2)
      have heq : q0 + q1 + q2 = (47 / 100 : ℝ) - p * C_e := by dsimp only [q0, q1, q2, C_e]; ring
      have hCe : C_e ≤ 734 / 1000 := by dsimp only [C_e, e0, r0]; norm_num
      have hmul : p * C_e ≤ (1000 / 1584 : ℝ) * (734 / 1000 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hCe hp_nn) (mul_le_mul_of_nonneg_right hp_hi (by norm_num))
      linarith only [heq, hmul]
    have hq2_nn : 0 ≤ q2 := by
      have hk : e0 * (1 / 25 : ℝ) * r0 ^ 2 ≤ 3 / 100 := by dsimp only [e0, r0]; norm_num
      have heq : q2 = (1 / 25 : ℝ) - p * (e0 * (1 / 25 : ℝ) * r0 ^ 2) := by dsimp only [q2]; ring
      have hmul : p * (e0 * (1 / 25 : ℝ) * r0 ^ 2) ≤ (1000 / 1584 : ℝ) * (3 / 100 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hk hp_nn) (mul_le_mul_of_nonneg_right hp_hi (by norm_num))
      linarith only [heq, hmul]
    have hslope : 0 ≤ -q1 - q2 * (1 + u) := by
      have h2q : 0 ≤ -q1 - 2 * q2 := by
        set C_s : ℝ := e0 * (57 / 100 : ℝ) * r0 - 2 * e0 * (1 / 25 : ℝ) * r0 ^ 2
        have heq : -q1 - 2 * q2 = (49 / 100 : ℝ) - p * C_s := by dsimp only [q1, q2, C_s]; ring
        have hCs : C_s ≤ 4 / 10 := by dsimp only [C_s, e0, r0]; norm_num
        have hmul : p * C_s ≤ (1000 / 1584 : ℝ) * (4 / 10 : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hCs hp_nn) (mul_le_mul_of_nonneg_right hp_hi (by norm_num))
        linarith only [heq, hmul]
      nlinarith
    have h1mu : 0 ≤ 1 - u := by linarith only [hu_le1]
    have hmul : 0 ≤ (1 - u) * (-q1 - q2 * (1 + u)) := mul_nonneg h1mu hslope
    linarith only [hstep1, hfac, hq_end, hmul]

/-- Prefix discrepancy `t * K - onesBefore v t * S` for a prefix `v : Fin m → Bool` of arbitrary
length `m` (definitionally equal to `binDisc S K v t` when `m = S`). -/
private def prefDisc {m : ℕ} (S K : ℕ) (v : Fin m → Bool) (t : ℕ) : ℤ :=
  (t : ℤ) * (K : ℤ) - (onesBefore v t : ℤ) * (S : ℤ)

/-- Recursive weighted Lyapunov supermartingale sum over all `2^m` binary prefixes `v : Fin m → Bool`
of length `m`:
`∑_{v : Fin m → Bool} p^{ones(v)} q^{m - ones(v)} · 1_{alive(v)} · Φ(X_m(v)) · exp((7/50) · E_m(v))`. -/
private noncomputable def lyapPrefixSum (S K : ℕ) : ℕ → ℝ
  | 0 => lyapunovPhi 0
  | m + 1 =>
    ∑ v : Fin (m + 1) → Bool,
      if ∀ t : Fin (m + 2), prefDisc S K v t.1 ≤ 0 then
        ((K : ℝ) / (S : ℝ)) ^ (onesCount v) *
        (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (m + 1 - onesCount v) *
        lyapunovPhi (-((prefDisc S K v (m + 1) : ℝ) / (K : ℝ))) *
        Real.exp ((7 / 50 : ℝ) *
          ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => v t = true),
            (2 : ℝ) ^ ((prefDisc S K v t.1 : ℝ) / (K : ℝ)))
      else 0

/-- Helper: `prefDisc` on a prefix `v : Fin m → Bool` extended by one bit `bit : Bool` at position `m`. -/
private def snocBit {m : ℕ} (v : Fin m → Bool) (bit : Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.1 < m then v ⟨i.1, h⟩ else bit

private lemma onesBefore_snocBit_le {m : ℕ} (v : Fin m → Bool) (bit : Bool) {t : ℕ} (ht : t ≤ m) :
    onesBefore (snocBit v bit) t = onesBefore v t := by
  unfold onesBefore
  refine Finset.card_bij (fun i hi => ⟨i.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlt : i.1 < m := lt_of_lt_of_le hi.1 ht
    have hbit : snocBit v bit i = v ⟨i.1, hlt⟩ := by simp [snocBit, hlt]
    rw [hbit] at hi
    exact ⟨hi.1, hi.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, ?_⟩
    simp [snocBit, j.2, hj.2]

private lemma onesCount_snocBit {m : ℕ} (v : Fin m → Bool) (bit : Bool) :
    onesCount (snocBit v bit) = onesCount v + (if bit = true then 1 else 0) := by
  have h1 := onesBefore_eq_onesCount (snocBit v bit) (le_refl (m + 1))
  rw [onesBefore_succ (snocBit v bit) (Nat.lt_succ_self m),
      onesBefore_snocBit_le v bit (le_refl m),
      onesBefore_eq_onesCount v (le_refl m)] at h1
  have hlast : snocBit v bit ⟨m, Nat.lt_succ_self m⟩ = bit := by simp [snocBit]
  rw [hlast] at h1
  exact h1.symm

private lemma prefDisc_snocBit_le {S K m : ℕ} (v : Fin m → Bool) (bit : Bool) {t : ℕ} (ht : t ≤ m) :
    prefDisc S K (snocBit v bit) t = prefDisc S K v t := by
  unfold prefDisc
  rw [onesBefore_snocBit_le v bit ht]

private lemma prefDisc_snocBit_last {S K m : ℕ} (v : Fin m → Bool) (bit : Bool) :
    prefDisc S K (snocBit v bit) (m + 1) =
      prefDisc S K v m + (K : ℤ) - (if bit = true then (S : ℤ) else 0) := by
  unfold prefDisc
  rw [onesBefore_succ (snocBit v bit) (Nat.lt_succ_self m),
      onesBefore_snocBit_le v bit (le_refl m)]
  have hlast : snocBit v bit ⟨m, Nat.lt_succ_self m⟩ = bit := by simp [snocBit]
  rw [hlast]
  cases bit <;> simp <;> ring

private lemma potSum_snocBit {S K m : ℕ} (v : Fin m → Bool) (bit : Bool) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => snocBit v bit t = true),
      (2 : ℝ) ^ ((prefDisc S K (snocBit v bit) t.1 : ℝ) / (K : ℝ))) =
    (∑ t ∈ Finset.univ.filter (fun t : Fin m => v t = true),
      (2 : ℝ) ^ ((prefDisc S K v t.1 : ℝ) / (K : ℝ))) +
    (if bit = true then (2 : ℝ) ^ ((prefDisc S K v m : ℝ) / (K : ℝ)) else 0) := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < m ∧ snocBit v bit t = true))
      (Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit v bit t = true)) := by
    rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
  have hunion :
      Finset.univ.filter (fun t : Fin (m + 1) => snocBit v bit t = true) =
      Finset.univ.filter (fun t : Fin (m + 1) => t.1 < m ∧ snocBit v bit t = true) ∪
      Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit v bit t = true) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    have ht := t.2
    constructor
    · intro hb
      by_cases hlt : t.1 < m
      · exact Or.inl ⟨hlt, hb⟩
      · exact Or.inr ⟨by omega, hb⟩
    · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun t ht => ⟨t.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht.1⟩) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hbit : snocBit v bit t = v ⟨t.1, ht.1⟩ := by simp [snocBit, ht.1]
      rw [← hbit]; exact ht.2
    · intro t₁ _ t₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j.2, by simp [snocBit, j.2, hj]⟩
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [prefDisc_snocBit_le v bit (le_of_lt ht.1)]
  · cases bit with
    | false =>
      have hemp : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit v false t = true) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨heq, htrue⟩
        have hfin : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
        rw [hfin] at htrue
        simp [snocBit] at htrue
      rw [hemp, Finset.sum_empty]; simp
    | true =>
      have hsing : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit v true t = true) =
          {⟨m, Nat.lt_succ_self m⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨heq, _⟩; exact Fin.ext heq
        · rintro rfl; exact ⟨rfl, by simp [snocBit]⟩
      rw [hsing, Finset.sum_singleton, prefDisc_snocBit_le v true (le_refl m)]
      simp

private lemma lyapPrefixSum_step {S K : ℕ} (hK : 1 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) (m : ℕ) :
    lyapPrefixSum S K (m + 1) ≤ lyapPrefixSum S K m := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set q : ℝ := ((S : ℝ) - (K : ℝ)) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun x => snocBit x.1 x.2
      invFun := fun w => (fun i => w ⟨i.1, Nat.lt_succ_of_lt i.2⟩, w ⟨m, Nat.lt_succ_self m⟩)
      left_inv := fun ⟨v, bit⟩ => by
        refine Prod.ext ?_ ?_
        · funext i; simp [snocBit, i.2]
        · simp [snocBit]
      right_inv := fun w => by
        funext i
        dsimp only [snocBit]
        split_ifs with h
        · rfl
        · have hi : i.1 < m + 1 := i.2
          have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] }
  let term : (Fin (m + 1) → Bool) → ℝ := fun w =>
    if ∀ t : Fin (m + 2), prefDisc S K w t.1 ≤ 0 then
      p ^ (onesCount w) * q ^ (m + 1 - onesCount w) *
      lyapunovPhi (-((prefDisc S K w (m + 1) : ℝ) / (K : ℝ))) *
      Real.exp ((7 / 50 : ℝ) *
        ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => w t = true),
          (2 : ℝ) ^ ((prefDisc S K w t.1 : ℝ) / (K : ℝ)))
    else 0
  have hsum_split : lyapPrefixSum S K (m + 1) =
      ∑ v : Fin m → Bool, (term (snocBit v true) + term (snocBit v false)) := by
    change ∑ w : Fin (m + 1) → Bool, term w = _
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [e]
  rw [hsum_split]
  have hpair : ∀ v : Fin m → Bool,
      term (snocBit v true) + term (snocBit v false) ≤
      if ∀ t : Fin (m + 1), prefDisc S K v t.1 ≤ 0 then
        p ^ (onesCount v) * q ^ (m - onesCount v) *
        lyapunovPhi (-((prefDisc S K v m : ℝ) / (K : ℝ))) *
        Real.exp ((7 / 50 : ℝ) *
          ∑ t ∈ Finset.univ.filter (fun t : Fin m => v t = true),
            (2 : ℝ) ^ ((prefDisc S K v t.1 : ℝ) / (K : ℝ)))
      else 0 := by
    intro v
    have hones_le : onesCount v ≤ m := by
      have := onesBefore_eq_onesCount v (le_refl m)
      have hle : onesBefore v m ≤ m := by
        unfold onesBefore
        calc (Finset.univ.filter (fun i : Fin m => i.1 < m ∧ v i = true)).card
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      omega
    by_cases halive : ∀ t : Fin (m + 1), prefDisc S K v t.1 ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd halive h)]
      set x : ℝ := -((prefDisc S K v m : ℝ) / (K : ℝ))
      have hx_nn : 0 ≤ x := by
        have hvm : prefDisc S K v m ≤ 0 := halive ⟨m, Nat.lt_succ_self m⟩
        have hvmR : (prefDisc S K v m : ℝ) ≤ 0 := by exact_mod_cast hvm
        dsimp only [x]
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hvmR (le_of_lt hKR))
      set W : ℝ := p ^ (onesCount v) * q ^ (m - onesCount v) *
        Real.exp ((7 / 50 : ℝ) *
          ∑ t ∈ Finset.univ.filter (fun t : Fin m => v t = true),
            (2 : ℝ) ^ ((prefDisc S K v t.1 : ℝ) / (K : ℝ)))
      have hq_nn : 0 ≤ q := by
        have hKSR : (K : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show K ≤ S by omega)
        exact div_nonneg (by linarith only [hKSR]) (le_of_lt hSR)
      have hW_nn : 0 ≤ W := by
        have hp_nn : 0 ≤ p := by positivity
        dsimp only [W]; positivity
      have htrue_le : term (snocBit v true) ≤
          W * (p * Real.exp ((7 / 50 : ℝ) * (2 : ℝ) ^ (-x)) * lyapunovPhi (x + α)) := by
        dsimp only [term]
        split_ifs with hcond
        · rw [onesCount_snocBit, potSum_snocBit, prefDisc_snocBit_last]
          simp only [↓reduceIte]
          have hsub : m + 1 - (onesCount v + 1) = m - onesCount v := by omega
          rw [hsub, pow_succ, mul_add, Real.exp_add]
          have hx_eq : -(((prefDisc S K v m + (K : ℤ) - (S : ℤ) : ℤ) : ℝ) / (K : ℝ)) = x + α := by
            dsimp only [x, α]; push_cast; field_simp [ne_of_gt hKR]; ring
          have hmx : (prefDisc S K v m : ℝ) / (K : ℝ) = -x := by dsimp only [x]; ring
          rw [hx_eq, hmx]
          exact le_of_eq (by dsimp only [W]; ring)
        · have hp_nn : 0 ≤ p := by positivity
          exact mul_nonneg hW_nn (mul_nonneg (mul_nonneg hp_nn (le_of_lt (Real.exp_pos _)))
            (lyapunovPhi_nonneg _))
      have hfalse_le : term (snocBit v false) ≤ W * (q * lyapunovPhi (x - 1)) := by
        dsimp only [term]
        split_ifs with hcond
        · rw [onesCount_snocBit, potSum_snocBit, prefDisc_snocBit_last]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero]
          have hsub : m + 1 - onesCount v = (m - onesCount v) + 1 := by omega
          rw [hsub, pow_succ]
          have hx_eq : -(((prefDisc S K v m + (K : ℤ) : ℤ) : ℝ) / (K : ℝ)) = x - 1 := by
            dsimp only [x]; push_cast; field_simp [ne_of_gt hKR]; ring
          rw [hx_eq]
          exact le_of_eq (by dsimp only [W]; ring)
        · exact mul_nonneg hW_nn (mul_nonneg hq_nn (lyapunovPhi_nonneg _))
      have hstep := lyapunov_step_ineq hK hlo hhi hx_nn
      calc term (snocBit v true) + term (snocBit v false)
          ≤ W * (p * Real.exp ((7 / 50 : ℝ) * (2 : ℝ) ^ (-x)) * lyapunovPhi (x + α) +
              q * lyapunovPhi (x - 1)) := by linarith only [htrue_le, hfalse_le]
        _ ≤ W * lyapunovPhi x := mul_le_mul_of_nonneg_left hstep hW_nn
        _ = p ^ (onesCount v) * q ^ (m - onesCount v) * lyapunovPhi x *
              Real.exp ((7 / 50 : ℝ) *
                ∑ t ∈ Finset.univ.filter (fun t : Fin m => v t = true),
                  (2 : ℝ) ^ ((prefDisc S K v t.1 : ℝ) / (K : ℝ))) := by
            dsimp only [W]; ring
    · simp only [halive, ↓reduceIte]
      have hdead : ∀ bit : Bool, ¬ (∀ t : Fin (m + 2), prefDisc S K (snocBit v bit) t.1 ≤ 0) := by
        intro bit hAll
        apply halive
        intro t
        have h := hAll ⟨t.1, Nat.lt_succ_of_lt t.2⟩
        rwa [prefDisc_snocBit_le v bit (Nat.lt_succ_iff.mp t.2)] at h
      simp only [term, hdead true, hdead false, ↓reduceIte, add_zero, le_refl]
  cases m with
  | zero =>
    have h0 : ∑ v : Fin 0 → Bool,
        (if ∀ t : Fin 1, prefDisc S K v t.1 ≤ 0 then
          p ^ (onesCount v) * q ^ (0 - onesCount v) *
          lyapunovPhi (-((prefDisc S K v 0 : ℝ) / (K : ℝ))) *
          Real.exp ((7 / 50 : ℝ) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin 0 => v t = true),
              (2 : ℝ) ^ ((prefDisc S K v t.1 : ℝ) / (K : ℝ)))
        else 0) = lyapPrefixSum S K 0 := by
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
      have hall0 : ∀ t : Fin 1, prefDisc S K Fin.elim0 t.1 ≤ 0 := by
        intro t; have : t.1 = 0 := by omega
        rw [this]; unfold prefDisc; rw [onesBefore_zero]; simp
      have hones0 : onesCount (Fin.elim0 : Fin 0 → Bool) = 0 := by
        unfold onesCount; simp
      have hdisc0 : prefDisc S K (Fin.elim0 : Fin 0 → Bool) 0 = 0 := by
        unfold prefDisc; rw [onesBefore_zero]; simp
      simp only [hall0, hones0, hdisc0]
      simp [lyapPrefixSum]
    rw [← h0]
    exact Finset.sum_le_sum fun v _ => hpair v
  | succ m' =>
    exact Finset.sum_le_sum fun v _ => hpair v

/-- **Pure-`Finset` Lyapunov Exponential Supermartingale Master Theorem (`raneyNonpos_exp_moment_le`):**
For EVERY `1 ≤ K` and `1584 * K ≤ 1000 * S ≤ 1585 * K` (ZERO coprimality, ZERO measure theory,
ZERO Stirling!):
`(K / S)^K * ((S - K) / S)^{S - K} * ∑ w ∈ RaneyNonpos S K, exp((7/50) * excursionPot S K w) ≤ 1`. -/
theorem raneyNonpos_exp_moment_le {S K : ℕ} (hK : 1 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) :
    ((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K) *
      ∑ w ∈ RaneyNonpos S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K w) ≤ 1 := by
  have hS : 0 < S := by omega
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hmono : ∀ m : ℕ, lyapPrefixSum S K m ≤ lyapPrefixSum S K 0 := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih => exact le_trans (lyapPrefixSum_step hK hlo hhi m) ih
  have hS_le : lyapPrefixSum S K S ≤ lyapunovPhi 0 := hmono S
  -- Express `lyapPrefixSum S K S` (with `S = (S - 1) + 1`) and restrict the sum to `RaneyNonpos S K`:
  obtain ⟨S', hS_eq⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have hrestrict :
      ((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K) *
        lyapunovPhi 0 *
        ∑ w ∈ RaneyNonpos S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K w) ≤
      lyapPrefixSum S K S := by
    subst hS_eq
    unfold lyapPrefixSum
    rw [Finset.mul_sum]
    have hsub : RaneyNonpos (S' + 1) K ⊆ Finset.univ := Finset.subset_univ _
    have hterm_eq : ∀ w ∈ RaneyNonpos (S' + 1) K,
        ((K : ℝ) / ((S' + 1 : ℕ) : ℝ)) ^ K *
          ((((S' + 1 : ℕ) : ℝ) - (K : ℝ)) / ((S' + 1 : ℕ) : ℝ)) ^ (S' + 1 - K) *
          lyapunovPhi 0 * Real.exp ((7 / 50 : ℝ) * excursionPot (S' + 1) K w) =
        if ∀ t : Fin (S' + 1 + 1), prefDisc (S' + 1) K w t.1 ≤ 0 then
          ((K : ℝ) / ((S' + 1 : ℕ) : ℝ)) ^ onesCount w *
            ((((S' + 1 : ℕ) : ℝ) - (K : ℝ)) / ((S' + 1 : ℕ) : ℝ)) ^ (S' + 1 - onesCount w) *
            lyapunovPhi (-((prefDisc (S' + 1) K w (S' + 1) : ℝ) / (K : ℝ))) *
            Real.exp ((7 / 50 : ℝ) *
              ∑ t ∈ Finset.univ.filter (fun t : Fin (S' + 1) => w t = true),
                (2 : ℝ) ^ ((prefDisc (S' + 1) K w t.1 : ℝ) / (K : ℝ)))
        else 0 := by
      intro w hw
      have hw' := mem_raneyNonpos_iff.mp hw
      have hcond : ∀ t : Fin (S' + 1 + 1), prefDisc (S' + 1) K w t.1 ≤ 0 :=
        fun t => hw'.2 t.1 (Nat.lt_succ_iff.mp t.2)
      simp only [hcond]
      have hones : onesCount w = K := ((mem_compBin_iff (by omega)).mp hw'.1).1
      have hdiscS : prefDisc (S' + 1) K w (S' + 1) = 0 := by
        unfold prefDisc; rw [onesBefore_eq_onesCount w (le_refl _), hones]; ring
      have hmax0 : maxBinDisc (S' + 1) K w = 0 :=
        maxBinDisc_eq_zero_of_mem_raneyNonpos (by omega) hw
      have hpot : excursionPot (S' + 1) K w =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (S' + 1) => w t = true),
            (2 : ℝ) ^ ((prefDisc (S' + 1) K w t.1 : ℝ) / (K : ℝ)) := by
        unfold excursionPot
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hmax0]
        congr 1
        simp only [zero_sub, Int.cast_neg, neg_div, neg_neg]
        rfl
      rw [hones, hdiscS, hpot]
      simp
    rw [Finset.sum_congr rfl hterm_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => ?_
    split_ifs
    · have hp_nn : 0 ≤ (K : ℝ) / ((S' + 1 : ℕ) : ℝ) := by positivity
      have hSKZ : (K : ℝ) ≤ ((S' + 1 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ S' + 1 by omega)
      have hq_nn : 0 ≤ (((S' + 1 : ℕ) : ℝ) - (K : ℝ)) / ((S' + 1 : ℕ) : ℝ) :=
        div_nonneg (by linarith only [hSKZ]) (by positivity)
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg hq_nn _))
        (lyapunovPhi_nonneg _)) (le_of_lt (Real.exp_pos _))
    · exact le_refl 0
  have hcomb : ((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K) *
      lyapunovPhi 0 *
      ∑ w ∈ RaneyNonpos S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K w) ≤ lyapunovPhi 0 :=
    le_trans hrestrict hS_le
  have hphi0_pos : (0 : ℝ) < lyapunovPhi 0 := by rw [lyapunovPhi_zero]; norm_num
  have hmul_le : lyapunovPhi 0 *
      (((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K) *
        ∑ w ∈ RaneyNonpos S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K w)) ≤
      lyapunovPhi 0 * 1 := by
    linarith only [hcomb]
  exact le_of_mul_le_mul_left hmul_le hphi0_pos

end LyapunovSupermartingale

/-! ## Section 2: Pure-Algebraic Binomial Mode-Chebyshev Bound (Zero Stirling!) & Exponential Tail -/

section BinomialModeAndExponentialTail

/-- Exact binomial probability `binomProb S K j = Nat.choose S j * (K/S)^j * ((S-K)/S)^{S-j}`. -/
private noncomputable def binomProb (S K j : ℕ) : ℝ :=
  (Nat.choose S j : ℝ) * ((K : ℝ) / (S : ℝ)) ^ j * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - j)

private lemma binomProb_nonneg {S K : ℕ} (hKS : K ≤ S) (j : ℕ) : 0 ≤ binomProb S K j := by
  unfold binomProb
  have hKSR : (K : ℝ) ≤ (S : ℝ) := by exact_mod_cast hKS
  have h1 : 0 ≤ ((S : ℝ) - (K : ℝ)) / (S : ℝ) :=
    div_nonneg (by linarith only [hKSR]) (by positivity)
  positivity

private lemma binomProb_sum_one {S K : ℕ} (hS : 0 < S) :
    ∑ j ∈ Finset.range (S + 1), binomProb S K j = 1 := by
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
  have hadd := add_pow ((K : ℝ) / (S : ℝ)) (((S : ℝ) - (K : ℝ)) / (S : ℝ)) S
  have hpq : (K : ℝ) / (S : ℝ) + ((S : ℝ) - (K : ℝ)) / (S : ℝ) = 1 := by
    field_simp [hSR]; ring
  rw [hpq, one_pow] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomProb; ring

/-- The binomial distribution `Binomial(S, K/S)` attains its exact global maximum at `j = K`. -/
private lemma binomProb_le_mode {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S) {j : ℕ} (hj : j ≤ S) :
    binomProb S K j ≤ binomProb S K K := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSKR : (0 : ℝ) < (S : ℝ) - (K : ℝ) := by
    have hKSR : (K : ℝ) < (S : ℝ) := by exact_mod_cast hKS
    linarith only [hKSR]
  have hinc : ∀ m : ℕ, m < K → binomProb S K m ≤ binomProb S K (m + 1) := by
    intro m hm
    unfold binomProb
    have hSm : S - m = (S - (m + 1)) + 1 := by omega
    rw [hSm, pow_succ, pow_succ]
    have hch : (m + 1) * Nat.choose S (m + 1) = (S - m) * Nat.choose S m := by
      have h1 := Nat.choose_succ_right_eq S m
      linarith only [h1]
    have hchR : ((m : ℝ) + 1) * (Nat.choose S (m + 1) : ℝ) =
        ((S : ℝ) - (m : ℝ)) * (Nat.choose S m : ℝ) := by
      have hsub : ((S - m : ℕ) : ℝ) = (S : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      have hcast : (((m + 1) * Nat.choose S (m + 1) : ℕ) : ℝ) =
          (((S - m) * Nat.choose S m : ℕ) : ℝ) := by exact_mod_cast hch
      push_cast at hcast
      rw [hsub] at hcast; exact hcast
    have hmR : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hm
    have hcmp : ((m : ℝ) + 1) * ((S : ℝ) - (K : ℝ)) ≤ (K : ℝ) * ((S : ℝ) - (m : ℝ)) := by nlinarith
    have hch_mul : (Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ)) ≤
        (Nat.choose S (m + 1) : ℝ) * (K : ℝ) := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : ((m : ℝ) + 1) * ((Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ))) ≤
          ((m : ℝ) + 1) * ((Nat.choose S (m + 1) : ℝ) * (K : ℝ)) := by
        calc ((m : ℝ) + 1) * ((Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ)))
            = (Nat.choose S m : ℝ) * (((m : ℝ) + 1) * ((S : ℝ) - (K : ℝ))) := by ring
          _ ≤ (Nat.choose S m : ℝ) * ((K : ℝ) * ((S : ℝ) - (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hcmp (by positivity)
          _ = (K : ℝ) * (((S : ℝ) - (m : ℝ)) * (Nat.choose S m : ℝ)) := by ring
          _ = (K : ℝ) * (((m : ℝ) + 1) * (Nat.choose S (m + 1) : ℝ)) := by rw [← hchR]
          _ = ((m : ℝ) + 1) * ((Nat.choose S (m + 1) : ℝ) * (K : ℝ)) := by ring
      exact le_of_mul_le_mul_left h1 hm1_pos
    have hfac_nn : 0 ≤ ((K : ℝ) / (S : ℝ)) ^ m * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) / (S : ℝ) := by
      positivity
    have hL : (Nat.choose S m : ℝ) * ((K : ℝ) / (S : ℝ)) ^ m *
        ((((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) * (((S : ℝ) - (K : ℝ)) / (S : ℝ))) =
        ((Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ))) *
          (((K : ℝ) / (S : ℝ)) ^ m * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) / (S : ℝ)) := by ring
    have hR : (Nat.choose S (m + 1) : ℝ) * (((K : ℝ) / (S : ℝ)) ^ m * ((K : ℝ) / (S : ℝ))) *
        (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) =
        ((Nat.choose S (m + 1) : ℝ) * (K : ℝ)) *
          (((K : ℝ) / (S : ℝ)) ^ m * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) / (S : ℝ)) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hch_mul hfac_nn
  have hdec : ∀ m : ℕ, K ≤ m → m < S → binomProb S K (m + 1) ≤ binomProb S K m := by
    intro m hKm hmS
    unfold binomProb
    have hSm : S - m = (S - (m + 1)) + 1 := by omega
    rw [hSm, pow_succ, pow_succ]
    have hch : (m + 1) * Nat.choose S (m + 1) = (S - m) * Nat.choose S m := by
      have h1 := Nat.choose_succ_right_eq S m
      linarith only [h1]
    have hchR : ((m : ℝ) + 1) * (Nat.choose S (m + 1) : ℝ) =
        ((S : ℝ) - (m : ℝ)) * (Nat.choose S m : ℝ) := by
      have hsub : ((S - m : ℕ) : ℝ) = (S : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      have hcast : (((m + 1) * Nat.choose S (m + 1) : ℕ) : ℝ) =
          (((S - m) * Nat.choose S m : ℕ) : ℝ) := by exact_mod_cast hch
      push_cast at hcast
      rw [hsub] at hcast; exact hcast
    have hmR : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hKm
    have hcmp : (K : ℝ) * ((S : ℝ) - (m : ℝ)) ≤ ((m : ℝ) + 1) * ((S : ℝ) - (K : ℝ)) := by nlinarith
    have hch_mul : (Nat.choose S (m + 1) : ℝ) * (K : ℝ) ≤
        (Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ)) := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : ((m : ℝ) + 1) * ((Nat.choose S (m + 1) : ℝ) * (K : ℝ)) ≤
          ((m : ℝ) + 1) * ((Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ))) := by
        calc ((m : ℝ) + 1) * ((Nat.choose S (m + 1) : ℝ) * (K : ℝ))
            = (K : ℝ) * (((m : ℝ) + 1) * (Nat.choose S (m + 1) : ℝ)) := by ring
          _ = (K : ℝ) * (((S : ℝ) - (m : ℝ)) * (Nat.choose S m : ℝ)) := by rw [hchR]
          _ = (Nat.choose S m : ℝ) * ((K : ℝ) * ((S : ℝ) - (m : ℝ))) := by ring
          _ ≤ (Nat.choose S m : ℝ) * (((m : ℝ) + 1) * ((S : ℝ) - (K : ℝ))) :=
              mul_le_mul_of_nonneg_left hcmp (by positivity)
          _ = ((m : ℝ) + 1) * ((Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ))) := by ring
      exact le_of_mul_le_mul_left h1 hm1_pos
    have hfac_nn : 0 ≤ ((K : ℝ) / (S : ℝ)) ^ m * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) / (S : ℝ) := by
      positivity
    have hL : (Nat.choose S (m + 1) : ℝ) * (((K : ℝ) / (S : ℝ)) ^ m * ((K : ℝ) / (S : ℝ))) *
        (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) =
        ((Nat.choose S (m + 1) : ℝ) * (K : ℝ)) *
          (((K : ℝ) / (S : ℝ)) ^ m * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) / (S : ℝ)) := by ring
    have hR : (Nat.choose S m : ℝ) * ((K : ℝ) / (S : ℝ)) ^ m *
        ((((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) * (((S : ℝ) - (K : ℝ)) / (S : ℝ))) =
        ((Nat.choose S m : ℝ) * ((S : ℝ) - (K : ℝ))) *
          (((K : ℝ) / (S : ℝ)) ^ m * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - (m + 1)) / (S : ℝ)) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hch_mul hfac_nn
  by_cases hjK : j ≤ K
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjK
    induction d generalizing j with
    | zero => rw [show j = K by omega]
    | succ d ih =>
      exact le_trans (hinc j (by omega)) (ih (j := j + 1) (by omega) (by omega) (by omega))
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show K ≤ j by omega)
    subst hd
    have hdec_aux : ∀ d : ℕ, K + d ≤ S → binomProb S K (K + d) ≤ binomProb S K K := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hdS
        exact le_trans (hdec (K + d) (by omega) (by omega)) (ih (by omega))
    exact hdec_aux d hj

/-- Exact variance of `Binomial(S, K/S)`: `∑_{j=0}^S (j - K)^2 · P(j) = K · (S - K) / S`. -/
private lemma binomProb_variance {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S) :
    ∑ j ∈ Finset.range (S + 1), ((j : ℝ) - (K : ℝ)) ^ 2 * binomProb S K j =
      (K : ℝ) * ((S : ℝ) - (K : ℝ)) / (S : ℝ) := by
  have hS : 2 ≤ S := by omega
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set q : ℝ := ((S : ℝ) - (K : ℝ)) / (S : ℝ)
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hSR]; ring
  -- First moment: `∑ j * P(j) = S * p = K`
  have hm1 : ∑ j ∈ Finset.range (S + 1), (j : ℝ) * binomProb S K j = (S : ℝ) * p := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range S,
        ((j + 1 : ℕ) : ℝ) * binomProb S K (j + 1) =
        (S : ℝ) * p * ((Nat.choose (S - 1) j : ℝ) * p ^ j * q ^ (S - 1 - j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      unfold binomProb
      have hch : (j + 1) * Nat.choose S (j + 1) = S * Nat.choose (S - 1) j := by
        have h1 := Nat.add_one_mul_choose_eq (S - 1) j
        rw [show S - 1 + 1 = S by omega] at h1
        linarith only [h1]
      have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose S (j + 1) : ℝ) =
          (S : ℝ) * (Nat.choose (S - 1) j : ℝ) := by exact_mod_cast hch
      have hsub : S - (j + 1) = S - 1 - j := by omega
      rw [hsub, pow_succ]
      change ((j + 1 : ℕ) : ℝ) * ((Nat.choose S (j + 1) : ℝ) * (p ^ j * p) * q ^ (S - 1 - j)) = _
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose S (j + 1) : ℝ) * (p ^ j * p) * q ^ (S - 1 - j))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose S (j + 1) : ℝ)) * p * p ^ j * q ^ (S - 1 - j) := by ring
        _ = ((S : ℝ) * (Nat.choose (S - 1) j : ℝ)) * p * p ^ j * q ^ (S - 1 - j) := by rw [hchR]
        _ = (S : ℝ) * p * ((Nat.choose (S - 1) j : ℝ) * p ^ j * q ^ (S - 1 - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range S, (Nat.choose (S - 1) j : ℝ) * p ^ j * q ^ (S - 1 - j) = 1 := by
      have hadd := add_pow p q (S - 1)
      rw [hpq, one_pow] at hadd
      rw [hadd]
      have hS1 : S = (S - 1) + 1 := by omega
      rw [hS1]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Nat.add_sub_cancel]; ring
    rw [hbin, mul_one]
  -- Falling second moment: `∑ j * (j - 1) * P(j) = S * (S - 1) * p^2`
  have hm2 : ∑ j ∈ Finset.range (S + 1), (j : ℝ) * ((j : ℝ) - 1) * binomProb S K j =
      (S : ℝ) * ((S : ℝ) - 1) * p ^ 2 := by
    rw [Finset.sum_range_succ']
    have h0term : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * binomProb S K 0 = 0 := by simp
    rw [h0term, add_zero]
    rw [show Finset.range S = Finset.range ((S - 1) + 1) by congr 1; omega, Finset.sum_range_succ']
    have h1term : (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * binomProb S K (0 + 1)) = 0 := by norm_num
    rw [h1term, add_zero]
    have hterm : ∀ j ∈ Finset.range (S - 1),
        ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * binomProb S K (j + 2) =
        (S : ℝ) * ((S : ℝ) - 1) * p ^ 2 *
          ((Nat.choose (S - 2) j : ℝ) * p ^ j * q ^ (S - 2 - j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      unfold binomProb
      have hch1 : (j + 2) * Nat.choose S (j + 2) = S * Nat.choose (S - 1) (j + 1) := by
        have h1 := Nat.add_one_mul_choose_eq (S - 1) (j + 1)
        rw [show S - 1 + 1 = S by omega] at h1
        linarith only [h1]
      have hch2 : (j + 1) * Nat.choose (S - 1) (j + 1) = (S - 1) * Nat.choose (S - 2) j := by
        have h1 := Nat.add_one_mul_choose_eq (S - 2) j
        rw [show S - 2 + 1 = S - 1 by omega] at h1
        linarith only [h1]
      have hch : (j + 2) * (j + 1) * Nat.choose S (j + 2) = S * (S - 1) * Nat.choose (S - 2) j := by
        calc (j + 2) * (j + 1) * Nat.choose S (j + 2)
            = (j + 1) * ((j + 2) * Nat.choose S (j + 2)) := by ring
          _ = (j + 1) * (S * Nat.choose (S - 1) (j + 1)) := by rw [hch1]
          _ = S * ((j + 1) * Nat.choose (S - 1) (j + 1)) := by ring
          _ = S * ((S - 1) * Nat.choose (S - 2) j) := by rw [hch2]
          _ = S * (S - 1) * Nat.choose (S - 2) j := by ring
      have hchR : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (Nat.choose S (j + 2) : ℝ) =
          (S : ℝ) * ((S : ℝ) - 1) * (Nat.choose (S - 2) j : ℝ) := by
        have hS1 : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := Nat.cast_sub (by omega)
        have hcast : (((j + 2) * (j + 1) * Nat.choose S (j + 2) : ℕ) : ℝ) =
            ((S * (S - 1) * Nat.choose (S - 2) j : ℕ) : ℝ) := by exact_mod_cast hch
        push_cast at hcast
        rw [hS1] at hcast
        have hj1 : ((j + 2 : ℕ) : ℝ) - 1 = (j : ℝ) + 1 := by push_cast; ring
        rw [hj1]; push_cast; linarith only [hcast]
      have hsub : S - (j + 2) = S - 2 - j := by omega
      rw [hsub, show j + 2 = j + 1 + 1 by omega, pow_succ, pow_succ]
      change ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
          ((Nat.choose S (j + 2) : ℝ) * (p ^ j * p * p) * q ^ (S - 2 - j)) = _
      calc ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
              ((Nat.choose S (j + 2) : ℝ) * (p ^ j * p * p) * q ^ (S - 2 - j))
          = (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (Nat.choose S (j + 2) : ℝ)) *
              p ^ 2 * p ^ j * q ^ (S - 2 - j) := by ring
        _ = ((S : ℝ) * ((S : ℝ) - 1) * (Nat.choose (S - 2) j : ℝ)) *
              p ^ 2 * p ^ j * q ^ (S - 2 - j) := by rw [hchR]
        _ = (S : ℝ) * ((S : ℝ) - 1) * p ^ 2 *
              ((Nat.choose (S - 2) j : ℝ) * p ^ j * q ^ (S - 2 - j)) := by ring
    have hidx : ∀ j : ℕ, j + 1 + 1 = j + 2 := fun _ => rfl
    simp only [hidx]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (S - 1),
        (Nat.choose (S - 2) j : ℝ) * p ^ j * q ^ (S - 2 - j) = 1 := by
      have hadd := add_pow p q (S - 2)
      rw [hpq, one_pow] at hadd
      rw [hadd]
      have hS2 : S - 1 = (S - 2) + 1 := by omega
      rw [hS2]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hbin, mul_one]
  -- Combine `∑ (j - K)^2 P(j) = ∑ j(j-1)P(j) + (1 - 2K) ∑ j P(j) + K^2 ∑ P(j)`:
  have hdecomp : ∀ j : ℕ,
      ((j : ℝ) - (K : ℝ)) ^ 2 * binomProb S K j =
      (j : ℝ) * ((j : ℝ) - 1) * binomProb S K j +
      (1 - 2 * (K : ℝ)) * ((j : ℝ) * binomProb S K j) +
      (K : ℝ) ^ 2 * binomProb S K j := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hdecomp j),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      hm2, hm1, binomProb_sum_one (by omega)]
  have hSp : (S : ℝ) * p = (K : ℝ) := by dsimp only [p]; field_simp [hSR]
  dsimp only [p] at *
  field_simp [hSR]
  ring

/-- **Pure-Algebraic Binomial Mode-Chebyshev Bound (`binomial_mode_chebyshev_lower`):**
ZERO Stirling asymptotics! For EVERY `16 ≤ S` and `1 ≤ K < S`:
`1 / ((K / S)^K * ((S - K) / S)^{S - K}) ≤ 3 * Real.sqrt S * Nat.choose S K`. -/
theorem binomial_mode_chebyshev_lower {S K : ℕ} (hS16 : 16 ≤ S) (hK : 1 ≤ K) (hKS : K < S) :
    1 ≤ (3 * Real.sqrt (S : ℝ)) * (Nat.choose S K : ℝ) *
      ((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K) := by
  have hS : 0 < S := by omega
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSKR : (0 : ℝ) < (S : ℝ) - (K : ℝ) := by
    have hKSR : (K : ℝ) < (S : ℝ) := by exact_mod_cast hKS
    linarith only [hKSR]
  set σ : ℝ := Real.sqrt ((K : ℝ) * ((S : ℝ) - (K : ℝ)) / (S : ℝ))
  have hσ_sq : σ ^ 2 = (K : ℝ) * ((S : ℝ) - (K : ℝ)) / (S : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_le : σ ≤ Real.sqrt (S : ℝ) / 2 := by
    have h4 : (K : ℝ) * ((S : ℝ) - (K : ℝ)) / (S : ℝ) ≤ (S : ℝ) / 4 := by
      rw [div_le_div_iff₀ hSR (by norm_num)]
      nlinarith [sq_nonneg ((S : ℝ) - 2 * (K : ℝ))]
    have hsq : Real.sqrt ((K : ℝ) * ((S : ℝ) - (K : ℝ)) / (S : ℝ)) ≤ Real.sqrt ((S : ℝ) / 4) :=
      Real.sqrt_le_sqrt h4
    have hrhs : Real.sqrt ((S : ℝ) / 4) = Real.sqrt (S : ℝ) / 2 := by
      rw [Real.sqrt_div (le_of_lt hSR), show Real.sqrt 4 = 2 by norm_num]
    linarith only [hsq, hrhs]
  -- Let `B = ⌊2 σ⌋` and split `range (S + 1)` into `|j - K| ≤ B` vs `|j - K| > B` (so `|j - K| ≥ 2 σ`? Wait: use `< 2 σ` vs `≥ 2 σ`!).
  let Mid : Finset ℕ := (Finset.range (S + 1)).filter (fun j : ℕ => |(j : ℝ) - (K : ℝ)| < 2 * σ)
  let Out : Finset ℕ := (Finset.range (S + 1)).filter (fun j : ℕ => ¬ (|(j : ℝ) - (K : ℝ)| < 2 * σ))
  -- Chebyshev bound on `Out`: `∑_{j ∈ Out} P(j) ≤ σ^2 / (4 σ^2) = 1 / 4`
  have hout_le : ∑ j ∈ Out, binomProb S K j ≤ 1 / 4 := by
    have h1 : (4 * σ ^ 2) * ∑ j ∈ Out, binomProb S K j ≤
        ∑ j ∈ Finset.range (S + 1), ((j : ℝ) - (K : ℝ)) ^ 2 * binomProb S K j := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Out, (4 * σ ^ 2) * binomProb S K j
          ≤ ∑ j ∈ Out, ((j : ℝ) - (K : ℝ)) ^ 2 * binomProb S K j := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Out, Finset.mem_filter, not_lt] at hj
            have hsq : 4 * σ ^ 2 ≤ ((j : ℝ) - (K : ℝ)) ^ 2 := by
              have h2 : (2 * σ) ^ 2 ≤ |(j : ℝ) - (K : ℝ)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hj.2 2
              rw [sq_abs] at h2
              linarith only [h2]
            exact mul_le_mul_of_nonneg_right hsq (binomProb_nonneg (le_of_lt hKS) j)
        _ ≤ ∑ j ∈ Finset.range (S + 1), ((j : ℝ) - (K : ℝ)) ^ 2 * binomProb S K j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              mul_nonneg (sq_nonneg _) (binomProb_nonneg (le_of_lt hKS) j)
    rw [binomProb_variance hK hKS, ← hσ_sq] at h1
    have h4σ : 0 < 4 * σ ^ 2 := by positivity
    nlinarith
  have hmid_ge : 3 / 4 ≤ ∑ j ∈ Mid, binomProb S K j := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (S + 1))
      (fun j => |(j : ℝ) - (K : ℝ)| < 2 * σ) (fun j => binomProb S K j)
    rw [binomProb_sum_one hS] at hpart
    linarith only [hpart, hout_le]
  -- Cardinality bound `Mid.card ≤ 4 * σ + 1`:
  set r : ℕ := Nat.floor (2 * σ)
  have hr_le : (r : ℝ) ≤ 2 * σ := Nat.floor_le (by positivity)
  have hmid_sub : Mid ⊆ Finset.Icc (K - r) (K + r) := by
    intro j hj
    simp only [Mid, Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    have hlt := abs_lt.mp hj.2
    have hr1 : 2 * σ < (r : ℝ) + 1 := Nat.lt_floor_add_one (2 * σ)
    have hj_hi : (j : ℝ) < (K : ℝ) + (r : ℝ) + 1 := by linarith only [hlt.2, hr1]
    have hj_lo : (K : ℝ) - ((r : ℝ) + 1) < (j : ℝ) := by linarith only [hlt.1, hr1]
    have hj_hiN : j ≤ K + r := by
      have : j < K + r + 1 := by exact_mod_cast hj_hi
      omega
    have hj_loN : K - r ≤ j := by
      have : K < j + r + 1 := by
        have : (K : ℝ) < (j : ℝ) + (r : ℝ) + 1 := by linarith only [hj_lo]
        exact_mod_cast this
      omega
    exact ⟨hj_loN, hj_hiN⟩
  have hmid_card : (Mid.card : ℝ) ≤ 4 * σ + 1 := by
    have hc1 : Mid.card ≤ (Finset.Icc (K - r) (K + r)).card := Finset.card_le_card hmid_sub
    rw [Nat.card_Icc] at hc1
    have hc2 : K + r + 1 - (K - r) ≤ 2 * r + 1 := by omega
    have hcR : (Mid.card : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast le_trans hc1 hc2
    linarith only [hcR, hr_le]
  -- Bound `∑_{j ∈ Mid} P(j) ≤ Mid.card * P(K)`:
  have hmid_le : ∑ j ∈ Mid, binomProb S K j ≤ (Mid.card : ℝ) * binomProb S K K := by
    calc ∑ j ∈ Mid, binomProb S K j
        ≤ ∑ _j ∈ Mid, binomProb S K K := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Mid, Finset.mem_filter, Finset.mem_range] at hj
          exact binomProb_le_mode hK hKS (by omega)
      _ = (Mid.card : ℝ) * binomProb S K K := by rw [Finset.sum_const, nsmul_eq_mul]
  have h43 : (4 / 3 : ℝ) * (4 * σ + 1) ≤ 3 * Real.sqrt (S : ℝ) := by
    have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (S : ℝ) := by
      have h16 : (16 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS16
      have := Real.sqrt_le_sqrt h16
      have h4 : Real.sqrt 16 = 4 := by norm_num
      linarith only [this, h4]
    linarith only [hσ_le, hsqrt4]
  have hPK_nn : 0 ≤ binomProb S K K := binomProb_nonneg (le_of_lt hKS) K
  have hfin : 3 / 4 ≤ (4 * σ + 1) * binomProb S K K :=
    le_trans hmid_ge (le_trans hmid_le (mul_le_mul_of_nonneg_right hmid_card hPK_nn))
  have h1 : 1 ≤ (4 / 3 : ℝ) * (4 * σ + 1) * binomProb S K K := by linarith only [hfin]
  have h2 : 1 ≤ (3 * Real.sqrt (S : ℝ)) * binomProb S K K :=
    le_trans h1 (mul_le_mul_of_nonneg_right h43 hPK_nn)
  unfold binomProb at h2
  linarith only [h2]

/-- **Pillar 1A Flagship (`excursionPot_exp_moment_le` — Pure-`Finset` Exponential Moment Bound):**
For EVERY `(K, S)` in the Collatz corridor `16 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K` (NO
coprimality, NO measure theory, NO Stirling!):
`∑ b ∈ CompBin S K, Real.exp ((7/50) * excursionPot S K b) ≤ 3 * S * Real.sqrt S * Nat.choose (S - 1) (K - 1)`. -/
theorem excursionPot_exp_moment_le {S K : ℕ} (hK : 16 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) :
    ∑ b ∈ CompBin S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K b) ≤
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hK1 : 1 ≤ K := by omega
  have hKS : K < S := by omega
  have hS : 0 < S := by omega
  have hS16 : 16 ≤ S := by omega
  have hsurj := sum_compBin_le_mul_raneyNonpos hK1 (le_of_lt hKS)
    (fun b => Real.exp ((7 / 50 : ℝ) * excursionPot S K b))
    (fun _ _ => le_of_lt (Real.exp_pos _))
    (fun b hb u => by
      rw [excursionPot_rotBin hS (mem_binWord_iff.mp hb) u])
  have hsup := raneyNonpos_exp_moment_le hK1 hlo hhi
  have hmode := binomial_mode_chebyshev_lower hS16 hK1 hKS
  set pq : ℝ := ((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K)
  have hpq_pos : 0 < pq := by
    have h1 : 0 < (K : ℝ) / (S : ℝ) := by positivity
    have hKSR : (K : ℝ) < (S : ℝ) := by exact_mod_cast hKS
    have h2 : 0 < ((S : ℝ) - (K : ℝ)) / (S : ℝ) := div_pos (by linarith only [hKSR]) (by positivity)
    dsimp only [pq]; positivity
  have hchoose_id : K * Nat.choose S K = S * Nat.choose (S - 1) (K - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (S - 1) (K - 1)
    rw [show S - 1 + 1 = S by omega, show K - 1 + 1 = K by omega] at h1
    linarith only [h1]
  have hchoose_idR : (K : ℝ) * (Nat.choose S K : ℝ) = (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    exact_mod_cast hchoose_id
  have hsum_raney : ∑ w ∈ RaneyNonpos S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K w) ≤
      (3 * Real.sqrt (S : ℝ)) * (Nat.choose S K : ℝ) := by
    have h1 : pq * ∑ w ∈ RaneyNonpos S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K w) ≤
        pq * ((3 * Real.sqrt (S : ℝ)) * (Nat.choose S K : ℝ)) := by
      have hmode' : 1 ≤ pq * ((3 * Real.sqrt (S : ℝ)) * (Nat.choose S K : ℝ)) := by
        dsimp only [pq]; linarith only [hmode]
      exact le_trans hsup hmode'
    exact le_of_mul_le_mul_left h1 hpq_pos
  calc ∑ b ∈ CompBin S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K b)
      ≤ (K : ℝ) * ∑ w ∈ RaneyNonpos S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K w) := hsurj
    _ ≤ (K : ℝ) * ((3 * Real.sqrt (S : ℝ)) * (Nat.choose S K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_raney (by positivity)
    _ = (3 * Real.sqrt (S : ℝ)) * ((K : ℝ) * (Nat.choose S K : ℝ)) := by ring
    _ = (3 * Real.sqrt (S : ℝ)) * ((S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ)) := by rw [hchoose_idR]
    _ = (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by ring

/-- **Pillar 1B Flagship (`excursionPot_exponential_tail` — Pure-`Finset` Exponential Excursion Tail):**
For EVERY `(K, S)` in `16 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K` and EVERY threshold `T : ℝ`:
1. `((CompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card ≤ 3 * S * √S * exp(-(7/50) * T) * choose (S - 1) (K - 1)`;
2. `((ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card ≤ 3 * S * √S * exp(-(7/50) * T) * ((S - 1) / (S - K)) * choose (S - 2) (K - 1)`. -/
theorem excursionPot_exponential_tail {S K : ℕ} (hK : 16 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) (T : ℝ) :
    (((CompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) ≤
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
        (Nat.choose (S - 1) (K - 1) : ℝ) ∧
    (((ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) ≤
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
        (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
  have hK1 : 1 ≤ K := by omega
  have hKS : K < S := by omega
  have hexp := excursionPot_exp_moment_le hK hlo hhi
  let Surv := (CompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hsurv_mul : Real.exp ((7 / 50 : ℝ) * T) * (Surv.card : ℝ) ≤
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    calc Real.exp ((7 / 50 : ℝ) * T) * (Surv.card : ℝ)
        = ∑ _b ∈ Surv, Real.exp ((7 / 50 : ℝ) * T) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ Surv, Real.exp ((7 / 50 : ℝ) * excursionPot S K b) := by
            refine Finset.sum_le_sum fun b hb => ?_
            simp only [Surv, Finset.mem_filter, not_lt] at hb
            exact Real.exp_le_exp.mpr (by linarith only [hb.2])
      _ ≤ ∑ b ∈ CompBin S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K b) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => le_of_lt (Real.exp_pos _))
      _ ≤ (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := hexp
  have hcomp : (Surv.card : ℝ) ≤
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
        (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsurv_mul (le_of_lt (Real.exp_pos (-(7 / 50 : ℝ) * T)))
    have hcancel : Real.exp (-(7 / 50 : ℝ) * T) * (Real.exp ((7 / 50 : ℝ) * T) * (Surv.card : ℝ)) =
        (Surv.card : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -(7 / 50 : ℝ) * T + (7 / 50 : ℝ) * T = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    linarith only [hmul]
  refine ⟨hcomp, ?_⟩
  let SurvValid := (ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hsub : SurvValid ⊆ Surv := by
    intro b hb
    simp only [SurvValid, Surv, Finset.mem_filter] at hb ⊢
    have hvb := (mem_validCompBin_iff (by omega)).mp hb.1
    exact ⟨(mem_compBin_iff (by omega)).mpr ⟨hvb.1, hvb.2.1⟩, hb.2⟩
  have hcard_le : (SurvValid.card : ℝ) ≤ (Surv.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hrel : (S - K) * Nat.choose (S - 1) (K - 1) = (S - 1) * Nat.choose (S - 2) (K - 1) := by
    have h1 : S - 1 = (S - 2) + 1 := by omega
    have h2 : S - K = ((S - 2) + 1) - (K - 1) := by omega
    rw [h1, h2]
    have hsym1 := Nat.choose_symm (show K - 1 ≤ (S - 2) + 1 by omega)
    have hsym2 := Nat.choose_symm (show K - 1 ≤ S - 2 by omega)
    rw [← hsym1, ← hsym2]
    have hsucc := Nat.add_one_mul_choose_eq (S - 2) ((S - 2) - (K - 1))
    have hidx : (S - 2) - (K - 1) + 1 = (S - 2) + 1 - (K - 1) := by omega
    rw [hidx] at hsucc
    linarith only [hsucc]
  have hrelR : ((S - K : ℕ) : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) =
      ((S - 1 : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by exact_mod_cast hrel
  have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
  have hchoose_eq : (Nat.choose (S - 1) (K - 1) : ℝ) =
      (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hSKpos)]; linarith only [hrelR]
  calc (SurvValid.card : ℝ)
      ≤ (Surv.card : ℝ) := hcard_le
    _ ≤ (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
          (Nat.choose (S - 1) (K - 1) : ℝ) := hcomp
    _ = (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
          (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
        rw [hchoose_eq]; ring

/-- **Pillar 1C Flagship (`excursionPot_all_moments_le` — All Higher Moments `m : ℕ`):**
For EVERY `(K, S)` in `16 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K` and EVERY moment order `m : ℕ`:
`∑ b ∈ CompBin S K, (excursionPot S K b) ^ m ≤ (m! / (7/50)^m) * (3 * S * √S) * choose (S - 1) (K - 1)`. -/
theorem excursionPot_all_moments_le {S K : ℕ} (hK : 16 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) (m : ℕ) :
    ∑ b ∈ CompBin S K, (excursionPot S K b) ^ m ≤
      ((m.factorial : ℝ) / (7 / 50 : ℝ) ^ m) * (3 * (S : ℝ) * Real.sqrt (S : ℝ)) *
        (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hexp := excursionPot_exp_moment_le hK hlo hhi
  have hterm : ∀ b ∈ CompBin S K,
      (excursionPot S K b) ^ m ≤
        ((m.factorial : ℝ) / (7 / 50 : ℝ) ^ m) * Real.exp ((7 / 50 : ℝ) * excursionPot S K b) := by
    intro b _
    have hpot_nn : 0 ≤ excursionPot S K b := by
      unfold excursionPot
      exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    set y : ℝ := (7 / 50 : ℝ) * excursionPot S K b
    have hy_nn : 0 ≤ y := by positivity
    have hpow_le : y ^ m / (m.factorial : ℝ) ≤ Real.exp y := by
      have hsum := Real.sum_le_exp_of_nonneg hy_nn (m + 1)
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      have hsingle : y ^ m / (m.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), y ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hy_nn i) (by positivity)) hmem
      exact le_trans hsingle hsum
    have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hlam_pos : (0 : ℝ) < (7 / 50 : ℝ) ^ m := by positivity
    have h1 : y ^ m ≤ (m.factorial : ℝ) * Real.exp y := by
      have h1' := (div_le_iff₀ hfact_pos).mp hpow_le
      linarith only [h1']
    have hy_pow : y ^ m = (7 / 50 : ℝ) ^ m * (excursionPot S K b) ^ m := by
      dsimp only [y]; rw [mul_pow]
    rw [hy_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]
    linarith only [h1]
  calc ∑ b ∈ CompBin S K, (excursionPot S K b) ^ m
      ≤ ∑ b ∈ CompBin S K,
          ((m.factorial : ℝ) / (7 / 50 : ℝ) ^ m) * Real.exp ((7 / 50 : ℝ) * excursionPot S K b) :=
        Finset.sum_le_sum hterm
    _ = ((m.factorial : ℝ) / (7 / 50 : ℝ) ^ m) *
          ∑ b ∈ CompBin S K, Real.exp ((7 / 50 : ℝ) * excursionPot S K b) := by
        rw [← Finset.mul_sum]
    _ ≤ ((m.factorial : ℝ) / (7 / 50 : ℝ) ^ m) *
          ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((m.factorial : ℝ) / (7 / 50 : ℝ) ^ m) * (3 * (S : ℝ) * Real.sqrt (S : ℝ)) *
          (Nat.choose (S - 1) (K - 1) : ℝ) := by ring

end BinomialModeAndExponentialTail

/-! ## Section 3: Sharpened Universal First-Moment Constant (`C_universal = 94`, Down From `105`) -/

section SharpenedUniversalConstant

/-! ### Fast Banded Shared-Table `BandRow` Evaluator (`L ≤ 246`, `W_Q = 22`) Reusing Wave 26A's `first_passage_level_bound` -/

private structure BandRow27 where
  lo : ℕ
  vals : List ℕ

private def BandRow27.get (r : BandRow27) (k : ℕ) : ℕ :=
  if k < r.lo then 0 else r.vals.getD (k - r.lo) 0

private def maskRowAux27 (p : ℕ → Bool) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | idx, x :: xs => (if p idx then x else 0) :: maskRowAux27 p (idx + 1) xs

private def BandRow27.pascal (r : BandRow27) : BandRow27 :=
  ⟨r.lo, List.zipWith (· + ·) (r.vals ++ [0]) (0 :: r.vals)⟩

private def BandRow27.slice (lo' w : ℕ) (r : BandRow27) : BandRow27 :=
  ⟨lo', (r.vals.drop (lo' - r.lo)).take w⟩

private def BandRow27.mask (p : ℕ → Bool) (r : BandRow27) : BandRow27 :=
  ⟨r.lo, maskRowAux27 p r.lo r.vals⟩

private def qStepBand27 (sq : ℕ) (r : BandRow27) : BandRow27 :=
  let p := r.pascal
  let nMax := ((sq + 1) * 1000 - 1) / 1586
  let nLo := max p.lo (nMax + 1 - 22)
  BandRow27.mask (fun n => decide (n * 1586 < (sq + 1) * 1000))
    (p.slice nLo (nMax + 1 - nLo))

private def pAliveStepBand27 (tm sp : ℕ) (r : BandRow27) : BandRow27 :=
  let p := r.pascal
  let mLo := max p.lo (((sp + 1) * 1000 + 1583) / 1584)
  let mHi := ((sp + 1) * 1000 + tm) / 1584
  BandRow27.mask (fun m => decide ((sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm))
    (p.slice mLo (mHi + 1 - mLo))

private def pHitStepBand27 (tm sp : ℕ) (r : BandRow27) : BandRow27 :=
  let p := r.pascal
  let mLo := max p.lo (((sp + 1) * 1000 + tm) / 1584)
  BandRow27.mask (fun m => decide ((sp + 1) * 1000 + tm ≤ m * 1584))
    (p.slice mLo 4)

private def bandDotAux27 (M : ℕ) : ℕ → List ℕ → BandRow27 → ℕ
  | _, [], _ => 0
  | m, v :: vs, qRow =>
    (if m ≤ M then v * qRow.get (M - m) else 0) + bandDotAux27 M (m + 1) vs qRow

private def bandDot27 (M : ℕ) (hRow qRow : BandRow27) : ℕ :=
  bandDotAux27 M hRow.lo hRow.vals qRow

private def qTableRevAcc27 : ℕ → ℕ → BandRow27 → List BandRow27 → List BandRow27
  | 0, _, _, acc => acc
  | rem + 1, sq, row, acc =>
    let next := qStepBand27 sq row
    qTableRevAcc27 rem (sq + 1) next (next :: acc)

private def fpBandLoop27 (tm M : ℕ) : ℕ → BandRow27 → List BandRow27 → ℕ
  | _, _, [] => 0
  | sp, pRow, qRow :: qRest =>
    let hRow := pHitStepBand27 tm sp pRow
    let pNext := pAliveStepBand27 tm sp pRow
    bandDot27 M hRow qRow + fpBandLoop27 tm M (sp + 1) pNext qRest

private lemma maskRowAux27_getD (p : ℕ → Bool) (idx : ℕ) (xs : List ℕ) (k : ℕ) :
    (maskRowAux27 p idx xs).getD k 0 = if p (idx + k) then xs.getD k 0 else 0 := by
  induction xs generalizing idx k with
  | nil => simp [maskRowAux27]
  | cons x xs ih =>
    cases k with
    | zero => simp [maskRowAux27]
    | succ k =>
      simp only [maskRowAux27, List.getD, List.getElem?_cons_succ]
      have h := ih (idx + 1) k
      simp only [List.getD] at h
      rw [h, show idx + 1 + k = idx + (k + 1) by omega]

private lemma BandRow27.mask_get (p : ℕ → Bool) (r : BandRow27) (k : ℕ) :
    (r.mask p).get k = if p k then r.get k else 0 := by
  unfold BandRow27.mask BandRow27.get
  dsimp only
  by_cases hk : k < r.lo
  · simp only [hk, ↓reduceIte, ite_self]
  · simp only [hk, ↓reduceIte, maskRowAux27_getD]
    rw [show r.lo + (k - r.lo) = k by omega]

private lemma BandRow27.slice_get_le {lo' w : ℕ} (r : BandRow27) (hle : r.lo ≤ lo') (k : ℕ) :
    (r.slice lo' w).get k ≤ r.get k := by
  unfold BandRow27.slice BandRow27.get
  dsimp only
  by_cases hk : k < lo'
  · simp only [hk, ↓reduceIte]; exact Nat.zero_le _
  · simp only [hk, ↓reduceIte]
    have hnot : ¬ (k < r.lo) := by omega
    simp only [hnot, ↓reduceIte]
    by_cases hw : k - lo' < w
    · simp only [List.getD, List.getElem?_take_of_lt hw, List.getElem?_drop,
        show lo' - r.lo + (k - lo') = k - r.lo by omega]
      exact le_refl _
    · simp only [List.getD,
        List.getElem?_eq_none (show ((r.vals.drop (lo' - r.lo)).take w).length ≤ k - lo' by simp; omega),
        Option.getD_none]
      exact Nat.zero_le _

private lemma list_getD_zipWith_add_shift27 (xs : List ℕ) (i : ℕ) :
    (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).getD i 0 =
      xs.getD i 0 + (if 0 < i then xs.getD (i - 1) 0 else 0) := by
  have hlen1 : (xs ++ [0]).length = xs.length + 1 := by simp
  have hlen2 : (0 :: xs).length = xs.length + 1 := by simp
  have hlen : (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).length = xs.length + 1 := by
    simp [hlen1, hlen2]
  by_cases hi : i < xs.length + 1
  · have hi1 : i < (xs ++ [0]).length := by omega
    have hi2 : i < (0 :: xs).length := by omega
    have hiz : i < (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).length := by omega
    rw [List.getD, List.getElem?_eq_getElem hiz, Option.getD_some, List.getElem_zipWith]
    have hL : (xs ++ [0])[i]'hi1 = xs.getD i 0 := by
      by_cases hix : i < xs.length
      · rw [List.getElem_append_left hix, List.getD, List.getElem?_eq_getElem hix, Option.getD_some]
      · have hieq : i = xs.length := by omega
        subst hieq
        rw [List.getElem_append_right (le_refl _)]
        simp [List.getD]
    have hR : (0 :: xs)[i]'hi2 = if 0 < i then xs.getD (i - 1) 0 else 0 := by
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < xs.length := by omega
        simp [List.getD, List.getElem?_eq_getElem hj]
    rw [hL, hR]
  · have hge : (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).length ≤ i := by omega
    have hge1 : xs.length ≤ i := by omega
    have hge2 : xs.length ≤ i - 1 := by omega
    simp only [List.getD, List.getElem?_eq_none hge, List.getElem?_eq_none hge1, Option.getD_none]
    by_cases h0 : 0 < i
    · simp only [h0, ↓reduceIte, List.getElem?_eq_none hge2, Option.getD_none]
    · simp only [h0, ↓reduceIte]

private lemma BandRow27.pascal_get (r : BandRow27) (k : ℕ) :
    r.pascal.get k = r.get k + (if 0 < k then r.get (k - 1) else 0) := by
  unfold BandRow27.pascal BandRow27.get
  dsimp only
  by_cases hk : k < r.lo
  · simp only [hk, ↓reduceIte]
    by_cases h0 : 0 < k
    · have hk1 : k - 1 < r.lo := by omega
      simp only [h0, hk1, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
  · simp only [hk, ↓reduceIte, list_getD_zipWith_add_shift27]
    congr 1
    by_cases h0 : 0 < k
    · simp only [h0, ↓reduceIte]
      by_cases hkl : k - 1 < r.lo
      · have hzero : k - r.lo = 0 := by omega
        simp only [hzero, lt_irrefl, hkl, ↓reduceIte]
      · have hpos : 0 < k - r.lo := by omega
        simp only [hpos, hkl, ↓reduceIte, show k - r.lo - 1 = k - 1 - r.lo by omega]
    · have hk0 : k = 0 := by omega
      subst hk0; simp

private def qRowBand27 : ℕ → BandRow27
  | 0 => ⟨0, [1]⟩
  | sq + 1 => qStepBand27 sq (qRowBand27 sq)

private def pAliveRowBand27 (tm : ℕ) : ℕ → BandRow27
  | 0 => ⟨0, [1]⟩
  | sp + 1 => pAliveStepBand27 tm sp (pAliveRowBand27 tm sp)

private lemma qRowBand27_get_le (sq n : ℕ) : (qRowBand27 sq).get n ≤ qCountSpec sq n := by
  induction sq generalizing n with
  | zero =>
    unfold qRowBand27 BandRow27.get
    cases n <;> simp [qCountSpec]
  | succ sq ih =>
    rw [qRowBand27, qStepBand27, BandRow27.mask_get, qCountSpec]
    by_cases hc : n * 1586 < (sq + 1) * 1000
    · simp only [hc, decide_true, ↓reduceIte]
      calc ((qRowBand27 sq).pascal.slice _ _).get n
          ≤ (qRowBand27 sq).pascal.get n := BandRow27.slice_get_le _ (le_max_left _ _) n
        _ = (qRowBand27 sq).get n + (if 0 < n then (qRowBand27 sq).get (n - 1) else 0) :=
            BandRow27.pascal_get _ n
        _ ≤ qCountSpec sq n + (if 0 < n then qCountSpec sq (n - 1) else 0) := by
            apply Nat.add_le_add (ih n)
            split_ifs
            · exact ih (n - 1)
            · exact le_refl 0
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; exact le_refl 0

private lemma pAliveRowBand27_get_le (tm sp m : ℕ) :
    (pAliveRowBand27 tm sp).get m ≤ pAliveSpec tm sp m := by
  induction sp generalizing m with
  | zero =>
    unfold pAliveRowBand27 BandRow27.get
    cases m <;> simp [pAliveSpec]
  | succ sp ih =>
    rw [pAliveRowBand27, pAliveStepBand27, BandRow27.mask_get, pAliveSpec]
    by_cases hc : (sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm
    · have hdec : decide ((sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm) = true :=
        decide_eq_true hc
      rw [hdec]; simp only [hc, and_self, ↓reduceIte]
      calc ((pAliveRowBand27 tm sp).pascal.slice _ _).get m
          ≤ (pAliveRowBand27 tm sp).pascal.get m := BandRow27.slice_get_le _ (le_max_left _ _) m
        _ = (pAliveRowBand27 tm sp).get m + (if 0 < m then (pAliveRowBand27 tm sp).get (m - 1) else 0) :=
            BandRow27.pascal_get _ m
        _ ≤ pAliveSpec tm sp m + (if 0 < m then pAliveSpec tm sp (m - 1) else 0) := by
            apply Nat.add_le_add (ih m)
            split_ifs
            · exact ih (m - 1)
            · exact le_refl 0
    · have hdec : decide ((sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm) = false :=
        decide_eq_false hc
      rw [hdec]; simp only [Bool.false_eq_true, hc, ↓reduceIte]; exact le_refl 0

private lemma pHitStepBand27_get_le (tm sp m : ℕ) :
    (pHitStepBand27 tm sp (pAliveRowBand27 tm sp)).get m ≤ pHitSpec tm (sp + 1) m := by
  rw [pHitStepBand27, BandRow27.mask_get, pHitSpec]
  by_cases hc : (sp + 1) * 1000 + tm ≤ m * 1584
  · simp only [hc, decide_true, ↓reduceIte]
    calc ((pAliveRowBand27 tm sp).pascal.slice _ _).get m
        ≤ (pAliveRowBand27 tm sp).pascal.get m := BandRow27.slice_get_le _ (le_max_left _ _) m
      _ = (pAliveRowBand27 tm sp).get m + (if 0 < m then (pAliveRowBand27 tm sp).get (m - 1) else 0) :=
          BandRow27.pascal_get _ m
      _ ≤ pAliveSpec tm sp m + (if 0 < m then pAliveSpec tm sp (m - 1) else 0) := by
          apply Nat.add_le_add (pAliveRowBand27_get_le tm sp m)
          split_ifs
          · exact pAliveRowBand27_get_le tm sp (m - 1)
          · exact le_refl 0
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; exact le_refl 0

private lemma bandDotAux27_le_sum (M lo : ℕ) (vs : List ℕ) (qRow : BandRow27)
    (f : ℕ → ℕ) (hf : ∀ i, i < vs.length → vs.getD i 0 ≤ f (lo + i)) :
    bandDotAux27 M lo vs qRow ≤
      ∑ m ∈ (Finset.range (M + 1)).filter (fun m => lo ≤ m), f m * qRow.get (M - m) := by
  induction vs generalizing lo with
  | nil => simp [bandDotAux27]
  | cons v vs ih =>
    simp only [bandDotAux27]
    have hrest := ih (lo + 1) (fun i hi => by
      have h1 := hf (i + 1) (by simp; omega)
      simp only [List.getD, List.getElem?_cons_succ] at h1
      rwa [show lo + (i + 1) = lo + 1 + i by omega] at h1)
    by_cases hle : lo ≤ M
    · simp only [hle, ↓reduceIte]
      have hv : v ≤ f lo := by
        have h0 := hf 0 (by simp)
        simpa [List.getD] using h0
      have hsplit : (Finset.range (M + 1)).filter (fun m => lo ≤ m) =
          insert lo ((Finset.range (M + 1)).filter (fun m => lo + 1 ≤ m)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
      have hnm : lo ∉ (Finset.range (M + 1)).filter (fun m => lo + 1 ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsplit, Finset.sum_insert hnm]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hv) hrest
    · simp only [hle, ↓reduceIte, zero_add]
      have hsub : (Finset.range (M + 1)).filter (fun m => lo + 1 ≤ m) ⊆
          (Finset.range (M + 1)).filter (fun m => lo ≤ m) := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
      exact le_trans hrest (Finset.sum_le_sum_of_subset hsub)

private lemma bandDot27_le_spec (tm sp sq M : ℕ) :
    bandDot27 M (pHitStepBand27 tm sp (pAliveRowBand27 tm sp)) (qRowBand27 sq) ≤
      ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * qCountSpec sq (M - m) := by
  unfold bandDot27
  set hRow := pHitStepBand27 tm sp (pAliveRowBand27 tm sp)
  have hf : ∀ i, i < hRow.vals.length → hRow.vals.getD i 0 ≤ pHitSpec tm (sp + 1) (hRow.lo + i) := by
    intro i _
    have hget : hRow.vals.getD i 0 = hRow.get (hRow.lo + i) := by
      unfold BandRow27.get
      have hnot : ¬ (hRow.lo + i < hRow.lo) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hget]
    exact pHitStepBand27_get_le tm sp (hRow.lo + i)
  calc bandDotAux27 M hRow.lo hRow.vals (qRowBand27 sq)
      ≤ ∑ m ∈ (Finset.range (M + 1)).filter (fun m => hRow.lo ≤ m),
          pHitSpec tm (sp + 1) m * (qRowBand27 sq).get (M - m) :=
        bandDotAux27_le_sum M hRow.lo hRow.vals (qRowBand27 sq) (fun m => pHitSpec tm (sp + 1) m) hf
    _ ≤ ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * (qRowBand27 sq).get (M - m) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * qCountSpec sq (M - m) :=
        Finset.sum_le_sum fun m _ => Nat.mul_le_mul_left _ (qRowBand27_get_le sq (M - m))

private lemma qTableRevAcc27_eq (rem sq : ℕ) (acc : List BandRow27) :
    qTableRevAcc27 rem sq (qRowBand27 sq) acc =
      (List.range rem).reverse.map (fun i => qRowBand27 (sq + i + 1)) ++ acc := by
  induction rem generalizing sq acc with
  | zero => simp [qTableRevAcc27]
  | succ rem ih =>
    simp only [qTableRevAcc27]
    have hstep : qStepBand27 sq (qRowBand27 sq) = qRowBand27 (sq + 1) := rfl
    rw [hstep, ih (sq + 1) (qRowBand27 (sq + 1) :: acc)]
    have hrev : (List.range (rem + 1)).reverse =
        ((List.range rem).reverse.map (· + 1)) ++ [0] := by
      rw [List.range_succ_eq_map, List.reverse_cons, List.map_reverse]
    rw [hrev, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    have hpref : (List.range rem).reverse.map (fun i => qRowBand27 (sq + 1 + i + 1)) =
        ((List.range rem).reverse.map (· + 1)).map (fun i => qRowBand27 (sq + i + 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp_apply]
      congr 1; omega
    rw [hpref, show sq + 0 + 1 = sq + 1 by omega]

private lemma fpBandLoop27_le (tm M sp : ℕ) (qs : List ℕ) :
    fpBandLoop27 tm M sp (pAliveRowBand27 tm sp) (qs.map qRowBand27) ≤
      ∑ idx ∈ Finset.range qs.length,
        ∑ m ∈ Finset.range (M + 1),
          pHitSpec tm (sp + idx + 1) m * qCountSpec (qs.getD idx 0) (M - m) := by
  induction qs generalizing sp with
  | nil => simp [fpBandLoop27]
  | cons q qs ih =>
    simp only [List.map_cons, fpBandLoop27, List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    have hp_next : pAliveStepBand27 tm sp (pAliveRowBand27 tm sp) = pAliveRowBand27 tm (sp + 1) := rfl
    rw [hp_next]
    have h1 := bandDot27_le_spec tm sp q M
    have h2 := ih (sp + 1)
    have hshift :
        ∑ idx ∈ Finset.range qs.length,
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm (sp + 1 + idx + 1) m * qCountSpec (qs.getD idx 0) (M - m) =
        ∑ idx ∈ Finset.range qs.length,
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm (sp + (idx + 1) + 1) m * qCountSpec ((q :: qs).getD (idx + 1) 0) (M - m) := by
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun m _ => ?_
      have hidx : sp + 1 + idx + 1 = sp + (idx + 1) + 1 := by omega
      simp only [hidx, List.getD, List.getElem?_cons_succ]
    have h0 :
        ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * qCountSpec q (M - m) =
        ∑ m ∈ Finset.range (M + 1),
          pHitSpec tm (sp + 0 + 1) m * qCountSpec ((q :: qs).getD 0 0) (M - m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [add_zero, List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [hshift] at h2
    rw [h0] at h1
    omega

private def qTable246 : List BandRow27 :=
  qTableRevAcc27 246 0 ⟨0, [1]⟩ []

private lemma qTable246_drop_eq {L : ℕ} (hL1 : 1 ≤ L) (hL246 : L ≤ 246) :
    qTable246.drop (247 - L) =
      ((List.range (L - 1)).reverse.map (fun i => i + 1)).map qRowBand27 := by
  unfold qTable246
  have h0 : (⟨0, [1]⟩ : BandRow27) = qRowBand27 0 := rfl
  rw [h0, qTableRevAcc27_eq 246 0 [], List.append_nil]
  have hmap1 : (List.range 246).reverse.map (fun i => qRowBand27 (0 + i + 1)) =
      ((List.range 246).reverse.map (fun i => i + 1)).map qRowBand27 := by
    rw [List.map_map]; refine List.map_congr_left fun i _ => by simp
  rw [hmap1, ← List.map_drop]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_reverse,
      List.length_range, List.getElem_range]
    omega

private lemma fpBand27_with_table_le_spec (tm L M : ℕ) (hL1 : 1 ≤ L) (hL246 : L ≤ 246) :
    fpBandLoop27 tm M 0 ⟨0, [1]⟩ (qTable246.drop (247 - L)) ≤ fpConvSpec tm L M := by
  rw [qTable246_drop_eq hL1 hL246]
  have hp0 : (⟨0, [1]⟩ : BandRow27) = pAliveRowBand27 tm 0 := rfl
  rw [hp0]
  refine le_trans (fpBandLoop27_le tm M 0 ((List.range (L - 1)).reverse.map (fun i => i + 1))) ?_
  unfold fpConvSpec
  have hlen : ((List.range (L - 1)).reverse.map (fun i => i + 1)).length = L - 1 := by simp
  rw [hlen]
  cases L with
  | zero => omega
  | succ L' =>
    simp only [Nat.add_sub_cancel]
    have heq :
        ∑ idx ∈ Finset.range L',
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm (0 + idx + 1) m *
              qCountSpec (((List.range L').reverse.map (fun i => i + 1)).getD idx 0) (M - m) =
        ∑ sp ∈ Finset.Ico 1 (L' + 1),
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm sp m * qCountSpec (L' + 1 - sp) (M - m) := by
      refine Finset.sum_bij (fun idx _ => idx + 1) ?_ ?_ ?_ ?_
      · intro idx hidx; rw [Finset.mem_range] at hidx; rw [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro sp hsp; rw [Finset.mem_Ico] at hsp; exact ⟨sp - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro idx hidx
        rw [Finset.mem_range] at hidx
        refine Finset.sum_congr rfl fun m _ => ?_
        have hget : ((List.range L').reverse.map (fun i => i + 1)).getD idx 0 = L' + 1 - (idx + 1) := by
          have hlt : idx < ((List.range L').reverse.map (fun i => i + 1)).length := by simp [hidx]
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
          omega
        rw [zero_add, hget]
    exact le_of_eq heq

/-! ### 1/16-Dyadic Summation-by-Parts Schedule (`q16 ≤ 384`, `d ≥ 25` Tail, `C_universal = 94`) -/

private def rBase16 (rem : ℕ) : ℕ :=
  match rem with
  | 0 => 10000
  | 1 => 9577
  | 2 => 9171
  | 3 => 8782
  | 4 => 8409
  | 5 => 8053
  | 6 => 7712
  | 7 => 7385
  | 8 => 7072
  | 9 => 6772
  | 10 => 6485
  | 11 => 6210
  | 12 => 5947
  | 13 => 5694
  | 14 => 5453
  | _ => 5222

/-- Numerator of rational upper bound `rNum16 q16 / rScale16 ≥ 2^{-q16 / 16}` for `q16 ≤ 384`. -/
def rNum16 (q16 : ℕ) : ℕ :=
  rBase16 (q16 % 16) * 2 ^ (24 - q16 / 16)

/-- Common denominator `10000 * 2^24` for all `r16(q16)` (`q16 ≤ 384`). -/
def rScale16 : ℕ := 10000 * 2 ^ 24

/-- Integer milli-threshold `tm16 q16 = ⌈q16 * 1000 / 16⌉ = (q16 * 125 + 1) / 2`. -/
def tm16 (q16 : ℕ) : ℕ := (q16 * 125 + 1) / 2

private noncomputable def rReal16 (q16 : ℕ) : ℝ := (rNum16 q16 : ℝ) / (rScale16 : ℝ)

private lemma rNum16_zero : rNum16 0 = rScale16 := by decide
private lemma rNum16_384 : rNum16 384 = 10000 := by decide

private lemma rReal16_zero : rReal16 0 = 1 := by
  unfold rReal16; rw [rNum16_zero]; have : (rScale16 : ℝ) ≠ 0 := by unfold rScale16; norm_num
  exact div_self this

private lemma rReal16_384 : rReal16 384 = (2 : ℝ) ^ (-(24 : ℤ)) := by
  unfold rReal16 rScale16; rw [rNum16_384]
  push_cast
  norm_num

private lemma rBase16_pow_valid :
    (List.range 16).all (fun r => decide (10000 ^ 16 ≤ rBase16 r ^ 16 * 2 ^ r)) = true := by
  decide +kernel

private lemma two_rpow_neg_sixteenth_le_rReal16 (q16 : ℕ) (hq : q16 ≤ 384) :
    (2 : ℝ) ^ (-((q16 : ℝ) / 16)) ≤ rReal16 q16 := by
  set q := q16 / 16
  set rem := q16 % 16
  have hdiv : q16 = 16 * q + rem := by omega
  have hrem_lt : rem < 16 := Nat.mod_lt q16 (by decide)
  have hq_le : q ≤ 24 := by omega
  have hbase_powN : 10000 ^ 16 ≤ rBase16 rem ^ 16 * 2 ^ rem :=
    of_decide_eq_true (List.all_eq_true.mp rBase16_pow_valid rem (List.mem_range.mpr hrem_lt))
  have hbase_pow : (10000 : ℝ) ^ 16 ≤ (rBase16 rem : ℝ) ^ 16 * (2 : ℝ) ^ rem := by
    exact_mod_cast hbase_powN
  have hbase_rpow : (2 : ℝ) ^ (-((rem : ℝ) / 16)) ≤ (rBase16 rem : ℝ) / 10000 := by
    have hbase_nn : (0 : ℝ) ≤ (rBase16 rem : ℝ) / 10000 := by positivity
    have hpow16 : ((2 : ℝ) ^ (-((rem : ℝ) / 16))) ^ (16 : ℕ) ≤ ((rBase16 rem : ℝ) / 10000) ^ (16 : ℕ) := by
      have hlhs : ((2 : ℝ) ^ (-((rem : ℝ) / 16))) ^ (16 : ℕ) = 1 / (2 : ℝ) ^ rem := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : -((rem : ℝ) / 16) * ((16 : ℕ) : ℝ) = -((rem : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div]
      rw [hlhs, div_pow, div_le_div_iff₀ (pow_pos (by norm_num) rem) (by norm_num : (0 : ℝ) < 10000 ^ 16)]
      linarith only [hbase_pow]
    exact le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) hbase_nn hpow16
  have hsplit : (2 : ℝ) ^ (-((q16 : ℝ) / 16)) =
      (2 : ℝ) ^ (-((rem : ℝ) / 16)) / (2 : ℝ) ^ q := by
    have hqR : -((q16 : ℝ) / 16) = -((rem : ℝ) / 16) + -(q : ℝ) := by
      have : (q16 : ℝ) = 16 * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv
      linarith
    rw [hqR, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (q : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
  have hrReal_eq : rReal16 q16 = ((rBase16 rem : ℝ) / 10000) / (2 : ℝ) ^ q := by
    have hscale_eq : (rScale16 : ℝ) = 10000 * ((2 : ℝ) ^ (24 - q) * (2 : ℝ) ^ q) := by
      have hN : rScale16 = 10000 * (2 ^ (24 - q) * 2 ^ q) := by
        unfold rScale16; rw [← pow_add, show 24 - q + q = 24 by omega]
      exact_mod_cast hN
    have hnum_eq : (rNum16 q16 : ℝ) = (rBase16 rem : ℝ) * (2 : ℝ) ^ (24 - q) := by
      have hN : rNum16 q16 = rBase16 rem * 2 ^ (24 - q) := rfl
      exact_mod_cast hN
    unfold rReal16
    rw [hnum_eq, hscale_eq]
    have hne1 : (2 : ℝ) ^ (24 - q) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne3 : (10000 : ℝ) ≠ 0 := by norm_num
    field_simp [hne1, hne2, hne3]
  rw [hsplit, hrReal_eq]
  exact div_le_div_of_nonneg_right hbase_rpow (by positivity)

private lemma rNum16_step_all :
    (List.range 384).all (fun x => decide (rNum16 (x + 1) ≤ rNum16 x)) = true := by
  decide +kernel

private lemma rNum16_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 384) : rNum16 b ≤ rNum16 a := by
  have hstep : ∀ x : ℕ, x < 384 → rNum16 (x + 1) ≤ rNum16 x := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp rNum16_step_all x (List.mem_range.mpr hx))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have haux : ∀ k : ℕ, a + k ≤ 384 → rNum16 (a + k) ≤ rNum16 a := by
    intro k
    induction k with
    | zero => intro _; exact le_refl _
    | succ k ih =>
      intro hk
      exact le_trans (hstep (a + k) (by omega)) (ih (by omega))
  exact haux k hb

/-- 91-row deduplicated `1/16`-dyadic DP schedule `(q16, L, M, c100)` covering `0 < x ≤ 24`,
certifying `E[excursionPot] ≤ 94` (down from Wave 26A's `105`). -/
def dpSchedule94 : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (  9,   2,   1,      431),
    ( 18,   5,   3,     1468),
    ( 21,   8,   5,     2861),
    ( 28,   5,   3,     2935),
    ( 30,   8,   5,     4005),
    ( 37,   8,   5,     6675),
    ( 40,  13,   8,     9329),
    ( 42,  16,  10,    10692),
    ( 45,  16,  10,    11828),
    ( 46,  16,  10,    12851),
    ( 49,  16,  10,    15017),
    ( 52,  16,  10,    18309),
    ( 54,  24,  15,    20595),
    ( 56,  24,  15,    21751),
    ( 57,  27,  17,    23040),
    ( 58,  27,  17,    24027),
    ( 60,  27,  17,    25213),
    ( 61,  27,  17,    26456),
    ( 62,  27,  17,    28089),
    ( 64,  27,  17,    28999),
    ( 65,  27,  17,    30961),
    ( 66,  27,  17,    32614),
    ( 68,  27,  17,    35056),
    ( 69,  27,  17,    38018),
    ( 70,  35,  22,    39855),
    ( 72,  35,  22,    41507),
    ( 73,  35,  22,    43105),
    ( 74,  35,  22,    45033),
    ( 76,  35,  22,    48046),
    ( 77,  35,  22,    50543),
    ( 80,  46,  29,    55274),
    ( 82,  46,  29,    59015),
    ( 84,  46,  29,    61659),
    ( 85,  46,  29,    64136),
    ( 86,  46,  29,    66905),
    ( 88,  46,  29,    70481),
    ( 89,  46,  29,    72773),
    ( 90,  46,  29,    77105),
    ( 92,  46,  29,    79848),
    ( 93,  54,  34,    84021),
    ( 94,  54,  34,    87092),
    ( 96,  54,  34,    90922),
    ( 98,  54,  34,    98997),
    (100,  62,  39,   104007),
    (102,  62,  39,   111491),
    (104,  62,  39,   116013),
    (106,  73,  46,   123414),
    (108,  73,  46,   127137),
    (110,  73,  46,   135340),
    (112,  73,  46,   140350),
    (114,  73,  46,   150488),
    (116,  73,  46,   156372),
    (118,  81,  51,   168324),
    (120,  92,  58,   173547),
    (122,  92,  58,   183208),
    (124,  92,  58,   188463),
    (126,  92,  58,   199794),
    (128,  92,  58,   206306),
    (130,  92,  58,   219755),
    (132,  92,  58,   227084),
    (136, 100,  63,   250443),
    (140, 119,  75,   274291),
    (144, 119,  75,   295641),
    (148, 119,  75,   320525),
    (152, 119,  75,   349750),
    (156, 138,  87,   375528),
    (160, 138,  87,   404697),
    (164, 138,  87,   438457),
    (168, 146,  92,   476971),
    (172, 165, 104,   510472),
    (176, 165, 104,   547178),
    (180, 184, 116,   588993),
    (184, 184, 116,   627580),
    (188, 184, 116,   671119),
    (192, 184, 116,   720411),
    (200, 211, 133,   822362),
    (208, 230, 145,   929520),
    (216, 230, 145,  1053900),
    (224, 238, 150,  1204556),
    (232, 246, 155,  1380311),
    (240, 246, 155,  1591734),
    (248, 246, 155,  1859158),
    (256, 246, 155,  2187202),
    (272, 246, 155,  3125237),
    (288, 246, 155,  4637093),
    (304, 246, 155,  7136878),
    (320, 246, 155, 11384379),
    (336, 246, 155, 18809190),
    (352, 246, 155, 32171819),
    (368, 246, 155, 56946113),
    (384, 246, 155, 104284669) ]

private def checkDpRow27 (qTab : List BandRow27) (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (q16, L, M, c100) := row
  decide (1 ≤ L ∧ L ≤ 246 ∧ 1586 * M < 1000 * L ∧ 1000 * L ≤ 1586 * (M + 1) ∧
    100 * 1586 ^ M * 1584 ^ (L - M) ≤
      fpBandLoop27 (tm16 q16) M 0 ⟨0, [1]⟩ (qTab.drop (247 - L)) * c100 * 1000 ^ M * 584 ^ (L - M))

private def checkDpSchedule27Fast (rows : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let qTab := qTable246
  rows.all (checkDpRow27 qTab)

private def scheduleWF27 (prevQ : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => decide (prevQ = 384)
  | (q16, _, _, _) :: rest =>
    decide (prevQ < q16 ∧ q16 ≤ 384) && scheduleWF27 q16 rest

private def dpWeightedSum27 (prevQ : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (q16, _, _, c100) :: rest =>
    (rNum16 prevQ - rNum16 q16) * c100 + dpWeightedSum27 q16 rest

private theorem dpSchedule94_rows_valid : dpSchedule94.all (checkDpRow27 qTable246) = true := by
  change checkDpSchedule27Fast dpSchedule94 = true
  decide +kernel

private theorem dpSchedule94_wf : scheduleWF27 0 dpSchedule94 = true := by
  decide +kernel

private theorem dpSchedule94_weighted_sum_le :
    dpWeightedSum27 0 dpSchedule94 ≤ 9355 * rScale16 := by
  decide +kernel

private noncomputable def schedWordSum27 (S K : ℕ) (b : Fin S → Bool) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℝ
  | _, [] => 0
  | prevQ, (q16, _, _, _) :: rest =>
    (rReal16 prevQ - rReal16 q16) * (if b ∈ DiscLevel S K (tm16 q16) then 1 else 0) +
      schedWordSum27 S K b q16 rest

private noncomputable def schedLevelSum27 (S K : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℝ
  | _, [] => 0
  | prevQ, (q16, _, _, _) :: rest =>
    (rReal16 prevQ - rReal16 q16) * ((K : ℝ) * ((DiscLevel S K (tm16 q16)).card : ℝ)) +
      schedLevelSum27 S K q16 rest

private lemma sum_schedWordSum27 (S K prevQ : ℕ) (sched : List (ℕ × ℕ × ℕ × ℕ)) :
    (K : ℝ) * ∑ b ∈ CompBin S K, schedWordSum27 S K b prevQ sched =
      schedLevelSum27 S K prevQ sched := by
  induction sched generalizing prevQ with
  | nil => simp [schedWordSum27, schedLevelSum27]
  | cons row rest ih =>
    rcases row with ⟨q16, L, M, c100⟩
    simp only [schedWordSum27, schedLevelSum27, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    rw [ih q16]
    congr 1
    have hcard : ∑ b ∈ CompBin S K, (if b ∈ DiscLevel S K (tm16 q16) then (1 : ℝ) else 0) =
        ((DiscLevel S K (tm16 q16)).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 2
      ext b
      simp only [DiscLevel, Finset.mem_filter, and_iff_right_iff_imp]
      intro hb; exact hb.1
    rw [hcard]; ring

private lemma schedLevelSum27_le_weighted {S K : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (prevQ : ℕ) (sched : List (ℕ × ℕ × ℕ × ℕ))
    (hwf : scheduleWF27 prevQ sched = true)
    (hvalid : sched.all (checkDpRow27 qTable246) = true) :
    schedLevelSum27 S K prevQ sched ≤
      ((dpWeightedSum27 prevQ sched : ℝ) / (100 * (rScale16 : ℝ))) *
        (Nat.choose (S - 1) (K - 1) : ℝ) := by
  induction sched generalizing prevQ with
  | nil => simp [schedLevelSum27, dpWeightedSum27]
  | cons row rest ih =>
    rcases row with ⟨q16, L, M, c100⟩
    simp only [scheduleWF27, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    have hrow := hvalid.1
    simp only [checkDpRow27, decide_eq_true_eq] at hrow
    rcases hrow with ⟨hL1, hL246, hLM_lo, hLM_hi, hband_cert⟩
    have hfp_le := fpBand27_with_table_le_spec (tm16 q16) L M hL1 hL246
    have hspec_cert : 100 * 1586 ^ M * 1584 ^ (L - M) ≤
        fpConvSpec (tm16 q16) L M * c100 * 1000 ^ M * 584 ^ (L - M) :=
      le_trans hband_cert
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfp_le)))
    have hlevel := first_passage_level_bound hK hlo hhi hLM_lo hLM_hi hspec_cert
    have hmono : rNum16 q16 ≤ rNum16 prevQ := rNum16_mono (le_of_lt hwf.1.1) hwf.1.2
    have hdiff_eq : rReal16 prevQ - rReal16 q16 =
        ((rNum16 prevQ - rNum16 q16 : ℕ) : ℝ) / (rScale16 : ℝ) := by
      unfold rReal16
      rw [← sub_div, Nat.cast_sub hmono]
    have hdiff_nn : 0 ≤ rReal16 prevQ - rReal16 q16 := by rw [hdiff_eq]; positivity
    have hhead : (rReal16 prevQ - rReal16 q16) * ((K : ℝ) * ((DiscLevel S K (tm16 q16)).card : ℝ)) ≤
        ((((rNum16 prevQ - rNum16 q16) * c100 : ℕ) : ℝ) / (100 * (rScale16 : ℝ))) *
          (Nat.choose (S - 1) (K - 1) : ℝ) := by
      calc (rReal16 prevQ - rReal16 q16) * ((K : ℝ) * ((DiscLevel S K (tm16 q16)).card : ℝ))
          ≤ (rReal16 prevQ - rReal16 q16) * (((c100 : ℝ) / 100) * (Nat.choose (S - 1) (K - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlevel hdiff_nn
        _ = ((((rNum16 prevQ - rNum16 q16) * c100 : ℕ) : ℝ) / (100 * (rScale16 : ℝ))) *
              (Nat.choose (S - 1) (K - 1) : ℝ) := by
            rw [hdiff_eq, Nat.cast_mul]; ring
    have htail := ih q16 hwf.2 hvalid.2
    simp only [schedLevelSum27, dpWeightedSum27, Nat.cast_add, add_div, add_mul]
    linarith only [hhead, htail]

private lemma schedWordSum27_nonneg (S K prevQ : ℕ) (b : Fin S → Bool)
    (sched : List (ℕ × ℕ × ℕ × ℕ)) (hwf : scheduleWF27 prevQ sched = true) :
    0 ≤ schedWordSum27 S K b prevQ sched := by
  induction sched generalizing prevQ with
  | nil => simp [schedWordSum27]
  | cons row rest ih =>
    rcases row with ⟨q16, L, M, c100⟩
    simp only [scheduleWF27, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hmono : rNum16 q16 ≤ rNum16 prevQ := rNum16_mono (le_of_lt hwf.1.1) hwf.1.2
    have hmonoR : (rNum16 q16 : ℝ) ≤ (rNum16 prevQ : ℝ) := by exact_mod_cast hmono
    have hdiff_nn : 0 ≤ rReal16 prevQ - rReal16 q16 := by
      unfold rReal16; rw [← sub_div]; exact div_nonneg (by linarith only [hmonoR]) (by positivity)
    have h1 : 0 ≤ (rReal16 prevQ - rReal16 q16) * (if b ∈ DiscLevel S K (tm16 q16) then (1 : ℝ) else 0) :=
      mul_nonneg hdiff_nn (by split_ifs <;> norm_num)
    have h2 := ih q16 hwf.2
    simp only [schedWordSum27]; linarith only [h1, h2]

private lemma schedWordSum27_ge_of_le_24 {S K : ℕ} (hS : 0 < S) (hK : 1 ≤ K)
    (b : Fin S → Bool) (hb : b ∈ CompBin S K)
    (prevQ : ℕ) (hprev_le : prevQ ≤ 384)
    (hgt : prevQ = 0 ∨ ((tm16 prevQ : ℤ) * (K : ℤ) < 1000 * maxBinDisc S K b))
    (sched : List (ℕ × ℕ × ℕ × ℕ)) (hwf : scheduleWF27 prevQ sched = true)
    (hle24 : 1000 * maxBinDisc S K b ≤ ((tm16 384 : ℕ) : ℤ) * (K : ℤ)) :
    (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) - rReal16 384 ≤
      schedWordSum27 S K b prevQ sched := by
  induction sched generalizing prevQ with
  | nil =>
    simp only [scheduleWF27, decide_eq_true_eq] at hwf
    subst hwf
    rcases hgt with h0 | hgt'
    · omega
    · linarith only [hgt', hle24]
  | cons row rest ih =>
    rcases row with ⟨q16, L, M, c100⟩
    simp only [scheduleWF27, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hmono : rNum16 q16 ≤ rNum16 prevQ := rNum16_mono (le_of_lt hwf.1.1) hwf.1.2
    have hmonoR : (rNum16 q16 : ℝ) ≤ (rNum16 prevQ : ℝ) := by exact_mod_cast hmono
    have hdiff_nn : 0 ≤ rReal16 prevQ - rReal16 q16 := by
      unfold rReal16; rw [← sub_div]; exact div_nonneg (by linarith only [hmonoR]) (by positivity)
    by_cases hmem : 1000 * maxBinDisc S K b ≤ ((tm16 q16 : ℕ) : ℤ) * (K : ℤ)
    · have hb_in : b ∈ DiscLevel S K (tm16 q16) := by
        simp only [DiscLevel, Finset.mem_filter]; exact ⟨hb, hmem⟩
      have hrest_eq : ∀ q0 : ℕ, ∀ rs : List (ℕ × ℕ × ℕ × ℕ),
          scheduleWF27 q0 rs = true →
          1000 * maxBinDisc S K b ≤ ((tm16 q0 : ℕ) : ℤ) * (K : ℤ) →
          schedWordSum27 S K b q0 rs = rReal16 q0 - rReal16 384 := by
        intro q0 rs
        induction rs generalizing q0 with
        | nil =>
          intro hwf0 _; simp only [scheduleWF27, decide_eq_true_eq] at hwf0
          subst hwf0; simp [schedWordSum27]
        | cons r0 rs' ihr =>
          rcases r0 with ⟨q', _, _, _⟩
          intro hwf0 hle0
          simp only [scheduleWF27, Bool.and_eq_true, decide_eq_true_eq] at hwf0
          have htm_le : tm16 q0 ≤ tm16 q' := by
            unfold tm16; omega
          have hle' : 1000 * maxBinDisc S K b ≤ ((tm16 q' : ℕ) : ℤ) * (K : ℤ) := by
            have : ((tm16 q0 : ℕ) : ℤ) * (K : ℤ) ≤ ((tm16 q' : ℕ) : ℤ) * (K : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast htm_le) (by positivity)
            exact le_trans hle0 this
          have hmem' : b ∈ DiscLevel S K (tm16 q') := by
            simp only [DiscLevel, Finset.mem_filter]; exact ⟨hb, hle'⟩
          simp only [schedWordSum27, hmem', ↓reduceIte, mul_one]
          rw [ihr q' hwf0.2 hle']; ring
      have hsum_eq : schedWordSum27 S K b prevQ ((q16, L, M, c100) :: rest) =
          rReal16 prevQ - rReal16 384 := by
        simp only [schedWordSum27, hb_in, ↓reduceIte, mul_one]
        rw [hrest_eq q16 rest hwf.2 hmem]; ring
      rw [hsum_eq]
      have hpow_le : (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) ≤ rReal16 prevQ := by
        rcases hgt with rfl | hgt'
        · rw [rReal16_zero]
          have hmax_nn : (0 : ℤ) ≤ maxBinDisc S K b := by
            rw [maxBinDisc_eq_sup' hS]
            have h0 : binDisc S K b 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
            rw [← h0]
            exact Finset.le_sup' (f := fun j : Fin S => binDisc S K b j.1) (Finset.mem_univ ⟨0, hS⟩)
          have hdiv_nn : 0 ≤ (maxBinDisc S K b : ℝ) / (K : ℝ) :=
            div_nonneg (by exact_mod_cast hmax_nn) (by positivity)
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr hdiv_nn)
          simpa using this
        · have htm_ge : (prevQ : ℝ) / 16 ≤ (tm16 prevQ : ℝ) / 1000 := by
            have hN : prevQ * 1000 ≤ tm16 prevQ * 16 := by unfold tm16; omega
            have hR : (prevQ : ℝ) * 1000 ≤ (tm16 prevQ : ℝ) * 16 := by exact_mod_cast hN
            linarith
          have hgtR : ((tm16 prevQ : ℕ) : ℝ) * (K : ℝ) < 1000 * (maxBinDisc S K b : ℝ) := by
            exact_mod_cast hgt'
          have hKR : (0 : ℝ) < (K : ℝ) := by positivity
          have hdiv_ge : (prevQ : ℝ) / 16 ≤ (maxBinDisc S K b : ℝ) / (K : ℝ) := by
            have h1 : (tm16 prevQ : ℝ) / 1000 < (maxBinDisc S K b : ℝ) / (K : ℝ) := by
              rw [div_lt_div_iff₀ (by norm_num) hKR]; linarith only [hgtR]
            linarith only [htm_ge, h1]
          exact le_trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hdiv_ge))
            (two_rpow_neg_sixteenth_le_rReal16 prevQ hprev_le)
      linarith only [hpow_le]
    · have hgt_q : ((tm16 q16 : ℕ) : ℤ) * (K : ℤ) < 1000 * maxBinDisc S K b := by omega
      have hrec := ih q16 hwf.1.2 (Or.inr hgt_q) hwf.2
      simp only [schedWordSum27]
      have hterm_nn : 0 ≤ (rReal16 prevQ - rReal16 q16) *
          (if b ∈ DiscLevel S K (tm16 q16) then (1 : ℝ) else 0) :=
        mul_nonneg hdiff_nn (by split_ifs <;> norm_num)
      linarith only [hterm_nn, hrec]

private lemma geom_pow2_tail27_eq (d0 S : ℕ) (hd0 : 1 ≤ d0) (hS : d0 ≤ S) :
    (∑ d ∈ Finset.Icc d0 S, (2 : ℝ) ^ (-(d : ℤ))) + (2 : ℝ) ^ (-(S : ℤ)) =
      (2 : ℝ) ^ (-((d0 - 1 : ℕ) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hS
  induction k with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
    have hstep : (2 : ℝ) ^ (-(d0 : ℤ)) + (2 : ℝ) ^ (-(d0 : ℤ)) = (2 : ℝ) ^ (-((d0 - 1 : ℕ) : ℤ)) := by
      have h1 : (-((d0 - 1 : ℕ) : ℤ)) = (-(d0 : ℤ)) + 1 := by omega
      rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    exact hstep
  | succ k ih =>
    have hsplit : Finset.Icc d0 (d0 + (k + 1)) = insert (d0 + (k + 1)) (Finset.Icc d0 (d0 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : d0 + (k + 1) ∉ Finset.Icc d0 (d0 + k) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnm]
    have hstep : (2 : ℝ) ^ (-((d0 + (k + 1) : ℕ) : ℤ)) + (2 : ℝ) ^ (-((d0 + (k + 1) : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((d0 + k : ℕ) : ℤ)) := by
      have h1 : (-((d0 + k : ℕ) : ℤ)) = (-((d0 + (k + 1) : ℕ) : ℤ)) + 1 := by omega
      rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    linarith only [ih (by omega), hstep]

private lemma analytic_tail25_sum_le (S : ℕ) :
    ∑ d ∈ Finset.Icc 25 S, (1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d ≤ 34 / 100 := by
  let g : ℕ → ℝ := fun d => (1800 : ℝ) * (5 / 2 : ℝ) * ((d : ℝ) + 3 / 2) * ((3 : ℝ) / 5) ^ d
  have hdiff : ∀ d : ℕ, (1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d = g d - g (d + 1) := by
    intro d; dsimp only [g]; rw [pow_succ]; push_cast; ring
  by_cases hS : S < 25
  · have hemp : Finset.Icc 25 S = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; norm_num
  · have hle : 25 ≤ S := by omega
    have htel : ∀ k : ℕ, ∑ d ∈ Finset.Icc 25 (25 + k), (1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d =
        g 25 - g (25 + k + 1) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
        exact hdiff 25
      | succ k ih =>
        have hsplit : Finset.Icc 25 (25 + (k + 1)) =
            insert (25 + (k + 1)) (Finset.Icc 25 (25 + k)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : 25 + (k + 1) ∉ Finset.Icc 25 (25 + k) := by simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnm, ih, hdiff (25 + (k + 1))]
        have hidx : 25 + k + 1 = 25 + (k + 1) := by omega
        rw [hidx]; ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [htel k]
    have hg_nn : 0 ≤ g (25 + k + 1) := by dsimp only [g]; positivity
    have hg25 : g 25 ≤ 34 / 100 := by dsimp only [g]; norm_num
    linarith only [hg_nn, hg25]

/-- **Pillar 2 Flagship (`excursionPot_sum_le_94` — Sharpened Universal Constant `C_universal = 94`):**
Upgrades Wave 26A's `excursionPot_sum_le_105` from `105` down to **`94`** on the exact same
Collatz corridor `1586 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K` (reusing `first_passage_level_bound`
and `tail_level_bound` directly from Wave 26A):
`∑ b ∈ CompBin S K, excursionPot S K b ≤ 94 * Nat.choose (S - 1) (K - 1)`. -/
theorem excursionPot_sum_le_94 {S K : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) :
    ∑ b ∈ CompBin S K, excursionPot S K b ≤
      (94 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hS : 0 < S := by omega
  have hK1 : 1 ≤ K := by omega
  have hKS : K ≤ S := by omega
  rw [sum_excursionPot_eq_mul_sum_maxDisc hK1 hKS]
  have hpt : ∀ b ∈ CompBin S K,
      (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) ≤
        schedWordSum27 S K b 0 dpSchedule94 +
        (∑ d ∈ Finset.Icc 25 S,
          (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0)) +
        (2 : ℝ) ^ (-(S : ℤ)) := by
    intro b hb
    have hmax_le_SK : maxBinDisc S K b ≤ (S : ℤ) * (K : ℤ) := by
      rw [maxBinDisc_eq_sup' hS]
      refine Finset.sup'_le _ _ fun j _ => ?_
      unfold binDisc
      have h1 : (j.1 : ℤ) ≤ (S : ℤ) := by exact_mod_cast le_of_lt j.2
      have h2 : (0 : ℤ) ≤ (onesBefore b j.1 : ℤ) * (S : ℤ) := by positivity
      have h3 : (j.1 : ℤ) * (K : ℤ) ≤ (S : ℤ) * (K : ℤ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith only [h2, h3]
    by_cases hle24 : 1000 * maxBinDisc S K b ≤ ((tm16 384 : ℕ) : ℤ) * (K : ℤ)
    · have hdp := schedWordSum27_ge_of_le_24 hS hK1 b hb 0 (by decide) (Or.inl rfl)
        dpSchedule94 dpSchedule94_wf hle24
      have htm384 : tm16 384 = 24000 := by decide
      have htail_all : ∑ d ∈ Finset.Icc 25 S,
          (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) =
          ∑ d ∈ Finset.Icc 25 S, (2 : ℝ) ^ (-(d : ℤ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        have hmem : b ∈ DiscLevel S K (1000 * d) := by
          simp only [DiscLevel, Finset.mem_filter]
          refine ⟨hb, ?_⟩
          have h1 : ((tm16 384 : ℕ) : ℤ) * (K : ℤ) ≤ ((1000 * d : ℕ) : ℤ) * (K : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show tm16 384 ≤ 1000 * d by omega))
              (by positivity)
          exact le_trans hle24 h1
        simp only [hmem, ↓reduceIte, mul_one]
      rw [htail_all]
      have hgeom := geom_pow2_tail27_eq 25 S (by decide) (by omega)
      have hr384_eq : (2 : ℝ) ^ (-((25 - 1 : ℕ) : ℤ)) = rReal16 384 := by
        rw [rReal16_384]; norm_num
      rw [hr384_eq] at hgeom
      linarith only [hdp, hgeom]
    · have hdp_nn := schedWordSum27_nonneg S K 0 b dpSchedule94 dpSchedule94_wf
      have htm384 : tm16 384 = 24000 := by decide
      rw [htm384] at hle24
      have hmax_pos : (24 : ℤ) * (K : ℤ) < maxBinDisc S K b := by
        push_cast at hle24; omega
      set mN : ℕ := (maxBinDisc S K b).toNat
      have hmN_eq : (mN : ℤ) = maxBinDisc S K b := Int.toNat_of_nonneg (by omega)
      set d0 : ℕ := (mN + K - 1) / K
      have hd0_lo : 25 ≤ d0 := by
        have : 24 * K < mN := by omega
        have : 25 * K ≤ mN + K - 1 := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr this
      have hd0_hi : d0 ≤ S := by
        have hmN_le : mN ≤ S * K := by omega
        have hlt_S1 : mN + K - 1 < (S + 1) * K := by rw [Nat.add_mul, one_mul]; omega
        have : (mN + K - 1) / K < S + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_S1
        omega
      have h_le_d0 : mN ≤ d0 * K := by
        have hrem : K * d0 + (mN + K - 1) % K = mN + K - 1 := Nat.div_add_mod (mN + K - 1) K
        have hlt : (mN + K - 1) % K < K := Nat.mod_lt (mN + K - 1) (by omega : 0 < K)
        have hcomm : d0 * K = K * d0 := mul_comm d0 K
        omega
      have h_gt_prev : (d0 - 1) * K < mN := by
        have hrem : K * d0 + (mN + K - 1) % K = mN + K - 1 := Nat.div_add_mod (mN + K - 1) K
        have hlt : (mN + K - 1) % K < K := Nat.mod_lt (mN + K - 1) (by omega : 0 < K)
        have hprev : (d0 - 1) * K + K = K * d0 := by
          have : (d0 - 1 + 1) * K = d0 * K := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d0)]
          rw [Nat.add_mul, one_mul] at this
          rw [this, mul_comm]
        omega
      have htail_ge : ∑ d ∈ Finset.Icc d0 S, (2 : ℝ) ^ (-(d : ℤ)) ≤
          ∑ d ∈ Finset.Icc 25 S,
            (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) := by
        have hsub : Finset.Icc d0 S ⊆ Finset.Icc 25 S := fun d hd => by
          rw [Finset.mem_Icc] at hd ⊢; omega
        calc ∑ d ∈ Finset.Icc d0 S, (2 : ℝ) ^ (-(d : ℤ))
            = ∑ d ∈ Finset.Icc d0 S,
                (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              rw [Finset.mem_Icc] at hd
              have hmem : b ∈ DiscLevel S K (1000 * d) := by
                simp only [DiscLevel, Finset.mem_filter]
                refine ⟨hb, ?_⟩
                have h1 : mN ≤ d * K := le_trans h_le_d0 (Nat.mul_le_mul_right K hd.1)
                have h1Z : (mN : ℤ) ≤ (d : ℤ) * (K : ℤ) := by exact_mod_cast h1
                rw [hmN_eq] at h1Z
                have hcast : ((1000 * d : ℕ) : ℤ) = 1000 * (d : ℤ) := by push_cast; rfl
                rw [hcast]; linarith only [h1Z]
              simp only [hmem, ↓reduceIte, mul_one]
          _ ≤ ∑ d ∈ Finset.Icc 25 S,
                (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by
                apply mul_nonneg (by positivity); split_ifs <;> norm_num
      have hgeom := geom_pow2_tail27_eq d0 S (by omega) (by omega)
      have hpow_le : (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) ≤
          (2 : ℝ) ^ (-((d0 - 1 : ℕ) : ℤ)) := by
        rw [← Real.rpow_intCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hgtR : ((d0 - 1 : ℕ) : ℝ) * (K : ℝ) < (mN : ℝ) := by exact_mod_cast h_gt_prev
        have hmNR : (mN : ℝ) = (maxBinDisc S K b : ℝ) := by exact_mod_cast hmN_eq
        rw [hmNR] at hgtR
        have hKR : (0 : ℝ) < (K : ℝ) := by positivity
        have hdiv : ((d0 - 1 : ℕ) : ℝ) < (maxBinDisc S K b : ℝ) / (K : ℝ) :=
          (lt_div_iff₀ hKR).mpr hgtR
        simp only [Int.cast_neg, Int.cast_natCast]
        linarith only [hdiv]
      linarith only [hdp_nn, htail_ge, hgeom, hpow_le]
  have hsum_all := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity : (0 : ℝ) ≤ (K : ℝ))
  simp only [Finset.sum_add_distrib, mul_add] at hsum_all
  have hpart1 : (K : ℝ) * ∑ b ∈ CompBin S K, schedWordSum27 S K b 0 dpSchedule94 ≤
      (9355 / 100 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [sum_schedWordSum27]
    have h1 := schedLevelSum27_le_weighted hK hlo hhi 0 dpSchedule94 dpSchedule94_wf dpSchedule94_rows_valid
    have h2 : (dpWeightedSum27 0 dpSchedule94 : ℝ) / (100 * (rScale16 : ℝ)) ≤ 9355 / 100 := by
      have hN : (dpWeightedSum27 0 dpSchedule94 : ℝ) ≤ (9355 * rScale16 : ℕ) := by
        exact_mod_cast dpSchedule94_weighted_sum_le
      push_cast at hN
      have hden : (0 : ℝ) < 100 * (rScale16 : ℝ) := by unfold rScale16; norm_num
      rw [div_le_iff₀ hden]; linarith only [hN]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hpart2 : (K : ℝ) * ∑ b ∈ CompBin S K,
      ∑ d ∈ Finset.Icc 25 S,
        (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) ≤
      (34 / 100 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.Icc 25 S,
        (K : ℝ) * ∑ b ∈ CompBin S K,
          (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) ≤
        ((1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [← Finset.mul_sum]
      have hcard : ∑ b ∈ CompBin S K, (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) =
          ((DiscLevel S K (1000 * d)).card : ℝ) := by
        rw [Finset.sum_boole]; congr 2; ext b
        simp only [DiscLevel, Finset.mem_filter, and_iff_right_iff_imp]
        intro hb; exact hb.1
      rw [hcard]
      have htl := tail_level_bound hK1 hlo hhi d (by omega)
      have hmul : (2 : ℝ) ^ (-(d : ℤ)) * ((K : ℝ) * ((DiscLevel S K (1000 * d)).card : ℝ)) ≤
          (2 : ℝ) ^ (-(d : ℤ)) *
            ((1800 : ℝ) * (d : ℝ) * ((6 : ℝ) / 5) ^ d * (Nat.choose (S - 1) (K - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left htl (by positivity)
      have hpow_id : (2 : ℝ) ^ (-(d : ℤ)) * ((6 : ℝ) / 5) ^ d = ((3 : ℝ) / 5) ^ d := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]; norm_num
      calc (K : ℝ) * ((2 : ℝ) ^ (-(d : ℤ)) * ((DiscLevel S K (1000 * d)).card : ℝ))
          = (2 : ℝ) ^ (-(d : ℤ)) * ((K : ℝ) * ((DiscLevel S K (1000 * d)).card : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (-(d : ℤ)) *
              ((1800 : ℝ) * (d : ℝ) * ((6 : ℝ) / 5) ^ d * (Nat.choose (S - 1) (K - 1) : ℝ)) := hmul
        _ = (1800 : ℝ) * (d : ℝ) * ((2 : ℝ) ^ (-(d : ℤ)) * ((6 : ℝ) / 5) ^ d) *
              (Nat.choose (S - 1) (K - 1) : ℝ) := by ring
        _ = ((1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
            rw [hpow_id]
    calc ∑ d ∈ Finset.Icc 25 S,
            (K : ℝ) * ∑ b ∈ CompBin S K,
              (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0)
        ≤ ∑ d ∈ Finset.Icc 25 S,
            ((1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) * (Nat.choose (S - 1) (K - 1) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ d ∈ Finset.Icc 25 S, (1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) *
            (Nat.choose (S - 1) (K - 1) : ℝ) := by rw [← Finset.sum_mul]
      _ ≤ (34 / 100 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right (analytic_tail25_sum_le S) (by positivity)
  have hpart3 : (K : ℝ) * ∑ _b ∈ CompBin S K, (2 : ℝ) ^ (-(S : ℤ)) ≤
      (1 / 10 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [Finset.sum_const, compBin_card hK1 hKS, nsmul_eq_mul]
    have hK_le : 10 * K ≤ 2 ^ S := by
      have h1 : K < 2 ^ K := Nat.lt_two_pow_self
      have h2 : K + 4 ≤ S := by omega
      have h3 : 2 ^ (K + 4) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) h2
      rw [pow_add] at h3; omega
    have hK_leR : (K : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) ≤ 1 / 10 := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : ((10 * K : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hK_le
      push_cast at this; linarith only [this]
    calc (K : ℝ) * ((Nat.choose (S - 1) (K - 1) : ℝ) * (2 : ℝ) ^ (-(S : ℤ)))
        = ((K : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) * (Nat.choose (S - 1) (K - 1) : ℝ) := by ring
      _ ≤ (1 / 10 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hK_leR (by positivity)
  have hch_nn : (0 : ℝ) ≤ (Nat.choose (S - 1) (K - 1) : ℝ) := by positivity
  linarith only [hsum_all, hpart1, hpart2, hpart3, hch_nn]

/-- **Sharpened Markov Typical-Word Exclusion (`markov_typical_word_exclusion_94`):**
Upgrades Wave 26A's `105 / T` Markov bound to `94 / T` on the exact same Collatz corridor. -/
theorem markov_typical_word_exclusion_94 {S K : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    {T : ℝ} (hT : 0 < T) :
    ((1 : ℝ) - 94 / T) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
      ((ExcludedCompBin S K T).card : ℝ) ∧
    ((1 : ℝ) - (94 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
      ((ExcludedValidCompBin S K T).card : ℝ) := by
  have hK1 : 1 ≤ K := by omega
  have hKS : K < S := by omega
  have havg := excursionPot_sum_le_94 hK hlo hhi
  let Surv := (CompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hsurv_bound : T * (Surv.card : ℝ) ≤ (94 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    calc T * (Surv.card : ℝ)
        = ∑ _b ∈ Surv, T := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ Surv, excursionPot S K b := by
          refine Finset.sum_le_sum fun b hb => ?_
          simp only [Surv, Finset.mem_filter, not_lt] at hb
          exact hb.2
      _ ≤ ∑ b ∈ CompBin S K, excursionPot S K b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => by
            unfold excursionPot; exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
      _ ≤ (94 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := havg
  have hsurv_le : (Surv.card : ℝ) ≤ (94 / T) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]
    linarith only [hsurv_bound]
  have hpart_comp : (ExcludedCompBin S K T).card + Surv.card = Nat.choose (S - 1) (K - 1) := by
    unfold ExcludedCompBin
    rw [Finset.card_filter_add_card_filter_not, compBin_card hK1 (le_of_lt hKS)]
  have hpart_compR : ((ExcludedCompBin S K T).card : ℝ) + (Surv.card : ℝ) =
      (Nat.choose (S - 1) (K - 1) : ℝ) := by exact_mod_cast hpart_comp
  refine ⟨by linarith only [hpart_compR, hsurv_le], ?_⟩
  let SurvValid := (ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hsub_valid : SurvValid ⊆ Surv := by
    intro b hb
    simp only [SurvValid, Surv, Finset.mem_filter] at hb ⊢
    have hvb := (mem_validCompBin_iff (by omega)).mp hb.1
    exact ⟨(mem_compBin_iff (by omega)).mpr ⟨hvb.1, hvb.2.1⟩, hb.2⟩
  have hsv_le : (SurvValid.card : ℝ) ≤ (Surv.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_valid
  have hpart_valid : (ExcludedValidCompBin S K T).card + SurvValid.card = Nat.choose (S - 2) (K - 1) := by
    unfold ExcludedValidCompBin
    rw [Finset.card_filter_add_card_filter_not, validCompBin_card hK1 hKS]
  have hpart_validR : ((ExcludedValidCompBin S K T).card : ℝ) + (SurvValid.card : ℝ) =
      (Nat.choose (S - 2) (K - 1) : ℝ) := by exact_mod_cast hpart_valid
  have hrel : (S - K) * Nat.choose (S - 1) (K - 1) = (S - 1) * Nat.choose (S - 2) (K - 1) := by
    have h1 : S - 1 = (S - 2) + 1 := by omega
    have h2 : S - K = ((S - 2) + 1) - (K - 1) := by omega
    rw [h1, h2]
    have hsym1 := Nat.choose_symm (show K - 1 ≤ (S - 2) + 1 by omega)
    have hsym2 := Nat.choose_symm (show K - 1 ≤ S - 2 by omega)
    rw [← hsym1, ← hsym2]
    have hsucc := Nat.add_one_mul_choose_eq (S - 2) ((S - 2) - (K - 1))
    have hidx : (S - 2) - (K - 1) + 1 = (S - 2) + 1 - (K - 1) := by omega
    rw [hidx] at hsucc
    linarith only [hsucc]
  have hrelR : ((S - K : ℕ) : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) =
      ((S - 1 : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by exact_mod_cast hrel
  have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
  have hchoose_eq : (Nat.choose (S - 1) (K - 1) : ℝ) =
      (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hSKpos)]; linarith only [hrelR]
  have hsv_bound : (SurvValid.card : ℝ) ≤
      (94 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    calc (SurvValid.card : ℝ)
        ≤ (Surv.card : ℝ) := hsv_le
      _ ≤ (94 / T) * (Nat.choose (S - 1) (K - 1) : ℝ) := hsurv_le
      _ = (94 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
          rw [hchoose_eq]; ring
  linarith only [hpart_validR, hsv_bound]

end SharpenedUniversalConstant

/-! ## Section 4: Upgraded Test-14 Exclusions on Frozen `Collatz.iter` (`q_11..q_15` Unconditional & `q_21..q_37` Under `RawFloor 71`) -/

section UpgradedTest14Exclusions

/-- Verified 42-digit upper bound for `10^42 * log 2`. -/
def log2Hi42 : ℕ := 693147180559945309417232121458176568075501

/-- Verified 42-digit lower bound for `10^42 * log 3`. -/
def log3Lo42 : ℕ := 1098612288668109691395245236922525704647490

private theorem log2Hi42_valid : log2Hi 46 52 40 ≤ 10000 * log2Hi42 := by
  decide +kernel

private theorem log3Lo42_valid : 10000 * log3Lo42 ≤ log3Lo 46 52 40 := by
  decide +kernel

/-- Complementary 42-digit upper bound on `Real.log 2` and lower bound on `Real.log 3`
(complementing Wave 26A's `log_two_three_enclosure_42`), plus `Real.log 2 ≤ 7 / 10`. -/
theorem log_two_three_enclosure_42_upper :
    Real.log 2 ≤ (log2Hi42 : ℝ) / (10 : ℝ) ^ 42 ∧
    (log3Lo42 : ℝ) / (10 : ℝ) ^ 42 ≤ Real.log 3 ∧
    Real.log 2 ≤ 7 / 10 := by
  obtain ⟨_, h2hi, h3lo, _⟩ := log_two_three_enclosure 46 52 40
  have h10_42 : (0 : ℝ) < (10 : ℝ) ^ 42 := by positivity
  have h10_46 : (10 : ℝ) ^ 46 = (10000 : ℝ) * (10 : ℝ) ^ 42 := by norm_num
  have h2u : Real.log 2 ≤ (log2Hi42 : ℝ) / (10 : ℝ) ^ 42 := by
    have hN : (log2Hi 46 52 40 : ℝ) ≤ ((10000 * log2Hi42 : ℕ) : ℝ) := by exact_mod_cast log2Hi42_valid
    push_cast at hN
    rw [le_div_iff₀ h10_42]
    linarith only [h2hi, hN, h10_46]
  have h3l : (log3Lo42 : ℝ) / (10 : ℝ) ^ 42 ≤ Real.log 3 := by
    have hN : ((10000 * log3Lo42 : ℕ) : ℝ) ≤ (log3Lo 46 52 40 : ℝ) := by exact_mod_cast log3Lo42_valid
    push_cast at hN
    rw [div_le_iff₀ h10_42]
    linarith only [h3lo, hN, h10_46]
  have h710 : (log2Hi42 : ℝ) / (10 : ℝ) ^ 42 ≤ 7 / 10 := by
    unfold log2Hi42; norm_num
  exact ⟨h2u, h3l, le_trans h2u h710⟩

/-- Clean dyadic bridge from the exponential tail: whenever `5 * k2 ≤ T`,
`Real.exp (-(7 / 50) * T) ≤ (2 : ℝ) ^ (-(k2 : ℤ))` (using `Real.log 2 ≤ 7 / 10`). -/
lemma exp_neg_seven_fiftieths_le_two_zpow {T : ℝ} {k2 : ℕ} (hk : 5 * (k2 : ℝ) ≤ T) :
    Real.exp (-(7 / 50 : ℝ) * T) ≤ (2 : ℝ) ^ (-(k2 : ℤ)) := by
  have hlog2 : Real.log 2 ≤ 7 / 10 := log_two_three_enclosure_42_upper.2.2
  have hexp_le : -(7 / 50 : ℝ) * T ≤ -((k2 : ℝ) * Real.log 2) := by
    have h1 : (k2 : ℝ) * Real.log 2 ≤ (k2 : ℝ) * (7 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith only [hk, h1]
  calc Real.exp (-(7 / 50 : ℝ) * T)
      ≤ Real.exp (-((k2 : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr hexp_le
    _ = (Real.exp ((k2 : ℝ) * Real.log 2))⁻¹ := Real.exp_neg _
    _ = ((2 : ℝ) ^ k2)⁻¹ := by
        rw [mul_comm (k2 : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    _ = (2 : ℝ) ^ (-(k2 : ℤ)) := by rw [zpow_neg, zpow_natCast]

/-- Surviving fraction `≤ 1 / 10 ^ E` packaging for unconditional frozen `Collatz.iter` cycles. -/
def UnconditionalPow10Exclusion (K S E : ℕ) : Prop :=
  let T : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  3 ^ K < 2 ^ S ∧
  (((CompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) * (10 : ℝ) ^ E ≤
    (Nat.choose (S - 1) (K - 1) : ℝ) ∧
  (((ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) * (10 : ℝ) ^ E ≤
    (Nat.choose (S - 2) (K - 1) : ℝ) ∧
  (∀ b ∈ ExcludedCompBin S K T, ∀ n L : ℕ, ¬ RealizesBinWord S K n L b)

/-- Surviving fraction `≤ 1 / 10 ^ E` packaging for `RawFloor B` frozen `Collatz.iter` cycles. -/
def RawFloorPow10Exclusion (B K S E : ℕ) : Prop :=
  let T : ℝ := 3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  3 ^ K < 2 ^ S ∧
  (((CompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) * (10 : ℝ) ^ E ≤
    (Nat.choose (S - 1) (K - 1) : ℝ) ∧
  (((ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) * (10 : ℝ) ^ E ≤
    (Nat.choose (S - 2) (K - 1) : ℝ) ∧
  (RawFloor B → ∀ b ∈ ExcludedCompBin S K T, ∀ n L : ℕ, ¬ RealizesBinWord S K n L b)

/-- Compact `O(1)`-size pure-`ℕ` certificate proving surviving fraction `≤ 1 / 10 ^ (3 * m)` on BOTH
`CompBin S K` and `ValidCompBin S K` without ever materializing `10 ^ (3 * m)` in memory! -/
def ExpPow10Cert (K S xFloor k2 b m : ℕ) : Prop :=
  16 ≤ K ∧
  1584 * K ≤ 1000 * S ∧
  1000 * S ≤ 1585 * K ∧
  K * log3Hi42 < S * log2Lo42 ∧
  1 ≤ xFloor ∧
  let gN := S * log2Lo42 - K * log3Hi42
  5 * k2 * (10 ^ 42 + gN) ≤ 3 * xFloor * gN ∧
  9 * S ^ 3 * (S - 1) ^ 2 ≤ 2 ^ (2 * b) * (S - K) ^ 2 ∧
  10 * m + b ≤ k2

instance (K S xFloor k2 b m : ℕ) : Decidable (ExpPow10Cert K S xFloor k2 b m) := by
  unfold ExpPow10Cert; infer_instance

private lemma exp_pow10_of_cert {K S xFloor k2 b m : ℕ}
    (hc : ExpPow10Cert K S xFloor k2 b m) :
    let T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
    3 ^ K < 2 ^ S ∧
    (((CompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) * (10 : ℝ) ^ (3 * m) ≤
      (Nat.choose (S - 1) (K - 1) : ℝ) ∧
    (((ValidCompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) * (10 : ℝ) ^ (3 * m) ≤
      (Nat.choose (S - 2) (K - 1) : ℝ) := by
  rcases hc with ⟨hK, hlo, hhi, hg_pos, hx1, hk2_cert, hb_cert, hm_cert⟩
  set gN := S * log2Lo42 - K * log3Hi42
  have hgN_pos : 0 < gN := by omega
  obtain ⟨h32, hD_ge⟩ := two_pow_sub_three_pow_div_ge hg_pos
  set T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  have h5k2_le_T : 5 * (k2 : ℝ) ≤ T := by
    have hden_pos : (0 : ℝ) < (10 : ℝ) ^ 42 + (gN : ℝ) := by positivity
    have hN : 5 * (k2 : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ 3 * (xFloor : ℝ) * (gN : ℝ) := by
      have h0 : ((5 * k2 * (10 ^ 42 + gN) : ℕ) : ℝ) ≤ ((3 * xFloor * gN : ℕ) : ℝ) := by
        exact_mod_cast hk2_cert
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    have hT0 : 5 * (k2 : ℝ) ≤ 3 * (xFloor : ℝ) * (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ)) := by
      rw [le_div_iff₀ hden_pos]; exact hN
    have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ 3 * (xFloor : ℝ))
    have hT0_le_T : 3 * (xFloor : ℝ) * (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ T := by
      dsimp only [T]
      linarith only [hmul,
        mul_div_assoc (3 * (xFloor : ℝ)) (gN : ℝ) ((10 : ℝ) ^ 42 + (gN : ℝ)),
        mul_div_assoc (3 * (xFloor : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S)]
    exact le_trans hT0 hT0_le_T
  have hexp_le : Real.exp (-(7 / 50 : ℝ) * T) ≤ (2 : ℝ) ^ (-(k2 : ℤ)) :=
    exp_neg_seven_fiftieths_le_two_zpow h5k2_le_T
  have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
  have hpref_valid : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ b := by
    have hsq : ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))) ^ 2 ≤
        ((2 : ℝ) ^ b) ^ 2 := by
      have hS_nn : (0 : ℝ) ≤ (S : ℝ) := by positivity
      have hsqrt_sq : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_nn
      have hL : ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))) ^ 2 =
          (9 * (S : ℝ) ^ 3 * ((S - 1 : ℕ) : ℝ) ^ 2) / ((S - K : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, hsqrt_sq]; ring
      have hR : ((2 : ℝ) ^ b) ^ 2 = (2 : ℝ) ^ (2 * b) := by rw [← pow_mul, mul_comm]
      rw [hL, hR, div_le_iff₀ (pow_pos hSKpos 2)]
      have h0 : ((9 * S ^ 3 * (S - 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (2 * b) * (S - K) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hb_cert
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hpref_comp : 3 * (S : ℝ) * Real.sqrt (S : ℝ) ≤ (2 : ℝ) ^ b := by
    have hge1 : (1 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) := by
      rw [one_le_div hSKpos]
      exact_mod_cast (show S - K ≤ S - 1 by omega)
    calc 3 * (S : ℝ) * Real.sqrt (S : ℝ)
        = (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
      _ ≤ (2 : ℝ) ^ b := hpref_valid
  have h10_le_2 : (10 : ℝ) ^ (3 * m) ≤ (2 : ℝ) ^ (10 * m) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10) m
  have h2_cancel : (2 : ℝ) ^ b * (2 : ℝ) ^ (-(k2 : ℤ)) * (10 : ℝ) ^ (3 * m) ≤ 1 := by
    calc (2 : ℝ) ^ b * (2 : ℝ) ^ (-(k2 : ℤ)) * (10 : ℝ) ^ (3 * m)
        ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ (-(k2 : ℤ)) * (2 : ℝ) ^ (10 * m) :=
          mul_le_mul_of_nonneg_left h10_le_2 (by positivity)
      _ = (2 : ℝ) ^ (10 * m + b) / (2 : ℝ) ^ k2 := by
          rw [zpow_neg, zpow_natCast, pow_add]; field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_cert
  obtain ⟨htailC, htailV⟩ := excursionPot_exponential_tail hK hlo hhi T
  refine ⟨h32, ?_, ?_⟩
  · calc (((CompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) * (10 : ℝ) ^ (3 * m)
        ≤ ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
            (Nat.choose (S - 1) (K - 1) : ℝ)) * (10 : ℝ) ^ (3 * m) :=
          mul_le_mul_of_nonneg_right htailC (by positivity)
      _ = ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) * (10 : ℝ) ^ (3 * m)) *
            (Nat.choose (S - 1) (K - 1) : ℝ) := by ring
      _ ≤ ((2 : ℝ) ^ b * (2 : ℝ) ^ (-(k2 : ℤ)) * (10 : ℝ) ^ (3 * m)) *
            (Nat.choose (S - 1) (K - 1) : ℝ) := by
          have h1 := mul_le_mul hpref_comp hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ ≤ 1 * (Nat.choose (S - 1) (K - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right h2_cancel (by positivity)
      _ = (Nat.choose (S - 1) (K - 1) : ℝ) := one_mul _
  · calc (((ValidCompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) * (10 : ℝ) ^ (3 * m)
        ≤ ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
            (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ)) *
            (10 : ℝ) ^ (3 * m) :=
          mul_le_mul_of_nonneg_right htailV (by positivity)
      _ = (((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))) *
            Real.exp (-(7 / 50 : ℝ) * T) * (10 : ℝ) ^ (3 * m)) *
            (Nat.choose (S - 2) (K - 1) : ℝ) := by ring
      _ ≤ ((2 : ℝ) ^ b * (2 : ℝ) ^ (-(k2 : ℤ)) * (10 : ℝ) ^ (3 * m)) *
            (Nat.choose (S - 2) (K - 1) : ℝ) := by
          have h1 := mul_le_mul hpref_valid hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ ≤ 1 * (Nat.choose (S - 2) (K - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right h2_cancel (by positivity)
      _ = (Nat.choose (S - 2) (K - 1) : ℝ) := one_mul _

private lemma unconditional_pow10_of_cert {K S k2 b m : ℕ}
    (hc : ExpPow10Cert K S 6174023681 k2 b m) :
    UnconditionalPow10Exclusion K S (3 * m) := by
  obtain ⟨h32, hC, hV⟩ := exp_pow10_of_cert hc
  refine ⟨h32, hC, hV, fun w hw n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hw
  have hlo := (realizesBinWord_excursionPot_lower hw.1 hreal).2.1
  linarith only [hw.2, hlo]

private lemma rawFloor_pow10_of_cert {B K S k2 b m : ℕ} (hB1 : 1 ≤ B)
    (hc : ExpPow10Cert K S (2 ^ B + 1) k2 b m) :
    RawFloorPow10Exclusion B K S (3 * m) := by
  obtain ⟨h32, hC, hV⟩ := exp_pow10_of_cert hc
  refine ⟨h32, hC, hV, fun hRB w hw n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hw
  have hlo := (realizesBinWord_excursionPot_lower hw.1 hreal).2.2 B hB1 hRB
  linarith only [hw.2, hlo]

/-- Exact rational exponential-tail certificate (for moderate `k2` such as unconditional `q_15`,
certifying `CompBin ≥ pNum / pDen` and `ValidCompBin ≥ vNum / vDen`). -/
def ExpTailRationalCert (K S xFloor k2 pNum pDen vNum vDen : ℕ) : Prop :=
  16 ≤ K ∧
  1584 * K ≤ 1000 * S ∧
  1000 * S ≤ 1585 * K ∧
  K * log3Hi42 < S * log2Lo42 ∧
  1 ≤ xFloor ∧
  0 < pDen ∧ pNum ≤ pDen ∧
  0 < vDen ∧ vNum ≤ vDen ∧
  let gN := S * log2Lo42 - K * log3Hi42
  5 * k2 * (10 ^ 42 + gN) ≤ 3 * xFloor * gN ∧
  9 * S ^ 3 * pDen ^ 2 ≤ (pDen - pNum) ^ 2 * 2 ^ (2 * k2) ∧
  9 * S ^ 3 * (S - 1) ^ 2 * vDen ^ 2 ≤ (vDen - vNum) ^ 2 * (S - K) ^ 2 * 2 ^ (2 * k2)

instance (K S xFloor k2 pNum pDen vNum vDen : ℕ) :
    Decidable (ExpTailRationalCert K S xFloor k2 pNum pDen vNum vDen) := by
  unfold ExpTailRationalCert; infer_instance

private lemma unconditional_exptail_rational_of_cert {K S k2 pNum pDen vNum vDen : ℕ}
    (hc : ExpTailRationalCert K S 6174023681 k2 pNum pDen vNum vDen) :
    UnconditionalTypicalExclusion K S pNum pDen vNum vDen := by
  rcases hc with ⟨hK, hlo, hhi, hg_pos, _, hpDen, hpLe, hvDen, hvLe, hk2_cert, hP_cert, hV_cert⟩
  have hK1 : 1 ≤ K := by omega
  have hKS : K < S := by omega
  set gN := S * log2Lo42 - K * log3Hi42
  obtain ⟨h32, hD_ge⟩ := two_pow_sub_three_pow_div_ge hg_pos
  set T : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  have h5k2_le_T : 5 * (k2 : ℝ) ≤ T := by
    have hden_pos : (0 : ℝ) < (10 : ℝ) ^ 42 + (gN : ℝ) := by positivity
    have hN : 5 * (k2 : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ 3 * (6174023681 : ℝ) * (gN : ℝ) := by
      have h0 : ((5 * k2 * (10 ^ 42 + gN) : ℕ) : ℝ) ≤ ((3 * 6174023681 * gN : ℕ) : ℝ) := by
        exact_mod_cast hk2_cert
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    have hT0 : 5 * (k2 : ℝ) ≤ 3 * (6174023681 : ℝ) * (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ)) := by
      rw [le_div_iff₀ hden_pos]; exact hN
    have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ 3 * (6174023681 : ℝ))
    have hT0_le_T : 3 * (6174023681 : ℝ) * (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ T := by
      dsimp only [T]
      linarith only [hmul,
        mul_div_assoc (3 * (6174023681 : ℝ)) (gN : ℝ) ((10 : ℝ) ^ 42 + (gN : ℝ)),
        mul_div_assoc (3 * (6174023681 : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S)]
    exact le_trans hT0 hT0_le_T
  have hexp_le : Real.exp (-(7 / 50 : ℝ) * T) ≤ (2 : ℝ) ^ (-(k2 : ℤ)) :=
    exp_neg_seven_fiftieths_le_two_zpow h5k2_le_T
  obtain ⟨htailC, htailV⟩ := excursionPot_exponential_tail hK hlo hhi T
  have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
  have hpDenR : (0 : ℝ) < (pDen : ℝ) := by exact_mod_cast hpDen
  have hvDenR : (0 : ℝ) < (vDen : ℝ) := by exact_mod_cast hvDen
  have hsurvC_frac : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (2 : ℝ) ^ (-(k2 : ℤ)) ≤
      1 - (pNum : ℝ) / (pDen : ℝ) := by
    have hrhs_eq : 1 - (pNum : ℝ) / (pDen : ℝ) = ((pDen - pNum : ℕ) : ℝ) / (pDen : ℝ) := by
      rw [Nat.cast_sub hpLe]; field_simp [ne_of_gt hpDenR]
    rw [hrhs_eq]
    have hsq : ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (2 : ℝ) ^ (-(k2 : ℤ))) ^ 2 ≤
        (((pDen - pNum : ℕ) : ℝ) / (pDen : ℝ)) ^ 2 := by
      have hsqrt_sq : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt (by positivity)
      have hL : ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (2 : ℝ) ^ (-(k2 : ℤ))) ^ 2 =
          (9 * (S : ℝ) ^ 3) / (2 : ℝ) ^ (2 * k2) := by
        rw [mul_pow, mul_pow, mul_pow, hsqrt_sq, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k2 2]
        ring
      rw [hL, div_pow, div_le_div_iff₀ (by positivity) (pow_pos hpDenR 2)]
      have h0 : ((9 * S ^ 3 * pDen ^ 2 : ℕ) : ℝ) ≤ (((pDen - pNum) ^ 2 * 2 ^ (2 * k2) : ℕ) : ℝ) := by
        exact_mod_cast hP_cert
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hsurvV_frac : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (2 : ℝ) ^ (-(k2 : ℤ)) *
      (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) ≤ 1 - (vNum : ℝ) / (vDen : ℝ) := by
    have hrhs_eq : 1 - (vNum : ℝ) / (vDen : ℝ) = ((vDen - vNum : ℕ) : ℝ) / (vDen : ℝ) := by
      rw [Nat.cast_sub hvLe]; field_simp [ne_of_gt hvDenR]
    rw [hrhs_eq]
    have hsq : ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (2 : ℝ) ^ (-(k2 : ℤ)) *
        (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))) ^ 2 ≤ (((vDen - vNum : ℕ) : ℝ) / (vDen : ℝ)) ^ 2 := by
      have hsqrt_sq : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt (by positivity)
      have hL : ((3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (2 : ℝ) ^ (-(k2 : ℤ)) *
          (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))) ^ 2 =
          (9 * (S : ℝ) ^ 3 * ((S - 1 : ℕ) : ℝ) ^ 2) / (((S - K : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k2)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, hsqrt_sq, zpow_neg, zpow_natCast, inv_pow,
            ← pow_mul, mul_comm k2 2]
        field_simp [ne_of_gt hSKpos]; ring
      rw [hL, div_pow, div_le_div_iff₀ (mul_pos (pow_pos hSKpos 2) (by positivity)) (pow_pos hvDenR 2)]
      have h0 : ((9 * S ^ 3 * (S - 1) ^ 2 * vDen ^ 2 : ℕ) : ℝ) ≤
          (((vDen - vNum) ^ 2 * (S - K) ^ 2 * 2 ^ (2 * k2) : ℕ) : ℝ) := by
        exact_mod_cast hV_cert
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
      linarith only [h0]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hpartC : ((ExcludedCompBin S K T).card : ℝ) +
      (((CompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) =
      (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hN : (ExcludedCompBin S K T).card +
        ((CompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card =
        Nat.choose (S - 1) (K - 1) := by
      unfold ExcludedCompBin
      rw [Finset.card_filter_add_card_filter_not, compBin_card hK1 (le_of_lt hKS)]
    exact_mod_cast hN
  have hpartV : ((ExcludedValidCompBin S K T).card : ℝ) +
      (((ValidCompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) =
      (Nat.choose (S - 2) (K - 1) : ℝ) := by
    have hN : (ExcludedValidCompBin S K T).card +
        ((ValidCompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card =
        Nat.choose (S - 2) (K - 1) := by
      unfold ExcludedValidCompBin
      rw [Finset.card_filter_add_card_filter_not, validCompBin_card hK1 hKS]
    exact_mod_cast hN
  have hC_bound : ((pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
      ((ExcludedCompBin S K T).card : ℝ) := by
    have h1 : (((CompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) ≤
        (1 - (pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
      refine le_trans htailC (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact le_trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hsurvC_frac
    linarith only [hpartC, h1]
  have hV_bound : ((vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
      ((ExcludedValidCompBin S K T).card : ℝ) := by
    have h1 : (((ValidCompBin S K).filter (fun w => ¬ excursionPot S K w < T)).card : ℝ) ≤
        (1 - (vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
      refine le_trans htailV (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 3 * (S : ℝ) * Real.sqrt (S : ℝ)))
        (by positivity : (0 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))
      exact le_trans hmul hsurvV_frac
    linarith only [hpartV, h1]
  refine ⟨h32, hC_bound, hV_bound, fun w hw n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hw
  have hlo := (realizesBinWord_excursionPot_lower hw.1 hreal).2.1
  linarith only [hw.2, hlo]

/-- Pure-`ℕ` certificate for `C_universal = 94` Markov exclusion (used for new record `q_37`). -/
def TypicalExclusionCert94 (K S xFloor pNum pDen vNum vDen : ℕ) : Prop :=
  1586 ≤ K ∧
  1584 * K ≤ 1000 * S ∧
  1000 * S ≤ 1585 * K ∧
  K * log3Hi42 < S * log2Lo42 ∧
  1 ≤ xFloor ∧
  0 < pDen ∧ pNum ≤ pDen ∧
  0 < vDen ∧ vNum ≤ vDen ∧
  let gN := S * log2Lo42 - K * log3Hi42
  94 * pDen * (10 ^ 42 + gN) ≤ (pDen - pNum) * (3 * xFloor * gN) ∧
  (vNum = 0 ∨ 94 * (S - 1) * vDen * (10 ^ 42 + gN) ≤ (vDen - vNum) * (S - K) * (3 * xFloor * gN))

instance (K S xFloor pNum pDen vNum vDen : ℕ) :
    Decidable (TypicalExclusionCert94 K S xFloor pNum pDen vNum vDen) := by
  unfold TypicalExclusionCert94; infer_instance

private lemma rawFloor_markov94_of_cert {B K S pNum pDen vNum vDen : ℕ} (hB1 : 1 ≤ B)
    (hc : TypicalExclusionCert94 K S (2 ^ B + 1) pNum pDen vNum vDen) :
    RawFloorTypicalExclusion B K S pNum pDen vNum vDen := by
  rcases hc with ⟨hK, hlo, hhi, hg_pos, _, hpDen, hpLe, hvDen, hvLe, hcertP, hcertV⟩
  set gN := S * log2Lo42 - K * log3Hi42
  have hgN_pos : 0 < gN := by omega
  obtain ⟨h32, hD_ge⟩ := two_pow_sub_three_pow_div_ge hg_pos
  set xFloor := 2 ^ B + 1
  set T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  set T0 : ℝ := 3 * (xFloor : ℝ) * (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))
  have hT0_pos : 0 < T0 := by dsimp only [T0, xFloor]; positivity
  have hT0_le_T : T0 ≤ T := by
    dsimp only [T0, T]
    have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ 3 * (xFloor : ℝ))
    linarith only [hmul,
      mul_div_assoc (3 * (xFloor : ℝ)) (gN : ℝ) ((10 : ℝ) ^ 42 + (gN : ℝ)),
      mul_div_assoc (3 * (xFloor : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S)]
  have hT_pos : 0 < T := lt_of_lt_of_le hT0_pos hT0_le_T
  obtain ⟨hmkP, hmkV⟩ := markov_typical_word_exclusion_94 hK hlo hhi hT_pos
  have h94_le : 94 / T ≤ 94 / T0 :=
    div_le_div_of_nonneg_left (by norm_num) hT0_pos hT0_le_T
  have hfracP : (pNum : ℝ) / (pDen : ℝ) ≤ 1 - 94 / T := by
    have hpDenR : (0 : ℝ) < (pDen : ℝ) := by exact_mod_cast hpDen
    have h3xg : (0 : ℝ) < 3 * (xFloor : ℝ) * (gN : ℝ) := by dsimp only [xFloor]; positivity
    have hsubP : ((pDen - pNum : ℕ) : ℝ) = (pDen : ℝ) - (pNum : ℝ) := Nat.cast_sub hpLe
    have hN0 : ((94 * pDen * (10 ^ 42 + gN) : ℕ) : ℝ) ≤
        (((pDen - pNum) * (3 * xFloor * gN) : ℕ) : ℝ) := by exact_mod_cast hcertP
    have hN : 94 * (pDen : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤
        ((pDen : ℝ) - (pNum : ℝ)) * (3 * (xFloor : ℝ) * (gN : ℝ)) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hsubP] at hN0
      linarith only [hN0]
    have h94_T0 : 94 / T0 ≤ 1 - (pNum : ℝ) / (pDen : ℝ) := by
      have hT0_inv : 94 / T0 = 94 * ((10 : ℝ) ^ 42 + (gN : ℝ)) / (3 * (xFloor : ℝ) * (gN : ℝ)) := by
        dsimp only [T0]; rw [div_div_eq_mul_div]
      rw [hT0_inv, show 1 - (pNum : ℝ) / (pDen : ℝ) = ((pDen : ℝ) - (pNum : ℝ)) / (pDen : ℝ) by
        field_simp [ne_of_gt hpDenR], div_le_div_iff₀ h3xg hpDenR]
      linarith only [hN]
    linarith only [h94_le, h94_T0]
  have hvalid_bound : ((vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
      ((ExcludedValidCompBin S K T).card : ℝ) := by
    rcases hcertV with rfl | hcertV
    · simp
    · have hvDenR : (0 : ℝ) < (vDen : ℝ) := by exact_mod_cast hvDen
      have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
      have h3xg : (0 : ℝ) < 3 * (xFloor : ℝ) * (gN : ℝ) := by dsimp only [xFloor]; positivity
      have hsubV : ((vDen - vNum : ℕ) : ℝ) = (vDen : ℝ) - (vNum : ℝ) := Nat.cast_sub hvLe
      have hN0 : ((94 * (S - 1) * vDen * (10 ^ 42 + gN) : ℕ) : ℝ) ≤
          (((vDen - vNum) * (S - K) * (3 * xFloor * gN) : ℕ) : ℝ) := by exact_mod_cast hcertV
      have hN' : 94 * ((S - 1 : ℕ) : ℝ) * (vDen : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤
          ((vDen : ℝ) - (vNum : ℝ)) * ((S - K : ℕ) : ℝ) * (3 * (xFloor : ℝ) * (gN : ℝ)) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hsubV] at hN0
        linarith only [hN0]
      have h94_T0 : (94 / T0) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) ≤
          1 - (vNum : ℝ) / (vDen : ℝ) := by
        have hLHS : (94 / T0) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) =
            (94 * ((S - 1 : ℕ) : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ))) /
              (((S - K : ℕ) : ℝ) * (3 * (xFloor : ℝ) * (gN : ℝ))) := by
          dsimp only [T0]
          have hne1 : (10 : ℝ) ^ 42 + (gN : ℝ) ≠ 0 := by positivity
          field_simp [hne1, ne_of_gt h3xg, ne_of_gt hSKpos]
        rw [hLHS, show 1 - (vNum : ℝ) / (vDen : ℝ) = ((vDen : ℝ) - (vNum : ℝ)) / (vDen : ℝ) by
          field_simp [ne_of_gt hvDenR], div_le_div_iff₀ (mul_pos hSKpos h3xg) hvDenR]
        linarith only [hN']
      have hmono : (94 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) ≤
          (94 / T0) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h94_le (by positivity)) (le_of_lt hSKpos)
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hmono, h94_T0]) (by positivity)) hmkV
  refine ⟨h32, le_trans (mul_le_mul_of_nonneg_right hfracP (by positivity)) hmkP, hvalid_bound,
    fun hRB w hw n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hw
  have hlo := (realizesBinWord_excursionPot_lower hw.1 hreal).2.2 B hB1 hRB
  linarith only [hw.2, hlo]

/-- **Pillar 3A Flagship (`wave27a_unconditional_exponential_exclusions` — Exponential Unconditional
Test-14 Upgrades Across `q_11 .. q_15` on Frozen `Collatz.iter`!):**
Unconditionally on frozen `Collatz.iter` (`x_min ≥ 6,174,023,681`), our Lyapunov exponential tail
(`λ = 7/50`) dramatically upgrades every Wave 26A unconditional target:
- **`q_11 = (79335, 125743)`**: surviving fraction `≤ 10^{-4050}` (both `CompBin` & `ValidCompBin`, up from `0.16%`);
- **`q_13 = (190537, 301994)`**: surviving fraction `≤ 10^{-60}` (both `CompBin` & `ValidCompBin`, up from `8.8%` / `23.9%`);
- **`q_13 + q_11 = (269872, 427737)` (non-convergent)**: surviving fraction `≤ 10^{-4110}`;
- **`q_15 = (10781274, 17087915)`**: **`≥ 99.39%`** of `CompBin` AND **`≥ 98.36%`** of valley-anchored
  `ValidCompBin` (up from `53.5%` / `0%` in Wave 26A — first unconditional Test-14 pass on `ValidCompBin` at `q_15`!);
- **`q_15 + q_13 = (10971811, 17389909)` (non-convergent)**: surviving fraction `≤ 10^{-72}`. -/
theorem wave27a_unconditional_exponential_exclusions :
    UnconditionalPow10Exclusion 79335 125743 4050 ∧
    UnconditionalPow10Exclusion 190537 301994 60 ∧
    UnconditionalPow10Exclusion 269872 427737 4110 ∧
    UnconditionalTypicalExclusion 10781274 17087915 9939 10000 9836 10000 ∧
    UnconditionalPow10Exclusion 10971811 17389909 72 := by
  refine ⟨unconditional_pow10_of_cert (k2 := 13575) (b := 29) (m := 1350) (by decide +kernel),
          unconditional_pow10_of_cert (k2 := 238) (b := 31) (m := 20) (by decide +kernel),
          unconditional_pow10_of_cert (k2 := 13814) (b := 32) (m := 1370) (by decide +kernel),
          unconditional_exptail_rational_of_cert (k2 := 45) (by decide +kernel),
          unconditional_pow10_of_cert (k2 := 284) (b := 40) (m := 24) (by decide +kernel)⟩

/-- **Pillar 3B Flagship (`wave27a_barina_exponential_and_q37_exclusions` — Exponential Crush on
`q_21..q_35` & NEW RECORD Convergent Test-14 Pass at `q_37` = 4.64 Quintillion Odd Steps!):**
Under `RawFloor 71` (`x_min ≥ 2^71 + 1`):
- **`q_21` (`6.58B`)**: surviving fraction `≤ 10^{-4,302,459,600}`;
- **`q_21 + q_22` (Hercher `72.0B`)**: surviving fraction `≤ 10^{-2,342,199,600}`;
- **`q_23` (Hercher `137.5B`)**: surviving fraction `≤ 10^{-381,939,900}`;
- **`q_25` (`5.40T`)**: surviving fraction `≤ 10^{-28,020,300}`;
- **`q_27` (`11.57T`)**: surviving fraction `≤ 10^{-5,481,000}`;
- **`q_29` (`431T`)**: surviving fraction `≤ 10^{-566,700}`;
- **`q_31` (`5.75Q`)**: surviving fraction `≤ 10^{-45,150}`;
- **`q_33` (`130.4Q`)**: surviving fraction `≤ 10^{-732}`;
- **`q_35` (`397.5Q`)**: surviving fraction `≤ 10^{-36}` (up from `9.8%` in Wave 26A!);
- **`q_37 + q_35` (`5.03 quintillion`, non-convergent)**: surviving fraction `≤ 10^{-45}`;
- **`q_37 = (4,640,282,259,296,926,456, 7,354,673,373,747,273,033)` (`4.64 QUINTILLION` odd steps!)**:
  **`≥ 50.7% > 50%`** of ALL `Nat.choose (S - 1) (K - 1)` parity words excluded via `C_universal = 94`
  (**NEW RECORD convergent passing Test 14, 11.6× past Wave 26A's `q_35`!**). -/
theorem wave27a_barina_exponential_and_q37_exclusions :
    RawFloorPow10Exclusion 71 6586818670 10439860591 4302459600 ∧
    RawFloorPow10Exclusion 71 72057431991 114208327604 2342199600 ∧
    RawFloorPow10Exclusion 71 137528045312 217976794617 381939900 ∧
    RawFloorPow10Exclusion 71 5409303924479 8573543875303 28020300 ∧
    RawFloorPow10Exclusion 71 11571718688839 18340740190704 5481000 ∧
    RawFloorPow10Exclusion 71 431166034846567 683381996816440 566700 ∧
    RawFloorPow10Exclusion 71 5750934602875680 9115015689657667 45150 ∧
    RawFloorPow10Exclusion 71 130441933147714940 206745572560704147 732 ∧
    RawFloorPow10Exclusion 71 397560349370386783 630118245525664765 36 ∧
    RawFloorPow10Exclusion 71 5037842608667313239 7984791619272937798 45 ∧
    RawFloorTypicalExclusion 71 4640282259296926456 7354673373747273033 507 1000 0 1 := by
  have h71 : 1 ≤ (71 : ℕ) := by decide
  refine ⟨rawFloor_pow10_of_cert h71 (k2 := 14341532314) (b := 53) (m := 1434153200) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 7807332803) (b := 59) (m := 780733200) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 1273133292) (b := 60) (m := 127313300) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 93401953) (b := 68) (m := 9340100) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 18270858) (b := 70) (m := 1827000) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 1889578) (b := 77) (m := 188900) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 150675) (b := 83) (m := 15050) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 2540) (b := 90) (m := 244) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 214) (b := 92) (m := 12) (by decide +kernel),
          rawFloor_pow10_of_cert h71 (k2 := 253) (b := 98) (m := 15) (by decide +kernel),
          rawFloor_markov94_of_cert h71 (by decide +kernel)⟩

end UpgradedTest14Exclusions

/-! ## Section 5: Linear-Threshold (`T = ε K`) Exponential Entropy Drop & Honest Dual-Vise Wall -/

section LinearEntropyDropAndHonestWall

/-- **Pillar 4A Flagship (`wave27a_linear_excursion_entropy_drop` — Squeezing the Dual Vise at
Linear Threshold `T = ε K`):**
For EVERY `(K, S)` in the Collatz corridor `16 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K` and EVERY
linear threshold `T = ε * K` (`ε > 0`), letting `Surv := {b ∈ CompBin S K : ε * K ≤ excursionPot S K b}`:
1. **Exact exponential bound:**
   `(Surv.card : ℝ) ≤ (3 * S * Real.sqrt S) * Real.exp (-(7 / 50) * ε * K) * Nat.choose (S - 1) (K - 1)`;
2. **Pure exponential entropy drop (half-rate absorption):** whenever `3 * S * Real.sqrt S ≤ exp ((7/100) * ε * K)`,
   `(Surv.card : ℝ) ≤ Real.exp (-(7 / 100) * ε * K) * Nat.choose (S - 1) (K - 1)` — strictly
   decreasing the exponential growth rate per odd step by at least `(7 / 100) * ε > 0` below `H_full(S/K)`;
3. **Exact per-step log-entropy drop:** whenever `Surv.Nonempty`,
   `Real.log (Surv.card) / K ≤ Real.log (Nat.choose (S - 1) (K - 1)) / K - (7 / 50) * ε + Real.log (3 * S * Real.sqrt S) / K`. -/
theorem wave27a_linear_excursion_entropy_drop {S K : ℕ} (hK : 16 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    {ε : ℝ} (_hε : 0 < ε) :
    let Surv := (CompBin S K).filter (fun b => ¬ excursionPot S K b < ε * (K : ℝ))
    ((Surv.card : ℝ) ≤
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * ε * (K : ℝ)) *
        (Nat.choose (S - 1) (K - 1) : ℝ)) ∧
    ((3 * (S : ℝ) * Real.sqrt (S : ℝ) ≤ Real.exp ((7 / 100 : ℝ) * ε * (K : ℝ))) →
      (Surv.card : ℝ) ≤
        Real.exp (-(7 / 100 : ℝ) * ε * (K : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ)) ∧
    (Surv.Nonempty →
      Real.log (Surv.card : ℝ) / (K : ℝ) ≤
        Real.log (Nat.choose (S - 1) (K - 1) : ℝ) / (K : ℝ) - (7 / 50 : ℝ) * ε +
          Real.log (3 * (S : ℝ) * Real.sqrt (S : ℝ)) / (K : ℝ)) := by
  dsimp only
  set Surv := (CompBin S K).filter (fun b => ¬ excursionPot S K b < ε * (K : ℝ))
  have h1 : (Surv.card : ℝ) ≤
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * ε * (K : ℝ)) *
        (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have htail := (excursionPot_exponential_tail hK hlo hhi (ε * (K : ℝ))).1
    have harg : -(7 / 50 : ℝ) * (ε * (K : ℝ)) = -(7 / 50 : ℝ) * ε * (K : ℝ) := by ring
    rwa [harg] at htail
  refine ⟨h1, ?_, ?_⟩
  · intro habsorb
    have hprod : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * ε * (K : ℝ)) ≤
        Real.exp (-(7 / 100 : ℝ) * ε * (K : ℝ)) := by
      calc (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * ε * (K : ℝ))
          ≤ Real.exp ((7 / 100 : ℝ) * ε * (K : ℝ)) * Real.exp (-(7 / 50 : ℝ) * ε * (K : ℝ)) :=
            mul_le_mul_of_nonneg_right habsorb (le_of_lt (Real.exp_pos _))
        _ = Real.exp ((7 / 100 : ℝ) * ε * (K : ℝ) + -(7 / 50 : ℝ) * ε * (K : ℝ)) :=
            (Real.exp_add _ _).symm
        _ = Real.exp (-(7 / 100 : ℝ) * ε * (K : ℝ)) := by congr 1; ring
    exact le_trans h1 (mul_le_mul_of_nonneg_right hprod (by positivity))
  · intro hne
    have hcard_pos : (0 : ℝ) < (Surv.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hch_pos : (0 : ℝ) < (Nat.choose (S - 1) (K - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show K - 1 ≤ S - 1 by omega)
    have hpref_pos : (0 : ℝ) < 3 * (S : ℝ) * Real.sqrt (S : ℝ) := by
      have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
      have hsqrt_pos : 0 < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hSpos
      positivity
    have hlog := Real.log_le_log hcard_pos h1
    rw [Real.log_mul (ne_of_gt (mul_pos hpref_pos (Real.exp_pos _))) (ne_of_gt hch_pos),
        Real.log_mul (ne_of_gt hpref_pos) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at hlog
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hKR)
    have hrhs_eq :
        (Real.log (3 * (S : ℝ) * Real.sqrt (S : ℝ)) + -(7 / 50 : ℝ) * ε * (K : ℝ) +
          Real.log (Nat.choose (S - 1) (K - 1) : ℝ)) / (K : ℝ) =
        Real.log (Nat.choose (S - 1) (K - 1) : ℝ) / (K : ℝ) - (7 / 50 : ℝ) * ε +
          Real.log (3 * (S : ℝ) * Real.sqrt (S : ℝ)) / (K : ℝ) := by
      field_simp [ne_of_gt hKR]; ring
    linarith only [hdiv, hrhs_eq]

/-- Every parity word `b ∈ CompBin S K` has `1 ≤ excursionPot S K b` (from the single term `2^0 = 1`
at any global discrepancy maximizer `r` with `b r = true`). -/
theorem excursionPot_ge_one {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    {b : Fin S → Bool} (hb : b ∈ CompBin S K) :
    1 ≤ excursionPot S K b := by
  have hS : 0 < S := by omega
  have hbW : b ∈ BinWord S K := mem_binWord_iff.mpr ((mem_compBin_iff hS).mp hb).1
  obtain ⟨r, _, hrot_comp, _, hmax0⟩ := exists_raney_nonpos_rotation hK hKS hbW
  rw [← excursionPot_rotBin hS (mem_binWord_iff.mp hbW) r]
  have h0_true : rotBin r b ⟨0, hS⟩ = true := ((mem_compBin_iff hS).mp hrot_comp).2
  let s : Finset (Fin S) := Finset.univ.filter (fun t : Fin S => rotBin r b t = true)
  let g : Fin S → ℝ := fun t =>
    (2 : ℝ) ^ (-(((maxBinDisc S K (rotBin r b) - binDisc S K (rotBin r b) t.1 : ℤ) : ℝ) / (K : ℝ)))
  have h0_mem : (⟨0, hS⟩ : Fin S) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_true⟩
  have h2nn : (0 : ℝ) ≤ 2 := by norm_num
  have hnn : ∀ t ∈ s, 0 ≤ g t := fun t _ => Real.rpow_nonneg h2nn _
  have hsingle : g ⟨0, hS⟩ ≤ ∑ t ∈ s, g t := Finset.single_le_sum hnn h0_mem
  have hg0 : g ⟨0, hS⟩ = 1 := by
    dsimp only [g]
    have hdisc0 : binDisc S K (rotBin r b) 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
    rw [hmax0, hdisc0]
    simp
  rw [hg0] at hsingle
  exact hsingle

private lemma two_pow_sub_three_pow_div_le_log {K S : ℕ} (h32 : 3 ^ K < 2 ^ S) :
    ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have hsub : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    have := Nat.cast_sub (R := ℝ) (le_of_lt h32)
    push_cast at this; exact this
  rw [hsub, sub_div, div_self (by positivity)]
  have hexp : Real.exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) = (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    rw [neg_sub, Real.exp_sub, mul_comm (K : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
        mul_comm (S : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.rpow_natCast, Real.rpow_natCast]
  have h1 := Real.add_one_le_exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3))
  rw [hexp] at h1
  linarith only [h1]

private lemma shutoff_of_upper_gap {K S xFloor : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    (hpos : K * log3Hi42 < S * log2Lo42)
    (hgap : 3 * xFloor * (S * log2Hi42 - K * log3Lo42) < 10 ^ 42)
    (hge : K * log3Lo42 ≤ S * log2Hi42) :
    let T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
    T < 1 ∧ ExcludedCompBin S K T = ∅ := by
  dsimp only
  have h32 : 3 ^ K < 2 ^ S := (two_pow_sub_three_pow_div_ge hpos).1
  obtain ⟨h2hi, h3lo, _⟩ := log_two_three_enclosure_42_upper
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 42 := by positivity
  have hgapR : 3 * (xFloor : ℝ) * ((S : ℝ) * (log2Hi42 : ℝ) - (K : ℝ) * (log3Lo42 : ℝ)) < (10 : ℝ) ^ 42 := by
    have h0 : ((3 * xFloor * (S * log2Hi42 - K * log3Lo42) : ℕ) : ℝ) < ((10 ^ 42 : ℕ) : ℝ) := by
      exact_mod_cast hgap
    have hsub : ((S * log2Hi42 - K * log3Lo42 : ℕ) : ℝ) =
        (S : ℝ) * (log2Hi42 : ℝ) - (K : ℝ) * (log3Lo42 : ℝ) := by
      rw [Nat.cast_sub hge]; push_cast; rfl
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub] at h0
    exact h0
  have hD_le := two_pow_sub_three_pow_div_le_log h32
  have hlog_le : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤
      ((S : ℝ) * (log2Hi42 : ℝ) - (K : ℝ) * (log3Lo42 : ℝ)) / (10 : ℝ) ^ 42 := by
    have h1 : (S : ℝ) * Real.log 2 ≤ (S : ℝ) * ((log2Hi42 : ℝ) / (10 : ℝ) ^ 42) :=
      mul_le_mul_of_nonneg_left h2hi (by positivity)
    have h2 : (K : ℝ) * ((log3Lo42 : ℝ) / (10 : ℝ) ^ 42) ≤ (K : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left h3lo (by positivity)
    have heq : (S : ℝ) * ((log2Hi42 : ℝ) / (10 : ℝ) ^ 42) - (K : ℝ) * ((log3Lo42 : ℝ) / (10 : ℝ) ^ 42) =
        ((S : ℝ) * (log2Hi42 : ℝ) - (K : ℝ) * (log3Lo42 : ℝ)) / (10 : ℝ) ^ 42 := by ring
    linarith only [h1, h2, heq]
  have hT_lt1 : 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S < 1 := by
    have h1 : 3 * (xFloor : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) ≤
        3 * (xFloor : ℝ) * (((S : ℝ) * (log2Hi42 : ℝ) - (K : ℝ) * (log3Lo42 : ℝ)) / (10 : ℝ) ^ 42) :=
      mul_le_mul_of_nonneg_left (le_trans hD_le hlog_le) (by positivity)
    have h2 : 3 * (xFloor : ℝ) * (((S : ℝ) * (log2Hi42 : ℝ) - (K : ℝ) * (log3Lo42 : ℝ)) / (10 : ℝ) ^ 42) < 1 := by
      rw [mul_div_assoc', div_lt_one h10]
      exact hgapR
    linarith only [h1, h2, mul_div_assoc (3 * (xFloor : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S)]
  refine ⟨hT_lt1, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  simp only [ExcludedCompBin, Finset.mem_filter] at hb
  have hge1 := excursionPot_ge_one hK hKS hb.1
  linarith only [hb.2, hge1, hT_lt1]

/-- **Pillar 4B Flagship (`wave27a_honest_wall` — Quantifying the Exact Dual-Vise & Floor Shutoff Walls):**
1. **Universal `T ≤ 1` Floor Shutoff Wall:** For EVERY `1 ≤ K ≤ S` and EVERY `T ≤ 1`,
   `ExcludedCompBin S K T = ∅` (0% excluded!): NO moment or exponential tail bound on `excursionPot`
   can exclude even a single word once `T ≤ 1`.
2. **Concrete Ultra-Close Convergent Shutoff (`q_21 = (6586818670, 10439860591)` Unconditionally):**
   On `q_21` with the unconditional floor `x_min = 6,174,023,681`, we prove strictly
   `3 * 6174023681 * (2^S - 3^K) / 2^S < 1`, hence `ExcludedCompBin S K T = ∅`!
   Thus on ultra-close convergents where `q_{n+1} ≫ x_min`, `T = O(x_min / q_{n+1}) < 1` shuts off
   the excursion filter completely (whereas whenever `q_{n+1} ≪ x_min`, the exponential tail crushes
   the surviving fraction like `exp(-(7/50) · 3 x_min D / 2^S)`).
3. **Christoffel Linear-Threshold Survival Wall:** For EVERY `1 ≤ K < S`,
   `christoffelBin S K ∈ ValidCompBin S K` satisfies `(K : ℝ) / 2 < excursionPot S K (christoffelBin S K)`,
   so flat/Christoffel words survive every threshold `T ≤ K / 2` (confirming that Wave 27A's
   exponential tail and Waves 24A–25A's flat/structured exclusions remain the two complementary jaws
   of the parity-word vise). -/
theorem wave27a_honest_wall :
    (∀ {S K : ℕ}, 1 ≤ K → K ≤ S → ∀ {T : ℝ}, T ≤ 1 → ExcludedCompBin S K T = ∅) ∧
    (let K := 6586818670
     let S := 10439860591
     let T : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
     T < 1 ∧ ExcludedCompBin S K T = ∅) ∧
    (∀ {S K : ℕ}, 1 ≤ K → K < S →
      christoffelBin S K ∈ ValidCompBin S K ∧
      (K : ℝ) / 2 < excursionPot S K (christoffelBin S K)) := by
  have hshutoff : ∀ {S K : ℕ}, 1 ≤ K → K ≤ S → ∀ {T : ℝ}, T ≤ 1 → ExcludedCompBin S K T = ∅ := by
    intro S K hK hKS T hT
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    simp only [ExcludedCompBin, Finset.mem_filter] at hb
    have hge1 := excursionPot_ge_one hK hKS hb.1
    linarith only [hb.2, hge1, hT]
  refine ⟨hshutoff, ?_, fun hK hKS => ?_⟩
  · exact shutoff_of_upper_gap (K := 6586818670) (S := 10439860591) (xFloor := 6174023681)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have hw := wave26a_honest_wall hK hKS
    exact ⟨hw.2.1, hw.2.2.2⟩

end LinearEntropyDropAndHonestWall

end Collatz.Wave27.ExponentialRaneyExcursionTail

/-! ## Axiom Audit (All Public Theorems) -/
section AxiomAudit
open Collatz.Wave27.ExponentialRaneyExcursionTail

#print axioms sum_compBin_le_mul_raneyNonpos
#print axioms lyapunov_step_ineq
#print axioms raneyNonpos_exp_moment_le
#print axioms binomial_mode_chebyshev_lower
#print axioms excursionPot_exp_moment_le
#print axioms excursionPot_exponential_tail
#print axioms excursionPot_all_moments_le
#print axioms excursionPot_sum_le_94
#print axioms markov_typical_word_exclusion_94
#print axioms log_two_three_enclosure_42_upper
#print axioms wave27a_unconditional_exponential_exclusions
#print axioms wave27a_barina_exponential_and_q37_exclusions
#print axioms wave27a_linear_excursion_entropy_drop
#print axioms excursionPot_ge_one
#print axioms wave27a_honest_wall

end AxiomAudit

