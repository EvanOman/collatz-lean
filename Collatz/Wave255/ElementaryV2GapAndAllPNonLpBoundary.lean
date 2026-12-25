import Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Wave 255 — Universal All-`p > 1` Non-`L^p` Phase Boundary, Pointwise Domination, Critical `O(m)` Tauberian Reduction, Sub-Threshold `T-SFC` Disproof, & Elementary `v_2`-Gap / Capped-Valuation / 2D Island-Repulsion Engine

This standalone module (`Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary`) establishes two
100% unconditional, pure-analytic/pure-arithmetic theorem pillars (zero numerical grid bins,
zero external hypotheses, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

## Pillar 1 — Universal All-`p > 1` Non-`L^p` Phase Boundary, Pointwise Domination, Critical `O(m)` Tauberian Reduction, & Sub-Threshold `T-SFC` Disproof (Wave 254D)
1. `syrLpPow` and `alphaP`: level-`m` rescaled `L^p` energy `q^{m(p-1)} ∑_y p_m(y)^p` and exact
   diagonal multiplier `α_p(q, ρ) = q^{p-1} ρ^p / (1 - (1 - ρ)^p)`.
2. `lemma_syrLpPow_mono` & `theorem_syrLpPow_diagonal_superadditivity`: exact Jensen monotonicity
   and exact diagonal `L^p` superadditivity `alphaP q ρ p * syrLpPow q ρ p (m - 1) ≤ syrLpPow q ρ p m`.
3. `theorem_all_p_non_Lp_strict_subcritical`, `theorem_all_p_non_Lp_critical_curve`,
   `theorem_universal_all_p_non_Lp_boundary`, & `corollary_classical_non_Lp_all_odd_ge_five`:
   for EVERY odd `q ≥ 3` and EVERY real `p > 1`, `alphaP q ρ p ≥ 1` forces unbounded divergence
   `Tendsto (syrLpPow q ρ p) atTop atTop` (proved finitarily on the critical curve via
   `(a + b)^p - a^p - b^p ≥ (2^p - 2) min(a, b)^p`, exact Bregman `L^1`-control, and `r = q^k`
   overlapping branches). In particular, for ALL odd `q ≥ 5` and ALL real `p > 1`, classical
   `ρ = 1/2` satisfies `alphaP q (1/2) p > 1` (`μ_q^{(1/2)} ∉ L^p(ℤ_q)`).
4. `theorem_pointwise_domination` & `theorem_critical_tauberian_linear_bound`: exact 3-line
   pointwise domination `h_m^{(1/s₀)}(y) ≤ (s / s₀)^m h_m^{(1/s)}(y)` and critical `O(m)`
   Tauberian reduction `K_m(q, 2/(q+1)) ≤ C' m`.
5. `lemma_cyclic_shift_ballot_card_ge`, `theorem_subthreshold_TSFC_exponential_blowup`, &
   `corollary_subthreshold_TSFC_disproved`: Raney cyclic-shift ballot bound and unconditional
   exponential blowup of sub-threshold prefix-truncated `T-SFC(q, s)` off-diagonal collision energy.

## Pillar 2 — Orthogonal Elementary Engine for Quiet `3`-Adic Backward Trajectories (Wave 254B)
1. `theorem_v2_gap_deterministic_hits` & `corollary_v2_gap_walkV`: 4-line `v_2`-Gap Lemma forcing
   `c = 0, v_1 = v / 2^b, v_2(v_1) = r - b` for `1 ≤ b ≤ r` and 100% deterministic hits
   `|v_1| / 3^{k-1} > 3/32 > 1/12` for `b ∈ {r+1, r+2, r+3}`, so surviving wraparounds require
   `b ≥ r + 4` (total probability `2^{-(r+3)}`).
2. `theorem_capped_valuation_exact_perron`, `theorem_capped_valuation_exp_decay`, &
   `theorem_shallow_trajectories_stretched_exp`: exact Perron root `θ_R^{R-1}(2 θ_R - 1) = 8`,
   closed-form bound `λ(R) = 1 / (2 θ_R - 1) ≤ exp(-2 ln 8 / (R + 3))`, and unconditional
   stretched-exponential decay on all `⌈m^{1-α}⌉`-shallow quiet trajectories.
3. `theorem_unique_spike_arithmetic_exclusion`, `theorem_2d_island_repulsion`, &
   `corollary_2d_island_repulsion_walkV`: exact 3-line unique-spike divisibility exclusion and
   8-line 2D `(t, S)` Island-Repulsion Theorem `2^R < 2^{|S_2 - S_1|} 3^{|t_2 - t_1|}` and
   `R < |S_2 - S_1| + |t_2 - t_1| log_2 3`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary

open scoped BigOperators
open Classical
open Filter
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave247.UltrametricSyracuseDimension.ProbDist
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay

/-! ============================================================================================
## PILLAR 1: Universal All-`p > 1` Non-`L^p` Phase Boundary, Pointwise Domination,
## Critical `O(m)` Tauberian Reduction, & Sub-Threshold `T-SFC` Exponential Disproof
============================================================================================ -/

/-! ### Section 1.1: `syrLpPow`, `alphaP`, `syrDensity`, & Exact Jensen Monotonicity -/

/-- Rescaled level-`m` `L^p`-energy `M_m^{(q, ρ)}(p) = q^{m(p-1)} ∑_{y : ZMod (q^m)} p_m(y)^p`. -/
noncomputable def syrLpPow (q : ℕ) [NeZero q] (ρ p : ℝ) (m : ℕ) : ℝ :=
  (q : ℝ) ^ ((m : ℝ) * (p - 1)) * ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m y) ^ p

/-- Exact diagonal `L^p`-multiplier `α_p(q, ρ) = q^{p-1} ρ^p / (1 - (1 - ρ)^p)`. -/
noncomputable def alphaP (q : ℕ) (ρ p : ℝ) : ℝ :=
  ((q : ℝ) ^ (p - 1) * ρ ^ p) / (1 - (1 - ρ) ^ p)

/-- Normalized level-`m` density `h_m^{(q, ρ)}(y) = q^m p_m^{(q, ρ)}(y)` on `ZMod (q^m)`. -/
noncomputable def syrDensity (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) (y : ZMod (q ^ m)) : ℝ :=
  (q : ℝ) ^ m * syrDistBiased q ρ m y

lemma syrLpPow_nonneg (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (p : ℝ) (m : ℕ) :
    0 ≤ syrLpPow q ρ p m := by
  unfold syrLpPow
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (syrDistBiased_nonneg q hρ0 hρ1 m y) p)

lemma syrLpPow_zero (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (p : ℝ) :
    syrLpPow q ρ p 0 = 1 := by
  unfold syrLpPow
  simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul]
  have h1 : ∑ y : ZMod (q ^ 0), syrDistBiased q ρ 0 y = 1 := sum_syrDistBiased_eq_one q hρ0 hρ1 0
  have hsub : ∀ y : ZMod (q ^ 0), y = 0 := fun y => by
    apply ZMod.val_injective (q ^ 0)
    have hlt : y.val < 1 := by simpa only [pow_zero] using ZMod.val_lt y
    rw [ZMod.val_zero]; omega
  have h0 : syrDistBiased q ρ 0 0 = 1 := by
    rw [← h1, Finset.sum_eq_single (0 : ZMod (q ^ 0))]
    · intro b _ hb; exact absurd (hsub b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (0 : ZMod (q ^ 0))]
  · rw [h0, Real.one_rpow]
  · intro b _ hb; exact absurd (hsub b) hb
  · intro h; exact absurd (Finset.mem_univ _) h

lemma syrLpPow_two_eq_syrL2Sq (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) :
    syrLpPow q ρ 2 m = syrL2Sq q ρ m := by
  unfold syrLpPow syrL2Sq
  have h1 : (m : ℝ) * ((2 : ℝ) - 1) = (m : ℝ) := by ring
  rw [h1, Real.rpow_natCast]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by rw [Real.rpow_two]

lemma syrLpPow_eq_avg_density_rpow (q : ℕ) [NeZero q] {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    syrLpPow q ρ p m = ((q : ℝ) ^ m)⁻¹ * ∑ y : ZMod (q ^ m), (syrDensity q ρ m y) ^ p := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
  have hqm_rpow : ((q : ℝ) ^ m) ^ p = (q : ℝ) ^ ((m : ℝ) * p) := by
    rw [← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_mul hq_pos.le]
  unfold syrLpPow syrDensity
  have hterm : ∀ y : ZMod (q ^ m),
      ((q : ℝ) ^ m * syrDistBiased q ρ m y) ^ p =
        ((q : ℝ) ^ m) ^ p * (syrDistBiased q ρ m y) ^ p := fun y =>
    Real.mul_rpow hqm_pos.le (syrDistBiased_nonneg q hρ0 hρ1 m y)
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [hqm_rpow, ← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
  congr 1; ring

lemma alphaP_pos {q : ℕ} (hq : 1 ≤ q) {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp0 : 0 < p) :
    0 < alphaP q ρ p := by
  unfold alphaP
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1ρ_lt : (1 - ρ) ^ p < 1 := Real.rpow_lt_one h1ρ.le (by linarith) hp0
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.rpow_pos_of_pos hρ0 _)) (by linarith)

/-- Elementary Jensen inequality for `x ↦ x^p` (`1 ≤ p`) on a nonempty `Finset`:
`(∑ i ∈ s, f i)^p ≤ (s.card)^(p - 1) * ∑ i ∈ s, (f i)^p`. -/
lemma rpow_sum_le_card_rpow_mul_sum_rpow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (f i) ^ p := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
  have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hj := hconv.map_sum_le hw_nn hw_sum (fun i hi => hf i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) hsum_nn] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hcard_pos.le p)
  have hleft : (s.card : ℝ) ^ p * (((s.card : ℝ)⁻¹) ^ p * (∑ i ∈ s, f i) ^ p) = (∑ i ∈ s, f i) ^ p := by
    rw [← mul_assoc, ← Real.mul_rpow hcard_pos.le (inv_nonneg.mpr hcard_pos.le),
        mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow, one_mul]
  have hright : (s.card : ℝ) ^ p * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (f i) ^ p) =
      (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (f i) ^ p := by
    rw [← mul_assoc, ← Real.rpow_neg_one (s.card : ℝ), ← Real.rpow_add hcard_pos, sub_eq_add_neg]
  linarith

/-- Martingale `L^p` monotonicity: for all odd `q ≥ 1`, `ρ ∈ (0, 1)`, and `p ≥ 1`,
`syrLpPow q ρ p m ≤ syrLpPow q ρ p (m + 1)`. -/
theorem lemma_syrLpPow_mono {q : ℕ} [NeZero q] (hq : Odd q) {ρ p : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 ≤ p) (m : ℕ) :
    syrLpPow q ρ p m ≤ syrLpPow q ρ p (m + 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  unfold syrLpPow
  have hfiber : ∀ y : ZMod (q ^ m),
      (syrDistBiased q ρ m y) ^ p ≤
        (q : ℝ) ^ (p - 1) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y),
            (syrDistBiased q ρ (m + 1) x) ^ p := by
    intro y
    set F := Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y)
    have hsum : syrDistBiased q ρ m y = ∑ x ∈ F, syrDistBiased q ρ (m + 1) x := by
      rw [← sum_fiber_syrDistBiased hq hρ0 hρ1 (Nat.le_succ m) y, Finset.sum_filter]
    have hcard_nat : F.card = q := by
      have hc := card_projHom_fiber (q := q) (Nat.le_succ m) y
      rw [show Nat.succ m - m = 1 by omega, pow_one] at hc
      exact hc
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [hcard_nat]; exact hq.pos)
    rw [hsum]
    have hj := rpow_sum_le_card_rpow_mul_sum_rpow hF_ne
      (fun x _ => syrDistBiased_nonneg q hρ0 hρ1 (m + 1) x) hp
    simpa [hcard_nat] using hj
  calc (q : ℝ) ^ ((m : ℝ) * (p - 1)) * ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m y) ^ p
      ≤ (q : ℝ) ^ ((m : ℝ) * (p - 1)) * ∑ y : ZMod (q ^ m),
          ((q : ℝ) ^ (p - 1) *
            ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y),
              (syrDistBiased q ρ (m + 1) x) ^ p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hfiber y)
          (Real.rpow_nonneg hq_pos.le _)
    _ = (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p - 1)) * ∑ y : ZMod (q ^ m),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y),
            (syrDistBiased q ρ (m + 1) x) ^ p := by
        rw [← Finset.mul_sum, ← mul_assoc, ← Real.rpow_add hq_pos]
        congr 2; push_cast; ring
    _ = (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p - 1)) * ∑ x : ZMod (q ^ (m + 1)), (syrDistBiased q ρ (m + 1) x) ^ p := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma syrLpPow_mono_le {q : ℕ} [NeZero q] (hq : Odd q) {ρ p : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 ≤ p) {k m : ℕ} (hkm : k ≤ m) :
    syrLpPow q ρ p k ≤ syrLpPow q ρ p m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (lemma_syrLpPow_mono hq hρ0 hρ1 hp m)

lemma one_le_syrLpPow {q : ℕ} [NeZero q] (hq : Odd q) {ρ p : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 ≤ p) (m : ℕ) :
    1 ≤ syrLpPow q ρ p m := by
  rw [← syrLpPow_zero q hρ0 hρ1 p]
  exact syrLpPow_mono_le hq hρ0 hρ1 hp (Nat.zero_le m)

/-! ### Section 1.2: Exact `L^p` Superadditivity (`theorem_syrLpPow_diagonal_superadditivity`) -/

/-- Superadditivity of `x ↦ x^p` on `[0, ∞)` for `p ≥ 1`: `a^p + b^p ≤ (a + b)^p`. -/
lemma rpow_add_ge_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow hp0.ne']
  · set s := a + b
    have hta : 0 ≤ a / s := div_nonneg ha hs.le
    have hta1 : a / s ≤ 1 := (div_le_one hs).mpr (by linarith)
    have htb : 0 ≤ b / s := div_nonneg hb hs.le
    have htb1 : b / s ≤ 1 := (div_le_one hs).mpr (by linarith)
    have h1 : (a / s) ^ p ≤ a / s := by
      have := Real.rpow_le_rpow_of_exponent_ge' hta hta1 (by norm_num : (0 : ℝ) ≤ 1) hp
      simpa using this
    have h2 : (b / s) ^ p ≤ b / s := by
      have := Real.rpow_le_rpow_of_exponent_ge' htb htb1 (by norm_num : (0 : ℝ) ≤ 1) hp
      simpa using this
    have hsum : (a / s) ^ p + (b / s) ^ p ≤ 1 := by
      have : a / s + b / s = 1 := by rw [← add_div, div_self hs.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hs.le p)
    rw [one_mul, add_mul, ← Real.mul_rpow hta hs.le, ← Real.mul_rpow htb hs.le,
        div_mul_cancel₀ a hs.ne', div_mul_cancel₀ b hs.ne'] at hmul
    exact hmul

/-- Finite-sum superadditivity of `x ↦ x^p` (`1 ≤ p`) on nonnegative terms. -/
lemma finset_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  have hp0 : 0 < p := by linarith
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow hp0.ne']
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    calc (f a) ^ p + ∑ i ∈ s, (f i) ^ p
        ≤ (f a) ^ p + (∑ i ∈ s, f i) ^ p := add_le_add le_rfl (ih hfs)
      _ ≤ (f a + ∑ i ∈ s, f i) ^ p := rpow_add_ge_add_rpow hfa hsum_nn hp

/-- Infinite-series superadditivity of `x ↦ x^p` (`1 ≤ p`) for summable nonnegative series. -/
lemma tsum_rpow_le_rpow_tsum {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : Summable f) {p : ℝ} (hp : 1 ≤ p) :
    Summable (fun i => (f i) ^ p) ∧ ∑' i, (f i) ^ p ≤ (∑' i, f i) ^ p := by
  have hbdd : ∀ s : Finset ι, ∑ i ∈ s, (f i) ^ p ≤ (∑' i, f i) ^ p := fun s => by
    calc ∑ i ∈ s, (f i) ^ p
        ≤ (∑ i ∈ s, f i) ^ p := finset_sum_rpow_le_rpow_sum s (fun i _ => hf i) hp
      _ ≤ (∑' i, f i) ^ p :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hf i)
            (hs.sum_le_tsum s fun i _ => hf i) (by linarith)
  have hs_p : Summable (fun i => (f i) ^ p) :=
    summable_of_sum_le (fun i => Real.rpow_nonneg (hf i) p) hbdd
  exact ⟨hs_p, hs_p.tsum_le_of_sum_le hbdd⟩

/-- Sharp overlapping-branch superadditivity for `p > 1`:
`(a + b)^p - a^p - b^p ≥ (2^p - 2) * (min a b)^p` for all `a, b ≥ 0`. -/
lemma rpow_add_sub_ge_min_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    (2 ^ p - 2) * (min a b) ^ p ≤ (a + b) ^ p - a ^ p - b ^ p := by
  have hp0 : 0 < p := by linarith
  have hmain : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (2 ^ p - 2) * x ^ p ≤ (x + y) ^ p - x ^ p - y ^ p := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [Real.zero_rpow hp0.ne']
    · set t : ℝ := y / x
      have ht1 : 1 ≤ t := (one_le_div hx_pos).mpr hxy
      -- Show `φ(u) = (1 + u)^p - u^p` is monotone on `[1, t]`
      let φ : ℝ → ℝ := fun u => (1 + u) ^ p - u ^ p
      have hderiv : ∀ u ∈ Set.Icc (1 : ℝ) t, HasDerivAt φ (p * ((1 + u) ^ (p - 1) - u ^ (p - 1))) u := by
        intro u hu
        have hu0 : 0 < u := by linarith [hu.1]
        have h1u : 0 < 1 + u := by linarith
        have hd1 : HasDerivAt (fun z : ℝ => (1 + z) ^ p) (p * (1 + u) ^ (p - 1)) u := by
          have := ((hasDerivAt_id u).const_add 1).rpow_const (p := p) (Or.inl h1u.ne')
          simpa using this
        have hd2 : HasDerivAt (fun z : ℝ => z ^ p) (p * u ^ (p - 1)) u := by
          have := (hasDerivAt_id u).rpow_const (p := p) (Or.inl hu0.ne')
          simpa using this
        convert hd1.sub hd2 using 1; ring
      have hmono : MonotoneOn φ (Set.Icc 1 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
          (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu
            rw [(hderiv u hu').deriv]
            have hu0 : 0 < u := by linarith [hu'.1]
            have hle : u ^ (p - 1) ≤ (1 + u) ^ (p - 1) :=
              Real.rpow_le_rpow hu0.le (by linarith) (by linarith)
            exact mul_nonneg hp0.le (by linarith))
      have hφ_ge : φ 1 ≤ φ t := hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      dsimp only [φ] at hφ_ge
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.one_rpow] at hφ_ge
      have hstep : 2 ^ p - 2 ≤ (1 + t) ^ p - 1 - t ^ p := by linarith
      have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hx_pos.le p)
      have h1 : ((1 + t) ^ p - 1 - t ^ p) * x ^ p = (x + y) ^ p - x ^ p - y ^ p := by
        rw [sub_mul, sub_mul, one_mul,
            ← Real.mul_rpow (by linarith : 0 ≤ 1 + t) hx_pos.le,
            ← Real.mul_rpow (by linarith : 0 ≤ t) hx_pos.le]
        have htx : t * x = y := div_mul_cancel₀ y hx_pos.ne'
        have h1tx : (1 + t) * x = x + y := by rw [add_mul, one_mul, htx]
        rw [h1tx, htx]
      linarith
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]; exact hmain a b ha hab
  · rw [min_eq_right hba, add_comm a b]; linarith [hmain b a hb hba]

/-- Injectivity of `syrStepMap q m ⟨a + 1, _⟩ : ZMod (q^m) → ZMod (q^(m+1))`. -/
lemma syrStepMap_injective {q : ℕ} [NeZero q] (hq : Odd q) (m a : ℕ) :
    Function.Injective (syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩) := by
  intro z₁ z₂ h
  have h0 : a + 0 + 1 = a + 1 := by omega
  have heq : syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z₁ =
      syrStepMap q m ⟨a + 0 + 1, Nat.succ_pos _⟩ z₂ := by
    convert h using 2
  obtain ⟨r, hr, hz⟩ := (syrStepMap_eq_iff_shift hq m a 0 z₁ z₂).mp heq
  have hd_pos : 0 < ordTwo q := ordTwo_pos hq
  have hr0 : r = 0 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrp
    · rfl
    · have : 0 < r * ordTwo q := Nat.mul_pos hrp hd_pos
      omega
  subst hr0
  simp only [zero_mul, pow_zero, one_mul, tShift, Nat.sub_self, Nat.zero_div,
    Nat.cast_zero, add_zero] at hz
  exact hz.symm

/-- Exact value of `stepPushBiased q ρ m a (syrStepMap q m ⟨a+1,_⟩ z) = syrDistBiased q ρ m z`. -/
lemma stepPushBiased_apply_stepMap {q : ℕ} [NeZero q] (hq : Odd q) (ρ : ℝ) (m a : ℕ)
    (z : ZMod (q ^ m)) :
    stepPushBiased q ρ m a (syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z) = syrDistBiased q ρ m z := by
  unfold stepPushBiased
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hne
    exact ite_eq_right fun heq => hne (syrStepMap_injective hq m a heq)
  · intro hnot; exact absurd (Finset.mem_univ z) hnot

/-- Exact `L^p` norm preservation of `stepPushBiased`:
`∑ x, (stepPushBiased q ρ m a x)^p = ∑ z, (syrDistBiased q ρ m z)^p` for all `p > 0`. -/
lemma sum_stepPushBiased_rpow {q : ℕ} [NeZero q] (hq : Odd q) (ρ : ℝ) {p : ℝ} (hp0 : 0 < p)
    (m a : ℕ) :
    ∑ x : ZMod (q ^ (m + 1)), (stepPushBiased q ρ m a x) ^ p =
      ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ p := by
  let f : ZMod (q ^ m) → ZMod (q ^ (m + 1)) := syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩
  have hf_inj : Function.Injective f := syrStepMap_injective hq m a
  have hsub : ∑ x ∈ (Finset.univ : Finset (ZMod (q ^ m))).image f, (stepPushBiased q ρ m a x) ^ p =
      ∑ x : ZMod (q ^ (m + 1)), (stepPushBiased q ρ m a x) ^ p := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hzero : stepPushBiased q ρ m a x = 0 := by
      unfold stepPushBiased
      refine Finset.sum_eq_zero fun z _ => ite_eq_right fun heq => hx ?_
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, heq⟩
    rw [hzero, Real.zero_rpow hp0.ne']
  rw [← hsub, Finset.sum_image (fun z₁ _ z₂ _ h => hf_inj h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [stepPushBiased_apply_stepMap hq ρ m a z]

/-- Geometric `p`-th power sum: `∑' a, (geomBiased ρ a)^p = ρ^p / (1 - (1 - ρ)^p)`. -/
lemma tsum_geomBiased_rpow {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp0 : 0 < p) :
    Summable (fun a : ℕ => (geomBiased ρ a) ^ p) ∧
    ∑' a : ℕ, (geomBiased ρ a) ^ p = ρ ^ p / (1 - (1 - ρ) ^ p) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hrp_nn : 0 ≤ (1 - ρ) ^ p := Real.rpow_nonneg h1ρ.le p
  have hrp_lt : (1 - ρ) ^ p < 1 := Real.rpow_lt_one h1ρ.le (by linarith) hp0
  have hrew : (fun a : ℕ => (geomBiased ρ a) ^ p) = fun a => ρ ^ p * ((1 - ρ) ^ p) ^ a := by
    ext a
    unfold geomBiased
    rw [Real.mul_rpow hρ0.le (pow_nonneg h1ρ.le a),
        ← Real.rpow_natCast (1 - ρ) a, ← Real.rpow_mul h1ρ.le,
        mul_comm (a : ℝ) p, Real.rpow_mul h1ρ.le, Real.rpow_natCast]
  rw [hrew]
  refine ⟨(summable_geometric_of_lt_one hrp_nn hrp_lt).mul_left (ρ ^ p), ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hrp_nn hrp_lt, div_eq_mul_inv]

/-- **Pillar 1, Theorem 1 (`theorem_syrLpPow_diagonal_superadditivity`):**
Exact diagonal `L^p` superadditivity for EVERY odd `q ≥ 3`, `ρ ∈ (0, 1)`, and real `p ≥ 1`:
- `alphaP q ρ p * syrLpPow q ρ p m ≤ syrLpPow q ρ p (m + 1)` for all `m : ℕ`;
- `alphaP q ρ p * syrLpPow q ρ p (m - 1) ≤ syrLpPow q ρ p m` for all `m ≥ 1`;
- `(alphaP q ρ p) ^ m ≤ syrLpPow q ρ p m` for all `m : ℕ`. -/
theorem theorem_syrLpPow_diagonal_superadditivity {q : ℕ} [NeZero q] (hq : Odd q)
    {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 ≤ p) :
    (∀ m : ℕ, alphaP q ρ p * syrLpPow q ρ p m ≤ syrLpPow q ρ p (m + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → alphaP q ρ p * syrLpPow q ρ p (m - 1) ≤ syrLpPow q ρ p m) ∧
    (∀ m : ℕ, (alphaP q ρ p) ^ m ≤ syrLpPow q ρ p m) := by
  have hp0 : 0 < p := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have h1step : ∀ m : ℕ, alphaP q ρ p * syrLpPow q ρ p m ≤ syrLpPow q ρ p (m + 1) := by
    intro m
    have hperx : ∀ x : ZMod (q ^ (m + 1)),
        Summable (fun a : ℕ => (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p) ∧
        ∑' a : ℕ, (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p ≤ (syrDistBiased q ρ (m + 1) x) ^ p := by
      intro x
      rw [syrDistBiased_succ_eq_tsum hq hρ0 hρ1 m x]
      have hsx : Summable (fun a : ℕ => geomBiased ρ a * stepPushBiased q ρ m a x) :=
        Summable.of_nonneg_of_le
          (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x))
          (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_le_one q hρ0 hρ1 m a x))
          (summable_geomBiased hρ0 hρ1)
      exact tsum_rpow_le_rpow_tsum
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x))
        hsx hp
    have hsum_le :
        ∑ x : ZMod (q ^ (m + 1)), ∑' a : ℕ, (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p ≤
          ∑ x : ZMod (q ^ (m + 1)), (syrDistBiased q ρ (m + 1) x) ^ p :=
      Finset.sum_le_sum fun x _ => (hperx x).2
    have hswap :
        (∑ x : ZMod (q ^ (m + 1)), ∑' a : ℕ, (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p) =
          ∑' a : ℕ, ∑ x : ZMod (q ^ (m + 1)), (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p :=
      (Summable.tsum_finsetSum fun x _ => (hperx x).1).symm
    have hterm : ∀ a : ℕ,
        (∑ x : ZMod (q ^ (m + 1)), (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p) =
          (geomBiased ρ a) ^ p * ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ p := by
      intro a
      have hmul : ∀ x : ZMod (q ^ (m + 1)),
          (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p =
            (geomBiased ρ a) ^ p * (stepPushBiased q ρ m a x) ^ p := fun x =>
        Real.mul_rpow (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x)
      simp_rw [hmul, ← Finset.mul_sum, sum_stepPushBiased_rpow hq ρ hp0 m a]
    rw [hswap] at hsum_le
    simp_rw [hterm, tsum_mul_right, (tsum_geomBiased_rpow hρ0 hρ1 hp0).2] at hsum_le
    have hmul_q := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hq_pos.le (((m + 1 : ℕ) : ℝ) * (p - 1)))
    have hq_split : (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p - 1)) =
        (q : ℝ) ^ (p - 1) * (q : ℝ) ^ ((m : ℝ) * (p - 1)) := by
      rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    have hlhs : (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p - 1)) *
        (ρ ^ p / (1 - (1 - ρ) ^ p) * ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ p) =
        alphaP q ρ p * syrLpPow q ρ p m := by
      rw [hq_split]; unfold alphaP syrLpPow; ring
    rw [hlhs] at hmul_q
    exact hmul_q
  refine ⟨h1step, ?_, ?_⟩
  · intro m hm
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have h := h1step (m - 1)
    rwa [hsub] at h
  · intro m
    induction m with
    | zero => rw [pow_zero, syrLpPow_zero q hρ0 hρ1 p]
    | succ m ih =>
      have hα_nn : 0 ≤ alphaP q ρ p := (alphaP_pos hq.pos hρ0 hρ1 hp0).le
      calc (alphaP q ρ p) ^ (m + 1)
          = alphaP q ρ p * (alphaP q ρ p) ^ m := pow_succ' _ m
        _ ≤ alphaP q ρ p * syrLpPow q ρ p m := mul_le_mul_of_nonneg_left ih hα_nn
        _ ≤ syrLpPow q ρ p (m + 1) := h1step m

/-! ### Section 1.3: Finitary Bregman `L^1`-Control & Universal All-`p > 1` Non-`L^p` Phase Boundary -/

/-- Bregman divergence of `x ↦ x^p` (`p > 1`) on `[0, ∞)`: `D_p(t, g) = t^p - g^p - p g^{p-1} (t - g)`. -/
noncomputable def bregmanRpow (p t g : ℝ) : ℝ :=
  t ^ p - g ^ p - p * g ^ (p - 1) * (t - g)

private lemma hasDerivAt_rpow_nonneg {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x := by
  have hpm : 0 < p - 1 := by linarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have h1 := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := p) (Or.inr hp.le)
    simpa [Real.zero_rpow hpm.ne'] using h1
  · have h1 := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx_pos.ne')
    simpa using h1

private lemma bregmanRpow_nonneg {p t g : ℝ} (hp : 1 < p) (ht : 0 ≤ t) (hg : 0 ≤ g) :
    0 ≤ bregmanRpow p t g := by
  unfold bregmanRpow
  rcases le_total g t with hgt | htg
  · rcases eq_or_lt_of_le hgt with rfl | hlt
    · simp
    · obtain ⟨ξ, ⟨hξ1, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ p)
        (fun y => p * y ^ (p - 1)) hlt
        (fun y hy => (hasDerivAt_rpow_nonneg hp (le_trans hg hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_rpow_nonneg hp (le_trans hg hy.1.le))
      have hdiff : t ^ p - g ^ p = p * ξ ^ (p - 1) * (t - g) := by
        rw [eq_div_iff (by linarith : t - g ≠ 0)] at hslope; exact hslope.symm
      have hmono : g ^ (p - 1) ≤ ξ ^ (p - 1) :=
        Real.rpow_le_rpow hg hξ1.le (by linarith)
      rw [hdiff]
      have : p * g ^ (p - 1) ≤ p * ξ ^ (p - 1) := mul_le_mul_of_nonneg_left hmono (by linarith)
      nlinarith
  · rcases eq_or_lt_of_le htg with rfl | hlt
    · simp
    · obtain ⟨ξ, ⟨_, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ p)
        (fun y => p * y ^ (p - 1)) hlt
        (fun y hy => (hasDerivAt_rpow_nonneg hp (le_trans ht hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_rpow_nonneg hp (le_trans ht hy.1.le))
      have hdiff : g ^ p - t ^ p = p * ξ ^ (p - 1) * (g - t) := by
        rw [eq_div_iff (by linarith : g - t ≠ 0)] at hslope; exact hslope.symm
      have hmono : ξ ^ (p - 1) ≤ g ^ (p - 1) :=
        Real.rpow_le_rpow (le_trans ht (by linarith : t ≤ ξ)) hξ2.le (by linarith)
      have : p * ξ ^ (p - 1) ≤ p * g ^ (p - 1) := mul_le_mul_of_nonneg_left hmono (by linarith)
      nlinarith

/-- Explicit positive modulus of strict convexity of `x ↦ x^p` on `[0, R]` at separation `δ > 0`. -/
noncomputable def bregmanModulus (p R δ : ℝ) : ℝ :=
  if p ≤ 2 then p * (p - 1) * (R + δ / 2) ^ (p - 2) * (δ / 2) ^ 2
  else p * (δ / 2) ^ p

private lemma bregmanModulus_pos {p R δ : ℝ} (hp : 1 < p) (hR : 0 ≤ R) (hδ : 0 < δ) :
    0 < bregmanModulus p R δ := by
  unfold bregmanModulus
  split_ifs
  · have hpos : 0 < R + δ / 2 := by linarith
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hpos _)) (by positivity)
  · exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)

private lemma rpow_deriv_gap_ge {p R δ a b : ℝ} (hp : 1 < p) (hR : 0 ≤ R) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hbR : b ≤ R + δ / 2) (hsep : b = a + δ / 2) :
    bregmanModulus p R δ / (δ / 2) ≤ p * (b ^ (p - 1) - a ^ (p - 1)) := by
  have hδ2 : 0 < δ / 2 := by linarith
  have hlt : a < b := by linarith
  have hb_pos : 0 < b := by linarith
  unfold bregmanModulus
  split_ifs with hp2
  · have hval : p * (p - 1) * (R + δ / 2) ^ (p - 2) * (δ / 2) ^ 2 / (δ / 2) =
        p * (p - 1) * (R + δ / 2) ^ (p - 2) * (δ / 2) := by field_simp [hδ2.ne']
    rw [hval]
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (p - 1))
      (fun y => (p - 1) * y ^ (p - 2)) hlt
      (fun y hy => (Real.continuousAt_rpow_const y (p - 1) (Or.inr (by linarith))).continuousWithinAt)
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1]
        have h := Real.hasDerivAt_rpow_const (x := y) (p := p - 1) (Or.inl hy0.ne')
        simpa [show p - 1 - 1 = p - 2 by ring] using h)
    have hdiff : b ^ (p - 1) - a ^ (p - 1) = (p - 1) * ξ ^ (p - 2) * (δ / 2) := by
      have hba : b - a = δ / 2 := by linarith
      rw [hba, eq_div_iff hδ2.ne'] at hslope; exact hslope.symm
    have hξ_pos : 0 < ξ := by linarith
    have hξ_le : ξ ≤ R + δ / 2 := by linarith
    have hpow_le : (R + δ / 2) ^ (p - 2) ≤ ξ ^ (p - 2) := by
      have hneg : 0 ≤ 2 - p := by linarith
      have h1 : ξ ^ (2 - p) ≤ (R + δ / 2) ^ (2 - p) := Real.rpow_le_rpow hξ_pos.le hξ_le hneg
      have h2 : (R + δ / 2) ^ (p - 2) = ((R + δ / 2) ^ (2 - p))⁻¹ := by
        rw [← Real.rpow_neg (by linarith)]; congr 1; ring
      have h3 : ξ ^ (p - 2) = (ξ ^ (2 - p))⁻¹ := by
        rw [← Real.rpow_neg hξ_pos.le]; congr 1; ring
      rw [h2, h3]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _) h1
    rw [hdiff]
    have hp_pos : 0 < p := by linarith
    have hpm : 0 < p - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (mul_nonneg hp_pos.le hpm.le) hδ2.le)]
  · push Not at hp2
    have hpm1 : 1 ≤ p - 1 := by linarith
    have hsup := rpow_add_ge_add_rpow ha hδ2.le hpm1
    rw [← hsep] at hsup
    have hval : p * (δ / 2) ^ p / (δ / 2) = p * (δ / 2) ^ (p - 1) := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hδ2.ne']
    rw [hval]
    have hp_pos : 0 < p := by linarith
    nlinarith

/-- Explicit uniform lower bound on `bregmanRpow p t g` for `t, g ∈ [0, R]` with `|t - g| ≥ δ`. -/
private lemma bregmanRpow_ge_modulus {p R δ t g : ℝ} (hp : 1 < p) (hR : 0 ≤ R) (hδ : 0 < δ)
    (ht0 : 0 ≤ t) (htR : t ≤ R) (hg0 : 0 ≤ g) (hgR : g ≤ R) (hsep : δ ≤ |t - g|) :
    bregmanModulus p R δ ≤ bregmanRpow p t g := by
  have hδ2 : 0 < δ / 2 := by linarith
  have hderiv_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → p * u ^ (p - 1) ≤ p * v ^ (p - 1) :=
    fun u v hu huv => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv (by linarith)) (by linarith)
  have hmvt_ge : ∀ a b : ℝ, 0 ≤ a → a ≤ b → p * a ^ (p - 1) * (b - a) ≤ b ^ p - a ^ p := by
    intro a b ha hab
    have := bregmanRpow_nonneg hp (le_trans ha hab) ha
    unfold bregmanRpow at this; linarith
  have hmvt_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ^ p - a ^ p ≤ p * b ^ (p - 1) * (b - a) := by
    intro a b ha hab
    have := bregmanRpow_nonneg hp ha (le_trans ha hab)
    unfold bregmanRpow at this; linarith
  rcases le_total g t with hgt | htg
  · have htg_sep : g + δ ≤ t := by rw [abs_of_nonneg (by linarith)] at hsep; linarith
    set m : ℝ := g + δ / 2 with hm_def
    have h1 := hmvt_ge g m hg0 (by linarith [hm_def])
    have h2 := hmvt_ge m t (by linarith [hm_def]) (by linarith [hm_def])
    have hgap := rpow_deriv_gap_ge hp hR hδ hg0 (by linarith [hm_def] : m ≤ R + δ / 2) hm_def
    have hgap_mul : bregmanModulus p R δ ≤ p * (m ^ (p - 1) - g ^ (p - 1)) * (δ / 2) := by
      have := mul_le_mul_of_nonneg_right hgap hδ2.le
      rwa [div_mul_cancel₀ _ hδ2.ne'] at this
    have hgap_nn : 0 ≤ p * (m ^ (p - 1) - g ^ (p - 1)) := by
      have := hderiv_mono g m hg0 (by linarith [hm_def]); linarith
    unfold bregmanRpow
    nlinarith [hm_def]
  · have hgt_sep : t + δ ≤ g := by rw [abs_of_nonpos (by linarith)] at hsep; linarith
    set m : ℝ := g - δ / 2 with hm_def
    have hm0 : 0 ≤ m := by linarith [hm_def]
    have h1 := hmvt_le t m ht0 (by linarith [hm_def])
    have h2 := hmvt_le m g hm0 (by linarith [hm_def])
    have hgap := rpow_deriv_gap_ge hp hR hδ hm0 (by linarith [hm_def] : g ≤ R + δ / 2) (by linarith [hm_def])
    have hgap_mul : bregmanModulus p R δ ≤ p * (g ^ (p - 1) - m ^ (p - 1)) * (δ / 2) := by
      have := mul_le_mul_of_nonneg_right hgap hδ2.le
      rwa [div_mul_cancel₀ _ hδ2.ne'] at this
    have hgap_nn : 0 ≤ p * (g ^ (p - 1) - m ^ (p - 1)) := by
      have := hderiv_mono m g hm0 (by linarith [hm_def]); linarith
    unfold bregmanRpow
    nlinarith [hm_def]

/-- Exact overlapping-branch `(0, q^k * ordTwo q)` step lower bound for `syrLpPow q ρ p` (`p > 1`). -/
private lemma syrLpPow_succ_ge_add_overlap {q : ℕ} [NeZero q] (hq : Odd q) {ρ p : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 < p) (m k : ℕ) :
    let K := q ^ k * ordTwo q
    let T : ZMod (q ^ m) → ZMod (q ^ m) :=
      fun z => (2 : ZMod (q ^ m)) ^ K * z + (tShift q (q ^ k) : ZMod (q ^ m))
    let cK : ℝ := (2 ^ p - 2) * (q : ℝ) ^ (p - 1) * ρ ^ p * ((1 - ρ) ^ K) ^ p
    alphaP q ρ p * syrLpPow q ρ p m +
      cK * (((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m),
        (min (syrDensity q ρ m z) (syrDensity q ρ m (T z))) ^ p) ≤
      syrLpPow q ρ p (m + 1) := by
  intro K T cK
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
  have h1ρ : 0 < 1 - ρ := by linarith
  have hK_pos : 0 < K := Nat.mul_pos (pow_pos hq.pos k) (ordTwo_pos hq)
  have hK_ne : (0 : ℕ) ≠ K := hK_pos.ne
  -- Pointwise lower bound at each `x : ZMod (q^(m+1))`
  have hperx : ∀ x : ZMod (q ^ (m + 1)),
      let fa : ℕ → ℝ := fun a => geomBiased ρ a * stepPushBiased q ρ m a x
      Summable (fun a : ℕ => (fa a) ^ p) ∧
      (∑' a : ℕ, (fa a) ^ p) + (2 ^ p - 2) * (min (fa 0) (fa K)) ^ p ≤
        (syrDistBiased q ρ (m + 1) x) ^ p := by
    intro x fa
    have hfa_nn : ∀ a : ℕ, 0 ≤ fa a := fun a =>
      mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x)
    have hs_fa : Summable fa :=
      Summable.of_nonneg_of_le hfa_nn
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_le_one q hρ0 hρ1 m a x))
        (summable_geomBiased hρ0 hρ1)
    have hs_fap : Summable (fun a : ℕ => (fa a) ^ p) := (tsum_rpow_le_rpow_tsum hfa_nn hs_fa hp1).1
    refine ⟨hs_fap, ?_⟩
    rw [syrDistBiased_succ_eq_tsum hq hρ0 hρ1 m x]
    let fb : ℕ → ℝ := fun a => if a = 0 ∨ a = K then 0 else fa a
    have hfb_nn : ∀ a : ℕ, 0 ≤ fb a := fun a => by dsimp only [fb]; split_ifs; exact le_rfl; exact hfa_nn a
    have hs_fb : Summable fb :=
      Summable.of_nonneg_of_le hfb_nn (fun a => by dsimp only [fb]; split_ifs; exact hfa_nn a; exact le_rfl) hs_fa
    have hsplit : ∀ a : ℕ, fa a = (if a = 0 then fa 0 else 0) + ((if a = K then fa K else 0) + fb a) := by
      intro a; dsimp only [fb]
      by_cases h0 : a = 0
      · subst h0; simp [hK_ne]
      · by_cases hK : a = K
        · subst hK; simp [hK_ne.symm]
        · simp [h0, hK]
    have htsum_split : ∑' a : ℕ, fa a = (fa 0 + fa K) + ∑' a : ℕ, fb a := by
      have hs0 : Summable (fun a : ℕ => if a = 0 then fa 0 else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun b hb => by simp only [Finset.mem_singleton] at hb; simp [hb]
      have hsK : Summable (fun a : ℕ => if a = K then fa K else 0) :=
        summable_of_ne_finset_zero (s := {K}) fun b hb => by simp only [Finset.mem_singleton] at hb; simp [hb]
      have h1 : ∑' a : ℕ, fa a = (∑' a : ℕ, if a = 0 then fa 0 else 0) +
          ((∑' a : ℕ, if a = K then fa K else 0) + ∑' a : ℕ, fb a) := by
        conv_lhs => rw [show fa = fun a => (if a = 0 then fa 0 else 0) +
          ((if a = K then fa K else 0) + fb a) from funext hsplit]
        rw [hs0.tsum_add (hsK.add hs_fb), hsK.tsum_add hs_fb]
      rw [tsum_ite_eq, tsum_ite_eq] at h1
      linarith
    have htsum_p_split : ∑' a : ℕ, (fa a) ^ p = (fa 0) ^ p + (fa K) ^ p + ∑' a : ℕ, (fb a) ^ p := by
      have hs0 : Summable (fun a : ℕ => if a = 0 then (fa 0) ^ p else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun b hb => by simp only [Finset.mem_singleton] at hb; simp [hb]
      have hsK : Summable (fun a : ℕ => if a = K then (fa K) ^ p else 0) :=
        summable_of_ne_finset_zero (s := {K}) fun b hb => by simp only [Finset.mem_singleton] at hb; simp [hb]
      have hs_fbp : Summable (fun a : ℕ => (fb a) ^ p) := (tsum_rpow_le_rpow_tsum hfb_nn hs_fb hp1).1
      have hsp : ∀ a : ℕ, (fa a) ^ p =
          (if a = 0 then (fa 0) ^ p else 0) + ((if a = K then (fa K) ^ p else 0) + (fb a) ^ p) := by
        intro a; dsimp only [fb]
        by_cases h0 : a = 0
        · subst h0; simp [hK_ne, Real.zero_rpow hp0.ne']
        · by_cases hK : a = K
          · subst hK; simp [hK_ne.symm, Real.zero_rpow hp0.ne']
          · simp [h0, hK]
      have h1 : ∑' a : ℕ, (fa a) ^ p = (∑' a : ℕ, if a = 0 then (fa 0) ^ p else 0) +
          ((∑' a : ℕ, if a = K then (fa K) ^ p else 0) + ∑' a : ℕ, (fb a) ^ p) := by
        conv_lhs => rw [show (fun a => (fa a) ^ p) = fun a => (if a = 0 then (fa 0) ^ p else 0) +
          ((if a = K then (fa K) ^ p else 0) + (fb a) ^ p) from funext hsp]
        rw [hs0.tsum_add (hsK.add hs_fbp), hsK.tsum_add hs_fbp]
      rw [tsum_ite_eq, tsum_ite_eq] at h1
      linarith
    have hstep1 : (fa 0 + fa K) ^ p + (∑' a : ℕ, fb a) ^ p ≤ ((fa 0 + fa K) + ∑' a : ℕ, fb a) ^ p :=
      rpow_add_ge_add_rpow (add_nonneg (hfa_nn 0) (hfa_nn K)) (tsum_nonneg hfb_nn) hp1
    have hstep2 : ∑' a : ℕ, (fb a) ^ p ≤ (∑' a : ℕ, fb a) ^ p :=
      (tsum_rpow_le_rpow_tsum hfb_nn hs_fb hp1).2
    have hstep3 := rpow_add_sub_ge_min_rpow (hfa_nn 0) (hfa_nn K) hp
    change _ ≤ (∑' a : ℕ, fa a) ^ p
    rw [htsum_split, htsum_p_split]
    linarith
  -- Sum over `x : ZMod (q^(m+1))`
  have hsum_all := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (hperx x).2
  rw [Finset.sum_add_distrib] at hsum_all
  -- Evaluate the diagonal part identically to `theorem_syrLpPow_diagonal_superadditivity`
  have hdiag_eq :
      (∑ x : ZMod (q ^ (m + 1)), ∑' a : ℕ, (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p) =
        (ρ ^ p / (1 - (1 - ρ) ^ p)) * ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ p := by
    rw [(Summable.tsum_finsetSum fun x _ => (hperx x).1).symm]
    have hterm : ∀ a : ℕ,
        (∑ x : ZMod (q ^ (m + 1)), (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p) =
          (geomBiased ρ a) ^ p * ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ p := by
      intro a
      have hmul : ∀ x : ZMod (q ^ (m + 1)),
          (geomBiased ρ a * stepPushBiased q ρ m a x) ^ p =
            (geomBiased ρ a) ^ p * (stepPushBiased q ρ m a x) ^ p := fun x =>
        Real.mul_rpow (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x)
      simp_rw [hmul, ← Finset.mul_sum, sum_stepPushBiased_rpow hq ρ hp0 m a]
    simp_rw [hterm, tsum_mul_right, (tsum_geomBiased_rpow hρ0 hρ1 hp0).2]
  -- Lower bound the overlap sum over `x ∈ image (syrStepMap q m 1)`
  let f0 : ZMod (q ^ m) → ZMod (q ^ (m + 1)) := syrStepMap q m ⟨1, Nat.succ_pos 0⟩
  have hf0_inj : Function.Injective f0 := syrStepMap_injective hq m 0
  have hoverlap_ge :
      (2 ^ p - 2) * (ρ * (1 - ρ) ^ K) ^ p *
        ∑ z : ZMod (q ^ m), (min (syrDistBiased q ρ m z) (syrDistBiased q ρ m (T z))) ^ p ≤
      ∑ x : ZMod (q ^ (m + 1)),
        (2 ^ p - 2) * (min (geomBiased ρ 0 * stepPushBiased q ρ m 0 x)
          (geomBiased ρ K * stepPushBiased q ρ m K x)) ^ p := by
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p - 2 := by
      have : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
      rw [Real.rpow_one] at this; linarith
    have hsub : ∑ x ∈ (Finset.univ : Finset (ZMod (q ^ m))).image f0,
        (2 ^ p - 2) * (min (geomBiased ρ 0 * stepPushBiased q ρ m 0 x)
          (geomBiased ρ K * stepPushBiased q ρ m K x)) ^ p ≤
        ∑ x : ZMod (q ^ (m + 1)),
          (2 ^ p - 2) * (min (geomBiased ρ 0 * stepPushBiased q ρ m 0 x)
            (geomBiased ρ K * stepPushBiased q ρ m K x)) ^ p :=
      Finset.sum_le_univ_sum_of_nonneg fun x =>
        mul_nonneg h2p_pos.le (Real.rpow_nonneg (le_min
          (mul_nonneg (geomBiased_nonneg hρ0 hρ1 0) (stepPushBiased_nonneg q hρ0 hρ1 m 0 x))
          (mul_nonneg (geomBiased_nonneg hρ0 hρ1 K) (stepPushBiased_nonneg q hρ0 hρ1 m K x))) p)
    refine le_trans ?_ hsub
    rw [Finset.sum_image (fun z₁ _ z₂ _ h => hf0_inj h), Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hf0_eq_fK : f0 z = syrStepMap q m ⟨K + 1, Nat.succ_pos K⟩ (T z) := by
      have hshift := (syrStepMap_eq_iff_shift hq m 0 K z (T z)).mpr ⟨q ^ k, rfl, rfl⟩
      simpa [f0, zero_add] using hshift
    have hp0_val : stepPushBiased q ρ m 0 (f0 z) = syrDistBiased q ρ m z :=
      stepPushBiased_apply_stepMap hq ρ m 0 z
    have hpK_val : stepPushBiased q ρ m K (f0 z) = syrDistBiased q ρ m (T z) := by
      rw [hf0_eq_fK]; exact stepPushBiased_apply_stepMap hq ρ m K (T z)
    rw [hp0_val, hpK_val]
    have hg0 : geomBiased ρ 0 = ρ := by unfold geomBiased; simp
    have hgK : geomBiased ρ K = ρ * (1 - ρ) ^ K := rfl
    have h1ρK_le : (1 - ρ) ^ K ≤ 1 := pow_le_one₀ h1ρ.le (by linarith)
    have hmin_ge : (ρ * (1 - ρ) ^ K) * min (syrDistBiased q ρ m z) (syrDistBiased q ρ m (T z)) ≤
        min (geomBiased ρ 0 * syrDistBiased q ρ m z) (geomBiased ρ K * syrDistBiased q ρ m (T z)) := by
      rw [hg0, hgK]
      refine le_min ?_ ?_
      · calc (ρ * (1 - ρ) ^ K) * min (syrDistBiased q ρ m z) (syrDistBiased q ρ m (T z))
            ≤ (ρ * (1 - ρ) ^ K) * syrDistBiased q ρ m z :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ ≤ ρ * syrDistBiased q ρ m z :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hρ0.le h1ρK_le)
                (syrDistBiased_nonneg q hρ0 hρ1 m z)
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hrpow_ge := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (le_min (syrDistBiased_nonneg q hρ0 hρ1 m z) (syrDistBiased_nonneg q hρ0 hρ1 m (T z))))
      hmin_ge hp0.le
    rw [Real.mul_rpow (by positivity)
      (le_min (syrDistBiased_nonneg q hρ0 hρ1 m z) (syrDistBiased_nonneg q hρ0 hρ1 m (T z)))] at hrpow_ge
    have hmul := mul_le_mul_of_nonneg_left hrpow_ge h2p_pos.le
    linarith
  -- Multiply by `q^((m+1)*(p-1))` and rewrite in terms of `syrDensity`
  have hq_split : (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p - 1)) =
      (q : ℝ) ^ (p - 1) * (q : ℝ) ^ ((m : ℝ) * (p - 1)) := by
    rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
  have hdens_sum : (q : ℝ) ^ ((m : ℝ) * (p - 1)) *
      ∑ z : ZMod (q ^ m), (min (syrDistBiased q ρ m z) (syrDistBiased q ρ m (T z))) ^ p =
      ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (min (syrDensity q ρ m z) (syrDensity q ρ m (T z))) ^ p := by
    have hqm_rpow : ((q : ℝ) ^ m) ^ p = (q : ℝ) ^ ((m : ℝ) * p) := by
      rw [← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_mul hq_pos.le]
    have hpt : ∀ z : ZMod (q ^ m),
        (min (syrDensity q ρ m z) (syrDensity q ρ m (T z))) ^ p =
          ((q : ℝ) ^ m) ^ p * (min (syrDistBiased q ρ m z) (syrDistBiased q ρ m (T z))) ^ p := by
      intro z
      unfold syrDensity
      rw [← mul_min_of_nonneg _ _ hqm_pos.le,
          Real.mul_rpow hqm_pos.le (le_min (syrDistBiased_nonneg q hρ0 hρ1 m z) (syrDistBiased_nonneg q hρ0 hρ1 m (T z)))]
    simp_rw [hpt, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [hqm_rpow, ← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
    congr 1; ring
  have hcomb : (ρ ^ p / (1 - (1 - ρ) ^ p)) * ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ p +
      (2 ^ p - 2) * (ρ * (1 - ρ) ^ K) ^ p *
        ∑ z : ZMod (q ^ m), (min (syrDistBiased q ρ m z) (syrDistBiased q ρ m (T z))) ^ p ≤
      ∑ x : ZMod (q ^ (m + 1)), (syrDistBiased q ρ (m + 1) x) ^ p := by
    linarith [hdiag_eq, hoverlap_ge, hsum_all]
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hq_pos.le (((m + 1 : ℕ) : ℝ) * (p - 1)))
  rw [mul_add, hq_split] at hmul
  have hterm1 : (q : ℝ) ^ (p - 1) * (q : ℝ) ^ ((m : ℝ) * (p - 1)) *
      (ρ ^ p / (1 - (1 - ρ) ^ p) * ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ p) =
      alphaP q ρ p * syrLpPow q ρ p m := by unfold alphaP syrLpPow; ring
  have hterm2 : (q : ℝ) ^ (p - 1) * (q : ℝ) ^ ((m : ℝ) * (p - 1)) *
      ((2 ^ p - 2) * (ρ * (1 - ρ) ^ K) ^ p *
        ∑ z : ZMod (q ^ m), (min (syrDistBiased q ρ m z) (syrDistBiased q ρ m (T z))) ^ p) =
      cK * (((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m),
        (min (syrDensity q ρ m z) (syrDensity q ρ m (T z))) ^ p) := by
    rw [← hdens_sum, Real.mul_rpow hρ0.le (pow_nonneg h1ρ.le K)]
    dsimp only [cK]; ring
  rw [hterm1, hterm2] at hmul
  unfold syrLpPow at hmul ⊢
  rwa [← hq_split] at hmul

/-- **Pillar 1, Headline Theorem 2 (`theorem_all_p_non_Lp_strict_subcritical`):**
For EVERY odd `q ≥ 3`, EVERY `ρ ∈ (0, 1)`, and EVERY real `p ≥ 1` with `1 < alphaP q ρ p`,
`syrLpPow q ρ p m → +∞` exponentially. -/
theorem theorem_all_p_non_Lp_strict_subcritical {q : ℕ} [NeZero q] (hq : Odd q)
    {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 ≤ p) (hα : 1 < alphaP q ρ p) :
    Tendsto (fun m => syrLpPow q ρ p m) atTop atTop :=
  tendsto_atTop_mono
    ((theorem_syrLpPow_diagonal_superadditivity hq hρ0 hρ1 hp).2.2)
    (tendsto_pow_atTop_atTop_of_one_lt hα)

/-- **Pillar 1, Headline Theorem 3 (`theorem_all_p_non_Lp_critical_curve`):**
For EVERY odd `q ≥ 3`, EVERY `ρ ∈ (0, 1)`, and EVERY real `p > 1` on the exact critical curve
`alphaP q ρ p = 1`, `syrLpPow q ρ p` is unbounded above and tends to `+∞` (zero measure theory:
pure finitary Bregman `L^1`-control + `r = q^k` overlapping-branch contradiction!). -/
theorem theorem_all_p_non_Lp_critical_curve {q : ℕ} [NeZero q] (hq : Odd q)
    {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 < p) (hα : alphaP q ρ p = 1) :
    ¬ BddAbove (Set.range (fun m => syrLpPow q ρ p m)) ∧
    Tendsto (fun m => syrLpPow q ρ p m) atTop atTop := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  have hpm : 0 < p - 1 := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hmono : Monotone (fun m => syrLpPow q ρ p m) :=
    monotone_nat_of_le_succ fun m => lemma_syrLpPow_mono hq hρ0 hρ1 hp1 m
  -- First prove `¬ BddAbove (Set.range (syrLpPow q ρ p))`
  have hnot_bdd : ¬ BddAbove (Set.range (fun m => syrLpPow q ρ p m)) := by
    intro hbdd
    let S : Set ℝ := Set.range (fun m => syrLpPow q ρ p m)
    have hS_ne : S.Nonempty := ⟨syrLpPow q ρ p 0, 0, rfl⟩
    set L : ℝ := sSup S
    have hle_L : ∀ m : ℕ, syrLpPow q ρ p m ≤ L := fun m => le_csSup hbdd ⟨m, rfl⟩
    have h1_le_L : 1 ≤ L := (one_le_syrLpPow hq hρ0 hρ1 hp1 0).trans (hle_L 0)
    -- Choose truncation cutoff `R ≥ 1` so that `4 * L / R^(p - 1) ≤ 1 / 8`
    set R : ℝ := max 1 ((32 * L) ^ ((p - 1)⁻¹))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR0 : 0 < R := by linarith
    have hR_tail : 4 * L / R ^ (p - 1) ≤ 1 / 8 := by
      have h32L : 0 < 32 * L := by linarith
      have hge : (32 * L) ^ ((p - 1)⁻¹) ≤ R := le_max_right _ _
      have hpow : 32 * L ≤ R ^ (p - 1) := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg h32L.le _) hge hpm.le
        rwa [← Real.rpow_mul h32L.le, inv_mul_cancel₀ hpm.ne', Real.rpow_one] at this
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hR0 _)]
      linarith
    set γ : ℝ := bregmanModulus p R (1 / 8)
    have hγ_pos : 0 < γ := bregmanModulus_pos hp hR0.le (by norm_num)
    set ε : ℝ := γ / (4 * R)
    have hε_pos : 0 < ε := div_pos hγ_pos (by positivity)
    -- Choose `k` with `L - ε < syrLpPow q ρ p k`
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup hS_ne (show L - ε < L by linarith)
    set K : ℕ := q ^ k * ordTwo q
    set cK : ℝ := (2 ^ p - 2) * (q : ℝ) ^ (p - 1) * ρ ^ p * ((1 - ρ) ^ K) ^ p
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p - 2 := by
      have : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
      rw [Real.rpow_one] at this; linarith
    have hcK_pos : 0 < cK := by
      dsimp only [cK]
      exact mul_pos (mul_pos (mul_pos h2p_pos (Real.rpow_pos_of_pos hq_pos _))
        (Real.rpow_pos_of_pos hρ0 _)) (Real.rpow_pos_of_pos (pow_pos (by linarith) K) _)
    set δstep : ℝ := cK * ((1 : ℝ) / 2) ^ p
    have hδstep_pos : 0 < δstep := mul_pos hcK_pos (Real.rpow_pos_of_pos (by norm_num) _)
    -- Show every step `m ≥ k` increases `syrLpPow` by at least `δstep`
    have hstep : ∀ m : ℕ, k ≤ m → syrLpPow q ρ p m + δstep ≤ syrLpPow q ρ p (m + 1) := by
      intro m hkm
      have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
      have hqm_ne : (q : ℝ) ^ m ≠ 0 := hqm_pos.ne'
      set T : ZMod (q ^ m) → ZMod (q ^ m) :=
        fun z => (2 : ZMod (q ^ m)) ^ K * z + (tShift q (q ^ k) : ZMod (q ^ m))
      have hT_bij : Function.Bijective T := by
        have hinv : ∀ z : ZMod (q ^ m),
            (invTwo (q ^ m)) ^ K * (T z - (tShift q (q ^ k) : ZMod (q ^ m))) = z := by
          intro z; dsimp only [T]; rw [add_sub_cancel_right, ← mul_assoc, pow_invTwo_mul_pow_two hq.pow, one_mul]
        have hinj : Function.Injective T := fun z₁ z₂ h => by
          have := congrArg (fun w => (invTwo (q ^ m)) ^ K * (w - (tShift q (q ^ k) : ZMod (q ^ m)))) h
          rwa [hinv, hinv] at this
        exact (Finite.injective_iff_bijective).mp hinj
      -- `T` fixes every mod-`q^k` fiber
      have hproj_T : ∀ z : ZMod (q ^ m), projHom q hkm (T z) = projHom q hkm z := by
        intro z; dsimp only [T]
        rw [map_add, map_mul, map_pow, map_ofNat, map_natCast]
        have ht0 : (tShift q (q ^ k) : ZMod (q ^ k)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (q_pow_dvd_tShift_q_pow hq k)
        have h2_1 : (2 : ZMod (q ^ k)) ^ K = 1 := by
          have hnat := q_mul_tShift_add_one q (q ^ k)
          have hc := congrArg (fun n : ℕ => (n : ZMod (q ^ k))) hnat
          push_cast at hc
          rw [ht0, mul_zero, add_zero] at hc
          exact hc.symm
        rw [ht0, h2_1, one_mul, add_zero]
      let h : ZMod (q ^ m) → ℝ := syrDensity q ρ m
      let g : ZMod (q ^ m) → ℝ := fun z => syrDensity q ρ k (projHom q hkm z)
      have hh_nn : ∀ z, 0 ≤ h z := fun z => mul_nonneg hqm_pos.le (syrDistBiased_nonneg q hρ0 hρ1 m z)
      have hg_nn : ∀ z, 0 ≤ g z := fun z => mul_nonneg (pow_nonneg hq_pos.le k) (syrDistBiased_nonneg q hρ0 hρ1 k _)
      have hg_T : ∀ z, g (T z) = g z := fun z => by dsimp only [g]; rw [hproj_T z]
      -- Average of `h` is `1`, average of `h^p` is `syrLpPow m`, average of `g^p` is `syrLpPow k`
      have havg_h : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), h z = 1 := by
        dsimp only [h, syrDensity]
        rw [← Finset.mul_sum, sum_syrDistBiased_eq_one q hρ0 hρ1 m, mul_one, inv_mul_cancel₀ hqm_ne]
      have havg_hp : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (h z) ^ p = syrLpPow q ρ p m :=
        (syrLpPow_eq_avg_density_rpow q hρ0 hρ1 m).symm
      have havg_gp : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (g z) ^ p = syrLpPow q ρ p k := by
        have hfib : (∑ z : ZMod (q ^ m), (g z) ^ p) =
            ∑ y : ZMod (q ^ k),
              ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y), (g z) ^ p :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        rw [hfib]
        have hper : ∀ y : ZMod (q ^ k),
            (∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y), (g z) ^ p) =
              (q : ℝ) ^ (m - k) * (syrDensity q ρ k y) ^ p := by
          intro y
          have hcon : ∀ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y),
              (g z) ^ p = (syrDensity q ρ k y) ^ p := fun z hz => by
            dsimp only [g]; rw [(Finset.mem_filter.mp hz).2]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, card_projHom_fiber hkm y, Nat.cast_pow]
        simp_rw [hper, ← Finset.mul_sum]
        rw [syrLpPow_eq_avg_density_rpow q hρ0 hρ1 k]
        have hpow : (q : ℝ) ^ m = (q : ℝ) ^ (m - k) * (q : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkm]
        have hqmk_ne : (q : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero _ hq_pos.ne'
        have hqk_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ hq_pos.ne'
        rw [hpow]; field_simp [hqmk_ne, hqk_ne]
      -- Exact conditional-expectation orthogonality: `∑ z, g(z)^(p-1) * (h z - g z) = 0`
      have havg_breg : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), bregmanRpow p (h z) (g z) =
          syrLpPow q ρ p m - syrLpPow q ρ p k := by
        have horth : ∑ z : ZMod (q ^ m), p * (g z) ^ (p - 1) * (h z - g z) = 0 := by
          have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod (q ^ m))))
            (t := (Finset.univ : Finset (ZMod (q ^ k))))
            (g := projHom q hkm) (fun _ _ => Finset.mem_univ _)
            (fun z => p * (g z) ^ (p - 1) * (h z - g z))).symm
          rw [hfib]
          refine Finset.sum_eq_zero fun y _ => ?_
          set F := Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y)
          have hcon : ∀ z ∈ F, p * (g z) ^ (p - 1) * (h z - g z) =
              (p * (syrDensity q ρ k y) ^ (p - 1)) * (h z - syrDensity q ρ k y) := fun z hz => by
            dsimp only [g]; rw [(Finset.mem_filter.mp hz).2]
          rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, Finset.sum_sub_distrib]
          have hsum_hF : ∑ z ∈ F, h z = (q : ℝ) ^ (m - k) * syrDensity q ρ k y := by
            dsimp only [h, syrDensity]
            rw [← Finset.mul_sum, Finset.sum_filter, sum_fiber_syrDistBiased hq hρ0 hρ1 hkm y]
            have hpow : (q : ℝ) ^ m = (q : ℝ) ^ (m - k) * (q : ℝ) ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hkm]
            rw [hpow]; ring
          have hsum_gF : ∑ _z ∈ F, syrDensity q ρ k y = (q : ℝ) ^ (m - k) * syrDensity q ρ k y := by
            rw [Finset.sum_const, nsmul_eq_mul, card_projHom_fiber hkm y, Nat.cast_pow]
          rw [hsum_hF, hsum_gF, sub_self, mul_zero]
        unfold bregmanRpow
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, horth, sub_zero, mul_sub, havg_hp, havg_gp]
      -- Pointwise `L^1` domination on 3 regions
      have hpt_l1 : ∀ z : ZMod (q ^ m),
          |h z - g z| ≤ 1 / 8 + 2 * ((h z) ^ p + (g z) ^ p) / R ^ (p - 1) +
            (R / γ) * bregmanRpow p (h z) (g z) := by
        intro z
        have hbreg_nn : 0 ≤ bregmanRpow p (h z) (g z) := bregmanRpow_nonneg hp (hh_nn z) (hg_nn z)
        have htail_nn : 0 ≤ 2 * ((h z) ^ p + (g z) ^ p) / R ^ (p - 1) :=
          div_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.rpow_nonneg (hh_nn z) p) (Real.rpow_nonneg (hg_nn z) p)))
            (Real.rpow_nonneg hR0.le _)
        by_cases hbig : R < h z ∨ R < g z
        · have hmax_gt : R < max (h z) (g z) := lt_max_iff.mpr hbig
          have hmax_nn : 0 ≤ max (h z) (g z) := le_trans (hh_nn z) (le_max_left _ _)
          have hpow_ge : R ^ (p - 1) ≤ (max (h z) (g z)) ^ (p - 1) :=
            Real.rpow_le_rpow hR0.le hmax_gt.le hpm.le
          have hmul_max : R ^ (p - 1) * max (h z) (g z) ≤ (max (h z) (g z)) ^ p := by
            calc R ^ (p - 1) * max (h z) (g z)
                ≤ (max (h z) (g z)) ^ (p - 1) * max (h z) (g z) := mul_le_mul_of_nonneg_right hpow_ge hmax_nn
              _ = (max (h z) (g z)) ^ p := by
                  rw [← Real.rpow_add_one (lt_trans hR0 hmax_gt).ne', sub_add_cancel]
          have hmax_p_le : (max (h z) (g z)) ^ p ≤ (h z) ^ p + (g z) ^ p := by
            rcases le_total (h z) (g z) with hle | hle
            · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (hh_nn z) p]
            · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (hg_nn z) p]
          have hdiff_le : |h z - g z| ≤ 2 * max (h z) (g z) := by
            have h1 : |h z - g z| ≤ h z + g z := by
              rw [abs_le]; constructor <;> linarith [hh_nn z, hg_nn z]
            linarith [le_max_left (h z) (g z), le_max_right (h z) (g z)]
          have hdiv_ge : 2 * max (h z) (g z) ≤ 2 * ((h z) ^ p + (g z) ^ p) / R ^ (p - 1) := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hR0 _)]
            nlinarith
          have hbreg_term_nn : 0 ≤ (R / γ) * bregmanRpow p (h z) (g z) :=
            mul_nonneg (div_nonneg hR0.le hγ_pos.le) hbreg_nn
          linarith
        · push Not at hbig
          rcases hbig with ⟨hhR, hgR⟩
          by_cases hsm : |h z - g z| < 1 / 8
          · have hbreg_term_nn : 0 ≤ (R / γ) * bregmanRpow p (h z) (g z) :=
              mul_nonneg (div_nonneg hR0.le hγ_pos.le) hbreg_nn
            linarith
          · push Not at hsm
            have hbreg_ge : γ ≤ bregmanRpow p (h z) (g z) :=
              bregmanRpow_ge_modulus hp hR0.le (by norm_num) (hh_nn z) hhR (hg_nn z) hgR hsm
            have hdiff_le_R : |h z - g z| ≤ R := by
              rw [abs_le]; constructor <;> linarith [hh_nn z, hg_nn z]
            have hR_le : R ≤ (R / γ) * bregmanRpow p (h z) (g z) := by
              calc R = (R / γ) * γ := by field_simp [hγ_pos.ne']
                _ ≤ (R / γ) * bregmanRpow p (h z) (g z) :=
                    mul_le_mul_of_nonneg_left hbreg_ge (div_nonneg hR0.le hγ_pos.le)
            linarith
      -- Average pointwise bound to get `E[|h - g|] ≤ 1 / 2`
      have hl1_hg : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), |h z - g z| ≤ 1 / 2 := by
        have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt_l1 z
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            ZMod.card, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum] at hsum
        have hsum_tail : ∑ z : ZMod (q ^ m), 2 * ((h z) ^ p + (g z) ^ p) / R ^ (p - 1) =
            (2 / R ^ (p - 1)) * ((∑ z : ZMod (q ^ m), (h z) ^ p) + ∑ z : ZMod (q ^ m), (g z) ^ p) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hsum_tail] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hqm_pos.le)
        rw [mul_add, mul_add] at hmul
        have ht1 : ((q : ℝ) ^ m)⁻¹ * ((q : ℝ) ^ m * (1 / 8)) = 1 / 8 := by field_simp [hqm_ne]
        have ht2 : ((q : ℝ) ^ m)⁻¹ * ((2 / R ^ (p - 1)) *
            ((∑ z : ZMod (q ^ m), (h z) ^ p) + ∑ z : ZMod (q ^ m), (g z) ^ p)) =
            (2 / R ^ (p - 1)) * (syrLpPow q ρ p m + syrLpPow q ρ p k) := by
          rw [← havg_hp, ← havg_gp]; ring
        have ht3 : ((q : ℝ) ^ m)⁻¹ * ((R / γ) * ∑ z : ZMod (q ^ m), bregmanRpow p (h z) (g z)) =
            (R / γ) * (syrLpPow q ρ p m - syrLpPow q ρ p k) := by
          rw [← havg_breg]; ring
        rw [ht1, ht2, ht3] at hmul
        have htail_bd : (2 / R ^ (p - 1)) * (syrLpPow q ρ p m + syrLpPow q ρ p k) ≤ 1 / 8 := by
          calc (2 / R ^ (p - 1)) * (syrLpPow q ρ p m + syrLpPow q ρ p k)
              ≤ (2 / R ^ (p - 1)) * (L + L) :=
                mul_le_mul_of_nonneg_left (add_le_add (hle_L m) (hle_L k)) (by positivity)
            _ = 4 * L / R ^ (p - 1) := by ring
            _ ≤ 1 / 8 := hR_tail
        have hbreg_bd : (R / γ) * (syrLpPow q ρ p m - syrLpPow q ρ p k) ≤ 1 / 4 := by
          have hdiff_le : syrLpPow q ρ p m - syrLpPow q ρ p k ≤ ε := by linarith [hle_L m]
          calc (R / γ) * (syrLpPow q ρ p m - syrLpPow q ρ p k)
              ≤ (R / γ) * ε := mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hR0.le hγ_pos.le)
            _ = 1 / 4 := by dsimp only [ε]; field_simp [hR0.ne', hγ_pos.ne']
        linarith
      -- Triangle inequality `E[|h - h ∘ T|] ≤ 2 * E[|h - g|] ≤ 1`
      have hl1_hT : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), |h z - h (T z)| ≤ 1 := by
        have htri : ∀ z : ZMod (q ^ m), |h z - h (T z)| ≤ |h z - g z| + |h (T z) - g (T z)| := by
          intro z
          rw [hg_T z]
          calc |h z - h (T z)| = |(h z - g z) - (h (T z) - g z)| := by ring_nf
            _ ≤ |h z - g z| + |h (T z) - g z| := abs_sub _ _
        have hsum_T : ∑ z : ZMod (q ^ m), |h (T z) - g (T z)| = ∑ z : ZMod (q ^ m), |h z - g z| :=
          Fintype.sum_bijective T hT_bij _ _ (fun _ => rfl)
        have hsum_le : ∑ z : ZMod (q ^ m), |h z - h (T z)| ≤ 2 * ∑ z : ZMod (q ^ m), |h z - g z| := by
          have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => htri z
          rw [Finset.sum_add_distrib, hsum_T] at this; linarith
        have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hqm_pos.le)
        linarith
      -- Average of `min(h, h ∘ T)` is `≥ 1/2`, hence by Jensen average of `min(h, h ∘ T)^p` is `≥ (1/2)^p`
      have havg_min : (1 : ℝ) / 2 ≤ ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), min (h z) (h (T z)) := by
        have hmin_id : ∀ z : ZMod (q ^ m), min (h z) (h (T z)) = (h z + h (T z) - |h z - h (T z)|) / 2 := by
          intro z
          rcases le_total (h z) (h (T z)) with hle | hle
          · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; ring
        have hsum_hT : ∑ z : ZMod (q ^ m), h (T z) = ∑ z : ZMod (q ^ m), h z :=
          Fintype.sum_bijective T hT_bij _ _ (fun _ => rfl)
        simp_rw [hmin_id, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_hT]
        have heq : ((q : ℝ) ^ m)⁻¹ * ((∑ z : ZMod (q ^ m), h z + ∑ z : ZMod (q ^ m), h z -
            ∑ z : ZMod (q ^ m), |h z - h (T z)|) / 2) =
            ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), h z -
              (1 / 2) * (((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), |h z - h (T z)|) := by ring
        rw [heq, havg_h]; linarith
      have havg_min_p : ((1 : ℝ) / 2) ^ p ≤
          ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (min (h z) (h (T z))) ^ p := by
        have hne : (Finset.univ : Finset (ZMod (q ^ m))).Nonempty := ⟨0, Finset.mem_univ _⟩
        have hj := rpow_sum_le_card_rpow_mul_sum_rpow hne
          (fun z _ => le_min (hh_nn z) (hh_nn (T z))) hp1
        rw [Finset.card_univ, ZMod.card, Nat.cast_pow] at hj
        have hpow_le := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) havg_min hp0.le
        rw [Real.mul_rpow (inv_nonneg.mpr hqm_pos.le)
          (Finset.sum_nonneg fun z _ => le_min (hh_nn z) (hh_nn (T z)))] at hpow_le
        have hcomb : (((q : ℝ) ^ m)⁻¹) ^ p * (∑ z : ZMod (q ^ m), min (h z) (h (T z))) ^ p ≤
            ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (min (h z) (h (T z))) ^ p := by
          calc (((q : ℝ) ^ m)⁻¹) ^ p * (∑ z : ZMod (q ^ m), min (h z) (h (T z))) ^ p
              ≤ (((q : ℝ) ^ m)⁻¹) ^ p * (((q : ℝ) ^ m) ^ (p - 1) * ∑ z : ZMod (q ^ m), (min (h z) (h (T z))) ^ p) :=
                mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (inv_nonneg.mpr hqm_pos.le) p)
            _ = (((q : ℝ) ^ m)⁻¹) ^ p * ((q : ℝ) ^ m) ^ (p - 1) * ∑ z : ZMod (q ^ m), (min (h z) (h (T z))) ^ p := by ring
            _ = ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (min (h z) (h (T z))) ^ p := by
                congr 1
                rw [Real.inv_rpow hqm_pos.le, ← Real.rpow_neg hqm_pos.le, ← Real.rpow_add hqm_pos,
                    show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]
        exact hpow_le.trans hcomb
      have hov := syrLpPow_succ_ge_add_overlap hq hρ0 hρ1 hp m k
      rw [hα, one_mul] at hov
      have hmul := mul_le_mul_of_nonneg_left havg_min_p hcK_pos.le
      linarith
    -- Induct `N` steps from `k` to contradict `syrLpPow q ρ p (k + N) ≤ L`
    have hlin : ∀ N : ℕ, syrLpPow q ρ p k + (N : ℝ) * δstep ≤ syrLpPow q ρ p (k + N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 := hstep (k + N) (Nat.le_add_right k N)
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
        have : k + (N + 1) = (k + N) + 1 := by omega
        rw [this]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((L - syrLpPow q ρ p k) / δstep)
    have h1 := hlin N
    have h2 := hle_L (k + N)
    have h3 : L - syrLpPow q ρ p k < (N : ℝ) * δstep := (div_lt_iff₀ hδstep_pos).mp hN
    linarith
  refine ⟨hnot_bdd, ?_⟩
  rw [tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  apply hnot_bdd
  refine ⟨M, ?_⟩
  rintro _ ⟨m, rfl⟩
  obtain ⟨n, hmn, hlt⟩ := hnot m
  exact (hmono hmn).trans hlt.le

/-- **Pillar 1, Headline Theorem 4 (`theorem_universal_all_p_non_Lp_boundary`):**
Unified All-`p > 1` Non-`L^p` Phase Boundary: for EVERY odd `q ≥ 3`, EVERY `ρ ∈ (0, 1)`,
and EVERY real `p > 1`, `alphaP q ρ p ≥ 1` unconditionally forces
`¬ BddAbove (Set.range (syrLpPow q ρ p))` and `Tendsto (syrLpPow q ρ p) atTop atTop`. -/
theorem theorem_universal_all_p_non_Lp_boundary {q : ℕ} [NeZero q] (hq : Odd q)
    {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 < p) (hα : 1 ≤ alphaP q ρ p) :
    ¬ BddAbove (Set.range (fun m => syrLpPow q ρ p m)) ∧
    Tendsto (fun m => syrLpPow q ρ p m) atTop atTop := by
  rcases eq_or_lt_of_le hα with heq | hlt
  · exact theorem_all_p_non_Lp_critical_curve hq hρ0 hρ1 hp heq.symm
  · have htend := theorem_all_p_non_Lp_strict_subcritical hq hρ0 hρ1 hp.le hlt
    refine ⟨?_, htend⟩
    intro ⟨M, hM⟩
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp htend) (M + 1)
    have h1 := hM ⟨m, rfl⟩
    have h2 := hm m le_rfl
    linarith

/-- **Pillar 1, Crown Corollary (`corollary_classical_non_Lp_all_odd_ge_five`):**
For ALL odd `q ≥ 5` and ALL real `p > 1`, classical `ρ = 1/2` satisfies `1 < alphaP q (1/2) p`,
hence `μ_q^{(1/2)} ∉ L^p(ℤ_q)` (`¬ BddAbove` and exponential divergence `syrLpPow q (1/2) p → +∞`)
for EVERY `p > 1`! -/
theorem corollary_classical_non_Lp_all_odd_ge_five {q : ℕ} [NeZero q] (hq : Odd q) (hq5 : 5 ≤ q)
    {p : ℝ} (hp : 1 < p) :
    1 < alphaP q (1 / 2) p ∧
    ¬ BddAbove (Set.range (fun m => syrLpPow q (1 / 2) p m)) ∧
    Tendsto (fun m => syrLpPow q (1 / 2) p m) atTop atTop := by
  have hp0 : 0 < p := by linarith
  have hx : 0 < p - 1 := by linarith
  have h5_gt : (2 : ℝ) ^ p - 1 < (5 : ℝ) ^ (p - 1) := by
    let f : ℝ → ℝ := fun x => (5 : ℝ) ^ x - 2 * (2 : ℝ) ^ x + 1
    have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
    have hderiv : ∀ x : ℝ, HasDerivAt f ((5 : ℝ) ^ x * Real.log 5 - 2 * ((2 : ℝ) ^ x * Real.log 2)) x := by
      intro x
      have hd5 : HasDerivAt (fun t : ℝ => (5 : ℝ) ^ t) ((5 : ℝ) ^ x * Real.log 5) x := by
        simpa [mul_comm] using (hasDerivAt_id x).const_rpow (a := (5 : ℝ)) (by norm_num)
      have hd2 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) ((2 : ℝ) ^ x * Real.log 2) x := by
        simpa [mul_comm] using (hasDerivAt_id x).const_rpow (a := (2 : ℝ)) (by norm_num)
      exact (hd5.sub (hd2.const_mul 2)).add_const 1
    have hlog5_gt : 2 * Real.log 2 < Real.log 5 := by
      have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    obtain ⟨ξ, ⟨hξ0, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope f
      (fun x => (5 : ℝ) ^ x * Real.log 5 - 2 * ((2 : ℝ) ^ x * Real.log 2)) hx
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => hderiv x)
    rw [hf0, sub_zero, sub_zero] at hslope
    have h5_ge_2 : (2 : ℝ) ^ ξ ≤ (5 : ℝ) ^ ξ :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hξ0.le
    have h2_pos : 0 < (2 : ℝ) ^ ξ := Real.rpow_pos_of_pos (by norm_num) ξ
    have hderiv_pos : 0 < (5 : ℝ) ^ ξ * Real.log 5 - 2 * ((2 : ℝ) ^ ξ * Real.log 2) := by
      have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
      have h1 : (2 : ℝ) ^ ξ * Real.log 5 ≤ (5 : ℝ) ^ ξ * Real.log 5 :=
        mul_le_mul_of_nonneg_right h5_ge_2 hlog5_pos.le
      have h2 : 2 * ((2 : ℝ) ^ ξ * Real.log 2) < (2 : ℝ) ^ ξ * Real.log 5 := by
        have : 2 * ((2 : ℝ) ^ ξ * Real.log 2) = (2 : ℝ) ^ ξ * (2 * Real.log 2) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left hlog5_gt h2_pos
      linarith
    have hfx_pos : 0 < f (p - 1) := by
      rw [eq_div_iff hx.ne'] at hslope
      rw [← hslope]
      exact mul_pos hderiv_pos hx
    dsimp only [f] at hfx_pos
    have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    linarith
  have hq_ge : (5 : ℝ) ^ (p - 1) ≤ (q : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq5) hx.le
  have hα_gt : 1 < alphaP q (1 / 2) p := by
    unfold alphaP
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12]
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have h12p : ((1 : ℝ) / 2) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num)]
    have hden_pos : 0 < 1 - ((1 : ℝ) / 2) ^ p := by
      have : ((1 : ℝ) / 2) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp0
      linarith
    rw [one_lt_div hden_pos, h12p]
    have hmul : (2 : ℝ) ^ p * (1 - ((2 : ℝ) ^ p)⁻¹) < (2 : ℝ) ^ p * ((q : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p)⁻¹) := by
      have hl : (2 : ℝ) ^ p * (1 - ((2 : ℝ) ^ p)⁻¹) = (2 : ℝ) ^ p - 1 := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ h2p_pos.ne']
      have hr : (2 : ℝ) ^ p * ((q : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p)⁻¹) = (q : ℝ) ^ (p - 1) := by
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ p), mul_assoc, mul_inv_cancel₀ h2p_pos.ne', mul_one]
      rw [hl, hr]; linarith
    exact lt_of_mul_lt_mul_left hmul h2p_pos.le
  have hbd := theorem_universal_all_p_non_Lp_boundary hq (by norm_num) (by norm_num) hp hα_gt.le
  exact ⟨hα_gt, hbd.1, hbd.2⟩

/-- Classical Collatz `q = 3, ρ = 1/2` boundary corollary: `alphaP 3 (1/2) p ≥ 1` for all `p ≥ 2`
(exact equality at `p = 2`), hence `μ_3^{(1/2)} ∉ L^p(ℤ_3)` for EVERY `p ≥ 2`. -/
theorem corollary_classical_collatz_non_Lp_ge_two {p : ℝ} (hp2 : 2 ≤ p) :
    1 ≤ alphaP 3 (1 / 2) p ∧
    ¬ BddAbove (Set.range (fun m => syrLpPow 3 (1 / 2) p m)) ∧
    Tendsto (fun m => syrLpPow 3 (1 / 2) p m) atTop atTop := by
  have hp : 1 < p := by linarith
  have h3_ge : (2 : ℝ) ^ p - 1 ≤ (3 : ℝ) ^ (p - 1) := by
    let f : ℝ → ℝ := fun x => (3 : ℝ) ^ x - 2 * (2 : ℝ) ^ x + 1
    have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
    have hderiv : ∀ x : ℝ, HasDerivAt f ((3 : ℝ) ^ x * Real.log 3 - 2 * ((2 : ℝ) ^ x * Real.log 2)) x := by
      intro x
      have hd3 : HasDerivAt (fun t : ℝ => (3 : ℝ) ^ t) ((3 : ℝ) ^ x * Real.log 3) x := by
        simpa [mul_comm] using (hasDerivAt_id x).const_rpow (a := (3 : ℝ)) (by norm_num)
      have hd2 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) ((2 : ℝ) ^ x * Real.log 2) x := by
        simpa [mul_comm] using (hasDerivAt_id x).const_rpow (a := (2 : ℝ)) (by norm_num)
      exact (hd3.sub (hd2.const_mul 2)).add_const 1
    -- For `x ≥ 1`, `3^x / 2^x = (3/2)^x ≥ 3/2`, and `(3/2) log 3 > 2 log 2` (`27 > 16`)!
    have hlog_ineq : 2 * Real.log 2 < (3 / 2 : ℝ) * Real.log 3 := by
      have h1 : 4 * Real.log 2 < 3 * Real.log 3 := by
        have hl : 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
        have hr : 3 * Real.log 3 = Real.log ((3 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
        rw [hl, hr]; exact Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    have hmono : MonotoneOn f (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx1 : 1 ≤ x := interior_subset hx
          rw [(hderiv x).deriv]
          have hrat : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ x := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hx1
          have h2_pos : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
          have h3_ge' : (3 / 2 : ℝ) * (2 : ℝ) ^ x ≤ (3 : ℝ) ^ x := by
            have := mul_le_mul_of_nonneg_right hrat h2_pos.le
            rwa [Real.div_rpow (by norm_num) (by norm_num), div_mul_cancel₀ _ h2_pos.ne'] at this
          have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_right h3_ge' hlog3_pos.le])
    have hge := hmono (le_rfl : (1 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ p - 1) (by linarith)
    rw [hf1] at hge
    dsimp only [f] at hge
    have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    linarith
  have hα_ge : 1 ≤ alphaP 3 (1 / 2) p := by
    unfold alphaP
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12]
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have h12p : ((1 : ℝ) / 2) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num)]
    have hden_pos : 0 < 1 - ((1 : ℝ) / 2) ^ p := by
      have : ((1 : ℝ) / 2) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
      linarith
    rw [one_le_div hden_pos, h12p]
    have hmul : (2 : ℝ) ^ p * (1 - ((2 : ℝ) ^ p)⁻¹) ≤ (2 : ℝ) ^ p * ((3 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p)⁻¹) := by
      have hl : (2 : ℝ) ^ p * (1 - ((2 : ℝ) ^ p)⁻¹) = (2 : ℝ) ^ p - 1 := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ h2p_pos.ne']
      have hr : (2 : ℝ) ^ p * ((3 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p)⁻¹) = (3 : ℝ) ^ (p - 1) := by
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ p), mul_assoc, mul_inv_cancel₀ h2p_pos.ne', mul_one]
      rw [hl, hr]; exact h3_ge
    exact le_of_mul_le_mul_left hmul h2p_pos
  have hbd := theorem_universal_all_p_non_Lp_boundary (by decide : Odd 3) (by norm_num) (by norm_num) hp hα_ge
  exact ⟨hα_ge, hbd.1, hbd.2⟩

/-! ### Section 1.4: 3-Line Exact Pointwise Domination & Critical `O(m)` Tauberian Reduction -/

/-- **Pillar 1, Headline Theorem 5 (`theorem_pointwise_domination`):**
3-Line Exact Pointwise Domination (Wave 254D Theorem 1C(1)):
for EVERY `q ≥ 1`, EVERY `1 < s₀ < s`, EVERY `m : ℕ`, and EVERY `y : ZMod (q^m)`:
`syrDistBiased q (1/s₀) m y ≤ (s / s₀)^m * syrDistBiased q (1/s) m y` and
`syrDensity q (1/s₀) m y ≤ (s / s₀)^m * syrDensity q (1/s) m y`. -/
theorem theorem_pointwise_domination (q : ℕ) [NeZero q] {s₀ s : ℝ}
    (hs₀ : 1 < s₀) (hs : s₀ < s) (m : ℕ) (y : ZMod (q ^ m)) :
    syrDistBiased q (1 / s₀) m y ≤ (s / s₀) ^ m * syrDistBiased q (1 / s) m y ∧
    syrDensity q (1 / s₀) m y ≤ (s / s₀) ^ m * syrDensity q (1 / s) m y := by
  have hs₀_pos : 0 < s₀ := by linarith
  have hs_pos : 0 < s := by linarith
  have hρ0_pos : 0 < 1 / s₀ := by positivity
  have hρ0_lt : 1 / s₀ < 1 := (div_lt_one hs₀_pos).mpr hs₀
  have hρ_pos : 0 < 1 / s := by positivity
  have hρ_lt : 1 / s < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have hr_le : 1 - 1 / s₀ ≤ 1 - 1 / s := by
    have : 1 / s ≤ 1 / s₀ := one_div_le_one_div_of_le hs₀_pos hs.le
    linarith
  have hw_le : ∀ w : Fin m → ℕ+, wBiased (1 / s₀) w ≤ (s / s₀) ^ m * wBiased (1 / s) w := by
    intro w
    unfold wBiased
    have hpow_le : (1 - 1 / s₀) ^ (wordTotalSum w - m) ≤ (1 - 1 / s) ^ (wordTotalSum w - m) :=
      pow_le_pow_left₀ (by linarith) hr_le _
    have hcoef : (1 / s₀) ^ m = (s / s₀) ^ m * (1 / s) ^ m := by
      rw [← mul_pow]; congr 1; field_simp [hs_pos.ne', hs₀_pos.ne']
    rw [hcoef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
  have hdist : syrDistBiased q (1 / s₀) m y ≤ (s / s₀) ^ m * syrDistBiased q (1 / s) m y := by
    unfold syrDistBiased
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun w => ?_)
      (summable_wBiased_ite hρ0_pos hρ0_lt m _)
      ((summable_wBiased_ite hρ_pos hρ_lt m _).mul_left _)
    split_ifs
    · exact hw_le w
    · rw [mul_zero]
  refine ⟨hdist, ?_⟩
  unfold syrDensity
  have := mul_le_mul_of_nonneg_left hdist (pow_nonneg (Nat.cast_nonneg q) m)
  linarith

/-- Immediate `L^p` & `L^2` domination corollaries from `theorem_pointwise_domination`. -/
theorem corollary_Lp_and_L2_domination (q : ℕ) [NeZero q] {s₀ s : ℝ}
    (hs₀ : 1 < s₀) (hs : s₀ < s) (m : ℕ) :
    (∀ p : ℝ, 0 < p → syrLpPow q (1 / s₀) p m ≤ ((s / s₀) ^ m) ^ p * syrLpPow q (1 / s) p m) ∧
    syrL2Sq q (1 / s₀) m ≤ (s / s₀) ^ (2 * m) * syrL2Sq q (1 / s) m := by
  have hs₀_pos : 0 < s₀ := by linarith
  have hs_pos : 0 < s := by linarith
  have hρ0_pos : 0 < 1 / s₀ := by positivity
  have hρ0_lt : 1 / s₀ < 1 := (div_lt_one hs₀_pos).mpr hs₀
  have hρ_pos : 0 < 1 / s := by positivity
  have hρ_lt : 1 / s < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have hrat_nn : 0 ≤ (s / s₀) ^ m := by positivity
  have hLp : ∀ p : ℝ, 0 < p → syrLpPow q (1 / s₀) p m ≤ ((s / s₀) ^ m) ^ p * syrLpPow q (1 / s) p m := by
    intro p hp0
    unfold syrLpPow
    have hsum : ∑ y : ZMod (q ^ m), (syrDistBiased q (1 / s₀) m y) ^ p ≤
        ((s / s₀) ^ m) ^ p * ∑ y : ZMod (q ^ m), (syrDistBiased q (1 / s) m y) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have h1 := (theorem_pointwise_domination q hs₀ hs m y).1
      have h2 := Real.rpow_le_rpow (syrDistBiased_nonneg q hρ0_pos hρ0_lt m y) h1 hp0.le
      rwa [Real.mul_rpow hrat_nn (syrDistBiased_nonneg q hρ_pos hρ_lt m y)] at h2
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg q) ((m : ℝ) * (p - 1)))
    linarith
  refine ⟨hLp, ?_⟩
  have h2 := hLp 2 (by norm_num)
  rw [syrLpPow_two_eq_syrL2Sq, syrLpPow_two_eq_syrL2Sq, Real.rpow_two, ← pow_mul, mul_comm m 2] at h2
  exact h2

/-- **Pillar 1, Headline Theorem 6 (`theorem_critical_tauberian_linear_bound`):**
Critical `O(m)` Tauberian Reduction (Wave 254D Theorem 1C(2)):
if supercritical `syrL2Sq q (1/s) m ≤ C / (s - (q + 1)/2)` uniformly in `m` for all `s > (q + 1)/2`,
then at the exact critical boundary `ρ = 2 / (q + 1)`, `syrL2Sq q (2 / (q + 1)) m ≤ C' * m`
for all `m ≥ 1` (with explicit constant `C' = 2 * exp 2 * C / (q + 1)`). -/
theorem theorem_critical_tauberian_linear_bound {q : ℕ} [NeZero q] (hq3 : 3 ≤ q)
    (hsuper : ∃ C : ℝ, ∀ s : ℝ, ((q : ℝ) + 1) / 2 < s → ∀ m : ℕ,
      syrL2Sq q (1 / s) m ≤ C / (s - ((q : ℝ) + 1) / 2)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m : ℕ, 1 ≤ m → syrL2Sq q (2 / ((q : ℝ) + 1)) m ≤ C' * (m : ℝ) := by
  obtain ⟨C, hC⟩ := hsuper
  set s₀ : ℝ := ((q : ℝ) + 1) / 2
  have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hs₀_gt1 : 1 < s₀ := by dsimp only [s₀]; linarith
  have hs₀_pos : 0 < s₀ := by linarith
  have hC_nn : 0 ≤ C := by
    have h0 := hC (s₀ + 1) (by linarith) 0
    have hnn : 0 ≤ syrL2Sq q (1 / (s₀ + 1)) 0 := syrL2Sq_nonneg q _ 0
    rw [show s₀ + 1 - s₀ = 1 by ring, div_one] at h0
    linarith
  refine ⟨2 * Real.exp 2 * C / ((q : ℝ) + 1), by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set s : ℝ := s₀ * (1 + 1 / (m : ℝ))
  have hs_gt : s₀ < s := by
    dsimp only [s]
    have : 0 < s₀ * (1 / (m : ℝ)) := by positivity
    linarith
  have hs_diff : s - s₀ = s₀ / (m : ℝ) := by dsimp only [s]; field_simp [hm_pos.ne']; ring
  have hdom := (corollary_Lp_and_L2_domination q hs₀_gt1 hs_gt m).2
  have hinv_s₀ : 1 / s₀ = 2 / ((q : ℝ) + 1) := by dsimp only [s₀]; field_simp [(by linarith : (q : ℝ) + 1 ≠ 0)]
  rw [hinv_s₀] at hdom
  have hratio : s / s₀ = 1 + 1 / (m : ℝ) := by dsimp only [s]; field_simp [hs₀_pos.ne']
  have hpow_le : (s / s₀) ^ (2 * m) ≤ Real.exp 2 := by
    rw [hratio]
    have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
      have := Real.add_one_le_exp (1 / (m : ℝ)); linarith
    calc (1 + 1 / (m : ℝ)) ^ (2 * m)
        ≤ (Real.exp (1 / (m : ℝ))) ^ (2 * m) := pow_le_pow_left₀ (by positivity) h1 (2 * m)
      _ = Real.exp ((2 * m : ℕ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 2 := by congr 1; push_cast; field_simp [hm_pos.ne']
  have hbound := hC s hs_gt m
  rw [hs_diff] at hbound
  have hcomb : syrL2Sq q (2 / ((q : ℝ) + 1)) m ≤ Real.exp 2 * (C / (s₀ / (m : ℝ))) :=
    calc syrL2Sq q (2 / ((q : ℝ) + 1)) m
        ≤ (s / s₀) ^ (2 * m) * syrL2Sq q (1 / s) m := hdom
      _ ≤ Real.exp 2 * syrL2Sq q (1 / s) m :=
          mul_le_mul_of_nonneg_right hpow_le (syrL2Sq_nonneg q _ m)
      _ ≤ Real.exp 2 * (C / (s₀ / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_pos 2).le
  have hsim : Real.exp 2 * (C / (s₀ / (m : ℝ))) = (2 * Real.exp 2 * C / ((q : ℝ) + 1)) * (m : ℝ) := by
    dsimp only [s₀]
    have hq1 : (q : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hq1, hm_pos.ne']
  linarith

/-! ### Section 1.5: Raney Cyclic-Shift Ballot Bound & Exact Sub-Threshold `T-SFC(q, s)` Disproof -/

/-- Exact ballot-constrained fixed-sum block: all words of length `k` and sum `B` whose EVERY
nonempty prefix satisfies `S_i(u) ≥ sMin * i`. -/
noncomputable def ballotFixedSumBlock (k B : ℕ) (sMin : ℝ) : Finset (Fin k → ℕ+) :=
  (fixedSumBlock k B).filter fun u => ∀ i : ℕ, 1 ≤ i → i ≤ k → sMin * (i : ℝ) ≤ (wordPrefixSum u i : ℝ)

/-- Prefix-truncated fixed-sum block `𝒢_{r, A}(sMin, j₀)` for `T-SFC(q, s)`. -/
noncomputable def truncFixedSumBlock (r A : ℕ) (sMin : ℝ) (j₀ : ℕ) : Finset (Fin r → ℕ+) :=
  (fixedSumBlock r A).filter fun u => ∀ j : ℕ, j₀ ≤ j → j ≤ r → sMin * (j : ℝ) ≤ (wordPrefixSum u j : ℝ)

/-- Normalized truncated fixed-sum distribution on `ZMod (q^N)`. -/
noncomputable def truncFixedSumNormDist (q r A : ℕ) (sMin : ℝ) (j₀ N : ℕ) [NeZero q]
    (y : ZMod (q ^ N)) : ℝ :=
  (((truncFixedSumBlock r A sMin j₀).filter (fun u => wordResidue q (q ^ N) u = y)).card : ℝ) /
    ((truncFixedSumBlock r A sMin j₀).card : ℝ)

/-- Total rescaled `L^2` collision energy of `truncFixedSumNormDist` on `ZMod (q^N)`. -/
noncomputable def truncFixedSumNormL2Sq (q r A : ℕ) (sMin : ℝ) (j₀ N : ℕ) [NeZero q] : ℝ :=
  (q : ℝ) ^ N * ∑ y : ZMod (q ^ N), (truncFixedSumNormDist q r A sMin j₀ N y) ^ 2

/-- Truncated off-diagonal `L^2` collision energy `‖ν̃^𝒢‖_2^2 - q^N / |𝒢|` on `ZMod (q^N)`. -/
noncomputable def truncFixedSumOffDiagL2Sq (q r A : ℕ) (sMin : ℝ) (j₀ N : ℕ) [NeZero q] : ℝ :=
  truncFixedSumNormL2Sq q r A sMin j₀ N - (q : ℝ) ^ N / ((truncFixedSumBlock r A sMin j₀).card : ℝ)

/-- Exact `T-SFC(q, s)` shared-prefix collision exponent `F_{q, s}(θ, s₁)` (Wave 254D Eq. (2.1)). -/
noncomputable def tsfcExp (q : ℕ) (s θ s₁ : ℝ) : ℝ :=
  θ * Real.log (q : ℝ) + θ * syrEnt s₁ +
    2 * (1 - θ) * syrEnt ((s - θ * s₁) / (1 - θ)) - 2 * syrEnt s

/-- Cyclic left shift of a length-`k` word by `t ∈ Fin k`. -/
def cyclicShift {k : ℕ} (hk : 0 < k) (u : Fin k → ℕ+) (t : Fin k) : Fin k → ℕ+ :=
  fun i => u ⟨(i.1 + t.1) % k, Nat.mod_lt _ hk⟩

private lemma wordTotalSum_cyclicShift {k : ℕ} (hk : 0 < k) (u : Fin k → ℕ+) (t : Fin k) :
    wordTotalSum (cyclicShift hk u t) = wordTotalSum u := by
  unfold wordTotalSum cyclicShift
  let φ : Fin k → Fin k := fun i => ⟨(i.1 + t.1) % k, Nat.mod_lt _ hk⟩
  have hbij : Function.Bijective φ := by
    refine (Finite.injective_iff_bijective).mp fun i₁ i₂ h => ?_
    have hval : (i₁.1 + t.1) % k = (i₂.1 + t.1) % k := congrArg Fin.val h
    have hi1 := i₁.2
    have hi2 := i₂.2
    have ht := t.2
    have hlt1 : i₁.1 + t.1 < k + k := by omega
    have hlt2 : i₂.1 + t.1 < k + k := by omega
    have hmod : ∀ a : ℕ, a < k + k → a % k = if a < k then a else a - k := by
      intro a ha
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod _ hlt1, hmod _ hlt2] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  exact Fintype.sum_bijective φ hbij _ _ (fun _ => rfl)

private lemma wordPrefixSum_cyclicShift {k : ℕ} (hk : 0 < k) (u : Fin k → ℕ+) (t : Fin k)
    {l : ℕ} (hl : l ≤ k) :
    wordPrefixSum (cyclicShift hk u t) l =
      if t.1 + l ≤ k then
        wordPrefixSum u (t.1 + l) - wordPrefixSum u t.1
      else
        (wordTotalSum u - wordPrefixSum u t.1) + wordPrefixSum u (t.1 + l - k) := by
  have hpre_range : ∀ (w : Fin k → ℕ+) (n : ℕ), n ≤ k →
      wordPrefixSum w n = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < n), (w j : ℕ) := by
    intro w n _
    unfold wordPrefixSum
    rw [Finset.sum_filter]
  have hpre_full : wordPrefixSum u k = wordTotalSum u := by
    unfold wordPrefixSum wordTotalSum
    refine Finset.sum_congr rfl fun j _ => ite_eq_left j.2
  rw [hpre_range _ _ hl]
  split_ifs with hle
  · -- Non-wrapping interval `[t, t + l)`
    have hsum_add : wordPrefixSum u t.1 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < l), (cyclicShift hk u t j : ℕ)) =
        wordPrefixSum u (t.1 + l) := by
      rw [hpre_range u t.1 t.2.le, hpre_range u (t.1 + l) hle]
      have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < l), (cyclicShift hk u t j : ℕ)) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin k => t.1 ≤ m.1 ∧ m.1 < t.1 + l), (u m : ℕ) := by
        refine Finset.sum_bij (fun j hj => ⟨j.1 + t.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          refine ⟨⟨m.1 - t.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_⟩
          apply Fin.ext; dsimp; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          unfold cyclicShift; congr 2; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
      rw [hbij, ← Finset.sum_union]
      · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    omega
  · -- Wrapping interval `[t, k) ∪ [0, t + l - k)`
    push Not at hle
    have hsplit_set : Finset.univ.filter (fun j : Fin k => j.1 < l) =
        Finset.univ.filter (fun j : Fin k => j.1 < k - t.1) ∪
        Finset.univ.filter (fun j : Fin k => k - t.1 ≤ j.1 ∧ j.1 < l) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => j.1 < k - t.1))
        (Finset.univ.filter (fun j : Fin k => k - t.1 ≤ j.1 ∧ j.1 < l)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hsplit_set, Finset.sum_union hdisj]
    congr 1
    · -- First part equals `wordTotalSum u - wordPrefixSum u t.1`
      have hpart1 : wordPrefixSum u t.1 +
          (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - t.1), (cyclicShift hk u t j : ℕ)) =
          wordTotalSum u := by
        rw [← hpre_full, hpre_range u t.1 t.2.le, hpre_range u k le_rfl]
        have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - t.1), (cyclicShift hk u t j : ℕ)) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin k => t.1 ≤ m.1 ∧ m.1 < k), (u m : ℕ) := by
          refine Finset.sum_bij (fun j hj => ⟨j.1 + t.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            refine ⟨⟨m.1 - t.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_⟩
            apply Fin.ext; dsimp; omega
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            unfold cyclicShift; congr 2; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
        rw [hbij, ← Finset.sum_union]
        · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      omega
    · -- Second part equals `wordPrefixSum u (t.1 + l - k)`
      rw [hpre_range u (t.1 + l - k) (by omega)]
      refine Finset.sum_bij (fun j hj => ⟨j.1 + t.1 - k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨⟨m.1 + k - t.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_⟩
        apply Fin.ext; dsimp; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold cyclicShift; congr 2; apply Fin.ext; dsimp
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **Raney Cyclic-Shift Ballot Lower Bound (`lemma_cyclic_shift_ballot_card_ge`):**
For EVERY `k ≥ 1`, `B : ℕ`, and `sMin : ℝ` with `sMin * k ≤ B`, at least a `1/k` fraction of
`fixedSumBlock k B` satisfies the all-prefix ballot condition:
`((fixedSumBlock k B).card : ℝ) / k ≤ (ballotFixedSumBlock k B sMin).card`. -/
theorem lemma_cyclic_shift_ballot_card_ge {k B : ℕ} (hk : 1 ≤ k) {sMin : ℝ}
    (hB : sMin * (k : ℝ) ≤ (B : ℝ)) :
    ((fixedSumBlock k B).card : ℝ) / (k : ℝ) ≤ ((ballotFixedSumBlock k B sMin).card : ℝ) := by
  have hk0 : 0 < k := hk
  -- For every `u ∈ fixedSumBlock k B`, choose `t₀ u ∈ Fin k` minimizing `wordPrefixSum u t - sMin * t`
  have hex_good : ∀ u ∈ fixedSumBlock k B, ∃ t : Fin k, cyclicShift hk0 u t ∈ ballotFixedSumBlock k B sMin := by
    intro u hu
    have huB : wordTotalSum u = B := mem_fixedSumBlock.mp hu
    let d : Fin k → ℝ := fun t => (wordPrefixSum u t.1 : ℝ) - sMin * (t.1 : ℝ)
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    obtain ⟨t₀, _, ht₀_min⟩ := Finset.exists_min_image Finset.univ d hne
    refine ⟨t₀, ?_⟩
    rw [ballotFixedSumBlock, Finset.mem_filter]
    refine ⟨mem_fixedSumBlock.mpr ((wordTotalSum_cyclicShift hk0 u t₀).trans huB), ?_⟩
    intro l hl1 hlk
    rw [wordPrefixSum_cyclicShift hk0 u t₀ hlk]
    split_ifs with hle
    · have hmono : wordPrefixSum u t₀.1 ≤ wordPrefixSum u (t₀.1 + l) :=
        wordPrefixSum_mono u (Nat.le_add_right _ _)
      rw [Nat.cast_sub hmono]
      rcases eq_or_lt_of_le hle with heq | hlt
      · -- `t₀.1 + l = k`
        have hfull : wordPrefixSum u k = B := by
          rw [← huB]; unfold wordPrefixSum wordTotalSum
          exact Finset.sum_congr rfl fun j _ => ite_eq_left j.2
        have h0 : d t₀ ≤ d ⟨0, hk0⟩ := ht₀_min ⟨0, hk0⟩ (Finset.mem_univ _)
        have hd0 : d ⟨0, hk0⟩ = 0 := by dsimp only [d]; unfold wordPrefixSum; simp
        rw [hd0] at h0
        dsimp only [d] at h0
        rw [heq, hfull]
        have hcast : (t₀.1 : ℝ) + (l : ℝ) = (k : ℝ) := by exact_mod_cast heq
        have hmul_eq : sMin * (t₀.1 : ℝ) + sMin * (l : ℝ) = sMin * (k : ℝ) := by
          rw [← mul_add, hcast]
        linarith
      · have hmin := ht₀_min ⟨t₀.1 + l, hlt⟩ (Finset.mem_univ _)
        dsimp only [d] at hmin
        push_cast at hmin
        linarith
    · push Not at hle
      have hmono : wordPrefixSum u t₀.1 ≤ wordTotalSum u := by
        have hfull : wordPrefixSum u k = wordTotalSum u := by
          unfold wordPrefixSum wordTotalSum
          exact Finset.sum_congr rfl fun j _ => ite_eq_left j.2
        rw [← hfull]; exact wordPrefixSum_mono u t₀.2.le
      rw [Nat.cast_add, Nat.cast_sub hmono, huB]
      have hlt_k : t₀.1 + l - k < k := by omega
      have hmin := ht₀_min ⟨t₀.1 + l - k, hlt_k⟩ (Finset.mem_univ _)
      dsimp only [d] at hmin
      have hcast : ((t₀.1 + l - k : ℕ) : ℝ) = (t₀.1 : ℝ) + (l : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hcast] at hmin
      linarith
  -- Inject `fixedSumBlock k B` into `ballotFixedSumBlock k B sMin × Fin k` via `u ↦ (cyclicShift u (t₀ u), t₀ u)`
  have hcard_nat : (fixedSumBlock k B).card ≤ (ballotFixedSumBlock k B sMin).card * k := by
    have hprod : ((ballotFixedSumBlock k B sMin) ×ˢ (Finset.univ : Finset (Fin k))).card =
        (ballotFixedSumBlock k B sMin).card * k := by
      rw [Finset.card_product, Finset.card_fin]
    rw [← hprod]
    refine Finset.card_le_card_of_injOn
      (fun u => if h : u ∈ fixedSumBlock k B then
        (cyclicShift hk0 u (Classical.choose (hex_good u h)), Classical.choose (hex_good u h))
      else (u, ⟨0, hk0⟩)) ?_ ?_
    · intro u hu
      have hu' : u ∈ fixedSumBlock k B := hu
      dsimp only
      rw [dite_eq_left hu']
      exact Finset.mem_product.mpr ⟨Classical.choose_spec (hex_good u hu'), Finset.mem_univ _⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ fixedSumBlock k B := hu₁
      have hu₂' : u₂ ∈ fixedSumBlock k B := hu₂
      dsimp only at heq
      rw [dite_eq_left hu₁', dite_eq_left hu₂', Prod.mk.injEq] at heq
      rcases heq with ⟨hshift, ht⟩
      set t := Classical.choose (hex_good u₁ hu₁')
      rw [← ht] at hshift
      funext i
      have hidx : ((i.1 + k - t.1) % k + t.1) % k = i.1 := by
        have h1 : (i.1 + k - t.1) % k + t.1 ≡ i.1 + k - t.1 + t.1 [MOD k] :=
          Nat.ModEq.add_right t.1 (Nat.mod_modEq _ k)
        have h2 : i.1 + k - t.1 + t.1 = i.1 + k := by omega
        rw [h2] at h1
        have h3 : (i.1 + k) % k = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        exact Eq.trans h1 h3
      have hfun := congrFun hshift ⟨(i.1 + k - t.1) % k, Nat.mod_lt _ hk0⟩
      unfold cyclicShift at hfun
      dsimp only at hfun
      have hfin : (⟨((i.1 + k - t.1) % k + t.1) % k, Nat.mod_lt _ hk0⟩ : Fin k) = i :=
        Fin.ext hidx
      rwa [hfin] at hfun
  have hcard_r : ((fixedSumBlock k B).card : ℝ) ≤ ((ballotFixedSumBlock k B sMin).card : ℝ) * (k : ℝ) := by
    exact_mod_cast hcard_nat
  exact (div_le_iff₀ (by exact_mod_cast hk0 : (0 : ℝ) < (k : ℝ))).mpr hcard_r

/-- Elementary binomial upper bound: for EVERY `1 ≤ k < n`, `(n.choose k : ℝ) ≤ exp(k * syrEnt(n / k))`. -/
lemma lemma_choose_le_exp_syrEnt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos hk_pos hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have h1p : 1 - p = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  have htk_le_one : (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
    have hbin := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hbin
    conv_rhs => rw [hbin]
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m => p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ))
      (fun m _ => by positivity) hmem
    linarith
  have hlog_eq : Real.log (p ^ k * (1 - p) ^ (n - k)) = -((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) := by
    have h1 : (n : ℝ) / (k : ℝ) - 1 = ((n - k : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hkn.le]; field_simp [hk_pos.ne']
    rw [Real.log_mul (pow_pos hp0 k).ne' (pow_pos (by linarith : 0 < 1 - p) (n - k)).ne',
        Real.log_pow, Real.log_pow, h1p]
    dsimp only [p, syrEnt]
    rw [h1, Real.log_div hk_pos.ne' hn_pos.ne', Real.log_div hnk_pos.ne' hn_pos.ne',
        Real.log_div hn_pos.ne' hk_pos.ne', Real.log_div hnk_pos.ne' hk_pos.ne',
        Nat.cast_sub hkn.le]
    field_simp [hk_pos.ne']; ring
  have hexp_eq : Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) * (p ^ k * (1 - p) ^ (n - k)) = 1 := by
    have hpos : 0 < p ^ k * (1 - p) ^ (n - k) := mul_pos (pow_pos hp0 k) (pow_pos (by linarith) _)
    rw [← Real.exp_log hpos, hlog_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right htk_le_one (Real.exp_pos ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ)))).le
  have hl : (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) =
      (n.choose k : ℝ) := by
    calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ)))
        = (n.choose k : ℝ) * (Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) * (p ^ k * (1 - p) ^ (n - k))) := by ring
      _ = (n.choose k : ℝ) := by rw [hexp_eq, mul_one]
  linarith

private lemma truncFixedSumNormL2Sq_mono_level {q : ℕ} [NeZero q] (hq : Odd q)
    (r A : ℕ) (sMin : ℝ) (j₀ : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    truncFixedSumNormL2Sq q r A sMin j₀ M ≤ truncFixedSumNormL2Sq q r A sMin j₀ N := by
  unfold truncFixedSumNormL2Sq truncFixedSumNormDist
  set G := truncFixedSumBlock r A sMin j₀
  have hproj_sum : ∀ y : ZMod (q ^ M),
      ((G.filter (fun u => wordResidue q (q ^ M) u = y)).card : ℝ) / (G.card : ℝ) =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
          ((G.filter (fun u => wordResidue q (q ^ N) u = x)).card : ℝ) / (G.card : ℝ) := by
    intro y
    rw [← Finset.sum_div]
    congr 1
    have hnat : (G.filter (fun u => wordResidue q (q ^ M) u = y)).card =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
          (G.filter (fun u => wordResidue q (q ^ N) u = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        have hcast : projHom q hMN (wordResidue q (q ^ N) u) = wordResidue q (q ^ M) u :=
          castHom_wordResidue (Nat.pow_dvd_pow q hMN) hq.pow hq.pow u
        constructor
        · intro ⟨hu, hy⟩; exact ⟨wordResidue q (q ^ N) u, hcast.trans hy, hu, rfl⟩
        · rintro ⟨x, hx, hu, hux⟩; exact ⟨hu, by rw [← hcast, hux, hx]⟩
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hfiber : ∀ y : ZMod (q ^ M),
      (((G.filter (fun u => wordResidue q (q ^ M) u = y)).card : ℝ) / (G.card : ℝ)) ^ 2 ≤
        (q : ℝ) ^ (N - M) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
            (((G.filter (fun u => wordResidue q (q ^ N) u = x)).card : ℝ) / (G.card : ℝ)) ^ 2 := by
    intro y
    rw [hproj_sum y]
    have hcard : ((Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y)).card : ℝ) =
        (q : ℝ) ^ (N - M) := by rw [card_projHom_fiber hMN y, Nat.cast_pow]
    rw [← hcard]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y))
      (fun _ => (1 : ℝ))
      (fun x => ((G.filter (fun u => wordResidue q (q ^ N) u = x)).card : ℝ) / (G.card : ℝ))
    simpa using hcs
  calc (q : ℝ) ^ M * ∑ y : ZMod (q ^ M), (((G.filter (fun u => wordResidue q (q ^ M) u = y)).card : ℝ) / (G.card : ℝ)) ^ 2
      ≤ (q : ℝ) ^ M * ∑ y : ZMod (q ^ M), ((q : ℝ) ^ (N - M) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
            (((G.filter (fun u => wordResidue q (q ^ N) u = x)).card : ℝ) / (G.card : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hfiber y) (by positivity)
    _ = (q : ℝ) ^ N * ∑ y : ZMod (q ^ M),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
            (((G.filter (fun u => wordResidue q (q ^ N) u = x)).card : ℝ) / (G.card : ℝ)) ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hMN]
    _ = (q : ℝ) ^ N * ∑ x : ZMod (q ^ N), (((G.filter (fun u => wordResidue q (q ^ N) u = x)).card : ℝ) / (G.card : ℝ)) ^ 2 := by
        congr 1; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Exact shared-prefix Cauchy–Schwarz lower bound for prefix-truncated `T-SFC(q, s)` blocks. -/
theorem lemma_truncFixedSum_shared_prefix_lower_bound {q : ℕ} [NeZero q] (hq : Odd q)
    {r A N j A₁ j₀ : ℕ} {sMin : ℝ}
    (hrN : r ≤ N) (hj1 : 1 ≤ j) (hjr : j < r) (hA1_lo : j ≤ A₁) (hA1_hi : A₁ + (r - j) ≤ A)
    (hballot1 : sMin * (j : ℝ) ≤ (A₁ : ℝ)) (hballot2 : sMin * ((r - j : ℕ) : ℝ) ≤ ((A - A₁ : ℕ) : ℝ)) :
    (q : ℝ) ^ j * ((((A₁ - 1).choose (j - 1) : ℕ) : ℝ) / (j : ℝ)) *
        (((((A - A₁ - 1).choose (r - j - 1) : ℕ) : ℝ) / ((r - j : ℕ) : ℝ))) ^ 2 /
        ((((A - 1).choose (r - 1) : ℕ) : ℝ)) ^ 2 ≤
      truncFixedSumNormL2Sq q r A sMin j₀ N := by
  refine le_trans ?_ (truncFixedSumNormL2Sq_mono_level hq r A sMin j₀ hrN)
  set k := r - j
  have hjk : j + k = r := by omega
  have hk1 : 1 ≤ k := by omega
  set G := truncFixedSumBlock r A sMin j₀
  set B1 := ballotFixedSumBlock j A₁ sMin
  set B2 := ballotFixedSumBlock k (A - A₁) sMin
  have hB1_ge := lemma_cyclic_shift_ballot_card_ge hj1 hballot1
  have hB2_ge := lemma_cyclic_shift_ballot_card_ge hk1 hballot2
  rw [card_fixedSumBlock hj1 hA1_lo] at hB1_ge
  rw [card_fixedSumBlock hk1 (by omega)] at hB2_ge
  -- Concatenation of ballot words lands inside `truncFixedSumBlock r A sMin j₀`
  let castW : (Fin (j + k) → ℕ+) → (Fin r → ℕ+) := fun w => w ∘ Fin.cast hjk.symm
  have hmem_G : ∀ u₁ ∈ B1, ∀ u₂ ∈ B2, castW (Fin.append u₁ u₂) ∈ G := by
    intro u₁ hu₁ u₂ hu₂
    dsimp only [B1, B2, G] at hu₁ hu₂ ⊢
    unfold ballotFixedSumBlock at hu₁ hu₂
    unfold truncFixedSumBlock
    rw [Finset.mem_filter, mem_fixedSumBlock] at hu₁ hu₂
    rw [Finset.mem_filter, mem_fixedSumBlock]
    have htot : wordTotalSum (castW (Fin.append u₁ u₂)) = A := by
      rw [wordTotalSum_cast hjk, wordTotalSum_append, hu₁.1, hu₂.1]; omega
    refine ⟨htot, fun i _ hir => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp [wordPrefixSum]
    · -- Compute `wordPrefixSum (castW (Fin.append u₁ u₂)) i`
      have hpre_cast : wordPrefixSum (castW (Fin.append u₁ u₂)) i = wordPrefixSum (Fin.append u₁ u₂) i := by
        unfold wordPrefixSum castW
        refine Fintype.sum_bijective (finCongr hjk.symm) (finCongr hjk.symm).bijective _ _ fun x => ?_
        simp
      rw [hpre_cast]
      by_cases hij : i ≤ j
      · have hpre_left : wordPrefixSum (Fin.append u₁ u₂) i = wordPrefixSum u₁ i := by
          unfold wordPrefixSum
          rw [Fin.sum_univ_add]
          have hright0 : ∑ b : Fin k, (if (Fin.natAdd j b).1 < i then ((Fin.append (α := ℕ+) u₁ u₂ (Fin.natAdd j b) : ℕ+) : ℕ) else 0) = 0 :=
            Finset.sum_eq_zero fun b _ => ite_eq_right (by simp; omega)
          rw [hright0, add_zero]
          refine Finset.sum_congr rfl fun a _ => by simp [Fin.append_left]
        rw [hpre_left]; exact hu₁.2 i hi1 hij
      · push Not at hij
        have hpre_right : wordPrefixSum (Fin.append u₁ u₂) i = A₁ + wordPrefixSum u₂ (i - j) := by
          unfold wordPrefixSum
          rw [Fin.sum_univ_add]
          have hleft : ∑ a : Fin j, (if (Fin.castAdd k a).1 < i then ((Fin.append (α := ℕ+) u₁ u₂ (Fin.castAdd k a) : ℕ+) : ℕ) else 0) =
              wordTotalSum u₁ := by
            unfold wordTotalSum
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [ite_eq_left (by simp; omega), Fin.append_left]
          have hright : ∑ b : Fin k, (if (Fin.natAdd j b).1 < i then ((Fin.append (α := ℕ+) u₁ u₂ (Fin.natAdd j b) : ℕ+) : ℕ) else 0) =
              wordPrefixSum u₂ (i - j) := by
            unfold wordPrefixSum
            refine Finset.sum_congr rfl fun b _ => ?_
            have hiff : (Fin.natAdd j b).1 < i ↔ b.1 < i - j := by simp; omega
            by_cases hb : b.1 < i - j
            · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb, Fin.append_right]
            · rw [ite_eq_right (fun h => hb (hiff.mp h)), ite_eq_right hb]
          rw [hleft, hright, hu₁.1]; rfl
        rw [hpre_right, Nat.cast_add]
        have h2 := hu₂.2 (i - j) (by omega) (by omega)
        have hcast : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hij.le
        rw [hcast] at h2
        linarith
  -- `G` is nonempty and `G.card ≤ (A - 1).choose (r - 1)`
  have hB1_pos : 0 < B1.card := by
    have hch_pos : (0 : ℝ) < (((A₁ - 1).choose (j - 1) : ℕ) : ℝ) / (j : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by exact_mod_cast hj1)
    have : (0 : ℝ) < (B1.card : ℝ) := lt_of_lt_of_le hch_pos hB1_ge
    exact_mod_cast this
  have hB2_pos : 0 < B2.card := by
    have hch_pos : (0 : ℝ) < (((A - A₁ - 1).choose (k - 1) : ℕ) : ℝ) / (k : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by exact_mod_cast hk1)
    have : (0 : ℝ) < (B2.card : ℝ) := lt_of_lt_of_le hch_pos hB2_ge
    exact_mod_cast this
  obtain ⟨u₁0, hu₁0⟩ := Finset.card_pos.mp hB1_pos
  obtain ⟨u₂0, hu₂0⟩ := Finset.card_pos.mp hB2_pos
  have hG_pos : 0 < G.card := Finset.card_pos.mpr ⟨_, hmem_G u₁0 hu₁0 u₂0 hu₂0⟩
  have hG_le : (G.card : ℝ) ≤ (((A - 1).choose (r - 1) : ℕ) : ℝ) := by
    have hsub : G ⊆ fixedSumBlock r A := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [card_fixedSumBlock (by omega) (by omega)] at hle
    exact_mod_cast hle
  -- Shared-prefix colliding triples injection into `G ×ˢ G` collisions
  let triples := B1 ×ˢ ((B2 ×ˢ B2).filter fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2)
  have htriples_le : (triples.card : ℝ) ≤
      ∑ y : ZMod (q ^ r), ((G.filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2 := by
    have hcoll_eq : (∑ y : ZMod (q ^ r), (G.filter (fun u => wordResidue q (q ^ r) u = y)).card ^ 2) =
        ((G ×ˢ G).filter fun p => wordResidue q (q ^ r) p.1 = wordResidue q (q ^ r) p.2).card := by
      have hsq : ∀ y : ZMod (q ^ r),
          (G.filter (fun u => wordResidue q (q ^ r) u = y)).card ^ 2 =
          ((G.filter (fun u => wordResidue q (q ^ r) u = y)) ×ˢ
            (G.filter (fun u => wordResidue q (q ^ r) u = y))).card := fun y => by
        rw [Finset.card_product, sq]
      simp_rw [hsq]
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, u'⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨hu, hy⟩, ⟨hu', hy'⟩⟩; exact ⟨⟨hu, hu'⟩, hy.trans hy'.symm⟩
        · rintro ⟨⟨hu, hu'⟩, heq⟩; exact ⟨wordResidue q (q ^ r) u, ⟨hu, rfl⟩, ⟨hu', heq.symm⟩⟩
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨u, u'⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    have hnat : triples.card ≤
        ((G ×ˢ G).filter fun p => wordResidue q (q ^ r) p.1 = wordResidue q (q ^ r) p.2).card := by
      refine Finset.card_le_card_of_injOn
        (fun (t : (Fin j → ℕ+) × (Fin k → ℕ+) × (Fin k → ℕ+)) =>
          (castW (Fin.append t.1 t.2.1), castW (Fin.append t.1 t.2.2))) ?_ ?_
      · intro ⟨u₁, u₂, u₂'⟩ ht
        simp only [Finset.mem_coe, triples, Finset.mem_product, Finset.mem_filter] at ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hmem_G u₁ ht.1 u₂ ht.2.1.1, hmem_G u₁ ht.1 u₂' ht.2.1.2⟩, ?_⟩
        rw [wordResidue_cast q (q ^ r) hjk, wordResidue_cast q (q ^ r) hjk]
        have heq_jk := (wordResidue_append_eq_iff hq u₁ u₂ u₂').mpr ht.2.2
        have hcast_eq : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) {v₁ v₂ : Fin (j + k) → ℕ+},
            wordResidue q M₁ v₁ = wordResidue q M₁ v₂ → wordResidue q M₂ v₁ = wordResidue q M₂ v₂ := by
          intro _ _ hM _ _ hv; subst hM; exact hv
        exact hcast_eq (congrArg (q ^ ·) hjk) heq_jk
      · intro ⟨u₁, u₂, u₂'⟩ _ ⟨v₁, v₂, v₂'⟩ _ h
        simp only [Prod.mk.injEq] at h
        have h1 : Fin.append u₁ u₂ = Fin.append v₁ v₂ := by
          ext i; have := congrFun h.1 (Fin.cast hjk i); simpa [castW] using this
        have h2 : Fin.append u₁ u₂' = Fin.append v₁ v₂' := by
          ext i; have := congrFun h.2 (Fin.cast hjk i); simpa [castW] using this
        have hu1 : u₁ = v₁ := funext fun i => by
          have := congrFun h1 (Fin.castAdd k i); simpa [Fin.append_left] using this
        have hu2 : u₂ = v₂ := funext fun i => by
          have := congrFun h1 (Fin.natAdd j i); simpa [Fin.append_right] using this
        have hu2' : u₂' = v₂' := funext fun i => by
          have := congrFun h2 (Fin.natAdd j i); simpa [Fin.append_right] using this
        subst hu1; subst hu2; subst hu2'; rfl
    have hnat' : triples.card ≤ ∑ y : ZMod (q ^ r), (G.filter (fun u => wordResidue q (q ^ r) u = y)).card ^ 2 := by
      rwa [hcoll_eq]
    exact_mod_cast hnat'
  -- Cauchy–Schwarz on `B2` over `ZMod (q^k)`
  have hsuff_cs : ((B2.card : ℝ)) ^ 2 ≤
      (q : ℝ) ^ k * (((B2 ×ˢ B2).filter fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2).card : ℝ) := by
    have hcoll_k : (((B2 ×ˢ B2).filter fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2).card : ℝ) =
        ∑ y : ZMod (q ^ k), ((B2.filter (fun u => wordResidue q (q ^ k) u = y)).card : ℝ) ^ 2 := by
      have hnat : ((B2 ×ˢ B2).filter fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2).card =
          ∑ y : ZMod (q ^ k), (B2.filter (fun u => wordResidue q (q ^ k) u = y)).card ^ 2 := by
        have hsq : ∀ y : ZMod (q ^ k),
            (B2.filter (fun u => wordResidue q (q ^ k) u = y)).card ^ 2 =
            ((B2.filter (fun u => wordResidue q (q ^ k) u = y)) ×ˢ
              (B2.filter (fun u => wordResidue q (q ^ k) u = y))).card := fun y => by
          rw [Finset.card_product, sq]
        simp_rw [hsq]
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨u, u'⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hu, hu'⟩, heq⟩; exact ⟨wordResidue q (q ^ k) u, ⟨hu, rfl⟩, ⟨hu', heq.symm⟩⟩
          · rintro ⟨y, ⟨hu, hy⟩, ⟨hu', hy'⟩⟩; exact ⟨⟨hu, hu'⟩, hy.trans hy'.symm⟩
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨u, u'⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
          exact hne (h1.1.2.symm.trans h2.1.2)
      exact_mod_cast hnat
    rw [hcoll_k]
    have hsum_cards : ∑ y : ZMod (q ^ k), ((B2.filter (fun u => wordResidue q (q ^ k) u = y)).card : ℝ) =
        (B2.card : ℝ) := by
      have hnat : ∑ y : ZMod (q ^ k), (B2.filter (fun u => wordResidue q (q ^ k) u = y)).card = B2.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨wordResidue q (q ^ k) u, h, rfl⟩⟩
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      exact_mod_cast hnat
    rw [← hsum_cards]
    have hcard_z : ((Finset.univ : Finset (ZMod (q ^ k))).card : ℝ) = (q : ℝ) ^ k := by
      rw [Finset.card_univ, ZMod.card, Nat.cast_pow]
    rw [← hcard_z]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (q ^ k))) (fun _ => (1 : ℝ))
      (fun y => ((B2.filter (fun u => wordResidue q (q ^ k) u = y)).card : ℝ))
    simpa using hcs
  have hnum : (q : ℝ) ^ j * ((((A₁ - 1).choose (j - 1) : ℕ) : ℝ) / (j : ℝ)) *
      (((((A - A₁ - 1).choose (k - 1) : ℕ) : ℝ) / (k : ℝ))) ^ 2 ≤
      (q : ℝ) ^ r * ∑ y : ZMod (q ^ r), ((G.filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2 := by
    have htriples_card : (triples.card : ℝ) = (B1.card : ℝ) *
        (((B2 ×ˢ B2).filter fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2).card : ℝ) := by
      dsimp only [triples]; rw [Finset.card_product, Nat.cast_mul]
    have h1 : (q : ℝ) ^ j * ((((A₁ - 1).choose (j - 1) : ℕ) : ℝ) / (j : ℝ)) *
        (((((A - A₁ - 1).choose (k - 1) : ℕ) : ℝ) / (k : ℝ))) ^ 2 ≤
        (q : ℝ) ^ j * (B1.card : ℝ) * (B2.card : ℝ) ^ 2 := by
      have hsq : (((((A - A₁ - 1).choose (k - 1) : ℕ) : ℝ) / (k : ℝ))) ^ 2 ≤ (B2.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB2_ge 2
      have hmul1 : (q : ℝ) ^ j * ((((A₁ - 1).choose (j - 1) : ℕ) : ℝ) / (j : ℝ)) ≤
          (q : ℝ) ^ j * (B1.card : ℝ) := mul_le_mul_of_nonneg_left hB1_ge (by positivity)
      exact mul_le_mul hmul1 hsq (by positivity) (by positivity)
    have h2 : (q : ℝ) ^ j * (B1.card : ℝ) * (B2.card : ℝ) ^ 2 ≤ (q : ℝ) ^ r * (triples.card : ℝ) := by
      rw [htriples_card, ← hjk, pow_add]
      have := mul_le_mul_of_nonneg_left hsuff_cs (mul_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ j) (Nat.cast_nonneg B1.card))
      linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left htriples_le (by positivity)))
  have hG_pos_r : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hG_pos
  have hch_pos_r : (0 : ℝ) < (((A - 1).choose (r - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrhs_eq : truncFixedSumNormL2Sq q r A sMin j₀ r =
      ((q : ℝ) ^ r * ∑ y : ZMod (q ^ r), ((G.filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2) /
        (G.card : ℝ) ^ 2 := by
    unfold truncFixedSumNormL2Sq truncFixedSumNormDist
    simp_rw [div_pow, ← Finset.sum_div]
    ring
  rw [hrhs_eq]
  calc (q : ℝ) ^ j * ((((A₁ - 1).choose (j - 1) : ℕ) : ℝ) / (j : ℝ)) *
        (((((A - A₁ - 1).choose (r - j - 1) : ℕ) : ℝ) / ((r - j : ℕ) : ℝ))) ^ 2 /
        ((((A - 1).choose (r - 1) : ℕ) : ℝ)) ^ 2
      ≤ ((q : ℝ) ^ r * ∑ y : ZMod (q ^ r), ((G.filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2) /
          ((((A - 1).choose (r - 1) : ℕ) : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ ((q : ℝ) ^ r * ∑ y : ZMod (q ^ r), ((G.filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2) /
          (G.card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (pow_pos hG_pos_r 2) (pow_le_pow_left₀ hG_pos_r.le hG_le 2)

/-- **Pillar 1, Headline Theorem 7 (`theorem_subthreshold_TSFC_exponential_blowup`):**
Exact Sub-Threshold `T-SFC(q, s)` Exponential Disproof (Wave 254D Theorem 2A(1)):
for EVERY odd `q ≥ 3`, EVERY `s > 1`, EVERY truncation threshold `sMin ∈ (1, s)` admitting some
`θ ∈ (0, 1)` with `0 < tsfcExp q s θ sMin`, and EVERY `j₀ : ℕ`:
1. The prefix-truncated `L^2` collision norm `truncFixedSumNormL2Sq q r ⌊s r⌋₊ sMin j₀ N` blows up
   exponentially (`≥ exp(c₁ * r)`) for all `r ≥ r₀` and all `N ≥ r`.
2. Moreover, whenever `Real.log q < syrEnt s` (`s > s_crit(q)`), the truncated **off-diagonal**
   collision energy `truncFixedSumOffDiagL2Sq q r ⌊s r⌋₊ sMin j₀ r` STILL blows up exponentially
   (`≥ exp(c₁ * r)`) for all `r ≥ r₀`! -/
theorem theorem_subthreshold_TSFC_exponential_blowup {q : ℕ} [NeZero q] (hq : Odd q)
    {s sMin θ : ℝ} (hs1 : 1 < s) (hsMin1 : 1 < sMin) (hsMin_lt : sMin < s)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hexp : 0 < tsfcExp q s θ sMin) (j₀ : ℕ) :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ N ≥ r,
      Real.exp (c₁ * (r : ℝ)) ≤ truncFixedSumNormL2Sq q r ⌊s * (r : ℝ)⌋₊ sMin j₀ N) ∧
    (Real.log (q : ℝ) < syrEnt s →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀,
        Real.exp (c₁ * (r : ℝ)) ≤ truncFixedSumOffDiagL2Sq q r ⌊s * (r : ℝ)⌋₊ sMin j₀ r) := by
  have hs0 : 0 < s := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  -- Step 1: Nudge `sMin` strictly upward to `s₁ ∈ (sMin, s)` preserving `tsfcExp q s θ s₁ > 0`
  have hs2_min : 1 < (s - θ * sMin) / (1 - θ) := by
    rw [one_lt_div (by linarith)]; nlinarith
  have hcont_tsfc : ContinuousAt (fun x : ℝ => tsfcExp q s θ x) sMin := by
    unfold tsfcExp
    have hc1 : ContinuousAt syrEnt sMin := (hasDerivAt_syrEnt hsMin1).continuousAt
    have hc2_arg : ContinuousAt (fun x : ℝ => (s - θ * x) / (1 - θ)) sMin :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div_const _
    have hc2 : ContinuousAt (fun x : ℝ => syrEnt ((s - θ * x) / (1 - θ))) sMin :=
      ContinuousAt.comp (g := syrEnt) (f := fun x : ℝ => (s - θ * x) / (1 - θ))
        (hasDerivAt_syrEnt hs2_min).continuousAt hc2_arg
    exact ((continuousAt_const.add (continuousAt_const.mul hc1)).add
      (continuousAt_const.mul hc2)).sub continuousAt_const
  have hev_s1 : ∀ᶠ x in nhds sMin, 0 < tsfcExp q s θ x :=
    hcont_tsfc.eventually (Ioi_mem_nhds hexp)
  rw [Metric.eventually_nhds_iff] at hev_s1
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hev_s1
  set s₁ : ℝ := sMin + min (δ0 / 2) ((s - sMin) / 2)
  have hs1_gt_sMin : sMin < s₁ := by dsimp only [s₁]; have : 0 < min (δ0 / 2) ((s - sMin) / 2) := lt_min (by linarith) (by linarith); linarith
  have hs1_lt_s : s₁ < s := by dsimp only [s₁]; have : min (δ0 / 2) ((s - sMin) / 2) ≤ (s - sMin) / 2 := min_le_right _ _; linarith
  have hs1_gt1 : 1 < s₁ := by linarith
  set s₂ : ℝ := (s - θ * s₁) / (1 - θ)
  have hs2_gt_s : s < s₂ := by dsimp only [s₂]; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hs2_gt1 : 1 < s₂ := by linarith
  have hF_pos : 0 < tsfcExp q s θ s₁ := by
    apply hδ0
    rw [Real.dist_eq, abs_lt]
    have hmin_pos : 0 < min (δ0 / 2) ((s - sMin) / 2) := lt_min (by linarith) (by linarith)
    have hmin_le : min (δ0 / 2) ((s - sMin) / 2) ≤ δ0 / 2 := min_le_left _ _
    dsimp only [s₁]; constructor <;> linarith
  set F0 : ℝ := tsfcExp q s θ s₁
  -- Floor sequences `jf`, `A1f`, `Af`
  let jf : ℕ → ℕ := fun r => ⌊θ * (r : ℝ)⌋₊
  let A1f : ℕ → ℕ := fun r => ⌊θ * s₁ * (r : ℝ)⌋₊
  let Af : ℕ → ℕ := fun r => ⌊s * (r : ℝ)⌋₊
  have h_floor_ratio : ∀ {α : ℝ}, 0 ≤ α →
      Tendsto (fun r : ℕ => ((⌊α * (r : ℝ)⌋₊ : ℝ) / (r : ℝ))) atTop (nhds α) := by
    intro α hα
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r : ℕ => α - 1 / (r : ℝ)) (h := fun _ => α) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds (x := α) |>.sub tendsto_one_div_atTop_nhds_zero_nat
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hlt : α * (r : ℝ) - 1 < (⌊α * (r : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (α * (r : ℝ))]
      rw [le_div_iff₀ hrp, sub_mul, one_div_mul_cancel hrp.ne']; linarith
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      rw [div_le_iff₀ hrp]; exact Nat.floor_le (mul_nonneg hα hrp.le)
  have hj_lim : Tendsto (fun r : ℕ => ((jf r : ℝ) / (r : ℝ))) atTop (nhds θ) := h_floor_ratio hθ0.le
  have hA1_lim : Tendsto (fun r : ℕ => ((A1f r : ℝ) / (r : ℝ))) atTop (nhds (θ * s₁)) :=
    h_floor_ratio (mul_nonneg hθ0.le (by linarith))
  have hA_lim : Tendsto (fun r : ℕ => ((Af r : ℝ) / (r : ℝ))) atTop (nhds s) := h_floor_ratio hs0.le
  have hinv_lim : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hjm1_lim : Tendsto (fun r : ℕ => (((jf r : ℝ) - 1) / (r : ℝ))) atTop (nhds θ) := by
    simpa [sub_div] using hj_lim.sub hinv_lim
  have hA1m1_lim : Tendsto (fun r : ℕ => (((A1f r : ℝ) - 1) / (r : ℝ))) atTop (nhds (θ * s₁)) := by
    simpa [sub_div] using hA1_lim.sub hinv_lim
  have hrjm1_lim : Tendsto (fun r : ℕ => (((r : ℝ) - (jf r : ℝ) - 1) / (r : ℝ))) atTop (nhds (1 - θ)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hj_lim).sub hinv_lim
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrp]
  have hA2m1_lim : Tendsto (fun r : ℕ => (((Af r : ℝ) - (A1f r : ℝ) - 1) / (r : ℝ))) atTop (nhds ((1 - θ) * s₂)) := by
    have hs_eq : s - θ * s₁ = (1 - θ) * s₂ := by dsimp only [s₂]; field_simp [(by linarith : 1 - θ ≠ 0)]
    have h1 := (hA_lim.sub hA1_lim).sub hinv_lim
    rw [hs_eq, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrp]
  have hrm1_lim : Tendsto (fun r : ℕ => (((r : ℝ) - 1) / (r : ℝ))) atTop (nhds 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv_lim
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrp]
  have hAm1_lim : Tendsto (fun r : ℕ => (((Af r : ℝ) - 1) / (r : ℝ))) atTop (nhds s) := by
    simpa [sub_div] using hA_lim.sub hinv_lim
  have hx1_lim : Tendsto (fun r : ℕ => ((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)) atTop (nhds s₁) := by
    have h1 := hA1m1_lim.div hjm1_lim hθ0.ne'
    rw [mul_div_cancel_left₀ s₁ hθ0.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) _ _
  have hx2_lim : Tendsto (fun r : ℕ => ((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)) atTop (nhds s₂) := by
    have h1 := hA2m1_lim.div hrjm1_lim (by linarith : 1 - θ ≠ 0)
    rw [mul_div_cancel_left₀ s₂ (by linarith : 1 - θ ≠ 0)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) _ _
  have hx0_lim : Tendsto (fun r : ℕ => ((Af r : ℝ) - 1) / ((r : ℝ) - 1)) atTop (nhds s) := by
    have h1 := hAm1_lim.div hrm1_lim one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) _ _
  -- Combined per-step exponent `E r → F0`
  let E : ℕ → ℝ := fun r =>
    ((jf r : ℝ) / (r : ℝ)) * Real.log (q : ℝ) +
    (((jf r : ℝ) - 1) / (r : ℝ)) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)) +
    2 * (((r : ℝ) - (jf r : ℝ) - 1) / (r : ℝ)) *
      syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)) -
    2 * (((r : ℝ) - 1) / (r : ℝ)) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)) -
    6 * Real.log (s * (r : ℝ)) / (r : ℝ)
  have hlog_sr_lim : Tendsto (fun r : ℕ => 6 * Real.log (s * (r : ℝ)) / (r : ℝ)) atTop (nhds 0) := by
    have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have hcomp := hlog_div.comp (Tendsto.const_mul_atTop hs0 tendsto_natCast_atTop_atTop)
    have hmul := (tendsto_const_nhds (x := 6 * s)).mul hcomp
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply]; field_simp [hs0.ne', hrp]
  have hE_lim : Tendsto E atTop (nhds F0) := by
    have ht1 := hj_lim.mul_const (Real.log (q : ℝ))
    have ht2 := hjm1_lim.mul ((hasDerivAt_syrEnt hs1_gt1).continuousAt.tendsto.comp hx1_lim)
    have ht3 := (tendsto_const_nhds (x := (2 : ℝ)) |>.mul hrjm1_lim).mul
      ((hasDerivAt_syrEnt hs2_gt1).continuousAt.tendsto.comp hx2_lim)
    have ht4 := (tendsto_const_nhds (x := (2 : ℝ)) |>.mul hrm1_lim).mul
      ((hasDerivAt_syrEnt hs1).continuousAt.tendsto.comp hx0_lim)
    have hall := (((ht1.add ht2).add ht3).sub ht4).sub hlog_sr_lim
    have hval : θ * Real.log (q : ℝ) + θ * syrEnt s₁ + 2 * (1 - θ) * syrEnt s₂ - 2 * 1 * syrEnt s - 0 = F0 := by
      dsimp only [F0, tsfcExp, s₂]; ring
    rwa [hval] at hall
  -- Eventual feasibility + ballot inequalities
  have hev_E : ∀ᶠ r : ℕ in atTop, F0 / 2 ≤ E r :=
    hE_lim.eventually (Ici_mem_nhds (by linarith : F0 / 2 < F0))
  have hev_ballot1 : ∀ᶠ r : ℕ in atTop, sMin * (jf r : ℝ) ≤ (A1f r : ℝ) := by
    have h1 : Tendsto (fun r : ℕ => (A1f r : ℝ) / (r : ℝ) - sMin * ((jf r : ℝ) / (r : ℝ)))
        atTop (nhds (θ * (s₁ - sMin))) := by
      have := hA1_lim.sub ((tendsto_const_nhds (x := sMin)).mul hj_lim)
      simpa [show θ * s₁ - sMin * θ = θ * (s₁ - sMin) by ring] using this
    filter_upwards [h1.eventually (Ici_mem_nhds (show (0 : ℝ) < θ * (s₁ - sMin) by exact mul_pos hθ0 (by linarith))),
      eventually_ge_atTop (1 : ℕ)] with r hr hr1
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hmul := mul_nonneg hr hrp.le
    have hrew : ((A1f r : ℝ) / (r : ℝ) - sMin * ((jf r : ℝ) / (r : ℝ))) * (r : ℝ) =
        (A1f r : ℝ) - sMin * (jf r : ℝ) := by field_simp [hrp.ne']
    linarith
  have hev_ballot2 : ∀ᶠ r : ℕ in atTop, sMin * ((r : ℝ) - (jf r : ℝ)) ≤ (Af r : ℝ) - (A1f r : ℝ) := by
    have h1 : Tendsto (fun r : ℕ => ((Af r : ℝ) / (r : ℝ) - (A1f r : ℝ) / (r : ℝ)) -
          sMin * (1 - (jf r : ℝ) / (r : ℝ)))
        atTop (nhds ((1 - θ) * (s₂ - sMin))) := by
      have := (hA_lim.sub hA1_lim).sub
        ((tendsto_const_nhds (x := sMin)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hj_lim))
      have hval : (s - θ * s₁) - sMin * (1 - θ) = (1 - θ) * (s₂ - sMin) := by
        dsimp only [s₂]; field_simp [(by linarith : 1 - θ ≠ 0)]
      rwa [hval] at this
    filter_upwards [h1.eventually (Ici_mem_nhds (show (0 : ℝ) < (1 - θ) * (s₂ - sMin) by exact mul_pos (by linarith) (by linarith))),
      eventually_ge_atTop (1 : ℕ)] with r hr hr1
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hmul := mul_nonneg hr hrp.le
    have hrew : (((Af r : ℝ) / (r : ℝ) - (A1f r : ℝ) / (r : ℝ)) - sMin * (1 - (jf r : ℝ) / (r : ℝ))) * (r : ℝ) =
        ((Af r : ℝ) - (A1f r : ℝ)) - sMin * ((r : ℝ) - (jf r : ℝ)) := by field_simp [hrp.ne']
    linarith
  have hev_int : ∀ᶠ r : ℕ in atTop,
      2 ≤ jf r ∧ jf r + 2 ≤ r ∧ jf r < A1f r ∧ r - jf r < Af r - A1f r ∧ A1f r < Af r ∧ r < Af r := by
    have h1 := hj_lim.eventually (Ici_mem_nhds (by linarith : θ / 2 < θ))
    have h2 := hj_lim.eventually (Iic_mem_nhds (by linarith : θ < (1 + θ) / 2))
    have h3 := hx1_lim.eventually (Ici_mem_nhds (by linarith : 1 + (s₁ - 1) / 2 < s₁))
    have h4 := hx2_lim.eventually (Ici_mem_nhds (by linarith : 1 + (s₂ - 1) / 2 < s₂))
    have h5 := hx0_lim.eventually (Ici_mem_nhds (by linarith : 1 + (s - 1) / 2 < s))
    filter_upwards [h1, h2, h3, h4, h5,
      eventually_ge_atTop (Nat.ceil (4 / θ) + Nat.ceil (4 / (1 - θ)) + 4)] with r hr1 hr2 hr3 hr4 hr5 hrb
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hlb : 2 ≤ (jf r : ℝ) := by
      have h := (le_div_iff₀ hrp).mp hr1
      have hceil : 4 / θ ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / θ) ≤ r))
      have : 4 ≤ (r : ℝ) * θ := (div_le_iff₀ hθ0).mp hceil
      linarith
    have hub : (jf r : ℝ) + 2 ≤ (r : ℝ) := by
      have h := (div_le_iff₀ hrp).mp hr2
      have hceil : 4 / (1 - θ) ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (1 - θ)) ≤ r))
      have : 4 ≤ (r : ℝ) * (1 - θ) := (div_le_iff₀ (by linarith)).mp hceil
      linarith
    have hj2 : 2 ≤ jf r := by exact_mod_cast hlb
    have hjr2 : jf r + 2 ≤ r := by exact_mod_cast hub
    have hA1_gt : (jf r : ℝ) < (A1f r : ℝ) := by
      have h := (le_div_iff₀ (by linarith : (0 : ℝ) < (jf r : ℝ) - 1)).mp hr3; nlinarith
    have hA2_gt : (r : ℝ) - (jf r : ℝ) < (Af r : ℝ) - (A1f r : ℝ) := by
      have h := (le_div_iff₀ (by linarith : (0 : ℝ) < (r : ℝ) - (jf r : ℝ) - 1)).mp hr4; nlinarith
    have hA_gt : (r : ℝ) < (Af r : ℝ) := by
      have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have h := (le_div_iff₀ (by linarith : (0 : ℝ) < (r : ℝ) - 1)).mp hr5
      nlinarith
    have hA1_nat : jf r < A1f r := by exact_mod_cast hA1_gt
    have hA1_lt_A : A1f r < Af r := by exact_mod_cast (by linarith : (A1f r : ℝ) < (Af r : ℝ))
    have hA2_nat : r - jf r < Af r - A1f r := by
      have hcast1 : ((r - jf r : ℕ) : ℝ) = (r : ℝ) - (jf r : ℝ) := Nat.cast_sub (by omega)
      have hcast2 : ((Af r - A1f r : ℕ) : ℝ) = (Af r : ℝ) - (A1f r : ℝ) := Nat.cast_sub hA1_lt_A.le
      exact_mod_cast (by linarith : ((r - jf r : ℕ) : ℝ) < ((Af r - A1f r : ℕ) : ℝ))
    exact ⟨hj2, hjr2, hA1_nat, hA2_nat, hA1_lt_A, by exact_mod_cast hA_gt⟩
  -- Core exponential lower bound for `truncFixedSumNormL2Sq`
  have hnorm_blowup : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ N ≥ r,
      Real.exp ((F0 / 2) * (r : ℝ)) ≤ truncFixedSumNormL2Sq q r (Af r) sMin j₀ N := by
    have hev_all := hev_E.and (hev_ballot1.and (hev_ballot2.and hev_int))
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨r₀, hr₀⟩ := hev_all
    refine ⟨r₀, fun r hr N hrN => ?_⟩
    obtain ⟨hEr, hb1, hb2, ⟨hj2, hjr2, hA1_gt, hA2_gt, hA1_lt_A, hrA⟩⟩ := hr₀ r hr
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hcast_rj : ((r - jf r : ℕ) : ℝ) = (r : ℝ) - (jf r : ℝ) := Nat.cast_sub (by omega)
    have hcast_AA1 : ((Af r - A1f r : ℕ) : ℝ) = (Af r : ℝ) - (A1f r : ℝ) := Nat.cast_sub hA1_lt_A.le
    rw [← hcast_rj, ← hcast_AA1] at hb2
    have hlb := lemma_truncFixedSum_shared_prefix_lower_bound hq (r := r) (A := Af r) (N := N)
      (j := jf r) (A₁ := A1f r) (j₀ := j₀) hrN (by omega) (by omega) (by omega) (by omega) hb1 hb2
    have hch1 := choose_ge_inv_mul_exp_syrEnt (n := A1f r - 1) (k := jf r - 1) (by omega) (by omega)
    have hch2 := choose_ge_inv_mul_exp_syrEnt (n := Af r - A1f r - 1) (k := r - jf r - 1) (by omega) (by omega)
    have hch0 := lemma_choose_le_exp_syrEnt (n := Af r - 1) (k := r - 1) (by omega) (by omega)
    have hA1_pos : (0 : ℝ) < (A1f r : ℝ) := by exact_mod_cast (by omega : 0 < A1f r)
    have hA2_pos : (0 : ℝ) < ((Af r - A1f r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Af r - A1f r)
    have hA1_le_sr : (A1f r : ℝ) ≤ s * (r : ℝ) :=
      (show (A1f r : ℝ) ≤ (Af r : ℝ) by exact_mod_cast hA1_lt_A.le).trans (Nat.floor_le (by positivity))
    have hA2_le_sr : ((Af r - A1f r : ℕ) : ℝ) ≤ s * (r : ℝ) :=
      (show ((Af r - A1f r : ℕ) : ℝ) ≤ (Af r : ℝ) by exact_mod_cast (Nat.sub_le (Af r) (A1f r))).trans
        (Nat.floor_le (by positivity))
    have hj_le_sr : (jf r : ℝ) ≤ s * (r : ℝ) :=
      (show (jf r : ℝ) ≤ (A1f r : ℝ) by exact_mod_cast hA1_gt.le).trans hA1_le_sr
    have hrj_le_sr : ((r - jf r : ℕ) : ℝ) ≤ s * (r : ℝ) :=
      (show ((r - jf r : ℕ) : ℝ) ≤ ((Af r - A1f r : ℕ) : ℝ) by exact_mod_cast hA2_gt.le).trans hA2_le_sr
    have hcast_j1 : ((jf r - 1 : ℕ) : ℝ) = (jf r : ℝ) - 1 := Nat.cast_sub (by omega)
    have hcast_A1 : ((A1f r - 1 : ℕ) : ℝ) = (A1f r : ℝ) - 1 := Nat.cast_sub (by omega)
    have hcast_rj1 : ((r - jf r - 1 : ℕ) : ℝ) = (r : ℝ) - (jf r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    have hcast_A2 : ((Af r - A1f r - 1 : ℕ) : ℝ) = (Af r : ℝ) - (A1f r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hA1_lt_A.le]; ring
    have hcast_r1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub (by omega)
    have hcast_A0 : ((Af r - 1 : ℕ) : ℝ) = (Af r : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hcast_A1, hcast_j1, sub_add_cancel] at hch1
    rw [hcast_A2, hcast_rj1, sub_add_cancel] at hch2
    rw [hcast_A0, hcast_r1] at hch0
    have hch1' : (s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
        Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1))) ≤
        (((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) / (jf r : ℝ) := by
      have hj_pos : (0 : ℝ) < (jf r : ℝ) := by exact_mod_cast (by omega : 0 < jf r)
      have hinv1 : (s * (r : ℝ))⁻¹ ≤ (A1f r : ℝ)⁻¹ := inv_anti₀ hA1_pos hA1_le_sr
      have hinv2 : (s * (r : ℝ))⁻¹ ≤ (jf r : ℝ)⁻¹ := inv_anti₀ hj_pos hj_le_sr
      calc (s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
            Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))
          ≤ (jf r : ℝ)⁻¹ * ((A1f r : ℝ)⁻¹ *
            Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) := by
              rw [mul_assoc]; exact mul_le_mul hinv2 (mul_le_mul_of_nonneg_right hinv1 (Real.exp_pos _).le) (by positivity) (by positivity)
        _ ≤ (jf r : ℝ)⁻¹ * (((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hch1 (by positivity)
        _ = (((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) / (jf r : ℝ) := by ring
    have hch2' : (s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
        Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
          syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1))) ≤
        (((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ) / ((r - jf r : ℕ) : ℝ) := by
      have hrj_pos : (0 : ℝ) < ((r - jf r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - jf r)
      have hinv1 : (s * (r : ℝ))⁻¹ ≤ ((Af r - A1f r : ℕ) : ℝ)⁻¹ := inv_anti₀ hA2_pos hA2_le_sr
      have hinv2 : (s * (r : ℝ))⁻¹ ≤ ((r - jf r : ℕ) : ℝ)⁻¹ := inv_anti₀ hrj_pos hrj_le_sr
      calc (s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
            Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
              syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))
          ≤ ((r - jf r : ℕ) : ℝ)⁻¹ * (((Af r - A1f r : ℕ) : ℝ)⁻¹ *
            Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
              syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) := by
              rw [mul_assoc]; exact mul_le_mul hinv2 (mul_le_mul_of_nonneg_right hinv1 (Real.exp_pos _).le) (by positivity) (by positivity)
        _ ≤ ((r - jf r : ℕ) : ℝ)⁻¹ * (((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ) := by
              rw [hcast_AA1]; exact mul_le_mul_of_nonneg_left hch2 (by positivity)
        _ = (((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ) / ((r - jf r : ℕ) : ℝ) := by ring
    have hExp_eq : Real.exp (E r * (r : ℝ)) =
        (q : ℝ) ^ (jf r) *
        ((s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
          Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) *
        ((s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
          Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
            syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 /
        (Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)))) ^ 2 := by
      have hq_exp : (q : ℝ) ^ (jf r) = Real.exp ((jf r : ℝ) * Real.log (q : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]; ring_nf
      have hsr_exp : ((s * (r : ℝ))⁻¹) ^ 6 = Real.exp (-(6 * Real.log (s * (r : ℝ)))) := by
        have hpos : 0 < s * (r : ℝ) := mul_pos hs0 hrp
        have h6 : (6 : ℝ) * Real.log (s * (r : ℝ)) = ((6 : ℕ) : ℝ) * Real.log (s * (r : ℝ)) := by norm_num
        rw [h6, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, inv_pow]
      have hrhs_re : (q : ℝ) ^ (jf r) *
          ((s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
            Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) *
          ((s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
            Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
              syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 /
          (Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)))) ^ 2 =
          (q : ℝ) ^ (jf r) *
          Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1))) *
          (Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
            syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 *
          ((s * (r : ℝ))⁻¹) ^ 6 /
          (Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)))) ^ 2 := by ring
      rw [hrhs_re, hq_exp, hsr_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1; dsimp only [E]; push_cast; field_simp [hrp.ne']; ring
    have hprod_le : Real.exp (E r * (r : ℝ)) ≤
        (q : ℝ) ^ (jf r) * ((((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) / (jf r : ℝ)) *
          (((((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ) / ((r - jf r : ℕ) : ℝ))) ^ 2 /
          ((((Af r - 1).choose (r - 1) : ℕ) : ℝ)) ^ 2 := by
      rw [hExp_eq]
      have hnum_le : (q : ℝ) ^ (jf r) *
          ((s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
            Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) *
          ((s * (r : ℝ))⁻¹ * (s * (r : ℝ))⁻¹ *
            Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
              syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 ≤
          (q : ℝ) ^ (jf r) * ((((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) / (jf r : ℝ)) *
            (((((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ) / ((r - jf r : ℕ) : ℝ))) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hch1' (by positivity))
          (pow_le_pow_left₀ (by positivity) hch2' 2) (by positivity) (by positivity)
      have hden_pos : (0 : ℝ) < ((((Af r - 1).choose (r - 1) : ℕ) : ℝ)) ^ 2 :=
        pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) 2
      have hden_le : ((((Af r - 1).choose (r - 1) : ℕ) : ℝ)) ^ 2 ≤
          (Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hch0 2
      exact (div_le_div_of_nonneg_right hnum_le (pow_pos (Real.exp_pos _) 2).le).trans
        (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
    calc Real.exp ((F0 / 2) * (r : ℝ))
        ≤ Real.exp (E r * (r : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hEr hrp.le)
      _ ≤ truncFixedSumNormL2Sq q r (Af r) sMin j₀ N := hprod_le.trans hlb
  refine ⟨⟨F0 / 2, by linarith, hnorm_blowup⟩, ?_⟩
  -- Part 2: When `Real.log q < syrEnt s`, the diagonal `q^r / |trunc|` decays to `0` (`≤ 1`), so off-diagonal blows up!
  intro hcrit
  obtain ⟨r₁, hr₁⟩ := hnorm_blowup
  have hdiag_vanish : ∃ r₂ : ℕ, ∀ r ≥ r₂,
      (q : ℝ) ^ r / ((truncFixedSumBlock r (Af r) sMin j₀).card : ℝ) ≤ 1 := by
    let D_exp : ℕ → ℝ := fun r =>
      (((r : ℝ) - 1) / (r : ℝ)) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)) -
      Real.log (q : ℝ) - 2 * Real.log (s * (r : ℝ)) / (r : ℝ)
    have hD_lim : Tendsto D_exp atTop (nhds (syrEnt s - Real.log (q : ℝ))) := by
      have ht1 := hrm1_lim.mul ((hasDerivAt_syrEnt hs1).continuousAt.tendsto.comp hx0_lim)
      have h2log : Tendsto (fun r : ℕ => 2 * Real.log (s * (r : ℝ)) / (r : ℝ)) atTop (nhds 0) := by
        have h := (tendsto_const_nhds (x := (1 / 3 : ℝ))).mul hlog_sr_lim
        rw [mul_zero] at h
        exact h.congr fun r => by ring
      have hall := (ht1.sub (tendsto_const_nhds (x := Real.log (q : ℝ)))).sub h2log
      simpa using hall
    have hev_ballot_full : ∀ᶠ r : ℕ in atTop, sMin * (r : ℝ) ≤ (Af r : ℝ) := by
      have h1 := hA_lim.eventually (Ici_mem_nhds hsMin_lt)
      filter_upwards [h1, eventually_ge_atTop (1 : ℕ)] with r hr hr1
      exact (le_div_iff₀ (by exact_mod_cast hr1 : (0 : ℝ) < (r : ℝ))).mp hr
    have hev_D := (hD_lim.eventually (Ici_mem_nhds (show (0 : ℝ) < syrEnt s - Real.log (q : ℝ) by linarith))).and
      (hev_ballot_full.and hev_int)
    rw [Filter.eventually_atTop] at hev_D
    obtain ⟨r₂, hr₂⟩ := hev_D
    refine ⟨r₂, fun r hr => ?_⟩
    obtain ⟨hDr, hbf, ⟨_, _, _, _, _, hrA⟩⟩ := hr₂ r hr
    have hr1 : 1 ≤ r := by omega
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    -- `ballotFixedSumBlock r (Af r) sMin ⊆ truncFixedSumBlock r (Af r) sMin j₀`
    have hsub : ballotFixedSumBlock r (Af r) sMin ⊆ truncFixedSumBlock r (Af r) sMin j₀ := by
      intro u hu
      unfold ballotFixedSumBlock at hu
      unfold truncFixedSumBlock
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, fun j _ hjr => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simp [wordPrefixSum]
      · exact hu.2 j hj1 hjr
    have hG_ge : (((Af r - 1).choose (r - 1) : ℕ) : ℝ) / (r : ℝ) ≤
        ((truncFixedSumBlock r (Af r) sMin j₀).card : ℝ) := by
      have h1 := lemma_cyclic_shift_ballot_card_ge hr1 hbf
      rw [card_fixedSumBlock hr1 (by omega)] at h1
      exact h1.trans (by exact_mod_cast Finset.card_le_card hsub)
    have hch := choose_ge_inv_mul_exp_syrEnt (n := Af r - 1) (k := r - 1) (by omega) (by omega)
    have hcast_r1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub hr1
    have hcast_A0 : ((Af r - 1 : ℕ) : ℝ) = (Af r : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hcast_A0, hcast_r1, sub_add_cancel] at hch
    have hA_le_sr : (Af r : ℝ) ≤ s * (r : ℝ) := Nat.floor_le (by positivity)
    have hr_le_sr : (r : ℝ) ≤ s * (r : ℝ) := by nlinarith
    have hG_ge_exp : (q : ℝ) ^ r * Real.exp (D_exp r * (r : ℝ)) ≤
        ((truncFixedSumBlock r (Af r) sMin j₀).card : ℝ) := by
      have hinv1 : (s * (r : ℝ))⁻¹ ≤ (Af r : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast (by omega : 0 < Af r)) hA_le_sr
      have hinv2 : (s * (r : ℝ))⁻¹ ≤ (r : ℝ)⁻¹ := inv_anti₀ hrp hr_le_sr
      have heq : (q : ℝ) ^ r * Real.exp (D_exp r * (r : ℝ)) =
          (s * (r : ℝ))⁻¹ * ((s * (r : ℝ))⁻¹ *
            Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)))) := by
        have hq_exp : (q : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log (q : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]; ring_nf
        have hsr_exp : ((s * (r : ℝ))⁻¹) ^ 2 = Real.exp (-(2 * Real.log (s * (r : ℝ)))) := by
          have hpos : 0 < s * (r : ℝ) := mul_pos hs0 hrp
          have h2 : (2 : ℝ) * Real.log (s * (r : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (s * (r : ℝ)) := by norm_num
          rw [h2, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, inv_pow]
        have hrhs : (s * (r : ℝ))⁻¹ * ((s * (r : ℝ))⁻¹ *
            Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)))) =
            ((s * (r : ℝ))⁻¹) ^ 2 *
              Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1))) := by ring
        rw [hrhs, hq_exp, hsr_exp, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [D_exp]; field_simp [hrp.ne']; ring
      rw [heq]
      calc (s * (r : ℝ))⁻¹ * ((s * (r : ℝ))⁻¹ *
            Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1))))
          ≤ (r : ℝ)⁻¹ * ((Af r : ℝ)⁻¹ *
            Real.exp (((r : ℝ) - 1) * syrEnt (((Af r : ℝ) - 1) / ((r : ℝ) - 1)))) :=
            mul_le_mul hinv2 (mul_le_mul_of_nonneg_right hinv1 (Real.exp_pos _).le) (by positivity) (by positivity)
        _ ≤ (r : ℝ)⁻¹ * (((Af r - 1).choose (r - 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hch (by positivity)
        _ = (((Af r - 1).choose (r - 1) : ℕ) : ℝ) / (r : ℝ) := by ring
        _ ≤ ((truncFixedSumBlock r (Af r) sMin j₀).card : ℝ) := hG_ge
    have hG_pos : (0 : ℝ) < ((truncFixedSumBlock r (Af r) sMin j₀).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (pow_pos hq0 r) (Real.exp_pos _)) hG_ge_exp
    have h1_le_exp : 1 ≤ Real.exp (D_exp r * (r : ℝ)) := Real.one_le_exp (mul_nonneg hDr hrp.le)
    rw [div_le_one hG_pos]
    calc (q : ℝ) ^ r = (q : ℝ) ^ r * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) ^ r * Real.exp (D_exp r * (r : ℝ)) := mul_le_mul_of_nonneg_left h1_le_exp (by positivity)
      _ ≤ ((truncFixedSumBlock r (Af r) sMin j₀).card : ℝ) := hG_ge_exp
  obtain ⟨r₂, hr₂⟩ := hdiag_vanish
  refine ⟨F0 / 4, by linarith, max (max r₁ r₂) (Nat.ceil (4 * Real.log 2 / F0) + 1), fun r hr => ?_⟩
  have hr_ge1 : r₁ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr_ge2 : r₂ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr_ge3 : 4 * Real.log 2 / F0 ≤ (r : ℝ) := by
    have hle : Nat.ceil (4 * Real.log 2 / F0) ≤ r := by
      have : Nat.ceil (4 * Real.log 2 / F0) + 1 ≤ r := le_trans (le_max_right _ _) hr
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have h2_le_exp : (2 : ℝ) ≤ Real.exp ((F0 / 4) * (r : ℝ)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have := (div_le_iff₀ hF_pos).mp hr_ge3
    linarith
  have hnorm := hr₁ r hr_ge1 r le_rfl
  have hdiag := hr₂ r hr_ge2
  have hsq : Real.exp ((F0 / 2) * (r : ℝ)) = Real.exp ((F0 / 4) * (r : ℝ)) * Real.exp ((F0 / 4) * (r : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold truncFixedSumOffDiagL2Sq
  nlinarith [Real.exp_pos ((F0 / 4) * (r : ℝ))]

/-- **Pillar 1, Corollary (`corollary_subthreshold_TSFC_disproved`):**
Sub-threshold `T-SFC(q, s)` fails any polynomial bound `C * r^B` on truncated off-diagonal
collision energy. -/
theorem corollary_subthreshold_TSFC_disproved {q : ℕ} [NeZero q] (hq : Odd q)
    {s sMin θ : ℝ} (hs1 : 1 < s) (hsMin1 : 1 < sMin) (hsMin_lt : sMin < s)
    (hcrit : Real.log (q : ℝ) < syrEnt s)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hexp : 0 < tsfcExp q s θ sMin) (j₀ : ℕ) :
    ∀ (B : ℕ) (C : ℝ), ∃ r : ℕ, 1 ≤ r ∧
      C * (r : ℝ) ^ B < truncFixedSumOffDiagL2Sq q r ⌊s * (r : ℝ)⌋₊ sMin j₀ r := by
  obtain ⟨c₁, hc₁, r₀, hr₀⟩ :=
    (theorem_subthreshold_TSFC_exponential_blowup hq hs1 hsMin1 hsMin_lt hθ0 hθ1 hexp j₀).2 hcrit
  intro B C
  have hlim : Tendsto (fun r : ℕ => (r : ℝ) ^ B / Real.exp (c₁ * (r : ℝ))) atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero B
    have hcomp := h0.comp (Tendsto.const_mul_atTop hc₁ tendsto_natCast_atTop_atTop)
    have hscale := (tendsto_const_nhds (x := (c₁ ^ B)⁻¹)).mul hcomp
    rw [mul_zero] at hscale
    refine hscale.congr fun r => ?_
    simp only [Function.comp_apply, Real.exp_neg]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero B hc₁.ne'), one_mul, div_eq_mul_inv]
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
  have hev := hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < (2 * max C 1)⁻¹ by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨r₁, hr₁⟩ := hev
  set r := max (max r₀ r₁) 1
  refine ⟨r, le_max_right _ _, ?_⟩
  have h1 := hr₀ r (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 := hr₁ r (le_trans (le_max_right _ _) (le_max_left _ _))
  have hr_pos : 0 < Real.exp (c₁ * (r : ℝ)) := Real.exp_pos _
  have hmul : (r : ℝ) ^ B < (2 * max C 1)⁻¹ * Real.exp (c₁ * (r : ℝ)) :=
    (div_lt_iff₀ hr_pos).mp h2
  have hlt : max C 1 * (r : ℝ) ^ B < Real.exp (c₁ * (r : ℝ)) := by
    have h3 := mul_lt_mul_of_pos_left hmul hC_pos
    have h4 : max C 1 * ((2 * max C 1)⁻¹ * Real.exp (c₁ * (r : ℝ))) = (1 / 2) * Real.exp (c₁ * (r : ℝ)) := by
      field_simp [hC_pos.ne']
    linarith
  have hCle : C * (r : ℝ) ^ B ≤ max C 1 * (r : ℝ) ^ B :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
  linarith

/-! ============================================================================================
## PILLAR 2: Orthogonal Elementary Engine for Quiet `3`-Adic Backward Trajectories
## (Zero Tao, Zero Fourier, Zero `Q`! — Wave 254B Theorem 4)
============================================================================================ -/

/-! ### Section 2.1: Exact `2`-Adic Valuation `v2Int` & 4-Line `v_2`-Gap Lemma -/

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Exact `2`-adic valuation `v_2(v)` of an integer `v : ℤ`. -/
noncomputable def v2Int (v : ℤ) : ℕ :=
  multiplicity 2 v.natAbs

lemma v2Int_pow_dvd {v : ℤ} (_hv : v ≠ 0) : ((2 : ℤ) ^ v2Int v) ∣ v := by
  have hd_nat : 2 ^ v2Int v ∣ v.natAbs := pow_multiplicity_dvd 2 v.natAbs
  have hd_int : ((2 ^ v2Int v : ℕ) : ℤ) ∣ (v.natAbs : ℤ) := by exact_mod_cast hd_nat
  have h1 : ((2 : ℤ) ^ v2Int v) ∣ (v.natAbs : ℤ) := by simpa [Nat.cast_pow] using hd_int
  exact dvd_trans h1 (Int.natAbs_dvd.mpr dvd_rfl)

lemma v2Int_not_pow_succ_dvd {v : ℤ} (hv : v ≠ 0) : ¬ ((2 : ℤ) ^ (v2Int v + 1) ∣ v) := by
  intro hd
  have hnat : 2 ^ (v2Int v + 1) ∣ v.natAbs := by
    have h1 : ((2 ^ (v2Int v + 1) : ℕ) : ℤ) ∣ v := by simpa [Nat.cast_pow] using hd
    exact Int.natCast_dvd.mp h1
  have hle : v2Int v + 1 ≤ v2Int v :=
    (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hv)).mp hnat
  omega

lemma v2Int_dvd_le {v : ℤ} (hv : v ≠ 0) {k : ℕ} (hk : (2 : ℤ) ^ k ∣ v) : k ≤ v2Int v := by
  have hnat : 2 ^ k ∣ v.natAbs := by
    have h1 : ((2 ^ k : ℕ) : ℤ) ∣ v := by simpa [Nat.cast_pow] using hk
    exact Int.natCast_dvd.mp h1
  exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hv)).mp hnat

lemma v2Int_eq_decomposition {v : ℤ} (hv : v ≠ 0) :
    ∃ u : ℤ, Odd u ∧ v = (2 : ℤ) ^ v2Int v * u := by
  set r := v2Int v with hr_def
  obtain ⟨u, hu⟩ := v2Int_pow_dvd hv
  rw [← hr_def] at hu
  refine ⟨u, ?_, hu⟩
  by_contra hnot
  have hev : Even u := Int.not_odd_iff_even.mp hnot
  obtain ⟨w, hw⟩ := hev
  have hd : (2 : ℤ) ^ (r + 1) ∣ v := by
    refine ⟨w, ?_⟩
    rw [hu, hw, pow_succ]; ring
  rw [hr_def] at hd
  exact v2Int_not_pow_succ_dvd hv hd

lemma v2Int_div_two_pow {v : ℤ} (hv : v ≠ 0) {b : ℕ} (hb : b ≤ v2Int v) :
    v2Int (v / (2 : ℤ) ^ b) = v2Int v - b := by
  set r := v2Int v with hr_def
  obtain ⟨u, hu_odd, hu_eq⟩ := v2Int_eq_decomposition hv
  rw [← hr_def] at hu_eq
  have hbr : b ≤ r := hb
  have hdiv_eq : v / (2 : ℤ) ^ b = (2 : ℤ) ^ (r - b) * u := by
    have hsplit : v = (2 : ℤ) ^ b * ((2 : ℤ) ^ (r - b) * u) := by
      rw [hu_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hbr]
    rw [hsplit, Int.mul_ediv_cancel_left _ (by positivity)]
  have hdiv_ne : v / (2 : ℤ) ^ b ≠ 0 := by
    rw [hdiv_eq]
    refine mul_ne_zero (by positivity) ?_
    rintro rfl
    rcases hu_odd with ⟨t, ht⟩; omega
  have hle1 : r - b ≤ v2Int (v / (2 : ℤ) ^ b) :=
    v2Int_dvd_le hdiv_ne ⟨u, hdiv_eq⟩
  have hle2 : v2Int (v / (2 : ℤ) ^ b) ≤ r - b := by
    by_contra hgt
    have hd1 : (2 : ℤ) ^ (r - b + 1) ∣ v / (2 : ℤ) ^ b :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (v2Int_pow_dvd hdiv_ne)
    rw [hdiv_eq] at hd1
    have hd2 : (2 : ℤ) ^ (r - b) * 2 ∣ (2 : ℤ) ^ (r - b) * u := by
      simpa [pow_succ] using hd1
    have hd_u : (2 : ℤ) ∣ u := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (r - b) ≠ 0)).mp hd2
    rcases hd_u with ⟨w, hw⟩
    rcases hu_odd with ⟨t, ht⟩
    omega
  omega

private lemma isCoprime_two_pow_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  exact h23.pow_left.pow_right

private lemma int_le_abs_of_dvd {a c : ℤ} (hc : c ≠ 0) (hd : a ∣ c) : a ≤ |c| := by
  rcases abs_cases c with ⟨h, hge⟩ | ⟨h, hle⟩
  · rw [h]; exact Int.le_of_dvd (by omega) hd
  · rw [h]; exact Int.le_of_dvd (by omega) (dvd_neg.mpr hd)

/-- **Pillar 2, Headline Theorem 1 (`theorem_v2_gap_deterministic_hits`):**
The 4-Line `v_2`-Gap Lemma (Wave 254B Lemma 4A):
For `k ≥ 3`, `v ∈ ℤ` with `¬ (3 ∣ v)` and `12 * |v| < 3^k` (i.e. `|v| < 3^k / 12`), and
any lift `(2 : ℤ)^b * v₁ = v + (3 ^ (k - 1) : ℤ) * c` with `1 ≤ b` and `2 * |v₁| < 3^{k-1}`:
1. If `b ≤ v2Int v`: `c = 0`, `v₁ = v / 2^b`, and `v2Int v₁ = v2Int v - b`.
2. If `b ∈ {v2Int v + 1, v2Int v + 2, v2Int v + 3}`:
   `2^{v2Int v} ∣ c`, `c / 2^{v2Int v}` is odd (`|c| ≥ 2^{v2Int v} ≥ 1`), and
   `|v₁| / 3^{k-1} > 3/32 > 1/12` (100% deterministic hit!).
3. Consequently, any surviving quiet wraparound (`c ≠ 0` and `|v₁| / 3^{k-1} < 1/12`) requires
   `b ≥ v2Int v + 4`! -/
theorem theorem_v2_gap_deterministic_hits {k b : ℕ} (hk : 3 ≤ k) (hb1 : 1 ≤ b)
    {v v₁ c : ℤ} (hv3 : ¬ (3 : ℤ) ∣ v) (hv_quiet : 12 * |v| < ((3 ^ k : ℕ) : ℤ))
    (hlift : (2 : ℤ) ^ b * v₁ = v + ((3 ^ (k - 1) : ℕ) : ℤ) * c)
    (hv1_sym : 2 * |v₁| < ((3 ^ (k - 1) : ℕ) : ℤ)) :
    (b ≤ v2Int v → c = 0 ∧ v₁ = v / (2 : ℤ) ^ b ∧ v2Int v₁ = v2Int v - b) ∧
    (v2Int v + 1 ≤ b ∧ b ≤ v2Int v + 3 →
      (2 : ℤ) ^ v2Int v ∣ c ∧
      Odd (c / (2 : ℤ) ^ v2Int v) ∧
      (2 : ℤ) ^ v2Int v ≤ |c| ∧
      (3 : ℝ) / 32 < |(v₁ : ℝ)| / (3 : ℝ) ^ (k - 1) ∧
      (1 : ℝ) / 12 < |(v₁ : ℝ)| / (3 : ℝ) ^ (k - 1)) ∧
    (c ≠ 0 → |(v₁ : ℝ)| / (3 : ℝ) ^ (k - 1) < 1 / 12 → v2Int v + 4 ≤ b) := by
  have hv_ne : v ≠ 0 := fun h0 => hv3 (by rw [h0]; exact dvd_zero 3)
  set r := v2Int v
  have hk_pow : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
    have : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact_mod_cast this
  have h4v : 4 * |v| < ((3 ^ (k - 1) : ℕ) : ℤ) := by linarith
  have h3km1_pos : (0 : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by positivity
  -- Part 1: `b ≤ r` forces `c = 0`, `v₁ = v / 2^b`, `v2Int v₁ = r - b`
  have hpart1 : b ≤ r → c = 0 ∧ v₁ = v / (2 : ℤ) ^ b ∧ v2Int v₁ = r - b := by
    intro hbr
    have hd_v : (2 : ℤ) ^ b ∣ v := dvd_trans (pow_dvd_pow (2 : ℤ) hbr) (v2Int_pow_dvd hv_ne)
    have hd_3c : (2 : ℤ) ^ b ∣ ((3 ^ (k - 1) : ℕ) : ℤ) * c := by
      have : ((3 ^ (k - 1) : ℕ) : ℤ) * c = (2 : ℤ) ^ b * v₁ - v := by linarith
      rw [this]; exact dvd_sub (dvd_mul_right _ _) hd_v
    have hd_c : (2 : ℤ) ^ b ∣ c := by
      have hcop := isCoprime_two_pow_three_pow b (k - 1)
      have hcast : ((3 ^ (k - 1) : ℕ) : ℤ) = (3 : ℤ) ^ (k - 1) := by push_cast; rfl
      rw [hcast] at hd_3c
      exact hcop.dvd_of_dvd_mul_left hd_3c
    have hc0 : c = 0 := by
      by_contra hc_ne
      have hc_ge : (2 : ℤ) ^ b ≤ |c| := int_le_abs_of_dvd hc_ne hd_c
      have h2b_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ b := by
        have h1 : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
        exact_mod_cast h1
      have htri : ((3 ^ (k - 1) : ℕ) : ℤ) * |c| - |v| ≤ (2 : ℤ) ^ b * |v₁| := by
        have h1 : |((3 ^ (k - 1) : ℕ) : ℤ) * c| - |v| ≤ |v + ((3 ^ (k - 1) : ℕ) : ℤ) * c| := by
          have := abs_sub_abs_le_abs_sub (((3 ^ (k - 1) : ℕ) : ℤ) * c) (-v)
          simpa [abs_neg, add_comm] using this
        rw [← hlift, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ b),
            abs_of_pos h3km1_pos] at h1
        exact h1
      have hmul_c : ((3 ^ (k - 1) : ℕ) : ℤ) * (2 : ℤ) ^ b ≤ ((3 ^ (k - 1) : ℕ) : ℤ) * |c| :=
        mul_le_mul_of_nonneg_left hc_ge h3km1_pos.le
      nlinarith
    have hv1_eq : v₁ = v / (2 : ℤ) ^ b := by
      rw [hc0, mul_zero, add_zero] at hlift
      rw [← hlift, Int.mul_ediv_cancel_left _ (by positivity)]
    refine ⟨hc0, hv1_eq, ?_⟩
    rw [hv1_eq]; exact v2Int_div_two_pow hv_ne hbr
  -- Part 2: `r + 1 ≤ b ≤ r + 3` forces deterministic hit `|v₁| / 3^{k-1} > 3/32 > 1/12`
  have hpart2 : r + 1 ≤ b ∧ b ≤ r + 3 →
      (2 : ℤ) ^ r ∣ c ∧
      Odd (c / (2 : ℤ) ^ r) ∧
      (2 : ℤ) ^ r ≤ |c| ∧
      (3 : ℝ) / 32 < |(v₁ : ℝ)| / (3 : ℝ) ^ (k - 1) ∧
      (1 : ℝ) / 12 < |(v₁ : ℝ)| / (3 : ℝ) ^ (k - 1) := by
    rintro ⟨hlo, hhi⟩
    obtain ⟨u, hu_odd, hu_eq⟩ := v2Int_eq_decomposition hv_ne
    have hd_3c : (2 : ℤ) ^ r ∣ ((3 ^ (k - 1) : ℕ) : ℤ) * c := by
      have h1 : ((3 ^ (k - 1) : ℕ) : ℤ) * c = (2 : ℤ) ^ b * v₁ - v := by linarith
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) _) (v2Int_pow_dvd hv_ne)
    have hd_c : (2 : ℤ) ^ r ∣ c := by
      have hcop := isCoprime_two_pow_three_pow r (k - 1)
      have hcast : ((3 ^ (k - 1) : ℕ) : ℤ) = (3 : ℤ) ^ (k - 1) := by push_cast; rfl
      rw [hcast] at hd_3c
      exact hcop.dvd_of_dvd_mul_left hd_3c
    set c' : ℤ := c / (2 : ℤ) ^ r
    have hc_eq : c = (2 : ℤ) ^ r * c' := (Int.mul_ediv_cancel' hd_c).symm
    have hred : (2 : ℤ) ^ (b - r) * v₁ = u + ((3 ^ (k - 1) : ℕ) : ℤ) * c' := by
      have h1 : (2 : ℤ) ^ r * ((2 : ℤ) ^ (b - r) * v₁) =
          (2 : ℤ) ^ r * (u + ((3 ^ (k - 1) : ℕ) : ℤ) * c') := by
        calc (2 : ℤ) ^ r * ((2 : ℤ) ^ (b - r) * v₁)
            = (2 : ℤ) ^ b * v₁ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
          _ = v + ((3 ^ (k - 1) : ℕ) : ℤ) * c := hlift
          _ = (2 : ℤ) ^ r * u + ((3 ^ (k - 1) : ℕ) : ℤ) * ((2 : ℤ) ^ r * c') := by rw [hu_eq, hc_eq]
          _ = (2 : ℤ) ^ r * (u + ((3 ^ (k - 1) : ℕ) : ℤ) * c') := by ring
      exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ r ≠ 0) h1
    have hc'_odd : Odd c' := by
      have hlhs_ev : Even ((2 : ℤ) ^ (b - r) * v₁) := by
        have hbr1 : 1 ≤ b - r := by omega
        refine ⟨(2 : ℤ) ^ (b - r - 1) * v₁, ?_⟩
        have hpow : (2 : ℤ) ^ (b - r) = 2 * (2 : ℤ) ^ (b - r - 1) := by
          conv_lhs => rw [show b - r = (b - r - 1) + 1 by omega, pow_succ']
        rw [hpow]; ring
      have h3_odd : Odd ((3 ^ (k - 1) : ℕ) : ℤ) := by
        have : Odd (3 ^ (k - 1)) := (by decide : Odd 3).pow
        exact_mod_cast this
      by_contra hnot
      have hc'_ev : Even c' := Int.not_odd_iff_even.mp hnot
      have hprod_ev : Even (((3 ^ (k - 1) : ℕ) : ℤ) * c') := hc'_ev.mul_left _
      have hrhs_odd : Odd (u + ((3 ^ (k - 1) : ℕ) : ℤ) * c') := hu_odd.add_even hprod_ev
      rw [← hred] at hrhs_odd
      exact (Int.not_even_iff_odd.mpr hrhs_odd) hlhs_ev
    have hc'_ne : c' ≠ 0 := by rintro h0; rw [h0] at hc'_odd; rcases hc'_odd with ⟨t, ht⟩; omega
    have hc'_abs : (1 : ℤ) ≤ |c'| := Int.one_le_abs hc'_ne
    have hc_abs : (2 : ℤ) ^ r ≤ |c| := by
      rw [hc_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ r)]
      exact le_mul_of_one_le_right (by positivity) hc'_abs
    have hu_abs_le : |u| ≤ |v| := by
      rw [hu_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ r)]
      have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast Nat.one_le_two_pow
      exact le_mul_of_one_le_left (abs_nonneg u) h1
    have h4u : 4 * |u| < ((3 ^ (k - 1) : ℕ) : ℤ) := by linarith
    have htri : ((3 ^ (k - 1) : ℕ) : ℤ) * |c'| - |u| ≤ (2 : ℤ) ^ (b - r) * |v₁| := by
      have h1 : |((3 ^ (k - 1) : ℕ) : ℤ) * c'| - |u| ≤ |u + ((3 ^ (k - 1) : ℕ) : ℤ) * c'| := by
        have := abs_sub_abs_le_abs_sub (((3 ^ (k - 1) : ℕ) : ℤ) * c') (-u)
        simpa [abs_neg, add_comm] using this
      rw [← hred, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (b - r)),
          abs_of_pos h3km1_pos] at h1
      exact h1
    have h2br_le : (2 : ℤ) ^ (b - r) ≤ 8 := by
      have : 2 ^ (b - r) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have h32_lt : 3 * ((3 ^ (k - 1) : ℕ) : ℤ) < 32 * |v₁| := by
      have hc1 : ((3 ^ (k - 1) : ℕ) : ℤ) ≤ ((3 ^ (k - 1) : ℕ) : ℤ) * |c'| :=
        le_mul_of_one_le_right h3km1_pos.le hc'_abs
      have hv_le8 : (2 : ℤ) ^ (b - r) * |v₁| ≤ 8 * |v₁| :=
        mul_le_mul_of_nonneg_right h2br_le (abs_nonneg v₁)
      linarith
    have hreal_lt : (3 : ℝ) / 32 < |(v₁ : ℝ)| / (3 : ℝ) ^ (k - 1) := by
      have h3r : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := by positivity
      have hcast : 3 * (3 : ℝ) ^ (k - 1) < 32 * |(v₁ : ℝ)| := by
        have := (Int.cast_lt (R := ℝ)).mpr h32_lt
        simpa [Int.cast_abs, Nat.cast_pow] using this
      rw [div_lt_div_iff₀ (by norm_num) h3r]; linarith
    exact ⟨hd_c, hc'_odd, hc_abs, hreal_lt, by linarith⟩
  -- Part 3: surviving quiet wraparound forces `b ≥ r + 4`
  refine ⟨hpart1, hpart2, fun hc_ne hquiet => ?_⟩
  by_contra hlt
  push Not at hlt
  by_cases hbr : b ≤ r
  · exact hc_ne (hpart1 hbr).1
  · have hhit := (hpart2 ⟨by omega, by omega⟩).2.2.2.2
    linarith

/-- Direct instantiation of the `v_2`-Gap Lemma on `walkV` / `walkY` / `wrapK` from Wave 253. -/
theorem corollary_v2_gap_walkV {m : ℕ} {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (b : Fin m → ℕ+) (i : Fin m)
    (hk : 3 ≤ m - i.1) (hy_quiet : |walkY m u b i.1| < 1 / 12) :
    ((b i : ℕ) ≤ v2Int (walkV m u b i.1) →
      wrapK m u b i = 0 ∧
      walkV m u b (i.1 + 1) = walkV m u b i.1 / (2 : ℤ) ^ (b i : ℕ) ∧
      v2Int (walkV m u b (i.1 + 1)) = v2Int (walkV m u b i.1) - (b i : ℕ)) ∧
    (v2Int (walkV m u b i.1) + 1 ≤ (b i : ℕ) ∧ (b i : ℕ) ≤ v2Int (walkV m u b i.1) + 3 →
      (3 : ℝ) / 32 < |walkY m u b (i.1 + 1)| ∧ (1 : ℝ) / 12 < |walkY m u b (i.1 + 1)|) ∧
    (wrapK m u b i ≠ 0 → |walkY m u b (i.1 + 1)| < 1 / 12 → v2Int (walkV m u b i.1) + 4 ≤ (b i : ℕ)) := by
  set k := m - i.1
  have hk1 : m - (i.1 + 1) = k - 1 := by omega
  have hk2 : m - 1 - i.1 = k - 1 := by omega
  have hv3 : ¬ (3 : ℤ) ∣ walkV m u b i.1 := walkV_not_dvd_three hu b i.2
  have hv_quiet : 12 * |walkV m u b i.1| < ((3 ^ k : ℕ) : ℤ) := by
    unfold walkY at hy_quiet
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ k),
        div_lt_div_iff₀ (by positivity) (by norm_num)] at hy_quiet
    have hcast : ((12 * |walkV m u b i.1| : ℤ) : ℝ) < (((3 ^ k : ℕ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hlift : (2 : ℤ) ^ (b i : ℕ) * walkV m u b (i.1 + 1) =
      walkV m u b i.1 + ((3 ^ (k - 1) : ℕ) : ℤ) * wrapK m u b i := by
    have := walkV_step_eq m u b i
    rw [hk2] at this; linarith
  have hv1_sym : 2 * |walkV m u b (i.1 + 1)| < ((3 ^ (k - 1) : ℕ) : ℤ) := by
    have h := symMod_bounds_odd (M := 3 ^ (m - (i.1 + 1)))
      (u * (invTwoZ (m - (i.1 + 1))) ^ (wordPrefixSum b (i.1 + 1))) ((by decide : Odd 3).pow)
    change -((3 ^ (m - (i.1 + 1)) : ℕ) : ℤ) < 2 * walkV m u b (i.1 + 1) ∧
      2 * walkV m u b (i.1 + 1) < ((3 ^ (m - (i.1 + 1)) : ℕ) : ℤ) at h
    rw [hk1] at h
    have h1 := abs_lt.mpr h
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at h1
  have hgap := theorem_v2_gap_deterministic_hits hk (b i).pos hv3 hv_quiet hlift hv1_sym
  have hy1_eq : |walkY m u b (i.1 + 1)| = |(walkV m u b (i.1 + 1) : ℝ)| / (3 : ℝ) ^ (k - 1) := by
    unfold walkY
    rw [hk1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k - 1))]
  rw [← hy1_eq] at hgap
  exact ⟨hgap.1, fun h => ⟨(hgap.2.1 h).2.2.2.1, (hgap.2.1 h).2.2.2.2⟩, hgap.2.2⟩

/-- Exact `Geom(1/2)` tail probability of surviving wraparound steps `b ≥ r + 4`: equals `2^{-(r + 3)}`. -/
theorem corollary_v2_gap_wraparound_prob (r : ℕ) :
    ∑' b : ℕ+, (if r + 4 ≤ (b : ℕ) then (1 / 2 : ℝ) ^ (b : ℕ) else 0) = (1 / 2 : ℝ) ^ (r + 3) := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun b => (b : ℕ) - 1
      left_inv := fun n => Nat.add_sub_cancel n 1
      right_inv := fun b => PNat.eq (Nat.sub_add_cancel b.pos) }
  rw [← e.tsum_eq]
  change ∑' n : ℕ, (if r + 4 ≤ n + 1 then (1 / 2 : ℝ) ^ (n + 1) else 0) = (1 / 2 : ℝ) ^ (r + 3)
  have hbij : (∑' n : ℕ, (if r + 4 ≤ n + 1 then (1 / 2 : ℝ) ^ (n + 1) else 0)) =
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (r + 4) * ((1 / 2 : ℝ) ^ m) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => m.1 + (r + 3)) ?_ ?_ ?_
    · intro m₁ m₂ h; apply Subtype.ext; dsimp at h; omega
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hge : r + 4 ≤ n + 1 := by by_contra hnot; exact hn (ite_eq_right hnot)
      refine ⟨⟨n - (r + 3), ?_⟩, by dsimp; omega⟩
      simp only [Function.mem_support, ne_eq]; positivity
    · intro m
      rw [ite_eq_left (by omega : r + 4 ≤ m.1 + (r + 3) + 1),
          show m.1 + (r + 3) + 1 = (r + 4) + m.1 by omega, pow_add]
  rw [hbij, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [pow_succ]; ring

/-! ### Section 2.2: Exact Capped-Valuation Perron Contraction & Stretched-Exponential Shallow Decay -/

/-- Exact capped-valuation transfer operator `(𝒞_R f)(r) = ∑_{b=1}^r 2^{-b} f(r - b) + 2^{-(r+3)} max_{r' < R} f(r')`. -/
noncomputable def cappedValOp (R : ℕ) (hR : 1 ≤ R) (f : Fin R → ℝ) (r : Fin R) : ℝ :=
  (∑ b ∈ Finset.Icc 1 r.1, (1 / 2 : ℝ) ^ b * f ⟨r.1 - b, by omega⟩) +
    (1 / 2 : ℝ) ^ (r.1 + 3) * (Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ f)

/-- Characteristic polynomial `φ_R(θ) = θ^{R - 1} * (2 θ - 1)` of the exact Perron root `θ_R`. -/
def cappedValPoly (R : ℕ) (θ : ℝ) : ℝ :=
  θ ^ (R - 1) * (2 * θ - 1)

lemma strictMonoOn_cappedValPoly (R : ℕ) : StrictMonoOn (cappedValPoly R) (Set.Ici 1) := by
  intro a ha b hb hab
  unfold cappedValPoly
  have ha1 : 1 ≤ a := ha
  have hpow : a ^ (R - 1) ≤ b ^ (R - 1) := pow_le_pow_left₀ (by linarith) hab.le (R - 1)
  have hpow_pos : 0 < a ^ (R - 1) := pow_pos (by linarith) _
  have hlin : 2 * a - 1 < 2 * b - 1 := by linarith
  have hlin_pos : 0 < 2 * a - 1 := by linarith
  nlinarith

lemma existsUnique_cappedValRoot {R : ℕ} (_hR : 1 ≤ R) :
    ∃! θ : ℝ, 1 < θ ∧ cappedValPoly R θ = 8 := by
  have hcont : ContinuousOn (cappedValPoly R) (Set.Icc 1 (9 / 2)) := by
    unfold cappedValPoly
    exact ((continuous_pow (R - 1)).mul ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  have h1 : cappedValPoly R 1 = 1 := by unfold cappedValPoly; norm_num
  have h92 : 8 ≤ cappedValPoly R (9 / 2) := by
    unfold cappedValPoly
    have hpow : (1 : ℝ) ≤ (9 / 2 : ℝ) ^ (R - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hmem : (8 : ℝ) ∈ Set.Icc (cappedValPoly R 1) (cappedValPoly R (9 / 2)) := by
    rw [h1]; exact ⟨by norm_num, h92⟩
  obtain ⟨θ, ⟨hθ1, _⟩, hθeq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 9 / 2) hcont hmem
  have hθ_gt1 : 1 < θ := by
    rcases eq_or_lt_of_le hθ1 with rfl | hlt
    · rw [h1] at hθeq; norm_num at hθeq
    · exact hlt
  refine ⟨θ, ⟨hθ_gt1, hθeq⟩, fun θ' ⟨hθ'1, hθ'eq⟩ => ?_⟩
  rcases lt_trichotomy θ' θ with hlt | rfl | hgt
  · have := strictMonoOn_cappedValPoly R hθ'1.le hθ_gt1.le hlt; linarith
  · rfl
  · have := strictMonoOn_cappedValPoly R hθ_gt1.le hθ'1.le hgt; linarith

/-- Exact Perron eigenvector base `θ_R > 1` satisfying `θ_R^{R - 1} (2 θ_R - 1) = 8`. -/
noncomputable def cappedValRoot (R : ℕ) (hR : 1 ≤ R) : ℝ :=
  Classical.choose (existsUnique_cappedValRoot hR)

/-- Exact capped-valuation Perron eigenvalue `λ(R) = 1 / (2 θ_R - 1) = θ_R^{R - 1} / 8`. -/
noncomputable def cappedValLambda (R : ℕ) (hR : 1 ≤ R) : ℝ :=
  1 / (2 * cappedValRoot R hR - 1)

private lemma log_half_one_add_exp_le {u : ℝ} (hu : 0 ≤ u) :
    Real.log ((1 + Real.exp u) / 2) ≤ u / 2 + u ^ 2 / 8 := by
  let g : ℝ → ℝ := fun x => x / 2 + x ^ 2 / 8 - Real.log ((1 + Real.exp x) / 2)
  let g' : ℝ → ℝ := fun x => 1 / 2 + x / 4 - Real.exp x / (1 + Real.exp x)
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hg'0 : g' 0 = 0 := by dsimp only [g']; norm_num
  have hdg : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hpos : 0 < (1 + Real.exp x) / 2 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (2 * x ^ (2 - 1) / 8) x := (hasDerivAt_pow 2 x).div_const 8
    have h3 : HasDerivAt (fun y : ℝ => Real.log ((1 + Real.exp y) / 2))
        ((Real.exp x / 2) / ((1 + Real.exp x) / 2)) x :=
      (((Real.hasDerivAt_exp x).const_add 1).div_const 2).log hpos.ne'
    convert (h1.add h2).sub h3 using 1
    dsimp only [g']; field_simp [(by positivity : 1 + Real.exp x ≠ 0)]; ring
  have hdg' : ∀ x : ℝ, HasDerivAt g' ((1 - Real.exp x) ^ 2 / (4 * (1 + Real.exp x) ^ 2)) x := by
    intro x
    have hden : 1 + Real.exp x ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) / 2 + y / 4) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const 4).const_add ((1 : ℝ) / 2)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp y / (1 + Real.exp y))
        ((Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x) / (1 + Real.exp x) ^ 2) x :=
      (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1) hden
    convert h1.sub h2 using 1
    field_simp [hden]; ring
  have hg'_mono : MonotoneOn g' (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hdg' x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg' x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [(hdg' x).deriv]; positivity)
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hdg x).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        have := hg'_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
        rwa [hg'0] at this)
  have := hg_mono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hg0] at this
  dsimp only [g] at this
  linarith

/-- **Pillar 2, Headline Theorem 2 (`theorem_capped_valuation_exact_perron`):**
Exact Closed-Form Capped-Valuation Perron Eigenvector & Exponential Contraction Bound (Wave 254B Theorem 4B):
for EVERY integer cap `R ≥ 1`:
1. `θ_R := cappedValRoot R hR > 1` uniquely satisfies `θ_R^{R - 1} (2 θ_R - 1) = 8`;
2. `λ(R) := cappedValLambda R hR = 1 / (2 θ_R - 1) = θ_R^{R - 1} / 8 ∈ (0, 1)`;
3. `w_r = θ_R^r` is the EXACT Perron eigenvector: `cappedValOp R hR w r = λ(R) * w r` for all `r : Fin R`;
4. Unconditional closed-form contraction bound: `λ(R) ≤ exp(-(2 * log 8) / (R + 3))`! -/
theorem theorem_capped_valuation_exact_perron {R : ℕ} (hR : 1 ≤ R) :
    let θ := cappedValRoot R hR
    let lam := cappedValLambda R hR
    1 < θ ∧
    θ ^ (R - 1) * (2 * θ - 1) = 8 ∧
    lam = θ ^ (R - 1) / 8 ∧
    0 < lam ∧ lam < 1 ∧
    (∀ r : Fin R, cappedValOp R hR (fun j => θ ^ j.1) r = lam * θ ^ r.1) ∧
    lam ≤ Real.exp (-(2 * Real.log 8) / ((R : ℝ) + 3)) := by
  intro θ lam
  have hspec := (Classical.choose_spec (existsUnique_cappedValRoot hR)).1
  have hθ1 : 1 < θ := hspec.1
  have hpoly : θ ^ (R - 1) * (2 * θ - 1) = 8 := hspec.2
  have h2θ1 : 1 < 2 * θ - 1 := by linarith
  have h2θ0 : 0 < 2 * θ - 1 := by linarith
  have hlam_alt : lam = θ ^ (R - 1) / 8 := by
    dsimp only [lam, cappedValLambda]
    rw [div_eq_div_iff h2θ0.ne' (by norm_num)]
    linarith
  have hlam_pos : 0 < lam := div_pos (by norm_num) h2θ0
  have hlam_lt1 : lam < 1 := (div_lt_one h2θ0).mpr h2θ1
  -- Exact Perron eigenvector verification via finite geometric sum cancellation
  have heig : ∀ r : Fin R, cappedValOp R hR (fun j => θ ^ j.1) r = lam * θ ^ r.1 := by
    intro r
    unfold cappedValOp
    have hsup : Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun j : Fin R => θ ^ j.1) = θ ^ (R - 1) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun j _ => ?_
        exact pow_le_pow_right₀ hθ1.le (by omega)
      · exact Finset.le_sup' (f := fun j : Fin R => θ ^ j.1) (Finset.mem_univ ⟨R - 1, by omega⟩)
    rw [hsup]
    -- Exact finite geometric sum `∑_{b=1}^r (1/2)^b θ^{r - b} = (θ^r - (1/2)^r) / (2 θ - 1)`
    have hgeom : (∑ b ∈ Finset.Icc 1 r.1, (1 / 2 : ℝ) ^ b * θ ^ (r.1 - b)) =
        (θ ^ r.1 - (1 / 2 : ℝ) ^ r.1) / (2 * θ - 1) := by
      have hmul : (2 * θ - 1) * ∑ b ∈ Finset.Icc 1 r.1, (1 / 2 : ℝ) ^ b * θ ^ (r.1 - b) =
          θ ^ r.1 - (1 / 2 : ℝ) ^ r.1 := by
        -- Prove by induction on `n = r.1`
        have hind : ∀ n : ℕ, (2 * θ - 1) * ∑ b ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ b * θ ^ (n - b) =
            θ ^ n - (1 / 2 : ℝ) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
              ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
            rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one]
            have hcon : ∀ b ∈ Finset.Icc 1 n,
                (1 / 2 : ℝ) ^ b * θ ^ (n + 1 - b) = θ * ((1 / 2 : ℝ) ^ b * θ ^ (n - b)) := by
              intro b hb
              rw [Finset.mem_Icc] at hb
              rw [show n + 1 - b = (n - b) + 1 by omega, pow_succ']; ring
            rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, mul_add]
            have h2 : (2 * θ - 1) * (θ * ∑ b ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ b * θ ^ (n - b)) =
                θ * ((2 * θ - 1) * ∑ b ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ b * θ ^ (n - b)) := by ring
            rw [h2, ih, pow_succ', pow_succ']; ring
        exact hind r.1
      rw [eq_div_iff h2θ0.ne', mul_comm]; exact hmul
    rw [hgeom, pow_add, show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    have h2 : (1 / 2 : ℝ) ^ r.1 * (1 / 8) * θ ^ (R - 1) = (1 / 2 : ℝ) ^ r.1 / (2 * θ - 1) := by
      rw [eq_div_iff h2θ0.ne']
      calc (1 / 2 : ℝ) ^ r.1 * (1 / 8) * θ ^ (R - 1) * (2 * θ - 1)
          = (1 / 2 : ℝ) ^ r.1 * (1 / 8) * (θ ^ (R - 1) * (2 * θ - 1)) := by ring
        _ = (1 / 2 : ℝ) ^ r.1 * (1 / 8) * 8 := by rw [hpoly]
        _ = (1 / 2 : ℝ) ^ r.1 := by ring
    rw [h2]
    dsimp only [θ, lam, cappedValLambda]
    field_simp [h2θ0.ne']; ring
  -- Closed-form upper bound `λ(R) ≤ exp(-2 log 8 / (R + 3))`
  have hbound : lam ≤ Real.exp (-(2 * Real.log 8) / ((R : ℝ) + 3)) := by
    set u : ℝ := 2 * Real.log 8 / ((R : ℝ) + 3)
    have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hlog8_lt4 : Real.log 8 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he2 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith [hpow]
    have hu_pos : 0 < u := div_pos (by positivity) (by positivity)
    set θ₀ : ℝ := (1 + Real.exp u) / 2
    have hθ₀_gt1 : 1 < θ₀ := by
      dsimp only [θ₀]; have : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos; linarith
    have h2θ₀ : 2 * θ₀ - 1 = Real.exp u := by dsimp only [θ₀]; ring
    have hpoly_le : cappedValPoly R θ₀ ≤ 8 := by
      unfold cappedValPoly
      rw [h2θ₀]
      have hpos_lhs : 0 < θ₀ ^ (R - 1) * Real.exp u := mul_pos (pow_pos (by linarith) _) (Real.exp_pos u)
      rw [← Real.log_le_log_iff hpos_lhs (by norm_num : (0 : ℝ) < 8),
          Real.log_mul (pow_pos (by linarith) _).ne' (Real.exp_pos u).ne',
          Real.log_pow, Real.log_exp]
      have hlog_step : Real.log θ₀ ≤ u / 2 + u ^ 2 / 8 := log_half_one_add_exp_le hu_pos.le
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hcast_Rm1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := Nat.cast_sub hR
      rw [hcast_Rm1]
      have h1 : ((R : ℝ) - 1) * Real.log θ₀ + u ≤ ((R : ℝ) - 1) * (u / 2 + u ^ 2 / 8) + u :=
        add_le_add (mul_le_mul_of_nonneg_left hlog_step (by linarith)) le_rfl
      have h2 : ((R : ℝ) - 1) * (u / 2 + u ^ 2 / 8) + u ≤ Real.log 8 := by
        dsimp only [u]
        have hR3 : 0 < (R : ℝ) + 3 := by linarith
        have hrew : ((R : ℝ) - 1) * (2 * Real.log 8 / ((R : ℝ) + 3) / 2 +
            (2 * Real.log 8 / ((R : ℝ) + 3)) ^ 2 / 8) + 2 * Real.log 8 / ((R : ℝ) + 3) =
            Real.log 8 * ((((R : ℝ) + 1) * ((R : ℝ) + 3) + ((R : ℝ) - 1) * Real.log 8 / 2) / ((R : ℝ) + 3) ^ 2) := by
          field_simp [hR3.ne']; ring
        rw [hrew]
        have hfrac : (((R : ℝ) + 1) * ((R : ℝ) + 3) + ((R : ℝ) - 1) * Real.log 8 / 2) / ((R : ℝ) + 3) ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hR3 2)]
          nlinarith
        nlinarith
      exact h1.trans h2
    have hθ₀_le_θ : θ₀ ≤ θ := by
      by_contra hgt
      push Not at hgt
      have hlt := strictMonoOn_cappedValPoly R hθ1.le hθ₀_gt1.le hgt
      change cappedValPoly R θ < cappedValPoly R θ₀ at hlt
      have : cappedValPoly R θ = 8 := hpoly
      linarith
    have hneg_u : -(2 * Real.log 8) / ((R : ℝ) + 3) = -u := by dsimp only [u]; ring
    rw [hneg_u, Real.exp_neg]
    dsimp only [lam, cappedValLambda]
    rw [one_div, ← h2θ₀]
    exact inv_anti₀ (by linarith) (by linarith)
  exact ⟨hθ1, hpoly, hlam_alt, hlam_pos, hlam_lt1, heig, hbound⟩

/-- The `R`-shallow quiet trajectory event up to horizon `L`:
for every `0 ≤ t ≤ L`, `|y_t| < 1/12` and `v_2(v_t) < R`. -/
def shallowQuietEvent (m R L : ℕ) (u : ℤ) (b : Fin m → ℕ+) : Prop :=
  ∀ t : ℕ, t ≤ L → |walkY m u b t| < 1 / 12 ∧ v2Int (walkV m u b t) < R

/-- Exact Markov shift identity for `walkV` under `Fin.cons a b'`. -/
private lemma walkV_cons_succ {m : ℕ} (u : ℤ) (a : ℕ+) (b' : Fin m → ℕ+) {t : ℕ} (ht : t ≤ m) :
    let v₁ := symMod (u * (invTwoZ m) ^ (a : ℕ)) (3 ^ m)
    walkV (m + 1) u (Fin.cons a b') (t + 1) = walkV m v₁ b' t := by
  intro v₁
  unfold walkV
  have hsub : m + 1 - (t + 1) = m - t := by omega
  rw [hsub]
  -- Prefix sum satisfies `wordPrefixSum (Fin.cons a b') (t + 1) = a + wordPrefixSum b' t`
  have hpre : wordPrefixSum (Fin.cons a b') (t + 1) = (a : ℕ) + wordPrefixSum b' t := by
    unfold wordPrefixSum
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero, Fin.val_succ,
      Nat.add_lt_add_iff_right, Fin.cons_succ]
  rw [hpre, pow_add]
  -- Show congruence modulo `3 ^ (m - t)` so `symMod` agrees
  have hdvd_mod : ((3 ^ (m - t) : ℕ) : ℤ) ∣
      u * (invTwoZ (m - t) ^ (a : ℕ) * invTwoZ (m - t) ^ wordPrefixSum b' t) -
        v₁ * invTwoZ (m - t) ^ wordPrefixSum b' t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3mt : Odd (3 ^ (m - t)) := (by decide : Odd 3).pow
    have h3m : Odd (3 ^ m) := (by decide : Odd 3).pow
    have hdvd_pow : 3 ^ (m - t) ∣ 3 ^ m := Nat.pow_dvd_pow 3 (Nat.sub_le m t)
    have hv1_cast : (v₁ : ZMod (3 ^ (m - t))) = (u : ZMod (3 ^ (m - t))) * (invTwo (3 ^ (m - t))) ^ (a : ℕ) := by
      have hd1 : ((3 ^ (m - t) : ℕ) : ℤ) ∣ ((3 ^ m : ℕ) : ℤ) := by exact_mod_cast hdvd_pow
      have hd : ((3 ^ (m - t) : ℕ) : ℤ) ∣ v₁ - u * (invTwoZ m) ^ (a : ℕ) :=
        dvd_trans hd1 (symMod_dvd_sub _ _)
      have h0 : ((v₁ - u * (invTwoZ m) ^ (a : ℕ) : ℤ) : ZMod (3 ^ (m - t))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      rw [Int.cast_sub, sub_eq_zero] at h0
      rw [h0, Int.cast_mul, Int.cast_pow]
      have hinv : (invTwoZ m : ZMod (3 ^ (m - t))) = invTwo (3 ^ (m - t)) := by
        have hcast := castHom_invTwo hdvd_pow h3mt h3m
        rw [← hcast, ← invTwoZ_cast_zmod m, map_intCast]
      rw [hinv]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow,
        invTwoZ_cast_zmod, hv1_cast]
    ring
  -- Equal modulo `M` implies equal `symMod`
  have heq_mod : (u * (invTwoZ (m - t) ^ (a : ℕ) * invTwoZ (m - t) ^ wordPrefixSum b' t)) % ((3 ^ (m - t) : ℕ) : ℤ) =
      (v₁ * invTwoZ (m - t) ^ wordPrefixSum b' t) % ((3 ^ (m - t) : ℕ) : ℤ) := by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_mod)
  unfold symMod; dsimp only; rw [heq_mod]

/-- **Pillar 2, Headline Theorem 3 (`theorem_capped_valuation_exp_decay`):**
Unconditional Exact Capped-Valuation Exponential Decay on ALL `R`-shallow quiet `3`-adic
trajectories (Zero Tao, Zero Fourier, Zero `Q`! — Wave 254B Theorem 4B):
for EVERY cap `R ≥ 1`, EVERY horizon `L : ℕ`, EVERY `m ≥ L + 2`, and EVERY `u : ℤ` with `¬ (3 ∣ u)`:
`geomProb m (shallowQuietEvent m R L u) ≤ 8 * cappedValLambda R hR ^ (L + 1)` and
`geomProb m (shallowQuietEvent m R L u) ≤ 8 * exp(-(2 * log 8) * (L + 1) / (R + 3))`. -/
theorem theorem_capped_valuation_exp_decay {R : ℕ} (hR : 1 ≤ R) (L : ℕ) {m : ℕ} (hm : L + 2 ≤ m)
    {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) :
    geomProb m (shallowQuietEvent m R L u) ≤ 8 * (cappedValLambda R hR) ^ (L + 1) ∧
    geomProb m (shallowQuietEvent m R L u) ≤
      8 * Real.exp (-(2 * Real.log 8) * (((L + 1 : ℕ) : ℝ) / ((R : ℝ) + 3))) := by
  set θ := cappedValRoot R hR
  set lam := cappedValLambda R hR
  obtain ⟨hθ1, hpoly, hlam_alt, hlam_pos, hlam_lt1, heig, hlam_exp⟩ :=
    theorem_capped_valuation_exact_perron hR
  -- Prove stronger eigenvector-weighted induction:
  -- `geomProb m (shallowQuietEvent m R L u) ≤ (if v2Int (symMod u (3^m)) < R then θ ^ (v2Int (symMod u (3^m))) else 0) * lam ^ L`
  have hind : ∀ (L' : ℕ) (m' : ℕ), L' + 2 ≤ m' → ∀ (u' : ℤ), ¬ (3 : ℤ) ∣ u' →
      geomProb m' (shallowQuietEvent m' R L' u') ≤
        (if v2Int (symMod u' (3 ^ m')) < R then θ ^ (v2Int (symMod u' (3 ^ m'))) else 0) * lam ^ L' := by
    intro L'
    induction L' with
    | zero =>
      intro m' hm' u' _
      by_cases hr : v2Int (symMod u' (3 ^ m')) < R
      · rw [ite_eq_left hr, pow_zero, mul_one]
        exact (geomProb_le_one m' _).trans (one_le_pow₀ hθ1.le)
      · rw [ite_eq_right hr, zero_mul]
        have hempty : ∀ b : Fin m' → ℕ+, ¬ shallowQuietEvent m' R 0 u' b := by
          intro b hb
          have h0 := (hb 0 le_rfl).2
          rw [walkV_zero] at h0
          exact hr h0
        unfold geomProb
        have hzero : (fun b : Fin m' → ℕ+ => if shallowQuietEvent m' R 0 u' b then pnatWordWeight b else 0) =
            fun _ => 0 := funext fun b => ite_eq_right (hempty b)
        rw [hzero, tsum_zero]
    | succ L' ih =>
      intro m' hm' u' hu'
      obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
      have hk_ge : L' + 2 ≤ k := by omega
      have hk1_ge3 : 3 ≤ k + 1 := by omega
      set v₀ : ℤ := symMod u' (3 ^ (k + 1))
      set r : ℕ := v2Int v₀
      by_cases hstart : |((v₀ : ℝ) / (3 : ℝ) ^ (k + 1))| < 1 / 12 ∧ r < R
      · rcases hstart with ⟨hy0_quiet, hrR⟩
        rw [ite_eq_left hrR]
        -- Split `geomProb (k + 1)` over the first letter `a : ℕ+` via `Fin.cons`
        let e : (ℕ+ × (Fin k → ℕ+)) ≃ (Fin (k + 1) → ℕ+) :=
          { toFun := fun p => Fin.cons (α := fun _ => ℕ+) p.1 p.2
            invFun := fun b => (b 0, Fin.tail b)
            left_inv := fun ⟨a, b'⟩ => Prod.ext (Fin.cons_zero (α := fun _ => ℕ+) a b')
              (funext fun i => Fin.cons_succ (α := fun _ => ℕ+) a b' i)
            right_inv := fun b => funext fun i => Fin.cases rfl (fun _ => rfl) i }
        have hs_prod : Summable (fun p : ℕ+ × (Fin k → ℕ+) =>
            if shallowQuietEvent (k + 1) R (L' + 1) u' (e p) then pnatWordWeight (e p) else 0) :=
          (e.summable_iff (f := fun b => if shallowQuietEvent (k + 1) R (L' + 1) u' b then pnatWordWeight b else 0)).mpr
            (summable_pnatWordWeight_ite (k + 1) _)
        have hsplit : geomProb (k + 1) (shallowQuietEvent (k + 1) R (L' + 1) u') =
            ∑' a : ℕ+, (1 / 2 : ℝ) ^ (a : ℕ) *
              geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b')) := by
          unfold geomProb
          rw [← e.tsum_eq, hs_prod.tsum_prod]
          refine tsum_congr fun a => ?_
          rw [← tsum_mul_left]
          refine tsum_congr fun b' => ?_
          have hw : pnatWordWeight (Fin.cons a b') = (1 / 2 : ℝ) ^ (a : ℕ) * pnatWordWeight b' := by
            unfold pnatWordWeight
            have hS : wordTotalSum (Fin.cons a b') = (a : ℕ) + wordTotalSum b' := by
              rw [wordTotalSum_cons, Fin.cons_zero, tail_cons_pnat]
            rw [hS, pow_add, one_div]
          change (if shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b') then
            pnatWordWeight (Fin.cons a b') else 0) = _
          rw [hw]; split_ifs <;> ring
        rw [hsplit]
        -- Bound each `a : ℕ+` branch using the `v_2`-Gap Lemma + IH!
        have hbranch : ∀ a : ℕ+,
            (1 / 2 : ℝ) ^ (a : ℕ) * geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b')) ≤
            (if (a : ℕ) ≤ r then (1 / 2 : ℝ) ^ (a : ℕ) * (θ ^ (r - (a : ℕ)) * lam ^ L')
             else if r + 4 ≤ (a : ℕ) then (1 / 2 : ℝ) ^ (a : ℕ) * (θ ^ (R - 1) * lam ^ L')
             else 0) := by
          intro a
          set v₁ : ℤ := symMod (u' * (invTwoZ k) ^ (a : ℕ)) (3 ^ k)
          have hv₁_not3 : ¬ (3 : ℤ) ∣ v₁ := by
            refine symMod_not_dvd_three (dvd_pow_self 3 (by omega)) ?_
            intro hd
            rcases Int.prime_three.dvd_or_dvd hd with h1 | h2
            · exact hu' h1
            · exact not_dvd_three_invTwoZ (by omega : 1 ≤ k) (Int.prime_three.dvd_of_dvd_pow h2)
          -- Compute `v₁` via dummy tail `b₀` so we can apply `corollary_v2_gap_walkV`
          let b₀ : Fin k → ℕ+ := fun _ => 1
          have hv0_eq : walkV (k + 1) u' (Fin.cons a b₀) 0 = v₀ := walkV_zero (k + 1) u' _
          have hv1_eq : walkV (k + 1) u' (Fin.cons a b₀) 1 = v₁ := by
            have := walkV_cons_succ u' a b₀ (t := 0) (Nat.zero_le k)
            simpa [walkV_zero, symMod_eq_self_of_bounds (symMod_bounds_odd _ ((by decide : Odd 3).pow)).1
              (symMod_bounds_odd _ ((by decide : Odd 3).pow)).2] using this
          have hy0_eq : |walkY (k + 1) u' (Fin.cons a b₀) 0| < 1 / 12 := by
            unfold walkY; rw [Nat.sub_zero, hv0_eq]; exact hy0_quiet
          have hgap := corollary_v2_gap_walkV hu' (Fin.cons a b₀) ⟨0, Nat.succ_pos k⟩ (by omega) hy0_eq
          have hcons0 : ((Fin.cons (α := fun _ => ℕ+) a b₀ ⟨0, Nat.succ_pos k⟩ : ℕ+) : ℕ) = (a : ℕ) := by simp
          rw [hv0_eq, hv1_eq, hcons0] at hgap
          -- Implication `shallowQuietEvent (k+1) R (L'+1) u' (Fin.cons a b') → shallowQuietEvent k R L' v₁ b'`
          have himp : ∀ b' : Fin k → ℕ+,
              shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b') →
              shallowQuietEvent k R L' v₁ b' := by
            intro b' hb t ht
            have ht1 := hb (t + 1) (by omega)
            have hvt := walkV_cons_succ u' a b' (t := t) (by omega)
            have hyt : walkY (k + 1) u' (Fin.cons a b') (t + 1) = walkY k v₁ b' t := by
              unfold walkY; rw [show k + 1 - (t + 1) = k - t by omega, hvt]
            rw [hyt, hvt] at ht1; exact ht1
          have hih := ih k hk_ge v₁ hv₁_not3
          have hv1_sym : symMod v₁ (3 ^ k) = v₁ :=
            symMod_eq_self_of_bounds (symMod_bounds_odd _ ((by decide : Odd 3).pow)).1
              (symMod_bounds_odd _ ((by decide : Odd 3).pow)).2
          rw [hv1_sym] at hih
          have hprob_le : geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b')) ≤
              geomProb k (shallowQuietEvent k R L' v₁) := geomProb_mono himp
          by_cases har : (a : ℕ) ≤ r
          · rw [ite_eq_left har]
            have hv2_v1 : v2Int v₁ = r - (a : ℕ) := (hgap.1 har).2.2
            have hr_lt : v2Int v₁ < R := by omega
            rw [ite_eq_left hr_lt, hv2_v1] at hih
            exact mul_le_mul_of_nonneg_left (hprob_le.trans hih) (by positivity)
          · rw [ite_eq_right har]
            by_cases ha4 : r + 4 ≤ (a : ℕ)
            · rw [ite_eq_left ha4]
              have hcoef_le : (if v2Int v₁ < R then θ ^ v2Int v₁ else 0) ≤ θ ^ (R - 1) := by
                split_ifs with hv1R
                · exact pow_le_pow_right₀ hθ1.le (by omega)
                · positivity
              have hcomb : geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b')) ≤
                  θ ^ (R - 1) * lam ^ L' :=
                hprob_le.trans (hih.trans (mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hlam_pos.le L')))
              exact mul_le_mul_of_nonneg_left hcomb (by positivity)
            · -- `a ∈ {r + 1, r + 2, r + 3}`: 100% deterministic hit!
              rw [ite_eq_right ha4]
              have hhit : (1 : ℝ) / 12 < |walkY (k + 1) u' (Fin.cons a b₀) 1| :=
                (hgap.2.1 ⟨by omega, by omega⟩).2
              have hhit_v1 : (1 : ℝ) / 12 < |(v₁ : ℝ) / (3 : ℝ) ^ k| := by
                unfold walkY at hhit
                rwa [show k + 1 - 1 = k by omega, hv1_eq] at hhit
              have hempty : ∀ b' : Fin k → ℕ+, ¬ shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b') := by
                intro b' hb'
                have h1 := (hb' 1 (by omega)).1
                have hvt := walkV_cons_succ u' a b' (t := 0) (Nat.zero_le k)
                unfold walkY at h1
                rw [show k + 1 - 1 = k by omega, hvt, walkV_zero, hv1_sym] at h1
                linarith
              have hzero : geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b')) = 0 := by
                unfold geomProb
                have : (fun b' : Fin k → ℕ+ =>
                    if shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b') then pnatWordWeight b' else 0) =
                    fun _ => 0 := funext fun b' => ite_eq_right (hempty b')
                rw [this, tsum_zero]
              rw [hzero, mul_zero]
        -- Sum the `hbranch` upper bound over `a : ℕ+` and apply exact Perron eigenvector identity!
        let rhs1 : ℕ+ → ℝ := fun a => if (a : ℕ) ≤ r then (1 / 2 : ℝ) ^ (a : ℕ) * (θ ^ (r - (a : ℕ)) * lam ^ L') else 0
        let rhs2 : ℕ+ → ℝ := fun a => if r + 4 ≤ (a : ℕ) then (1 / 2 : ℝ) ^ (a : ℕ) * (θ ^ (R - 1) * lam ^ L') else 0
        have hs_pnat : Summable (fun a : ℕ+ => (1 / 2 : ℝ) ^ (a : ℕ)) := by
          let e1 : ℕ ≃ ℕ+ :=
            { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
              invFun := fun a => (a : ℕ) - 1
              left_inv := fun n => Nat.add_sub_cancel n 1
              right_inv := fun a => PNat.eq (Nat.sub_add_cancel a.pos) }
          rw [← e1.summable_iff]
          change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
          simp_rw [pow_succ']
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hs_rhs1 : Summable rhs1 := by
          refine Summable.of_nonneg_of_le (fun a => by dsimp only [rhs1]; split_ifs <;> positivity)
            (fun a => ?_) (hs_pnat.mul_right (θ ^ r * lam ^ L'))
          dsimp only [rhs1]
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hθ1.le (Nat.sub_le _ _)) (pow_nonneg hlam_pos.le _))
              (by positivity)
          · positivity
        have hs_rhs2 : Summable rhs2 :=
          Summable.of_nonneg_of_le (fun a => by dsimp only [rhs2]; split_ifs <;> positivity)
            (fun a => by dsimp only [rhs2]; split_ifs; exact le_rfl; positivity)
            (hs_pnat.mul_right (θ ^ (R - 1) * lam ^ L'))
        have hs_lhs : Summable (fun a : ℕ+ =>
            (1 / 2 : ℝ) ^ (a : ℕ) * geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b'))) :=
          Summable.of_nonneg_of_le
            (fun a => mul_nonneg (by positivity) (geomProb_nonneg k _))
            (fun a => mul_le_of_le_one_right (by positivity) (geomProb_le_one k _))
            hs_pnat
        have hle_sum : (∑' a : ℕ+, (1 / 2 : ℝ) ^ (a : ℕ) *
            geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b'))) ≤
            (∑' a : ℕ+, rhs1 a) + ∑' a : ℕ+, rhs2 a := by
          rw [← hs_rhs1.tsum_add hs_rhs2]
          refine Summable.tsum_le_tsum (fun a => ?_) hs_lhs (hs_rhs1.add hs_rhs2)
          have hb := hbranch a
          dsimp only [rhs1, rhs2]
          by_cases har : (a : ℕ) ≤ r
          · rw [ite_eq_left har] at hb
            rw [ite_eq_left har, ite_eq_right (by omega), add_zero]; exact hb
          · rw [ite_eq_right har] at hb
            by_cases ha4 : r + 4 ≤ (a : ℕ)
            · rw [ite_eq_left ha4] at hb
              rw [ite_eq_right har, ite_eq_left ha4, zero_add]; exact hb
            · rw [ite_eq_right ha4] at hb
              rw [ite_eq_right har, ite_eq_right ha4, add_zero]; exact hb
        -- Evaluate `∑' rhs1` and `∑' rhs2`
        have htsum1 : ∑' a : ℕ+, rhs1 a =
            (∑ b ∈ Finset.Icc 1 r, (1 / 2 : ℝ) ^ b * θ ^ (r - b)) * lam ^ L' := by
          rw [Finset.sum_mul]
          let e1 : ℕ ≃ ℕ+ :=
            { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
              invFun := fun a => (a : ℕ) - 1
              left_inv := fun n => Nat.add_sub_cancel n 1
              right_inv := fun a => PNat.eq (Nat.sub_add_cancel a.pos) }
          rw [← e1.tsum_eq]
          change ∑' n : ℕ, (if n + 1 ≤ r then (1 / 2 : ℝ) ^ (n + 1) * (θ ^ (r - (n + 1)) * lam ^ L') else 0) = _
          rw [tsum_eq_sum (s := Finset.range r)]
          · refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
            · intro n₁ _ n₂ _ h; omega
            · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro n hn; rw [Finset.mem_range] at hn; rw [ite_eq_left (by omega)]; ring
          · intro n hn; rw [Finset.mem_range] at hn; exact ite_eq_right (by omega)
        have htsum2 : ∑' a : ℕ+, rhs2 a = (1 / 2 : ℝ) ^ (r + 3) * θ ^ (R - 1) * lam ^ L' := by
          have hrew : rhs2 = fun a : ℕ+ => (if r + 4 ≤ (a : ℕ) then (1 / 2 : ℝ) ^ (a : ℕ) else 0) * (θ ^ (R - 1) * lam ^ L') := by
            ext a; dsimp only [rhs2]; split_ifs <;> ring
          rw [hrew, tsum_mul_right, corollary_v2_gap_wraparound_prob r]; ring
        have hsup_eq : Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun j : Fin R => θ ^ j.1) = θ ^ (R - 1) := by
          refine le_antisymm (Finset.sup'_le _ _ fun j _ => pow_le_pow_right₀ hθ1.le (by omega))
            (Finset.le_sup' (f := fun j : Fin R => θ ^ j.1) (Finset.mem_univ ⟨R - 1, by omega⟩))
        have heigr := heig ⟨r, hrR⟩
        unfold cappedValOp at heigr
        rw [hsup_eq] at heigr
        calc (∑' a : ℕ+, (1 / 2 : ℝ) ^ (a : ℕ) *
              geomProb k (fun b' => shallowQuietEvent (k + 1) R (L' + 1) u' (Fin.cons a b')))
            ≤ (∑' a : ℕ+, rhs1 a) + ∑' a : ℕ+, rhs2 a := hle_sum
          _ = ((∑ b ∈ Finset.Icc 1 r, (1 / 2 : ℝ) ^ b * θ ^ (r - b)) + (1 / 2 : ℝ) ^ (r + 3) * θ ^ (R - 1)) * lam ^ L' := by
              rw [htsum1, htsum2]; ring
          _ = (lam * θ ^ r) * lam ^ L' := by rw [heigr]
          _ = θ ^ r * lam ^ (L' + 1) := by rw [pow_succ']; ring
      · -- Starting state already violates `|y₀| < 1/12 ∧ v2Int v₀ < R`: event is empty!
        have hempty : ∀ b : Fin (k + 1) → ℕ+, ¬ shallowQuietEvent (k + 1) R (L' + 1) u' b := by
          intro b hb
          have h0 := hb 0 (Nat.zero_le _)
          unfold walkY at h0
          rw [Nat.sub_zero, walkV_zero] at h0
          exact hstart h0
        unfold geomProb
        have hzero : (fun b : Fin (k + 1) → ℕ+ =>
            if shallowQuietEvent (k + 1) R (L' + 1) u' b then pnatWordWeight b else 0) =
            fun _ => 0 := funext fun b => ite_eq_right (hempty b)
        rw [hzero, tsum_zero]
        split_ifs <;> positivity
  -- Deduce uniform `8 * λ(R)^(L + 1)` and closed-form exponential bound
  have h1 := hind L m hm u hu
  have hcoef : (if v2Int (symMod u (3 ^ m)) < R then θ ^ (v2Int (symMod u (3 ^ m))) else 0) ≤ 8 * lam := by
    dsimp only [θ, lam]
    rw [hlam_alt, show 8 * (cappedValRoot R hR ^ (R - 1) / 8) = cappedValRoot R hR ^ (R - 1) by ring]
    split_ifs with hr
    · exact pow_le_pow_right₀ hθ1.le (by omega)
    · positivity
  have hlam_bd : geomProb m (shallowQuietEvent m R L u) ≤ 8 * lam ^ (L + 1) := by
    calc geomProb m (shallowQuietEvent m R L u)
        ≤ (if v2Int (symMod u (3 ^ m)) < R then θ ^ (v2Int (symMod u (3 ^ m))) else 0) * lam ^ L := h1
      _ ≤ (8 * lam) * lam ^ L := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hlam_pos.le L)
      _ = 8 * lam ^ (L + 1) := by rw [pow_succ']; ring
  refine ⟨hlam_bd, ?_⟩
  have hpow_exp : lam ^ (L + 1) ≤ Real.exp (-(2 * Real.log 8) * (((L + 1 : ℕ) : ℝ) / ((R : ℝ) + 3))) := by
    calc lam ^ (L + 1)
        ≤ (Real.exp (-(2 * Real.log 8) / ((R : ℝ) + 3))) ^ (L + 1) :=
          pow_le_pow_left₀ hlam_pos.le hlam_exp (L + 1)
      _ = Real.exp (((L + 1 : ℕ) : ℝ) * (-(2 * Real.log 8) / ((R : ℝ) + 3))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(2 * Real.log 8) * (((L + 1 : ℕ) : ℝ) / ((R : ℝ) + 3))) := by congr 1; ring
  exact hlam_bd.trans (mul_le_mul_of_nonneg_left hpow_exp (by norm_num))

/-- **Pillar 2, Headline Theorem 4 (`theorem_shallow_trajectories_stretched_exp`):**
Unconditional Stretched-Exponential Decay on ALL `⌈m^{1 - α}⌉`-Shallow Quiet Trajectories
(Wave 254B Theorem 4B Corollary):
for EVERY `α ∈ (0, 1)`, there exist `c > 0` (explicitly `c = Real.log 8 > 2`) and `m₀ : ℕ`
such that for EVERY `m ≥ m₀` and EVERY `u : ℤ` with `¬ (3 ∣ u)`:
`geomProb m (shallowQuietEvent m ⌈m^{1 - α}⌉₊ (m - 2) u) ≤ 8 * exp(-c * m^α)`. -/
theorem theorem_shallow_trajectories_stretched_exp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧ ∀ m ≥ m₀, ∀ u : ℤ, ¬ (3 : ℤ) ∣ u →
      geomProb m (shallowQuietEvent m (Nat.ceil ((m : ℝ) ^ (1 - α))) (m - 2) u) ≤
        8 * Real.exp (-c * (m : ℝ) ^ α) := by
  refine ⟨Real.log 8, max 4 (Nat.ceil ((12 : ℝ) ^ ((1 - α)⁻¹)) + 1), Real.log_pos (by norm_num), ?_⟩
  intro m hm u hu
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1ma_pos : 0 < 1 - α := by linarith
  set R : ℕ := Nat.ceil ((m : ℝ) ^ (1 - α))
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hm_pos _)).ne'
  have hdec := (theorem_capped_valuation_exp_decay hR1 (m - 2) (m := m) (by omega) hu).2
  have hm_ge_12 : (12 : ℝ) ≤ (m : ℝ) ^ (1 - α) := by
    have hceil : (12 : ℝ) ^ ((1 - α)⁻¹) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by
        have : Nat.ceil ((12 : ℝ) ^ ((1 - α)⁻¹)) + 1 ≤ m := le_trans (le_max_right _ _) hm
        omega : Nat.ceil ((12 : ℝ) ^ ((1 - α)⁻¹)) ≤ m))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil h1ma_pos.le
    rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h1ma_pos.ne', Real.rpow_one] at hpow
  -- Bound `(m - 1) / (R + 3) ≥ (1 / 2) * m^α`
  have hR_le : (R : ℝ) ≤ (m : ℝ) ^ (1 - α) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le _)).le
  have hR3_le : (R : ℝ) + 3 ≤ (4 / 3 : ℝ) * (m : ℝ) ^ (1 - α) := by linarith
  have hm1_ge : (3 / 4 : ℝ) * (m : ℝ) ≤ ((m - 2 + 1 : ℕ) : ℝ) := by
    have hsub : m - 2 + 1 = m - 1 := by omega
    rw [hsub, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm4r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  have hratio_ge : (1 / 2 : ℝ) * (m : ℝ) ^ α ≤ (((m - 2 + 1 : ℕ) : ℝ) / ((R : ℝ) + 3)) := by
    rw [le_div_iff₀ (by positivity)]
    have hprod : (m : ℝ) ^ α * (m : ℝ) ^ (1 - α) = (m : ℝ) := by
      rw [← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
    calc (1 / 2 : ℝ) * (m : ℝ) ^ α * ((R : ℝ) + 3)
        ≤ (1 / 2 : ℝ) * (m : ℝ) ^ α * ((4 / 3 : ℝ) * (m : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hR3_le (by positivity)
      _ = (2 / 3 : ℝ) * ((m : ℝ) ^ α * (m : ℝ) ^ (1 - α)) := by ring
      _ = (2 / 3 : ℝ) * (m : ℝ) := by rw [hprod]
      _ ≤ (3 / 4 : ℝ) * (m : ℝ) := by linarith
      _ ≤ ((m - 2 + 1 : ℕ) : ℝ) := hm1_ge
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hexp_le : Real.exp (-(2 * Real.log 8) * (((m - 2 + 1 : ℕ) : ℝ) / ((R : ℝ) + 3))) ≤
      Real.exp (-Real.log 8 * (m : ℝ) ^ α) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact hdec.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))

/-! ### Section 2.3: 3-Line Unique-Spike Arithmetic Exclusion & 8-Line 2D `(t, S)` Island-Repulsion Theorem -/

/-- **Pillar 2, Headline Theorem 5 (`theorem_unique_spike_arithmetic_exclusion`):**
3-Line Unique-Spike Arithmetic Exclusion (Wave 254B Lemma 4C):
For any odd `u_odd ∈ ℤ` (`¬ 3 ∣ u_odd`), heights `1 ≤ N₁ < N₂` (`Δ := N₂ - N₁`), `4 * |u_odd| < 3^{N₁}`,
and two quiet wraparounds `2^{j_i} v_i = u_odd + c_i 3^{N_i}` (`j_i ≥ 4`, `12 * |v_i| < 3^{N_i}`):
1. Both `c₁, c₂` are odd, `v₁ ≠ 0`, `v₂ ≠ 0`, and
   `(2 : ℤ) ^ (min (j₁ + v2Int v₁) (j₂ + v2Int v₂)) ∣ (c₂ * (3 : ℤ) ^ Δ - c₁)`.
2. **Case 1 (`c₁ = c₂ * 3^Δ`, exponentially suppressed shadows):** `12 * 3^Δ < 2^{j₁} + 3`.
3. **Case 2 (`c₁ ≠ c₂ * 3^Δ`, strict valuation cap):**
   `48 * 2^(min (v2Int v₁) (v2Int v₂)) < 2^(max j₁ j₂) * 3^Δ`,
   hence `(min (v2Int v₁) (v2Int v₂) : ℝ) < (max j₁ j₂ : ℝ) + (Δ : ℝ) * Real.logb 2 3`! -/
theorem theorem_unique_spike_arithmetic_exclusion {u_odd v₁ v₂ c₁ c₂ : ℤ}
    {N₁ N₂ j₁ j₂ : ℕ} (hu_odd : Odd u_odd) (hu3 : ¬ (3 : ℤ) ∣ u_odd)
    (hN1 : 1 ≤ N₁) (hNlt : N₁ < N₂) (hu_bd : 4 * |u_odd| < ((3 ^ N₁ : ℕ) : ℤ))
    (hj1 : 4 ≤ j₁) (hj2 : 4 ≤ j₂)
    (heq1 : (2 : ℤ) ^ j₁ * v₁ = u_odd + c₁ * ((3 ^ N₁ : ℕ) : ℤ))
    (heq2 : (2 : ℤ) ^ j₂ * v₂ = u_odd + c₂ * ((3 ^ N₂ : ℕ) : ℤ))
    (hv1 : 12 * |v₁| < ((3 ^ N₁ : ℕ) : ℤ)) (hv2 : 12 * |v₂| < ((3 ^ N₂ : ℕ) : ℤ)) :
    let Δ := N₂ - N₁
    Odd c₁ ∧ Odd c₂ ∧
    ((2 : ℤ) ^ (min (j₁ + v2Int v₁) (j₂ + v2Int v₂)) ∣ (c₂ * (3 : ℤ) ^ Δ - c₁)) ∧
    (c₁ = c₂ * (3 : ℤ) ^ Δ → 12 * (3 : ℤ) ^ Δ < (2 : ℤ) ^ j₁ + 3) ∧
    (c₁ ≠ c₂ * (3 : ℤ) ^ Δ →
      48 * 2 ^ (min (v2Int v₁) (v2Int v₂)) < 2 ^ (max j₁ j₂) * 3 ^ Δ ∧
      ((min (v2Int v₁) (v2Int v₂) : ℕ) : ℝ) < ((max j₁ j₂ : ℕ) : ℝ) + (Δ : ℝ) * Real.logb 2 3) := by
  intro Δ
  have hN12 : N₁ + Δ = N₂ := Nat.add_sub_cancel' hNlt.le
  -- `c₁` and `c₂` are odd, and `v₁ ≠ 0`, `v₂ ≠ 0`
  have hodd_c : ∀ {N j : ℕ} {v c : ℤ}, 1 ≤ j →
      (2 : ℤ) ^ j * v = u_odd + c * ((3 ^ N : ℕ) : ℤ) → Odd c := by
    intro N j v c hj heq
    have hlhs_ev : Even ((2 : ℤ) ^ j * v) := by
      refine ⟨(2 : ℤ) ^ (j - 1) * v, ?_⟩
      have hpow : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      rw [hpow]; ring
    have h3_odd : Odd ((3 ^ N : ℕ) : ℤ) := by
      have : Odd (3 ^ N) := (by decide : Odd 3).pow
      exact_mod_cast this
    by_contra hnot
    have hc_ev : Even c := Int.not_odd_iff_even.mp hnot
    have hrhs_odd : Odd (u_odd + c * ((3 ^ N : ℕ) : ℤ)) := hu_odd.add_even (hc_ev.mul_right _)
    rw [← heq] at hrhs_odd
    exact (Int.not_even_iff_odd.mpr hrhs_odd) hlhs_ev
  have hc1_odd : Odd c₁ := hodd_c (by omega) heq1
  have hc2_odd : Odd c₂ := hodd_c (by omega) heq2
  have hv_ne : ∀ {N j : ℕ} {v c : ℤ}, 1 ≤ N →
      (2 : ℤ) ^ j * v = u_odd + c * ((3 ^ N : ℕ) : ℤ) → v ≠ 0 := by
    intro N j v c hN heq h0
    rw [h0, mul_zero] at heq
    have h3N : (3 : ℤ) ∣ ((3 ^ N : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 3 (by omega)
    have : (3 : ℤ) ∣ u_odd := by
      have : u_odd = -(c * ((3 ^ N : ℕ) : ℤ)) := by linarith
      rw [this]; exact dvd_neg.mpr (dvd_mul_of_dvd_right h3N c)
    exact hu3 this
  have hv1_ne : v₁ ≠ 0 := hv_ne hN1 heq1
  have hv2_ne : v₂ ≠ 0 := hv_ne (by omega) heq2
  -- Bound `12 * |c_i| < 2^{j_i} + 3`
  have hc_bd : ∀ {N j : ℕ} {v c : ℤ}, N₁ ≤ N →
      (2 : ℤ) ^ j * v = u_odd + c * ((3 ^ N : ℕ) : ℤ) →
      12 * |v| < ((3 ^ N : ℕ) : ℤ) →
      12 * |c| < (2 : ℤ) ^ j + 3 := by
    intro N j v c hN heq hv
    have h3N_ge : ((3 ^ N₁ : ℕ) : ℤ) ≤ ((3 ^ N : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hN
    have h3N_pos : (0 : ℤ) < ((3 ^ N : ℕ) : ℤ) := by positivity
    have h1 : |c| * ((3 ^ N : ℕ) : ℤ) ≤ (2 : ℤ) ^ j * |v| + |u_odd| := by
      have hsub : c * ((3 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ j * v - u_odd := by linarith
      have habs : |c * ((3 ^ N : ℕ) : ℤ)| ≤ |(2 : ℤ) ^ j * v| + |u_odd| := by
        rw [hsub]; exact abs_sub _ _
      rwa [abs_mul, abs_of_pos h3N_pos, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ j)] at habs
    have h2 : 12 * |c| * ((3 ^ N : ℕ) : ℤ) < ((2 : ℤ) ^ j + 3) * ((3 ^ N : ℕ) : ℤ) := by
      have h2j_pos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
      have hm1 : (2 : ℤ) ^ j * (12 * |v|) < (2 : ℤ) ^ j * ((3 ^ N : ℕ) : ℤ) :=
        mul_lt_mul_of_pos_left hv h2j_pos
      linarith
    exact lt_of_mul_lt_mul_right h2 h3N_pos.le
  have hc1_bd : 12 * |c₁| < (2 : ℤ) ^ j₁ + 3 := hc_bd le_rfl heq1 hv1
  have hc2_bd : 12 * |c₂| < (2 : ℤ) ^ j₂ + 3 := hc_bd hNlt.le heq2 hv2
  -- Exact 3-line subtraction & divisibility
  have hdiff : (2 : ℤ) ^ j₂ * v₂ - (2 : ℤ) ^ j₁ * v₁ =
      ((3 ^ N₁ : ℕ) : ℤ) * (c₂ * (3 : ℤ) ^ Δ - c₁) := by
    have hpow : ((3 ^ N₂ : ℕ) : ℤ) = ((3 ^ N₁ : ℕ) : ℤ) * (3 : ℤ) ^ Δ := by
      rw [← hN12, pow_add, Nat.cast_mul, Nat.cast_pow]; rfl
    rw [heq1, heq2, hpow]; ring
  set L := min (j₁ + v2Int v₁) (j₂ + v2Int v₂)
  have hdvd_diff : (2 : ℤ) ^ L ∣ (c₂ * (3 : ℤ) ^ Δ - c₁) := by
    have hd1 : (2 : ℤ) ^ L ∣ (2 : ℤ) ^ j₁ * v₁ := by
      have hpow : (2 : ℤ) ^ (j₁ + v2Int v₁) ∣ (2 : ℤ) ^ j₁ * v₁ := by
        rw [pow_add]; exact mul_dvd_mul_left _ (v2Int_pow_dvd hv1_ne)
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (min_le_left _ _)) hpow
    have hd2 : (2 : ℤ) ^ L ∣ (2 : ℤ) ^ j₂ * v₂ := by
      have hpow : (2 : ℤ) ^ (j₂ + v2Int v₂) ∣ (2 : ℤ) ^ j₂ * v₂ := by
        rw [pow_add]; exact mul_dvd_mul_left _ (v2Int_pow_dvd hv2_ne)
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (min_le_right _ _)) hpow
    have hd_prod : (2 : ℤ) ^ L ∣ ((3 ^ N₁ : ℕ) : ℤ) * (c₂ * (3 : ℤ) ^ Δ - c₁) := by
      rw [← hdiff]; exact dvd_sub hd2 hd1
    have hcop := isCoprime_two_pow_three_pow L N₁
    have hcast : ((3 ^ N₁ : ℕ) : ℤ) = (3 : ℤ) ^ N₁ := by push_cast; rfl
    rw [hcast] at hd_prod
    exact hcop.dvd_of_dvd_mul_left hd_prod
  -- Case 1: `c₁ = c₂ * 3^Δ`
  have hcase1 : c₁ = c₂ * (3 : ℤ) ^ Δ → 12 * (3 : ℤ) ^ Δ < (2 : ℤ) ^ j₁ + 3 := by
    intro hsh
    have hc2_ne : c₂ ≠ 0 := by rintro h0; rw [h0] at hc2_odd; rcases hc2_odd with ⟨t, ht⟩; omega
    have hc2_ge1 : (1 : ℤ) ≤ |c₂| := Int.one_le_abs hc2_ne
    have hc1_ge : (3 : ℤ) ^ Δ ≤ |c₁| := by
      rw [hsh, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ Δ)]
      exact le_mul_of_one_le_left (by positivity) hc2_ge1
    linarith
  -- Case 2: `c₁ ≠ c₂ * 3^Δ`
  have hcase2 : c₁ ≠ c₂ * (3 : ℤ) ^ Δ →
      48 * 2 ^ (min (v2Int v₁) (v2Int v₂)) < 2 ^ (max j₁ j₂) * 3 ^ Δ ∧
      ((min (v2Int v₁) (v2Int v₂) : ℕ) : ℝ) < ((max j₁ j₂ : ℕ) : ℝ) + (Δ : ℝ) * Real.logb 2 3 := by
    intro hne
    have hnz : c₂ * (3 : ℤ) ^ Δ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hL_le : (2 : ℤ) ^ L ≤ |c₂ * (3 : ℤ) ^ Δ - c₁| :=
      int_le_abs_of_dvd hnz hdvd_diff
    have hL_ge : min (v2Int v₁) (v2Int v₂) + 4 ≤ L := by
      dsimp only [L]; omega
    have h192 : 192 * (2 : ℤ) ^ (min (v2Int v₁) (v2Int v₂)) ≤ 12 * |c₂ * (3 : ℤ) ^ Δ - c₁| := by
      have hpow : (2 : ℤ) ^ (min (v2Int v₁) (v2Int v₂) + 4) ≤ (2 : ℤ) ^ L :=
        pow_le_pow_right₀ (by norm_num) hL_ge
      rw [pow_add] at hpow
      norm_num at hpow
      linarith
    have htri : |c₂ * (3 : ℤ) ^ Δ - c₁| ≤ |c₂| * (3 : ℤ) ^ Δ + |c₁| := by
      calc |c₂ * (3 : ℤ) ^ Δ - c₁|
          ≤ |c₂ * (3 : ℤ) ^ Δ| + |c₁| := abs_sub _ _
        _ = |c₂| * (3 : ℤ) ^ Δ + |c₁| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ Δ)]
    have h2j1 : (2 : ℤ) ^ j₁ ≤ (2 : ℤ) ^ (max j₁ j₂) := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have h2j2 : (2 : ℤ) ^ j₂ ≤ (2 : ℤ) ^ (max j₁ j₂) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have h2max_ge : (16 : ℤ) ≤ (2 : ℤ) ^ (max j₁ j₂) := by
      have : 2 ^ 4 ≤ 2 ^ (max j₁ j₂) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have h3Δ_ge : (1 : ℤ) ≤ (3 : ℤ) ^ Δ := by exact_mod_cast Nat.one_le_pow Δ 3 (by decide)
    have hupper : 12 * (|c₂| * (3 : ℤ) ^ Δ + |c₁|) < 4 * (2 : ℤ) ^ (max j₁ j₂) * (3 : ℤ) ^ Δ := by
      have hm2 : 12 * |c₂| * (3 : ℤ) ^ Δ < ((2 : ℤ) ^ j₂ + 3) * (3 : ℤ) ^ Δ :=
        mul_lt_mul_of_pos_right hc2_bd (by positivity)
      nlinarith
    have hint_lt : 48 * (2 : ℤ) ^ (min (v2Int v₁) (v2Int v₂)) < (2 : ℤ) ^ (max j₁ j₂) * (3 : ℤ) ^ Δ := by
      linarith
    have hnat_lt : 48 * 2 ^ (min (v2Int v₁) (v2Int v₂)) < 2 ^ (max j₁ j₂) * 3 ^ Δ := by
      exact_mod_cast hint_lt
    refine ⟨hnat_lt, ?_⟩
    have hpow_real : (2 : ℝ) ^ (min (v2Int v₁) (v2Int v₂)) < (2 : ℝ) ^ (max j₁ j₂) * (3 : ℝ) ^ Δ := by
      have h1 : 2 ^ (min (v2Int v₁) (v2Int v₂)) < 2 ^ (max j₁ j₂) * 3 ^ Δ := by omega
      exact_mod_cast h1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln := Real.log_lt_log (by positivity) hpow_real
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hln
    unfold Real.logb
    have hdiv := (lt_div_iff₀ hlog2).mpr (by linarith : ((min (v2Int v₁) (v2Int v₂) : ℕ) : ℝ) * Real.log 2 <
        ((max j₁ j₂ : ℕ) : ℝ) * Real.log 2 + (Δ : ℝ) * Real.log 3)
    have hrew : (((max j₁ j₂ : ℕ) : ℝ) * Real.log 2 + (Δ : ℝ) * Real.log 3) / Real.log 2 =
        ((max j₁ j₂ : ℕ) : ℝ) + (Δ : ℝ) * (Real.log 3 / Real.log 2) := by
      field_simp [hlog2.ne']
    linarith
  exact ⟨hc1_odd, hc2_odd, hdvd_diff, hcase1, hcase2⟩

/-- **Pillar 2, Headline Theorem 6 (`theorem_2d_island_repulsion`):**
The 8-Line 2D `(t, S)` Island-Repulsion Theorem (Wave 254B Theorem 4D):
For any fixed quiet primitive `v₀ ∈ ℤ` (`12 * |v₀| < 3^m`) and ANY two supercritical quiet
points `(t₁, S₁)`, `(t₂, S₂)` (`t_i ≤ m`, `3^{t_i} ≤ 2^{S_i}`, `2^{S_i} v_i - v₀ = A_i 3^{m - t_i}`,
`12 * |v_i| < 3^{m - t_i}`) lying on **distinct** zero-wraparound islands
(`A₁ * 3^{m - t₁} ≠ A₂ * 3^{m - t₂}`, equivalently `2^{S₁} v₁ ≠ 2^{S₂} v₂`),
and ANY common `2`-adic depth `R : ℕ` (`2^R ∣ v₁` and `2^R ∣ v₂`, in particular `R = min (v2Int v₁) (v2Int v₂)`):
1. Exact integer form: `3 * 2^R < 2^{|S₂ - S₁|} * 3^{|t₂ - t₁|}` (hence `2^R < 2^{|S₂ - S₁|} * 3^{|t₂ - t₁|}`);
2. Real `log₂ 3` form: `(R : ℝ) < |S₂ - S₁| + |t₂ - t₁| * Real.logb 2 3`! -/
theorem theorem_2d_island_repulsion {m t₁ t₂ S₁ S₂ R : ℕ} {v₀ v₁ v₂ A₁ A₂ : ℤ}
    (hv₀ : 12 * |v₀| < ((3 ^ m : ℕ) : ℤ))
    (ht1 : t₁ ≤ m) (ht2 : t₂ ≤ m)
    (hsup1 : 3 ^ t₁ ≤ 2 ^ S₁) (hsup2 : 3 ^ t₂ ≤ 2 ^ S₂)
    (heq1 : (2 : ℤ) ^ S₁ * v₁ - v₀ = A₁ * ((3 ^ (m - t₁) : ℕ) : ℤ))
    (heq2 : (2 : ℤ) ^ S₂ * v₂ - v₀ = A₂ * ((3 ^ (m - t₂) : ℕ) : ℤ))
    (hv1 : 12 * |v₁| < ((3 ^ (m - t₁) : ℕ) : ℤ))
    (hv2 : 12 * |v₂| < ((3 ^ (m - t₂) : ℕ) : ℤ))
    (hdist : A₁ * ((3 ^ (m - t₁) : ℕ) : ℤ) ≠ A₂ * ((3 ^ (m - t₂) : ℕ) : ℤ))
    (hd1 : (2 : ℤ) ^ R ∣ v₁) (hd2 : (2 : ℤ) ^ R ∣ v₂) :
    3 * 2 ^ R < 2 ^ ((S₂ : ℤ) - (S₁ : ℤ)).natAbs * 3 ^ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs ∧
    2 ^ R < 2 ^ ((S₂ : ℤ) - (S₁ : ℤ)).natAbs * 3 ^ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs ∧
    (R : ℝ) < (|(S₂ : ℤ) - (S₁ : ℤ)| : ℝ) + (|(t₂ : ℤ) - (t₁ : ℤ)| : ℝ) * Real.logb 2 3 := by
  -- Ordered helper assuming `t₁ ≤ t₂`
  have hord : ∀ {a₁ a₂ b₁ b₂ : ℕ} {w₁ w₂ B₁ B₂ : ℤ},
      a₁ ≤ m → a₂ ≤ m → a₁ ≤ a₂ → 3 ^ a₁ ≤ 2 ^ b₁ → 3 ^ a₂ ≤ 2 ^ b₂ →
      (2 : ℤ) ^ b₁ * w₁ - v₀ = B₁ * ((3 ^ (m - a₁) : ℕ) : ℤ) →
      (2 : ℤ) ^ b₂ * w₂ - v₀ = B₂ * ((3 ^ (m - a₂) : ℕ) : ℤ) →
      12 * |w₁| < ((3 ^ (m - a₁) : ℕ) : ℤ) →
      12 * |w₂| < ((3 ^ (m - a₂) : ℕ) : ℤ) →
      B₁ * ((3 ^ (m - a₁) : ℕ) : ℤ) ≠ B₂ * ((3 ^ (m - a₂) : ℕ) : ℤ) →
      (2 : ℤ) ^ R ∣ w₁ → (2 : ℤ) ^ R ∣ w₂ →
      3 * 2 ^ R < 2 ^ ((b₂ : ℤ) - (b₁ : ℤ)).natAbs * 3 ^ (a₂ - a₁) := by
    intro a₁ a₂ b₁ b₂ w₁ w₂ B₁ B₂ ha1 ha2 ha12 hs1 hs2 h1 h2 hw1 hw2 hne hdw1 hdw2
    -- Step 1: `6 * |B_i| < 2^{b_i}`
    have hB_bd : ∀ {a b : ℕ} {w B : ℤ}, a ≤ m → 3 ^ a ≤ 2 ^ b →
        (2 : ℤ) ^ b * w - v₀ = B * ((3 ^ (m - a) : ℕ) : ℤ) →
        12 * |w| < ((3 ^ (m - a) : ℕ) : ℤ) →
        6 * |B| < (2 : ℤ) ^ b := by
      intro a b w B ha hs heq hw
      have h3ma_pos : (0 : ℤ) < ((3 ^ (m - a) : ℕ) : ℤ) := by positivity
      have h3m_eq : ((3 ^ m : ℕ) : ℤ) = ((3 ^ a : ℕ) : ℤ) * ((3 ^ (m - a) : ℕ) : ℤ) := by
        have : 3 ^ m = 3 ^ a * 3 ^ (m - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
        exact_mod_cast this
      have hs_int : ((3 ^ a : ℕ) : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast hs
      have htri : |B| * ((3 ^ (m - a) : ℕ) : ℤ) ≤ (2 : ℤ) ^ b * |w| + |v₀| := by
        have habs : |B * ((3 ^ (m - a) : ℕ) : ℤ)| ≤ |(2 : ℤ) ^ b * w| + |v₀| := by
          rw [← heq]; exact abs_sub _ _
        rwa [abs_mul, abs_of_pos h3ma_pos, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ b)] at habs
      have h12 : 12 * |B| * ((3 ^ (m - a) : ℕ) : ℤ) < 2 * (2 : ℤ) ^ b * ((3 ^ (m - a) : ℕ) : ℤ) := by
        have hm1 : (2 : ℤ) ^ b * (12 * |w|) < (2 : ℤ) ^ b * ((3 ^ (m - a) : ℕ) : ℤ) :=
          mul_lt_mul_of_pos_left hw (by positivity)
        have hm2 : ((3 ^ a : ℕ) : ℤ) * ((3 ^ (m - a) : ℕ) : ℤ) ≤ (2 : ℤ) ^ b * ((3 ^ (m - a) : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right hs_int h3ma_pos.le
        linarith
      have h6 : 6 * |B| * ((3 ^ (m - a) : ℕ) : ℤ) < (2 : ℤ) ^ b * ((3 ^ (m - a) : ℕ) : ℤ) := by linarith
      exact lt_of_mul_lt_mul_right h6 h3ma_pos.le
    have hB1 : 6 * |B₁| < (2 : ℤ) ^ b₁ := hB_bd ha1 hs1 h1 hw1
    have hB2 : 6 * |B₂| < (2 : ℤ) ^ b₂ := hB_bd ha2 hs2 h2 hw2
    -- Step 2: Subtracting gives `2^{b₁} w₁ - 2^{b₂} w₂ = 3^{m - a₂} * (B₁ * 3^{a₂ - a₁} - B₂)`
    have h3split : ((3 ^ (m - a₁) : ℕ) : ℤ) = ((3 ^ (m - a₂) : ℕ) : ℤ) * (3 : ℤ) ^ (a₂ - a₁) := by
      have : 3 ^ (m - a₁) = 3 ^ (m - a₂) * 3 ^ (a₂ - a₁) := by
        rw [← pow_add]; congr 1; omega
      exact_mod_cast this
    have hdiff : (2 : ℤ) ^ b₁ * w₁ - (2 : ℤ) ^ b₂ * w₂ =
        ((3 ^ (m - a₂) : ℕ) : ℤ) * (B₁ * (3 : ℤ) ^ (a₂ - a₁) - B₂) := by
      have hsub : (2 : ℤ) ^ b₁ * w₁ - (2 : ℤ) ^ b₂ * w₂ =
          B₁ * ((3 ^ (m - a₁) : ℕ) : ℤ) - B₂ * ((3 ^ (m - a₂) : ℕ) : ℤ) := by linarith
      rw [hsub, h3split]; ring
    have hnz : B₁ * (3 : ℤ) ^ (a₂ - a₁) - B₂ ≠ 0 := by
      intro h0
      apply hne
      rw [h3split]
      have : B₁ * (3 : ℤ) ^ (a₂ - a₁) = B₂ := sub_eq_zero.mp h0
      calc B₁ * (((3 ^ (m - a₂) : ℕ) : ℤ) * (3 : ℤ) ^ (a₂ - a₁))
          = (B₁ * (3 : ℤ) ^ (a₂ - a₁)) * ((3 ^ (m - a₂) : ℕ) : ℤ) := by ring
        _ = B₂ * ((3 ^ (m - a₂) : ℕ) : ℤ) := by rw [this]
    -- Step 3: `2^{min b₁ b₂ + R}` divides `B₁ * 3^{a₂ - a₁} - B₂`
    have hdvd : (2 : ℤ) ^ (min b₁ b₂ + R) ∣ (B₁ * (3 : ℤ) ^ (a₂ - a₁) - B₂) := by
      have hd_1 : (2 : ℤ) ^ (min b₁ b₂ + R) ∣ (2 : ℤ) ^ b₁ * w₁ := by
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow (2 : ℤ) (min_le_left _ _)) hdw1
      have hd_2 : (2 : ℤ) ^ (min b₁ b₂ + R) ∣ (2 : ℤ) ^ b₂ * w₂ := by
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow (2 : ℤ) (min_le_right _ _)) hdw2
      have hd_prod : (2 : ℤ) ^ (min b₁ b₂ + R) ∣
          ((3 ^ (m - a₂) : ℕ) : ℤ) * (B₁ * (3 : ℤ) ^ (a₂ - a₁) - B₂) := by
        rw [← hdiff]; exact dvd_sub hd_1 hd_2
      have hcop := isCoprime_two_pow_three_pow (min b₁ b₂ + R) (m - a₂)
      have hcast : ((3 ^ (m - a₂) : ℕ) : ℤ) = (3 : ℤ) ^ (m - a₂) := by push_cast; rfl
      rw [hcast] at hd_prod
      exact hcop.dvd_of_dvd_mul_left hd_prod
    have hlb : (2 : ℤ) ^ (min b₁ b₂ + R) ≤ |B₁ * (3 : ℤ) ^ (a₂ - a₁) - B₂| :=
      int_le_abs_of_dvd hnz hdvd
    have htri : |B₁ * (3 : ℤ) ^ (a₂ - a₁) - B₂| ≤ |B₁| * (3 : ℤ) ^ (a₂ - a₁) + |B₂| := by
      calc |B₁ * (3 : ℤ) ^ (a₂ - a₁) - B₂|
          ≤ |B₁ * (3 : ℤ) ^ (a₂ - a₁)| + |B₂| := abs_sub _ _
        _ = |B₁| * (3 : ℤ) ^ (a₂ - a₁) + |B₂| := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ (a₂ - a₁))]
    have hmax_eq : max b₁ b₂ = min b₁ b₂ + ((b₂ : ℤ) - (b₁ : ℤ)).natAbs := by omega
    have h2b1 : (2 : ℤ) ^ b₁ ≤ (2 : ℤ) ^ (max b₁ b₂) := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have h2b2 : (2 : ℤ) ^ b₂ ≤ (2 : ℤ) ^ (max b₁ b₂) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have h3_ge1 : (1 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁) := by exact_mod_cast Nat.one_le_pow (a₂ - a₁) 3 (by decide)
    have h6_lt : 6 * (2 : ℤ) ^ (min b₁ b₂ + R) < 2 * (2 : ℤ) ^ (max b₁ b₂) * (3 : ℤ) ^ (a₂ - a₁) := by
      have hm1 : 6 * |B₁| * (3 : ℤ) ^ (a₂ - a₁) < (2 : ℤ) ^ b₁ * (3 : ℤ) ^ (a₂ - a₁) :=
        mul_lt_mul_of_pos_right hB1 (by positivity)
      have hm2 : (2 : ℤ) ^ b₁ * (3 : ℤ) ^ (a₂ - a₁) ≤ (2 : ℤ) ^ (max b₁ b₂) * (3 : ℤ) ^ (a₂ - a₁) :=
        mul_le_mul_of_nonneg_right h2b1 (by positivity)
      have hm3 : (2 : ℤ) ^ b₂ ≤ (2 : ℤ) ^ (max b₁ b₂) * (3 : ℤ) ^ (a₂ - a₁) :=
        h2b2.trans (le_mul_of_one_le_right (by positivity) h3_ge1)
      linarith
    have hcancel : 3 * (2 : ℤ) ^ R < (2 : ℤ) ^ ((b₂ : ℤ) - (b₁ : ℤ)).natAbs * (3 : ℤ) ^ (a₂ - a₁) := by
      rw [pow_add, hmax_eq, pow_add] at h6_lt
      have hpos : (0 : ℤ) < 2 * (2 : ℤ) ^ (min b₁ b₂) := by positivity
      have hrew : (2 * (2 : ℤ) ^ (min b₁ b₂)) * (3 * (2 : ℤ) ^ R) <
          (2 * (2 : ℤ) ^ (min b₁ b₂)) * ((2 : ℤ) ^ ((b₂ : ℤ) - (b₁ : ℤ)).natAbs * (3 : ℤ) ^ (a₂ - a₁)) := by
        linarith
      exact lt_of_mul_lt_mul_left hrew hpos.le
    exact_mod_cast hcancel
  -- Symmetrize over `t₁ ≤ t₂` vs `t₂ ≤ t₁`
  have hmain : 3 * 2 ^ R < 2 ^ ((S₂ : ℤ) - (S₁ : ℤ)).natAbs * 3 ^ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs := by
    rcases le_total t₁ t₂ with h12 | h21
    · have ht_abs : ((t₂ : ℤ) - (t₁ : ℤ)).natAbs = t₂ - t₁ := by omega
      rw [ht_abs]
      exact hord ht1 ht2 h12 hsup1 hsup2 heq1 heq2 hv1 hv2 hdist hd1 hd2
    · have ht_abs : ((t₂ : ℤ) - (t₁ : ℤ)).natAbs = t₁ - t₂ := by omega
      have hS_abs : ((S₂ : ℤ) - (S₁ : ℤ)).natAbs = ((S₁ : ℤ) - (S₂ : ℤ)).natAbs := by omega
      rw [ht_abs, hS_abs]
      exact hord ht2 ht1 h21 hsup2 hsup1 heq2 heq1 hv2 hv1 hdist.symm hd2 hd1
  have hpow2 : 2 ^ R < 2 ^ ((S₂ : ℤ) - (S₁ : ℤ)).natAbs * 3 ^ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs := by omega
  refine ⟨hmain, hpow2, ?_⟩
  have hreal : (2 : ℝ) ^ R <
      (2 : ℝ) ^ ((S₂ : ℤ) - (S₁ : ℤ)).natAbs * (3 : ℝ) ^ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs := by
    exact_mod_cast hpow2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln := Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hln
  have hcastS : (((S₂ : ℤ) - (S₁ : ℤ)).natAbs : ℝ) = (|(S₂ : ℤ) - (S₁ : ℤ)| : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hcastT : (((t₂ : ℤ) - (t₁ : ℤ)).natAbs : ℝ) = (|(t₂ : ℤ) - (t₁ : ℤ)| : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [hcastS, hcastT] at hln
  unfold Real.logb
  have hdiv := (lt_div_iff₀ hlog2).mpr hln
  have hrew : ((|(S₂ : ℤ) - (S₁ : ℤ)| : ℝ) * Real.log 2 + (|(t₂ : ℤ) - (t₁ : ℤ)| : ℝ) * Real.log 3) / Real.log 2 =
      (|(S₂ : ℤ) - (S₁ : ℤ)| : ℝ) + (|(t₂ : ℤ) - (t₁ : ℤ)| : ℝ) * (Real.log 3 / Real.log 2) := by
    field_simp [hlog2.ne']
  rw [hrew] at hdiv
  exact hdiv

/-- Direct instantiation of the 2D `(t, S)` Island-Repulsion Theorem on `walkV` trajectories for
any fixed primitive `v₀` (`3 ∤ v₀`, `|v₀| < 3^m / 12`) and any two supercritical quiet points
`(t₁, S₁)` and `(t₂, S₂)` on distinct zero-wraparound islands (`2^{S₁} v₁ ≠ 2^{S₂} v₂`). -/
theorem corollary_2d_island_repulsion_walkV {m t₁ t₂ : ℕ} {v₀ : ℤ}
    (hv₀3 : ¬ (3 : ℤ) ∣ v₀) (hv₀_quiet : 12 * |v₀| < ((3 ^ m : ℕ) : ℤ))
    (b₁ b₂ : Fin m → ℕ+) (ht1 : t₁ < m) (ht2 : t₂ < m)
    (hsup1 : 3 ^ t₁ ≤ 2 ^ wordPrefixSum b₁ t₁) (hsup2 : 3 ^ t₂ ≤ 2 ^ wordPrefixSum b₂ t₂)
    (hy1 : |walkY m v₀ b₁ t₁| < 1 / 12) (hy2 : |walkY m v₀ b₂ t₂| < 1 / 12)
    (hdist : (2 : ℤ) ^ wordPrefixSum b₁ t₁ * walkV m v₀ b₁ t₁ ≠
             (2 : ℤ) ^ wordPrefixSum b₂ t₂ * walkV m v₀ b₂ t₂) :
    let S₁ := wordPrefixSum b₁ t₁
    let S₂ := wordPrefixSum b₂ t₂
    let R := min (v2Int (walkV m v₀ b₁ t₁)) (v2Int (walkV m v₀ b₂ t₂))
    2 ^ R < 2 ^ ((S₂ : ℤ) - (S₁ : ℤ)).natAbs * 3 ^ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs ∧
    (R : ℝ) < (|(S₂ : ℤ) - (S₁ : ℤ)| : ℝ) + (|(t₂ : ℤ) - (t₁ : ℤ)| : ℝ) * Real.logb 2 3 := by
  intro S₁ S₂ R
  -- Extract exact integer quotient `A_i` from `3^{m - t_i} ∣ 2^{S_i} v_i - v₀`
  have hdvd_v0 : ∀ (b : Fin m → ℕ+) (t : ℕ), t ≤ m →
      ∃ A : ℤ, (2 : ℤ) ^ wordPrefixSum b t * walkV m v₀ b t - v₀ = A * ((3 ^ (m - t) : ℕ) : ℤ) := by
    intro b t ht
    have hd : ((3 ^ (m - t) : ℕ) : ℤ) ∣ (2 : ℤ) ^ wordPrefixSum b t * walkV m v₀ b t - v₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h3mt : Odd (3 ^ (m - t)) := (by decide : Odd 3).pow
      have hv_cast : (walkV m v₀ b t : ZMod (3 ^ (m - t))) =
          (v₀ : ZMod (3 ^ (m - t))) * (invTwo (3 ^ (m - t))) ^ wordPrefixSum b t := by
        unfold walkV
        have h0 : ((symMod (v₀ * invTwoZ (m - t) ^ wordPrefixSum b t) (3 ^ (m - t)) -
            v₀ * invTwoZ (m - t) ^ wordPrefixSum b t : ℤ) : ZMod (3 ^ (m - t))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (symMod_dvd_sub _ _)
        rw [Int.cast_sub, sub_eq_zero] at h0
        rw [h0, Int.cast_mul, Int.cast_pow, invTwoZ_cast_zmod]
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hv_cast]
      calc (2 : ZMod (3 ^ (m - t))) ^ wordPrefixSum b t *
            ((v₀ : ZMod (3 ^ (m - t))) * invTwo (3 ^ (m - t)) ^ wordPrefixSum b t) - (v₀ : ZMod (3 ^ (m - t)))
          = ((2 : ZMod (3 ^ (m - t))) ^ wordPrefixSum b t * invTwo (3 ^ (m - t)) ^ wordPrefixSum b t) *
              (v₀ : ZMod (3 ^ (m - t))) - (v₀ : ZMod (3 ^ (m - t))) := by ring
        _ = 0 := by rw [pow_two_mul_pow_invTwo h3mt, one_mul, sub_self]
    obtain ⟨A, hA⟩ := hd
    exact ⟨A, by linarith⟩
  obtain ⟨A₁, hA1⟩ := hdvd_v0 b₁ t₁ ht1.le
  obtain ⟨A₂, hA2⟩ := hdvd_v0 b₂ t₂ ht2.le
  have hquiet_int : ∀ (b : Fin m → ℕ+) (t : ℕ), |walkY m v₀ b t| < 1 / 12 →
      12 * |walkV m v₀ b t| < ((3 ^ (m - t) : ℕ) : ℤ) := by
    intro b t hy
    unfold walkY at hy
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (m - t)),
        div_lt_div_iff₀ (by positivity) (by norm_num)] at hy
    have hcast : ((12 * |walkV m v₀ b t| : ℤ) : ℝ) < (((3 ^ (m - t) : ℕ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hv1_ne : walkV m v₀ b₁ t₁ ≠ 0 := fun h0 =>
    walkV_not_dvd_three hv₀3 b₁ ht1 (by rw [h0]; exact dvd_zero 3)
  have hv2_ne : walkV m v₀ b₂ t₂ ≠ 0 := fun h0 =>
    walkV_not_dvd_three hv₀3 b₂ ht2 (by rw [h0]; exact dvd_zero 3)
  have hdistA : A₁ * ((3 ^ (m - t₁) : ℕ) : ℤ) ≠ A₂ * ((3 ^ (m - t₂) : ℕ) : ℤ) := by
    rw [← hA1, ← hA2]; intro heq; exact hdist (by linarith)
  have hd1 : (2 : ℤ) ^ R ∣ walkV m v₀ b₁ t₁ :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (min_le_left _ _)) (v2Int_pow_dvd hv1_ne)
  have hd2 : (2 : ℤ) ^ R ∣ walkV m v₀ b₂ t₂ :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (min_le_right _ _)) (v2Int_pow_dvd hv2_ne)
  have hrep := theorem_2d_island_repulsion hv₀_quiet ht1.le ht2.le hsup1 hsup2 hA1 hA2
    (hquiet_int b₁ t₁ hy1) (hquiet_int b₂ t₂ hy2) hdistA hd1 hd2
  exact ⟨hrep.2.1, hrep.2.2⟩

/-! ============================================================================================
## Axiom Verification (`#print axioms` for every top-level public theorem)
============================================================================================ -/

#print axioms lemma_syrLpPow_mono
#print axioms theorem_syrLpPow_diagonal_superadditivity
#print axioms theorem_all_p_non_Lp_strict_subcritical
#print axioms theorem_all_p_non_Lp_critical_curve
#print axioms theorem_universal_all_p_non_Lp_boundary
#print axioms corollary_classical_non_Lp_all_odd_ge_five
#print axioms corollary_classical_collatz_non_Lp_ge_two
#print axioms theorem_pointwise_domination
#print axioms corollary_Lp_and_L2_domination
#print axioms theorem_critical_tauberian_linear_bound
#print axioms lemma_cyclic_shift_ballot_card_ge
#print axioms lemma_truncFixedSum_shared_prefix_lower_bound
#print axioms theorem_subthreshold_TSFC_exponential_blowup
#print axioms corollary_subthreshold_TSFC_disproved
#print axioms theorem_v2_gap_deterministic_hits
#print axioms corollary_v2_gap_walkV
#print axioms corollary_v2_gap_wraparound_prob
#print axioms theorem_capped_valuation_exact_perron
#print axioms theorem_capped_valuation_exp_decay
#print axioms theorem_shallow_trajectories_stretched_exp
#print axioms theorem_unique_spike_arithmetic_exclusion
#print axioms theorem_2d_island_repulsion
#print axioms corollary_2d_island_repulsion_walkV

end Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary

