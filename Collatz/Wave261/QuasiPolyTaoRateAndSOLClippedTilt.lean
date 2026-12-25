import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
import Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity
import Collatz.Wave260.TaoFullNaturalDensityOne

/-!
# Unconditional Quasi-Polynomial Natural-Density Rate `C * exp(-c * (log (log g₀))^2)`,
# Exact Crossing-Step Dyadic Identity, Global `B_inj^{strict} = 0` Conservation Law,
# Half-2 `SOL` Clipped Linear Tilt + Linear `(H1)`, & Supercritical `q = 3` Bernstein Closure

This module (`Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt`) proves 100% unconditionally
(zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero floating-point grid
bins; standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

### Pillar 1 — Unconditional Quasi-Polynomial Natural-Density Rate on Frozen `Collatz.Statement`
1. `theorem_unconditional_tao_dyadic_quasipoly_bound`:
   Uniform dyadic tail decay `≤ C * exp(-c * (log (log g₀))^2)` directly on `Collatz.iter`,
   strictly strengthening `O_A((log g₀)^{-A})` for all `A` simultaneously.
2. `corollary_unconditional_tao_prefix_quasipoly_bound`:
   Exact prefix lift on `Finset.Icc 1 N` directly on `Collatz.iter`.

### Pillar 2 — Exact Crossing-Step Identity & Global `B_inj^{strict} = 0` Conservation Law
3. `theorem_exact_crossing_step_dyadic_identity`, `theorem_exact_crossing_step_dyadic_norm_bound`,
   & `corollary_exp_decay_at_one_implies_dyadic_exp_decay`:
   Exact crossing-step decomposition of `syrHatBiased 3 (1/2) m (2^r)` in terms of the single
   frequency sequence `syrHatBiased 3 (1/2) k 1`, showing exponential decay at `ξ = 1` implies
   uniform exponential decay on all pure dyadic frequencies `2^r ≤ 3^m`.
4. `theorem_cylinder_injectivity_mod_two_pow`, `theorem_binj_floor_log2_three_gt`, &
   `theorem_global_binj_zero_conservation_floor`:
   Exact finite-horizon cylinder injectivity mod `2^{S(a)}` and the universal Shannon–Jaynes
   bit-injection conservation floor `≥ log₂ 3 * (1 - H₂(log₃ 2)) > 79 / 1000` bits/odd-step.

### Pillar 3 — Half-2 `SOL` Clipped Linear Tilt, Linear `(H1)`, & Supercritical `q = 3` Closure
5. `theorem_clipped_linear_tilt_pointwise_bounds` &
   `theorem_clipped_tilt_zero_resonance_expectation`:
   Global quadratic bounds on `clipTilt X = max (1/2) (min (3/2) (1 - X))` and exact
   zero-resonance discrete inverse-tilt expectation bound `≤ 1 + ε^2 * F.card`.
6. `theorem_sol_adjacent_swap_pointwise_lb` & `theorem_sol_adjacent_swap_linear_H1`:
   Exact 3-line adjacent-swap lower bound `solMuHat L (2^k * 3^q) ≥ (1/4) * C(L-2-k, q) / 2^(L-2-k)`
   and unconditional linear `(H1)` bound `γ_Haar(L; F_2) ≥ L / 20` for all `L ≥ 20`.
7. `theorem_supercritical_zero_tilt_regime` &
   `theorem_supercritical_q3_obstruction_II_bernstein_closure`:
   Zero-tilt Chernoff regime for all odd `q ≥ 3, s > q` and exact zero-float degree-4 rational
   Bernstein polynomial proof of `h(s) < 1` for all `s ∈ (2, 3]` at `q = 3`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt

open scoped BigOperators Classical
open Classical
open Filter
open Collatz.Theory
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity
open Collatz.Wave260.TaoFullNaturalDensityOne

/-! ============================================================================================
## SECTION 0: Elementary Analytic & Logarithmic Helpers (Zero Floats)
============================================================================================ -/

section Section0Helpers

private lemma odd_three_w261 : Odd 3 := by decide
private lemma half_pos_w261 : (0 : ℝ) < 1 / 2 := by norm_num
private lemma half_lt_one_w261 : (1 : ℝ) / 2 < 1 := by norm_num
private lemma sliceProb_nonneg_w261 (q B : ℕ) : 0 ≤ sliceProb q B :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Universal elementary log upper bound on `(0, 1)`:
    `log ((1 + u) / (1 - u)) < 2 * (u + u^3 / 3 + u^5 / (5 * (1 - u^2)))`. -/
private lemma log_one_add_div_one_sub_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
  let F : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / (5 * (1 - x ^ 2))) - Real.log ((1 + x) / (1 - x))
  have hF0 : F 0 = 0 := by simp [F]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt F (4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hu1
    have h1mx : 0 < 1 - x := by linarith
    have h1px : 0 < 1 + x := by linarith
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
    have hd3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      convert h using 1; ring
    have hd5 : HasDerivAt (fun t : ℝ => t ^ 5 / (5 * (1 - t ^ 2)))
        ((5 * x ^ 4 * (5 * (1 - x ^ 2)) - x ^ 5 * (5 * (-(2 * x)))) / (5 * (1 - x ^ 2)) ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by
        simpa using hasDerivAt_pow 5 x
      have hden : HasDerivAt (fun t : ℝ => 5 * (1 - t ^ 2)) (5 * (-(2 * x))) x := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact ((hasDerivAt_const x (1 : ℝ)).sub hsq).const_mul 5 |>.congr_deriv (by ring)
      exact hnum.div hden (by positivity)
    have hdlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
      have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - x) ^ 2) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
          simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
        have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
        have h := ha.div hb h1mx.ne'
        convert h using 1; ring
      have hl := hq.log (div_pos h1px h1mx).ne'
      convert hl using 1
      field_simp [h1px.ne', h1mx.ne', h1mx2.ne']; ring
    have hpoly : HasDerivAt (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))))
        (2 * (1 + x ^ 2 + (5 * x ^ 4 * (5 * (1 - x ^ 2)) - x ^ 5 * (5 * (-(2 * x)))) / (5 * (1 - x ^ 2)) ^ 2)) x :=
      ((hd1.add hd3).add hd5).const_mul 2
    have hsub := hpoly.sub hdlog
    convert hsub using 1
    field_simp [h1mx2.ne']; ring
  have hcont : ContinuousOn F (Set.Icc 0 u) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ interior (Set.Icc (0 : ℝ) u), 0 < deriv F x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hu1]
    rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact div_pos (mul_pos (by norm_num) (pow_pos hx.1 6)) (mul_pos (by norm_num) (sq_pos_of_pos h1mx2))
  have hmono : StrictMonoOn F (Set.Icc 0 u) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont hpos
  have hlt : F 0 < F u := hmono (Set.left_mem_Icc.mpr hu0.le) (Set.right_mem_Icc.mpr hu0.le) hu0
  rw [hF0] at hlt
  dsimp only [F] at hlt
  linarith

/-- Strict rational upper bound `Real.log 3 < 109862 / 100000` (hence `< 10987 / 10000`). -/
private lemma log_three_lt_109862 : Real.log 3 < 109862 / 100000 := by
  have h32 : Real.log (3 / 2 : ℝ) < 2 * ((1 / 5 : ℝ) + (1 / 5) ^ 3 / 3 + (1 / 5) ^ 5 / (5 * (1 - (1 / 5) ^ 2))) := by
    have h := log_one_add_div_one_sub_lt (u := 1 / 5) (by norm_num) (by norm_num)
    have heq : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
    rwa [heq] at h
  have hlog3 : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog2 := Real.log_two_lt_d9
  linarith

/-- Strict rational bound `log2 3 < 317 / 200`. -/
private lemma log2_three_lt_317_200 : log2 3 < 317 / 200 := by
  unfold log2
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hl2_pos]
  have h2 := Real.log_two_gt_d9
  have h3 := log_three_lt_109862
  linarith

/-- For any `c > 0` and `p : ℕ`, `x^p * exp(-c * (log x)^2) ≤ exp(p^2 / (2 * c)) * exp(-(c/2) * (log x)^2)`
    for all `x ≥ 1`. -/
private lemma poly_mul_exp_neg_log_sq_le {c : ℝ} (hc : 0 < c) (p : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ p * Real.exp (-c * (Real.log x) ^ 2) ≤
      Real.exp ((p : ℝ) ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (Real.log x) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hxp : x ^ p = Real.exp ((p : ℝ) * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx_pos]
  rw [hxp, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (c * Real.log x - (p : ℝ)) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : (p : ℝ) ^ 2 / (2 * c) + -(c / 2) * (Real.log x) ^ 2 -
      ((p : ℝ) * Real.log x + -c * (Real.log x) ^ 2) =
      (c * Real.log x - (p : ℝ)) ^ 2 / (2 * c) := by
    field_simp [hc.ne']; ring
  linarith

/-- Elementary bound `(log x)^2 ≤ 16 * √x` for all `x ≥ 1`. -/
private lemma log_sq_le_16_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hy4 : y ^ 4 = x := by
    dsimp only [y]
    have h2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h2]
      _ = x := Real.sq_sqrt (by linarith)
  have hlog_x : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]; push_cast; ring
  have hlog_y_le : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 4 * y := by linarith
  have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
  have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  calc (Real.log x) ^ 2 ≤ (4 * y) ^ 2 := hsq
    _ = 16 * y ^ 2 := by ring
    _ = 16 * Real.sqrt x := by rw [hy2]

/-- Elementary bound `(log x)^2 ≤ 64 * √(√x)` for all `x ≥ 1`. -/
private lemma log_sq_le_64_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 64 * Real.sqrt (Real.sqrt x) := by
  have hx1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have h1 := log_sq_le_16_sqrt hx1
  rw [Real.log_sqrt (by linarith)] at h1
  nlinarith

/-- Any linear exponential decay `exp(-α * x)` beats `exp(-c * (log x)^2)` for `x ≥ 1`. -/
private lemma exp_neg_lin_le_exp_neg_log_sq {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-α * x) ≤ Real.exp (64 * c ^ 2 / α) * Real.exp (-c * (Real.log x) ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := log_sq_le_16_sqrt hx
  set z : ℝ := Real.sqrt x
  have hz2 : z ^ 2 = x := Real.sq_sqrt (by linarith)
  have hsq : 0 ≤ (α * z - 8 * c) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
  have hid : 64 * c ^ 2 / α - 16 * c * z + α * z ^ 2 = (α * z - 8 * c) ^ 2 / α := by
    field_simp [hα.ne']; ring
  nlinarith

/-- Any stretched-root decay `ρ ^ r` with `x ≤ 16 * r^2` beats `exp(-c * (log x)^2)` for `x ≥ 1`. -/
private lemma pow_le_exp_neg_log_sq_of_sq {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    {r : ℕ} {x : ℝ} (hx : 1 ≤ x) (hxr : x ≤ 16 * (r : ℝ) ^ 2) :
    ρ ^ r ≤ Real.exp (4096 * c ^ 2 / (-Real.log ρ)) * Real.exp (-c * (Real.log x) ^ 2) := by
  set α : ℝ := -Real.log ρ
  have hα : 0 < α := by
    dsimp only [α]; linarith [Real.log_neg hρ0 hρ1]
  have hpow : ρ ^ r = Real.exp (-α * (r : ℝ)) := by
    rw [show -α * (r : ℝ) = (r : ℝ) * Real.log ρ by dsimp only [α]; ring,
        Real.exp_nat_mul, Real.exp_log hρ0]
  rw [hpow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := log_sq_le_64_sqrt_sqrt hx
  set z : ℝ := Real.sqrt (Real.sqrt x)
  have hz2 : z ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hr_ge : z ^ 2 / 4 ≤ (r : ℝ) := by
    have h4r : Real.sqrt x ≤ 4 * (r : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ))]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsq : 0 ≤ ((α / 4) * z - 32 * c) ^ 2 / (α / 4) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : 4096 * c ^ 2 / α - 64 * c * z + (α / 4) * z ^ 2 =
      ((α / 4) * z - 32 * c) ^ 2 / (α / 4) := by
    field_simp [hα.ne']; ring
  nlinarith

end Section0Helpers

/-! ============================================================================================
## SECTION 1 (PILLAR 1): Unconditional Quasi-Polynomial Natural-Density Rate
## `C * exp(-c * (log (log g₀))^2)` Directly on Frozen `Collatz.Statement` (`Collatz.iter`)
============================================================================================ -/

section Pillar1QuasiPolyNaturalDensity

/-- **Shifted-Modulus Slice Quasi-Polynomial Fourier Decay (`theorem_shifted_modulus_slice_quasipoly_decay`):**
    For every `K_t : ℕ`, there exist `C, c > 0` such that for all `1 ≤ s`, all `t` with
    `t^2 ≤ K_t * s`, all `B : ℕ`, and all primitive `ξ : ZMod (3^(s + t))`,
    `‖syrSliceHatShifted t s B ξ‖ ≤ C * exp(-c * (log s)^2)`. -/
theorem theorem_shifted_modulus_slice_quasipoly_decay (K_t : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (t s B : ℕ), 1 ≤ s → t ^ 2 ≤ K_t * s →
        ∀ ξ : ZMod (3 ^ (s + t)), ¬ 3 ∣ ξ.val →
          ‖syrSliceHatShifted t s B ξ‖ ≤ C * Real.exp (-c * (Real.log (s : ℝ)) ^ 2) := by
  obtain ⟨D, M₀, c_qp, _hD10, hM₀_2, hc_qp, hqp⟩ := theorem_axiomatic_syr3_from_quasipoly_decay
  set K_lin : ℕ := 2 * D * (K_t + 1)
  set S_cut : ℕ := max 4 (max (M₀ ^ 2) (K_lin ^ 4))
  set c_eff : ℝ := (7 / 16 : ℝ) * c_qp
  have hc_eff : 0 < c_eff := by positivity
  set C : ℝ := Real.exp (c_eff * (Real.log (S_cut : ℝ)) ^ 2)
  have hC_pos : 0 < C := Real.exp_pos _
  refine ⟨C, c_eff, hC_pos, hc_eff, fun t s B hs hts ξ hξ => ?_⟩
  refine norm_syrSliceHatShifted_le_of_phased_le (fun θ => ?_) B
  by_cases hsmall : s < S_cut
  · have hlog_le : Real.log (s : ℝ) ≤ Real.log (S_cut : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast hsmall.le)
    have hsq_le : (Real.log (s : ℝ)) ^ 2 ≤ (Real.log (S_cut : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hs)) hlog_le 2
    have h1_le : 1 ≤ C * Real.exp (-c_eff * (Real.log (s : ℝ)) ^ 2) := by
      dsimp only [C]; rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    exact (norm_syrHatShifted_le_one θ t s ξ).trans h1_le
  · push Not at hsmall
    have hm_ge_s : s ≤ s + t := Nat.le_add_right s t
    have hm_ge2 : 2 ≤ s + t := by have : 4 ≤ S_cut := le_max_left _ _; omega
    set Mt : ℕ := max M₀ (2 * D * max 1 t)
    have hMt_pow : Mt ^ 4 ≤ (s + t) ^ 3 := by
      have hM0_le : M₀ ^ 4 ≤ (s + t) ^ 3 := by
        have hM02 : M₀ ^ 2 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsmall
        have hM02m : M₀ ^ 2 ≤ s + t := hM02.trans hm_ge_s
        have hm1 : 1 ≤ s + t := by omega
        calc M₀ ^ 4 = M₀ ^ 2 * M₀ ^ 2 := by ring
          _ ≤ (s + t) * (s + t) := Nat.mul_le_mul hM02m hM02m
          _ = (s + t) ^ 2 * 1 := by ring
          _ ≤ (s + t) ^ 2 * (s + t) := Nat.mul_le_mul_left _ hm1
          _ = (s + t) ^ 3 := by ring
      have ht_le : (2 * D * max 1 t) ^ 4 ≤ (s + t) ^ 3 := by
        have hK4 : K_lin ^ 4 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsmall
        have hmax_sq : (max 1 t) ^ 2 ≤ (K_t + 1) * s := by
          rcases le_or_gt 1 t with h1 | h1
          · rw [max_eq_right h1]; nlinarith
          · have ht0 : t = 0 := by omega
            subst ht0; simp only [max_eq_left (Nat.zero_le 1), one_pow]; nlinarith
        have hmax4 : (max 1 t) ^ 4 ≤ (K_t + 1) ^ 2 * s ^ 2 := by
          calc (max 1 t) ^ 4 = ((max 1 t) ^ 2) ^ 2 := by ring
            _ ≤ ((K_t + 1) * s) ^ 2 := Nat.pow_le_pow_left hmax_sq 2
            _ = (K_t + 1) ^ 2 * s ^ 2 := by ring
        have h2D_le : (2 * D) ^ 4 * (K_t + 1) ^ 2 ≤ K_lin ^ 4 := by
          dsimp only [K_lin]; rw [mul_pow (2 * D) (K_t + 1) 4]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
        calc (2 * D * max 1 t) ^ 4 = (2 * D) ^ 4 * (max 1 t) ^ 4 := by ring
          _ ≤ (2 * D) ^ 4 * ((K_t + 1) ^ 2 * s ^ 2) := Nat.mul_le_mul_left _ hmax4
          _ = ((2 * D) ^ 4 * (K_t + 1) ^ 2) * s ^ 2 := by ring
          _ ≤ K_lin ^ 4 * s ^ 2 := Nat.mul_le_mul_right _ h2D_le
          _ ≤ s * s ^ 2 := Nat.mul_le_mul_right _ hK4
          _ = s ^ 3 := by ring
          _ ≤ (s + t) ^ 3 := Nat.pow_le_pow_left hm_ge_s 3
      dsimp only [Mt]
      rcases le_total M₀ (2 * D * max 1 t) with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
    have hlog_Mt : Real.log (Mt : ℝ) ≤ (3 / 4 : ℝ) * Real.log ((s + t : ℕ) : ℝ) := by
      have h1 : ((Mt : ℝ) ^ 4) ≤ (((s + t : ℕ) : ℝ) ^ 3) := by exact_mod_cast hMt_pow
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2 ⊢; linarith
    have hlog_Mt_nn : 0 ≤ Real.log (Mt : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have : M₀ ≤ Mt := le_max_left _ _; omega : 1 ≤ Mt))
    have hsq_diff : (Real.log (Mt : ℝ)) ^ 2 - (Real.log ((s + t : ℕ) : ℝ)) ^ 2 ≤
        -(7 / 16 : ℝ) * (Real.log ((s + t : ℕ) : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ hlog_Mt_nn hlog_Mt 2
      nlinarith
    have hlog_s_le_m : (Real.log (s : ℝ)) ^ 2 ≤ (Real.log ((s + t : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hs))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast hm_ge_s)) 2
    have hqp_val : ‖syrHatShifted θ t s ξ‖ ≤
        Real.exp (c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log ((s + t : ℕ) : ℝ)) ^ 2)) := by
      have h := hqp (max 1 t) (G_shifted θ t) (isSyr3FKFrom_G_shifted θ t) (s + t) hm_ge2 ξ hξ
      rwa [G_shifted_add] at h
    have hC_ge1 : 1 ≤ C := Real.one_le_exp (by positivity)
    calc ‖syrHatShifted θ t s ξ‖
        ≤ Real.exp (c_qp * ((Real.log (Mt : ℝ)) ^ 2 - (Real.log ((s + t : ℕ) : ℝ)) ^ 2)) := hqp_val
      _ ≤ Real.exp (-c_eff * (Real.log ((s + t : ℕ) : ℝ)) ^ 2) :=
          Real.exp_le_exp.mpr (by dsimp only [c_eff]; nlinarith)
      _ ≤ Real.exp (-c_eff * (Real.log (s : ℝ)) ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ C * Real.exp (-c_eff * (Real.log (s : ℝ)) ^ 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1

/-- **Quasi-Polynomial `Term B` Coarsening (`theorem_termB_coarsening_quasipoly_decay`):**
    Unconditional quasi-polynomial `3`-adic coarsening bound `≤ C * exp(-c * (log k)^2)` for
    every `m' ≤ k` with `k ≤ 4 * m'^2` and `S ≤ 3 * k`. -/
theorem theorem_termB_coarsening_quasipoly_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (k m' S : ℕ) (hmk : m' ≤ k), 1 ≤ m' → k ≤ 4 * m' ^ 2 → S ≤ 3 * k →
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤
          C * Real.exp (-c * (Real.log (k : ℝ)) ^ 2) := by
  obtain ⟨C_sl, c_sl, hC_sl, hc_sl, hsl⟩ := theorem_shifted_modulus_slice_quasipoly_decay 0
  obtain ⟨ρ, hρ0, hρ1, htail⟩ := sliceProb_lower_tail_185
  set c_half : ℝ := c_sl / 16
  have hc_half : 0 < c_half := by positivity
  set c_B : ℝ := c_half / 2
  have hc_B : 0 < c_B := by positivity
  set K_cut : ℕ := max (4 * 48 ^ 2 + 100) (24 ^ 8)
  set C_poly : ℝ := 16 * C_sl * Real.exp ((3 : ℝ) ^ 2 / (2 * c_half))
  set C_exp : ℝ := 2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ))
  set C_big : ℝ := C_poly + C_exp * Real.exp ((1 : ℝ) ^ 2 / (2 * c_B))
  -- Wait: for `k * C_exp * exp(-c_B * (log k)^2)` we use `c_B` inside `C_exp` and absorb `k` via `c_B / 2`!
  set c_fin : ℝ := c_B / 2
  have hc_fin : 0 < c_fin := by positivity
  set C_step1 : ℝ := 16 * C_sl * Real.exp ((3 : ℝ) ^ 2 / (2 * c_half))
  set C_step2 : ℝ := 2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) * Real.exp ((1 : ℝ) ^ 2 / (2 * c_B))
  set C : ℝ := max (2 * Real.exp (c_fin * (Real.log (K_cut : ℝ)) ^ 2)) (C_step1 + C_step2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, c_fin, hC_pos, hc_fin, fun k m' S hmk hm'1 hkm' hSk => ?_⟩
  have hk1 : 1 ≤ k := hm'1.trans hmk
  by_cases hsmall : k < K_cut
  · have hl1_le2 : l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤ 2 := by
      have h1 : l1Norm k (hSliceUnnorm k S) ≤ 1 := by
        have hnn : l1Norm k (hSliceUnnorm k S) = ((3 : ℝ) ^ k)⁻¹ * ∑ x : ZMod (3 ^ k), hSliceUnnorm k S x := by
          unfold l1Norm; congr 1; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hSliceUnnorm_nonneg k S x)
        rw [hnn, avg_hSliceUnnorm]
        have := sum_sliceProb_le_one k {S}; simpa using this
      have h2 : l1Norm k (fun x => condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤ 1 := by
        rw [l1Norm_pullback]; exact (l1Norm_condExp3_le hmk _).trans h1
      exact (l1Norm_sub_le k _ _).trans (by linarith)
    have hsq_le : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (K_cut : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hk1))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hsmall.le)) 2
    have h2_le : 2 ≤ C * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      calc (2 : ℝ) = 2 * Real.exp 0 := by simp
        _ ≤ 2 * Real.exp (c_fin * (Real.log (K_cut : ℝ)) ^ 2 + -c_fin * (Real.log (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
        _ = (2 * Real.exp (c_fin * (Real.log (K_cut : ℝ)) ^ 2)) * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
            rw [Real.exp_add]; ring
        _ ≤ C * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact hl1_le2.trans h2_le
  · push Not at hsmall
    have hK48 : 4 * 48 ^ 2 + 100 ≤ k := (le_max_left _ _).trans hsmall
    have hK24 : 24 ^ 8 ≤ k := (le_max_right _ _).trans hsmall
    have hm'48 : 48 ≤ m' := by
      by_contra hlt; push Not at hlt; nlinarith
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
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
    have hstep : ∀ j ∈ Finset.Ico m' k,
        l1Norm (j + 1) (fun y => hSliceProj k S (j + 1) y - hSliceProj k S j (projHom 3 (Nat.le_succ j) y)) ≤
          16 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
          2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) * Real.exp (-c_B * (Real.log (k : ℝ)) ^ 2) := by
      intro j hj
      have hj_lo : m' ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_hi : j < k := (Finset.mem_Ico.mp hj).2
      rw [hSliceProj_eq (by omega : j + 1 ≤ k), hSliceProj_eq (by omega : j ≤ k)]
      set N : ℕ := j + 1
      set s : ℕ := j / 12
      set r : ℕ := N - (s + 1)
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
        rw [l1Norm_smul, abs_of_nonneg (sliceProb_nonneg_w261 _ _)]
      set M_sl : ℝ := C_sl * Real.exp (-c_sl * (Real.log ((s + 1 : ℕ) : ℝ)) ^ 2)
      have hT_bound : ∀ T ∈ Finset.range (S + 1),
          l1Norm N (fun y => hSliceUnnorm N T y - condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y)) ≤
            ((S + 1 : ℕ) : ℝ) * M_sl * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r := by
        intro T hT
        have hTle : T ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
        have haux : ∀ {j' : ℕ} (hj' : j' = r + s),
            l1Norm (j' + 1) (fun y => hSliceUnnorm (j' + 1) T y -
              condExp3 (Nat.le_succ j') (hSliceUnnorm (j' + 1) T) (projHom 3 (Nat.le_succ j') y)) ≤
              ((S + 1 : ℕ) : ℝ) * M_sl * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r := by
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
                  Finset.sum_comm, Finset.mul_sum]; rfl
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
                M_sl * Real.sqrt (2 * (r : ℝ) + 1) := by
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
                    (M_sl * Real.sqrt (2 * (r : ℝ) + 1)) := Finset.sum_le_sum hgood
              _ = (((Finset.range (T + 1)).filter (fun A_p => 33 * (r + (s + 1)) ≤ 20 * A_p)).card : ℝ) *
                    (M_sl * Real.sqrt (2 * (r : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((S + 1 : ℕ) : ℝ) * M_sl * Real.sqrt (2 * (r : ℝ) + 1) := by
                  rw [mul_assoc ((S + 1 : ℕ) : ℝ)]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega))
          · have hsub : (Finset.range (T + 1)).filter (fun A_p => ¬ 33 * (r + (s + 1)) ≤ 20 * A_p) ⊆
                (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r) := by
              intro A_p hAp; simp only [Finset.mem_filter] at hAp ⊢
              refine ⟨hAp.1, ?_⟩; have : 20 * A_p < 33 * (r + (s + 1)) := by omega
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
                mul_le_of_le_one_right (sliceProb_nonneg_w261 _ _) hp1
              linarith
            calc ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => ¬ 33 * (r + (s + 1)) ≤ 20 * A_p), _
                ≤ ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => ¬ 33 * (r + (s + 1)) ≤ 20 * A_p), (2 * sliceProb r A_p) :=
                  Finset.sum_le_sum hbad_pt
              _ ≤ ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), (2 * sliceProb r A_p) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by norm_num) (sliceProb_nonneg_w261 _ _)
              _ = 2 * ∑ A_p ∈ (Finset.range (T + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), sliceProb r A_p :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * ρ ^ r := mul_le_mul_of_nonneg_left (htail r (T + 1)) (by norm_num)
        exact haux (by dsimp only [r, s, N]; omega)
      have hprob_sum_le1 : ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) ≤ 1 := by
        have hinj : Set.InjOn (fun T => S - T) (Finset.range (S + 1) : Set ℕ) := fun a ha b hb h => by
          have ha' : a ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hb' : b ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          dsimp only at h; omega
        rw [← Finset.sum_image hinj]; exact sum_sliceProb_le_one (k - N) _
      have hmain_j : ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
            l1Norm N (fun y => hSliceUnnorm N T y - condExp3 (Nat.le_succ j) (hSliceUnnorm N T) (projHom 3 (Nat.le_succ j) y)) ≤
          ((S + 1 : ℕ) : ℝ) * M_sl * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r := by
        calc _ ≤ ∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T) *
              (((S + 1 : ℕ) : ℝ) * M_sl * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r) :=
              Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hT_bound T hT) (sliceProb_nonneg_w261 _ _)
          _ = (∑ T ∈ Finset.range (S + 1), sliceProb (k - N) (S - T)) * _ := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hprob_sum_le1 (by positivity)
          _ = _ := one_mul _
      -- Compare `log (s + 1)` with `(1/4) * log k` (using `k ≤ 24^2 * (s + 1)^2` and `24^8 ≤ k`)!
      have hm'_le_12s : m' ≤ 12 * (s + 1) := by dsimp only [s]; omega
      have hk_le_s4 : k ≤ (s + 1) ^ 4 := by
        have h1 : k ≤ 24 ^ 2 * (s + 1) ^ 2 := by
          calc k ≤ 4 * m' ^ 2 := hkm'
            _ ≤ 4 * (12 * (s + 1)) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm'_le_12s 2)
            _ = 24 ^ 2 * (s + 1) ^ 2 := by ring
        have h2 : k ^ 2 ≤ k * (s + 1) ^ 4 := by
          calc k ^ 2 ≤ (24 ^ 2 * (s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 24 ^ 4 * (s + 1) ^ 4 := by ring
            _ ≤ k * (s + 1) ^ 4 := Nat.mul_le_mul_right _ (by
                have : 24 ^ 4 ≤ 24 ^ 8 := Nat.pow_le_pow_right (by decide) (by decide)
                exact this.trans hK24)
        exact Nat.le_of_mul_le_mul_left (by simpa [sq] using h2) (by omega : 0 < k)
      have hlog_s1 : (1 / 4 : ℝ) * Real.log (k : ℝ) ≤ Real.log ((s + 1 : ℕ) : ℝ) := by
        have h1 : (k : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hk_le_s4
        have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) h1
        rw [Real.log_pow] at h2; push_cast at h2 ⊢; linarith
      have hM_sl_le : M_sl ≤ C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) := by
        dsimp only [M_sl]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_sl.le
        have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg hk_ge1)) hlog_s1 2
        dsimp only [c_half]; nlinarith
      have hS1 : ((S + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ 4 * k)
      have hsqrt : Real.sqrt (2 * (r : ℝ) + 1) ≤ 4 * (k : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [r, N]; omega : r ≤ k)
        nlinarith
      have hterm1 : ((S + 1 : ℕ) : ℝ) * M_sl * Real.sqrt (2 * (r : ℝ) + 1) ≤
          16 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) := by
        calc _ ≤ (4 * (k : ℝ)) * (C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2)) * (4 * (k : ℝ)) :=
              mul_le_mul (mul_le_mul hS1 hM_sl_le (by positivity) (by positivity)) hsqrt (Real.sqrt_nonneg _) (by positivity)
          _ = 16 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) := by ring
      have hkr_sq : (k : ℝ) ≤ 16 * (r : ℝ) ^ 2 := by
        have hm'_le_2r : m' ≤ 2 * r := by dsimp only [r, s, N]; omega
        have hnat : k ≤ 16 * r ^ 2 := by
          calc k ≤ 4 * m' ^ 2 := hkm'
            _ ≤ 4 * (2 * r) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm'_le_2r 2)
            _ = 16 * r ^ 2 := by ring
        exact_mod_cast hnat
      have hterm2 : 2 * ρ ^ r ≤ 2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) * Real.exp (-c_B * (Real.log (k : ℝ)) ^ 2) := by
        have h1 := pow_le_exp_neg_log_sq_of_sq hρ0 hρ1 hc_B hk_ge1 hkr_sq
        linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
      exact (htri_T.trans hmain_j).trans (add_le_add hterm1 hterm2)
    have hcard_le : ((Finset.Ico m' k).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico m' k).card ≤ k)
    have hsum_le : l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hmk (hSliceUnnorm k S) (projHom 3 hmk x)) ≤
        (k : ℝ) * (16 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
          2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) * Real.exp (-c_B * (Real.log (k : ℝ)) ^ 2)) := by
      calc _ ≤ ∑ _j ∈ Finset.Ico m' k, _ := htele.trans (Finset.sum_le_sum hstep)
        _ = ((Finset.Ico m' k).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have hpart1 : 16 * C_sl * ((k : ℝ) ^ 3 * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2)) ≤
        C_step1 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      have hp := poly_mul_exp_neg_log_sq_le hc_half 3 hk_ge1
      have hexp_le : Real.exp (-(c_half / 2) * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) :=
        Real.exp_le_exp.mpr (by dsimp only [c_fin, c_B]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      calc 16 * C_sl * ((k : ℝ) ^ 3 * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2))
          ≤ 16 * C_sl * (Real.exp ((3 : ℝ) ^ 2 / (2 * c_half)) * Real.exp (-(c_half / 2) * (Real.log (k : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = C_step1 * Real.exp (-(c_half / 2) * (Real.log (k : ℝ)) ^ 2) := by dsimp only [C_step1]; ring
        _ ≤ C_step1 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hpart2 : 2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) *
          ((k : ℝ) ^ 1 * Real.exp (-c_B * (Real.log (k : ℝ)) ^ 2)) ≤
        C_step2 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      have hp := poly_mul_exp_neg_log_sq_le hc_B 1 hk_ge1
      calc _ ≤ 2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) *
              (Real.exp ((1 : ℝ) ^ 2 / (2 * c_B)) * Real.exp (-(c_B / 2) * (Real.log (k : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = C_step2 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by dsimp only [C_step2, c_fin]; ring
    have hcomb : (k : ℝ) * (16 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
          2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) * Real.exp (-c_B * (Real.log (k : ℝ)) ^ 2)) ≤
        (C_step1 + C_step2) * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      have hrew : (k : ℝ) * (16 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
            2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) * Real.exp (-c_B * (Real.log (k : ℝ)) ^ 2)) =
          16 * C_sl * ((k : ℝ) ^ 3 * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2)) +
          2 * Real.exp (4096 * c_B ^ 2 / (-Real.log ρ)) * ((k : ℝ) ^ 1 * Real.exp (-c_B * (Real.log (k : ℝ)) ^ 2)) := by
        ring
      rw [hrew, add_mul]; exact add_le_add hpart1 hpart2
    exact (hsum_le.trans hcomb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Quasi-Polynomial `Term A` 3-Factor Mixing (`theorem_termA_three_factor_quasipoly_decay`):**
    Unconditional quasi-polynomial `Term A` bound `≤ C * exp(-c * (log k)^2)` uniform over ALL
    non-negative probability densities `f` on `ZMod (3^m₀)` (`m₀^2 ≤ 4 * k`, `S ≤ 3 * k`). -/
theorem theorem_termA_three_factor_quasipoly_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (k m₀ S : ℕ), 1 ≤ k → m₀ ^ 2 ≤ 4 * k → S ≤ 3 * k →
        ∀ f : ZMod (3 ^ m₀) → ℝ, (∀ y, 0 ≤ f y) →
          ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
          l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) ≤
            C * Real.exp (-c * (Real.log (k : ℝ)) ^ 2) := by
  obtain ⟨C_sl, c_sl, hC_sl, hc_sl, hsl⟩ := theorem_shifted_modulus_slice_quasipoly_decay 100
  obtain ⟨ρ, hρ0, hρ1, htail⟩ := sliceProb_lower_tail_185
  set c_half : ℝ := c_sl / 4
  have hc_half : 0 < c_half := by positivity
  set c_A : ℝ := c_half / 2
  have hc_A : 0 < c_A := by positivity
  set c_fin : ℝ := c_A / 2
  have hc_fin : 0 < c_fin := by positivity
  set K_cut : ℕ := max 5000 (24 ^ 2)
  set C_step1 : ℝ := 64 * C_sl * Real.exp ((3 : ℝ) ^ 2 / (2 * c_half))
  set C_step2 : ℝ := 4 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) * Real.exp ((1 : ℝ) ^ 2 / (2 * c_A))
  set C : ℝ := max (2 * Real.exp (c_fin * (Real.log (K_cut : ℝ)) ^ 2)) (C_step1 + C_step2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, c_fin, hC_pos, hc_fin, fun k m₀ S hk1 hm₀ hSk f hf0 hfavg => ?_⟩
  have hl1_f : l1Norm m₀ f = 1 := by
    unfold l1Norm; rw [Finset.sum_congr rfl fun y _ => abs_of_nonneg (hf0 y), hfavg]
  have hl1_fsub1 : l1Norm m₀ (fun y => f y - 1) ≤ 2 := by
    have h1 : l1Norm m₀ (fun _ => (1 : ℝ)) = 1 := by
      unfold l1Norm; simp only [abs_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ (by positivity)
    exact (l1Norm_sub_le m₀ f (fun _ => 1)).trans (by linarith)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  by_cases hsmall : k < K_cut
  · have hl1_P : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) ≤ 2 := by
      rw [show P_unnorm k S m₀ (fun y => f y - 1) =
          fun x => ∑ A_p ∈ Finset.range (S + 1), Q_unnorm k 0 A_p (S - A_p) m₀ (fun y => f y - 1) x from
        funext (P_unnorm_eq_sum_Q_unnorm k 0 S m₀ (fun y => f y - 1))]
      refine (l1Norm_sum_le _ _ _).trans ?_
      have hsum_le : ∑ A_p ∈ Finset.range (S + 1), l1Norm ((k + 0) + m₀) (Q_unnorm k 0 A_p (S - A_p) m₀ (fun y => f y - 1)) ≤
          ∑ A_p ∈ Finset.range (S + 1), sliceProb k A_p * l1Norm m₀ (fun y => f y - 1) := by
        refine Finset.sum_le_sum fun A_p _ => ?_
        have h1 := l1Norm_Q_unnorm_le k 0 A_p (S - A_p) m₀ (fun y => f y - 1)
        have hp1 : sliceProb 0 (S - A_p) ≤ 1 := by
          have := sum_sliceProb_le_one 0 {S - A_p}; rwa [Finset.sum_singleton] at this
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sliceProb_nonneg_w261 _ _) hp1) (l1Norm_nonneg _ _))
      rw [← Finset.sum_mul] at hsum_le
      exact hsum_le.trans ((mul_le_of_le_one_left (l1Norm_nonneg _ _) (sum_sliceProb_le_one k _)).trans hl1_fsub1)
    have hsq_le : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (K_cut : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hk_ge1)
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hsmall.le)) 2
    have h2_le : 2 ≤ C * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      calc (2 : ℝ) = 2 * Real.exp 0 := by simp
        _ ≤ 2 * Real.exp (c_fin * (Real.log (K_cut : ℝ)) ^ 2 + -c_fin * (Real.log (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
        _ = (2 * Real.exp (c_fin * (Real.log (K_cut : ℝ)) ^ 2)) * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
            rw [Real.exp_add]; ring
        _ ≤ C * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact hl1_P.trans h2_le
  · push Not at hsmall
    have hK5000 : 5000 ≤ k := (le_max_left _ _).trans hsmall
    let fProj : (t : ℕ) → ZMod (3 ^ t) → ℝ := fun t =>
      if h : t ≤ m₀ then condExp3 h f else fun _ => 0
    have hfProj0 : ∀ y : ZMod (3 ^ 0), fProj 0 y = 1 := fun y => by
      dsimp only [fProj]; rw [dite_eq_left (Nat.zero_le m₀)]
      unfold condExp3
      have hall : Finset.univ.filter (fun x : ZMod (3 ^ m₀) => projHom 3 (Nat.zero_le m₀) x = y) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ZMod.val_injective (3 ^ 0) (by have h1 := ZMod.val_lt (projHom 3 (Nat.zero_le m₀) x); have h2 := ZMod.val_lt y; omega)
      rw [hall, Nat.sub_zero, hfavg]
    let dt : (t : ℕ) → ZMod (3 ^ (t + 1)) → ℝ := fun t x =>
      fProj (t + 1) x - fProj t (projHom 3 (Nat.le_succ t) x)
    have htele_f : ∀ y : ZMod (3 ^ m₀),
        f y - 1 = ∑ t ∈ Finset.range m₀, if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0 := by
      have hind : ∀ n : ℕ, n ≤ m₀ → ∀ z : ZMod (3 ^ n),
          fProj n z - 1 = ∑ t ∈ Finset.range n, if h : t + 1 ≤ n then dt t (projHom 3 h z) else 0 := by
        intro n; induction n with
        | zero => intro _ z; simp [hfProj0 z]
        | succ n ih =>
          intro hn1 z
          rw [Finset.sum_range_succ, dite_eq_left le_rfl, projHom_rfl]
          have hcongr : ∑ t ∈ Finset.range n, (if h : t + 1 ≤ n + 1 then dt t (projHom 3 h z) else 0) =
              ∑ t ∈ Finset.range n, if h : t + 1 ≤ n then dt t (projHom 3 h (projHom 3 (Nat.le_succ n) z)) else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' : t < n := Finset.mem_range.mp ht
            rw [dite_eq_left (by omega : t + 1 ≤ n + 1), dite_eq_left (by omega : t + 1 ≤ n), projHom_comp_w]
          rw [hcongr, ← ih (by omega) (projHom 3 (Nat.le_succ n) z)]; dsimp only [dt]; ring
      intro y; have h := hind m₀ le_rfl y
      dsimp only [fProj] at h; rwa [dite_eq_left le_rfl, condExp3_rfl] at h
    have hP_tele : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) ≤
        ∑ t ∈ Finset.range m₀, l1Norm (k + (t + 1)) (P_unnorm k S (t + 1) (dt t)) := by
      have hfun : (fun y => f y - 1) = fun y => ∑ t ∈ Finset.range m₀, if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0 :=
        funext htele_f
      rw [hfun, show P_unnorm k S m₀ (fun y => ∑ t ∈ Finset.range m₀, if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0) =
          fun x => ∑ t ∈ Finset.range m₀, P_unnorm k S m₀ (fun y => if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0) x from
        funext fun x => P_unnorm_sum (Finset.range m₀) k S m₀ _ x]
      refine (l1Norm_sum_le _ _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      rw [show (fun y => if h : t + 1 ≤ m₀ then dt t (projHom 3 h y) else 0) = fun y => dt t (projHom 3 ht1 y) from
        funext fun y => dite_eq_left ht1]
      rw [show P_unnorm k S m₀ (fun y => dt t (projHom 3 ht1 y)) =
          fun x => P_unnorm k S (t + 1) (dt t) (projHom 3 (by omega : k + (t + 1) ≤ k + m₀) x) from
        funext fun x => P_unnorm_pullback ht1 (dt t) x]
      rw [l1Norm_pullback (by omega : k + (t + 1) ≤ k + m₀)]
    have hdt_l1 : ∀ t ∈ Finset.range m₀, l1Norm (t + 1) (dt t) ≤ 2 := by
      intro t ht
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have h1 : l1Norm (t + 1) (fProj (t + 1)) ≤ 1 := by
        dsimp only [fProj]; rw [dite_eq_left ht1]; exact (l1Norm_condExp3_le ht1 f).trans hl1_f.le
      have h2 : l1Norm (t + 1) (fun x => fProj t (projHom 3 (Nat.le_succ t) x)) ≤ 1 := by
        rw [l1Norm_pullback]; dsimp only [fProj]; rw [dite_eq_left (by omega : t ≤ m₀)]
        exact (l1Norm_condExp3_le (by omega) f).trans hl1_f.le
      exact (l1Norm_sub_le (t + 1) _ _).trans (by linarith)
    have hdt_zero : ∀ t ∈ Finset.range m₀, ∀ ξ : ZMod (3 ^ (t + 1)), 3 ∣ ξ.val →
        fourier3 (t + 1) (dt t) ξ = 0 := by
      intro t ht ξ h3
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have hce_eq : fProj t = condExp3 (Nat.le_succ t) (fProj (t + 1)) := by
        ext z; dsimp only [fProj]; rw [dite_eq_left (by omega : t ≤ m₀), dite_eq_left ht1, condExp3_comp]
      rw [show dt t = fun x => fProj (t + 1) x - condExp3 (Nat.le_succ t) (fProj (t + 1)) (projHom 3 (Nat.le_succ t) x) from
        funext fun x => by dsimp only [dt]; rw [hce_eq]]
      exact fourier3_sub_condExp3_eq_zero_of_dvd_three t (fProj (t + 1)) h3
    set s : ℕ := k / 12
    set r : ℕ := k - s
    have hrs : r + s = k := by dsimp only [r, s]; omega
    have hs_ge1 : 1 ≤ s := by dsimp only [s]; omega
    set M_sl : ℝ := C_sl * Real.exp (-c_sl * (Real.log (s : ℝ)) ^ 2)
    have hstep_t : ∀ t ∈ Finset.range m₀,
        l1Norm (k + (t + 1)) (P_unnorm k S (t + 1) (dt t)) ≤
          32 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
          2 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) * Real.exp (-c_A * (Real.log (k : ℝ)) ^ 2) := by
      intro t ht
      have ht1 : t + 1 ≤ m₀ := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have ht_sq : (t + 1) ^ 2 ≤ 100 * s := by
        have h1 : (t + 1) ^ 2 ≤ 4 * k := (Nat.pow_le_pow_left ht1 2).trans hm₀
        have h2 : 4 * k ≤ 100 * s := by dsimp only [s]; omega
        exact h1.trans h2
      have h32t : 32 * (t + 1) ≤ k := by
        have h1 : (32 * (t + 1)) ^ 2 ≤ k ^ 2 := by
          have h2 : (t + 1) ^ 2 ≤ 4 * k := (Nat.pow_le_pow_left ht1 2).trans hm₀
          have h3 : 4 * 32 ^ 2 ≤ k := by omega
          calc (32 * (t + 1)) ^ 2 = 32 ^ 2 * (t + 1) ^ 2 := by ring
            _ ≤ 32 ^ 2 * (4 * k) := Nat.mul_le_mul_left _ h2
            _ = (4 * 32 ^ 2) * k := by ring
            _ ≤ k * k := Nat.mul_le_mul_right k h3
            _ = k ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      have haux : ∀ {k' : ℕ} (hk' : r + s = k'),
          l1Norm (k' + (t + 1)) (P_unnorm k' S (t + 1) (dt t)) ≤
            ((S + 1 : ℕ) : ℝ) * (2 * M_sl) * Real.sqrt (2 * (r : ℝ) + 1) + 2 * ρ ^ r := by
        intro k' hk'; subst hk'
        rw [show P_unnorm (r + s) S (t + 1) (dt t) =
            fun x => ∑ A_p ∈ Finset.range (S + 1), Q_unnorm r s A_p (S - A_p) (t + 1) (dt t) x from
          funext (P_unnorm_eq_sum_Q_unnorm r s S (t + 1) (dt t))]
        refine (l1Norm_sum_le _ _ _).trans ?_
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (S + 1)) (fun A_p => 33 * (r + s) ≤ 20 * A_p)]
        refine add_le_add ?_ ?_
        · have hgood : ∀ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 33 * (r + s) ≤ 20 * A_p),
              l1Norm ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t)) ≤
                (2 * M_sl) * Real.sqrt (2 * (r : ℝ) + 1) := by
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
            set M : ℝ := 2 * M_sl
            have hM0 : 0 ≤ M := by positivity
            have hL2 : l2NormSq ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t)) ≤
                M ^ 2 * l2NormSq ((r + s) + (t + 1)) (nuUnnorm ((r + s) + (t + 1)) r A_p) := by
              rw [parseval_zmod3, parseval_zmod3, Finset.mul_sum]
              refine Finset.sum_le_sum fun ξ _ => ?_
              rw [fourier3_Q_unnorm r s A_p (S - A_p) (t + 1) (dt t) ξ]
              by_cases h3 : 3 ∣ ξ.val
              · have hd3 : 3 ∣ (shiftFreqQ 3 (t + 1) (by omega) ξ (A_p + (S - A_p))).val :=
                  dvd_three_shiftFreqQ (by omega) (by omega) h3 (A_p + (S - A_p))
                rw [hdt_zero t ht _ hd3, mul_zero, norm_zero, zero_pow (by decide)]; positivity
              · rw [norm_mul, norm_mul, mul_pow, mul_pow]
                have hη : ¬ 3 ∣ (shiftFreqQ 3 (s + (t + 1)) (by omega) ξ A_p).val :=
                  shiftFreqQ_not_dvd_q odd_three_w261 (by omega) (by omega) h3 A_p
                have hbd1 : ‖syrSliceHatShifted (t + 1) s (S - A_p) (shiftFreqQ 3 (s + (t + 1)) (by omega) ξ A_p)‖ ≤ M_sl :=
                  hsl (t + 1) s (S - A_p) hs_ge1 ht_sq _ hη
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
                  ((2 * M_sl) * Real.sqrt (2 * (r : ℝ) + 1)) := Finset.sum_le_sum hgood
            _ = (((Finset.range (S + 1)).filter (fun A_p => 33 * (r + s) ≤ 20 * A_p)).card : ℝ) *
                  ((2 * M_sl) * Real.sqrt (2 * (r : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((S + 1 : ℕ) : ℝ) * (2 * M_sl) * Real.sqrt (2 * (r : ℝ) + 1) := by
                rw [mul_assoc ((S + 1 : ℕ) : ℝ)]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
        · have hsub : (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p) ⊆
              (Finset.range (S + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r) := by
            intro A_p hAp; simp only [Finset.mem_filter] at hAp ⊢
            refine ⟨hAp.1, ?_⟩; have : 20 * A_p < 33 * (r + s) := by omega
            dsimp only [r, s] at *; omega
          have hbad : ∀ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p),
              l1Norm ((r + s) + (t + 1)) (Q_unnorm r s A_p (S - A_p) (t + 1) (dt t)) ≤ 2 * sliceProb r A_p := by
            intro A_p _
            have h1 := l1Norm_Q_unnorm_le r s A_p (S - A_p) (t + 1) (dt t)
            have hp1 : sliceProb s (S - A_p) ≤ 1 := by
              have := sum_sliceProb_le_one s {S - A_p}; rwa [Finset.sum_singleton] at this
            have h2 : sliceProb r A_p * sliceProb s (S - A_p) ≤ sliceProb r A_p :=
              mul_le_of_le_one_right (sliceProb_nonneg_w261 r A_p) hp1
            calc _ ≤ sliceProb r A_p * sliceProb s (S - A_p) * l1Norm (t + 1) (dt t) := h1
              _ ≤ sliceProb r A_p * 2 := mul_le_mul h2 (hdt_l1 t ht) (l1Norm_nonneg _ _) (sliceProb_nonneg_w261 _ _)
              _ = 2 * sliceProb r A_p := by ring
          calc ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p), _
              ≤ ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => ¬ 33 * (r + s) ≤ 20 * A_p), (2 * sliceProb r A_p) :=
                Finset.sum_le_sum hbad
            _ ≤ ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), (2 * sliceProb r A_p) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by norm_num) (sliceProb_nonneg_w261 _ _)
            _ = 2 * ∑ A_p ∈ (Finset.range (S + 1)).filter (fun A_p => 20 * A_p ≤ 37 * r), sliceProb r A_p := (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * ρ ^ r := mul_le_mul_of_nonneg_left (htail r (S + 1)) (by norm_num)
      have hmain := haux hrs
      -- Compare `log s` with `(1/2) * log k` (using `k ≤ 24 * s` and `24^2 ≤ k`, so `k ≤ s^2`)!
      have hk_le_s2 : k ≤ s ^ 2 := by
        have h1 : k ≤ 24 * s := by dsimp only [s]; omega
        have h24 : 24 ^ 2 ≤ k := (le_max_right _ _).trans hsmall
        have h2 : k ^ 2 ≤ k * s ^ 2 := by
          calc k ^ 2 ≤ (24 * s) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 24 ^ 2 * s ^ 2 := by ring
            _ ≤ k * s ^ 2 := Nat.mul_le_mul_right _ h24
        exact Nat.le_of_mul_le_mul_left (by simpa [sq] using h2) (by omega : 0 < k)
      have hlog_s : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ Real.log (s : ℝ) := by
        have h1 : (k : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hk_le_s2
        have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) h1
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      have hM_sl_le : M_sl ≤ C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) := by
        dsimp only [M_sl]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_sl.le
        have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg hk_ge1)) hlog_s 2
        dsimp only [c_half]; nlinarith
      have hS1 : ((S + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ 4 * k)
      have hsqrt : Real.sqrt (2 * (r : ℝ) + 1) ≤ 4 * (k : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [r]; omega : r ≤ k)
        nlinarith
      have hterm1 : ((S + 1 : ℕ) : ℝ) * (2 * M_sl) * Real.sqrt (2 * (r : ℝ) + 1) ≤
          32 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) := by
        calc _ ≤ (4 * (k : ℝ)) * (2 * (C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2))) * (4 * (k : ℝ)) :=
              mul_le_mul (mul_le_mul hS1 (mul_le_mul_of_nonneg_left hM_sl_le (by norm_num))
                (by positivity) (by positivity)) hsqrt (Real.sqrt_nonneg _) (by positivity)
          _ = 32 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) := by ring
      have hkr_sq : (k : ℝ) ≤ 16 * (r : ℝ) ^ 2 := by
        have hnat : k ≤ 16 * r ^ 2 := by
          have : k ≤ 2 * r := by dsimp only [r, s]; omega
          have : 1 ≤ r := by dsimp only [r, s]; omega
          nlinarith
        exact_mod_cast hnat
      have hterm2 : 2 * ρ ^ r ≤ 2 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) * Real.exp (-c_A * (Real.log (k : ℝ)) ^ 2) := by
        have h1 := pow_le_exp_neg_log_sq_of_sq hρ0 hρ1 hc_A hk_ge1 hkr_sq
        linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
      exact hmain.trans (add_le_add hterm1 hterm2)
    have hm₀_le_2k : (m₀ : ℝ) ≤ 2 * (k : ℝ) := by
      have hnat : m₀ ≤ 2 * k := by
        have h1 : m₀ ^ 2 ≤ (2 * k) ^ 2 := by
          calc m₀ ^ 2 ≤ 4 * k := hm₀
            _ ≤ 4 * k * k := Nat.le_mul_of_pos_right _ (by omega)
            _ = (2 * k) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      exact_mod_cast hnat
    have hsum_le : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) ≤
        (2 * (k : ℝ)) * (32 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
          2 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) * Real.exp (-c_A * (Real.log (k : ℝ)) ^ 2)) := by
      calc _ ≤ ∑ _t ∈ Finset.range m₀, _ := hP_tele.trans (Finset.sum_le_sum hstep_t)
        _ = (m₀ : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hm₀_le_2k (by positivity)
    have hpart1 : 64 * C_sl * ((k : ℝ) ^ 3 * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2)) ≤
        C_step1 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      have hp := poly_mul_exp_neg_log_sq_le hc_half 3 hk_ge1
      have hexp_le : Real.exp (-(c_half / 2) * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) :=
        Real.exp_le_exp.mpr (by dsimp only [c_fin, c_A]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      calc _ ≤ 64 * C_sl * (Real.exp ((3 : ℝ) ^ 2 / (2 * c_half)) * Real.exp (-(c_half / 2) * (Real.log (k : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = C_step1 * Real.exp (-(c_half / 2) * (Real.log (k : ℝ)) ^ 2) := by dsimp only [C_step1]; ring
        _ ≤ C_step1 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hpart2 : 4 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) *
          ((k : ℝ) ^ 1 * Real.exp (-c_A * (Real.log (k : ℝ)) ^ 2)) ≤
        C_step2 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      have hp := poly_mul_exp_neg_log_sq_le hc_A 1 hk_ge1
      calc _ ≤ 4 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) *
              (Real.exp ((1 : ℝ) ^ 2 / (2 * c_A)) * Real.exp (-(c_A / 2) * (Real.log (k : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = C_step2 * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by dsimp only [C_step2, c_fin]; ring
    have hcomb : (2 * (k : ℝ)) * (32 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
          2 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) * Real.exp (-c_A * (Real.log (k : ℝ)) ^ 2)) ≤
        (C_step1 + C_step2) * Real.exp (-c_fin * (Real.log (k : ℝ)) ^ 2) := by
      have hrew : (2 * (k : ℝ)) * (32 * (k : ℝ) ^ 2 * C_sl * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2) +
            2 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) * Real.exp (-c_A * (Real.log (k : ℝ)) ^ 2)) =
          64 * C_sl * ((k : ℝ) ^ 3 * Real.exp (-c_half * (Real.log (k : ℝ)) ^ 2)) +
          4 * Real.exp (4096 * c_A ^ 2 / (-Real.log ρ)) * ((k : ℝ) ^ 1 * Real.exp (-c_A * (Real.log (k : ℝ)) ^ 2)) := by
        ring
      rw [hrew, add_mul]; exact add_le_add hpart1 hpart2
    exact (hsum_le.trans hcomb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- 4-line identity `P_unnorm k S m₀ f x - hSliceUnnorm k S (proj x) = P_unnorm k S m₀ (f - 1) x`. -/
private lemma P_unnorm_sub_hSlice_w261 (k S m₀ : ℕ) (f : ZMod (3 ^ m₀) → ℝ) (x : ZMod (3 ^ (k + m₀))) :
    P_unnorm k S m₀ f x - hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) =
      P_unnorm k S m₀ (fun y => f y - 1) x := by
  have h1 := P_unnorm_add k S m₀ (fun y => f y - 1) (fun _ => 1) x
  have hf : (fun y => f y - 1 + 1) = f := funext fun y => by ring
  rw [hf, P_unnorm_one] at h1
  linarith

/-- Single-slice `S` CRT + mixing + coarsening step (reusing public `Wave260` primitives). -/
private lemma one_epoch_single_S_le_w261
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
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
      _ ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := pow_le_rpow_two_of_le (by linarith only [hL_ge])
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
    by_contra h0; have hM0 : M_per Z' (k + m₀) = 0 := by omega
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
      have h3m : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z :=
        ((div_le_iff₀ hZ_pos).mp h3m0_div_Z).trans
          (mul_le_mul_of_nonneg_right (pow_le_rpow_two_of_le (by linarith only [hL_ge])) hZ_pos.le)
      have h2z : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z := by
        rw [← hZ_2L, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) :=
          (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith only [hL_ge]))
        linarith only [this]
      linarith only [hrem_old, h3m, h2z]
    have hDnew_le : D_new ≤ (Z' / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
      have h2z' : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
        have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
          rw [← two_rpow_log2 hZ'_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).le.trans
            (pow_le_rpow_two_of_le (by linarith only [hL_ge, hL'_lo]))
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
      _ ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * D_old) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDold_ge (by positivity)) (by positivity)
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
      dsimp only [Z']; exact_mod_cast card_word_bad_le (g₀ := g₀) hZ_pos.le hw y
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
          simp_rw [hin, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        rw [h1]
        have hcancel : (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k) * ((3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹) =
            D_new / D_old := by
          field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0), hDold_pos.ne']
        rw [← mul_assoc, hcancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by field_simp [hDold_pos.ne', hDnew_pos.ne']
      rw [hrew]
      have hP_nonneg : 0 ≤ ∑ x : ZMod (3 ^ (k + m₀)),
          P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (by
          unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl]))) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hP_nonneg
      have hmul := mul_le_mul_of_nonneg_right hratio_le (by positivity : 0 ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ k)
      calc (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k)
          ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
              ((2 : ℝ) ^ S / (3 : ℝ) ^ k) := hmul
        _ = 1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
            field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
    · have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
        have h1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
        unfold sliceProb at h1
        rwa [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
      have heq : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀), 2 * (f y / D_old) =
          ((sliceFinset k S).card : ℝ) * (2 * (3 : ℝ) ^ m₀ / D_old) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f, Finset.sum_const, nsmul_eq_mul]; ring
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
      have hP1 := P_unnorm_sub_hSlice_w261 k S m₀ f x
      dsimp only [Q]; rw [projHom_comp_w, ← hP1]; ring
    rw [show (fun x => P_unnorm k S m₀ f x - Q x) =
        fun x => P_unnorm k S m₀ (fun y => f y - 1) x +
          (hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) -
            condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k (projHom 3 (by omega : k ≤ k + m₀) x))) from
      funext hsplit_PQ]
    refine (l1Norm_add_le (k + m₀) _ _).trans ?_
    rw [l1Norm_pullback (by omega : k ≤ k + m₀)
      (fun z => hSliceUnnorm k S z - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k z))]
    exact hMix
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
            rwa [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (countBad g₀ Z' (k + m₀) x : ℝ) / D_new)]
            exact mul_le_mul_of_nonneg_left hcb (abs_nonneg _))
      _ = l1Norm (k + m₀) (fun x => P_unnorm k S m₀ f x - Q x) := by unfold l1Norm; rw [← Finset.sum_mul, mul_comm]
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
      dsimp only [Q, g_S]; rw [← mul_assoc, mul_inv_cancel₀ hsp_pos.ne', one_mul]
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
          unfold modelWeight; rw [← (Finset.mem_filter.mp hn).2.1]; unfold projHom; rw [map_natCast]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hDco_pos : 0 < D_co := by
      have hcard := Finset.card_le_card (modelDomain_subset_of_le (Z := Z') (by omega : m' ≤ k + m₀))
      rw [modelDomain_card, modelDomain_card] at hcard
      exact lt_of_lt_of_le hDnew_pos (by dsimp only [D_new, D_co]; exact_mod_cast hcard)
    rw [hQ_g x]; field_simp [hDnew_pos.ne', hDco_pos.ne']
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
    have hsp_le1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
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
        ≤ sliceProb k S * (D_co / D_new) * badProb g₀ Z' m' g_S := mul_le_mul_of_nonneg_left hsum_mono (by positivity)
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
            (if pushRes k m₀ w y = x then f y else 0) = ((2 : ℝ) ^ S)⁻¹ * (3 : ℝ) ^ m₀ := fun w _ => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hcol : ∀ y : ZMod (3 ^ m₀),
            (∑ x : ZMod (3 ^ (k + m₀)), if pushRes k m₀ w y = x then f y else 0) = f y := fun y => by
          rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        simp_rw [hcol, hsum_f]
      rw [Finset.sum_congr rfl hin, ← Finset.sum_mul, pow_add]; ring
    have hsp_le1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
    calc ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBad g₀ Z' (k + m₀) x : ℝ) / D_new)
        ≤ ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((3 : ℝ) ^ (k + m₀))⁻¹ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by
            unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl])))
          rw [div_le_iff₀ hDnew_pos]
          have h1 : (countBad g₀ Z' (k + m₀) x : ℝ) ≤ (M_per Z' (k + m₀) : ℝ) := by
            exact_mod_cast countBad_le_M_per g₀ Z' (k + m₀) x
          dsimp only [D_new]; push_cast
          rwa [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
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

/-- **Quasi-Polynomial 1-Epoch `badProb` Contraction (`badProb_one_epoch_contraction_quasipoly`):**
    Upgrades `Wave260`'s `badProb_one_epoch_contraction` from `C_step / (log2 Z)^A` to
    `C_step * exp(-c_step * (log (log2 Z))^2)`. -/
theorem badProb_one_epoch_contraction_quasipoly :
    ∃ C_step c_step : ℝ, 0 < C_step ∧ 0 < c_step ∧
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
            C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) := by
  obtain ⟨C3, c3, hC3, hc3, hT3⟩ := theorem_termB_coarsening_quasipoly_decay
  obtain ⟨C4, c4, hC4, hc4, hT4⟩ := theorem_termA_three_factor_quasipoly_decay
  obtain ⟨ρ, hρ0, hρ1, hW⟩ := sliceProb_outside_linear_window
  set c_mix : ℝ := min c3 c4
  have hc_mix : 0 < c_mix := lt_min hc3 hc4
  -- Since `k ≥ L / 3` and `L ≥ 100000`, `log k ≥ (1/2) * log L`, so `(log k)^2 ≥ (1/4) * (log L)^2`.
  set c_0 : ℝ := c_mix / 4
  have hc_0 : 0 < c_0 := by positivity
  set c_step : ℝ := c_0 / 2
  have hc_step : 0 < c_step := by positivity
  set α_rho : ℝ := (-Real.log ρ) / 3
  have hα_rho : 0 < α_rho := div_pos (by linarith [Real.log_neg hρ0 hρ1]) (by norm_num)
  set α_2 : ℝ := Real.log 2 / 20
  have hα_2 : 0 < α_2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  set C_err1 : ℝ := 2 * Real.exp (64 * c_step ^ 2 / α_rho)
  set C_err2 : ℝ := 2 * (C3 + C4) * Real.exp ((1 : ℝ) ^ 2 / (2 * c_0))
  set C_err3 : ℝ := 64 * Real.exp (64 * c_0 ^ 2 / α_2) * Real.exp ((1 : ℝ) ^ 2 / (2 * c_0))
  set C_step : ℝ := C_err1 + C_err2 + C_err3
  have hC_step_pos : 0 < C_step := by positivity
  refine ⟨C_step, c_step, hC_step_pos, hc_step, fun g₀ Z hZ_pos hL_ge m₀ hm₀ f hf0 hfavg => ?_⟩
  set L : ℝ := log2 Z
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  set k : ℕ := Nat.floor ((9 / 20 : ℝ) * L)
  have hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * L := Nat.floor_le (by positivity)
  have hk_gt : (9 / 20 : ℝ) * L - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((9 / 20 : ℝ) * L); linarith
  have hk_ge_L3 : L / 3 ≤ (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h1
  have hm₀_le_L : (m₀ : ℝ) ≤ (1 / 200 : ℝ) * L := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ L := (by exact_mod_cast hm₀ : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ)).trans (Nat.floor_le hL_pos.le)
    have hsq : L ≤ ((1 / 200 : ℝ) * L) ^ 2 := by nlinarith only [hL_ge]
    calc (m₀ : ℝ) = Real.sqrt ((m₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (((1 / 200 : ℝ) * L) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 / 200 : ℝ) * L := Real.sqrt_sq (by positivity)
  have hm₀_sq_le_4k : m₀ ^ 2 ≤ 4 * k := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ 4 * (k : ℝ) := by
      have h2 : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ) := by exact_mod_cast hm₀
      have h3 : (m₀ : ℝ) ^ 2 ≤ L := h2.trans (Nat.floor_le hL_pos.le)
      linarith
    exact_mod_cast h1
  set G_k : Finset ℕ := (Finset.range (3 * k + 1)).filter (fun S => 195 * k ≤ 100 * S ∧ 100 * S ≤ 205 * k)
  set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
  set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
  have h3m0_le : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) :=
    (three_pow_le_rpow_two m₀).trans (pow_le_rpow_two_of_le (by linarith))
  have hZ_2L : (2 : ℝ) ^ L = Z := two_rpow_log2 hZ_pos
  have h3m0_div_Z : (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(99 / 100 : ℝ) * L) := by
    rw [div_le_iff₀ hZ_pos, ← hZ_2L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact h3m0_le.trans (le_of_eq (by congr 1; ring))
  have hZ_ge_1000 : (1000 : ℝ) ≤ Z := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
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
      have : ((oddIco Z).card : ℝ) < ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) + (3 : ℝ) ^ m₀ := by exact_mod_cast hrem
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
    by_contra h0; have hM0 : M_per Z m₀ = 0 := by omega
    rw [hM0, zero_mul, Nat.cast_zero] at hMper_lo; linarith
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
      rw [log2_mul (by positivity) hZ_pos, log2_div (by positivity) (by positivity), log2_pow, log2_two_pow]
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
      have h1 := Nat.floor_le (Real.sqrt_nonneg (log2 (Z_S S)))
      have h2 : ((m'_S S : ℝ)) ^ 2 ≤ log2 (Z_S S) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans (Real.sq_sqrt hL'_pos.le).le
      exact Nat.le_floor (by exact_mod_cast h2)
    have hm'_ge_100 : 100 ≤ m'_S S := by
      have h1 : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]; exact Real.sqrt_le_sqrt (by linarith)
      exact Nat.le_floor h1
    have hm'_le_k : m'_S S ≤ k := by
      have h1 := Nat.floor_le (Real.sqrt_nonneg (log2 (Z_S S)))
      have h2 : Real.sqrt (log2 (Z_S S)) ≤ (k : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg k)]; exact Real.sqrt_le_sqrt (by nlinarith only [hL'_hi, hk_ge_L3, hL_ge])
      exact_mod_cast h1.trans h2
    have hk_le_4m'2 : k ≤ 4 * (m'_S S) ^ 2 := by
      have h1 : Real.sqrt (log2 (Z_S S)) - 1 < (m'_S S : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt (log2 (Z_S S))); linarith
      have hsq_ge : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]; exact Real.sqrt_le_sqrt (by linarith)
      have h2 : (1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S)) ≤ (m'_S S : ℝ) := by linarith
      have h3 : (1 / 4 : ℝ) * log2 (Z_S S) ≤ ((m'_S S : ℝ)) ^ 2 := by
        calc (1 / 4 : ℝ) * log2 (Z_S S) = ((1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hL'_pos.le]; ring
          _ ≤ ((m'_S S : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      exact_mod_cast (by linarith : (k : ℝ) ≤ 4 * ((m'_S S : ℝ)) ^ 2)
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
    congr 1; ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hS⟩, h3⟩⟩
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
      intro S _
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
            rw [add_mul, one_mul, mul_comm (M_per Z m₀ / 2 ^ S)]; omega
          have h2 : (M_per Z m₀ : ℝ) ≤ (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by
            have : (M_per Z m₀ : ℝ) < (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by exact_mod_cast h1
            linarith
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
        have hle_sum : ∑ y : ZMod (3 ^ m₀),
              ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1) * (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) ≤
            ∑ y : ZMod (3 ^ m₀),
              (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
                (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
            (hdiv_ge.trans (by exact_mod_cast card_word_total_ge Z hw y)) (div_nonneg (hf0 y) (Nat.cast_nonneg _))
        refine le_trans ?_ hle_sum
        rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f]; push_cast
        field_simp [hM_pos_r.ne', (by positivity : (3 : ℝ) ^ m₀ ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]; rfl
      have hsum_w := Finset.sum_le_sum hlow_w
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hsum_w
      have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
        have h1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
        unfold sliceProb at h1
        rwa [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
      have hMinv : (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (3 : ℝ) ^ m₀ / Z := by
        rw [inv_le_iff_one_le_mul₀ hM_pos_r, div_mul_eq_mul_div, le_div_iff₀ hZ_pos]
        push_cast at hMper_lo; linarith only [hMper_lo]
      have herr : ((sliceFinset k S).card : ℝ) * (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by
        calc _ ≤ (2 : ℝ) ^ S * (4 * (3 : ℝ) ^ m₀ / Z) := mul_le_mul hcard_le hMinv (by positivity) (by positivity)
          _ = 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by ring
      have hsp_eq : sliceProb k S = ((sliceFinset k S).card : ℝ) * ((2 : ℝ) ^ S)⁻¹ := by
        unfold sliceProb; rw [Finset.sum_const, nsmul_eq_mul]
      linarith only [hsum_w, herr, hsp_eq]
    have hsum_G := Finset.sum_le_sum hS_ge
    rw [Finset.sum_sub_distrib] at hsum_G
    linarith [hW k]
  -- Compare `log k` with `(1/2) * log L` using `L / 3 ≤ k` and `9 ≤ L` → `L ≤ k^2`!
  have hlog_k_ge : (1 / 2 : ℝ) * Real.log L ≤ Real.log (k : ℝ) := by
    have hL_le_k2 : L ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge_L3, hL_ge]
    have h1 := Real.log_le_log hL_pos hL_le_k2
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlog_k_sq : (1 / 4 : ℝ) * (Real.log L) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg hL_ge1)) hlog_k_ge 2
    linarith
  have hS_upper : ∀ S ∈ G_k,
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_bad g₀ n then modelWeight Z m₀ f n else 0) ≤
      sliceProb k S *
        (if h : m'_S S ≤ k then
          badProb g₀ (Z_S S) (m'_S S) (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
        else 0) +
      ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) + 28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
    intro S hS
    obtain ⟨hL'_lo, _, _, hm'_le_k, hm'_1, hk_4m'2, hSk, hkS, h2S3m0, h3km0⟩ := hG_params S hS
    rw [dite_eq_left hm'_le_k]
    have hMix : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) +
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k x)) ≤
        (C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) := by
      have h3 := hT3 k (m'_S S) S hm'_le_k hm'_1 hk_4m'2 hSk
      have h4 := hT4 k m₀ S hk1 hm₀_sq_le_4k hSk f hf0 hfavg
      have he3 : Real.exp (-c3 * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_0 * (Real.log L) ^ 2) :=
        Real.exp_le_exp.mpr (by
          have : c_mix ≤ c3 := min_le_left c3 c4
          dsimp only [c_0]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      have he4 : Real.exp (-c4 * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_0 * (Real.log L) ^ 2) :=
        Real.exp_le_exp.mpr (by
          have : c_mix ≤ c4 := min_le_right c3 c4
          dsimp only [c_0]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      have h3' := h3.trans (mul_le_mul_of_nonneg_left he3 hC3.le)
      have h4' := h4.trans (mul_le_mul_of_nonneg_left he4 hC4.le)
      linarith
    exact one_epoch_single_S_le_w261 hZ_pos hL_ge hk1 hkS hm'_le_k h3m0_div_Z h2S3m0 hL'_lo h3km0 hf0 hfavg hMper_lo hMix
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
      _ ≤ (2 * L) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := mul_le_mul_of_nonneg_right hGk_card (by positivity)
      _ = 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by ring
  -- Bound all 3 error terms by `(C_err1 + C_err2 + C_err3) * exp(-c_step * (log L)^2)`!
  have herr1 : 2 * ρ ^ k ≤ C_err1 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have hpow : ρ ^ k ≤ Real.exp (-α_rho * L) := by
      have h1 : ρ ^ k = Real.exp ((k : ℝ) * Real.log ρ) := by rw [Real.exp_nat_mul, Real.exp_log hρ0]
      rw [h1]
      refine Real.exp_le_exp.mpr ?_
      have hlr : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
      dsimp only [α_rho]; nlinarith
    have h2 := exp_neg_lin_le_exp_neg_log_sq hα_rho hc_step hL_ge1
    dsimp only [C_err1]
    calc 2 * ρ ^ k ≤ 2 * Real.exp (-α_rho * L) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 2 * (Real.exp (64 * c_step ^ 2 / α_rho) * Real.exp (-c_step * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  have herr2 : (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2)) ≤
      C_err2 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have hp := poly_mul_exp_neg_log_sq_le hc_0 1 hL_ge1
    dsimp only [C_err2, c_step]
    calc (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2))
        ≤ (2 * L) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_right hGk_card (by positivity)
      _ = 2 * (C3 + C4) * (L ^ 1 * Real.exp (-c_0 * (Real.log L) ^ 2)) := by ring
      _ ≤ 2 * (C3 + C4) * (Real.exp ((1 : ℝ) ^ 2 / (2 * c_0)) * Real.exp (-(c_0 / 2) * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have herr3 : (G_k.card : ℝ) * (28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤
      C_err3 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have h2eq : (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) = Real.exp (-α_2 * L) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [α_2]; ring
    have h1 := exp_neg_lin_le_exp_neg_log_sq hα_2 hc_0 hL_ge1
    have hp := poly_mul_exp_neg_log_sq_le hc_0 1 hL_ge1
    dsimp only [C_err3, c_step]
    calc (G_k.card : ℝ) * (28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)
        ≤ (2 * L) * (28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) :=
          add_le_add (mul_le_mul_of_nonneg_right hGk_card (by positivity)) le_rfl
      _ = 64 * L * Real.exp (-α_2 * L) := by rw [h2eq]; ring
      _ ≤ 64 * L * (Real.exp (64 * c_0 ^ 2 / α_2) * Real.exp (-c_0 * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 64 * Real.exp (64 * c_0 ^ 2 / α_2) * (L ^ 1 * Real.exp (-c_0 * (Real.log L) ^ 2)) := by ring
      _ ≤ 64 * Real.exp (64 * c_0 ^ 2 / α_2) *
            (Real.exp ((1 : ℝ) ^ 2 / (2 * c_0)) * Real.exp (-(c_0 / 2) * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hsum_err :
      (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) + 28 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) +
      (2 * ρ ^ k + ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z)) ≤
      C_step * Real.exp (-c_step * (Real.log L) ^ 2) := by
    dsimp only [C_step]; rw [mul_add, add_mul, add_mul]
    linarith only [herr1, herr2, herr3, htail_sum]
  linarith only [hpart_bad, hnotG_le, hsum_G_upper, hsum_err]

/-- **Quasi-Polynomial Bucket-Index Induction (`badProb_bucket_induction_quasipoly`):**
    Uses `(log (log2 Z))^2 ≥ (log L₀)^2 + 2 * log(20/17) * r` at bucket `r + 1` to collapse
    the bucket sum to a convergent geometric series `∑_{j < r} q^j ≤ (1 - q)⁻¹`! -/
theorem badProb_bucket_induction_quasipoly :
    ∃ C_step c_step q : ℝ, 0 < C_step ∧ 0 < c_step ∧ 0 < q ∧ q < 1 ∧
      ∀ (g₀ : ℕ), 2 ≤ g₀ → (100000 : ℝ) ≤ log2 ((g₀ : ℝ) / 2) →
        ∀ (r : ℕ) (Z : ℝ), bucketIdx g₀ Z ≤ r →
          ∀ (m₀ : ℕ), m₀ ^ 2 ≤ Nat.floor (log2 Z) →
          ∀ (f : ZMod (3 ^ m₀) → ℝ), (∀ y, 0 ≤ f y) →
            ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
            badProb g₀ Z m₀ f ≤
              (C_step * Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2)) *
                ∑ j ∈ Finset.range r, q ^ j := by
  obtain ⟨C_step, c_step, hC_step, hc_step, h1ep⟩ := badProb_one_epoch_contraction_quasipoly
  set b : ℝ := Real.log (20 / 17 : ℝ)
  have hb_pos : 0 < b := Real.log_pos (by norm_num)
  set q : ℝ := Real.exp (-2 * c_step * b)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨C_step, c_step, q, hC_step, hc_step, hq0, hq1, fun g₀ hg₀_ge2 hL0_ge r => ?_⟩
  set L0 : ℝ := log2 ((g₀ : ℝ) / 2)
  have hg₀_pos : 0 < (g₀ : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_ge2
    linarith
  have hL0_pos : 0 < L0 := by linarith
  have hlogL0_ge1 : (1 : ℝ) ≤ Real.log L0 := by
    have he : Real.exp 1 ≤ L0 := (Real.exp_one_lt_d9.le).trans (by linarith)
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  induction r with
  | zero =>
    intro Z hZ0 m₀ _ f _ _
    have hle : Z ≤ (g₀ : ℝ) / 2 := by
      by_contra hgt; unfold bucketIdx at hZ0; rw [ite_eq_right hgt] at hZ0; omega
    rw [badProb_eq_zero_of_le_half hle, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ r ih =>
    intro Z hZr m₀ hm₀ f hf0 hfavg
    by_cases hle_r : bucketIdx g₀ Z ≤ r
    · calc badProb g₀ Z m₀ f
          ≤ (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range r, q ^ j :=
            ih Z hle_r m₀ hm₀ f hf0 hfavg
        _ ≤ (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range (r + 1), q ^ j := by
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
      have hfl_eq : Nat.floor (Real.log (log2 Z / L0) / b) = r := by
        unfold bucketIdx at hEq; rw [ite_eq_right (not_le.mpr hZ_gt)] at hEq
        dsimp only [L0, b]; omega
      have hr_le_log : (r : ℝ) ≤ Real.log (log2 Z / L0) / b := by
        rw [← hfl_eq]
        exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hLZ_gt.le)) hb_pos.le)
      have hlogLZ_ge : Real.log L0 + (r : ℝ) * b ≤ Real.log (log2 Z) := by
        have h1 : (r : ℝ) * b ≤ Real.log (log2 Z / L0) := (le_div_iff₀ hb_pos).mp hr_le_log
        rw [Real.log_div hLZ_pos.ne' hL0_pos.ne'] at h1
        linarith
      have hlogLZ_sq : (Real.log L0) ^ 2 + 2 * (r : ℝ) * b ≤ (Real.log (log2 Z)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlogLZ_ge 2
        have hcross : 2 * (r : ℝ) * b ≤ 2 * Real.log L0 * ((r : ℝ) * b) := by
          have : 0 ≤ (r : ℝ) * b := by positivity
          nlinarith
        nlinarith [sq_nonneg ((r : ℝ) * b)]
      have hstep_bd : C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) ≤
          (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r := by
        have hqr : q ^ r = Real.exp ((r : ℝ) * (-2 * c_step * b)) := by
          dsimp only [q]; rw [← Real.exp_nat_mul]
        rw [mul_assoc, hqr, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_step.le
        nlinarith
      obtain ⟨hGp, h1ep_ineq⟩ := h1ep g₀ Z hZ_pos hLZ_ge_min m₀ hm₀ f hf0 hfavg
      set k : ℕ := Nat.floor ((9 / 20 : ℝ) * log2 Z)
      set G_k : Finset ℕ := (Finset.range (3 * k + 1)).filter (fun S => 195 * k ≤ 100 * S ∧ 100 * S ≤ 205 * k)
      set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
      set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
      have hk1 : 1 ≤ k := Nat.le_floor (by linarith : (1 : ℝ) ≤ (9 / 20 : ℝ) * log2 Z)
      have hS_ih : ∀ S ∈ G_k,
          sliceProb k S *
            (if h : m'_S S ≤ k then
              badProb g₀ (Z_S S) (m'_S S) (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
            else 0) ≤
          sliceProb k S * ((C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range r, q ^ j) := by
        intro S hS
        obtain ⟨_hL'_lo, hL'_hi, hm'_sq, hm'_le_k⟩ := hGp S hS
        rw [dite_eq_left hm'_le_k]
        refine mul_le_mul_of_nonneg_left ?_ (sliceProb_nonneg_w261 k S)
        have hS_ge_k : k ≤ S := by simp only [G_k, Finset.mem_filter] at hS; omega
        have hsp_pos : 0 < sliceProb k S := sliceProb_pos_of_le hk1 hS_ge_k
        have hg_nn : ∀ z, 0 ≤ (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z := fun z =>
          mul_nonneg (inv_nonneg.mpr hsp_pos.le) (condExp3_nonneg hm'_le_k (hSliceUnnorm_nonneg k S) z)
        have hg_avg : ((3 : ℝ) ^ m'_S S)⁻¹ *
            ∑ z : ZMod (3 ^ m'_S S), (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z = 1 := by
          rw [← Finset.mul_sum, mul_left_comm, avg_condExp3 hm'_le_k (hSliceUnnorm k S), avg_hSliceUnnorm]
          exact inv_mul_cancel₀ hsp_pos.ne'
        have hbuck' : bucketIdx g₀ (Z_S S) ≤ r := by
          unfold bucketIdx
          split_ifs with hle'
          · exact Nat.zero_le r
          · push Not at hle'
            have hL'_gt : L0 < log2 (Z_S S) := by
              unfold L0 log2
              exact div_lt_div_of_pos_right (Real.log_lt_log hg₀_pos hle') (Real.log_pos (by norm_num))
            have hL'_pos : 0 < log2 (Z_S S) := by linarith
            have hlog_dec : Real.log (log2 (Z_S S) / L0) / b + 1 ≤ Real.log (log2 Z / L0) / b := by
              have h1 : log2 (Z_S S) / L0 ≤ (17 / 20 : ℝ) * (log2 Z / L0) := by
                have := div_le_div_of_nonneg_right hL'_hi hL0_pos.le
                linarith [show (85 / 100 : ℝ) * log2 Z / L0 = (17 / 20 : ℝ) * (log2 Z / L0) by ring]
              have h2 := Real.log_le_log (div_pos hL'_pos hL0_pos) h1
              rw [Real.log_mul (by norm_num) (div_pos hLZ_pos hL0_pos).ne'] at h2
              have hinv : Real.log (17 / 20 : ℝ) = -b := by dsimp only [b]; rw [← Real.log_inv]; norm_num
              rw [hinv] at h2
              have h3 : Real.log (log2 (Z_S S) / L0) / b ≤ (Real.log (log2 Z / L0) - b) / b :=
                div_le_div_of_nonneg_right (by linarith) hb_pos.le
              rw [sub_div, div_self hb_pos.ne'] at h3; linarith
            have hlt_r1 : Real.log (log2 (Z_S S) / L0) / b + 1 < (r : ℝ) + 1 := by
              have hfl_lt := Nat.lt_floor_add_one (Real.log (log2 Z / L0) / b)
              rw [hfl_eq] at hfl_lt; linarith
            have hfl_lt_r : Nat.floor (Real.log (log2 (Z_S S) / L0) / b) < r := by
              have : (Nat.floor (Real.log (log2 (Z_S S) / L0) / b) : ℝ) < (r : ℝ) := by
                have hle_f := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hL'_gt.le)) hb_pos.le)
                linarith
              exact_mod_cast this
            dsimp only [L0, b] at hfl_lt_r; omega
        exact ih (Z_S S) hbuck' (m'_S S) hm'_sq _ hg_nn hg_avg
      calc badProb g₀ Z m₀ f
          ≤ (∑ S ∈ G_k, sliceProb k S *
              (if h : m'_S S ≤ k then
                badProb g₀ (Z_S S) (m'_S S) (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
              else 0)) + C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) := h1ep_ineq
        _ ≤ (∑ S ∈ G_k, sliceProb k S * ((C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range r, q ^ j)) +
              (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r :=
            add_le_add (Finset.sum_le_sum hS_ih) hstep_bd
        _ = (∑ S ∈ G_k, sliceProb k S) * ((C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range r, q ^ j) +
              (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r := by rw [← Finset.sum_mul]
        _ ≤ 1 * ((C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range r, q ^ j) +
              (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r :=
            add_le_add (mul_le_mul_of_nonneg_right (sum_sliceProb_le_one k G_k) (by positivity)) le_rfl
        _ = (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range (r + 1), q ^ j := by
            rw [one_mul, Finset.sum_range_succ, mul_add]

/-- **Pillar 1, Theorem 1 (`theorem_unconditional_tao_dyadic_quasipoly_bound`):**
    100% UNCONDITIONAL quasi-polynomial natural-density rate `C * exp(-c * (log (log g₀))^2)`
    on dyadic odd intervals `[X, 2X) ∩ 𝕆` directly on frozen `Collatz.Statement` (`Collatz.iter`),
    strictly strengthening `O_A((log g₀)^{-A})` for ALL `A` simultaneously! -/
theorem theorem_unconditional_tao_dyadic_quasipoly_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ g₀ : ℕ, 3 ≤ g₀ → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) /
        (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤
      C * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
  obtain ⟨C_step, c_step, q, hC_step, hc_step, hq0, hq1, hbuck⟩ := badProb_bucket_induction_quasipoly
  set c : ℝ := c_step / 4
  have hc_pos : 0 < c := by positivity
  set M_sm : ℝ := Real.log ((100002 : ℝ) * Real.log 2)
  set C_small : ℝ := Real.exp (c * M_sm ^ 2)
  set C_big : ℝ := C_step / (1 - q)
  set C : ℝ := max C_small C_big
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C, c, hC_pos, hc_pos, fun g₀ hg₀ X hX => ?_⟩
  have hg₀_ge2 : 2 ≤ g₀ := by omega
  have hlog3_gt1 : (1 : ℝ) < Real.log (3 : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hlogg_gt1 : (1 : ℝ) < Real.log (g₀ : ℝ) :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hg₀))
  have hloglog_nn : 0 ≤ Real.log (Real.log (g₀ : ℝ)) := Real.log_nonneg hlogg_gt1.le
  by_cases hg_small : log2 ((g₀ : ℝ) / 2) < (100000 : ℝ)
  · have hlhs_le1 : (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) /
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
    have hll_le : Real.log (Real.log (g₀ : ℝ)) ≤ M_sm :=
      Real.log_le_log (by linarith) hlog_le
    have hsq_le : (Real.log (Real.log (g₀ : ℝ))) ^ 2 ≤ M_sm ^ 2 :=
      pow_le_pow_left₀ hloglog_nn hll_le 2
    have h1_le : 1 ≤ C * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
      calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
        _ ≤ Real.exp (c * M_sm ^ 2 + -c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = C_small * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by rw [Real.exp_add]
        _ ≤ C * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact hlhs_le1.trans h1_le
  · push Not at hg_small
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
    have hfavg : ((3 : ℝ) ^ 0)⁻¹ * ∑ y : ZMod (3 ^ 0), (1 : ℝ) = 1 := by simp [Finset.sum_const]
    have h1 := hbuck g₀ hg₀_ge2 hg_small (bucketIdx g₀ (X : ℝ)) (X : ℝ) le_rfl 0 (Nat.zero_le _) (fun _ => 1) hf0 hfavg
    have hgeom : ∑ j ∈ Finset.range (bucketIdx g₀ (X : ℝ)), q ^ j ≤ (1 - q)⁻¹ := by
      rw [geom_sum_eq hq1.ne]
      have hdiv : (q ^ bucketIdx g₀ (X : ℝ) - 1) / (q - 1) = (1 - q ^ bucketIdx g₀ (X : ℝ)) / (1 - q) := by
        field_simp [show (q - 1 : ℝ) ≠ 0 by linarith, show (1 - q : ℝ) ≠ 0 by linarith]; ring
      rw [hdiv, div_eq_mul_inv]
      have h0 : 0 ≤ q ^ bucketIdx g₀ (X : ℝ) := by positivity
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith)
    -- Compare `log (log2 (g₀/2))` with `(1/2) * log (log g₀)`:
    have hL0_ge : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ log2 ((g₀ : ℝ) / 2) := by
      have hg_pos : (0 : ℝ) < (g₀ : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_ge2
        linarith
      have hg_ge4 : (4 : ℝ) ≤ (g₀ : ℝ) := by
        have h2 : (2 : ℝ) ≤ (g₀ : ℝ) / 2 := by
          rw [← two_rpow_log2 hg_pos]
          exact (by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith))
        linarith
      have hsq : Real.sqrt (g₀ : ℝ) ≤ (g₀ : ℝ) / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hlog_half : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := by
        have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsq
        rw [Real.log_sqrt (by linarith)] at h; linarith
      have hl2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      unfold log2
      calc (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := hlog_half
        _ = Real.log ((g₀ : ℝ) / 2) / 1 := (div_one _).symm
        _ ≤ Real.log ((g₀ : ℝ) / 2) / Real.log 2 := div_le_div_of_nonneg_left (by linarith) hl2_pos hl2_lt1.le
    have hlogg_ge4 : (4 : ℝ) ≤ Real.log (g₀ : ℝ) := by
      have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (100000 : ℝ) * Real.log 2 ≤ Real.log ((g₀ : ℝ) / 2) := by
        unfold log2 at hg_small; exact (le_div_iff₀ hl2_pos).mp hg_small
      rw [Real.log_div (by exact_mod_cast (by omega : g₀ ≠ 0) : (g₀ : ℝ) ≠ 0) (by norm_num)] at h1
      have h2 := Real.log_two_gt_d9
      linarith
    have hlogL0_ge_half : (1 / 2 : ℝ) * Real.log (Real.log (g₀ : ℝ)) ≤ Real.log (log2 ((g₀ : ℝ) / 2)) := by
      have h1 : Real.sqrt (Real.log (g₀ : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (g₀ : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (h1.trans hL0_ge)
      rw [Real.log_sqrt (by linarith)] at h2; linarith
    have hexp_le : Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2) ≤
        Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq := pow_le_pow_left₀ (by positivity) hlogL0_ge_half 2
      dsimp only [c]; nlinarith
    calc badProb g₀ (X : ℝ) 0 (fun _ => 1)
        ≤ (C_step * Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2)) *
            ∑ j ∈ Finset.range (bucketIdx g₀ (X : ℝ)), q ^ j := h1
      _ ≤ (C_step * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2)) * (1 - q)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_step.le) hgeom
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = C_big * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by dsimp only [C_big]; ring
      _ ≤ C * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma collatz_iter_two_pow_mul_w261 (e m : ℕ) : Collatz.iter e (2 ^ e * m) = m := by
  induction e with
  | zero => simp [Collatz.iter]
  | succ e ih =>
    rw [pow_succ, mul_right_comm, Collatz.iter, Collatz.step]
    have hev : (2 ^ e * m * 2) % 2 = 0 := by omega
    rw [ite_eq_left hev]
    simpa [Nat.mul_div_cancel _ (by decide : 0 < 2)] using ih

private lemma dyadic_to_prefix_w261 (P : ℕ → Prop) [DecidablePred P] {δ : ℝ} (_hδ : 0 ≤ δ) :
    ∀ Z : ℕ,
      (∀ W : ℕ, 1 ≤ W → W ≤ Z → (((Finset.Ico W (2 * W)).filter P).card : ℝ) ≤ δ * (W : ℝ)) →
      (((Finset.Icc 1 Z).filter P).card : ℝ) ≤ 2 * δ * (Z : ℝ) := by
  intro Z; induction Z using Nat.strong_induction_on with
  | ind Z ih =>
    intro hdy
    by_cases hZ0 : Z = 0
    · subst hZ0; simp
    · set W : ℕ := Z / 2 + 1
      have hW_ge1 : 1 ≤ W := by omega
      have hW_leZ : W ≤ Z := by omega
      have hW_ltZ : Z / 2 < Z := by omega
      have h2W : Z < 2 * W := by omega
      have hsub : (Finset.Icc 1 Z).filter P ⊆ (Finset.Icc 1 (Z / 2)).filter P ∪ (Finset.Ico W (2 * W)).filter P := by
        intro n hn; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hn ⊢
        rcases le_or_gt n (Z / 2) with hle | hgt
        · exact Or.inl ⟨⟨hn.1.1, hle⟩, hn.2⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
      have hcard : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤
          (((Finset.Icc 1 (Z / 2)).filter P).card : ℝ) + (((Finset.Ico W (2 * W)).filter P).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hih := ih (Z / 2) hW_ltZ (fun w hw1 hw2 => hdy w hw1 (hw2.trans (Nat.div_le_self Z 2)))
      have htop := hdy W hW_ge1 hW_leZ
      have h2sum : 2 * ((Z / 2 : ℕ) : ℝ) + (W : ℝ) ≤ 2 * (Z : ℝ) := by
        have hnat : 2 * (Z / 2) + W ≤ 2 * Z := by dsimp only [W]; omega
        exact_mod_cast hnat
      calc (((Finset.Icc 1 Z).filter P).card : ℝ)
          ≤ 2 * δ * ((Z / 2 : ℕ) : ℝ) + δ * (W : ℝ) := hcard.trans (add_le_add hih htop)
        _ = δ * (2 * ((Z / 2 : ℕ) : ℝ) + (W : ℝ)) := by ring
        _ ≤ δ * (2 * (Z : ℝ)) := mul_le_mul_of_nonneg_left h2sum _hδ
        _ = 2 * δ * (Z : ℝ) := by ring

private lemma odd_prefix_to_all_w261 (g₀ : ℕ) {η : ℝ} (hη : 0 ≤ η) {X : ℕ}
    (hodd : ∀ Z : ℕ, 1 ≤ Z → Z ≤ X →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t m)).card : ℝ) ≤ η * (Z : ℝ)) :
    (((Finset.Icc 1 X).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) ≤ 2 * η * (X : ℝ) := by
  let B : ℕ → Prop := fun n => ∀ t : ℕ, g₀ < Collatz.iter t n
  let fib : ℕ → Finset ℕ := fun e =>
    ((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m)).image (fun m => 2 ^ e * m)
  have hcov : (Finset.Icc 1 X).filter B ⊆ (Finset.range (Nat.log 2 X + 1)).biUnion fib := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hBn⟩ := hn
    set e : ℕ := n.factorization 2
    have hne : n ≠ 0 := by omega
    have hdvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm; omega
    have hm_odd : m % 2 = 1 := by
      have hnot2 : ¬ 2 ∣ m := by
        intro h2m
        have h2e1 : 2 ^ (e + 1) ∣ n := by
          obtain ⟨q, hq⟩ := h2m; refine ⟨q, ?_⟩; rw [hm, hq, pow_succ]; ring
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2e1
        omega
      omega
    have he_lt : e < Nat.log 2 X + 1 := by
      have hleX : 2 ^ e ≤ X := by
        have : 2 ^ e ≤ n := by rw [hm]; exact Nat.le_mul_of_pos_right _ (by omega)
        exact this.trans hnX
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hleX)
    have hm_le : m ≤ X / 2 ^ e := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm, ← hm]; exact hnX)
    have hBm : B m := fun t => by
      have h1 := hBn (e + t)
      rwa [collatz_iter_add_w260, hm, collatz_iter_two_pow_mul_w261] at h1
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr he_lt, Finset.mem_image.mpr ?_⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_odd, hBm⟩, hm.symm⟩
  have hcard_le : (((Finset.Icc 1 X).filter B).card : ℝ) ≤ ∑ e ∈ Finset.range (Nat.log 2 X + 1), ((fib e).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hfib_le : ∀ e ∈ Finset.range (Nat.log 2 X + 1), ((fib e).card : ℝ) ≤ η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e := by
    intro e _
    have h1 : (fib e).card ≤ ((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m)).card := Finset.card_image_le
    by_cases hZ0 : X / 2 ^ e = 0
    · have hemp : (Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m) = ∅ := by rw [hZ0]; simp
      have hcard0 : (fib e).card = 0 := Nat.eq_zero_of_le_zero (by rwa [hemp, Finset.card_empty] at h1)
      rw [hcard0]; simp; positivity
    · have hZ1 : 1 ≤ X / 2 ^ e := Nat.pos_of_ne_zero hZ0
      have h2 := hodd (X / 2 ^ e) hZ1 (Nat.div_le_self X (2 ^ e))
      have hdiv : ((X / 2 ^ e : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ e)
      have h1r : ((fib e).card : ℝ) ≤
          (((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ B m)).card : ℝ) := by exact_mod_cast h1
      calc ((fib e).card : ℝ) ≤ η * ((X / 2 ^ e : ℕ) : ℝ) := h1r.trans h2
        _ ≤ η * ((X : ℝ) / ((2 ^ e : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hdiv hη
        _ = η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e := by push_cast; rw [inv_pow, div_eq_mul_inv]; ring
  have hgeom : ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e ≤ 2 := by
    calc ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e
        ≤ ∑' e : ℕ, (2 : ℝ)⁻¹ ^ e :=
          Summable.sum_le_tsum _ (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc (((Finset.Icc 1 X).filter B).card : ℝ)
      ≤ ∑ e ∈ Finset.range (Nat.log 2 X + 1), (η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e) :=
        hcard_le.trans (Finset.sum_le_sum hfib_le)
    _ = η * (X : ℝ) * ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e := (Finset.mul_sum _ _ _).symm
    _ ≤ η * (X : ℝ) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * η * (X : ℝ) := by ring

/-- **Pillar 1, Theorem 2 (`corollary_unconditional_tao_prefix_quasipoly_bound`):**
    Exact prefix lift on `Finset.Icc 1 N` directly on frozen `Collatz.Statement` (`Collatz.iter`):
    `#{n ∈ [1, N] : ∀ t, g₀ < Collatz.iter t n} / N ≤ C * exp(-c * (log (log g₀))^2)`! -/
theorem corollary_unconditional_tao_prefix_quasipoly_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ g₀ : ℕ, 3 ≤ g₀ → ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ) / (N : ℝ) ≤
      C * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
  obtain ⟨C₀, c, hC₀, hc, hdy0⟩ := theorem_unconditional_tao_dyadic_quasipoly_bound
  refine ⟨4 * C₀, c, by positivity, hc, fun g₀ hg₀ N hN => ?_⟩
  set δ : ℝ := C₀ * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2)
  have hδ : 0 ≤ δ := by positivity
  have hodd_prefix : ∀ Z : ℕ, 1 ≤ Z → Z ≤ N →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t m)).card : ℝ) ≤
        (2 * δ) * (Z : ℝ) := by
    intro Z _ _
    refine dyadic_to_prefix_w261 (fun m => m % 2 = 1 ∧ ∀ t : ℕ, g₀ < Collatz.iter t m) hδ Z fun W hW1 _ => ?_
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
      exact ((div_le_iff₀ hpos).mp hbd).trans (mul_le_mul_of_nonneg_left hcard_odd_le hδ)
  have hall := odd_prefix_to_all_w261 g₀ (by positivity : 0 ≤ 2 * δ) hodd_prefix
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hNpos]
  calc (((Finset.Icc 1 N).filter (fun n => ∀ t : ℕ, g₀ < Collatz.iter t n)).card : ℝ)
      ≤ 2 * (2 * δ) * (N : ℝ) := hall
    _ = 4 * C₀ * Real.exp (-c * (Real.log (Real.log (g₀ : ℝ))) ^ 2) * (N : ℝ) := by dsimp only [δ]; ring

end Pillar1QuasiPolyNaturalDensity

/-! ============================================================================================
## SECTION 2 (PILLAR 2): Exact Crossing-Step Dyadic Identity &
## Global `B_inj^{strict} = 0` Conservation Law
============================================================================================ -/

section Pillar2CrossingStepAndBinj

/-- Finite set of all `τ`-step positive-integer valuation words `v : Fin τ → ℕ+` with
    total sum `wordTotalSum v ≤ r`. -/
noncomputable def prefixWords (τ r : ℕ) : Finset (Fin τ → ℕ+) :=
  let digits : Finset ℕ+ := (Finset.range r).image (fun n : ℕ => (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
  (Fintype.piFinset (fun _ : Fin τ => digits)).filter (fun v => wordTotalSum v ≤ r)

private lemma mem_prefixWords_iff {τ r : ℕ} {v : Fin τ → ℕ+} :
    v ∈ prefixWords τ r ↔ wordTotalSum v ≤ r := by
  unfold prefixWords
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hle
    refine ⟨fun i => Finset.mem_image.mpr ?_, hle⟩
    have hi_le : (v i : ℕ) ≤ wordTotalSum v := by
      unfold wordTotalSum
      exact Finset.single_le_sum (f := fun j : Fin τ => (v j : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hi_pos : 1 ≤ (v i : ℕ) := (v i).2
    refine ⟨(v i : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
    apply Subtype.ext; change (v i : ℕ) - 1 + 1 = (v i : ℕ); omega

/-- Exact prefix-phase crossing coefficient `crossCoeff m r τ` at crossing step `τ`. -/
noncomputable def crossCoeff (m r τ : ℕ) : ℂ :=
  ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) *
    ∑ v ∈ prefixWords τ r,
      eQ 3 m ((wordNum 3 v : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ (r - wordTotalSum v))

/-- Exact non-crossing remainder term `noCrossTerm m r` (words with `S_m(u) ≤ r`). -/
noncomputable def noCrossTerm (m r : ℕ) : ℂ :=
  ∑ u ∈ prefixWords m r,
    ((((2 : ℝ) ^ wordTotalSum u)⁻¹ : ℝ) : ℂ) *
      eQ 3 m ((wordNum 3 u : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ (r - wordTotalSum u))

private lemma syrHatBiased_zero_w261 (ξ : ZMod (3 ^ 0)) :
    syrHatBiased 3 (1 / 2) 0 ξ = 1 := by
  rw [syrHatBiased_eq_tsum half_pos_w261 half_lt_one_w261]
  have huniq : ∀ u : Fin 0 → ℕ+, u = Fin.elim0 := fun u => funext fun i => Fin.elim0 i
  rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ+) (fun u hu => absurd (huniq u) hu)]
  have hw : wBiased (1 / 2) (Fin.elim0 : Fin 0 → ℕ+) = 1 := by
    unfold wBiased wordTotalSum; simp
  have h0 : ξ * wordResidue 3 (3 ^ 0) (Fin.elim0 : Fin 0 → ℕ+) = 0 := by
    apply ZMod.val_injective; have hlt := ZMod.val_lt (ξ * wordResidue 3 (3 ^ 0) (Fin.elim0 : Fin 0 → ℕ+))
    simp at hlt ⊢; omega
  rw [hw, Complex.ofReal_one, one_mul, h0]
  unfold eQ; simp [eReal_zero]

private lemma syrHatBiased_dyadic_step (m r : ℕ) :
    syrHatBiased 3 (1 / 2) (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ r) =
      ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * syrHatBiased 3 (1 / 2) (m + 1) 1 +
      ∑ a ∈ Finset.range r,
        ((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) *
          eQ 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1))) *
          syrHatBiased 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ (r - (a + 1))) := by
  have hsucc := syrHatBiased_succ odd_three_w261 half_pos_w261 half_lt_one_w261 m ((2 : ZMod (3 ^ (m + 1))) ^ r)
  have hsucc1 := syrHatBiased_succ odd_three_w261 half_pos_w261 half_lt_one_w261 m (1 : ZMod (3 ^ (m + 1)))
  have hsumm : ∀ ξ : ZMod (3 ^ (m + 1)),
      Summable (fun a : ℕ => (geomBiased (1 / 2) a : ℂ) *
        eQ 3 (m + 1) (shiftFreqQ 3 (m + 1) le_rfl ξ (a + 1)) *
        syrHatBiased 3 (1 / 2) m (shiftFreqQ 3 m (Nat.le_succ m) ξ (a + 1))) := fun ξ =>
    Summable.of_norm_bounded (g := geomBiased (1 / 2)) (summable_geomBiased half_pos_w261 half_lt_one_w261) fun a => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomBiased_nonneg half_pos_w261 half_lt_one_w261 a),
          norm_eQ, mul_one]
      exact mul_le_of_le_one_right (geomBiased_nonneg half_pos_w261 half_lt_one_w261 a)
        (norm_syrHatBiased_le_one half_pos_w261 half_lt_one_w261 m _)
  have hsp := (hsumm ((2 : ZMod (3 ^ (m + 1))) ^ r)).sum_add_tsum_nat_add r
  rw [hsucc, ← hsp, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Tail `a = b + r`: factors out `2^{-r} * syrHatBiased 3 (1/2) (m + 1) 1`!
    rw [hsucc1, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    have hgeom_r : geomBiased (1 / 2) (b + r) = ((2 : ℝ) ^ r)⁻¹ * geomBiased (1 / 2) b := by
      unfold geomBiased; rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, pow_add, ← inv_pow (2 : ℝ) r]; ring
    have hgeom : (geomBiased (1 / 2) (b + r) : ℂ) = ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * (geomBiased (1 / 2) b : ℂ) := by
      exact_mod_cast hgeom_r
    have hsh1 : shiftFreqQ 3 (m + 1) le_rfl ((2 : ZMod (3 ^ (m + 1))) ^ r) (b + r + 1) =
        shiftFreqQ 3 (m + 1) le_rfl (1 : ZMod (3 ^ (m + 1))) (b + 1) := by
      unfold shiftFreqQ; rw [projHom_rfl, projHom_rfl, one_mul]
      have hpow : invTwo (3 ^ (m + 1)) ^ (b + r + 1) = invTwo (3 ^ (m + 1)) ^ r * invTwo (3 ^ (m + 1)) ^ (b + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc, pow_two_mul_pow_invTwo_qpow odd_three_w261 (m + 1) r, one_mul]
    have hsh2 : shiftFreqQ 3 m (Nat.le_succ m) ((2 : ZMod (3 ^ (m + 1))) ^ r) (b + r + 1) =
        shiftFreqQ 3 m (Nat.le_succ m) (1 : ZMod (3 ^ (m + 1))) (b + 1) := by
      unfold shiftFreqQ; rw [map_pow, map_ofNat, map_one, one_mul]
      have hpow : invTwo (3 ^ m) ^ (b + r + 1) = invTwo (3 ^ m) ^ r * invTwo (3 ^ m) ^ (b + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc, pow_two_mul_pow_invTwo_qpow odd_three_w261 m r, one_mul]
    rw [hgeom, hsh1, hsh2]; ring
  · -- Head `a < r`: shifts `2^r` down to `2^(r - (a + 1))`!
    refine Finset.sum_congr rfl fun a ha => ?_
    have har : a + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp ha)
    have hgeom_r : geomBiased (1 / 2) a = ((2 : ℝ) ^ (a + 1))⁻¹ := by
      unfold geomBiased; rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, pow_succ', inv_pow]; ring
    have hgeom : (geomBiased (1 / 2) a : ℂ) = ((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hgeom_r
    have hsh1 : shiftFreqQ 3 (m + 1) le_rfl ((2 : ZMod (3 ^ (m + 1))) ^ r) (a + 1) =
        (2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1)) := by
      unfold shiftFreqQ; rw [projHom_rfl]
      have hpow : (2 : ZMod (3 ^ (m + 1))) ^ r = (2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1)) * (2 : ZMod (3 ^ (m + 1))) ^ (a + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, pow_two_mul_pow_invTwo_qpow odd_three_w261 (m + 1) (a + 1), mul_one]
    have hsh2 : shiftFreqQ 3 m (Nat.le_succ m) ((2 : ZMod (3 ^ (m + 1))) ^ r) (a + 1) =
        (2 : ZMod (3 ^ m)) ^ (r - (a + 1)) := by
      unfold shiftFreqQ; rw [map_pow, map_ofNat]
      have hpow : (2 : ZMod (3 ^ m)) ^ r = (2 : ZMod (3 ^ m)) ^ (r - (a + 1)) * (2 : ZMod (3 ^ m)) ^ (a + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, pow_two_mul_pow_invTwo_qpow odd_three_w261 m (a + 1), mul_one]
    rw [hgeom, hsh1, hsh2]

private lemma eQ_wordNum_cons_w261 {m r τ a : ℕ} (v : Fin τ → ℕ+) (hsum : a + 1 + wordTotalSum v ≤ r) :
    eQ 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1))) *
      eQ 3 m ((wordNum 3 v : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ (r - (a + 1) - wordTotalSum v)) =
    eQ 3 (m + 1) ((wordNum 3 (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) : ZMod (3 ^ (m + 1))) *
      (2 : ZMod (3 ^ (m + 1))) ^ (r - wordTotalSum (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v))) := by
  have hS : wordTotalSum (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) = a + 1 + wordTotalSum v := by
    rw [wordTotalSum_cons]; rfl
  have hN : wordNum 3 (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) = 2 ^ wordTotalSum v + 3 * wordNum 3 v := by
    rw [wordNum_cons]
    have htail : Fin.tail (Fin.cons (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v) = v :=
      funext fun i => Fin.cons_succ (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v i
    rw [htail]
  rw [hS, hN, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, add_mul, eQ_add]
  congr 1
  · congr 1; rw [← pow_add]; congr 1; omega
  · have h3 : (3 : ZMod (3 ^ (m + 1))) * (wordNum 3 v : ZMod (3 ^ (m + 1))) *
        (2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1 + wordTotalSum v)) =
        (3 : ZMod (3 ^ (m + 1))) ^ 1 * ((wordNum 3 v : ZMod (3 ^ (m + 1))) *
          (2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1) - wordTotalSum v)) := by
      rw [pow_one, show r - (a + 1 + wordTotalSum v) = r - (a + 1) - wordTotalSum v by omega]; ring
    rw [h3]
    have hmul := eQ_three_pow_mul_w260 1 m ((wordNum 3 v : ZMod (3 ^ (1 + m))) *
      (2 : ZMod (3 ^ (1 + m))) ^ (r - (a + 1) - wordTotalSum v))
    have haux : ∀ {M : ℕ} (hM : M = 1 + m) (z : ZMod (3 ^ M)),
        eQ 3 M ((3 : ZMod (3 ^ M)) ^ 1 * z) = eQ 3 m (projHom 3 (by omega) z) := by
      intro M hM z; subst hM; exact eQ_three_pow_mul_w260 1 m z
    rw [haux (by omega), map_mul, map_natCast, map_pow, map_ofNat]

private lemma prefixWords_succ_sum {τ r : ℕ} {β : Type*} [AddCommMonoid β]
    (f : (Fin (τ + 1) → ℕ+) → β) :
    ∑ u ∈ prefixWords (τ + 1) r, f u =
      ∑ a ∈ Finset.range r, ∑ v ∈ prefixWords τ (r - (a + 1)),
        f (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun u _ => (⟨(u 0 : ℕ) - 1, Fin.tail u⟩ : Σ _ : ℕ, Fin τ → ℕ+)) ?_ ?_ ?_ ?_
  · intro u hu
    have hle : wordTotalSum u ≤ r := mem_prefixWords_iff.mp hu
    have h0 : 1 ≤ (u 0 : ℕ) := (u 0).2
    have hsp : wordTotalSum u = (u 0 : ℕ) + wordTotalSum (Fin.tail u) := by
      unfold wordTotalSum; rw [Fin.sum_univ_succ]; rfl
    rw [Finset.mem_sigma, Finset.mem_range, mem_prefixWords_iff]
    dsimp only
    exact ⟨by omega, by omega⟩
  · intro u₁ _ u₂ _ heq
    have h1 : (u₁ 0 : ℕ) - 1 = (u₂ 0 : ℕ) - 1 := congrArg Sigma.fst heq
    have h2 : Fin.tail u₁ = Fin.tail u₂ := eq_of_heq (Sigma.mk.inj heq).2
    have h0 : u₁ 0 = u₂ 0 := Subtype.ext (by
      change (u₁ 0 : ℕ) = (u₂ 0 : ℕ)
      have h1p : 1 ≤ (u₁ 0 : ℕ) := (u₁ 0).2
      have h2p : 1 ≤ (u₂ 0 : ℕ) := (u₂ 0).2
      omega)
    ext i; refine Fin.cases h0 (fun j => congrFun h2 j) i
  · rintro ⟨a, v⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, mem_prefixWords_iff] at hp
    dsimp only at hp
    refine ⟨Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v, mem_prefixWords_iff.mpr ?_, ?_⟩
    · rw [wordTotalSum_cons]; change a + 1 + wordTotalSum v ≤ r; omega
    · have htail : Fin.tail (Fin.cons (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) = v :=
        funext fun i => Fin.cons_succ (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v i
      refine Sigma.ext ?_ (heq_of_eq htail)
      change a + 1 - 1 = a; omega
  · intro u _
    have hcons : Fin.cons (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u) = u := by
      ext i; refine Fin.cases ?_ ?_ i
      · apply Subtype.ext; exact Nat.sub_add_cancel (u 0).2
      · intro j; rfl
    dsimp only; rw [hcons]

private lemma crossCoeff_zero (m r : ℕ) : crossCoeff m r 0 = ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) := by
  unfold crossCoeff
  have hpw : prefixWords 0 r = {Fin.elim0} := by
    ext v; rw [mem_prefixWords_iff, Finset.mem_singleton]
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv; unfold wordTotalSum; simp
  rw [hpw, Finset.sum_singleton]
  have hwn : wordNum 3 (Fin.elim0 : Fin 0 → ℕ+) = 0 := rfl
  rw [hwn, Nat.cast_zero, zero_mul]
  unfold eQ; simp [eReal_zero]

private lemma crossCoeff_succ_step (m r τ : ℕ) :
    ∑ a ∈ Finset.range r,
      ((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) *
        eQ 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1))) *
        crossCoeff m (r - (a + 1)) τ =
      crossCoeff (m + 1) r (τ + 1) := by
  unfold crossCoeff
  rw [prefixWords_succ_sum (β := ℂ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have har : a + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp ha)
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvr : wordTotalSum v ≤ r - (a + 1) := mem_prefixWords_iff.mp hv
  have hpow : ((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ (r - (a + 1)))⁻¹ : ℝ) : ℂ) =
      ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [← mul_inv, ← pow_add, show a + 1 + (r - (a + 1)) = r by omega]
  rw [← eQ_wordNum_cons_w261 v (by omega)]
  calc _ = (((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ (r - (a + 1)))⁻¹ : ℝ) : ℂ)) *
          (eQ 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1))) *
            eQ 3 m ((wordNum 3 v : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ (r - (a + 1) - wordTotalSum v))) := by ring
    _ = _ := by rw [hpow]

private lemma noCrossTerm_succ_step (m r : ℕ) :
    ∑ a ∈ Finset.range r,
      ((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) *
        eQ 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1))) *
        noCrossTerm m (r - (a + 1)) =
      noCrossTerm (m + 1) r := by
  unfold noCrossTerm
  rw [prefixWords_succ_sum (β := ℂ)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have har : a + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp ha)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvr : wordTotalSum v ≤ r - (a + 1) := mem_prefixWords_iff.mp hv
  have hS : wordTotalSum (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) = a + 1 + wordTotalSum v := by
    rw [wordTotalSum_cons]; rfl
  have hpow : ((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ wordTotalSum v)⁻¹ : ℝ) : ℂ) =
      ((((2 : ℝ) ^ wordTotalSum (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v))⁻¹ : ℝ) : ℂ) := by
    rw [hS]; push_cast; rw [← mul_inv, ← pow_add]
  rw [← eQ_wordNum_cons_w261 v (by omega)]
  calc _ = (((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ wordTotalSum v)⁻¹ : ℝ) : ℂ)) *
          (eQ 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1))) *
            eQ 3 m ((wordNum 3 v : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ (r - (a + 1) - wordTotalSum v))) := by ring
    _ = _ := by rw [hpow]

/-- **Pillar 2, Theorem 3A (`theorem_exact_crossing_step_dyadic_identity`):**
    EXACT Crossing-Step Identity decomposing `syrHatBiased 3 (1/2) m (2^r)` in terms of
    the single fixed-frequency sequence `syrHatBiased 3 (1/2) (m - τ) 1`! -/
theorem theorem_exact_crossing_step_dyadic_identity (m r : ℕ) :
    syrHatBiased 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ r) =
      (∑ τ ∈ Finset.range m, crossCoeff m r τ * syrHatBiased 3 (1 / 2) (m - τ) 1) +
      noCrossTerm m r := by
  induction m generalizing r with
  | zero =>
    rw [syrHatBiased_zero_w261, Finset.range_zero, Finset.sum_empty, zero_add]
    unfold noCrossTerm
    have hpw : prefixWords 0 r = {Fin.elim0} := by
      ext v; rw [mem_prefixWords_iff, Finset.mem_singleton]
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hv; simp [wordTotalSum]
    rw [hpw, Finset.sum_singleton]
    have h0 : wordTotalSum (Fin.elim0 : Fin 0 → ℕ+) = 0 := rfl
    have h1 : wordNum 3 (Fin.elim0 : Fin 0 → ℕ+) = 0 := rfl
    rw [h0, h1]; unfold eQ; simp [eReal_zero]
  | succ m ih =>
    rw [syrHatBiased_dyadic_step m r]
    simp_rw [ih]
    have hsplit : ∑ a ∈ Finset.range r,
          ((((2 : ℝ) ^ (a + 1))⁻¹ : ℝ) : ℂ) * eQ 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (r - (a + 1))) *
            ((∑ τ ∈ Finset.range m, crossCoeff m (r - (a + 1)) τ * syrHatBiased 3 (1 / 2) (m - τ) 1) +
              noCrossTerm m (r - (a + 1))) =
        (∑ τ ∈ Finset.range m, crossCoeff (m + 1) r (τ + 1) * syrHatBiased 3 (1 / 2) (m - τ) 1) +
        noCrossTerm (m + 1) r := by
      simp_rw [mul_add, Finset.sum_add_distrib, noCrossTerm_succ_step]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← crossCoeff_succ_step m r τ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit, Finset.sum_range_succ', crossCoeff_zero, Nat.sub_zero]
    rw [show (∑ τ ∈ Finset.range m, crossCoeff (m + 1) r (τ + 1) * syrHatBiased 3 (1 / 2) (m + 1 - (τ + 1)) 1) =
        ∑ τ ∈ Finset.range m, crossCoeff (m + 1) r (τ + 1) * syrHatBiased 3 (1 / 2) (m - τ) 1 from
      Finset.sum_congr rfl fun τ _ => by rw [Nat.succ_sub_succ]]
    ring

private lemma card_prefixWords_eq_choose : ∀ τ r : ℕ, (prefixWords τ r).card = Nat.choose r τ := by
  intro τ
  induction τ with
  | zero =>
    intro r
    have hpw : prefixWords 0 r = {Fin.elim0} := by
      ext v; rw [mem_prefixWords_iff, Finset.mem_singleton]
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hv; unfold wordTotalSum; simp
    rw [hpw, Finset.card_singleton, Nat.choose_zero_right]
  | succ τ ih =>
    intro r
    have h1 := prefixWords_succ_sum (τ := τ) (r := r) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    simp_rw [ih]
    -- Hockey-stick identity: `∑ a ∈ range r, Nat.choose (r - (a + 1)) τ = Nat.choose r (τ + 1)`!
    clear h1 ih
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ', show r + 1 - (0 + 1) = r by omega, Nat.choose_succ_succ, add_comm, ← ihr]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by congr 1; omega

private lemma tailProb_eq_binTail : ∀ r m : ℕ,
    (∑ u ∈ prefixWords m r, ((2 : ℝ) ^ wordTotalSum u)⁻¹) =
      ∑ j ∈ Finset.Icc m r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
  intro r
  induction r with
  | zero =>
    intro m
    cases m with
    | zero =>
      have hpw : prefixWords 0 0 = {Fin.elim0} := by
        ext v; rw [mem_prefixWords_iff, Finset.mem_singleton]
        have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
        subst hv; simp [wordTotalSum]
      rw [hpw, Finset.sum_singleton]; simp [wordTotalSum]
    | succ m =>
      have hemp : prefixWords (m + 1) 0 = ∅ := by
        ext u; simp only [mem_prefixWords_iff, Finset.notMem_empty, iff_false]
        have := wordTotalSum_ge_len u; omega
      rw [hemp, Finset.sum_empty, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ r ihr =>
    intro m
    cases m with
    | zero =>
      have hpw : prefixWords 0 (r + 1) = {Fin.elim0} := by
        ext v; rw [mem_prefixWords_iff, Finset.mem_singleton]
        have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
        subst hv; simp [wordTotalSum]
      rw [hpw, Finset.sum_singleton]
      have h0 : wordTotalSum (Fin.elim0 : Fin 0 → ℕ+) = 0 := rfl
      rw [h0, pow_zero, inv_one, ← Finset.sum_mul]
      have hbin : ∑ j ∈ Finset.Icc 0 (r + 1), (Nat.choose (r + 1) j : ℝ) = (2 : ℝ) ^ (r + 1) := by
        have h1 : Finset.Icc 0 (r + 1) = Finset.range (r + 2) := by ext j; simp; omega
        rw [h1]; exact_mod_cast Nat.sum_range_choose (r + 1)
      rw [hbin, mul_inv_cancel₀ (by positivity)]
    | succ m =>
      -- Split `prefixWords (m + 1) (r + 1)` via `a = 0` vs `a = a' + 1`:
      have hrec_lhs : (∑ u ∈ prefixWords (m + 1) (r + 1), ((2 : ℝ) ^ wordTotalSum u)⁻¹) =
          (1 / 2 : ℝ) * (∑ v ∈ prefixWords m r, ((2 : ℝ) ^ wordTotalSum v)⁻¹) +
          (1 / 2 : ℝ) * (∑ u ∈ prefixWords (m + 1) r, ((2 : ℝ) ^ wordTotalSum u)⁻¹) := by
        rw [prefixWords_succ_sum, Finset.sum_range_succ']
        have hfirst : ∑ v ∈ prefixWords m (r + 1 - (0 + 1)),
              ((2 : ℝ) ^ wordTotalSum (Fin.cons (⟨0 + 1, Nat.succ_pos 0⟩ : ℕ+) v))⁻¹ =
            (1 / 2 : ℝ) * ∑ v ∈ prefixWords m r, ((2 : ℝ) ^ wordTotalSum v)⁻¹ := by
          rw [show r + 1 - (0 + 1) = r by omega, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [wordTotalSum_cons]
          change ((2 : ℝ) ^ (0 + 1 + wordTotalSum v))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ wordTotalSum v)⁻¹
          rw [pow_add, mul_inv]; ring
        have hrest : ∑ a ∈ Finset.range r, ∑ v ∈ prefixWords m (r + 1 - (a + 1 + 1)),
              ((2 : ℝ) ^ wordTotalSum (Fin.cons (⟨a + 1 + 1, Nat.succ_pos _⟩ : ℕ+) v))⁻¹ =
            (1 / 2 : ℝ) * ∑ u ∈ prefixWords (m + 1) r, ((2 : ℝ) ^ wordTotalSum u)⁻¹ := by
          rw [prefixWords_succ_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [show r + 1 - (a + 1 + 1) = r - (a + 1) by omega, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [wordTotalSum_cons, wordTotalSum_cons]
          change ((2 : ℝ) ^ (a + 1 + 1 + wordTotalSum v))⁻¹ =
            (1 / 2 : ℝ) * ((2 : ℝ) ^ (a + 1 + wordTotalSum v))⁻¹
          rw [show a + 1 + 1 + wordTotalSum v = 1 + (a + 1 + wordTotalSum v) by omega, pow_add, mul_inv]; ring
        rw [hfirst, hrest, add_comm]
      rw [hrec_lhs, ihr m, ihr (m + 1)]
      -- Pascal's identity on the RHS!
      have hrhs : ∑ j ∈ Finset.Icc (m + 1) (r + 1), (Nat.choose (r + 1) j : ℝ) * ((2 : ℝ) ^ (r + 1))⁻¹ =
          (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc m r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) +
          (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc (m + 1) r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) := by
        have h1 : ∑ j ∈ Finset.Icc (m + 1) (r + 1), (Nat.choose (r + 1) j : ℝ) =
            (∑ j ∈ Finset.Icc m r, (Nat.choose r j : ℝ)) +
            (∑ j ∈ Finset.Icc (m + 1) r, (Nat.choose r j : ℝ)) := by
          have hbij : ∑ j ∈ Finset.Icc (m + 1) (r + 1), (Nat.choose (r + 1) j : ℝ) =
              ∑ j ∈ Finset.Icc m r, ((Nat.choose r j : ℝ) + (Nat.choose r (j + 1) : ℝ)) := by
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro k hk; simp only [Finset.mem_Icc] at hk
              exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; simp only [Finset.mem_Icc] at hj
              obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
              rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
          rw [hbij, Finset.sum_add_distrib]
          congr 1
          by_cases hmr : m ≤ r
          · rw [show Finset.Icc m r = Finset.Ico m r ∪ {r} by ext k; simp; omega,
                Finset.sum_union (by simp), Finset.sum_singleton,
                Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero, add_zero]
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
            · intro a _ b _ h; omega
            · intro k hk; simp only [Finset.mem_Icc] at hk
              exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
                Finset.sum_empty, Finset.sum_empty]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h1, pow_succ', mul_inv]
        ring
      exact hrhs.symm

/-- **Pillar 2, Theorem 3B (`theorem_exact_crossing_step_dyadic_norm_bound`):**
    Exact triangle-inequality crossing-step norm bound in terms of `Nat.choose r τ * 2^{-r}`! -/
theorem theorem_exact_crossing_step_dyadic_norm_bound (m r : ℕ) :
    ‖syrHatBiased 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ r)‖ ≤
      (∑ τ ∈ Finset.range m, (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ *
        ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖) +
      ∑ j ∈ Finset.Icc m r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
  rw [theorem_exact_crossing_step_dyadic_identity m r]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold crossCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ v ∈ prefixWords τ r,
        eQ 3 m ((wordNum 3 v : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ (r - wordTotalSum v))‖ ≤
        (Nat.choose r τ : ℝ) := by
      calc _ ≤ ∑ _v ∈ prefixWords τ r, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_eQ _ _ _).le)
        _ = ((prefixWords τ r).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (Nat.choose r τ : ℝ) := by rw [card_prefixWords_eq_choose]
    calc ((2 : ℝ) ^ r)⁻¹ * ‖_‖ ≤ ((2 : ℝ) ^ r)⁻¹ * (Nat.choose r τ : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ := mul_comm _ _
  · rw [← tailProb_eq_binTail r m]
    unfold noCrossTerm
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]

/-- **Pillar 2, Theorem 3C (`corollary_exp_decay_at_one_implies_dyadic_exp_decay`):**
    If the single fixed-frequency sequence `‖syrHatBiased 3 (1/2) k 1‖ ≤ C₀ * γ^k` decays
    exponentially (`0 < γ < 1`), then EVERY pure dyadic frequency `2^r ≤ 3^m` decays
    exponentially at a uniform rate `C₁ * ρ^m` (`0 < ρ < 1`)! -/
theorem corollary_exp_decay_at_one_implies_dyadic_exp_decay
    {C₀ γ : ℝ} (hC₀ : 0 < C₀) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h1 : ∀ k : ℕ, ‖syrHatBiased 3 (1 / 2) k 1‖ ≤ C₀ * γ ^ k) :
    ∃ C₁ ρ : ℝ, 0 < C₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ m r : ℕ, 2 ^ r ≤ 3 ^ m →
        ‖syrHatBiased 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ r)‖ ≤ C₁ * ρ ^ m := by
  set δ : ℝ := min (1 / 10) ((γ⁻¹ - 1) / 2)
  have hγinv : 1 < γ⁻¹ := one_lt_inv₀ hγ0 |>.mpr hγ1
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 10 := min_le_left _ _
  have hδ_gam : δ ≤ (γ⁻¹ - 1) / 2 := min_le_right _ _
  set t : ℝ := 1 + δ
  have ht_gt1 : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  have ht_le_inv : t ≤ γ⁻¹ := by linarith
  have hγ_le_tinv : γ ≤ t⁻¹ := by
    rw [le_inv_comm₀ hγ0 ht_pos]; exact ht_le_inv
  -- Prove `((1 + t) / 2)^8 < t^5` for `t = 1 + δ`, `0 < δ ≤ 1/10`:
  set q : ℝ := ((1 + t) / 2) ^ 8 / t ^ 5
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q, t]
    rw [div_lt_one (by positivity)]
    have hhalf : (1 + (1 + δ)) / 2 = 1 + δ / 2 := by ring
    rw [hhalf]
    have hdiff : (1 + δ) ^ 5 - (1 + δ / 2) ^ 8 =
        δ * (1 + 3 * δ + 3 * δ ^ 2 + (5 / 8) * δ ^ 3 - (3 / 4) * δ ^ 4 -
          (7 / 16) * δ ^ 5 - (1 / 16) * δ ^ 6 - (1 / 256) * δ ^ 7) := by ring
    have hbr : 0 < 1 + 3 * δ + 3 * δ ^ 2 + (5 / 8) * δ ^ 3 - (3 / 4) * δ ^ 4 -
        (7 / 16) * δ ^ 5 - (1 / 16) * δ ^ 6 - (1 / 256) * δ ^ 7 := by
      have h2 : δ ^ 2 ≤ 1 / 100 := by
        calc δ ^ 2 = δ * δ := by ring
          _ ≤ (1 / 10) * (1 / 10) := mul_le_mul hδ_le hδ_le hδ0.le (by norm_num)
          _ = 1 / 100 := by norm_num
      have h3 : δ ^ 3 ≤ 1 / 1000 := by
        calc δ ^ 3 = δ ^ 2 * δ := by ring
          _ ≤ (1 / 100) * (1 / 10) := mul_le_mul h2 hδ_le hδ0.le (by norm_num)
          _ = 1 / 1000 := by norm_num
      have h4 : δ ^ 4 ≤ 1 / 10000 := by
        calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
          _ ≤ (1 / 100) * (1 / 100) := mul_le_mul h2 h2 (by positivity) (by norm_num)
          _ = 1 / 10000 := by norm_num
      have h5 : δ ^ 5 ≤ 1 / 100000 := by
        calc δ ^ 5 = δ ^ 4 * δ := by ring
          _ ≤ (1 / 10000) * (1 / 10) := mul_le_mul h4 hδ_le hδ0.le (by norm_num)
          _ = 1 / 100000 := by norm_num
      have h6 : δ ^ 6 ≤ 1 / 1000000 := by
        calc δ ^ 6 = δ ^ 5 * δ := by ring
          _ ≤ (1 / 100000) * (1 / 10) := mul_le_mul h5 hδ_le hδ0.le (by norm_num)
          _ = 1 / 1000000 := by norm_num
      have h7 : δ ^ 7 ≤ 1 / 10000000 := by
        calc δ ^ 7 = δ ^ 6 * δ := by ring
          _ ≤ (1 / 1000000) * (1 / 10) := mul_le_mul h6 hδ_le hδ0.le (by norm_num)
          _ = 1 / 10000000 := by norm_num
      have h20 : 0 ≤ δ ^ 2 := by positivity
      have h30 : 0 ≤ δ ^ 3 := by positivity
      linarith
    have hpos : 0 < (1 + δ) ^ 5 - (1 + δ / 2) ^ 8 := by rw [hdiff]; exact mul_pos hδ0 hbr
    linarith
  set ρ : ℝ := q ^ (1 / 5 : ℝ)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 (by norm_num)
  have hρ5 : ρ ^ 5 = q := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast (q ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hq_pos.le]
    norm_num
  set C₁ : ℝ := max C₀ 1
  refine ⟨C₁, ρ, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hρ0, hρ1, fun m r h2r => ?_⟩
  have hC1_ge : C₀ ≤ C₁ := le_max_left _ _
  have h1_le_C1 : 1 ≤ C₁ := le_max_right _ _
  have h5r8m : 5 * r ≤ 8 * m := by
    have hpow : 2 ^ (5 * r) ≤ 2 ^ (8 * m) := by
      calc 2 ^ (5 * r) = (2 ^ r) ^ 5 := by rw [mul_comm, pow_mul]
        _ ≤ (3 ^ m) ^ 5 := Nat.pow_le_pow_left h2r 5
        _ = (3 ^ 5) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ 8) ^ m := Nat.pow_le_pow_left (by norm_num) m
        _ = 2 ^ (8 * m) := by rw [← pow_mul]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  -- Combine both sums in `theorem_exact_crossing_step_dyadic_norm_bound` into `C₁ * t^{-m} * ((1+t)/2)^r`!
  have hcomb : (∑ τ ∈ Finset.range m, (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ *
        ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖) +
      (∑ j ∈ Finset.Icc m r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) ≤
      C₁ * (t ^ m)⁻¹ * ((1 + t) / 2) ^ r := by
    have hsum1 : (∑ τ ∈ Finset.range m, (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ *
          ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖) ≤
        ∑ τ ∈ (Finset.range (r + 1)).filter (· < m),
          C₁ * (t ^ m)⁻¹ * ((Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * t ^ τ) := by
      have hdrop : ∑ τ ∈ Finset.range m, (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ *
            ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ =
          ∑ τ ∈ (Finset.range (r + 1)).filter (· < m),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ := by
        refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
        · intro τ hτ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2
        · intro τ hτ
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hτ
          have hgt : r < τ := by
            by_contra hle; exact hτ.2 (by omega) hτ.1
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
      rw [hdrop]
      refine Finset.sum_le_sum fun τ hτ => ?_
      have hτm : τ < m := (Finset.mem_filter.mp hτ).2
      have hgam : ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ ≤ C₁ * (t ^ m)⁻¹ * t ^ τ := by
        have hmt : (t⁻¹) ^ (m - τ) = (t ^ m)⁻¹ * t ^ τ := by
          rw [inv_pow, eq_comm]
          have htm : t ^ m = t ^ (m - τ) * t ^ τ := by rw [← pow_add]; congr 1; omega
          rw [htm, mul_inv]; field_simp [pow_ne_zero τ ht_pos.ne']
        calc ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ ≤ C₀ * γ ^ (m - τ) := h1 (m - τ)
          _ ≤ C₁ * (t⁻¹) ^ (m - τ) := mul_le_mul hC1_ge (pow_le_pow_left₀ hγ0.le hγ_le_tinv _) (by positivity) (by positivity)
          _ = C₁ * (t ^ m)⁻¹ * t ^ τ := by rw [hmt]; ring
      calc (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖
          ≤ (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * (C₁ * (t ^ m)⁻¹ * t ^ τ) :=
            mul_le_mul_of_nonneg_left hgam (by positivity)
        _ = C₁ * (t ^ m)⁻¹ * ((Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * t ^ τ) := by ring
    have hsum2 : (∑ j ∈ Finset.Icc m r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) ≤
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j => ¬ j < m),
          C₁ * (t ^ m)⁻¹ * ((Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ * t ^ j) := by
      have heq_set : Finset.Icc m r = (Finset.range (r + 1)).filter (fun j => ¬ j < m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
      rw [heq_set]
      refine Finset.sum_le_sum fun j hj => ?_
      have hmj : m ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
      have h1_le : (1 : ℝ) ≤ C₁ * (t ^ m)⁻¹ * t ^ j := by
        have htm : t ^ m ≤ t ^ j := pow_le_pow_right₀ ht_gt1.le hmj
        have hge1 : 1 ≤ (t ^ m)⁻¹ * t ^ j := by rw [← div_eq_inv_mul, one_le_div (by positivity)]; exact htm
        nlinarith
      calc (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ = 1 * ((Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) := (one_mul _).symm
        _ ≤ (C₁ * (t ^ m)⁻¹ * t ^ j) * ((Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
        _ = C₁ * (t ^ m)⁻¹ * ((Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ * t ^ j) := by ring
    calc _ ≤ (∑ τ ∈ (Finset.range (r + 1)).filter (· < m),
            C₁ * (t ^ m)⁻¹ * ((Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * t ^ τ)) +
          (∑ j ∈ (Finset.range (r + 1)).filter (fun j => ¬ j < m),
            C₁ * (t ^ m)⁻¹ * ((Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ * t ^ j)) := add_le_add hsum1 hsum2
      _ = ∑ k ∈ Finset.range (r + 1),
            C₁ * (t ^ m)⁻¹ * ((Nat.choose r k : ℝ) * ((2 : ℝ) ^ r)⁻¹ * t ^ k) :=
          Finset.sum_filter_add_sum_filter_not _ _ _
      _ = C₁ * (t ^ m)⁻¹ * (((2 : ℝ) ^ r)⁻¹ * ∑ k ∈ Finset.range (r + 1), t ^ k * 1 ^ (r - k) * (Nat.choose r k : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = C₁ * (t ^ m)⁻¹ * ((1 + t) / 2) ^ r := by
          rw [← add_pow t 1 r, add_comm t 1, div_pow, div_eq_inv_mul]
  have hpow5 : ((t ^ m)⁻¹ * ((1 + t) / 2) ^ r) ^ 5 ≤ (ρ ^ m) ^ 5 := by
    have h1t : 1 ≤ (1 + t) / 2 := by linarith
    calc ((t ^ m)⁻¹ * ((1 + t) / 2) ^ r) ^ 5
        = ((t ^ 5) ^ m)⁻¹ * ((1 + t) / 2) ^ (5 * r) := by
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm m 5, pow_mul, mul_comm r 5]
      _ ≤ ((t ^ 5) ^ m)⁻¹ * ((1 + t) / 2) ^ (8 * m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t h5r8m) (by positivity)
      _ = q ^ m := by
          dsimp only [q]
          rw [div_pow (((1 + t) / 2) ^ 8) (t ^ 5) m, ← pow_mul ((1 + t) / 2) 8 m,
              div_eq_inv_mul (((1 + t) / 2) ^ (8 * m)) ((t ^ 5) ^ m)]
      _ = (ρ ^ m) ^ 5 := by rw [← hρ5, ← pow_mul, mul_comm 5 m, pow_mul]
  have hle_rho : (t ^ m)⁻¹ * ((1 + t) / 2) ^ r ≤ ρ ^ m := by
    by_contra hlt; push Not at hlt
    have h5 : (ρ ^ m) ^ 5 < ((t ^ m)⁻¹ * ((1 + t) / 2) ^ r) ^ 5 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  calc ‖syrHatBiased 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ r)‖
      ≤ _ := theorem_exact_crossing_step_dyadic_norm_bound m r
    _ ≤ C₁ * (t ^ m)⁻¹ * ((1 + t) / 2) ^ r := hcomb
    _ = C₁ * ((t ^ m)⁻¹ * ((1 + t) / 2) ^ r) := by ring
    _ ≤ C₁ * ρ ^ m := mul_le_mul_of_nonneg_left hle_rho (by positivity)

/-! ### Global `B_inj^{strict} = 0` Conservation Law (`Wave 260B` Theorem 5) -/

/-- Binary Shannon entropy `H₂(p) = -(p * log₂ p + (1 - p) * log₂ (1 - p))` in bits. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * log2 p + (1 - p) * log2 (1 - p))

/-- Discrete Shannon entropy in bits on a finite support `S`. -/
noncomputable def shannonEntropyBits {α : Type*} (S : Finset α) (p : α → ℝ) : ℝ :=
  -∑ x ∈ S, if p x = 0 then 0 else p x * log2 (p x)

/-- Universal Jaynes-MaxEnt / KL bit-injection conservation floor `μ * (1 - H₂(1 / μ))`. -/
noncomputable def binjFloor (μ : ℝ) : ℝ :=
  μ * (1 - binaryEntropy (1 / μ))

/-- **Pillar 2, Theorem 4A (`theorem_cylinder_injectivity_mod_two_pow`):**
    Exact finite-horizon cylinder injectivity: along ANY fixed valuation tuple `a : Fin k → ℕ+`
    and offset tuple `d : Fin k → ℤ`, the global affine equation
    `2^{S(a)} * x_k = 3^k * x₀ + C_fwd + Δ_k` determines `x₀ mod 2^{S(a)}` UNIQUELY! -/
theorem theorem_cylinder_injectivity_mod_two_pow
    {k : ℕ} (a : Fin k → ℕ+) (C_off x₀ y₀ x_k y_k : ℤ)
    (hx : ((2 ^ wordTotalSum a : ℕ) : ℤ) * x_k = ((3 ^ k : ℕ) : ℤ) * x₀ + C_off)
    (hy : ((2 ^ wordTotalSum a : ℕ) : ℤ) * y_k = ((3 ^ k : ℕ) : ℤ) * y₀ + C_off) :
    x₀ ≡ y₀ [ZMOD ((2 ^ wordTotalSum a : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hsub : ((2 ^ wordTotalSum a : ℕ) : ℤ) * (y_k - x_k) = ((3 ^ k : ℕ) : ℤ) * (y₀ - x₀) := by
    linarith
  have hdvd : ((2 ^ wordTotalSum a : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) * (y₀ - x₀) :=
    ⟨y_k - x_k, hsub.symm⟩
  have hcop : IsCoprime ((2 ^ wordTotalSum a : ℕ) : ℤ) ((3 ^ k : ℕ) : ℤ) := by
    have hnat : Nat.Coprime (2 ^ wordTotalSum a) (3 ^ k) :=
      (by decide : Nat.Coprime 2 3).pow (wordTotalSum a) k
    exact_mod_cast hnat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma binjFloor_eq_expanded {μ : ℝ} (hμ : 1 < μ) :
    binjFloor μ = (μ * Real.log 2 + (μ - 1) * Real.log (μ - 1) - μ * Real.log μ) / Real.log 2 := by
  unfold binjFloor binaryEntropy log2
  have hμ0 : 0 < μ := by linarith
  have hμ1 : 0 < μ - 1 := by linarith
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : 1 - 1 / μ = (μ - 1) / μ := by field_simp [hμ0.ne']
  rw [h1, one_div, Real.log_inv, Real.log_div hμ1.ne' hμ0.ne']
  field_simp [hμ0.ne', hl2]; ring

private lemma binjFloor_antitone_on_Ioc {μ₁ μ₂ : ℝ} (h1 : 1 < μ₁) (h12 : μ₁ ≤ μ₂) (h2 : μ₂ ≤ 2) :
    binjFloor μ₂ ≤ binjFloor μ₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · rw [binjFloor_eq_expanded h1, binjFloor_eq_expanded (lt_of_lt_of_le h1 h12)]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
    let F : ℝ → ℝ := fun x => -(x * Real.log 2 + (x - 1) * Real.log (x - 1) - x * Real.log x)
    have hderiv : ∀ x ∈ Set.Icc μ₁ μ₂, HasDerivAt F (-Real.log (2 * (x - 1) / x)) x := by
      intro x hx
      have hx1 : 0 < x - 1 := by linarith [hx.1]
      have hx0 : 0 < x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log 2) (Real.log 2) x := by
        simpa using (hasDerivAt_id' x).mul_const (Real.log 2)
      have hd2 : HasDerivAt (fun t : ℝ => (t - 1) * Real.log (t - 1)) (Real.log (x - 1) + 1) x := by
        have hlin : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id' x).sub_const (1 : ℝ)
        have h := hlin.mul (hlin.log hx1.ne')
        convert h using 1; field_simp [hx1.ne']
      have hd3 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
        have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0.ne')
        convert h using 1; field_simp [hx0.ne']
      have hsub := ((hd1.add hd2).sub hd3).neg
      convert hsub using 1
      rw [Real.log_div (mul_pos (by norm_num) hx1).ne' hx0.ne', Real.log_mul (by norm_num) hx1.ne']; ring
    have hcont : ContinuousOn F (Set.Icc μ₁ μ₂) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hnn : ∀ x ∈ interior (Set.Icc μ₁ μ₂), 0 ≤ deriv F x := by
      intro x hx; rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hle1 : 2 * (x - 1) / x ≤ 1 := by
        rw [div_le_one (by linarith [hx.1])]; linarith [hx.2]
      linarith [Real.log_nonpos (div_nonneg (by linarith [hx.1]) (by linarith [hx.1])) hle1]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc μ₁ μ₂) hcont
      (fun x hx => by rw [interior_Icc] at hx; exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt) hnn
    have hle := hmono (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12
    dsimp only [F] at hle; linarith

/-- **Pillar 2, Theorem 4B (`theorem_binj_floor_log2_three_gt`):**
    Exact zero-float numerical certification `log₂ 3 * (1 - H₂(log₃ 2)) > 79 / 1000`! -/
theorem theorem_binj_floor_log2_three_gt :
    (79 / 1000 : ℝ) < log2 3 * (1 - binaryEntropy (Real.log 2 / Real.log 3)) := by
  have heq : log2 3 * (1 - binaryEntropy (Real.log 2 / Real.log 3)) = binjFloor (log2 3) := by
    unfold binjFloor log2
    have h1 : 1 / (Real.log 3 / Real.log 2) = Real.log 2 / Real.log 3 := by
      rw [one_div, inv_div]
    rw [h1]
  rw [heq]
  have hlog23_gt1 : 1 < log2 3 := by have := log2_three_bounds.1; linarith
  have hlog23_lt : log2 3 ≤ 317 / 200 := log2_three_lt_317_200.le
  refine lt_of_lt_of_le ?_ (binjFloor_antitone_on_Ioc hlog23_gt1 hlog23_lt (by norm_num))
  rw [binjFloor_eq_expanded (by norm_num : (1 : ℝ) < 317 / 200)]
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hl2_pos]
  have h1 : Real.log (200 / 117 : ℝ) <
      2 * ((83 / 317 : ℝ) + (83 / 317) ^ 3 / 3 + (83 / 317) ^ 5 / (5 * (1 - (83 / 317) ^ 2))) := by
    have h := log_one_add_div_one_sub_lt (u := 83 / 317) (by norm_num) (by norm_num)
    have hr : (1 + (83 / 317 : ℝ)) / (1 - (83 / 317 : ℝ)) = 200 / 117 := by norm_num
    rwa [hr] at h
  have h2 : Real.log (317 / 200 : ℝ) <
      2 * ((117 / 517 : ℝ) + (117 / 517) ^ 3 / 3 + (117 / 517) ^ 5 / (5 * (1 - (117 / 517) ^ 2))) := by
    have h := log_one_add_div_one_sub_lt (u := 117 / 517) (by norm_num) (by norm_num)
    have hr : (1 + (117 / 517 : ℝ)) / (1 - (117 / 517 : ℝ)) = 317 / 200 := by norm_num
    rwa [hr] at h
  have hinv : Real.log ((317 / 200 : ℝ) - 1) = -Real.log (200 / 117 : ℝ) := by
    rw [show (317 / 200 : ℝ) - 1 = (200 / 117 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hinv]
  have hl2_gt := Real.log_two_gt_d9
  linarith

private lemma gibbs_nonneg_bits {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp0 : ∀ x ∈ S, 0 ≤ p x) (hpsum : ∑ x ∈ S, p x = 1)
    (hq0 : ∀ x ∈ S, 0 < q x) (hqsum : ∑ x ∈ S, q x ≤ 1) :
    shannonEntropyBits S p ≤ -∑ x ∈ S, if p x = 0 then 0 else p x * log2 (q x) := by
  unfold shannonEntropyBits log2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ x ∈ S, (if p x = 0 then (0 : ℝ) else p x * Real.log (q x) - p x * Real.log (p x)) ≤
      q x - p x := by
    intro x hx
    by_cases hpx : p x = 0
    · rw [ite_eq_left hpx, hpx, sub_zero]; exact (hq0 x hx).le
    · rw [ite_eq_right hpx]
      have hpos : 0 < p x := lt_of_le_of_ne (hp0 x hx) (Ne.symm hpx)
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hq0 x hx) hpos)
      rw [Real.log_div (hq0 x hx).ne' hpos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at h2
      exact h2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum
  have hle0 : (∑ x ∈ S, if p x = 0 then (0 : ℝ) else p x * Real.log (q x) - p x * Real.log (p x)) ≤ 0 := by
    linarith
  have hdiv : (∑ x ∈ S, if p x = 0 then (0 : ℝ) else p x * (Real.log (q x) / Real.log 2)) -
      (∑ x ∈ S, if p x = 0 then (0 : ℝ) else p x * (Real.log (p x) / Real.log 2)) ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    have hrew : (∑ x ∈ S, ((if p x = 0 then (0 : ℝ) else p x * (Real.log (q x) / Real.log 2)) -
          (if p x = 0 then (0 : ℝ) else p x * (Real.log (p x) / Real.log 2)))) =
        (∑ x ∈ S, if p x = 0 then (0 : ℝ) else p x * Real.log (q x) - p x * Real.log (p x)) / Real.log 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg hle0 hl2.le
  linarith

private def consNatPNatEquiv_w261 (m : ℕ) : (ℕ × (Fin m → ℕ+)) ≃ (Fin (m + 1) → ℕ+) where
  toFun p := Fin.cons ⟨p.1 + 1, Nat.succ_pos p.1⟩ p.2
  invFun u := ((u 0 : ℕ) - 1, Fin.tail u)
  left_inv p := by
    rcases p with ⟨a, v⟩
    refine Prod.ext (by change a + 1 - 1 = a; omega) ?_
    ext i; rfl
  right_inv u := by
    ext i; refine Fin.cases ?_ ?_ i
    · apply Subtype.ext; exact Nat.sub_add_cancel (u 0).2
    · intro j; rfl

private lemma tsum_wBiased_eq_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑' a : Fin k → ℕ+, wBiased ρ a = 1 := by
  induction k with
  | zero =>
    have huniq : ∀ u : Fin 0 → ℕ+, u = Fin.elim0 := fun u => funext fun i => Fin.elim0 i
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ+) (fun u hu => absurd (huniq u) hu)]
    unfold wBiased wordTotalSum; simp
  | succ k ih =>
    let e := consNatPNatEquiv_w261 k
    rw [← e.tsum_eq]
    have hterm : ∀ p : ℕ × (Fin k → ℕ+), wBiased ρ (e p) = geomBiased ρ p.1 * wBiased ρ p.2 := fun ⟨a, v⟩ =>
      wBiased_cons ρ a v
    simp_rw [hterm]
    have hs1 := summable_geomBiased hρ0 hρ1
    have hs2 : Summable (wBiased ρ : (Fin k → ℕ+) → ℝ) := summable_wBiased hρ0 hρ1 k
    rw [← hs1.tsum_mul_tsum hs2 (Summable.mul_of_nonneg hs1 hs2 (geomBiased_nonneg hρ0 hρ1) (wBiased_nonneg hρ0 hρ1)),
        tsum_geomBiased hρ0 hρ1, ih, mul_one]

/-- **Pillar 2, Theorem 4C (`theorem_global_binj_zero_conservation_floor`):**
    Exact Shannon–Jaynes Universal Bit-Injection Conservation Law:
    for ANY horizon `k ≥ 1` and ANY finite joint probability law `p(a, d)` satisfying
    cylinder injectivity `p(a, d) ≤ 2^{-S(a)}` and mean valuation `ā ≤ log₂ 3`, the
    per-step bit-injection entropy rate `H(D) / k` satisfies
    `H(D) / k ≥ log₂ 3 * (1 - H₂(log₃ 2)) > 79 / 1000` bits/odd-step! -/
theorem theorem_global_binj_zero_conservation_floor
    {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (Sa : Finset (Fin k → ℕ+)) (Sd : Finset α) (p : (Fin k → ℕ+) → α → ℝ)
    (hp0 : ∀ a ∈ Sa, ∀ d ∈ Sd, 0 ≤ p a d)
    (hpsum : ∑ a ∈ Sa, ∑ d ∈ Sd, p a d = 1)
    (hinj : ∀ a ∈ Sa, ∀ d ∈ Sd, p a d ≤ ((2 : ℝ) ^ wordTotalSum a)⁻¹)
    (hmean : (∑ a ∈ Sa, ∑ d ∈ Sd, p a d * (wordTotalSum a : ℝ)) / (k : ℝ) ≤ log2 3) :
    log2 3 * (1 - binaryEntropy (Real.log 2 / Real.log 3)) ≤
      shannonEntropyBits Sd (fun d => ∑ a ∈ Sa, p a d) / (k : ℝ) ∧
    (79 / 1000 : ℝ) < shannonEntropyBits Sd (fun d => ∑ a ∈ Sa, p a d) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let pA : (Fin k → ℕ+) → ℝ := fun a => ∑ d ∈ Sd, p a d
  let pD : α → ℝ := fun d => ∑ a ∈ Sa, p a d
  have hpA0 : ∀ a ∈ Sa, 0 ≤ pA a := fun a ha => Finset.sum_nonneg fun d hd => hp0 a ha d hd
  have hpD0 : ∀ d ∈ Sd, 0 ≤ pD d := fun d hd => Finset.sum_nonneg fun a ha => hp0 a ha d hd
  have hpAsum : ∑ a ∈ Sa, pA a = 1 := hpsum
  have hpDsum : ∑ d ∈ Sd, pD d = 1 := by dsimp only [pD]; rw [Finset.sum_comm]; exact hpsum
  -- Step 1: Cylinder injectivity ⇒ `H(A, D) ≥ ∑ p(a, d) * S(a)`!
  have hHAD_ge : ∑ a ∈ Sa, ∑ d ∈ Sd, p a d * (wordTotalSum a : ℝ) ≤
      shannonEntropyBits (Sa ×ˢ Sd) (fun x => p x.1 x.2) := by
    unfold shannonEntropyBits
    rw [Finset.sum_product, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases h0 : p a d = 0
    · rw [ite_eq_left h0, h0, zero_mul, neg_zero]
    · rw [ite_eq_right h0]
      have hpos : 0 < p a d := lt_of_le_of_ne (hp0 a ha d hd) (Ne.symm h0)
      have hlog : log2 (p a d) ≤ -(wordTotalSum a : ℝ) := by
        unfold log2
        have h1 := Real.log_le_log hpos (hinj a ha d hd)
        rw [Real.log_inv, Real.log_pow] at h1
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [div_le_iff₀ hl2]; linarith
      nlinarith
  -- Step 2: Subadditivity `H(A, D) ≤ H(A) + H(D)` via Gibbs against `pA ⊗ pD`!
  have hsubadd : shannonEntropyBits (Sa ×ˢ Sd) (fun x => p x.1 x.2) ≤
      shannonEntropyBits Sa pA + shannonEntropyBits Sd pD := by
    let Sa' := Sa.filter (fun a => pA a ≠ 0)
    let Sd' := Sd.filter (fun d => pD d ≠ 0)
    have hp_zero_outside : ∀ a ∈ Sa, ∀ d ∈ Sd, (a ∉ Sa' ∨ d ∉ Sd') → p a d = 0 := by
      intro a ha d hd hnot
      rcases hnot with hna | hnd
      · have hpA0' : pA a = 0 := by simp only [Sa', Finset.mem_filter, not_and, not_not] at hna; exact hna ha
        have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun d' hd' => hp0 a ha d' hd')).mp hpA0'
        exact hsum0 d hd
      · have hpD0' : pD d = 0 := by simp only [Sd', Finset.mem_filter, not_and, not_not] at hnd; exact hnd hd
        have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a' ha' => hp0 a' ha' d hd)).mp hpD0'
        exact hsum0 a ha
    have hsum_sub : ∑ x ∈ Sa' ×ˢ Sd', p x.1 x.2 = 1 := by
      have htot : ∑ x ∈ Sa ×ˢ Sd, p x.1 x.2 = 1 := by rw [Finset.sum_product]; exact hpsum
      rw [← htot]
      refine Finset.sum_subset (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro ⟨a, d⟩ hmem hnot
      rw [Finset.mem_product] at hmem hnot
      exact hp_zero_outside a hmem.1 d hmem.2 (not_and_or.mp hnot)
    have hHAD_sub : shannonEntropyBits (Sa ×ˢ Sd) (fun x => p x.1 x.2) =
        shannonEntropyBits (Sa' ×ˢ Sd') (fun x => p x.1 x.2) := by
      unfold shannonEntropyBits; congr 1
      refine (Finset.sum_subset (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
      intro ⟨a, d⟩ hmem hnot
      rw [Finset.mem_product] at hmem hnot
      rw [ite_eq_left (hp_zero_outside a hmem.1 d hmem.2 (not_and_or.mp hnot))]
    have hq_pos : ∀ x ∈ Sa' ×ˢ Sd', 0 < pA x.1 * pD x.2 := fun ⟨a, d⟩ hx => by
      rw [Finset.mem_product] at hx
      have ha' := Finset.mem_filter.mp hx.1; have hd' := Finset.mem_filter.mp hx.2
      exact mul_pos (lt_of_le_of_ne (hpA0 a ha'.1) (Ne.symm ha'.2)) (lt_of_le_of_ne (hpD0 d hd'.1) (Ne.symm hd'.2))
    have hq_sum : ∑ x ∈ Sa' ×ˢ Sd', pA x.1 * pD x.2 ≤ 1 := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum]
      have h1 : ∑ a ∈ Sa', pA a ≤ 1 := by rw [← hpAsum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a ha _ => hpA0 a ha)
      have h2 : ∑ d ∈ Sd', pD d ≤ 1 := by rw [← hpDsum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d hd _ => hpD0 d hd)
      have h10 : 0 ≤ ∑ a ∈ Sa', pA a := Finset.sum_nonneg fun a ha => hpA0 a (Finset.mem_filter.mp ha).1
      have h20 : 0 ≤ ∑ d ∈ Sd', pD d := Finset.sum_nonneg fun d hd => hpD0 d (Finset.mem_filter.mp hd).1
      nlinarith
    have hgibbs := gibbs_nonneg_bits (Sa' ×ˢ Sd') (fun x => p x.1 x.2) (fun x => pA x.1 * pD x.2)
      (fun x hx => hp0 x.1 (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1 x.2 (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1)
      hsum_sub hq_pos hq_sum
    rw [hHAD_sub]
    refine hgibbs.trans (le_of_eq ?_)
    have hsplit : ∑ x ∈ Sa' ×ˢ Sd', (if p x.1 x.2 = 0 then (0 : ℝ) else p x.1 x.2 * log2 (pA x.1 * pD x.2)) =
        (∑ a ∈ Sa', pA a * log2 (pA a)) + (∑ d ∈ Sd', pD d * log2 (pD d)) := by
      have hterm : ∀ x ∈ Sa' ×ˢ Sd',
          (if p x.1 x.2 = 0 then (0 : ℝ) else p x.1 x.2 * log2 (pA x.1 * pD x.2)) =
          p x.1 x.2 * log2 (pA x.1) + p x.1 x.2 * log2 (pD x.2) := fun ⟨a, d⟩ hx => by
        rw [Finset.mem_product] at hx
        have ha' := Finset.mem_filter.mp hx.1; have hd' := Finset.mem_filter.mp hx.2
        have hpa : 0 < pA a := lt_of_le_of_ne (hpA0 a ha'.1) (Ne.symm ha'.2)
        have hpd : 0 < pD d := lt_of_le_of_ne (hpD0 d hd'.1) (Ne.symm hd'.2)
        by_cases h0 : p a d = 0
        · rw [ite_eq_left h0, h0]; simp
        · rw [ite_eq_right h0, log2_mul hpa hpd]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only; rw [← Finset.sum_mul]; congr 1
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => hp_zero_outside a (Finset.mem_filter.mp ha).1 d hd (Or.inr hnd)
      · rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun d hd => ?_
        dsimp only; rw [← Finset.sum_mul]; congr 1
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => hp_zero_outside a ha d (Finset.mem_filter.mp hd).1 (Or.inl hna)
    rw [hsplit, neg_add]
    unfold shannonEntropyBits
    congr 1
    · congr 1
      calc ∑ a ∈ Sa', pA a * log2 (pA a)
          = ∑ a ∈ Sa', (if pA a = 0 then (0 : ℝ) else pA a * log2 (pA a)) :=
            Finset.sum_congr rfl fun a ha => (ite_eq_right (Finset.mem_filter.mp ha).2).symm
        _ = ∑ a ∈ Sa, (if pA a = 0 then (0 : ℝ) else pA a * log2 (pA a)) :=
            Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => by
              have h0 : pA a = 0 := by simp only [Sa', Finset.mem_filter, not_and, not_not] at hna; exact hna ha
              exact ite_eq_left h0
    · congr 1
      calc ∑ d ∈ Sd', pD d * log2 (pD d)
          = ∑ d ∈ Sd', (if pD d = 0 then (0 : ℝ) else pD d * log2 (pD d)) :=
            Finset.sum_congr rfl fun d hd => (ite_eq_right (Finset.mem_filter.mp hd).2).symm
        _ = ∑ d ∈ Sd, (if pD d = 0 then (0 : ℝ) else pD d * log2 (pD d)) :=
            Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => by
              have h0 : pD d = 0 := by simp only [Sd', Finset.mem_filter, not_and, not_not] at hnd; exact hnd hd
              exact ite_eq_left h0
  -- Step 3: Jaynes MaxEnt upper bound on `H(A)` via Gibbs against i.i.d. `Geom(log₃ 2)`!
  set p₀ : ℝ := Real.log 2 / Real.log 3
  have hp₀0 : 0 < p₀ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hp₀1 : p₀ < 1 := (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have h1mp₀ : 0 < 1 - p₀ := by linarith
  have hq_sum_le1 : ∑ a ∈ Sa, wBiased p₀ a ≤ 1 := by
    calc ∑ a ∈ Sa, wBiased p₀ a ≤ ∑' a : Fin k → ℕ+, wBiased p₀ a :=
          Summable.sum_le_tsum Sa (fun a _ => wBiased_nonneg hp₀0 hp₀1 a) (summable_wBiased hp₀0 hp₀1 k)
      _ = 1 := tsum_wBiased_eq_one hp₀0 hp₀1 k
  have hHA_le : shannonEntropyBits Sa pA ≤
      -(k : ℝ) * log2 p₀ - ((∑ a ∈ Sa, pA a * (wordTotalSum a : ℝ)) - (k : ℝ)) * log2 (1 - p₀) := by
    have hg := gibbs_nonneg_bits Sa pA (wBiased p₀) hpA0 hpAsum (fun a _ => by
      unfold wBiased; exact mul_pos (pow_pos hp₀0 k) (pow_pos h1mp₀ _)) hq_sum_le1
    refine hg.trans (le_of_eq ?_)
    have hlogw : ∀ a : Fin k → ℕ+,
        log2 (wBiased p₀ a) = (k : ℝ) * log2 p₀ + ((wordTotalSum a : ℝ) - (k : ℝ)) * log2 (1 - p₀) := fun a => by
      unfold wBiased
      rw [log2_mul (pow_pos hp₀0 k) (pow_pos h1mp₀ _), log2_pow, log2_pow]
      have hge : k ≤ wordTotalSum a := wordTotalSum_ge_len a
      rw [Nat.cast_sub hge]
    have hrew : ∑ a ∈ Sa, (if pA a = 0 then (0 : ℝ) else pA a * log2 (wBiased p₀ a)) =
        (k : ℝ) * log2 p₀ + ((∑ a ∈ Sa, pA a * (wordTotalSum a : ℝ)) - (k : ℝ)) * log2 (1 - p₀) := by
      have h1 : ∀ a ∈ Sa, (if pA a = 0 then (0 : ℝ) else pA a * log2 (wBiased p₀ a)) =
          pA a * ((k : ℝ) * log2 p₀) + (pA a * (wordTotalSum a : ℝ) - pA a * (k : ℝ)) * log2 (1 - p₀) := fun a _ => by
        by_cases h0 : pA a = 0
        · rw [ite_eq_left h0, h0]; ring
        · rw [ite_eq_right h0, hlogw a]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, hpAsum, one_mul,
          ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hpAsum, one_mul]
    rw [hrew]; ring
  -- Step 4: Chain-rule subtraction + monotonicity at `ā ≤ log₂ 3`!
  set abar : ℝ := (∑ a ∈ Sa, ∑ d ∈ Sd, p a d * (wordTotalSum a : ℝ)) / (k : ℝ)
  have hS_eq : ∑ a ∈ Sa, pA a * (wordTotalSum a : ℝ) = (k : ℝ) * abar := by
    dsimp only [abar, pA]
    rw [mul_div_cancel₀ _ hk_pos.ne']
    refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  have hHD_ge : abar * (1 + log2 (1 - p₀)) + log2 p₀ - log2 (1 - p₀) ≤ shannonEntropyBits Sd pD / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hchain : (k : ℝ) * abar - (-(k : ℝ) * log2 p₀ - ((k : ℝ) * abar - (k : ℝ)) * log2 (1 - p₀)) ≤
        shannonEntropyBits Sd pD := by
      have h1 : (k : ℝ) * abar ≤ shannonEntropyBits (Sa ×ˢ Sd) (fun x => p x.1 x.2) := by
        dsimp only [abar]; rwa [mul_div_cancel₀ _ hk_pos.ne']
      rw [hS_eq] at hHA_le
      linarith
    linarith
  have hcoeff_neg : 1 + log2 (1 - p₀) ≤ 0 := by
    have h2l : 2 * (1 - p₀) ≤ 1 := by
      have hgt : (1 / 2 : ℝ) < p₀ := by
        dsimp only [p₀]; rw [div_lt_div_iff₀ (by norm_num) (Real.log_pos (by norm_num))]
        have h34 : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at h34; norm_num at h34; linarith
      linarith
    have hlog := Real.log_le_log (mul_pos (by norm_num) h1mp₀) h2l
    rw [Real.log_mul (by norm_num) h1mp₀.ne', Real.log_one] at hlog
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold log2
    rw [show 1 + Real.log (1 - p₀) / Real.log 2 = (Real.log 2 + Real.log (1 - p₀)) / Real.log 2 by
      field_simp [hl2_pos.ne']]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hl2_pos.le
  have hmono_a : log2 3 * (1 + log2 (1 - p₀)) + log2 p₀ - log2 (1 - p₀) ≤
      abar * (1 + log2 (1 - p₀)) + log2 p₀ - log2 (1 - p₀) := by
    have := mul_le_mul_of_nonpos_right hmean hcoeff_neg
    linarith
  have hident : log2 3 * (1 - binaryEntropy p₀) = log2 3 * (1 + log2 (1 - p₀)) + log2 p₀ - log2 (1 - p₀) := by
    unfold binaryEntropy
    have hmul : log2 3 * p₀ = 1 := by
      unfold log2; dsimp only [p₀]
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
      field_simp [hl2, hl3]
    calc log2 3 * (1 - -(p₀ * log2 p₀ + (1 - p₀) * log2 (1 - p₀)))
        = log2 3 + (log2 3 * p₀) * log2 p₀ + log2 3 * log2 (1 - p₀) - (log2 3 * p₀) * log2 (1 - p₀) := by ring
      _ = log2 3 + 1 * log2 p₀ + log2 3 * log2 (1 - p₀) - 1 * log2 (1 - p₀) := by rw [hmul]
      _ = _ := by ring
  have hmain : log2 3 * (1 - binaryEntropy p₀) ≤ shannonEntropyBits Sd pD / (k : ℝ) := by
    rw [hident]; exact hmono_a.trans hHD_ge
  exact ⟨hmain, lt_of_lt_of_le theorem_binj_floor_log2_three_gt hmain⟩

end Pillar2CrossingStepAndBinj

/-! ============================================================================================
## SECTION 3 (PILLAR 3): Half-2 `SOL` Clipped Linear Tilt, 3-Line Adjacent-Swap Linear `(H1)`,
## & Supercritical `q = 3` Obstruction II Zero-Float Bernstein Closure
============================================================================================ -/

section Pillar3SOLAndBernstein

/-- Global Clipped Linear Tilt `clipTilt X = max (1/2) (min (3/2) (1 - X))` (`Wave 260C` Thm 1A). -/
noncomputable def clipTilt (X : ℝ) : ℝ := max (1 / 2) (min (3 / 2) (1 - X))

/-- **Pillar 3, Theorem 5A (`theorem_clipped_linear_tilt_pointwise_bounds`):**
    Exact global range and quadratic bounds on `clipTilt X` and `(clipTilt X)⁻¹` for EVERY `X : ℝ`! -/
theorem theorem_clipped_linear_tilt_pointwise_bounds (X : ℝ) :
    1 / 2 ≤ clipTilt X ∧ clipTilt X ≤ 3 / 2 ∧
    clipTilt X ≤ 1 - X + X ^ 2 ∧
    (clipTilt X)⁻¹ ≤ 1 + X + 2 * X ^ 2 := by
  unfold clipTilt
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _), ?_, ?_⟩
  · -- `clipTilt X ≤ 1 - X + X^2`
    refine max_le ?_ ((min_le_right _ _).trans (by nlinarith [sq_nonneg X]))
    nlinarith [sq_nonneg (X - 1 / 2)]
  · -- `(clipTilt X)⁻¹ ≤ 1 + X + 2 * X^2`
    rcases le_total X (-1 / 2) with hlo | hmid1
    · have hmin : min (3 / 2 : ℝ) (1 - X) = 3 / 2 := min_eq_left (by linarith)
      have hmax : max (1 / 2 : ℝ) (3 / 2) = 3 / 2 := max_eq_right (by norm_num)
      rw [hmin, hmax]
      nlinarith [sq_nonneg (X + 1 / 4)]
    · rcases le_total X (1 / 2) with hmid2 | hhi
      · have hmin : min (3 / 2 : ℝ) (1 - X) = 1 - X := min_eq_right (by linarith)
        have hmax : max (1 / 2 : ℝ) (1 - X) = 1 - X := max_eq_right (by linarith)
        rw [hmin, hmax]
        have hpos : 0 < 1 - X := by linarith
        rw [inv_le_iff_one_le_mul₀ hpos]
        have hid : (1 + X + 2 * X ^ 2) * (1 - X) - 1 = X ^ 2 * (1 - 2 * X) := by ring
        nlinarith [sq_nonneg X]
      · have hmin : min (3 / 2 : ℝ) (1 - X) = 1 - X := min_eq_right (by linarith)
        have hmax : max (1 / 2 : ℝ) (1 - X) = 1 / 2 := max_eq_left (by linarith)
        rw [hmin, hmax]
        nlinarith

private noncomputable abbrev eR_w261 (t : ℝ) : ℂ :=
  Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal t

private lemma sum_cos_two_pow_eq_zero {L : ℕ} {k : ℤ} (hk : ¬ ((2 ^ L : ℕ) : ℤ) ∣ k) (α : ℝ) :
    ∑ r ∈ Finset.range (2 ^ L), Real.cos (2 * Real.pi * (k : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) = 0 := by
  set N : ℕ := 2 ^ L
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  set ζ : ℂ := eR_w261 ((k : ℝ) / (N : ℝ))
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ] at h1; unfold eR_w261 Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hre : 2 * Real.pi * ((k : ℝ) / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      have h2 : (((2 * Real.pi * ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
          ((((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        push_cast at hm ⊢; linear_combination hm
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
    have hdiv : (k : ℝ) / (N : ℝ) = (m : ℝ) :=
      mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linarith)
    have hkm : (k : ℝ) = (N : ℝ) * (m : ℝ) := by linarith [(div_eq_iff hNpos.ne').mp hdiv]
    exact hk ⟨m, by exact_mod_cast hkm⟩
  have hpow : ∀ r : ℕ, eR_w261 ((k : ℝ) * (r : ℝ) / (N : ℝ)) = ζ ^ r := fun r => by
    dsimp only [ζ]; unfold eR_w261 Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζN : ζ ^ N = 1 := by
    rw [← hpow N]
    have hd : (k : ℝ) * (N : ℝ) / (N : ℝ) = 0 + (k : ℤ) := by field_simp [hNpos.ne']; ring
    rw [hd]; exact (eReal_add_int 0 k).trans eReal_zero
  have hcsum : ∑ r ∈ Finset.range N, eR_w261 ((k : ℝ) * (α + (r : ℝ) / (N : ℝ))) = 0 := by
    have hfac : ∀ r : ℕ, eR_w261 ((k : ℝ) * (α + (r : ℝ) / (N : ℝ))) = eR_w261 ((k : ℝ) * α) * ζ ^ r := fun r => by
      rw [← hpow r, ← eReal_add]; congr 1; ring
    simp_rw [hfac, ← Finset.mul_sum, geom_sum_eq hζ_ne1, hζN, sub_self, zero_div, mul_zero]
  have hre : ∀ r : ℕ, Real.cos (2 * Real.pi * (k : ℝ) * (α + (r : ℝ) / (N : ℝ))) =
      (eR_w261 ((k : ℝ) * (α + (r : ℝ) / (N : ℝ)))).re := fun r => by
    unfold eR_w261 Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
    have h1 : (2 : ℂ) * ↑Real.pi * Complex.I * ↑((k : ℝ) * (α + (r : ℝ) / (N : ℝ))) =
        ↑(2 * Real.pi * (k : ℝ) * (α + (r : ℝ) / (N : ℝ))) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_ofReal_mul_I_re]
  have hsum_re : (∑ r ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))) =
      (∑ r ∈ Finset.range N, eR_w261 ((k : ℝ) * (α + (r : ℝ) / (N : ℝ)))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hN2 : ((N : ℝ)) = (2 : ℝ) ^ L := by dsimp only [N]; push_cast; rfl
    rw [← hN2]; exact hre r
  rw [hsum_re, hcsum, Complex.zero_re]

/-- **Pillar 3, Theorem 5B (`theorem_clipped_tilt_zero_resonance_expectation`):**
    Exact discrete zero-resonance inverse-tilt expectation bound:
    for ANY `L ≥ 1`, ANY `F ⊆ [1, 2^(L-1) - 1]`, ANY `ε : ℝ` (with ZERO cap on `ε * F.card`!),
    and EVERY `α : ℝ`:
    `2^{-L} * ∑_{r < 2^L} (clipTilt (ε * ∑_{f ∈ F} cos(2π f (α + r / 2^L))))⁻¹ ≤ 1 + ε^2 * F.card`! -/
theorem theorem_clipped_tilt_zero_resonance_expectation
    (L : ℕ) (hL : 1 ≤ L) (F : Finset ℕ) (hF : ∀ f ∈ F, 1 ≤ f ∧ f ≤ 2 ^ (L - 1) - 1)
    (ε α : ℝ) :
    ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
      (clipTilt (ε * ∑ f ∈ F, Real.cos (2 * Real.pi * (f : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))))⁻¹ ≤
      1 + ε ^ 2 * (F.card : ℝ) := by
  have h2L_eq : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  let H : ℕ → ℝ := fun r => ∑ f ∈ F, Real.cos (2 * Real.pi * (f : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))
  have hpt : ∀ r ∈ Finset.range (2 ^ L), (clipTilt (ε * H r))⁻¹ ≤ 1 + ε * H r + 2 * ε ^ 2 * (H r) ^ 2 := fun r _ => by
    have h := (theorem_clipped_linear_tilt_pointwise_bounds (ε * H r)).2.2.2
    linarith [show 2 * (ε * H r) ^ 2 = 2 * ε ^ 2 * (H r) ^ 2 by ring]
  have hsum1 : ∑ r ∈ Finset.range (2 ^ L), H r = 0 := by
    dsimp only [H]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f hf => ?_
    obtain ⟨hf1, hf2⟩ := hF f hf
    have hnot : ¬ ((2 ^ L : ℕ) : ℤ) ∣ (f : ℤ) := by
      intro hd; have hnat := Int.natCast_dvd_natCast.mp hd
      have hle := Nat.le_of_dvd (by omega) hnat; omega
    simpa using sum_cos_two_pow_eq_zero hnot α
  have hsum2 : ∑ r ∈ Finset.range (2 ^ L), (H r) ^ 2 = (2 : ℝ) ^ L * ((1 / 2 : ℝ) * (F.card : ℝ)) := by
    have hsq : ∀ r : ℕ, (H r) ^ 2 =
        (1 / 2 : ℝ) * ∑ f₁ ∈ F, ∑ f₂ ∈ F,
          (Real.cos (2 * Real.pi * (((f₁ : ℤ) - (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) +
           Real.cos (2 * Real.pi * (((f₁ : ℤ) + (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))) := fun r => by
      dsimp only [H]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      have hcos : Real.cos (2 * Real.pi * (f₁ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) *
            Real.cos (2 * Real.pi * (f₂ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) =
          (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (f₁ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) -
              2 * Real.pi * (f₂ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) +
            Real.cos (2 * Real.pi * (f₁ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) +
              2 * Real.pi * (f₂ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))) := by
        linarith [Real.cos_add (2 * Real.pi * (f₁ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))
          (2 * Real.pi * (f₂ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)),
          Real.cos_sub (2 * Real.pi * (f₁ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))
          (2 * Real.pi * (f₂ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))]
      rw [hcos]
      have ha : 2 * Real.pi * (f₁ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) -
            2 * Real.pi * (f₂ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) =
          2 * Real.pi * (((f₁ : ℤ) - (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) := by push_cast; ring
      have hb : 2 * Real.pi * (f₁ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) +
            2 * Real.pi * (f₂ : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) =
          2 * Real.pi * (((f₁ : ℤ) + (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L) := by push_cast; ring
      rw [ha, hb]
    simp_rw [hsq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∑ f₁ ∈ F, ∑ r ∈ Finset.range (2 ^ L), ∑ f₂ ∈ F,
          (Real.cos (2 * Real.pi * (((f₁ : ℤ) - (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) +
           Real.cos (2 * Real.pi * (((f₁ : ℤ) + (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))) =
        (F.card : ℝ) * (2 : ℝ) ^ L := by
      have hterm : ∀ f₁ ∈ F, ∑ r ∈ Finset.range (2 ^ L), ∑ f₂ ∈ F,
            (Real.cos (2 * Real.pi * (((f₁ : ℤ) - (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) +
             Real.cos (2 * Real.pi * (((f₁ : ℤ) + (f₂ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L))) =
          (2 : ℝ) ^ L := fun f₁ hf₁ => by
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single f₁]
        · rw [Finset.sum_add_distrib]
          have hdiag : ∑ r ∈ Finset.range (2 ^ L),
              Real.cos (2 * Real.pi * (((f₁ : ℤ) - (f₁ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) = (2 : ℝ) ^ L := by
            simp [Finset.sum_const]
          have hadd : ∑ r ∈ Finset.range (2 ^ L),
              Real.cos (2 * Real.pi * (((f₁ : ℤ) + (f₁ : ℤ) : ℤ) : ℝ) * (α + (r : ℝ) / (2 : ℝ) ^ L)) = 0 := by
            obtain ⟨h1, h2⟩ := hF f₁ hf₁
            have hnot : ¬ ((2 ^ L : ℕ) : ℤ) ∣ ((f₁ : ℤ) + (f₁ : ℤ)) := by
              intro ⟨m, hm⟩
              have h1z : (2 : ℤ) ≤ (f₁ : ℤ) + (f₁ : ℤ) := by omega
              have h2z : (f₁ : ℤ) + (f₁ : ℤ) < ((2 ^ L : ℕ) : ℤ) := by
                have : 2 * f₁ < 2 ^ L := by
                  have hpos : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow _ 2 (by decide)
                  omega
                omega
              have hm1 : 1 ≤ m := by nlinarith
              have : ((2 ^ L : ℕ) : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) * m := by nlinarith
              omega
            exact sum_cos_two_pow_eq_zero hnot α
          rw [hdiag, hadd, add_zero]
        · intro f₂ hf₂ hne
          rw [Finset.sum_add_distrib]
          obtain ⟨h1a, h1b⟩ := hF f₁ hf₁
          obtain ⟨h2a, h2b⟩ := hF f₂ hf₂
          have hpos : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow _ 2 (by decide)
          have hnot_sub : ¬ ((2 ^ L : ℕ) : ℤ) ∣ ((f₁ : ℤ) - (f₂ : ℤ)) := by
            intro ⟨m, hm⟩
            have hlt : |((f₁ : ℤ) - (f₂ : ℤ))| < ((2 ^ L : ℕ) : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            have hm0 : m = 0 := by
              by_contra hmne
              have habs : 1 ≤ |m| := Int.one_le_abs hmne
              have : ((2 ^ L : ℕ) : ℤ) ≤ |((2 ^ L : ℕ) : ℤ) * m| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
                nlinarith
              rw [← hm] at this; linarith
            rw [hm0, mul_zero] at hm; exact hne (by omega)
          have hnot_add : ¬ ((2 ^ L : ℕ) : ℤ) ∣ ((f₁ : ℤ) + (f₂ : ℤ)) := by
            intro ⟨m, hm⟩
            have h1z : (2 : ℤ) ≤ (f₁ : ℤ) + (f₂ : ℤ) := by omega
            have h2z : (f₁ : ℤ) + (f₂ : ℤ) < ((2 ^ L : ℕ) : ℤ) := by omega
            have hm1 : 1 ≤ m := by nlinarith
            have : ((2 ^ L : ℕ) : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) * m := by nlinarith
            omega
          rw [sum_cos_two_pow_eq_zero hnot_sub α, sum_cos_two_pow_eq_zero hnot_add α, add_zero]
        · intro h; exact absurd hf₁ h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hinner]; ring
  calc ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), (clipTilt (ε * H r))⁻¹
      ≤ ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), (1 + ε * H r + 2 * ε ^ 2 * (H r) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = ((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ L + ε * (∑ r ∈ Finset.range (2 ^ L), H r) +
          2 * ε ^ 2 * (∑ r ∈ Finset.range (2 ^ L), (H r) ^ 2)) := by
        congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]; push_cast; ring
    _ = 1 + ε ^ 2 * (F.card : ℝ) := by
        rw [hsum1, hsum2, mul_zero, add_zero]
        field_simp [(by positivity : (2 : ℝ) ^ L ≠ 0)]

/-! ### Half-2 `SOL` Adjacent-Swap 3-Line Unconditional Linear `(H1)` (`Wave 260C` Thm 1A(2)) -/

/-- Number of `true` bits strictly before index `i` in `w : Fin L → Bool`. -/
def solPopBefore {L : ℕ} (w : Fin L → Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j.val < i.val ∧ w j = true)).card

/-- Total popcount (number of `true` bits) of `w : Fin L → Bool`. -/
def solPopcount {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => w j = true)).card

/-- Exact `L`-step `SOL` walk phase `solWalkE L w = ∑_{i : w i = true} 2^(L - 1 - i) * 3^(popBefore w i)`. -/
def solWalkE (L : ℕ) (w : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if w i then 2 ^ (L - 1 - i.val) * 3 ^ (solPopBefore w i) else 0

/-- Exact `L`-step `SOL` Fourier coefficient `solMuHat L f = 2^{-L} * #{(w, w') : |w| = |w'|, E(w') = E(w) + f}`. -/
noncomputable def solMuHat (L f : ℕ) : ℝ :=
  ((2 : ℝ) ^ L)⁻¹ *
    ((Finset.univ.filter (fun p : (Fin L → Bool) × (Fin L → Bool) =>
      solPopcount p.1 = solPopcount p.2 ∧ solWalkE L p.2 = solWalkE L p.1 + f)).card : ℝ)

/-- **Pillar 3, Theorem 6A (`theorem_sol_adjacent_swap_pointwise_lb`):**
    Exact 3-line adjacent-swap lower bound: for EVERY `L, k, q` with `k + 2 ≤ L` and
    `q ≤ L - 2 - k`,
    `solMuHat L (2^k * 3^q) ≥ (1 / 4) * Nat.choose (L - 2 - k) q / 2^(L - 2 - k)`! -/
theorem theorem_sol_adjacent_swap_pointwise_lb (L k q : ℕ) (hk : k + 2 ≤ L) (_hq : q ≤ L - 2 - k) :
    (1 / 4 : ℝ) * (Nat.choose (L - 2 - k) q : ℝ) / (2 : ℝ) ^ (L - 2 - k) ≤
      solMuHat L (2 ^ k * 3 ^ q) := by
  let i₀ : Fin L := ⟨L - 2 - k, by omega⟩
  let i₁ : Fin L := ⟨L - 1 - k, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp only [i₀, i₁] at this; omega
  let good : Finset (Fin L → Bool) :=
    Finset.univ.filter fun w => w i₀ = false ∧ w i₁ = true ∧ solPopBefore w i₀ = q
  let swapAdj : (Fin L → Bool) → (Fin L → Bool) := fun w j =>
    if j = i₀ then true else if j = i₁ then false else w j
  -- Map `w ↦ (w, swapAdj w)` injectively into the Fourier pair set!
  have hmaps : ∀ w ∈ good,
      (w, swapAdj w) ∈ Finset.univ.filter (fun p : (Fin L → Bool) × (Fin L → Bool) =>
        solPopcount p.1 = solPopcount p.2 ∧ solWalkE L p.2 = solWalkE L p.1 + 2 ^ k * 3 ^ q) := by
    intro w hw
    obtain ⟨hw0, hw1, hpopq⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · -- Popcount preserved: `swapAdj w` replaces `{i₁}` with `{i₀}` inside the `true`-set!
      unfold solPopcount
      let rest := Finset.univ.filter (fun j : Fin L => j ≠ i₀ ∧ j ≠ i₁ ∧ w j = true)
      have hs1 : Finset.univ.filter (fun j : Fin L => w j = true) = insert i₁ rest := by
        ext j; simp only [rest, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        constructor
        · intro hj
          by_cases h1 : j = i₁
          · exact Or.inl h1
          · refine Or.inr ⟨?_, h1, hj⟩
            intro h0; subst h0; rw [hw0] at hj; exact Bool.false_ne_true hj
        · rintro (rfl | ⟨_, _, hj⟩); exact hw1; exact hj
      have hs2 : Finset.univ.filter (fun j : Fin L => swapAdj w j = true) = insert i₀ rest := by
        ext j; simp only [rest, swapAdj, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases h0 : j = i₀
        · subst h0; simp
        · by_cases h1 : j = i₁
          · subst h1; simp [hi₀₁.symm]
          · simp [h0, h1]
      have hni1 : i₁ ∉ rest := by simp [rest]
      have hni0 : i₀ ∉ rest := by simp [rest]
      rw [hs1, hs2, Finset.card_insert_of_notMem hni1, Finset.card_insert_of_notMem hni0]
    · -- Exact phase shift `solWalkE L (swapAdj w) = solWalkE L w + 2^k * 3^q`!
      have hpb_eq : ∀ j : Fin L, j ≠ i₀ → j ≠ i₁ → solPopBefore (swapAdj w) j = solPopBefore w j := by
        intro j hj0 hj1
        unfold solPopBefore
        by_cases hlt : j.val < i₀.val
        · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapAdj]
          constructor <;> rintro ⟨hm, hw'⟩
          · have hm0 : m ≠ i₀ := fun h => by subst h; omega
            have hm1 : m ≠ i₁ := fun h => by subst h; dsimp only [i₀, i₁] at *; omega
            rw [ite_eq_right hm0, ite_eq_right hm1] at hw'; exact ⟨hm, hw'⟩
          · have hm0 : m ≠ i₀ := fun h => by subst h; omega
            have hm1 : m ≠ i₁ := fun h => by subst h; dsimp only [i₀, i₁] at *; omega
            rw [ite_eq_right hm0, ite_eq_right hm1]; exact ⟨hm, hw'⟩
        · have hgt : i₁.val < j.val := by
            have h0v : j.val ≠ i₀.val := fun h => hj0 (Fin.ext h)
            have h1v : j.val ≠ i₁.val := fun h => hj1 (Fin.ext h)
            dsimp only [i₀, i₁] at *; omega
          let rest := Finset.univ.filter (fun m : Fin L => m.val < j.val ∧ m ≠ i₀ ∧ m ≠ i₁ ∧ w m = true)
          have h1 : Finset.univ.filter (fun m : Fin L => m.val < j.val ∧ w m = true) = insert i₁ rest := by
            ext m; simp only [rest, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hm, hwm⟩
              by_cases h1' : m = i₁
              · exact Or.inl h1'
              · refine Or.inr ⟨hm, ?_, h1', hwm⟩
                intro h0'; subst h0'; rw [hw0] at hwm; exact Bool.false_ne_true hwm
            · rintro (rfl | ⟨hm, _, _, hwm⟩); exact ⟨hgt, hw1⟩; exact ⟨hm, hwm⟩
          have h2 : Finset.univ.filter (fun m : Fin L => m.val < j.val ∧ swapAdj w m = true) = insert i₀ rest := by
            ext m; simp only [rest, swapAdj, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
            by_cases h0' : m = i₀
            · subst h0'; have : i₀.val < j.val := by dsimp only [i₀, i₁] at *; omega
              simp [this]
            · by_cases h1' : m = i₁
              · subst h1'; simp [hi₀₁.symm]
              · simp [h0', h1']
          have hni1 : i₁ ∉ rest := by simp [rest]
          have hni0 : i₀ ∉ rest := by simp [rest]
          rw [h1, h2, Finset.card_insert_of_notMem hni1, Finset.card_insert_of_notMem hni0]
      have hpb_i0 : solPopBefore (swapAdj w) i₀ = q := by
        rw [← hpopq]; unfold solPopBefore; congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapAdj]
        constructor <;> rintro ⟨hm, hwm⟩
        · have hm0 : m ≠ i₀ := fun h => by subst h; omega
          have hm1 : m ≠ i₁ := fun h => by subst h; dsimp only [i₀, i₁] at *; omega
          rw [ite_eq_right hm0, ite_eq_right hm1] at hwm; exact ⟨hm, hwm⟩
        · have hm0 : m ≠ i₀ := fun h => by subst h; omega
          have hm1 : m ≠ i₁ := fun h => by subst h; dsimp only [i₀, i₁] at *; omega
          rw [ite_eq_right hm0, ite_eq_right hm1]; exact ⟨hm, hwm⟩
      have hpb_i1 : solPopBefore w i₁ = q := by
        rw [← hpopq]; unfold solPopBefore; congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hm, hwm⟩
        · have hm0 : m ≠ i₀ := fun h => by subst h; rw [hw0] at hwm; exact Bool.false_ne_true hwm
          have hlt0 : m.val < i₀.val := by
            have : m.val ≠ i₀.val := fun h => hm0 (Fin.ext h)
            dsimp only [i₀, i₁] at *; omega
          exact ⟨hlt0, hwm⟩
        · exact ⟨by dsimp only [i₀, i₁] at *; omega, hwm⟩
      let pair : Finset (Fin L) := {i₀, i₁}
      dsimp only; unfold solWalkE
      rw [← Finset.sum_sdiff (Finset.subset_univ pair),
          ← Finset.sum_sdiff (Finset.subset_univ pair)]
      have hrest_eq : ∑ i ∈ Finset.univ \ pair, (if swapAdj w i then 2 ^ (L - 1 - i.val) * 3 ^ solPopBefore (swapAdj w) i else 0) =
          ∑ i ∈ Finset.univ \ pair, (if w i then 2 ^ (L - 1 - i.val) * 3 ^ solPopBefore w i else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnot : j ≠ i₀ ∧ j ≠ i₁ := by
          simp only [pair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact hj.2
        have hsw : swapAdj w j = w j := by dsimp only [swapAdj]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2]
        rw [hsw, hpb_eq j hnot.1 hnot.2]
      rw [hrest_eq]
      have hpair_sw : ∑ i ∈ pair, (if swapAdj w i then 2 ^ (L - 1 - i.val) * 3 ^ solPopBefore (swapAdj w) i else 0) =
          2 ^ (k + 1) * 3 ^ q := by
        simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hi₀₁), Finset.sum_singleton]
        have hs0 : swapAdj w i₀ = true := by simp [swapAdj]
        have hs1 : swapAdj w i₁ = false := by simp [swapAdj, hi₀₁.symm]
        rw [hs0, hs1, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, add_zero, hpb_i0]
        congr 2; dsimp only [i₀]; omega
      have hpair_w : ∑ i ∈ pair, (if w i then 2 ^ (L - 1 - i.val) * 3 ^ solPopBefore w i else 0) =
          2 ^ k * 3 ^ q := by
        simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hi₀₁), Finset.sum_singleton]
        rw [hw0, hw1, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, zero_add, hpb_i1]
        congr 2; dsimp only [i₁]; omega
      rw [hpair_sw, hpair_w, pow_succ']; ring
  -- Count `good.card = Nat.choose (L - 2 - k) q * 2 ^ k` via bijection with `(prefix subset of size q, suffix bits)`!
  have hcard_good : good.card = Nat.choose (L - 2 - k) q * 2 ^ k := by
    let P := (Finset.univ : Finset (Fin (L - 2 - k))).powersetCard q
    let S := (Finset.univ : Finset (Fin k → Bool))
    have hcard_PS : (P ×ˢ S).card = Nat.choose (L - 2 - k) q * 2 ^ k := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← hcard_PS]
    refine Finset.card_bij (fun w _ =>
      (Finset.univ.filter (fun j : Fin (L - 2 - k) => w ⟨j.val, by omega⟩ = true),
       fun j : Fin k => w ⟨L - k + j.val, by omega⟩)) ?_ ?_ ?_
    · intro w hw
      obtain ⟨_, _, hpopq⟩ := (Finset.mem_filter.mp hw).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [← hpopq]; unfold solPopBefore
      refine Finset.card_bij (fun j _ => (⟨j.val, by omega⟩ : Fin L)) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by dsimp only [i₀]; omega, hj⟩
      · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact ⟨⟨m.val, by dsimp only [i₀] at hm; exact hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩, rfl⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨h10, h11, _⟩ := (Finset.mem_filter.mp hw₁).2
      obtain ⟨h20, h21, _⟩ := (Finset.mem_filter.mp hw₂).2
      have hP : Finset.univ.filter (fun m : Fin (L - 2 - k) => w₁ ⟨m.val, by omega⟩ = true) =
          Finset.univ.filter (fun m : Fin (L - 2 - k) => w₂ ⟨m.val, by omega⟩ = true) := congrArg Prod.fst heq
      have hS := congrArg Prod.snd heq
      ext j
      by_cases hlt : j.val < L - 2 - k
      · have hmem : (⟨j.val, hlt⟩ : Fin (L - 2 - k)) ∈
            Finset.univ.filter (fun m : Fin (L - 2 - k) => w₁ ⟨m.val, by omega⟩ = true) ↔
            (⟨j.val, hlt⟩ : Fin (L - 2 - k)) ∈
            Finset.univ.filter (fun m : Fin (L - 2 - k) => w₂ ⟨m.val, by omega⟩ = true) := by rw [hP]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hw1 : w₁ j <;> cases hw2 : w₂ j <;> simp_all
      · by_cases hj0 : j = i₀
        · subst hj0; rw [h10, h20]
        · by_cases hj1 : j = i₁
          · subst hj1; rw [h11, h21]
          · have hge : L - k ≤ j.val := by
              have h0v : j.val ≠ L - 2 - k := fun h => hj0 (Fin.ext h)
              have h1v : j.val ≠ L - 1 - k := fun h => hj1 (Fin.ext h)
              omega
            have hjlt : j.val < L := j.isLt
            have h := congrFun hS ⟨j.val - (L - k), by omega⟩
            dsimp only at h
            have hidx : (⟨L - k + (j.val - (L - k)), by omega⟩ : Fin L) = j := Fin.ext (by dsimp only; omega)
            rwa [hidx] at h
    · rintro ⟨A, s⟩ hAS
      obtain ⟨hA, _⟩ := Finset.mem_product.mp hAS
      obtain ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hA
      let w : Fin L → Bool := fun j =>
        if h : j.val < L - 2 - k then decide (⟨j.val, h⟩ ∈ A)
        else if j = i₀ then false
        else if j = i₁ then true
        else if h2 : L - k ≤ j.val then s ⟨j.val - (L - k), by omega⟩
        else false
      have hw_mem : w ∈ good := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · dsimp only [w]; rw [dite_eq_right (by dsimp only [i₀]; omega), ite_eq_left rfl]
        · dsimp only [w]; rw [dite_eq_right (by dsimp only [i₁]; omega), ite_eq_right hi₀₁.symm, ite_eq_left rfl]
        · unfold solPopBefore; rw [← hAcard]
          refine Finset.card_bij (fun j hj => (⟨j.val, by
            have hlt' : j.val < i₀.val := (Finset.mem_filter.mp hj).2.1
            dsimp only [i₀] at hlt'; exact hlt'⟩ : Fin (L - 2 - k))) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            dsimp only [w] at hj; rw [dite_eq_left (by dsimp only [i₀] at hj; exact hj.1)] at hj
            exact of_decide_eq_true hj.2
          · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
          · intro m hm
            refine ⟨⟨m.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₀]; exact m.2, ?_⟩, rfl⟩
            dsimp only [w]; rw [dite_eq_left m.2]; exact decide_eq_true hm
      refine ⟨w, hw_mem, Prod.ext ?_ ?_⟩
      · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [dite_eq_left m.2]; exact decide_eq_true_iff
      · ext m; dsimp only [w]
        have h1 : ¬ L - k + m.val < L - 2 - k := by omega
        have h2 : (⟨L - k + m.val, by omega⟩ : Fin L) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp only [i₀] at this; omega
        have h3 : (⟨L - k + m.val, by omega⟩ : Fin L) ≠ i₁ := fun h => by
          have := congrArg Fin.val h; dsimp only [i₁] at this; omega
        have h4 : L - k ≤ L - k + m.val := by omega
        rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_left h4]
        congr 1; exact Fin.ext (by dsimp only; omega)
  have hcard_le : good.card ≤ (Finset.univ.filter (fun p : (Fin L → Bool) × (Fin L → Bool) =>
      solPopcount p.1 = solPopcount p.2 ∧ solWalkE L p.2 = solWalkE L p.1 + 2 ^ k * 3 ^ q)).card := by
    have hinj : Function.Injective (fun w : Fin L → Bool => (w, swapAdj w)) := fun a b h => congrArg Prod.fst h
    rw [← Finset.card_image_of_injective good hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  unfold solMuHat
  have hcard_r : ((Nat.choose (L - 2 - k) q * 2 ^ k : ℕ) : ℝ) ≤
      ((Finset.univ.filter (fun p : (Fin L → Bool) × (Fin L → Bool) =>
        solPopcount p.1 = solPopcount p.2 ∧ solWalkE L p.2 = solWalkE L p.1 + 2 ^ k * 3 ^ q)).card : ℝ) := by
    rw [← hcard_good]; exact_mod_cast hcard_le
  have hpow : (2 : ℝ) ^ L = 4 * (2 : ℝ) ^ k * (2 : ℝ) ^ (L - 2 - k) := by
    have hL : L = 2 + k + (L - 2 - k) := by omega
    conv_lhs => rw [hL, pow_add, pow_add]; norm_num
  calc (1 / 4 : ℝ) * (Nat.choose (L - 2 - k) q : ℝ) / (2 : ℝ) ^ (L - 2 - k)
      = ((2 : ℝ) ^ L)⁻¹ * ((Nat.choose (L - 2 - k) q * 2 ^ k : ℕ) : ℝ) := by
        rw [hpow]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ (L - 2 - k) ≠ 0)]
    _ ≤ ((2 : ℝ) ^ L)⁻¹ * _ := mul_le_mul_of_nonneg_left hcard_r (by positivity)

/-- Zero-resonance adjacent-swap frequency set `solF2 L = {2^k * 3^q | k < L / 2, q ≤ (L - 2 - k) / 2}`. -/
def solF2 (L : ℕ) : Finset ℕ :=
  (Finset.range (L / 2)).biUnion fun k =>
    (Finset.range ((L - 2 - k) / 2 + 1)).image fun q => 2 ^ k * 3 ^ q

private lemma two_pow_mul_three_pow_inj {k₁ q₁ k₂ q₂ : ℕ} (h : 2 ^ k₁ * 3 ^ q₁ = 2 ^ k₂ * 3 ^ q₂) :
    k₁ = k₂ ∧ q₁ = q₂ := by
  have hk : k₁ = k₂ := by
    have h21 : (2 ^ k₁ * 3 ^ q₁).factorization 2 = k₁ := by
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), add_zero]
    have h22 : (2 ^ k₂ * 3 ^ q₂).factorization 2 = k₂ := by
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), add_zero]
    rw [← h21, h, h22]
  subst hk
  have h3 : 3 ^ q₁ = 3 ^ q₂ := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k₁) h
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) h3⟩

private lemma half_binomial_sum_ge (m : ℕ) :
    (2 : ℝ) ^ m / 2 ≤ ∑ q ∈ Finset.range (m / 2 + 1), (Nat.choose m q : ℝ) := by
  have htot : ∑ q ∈ Finset.range (m + 1), (Nat.choose m q : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  have hsym : ∑ q ∈ Finset.Ico (m / 2 + 1) (m + 1), (Nat.choose m q : ℝ) ≤
      ∑ q ∈ Finset.range (m / 2 + 1), (Nat.choose m q : ℝ) := by
    have h1 : ∑ q ∈ Finset.Ico (m / 2 + 1) (m + 1), (Nat.choose m q : ℝ) =
        ∑ q ∈ Finset.Ico (m / 2 + 1) (m + 1), (Nat.choose m (m - q) : ℝ) :=
      Finset.sum_congr rfl fun q hq => by rw [Nat.choose_symm (by have := (Finset.mem_Ico.mp hq).2; omega)]
    rw [h1]
    let img := (Finset.Ico (m / 2 + 1) (m + 1)).image (fun q => m - q)
    have hinj : Set.InjOn (fun q => m - q) (Finset.Ico (m / 2 + 1) (m + 1) : Set ℕ) := fun a ha b hb h => by
      have ha' := (Finset.mem_Ico.mp ha).2; have hb' := (Finset.mem_Ico.mp hb).2; dsimp only at h; omega
    have hsub : img ⊆ Finset.range (m / 2 + 1) := by
      intro x hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hq ⊢; omega
    have himg : ∑ x ∈ img, (Nat.choose m x : ℝ) = ∑ q ∈ Finset.Ico (m / 2 + 1) (m + 1), (Nat.choose m (m - q) : ℝ) :=
      Finset.sum_image hinj
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hsp : ∑ q ∈ Finset.range (m + 1), (Nat.choose m q : ℝ) =
      (∑ q ∈ Finset.range (m / 2 + 1), (Nat.choose m q : ℝ)) +
      (∑ q ∈ Finset.Ico (m / 2 + 1) (m + 1), (Nat.choose m q : ℝ)) := by
    have hunion : Finset.range (m + 1) = Finset.range (m / 2 + 1) ∪ Finset.Ico (m / 2 + 1) (m + 1) := by
      ext q; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun q h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  linarith

/-- **Pillar 3, Theorem 6B (`theorem_sol_adjacent_swap_linear_H1`):**
    Unconditional zero-resonance admissibility `solF2 L ⊆ [1, 2^(L-1) - 1]` AND
    unconditional linear `(H1)` lower bound `γ_Haar(L; F_2) ≥ L / 20` for ALL `L ≥ 20`! -/
theorem theorem_sol_adjacent_swap_linear_H1 (L : ℕ) (hL : 20 ≤ L) :
    (∀ f ∈ solF2 L, 1 ≤ f ∧ f ≤ 2 ^ (L - 1) - 1) ∧
    (L : ℝ) / 20 ≤ ∑ f ∈ solF2 L, solMuHat L f := by
  constructor
  · intro f hf
    obtain ⟨k, hk, hf'⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf'
    have hk' : k < L / 2 := Finset.mem_range.mp hk
    have hq' : q ≤ (L - 2 - k) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    refine ⟨Nat.mul_pos (by positivity) (by positivity), ?_⟩
    have hlt : 2 ^ k * 3 ^ q < 2 ^ (L - 1) := by
      calc 2 ^ k * 3 ^ q ≤ 2 ^ k * 4 ^ q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) q)
        _ = 2 ^ k * 2 ^ (2 * q) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        _ = 2 ^ (k + 2 * q) := (pow_add 2 k (2 * q)).symm
        _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        _ < 2 ^ (L - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · unfold solF2
    have hdisj : Set.PairwiseDisjoint (Finset.range (L / 2) : Set ℕ)
        (fun k => (Finset.range ((L - 2 - k) / 2 + 1)).image fun q => 2 ^ k * 3 ^ q) := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun f h1 h2 => ?_
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨q₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (two_pow_mul_three_pow_inj heq.symm).1
    rw [Finset.sum_biUnion hdisj]
    have hinner : ∀ k ∈ Finset.range (L / 2),
        (1 / 8 : ℝ) ≤ ∑ f ∈ (Finset.range ((L - 2 - k) / 2 + 1)).image (fun q => 2 ^ k * 3 ^ q), solMuHat L f := by
      intro k hk
      have hk' : k < L / 2 := Finset.mem_range.mp hk
      have hinj : Set.InjOn (fun q => 2 ^ k * 3 ^ q) (Finset.range ((L - 2 - k) / 2 + 1) : Set ℕ) :=
        fun a _ b _ h => (two_pow_mul_three_pow_inj h).2
      rw [Finset.sum_image hinj]
      have hlb : ∑ q ∈ Finset.range ((L - 2 - k) / 2 + 1),
            (1 / 4 : ℝ) * (Nat.choose (L - 2 - k) q : ℝ) / (2 : ℝ) ^ (L - 2 - k) ≤
          ∑ q ∈ Finset.range ((L - 2 - k) / 2 + 1), solMuHat L (2 ^ k * 3 ^ q) :=
        Finset.sum_le_sum fun q hq =>
          theorem_sol_adjacent_swap_pointwise_lb L k q (by omega) (by have := Finset.mem_range.mp hq; omega)
      refine le_trans ?_ hlb
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have hhalf := half_binomial_sum_ge (L - 2 - k)
      calc (1 / 8 : ℝ) = (1 / 4 : ℝ) * ((2 : ℝ) ^ (L - 2 - k) / 2) / (2 : ℝ) ^ (L - 2 - k) := by
            field_simp [(by positivity : (2 : ℝ) ^ (L - 2 - k) ≠ 0)]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf (by norm_num)) (by positivity)
    calc (L : ℝ) / 20 ≤ ((L / 2 : ℕ) : ℝ) * (1 / 8 : ℝ) := by
          have hnat : 2 * L ≤ 5 * (L / 2) := by omega
          have hreal : (2 : ℝ) * (L : ℝ) ≤ 5 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
      _ = ∑ _k ∈ Finset.range (L / 2), (1 / 8 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hinner

/-! ### Supercritical `q = 3` Obstruction II Zero-Float Degree-4 Bernstein Closure (`Wave 260D` Thm 1B / Cert 4B) -/

/-- Exact lower-tail threshold `μ₁(s) = log(3 / (s - 1)) / log(s / (s - 1))` at `q = 3`. -/
noncomputable def mu1Q3 (s : ℝ) : ℝ :=
  Real.log (3 / (s - 1)) / Real.log (s / (s - 1))

/-- Exact symmetric-tilt `R → 4+` contraction margin `h(s) = (s - 1)^{-2} * (2(s - 1)/s)^{s + μ₁(s)}`. -/
noncomputable def tiltMarginQ3 (s : ℝ) : ℝ :=
  (s - 1)⁻¹ ^ 2 * (2 * (s - 1) / s) ^ (s + mu1Q3 s)

/-- **Pillar 3, Theorem 7A (`theorem_supercritical_zero_tilt_regime`):**
    Universal Zero-Tilt Chernoff Regime (`Wave 260D` Thm 1B(1)): for EVERY odd `q ≥ 3`,
    EVERY `s > q`, and EVERY `r ≤ A`, `q^r * (1/s)^r * ((s - 1)/s)^(A - r) ≤ (q / s)^r`
    with `q / s < 1` (eliminating ALL lower-tail bad paths and `vTilt` completely!). -/
theorem theorem_supercritical_zero_tilt_regime
    {q : ℕ} (hq : 3 ≤ q) {s : ℝ} (hs : (q : ℝ) < s) {r A : ℕ} (_hrA : r ≤ A) :
    (q : ℝ) ^ r * (s⁻¹) ^ r * (((s - 1) / s) ^ (A - r)) ≤ ((q : ℝ) / s) ^ r ∧ (q : ℝ) / s < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs_pos : 0 < s := lt_trans hq_pos hs
  have hs1 : 0 ≤ (s - 1) / s := div_nonneg (by linarith) hs_pos.le
  have hs_le1 : (s - 1) / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  refine ⟨?_, (div_lt_one hs_pos).mpr hs⟩
  calc (q : ℝ) ^ r * (s⁻¹) ^ r * (((s - 1) / s) ^ (A - r))
      ≤ (q : ℝ) ^ r * (s⁻¹) ^ r * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hs1 hs_le1) (by positivity)
    _ = ((q : ℝ) / s) ^ r := by rw [mul_one, div_pow, div_eq_mul_inv, inv_pow]

private lemma log_lt_sub_div_sqrt {y : ℝ} (hy : 1 < y) :
    Real.log y < (y - 1) / Real.sqrt y := by
  set z : ℝ := Real.sqrt y
  have hz1 : 1 < z := by dsimp only [z]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hy
  have hz2 : z ^ 2 = y := Real.sq_sqrt (by linarith)
  have hlog : Real.log y = 2 * Real.log z := by rw [← hz2, Real.log_pow]; push_cast; ring
  have hrhs : (y - 1) / z = z - z⁻¹ := by rw [← hz2]; field_simp [(by linarith : z ≠ 0)]
  rw [hlog, hrhs]
  let F : ℝ → ℝ := fun u => u - u⁻¹ - 2 * Real.log u
  have hF1 : F 1 = 0 := by simp [F]
  have hderiv : ∀ u ∈ Set.Icc (1 : ℝ) z, HasDerivAt F ((1 - u⁻¹) ^ 2) u := fun u hu => by
    have hu0 : (u : ℝ) ≠ 0 := by linarith [hu.1]
    have h1 := (hasDerivAt_id' u).sub (hasDerivAt_inv hu0)
    have h2 := (Real.hasDerivAt_log hu0).const_mul 2
    convert h1.sub h2 using 1; field_simp [hu0]; ring
  have hcont : ContinuousOn F (Set.Icc 1 z) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hpos : ∀ u ∈ interior (Set.Icc (1 : ℝ) z), 0 < deriv F u := fun u hu => by
    rw [interior_Icc] at hu
    rw [(hderiv u ⟨hu.1.le, hu.2.le⟩).deriv]
    exact sq_pos_of_pos (sub_pos.mpr ((inv_lt_one_iff₀.mpr (Or.inr hu.1))))
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 1 z) hcont hpos
  have hlt := hmono (Set.left_mem_Icc.mpr hz1.le) (Set.right_mem_Icc.mpr hz1.le) hz1
  rw [hF1] at hlt; dsimp only [F] at hlt; linarith

private lemma log_one_sub_lt_quad {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log (1 - t) < -t - t ^ 2 / 2 := by
  let G : ℝ → ℝ := fun u => -u - u ^ 2 / 2 - Real.log (1 - u)
  have hG0 : G 0 = 0 := by simp [G]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt G (u ^ 2 / (1 - u)) u := fun u hu => by
    have h1u : 0 < 1 - u := by linarith [hu.2, ht1]
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id' u).neg
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
      have h := (hasDerivAt_pow 2 u).div_const (2 : ℝ); convert h using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      have hl : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
      convert hl.log h1u.ne' using 1; ring
    convert (h1.sub h2).sub h3 using 1; field_simp [h1u.ne']; ring
  have hcont : ContinuousOn G (Set.Icc 0 t) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hpos : ∀ u ∈ interior (Set.Icc (0 : ℝ) t), 0 < deriv G u := fun u hu => by
    rw [interior_Icc] at hu
    rw [(hderiv u ⟨hu.1.le, hu.2.le⟩).deriv]
    exact div_pos (sq_pos_of_pos hu.1) (by linarith [hu.2, ht1])
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont hpos
  have hlt := hmono (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0
  rw [hG0] at hlt; dsimp only [G] at hlt; linarith

/-- **Pillar 3, Theorem 7B (`theorem_supercritical_q3_obstruction_II_bernstein_closure`):**
    Exact zero-float degree-4 rational Bernstein polynomial proof (`Wave 260D` Cert 4B) that
    `tiltMarginQ3 s = (s - 1)^{-2} * (2(s - 1)/s)^{s + μ₁(s)} < 1` for EVERY real `s ∈ (2, 3]`! -/
theorem theorem_supercritical_q3_obstruction_II_bernstein_closure
    (s : ℝ) (hs2 : 2 < s) (hs3 : s ≤ 3) :
    tiltMarginQ3 s < 1 := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  set x : ℝ := s / (s - 1)
  have hx_lo : (3 / 2 : ℝ) ≤ x := by dsimp only [x]; rw [le_div_iff₀ hs1_pos]; linarith
  have hx_hi : x < 2 := by dsimp only [x]; rw [div_lt_iff₀ hs1_pos]; linarith
  set t : ℝ := 2 - x
  have ht0 : 0 < t := by linarith
  have ht_le : t ≤ 1 / 2 := by linarith
  have hx_eq : x = 2 - t := by dsimp only [t]; ring
  have h1mt_pos : 0 < 1 - t := by linarith
  have hs1_eq : (s - 1)⁻¹ = 1 - t := by
    dsimp only [t, x]; field_simp [hs1_pos.ne']; ring
  have hs_eq : s = (2 - t) / (1 - t) := by
    dsimp only [t, x]; field_simp [hs1_pos.ne']; ring
  have h2x_eq : 2 * (s - 1) / s = 2 / (2 - t) := by
    dsimp only [t, x]; field_simp [hs_pos.ne', hs1_pos.ne']; ring
  have h2x_gt1 : 1 < 2 / (2 - t) := by rw [one_lt_div (by linarith)]; linarith
  -- Show `Real.log (tiltMarginQ3 s) < 0`!
  have htm_pos : 0 < tiltMarginQ3 s := by
    unfold tiltMarginQ3
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hs1_pos)) (Real.rpow_pos_of_pos (by positivity) _)
  have hlog_neg_iff : tiltMarginQ3 s < 1 ↔ Real.log (tiltMarginQ3 s) < 0 := by
    rw [← Real.log_one]; exact (Real.log_lt_log_iff htm_pos zero_lt_one).symm
  rw [hlog_neg_iff]
  have hlog_tm : Real.log (tiltMarginQ3 s) =
      2 * Real.log (1 - t) + ((2 - t) / (1 - t) + (Real.log 3 + Real.log (1 - t)) / Real.log (2 - t)) * Real.log (2 / (2 - t)) := by
    unfold tiltMarginQ3 mu1Q3
    have h3s : 3 / (s - 1) = 3 * (1 - t) := by rw [div_eq_mul_inv, hs1_eq]
    have hss : s / (s - 1) = 2 - t := hx_eq
    rw [Real.log_mul (sq_pos_of_pos (inv_pos.mpr hs1_pos)).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_pow, Real.log_rpow (by positivity), h2x_eq, h3s, hss, hs1_eq, hs_eq,
        Real.log_mul (by norm_num) h1mt_pos.ne']; push_cast; ring
  rw [hlog_tm]
  -- Inequality (a): `Real.log (2 / (2 - t)) < t / (2 - (11 / 20) * t)`
  have hden2_pos : 0 < 2 - (11 / 20 : ℝ) * t := by linarith
  have h_a : Real.log (2 / (2 - t)) < t / (2 - (11 / 20 : ℝ) * t) := by
    have h1 := log_lt_sub_div_sqrt h2x_gt1
    have hsq_le : (2 - (11 / 20 : ℝ) * t) ^ 2 ≤ 2 * (2 - t) := by nlinarith
    have hrt_ge : 2 - (11 / 20 : ℝ) * t ≤ Real.sqrt (2 * (2 - t)) := by
      rw [← Real.sqrt_sq hden2_pos.le]; exact Real.sqrt_le_sqrt hsq_le
    have hsimp : (2 / (2 - t) - 1) / Real.sqrt (2 / (2 - t)) = t / Real.sqrt (2 * (2 - t)) := by
      have h2t_pos : 0 < 2 - t := by linarith
      have hsr : Real.sqrt (2 - t) * Real.sqrt (2 - t) = 2 - t := Real.mul_self_sqrt h2t_pos.le
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [h2t_pos.ne', (Real.sqrt_pos.mpr h2t_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      nlinarith [hsr]
    rw [hsimp] at h1
    exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_left ht0.le hden2_pos hrt_ge)
  -- Inequality (b): `Real.log (2 - t) > D_log(t) / (2 - (11 / 20) * t) > 0`
  set D_log : ℝ := (6931 / 10000 : ℝ) * (2 - (11 / 20 : ℝ) * t) - t
  have hD_pos : 0 < D_log := by dsimp only [D_log]; linarith
  have h_b : D_log / (2 - (11 / 20 : ℝ) * t) < Real.log (2 - t) := by
    have h2t : Real.log (2 - t) = Real.log 2 - Real.log (2 / (2 - t)) := by
      rw [Real.log_div (by norm_num) (by linarith)]; ring
    have hl2 : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [h2t]
    dsimp only [D_log]
    rw [sub_div, mul_div_cancel_right₀ _ hden2_pos.ne']
    linarith
  have hlog2t_pos : 0 < Real.log (2 - t) := lt_trans (div_pos hD_pos hden2_pos) h_b
  -- Inequality (c): `Real.log (1 - t) < -t - t^2 / 2`
  have h_c : Real.log (1 - t) < -t - t ^ 2 / 2 := log_one_sub_lt_quad ht0 (by linarith)
  -- Inequality (d): `Real.log 3 < 10987 / 10000`
  have h_d : Real.log 3 < 10987 / 10000 := lt_trans log_three_lt_109862 (by norm_num)
  have hnum_pos : 0 < Real.log 3 + Real.log (1 - t) := by
    rw [← Real.log_mul (by norm_num) h1mt_pos.ne']
    exact Real.log_pos (by linarith)
  have hnum_lt : Real.log 3 + Real.log (1 - t) < (10987 / 10000 : ℝ) - t - t ^ 2 / 2 := by linarith
  have hfrac_lt : (Real.log 3 + Real.log (1 - t)) / Real.log (2 - t) <
      ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) * (2 - (11 / 20 : ℝ) * t) / D_log := by
    have h1 : (Real.log 3 + Real.log (1 - t)) / Real.log (2 - t) <
        ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) / Real.log (2 - t) :=
      div_lt_div_of_pos_right hnum_lt hlog2t_pos
    have h2 : ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) / Real.log (2 - t) <
        ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) / (D_log / (2 - (11 / 20 : ℝ) * t)) :=
      div_lt_div_of_pos_left (by nlinarith) (div_pos hD_pos hden2_pos) h_b
    rw [div_div_eq_mul_div] at h2
    exact lt_trans h1 h2
  have hlog2x_pos : 0 < Real.log (2 / (2 - t)) := Real.log_pos h2x_gt1
  have hbig_lt : 2 * Real.log (1 - t) +
        ((2 - t) / (1 - t) + (Real.log 3 + Real.log (1 - t)) / Real.log (2 - t)) * Real.log (2 / (2 - t)) <
      t * ((-2 - t) + (2 - t) / ((1 - t) * (2 - (11 / 20 : ℝ) * t)) +
        ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) / D_log) := by
    have hA_pos : 0 < (2 - t) / (1 - t) + (Real.log 3 + Real.log (1 - t)) / Real.log (2 - t) :=
      add_pos (div_pos (by linarith) h1mt_pos) (div_pos hnum_pos hlog2t_pos)
    have hB_gt : (2 - t) / (1 - t) + (Real.log 3 + Real.log (1 - t)) / Real.log (2 - t) <
        (2 - t) / (1 - t) + ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) * (2 - (11 / 20 : ℝ) * t) / D_log := by
      linarith
    have hprod : ((2 - t) / (1 - t) + (Real.log 3 + Real.log (1 - t)) / Real.log (2 - t)) * Real.log (2 / (2 - t)) <
        ((2 - t) / (1 - t) + ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) * (2 - (11 / 20 : ℝ) * t) / D_log) *
          (t / (2 - (11 / 20 : ℝ) * t)) :=
      mul_lt_mul'' hB_gt h_a hA_pos.le hlog2x_pos.le
    have hrew : 2 * (-t - t ^ 2 / 2) +
          ((2 - t) / (1 - t) + ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) * (2 - (11 / 20 : ℝ) * t) / D_log) *
            (t / (2 - (11 / 20 : ℝ) * t)) =
        t * ((-2 - t) + (2 - t) / ((1 - t) * (2 - (11 / 20 : ℝ) * t)) +
          ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) / D_log) := by
      set d2 : ℝ := 2 - (11 / 20 : ℝ) * t
      have hd2_ne : d2 ≠ 0 := hden2_pos.ne'
      field_simp [h1mt_pos.ne', hd2_ne, hD_pos.ne']; ring
    linarith
  -- Degree-4 rational Bernstein certificate on `u = 2 * t ∈ (0, 1]` (`Wave 260D` Cert 4B)!
  have hpoly_neg : (-2 - t) + (2 - t) / ((1 - t) * (2 - (11 / 20 : ℝ) * t)) +
      ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) / D_log < 0 := by
    set d2 : ℝ := 2 - (11 / 20 : ℝ) * t
    have hd2_pos : 0 < d2 := hden2_pos
    have hden_pos : 0 < (1 - t) * d2 * D_log := by positivity
    rw [show (-2 - t) + (2 - t) / ((1 - t) * d2) +
          ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) / D_log =
        ((-2 - t) * (1 - t) * d2 * D_log +
          (2 - t) * D_log +
          ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) * (1 - t) * d2) /
        ((1 - t) * d2 * D_log) by
      field_simp [h1mt_pos.ne', hd2_pos.ne', hD_pos.ne']]
    refine div_neg_of_neg_of_pos ?_ hden_pos
    set u : ℝ := 2 * t
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have hbern : (-2 - t) * (1 - t) * d2 * D_log +
          (2 - t) * D_log +
          ((10987 / 10000 : ℝ) - t - t ^ 2 / 2) * (1 - t) * d2 =
        (-23 / 40 : ℝ) * (1 - u) ^ 4 +
        (-745651 / 1600000 : ℝ) * (4 * u * (1 - u) ^ 3) +
        (-14611571 / 48000000 : ℝ) * (6 * u ^ 2 * (1 - u) ^ 2) +
        (-19696957 / 128000000 : ℝ) * (4 * u ^ 3 * (1 - u)) +
        (-613371 / 12800000 : ℝ) * u ^ 4 := by
      dsimp only [D_log, d2, u]; ring
    rw [hbern]
    have hsum1 : (1 - u) ^ 4 + 4 * u * (1 - u) ^ 3 + 6 * u ^ 2 * (1 - u) ^ 2 +
        4 * u ^ 3 * (1 - u) + u ^ 4 = 1 := by
      have h : ((1 - u) + u) ^ 4 = 1 := by ring
      linarith [show ((1 - u) + u) ^ 4 = (1 - u) ^ 4 + 4 * u * (1 - u) ^ 3 +
        6 * u ^ 2 * (1 - u) ^ 2 + 4 * u ^ 3 * (1 - u) + u ^ 4 by ring]
    have hb0 : 0 ≤ (1 - u) ^ 4 := by positivity
    have hb1 : 0 ≤ 4 * u * (1 - u) ^ 3 := by positivity
    have hb2 : 0 ≤ 6 * u ^ 2 * (1 - u) ^ 2 := by positivity
    have hb3 : 0 ≤ 4 * u ^ 3 * (1 - u) := by positivity
    have hb4 : 0 ≤ u ^ 4 := by positivity
    -- Every Bernstein coefficient is `≤ -613371 / 12800000 < 0`!
    linarith [
      mul_le_mul_of_nonneg_right (by norm_num : (-23 / 40 : ℝ) ≤ -613371 / 12800000) hb0,
      mul_le_mul_of_nonneg_right (by norm_num : (-745651 / 1600000 : ℝ) ≤ -613371 / 12800000) hb1,
      mul_le_mul_of_nonneg_right (by norm_num : (-14611571 / 48000000 : ℝ) ≤ -613371 / 12800000) hb2,
      mul_le_mul_of_nonneg_right (by norm_num : (-19696957 / 128000000 : ℝ) ≤ -613371 / 12800000) hb3]
  exact lt_trans hbig_lt (mul_neg_of_pos_of_neg ht0 hpoly_neg)

end Pillar3SOLAndBernstein

end Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt

-- ============================================================================================
-- Axiom Verification on EVERY Top-Level Public Theorem
-- (All must be strictly `[propext, Classical.choice, Quot.sound]`!)
-- ============================================================================================
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_shifted_modulus_slice_quasipoly_decay
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_termB_coarsening_quasipoly_decay
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_termA_three_factor_quasipoly_decay
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.badProb_one_epoch_contraction_quasipoly
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.badProb_bucket_induction_quasipoly
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_unconditional_tao_dyadic_quasipoly_bound
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.corollary_unconditional_tao_prefix_quasipoly_bound
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_exact_crossing_step_dyadic_identity
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_exact_crossing_step_dyadic_norm_bound
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.corollary_exp_decay_at_one_implies_dyadic_exp_decay
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_cylinder_injectivity_mod_two_pow
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_binj_floor_log2_three_gt
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_global_binj_zero_conservation_floor
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_clipped_linear_tilt_pointwise_bounds
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_clipped_tilt_zero_resonance_expectation
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_sol_adjacent_swap_pointwise_lb
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_sol_adjacent_swap_linear_H1
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_supercritical_zero_tilt_regime
#print axioms Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt.theorem_supercritical_q3_obstruction_II_bernstein_closure
