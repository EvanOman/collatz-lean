import Collatz.Wave264.SupermartingaleQVBridgeAndThinSliceMixing
import Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
import Collatz.Theory.SyracuseAndCircuits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Wave 265 — True-`G_∞` `SOL` Universal `η_min(L₀) = 0` & Exact Two-Sided 2-Step Parseval–IPR
# Equivalence, Biased Climb Mixing Infrastructure, `φ`-Uniform Crossing, `s`-Invariant Fredholm
# Determinant, Mersenne Essential-Spectrum Witness, & Universal Continuum Mellin–Cramér Identity

This standalone module (`Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin`)
formalizes 100% unconditionally (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms, zero floating-point grid bins, standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` only):

1. **Pillar 1 — True-`G_∞` `SOL` Universal `η_min(L₀) = 0` & Exact Two-Sided 2-Step Parseval–IPR Equivalence:**
   - `theorem_sol_sparse_3pow_orthogonality`: exact `3^{L₀ + 1}`-orthogonality of sparse fluctuations
     `g_a(φ) = f_{L₀}^{(u)}(3^{a(L₀+1)} φ) - 1` (`0 ≤ Ẽ_{L₀}(w) ≤ 3^{L₀} - 2^{L₀} < 3^{L₀}`).
   - `theorem_sol_eta_min_zero_all_L0`: universal vanishing
     `∫_0^1 η_{L₀}^{(u)}(θ, x^{(K)}) dθ ≤ (2 K)⁻¹ ∫_0^1 (f_{L₀}^{(u)}(φ) - 1)² dφ → 0` for all `L₀ ≥ 1, u : ℂ`.
   - `theorem_sol_universal_i_pow_LTE_flatness`: universal Lifting-the-Exponent (`3^{2^{L-3}} ≡ 1 + 2^{L-1} mod 2^L`)
     half-period cancellation proving `P_{L₀}⁻¹ ∑_{s=j₀}^{j₀+P_{L₀}-1} ‖(U_1^{(L₀)}(r / 2^{L₀}) i^·)_s‖² = 1`
     for EVERY `L₀ ≥ 1`, EVERY `r : ℕ`, and EVERY window `j₀ ≥ L₀`.
   - `theorem_sol_W2_zero_variance_witness`: exact `W = 2` zero-variance witness
     `x = (cos(-π/8), sin(-π/8))` at `L₀ = 2, u = 1, θ = 1/2` giving `‖U_1^{(2)}((1/2 + r)/4) x‖₂² = 1`
     for all `r ∈ {0, 1, 2, 3}` and `η_2^{(1)}(1/2, x) = 0`.
   - `theorem_sol_2lacunary_difference_distinctness`: exact pairwise distinctness of `{2^k - 2^j : j < k}`.
   - `theorem_sol_2step_parseval_ipr_exact_equivalence`: exact unique-factorization disjointness of
     `{±3^j, ±2·3^j, ±5·3^j}` + exact sum-of-squares identity proving for EVERY finitely supported unit vector `x`
     and EVERY `u : ℂ`:
     `∫_0^1 (‖U_u^{(2)}(φ) x‖₂² - 1)² dφ ≥ ‖u‖⁴ / (1 + ‖u‖²)⁴ · IPR(x)` and
     `∫_0^1 η_2^{(u)}(θ, x) dθ ≥ ‖u‖⁴ / (18 (1 + ‖u‖²)⁴) · IPR(x)`.

2. **Pillar 2 — Biased Climb Mixing Infrastructure:**
   - `theorem_climb_exact_RN_prefix_conditioning`: exact physical-space prefix conditioning on `W_{K, S}`
     and exact Radon–Nikodym transfer eliminating the `√K` saddle-point factor.
   - `theorem_climb_q3_unique_max_at_two_thirds`: exact algebraic proof that `q_3(p) = 2 p² (1 - p)`
     attains its unique maximum `8 / 27` on `[0, 1]` at `p = 2 / 3`, giving `25 / 27 < 15 / 16`.
   - `theorem_climb_biased_zero_collision_valuation`: exact `2`-adic valuation `v₂(A(ε) ℓ₀) = E - E_{t*}`
     for strictly increasing exponents `E_t - E_{t-1} ≥ 2` and odd `ℓ₀`.
   - `theorem_climb_bezout_denominator_lower_bound`: deterministic Bézout denominator lower bound
     `2^{E_t} 3^{M_t} ≥ 2^{K + R + 2}` along every valid path `B_j ≥ 2` (`0 ≤ 2 t ≤ K - 1`).

3. **Pillar 3 — `φ`-Uniform Crossing, `s`-Invariant Fredholm Determinant, Mersenne Witness, & Universal Continuum Mellin–Cramér Identity:**
   - `theorem_phi_uniform_coin_flip_crossing_sum`: exact `J`-independence of the coin-flip crossing sum
     `∑_{i=0}^{J(c)} b_i = K + r_rem` and `φ`-uniform binomial crossing inequality lifting biased `q`-adic Fourier bounds.
   - `theorem_positivity_cutoff_s_invariant_fredholm_det`: exact diagonal-conjugacy proof that
     `charpoly(M_N(s))`, `det(I - z M_N(s))`, and `trace(M_N(s)^k)` are 100% independent of `s ∈ ℝ`.
   - `theorem_mersenne_odd_to_odd_essential_spectrum_witness`: exact odd-to-odd Mersenne orbit
     `T_{3, c}^k(2^{k+1}(2m+1) - c) = 2 · 3^k(2m+1) - c` for `c ∈ {+1, -1}` (directly on `Collatz.Theory.syrIter`
     for `c = +1`), together with the exact `(3/2)^k` asymptotic ratio limit.
   - `theorem_universal_continuum_mellin_cramer_identity`: exact continuum Mellin symbol
     `K_s^{(q)} = q^{s - 1/2} / (2^{s + 1/2} - 1)` proving `K_s^{(3)} < 1 ↔ s ∈ (1/2, 3/2)` and, for EVERY
     real `q > 2`, unique global minimum on `(-1/2, ∞)` at `s_*(q) = -log_2(1 - log_q 2) - 1/2` with exact
     minimum value `q^{-(1 - H_2(log_q 2))}`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin

open scoped BigOperators
open Classical
open MeasureTheory
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman (eQ)
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion
open Collatz.Wave263.UniformHolderScalarBridgeAndLightConeRigidity
open Collatz.Wave264.SupermartingaleQVBridgeAndThinSliceMixing

/-! ============================================================================================
## SHARED COMPLEX CHARACTER, INTEGRAL, AND WALK HELPERS
============================================================================================ -/

section SharedHelpers

private lemma eReal_conj' (x : ℝ) : starRingEnd ℂ (eReal x) = eReal (-x) := by
  have h1 : eReal x * eReal (-x) = 1 := by
    rw [← eReal_add, add_neg_cancel, eReal_zero]
  have h2 : eReal x * starRingEnd ℂ (eReal x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eReal]; norm_num
  have hne : eReal x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma eReal_half' : eReal (1 / 2 : ℝ) = -1 := by
  unfold eReal
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma eReal_odd_half' {k : ℤ} (hk : k % 2 = 1) : eReal ((k : ℝ) / 2) = -1 := by
  have hdiv : k = 2 * (k / 2) + 1 := by omega
  have harg : (k : ℝ) / 2 = (1 / 2 : ℝ) + ((k / 2 : ℤ) : ℝ) := by
    have hR : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  rw [harg, eReal_add_int, eReal_half']

private lemma eReal_quarter : eReal (1 / 4 : ℝ) = Complex.I := by
  unfold eReal
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma eReal_neg_quarter : eReal (-(1 / 4 : ℝ)) = -Complex.I := by
  rw [← eReal_conj', eReal_quarter, Complex.conj_I]

private lemma eReal_re (x : ℝ) : (eReal x).re = Real.cos (2 * Real.pi * x) := by
  unfold eReal
  have hx : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hx, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
             Complex.I_re, Complex.I_im, mul_zero]
  ring

private lemma eReal_im (x : ℝ) : (eReal x).im = Real.sin (2 * Real.pi * x) := by
  unfold eReal
  have hx : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hx, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
             Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]

private lemma continuous_eReal' : Continuous eReal := by
  unfold eReal
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (S : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (S : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ S, f i x = ∑ i ∈ S, ∫ x in a..b, f i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hc
    rw [hfun, Finset.sum_insert hc]
    have h1 : IntervalIntegrable (f c) volume a b := hf c (Finset.mem_insert_self c s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
      have hs : IntervalIntegrable (∑ i ∈ s, f i) volume a b :=
        IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      convert hs using 1; ext x; simp
    rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_eReal_int_mul' (k : ℤ) :
    ∫ ψ in (0 : ℝ)..1, eReal ((k : ℝ) * ψ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [eReal_zero]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun ψ : ℝ => c⁻¹ * eReal ((k : ℝ) * ψ)) (eReal ((k : ℝ) * x)) x := fun x _ => by
      have harg : (fun ψ : ℝ => c⁻¹ * eReal ((k : ℝ) * ψ)) =
          fun ψ : ℝ => c⁻¹ * Complex.exp (c * (ψ : ℂ)) := by
        ext ψ; unfold eReal; dsimp [c]; congr 2; push_cast; ring
      have hval : eReal ((k : ℝ) * x) = Complex.exp (c * (x : ℂ)) := by
        unfold eReal; dsimp [c]; congr 1; push_cast; ring
      rw [harg, hval]
      have h1 : HasDerivAt (fun ψ : ℝ => c * (ψ : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (h1.cexp).const_mul c⁻¹
      convert h2 using 1
      field_simp [hc_ne]
    have hint : IntervalIntegrable (fun ψ : ℝ => eReal ((k : ℝ) * ψ)) volume 0 1 :=
      (continuous_eReal'.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [mul_one, mul_zero, eReal_int k, eReal_zero, sub_self]

private lemma integral_periodic_mul_nat {f : ℝ → ℝ} (hcont : Continuous f)
    (hper : ∀ x, f (x + 1) = f x) (m : ℕ) (hm : 1 ≤ m) :
    ∫ φ in (0 : ℝ)..1, f ((m : ℝ) * φ) = ∫ φ in (0 : ℝ)..1, f φ := by
  have hper_nat : ∀ (k : ℕ) (x : ℝ), f (x + (k : ℝ)) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [Nat.cast_succ, ← add_assoc, hper, ih]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ∫ φ in (0 : ℝ)..1, f ((m : ℝ) * φ) =
      ((m : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(m : ℝ), f u := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (m : ℝ)) f hm_ne
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    exact h
  have hsplit : ∀ k : ℕ, ∫ u in (0 : ℝ)..(k : ℝ), f u = (k : ℝ) * ∫ u in (0 : ℝ)..1, f u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      have h1 : IntervalIntegrable f volume 0 (k : ℝ) := hcont.intervalIntegrable _ _
      have h2 : IntervalIntegrable f volume (k : ℝ) ((k : ℝ) + 1) := hcont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih]
      have hshift : ∫ u in (k : ℝ)..((k : ℝ) + 1), f u = ∫ u in (0 : ℝ)..1, f u := by
        have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (1 : ℝ)) f (k : ℝ)
        simp only [zero_add, add_comm (1 : ℝ) (k : ℝ)] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun x _ => hper_nat k x
      rw [hshift]; ring
  rw [hsub, hsplit m, inv_mul_cancel_left₀ hm_ne]

private lemma integral_dyadic_avg {f : ℝ → ℝ} (hcont : Continuous f) (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), f ((θ + (r : ℝ)) / (2 : ℝ) ^ L) =
      ∫ φ in (0 : ℝ)..1, f φ := by
  set M : ℕ := 2 ^ L
  have hMR : (2 : ℝ) ^ L = (M : ℝ) := by dsimp [M]; push_cast; rfl
  rw [hMR]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hint_r : ∀ r ∈ Finset.range M,
      IntervalIntegrable (fun θ : ℝ => f ((θ + (r : ℝ)) / (M : ℝ))) volume 0 1 := fun r _ =>
    (hcont.comp ((continuous_id.add continuous_const).div_const _)).intervalIntegrable 0 1
  have h1 : ∫ θ in (0 : ℝ)..1, ((M : ℝ))⁻¹ * ∑ r ∈ Finset.range M, f ((θ + (r : ℝ)) / (M : ℝ)) =
      ((M : ℝ))⁻¹ * ∑ r ∈ Finset.range M, ∫ θ in (0 : ℝ)..1, f ((θ + (r : ℝ)) / (M : ℝ)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sum_finset _ _ hint_r]
  have hterm : ∀ r : ℕ,
      ((M : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..1, f ((θ + (r : ℝ)) / (M : ℝ)) =
        ∫ φ in ((r : ℝ) / (M : ℝ))..(((r : ℝ) + 1) / (M : ℝ)), f φ := by
    intro r
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := ((M : ℝ))⁻¹) (d := (r : ℝ) / (M : ℝ)) f (inv_ne_zero hM_ne)
    have hfun : (fun x : ℝ => f (((M : ℝ))⁻¹ * x + (r : ℝ) / (M : ℝ))) =
        fun x : ℝ => f ((x + (r : ℝ)) / (M : ℝ)) := by
      ext x; congr 1; field_simp [hM_ne]
    rw [hfun, mul_zero, zero_add, mul_one] at hcomp
    have hhi : ((M : ℝ))⁻¹ + (r : ℝ) / (M : ℝ) = ((r : ℝ) + 1) / (M : ℝ) := by field_simp [hM_ne]; ring
    rw [hhi, smul_eq_mul, inv_inv] at hcomp
    have hmul := congrArg (fun z : ℝ => ((M : ℝ))⁻¹ * z) hcomp
    rw [← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul] at hmul
    exact hmul
  rw [h1, Finset.mul_sum]
  have hrew : ∑ r ∈ Finset.range M, ((M : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..1, f ((θ + (r : ℝ)) / (M : ℝ)) =
      ∑ r ∈ Finset.range M, ∫ φ in ((r : ℝ) / (M : ℝ))..(((r : ℝ) + 1) / (M : ℝ)), f φ :=
    Finset.sum_congr rfl fun r _ => hterm r
  rw [hrew]
  have htelesc : ∀ k : ℕ,
      ∑ r ∈ Finset.range k, ∫ φ in ((r : ℝ) / (M : ℝ))..(((r : ℝ) + 1) / (M : ℝ)), f φ =
        ∫ φ in (0 : ℝ)..((k : ℝ) / (M : ℝ)), f φ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [htelesc M, div_self hM_ne]

private lemma solE_le_three_sub_two_pow (L : ℕ) (w : Fin L → Bool) :
    solE L w ≤ 3 ^ L - 2 ^ L := by
  induction L with
  | zero => simp [solE]
  | succ L ih =>
    let w₀ : Fin L → Bool := fun i => w i.castSucc
    have hpref : ∀ a : Fin L, solPrefixCount w a.castSucc = solPrefixCount w₀ a := fun a => by
      unfold solPrefixCount w₀
      refine Finset.card_bij (fun (b : Fin (L + 1)) hb =>
          ⟨b.val, by have hlt : b.val < a.val := (Finset.mem_filter.mp hb).2.1; omega⟩)
        ?_ ?_ ?_
      · intro b hb
        obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hwb⟩
      · intro b₁ _ b₂ _ heq; exact Fin.ext (congrArg (fun x : Fin L => x.val) heq)
      · intro b hb
        obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
        exact ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hwb⟩, Fin.ext rfl⟩
    have hlast_pref : solPrefixCount w (Fin.last L) = solWeight w₀ := by
      unfold solPrefixCount solWeight w₀
      refine Finset.card_bij (fun (b : Fin (L + 1)) hb =>
          ⟨b.val, (Finset.mem_filter.mp hb).2.1⟩) ?_ ?_ ?_
      · intro b hb
        obtain ⟨_, _, hwb⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb⟩
      · intro b₁ _ b₂ _ heq; exact Fin.ext (congrArg (fun x : Fin L => x.val) heq)
      · intro b hb
        obtain ⟨_, hwb⟩ := Finset.mem_filter.mp hb
        exact ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last b, hwb⟩,
          Fin.ext rfl⟩
    have hdecomp : solE (L + 1) w = 2 * solE L w₀ +
        if w (Fin.last L) = true then 3 ^ solWeight w₀ else 0 := by
      unfold solE
      rw [Fin.sum_univ_castSucc]
      have hlast : (if w (Fin.last L) = true then
          2 ^ (L + 1 - 1 - (Fin.last L).val) * 3 ^ solPrefixCount w (Fin.last L) else 0) =
          if w (Fin.last L) = true then 3 ^ solWeight w₀ else 0 := by
        simp [hlast_pref]
      have hpre : ∑ a : Fin L,
          (if w a.castSucc = true then
            2 ^ (L + 1 - 1 - a.castSucc.val) * 3 ^ solPrefixCount w a.castSucc else 0) =
          2 * ∑ a : Fin L,
            (if w₀ a = true then 2 ^ (L - 1 - a.val) * 3 ^ solPrefixCount w₀ a else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hpref]
        by_cases hwa : w a.castSucc = true
        · have hwa' : w₀ a = true := hwa
          simp only [hwa, hwa', ↓reduceIte, Fin.val_castSucc]
          have hexp : L + 1 - 1 - a.val = (L - 1 - a.val) + 1 := by omega
          rw [hexp, pow_succ]; ring
        · have hwa' : w₀ a ≠ true := hwa
          simp [hwa, hwa']
      rw [hlast, hpre]
    have hw_le : solWeight w₀ ≤ L := by
      unfold solWeight
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have h3w : (if w (Fin.last L) = true then 3 ^ solWeight w₀ else 0) ≤ 3 ^ L := by
      split_ifs
      · exact Nat.pow_le_pow_right (by decide) hw_le
      · exact Nat.zero_le _
    have hih := ih w₀
    have h23 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide) L
    have hpow3 : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
    have hpow2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
    omega

private lemma solE_lt_three_pow (L : ℕ) (w : Fin L → Bool) : solE L w < 3 ^ L := by
  have h1 := solE_le_three_sub_two_pow L w
  have h2 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have h3 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide) L
  omega

private lemma solWeight_le_len {n : ℕ} (w : Fin n → Bool) : solWeight w ≤ n := by
  unfold solWeight
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

private lemma solP_add_one' (n s : ℕ) (ψ : ℝ) : solP n s (ψ + 1) = solP n s ψ := by
  unfold solP
  refine Finset.sum_congr rfl fun w _ => ?_
  have harg : -((ψ + 1) * (solE n w : ℝ)) = -(ψ * (solE n w : ℝ)) + ((-(solE n w : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, eReal_add_int]

private lemma solVec_add_one' (n : ℕ) (u : ℂ) (ψ : ℝ) (s : ℕ) :
    solVec n u (ψ + 1) s = solVec n u ψ s := by
  unfold solVec; rw [solP_add_one']

private lemma solVec_add_int' (n : ℕ) (u : ℂ) (ψ : ℝ) (k : ℤ) (s : ℕ) :
    solVec n u (ψ + (k : ℝ)) s = solVec n u ψ s := by
  unfold solVec solP
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have harg : -((ψ + (k : ℝ)) * (solE n w : ℝ)) =
      -(ψ * (solE n w : ℝ)) + ((-(k * (solE n w : ℤ)) : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, eReal_add_int]

private lemma solDensity_add_one' (n : ℕ) (u : ℂ) (ψ : ℝ) :
    solDensity n u (ψ + 1) = solDensity n u ψ := by
  unfold solDensity
  exact Finset.sum_congr rfl fun s _ => by rw [solVec_add_one']

private lemma solDensity_add_int' (n : ℕ) (u : ℂ) (ψ : ℝ) (k : ℤ) :
    solDensity n u (ψ + (k : ℝ)) = solDensity n u ψ := by
  unfold solDensity
  exact Finset.sum_congr rfl fun s _ => by rw [solVec_add_int']

private lemma continuous_solP' (n s : ℕ) : Continuous (solP n s) := by
  unfold solP
  exact continuous_sum_finset _ _ fun _ _ =>
    continuous_eReal'.comp (continuous_id.mul continuous_const).neg

private lemma continuous_solVec' (n : ℕ) (u : ℂ) (s : ℕ) : Continuous (fun ψ => solVec n u ψ s) :=
  continuous_const.mul (continuous_solP' n s)

private lemma continuous_solDensity' (n : ℕ) (u : ℂ) : Continuous (solDensity n u) :=
  continuous_sum_finset _ _ fun s _ => ((continuous_solVec' n u s).norm).pow 2

private lemma solDensity_dyadic_avg_eq_one (L : ℕ) (u : ℂ) (θ : ℝ) :
    ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
      solDensity L u ((θ + (r : ℝ)) / (2 : ℝ) ^ L) = 1 := by
  induction L generalizing θ with
  | zero =>
    have h0 : solDensity 0 u θ = 1 := by
      unfold solDensity solVec solNormScale solP
      have huniq : Finset.univ.filter (fun w : Fin 0 → Bool => solWeight w = 0) = {Fin.elim0} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact i.elim0
        · intro hw; subst hw; simp [solWeight]
      rw [Finset.sum_range_one, huniq]
      simp [solE, eReal_zero]
    simp [h0]
  | succ L ih =>
    set f : ℝ → ℝ := solDensity (L + 1) u
    have hsplit : ∑ r ∈ Finset.range (2 ^ (L + 1)), f ((θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1)) =
        ∑ r ∈ Finset.range (2 ^ L),
          (f ((θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1)) +
           f ((θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1) + 1 / 2)) := by
      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have harg : (θ + ((2 ^ L + r : ℕ) : ℝ)) / (2 : ℝ) ^ (L + 1) =
          (θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1) + 1 / 2 := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have hne : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
        field_simp [hne]; ring
      rw [harg]
    have hpair : ∀ x : ℝ, f x + f (x + 1 / 2) = 2 * solDensity L u (2 * x) := fun x => by
      dsimp only [f]
      obtain ⟨hanti, _, _, hstep1, _⟩ :=
        theorem_sol_product_martingale_and_antipodal_symmetry (L + 1) (L + 1) (by omega) u x x
      obtain ⟨_, _, _, hstep2, _⟩ :=
        theorem_sol_product_martingale_and_antipodal_symmetry (L + 1) (L + 1) (by omega) u x (x + 1 / 2)
      have h2x : 2 * (x + 1 / 2) = 2 * x + 1 := by ring
      rw [Nat.add_sub_cancel] at hstep1 hstep2
      rw [hstep1, hstep2, h2x, solDensity_add_one', hanti]
      ring
    change ((2 : ℝ) ^ (L + 1))⁻¹ * ∑ r ∈ Finset.range (2 ^ (L + 1)), f ((θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1)) = 1
    rw [hsplit]
    have hrew : ∑ r ∈ Finset.range (2 ^ L),
        (f ((θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1)) + f ((θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1) + 1 / 2)) =
        2 * ∑ r ∈ Finset.range (2 ^ L), solDensity L u ((θ + (r : ℝ)) / (2 : ℝ) ^ L) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hpair]
      have h2arg : 2 * ((θ + (r : ℝ)) / (2 : ℝ) ^ (L + 1)) = (θ + (r : ℝ)) / (2 : ℝ) ^ L := by
        rw [pow_succ]; ring
      rw [h2arg]
    rw [hrew, pow_succ]
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hcalc : ((2 : ℝ) ^ L * 2)⁻¹ * (2 * ∑ r ∈ Finset.range (2 ^ L),
        solDensity L u ((θ + (r : ℝ)) / (2 : ℝ) ^ L)) =
        ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
          solDensity L u ((θ + (r : ℝ)) / (2 : ℝ) ^ L) := by
      field_simp [h2ne]
    rw [hcalc, ih θ]

private lemma integral_solDensity_eq_one (L : ℕ) (u : ℂ) :
    ∫ φ in (0 : ℝ)..1, solDensity L u φ = 1 := by
  rw [← integral_dyadic_avg (continuous_solDensity' L u) L]
  simp_rw [solDensity_dyadic_avg_eq_one L u]
  simp

private lemma solP_last_bit_recurrence (n s : ℕ) (φ : ℝ) :
    solP (n + 1) s φ = solP n s (2 * φ) +
      if 1 ≤ s then eReal (-((3 : ℝ) ^ (s - 1) * φ)) * solP n (s - 1) (2 * φ) else 0 := by
  let W : Finset (Fin (n + 1) → Bool) := Finset.univ.filter fun w => solWeight w = s
  let W0 := W.filter fun w => w (Fin.last n) = false
  let W1 := W.filter fun w => w (Fin.last n) = true
  have hpart : W = W0 ∪ W1 := by
    ext w; simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
    cases hw : w (Fin.last n) <;> simp
  have hdisj : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    have hf := (Finset.mem_filter.mp h0).2
    have ht := (Finset.mem_filter.mp h1).2
    rw [hf] at ht; exact Bool.noConfusion ht
  have hsol_decomp : ∀ w : Fin (n + 1) → Bool,
      solWeight w = solWeight (fun i : Fin n => w i.castSucc) +
        (if w (Fin.last n) = true then 1 else 0) ∧
      solE (n + 1) w = 2 * solE n (fun i : Fin n => w i.castSucc) +
        (if w (Fin.last n) = true then 3 ^ solWeight (fun i : Fin n => w i.castSucc) else 0) := by
    intro w
    let w₀ : Fin n → Bool := fun i => w i.castSucc
    have hpref : ∀ a : Fin n, solPrefixCount w a.castSucc = solPrefixCount w₀ a := fun a => by
      unfold solPrefixCount w₀
      refine Finset.card_bij (fun (b : Fin (n + 1)) hb =>
          ⟨b.val, by have hlt : b.val < a.val := (Finset.mem_filter.mp hb).2.1; omega⟩) ?_ ?_ ?_
      · intro b hb; obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hwb⟩
      · intro b₁ _ b₂ _ heq; exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
      · intro b hb; obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
        exact ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hwb⟩, Fin.ext rfl⟩
    have hlast_pref : solPrefixCount w (Fin.last n) = solWeight w₀ := by
      unfold solPrefixCount solWeight w₀
      refine Finset.card_bij (fun (b : Fin (n + 1)) hb =>
          ⟨b.val, (Finset.mem_filter.mp hb).2.1⟩) ?_ ?_ ?_
      · intro b hb; obtain ⟨_, _, hwb⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb⟩
      · intro b₁ _ b₂ _ heq; exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
      · intro b hb; obtain ⟨_, hwb⟩ := Finset.mem_filter.mp hb
        exact ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last b, hwb⟩,
          Fin.ext rfl⟩
    constructor
    · unfold solWeight
      have hc1 : ∀ S : Finset (Fin (n + 1)), S.card = ∑ a : Fin (n + 1), if a ∈ S then 1 else 0 := fun _ => by simp
      have hc2 : ∀ S : Finset (Fin n), S.card = ∑ a : Fin n, if a ∈ S then 1 else 0 := fun _ => by simp
      rw [hc1, hc2, Fin.sum_univ_castSucc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · unfold solE
      rw [Fin.sum_univ_castSucc]
      have hlast : (if w (Fin.last n) = true then
          2 ^ (n + 1 - 1 - (Fin.last n).val) * 3 ^ solPrefixCount w (Fin.last n) else 0) =
          if w (Fin.last n) = true then 3 ^ solWeight w₀ else 0 := by simp [hlast_pref]
      have hpre : ∑ a : Fin n,
          (if w a.castSucc = true then
            2 ^ (n + 1 - 1 - a.castSucc.val) * 3 ^ solPrefixCount w a.castSucc else 0) =
          2 * ∑ a : Fin n,
            (if w₀ a = true then 2 ^ (n - 1 - a.val) * 3 ^ solPrefixCount w₀ a else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hpref]
        by_cases hwa : w a.castSucc = true
        · have hwa' : w₀ a = true := hwa
          simp only [hwa, hwa', ↓reduceIte, Fin.val_castSucc]
          have hexp : n + 1 - 1 - a.val = (n - 1 - a.val) + 1 := by omega
          rw [hexp, pow_succ]; ring
        · have hwa' : w₀ a ≠ true := hwa
          simp [hwa, hwa']
      rw [hlast, hpre]
  have hsum0 : ∑ w ∈ W0, eReal (-(φ * (solE (n + 1) w : ℝ))) = solP n s (2 * φ) := by
    unfold solP
    refine Finset.sum_bij (fun w _ => (fun i : Fin n => w i.castSucc)) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwW, hwlast⟩ := Finset.mem_filter.mp hw
      have hws : solWeight w = s := (Finset.mem_filter.mp hwW).2
      have hd := (hsol_decomp w).1
      rw [hwlast] at hd; simp at hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun heq j) i
      rw [h1, h2]
    · intro w₀ hw₀
      refine ⟨Fin.snoc (α := fun _ => Bool) w₀ false, ?_, ?_⟩
      · have hws : solWeight w₀ = s := (Finset.mem_filter.mp hw₀).2
        have hsnoc_init : (fun i : Fin n => Fin.snoc (α := fun _ => Bool) w₀ false i.castSucc) = w₀ := by
          funext i; simp [Fin.snoc]
        have hd := (hsol_decomp (Fin.snoc (α := fun _ => Bool) w₀ false)).1
        rw [Fin.snoc_last (α := fun _ => Bool), hsnoc_init] at hd; simp at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
          Fin.snoc_last (α := fun _ => Bool) _ _⟩
      · funext i; simp [Fin.snoc]
    · intro w hw
      have hwlast := (Finset.mem_filter.mp hw).2
      have hd := (hsol_decomp w).2
      rw [hwlast] at hd; simp at hd
      rw [hd]; push_cast; congr 1; ring
  have hsum1 : ∑ w ∈ W1, eReal (-(φ * (solE (n + 1) w : ℝ))) =
      if 1 ≤ s then eReal (-((3 : ℝ) ^ (s - 1) * φ)) * solP n (s - 1) (2 * φ) else 0 := by
    by_cases hs : 1 ≤ s
    · simp only [hs, ↓reduceIte]
      unfold solP
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun w _ => (fun i : Fin n => w i.castSucc)) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwW, hwlast⟩ := Finset.mem_filter.mp hw
        have hws : solWeight w = s := (Finset.mem_filter.mp hwW).2
        have hd := (hsol_decomp w).1
        rw [hwlast] at hd; simp at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        rw [h1, h2]
      · intro w₀ hw₀
        refine ⟨Fin.snoc (α := fun _ => Bool) w₀ true, ?_, ?_⟩
        · have hws : solWeight w₀ = s - 1 := (Finset.mem_filter.mp hw₀).2
          have hsnoc_init : (fun i : Fin n => Fin.snoc (α := fun _ => Bool) w₀ true i.castSucc) = w₀ := by
            funext i; simp [Fin.snoc]
          have hd := (hsol_decomp (Fin.snoc (α := fun _ => Bool) w₀ true)).1
          rw [Fin.snoc_last (α := fun _ => Bool), hsnoc_init] at hd; simp at hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
            Fin.snoc_last (α := fun _ => Bool) _ _⟩
        · funext i; simp [Fin.snoc]
      · intro w hw
        obtain ⟨hwW, hwlast⟩ := Finset.mem_filter.mp hw
        have hws : solWeight w = s := (Finset.mem_filter.mp hwW).2
        have hd1 := (hsol_decomp w).1
        have hd2 := (hsol_decomp w).2
        rw [hwlast] at hd1 hd2; simp at hd1 hd2
        have hwo : solWeight (fun i : Fin n => w i.castSucc) = s - 1 := by omega
        rw [hd2, hwo, ← eReal_add]
        congr 1; push_cast; ring
    · simp only [hs, ↓reduceIte]
      have hemp : W1 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hwW hlast
        have hws : solWeight w = s := (Finset.mem_filter.mp hwW).2
        have hd := (hsol_decomp w).1
        rw [hlast] at hd; simp at hd; omega
      rw [hemp, Finset.sum_empty]
  change ∑ w ∈ W, eReal (-(φ * (solE (n + 1) w : ℝ))) = _
  rw [hpart, Finset.sum_union hdisj, hsum0, hsum1]

private lemma solVec_last_bit_recurrence' (n s : ℕ) (u : ℂ) (φ : ℝ) :
    solVec (n + 1) u φ s =
      (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        (solVec n u (2 * φ) s +
          if 1 ≤ s then u * eReal (-((3 : ℝ) ^ (s - 1) * φ)) * solVec n u (2 * φ) (s - 1) else 0) := by
  unfold solVec solNormScale
  have hpos : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [solP_last_bit_recurrence, pow_succ, mul_inv]
  push_cast
  split_ifs with hs
  · have hupow : u ^ s = u * u ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [hupow]; ring
  · ring

end SharedHelpers

/-! ============================================================================================
## PILLAR 1: True-`G_∞` `SOL` Universal `η_min(L₀) = 0` & Exact Two-Sided 2-Step Parseval–IPR
## Equivalence (`Wave 264C` Theorems 1–3)
============================================================================================ -/

section Pillar1SOL

/-- `L`-step normalized `SOL` transfer operator `U_u^{(L)}(φ)` acting on sequences `x : ℕ → ℂ`:
    `(U_u^{(L)}(φ) x)_s = ∑_{k=0}^{\min(L, s)} v_{L, k}^{(u)}(3^{s - k} φ) x_{s - k}`. -/
noncomputable def solU (L : ℕ) (u : ℂ) (φ : ℝ) (x : ℕ → ℂ) (s : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (L + 1),
    if k ≤ s then solVec L u ((3 : ℝ) ^ (s - k) * φ) k * x (s - k) else 0

/-- Squared `ℓ²`-norm `‖U_u^{(L)}(φ) x‖₂²` for `x` supported on `Finset.range N`. -/
noncomputable def solNormSq (L : ℕ) (u : ℂ) (φ : ℝ) (N : ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ s ∈ Finset.range (N + L), ‖solU L u φ x s‖ ^ 2

/-- Worst-case `L₀`-step block drop functional `η_{L₀}^{(u)}(θ, x)` for `x` supported on `range N`. -/
noncomputable def solEta (L₀ : ℕ) (u : ℂ) (θ : ℝ) (N : ℕ) (x : ℕ → ℂ) : ℝ :=
  1 - ((2 : ℝ) ^ L₀)⁻¹ * ∑ r ∈ Finset.range (2 ^ L₀),
    Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) N x)

/-- Sparse unit vector `x^{(K)} = K^{-1/2} ∑_{a=0}^{K-1} e_{a(L₀ + 1)}`. -/
noncomputable def solSparseVec (L₀ K : ℕ) : ℕ → ℂ :=
  fun j => if j % (L₀ + 1) = 0 ∧ j / (L₀ + 1) < K then (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Inverse Participation Ratio `IPR(x) = ∑_{j=0}^{N-1} ‖x_j‖⁴`. -/
noncomputable def solIPR (N : ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range N, ‖x j‖ ^ 4

/-- Period `P_{L₀} = max(4, 2^{L₀ - 2})` for the universal `y_s = i^s` LTE cancellation theorem. -/
def solLTEPeriod (L₀ : ℕ) : ℕ := max 4 (2 ^ (L₀ - 2))

private lemma solU_zero (u : ℂ) (φ : ℝ) (x : ℕ → ℂ) (s : ℕ) :
    solU 0 u φ x s = x s := by
  unfold solU solVec solNormScale solP
  have huniq : Finset.univ.filter (fun w : Fin 0 → Bool => solWeight w = 0) = {Fin.elim0} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext i; exact i.elim0
    · intro hw; subst hw; simp [solWeight]
  rw [Finset.sum_range_one, ite_eq_left (Nat.zero_le s), Nat.sub_zero, huniq]
  simp [solE, eReal_zero]

private lemma solU_one (u : ℂ) (φ : ℝ) (x : ℕ → ℂ) (s : ℕ) :
    solU 1 u φ x s =
      (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        (x s + if 1 ≤ s then u * eReal (-((3 : ℝ) ^ (s - 1) * φ)) * x (s - 1) else 0) := by
  unfold solU
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hv0 : ∀ ψ : ℝ, solVec 1 u ψ 0 = (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) := fun ψ => by
    unfold solVec solNormScale solP
    have huniq : Finset.univ.filter (fun w : Fin 1 → Bool => solWeight w = 0) = {fun _ => false} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw; funext i
        by_contra h
        have ht : w i = true := by cases hwi : w i <;> simp_all
        have hpos : 0 < solWeight w := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        omega
      · intro hw; subst hw; simp [solWeight]
    simp [huniq, solE, eReal_zero]
  have hv1 : ∀ ψ : ℝ, solVec 1 u ψ 1 =
      (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) * u * eReal (-ψ) := fun ψ => by
    unfold solVec solNormScale solP
    have huniq : Finset.univ.filter (fun w : Fin 1 → Bool => solWeight w = 1) = {fun _ => true} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw; funext i
        have h0 : i = 0 := Fin.eq_zero i
        subst h0
        by_contra h
        have hf : w 0 = false := by cases hwi : w 0 <;> simp_all
        have hzero : solWeight w = 0 := by
          unfold solWeight; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _; rw [Fin.eq_zero a, hf]; decide
        omega
      · intro hw; subst hw; simp [solWeight]
    have hE : solE 1 (fun _ => true) = 1 := by simp [solE, solPrefixCount]
    simp [huniq, hE]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hv0, hv1]
  split_ifs <;> ring

private lemma solU_succ (L : ℕ) (u : ℂ) (φ : ℝ) (x : ℕ → ℂ) (s : ℕ) :
    solU (L + 1) u φ x s = solU 1 u φ (solU L u (2 * φ) x) s := by
  rw [solU_one]
  unfold solU
  have h1 : ∑ k ∈ Finset.range (L + 2),
      (if k ≤ s then solVec (L + 1) u ((3 : ℝ) ^ (s - k) * φ) k * x (s - k) else 0) =
      (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        ((∑ k ∈ Finset.range (L + 2),
            if k ≤ s then solVec L u (2 * ((3 : ℝ) ^ (s - k) * φ)) k * x (s - k) else 0) +
         (∑ k ∈ Finset.range (L + 2),
            if k ≤ s ∧ 1 ≤ k then
              u * eReal (-((3 : ℝ) ^ (k - 1) * ((3 : ℝ) ^ (s - k) * φ))) *
                solVec L u (2 * ((3 : ℝ) ^ (s - k) * φ)) (k - 1) * x (s - k)
            else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hks : k ≤ s
    · rw [ite_eq_left hks, ite_eq_left hks, solVec_last_bit_recurrence']
      by_cases hk1 : 1 ≤ k
      · rw [ite_eq_left hk1, ite_eq_left ⟨hks, hk1⟩]; ring
      · rw [ite_eq_right hk1, ite_eq_right (fun h => hk1 h.2)]; ring
    · rw [ite_eq_right hks, ite_eq_right hks, ite_eq_right (fun h => hks h.1)]; ring
  rw [h1]
  have hA : ∑ k ∈ Finset.range (L + 2),
      (if k ≤ s then solVec L u (2 * ((3 : ℝ) ^ (s - k) * φ)) k * x (s - k) else 0) =
      ∑ k ∈ Finset.range (L + 1),
        if k ≤ s then solVec L u ((3 : ℝ) ^ (s - k) * (2 * φ)) k * x (s - k) else 0 := by
    rw [Finset.sum_range_succ]
    have hgt : ∀ ψ : ℝ, solVec L u ψ (L + 1) = 0 := fun ψ => by
      unfold solVec solP
      have hemp : Finset.univ.filter (fun w : Fin L → Bool => solWeight w = L + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro w _
        have := solWeight_le_len w; omega
      rw [hemp, Finset.sum_empty, mul_zero]
    rw [hgt, zero_mul, ite_self, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hks : k ≤ s
    · rw [ite_eq_left hks, ite_eq_left hks]; congr 2; ring
    · rw [ite_eq_right hks, ite_eq_right hks]
  have hB : ∑ k ∈ Finset.range (L + 2),
      (if k ≤ s ∧ 1 ≤ k then
        u * eReal (-((3 : ℝ) ^ (k - 1) * ((3 : ℝ) ^ (s - k) * φ))) *
          solVec L u (2 * ((3 : ℝ) ^ (s - k) * φ)) (k - 1) * x (s - k)
      else 0) =
      if 1 ≤ s then
        u * eReal (-((3 : ℝ) ^ (s - 1) * φ)) *
          ∑ k ∈ Finset.range (L + 1),
            if k ≤ s - 1 then solVec L u ((3 : ℝ) ^ (s - 1 - k) * (2 * φ)) k * x (s - 1 - k) else 0
      else 0 := by
    rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
    by_cases hs1 : 1 ≤ s
    · rw [ite_eq_left hs1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (k + 1 ≤ s ∧ 1 ≤ k + 1) ↔ k ≤ s - 1 := by omega
      by_cases hks : k ≤ s - 1
      · rw [ite_eq_left (hiff.mpr hks), ite_eq_left hks]
        have hsub : s - (k + 1) = s - 1 - k := by omega
        have hpow : (3 : ℝ) ^ k * ((3 : ℝ) ^ (s - 1 - k) * φ) = (3 : ℝ) ^ (s - 1) * φ := by
          rw [← mul_assoc, ← pow_add, show k + (s - 1 - k) = s - 1 by omega]
        rw [Nat.add_sub_cancel, hsub, hpow]
        have harg2 : 2 * ((3 : ℝ) ^ (s - 1 - k) * φ) = (3 : ℝ) ^ (s - 1 - k) * (2 * φ) := by ring
        rw [harg2]; ring
      · rw [ite_eq_right (mt hiff.mp hks), ite_eq_right hks, mul_zero]
    · rw [ite_eq_right hs1]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right (by omega)]
  rw [hA, hB]

private lemma solU_add (a b : ℕ) (u : ℂ) (φ : ℝ) (x : ℕ → ℂ) (s : ℕ) :
    solU (a + b) u φ x s = solU b u φ (solU a u ((2 : ℝ) ^ b * φ) x) s := by
  induction b generalizing φ s with
  | zero => simp [solU_zero]
  | succ b ih =>
    conv_lhs => rw [← Nat.add_assoc, solU_succ]
    conv_rhs => rw [solU_succ]
    have hfun : solU (a + b) u (2 * φ) x = solU b u (2 * φ) (solU a u ((2 : ℝ) ^ (b + 1) * φ) x) := by
      funext t
      rw [ih (2 * φ) t]
      congr 2; rw [pow_succ]; ring
    rw [hfun]

private lemma solU_smul (L : ℕ) (u : ℂ) (φ : ℝ) (c : ℂ) (x : ℕ → ℂ) (s : ℕ) :
    solU L u φ (fun t => c * x t) s = c * solU L u φ x s := by
  unfold solU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

private lemma solU_sparse_disjoint (L₀ K : ℕ) (hK : 1 ≤ K) (u : ℂ) (φ : ℝ) :
    solNormSq L₀ u φ (K * (L₀ + 1)) (solSparseVec L₀ K) =
      ((K : ℝ))⁻¹ * ∑ a ∈ Finset.range K, solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Split `range (K * (L₀ + 1) + L₀)` into `K` disjoint blocks of size `L₀ + 1` plus zero tail.
  have hzero_tail : ∀ s : ℕ, K * (L₀ + 1) ≤ s → solU L₀ u φ (solSparseVec L₀ K) s = 0 := by
    intro s hs
    unfold solU solSparseVec
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkL : k ≤ L₀ := by have := Finset.mem_range.mp hk; omega
    split_ifs with hks hcond
    · exfalso
      obtain ⟨hmod, hdiv⟩ := hcond
      have hmul : (s - k) = (L₀ + 1) * ((s - k) / (L₀ + 1)) := by
        have := Nat.div_add_mod (s - k) (L₀ + 1); omega
      have hle : (s - k) / (L₀ + 1) ≤ K - 1 := by omega
      have hbound : s - k ≤ (K - 1) * (L₀ + 1) := by
        calc s - k = (L₀ + 1) * ((s - k) / (L₀ + 1)) := hmul
          _ ≤ (L₀ + 1) * (K - 1) := Nat.mul_le_mul_left _ hle
          _ = (K - 1) * (L₀ + 1) := mul_comm _ _
      have hK1 : K * (L₀ + 1) = (K - 1) * (L₀ + 1) + (L₀ + 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hK]
      omega
    · ring
    · rfl
  have hblock : ∀ a < K, ∀ k ≤ L₀,
      solU L₀ u φ (solSparseVec L₀ K) (a * (L₀ + 1) + k) =
        (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * solVec L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) k := by
    intro a ha k hk
    unfold solU
    rw [Finset.sum_eq_single k]
    · have hle : k ≤ a * (L₀ + 1) + k := Nat.le_add_left k _
      rw [ite_eq_left hle, Nat.add_sub_cancel]
      unfold solSparseVec
      have hmod : a * (L₀ + 1) % (L₀ + 1) = 0 := Nat.mul_mod_left a (L₀ + 1)
      have hdiv : a * (L₀ + 1) / (L₀ + 1) = a := Nat.mul_div_cancel a (Nat.succ_pos L₀)
      rw [ite_eq_left ⟨hmod, by rw [hdiv]; exact ha⟩]; ring
    · intro k' hk' hne
      have hk'L : k' ≤ L₀ := by have := Finset.mem_range.mp hk'; omega
      split_ifs with hle
      · unfold solSparseVec
        have hnot : ¬ ((a * (L₀ + 1) + k - k') % (L₀ + 1) = 0 ∧
            (a * (L₀ + 1) + k - k') / (L₀ + 1) < K) := by
          intro ⟨hmod, _⟩
          have hdvd : (L₀ + 1) ∣ (a * (L₀ + 1) + k - k') := Nat.dvd_of_mod_eq_zero hmod
          by_cases hkk : k' ≤ k
          · have hsub : a * (L₀ + 1) + k - k' = a * (L₀ + 1) + (k - k') := by omega
            rw [hsub] at hdvd
            have hd2 : (L₀ + 1) ∣ (k - k') := (Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd
            have hpos : 0 < k - k' := by omega
            have hlt : k - k' < L₀ + 1 := by omega
            exact absurd (Nat.le_of_dvd hpos hd2) (not_le.mpr hlt)
          · have ha1 : 1 ≤ a := by
              by_contra h0
              have ha0 : a = 0 := by omega
              subst ha0; simp at hle; omega
            have hsub : a * (L₀ + 1) + k - k' = (a - 1) * (L₀ + 1) + (L₀ + 1 + k - k') := by
              have : a * (L₀ + 1) = (a - 1) * (L₀ + 1) + (L₀ + 1) := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel ha1]
              omega
            rw [hsub] at hdvd
            have hd2 : (L₀ + 1) ∣ (L₀ + 1 + k - k') := (Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd
            have hpos : 0 < L₀ + 1 + k - k' := by omega
            have hlt : L₀ + 1 + k - k' < L₀ + 1 := by omega
            exact absurd (Nat.le_of_dvd hpos hd2) (not_le.mpr hlt)
        rw [ite_eq_right hnot, mul_zero]
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  unfold solNormSq
  rw [Finset.sum_range_add]
  have htail0 : ∑ x ∈ Finset.range L₀, ‖solU L₀ u φ (solSparseVec L₀ K) (K * (L₀ + 1) + x)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hzero_tail _ (Nat.le_add_right _ _), norm_zero, zero_pow (by decide)]
  rw [htail0, add_zero]
  have hsum_blocks_gen : ∀ (F : ℕ → ℝ) (M : ℕ),
      ∑ s ∈ Finset.range (M * (L₀ + 1)), F s =
      ∑ a ∈ Finset.range M, ∑ k ∈ Finset.range (L₀ + 1), F (a * (L₀ + 1) + k) := by
    intro F M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_one_mul, Finset.sum_range_add, ih]
      conv_rhs => rw [Finset.sum_range_succ]
  rw [hsum_blocks_gen (fun s => ‖solU L₀ u φ (solSparseVec L₀ K) s‖ ^ 2) K, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haK : a < K := Finset.mem_range.mp ha
  unfold solDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkL : k ≤ L₀ := by have := Finset.mem_range.mp hk; omega
  rw [hblock a haK k hkL, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hKpos.le]

/-- **Theorem 1A (`theorem_sol_sparse_3pow_orthogonality`):**
    Exact 6-line sparse-vector `3^{L₀ + 1}`-orthogonality (`Wave 264C` Theorem 1A):
    for EVERY `L₀ ≥ 1`, EVERY `u : ℂ`, and EVERY `a ≠ b`, the sparse fluctuations
    `g_a(φ) := solDensity L₀ u (3^{a(L₀ + 1)} φ) - 1` have zero mean and are pairwise
    `L²([0, 1])`-orthogonal, yielding the exact variance identity for `x^{(K)}`. -/
theorem theorem_sol_sparse_3pow_orthogonality (L₀ : ℕ) (_hL₀ : 1 ≤ L₀) (u : ℂ) :
    (∀ a : ℕ, ∫ φ in (0 : ℝ)..1, (solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1) = 0) ∧
    (∀ a b : ℕ, a ≠ b →
      ∫ φ in (0 : ℝ)..1,
        (solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1) *
        (solDensity L₀ u ((3 : ℝ) ^ (b * (L₀ + 1)) * φ) - 1) = 0) ∧
    (∀ K : ℕ, 1 ≤ K →
      ∫ φ in (0 : ℝ)..1, (solNormSq L₀ u φ (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2 =
        ((K : ℝ))⁻¹ * ∫ φ in (0 : ℝ)..1, (solDensity L₀ u φ - 1) ^ 2) := by
  have hmean : ∀ a : ℕ, ∫ φ in (0 : ℝ)..1, (solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1) = 0 := by
    intro a
    have hcont : Continuous (fun φ : ℝ => solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ)) :=
      (continuous_solDensity' L₀ u).comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)]
    have hpow : ((3 : ℝ) ^ (a * (L₀ + 1))) = ((3 ^ (a * (L₀ + 1)) : ℕ) : ℝ) := by push_cast; rfl
    rw [hpow, integral_periodic_mul_nat (continuous_solDensity' L₀ u) (solDensity_add_one' L₀ u)
      (3 ^ (a * (L₀ + 1))) (Nat.one_le_pow _ 3 (by decide)), integral_solDensity_eq_one]
    simp
  -- Complex Fourier expansion of `solDensity L₀ u φ`: frequencies lie in `{m : |m| < 3^{L₀}}`.
  have hdensity_eq : ∀ ψ : ℝ, (solDensity L₀ u ψ : ℂ) =
      ∑ s ∈ Finset.range (L₀ + 1),
        ((((solNormScale L₀ u)⁻¹ : ℝ) ^ 2 * ‖u‖ ^ (2 * s) : ℝ) : ℂ) *
        ∑ w₁ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s),
        ∑ w₂ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s),
          eReal ((((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) : ℤ) : ℝ) * ψ) := fun ψ => by
    unfold solDensity
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold solVec solP
    have hscale : starRingEnd ℂ (((solNormScale L₀ u)⁻¹ : ℝ) : ℂ) = (((solNormScale L₀ u)⁻¹ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hu_norm : u ^ s * starRingEnd ℂ (u ^ s) = ((‖u‖ ^ (2 * s) : ℝ) : ℂ) := by
      rw [map_pow, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_pow, ← pow_mul]
    rw [map_mul, map_mul, hscale, map_sum]
    set S_w : Finset (Fin L₀ → Bool) := Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s)
    calc (((solNormScale L₀ u)⁻¹ : ℝ) : ℂ) * u ^ s *
            (∑ w₁ ∈ S_w, eReal (-(ψ * (solE L₀ w₁ : ℝ)))) *
          ((((solNormScale L₀ u)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (u ^ s) *
            ∑ w₂ ∈ S_w, starRingEnd ℂ (eReal (-(ψ * (solE L₀ w₂ : ℝ)))))
        = ((((solNormScale L₀ u)⁻¹ : ℝ) : ℂ) * (((solNormScale L₀ u)⁻¹ : ℝ) : ℂ)) *
          (u ^ s * starRingEnd ℂ (u ^ s)) *
          ((∑ w₁ ∈ S_w, eReal (-(ψ * (solE L₀ w₁ : ℝ)))) *
           (∑ w₂ ∈ S_w, starRingEnd ℂ (eReal (-(ψ * (solE L₀ w₂ : ℝ)))))) := by ring
      _ = ((((solNormScale L₀ u)⁻¹ : ℝ) ^ 2 * ‖u‖ ^ (2 * s) : ℝ) : ℂ) *
          ∑ w₁ ∈ S_w, ∑ w₂ ∈ S_w,
            eReal ((((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) : ℤ) : ℝ) * ψ) := by
          rw [hu_norm, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [eReal_conj', ← eReal_add]
          congr 1; push_cast; ring
  -- Zero-frequency sum equals `1` (since `∫_0^1 solDensity = 1`).
  let c0 : ℂ := ∑ s ∈ Finset.range (L₀ + 1),
      ((((solNormScale L₀ u)⁻¹ : ℝ) ^ 2 * ‖u‖ ^ (2 * s) : ℝ) : ℂ) *
      ∑ w₁ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s),
      ∑ w₂ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s),
        if (solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) = 0 then (1 : ℂ) else 0
  have hc0_eq_one : c0 = 1 := by
    have hint1 : ∫ φ in (0 : ℝ)..1, (solDensity L₀ u φ : ℂ) = 1 := by
      rw [intervalIntegral.integral_ofReal, integral_solDensity_eq_one]; norm_num
    rw [← hint1]
    simp_rw [hdensity_eq]
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral_sum_finset]
      · refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [intervalIntegral_sum_finset]
        · refine Finset.sum_congr rfl fun w₂ _ => ?_
          exact (integral_eReal_int_mul' _).symm
        · intro w₂ _
          exact (continuous_eReal'.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
      · intro w₁ _
        exact (continuous_sum_finset _ _ fun w₂ _ =>
          continuous_eReal'.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    · intro s _
      exact (continuous_const.mul (continuous_sum_finset _ _ fun w₁ _ =>
        continuous_sum_finset _ _ fun w₂ _ =>
          continuous_eReal'.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  -- So `solDensity L₀ u ψ - 1` is a sum over strictly nonzero frequencies `1 ≤ |m| < 3^{L₀}`.
  have hfluct : ∀ ψ : ℝ, ((solDensity L₀ u ψ - 1 : ℝ) : ℂ) =
      ∑ s ∈ Finset.range (L₀ + 1),
        ((((solNormScale L₀ u)⁻¹ : ℝ) ^ 2 * ‖u‖ ^ (2 * s) : ℝ) : ℂ) *
        ∑ w₁ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s),
        ∑ w₂ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s),
          if (solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0 then
            eReal ((((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) : ℤ) : ℝ) * ψ)
          else 0 := fun ψ => by
    rw [Complex.ofReal_sub, Complex.ofReal_one, hdensity_eq ψ, ← hc0_eq_one]
    dsimp only [c0]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    by_cases h0 : (solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) = 0
    · simp [h0, eReal_zero]
    · simp [h0]
  -- Pairwise orthogonality for `a ≠ b`.
  have horth : ∀ a b : ℕ, a ≠ b →
      ∫ φ in (0 : ℝ)..1,
        (solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1) *
        (solDensity L₀ u ((3 : ℝ) ^ (b * (L₀ + 1)) * φ) - 1) = 0 := by
    suffices hlt : ∀ a b : ℕ, a < b →
        ∫ φ in (0 : ℝ)..1,
          (solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1) *
          (solDensity L₀ u ((3 : ℝ) ^ (b * (L₀ + 1)) * φ) - 1) = 0 by
      intro a b hab
      rcases lt_or_gt_of_ne hab with h | h
      · exact hlt a b h
      · have hcomm := hlt b a h
        simpa [mul_comm] using hcomm
    intro a b hab
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← intervalIntegral.integral_ofReal]
    have hprod_eq : ∀ φ : ℝ,
        (((solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1) *
          (solDensity L₀ u ((3 : ℝ) ^ (b * (L₀ + 1)) * φ) - 1) : ℝ) : ℂ) =
        ∑ s₁ ∈ Finset.range (L₀ + 1),
        ∑ s₂ ∈ Finset.range (L₀ + 1),
          (((((solNormScale L₀ u)⁻¹ : ℝ) ^ 2 * ‖u‖ ^ (2 * s₁) : ℝ) : ℂ) *
           ((((solNormScale L₀ u)⁻¹ : ℝ) ^ 2 * ‖u‖ ^ (2 * s₂) : ℝ) : ℂ)) *
          ∑ w₁ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₁),
          ∑ w₂ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₁),
          ∑ v₁ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₂),
          ∑ v₂ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₂),
            if ((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0 ∧
                (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ) ≠ 0) then
              eReal (((((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ)) * (3 : ℤ) ^ (a * (L₀ + 1)) +
                       ((solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ)) * (3 : ℤ) ^ (b * (L₀ + 1)) : ℤ) : ℝ) * φ)
            else 0 := fun φ => by
      rw [Complex.ofReal_mul, hfluct, hfluct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      have hmul4 : ∀ (c₁ c₂ : ℂ) (x₁ x₂ : ℂ), (c₁ * x₁) * (c₂ * x₂) = (c₁ * c₂) * (x₁ * x₂) :=
        fun _ _ _ _ => by ring
      rw [hmul4]; congr 1
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₂ _ => ?_
      by_cases h1 : (solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0
      · by_cases h2 : (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ) ≠ 0
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, ← eReal_add]
          congr 1; push_cast; ring
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hprod_eq]
    -- Every nonzero frequency combination is strictly nonzero because `3^{(b-a)(L₀+1)} ≥ 3^{L₀+1} > 3^{L₀}`.
    have hfreq_ne : ∀ (w₁ w₂ v₁ v₂ : Fin L₀ → Bool),
        (solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0 →
        (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ) ≠ 0 →
        ((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ)) * (3 : ℤ) ^ (a * (L₀ + 1)) +
        ((solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ)) * (3 : ℤ) ^ (b * (L₀ + 1)) ≠ 0 := by
      intro w₁ w₂ v₁ v₂ _ hv h0
      set m₁ : ℤ := (solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ)
      set m₂ : ℤ := (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ)
      have hm₁_abs : |m₁| < (3 : ℤ) ^ L₀ := by
        have h1 : (solE L₀ w₁ : ℤ) < (3 : ℤ) ^ L₀ := by exact_mod_cast solE_lt_three_pow L₀ w₁
        have h2 : (solE L₀ w₂ : ℤ) < (3 : ℤ) ^ L₀ := by exact_mod_cast solE_lt_three_pow L₀ w₂
        have h10 : 0 ≤ (solE L₀ w₁ : ℤ) := Nat.cast_nonneg _
        have h20 : 0 ≤ (solE L₀ w₂ : ℤ) := Nat.cast_nonneg _
        rw [abs_lt]; constructor <;> linarith
      have hfactor : (3 : ℤ) ^ (b * (L₀ + 1)) = (3 : ℤ) ^ (a * (L₀ + 1)) * (3 : ℤ) ^ ((b - a) * (L₀ + 1)) := by
        rw [← pow_add]; congr 1
        have : a * (L₀ + 1) + (b - a) * (L₀ + 1) = b * (L₀ + 1) := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hab.le]
        exact this.symm
      rw [hfactor] at h0
      have hfac2 : (3 : ℤ) ^ (a * (L₀ + 1)) * (m₁ + m₂ * (3 : ℤ) ^ ((b - a) * (L₀ + 1))) = 0 := by
        linarith
      have h3ne : (3 : ℤ) ^ (a * (L₀ + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsum0 : m₁ + m₂ * (3 : ℤ) ^ ((b - a) * (L₀ + 1)) = 0 :=
        (mul_eq_zero.mp hfac2).resolve_left h3ne
      have hm2_ge1 : (1 : ℤ) ≤ |m₂| := Int.one_le_abs hv
      have hpow_ge : (3 : ℤ) ^ L₀ ≤ (3 : ℤ) ^ ((b - a) * (L₀ + 1)) := by
        have hexp : L₀ ≤ (b - a) * (L₀ + 1) := by
          have hba : 1 ≤ b - a := by omega
          calc L₀ ≤ 1 * (L₀ + 1) := by omega
            _ ≤ (b - a) * (L₀ + 1) := Nat.mul_le_mul_right _ hba
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hexp
      have heq_abs : |m₁| = |m₂| * (3 : ℤ) ^ ((b - a) * (L₀ + 1)) := by
        have h1 : m₁ = -(m₂ * (3 : ℤ) ^ ((b - a) * (L₀ + 1))) := by linarith
        rw [h1, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) _)]
      have hge : (3 : ℤ) ^ L₀ ≤ |m₁| := by
        rw [heq_abs]
        calc (3 : ℤ) ^ L₀ ≤ 1 * (3 : ℤ) ^ ((b - a) * (L₀ + 1)) := by linarith
          _ ≤ |m₂| * (3 : ℤ) ^ ((b - a) * (L₀ + 1)) :=
              mul_le_mul_of_nonneg_right hm2_ge1 (pow_nonneg (by norm_num) _)
      linarith
    -- Integrate term-by-term; every term integrates to `0`.
    have hint_term : ∀ (w₁ w₂ v₁ v₂ : Fin L₀ → Bool),
        ∫ φ in (0 : ℝ)..1,
          (if ((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0 ∧
               (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ) ≠ 0) then
            eReal (((((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ)) * (3 : ℤ) ^ (a * (L₀ + 1)) +
                     ((solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ)) * (3 : ℤ) ^ (b * (L₀ + 1)) : ℤ) : ℝ) * φ)
           else 0) = 0 := by
      intro w₁ w₂ v₁ v₂
      by_cases hc : (solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0 ∧ (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ) ≠ 0
      · simp_rw [ite_eq_left hc]
        rw [integral_eReal_int_mul', ite_eq_right (hfreq_ne w₁ w₂ v₁ v₂ hc.1 hc.2)]
      · simp_rw [ite_eq_right hc]; simp
    have hcont_inner : ∀ (w₁ w₂ v₁ v₂ : Fin L₀ → Bool), Continuous (fun φ : ℝ =>
        if ((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0 ∧
            (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ) ≠ 0) then
          eReal (((((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ)) * (3 : ℤ) ^ (a * (L₀ + 1)) +
                   ((solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ)) * (3 : ℤ) ^ (b * (L₀ + 1)) : ℤ) : ℝ) * φ)
        else 0) := fun w₁ w₂ v₁ v₂ => by
      split_ifs
      · exact continuous_eReal'.comp (continuous_const.mul continuous_id)
      · exact continuous_const
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_eq_zero fun s₁ _ => ?_
      rw [intervalIntegral_sum_finset]
      · refine Finset.sum_eq_zero fun s₂ _ => ?_
        rw [intervalIntegral.integral_const_mul]
        have hinner0 : ∫ φ in (0 : ℝ)..1,
            ∑ w₁ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₁),
            ∑ w₂ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₁),
            ∑ v₁ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₂),
            ∑ v₂ ∈ Finset.univ.filter (fun w : Fin L₀ → Bool => solWeight w = s₂),
              (if ((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ) ≠ 0 ∧
                   (solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ) ≠ 0) then
                eReal (((((solE L₀ w₂ : ℤ) - (solE L₀ w₁ : ℤ)) * (3 : ℤ) ^ (a * (L₀ + 1)) +
                         ((solE L₀ v₂ : ℤ) - (solE L₀ v₁ : ℤ)) * (3 : ℤ) ^ (b * (L₀ + 1)) : ℤ) : ℝ) * φ)
               else 0) = 0 := by
          rw [intervalIntegral_sum_finset]
          · refine Finset.sum_eq_zero fun w₁ _ => ?_
            rw [intervalIntegral_sum_finset]
            · refine Finset.sum_eq_zero fun w₂ _ => ?_
              rw [intervalIntegral_sum_finset]
              · refine Finset.sum_eq_zero fun v₁ _ => ?_
                rw [intervalIntegral_sum_finset]
                · exact Finset.sum_eq_zero fun v₂ _ => hint_term w₁ w₂ v₁ v₂
                · intro v₂ _; exact (hcont_inner w₁ w₂ v₁ v₂).intervalIntegrable 0 1
              · intro v₁ _; exact (continuous_sum_finset _ _ fun v₂ _ => hcont_inner w₁ w₂ v₁ v₂).intervalIntegrable 0 1
            · intro w₂ _; exact (continuous_sum_finset _ _ fun v₁ _ =>
                continuous_sum_finset _ _ fun v₂ _ => hcont_inner w₁ w₂ v₁ v₂).intervalIntegrable 0 1
          · intro w₁ _; exact (continuous_sum_finset _ _ fun w₂ _ =>
              continuous_sum_finset _ _ fun v₁ _ =>
                continuous_sum_finset _ _ fun v₂ _ => hcont_inner w₁ w₂ v₁ v₂).intervalIntegrable 0 1
        rw [hinner0, mul_zero]
      · intro s₂ _
        exact (continuous_const.mul (continuous_sum_finset _ _ fun w₁ _ =>
          continuous_sum_finset _ _ fun w₂ _ =>
            continuous_sum_finset _ _ fun v₁ _ =>
              continuous_sum_finset _ _ fun v₂ _ => hcont_inner w₁ w₂ v₁ v₂)).intervalIntegrable 0 1
    · intro s₁ _
      exact (continuous_sum_finset _ _ fun s₂ _ =>
        continuous_const.mul (continuous_sum_finset _ _ fun w₁ _ =>
          continuous_sum_finset _ _ fun w₂ _ =>
            continuous_sum_finset _ _ fun v₁ _ =>
              continuous_sum_finset _ _ fun v₂ _ => hcont_inner w₁ w₂ v₁ v₂)).intervalIntegrable 0 1
  refine ⟨hmean, horth, ?_⟩
  intro K hK
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℕ → ℝ → ℝ := fun a φ => solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1
  have hg_cont : ∀ a, Continuous (g a) := fun a =>
    ((continuous_solDensity' L₀ u).comp (continuous_const.mul continuous_id)).sub continuous_const
  have hrew : ∀ φ : ℝ, (solNormSq L₀ u φ (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2 =
      ((K : ℝ) ^ 2)⁻¹ * ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, g a φ * g b φ := fun φ => by
    rw [solU_sparse_disjoint L₀ K hK u φ]
    have hdiff : ((K : ℝ))⁻¹ * ∑ a ∈ Finset.range K, solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1 =
        ((K : ℝ))⁻¹ * ∑ a ∈ Finset.range K, g a φ := by
      dsimp only [g]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_sub,
          inv_mul_cancel₀ hKne]
    rw [hdiff, mul_pow, inv_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_sum_finset]
  · have hsum_diag : ∑ a ∈ Finset.range K,
        ∫ φ in (0 : ℝ)..1, ∑ b ∈ Finset.range K, g a φ * g b φ =
        ∑ a ∈ Finset.range K, ∫ φ in (0 : ℝ)..1, (solDensity L₀ u φ - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [intervalIntegral_sum_finset]
      · rw [Finset.sum_eq_single a]
        · have hsq : ∀ φ : ℝ, g a φ * g a φ = (solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) - 1) ^ 2 :=
            fun φ => (sq _).symm
          simp_rw [hsq]
          have hpow : ((3 : ℝ) ^ (a * (L₀ + 1))) = ((3 ^ (a * (L₀ + 1)) : ℕ) : ℝ) := by push_cast; rfl
          rw [hpow]
          exact integral_periodic_mul_nat (f := fun φ => (solDensity L₀ u φ - 1) ^ 2)
            (((continuous_solDensity' L₀ u).sub continuous_const).pow 2)
            (fun x => by rw [solDensity_add_one'])
            (3 ^ (a * (L₀ + 1))) (Nat.one_le_pow _ 3 (by decide))
        · intro b _ hba; exact horth a b (Ne.symm hba)
        · intro hna; exact absurd ha hna
      · intro b _; exact ((hg_cont a).mul (hg_cont b)).intervalIntegrable 0 1
    rw [hsum_diag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hKne]
  · intro a _
    exact (continuous_sum_finset _ _ fun b _ => (hg_cont a).mul (hg_cont b)).intervalIntegrable 0 1

/-- **Theorem 1B (`theorem_sol_eta_min_zero_all_L0`):**
    Universal vanishing of `η_min(L₀)` across ALL `L₀ ≥ 1` and ALL `u : ℂ` (`Wave 264C` Theorem 1A):
    `∫_0^1 η_{L₀}^{(u)}(θ, x^{(K)}) dθ ≤ (2 K)⁻¹ ∫_0^1 (f_{L₀}^{(u)}(φ) - 1)² dφ` for every `K ≥ 1`,
    and therefore `∫_0^1 η_{L₀}^{(u)}(θ, x^{(K)}) dθ → 0` as `K → ∞`. -/
theorem theorem_sol_eta_min_zero_all_L0 (L₀ : ℕ) (hL₀ : 1 ≤ L₀) (u : ℂ) :
    (∀ K : ℕ, 1 ≤ K →
      ∫ θ in (0 : ℝ)..1, solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K) ≤
        ((2 * (K : ℝ)))⁻¹ * ∫ φ in (0 : ℝ)..1, (solDensity L₀ u φ - 1) ^ 2) ∧
    Filter.Tendsto
      (fun K : ℕ => ∫ θ in (0 : ℝ)..1, solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ K : ℕ, 1 ≤ K →
      0 ≤ ∫ θ in (0 : ℝ)..1, solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K) ∧
      ∫ θ in (0 : ℝ)..1, solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K) ≤
        ((2 * (K : ℝ)))⁻¹ * ∫ φ in (0 : ℝ)..1, (solDensity L₀ u φ - 1) ^ 2 := by
    intro K hK
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L₀ := by positivity
    -- First show `2^{-L₀} ∑_r solNormSq(...) = 1` for every `θ`, because `3^{a(L₀+1)}` is odd!
    have havg_sq : ∀ θ : ℝ,
        ((2 : ℝ) ^ L₀)⁻¹ * ∑ r ∈ Finset.range (2 ^ L₀),
          solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K) = 1 := by
      intro θ
      simp_rw [solU_sparse_disjoint L₀ K hK u]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ a ∈ Finset.range K,
          ((2 : ℝ) ^ L₀)⁻¹ * ∑ r ∈ Finset.range (2 ^ L₀),
            solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀)) = 1 := by
        intro a _
        set m : ℕ := 3 ^ (a * (L₀ + 1))
        have hcop : Nat.Coprime m (2 ^ L₀) := (by decide : Nat.Coprime 3 2).pow _ _
        -- `r ↦ (m * r) % 2^L₀` is a bijection on `Finset.range (2^L₀)`.
        have hbij : ∑ r ∈ Finset.range (2 ^ L₀),
            solDensity L₀ u ((m : ℝ) * ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀)) =
            ∑ r' ∈ Finset.range (2 ^ L₀),
              solDensity L₀ u (((m : ℝ) * θ + (r' : ℝ)) / (2 : ℝ) ^ L₀) := by
          refine Finset.sum_bij (fun r _ => (m * r) % 2 ^ L₀) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ < 2 ^ L₀ := Finset.mem_range.mp hr₁
            have h2 : r₂ < 2 ^ L₀ := Finset.mem_range.mp hr₂
            have hmod : (m * r₁ : ZMod (2 ^ L₀)) = (m * r₂ : ZMod (2 ^ L₀)) := by
              have hc : (((m * r₁) % 2 ^ L₀ : ℕ) : ZMod (2 ^ L₀)) =
                  (((m * r₂) % 2 ^ L₀ : ℕ) : ZMod (2 ^ L₀)) := by
                rw [heq]
              simpa [ZMod.natCast_mod] using hc
            have hunit : IsUnit (m : ZMod (2 ^ L₀)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
            have hrZ : (r₁ : ZMod (2 ^ L₀)) = (r₂ : ZMod (2 ^ L₀)) := hunit.mul_left_cancel hmod
            have hval := congrArg ZMod.val hrZ
            simpa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using hval
          · intro r' hr'
            have hr'lt : r' < 2 ^ L₀ := Finset.mem_range.mp hr'
            have hunit : IsUnit (m : ZMod (2 ^ L₀)) := (ZMod.isUnit_iff_coprime m (2 ^ L₀)).mpr hcop
            let uZ := hunit.unit
            let r : ℕ := (((↑(uZ⁻¹) : ZMod (2 ^ L₀)) * (r' : ZMod (2 ^ L₀)))).val
            refine ⟨r, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
            have hZ : ((m * r : ℕ) : ZMod (2 ^ L₀)) = (r' : ZMod (2 ^ L₀)) := by
              push_cast
              have hval : (r : ZMod (2 ^ L₀)) = (↑(uZ⁻¹) : ZMod (2 ^ L₀)) * (r' : ZMod (2 ^ L₀)) :=
                ZMod.natCast_zmod_val _
              rw [hval, ← mul_assoc]
              have hmu : (m : ZMod (2 ^ L₀)) * (↑(uZ⁻¹) : ZMod (2 ^ L₀)) = 1 := by
                rw [← hunit.unit_spec]; exact Units.mul_inv uZ
              rw [hmu, one_mul]
            have hval := congrArg ZMod.val hZ
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr'lt] at hval
            exact hval
          · intro r _
            set q : ℕ := (m * r) / 2 ^ L₀
            have hdiv : m * r = (m * r) % 2 ^ L₀ + 2 ^ L₀ * q := (Nat.mod_add_div (m * r) (2 ^ L₀)).symm
            have harg : (m : ℝ) * ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) =
                ((m : ℝ) * θ + (((m * r) % 2 ^ L₀ : ℕ) : ℝ)) / (2 : ℝ) ^ L₀ + ((q : ℤ) : ℝ) := by
              have hR : (m : ℝ) * (r : ℝ) = (((m * r) % 2 ^ L₀ : ℕ) : ℝ) + (2 : ℝ) ^ L₀ * (q : ℝ) := by
                exact_mod_cast hdiv
              have hne : (2 : ℝ) ^ L₀ ≠ 0 := h2L_pos.ne'
              have hqZ : ((q : ℤ) : ℝ) = (q : ℝ) := by norm_cast
              rw [hqZ]; field_simp [hne]; linarith
            rw [harg, solDensity_add_int']
        have hmR : ((3 : ℝ) ^ (a * (L₀ + 1))) = (m : ℝ) := by dsimp [m]; push_cast; rfl
        simp_rw [hmR]
        rw [hbij]
        exact solDensity_dyadic_avg_eq_one L₀ u ((m : ℝ) * θ)
      calc ((2 : ℝ) ^ L₀)⁻¹ * (((K : ℝ))⁻¹ * ∑ a ∈ Finset.range K,
              ∑ r ∈ Finset.range (2 ^ L₀),
                solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀)))
          = ((K : ℝ))⁻¹ * ∑ a ∈ Finset.range K,
              (((2 : ℝ) ^ L₀)⁻¹ * ∑ r ∈ Finset.range (2 ^ L₀),
                solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀))) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = ((K : ℝ))⁻¹ * ∑ _a ∈ Finset.range K, (1 : ℝ) := by
              congr 1; exact Finset.sum_congr rfl hinner
        _ = 1 := by simp [inv_mul_cancel₀ hKne]
    -- Pointwise identity and upper bound: `0 ≤ η(θ) ≤ (1/2) * 2^{-L₀} ∑_r (X_r² - 1)²`.
    have hpt : ∀ θ : ℝ,
        0 ≤ solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K) ∧
        solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K) ≤
          (1 / 2 : ℝ) * (((2 : ℝ) ^ L₀)⁻¹ * ∑ r ∈ Finset.range (2 ^ L₀),
            (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2) := by
      intro θ
      have hnn : ∀ r ∈ Finset.range (2 ^ L₀),
          0 ≤ Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K)) :=
        fun _ _ => Real.sqrt_nonneg _
      have hw_sum : ∑ _r ∈ Finset.range (2 ^ L₀), ((2 : ℝ) ^ L₀)⁻¹ = 1 := by
        simp
      have hEX2 : ∑ r ∈ Finset.range (2 ^ L₀), ((2 : ℝ) ^ L₀)⁻¹ *
          (Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K))) ^ 2 = 1 := by
        rw [← Finset.mul_sum]
        have hsq : ∀ r ∈ Finset.range (2 ^ L₀),
            (Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K))) ^ 2 =
            solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K) :=
          fun r _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [Finset.sum_congr rfl hsq]
        exact havg_sq θ
      have hid := (theorem_sol_Lblock_L1_variance_identity (Finset.range (2 ^ L₀))
        (fun _ => ((2 : ℝ) ^ L₀)⁻¹)
        (fun r => Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K)))
        (fun _ _ => inv_nonneg.mpr h2L_pos.le) hw_sum hnn hEX2).1
      have heta_eq : solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K) =
          (1 / 2 : ℝ) * (((2 : ℝ) ^ L₀)⁻¹ * ∑ r ∈ Finset.range (2 ^ L₀),
            (Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K)) - 1) ^ 2) := by
        unfold solEta
        rw [Finset.mul_sum, hid, ← Finset.mul_sum]
      rw [heta_eq]
      refine ⟨by positivity, ?_⟩
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
        (inv_nonneg.mpr h2L_pos.le)) (by norm_num)
      set X : ℝ := Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K))
      have hX0 : 0 ≤ X := Real.sqrt_nonneg _
      have hX2 : X ^ 2 = solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K) :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← hX2]
      have h1 : (X ^ 2 - 1) ^ 2 = (X - 1) ^ 2 * (X + 1) ^ 2 := by ring
      rw [h1]
      have hge1 : 1 ≤ (X + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (X - 1)]
    have hcont_normSq : Continuous (fun φ : ℝ => solNormSq L₀ u φ (K * (L₀ + 1)) (solSparseVec L₀ K)) := by
      have hfun : (fun φ : ℝ => solNormSq L₀ u φ (K * (L₀ + 1)) (solSparseVec L₀ K)) =
          fun φ => ((K : ℝ))⁻¹ * ∑ a ∈ Finset.range K, solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ) :=
        funext (solU_sparse_disjoint L₀ K hK u)
      rw [hfun]
      exact continuous_const.mul (continuous_sum_finset (Finset.range K)
        (fun a φ => solDensity L₀ u ((3 : ℝ) ^ (a * (L₀ + 1)) * φ))
        fun a _ => (continuous_solDensity' L₀ u).comp (continuous_const.mul continuous_id))
    have hcont_eta : Continuous (fun θ : ℝ => solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K)) := by
      unfold solEta
      exact continuous_const.sub (continuous_const.mul (continuous_sum_finset (Finset.range (2 ^ L₀))
        (fun r θ => Real.sqrt (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K)))
        fun r _ => Real.continuous_sqrt.comp (hcont_normSq.comp ((continuous_id.add continuous_const).div_const _))))
    have hcont_rhs : Continuous (fun θ : ℝ => (1 / 2 : ℝ) * (((2 : ℝ) ^ L₀)⁻¹ *
        ∑ r ∈ Finset.range (2 ^ L₀),
          (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2)) :=
      continuous_const.mul (continuous_const.mul (continuous_sum_finset (Finset.range (2 ^ L₀))
        (fun r θ => (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2)
        fun r _ => ((hcont_normSq.comp ((continuous_id.add continuous_const).div_const _)).sub continuous_const).pow 2))
    constructor
    · exact intervalIntegral.integral_nonneg (by norm_num) fun θ _ => (hpt θ).1
    · calc ∫ θ in (0 : ℝ)..1, solEta L₀ u θ (K * (L₀ + 1)) (solSparseVec L₀ K)
          ≤ ∫ θ in (0 : ℝ)..1, (1 / 2 : ℝ) * (((2 : ℝ) ^ L₀)⁻¹ * ∑ r ∈ Finset.range (2 ^ L₀),
              (solNormSq L₀ u ((θ + (r : ℝ)) / (2 : ℝ) ^ L₀) (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hcont_eta.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) fun θ _ => (hpt θ).2
        _ = (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..1,
              (solNormSq L₀ u φ (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2 := by
            rw [intervalIntegral.integral_const_mul,
                integral_dyadic_avg (f := fun φ => (solNormSq L₀ u φ (K * (L₀ + 1)) (solSparseVec L₀ K) - 1) ^ 2)
                  ((hcont_normSq.sub continuous_const).pow 2) L₀]
        _ = ((2 * (K : ℝ)))⁻¹ * ∫ φ in (0 : ℝ)..1, (solDensity L₀ u φ - 1) ^ 2 := by
            rw [(theorem_sol_sparse_3pow_orthogonality L₀ hL₀ u).2.2 K hK]; ring
  refine ⟨fun K hK => (hbound K hK).2, ?_⟩
  set C : ℝ := ∫ φ in (0 : ℝ)..1, (solDensity L₀ u φ - 1) ^ 2
  have htop : Filter.Tendsto (fun K : ℕ => ((2 * (K : ℝ)))⁻¹ * C) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun K : ℕ => ((K : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun K : ℕ => ((2 : ℝ))⁻¹ * ((K : ℝ))⁻¹ * C) Filter.atTop (nhds (((2 : ℝ))⁻¹ * 0 * C)) :=
      ((h1.const_mul _).mul_const C)
    simp only [mul_zero, zero_mul] at h2
    refine h2.congr fun K => by ring
  exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun K hK => (hbound K hK).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun K hK => (hbound K hK).2⟩) htop

private lemma three_pow_two_pow_lte (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℕ, u % 2 = 1 ∧ 3 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * u := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, rfl, by norm_num⟩
    · obtain ⟨u, hu_odd, hu_eq⟩ := ih (by omega)
      refine ⟨u + 2 ^ (k + 1) * u ^ 2, ?_, ?_⟩
      · have hev : (2 ^ (k + 1) * u ^ 2) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
        rw [Nat.add_mod, hu_odd, hev]
      · have hsq : 3 ^ (2 ^ (k + 1)) = (3 ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
        rw [hsq, hu_eq]
        have h1 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
          rw [← pow_succ', show k + 1 + 2 = k + 2 + 1 by omega]
        have h2 : (2 ^ (k + 2)) ^ 2 = 2 ^ (k + 1 + 2) * 2 ^ (k + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        calc (1 + 2 ^ (k + 2) * u) ^ 2
            = 1 + 2 * 2 ^ (k + 2) * u + (2 ^ (k + 2)) ^ 2 * u ^ 2 := by ring
          _ = 1 + 2 ^ (k + 1 + 2) * u + 2 ^ (k + 1 + 2) * 2 ^ (k + 1) * u ^ 2 := by rw [h2, ← h1]
          _ = 1 + 2 ^ (k + 1 + 2) * (u + 2 ^ (k + 1) * u ^ 2) := by ring

/-- **Theorem 2 (`theorem_sol_universal_i_pow_LTE_flatness`):**
    Exact 8-line universal `y_s = i^s` LTE half-period cancellation theorem (`Wave 264C` Theorem 1B):
    for EVERY `L₀ ≥ 1`, EVERY `r : ℕ`, and EVERY window `j₀ ≥ L₀`, on the period
    `P_{L₀} = max(4, 2^{L₀ - 2})`,
    `(P_{L₀})⁻¹ ∑_{s = j₀}^{j₀ + P_{L₀} - 1} ‖(U_1^{(L₀)}(r / 2^{L₀}) (i^·))_s‖² = 1` identically! -/
theorem theorem_sol_universal_i_pow_LTE_flatness (L₀ : ℕ) (hL₀ : 1 ≤ L₀) (r : ℕ)
    (j₀ : ℕ) (hj₀ : L₀ ≤ j₀) :
    ((solLTEPeriod L₀ : ℝ))⁻¹ *
      ∑ s ∈ Finset.Ico j₀ (j₀ + solLTEPeriod L₀),
        ‖solU L₀ 1 ((r : ℝ) / (2 : ℝ) ^ L₀) (fun s : ℕ => (Complex.I : ℂ) ^ s) s‖ ^ 2 = 1 := by
  let y : ℕ → ℂ := fun s => (Complex.I : ℂ) ^ s
  have hsqrt2_inv : (((Real.sqrt (1 + ‖(1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    norm_num
  -- Eigenvector identity for integer phase: `solU a 1 k y s = ((1 - I)/√2)^a * y s` for `s ≥ a`.
  have hU_int : ∀ (a : ℕ) (k : ℤ) (s : ℕ), a ≤ s →
      solU a 1 (k : ℝ) y s = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I)) ^ a * y s := by
    intro a
    induction a with
    | zero => intro k s _; simp [solU_zero]
    | succ a ih =>
      intro k s hs
      rw [solU_succ, solU_one, hsqrt2_inv, ite_eq_left (by omega), one_mul]
      have h2k : (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; ring
      rw [h2k, ih (2 * k) s (by omega), ih (2 * k) (s - 1) (by omega)]
      have he1 : eReal (-((3 : ℝ) ^ (s - 1) * (k : ℝ))) = 1 := by
        have harg : -((3 : ℝ) ^ (s - 1) * (k : ℝ)) = ((-((3 ^ (s - 1) : ℕ) * k) : ℤ) : ℝ) := by
          push_cast; ring
        rw [harg, eReal_int]
      have hy_prev : y (s - 1) = (-Complex.I) * y s := by
        dsimp only [y]
        conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
        linear_combination (Complex.I ^ (s - 1)) * Complex.I_sq
      rw [he1, one_mul, hy_prev, pow_succ]
      ring
  have hnorm_eig : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I)‖ = 1 := by
    have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I)‖ ^ 2 = 1 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I))]
  -- Core odd-`r` statement: for EVERY `L ≥ 1`, EVERY odd `r`, and EVERY `j₀ ≥ L`,
  -- the sum over `Ico j₀ (j₀ + solLTEPeriod L)` equals `solLTEPeriod L`.
  have hodd_main : ∀ (L : ℕ), 1 ≤ L → ∀ (r : ℕ), r % 2 = 1 → ∀ (j₀ : ℕ), L ≤ j₀ →
      ∑ s ∈ Finset.Ico j₀ (j₀ + solLTEPeriod L),
        ‖solU L 1 ((r : ℝ) / (2 : ℝ) ^ L) y s‖ ^ 2 = (solLTEPeriod L : ℝ) := by
    intro L
    induction L with
    | zero => intro h; omega
    | succ m ih =>
      intro _ r hr j₀ hj₀
      by_cases hm0 : m = 0
      · -- `L = 1`: `‖solU 1 1 (r/2) y s‖² = 1` for every `s ≥ 1`.
        subst hm0
        have hpt : ∀ s ∈ Finset.Ico j₀ (j₀ + solLTEPeriod 1),
            ‖solU 1 1 ((r : ℝ) / (2 : ℝ) ^ 1) y s‖ ^ 2 = 1 := by
          intro s hs
          have hs1 : 1 ≤ s := by have := (Finset.mem_Ico.mp hs).1; omega
          rw [solU_one, hsqrt2_inv, ite_eq_left hs1, one_mul, pow_one]
          have hodd3r : (-(3 ^ (s - 1) * r : ℤ)) % 2 = 1 := by
            have h3o : ((3 ^ (s - 1) : ℕ) : ℤ) % 2 = 1 := by
              exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
            have hro : (r : ℤ) % 2 = 1 := by exact_mod_cast hr
            have hp : ((3 ^ (s - 1) : ℕ) * (r : ℤ)) % 2 = 1 := by
              rw [Int.mul_emod, h3o, hro]; norm_num
            have hcast : ((3 ^ (s - 1) * r : ℤ)) = ((3 ^ (s - 1) : ℕ) : ℤ) * (r : ℤ) := by push_cast; rfl
            rw [hcast]; omega
          have he : eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / 2))) = -1 := by
            have harg : -((3 : ℝ) ^ (s - 1) * ((r : ℝ) / 2)) =
                ((-(3 ^ (s - 1) * r : ℤ) : ℤ) : ℝ) / 2 := by push_cast; ring
            rw [harg, eReal_odd_half' hodd3r]
          have hy_prev : y (s - 1) = (-Complex.I) * y s := by
            dsimp only [y]
            conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
            linear_combination (Complex.I ^ (s - 1)) * Complex.I_sq
          rw [he, hy_prev]
          have hfact : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (y s + -1 * (-Complex.I * y s)) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) * y s := by ring
          rw [hfact, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
              Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp only [y]
          rw [norm_pow, Complex.norm_I, one_pow]
          norm_num
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
            nsmul_eq_mul, mul_one]
      · by_cases hm1 : m = 1
        · -- `L = 2`: `solU 2 1 (r/4) y s` vanishes on one parity and has norm² = 2 on the other.
          subst hm1
          have hstep2 : ∀ s : ℕ, 2 ≤ s →
              solU 2 1 ((r : ℝ) / (2 : ℝ) ^ 2) y s =
                (((1 + Complex.I) / 2 : ℂ)) * y s *
                  (1 - Complex.I * eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4))) := by
            intro s hs
            rw [solU_succ, solU_one, hsqrt2_inv, ite_eq_left (by omega), one_mul]
            have h1_eval : ∀ t : ℕ, 1 ≤ t →
                solU 1 1 (2 * ((r : ℝ) / (2 : ℝ) ^ 2)) y t =
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) * y t := by
              intro t ht
              rw [solU_one, hsqrt2_inv, ite_eq_left ht, one_mul]
              have hodd3r : (-(3 ^ (t - 1) * r : ℤ)) % 2 = 1 := by
                have h3o : ((3 ^ (t - 1) : ℕ) : ℤ) % 2 = 1 := by
                  exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
                have hro : (r : ℤ) % 2 = 1 := by exact_mod_cast hr
                have hp : ((3 ^ (t - 1) : ℕ) * (r : ℤ)) % 2 = 1 := by
                  rw [Int.mul_emod, h3o, hro]; norm_num
                have hcast : ((3 ^ (t - 1) * r : ℤ)) = ((3 ^ (t - 1) : ℕ) : ℤ) * (r : ℤ) := by push_cast; rfl
                rw [hcast]; omega
              have he : eReal (-((3 : ℝ) ^ (t - 1) * (2 * ((r : ℝ) / (2 : ℝ) ^ 2)))) = -1 := by
                have harg : -((3 : ℝ) ^ (t - 1) * (2 * ((r : ℝ) / (2 : ℝ) ^ 2))) =
                    ((-(3 ^ (t - 1) * r : ℤ) : ℤ) : ℝ) / 2 := by push_cast; ring
                rw [harg, eReal_odd_half' hodd3r]
              have hy_prev : y (t - 1) = (-Complex.I) * y t := by
                dsimp only [y]
                conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
                linear_combination (Complex.I ^ (t - 1)) * Complex.I_sq
              rw [he, hy_prev]; ring
            rw [h1_eval s (by omega), h1_eval (s - 1) (by omega)]
            have hy_prev : y (s - 1) = (-Complex.I) * y s := by
              dsimp only [y]
              conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
              linear_combination (Complex.I ^ (s - 1)) * Complex.I_sq
            rw [hy_prev]
            have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
              rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
            have harg : -((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ 2)) =
                -((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4) := by ring
            rw [harg]
            calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) * y s +
                      eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4)) *
                        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) * (-Complex.I * y s)))
                = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (1 + Complex.I) * y s *
                    (1 - Complex.I * eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4))) := by ring
              _ = (1 + Complex.I) / 2 * y s *
                    (1 - Complex.I * eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4))) := by rw [hsq2]; ring
          have hpair2 : ∀ s : ℕ, 2 ≤ s →
              ‖solU 2 1 ((r : ℝ) / (2 : ℝ) ^ 2) y s‖ ^ 2 +
              ‖solU 2 1 ((r : ℝ) / (2 : ℝ) ^ 2) y (s + 1)‖ ^ 2 = 2 := by
            intro s hs
            rw [hstep2 s hs, hstep2 (s + 1) (by omega), Nat.add_sub_cancel]
            have he_flip : eReal (-((3 : ℝ) ^ s * (r : ℝ) / 4)) =
                -eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4)) := by
              have h3s : (3 : ℝ) ^ s = (3 : ℝ) ^ (s - 1) * 3 := by
                conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
              have harg : -((3 : ℝ) ^ s * (r : ℝ) / 4) =
                  -((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4) + ((-(3 ^ (s - 1) * r : ℤ) : ℤ) : ℝ) / 2 := by
                rw [h3s]; push_cast; ring
              have hodd3r : (-(3 ^ (s - 1) * r : ℤ)) % 2 = 1 := by
                have h3o : ((3 ^ (s - 1) : ℕ) : ℤ) % 2 = 1 := by
                  exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
                have hro : (r : ℤ) % 2 = 1 := by exact_mod_cast hr
                have hp : ((3 ^ (s - 1) : ℕ) * (r : ℤ)) % 2 = 1 := by
                  rw [Int.mul_emod, h3o, hro]; norm_num
                have hcast : ((3 ^ (s - 1) * r : ℤ)) = ((3 ^ (s - 1) : ℕ) : ℤ) * (r : ℤ) := by push_cast; rfl
                rw [hcast]; omega
              rw [harg, eReal_add, eReal_odd_half' hodd3r]; ring
            have he_is_I : eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4)) = Complex.I ∨
                eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4)) = -Complex.I := by
              set n3 : ℕ := 3 ^ (s - 1) * r
              have hn3_odd : n3 % 2 = 1 := by
                dsimp [n3]
                have h3o : 3 ^ (s - 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
                rw [Nat.mul_mod, h3o, hr]
              have hmod4 : n3 % 4 = 1 ∨ n3 % 4 = 3 := by omega
              rcases hmod4 with h1 | h3
              · right
                set q : ℕ := n3 / 4
                have hdiv : 3 ^ (s - 1) * r = 4 * q + 1 := by dsimp [q, n3]; omega
                have harg : -((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4) =
                    -(1 / 4 : ℝ) + ((-(q : ℤ) : ℤ) : ℝ) := by
                  have hR : (3 : ℝ) ^ (s - 1) * (r : ℝ) = 4 * (q : ℝ) + 1 := by exact_mod_cast hdiv
                  have hZ : ((-(q : ℤ) : ℤ) : ℝ) = -(q : ℝ) := by push_cast; ring
                  rw [hZ]; linarith
                rw [harg, eReal_add_int, eReal_neg_quarter]
              · left
                set q : ℕ := n3 / 4
                have hdiv : 3 ^ (s - 1) * r = 4 * q + 3 := by dsimp [q, n3]; omega
                have harg : -((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4) =
                    (1 / 4 : ℝ) + ((-((q : ℤ) + 1) : ℤ) : ℝ) := by
                  have hR : (3 : ℝ) ^ (s - 1) * (r : ℝ) = 4 * (q : ℝ) + 3 := by exact_mod_cast hdiv
                  have hZ : ((-((q : ℤ) + 1) : ℤ) : ℝ) = -(q : ℝ) - 1 := by push_cast; ring
                  rw [hZ]; linarith
                rw [harg, eReal_add_int, eReal_quarter]
            have hnorm_pref : ∀ t : ℕ, ‖((1 + Complex.I) / 2 : ℂ) * y t‖ ^ 2 = 1 / 2 := fun t => by
              rw [norm_mul, mul_pow]
              dsimp only [y]
              rw [norm_pow, Complex.norm_I, one_pow, one_pow, mul_one,
                  ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_apply]
              norm_num
            rw [he_flip, norm_mul, mul_pow, hnorm_pref s, norm_mul, mul_pow, hnorm_pref (s + 1)]
            rcases he_is_I with hI | hmI
            · rw [hI]
              have h1 : (1 : ℂ) - Complex.I * Complex.I = 2 := by linear_combination -Complex.I_sq
              have h2 : (1 : ℂ) - Complex.I * -Complex.I = 0 := by linear_combination Complex.I_sq
              rw [h1, h2]; norm_num
            · rw [hmI]
              have h1 : (1 : ℂ) - Complex.I * -Complex.I = 0 := by linear_combination Complex.I_sq
              have h2 : (1 : ℂ) - Complex.I * - -Complex.I = 2 := by linear_combination -Complex.I_sq
              rw [h1, h2]; norm_num
          have hP2 : solLTEPeriod 2 = 4 := by decide
          rw [hP2]
          have hIco4 : Finset.Ico j₀ (j₀ + 4) = {j₀, j₀ + 1, j₀ + 2, j₀ + 3} := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [hIco4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              Finset.sum_insert (by simp), Finset.sum_singleton]
          have ha := hpair2 j₀ hj₀
          have hb := hpair2 (j₀ + 2) (by omega)
          rw [show j₀ + 2 + 1 = j₀ + 3 by omega] at hb
          push_cast; linarith
        · by_cases hm2 : m = 2
          · -- `L = 3`: `z = solU 2 1 (r/4) y` vanishes on one parity, so cross-terms vanish identically!
            subst hm2
            let z : ℕ → ℂ := solU 2 1 ((r : ℝ) / (2 : ℝ) ^ 2) y
            have hstep3 : ∀ s : ℕ, 3 ≤ s →
                ‖solU 3 1 ((r : ℝ) / (2 : ℝ) ^ 3) y s‖ ^ 2 =
                  (1 / 2 : ℝ) * (‖z s‖ ^ 2 + ‖z (s - 1)‖ ^ 2) := by
              intro s hs
              have hrec : solU 3 1 ((r : ℝ) / (2 : ℝ) ^ 3) y s =
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (z s + eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ 3))) * z (s - 1)) := by
                rw [solU_succ, solU_one, hsqrt2_inv, ite_eq_left (by omega), one_mul]
                have h2arg : 2 * ((r : ℝ) / (2 : ℝ) ^ 3) = (r : ℝ) / (2 : ℝ) ^ 2 := by ring
                rw [h2arg]
              -- Show `z s = 0 ∨ z (s - 1) = 0`.
              have hdisj_z : z s = 0 ∨ z (s - 1) = 0 := by
                have hstep2_gen : ∀ t : ℕ, 2 ≤ t →
                    z t = (((1 + Complex.I) / 2 : ℂ)) * y t *
                      (1 - Complex.I * eReal (-((3 : ℝ) ^ (t - 1) * (r : ℝ) / 4))) := by
                  intro t ht
                  dsimp only [z]
                  rw [solU_succ, solU_one, hsqrt2_inv, ite_eq_left (by omega), one_mul]
                  have h1_eval : ∀ k : ℕ, 1 ≤ k →
                      solU 1 1 (2 * ((r : ℝ) / (2 : ℝ) ^ 2)) y k =
                        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) * y k := by
                    intro k hk
                    rw [solU_one, hsqrt2_inv, ite_eq_left hk, one_mul]
                    have hodd3r : (-(3 ^ (k - 1) * r : ℤ)) % 2 = 1 := by
                      have h3o : ((3 ^ (k - 1) : ℕ) : ℤ) % 2 = 1 := by
                        exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
                      have hro : (r : ℤ) % 2 = 1 := by exact_mod_cast hr
                      have hp : ((3 ^ (k - 1) : ℕ) * (r : ℤ)) % 2 = 1 := by
                        rw [Int.mul_emod, h3o, hro]; norm_num
                      have hcast : ((3 ^ (k - 1) * r : ℤ)) = ((3 ^ (k - 1) : ℕ) : ℤ) * (r : ℤ) := by push_cast; rfl
                      rw [hcast]; omega
                    have he : eReal (-((3 : ℝ) ^ (k - 1) * (2 * ((r : ℝ) / (2 : ℝ) ^ 2)))) = -1 := by
                      have harg : -((3 : ℝ) ^ (k - 1) * (2 * ((r : ℝ) / (2 : ℝ) ^ 2))) =
                          ((-(3 ^ (k - 1) * r : ℤ) : ℤ) : ℝ) / 2 := by push_cast; ring
                      rw [harg, eReal_odd_half' hodd3r]
                    have hy_prev : y (k - 1) = (-Complex.I) * y k := by
                      dsimp only [y]
                      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
                      linear_combination (Complex.I ^ (k - 1)) * Complex.I_sq
                    rw [he, hy_prev]; ring
                  rw [h1_eval t (by omega), h1_eval (t - 1) (by omega)]
                  have hy_prev : y (t - 1) = (-Complex.I) * y t := by
                    dsimp only [y]
                    conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
                    linear_combination (Complex.I ^ (t - 1)) * Complex.I_sq
                  rw [hy_prev]
                  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
                    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
                  have harg : -((3 : ℝ) ^ (t - 1) * ((r : ℝ) / (2 : ℝ) ^ 2)) =
                      -((3 : ℝ) ^ (t - 1) * (r : ℝ) / 4) := by ring
                  rw [harg]
                  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) * y t +
                            eReal (-((3 : ℝ) ^ (t - 1) * (r : ℝ) / 4)) *
                              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) * (-Complex.I * y t)))
                      = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (1 + Complex.I) * y t *
                          (1 - Complex.I * eReal (-((3 : ℝ) ^ (t - 1) * (r : ℝ) / 4))) := by ring
                    _ = (1 + Complex.I) / 2 * y t *
                          (1 - Complex.I * eReal (-((3 : ℝ) ^ (t - 1) * (r : ℝ) / 4))) := by rw [hsq2]; ring
                rw [hstep2_gen s (by omega), hstep2_gen (s - 1) (by omega)]
                have he_flip : eReal (-((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4)) =
                    -eReal (-((3 : ℝ) ^ (s - 1 - 1) * (r : ℝ) / 4)) := by
                  have h3s : (3 : ℝ) ^ (s - 1) = (3 : ℝ) ^ (s - 1 - 1) * 3 := by
                    conv_lhs => rw [show s - 1 = (s - 1 - 1) + 1 by omega, pow_succ]
                  have harg : -((3 : ℝ) ^ (s - 1) * (r : ℝ) / 4) =
                      -((3 : ℝ) ^ (s - 1 - 1) * (r : ℝ) / 4) +
                        ((-(3 ^ (s - 1 - 1) * r : ℤ) : ℤ) : ℝ) / 2 := by
                    rw [h3s]; push_cast; ring
                  have hodd3r : (-(3 ^ (s - 1 - 1) * r : ℤ)) % 2 = 1 := by
                    have h3o : ((3 ^ (s - 1 - 1) : ℕ) : ℤ) % 2 = 1 := by
                      exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
                    have hro : (r : ℤ) % 2 = 1 := by exact_mod_cast hr
                    have hp : ((3 ^ (s - 1 - 1) : ℕ) * (r : ℤ)) % 2 = 1 := by
                      rw [Int.mul_emod, h3o, hro]; norm_num
                    have hcast : ((3 ^ (s - 1 - 1) * r : ℤ)) = ((3 ^ (s - 1 - 1) : ℕ) : ℤ) * (r : ℤ) := by push_cast; rfl
                    rw [hcast]; omega
                  rw [harg, eReal_add, eReal_odd_half' hodd3r]; ring
                set n3 : ℕ := 3 ^ (s - 1 - 1) * r
                have hn3_odd : n3 % 2 = 1 := by
                  dsimp [n3]
                  have h3o : 3 ^ (s - 1 - 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
                  rw [Nat.mul_mod, h3o, hr]
                have hmod4 : n3 % 4 = 1 ∨ n3 % 4 = 3 := by omega
                rcases hmod4 with h1 | h3
                · right
                  set q : ℕ := n3 / 4
                  have hdiv : 3 ^ (s - 1 - 1) * r = 4 * q + 1 := by dsimp [q, n3]; omega
                  have harg : -((3 : ℝ) ^ (s - 1 - 1) * (r : ℝ) / 4) =
                      -(1 / 4 : ℝ) + ((-(q : ℤ) : ℤ) : ℝ) := by
                    have hR : (3 : ℝ) ^ (s - 1 - 1) * (r : ℝ) = 4 * (q : ℝ) + 1 := by exact_mod_cast hdiv
                    have hZ : ((-(q : ℤ) : ℤ) : ℝ) = -(q : ℝ) := by push_cast; ring
                    rw [hZ]; linarith
                  rw [harg, eReal_add_int, eReal_neg_quarter]
                  have hz0 : (1 : ℂ) - Complex.I * -Complex.I = 0 := by linear_combination Complex.I_sq
                  rw [hz0, mul_zero]
                · left
                  set q : ℕ := n3 / 4
                  have hdiv : 3 ^ (s - 1 - 1) * r = 4 * q + 3 := by dsimp [q, n3]; omega
                  have harg : -((3 : ℝ) ^ (s - 1 - 1) * (r : ℝ) / 4) =
                      (1 / 4 : ℝ) + ((-((q : ℤ) + 1) : ℤ) : ℝ) := by
                    have hR : (3 : ℝ) ^ (s - 1 - 1) * (r : ℝ) = 4 * (q : ℝ) + 3 := by exact_mod_cast hdiv
                    have hZ : ((-((q : ℤ) + 1) : ℤ) : ℝ) = -(q : ℝ) - 1 := by push_cast; ring
                    rw [hZ]; linarith
                  rw [he_flip, harg, eReal_add_int, eReal_quarter]
                  have hz0 : (1 : ℂ) - Complex.I * -Complex.I = 0 := by linear_combination Complex.I_sq
                  rw [hz0, mul_zero]
              rw [hrec, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
                  Real.sq_sqrt (by norm_num)]
              rcases hdisj_z with h0 | h0
              · rw [h0, zero_add, norm_mul, norm_eReal, one_mul, norm_zero, zero_pow (by decide), zero_add]
                ring
              · rw [h0, mul_zero, add_zero, norm_zero, zero_pow (by decide), add_zero]
                ring
            have hP3 : solLTEPeriod 3 = 4 := by decide
            have hP2 : solLTEPeriod 2 = 4 := by decide
            rw [hP3]
            have hsum_eq : ∑ s ∈ Finset.Ico j₀ (j₀ + 4),
                ‖solU 3 1 ((r : ℝ) / (2 : ℝ) ^ 3) y s‖ ^ 2 =
                (1 / 2 : ℝ) * ((∑ s ∈ Finset.Ico j₀ (j₀ + 4), ‖z s‖ ^ 2) +
                  (∑ s ∈ Finset.Ico (j₀ - 1) ((j₀ - 1) + 4), ‖z s‖ ^ 2)) := by
              have hshift : ∑ s ∈ Finset.Ico j₀ (j₀ + 4), ‖z (s - 1)‖ ^ 2 =
                  ∑ s ∈ Finset.Ico (j₀ - 1) ((j₀ - 1) + 4), ‖z s‖ ^ 2 := by
                refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
                · intro s hs; rw [Finset.mem_Ico] at hs ⊢; omega
                · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
                · intro t ht; rw [Finset.mem_Ico] at ht
                  exact ⟨t + 1, Finset.mem_Ico.mpr (by omega), Nat.add_sub_cancel t 1⟩
                · intro _ _; rfl
              rw [← hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [hstep3 s (by have := (Finset.mem_Ico.mp hs).1; omega)]
            have hih1 := ih (by omega) r hr j₀ (by omega)
            have hih2 := ih (by omega) r hr (j₀ - 1) (by omega)
            rw [hP2] at hih1 hih2
            rw [hsum_eq, hih1, hih2]; norm_num
          · -- `L = m + 1 ≥ 4`: exact LTE half-period sign flip!
            have hL4 : 4 ≤ m + 1 := by omega
            set P : ℕ := 2 ^ (m - 2)
            have hP_pos : 1 ≤ P := Nat.one_le_pow _ 2 (by decide)
            have hPL : solLTEPeriod (m + 1) = 2 * P := by
              unfold solLTEPeriod
              have h2P : 2 ^ (m + 1 - 2) = 2 * P := by
                dsimp [P]; rw [← pow_succ', show m - 2 + 1 = m + 1 - 2 by omega]
              have hge4 : 4 ≤ 2 * P := by
                have hP2 : 2 ≤ P := by
                  dsimp [P]
                  calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [h2P, max_eq_right hge4]
            obtain ⟨u_lte, hu_odd, hu_eq⟩ := three_pow_two_pow_lte (m - 2) (by omega)
            have hm2 : m - 2 + 2 = m := by omega
            rw [hm2] at hu_eq
            let z : ℕ → ℂ := solU m 1 ((r : ℝ) / (2 : ℝ) ^ m) y
            -- Quasi-periodicity `z (s + P) = I^P * z s` for all `s ≥ m`.
            have hz_per : ∀ s : ℕ, m ≤ s → z (s + P) = (Complex.I : ℂ) ^ P * z s := by
              intro s hs
              dsimp only [z]
              unfold solU
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
              rw [ite_eq_left (by omega), ite_eq_left (by omega)]
              have hsub : s + P - k = (s - k) + P := by omega
              rw [hsub]
              have harg : (3 : ℝ) ^ ((s - k) + P) * ((r : ℝ) / (2 : ℝ) ^ m) =
                  (3 : ℝ) ^ (s - k) * ((r : ℝ) / (2 : ℝ) ^ m) +
                    (((3 ^ (s - k) * u_lte * r : ℕ) : ℤ) : ℝ) := by
                have huR : (3 : ℝ) ^ P = 1 + (2 : ℝ) ^ m * (u_lte : ℝ) := by exact_mod_cast hu_eq
                rw [pow_add, huR]
                have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
                push_cast; field_simp [h2ne]
              rw [harg, solVec_add_int']
              dsimp only [y]
              rw [pow_add]; ring
            -- Expand `‖solU (m+1) 1 (r / 2^{m+1}) y s‖²` for `s ≥ m + 1`.
            let cross : ℕ → ℝ := fun s =>
              (eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) *
                starRingEnd ℂ (z s) * z (s - 1)).re
            have hnorm_step : ∀ s : ℕ, m + 1 ≤ s →
                ‖solU (m + 1) 1 ((r : ℝ) / (2 : ℝ) ^ (m + 1)) y s‖ ^ 2 =
                  (1 / 2 : ℝ) * (‖z s‖ ^ 2 + ‖z (s - 1)‖ ^ 2) + cross s := by
              intro s hs
              have hrec : solU (m + 1) 1 ((r : ℝ) / (2 : ℝ) ^ (m + 1)) y s =
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (z s + eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) * z (s - 1)) := by
                rw [solU_succ, solU_one, hsqrt2_inv, ite_eq_left (by omega), one_mul]
                have h2arg : 2 * ((r : ℝ) / (2 : ℝ) ^ (m + 1)) = (r : ℝ) / (2 : ℝ) ^ m := by
                  rw [pow_succ]; ring
                rw [h2arg]
              rw [hrec, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
                  Real.sq_sqrt (by norm_num)]
              set a : ℂ := z s
              set b : ℂ := eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) * z (s - 1)
              have hnsq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re := by
                rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
                simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
                           Complex.mul_re, Complex.conj_re, Complex.conj_im]
                ring
              have hbnorm : ‖b‖ ^ 2 = ‖z (s - 1)‖ ^ 2 := by
                dsimp [b]; rw [norm_mul, norm_eReal, one_mul]
              have hre_eq : (starRingEnd ℂ a * b).re = cross s := by
                dsimp only [a, b, cross]; congr 1; ring
              rw [hnsq, hbnorm, hre_eq]; ring
            -- Exact half-period cancellation: `cross (s + P) = -cross s` for `s ≥ m + 1`!
            have hcross_neg : ∀ s : ℕ, m + 1 ≤ s → cross (s + P) = -cross s := by
              intro s hs
              dsimp only [cross]
              have hsubP : s + P - 1 = (s - 1) + P := by omega
              rw [hsubP, hz_per s (by omega), hz_per (s - 1) (by omega)]
              have he_neg : eReal (-((3 : ℝ) ^ ((s - 1) + P) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) =
                  -eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) := by
                have huR : (3 : ℝ) ^ P = 1 + (2 : ℝ) ^ m * (u_lte : ℝ) := by exact_mod_cast hu_eq
                have harg : -((3 : ℝ) ^ ((s - 1) + P) * ((r : ℝ) / (2 : ℝ) ^ (m + 1))) =
                    -((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1))) +
                      ((-(3 ^ (s - 1) * u_lte * r : ℤ) : ℤ) : ℝ) / 2 := by
                  rw [pow_add, huR, pow_succ]
                  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
                  push_cast; field_simp [h2ne]; ring
                have hodd_num : (-(3 ^ (s - 1) * u_lte * r : ℤ)) % 2 = 1 := by
                  have h3o : ((3 : ℤ) ^ (s - 1)) % 2 = 1 := by
                    exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
                  have huo : (u_lte : ℤ) % 2 = 1 := by exact_mod_cast hu_odd
                  have hro : (r : ℤ) % 2 = 1 := by exact_mod_cast hr
                  have hp : ((3 : ℤ) ^ (s - 1) * (u_lte : ℤ) * (r : ℤ)) % 2 = 1 := by
                    rw [Int.mul_emod, Int.mul_emod ((3 : ℤ) ^ (s - 1)), h3o, huo, hro]; norm_num
                  omega
                rw [harg, eReal_add, eReal_odd_half' hodd_num]; ring
              have hunit_I : starRingEnd ℂ ((Complex.I : ℂ) ^ P) * (Complex.I : ℂ) ^ P = 1 := by
                rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Complex.norm_I,
                    one_pow, one_pow]; norm_num
              rw [he_neg, map_mul]
              have hsimp : -eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) *
                    (starRingEnd ℂ ((Complex.I : ℂ) ^ P) * starRingEnd ℂ (z s)) *
                    ((Complex.I : ℂ) ^ P * z (s - 1)) =
                  -(eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) *
                    starRingEnd ℂ (z s) * z (s - 1)) := by
                calc _ = -(starRingEnd ℂ ((Complex.I : ℂ) ^ P) * (Complex.I : ℂ) ^ P) *
                      (eReal (-((3 : ℝ) ^ (s - 1) * ((r : ℝ) / (2 : ℝ) ^ (m + 1)))) *
                        starRingEnd ℂ (z s) * z (s - 1)) := by ring
                  _ = _ := by rw [hunit_I]; ring
              rw [hsimp, Complex.neg_re]
            -- Sum over `Ico j₀ (j₀ + 2 * P)`: cross terms cancel, norm terms equal `2 * P` by IH!
            have hcross_zero : ∑ s ∈ Finset.Ico j₀ (j₀ + 2 * P), cross s = 0 := by
              have hsplit : Finset.Ico j₀ (j₀ + 2 * P) =
                  Finset.Ico j₀ (j₀ + P) ∪ Finset.Ico (j₀ + P) (j₀ + 2 * P) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
              have hdisj : Disjoint (Finset.Ico j₀ (j₀ + P)) (Finset.Ico (j₀ + P) (j₀ + 2 * P)) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                rw [Finset.mem_Ico] at h1 h2; omega
              rw [hsplit, Finset.sum_union hdisj]
              have hshift : ∑ s ∈ Finset.Ico (j₀ + P) (j₀ + 2 * P), cross s =
                  ∑ s ∈ Finset.Ico j₀ (j₀ + P), cross (s + P) := by
                refine Finset.sum_bij (fun s _ => s - P) ?_ ?_ ?_ ?_
                · intro s hs; rw [Finset.mem_Ico] at hs ⊢; omega
                · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
                · intro t ht; rw [Finset.mem_Ico] at ht
                  exact ⟨t + P, Finset.mem_Ico.mpr (by omega), Nat.add_sub_cancel t P⟩
                · intro s hs; rw [Finset.mem_Ico] at hs; congr 1; omega
              rw [hshift, ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun s hs => ?_
              rw [hcross_neg s (by have := (Finset.mem_Ico.mp hs).1; omega), add_neg_cancel]
            have hz_sum : ∀ t₀ : ℕ, m ≤ t₀ →
                ∑ s ∈ Finset.Ico t₀ (t₀ + 2 * P), ‖z s‖ ^ 2 = (2 * P : ℝ) := by
              intro t₀ ht₀
              by_cases hm3 : m = 3
              · subst hm3
                have hP3 : solLTEPeriod 3 = 4 := by decide
                have h2P4 : 2 * P = 4 := by dsimp [P]
                have h2P4R : (2 * (P : ℝ)) = 4 := by exact_mod_cast h2P4
                rw [h2P4, h2P4R]
                have hih := ih (by omega) r hr t₀ ht₀
                rw [hP3] at hih; simpa using hih
              · have hPm : solLTEPeriod m = P := by
                  unfold solLTEPeriod
                  have hge4 : 4 ≤ P := by
                    dsimp [P]
                    calc 4 = 2 ^ 2 := by norm_num
                      _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
                  exact max_eq_right hge4
                have hsplit : Finset.Ico t₀ (t₀ + 2 * P) =
                    Finset.Ico t₀ (t₀ + P) ∪ Finset.Ico (t₀ + P) (t₀ + 2 * P) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
                have hdisj : Disjoint (Finset.Ico t₀ (t₀ + P)) (Finset.Ico (t₀ + P) (t₀ + 2 * P)) := by
                  rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
                rw [hsplit, Finset.sum_union hdisj]
                have h1 := ih (by omega) r hr t₀ ht₀
                have h2 := ih (by omega) r hr (t₀ + P) (by omega)
                rw [hPm] at h1 h2
                rw [show t₀ + 2 * P = (t₀ + P) + P by omega, h1, h2]; ring
            rw [hPL]
            have hsum_main : ∑ s ∈ Finset.Ico j₀ (j₀ + 2 * P),
                ‖solU (m + 1) 1 ((r : ℝ) / (2 : ℝ) ^ (m + 1)) y s‖ ^ 2 =
                (1 / 2 : ℝ) * ((∑ s ∈ Finset.Ico j₀ (j₀ + 2 * P), ‖z s‖ ^ 2) +
                  (∑ s ∈ Finset.Ico (j₀ - 1) ((j₀ - 1) + 2 * P), ‖z s‖ ^ 2)) +
                  ∑ s ∈ Finset.Ico j₀ (j₀ + 2 * P), cross s := by
              have hshift : ∑ s ∈ Finset.Ico j₀ (j₀ + 2 * P), ‖z (s - 1)‖ ^ 2 =
                  ∑ s ∈ Finset.Ico (j₀ - 1) ((j₀ - 1) + 2 * P), ‖z s‖ ^ 2 := by
                refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
                · intro s hs; rw [Finset.mem_Ico] at hs ⊢; omega
                · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
                · intro t ht; rw [Finset.mem_Ico] at ht
                  exact ⟨t + 1, Finset.mem_Ico.mpr (by omega), Nat.add_sub_cancel t 1⟩
                · intro _ _; rfl
              rw [← hshift, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [hnorm_step s (by have := (Finset.mem_Ico.mp hs).1; omega)]
            rw [hsum_main, hz_sum j₀ (by omega), hz_sum (j₀ - 1) (by omega), hcross_zero]
            push_cast; ring
  -- Now reduce arbitrary `r : ℕ` to `r = 0` (pure integer phase) or `r = 2^a * r₀` (`r₀` odd)!
  have hP_pos : (0 : ℝ) < (solLTEPeriod L₀ : ℝ) := by
    unfold solLTEPeriod; positivity
  suffices hsum : ∑ s ∈ Finset.Ico j₀ (j₀ + solLTEPeriod L₀),
      ‖solU L₀ 1 ((r : ℝ) / (2 : ℝ) ^ L₀) y s‖ ^ 2 = (solLTEPeriod L₀ : ℝ) by
    rw [hsum, inv_mul_cancel₀ hP_pos.ne']
  by_cases hr0 : r = 0
  · subst hr0
    have hpt : ∀ s ∈ Finset.Ico j₀ (j₀ + solLTEPeriod L₀),
        ‖solU L₀ 1 ((0 : ℕ) / (2 : ℝ) ^ L₀) y s‖ ^ 2 = 1 := by
      intro s hs
      have hsL : L₀ ≤ s := (Finset.mem_Ico.mp hs).1.trans' hj₀
      rw [Nat.cast_zero, zero_div, show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
          hU_int L₀ 0 s hsL, norm_mul, norm_pow, hnorm_eig, one_pow, one_mul]
      dsimp only [y]; rw [norm_pow, Complex.norm_I, one_pow, one_pow]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
        nsmul_eq_mul, mul_one]
  · -- Write `r = 2^a * r₀` with `r₀` odd by elementary strong induction.
    have hex : ∀ n : ℕ, n ≠ 0 → ∃ a r₀ : ℕ, r₀ % 2 = 1 ∧ n = 2 ^ a * r₀ := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        intro hn
        by_cases hev : n % 2 = 0
        · obtain ⟨a, r₀, hodd, heq⟩ := ihn (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) (by omega)
          refine ⟨a + 1, r₀, hodd, ?_⟩
          rw [pow_succ', mul_assoc, ← heq]; omega
        · exact ⟨0, n, by omega, by simp⟩
    obtain ⟨a, r₀, hr₀_odd, hr_eq⟩ := hex r hr0
    by_cases haL : L₀ ≤ a
    · -- `r / 2^{L₀}` is an integer!
      have harg : (r : ℝ) / (2 : ℝ) ^ L₀ = (((2 ^ (a - L₀) * r₀ : ℕ) : ℤ) : ℝ) := by
        rw [hr_eq]
        have hpow : 2 ^ a = 2 ^ L₀ * 2 ^ (a - L₀) := by
          rw [← pow_add, Nat.add_sub_cancel' haL]
        rw [hpow]; push_cast
        have h2ne : (2 : ℝ) ^ L₀ ≠ 0 := pow_ne_zero L₀ (by norm_num)
        field_simp [h2ne]
      have hpt : ∀ s ∈ Finset.Ico j₀ (j₀ + solLTEPeriod L₀),
          ‖solU L₀ 1 ((r : ℝ) / (2 : ℝ) ^ L₀) y s‖ ^ 2 = 1 := by
        intro s hs
        have hsL : L₀ ≤ s := (Finset.mem_Ico.mp hs).1.trans' hj₀
        rw [harg, hU_int L₀ _ s hsL, norm_mul, norm_pow, hnorm_eig, one_pow, one_mul]
        dsimp only [y]; rw [norm_pow, Complex.norm_I, one_pow, one_pow]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
          nsmul_eq_mul, mul_one]
    · -- `a < L₀`: factor `L₀ = a + b` with `b = L₀ - a ≥ 1`.
      set b : ℕ := L₀ - a
      have hb1 : 1 ≤ b := by omega
      have harg : (r : ℝ) / (2 : ℝ) ^ L₀ = (r₀ : ℝ) / (2 : ℝ) ^ b := by
        rw [hr_eq, show L₀ = a + b by omega, pow_add]; push_cast
        have h2a_ne : (2 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
        field_simp [h2a_ne]
      -- For `s ≥ L₀`, `solU L₀ 1 (r₀ / 2^b) y s = c^a * solU b 1 (r₀ / 2^b) y s` with `‖c‖ = 1`!
      have hnorm_eq : ∀ s ∈ Finset.Ico j₀ (j₀ + solLTEPeriod L₀),
          ‖solU L₀ 1 ((r : ℝ) / (2 : ℝ) ^ L₀) y s‖ ^ 2 =
          ‖solU b 1 ((r₀ : ℝ) / (2 : ℝ) ^ b) y s‖ ^ 2 := by
        intro s hs
        have hsL : L₀ ≤ s := (Finset.mem_Ico.mp hs).1.trans' hj₀
        rw [harg, show L₀ = a + b by omega, solU_add]
        have h2b : (2 : ℝ) ^ b * ((r₀ : ℝ) / (2 : ℝ) ^ b) = ((r₀ : ℤ) : ℝ) := by
          have h2b_ne : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
          push_cast; field_simp [h2b_ne]
        rw [h2b]
        -- On `s - k ≥ a` (`k ≤ b`), `solU a 1 r₀ y (s - k) = c^a * y (s - k)`.
        have hinner_eq : solU b 1 ((r₀ : ℝ) / (2 : ℝ) ^ b) (solU a 1 ((r₀ : ℤ) : ℝ) y) s =
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I)) ^ a *
              solU b 1 ((r₀ : ℝ) / (2 : ℝ) ^ b) y s := by
          rw [← solU_smul]
          change ∑ k ∈ Finset.range (b + 1),
              (if k ≤ s then solVec b 1 ((3 : ℝ) ^ (s - k) * ((r₀ : ℝ) / (2 : ℝ) ^ b)) k *
                solU a 1 ((r₀ : ℤ) : ℝ) y (s - k) else 0) =
            ∑ k ∈ Finset.range (b + 1),
              (if k ≤ s then solVec b 1 ((3 : ℝ) ^ (s - k) * ((r₀ : ℝ) / (2 : ℝ) ^ b)) k *
                (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I)) ^ a * y (s - k)) else 0)
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkb : k ≤ b := by have := Finset.mem_range.mp hk; omega
          rw [ite_eq_left (by omega), ite_eq_left (by omega), hU_int a r₀ (s - k) (by omega)]
        rw [hinner_eq, norm_mul, norm_pow, hnorm_eig, one_pow, one_mul]
      rw [Finset.sum_congr rfl hnorm_eq]
      -- `solLTEPeriod b ∣ solLTEPeriod L₀` since both are powers of 2 with `b ≤ L₀`.
      have hdvd : solLTEPeriod b ∣ solLTEPeriod L₀ := by
        unfold solLTEPeriod
        by_cases h1 : 2 ^ (b - 2) ≤ 4
        · rw [max_eq_left h1]
          by_cases h2 : 2 ^ (L₀ - 2) ≤ 4
          · rw [max_eq_left h2]
          · rw [max_eq_right (le_of_not_ge h2)]
            have hexp : 2 ≤ L₀ - 2 := by
              by_contra hlt
              have : 2 ^ (L₀ - 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            simpa using Nat.pow_dvd_pow 2 hexp
        · rw [max_eq_right (le_of_not_ge h1)]
          have hle : 2 ^ (b - 2) ≤ 2 ^ (L₀ - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [max_eq_right (by omega)]
          exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have htile : ∀ (m t₀ : ℕ), b ≤ t₀ →
          ∑ s ∈ Finset.Ico t₀ (t₀ + solLTEPeriod b * m),
            ‖solU b 1 ((r₀ : ℝ) / (2 : ℝ) ^ b) y s‖ ^ 2 = (solLTEPeriod b * m : ℝ) := by
        intro m
        induction m with
        | zero => intro t₀ _; simp
        | succ m ihm =>
          intro t₀ ht₀
          have hmul_s : solLTEPeriod b * (m + 1) = solLTEPeriod b * m + solLTEPeriod b := Nat.mul_succ _ _
          have hsplit : Finset.Ico t₀ (t₀ + solLTEPeriod b * (m + 1)) =
              Finset.Ico t₀ (t₀ + solLTEPeriod b * m) ∪
              Finset.Ico (t₀ + solLTEPeriod b * m) (t₀ + solLTEPeriod b * m + solLTEPeriod b) := by
            rw [hmul_s]; ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ico t₀ (t₀ + solLTEPeriod b * m))
              (Finset.Ico (t₀ + solLTEPeriod b * m) (t₀ + solLTEPeriod b * m + solLTEPeriod b)) := by
            rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
          rw [hsplit, Finset.sum_union hdisj, ihm t₀ ht₀, hodd_main b hb1 r₀ hr₀_odd _ (by omega)]
          push_cast; ring
      rw [hq, htile q j₀ (by omega)]; push_cast; rfl

/-- Exact `W = 2` zero-variance witness `x = (cos(-π/8), sin(-π/8))` (`Wave 264C` Theorem 1C). -/
noncomputable def solW2Witness : ℕ → ℂ :=
  fun s => if s = 0 then (Real.cos (-Real.pi / 8) : ℂ)
           else if s = 1 then (Real.sin (-Real.pi / 8) : ℂ)
           else 0

private lemma solU_two_explicit (u : ℂ) (φ : ℝ) (x : ℕ → ℂ) (s : ℕ) :
    solU 2 u φ x s =
      (((1 + ‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (x s +
         (if 1 ≤ s then u * (eReal (-(2 * (3 : ℝ) ^ (s - 1) * φ)) + eReal (-((3 : ℝ) ^ (s - 1) * φ))) * x (s - 1) else 0) +
         (if 2 ≤ s then u ^ 2 * eReal (-(5 * (3 : ℝ) ^ (s - 2) * φ)) * x (s - 2) else 0)) := by
  rw [solU_succ, solU_one]
  have h1 : ∀ t : ℕ, solU 1 u (2 * φ) x t =
      (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        (x t + if 1 ≤ t then u * eReal (-((3 : ℝ) ^ (t - 1) * (2 * φ))) * x (t - 1) else 0) :=
    fun t => solU_one u (2 * φ) x t
  rw [h1 s]
  have hsq : (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) =
      (((1 + ‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  by_cases hs1 : 1 ≤ s
  · rw [ite_eq_left hs1, ite_eq_left hs1, ite_eq_left hs1, h1 (s - 1)]
    by_cases hs2 : 2 ≤ s
    · have hs1' : 1 ≤ s - 1 := by omega
      rw [ite_eq_left hs1', ite_eq_left hs2]
      have hsub : s - 1 - 1 = s - 2 := by omega
      have hexp : -((3 : ℝ) ^ (s - 1) * φ) + -((3 : ℝ) ^ (s - 2) * (2 * φ)) =
          -(5 * (3 : ℝ) ^ (s - 2) * φ) := by
        have h3 : (3 : ℝ) ^ (s - 1) = 3 * (3 : ℝ) ^ (s - 2) := by
          conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
        rw [h3]; ring
      rw [hsub]
      calc (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
                  (x s + u * eReal (-((3 : ℝ) ^ (s - 1) * (2 * φ))) * x (s - 1)) +
               u * eReal (-((3 : ℝ) ^ (s - 1) * φ)) *
                 ((((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
                   (x (s - 1) + u * eReal (-((3 : ℝ) ^ (s - 2) * (2 * φ))) * x (s - 2))))
          = ((((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ)) *
              (x s + u * (eReal (-((3 : ℝ) ^ (s - 1) * (2 * φ))) + eReal (-((3 : ℝ) ^ (s - 1) * φ))) * x (s - 1) +
               u ^ 2 * (eReal (-((3 : ℝ) ^ (s - 1) * φ)) * eReal (-((3 : ℝ) ^ (s - 2) * (2 * φ)))) * x (s - 2)) := by ring
        _ = _ := by
            rw [hsq, ← eReal_add, hexp]
            have ha : -((3 : ℝ) ^ (s - 1) * (2 * φ)) = -(2 * (3 : ℝ) ^ (s - 1) * φ) := by ring
            rw [ha]
    · have hs1' : ¬ (1 ≤ s - 1) := by omega
      rw [ite_eq_right hs1', ite_eq_right hs2, add_zero, add_zero]
      calc (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
                  (x s + u * eReal (-((3 : ℝ) ^ (s - 1) * (2 * φ))) * x (s - 1)) +
               u * eReal (-((3 : ℝ) ^ (s - 1) * φ)) *
                 ((((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) * x (s - 1)))
          = ((((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ)) *
              (x s + u * (eReal (-((3 : ℝ) ^ (s - 1) * (2 * φ))) + eReal (-((3 : ℝ) ^ (s - 1) * φ))) * x (s - 1)) := by ring
        _ = _ := by
            rw [hsq]
            have ha : -((3 : ℝ) ^ (s - 1) * (2 * φ)) = -(2 * (3 : ℝ) ^ (s - 1) * φ) := by ring
            rw [ha]
  · have hs2 : ¬ (2 ≤ s) := by omega
    rw [ite_eq_right hs1, ite_eq_right hs1, ite_eq_right hs1, ite_eq_right hs2, add_zero, add_zero, add_zero,
        ← mul_assoc, hsq]

/-- **Theorem 3 (`theorem_sol_W2_zero_variance_witness`):**
    Exact `W = 2` zero-variance witness (`Wave 264C` Theorem 1C):
    `x = (cos(-π/8), sin(-π/8))` is a unit vector with
    `‖U_1^{(2)}((1/2 + r)/4) x‖₂² = 1` for EVERY `r ∈ {0, 1, 2, 3}`, and `η_2^{(1)}(1/2, x) = 0`. -/
theorem theorem_sol_W2_zero_variance_witness :
    (∑ s ∈ Finset.range 2, ‖solW2Witness s‖ ^ 2 = 1) ∧
    (∀ r : ℕ, r < 4 → solNormSq 2 1 (((1 / 2 : ℝ) + (r : ℝ)) / 4) 2 solW2Witness = 1) ∧
    solEta 2 1 (1 / 2 : ℝ) 2 solW2Witness = 0 := by
  set c : ℝ := Real.cos (-Real.pi / 8)
  set d : ℝ := Real.sin (-Real.pi / 8)
  have hunit : c ^ 2 + d ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have htrig_cancel : (c ^ 2 - d ^ 2) + 2 * c * d = 0 := by
    have hcos : c ^ 2 - d ^ 2 = Real.cos (-(Real.pi / 4)) := by
      have h := Real.cos_two_mul (-Real.pi / 8)
      have h2 : 2 * (-Real.pi / 8) = -(Real.pi / 4) := by ring
      rw [h2] at h; linarith [hunit]
    have hsin : 2 * c * d = Real.sin (-(Real.pi / 4)) := by
      have h := Real.sin_two_mul (-Real.pi / 8)
      have h2 : 2 * (-Real.pi / 8) = -(Real.pi / 4) := by ring
      rw [h2] at h; linarith
    rw [hcos, hsin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hnorm_unit : ∑ s ∈ Finset.range 2, ‖solW2Witness s‖ ^ 2 = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [solW2Witness, ↓reduceIte, Nat.one_ne_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hunit
  -- General formula for `solNormSq 2 1 φ 2 solW2Witness`.
  have hnormSq_gen : ∀ φ : ℝ, solNormSq 2 1 φ 2 solW2Witness =
      1 + (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * φ) * c ^ 2 + Real.cos (6 * Real.pi * φ) * d ^ 2) +
        (1 / 2 : ℝ) * (Real.cos (4 * Real.pi * φ) + Real.cos (2 * Real.pi * φ)) * (2 * c * d) := by
    intro φ
    unfold solNormSq
    have h4 : 2 + 2 = 4 := rfl
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [solU_two_explicit, norm_one, one_pow, one_mul, solW2Witness,
               Nat.one_le_ofNat, Nat.le_refl, ↓reduceIte]
    have hnorm_half : ∀ z : ℂ, ‖(((1 + (1 : ℝ))⁻¹ : ℝ) : ℂ) * z‖ ^ 2 = (1 / 4 : ℝ) * ‖z‖ ^ 2 := fun z => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]; norm_num
    simp only [show ¬ (1 ≤ (0 : ℕ)) by decide, show ¬ (2 ≤ (0 : ℕ)) by decide,
               show ¬ (2 ≤ (1 : ℕ)) by decide,
               show (2 : ℕ) ≤ 3 by decide,
               show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
               show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
               show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
               Nat.sub_self, pow_zero, mul_zero, zero_add, add_zero, one_mul]
    rw [hnorm_half, hnorm_half, hnorm_half, hnorm_half]
    have hns0 : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hns3 : ‖(eReal (-(5 * 3 * φ))) * (d : ℂ)‖ ^ 2 = d ^ 2 := by
      rw [norm_mul, norm_eReal, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hns1 : ‖(d : ℂ) + (eReal (-(2 * φ)) + eReal (-φ)) * (c : ℂ)‖ ^ 2 =
        d ^ 2 + (2 + 2 * Real.cos (2 * Real.pi * φ)) * c ^ 2 +
        2 * (Real.cos (4 * Real.pi * φ) + Real.cos (2 * Real.pi * φ)) * (c * d) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                 Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
                 eReal_re, eReal_im]
      have h1 : Real.cos (2 * Real.pi * -(2 * φ)) = Real.cos (4 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(2 * φ) = -(4 * Real.pi * φ) by ring, Real.cos_neg]
      have h2 : Real.cos (2 * Real.pi * -φ) = Real.cos (2 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -φ = -(2 * Real.pi * φ) by ring, Real.cos_neg]
      have h3 : Real.sin (2 * Real.pi * -(2 * φ)) = -Real.sin (4 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(2 * φ) = -(4 * Real.pi * φ) by ring, Real.sin_neg]
      have h4 : Real.sin (2 * Real.pi * -φ) = -Real.sin (2 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -φ = -(2 * Real.pi * φ) by ring, Real.sin_neg]
      rw [h1, h2, h3, h4]
      have hsc1 := Real.sin_sq_add_cos_sq (4 * Real.pi * φ)
      have hsc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * φ)
      have hsub := Real.cos_sub (4 * Real.pi * φ) (2 * Real.pi * φ)
      rw [show 4 * Real.pi * φ - 2 * Real.pi * φ = 2 * Real.pi * φ by ring] at hsub
      nlinarith
    have hns2 : ‖(eReal (-(2 * 3 * φ)) + eReal (-(3 * φ))) * (d : ℂ) + eReal (-(5 * φ)) * (c : ℂ)‖ ^ 2 =
        (2 + 2 * Real.cos (6 * Real.pi * φ)) * d ^ 2 + c ^ 2 +
        2 * (Real.cos (2 * Real.pi * φ) + Real.cos (4 * Real.pi * φ)) * (c * d) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                 Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
                 eReal_re, eReal_im]
      have hc6 : Real.cos (2 * Real.pi * -(2 * 3 * φ)) = Real.cos (12 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(2 * 3 * φ) = -(12 * Real.pi * φ) by ring, Real.cos_neg]
      have hc3 : Real.cos (2 * Real.pi * -(3 * φ)) = Real.cos (6 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(3 * φ) = -(6 * Real.pi * φ) by ring, Real.cos_neg]
      have hc5 : Real.cos (2 * Real.pi * -(5 * φ)) = Real.cos (10 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(5 * φ) = -(10 * Real.pi * φ) by ring, Real.cos_neg]
      have hs6 : Real.sin (2 * Real.pi * -(2 * 3 * φ)) = -Real.sin (12 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(2 * 3 * φ) = -(12 * Real.pi * φ) by ring, Real.sin_neg]
      have hs3 : Real.sin (2 * Real.pi * -(3 * φ)) = -Real.sin (6 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(3 * φ) = -(6 * Real.pi * φ) by ring, Real.sin_neg]
      have hs5 : Real.sin (2 * Real.pi * -(5 * φ)) = -Real.sin (10 * Real.pi * φ) := by
        rw [show 2 * Real.pi * -(5 * φ) = -(10 * Real.pi * φ) by ring, Real.sin_neg]
      rw [hc6, hc3, hc5, hs6, hs3, hs5]
      have hsc12 := Real.sin_sq_add_cos_sq (12 * Real.pi * φ)
      have hsc6 := Real.sin_sq_add_cos_sq (6 * Real.pi * φ)
      have hsc10 := Real.sin_sq_add_cos_sq (10 * Real.pi * φ)
      have hd1 := Real.cos_sub (12 * Real.pi * φ) (6 * Real.pi * φ)
      have hd2 := Real.cos_sub (12 * Real.pi * φ) (10 * Real.pi * φ)
      have hd3 := Real.cos_sub (10 * Real.pi * φ) (6 * Real.pi * φ)
      rw [show 12 * Real.pi * φ - 6 * Real.pi * φ = 6 * Real.pi * φ by ring] at hd1
      rw [show 12 * Real.pi * φ - 10 * Real.pi * φ = 2 * Real.pi * φ by ring] at hd2
      rw [show 10 * Real.pi * φ - 6 * Real.pi * φ = 4 * Real.pi * φ by ring] at hd3
      nlinarith
    have hnorm2_sub : (2 : ℕ) - 1 = 1 := rfl
    simp only [hnorm2_sub, pow_one, mul_one]
    rw [hns0, hns1, hns2, hns3]
    nlinarith [hunit]
  -- Evaluate at `φ_r = (1/2 + r) / 4 = (2r + 1)/8` for `r ∈ {0, 1, 2, 3}`:
  -- `cos(4π φ_r) = cos((2r+1) π/2) = 0` and `cos(6π φ_r) = -cos(2π φ_r)`!
  have hval : ∀ r : ℕ, r < 4 → solNormSq 2 1 (((1 / 2 : ℝ) + (r : ℝ)) / 4) 2 solW2Witness = 1 := by
    intro r _
    set φ : ℝ := ((1 / 2 : ℝ) + (r : ℝ)) / 4
    rw [hnormSq_gen φ]
    have hcos4 : Real.cos (4 * Real.pi * φ) = 0 := by
      have harg : 4 * Real.pi * φ = Real.pi / 2 + (r : ℝ) * Real.pi := by dsimp [φ]; ring
      rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
      ring
    have hcos6 : Real.cos (6 * Real.pi * φ) = -Real.cos (2 * Real.pi * φ) := by
      have harg : 6 * Real.pi * φ = (4 * Real.pi * φ) + (2 * Real.pi * φ) := by ring
      have harg2 : 6 * Real.pi * φ = (Real.pi + (2 * (r : ℝ)) * Real.pi) - (2 * Real.pi * φ) := by
        dsimp [φ]; ring
      rw [harg2, Real.cos_sub, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
          show (2 * (r : ℝ)) * Real.pi = ((2 * r : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]
      have hcos2r : Real.cos (((2 * r : ℕ) : ℝ) * Real.pi) = 1 := by
        rw [Real.cos_nat_mul_pi, pow_mul]; norm_num
      rw [hcos2r]; ring
    rw [hcos4, hcos6]
    linear_combination (1 / 2 : ℝ) * Real.cos (2 * Real.pi * φ) * htrig_cancel
  refine ⟨hnorm_unit, hval, ?_⟩
  unfold solEta
  have hsum4 : ∑ r ∈ Finset.range (2 ^ 2),
      Real.sqrt (solNormSq 2 1 (((1 / 2 : ℝ) + (r : ℝ)) / (2 : ℝ) ^ 2) 2 solW2Witness) = 4 := by
    have hpt : ∀ r ∈ Finset.range (2 ^ 2),
        Real.sqrt (solNormSq 2 1 (((1 / 2 : ℝ) + (r : ℝ)) / (2 : ℝ) ^ 2) 2 solW2Witness) = 1 := by
      intro r hr
      have hr4 : r < 4 := Finset.mem_range.mp hr
      have hpow : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hpow, hval r hr4, Real.sqrt_one]
    rw [Finset.sum_congr rfl hpt]; norm_num
  rw [hsum4]; norm_num

/-- **Bonus Theorem (`theorem_sol_2lacunary_difference_distinctness`):**
    Exact `2`-lacunary difference distinctness (`Wave 264C` Theorem 2(2)):
    for any `j₁ < k₁` and `j₂ < k₂`, `2^{k₁} - 2^{j₁} = 2^{k₂} - 2^{j₂} → j₁ = j₂ ∧ k₁ = k₂`. -/
theorem theorem_sol_2lacunary_difference_distinctness {j₁ k₁ j₂ k₂ : ℕ}
    (h1 : j₁ < k₁) (h2 : j₂ < k₂) (heq : 2 ^ k₁ - 2 ^ j₁ = 2 ^ k₂ - 2 ^ j₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hfac : ∀ j k : ℕ, j < k → 2 ^ k - 2 ^ j = 2 ^ j * (2 ^ (k - j) - 1) := by
    intro j k hjk
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk.le]
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
  rw [hfac j₁ k₁ h1, hfac j₂ k₂ h2] at heq
  have hodd : ∀ m : ℕ, 1 ≤ m → (2 ^ m - 1) % 2 = 1 := by
    intro m hm
    have hev : 2 ^ m % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have hge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  have hj : j₁ = j₂ := by
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ k₁ j₂ k₂
    · exact this h2 h1 heq.symm (Ne.symm hne) (by omega)
    have h2pow : 2 ^ j₂ = 2 ^ j₁ * 2 ^ (j₂ - j₁) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [h2pow, mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq
    have hlhs := hodd (k₁ - j₁) (by omega)
    have hrhs : (2 ^ (j₂ - j₁) * (2 ^ (k₂ - j₂) - 1)) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
    omega
  subst hj
  have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq
  have hpow_eq : 2 ^ (k₁ - j₁) = 2 ^ (k₂ - j₁) := by
    have ha : 1 ≤ 2 ^ (k₁ - j₁) := Nat.one_le_pow _ 2 (by decide)
    have hb : 1 ≤ 2 ^ (k₂ - j₁) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hsub_eq := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
  exact ⟨rfl, by omega⟩

private lemma sol_2step_freq_disjoint {m₁ m₂ : ℤ} {j₁ j₂ : ℕ}
    (hm₁ : m₁ ∈ ({1, -1, 2, -2, 5, -5} : Finset ℤ))
    (hm₂ : m₂ ∈ ({1, -1, 2, -2, 5, -5} : Finset ℤ))
    (heq : m₁ * (3 : ℤ) ^ j₁ = m₂ * (3 : ℤ) ^ j₂) :
    m₁ = m₂ ∧ j₁ = j₂ := by
  have hnot3 : ∀ m ∈ ({1, -1, 2, -2, 5, -5} : Finset ℤ), ¬ ((3 : ℤ) ∣ m) := by decide
  have hj : j₁ = j₂ := by
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing m₁ m₂ j₁ j₂
    · exact this hm₂ hm₁ heq.symm (Ne.symm hne) (by omega)
    have h3pow : (3 : ℤ) ^ j₂ = (3 : ℤ) ^ j₁ * (3 : ℤ) ^ (j₂ - j₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [h3pow] at heq
    have hcancel : m₁ = m₂ * (3 : ℤ) ^ (j₂ - j₁) := by
      have h3ne : (3 : ℤ) ^ j₁ ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_right_cancel₀ h3ne (by linarith)
    have hd3 : (3 : ℤ) ∣ m₁ := by
      rw [hcancel]
      exact dvd_mul_of_dvd_right (dvd_pow_self (3 : ℤ) (by omega)) m₂
    exact hnot3 m₁ hm₁ hd3
  subst hj
  have h3ne : (3 : ℤ) ^ j₁ ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨mul_right_cancel₀ h3ne heq, rfl⟩

/-- **Theorem 4 (`theorem_sol_2step_parseval_ipr_exact_equivalence`):**
    Exact two-sided 2-step Parseval–IPR equivalence (`Wave 264C` Theorem 3):
    for EVERY `N : ℕ`, EVERY finitely supported unit vector `x : ℕ → ℂ`
    (`∀ j ≥ N, x j = 0`, `∑_{j < N} ‖x j‖² = 1`), and EVERY `u : ℂ`:
    1. Exact closed-form 2-step Parseval identity on `{±3^j, ±2·3^j, ±5·3^j : j < N}`;
    2. Sharp universal variance lower bound
       `∫_0^1 (‖U_u^{(2)}(φ) x‖₂² - 1)² dφ ≥ (‖u‖⁴ / (1 + ‖u‖²)⁴) * IPR(x)`;
    3. Universal `η_2` lower bound
       `∫_0^1 η_2^{(u)}(θ, x) dθ ≥ (‖u‖⁴ / (18 * (1 + ‖u‖²)⁴)) * IPR(x)`. -/
theorem theorem_sol_2step_parseval_ipr_exact_equivalence (N : ℕ) (x : ℕ → ℂ)
    (hsupp : ∀ j : ℕ, N ≤ j → x j = 0) (hunit : ∑ j ∈ Finset.range N, ‖x j‖ ^ 2 = 1) (u : ℂ) :
    let A : ℝ := 1 + ‖u‖ ^ 2
    let z : ℕ → ℂ := fun j => starRingEnd ℂ u * x (j + 1) * starRingEnd ℂ (x j)
    let c1 : ℕ → ℂ := fun j =>
      ((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) / ((A ^ 2 : ℝ) : ℂ) +
      (z j + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z j)) / ((A ^ 2 : ℝ) : ℂ)
    let c2 : ℕ → ℂ := fun j => z j / (A : ℂ)
    let c5 : ℕ → ℂ := fun j => (starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) / ((A ^ 2 : ℝ) : ℂ)
    (∫ φ in (0 : ℝ)..1, (solNormSq 2 u φ N x - 1) ^ 2 =
      2 * ∑ j ∈ Finset.range N, (‖c1 j‖ ^ 2 + ‖c2 j‖ ^ 2 + ‖c5 j‖ ^ 2)) ∧
    (‖u‖ ^ 4 / (1 + ‖u‖ ^ 2) ^ 4 * solIPR N x ≤
      ∫ φ in (0 : ℝ)..1, (solNormSq 2 u φ N x - 1) ^ 2) ∧
    (‖u‖ ^ 4 / (18 * (1 + ‖u‖ ^ 2) ^ 4) * solIPR N x ≤
      ∫ θ in (0 : ℝ)..1, solEta 2 u θ N x) := by
  intro A z c1 c2 c5
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hA2_ne : ((A ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hA_pos.ne')
  -- Step 1: Exact Fourier polynomial expansion of `solNormSq 2 u φ N x - 1`.
  have hexpand : ∀ φ : ℝ, ((solNormSq 2 u φ N x - 1 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N,
        (c1 j * eReal ((3 : ℝ) ^ j * φ) + starRingEnd ℂ (c1 j) * eReal (-((3 : ℝ) ^ j * φ)) +
         c2 j * eReal (2 * (3 : ℝ) ^ j * φ) + starRingEnd ℂ (c2 j) * eReal (-(2 * (3 : ℝ) ^ j * φ)) +
         c5 j * eReal (5 * (3 : ℝ) ^ j * φ) + starRingEnd ℂ (c5 j) * eReal (-(5 * (3 : ℝ) ^ j * φ))) := by
    intro φ
    -- Expand `A² * solNormSq 2 u φ N x` by summing `‖a_s + b_s + d_s‖²` over `s ∈ range (N + 2)`.
    let a : ℕ → ℂ := fun s => x s
    let b : ℕ → ℂ := fun s => if 1 ≤ s then
      u * (eReal (-(2 * (3 : ℝ) ^ (s - 1) * φ)) + eReal (-((3 : ℝ) ^ (s - 1) * φ))) * x (s - 1) else 0
    let d : ℕ → ℂ := fun s => if 2 ≤ s then
      u ^ 2 * eReal (-(5 * (3 : ℝ) ^ (s - 2) * φ)) * x (s - 2) else 0
    have hterm_sq : ∀ s : ℕ, ((‖a s + b s + d s‖ ^ 2 : ℝ) : ℂ) =
        ((‖a s‖ ^ 2 + ‖b s‖ ^ 2 + ‖d s‖ ^ 2 : ℝ) : ℂ) +
        (a s * starRingEnd ℂ (b s) + starRingEnd ℂ (a s) * b s) +
        (b s * starRingEnd ℂ (d s) + starRingEnd ℂ (b s) * d s) +
        (a s * starRingEnd ℂ (d s) + starRingEnd ℂ (a s) * d s) := fun s => by
      simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_add, ← Complex.mul_conj]
      simp only [map_add]; ring
    have hnormSq_C : ((A ^ 2 * solNormSq 2 u φ N x : ℝ) : ℂ) =
        ∑ s ∈ Finset.range (N + 2), ((‖a s + b s + d s‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]; congr 1
      unfold solNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [solU_two_explicit, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hA_pos.le), inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hA_pos.ne'), one_mul]
    -- Compute each of the 4 shifted sums over `range (N + 2)` in terms of `range N`.
    have hsum_a : ∑ s ∈ Finset.range (N + 2), ((‖a s‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [a, hsupp N le_rfl, hsupp (N + 1) (by omega), norm_zero, zero_pow (by decide : 2 ≠ 0),
                 Complex.ofReal_zero, add_zero]
      rw [← Complex.ofReal_sum, hunit, Complex.ofReal_one]
    have hsum_d : ∑ s ∈ Finset.range (N + 2), ((‖d s‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 4 : ℝ) : ℂ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [d, show ¬ (2 ≤ (0 : ℕ)) by decide, show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte,
                 norm_zero, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, add_zero]
      have hpt : ∀ j ∈ Finset.range N,
          ((‖if 2 ≤ j + 1 + 1 then u ^ 2 * eReal (-(5 * (3 : ℝ) ^ (j + 1 + 1 - 2) * φ)) * x (j + 1 + 1 - 2) else 0‖ ^ 2 : ℝ) : ℂ) =
          ((‖u‖ ^ 4 : ℝ) : ℂ) * ((‖x j‖ ^ 2 : ℝ) : ℂ) := fun j _ => by
        rw [ite_eq_left (by omega), show j + 1 + 1 - 2 = j by omega,
            norm_mul, norm_mul, norm_pow, norm_eReal, mul_one, mul_pow, ← pow_mul]
        push_cast; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ← Complex.ofReal_sum, hunit,
          Complex.ofReal_one, mul_one]
    have hsum_b : ∑ s ∈ Finset.range (N + 2), ((‖b s‖ ^ 2 : ℝ) : ℂ) =
        ((2 * ‖u‖ ^ 2 : ℝ) : ℂ) +
        ∑ j ∈ Finset.range N, ((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) *
          (eReal ((3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ))) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [b, show ¬ (1 ≤ (0 : ℕ)) by decide, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0),
                 Complex.ofReal_zero, add_zero]
      have hlast : (if 1 ≤ N + 1 then u * (eReal (-(2 * (3 : ℝ) ^ (N + 1 - 1) * φ)) +
          eReal (-((3 : ℝ) ^ (N + 1 - 1) * φ))) * x (N + 1 - 1) else 0) = 0 := by
        rw [ite_eq_left (by omega), Nat.add_sub_cancel, hsupp N le_rfl, mul_zero]
      rw [hlast, norm_zero, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, add_zero]
      have hpt : ∀ j ∈ Finset.range N,
          ((‖if 1 ≤ j + 1 then u * (eReal (-(2 * (3 : ℝ) ^ (j + 1 - 1) * φ)) +
              eReal (-((3 : ℝ) ^ (j + 1 - 1) * φ))) * x (j + 1 - 1) else 0‖ ^ 2 : ℝ) : ℂ) =
          ((2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ((‖x j‖ ^ 2 : ℝ) : ℂ) +
          ((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) * (eReal ((3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ))) := by
        intro j _
        rw [ite_eq_left (by omega), Nat.add_sub_cancel, norm_mul, norm_mul, mul_pow, mul_pow]
        have he_sq : ((‖eReal (-(2 * (3 : ℝ) ^ j * φ)) + eReal (-((3 : ℝ) ^ j * φ))‖ ^ 2 : ℝ) : ℂ) =
            2 + eReal ((3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ)) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, eReal_conj', eReal_conj']
          have hm1 : eReal (-(2 * (3 : ℝ) ^ j * φ)) * eReal (-( -(2 * (3 : ℝ) ^ j * φ))) = 1 := by
            rw [← eReal_add, add_neg_cancel, eReal_zero]
          have hm2 : eReal (-((3 : ℝ) ^ j * φ)) * eReal (- -((3 : ℝ) ^ j * φ)) = 1 := by
            rw [← eReal_add, add_neg_cancel, eReal_zero]
          have hm3 : eReal (-(2 * (3 : ℝ) ^ j * φ)) * eReal (- -((3 : ℝ) ^ j * φ)) =
              eReal (-((3 : ℝ) ^ j * φ)) := by rw [← eReal_add]; congr 1; ring
          have hm4 : eReal (-((3 : ℝ) ^ j * φ)) * eReal (- -(2 * (3 : ℝ) ^ j * φ)) =
              eReal ((3 : ℝ) ^ j * φ) := by rw [← eReal_add]; congr 1; ring
          calc (eReal (-(2 * (3 : ℝ) ^ j * φ)) + eReal (-((3 : ℝ) ^ j * φ))) *
                (eReal (- -(2 * (3 : ℝ) ^ j * φ)) + eReal (- -((3 : ℝ) ^ j * φ)))
              = eReal (-(2 * (3 : ℝ) ^ j * φ)) * eReal (- -(2 * (3 : ℝ) ^ j * φ)) +
                eReal (-((3 : ℝ) ^ j * φ)) * eReal (- -((3 : ℝ) ^ j * φ)) +
                eReal (-((3 : ℝ) ^ j * φ)) * eReal (- -(2 * (3 : ℝ) ^ j * φ)) +
                eReal (-(2 * (3 : ℝ) ^ j * φ)) * eReal (- -((3 : ℝ) ^ j * φ)) := by ring
            _ = _ := by rw [hm1, hm2, hm3, hm4]; ring
        push_cast
        rw [show ((‖eReal (-(2 * (3 : ℝ) ^ j * φ)) + eReal (-((3 : ℝ) ^ j * φ))‖ : ℂ) ^ 2) =
            ((‖eReal (-(2 * (3 : ℝ) ^ j * φ)) + eReal (-((3 : ℝ) ^ j * φ))‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
            he_sq]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
          hunit, Complex.ofReal_one, mul_one]
    have hsum_ab : ∑ s ∈ Finset.range (N + 2), a s * starRingEnd ℂ (b s) =
        ∑ j ∈ Finset.range N, z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal ((3 : ℝ) ^ j * φ)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [a, b, show ¬ (1 ≤ (0 : ℕ)) by decide, ↓reduceIte, map_zero, mul_zero, add_zero]
      have hlast : x (N + 1) = 0 := hsupp (N + 1) (by omega)
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (by omega), Nat.add_sub_cancel, map_mul, map_mul, map_add, eReal_conj', eReal_conj',
          neg_neg, neg_neg]
      dsimp only [z]; ring
    have hsum_bd : ∑ s ∈ Finset.range (N + 2), b s * starRingEnd ℂ (d s) =
        ∑ j ∈ Finset.range N, ((‖u‖ ^ 2 : ℝ) : ℂ) * z j *
          (eReal (2 * (3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ))) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [b, d, show ¬ (2 ≤ (0 : ℕ)) by decide, show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte,
                 map_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show j + 1 + 1 - 1 = j + 1 by omega,
          show j + 1 + 1 - 2 = j by omega, map_mul, map_mul, map_pow, eReal_conj', neg_neg]
      have hu3 : u * (starRingEnd ℂ u) ^ 2 = ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u := by
        rw [sq, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have he1 : eReal (-(2 * (3 : ℝ) ^ (j + 1) * φ)) * eReal (5 * (3 : ℝ) ^ j * φ) =
          eReal (-((3 : ℝ) ^ j * φ)) := by
        rw [← eReal_add, pow_succ]; congr 1; ring
      have he2 : eReal (-((3 : ℝ) ^ (j + 1) * φ)) * eReal (5 * (3 : ℝ) ^ j * φ) =
          eReal (2 * (3 : ℝ) ^ j * φ) := by
        rw [← eReal_add, pow_succ]; congr 1; ring
      calc u * (eReal (-(2 * (3 : ℝ) ^ (j + 1) * φ)) + eReal (-((3 : ℝ) ^ (j + 1) * φ))) * x (j + 1) *
            ((starRingEnd ℂ u) ^ 2 * eReal (5 * (3 : ℝ) ^ j * φ) * starRingEnd ℂ (x j))
          = (u * (starRingEnd ℂ u) ^ 2) * x (j + 1) * starRingEnd ℂ (x j) *
            (eReal (-(2 * (3 : ℝ) ^ (j + 1) * φ)) * eReal (5 * (3 : ℝ) ^ j * φ) +
             eReal (-((3 : ℝ) ^ (j + 1) * φ)) * eReal (5 * (3 : ℝ) ^ j * φ)) := by ring
        _ = _ := by rw [hu3, he1, he2]; dsimp only [z]; ring
    have hsum_ad : ∑ s ∈ Finset.range (N + 2), a s * starRingEnd ℂ (d s) =
        ∑ j ∈ Finset.range N, (starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) *
          eReal (5 * (3 : ℝ) ^ j * φ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [a, d, show ¬ (2 ≤ (0 : ℕ)) by decide, show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte,
                 map_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (by omega), show j + 1 + 1 - 2 = j by omega, map_mul, map_mul, map_pow, eReal_conj', neg_neg]
      ring
    -- Conjugate counterparts via `map_sum`.
    have hconj_sum : ∀ f g : ℕ → ℂ,
        ∑ s ∈ Finset.range (N + 2), starRingEnd ℂ (f s) * g s =
        starRingEnd ℂ (∑ s ∈ Finset.range (N + 2), f s * starRingEnd ℂ (g s)) := fun f g => by
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ => by rw [map_mul, Complex.conj_conj]
    have hA2_diff : ((A ^ 2 : ℝ) : ℂ) * ((solNormSq 2 u φ N x - 1 : ℝ) : ℂ) =
        ((A ^ 2 : ℝ) : ℂ) * ∑ j ∈ Finset.range N,
          (c1 j * eReal ((3 : ℝ) ^ j * φ) + starRingEnd ℂ (c1 j) * eReal (-((3 : ℝ) ^ j * φ)) +
           c2 j * eReal (2 * (3 : ℝ) ^ j * φ) + starRingEnd ℂ (c2 j) * eReal (-(2 * (3 : ℝ) ^ j * φ)) +
           c5 j * eReal (5 * (3 : ℝ) ^ j * φ) + starRingEnd ℂ (c5 j) * eReal (-(5 * (3 : ℝ) ^ j * φ))) := by
      rw [← Complex.ofReal_mul, mul_sub, mul_one, Complex.ofReal_sub, hnormSq_C]
      simp_rw [hterm_sq, Complex.ofReal_add, Finset.sum_add_distrib]
      rw [hconj_sum a b, hconj_sum b d, hconj_sum a d,
          hsum_a, hsum_b, hsum_d, hsum_ab, hsum_bd, hsum_ad]
      have hconst_cancel : (1 : ℂ) + ((2 * ‖u‖ ^ 2 : ℝ) : ℂ) + ((‖u‖ ^ 4 : ℝ) : ℂ) - ((A ^ 2 : ℝ) : ℂ) = 0 := by
        dsimp [A]; push_cast; ring
      rw [map_sum, map_sum, map_sum]
      calc (1 : ℂ) + (((2 * ‖u‖ ^ 2 : ℝ) : ℂ) + ∑ j ∈ Finset.range N,
              ((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) * (eReal ((3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ)))) +
            ((‖u‖ ^ 4 : ℝ) : ℂ) +
            (∑ j ∈ Finset.range N, z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal ((3 : ℝ) ^ j * φ)) +
             ∑ j ∈ Finset.range N, starRingEnd ℂ (z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal ((3 : ℝ) ^ j * φ)))) +
            (∑ j ∈ Finset.range N, ((‖u‖ ^ 2 : ℝ) : ℂ) * z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ))) +
             ∑ j ∈ Finset.range N, starRingEnd ℂ (((‖u‖ ^ 2 : ℝ) : ℂ) * z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ))))) +
            (∑ j ∈ Finset.range N, (starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) * eReal (5 * (3 : ℝ) ^ j * φ) +
             ∑ j ∈ Finset.range N, starRingEnd ℂ ((starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) * eReal (5 * (3 : ℝ) ^ j * φ))) -
            ((A ^ 2 : ℝ) : ℂ)
          = (1 + ((2 * ‖u‖ ^ 2 : ℝ) : ℂ) + ((‖u‖ ^ 4 : ℝ) : ℂ) - ((A ^ 2 : ℝ) : ℂ)) +
            ∑ j ∈ Finset.range N,
              (((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) * (eReal ((3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ))) +
               z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal ((3 : ℝ) ^ j * φ)) +
               starRingEnd ℂ (z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal ((3 : ℝ) ^ j * φ))) +
               ((‖u‖ ^ 2 : ℝ) : ℂ) * z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ))) +
               starRingEnd ℂ (((‖u‖ ^ 2 : ℝ) : ℂ) * z j * (eReal (2 * (3 : ℝ) ^ j * φ) + eReal (-((3 : ℝ) ^ j * φ)))) +
               (starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) * eReal (5 * (3 : ℝ) ^ j * φ) +
               starRingEnd ℂ ((starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) * eReal (5 * (3 : ℝ) ^ j * φ))) := by
              simp only [Finset.sum_add_distrib]; ring
        _ = ((A ^ 2 : ℝ) : ℂ) * ∑ j ∈ Finset.range N,
              (c1 j * eReal ((3 : ℝ) ^ j * φ) + starRingEnd ℂ (c1 j) * eReal (-((3 : ℝ) ^ j * φ)) +
               c2 j * eReal (2 * (3 : ℝ) ^ j * φ) + starRingEnd ℂ (c2 j) * eReal (-(2 * (3 : ℝ) ^ j * φ)) +
               c5 j * eReal (5 * (3 : ℝ) ^ j * φ) + starRingEnd ℂ (c5 j) * eReal (-(5 * (3 : ℝ) ^ j * φ))) := by
              rw [hconst_cancel, zero_add, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_conj, eReal_conj', neg_neg]
              dsimp only [c1, c2, c5]
              simp only [map_div₀, map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
              have hA_sq : ((A ^ 2 : ℝ) : ℂ) = (A : ℂ) * (A : ℂ) := by push_cast; ring
              have hA_def : (A : ℂ) = 1 + ((‖u‖ ^ 2 : ℝ) : ℂ) := by dsimp [A]; push_cast; rfl
              have hclear2 : ∀ w : ℂ, ((A ^ 2 : ℝ) : ℂ) * (w / ((A ^ 2 : ℝ) : ℂ)) = w := fun w =>
                mul_div_cancel₀ w hA2_ne
              have hclear1 : ∀ w : ℂ, ((A ^ 2 : ℝ) : ℂ) * (w / (A : ℂ)) = (A : ℂ) * w := fun w => by
                rw [hA_sq, mul_assoc, mul_div_cancel₀ w hA_ne]
              have h1 : ((A ^ 2 : ℝ) : ℂ) *
                  (((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) / ((A ^ 2 : ℝ) : ℂ) +
                    (z j + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z j)) / ((A ^ 2 : ℝ) : ℂ)) =
                  ((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) + z j + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z j) := by
                rw [mul_add, hclear2, hclear2]; ring
              have h2 : ((A ^ 2 : ℝ) : ℂ) *
                  (((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) / ((A ^ 2 : ℝ) : ℂ) +
                    (starRingEnd ℂ (z j) + ((‖u‖ ^ 2 : ℝ) : ℂ) * z j) / ((A ^ 2 : ℝ) : ℂ)) =
                  ((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ (z j) + ((‖u‖ ^ 2 : ℝ) : ℂ) * z j := by
                rw [mul_add, hclear2, hclear2]; ring
              have h3 : ((A ^ 2 : ℝ) : ℂ) * (z j / (A : ℂ)) = (1 + ((‖u‖ ^ 2 : ℝ) : ℂ)) * z j := by
                rw [hclear1, hA_def]
              have h4 : ((A ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (z j) / (A : ℂ)) =
                  (1 + ((‖u‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (z j) := by
                rw [hclear1, hA_def]
              have h5 : ((A ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) / ((A ^ 2 : ℝ) : ℂ)) =
                  (starRingEnd ℂ u) ^ 2 * x (j + 2) * starRingEnd ℂ (x j) := hclear2 _
              have h6 : ((A ^ 2 : ℝ) : ℂ) * (u ^ 2 * starRingEnd ℂ (x (j + 2)) * x j / ((A ^ 2 : ℝ) : ℂ)) =
                  u ^ 2 * starRingEnd ℂ (x (j + 2)) * x j := hclear2 _
              have hdist : ∀ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℂ,
                  ((A ^ 2 : ℝ) : ℂ) * (a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄ + a₅ * b₅ + a₆ * b₆) =
                  (((A ^ 2 : ℝ) : ℂ) * a₁) * b₁ + (((A ^ 2 : ℝ) : ℂ) * a₂) * b₂ +
                  (((A ^ 2 : ℝ) : ℂ) * a₃) * b₃ + (((A ^ 2 : ℝ) : ℂ) * a₄) * b₄ +
                  (((A ^ 2 : ℝ) : ℂ) * a₅) * b₅ + (((A ^ 2 : ℝ) : ℂ) * a₆) * b₆ := by
                intros; ring
              rw [hdist, h1, h2, h3, h4, h5, h6]; ring
        _ = _ := by simp only [Finset.sum_add_distrib]
    exact mul_left_cancel₀ hA2_ne hA2_diff
  -- Step 2: Finite Parseval via `sol_2step_freq_disjoint`.
  have hparseval : ∫ φ in (0 : ℝ)..1, (solNormSq 2 u φ N x - 1) ^ 2 =
      2 * ∑ j ∈ Finset.range N, (‖c1 j‖ ^ 2 + ‖c2 j‖ ^ 2 + ‖c5 j‖ ^ 2) := by
    let mults : Finset ℤ := {1, -1, 2, -2, 5, -5}
    let coeff : ℕ → ℤ → ℂ := fun j m =>
      if m = 1 then c1 j
      else if m = -1 then starRingEnd ℂ (c1 j)
      else if m = 2 then c2 j
      else if m = -2 then starRingEnd ℂ (c2 j)
      else if m = 5 then c5 j
      else if m = -5 then starRingEnd ℂ (c5 j)
      else 0
    have hpoly : ∀ φ : ℝ, ((solNormSq 2 u φ N x - 1 : ℝ) : ℂ) =
        ∑ p ∈ (Finset.range N) ×ˢ mults, coeff p.1 p.2 * eReal (((p.2 * (3 : ℤ) ^ p.1 : ℤ) : ℝ) * φ) := by
      intro φ
      rw [hexpand φ, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [mults, coeff]
      simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1, 2, -2, 5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({2, -2, 5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (2 : ℤ) ∉ ({-2, 5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (5 : ℤ) ∉ ({-5} : Finset ℤ)),
                 Finset.sum_singleton]
      norm_num; ring
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have hsq_C : ∀ φ : ℝ, (((solNormSq 2 u φ N x - 1) ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ (Finset.range N) ×ˢ mults, ∑ q ∈ (Finset.range N) ×ˢ mults,
          (coeff p.1 p.2 * starRingEnd ℂ (coeff q.1 q.2)) *
            eReal ((((p.2 * (3 : ℤ) ^ p.1 - q.2 * (3 : ℤ) ^ q.1 : ℤ)) : ℝ) * φ) := by
      intro φ
      have hreal : (((solNormSq 2 u φ N x - 1) ^ 2 : ℝ) : ℂ) =
          ((solNormSq 2 u φ N x - 1 : ℝ) : ℂ) * starRingEnd ℂ ((solNormSq 2 u φ N x - 1 : ℝ) : ℂ) := by
        rw [Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
      rw [hreal, hpoly φ, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, eReal_conj', ← mul_assoc, mul_assoc (coeff p.1 p.2), mul_comm (eReal _),
          ← mul_assoc, mul_assoc (coeff p.1 p.2 * _), ← eReal_add]
      congr 1; congr 1; push_cast; ring
    simp_rw [hsq_C]
    rw [intervalIntegral_sum_finset]
    · have hinner : ∀ p ∈ (Finset.range N) ×ˢ mults,
          ∫ φ in (0 : ℝ)..1, ∑ q ∈ (Finset.range N) ×ˢ mults,
            (coeff p.1 p.2 * starRingEnd ℂ (coeff q.1 q.2)) *
              eReal ((((p.2 * (3 : ℤ) ^ p.1 - q.2 * (3 : ℤ) ^ q.1 : ℤ)) : ℝ) * φ) =
          ((‖coeff p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
        intro p hp
        rw [intervalIntegral_sum_finset]
        · rw [Finset.sum_eq_single p]
          · rw [intervalIntegral.integral_const_mul, sub_self, integral_eReal_int_mul',
                ite_eq_left rfl, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro q hq hqp
            rw [intervalIntegral.integral_const_mul, integral_eReal_int_mul']
            have hne : p.2 * (3 : ℤ) ^ p.1 - q.2 * (3 : ℤ) ^ q.1 ≠ 0 := by
              intro h0
              have heq : p.2 * (3 : ℤ) ^ p.1 = q.2 * (3 : ℤ) ^ q.1 := sub_eq_zero.mp h0
              have hdisj := sol_2step_freq_disjoint (Finset.mem_product.mp hp).2
                (Finset.mem_product.mp hq).2 heq
              exact hqp (Prod.ext hdisj.2.symm hdisj.1.symm)
            rw [ite_eq_right hne, mul_zero]
          · intro hnp; exact absurd hp hnp
        · intro q _
          exact (continuous_const.mul (continuous_eReal'.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [Finset.sum_congr rfl hinner, Finset.sum_product]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [mults, coeff]
      simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1, 2, -2, 5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({2, -2, 5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (2 : ℤ) ∉ ({-2, 5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({5, -5} : Finset ℤ)),
                 Finset.sum_insert (by decide : (5 : ℤ) ∉ ({-5} : Finset ℤ)),
                 Finset.sum_singleton]
      norm_num
      ring
    · intro p _
      exact (continuous_sum_finset _ _ fun q _ =>
        continuous_const.mul (continuous_eReal'.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  -- Step 3: Exact SOS identity `(r + A t)² + (1 - ‖u‖²)² y² + A² t² + A² y² ≥ (1/2) r²`.
  have hvar_lb : ‖u‖ ^ 4 / (1 + ‖u‖ ^ 2) ^ 4 * solIPR N x ≤
      ∫ φ in (0 : ℝ)..1, (solNormSq 2 u φ N x - 1) ^ 2 := by
    rw [hparseval]
    unfold solIPR
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set r : ℝ := ‖u‖ ^ 2 * ‖x j‖ ^ 2
    set t : ℝ := (z j).re
    set y : ℝ := (z j).im
    have hc1_norm : ‖c1 j‖ ^ 2 = ((r + A * t) ^ 2 + ((1 - ‖u‖ ^ 2) * y) ^ 2) / A ^ 4 := by
      dsimp only [c1]
      have hcomb : ((‖u‖ ^ 2 * ‖x j‖ ^ 2 : ℝ) : ℂ) / ((A ^ 2 : ℝ) : ℂ) +
          (z j + ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z j)) / ((A ^ 2 : ℝ) : ℂ) =
          (((r + A * t : ℝ) : ℂ) + (((1 - ‖u‖ ^ 2) * y : ℝ) : ℂ) * Complex.I) / ((A ^ 2 : ℝ) : ℂ) := by
        rw [← add_div]
        congr 1
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                     Complex.conj_re, Complex.I_re, Complex.I_im, mul_zero]
          dsimp only [r, A, t]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                     Complex.conj_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
          dsimp only [y]; ring
      rw [hcomb, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg A), ← pow_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                 Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                 mul_zero, sub_zero, add_zero, mul_one, zero_add]
      ring
    have hc2_norm : ‖c2 j‖ ^ 2 = (A ^ 2 * t ^ 2 + A ^ 2 * y ^ 2) / A ^ 4 := by
      dsimp only [c2]
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA_pos.le,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hA_neR : A ≠ 0 := hA_pos.ne'
      dsimp only [t, y]
      field_simp [hA_neR]
    have hsos : (1 / 2 : ℝ) * r ^ 2 ≤
        (r + A * t) ^ 2 + ((1 - ‖u‖ ^ 2) * y) ^ 2 + (A ^ 2 * t ^ 2 + A ^ 2 * y ^ 2) := by
      have hid : (r + A * t) ^ 2 + ((1 - ‖u‖ ^ 2) * y) ^ 2 + (A ^ 2 * t ^ 2 + A ^ 2 * y ^ 2) -
          (1 / 2 : ℝ) * r ^ 2 =
          (1 / 2 : ℝ) * (r + 2 * A * t) ^ 2 + 2 * (1 + ‖u‖ ^ 4) * y ^ 2 := by
        dsimp only [A]; ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (r + 2 * A * t) ^ 2 + 2 * (1 + ‖u‖ ^ 4) * y ^ 2 := by positivity
      linarith
    have hA4_pos : 0 < A ^ 4 := pow_pos hA_pos 4
    have h2term : r ^ 2 / A ^ 4 ≤ 2 * (‖c1 j‖ ^ 2 + ‖c2 j‖ ^ 2) := by
      rw [hc1_norm, hc2_norm, ← add_div]
      rw [div_le_iff₀ hA4_pos]
      have hmul : 2 * (((r + A * t) ^ 2 + ((1 - ‖u‖ ^ 2) * y) ^ 2 +
          (A ^ 2 * t ^ 2 + A ^ 2 * y ^ 2)) / A ^ 4) * A ^ 4 =
          2 * ((r + A * t) ^ 2 + ((1 - ‖u‖ ^ 2) * y) ^ 2 + (A ^ 2 * t ^ 2 + A ^ 2 * y ^ 2)) := by
        field_simp [hA4_pos.ne']
      rw [hmul]; linarith
    have hr2 : r ^ 2 = ‖u‖ ^ 4 * ‖x j‖ ^ 4 := by dsimp [r]; ring
    have hc5_nn : 0 ≤ ‖c5 j‖ ^ 2 := sq_nonneg _
    have hAeq : A = 1 + ‖u‖ ^ 2 := rfl
    rw [← hAeq, show ‖u‖ ^ 4 / A ^ 4 * ‖x j‖ ^ 4 = r ^ 2 / A ^ 4 by rw [hr2]; ring]
    linarith
  -- Step 4: Two-sided `η_2` lower bound using `‖U_u^{(2)}(φ) x‖₂ ≤ 2` and `E_r[X_r²] = 1`.
  have heta_lb : ‖u‖ ^ 4 / (18 * (1 + ‖u‖ ^ 2) ^ 4) * solIPR N x ≤
      ∫ θ in (0 : ℝ)..1, solEta 2 u θ N x := by
    -- 4a: Operator norm bound `solNormSq 2 u φ N x ≤ 4` via 1-step Cauchy-Schwarz.
    have hstep1_norm : ∀ (M : ℕ) (v : ℕ → ℂ) (hv : ∀ j, M ≤ j → v j = 0) (ψ : ℝ),
        ∑ s ∈ Finset.range (M + 1), ‖solU 1 u ψ v s‖ ^ 2 ≤ 2 * ∑ j ∈ Finset.range M, ‖v j‖ ^ 2 := by
      intro M v hv ψ
      have hpt : ∀ s ∈ Finset.range (M + 1),
          ‖solU 1 u ψ v s‖ ^ 2 ≤ ‖v s‖ ^ 2 + (if 1 ≤ s then ‖v (s - 1)‖ ^ 2 else 0) := by
        intro s _
        rw [solU_one, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
            Real.sq_sqrt (by positivity)]
        by_cases hs : 1 ≤ s
        · rw [ite_eq_left hs, ite_eq_left hs]
          set p : ℂ := v s
          set q : ℂ := eReal (-((3 : ℝ) ^ (s - 1) * ψ)) * v (s - 1)
          have hqnorm : ‖q‖ = ‖v (s - 1)‖ := by dsimp [q]; rw [norm_mul, norm_eReal, one_mul]
          have hcs : ‖p + u * q‖ ^ 2 ≤ (1 + ‖u‖ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
            have htri : ‖p + u * q‖ ≤ ‖p‖ + ‖u‖ * ‖q‖ := by
              calc ‖p + u * q‖ ≤ ‖p‖ + ‖u * q‖ := norm_add_le _ _
                _ = ‖p‖ + ‖u‖ * ‖q‖ := by rw [norm_mul]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖u‖ * ‖p‖ - ‖q‖)]
          rw [show u * eReal (-((3 : ℝ) ^ (s - 1) * ψ)) * v (s - 1) = u * q by dsimp [q]; ring]
          have hinv_le : (1 + ‖u‖ ^ 2)⁻¹ * ‖p + u * q‖ ^ 2 ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
            have hpos : (0 : ℝ) < 1 + ‖u‖ ^ 2 := by positivity
            calc (1 + ‖u‖ ^ 2)⁻¹ * ‖p + u * q‖ ^ 2
                ≤ (1 + ‖u‖ ^ 2)⁻¹ * ((1 + ‖u‖ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos.le)
              _ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := inv_mul_cancel_left₀ hpos.ne' _
          rw [hqnorm] at hinv_le; exact hinv_le
        · rw [ite_eq_right hs, ite_eq_right hs, add_zero, add_zero]
          have hinv_le1 : (1 + ‖u‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖u‖])
          nlinarith [sq_nonneg ‖v s‖]
      have hsum1 : ∑ s ∈ Finset.range (M + 1), ‖v s‖ ^ 2 = ∑ j ∈ Finset.range M, ‖v j‖ ^ 2 := by
        rw [Finset.sum_range_succ, hv M le_rfl, norm_zero, zero_pow (by decide), add_zero]
      have hsum2 : ∑ s ∈ Finset.range (M + 1), (if 1 ≤ s then ‖v (s - 1)‖ ^ 2 else 0) =
          ∑ j ∈ Finset.range M, ‖v j‖ ^ 2 := by
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ (0 : ℕ)) by decide, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun j _ => by rw [ite_eq_left (by omega), Nat.add_sub_cancel]
      calc ∑ s ∈ Finset.range (M + 1), ‖solU 1 u ψ v s‖ ^ 2
          ≤ ∑ s ∈ Finset.range (M + 1), (‖v s‖ ^ 2 + if 1 ≤ s then ‖v (s - 1)‖ ^ 2 else 0) :=
            Finset.sum_le_sum hpt
        _ = (∑ s ∈ Finset.range (M + 1), ‖v s‖ ^ 2) +
            (∑ s ∈ Finset.range (M + 1), if 1 ≤ s then ‖v (s - 1)‖ ^ 2 else 0) :=
            Finset.sum_add_distrib
        _ = 2 * ∑ j ∈ Finset.range M, ‖v j‖ ^ 2 := by rw [hsum1, hsum2]; ring
    have hnormSq_le4 : ∀ φ : ℝ, solNormSq 2 u φ N x ≤ 4 := by
      intro φ
      unfold solNormSq
      have hrec : ∀ s, solU 2 u φ x s = solU 1 u φ (solU 1 u (2 * φ) x) s := fun s => solU_succ 1 u φ x s
      simp_rw [hrec]
      have hsupp1 : ∀ j, N + 1 ≤ j → solU 1 u (2 * φ) x j = 0 := by
        intro j hj
        rw [solU_one, hsupp j (by omega), zero_add]
        split_ifs with h1
        · rw [hsupp (j - 1) (by omega), mul_zero, mul_zero]
        · rw [mul_zero]
      have h1 := hstep1_norm (N + 1) (solU 1 u (2 * φ) x) hsupp1 φ
      have h2 := hstep1_norm N x hsupp (2 * φ)
      rw [hunit, mul_one] at h2
      linarith
    -- 4b: Exact dyadic conservation `(1/4) ∑_{r=0}^3 solNormSq 2 u ((θ + r)/4) N x = 1`.
    have havg4_eq1 : ∀ θ : ℝ,
        ((2 : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (2 ^ 2),
          solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x = 1 := by
      intro θ
      have hsum_diff0 : ∑ r ∈ Finset.range 4, (solNormSq 2 u ((θ + (r : ℝ)) / 4) N x - 1) = 0 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_zero, Complex.ofReal_sum]
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        -- Each of the 6 frequencies `m * 3^j` (`m ∈ {±1, ±2, ±5}`) is not divisible by `4`.
        have hzero4 : ∀ m : ℤ, ¬ ((4 : ℤ) ∣ m) →
            ∑ r ∈ Finset.range 4, eReal ((m : ℝ) * ((θ + (r : ℝ)) / 4)) = 0 := by
          intro m hm
          have hfact : ∀ r : ℕ, eReal ((m : ℝ) * ((θ + (r : ℝ)) / 4)) =
              eReal ((m : ℝ) * θ / 4) * (eReal ((m : ℝ) / 4)) ^ r := fun r => by
            have hpow : (eReal ((m : ℝ) / 4)) ^ r = eReal ((r : ℝ) * ((m : ℝ) / 4)) := by
              induction r with
              | zero => simp [eReal_zero]
              | succ r ihr => rw [pow_succ, ihr, Nat.cast_succ, add_mul, one_mul, eReal_add]
            rw [hpow, ← eReal_add]; congr 1; ring
          simp_rw [hfact, ← Finset.mul_sum]
          set ζ : ℂ := eReal ((m : ℝ) / 4)
          have hζ4 : ζ ^ 4 = 1 := by
            have hpow : ζ ^ 4 = eReal ((4 : ℝ) * ((m : ℝ) / 4)) := by
              dsimp [ζ]; rw [show (4 : ℝ) * ((m : ℝ) / 4) = ((m : ℝ) / 4) + ((m : ℝ) / 4) + ((m : ℝ) / 4) + ((m : ℝ) / 4) by ring,
                  eReal_add, eReal_add, eReal_add]; ring
            rw [hpow, show (4 : ℝ) * ((m : ℝ) / 4) = (m : ℝ) by ring, eReal_int m]
          have hζ_ne : ζ ≠ 1 := by
            intro h1
            unfold ζ eReal at h1
            rw [Complex.exp_eq_one_iff] at h1
            obtain ⟨k, hk⟩ := h1
            have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
                Complex.I_ne_zero
            have hcast : (((m : ℝ) / 4 : ℝ) : ℂ) = ((k : ℝ) : ℂ) :=
              mul_left_cancel₀ hpi (by calc _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
                _ = _ := by push_cast; ring)
            have hreal : (m : ℝ) / 4 = (k : ℝ) := Complex.ofReal_injective hcast
            have hmZ : m = 4 * k := by exact_mod_cast (show (m : ℝ) = 4 * (k : ℝ) by linarith)
            exact hm ⟨k, hmZ⟩
          have hgeom := mul_geom_sum ζ 4
          rw [hζ4, sub_self] at hgeom
          have hs0 : ∑ r ∈ Finset.range 4, ζ ^ r = 0 :=
            (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
          rw [hs0, mul_zero]
        have hndvd : ∀ m ∈ ({1, -1, 2, -2, 5, -5} : Finset ℤ), ¬ ((4 : ℤ) ∣ m * (3 : ℤ) ^ j) := by
          intro m hm hd
          have h3cop : IsCoprime ((4 : ℤ)) ((3 : ℤ) ^ j) := by
            have hc : Nat.Coprime 4 (3 ^ j) := (by decide : Nat.Coprime 4 3).pow_right j
            exact_mod_cast hc.isCoprime
          have hd_m : (4 : ℤ) ∣ m := h3cop.dvd_of_dvd_mul_right hd
          have hnot4 : ∀ m' ∈ ({1, -1, 2, -2, 5, -5} : Finset ℤ), ¬ ((4 : ℤ) ∣ m') := by decide
          exact hnot4 m hm hd_m
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ r ∈ Finset.range 4, eReal ((3 : ℝ) ^ j * ((θ + (r : ℝ)) / 4)) = 0 := by
          simpa using hzero4 ((1 : ℤ) * (3 : ℤ) ^ j) (hndvd 1 (by decide))
        have h2 : ∑ r ∈ Finset.range 4, eReal (-((3 : ℝ) ^ j * ((θ + (r : ℝ)) / 4))) = 0 := by
          have := hzero4 ((-1 : ℤ) * (3 : ℤ) ^ j) (hndvd (-1) (by decide))
          simpa [neg_mul] using this
        have h3 : ∑ r ∈ Finset.range 4, eReal (2 * (3 : ℝ) ^ j * ((θ + (r : ℝ)) / 4)) = 0 := by
          have := hzero4 ((2 : ℤ) * (3 : ℤ) ^ j) (hndvd 2 (by decide))
          simpa using this
        have h4 : ∑ r ∈ Finset.range 4, eReal (-(2 * (3 : ℝ) ^ j * ((θ + (r : ℝ)) / 4))) = 0 := by
          have := hzero4 ((-2 : ℤ) * (3 : ℤ) ^ j) (hndvd (-2) (by decide))
          simpa [neg_mul] using this
        have h5 : ∑ r ∈ Finset.range 4, eReal (5 * (3 : ℝ) ^ j * ((θ + (r : ℝ)) / 4)) = 0 := by
          have := hzero4 ((5 : ℤ) * (3 : ℤ) ^ j) (hndvd 5 (by decide))
          simpa using this
        have h6 : ∑ r ∈ Finset.range 4, eReal (-(5 * (3 : ℝ) ^ j * ((θ + (r : ℝ)) / 4))) = 0 := by
          have := hzero4 ((-5 : ℤ) * (3 : ℤ) ^ j) (hndvd (-5) (by decide))
          simpa [neg_mul] using this
        rw [h1, h2, h3, h4, h5, h6]; ring
      have hpow : (2 : ℝ) ^ 2 = 4 := by norm_num
      have h2pow : 2 ^ 2 = 4 := rfl
      rw [hpow, h2pow]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_diff0
      linarith
    -- 4c: Pointwise `(X - 1)² ≥ (1/9) (X² - 1)²` since `0 ≤ X ≤ 2`.
    have hpt_eta : ∀ θ : ℝ,
        (1 / 18 : ℝ) * (((2 : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (2 ^ 2),
          (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x - 1) ^ 2) ≤
        solEta 2 u θ N x := by
      intro θ
      have hw_sum : ∑ _r ∈ Finset.range (2 ^ 2), ((2 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
      have hEX2 : ∑ r ∈ Finset.range (2 ^ 2), ((2 : ℝ) ^ 2)⁻¹ *
          (Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x)) ^ 2 = 1 := by
        rw [← Finset.mul_sum]
        have hsq : ∀ r ∈ Finset.range (2 ^ 2),
            (Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x)) ^ 2 =
            solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x :=
          fun r _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [Finset.sum_congr rfl hsq]
        exact havg4_eq1 θ
      have hid := (theorem_sol_Lblock_L1_variance_identity (Finset.range (2 ^ 2))
        (fun _ => ((2 : ℝ) ^ 2)⁻¹)
        (fun r => Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x))
        (fun _ _ => by norm_num) hw_sum (fun _ _ => Real.sqrt_nonneg _) hEX2).1
      have heta_eq : solEta 2 u θ N x =
          (1 / 2 : ℝ) * (((2 : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (2 ^ 2),
            (Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x) - 1) ^ 2) := by
        unfold solEta; rw [Finset.mul_sum, hid, ← Finset.mul_sum]
      rw [heta_eq]
      have hterm : ∀ r ∈ Finset.range (2 ^ 2),
          (1 / 9 : ℝ) * (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x - 1) ^ 2 ≤
          (Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x) - 1) ^ 2 := by
        intro r _
        set X : ℝ := Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x)
        have hX0 : 0 ≤ X := Real.sqrt_nonneg _
        have hX2 : X ^ 2 = solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hXle2 : X ≤ 2 := by
          have h4 := hnormSq_le4 ((θ + (r : ℝ)) / (2 : ℝ) ^ 2)
          rw [← hX2] at h4
          nlinarith
        rw [← hX2]
        have hfac : (X ^ 2 - 1) ^ 2 = (X - 1) ^ 2 * (X + 1) ^ 2 := by ring
        have hle9 : (X + 1) ^ 2 ≤ 9 := by nlinarith
        rw [hfac]; nlinarith [sq_nonneg (X - 1)]
      have hsum_le := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum_le
      nlinarith
    have hcont_normSq : Continuous (fun φ : ℝ => solNormSq 2 u φ N x) := by
      unfold solNormSq
      refine continuous_sum_finset _ _ fun s _ => ?_
      have hcontU : Continuous (fun φ : ℝ => solU 2 u φ x s) := by
        unfold solU
        refine continuous_sum_finset _ _ fun k _ => ?_
        split_ifs
        · exact ((continuous_solVec' 2 u k).comp (continuous_const.mul continuous_id)).mul continuous_const
        · exact continuous_const
      exact (hcontU.norm).pow 2
    have hcont_eta : Continuous (fun θ : ℝ => solEta 2 u θ N x) := by
      have hsum : Continuous (fun θ : ℝ => ∑ r ∈ Finset.range (2 ^ 2),
          Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x)) :=
        continuous_sum_finset (Finset.range (2 ^ 2))
          (fun r θ => Real.sqrt (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x))
          fun r _ => Real.continuous_sqrt.comp (hcont_normSq.comp ((continuous_id.add continuous_const).div_const _))
      exact continuous_const.sub (continuous_const.mul hsum)
    have hcont_lhs : Continuous (fun θ : ℝ => (1 / 18 : ℝ) * (((2 : ℝ) ^ 2)⁻¹ *
        ∑ r ∈ Finset.range (2 ^ 2), (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x - 1) ^ 2)) := by
      have hsum : Continuous (fun θ : ℝ => ∑ r ∈ Finset.range (2 ^ 2),
          (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x - 1) ^ 2) :=
        continuous_sum_finset (Finset.range (2 ^ 2))
          (fun r θ => (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x - 1) ^ 2)
          fun r _ => ((hcont_normSq.comp ((continuous_id.add continuous_const).div_const _)).sub continuous_const).pow 2
      exact continuous_const.mul (continuous_const.mul hsum)
    calc ‖u‖ ^ 4 / (18 * (1 + ‖u‖ ^ 2) ^ 4) * solIPR N x
        = (1 / 18 : ℝ) * (‖u‖ ^ 4 / (1 + ‖u‖ ^ 2) ^ 4 * solIPR N x) := by
          have hpos4 : (1 + ‖u‖ ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
          field_simp [hpos4]
      _ ≤ (1 / 18 : ℝ) * ∫ φ in (0 : ℝ)..1, (solNormSq 2 u φ N x - 1) ^ 2 := by
          linarith [hvar_lb]
      _ = ∫ θ in (0 : ℝ)..1, (1 / 18 : ℝ) * (((2 : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (2 ^ 2),
            (solNormSq 2 u ((θ + (r : ℝ)) / (2 : ℝ) ^ 2) N x - 1) ^ 2) := by
          rw [intervalIntegral.integral_const_mul,
              integral_dyadic_avg (f := fun φ => (solNormSq 2 u φ N x - 1) ^ 2)
                ((hcont_normSq.sub continuous_const).pow 2) 2]
      _ ≤ ∫ θ in (0 : ℝ)..1, solEta 2 u θ N x :=
          intervalIntegral.integral_mono_on (by norm_num)
            (hcont_lhs.intervalIntegrable 0 1) (hcont_eta.intervalIntegrable 0 1) fun θ _ => hpt_eta θ
  exact ⟨hparseval, hvar_lb, heta_lb⟩

end Pillar1SOL

/-! ============================================================================================
## PILLAR 2: Biased Climb Mixing Infrastructure (`Wave 264B` Theorems 1.1 & 2.1)
============================================================================================ -/

section Pillar2ClimbMixing

/-- Composition set `Comp(K, S)`: `K`-tuples of positive integers summing to `S`. -/
def climbCompFinset (K S : ℕ) : Finset (Fin K → Fin (S + 1)) :=
  Finset.univ.filter fun a : Fin K → Fin (S + 1) =>
    (∀ i : Fin K, 1 ≤ (a i).val) ∧ ∑ i : Fin K, (a i).val = S

/-- Prefix configuration `(a_last, B_0, ..., B_{T-1})` for `1 ≤ T` and `2 T + 1 < K`,
    encoding `a_last ≥ 1`, `B_t ≥ 2`, and `a_last + ∑ B_t ≤ S - m_suf` (`m_suf = K - 1 - 2 T`). -/
def climbPrefixFinset (K S T : ℕ) : Finset (Fin (S + 1) × (Fin T → Fin (S + 1))) :=
  Finset.univ.filter fun X =>
    1 ≤ X.1.val ∧ (∀ t : Fin T, 2 ≤ (X.2 t).val) ∧
    X.1.val + ∑ t : Fin T, (X.2 t).val + (K - 1 - 2 * T) ≤ S

/-- Extract the reverse-order prefix `(a_last, B_0, ..., B_{T-1})` from a composition `a : Fin K → Fin (S + 1)`. -/
def climbExtractPrefix (K S T : ℕ) (hKT : 2 * T + 1 ≤ K) (a : Fin K → Fin (S + 1)) :
    Fin (S + 1) × (Fin T → Fin (S + 1)) :=
  (a ⟨K - 1, by omega⟩,
   fun t => ⟨min S ((a ⟨K - 2 - 2 * t.val, by omega⟩).val + (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val),
             Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩)

/-- Unconditioned `Geom(p) ⊗ NegBin(2, p)^{\otimes T}` probability of prefix `X = (a_last, B_0, ..., B_{T-1})`. -/
noncomputable def climbPrefixProb {S T : ℕ} (p : ℝ) (X : Fin (S + 1) × (Fin T → Fin (S + 1))) : ℝ :=
  (p * (1 - p) ^ (X.1.val - 1)) *
    ∏ t : Fin T, (((X.2 t).val - 1 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ ((X.2 t).val - 2)

/-- Exact `NegBin(m, p)` point mass `P_p(∑_{i=0}^{m-1} g_i = s) = C(s - 1, m - 1) p^m (1 - p)^{s - m}`. -/
noncomputable def climbNegBinPMF (m s : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose (s - 1) (m - 1) : ℝ) * p ^ m * (1 - p) ^ (s - m)

/-- Exact physical-space Radon–Nikodym constant
    `C_RN(K, S, T; p) = max_{m_suf ≤ s ≤ S} P_p(Σ(Y) = s) / P_p(Σ = S)`. -/
noncomputable def climbCRN (K S T : ℕ) (p : ℝ) : ℝ :=
  ((Finset.Icc (K - 1 - 2 * T) (max S (K - 1 - 2 * T))).sup'
    ⟨max S (K - 1 - 2 * T), Finset.mem_Icc.mpr ⟨le_max_right _ _, le_rfl⟩⟩
    (fun s => climbNegBinPMF (K - 1 - 2 * T) s p)) /
  climbNegBinPMF K S p

private lemma card_climbCompFinset (K S : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S) :
    (climbCompFinset K S).card = Nat.choose (S - 1) (K - 1) := by
  -- Biject `climbCompFinset K S` with `Finset.powersetCard (K - 1) (Finset.Ico 1 S)` via partial sums!
  have hbij : (climbCompFinset K S).card = (Finset.powersetCard (K - 1) (Finset.Ico 1 S)).card := by
    refine Finset.card_bij
      (fun (a : Fin K → Fin (S + 1)) _ =>
        (Finset.range (K - 1)).image fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j), (a i).val)
      ?_ ?_ ?_
    · intro a ha
      obtain ⟨hpos, hsum⟩ := (Finset.mem_filter.mp ha).2
      rw [Finset.mem_powersetCard]
      have hstrict : StrictMono (fun j : Fin (K - 1) =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j.val), (a i).val) := by
        intro j₁ j₂ hlt
        have hsub : (Finset.univ.filter (fun i : Fin K => i.val ≤ j₁.val)) ⊂
            (Finset.univ.filter (fun i : Fin K => i.val ≤ j₂.val)) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(⟨j₂.val, by omega⟩ : Fin K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hlt
          · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2.trans hlt.le⟩
        exact Finset.sum_lt_sum_of_subset hsub.subset
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨j₂.val, by omega⟩, le_rfl⟩)
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hlt)
          (by have := hpos ⟨j₂.val, by omega⟩; omega)
          (fun _ _ _ => Nat.zero_le _)
      constructor
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hjlt : j < K - 1 := Finset.mem_range.mp hj
        rw [Finset.mem_Ico]
        constructor
        · have hmem0 : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
          have hle := Finset.single_le_sum (f := fun i : Fin K => (a i).val)
            (fun _ _ => Nat.zero_le _) hmem0
          have := hpos ⟨0, by omega⟩; omega
        · have hcompl : (⟨K - 1, by omega⟩ : Fin K) ∉ Finset.univ.filter (fun i : Fin K => i.val ≤ j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
          have hlt := Finset.sum_lt_sum_of_subset (f := fun i : Fin K => (a i).val)
            (Finset.filter_subset _ Finset.univ)
            (Finset.mem_univ (⟨K - 1, by omega⟩ : Fin K)) hcompl
            (by have := hpos ⟨K - 1, by omega⟩; omega) (fun _ _ _ => Nat.zero_le _)
          omega
      · have hinj : Set.InjOn (fun j : ℕ => ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j), (a i).val)
            (Finset.range (K - 1) : Set ℕ) := by
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁ < K - 1 := Finset.mem_range.mp hj₁
          have h2 : j₂ < K - 1 := Finset.mem_range.mp hj₂
          exact congrArg Fin.val (hstrict.injective (a₁ := ⟨j₁, h1⟩) (a₂ := ⟨j₂, h2⟩) heq)
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨hpos₁, hsum₁⟩ := (Finset.mem_filter.mp ha₁).2
      obtain ⟨hpos₂, hsum₂⟩ := (Finset.mem_filter.mp ha₂).2
      let P₁ : ℕ → ℕ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j), (a₁ i).val
      let P₂ : ℕ → ℕ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j), (a₂ i).val
      have hinc₁ : ∀ j₁ j₂, j₁ < j₂ → j₂ < K - 1 → P₁ j₁ < P₁ j₂ := by
        intro j₁ j₂ hlt h2
        refine Finset.sum_lt_sum_of_subset (fun i hi => by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2.trans hlt.le⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨j₂, by omega⟩, le_rfl⟩)
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hlt)
          (by have := hpos₁ ⟨j₂, by omega⟩; omega) (fun _ _ _ => Nat.zero_le _)
      have hinc₂ : ∀ j₁ j₂, j₁ < j₂ → j₂ < K - 1 → P₂ j₁ < P₂ j₂ := by
        intro j₁ j₂ hlt h2
        refine Finset.sum_lt_sum_of_subset (fun i hi => by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2.trans hlt.le⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨j₂, by omega⟩, le_rfl⟩)
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hlt)
          (by have := hpos₂ ⟨j₂, by omega⟩; omega) (fun _ _ _ => Nat.zero_le _)
      have hP_eq : ∀ j < K - 1, P₁ j = P₂ j := by
        intro j hj
        induction j using Nat.strongRecOn with
        | ind j ihj =>
          have hmem₁ : P₁ j ∈ (Finset.range (K - 1)).image P₂ := by
            rw [← heq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
          obtain ⟨j₂, hj₂, hP2_eq⟩ := Finset.mem_image.mp hmem₁
          have hj₂lt : j₂ < K - 1 := Finset.mem_range.mp hj₂
          by_cases hlt : j₂ < j
          · have h1 := ihj j₂ hlt (by omega)
            have h2 := hinc₁ j₂ j hlt hj
            omega
          · by_cases hgt : j < j₂
            · have hmem₂ : P₂ j ∈ (Finset.range (K - 1)).image P₁ := by
                rw [heq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
              obtain ⟨j₁, hj₁, hP1_eq⟩ := Finset.mem_image.mp hmem₂
              have hj₁lt : j₁ < K - 1 := Finset.mem_range.mp hj₁
              by_cases hj1_lt : j₁ < j
              · have h1 := ihj j₁ hj1_lt hj₁lt
                have h2 := hinc₂ j₁ j hj1_lt hj
                omega
              · have hle : P₁ j ≤ P₁ j₁ := by
                  by_cases he : j = j₁
                  · subst he; exact le_rfl
                  · exact (hinc₁ j j₁ (by omega) hj₁lt).le
                have hlt2 := hinc₂ j j₂ hgt hj₂lt
                omega
            · have : j₂ = j := by omega
              subst this; exact hP2_eq.symm
      have hP_last : ∀ (a : Fin K → Fin (S + 1)), (∑ i : Fin K, (a i).val = S) →
          ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ K - 1), (a i).val = S := by
        intro a ha
        have hfilt : Finset.univ.filter (fun i : Fin K => i.val ≤ K - 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := i.isLt; omega
        rw [hfilt, ha]
      have hP_all : ∀ j < K, P₁ j = P₂ j := by
        intro j hj
        by_cases hlt : j < K - 1
        · exact hP_eq j hlt
        · have : j = K - 1 := by omega
          subst this; dsimp [P₁, P₂]; rw [hP_last a₁ hsum₁, hP_last a₂ hsum₂]
      have hstep : ∀ (a : Fin K → Fin (S + 1)) (j : Fin K),
          (∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j.val), (a i).val) =
          (a j).val + if h : 0 < j.val then
            ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j.val - 1), (a i).val else 0 := by
        intro a j
        have hmem : j ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ j.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        congr 1
        split_ifs with h0
        · congr 1; ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hle⟩; have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega
          · intro hle; exact ⟨fun h => by rw [h] at hle; omega, by omega⟩
        · have hemp : (Finset.univ.filter (fun i : Fin K => i.val ≤ j.val)).erase j = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi; obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hi
            have hle' := (Finset.mem_filter.mp hle).2
            exact hne (Fin.ext (by omega))
          rw [hemp, Finset.sum_empty]
      funext j
      apply Fin.ext
      have h1 := hstep a₁ j
      have h2 := hstep a₂ j
      have hPj := hP_all j.val j.isLt
      dsimp [P₁, P₂] at hPj
      by_cases hj0 : 0 < j.val
      · rw [dite_eq_left hj0] at h1 h2
        have hPm := hP_all (j.val - 1) (by omega)
        dsimp [P₁, P₂] at hPm
        omega
      · rw [dite_eq_right hj0] at h1 h2; omega
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨hsub, hcard⟩ := hT
      let e : Fin (K - 1) ↪o ℕ := T.orderEmbOfFin hcard
      have he_range : ∀ j : Fin (K - 1), 1 ≤ e j ∧ e j < S := fun j =>
        Finset.mem_Ico.mp (hsub (Finset.orderEmbOfFin_mem T hcard j))
      let a : Fin K → Fin (S + 1) := fun i =>
        if h0 : i.val = 0 then
          if hK1 : K = 1 then ⟨S, Nat.lt_succ_self S⟩
          else ⟨e ⟨0, by omega⟩, by
            have hm := (he_range ⟨0, by omega⟩).2; omega⟩
        else if hlast : i.val = K - 1 then
          ⟨S - e ⟨K - 2, by omega⟩, by omega⟩
        else
          ⟨e ⟨i.val, by have := i.isLt; omega⟩ - e ⟨i.val - 1, by have := i.isLt; omega⟩, by
            have hm := (he_range ⟨i.val, by have := i.isLt; omega⟩).2; omega⟩
      have ha_pos : ∀ i : Fin K, 1 ≤ (a i).val := by
        intro i
        have hi_lt : i.val < K := i.isLt
        dsimp only [a]
        split_ifs with h0 hK1 hlast <;> dsimp only
        · omega
        · exact (he_range ⟨0, by omega⟩).1
        · have := (he_range ⟨K - 2, by omega⟩).2; omega
        · have hlt : e ⟨i.val - 1, by omega⟩ < e ⟨i.val, by omega⟩ :=
            e.strictMono (by simp only [Fin.lt_def]; omega)
          omega
      have hpart_sum : ∀ (m : ℕ) (hm : m < K - 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ m), (a i).val = e ⟨m, hm⟩ := by
        intro m hm
        induction m with
        | zero =>
          have hfilt : Finset.univ.filter (fun i : Fin K => i.val ≤ 0) = {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by dsimp only; omega), fun h => by rw [h]⟩
          rw [hfilt, Finset.sum_singleton]
          dsimp only [a]
          rw [dite_eq_left rfl, dite_eq_right (by omega)]
        | succ m ihm =>
          have hmem : (⟨m + 1, by omega⟩ : Fin K) ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ m + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          have herase : (Finset.univ.filter (fun i : Fin K => i.val ≤ m + 1)).erase ⟨m + 1, by omega⟩ =
              Finset.univ.filter (fun i : Fin K => i.val ≤ m) := by
            ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hne, hle⟩; have : i.val ≠ m + 1 := fun h => hne (Fin.ext h); omega
            · intro hle; exact ⟨fun h => by rw [h] at hle; dsimp only at hle; omega, by omega⟩
          rw [herase, ihm (by omega)]
          dsimp only [a]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, by omega⟩ := e.strictMono (by simp only [Fin.lt_def]; omega)
          dsimp only; simp only [Nat.add_sub_cancel]; omega
      have ha_sum : ∑ i : Fin K, (a i).val = S := by
        by_cases hK1 : K = 1
        · have huniv : (Finset.univ : Finset (Fin K)) = {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            have := i.isLt; exact Fin.ext (by omega)
          rw [huniv, Finset.sum_singleton]
          dsimp only [a]; rw [dite_eq_left rfl, dite_eq_left hK1]
        · have hmem : (⟨K - 1, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem]
          have herase : (Finset.univ : Finset (Fin K)).erase ⟨K - 1, by omega⟩ =
              Finset.univ.filter (fun i : Fin K => i.val ≤ K - 2) := by
            ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            constructor
            · intro hne; have : i.val ≠ K - 1 := fun h => hne (Fin.ext h); have := i.isLt; omega
            · intro hle h; rw [h] at hle; dsimp at hle; omega
          rw [herase, hpart_sum (K - 2) (by omega)]
          dsimp only [a]
          rw [dite_eq_right (by omega), dite_eq_left rfl]
          have hlt := (he_range ⟨K - 2, by omega⟩).2
          dsimp only; omega
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos, ha_sum⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [hpart_sum j hj]
        exact Finset.orderEmbOfFin_mem T hcard ⟨j, hj⟩
      · intro hx
        have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j.val, j.isLt, hpart_sum j.val j.isLt⟩
  rw [hbij, Finset.card_powersetCard, Nat.card_Ico]

/-- **Theorem 5 (`theorem_climb_exact_RN_prefix_conditioning`):**
    Exact physical-space Radon–Nikodym prefix conditioning (`Wave 264B` Theorem 1.1):
    for EVERY `K ≥ 2`, `S ≥ K`, `1 ≤ T` with `2 T + 2 ≤ K` (`m_suf = K - 1 - 2 T ≥ 1`),
    EVERY `p ∈ (0, 1)`, and EVERY nonnegative prefix functional `F`, the uniform average of `F(X(a))`
    over `a ∈ Comp(K, S)` equals the exact `p`-tilted conditional expectation and satisfies the exact
    `O(1)` Radon–Nikodym bound (completely eliminating the `√K` saddle-point factor!):
    `|Comp(K, S)|⁻¹ ∑_{a ∈ Comp(K, S)} F(X(a)) ≤ C_RN(K, S, T; p) * ∑_{X} P_p(X) F(X)`. -/
theorem theorem_climb_exact_RN_prefix_conditioning (K S T : ℕ) (hK : 2 ≤ K) (hKS : K ≤ S)
    (hT1 : 1 ≤ T) (hKT : 2 * T + 2 ≤ K) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : Fin (S + 1) × (Fin T → Fin (S + 1)) → ℝ) (hF : ∀ X, 0 ≤ F X) :
    (((climbCompFinset K S).card : ℝ))⁻¹ *
      ∑ a ∈ climbCompFinset K S, F (climbExtractPrefix K S T (by omega) a) =
      ∑ X ∈ climbPrefixFinset K S T,
        climbPrefixProb p X *
          (climbNegBinPMF (K - 1 - 2 * T) (S - (X.1.val + ∑ t : Fin T, (X.2 t).val)) p /
            climbNegBinPMF K S p) * F X ∧
    (((climbCompFinset K S).card : ℝ))⁻¹ *
      ∑ a ∈ climbCompFinset K S, F (climbExtractPrefix K S T (by omega) a) ≤
      climbCRN K S T p * ∑ X ∈ climbPrefixFinset K S T, climbPrefixProb p X * F X := by
  set m_suf : ℕ := K - 1 - 2 * T
  have hm_suf : 1 ≤ m_suf := by omega
  have hp_pos : 0 < p ^ K * (1 - p) ^ (S - K) := mul_pos (pow_pos hp0 K) (pow_pos (by linarith) (S - K))
  have hchoose_pos : 0 < Nat.choose (S - 1) (K - 1) := Nat.choose_pos (by omega)
  have hcard_eq : (climbCompFinset K S).card = Nat.choose (S - 1) (K - 1) :=
    card_climbCompFinset K S (by omega) hKS
  have hden_pos : 0 < climbNegBinPMF K S p := by
    unfold climbNegBinPMF
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hchoose_pos) (pow_pos hp0 K)) (pow_pos (by linarith) (S - K))
  -- Step 1: Every `a ∈ climbCompFinset K S` maps into `climbPrefixFinset K S T`.
  have hmaps : ∀ a ∈ climbCompFinset K S,
      climbExtractPrefix K S T (by omega) a ∈ climbPrefixFinset K S T := by
    intro a ha
    obtain ⟨hpos, hsum⟩ := (Finset.mem_filter.mp ha).2
    have hsum_le : (a ⟨K - 1, by omega⟩).val +
        ∑ t : Fin T, ((a ⟨K - 2 - 2 * t.val, by omega⟩).val +
                      (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val) + m_suf ≤ S := by
      -- Partition `Fin K` into `{K-1}`, the `2T` paired indices, and the remaining `m_suf` indices.
      let S_last : Finset (Fin K) := {⟨K - 1, by omega⟩}
      let S_even : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - 2 * t.val, by omega⟩
      let S_odd : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - (2 * t.val + 1), by omega⟩
      let S_suf : Finset (Fin K) := Finset.univ.filter fun i : Fin K => i.val < m_suf
      have hd_eo : Disjoint S_even S_odd := by
        rw [Finset.disjoint_left]; intro i h1 h2
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp h2
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      have hd_l_eo : Disjoint S_last (S_even ∪ S_odd) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rw [Finset.mem_singleton] at h1; subst h1
        rcases Finset.mem_union.mp h2 with h | h
        · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h; have hv := congrArg Fin.val heq; dsimp at hv; omega
        · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have hd_suf : Disjoint S_suf (S_last ∪ (S_even ∪ S_odd)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hi := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with hl | heo
        · rw [Finset.mem_singleton] at hl; rw [hl] at hi; dsimp at hi; omega
        · rcases Finset.mem_union.mp heo with he | ho
          · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp he; rw [← heq] at hi; dsimp at hi; omega
          · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp ho; rw [← heq] at hi; dsimp at hi; omega
      have hcov : S_suf ∪ (S_last ∪ (S_even ∪ S_odd)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases h1 : i.val < m_suf
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        · right
          by_cases h2 : i.val = K - 1
          · left; exact Finset.mem_singleton.mpr (Fin.ext h2)
          · right
            set d : ℕ := K - 2 - i.val
            by_cases hev : d % 2 = 0
            · left; exact Finset.mem_image.mpr ⟨⟨d / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            · right; exact Finset.mem_image.mpr ⟨⟨d / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      have hsum_even : ∑ i ∈ S_even, (a i).val = ∑ t : Fin T, (a ⟨K - 2 - 2 * t.val, by omega⟩).val := by
        rw [Finset.sum_image]
        intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
      have hsum_odd : ∑ i ∈ S_odd, (a i).val = ∑ t : Fin T, (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val := by
        rw [Finset.sum_image]
        intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
      have hsum_suf : m_suf ≤ ∑ i ∈ S_suf, (a i).val := by
        have hcard_suf : S_suf.card = m_suf := by
          dsimp [S_suf]
          refine (Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_).trans (Finset.card_range m_suf)
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro n hn
            have hn' : n < m_suf := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        calc m_suf = ∑ _i ∈ S_suf, 1 := by simp [hcard_suf]
          _ ≤ ∑ i ∈ S_suf, (a i).val := Finset.sum_le_sum fun i _ => hpos i
      have htot := hsum
      rw [← hcov, Finset.sum_union hd_suf, Finset.sum_union hd_l_eo, Finset.sum_union hd_eo,
          Finset.sum_singleton, hsum_even, hsum_odd, ← Finset.sum_add_distrib] at htot
      omega
    have hpair_le_S : ∀ t : Fin T,
        (a ⟨K - 2 - 2 * t.val, by omega⟩).val + (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val ≤ S := by
      intro t
      have hle := Finset.single_le_sum (f := fun t : Fin T =>
        (a ⟨K - 2 - 2 * t.val, by omega⟩).val + (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact hpos ⟨K - 1, by omega⟩
    · intro t
      dsimp only [climbExtractPrefix]
      rw [Nat.min_eq_right (hpair_le_S t)]
      have h1 := hpos ⟨K - 2 - 2 * t.val, by omega⟩
      have h2 := hpos ⟨K - 2 - (2 * t.val + 1), by omega⟩
      omega
    · dsimp only [climbExtractPrefix]
      have hsum_eq : ∑ t : Fin T, min S ((a ⟨K - 2 - 2 * t.val, by omega⟩).val +
            (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val) =
          ∑ t : Fin T, ((a ⟨K - 2 - 2 * t.val, by omega⟩).val +
            (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val) :=
        Finset.sum_congr rfl fun t _ => Nat.min_eq_right (hpair_le_S t)
      rw [hsum_eq]; exact hsum_le
  -- Step 2: Exact fiber cardinality over each `X ∈ climbPrefixFinset K S T`!
  have hfiber : ∀ X ∈ climbPrefixFinset K S T,
      ((climbCompFinset K S).filter fun a => climbExtractPrefix K S T (by omega) a = X).card =
        (∏ t : Fin T, ((X.2 t).val - 1)) *
          Nat.choose (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - 1) (m_suf - 1) := by
    intro X hX
    obtain ⟨hX1, hX2, hXsum⟩ := (Finset.mem_filter.mp hX).2
    set s_rem : ℕ := S - (X.1.val + ∑ t : Fin T, (X.2 t).val)
    have hs_rem : m_suf ≤ s_rem := by omega
    -- Biject the fiber with `(∏ t : Fin T, Ico 1 (X.2 t).val) × climbCompFinset m_suf s_rem`!
    let U : Finset (Fin T → ℕ) := Fintype.piFinset fun t : Fin T => Finset.Ico 1 (X.2 t).val
    have hUcard : U.card = ∏ t : Fin T, ((X.2 t).val - 1) := by
      dsimp [U]; rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun t _ => by rw [Nat.card_Ico]
    have hbij : ((climbCompFinset K S).filter fun a => climbExtractPrefix K S T (by omega) a = X).card =
        (U ×ˢ climbCompFinset m_suf s_rem).card := by
      refine Finset.card_bij
        (fun a _ =>
          ((fun t : Fin T => (a ⟨K - 2 - 2 * t.val, by omega⟩).val),
           (fun i : Fin m_suf => ⟨min s_rem (a ⟨i.val, by omega⟩).val, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩)))
        ?_ ?_ ?_
      · intro a ha
        obtain ⟨haC, haX⟩ := Finset.mem_filter.mp ha
        obtain ⟨hpos, hsum⟩ := (Finset.mem_filter.mp haC).2
        have hX1_eq : (a ⟨K - 1, by omega⟩).val = X.1.val :=
          congrArg (fun p => p.1.val) haX
        have hX2_eq : ∀ t : Fin T,
            (a ⟨K - 2 - 2 * t.val, by omega⟩).val + (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val =
            (X.2 t).val := by
          intro t
          have hpair_min : min S ((a ⟨K - 2 - 2 * t.val, by omega⟩).val +
              (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val) = (X.2 t).val :=
            congrArg (fun p => (p.2 t).val) haX
          have hleS : (a ⟨K - 2 - 2 * t.val, by omega⟩).val +
              (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val ≤ S := by
            have h1 : (⟨K - 2 - 2 * t.val, by omega⟩ : Fin K) ≠ ⟨K - 2 - (2 * t.val + 1), by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hsub : ({⟨K - 2 - 2 * t.val, by omega⟩, ⟨K - 2 - (2 * t.val + 1), by omega⟩} : Finset (Fin K)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin K => (a i).val)
              hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair h1, hsum] at hle; exact hle
          rw [Nat.min_eq_right hleS] at hpair_min; exact hpair_min
        -- Suffix sum equals `s_rem`.
        have hsuf_sum : ∑ i : Fin m_suf, (a ⟨i.val, by omega⟩).val = s_rem := by
          let S_last : Finset (Fin K) := {⟨K - 1, by omega⟩}
          let S_even : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - 2 * t.val, by omega⟩
          let S_odd : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - (2 * t.val + 1), by omega⟩
          let S_suf : Finset (Fin K) := Finset.univ.filter fun i : Fin K => i.val < m_suf
          have hd_eo : Disjoint S_even S_odd := by
            rw [Finset.disjoint_left]; intro i h1 h2
            obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp h2
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          have hd_l_eo : Disjoint S_last (S_even ∪ S_odd) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_singleton] at h1; subst h1
            rcases Finset.mem_union.mp h2 with h | h
            · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h; have hv := congrArg Fin.val heq; dsimp at hv; omega
            · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h; have hv := congrArg Fin.val heq; dsimp at hv; omega
          have hd_suf : Disjoint S_suf (S_last ∪ (S_even ∪ S_odd)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have hi := (Finset.mem_filter.mp h1).2
            rcases Finset.mem_union.mp h2 with hl | heo
            · rw [Finset.mem_singleton] at hl; rw [hl] at hi; dsimp at hi; omega
            · rcases Finset.mem_union.mp heo with he | ho
              · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp he; rw [← heq] at hi; dsimp at hi; omega
              · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp ho; rw [← heq] at hi; dsimp at hi; omega
          have hcov : S_suf ∪ (S_last ∪ (S_even ∪ S_odd)) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            by_cases h1 : i.val < m_suf
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · right
              by_cases h2 : i.val = K - 1
              · left; exact Finset.mem_singleton.mpr (Fin.ext h2)
              · right
                set d : ℕ := K - 2 - i.val
                by_cases hev : d % 2 = 0
                · left; exact Finset.mem_image.mpr ⟨⟨d / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
                · right; exact Finset.mem_image.mpr ⟨⟨d / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          have hsum_even : ∑ i ∈ S_even, (a i).val = ∑ t : Fin T, (a ⟨K - 2 - 2 * t.val, by omega⟩).val := by
            rw [Finset.sum_image]
            intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
          have hsum_odd : ∑ i ∈ S_odd, (a i).val = ∑ t : Fin T, (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val := by
            rw [Finset.sum_image]
            intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
          have hsum_suf_eq : ∑ i ∈ S_suf, (a i).val = ∑ i : Fin m_suf, (a ⟨i.val, by omega⟩).val := by
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin m_suf => x.val) h)
            · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
            · intro _ _; rfl
          have htot := hsum
          rw [← hcov, Finset.sum_union hd_suf, Finset.sum_union hd_l_eo, Finset.sum_union hd_eo,
              Finset.sum_singleton, hsum_even, hsum_odd, ← Finset.sum_add_distrib, hsum_suf_eq,
              hX1_eq, Finset.sum_congr rfl fun t _ => hX2_eq t] at htot
          omega
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · dsimp [U]; rw [Fintype.mem_piFinset]
          intro t; rw [Finset.mem_Ico]
          have h1 := hpos ⟨K - 2 - 2 * t.val, by omega⟩
          have h2 := hpos ⟨K - 2 - (2 * t.val + 1), by omega⟩
          have hsumt := hX2_eq t
          omega
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro i
            have hle : (a ⟨i.val, by omega⟩).val ≤ s_rem := by
              rw [← hsuf_sum]
              exact Finset.single_le_sum (f := fun j : Fin m_suf => (a ⟨j.val, by omega⟩).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            dsimp only; rw [Nat.min_eq_right hle]; exact hpos _
          · have hpt : ∀ i : Fin m_suf, min s_rem (a ⟨i.val, by omega⟩).val = (a ⟨i.val, by omega⟩).val := by
              intro i; apply Nat.min_eq_right; rw [← hsuf_sum]
              exact Finset.single_le_sum (f := fun j : Fin m_suf => (a ⟨j.val, by omega⟩).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simp_rw [hpt]; exact hsuf_sum
      · intro a₁ ha₁ a₂ ha₂ heq
        obtain ⟨ha₁C, ha₁X⟩ := Finset.mem_filter.mp ha₁
        obtain ⟨ha₂C, ha₂X⟩ := Finset.mem_filter.mp ha₂
        obtain ⟨hpos₁, hsum₁⟩ := (Finset.mem_filter.mp ha₁C).2
        obtain ⟨hpos₂, hsum₂⟩ := (Finset.mem_filter.mp ha₂C).2
        have hu_eq : ∀ t : Fin T, (a₁ ⟨K - 2 - 2 * t.val, by omega⟩).val =
            (a₂ ⟨K - 2 - 2 * t.val, by omega⟩).val := fun t => congrFun (congrArg Prod.fst heq) t
        have hy_eq : ∀ i : Fin m_suf, min s_rem (a₁ ⟨i.val, by omega⟩).val =
            min s_rem (a₂ ⟨i.val, by omega⟩).val := fun i => congrArg Fin.val (congrFun (congrArg Prod.snd heq) i)
        have hX1_1 : (a₁ ⟨K - 1, by omega⟩).val = X.1.val := congrArg (fun p => p.1.val) ha₁X
        have hX1_2 : (a₂ ⟨K - 1, by omega⟩).val = X.1.val := congrArg (fun p => p.1.val) ha₂X
        have hX2_eq : ∀ a ∈ climbCompFinset K S, climbExtractPrefix K S T (by omega) a = X →
            ∀ t : Fin T, (a ⟨K - 2 - 2 * t.val, by omega⟩).val + (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val = (X.2 t).val := by
          intro a haC haX t
          have hsum := (Finset.mem_filter.mp haC).2.2
          have hpair_min : min S ((a ⟨K - 2 - 2 * t.val, by omega⟩).val +
              (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val) = (X.2 t).val :=
            congrArg (fun p => (p.2 t).val) haX
          have hleS : (a ⟨K - 2 - 2 * t.val, by omega⟩).val +
              (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val ≤ S := by
            have h1 : (⟨K - 2 - 2 * t.val, by omega⟩ : Fin K) ≠ ⟨K - 2 - (2 * t.val + 1), by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin K => (a i).val)
              (Finset.subset_univ ({⟨K - 2 - 2 * t.val, by omega⟩, ⟨K - 2 - (2 * t.val + 1), by omega⟩} : Finset (Fin K)))
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair h1, hsum] at hle; exact hle
          rw [Nat.min_eq_right hleS] at hpair_min; exact hpair_min
        have hle_srem : ∀ a ∈ climbCompFinset K S, climbExtractPrefix K S T (by omega) a = X →
            ∀ i : Fin m_suf, (a ⟨i.val, by omega⟩).val ≤ s_rem := by
          intro a haC haX i
          obtain ⟨_, hsum⟩ := (Finset.mem_filter.mp haC).2
          have hX1a : (a ⟨K - 1, by omega⟩).val = X.1.val := congrArg (fun p => p.1.val) haX
          have hX2a := hX2_eq a haC haX
          let S_rest : Finset (Fin K) := Finset.univ.filter fun j : Fin K => m_suf ≤ j.val
          have hrest_sum : ∑ j ∈ S_rest, (a j).val = X.1.val + ∑ t : Fin T, (X.2 t).val := by
            let S_last : Finset (Fin K) := {⟨K - 1, by omega⟩}
            let S_even : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - 2 * t.val, by omega⟩
            let S_odd : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - (2 * t.val + 1), by omega⟩
            have hEq : S_rest = S_last ∪ (S_even ∪ S_odd) := by
              ext j; simp only [S_rest, S_last, S_even, S_odd, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
              constructor
              · intro hj
                by_cases h1 : j.val = K - 1
                · left; exact Fin.ext h1
                · right; set d : ℕ := K - 2 - j.val
                  by_cases hev : d % 2 = 0
                  · left; exact ⟨⟨d / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
                  · right; exact ⟨⟨d / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
              · rintro (rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩) <;> (dsimp; omega)
            have hd_eo : Disjoint S_even S_odd := by
              rw [Finset.disjoint_left]; intro j h1 h2
              obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨t₂, _, h⟩ := Finset.mem_image.mp h2
              have := congrArg Fin.val h; dsimp at this; omega
            have hd_l : Disjoint S_last (S_even ∪ S_odd) := by
              rw [Finset.disjoint_left]; intro j h1 h2
              rw [Finset.mem_singleton] at h1; subst h1
              rcases Finset.mem_union.mp h2 with h | h
              · obtain ⟨t, _, h'⟩ := Finset.mem_image.mp h; have := congrArg Fin.val h'; dsimp at this; omega
              · obtain ⟨t, _, h'⟩ := Finset.mem_image.mp h; have := congrArg Fin.val h'; dsimp at this; omega
            have hse : ∑ j ∈ S_even, (a j).val = ∑ t : Fin T, (a ⟨K - 2 - 2 * t.val, by omega⟩).val := by
              rw [Finset.sum_image]; intro t₁ _ t₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            have hso : ∑ j ∈ S_odd, (a j).val = ∑ t : Fin T, (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val := by
              rw [Finset.sum_image]; intro t₁ _ t₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            rw [hEq, Finset.sum_union hd_l, Finset.sum_union hd_eo, Finset.sum_singleton,
                hse, hso, ← Finset.sum_add_distrib, hX1a]
            congr 1; exact Finset.sum_congr rfl fun t _ => hX2a t
          have hni : (⟨i.val, by omega⟩ : Fin K) ∉ S_rest := by
            simp only [S_rest, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact i.isLt
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin K => (a j).val)
            (Finset.subset_univ (insert (⟨i.val, by omega⟩ : Fin K) S_rest))
            (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_insert hni, hrest_sum, hsum] at hle; omega
        funext j; apply Fin.ext
        by_cases hj1 : j.val < m_suf
        · have hy := hy_eq ⟨j.val, hj1⟩
          rw [Nat.min_eq_right (hle_srem a₁ ha₁C ha₁X ⟨j.val, hj1⟩),
              Nat.min_eq_right (hle_srem a₂ ha₂C ha₂X ⟨j.val, hj1⟩)] at hy
          exact hy
        · by_cases hj2 : j.val = K - 1
          · have hjeq : j = ⟨K - 1, by omega⟩ := Fin.ext hj2
            rw [hjeq, hX1_1, hX1_2]
          · set d : ℕ := K - 2 - j.val
            by_cases hev : d % 2 = 0
            · have hjeq : j = ⟨K - 2 - 2 * (d / 2), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hjeq]; exact hu_eq ⟨d / 2, by omega⟩
            · have hjeq : j = ⟨K - 2 - (2 * (d / 2) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hjeq]
              have hu := hu_eq ⟨d / 2, by omega⟩
              have hp1 := hX2_eq a₁ ha₁C ha₁X ⟨d / 2, by omega⟩
              have hp2 := hX2_eq a₂ ha₂C ha₂X ⟨d / 2, by omega⟩
              dsimp only at hu hp1 hp2
              omega
      · rintro ⟨u, y⟩ huy
        obtain ⟨hu, hy⟩ := Finset.mem_product.mp huy
        dsimp [U] at hu; rw [Fintype.mem_piFinset] at hu
        obtain ⟨hy_pos, hy_sum⟩ := (Finset.mem_filter.mp hy).2
        let a : Fin K → Fin (S + 1) := fun j =>
          if h1 : j.val < m_suf then
            ⟨(y ⟨j.val, h1⟩).val, by have := (y ⟨j.val, h1⟩).isLt; omega⟩
          else if h2 : j.val = K - 1 then
            X.1
          else
            let d : ℕ := K - 2 - j.val
            if d % 2 = 0 then
              ⟨u ⟨d / 2, by omega⟩, by
                have hm := Finset.mem_Ico.mp (hu ⟨d / 2, by omega⟩)
                have hXlt := (X.2 ⟨d / 2, by omega⟩).isLt; omega⟩
            else
              ⟨(X.2 ⟨d / 2, by omega⟩).val - u ⟨d / 2, by omega⟩, by
                have hXlt := (X.2 ⟨d / 2, by omega⟩).isLt; omega⟩
        have ha_pos : ∀ j : Fin K, 1 ≤ (a j).val := by
          intro j; have hjlt := j.isLt; dsimp only [a]
          split_ifs with h1 h2 hev
          · exact hy_pos ⟨j.val, h1⟩
          · exact hX1
          · exact (Finset.mem_Ico.mp (hu _)).1
          · have := (Finset.mem_Ico.mp (hu ⟨(K - 2 - j.val) / 2, by omega⟩)).2; dsimp only; omega
        have ha_even : ∀ t : Fin T, (a ⟨K - 2 - 2 * t.val, by omega⟩).val = u t := by
          intro t; dsimp only [a]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
          have ht : (⟨(K - 2 - (K - 2 - 2 * t.val)) / 2, by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
          have hu_eq : u ⟨(K - 2 - (K - 2 - 2 * t.val)) / 2, by omega⟩ = u t := congrArg u ht
          dsimp only; exact hu_eq
        have ha_odd : ∀ t : Fin T, (a ⟨K - 2 - (2 * t.val + 1), by omega⟩).val = (X.2 t).val - u t := by
          intro t; dsimp only [a]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]
          have ht : (⟨(K - 2 - (K - 2 - (2 * t.val + 1))) / 2, by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
          have hX_eq : (X.2 ⟨(K - 2 - (K - 2 - (2 * t.val + 1))) / 2, by omega⟩).val = (X.2 t).val :=
            congrArg (fun x : Fin T => (X.2 x).val) ht
          have hu_eq : u ⟨(K - 2 - (K - 2 - (2 * t.val + 1))) / 2, by omega⟩ = u t :=
            congrArg u ht
          dsimp only; rw [hX_eq, hu_eq]
        have ha_sum : ∑ j : Fin K, (a j).val = S := by
          let S_last : Finset (Fin K) := {⟨K - 1, by omega⟩}
          let S_even : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - 2 * t.val, by omega⟩
          let S_odd : Finset (Fin K) := Finset.univ.image fun t : Fin T => ⟨K - 2 - (2 * t.val + 1), by omega⟩
          let S_suf : Finset (Fin K) := Finset.univ.filter fun i : Fin K => i.val < m_suf
          have hd_eo : Disjoint S_even S_odd := by
            rw [Finset.disjoint_left]; intro i h1 h2
            obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨t₂, _, h⟩ := Finset.mem_image.mp h2; have := congrArg Fin.val h; dsimp at this; omega
          have hd_l_eo : Disjoint S_last (S_even ∪ S_odd) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_singleton] at h1; subst h1
            rcases Finset.mem_union.mp h2 with h | h
            · obtain ⟨t, _, h'⟩ := Finset.mem_image.mp h; have := congrArg Fin.val h'; dsimp at this; omega
            · obtain ⟨t, _, h'⟩ := Finset.mem_image.mp h; have := congrArg Fin.val h'; dsimp at this; omega
          have hd_suf : Disjoint S_suf (S_last ∪ (S_even ∪ S_odd)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have hi := (Finset.mem_filter.mp h1).2
            rcases Finset.mem_union.mp h2 with hl | heo
            · rw [Finset.mem_singleton] at hl; rw [hl] at hi; dsimp at hi; omega
            · rcases Finset.mem_union.mp heo with he | ho
              · obtain ⟨t, _, h'⟩ := Finset.mem_image.mp he; rw [← h'] at hi; dsimp at hi; omega
              · obtain ⟨t, _, h'⟩ := Finset.mem_image.mp ho; rw [← h'] at hi; dsimp at hi; omega
          have hcov : S_suf ∪ (S_last ∪ (S_even ∪ S_odd)) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            by_cases h1 : i.val < m_suf
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · right
              by_cases h2 : i.val = K - 1
              · left; exact Finset.mem_singleton.mpr (Fin.ext h2)
              · right; set d : ℕ := K - 2 - i.val
                by_cases hev : d % 2 = 0
                · left; exact Finset.mem_image.mpr ⟨⟨d / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
                · right; exact Finset.mem_image.mpr ⟨⟨d / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          have hse : ∑ j ∈ S_even, (a j).val = ∑ t : Fin T, u t := by
            rw [Finset.sum_image (fun t₁ _ t₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
            exact Finset.sum_congr rfl fun t _ => ha_even t
          have hso : ∑ j ∈ S_odd, (a j).val = ∑ t : Fin T, ((X.2 t).val - u t) := by
            rw [Finset.sum_image (fun t₁ _ t₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
            exact Finset.sum_congr rfl fun t _ => ha_odd t
          have hssuf : ∑ j ∈ S_suf, (a j).val = s_rem := by
            rw [← hy_sum]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin m_suf => x.val) h)
            · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
            · intro i hi; dsimp only [a]; rw [dite_eq_left (Finset.mem_filter.mp hi).2]
          have hlast : (a ⟨K - 1, by omega⟩).val = X.1.val := by
            dsimp only [a]; rw [dite_eq_right (by omega), dite_eq_left rfl]
          have hpair_sum : ∑ t : Fin T, (u t + ((X.2 t).val - u t)) = ∑ t : Fin T, (X.2 t).val := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hlt := (Finset.mem_Ico.mp (hu t)).2; omega
          rw [← hcov, Finset.sum_union hd_suf, Finset.sum_union hd_l_eo, Finset.sum_union hd_eo,
              Finset.sum_singleton, hse, hso, ← Finset.sum_add_distrib, hpair_sum, hssuf, hlast]
          omega
        have ha_ext : climbExtractPrefix K S T (by omega) a = X := by
          refine Prod.ext ?_ ?_
          · dsimp only [climbExtractPrefix, a]; rw [dite_eq_right (by omega), dite_eq_left rfl]
          · funext t; apply Fin.ext
            dsimp only [climbExtractPrefix]
            rw [ha_even t, ha_odd t]
            have hlt := (Finset.mem_Ico.mp (hu t)).2
            have hleS : (X.2 t).val ≤ S := Nat.le_of_lt_succ (X.2 t).isLt
            rw [show u t + ((X.2 t).val - u t) = (X.2 t).val by omega, Nat.min_eq_right hleS]
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos, ha_sum⟩, ha_ext⟩, ?_⟩
        refine Prod.ext (funext ha_even) (funext fun i => Fin.ext ?_)
        dsimp only [a]; rw [dite_eq_left i.isLt]
        exact Nat.min_eq_right (Nat.le_of_lt_succ (y i).isLt)
    rw [hbij, Finset.card_product, hUcard, card_climbCompFinset m_suf s_rem hm_suf hs_rem]
  -- Step 3: Exact algebraic cancellation of `p^K (1 - p)^{S - K}`!
  have hweight_eq : ∀ X ∈ climbPrefixFinset K S T,
      (((climbCompFinset K S).card : ℝ))⁻¹ *
        (((climbCompFinset K S).filter fun a => climbExtractPrefix K S T (by omega) a = X).card : ℝ) =
      climbPrefixProb p X *
        (climbNegBinPMF m_suf (S - (X.1.val + ∑ t : Fin T, (X.2 t).val)) p / climbNegBinPMF K S p) := by
    intro X hX
    obtain ⟨hX1, hX2, hXsum⟩ := (Finset.mem_filter.mp hX).2
    rw [hfiber X hX, hcard_eq]
    unfold climbPrefixProb climbNegBinPMF
    have hprod_split : ∏ t : Fin T, (((X.2 t).val - 1 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ ((X.2 t).val - 2) =
        ((∏ t : Fin T, ((X.2 t).val - 1) : ℕ) : ℝ) * p ^ (2 * T) *
          (1 - p) ^ (∑ t : Fin T, ((X.2 t).val - 2)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul, mul_comm 2 T, ← Finset.prod_pow_eq_pow_sum]
      push_cast; ring
    rw [hprod_split]
    have h1p_exp : (X.1.val - 1) + (∑ t : Fin T, ((X.2 t).val - 2)) +
        (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - m_suf) = S - K := by
      have hsum2 : (∑ t : Fin T, ((X.2 t).val - 2)) + 2 * T = ∑ t : Fin T, (X.2 t).val := by
        have : 2 * T = ∑ _t : Fin T, 2 := by simp [mul_comm]
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (hX2 t)
      omega
    have hp_exp : 1 + 2 * T + m_suf = K := by omega
    have hnum_pow : p * (1 - p) ^ (X.1.val - 1) * p ^ (2 * T) *
        (1 - p) ^ (∑ t : Fin T, ((X.2 t).val - 2)) * p ^ m_suf *
        (1 - p) ^ (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - m_suf) =
        p ^ K * (1 - p) ^ (S - K) := by
      calc _ = (p ^ 1 * p ^ (2 * T) * p ^ m_suf) *
              ((1 - p) ^ (X.1.val - 1) * (1 - p) ^ (∑ t : Fin T, ((X.2 t).val - 2)) *
                (1 - p) ^ (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - m_suf)) := by ring
        _ = p ^ (1 + 2 * T + m_suf) *
              (1 - p) ^ ((X.1.val - 1) + (∑ t : Fin T, ((X.2 t).val - 2)) +
                (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - m_suf)) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        _ = p ^ K * (1 - p) ^ (S - K) := by rw [hp_exp, h1p_exp]
    have hch_ne : (Nat.choose (S - 1) (K - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
    have hp_ne : p ^ K * (1 - p) ^ (S - K) ≠ 0 := hp_pos.ne'
    push_cast
    calc ((Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ *
            ((∏ t : Fin T, (((X.2 t).val - 1 : ℕ) : ℝ)) *
              (Nat.choose (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - 1) (m_suf - 1) : ℝ))
        = ((∏ t : Fin T, (((X.2 t).val - 1 : ℕ) : ℝ)) *
            (Nat.choose (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - 1) (m_suf - 1) : ℝ) *
            (p ^ K * (1 - p) ^ (S - K))) /
          ((Nat.choose (S - 1) (K - 1) : ℝ) * (p ^ K * (1 - p) ^ (S - K))) := by
            field_simp [hch_ne, hp_ne]
      _ = _ := by
            field_simp [hch_ne, hp_ne]
            calc ((∏ x : Fin T, (((X.2 x).val - 1 : ℕ) : ℝ)) *
                    (Nat.choose (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - 1) (m_suf - 1) : ℝ) *
                    p ^ K * (1 - p) ^ (S - K))
                = ((∏ x : Fin T, (((X.2 x).val - 1 : ℕ) : ℝ)) *
                    (Nat.choose (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - 1) (m_suf - 1) : ℝ)) *
                    (p ^ K * (1 - p) ^ (S - K)) := by ring
              _ = ((∏ x : Fin T, (((X.2 x).val - 1 : ℕ) : ℝ)) *
                    (Nat.choose (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - 1) (m_suf - 1) : ℝ)) *
                    (p * (1 - p) ^ (X.1.val - 1) * p ^ (2 * T) *
                      (1 - p) ^ (∑ t : Fin T, ((X.2 t).val - 2)) * p ^ m_suf *
                      (1 - p) ^ (S - (X.1.val + ∑ t : Fin T, (X.2 t).val) - m_suf)) := by rw [← hnum_pow]
              _ = _ := by ring
  -- Step 4: Group the finite sum by `climbExtractPrefix`.
  have hgroup : (((climbCompFinset K S).card : ℝ))⁻¹ *
      ∑ a ∈ climbCompFinset K S, F (climbExtractPrefix K S T (by omega) a) =
      ∑ X ∈ climbPrefixFinset K S T,
        climbPrefixProb p X *
          (climbNegBinPMF m_suf (S - (X.1.val + ∑ t : Fin T, (X.2 t).val)) p / climbNegBinPMF K S p) * F X := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hconst : ∑ a ∈ (climbCompFinset K S).filter (fun a => climbExtractPrefix K S T (by omega) a = X),
        F (climbExtractPrefix K S T (by omega) a) =
        (((climbCompFinset K S).filter fun a => climbExtractPrefix K S T (by omega) a = X).card : ℝ) * F X := by
      have hpt : ∀ a ∈ (climbCompFinset K S).filter (fun a => climbExtractPrefix K S T (by omega) a = X),
          F (climbExtractPrefix K S T (by omega) a) = F X := fun a ha => by
        rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← mul_assoc, hweight_eq X hX]
  refine ⟨hgroup, ?_⟩
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun X hX => ?_
  obtain ⟨_, _, hXsum⟩ := (Finset.mem_filter.mp hX).2
  have hprob_nn : 0 ≤ climbPrefixProb p X := by
    unfold climbPrefixProb
    refine mul_nonneg (mul_nonneg hp0.le (pow_nonneg (by linarith) _)) ?_
    exact Finset.prod_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le 2)) (pow_nonneg (by linarith) _)
  have hmem_s : S - (X.1.val + ∑ t : Fin T, (X.2 t).val) ∈ Finset.Icc m_suf (max S m_suf) :=
    Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans (le_max_left _ _)⟩
  have hle_sup : climbNegBinPMF m_suf (S - (X.1.val + ∑ t : Fin T, (X.2 t).val)) p / climbNegBinPMF K S p ≤
      climbCRN K S T p := by
    unfold climbCRN
    exact div_le_div_of_nonneg_right (Finset.le_sup' (fun s => climbNegBinPMF m_suf s p) hmem_s) hden_pos.le
  calc climbPrefixProb p X *
          (climbNegBinPMF m_suf (S - (X.1.val + ∑ t : Fin T, (X.2 t).val)) p / climbNegBinPMF K S p) * F X
      ≤ climbPrefixProb p X * climbCRN K S T p * F X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_sup hprob_nn) (hF X)
    _ = climbCRN K S T p * (climbPrefixProb p X * F X) := by ring

/-- **Theorem 6 (`theorem_climb_q3_unique_max_at_two_thirds`):**
    Exact algebraic maximum of `q_3(p) = 2 p² (1 - p)` on `[0, 1]` (`Wave 264B` Section 1.2):
    `q_3(p) ≤ 8 / 27` for all `p ∈ [0, 1]` with equality iff `p = 2 / 3`, yielding the strictly
    faster climb contraction factor `1 - q_3(2/3) / 4 = 25 / 27 < 15 / 16 = 1 - q_3(1/2) / 4`. -/
theorem theorem_climb_q3_unique_max_at_two_thirds :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → 2 * p ^ 2 * (1 - p) ≤ 8 / 27) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (2 * p ^ 2 * (1 - p) = 8 / 27 ↔ p = 2 / 3)) ∧
    (1 - (2 * (2 / 3 : ℝ) ^ 2 * (1 - 2 / 3)) / 4 = 25 / 27) ∧
    (1 - (2 * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2)) / 4 = 15 / 16) ∧
    ((25 / 27 : ℝ) < 15 / 16) := by
  have hfac : ∀ p : ℝ, 8 / 27 - 2 * p ^ 2 * (1 - p) = (2 / 27 : ℝ) * (3 * p - 2) ^ 2 * (3 * p + 1) :=
    fun p => by ring
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro p hp0 _
    have hnn : 0 ≤ (2 / 27 : ℝ) * (3 * p - 2) ^ 2 * (3 * p + 1) := by positivity
    linarith [hfac p]
  · intro p hp0 _
    constructor
    · intro heq
      have h0 : (2 / 27 : ℝ) * (3 * p - 2) ^ 2 * (3 * p + 1) = 0 := by linarith [hfac p]
      have hpos : 0 < (2 / 27 : ℝ) * (3 * p + 1) := by linarith
      have hsq0 : (3 * p - 2) ^ 2 = 0 := by nlinarith
      have : 3 * p - 2 = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · intro hp; rw [hp]; norm_num

/-- **Theorem 7 (`theorem_climb_biased_zero_collision_valuation`):**
    Exact `2`-adic zero-collision valuation lemma (`Wave 264B` Section 1.2 & Section 4):
    for strictly increasing exponents `E : Fin N → ℕ` with gaps `E t + 2 ≤ E (t + 1)`
    and upper cap `E t ≤ E_max`, any nonzero sign vector `ε : Fin N → ℤ` in `{-1, 0, 1}`
    with largest active index `t*`, and any odd integer `ℓ₀`:
    `A(ε) * ℓ₀ := (∑_t ε_t · 3^{2t} · 2^{E_max - E_t}) * ℓ₀` is nonzero with exact `2`-adic
    valuation `E_max - E t*` (`2^{E_max - E t*} ∣ A(ε) ℓ₀`, `¬ (2^{E_max - E t* + 1} ∣ A(ε) ℓ₀)`,
    and `padicValInt 2 (A(ε) ℓ₀) = E_max - E t*`). -/
theorem theorem_climb_biased_zero_collision_valuation {N : ℕ} (E : Fin N → ℕ) (E_max : ℕ)
    (hgap : ∀ i j : Fin N, i < j → E i + 2 ≤ E j)
    (hcap : ∀ i : Fin N, E i ≤ E_max)
    (ε : Fin N → ℤ) (hε : ∀ i : Fin N, ε i = -1 ∨ ε i = 0 ∨ ε i = 1)
    (tstar : Fin N) (htstar_ne : ε tstar ≠ 0) (htstar_max : ∀ j : Fin N, tstar < j → ε j = 0)
    (ℓ₀ : ℤ) (hℓ₀ : ℓ₀ % 2 = 1) :
    let A : ℤ := ∑ t : Fin N, ε t * (3 : ℤ) ^ (2 * t.val) * (2 : ℤ) ^ (E_max - E t)
    A * ℓ₀ ≠ 0 ∧
    ((2 : ℤ) ^ (E_max - E tstar) ∣ A * ℓ₀) ∧
    ¬ ((2 : ℤ) ^ (E_max - E tstar + 1) ∣ A * ℓ₀) ∧
    padicValInt 2 (A * ℓ₀) = E_max - E tstar := by
  intro A
  set v : ℕ := E_max - E tstar
  -- Factor `A = 2^v * B` where `B` is odd!
  let B : ℤ := ε tstar * (3 : ℤ) ^ (2 * tstar.val) +
      ∑ t ∈ Finset.univ.erase tstar,
        if t < tstar then ε t * (3 : ℤ) ^ (2 * t.val) * (2 : ℤ) ^ (E tstar - E t) else 0
  have hA_eq : A = (2 : ℤ) ^ v * B := by
    dsimp only [A, B]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tstar), mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ tstar := (Finset.mem_erase.mp ht).1
      by_cases hlt : t < tstar
      · rw [ite_eq_left hlt]
        have hEt : E t + 2 ≤ E tstar := hgap t tstar hlt
        have hcap_star := hcap tstar
        have hexp : E_max - E t = v + (E tstar - E t) := by dsimp [v]; omega
        rw [hexp, pow_add]; ring
      · rw [ite_eq_right hlt, mul_zero]
        have hgt : tstar < t := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        rw [htstar_max t hgt, zero_mul, zero_mul]
  have hB_odd : B % 2 = 1 := by
    have hrest_even : (2 : ℤ) ∣ ∑ t ∈ Finset.univ.erase tstar,
        if t < tstar then ε t * (3 : ℤ) ^ (2 * t.val) * (2 : ℤ) ^ (E tstar - E t) else 0 := by
      refine Finset.dvd_sum fun t _ => ?_
      split_ifs with hlt
      · have hEt : E t + 2 ≤ E tstar := hgap t tstar hlt
        exact dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (by omega)) _
      · exact dvd_zero 2
    obtain ⟨k, hk⟩ := hrest_even
    have hε_odd : ε tstar % 2 = 1 := by
      rcases hε tstar with h | h | h
      · rw [h]; norm_num
      · exact absurd h htstar_ne
      · rw [h]; norm_num
    have h3_odd : ((3 : ℤ) ^ (2 * tstar.val)) % 2 = 1 := by
      exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
    dsimp only [B]
    rw [hk, Int.add_emod, Int.mul_emod, hε_odd, h3_odd]; omega
  have hBl_odd : (B * ℓ₀) % 2 = 1 := by
    rw [Int.mul_emod, hB_odd, hℓ₀]; norm_num
  have hBl_ne : B * ℓ₀ ≠ 0 := by intro h0; rw [h0] at hBl_odd; omega
  have hprod : A * ℓ₀ = (2 : ℤ) ^ v * (B * ℓ₀) := by rw [hA_eq]; ring
  have hne0 : A * ℓ₀ ≠ 0 := by rw [hprod]; exact mul_ne_zero (pow_ne_zero v (by norm_num)) hBl_ne
  have hdvd : (2 : ℤ) ^ v ∣ A * ℓ₀ := ⟨B * ℓ₀, hprod⟩
  have hndvd : ¬ ((2 : ℤ) ^ (v + 1) ∣ A * ℓ₀) := by
    intro ⟨q, hq⟩
    rw [hprod, pow_succ] at hq
    have h2ne : (2 : ℤ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
    have hBeven : B * ℓ₀ = 2 * q := mul_left_cancel₀ h2ne (by linarith)
    omega
  have hpadic : padicValInt 2 (A * ℓ₀) = v := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    unfold padicValInt
    have hnat_eq : (A * ℓ₀).natAbs = 2 ^ v * (B * ℓ₀).natAbs := by
      rw [hprod, Int.natAbs_mul, Int.natAbs_pow]; norm_num
    have hBl_abs_odd : ¬ (2 ∣ (B * ℓ₀).natAbs) := by
      intro hd
      have hdZ : (2 : ℤ) ∣ B * ℓ₀ := Int.natCast_dvd.mpr hd
      obtain ⟨q, hq⟩ := hdZ; omega
    have hBl_abs_ne : (B * ℓ₀).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hBl_ne
    rw [hnat_eq, Nat.multiplicity_mul (pow_ne_zero v (by decide)) hBl_abs_ne,
        Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hBl_abs_odd, add_zero]
  exact ⟨hne0, hdvd, hndvd, hpadic⟩

/-- **Theorem 8 (`theorem_climb_bezout_denominator_lower_bound`):**
    Deterministic Bézout denominator lower bound (`Wave 264B` Theorem 2.1(1)):
    along EVERY valid path `B : Fin t → ℕ` with `∀ j, 2 ≤ B j` (`0 ≤ 2 t ≤ K - 1`),
    `K ≥ 2`, `R ≥ 1`, `a ≥ 1`, setting `M_t = K - 1 - 2 t` and `E_t = R + a + (∑ B_j) + 2`:
    `2^{E_t} · 3^{M_t} ≥ 2^{K + R + 2}` and `π ℓ / (2^{E_t} 3^{M_t}) ≤ π ℓ / 2^{K + R + 2}`. -/
theorem theorem_climb_bezout_denominator_lower_bound (K R a t : ℕ) (hK : 2 ≤ K) (ha : 1 ≤ a)
    (ht : 2 * t ≤ K - 1) (B : Fin t → ℕ) (hB : ∀ j : Fin t, 2 ≤ B j) (ℓ : ℕ) :
    let M_t : ℕ := K - 1 - 2 * t
    let E_t : ℕ := R + a + (∑ j : Fin t, B j) + 2
    2 ^ (K + R + 2) ≤ 2 ^ E_t * 3 ^ M_t ∧
    Real.pi * (ℓ : ℝ) / ((2 : ℝ) ^ E_t * (3 : ℝ) ^ M_t) ≤
      Real.pi * (ℓ : ℝ) / (2 : ℝ) ^ (K + R + 2) := by
  intro M_t E_t
  have hS_ge : 2 * t ≤ ∑ j : Fin t, B j := by
    calc 2 * t = ∑ _j : Fin t, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin t, B j := Finset.sum_le_sum fun j _ => hB j
  have hE_ge : R + 2 * t + 3 ≤ E_t := by dsimp [E_t]; omega
  have hnat : 2 ^ (K + R + 2) ≤ 2 ^ E_t * 3 ^ M_t := by
    calc 2 ^ (K + R + 2)
        = 2 ^ (R + 2 * t + 3) * 2 ^ M_t := by
            rw [← pow_add]; congr 1; dsimp [M_t]; omega
      _ ≤ 2 ^ E_t * 2 ^ M_t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hE_ge)
      _ ≤ 2 ^ E_t * 3 ^ M_t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) M_t)
  refine ⟨hnat, ?_⟩
  have hreal : ((2 : ℝ) ^ (K + R + 2)) ≤ (2 : ℝ) ^ E_t * (3 : ℝ) ^ M_t := by exact_mod_cast hnat
  exact div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg ℓ))
    (by positivity) hreal

end Pillar2ClimbMixing

/-! ============================================================================================
## PILLAR 3: `φ`-Uniform Crossing, `s`-Invariant Fredholm Determinant, Mersenne Witness,
## & Universal Continuum Mellin–Cramér Identity (`Wave 264D` Theorems 1.1 & 2.1–2.3)
============================================================================================ -/

section Pillar3PhiCrossingFredholmMellin

private def mkPNat (n : ℕ) (h : 0 < n) : ℕ+ := ⟨n, h⟩

private lemma mkPNat_val (n : ℕ) (h : 0 < n) : (mkPNat n h).val = n := rfl

/-- Run-length decomposition of `K` coin flips `c : Fin K → Bool` with terminal overshoot `r_rem : ℕ+`,
    producing the list of positive crossing word lengths `b_0, ..., b_{J(c)}` (`J(c) = #{i : c_i = true}`). -/
def coinFlipRuns : ∀ {K : ℕ}, (Fin K → Bool) → ℕ → ℕ+ → List ℕ+
  | 0, _, acc, r_rem => [mkPNat (acc + r_rem.val) (Nat.add_pos_right acc r_rem.pos)]
  | _ + 1, c, acc, r_rem =>
    if c 0 = true then
      mkPNat (acc + 1) (Nat.succ_pos acc) :: coinFlipRuns (Fin.tail c) 0 r_rem
    else
      coinFlipRuns (Fin.tail c) (acc + 1) r_rem

private lemma coinFlipRuns_length_and_sum : ∀ {K : ℕ} (c : Fin K → Bool) (acc : ℕ) (r_rem : ℕ+),
    (coinFlipRuns c acc r_rem).length = (Finset.univ.filter fun i : Fin K => c i = true).card + 1 ∧
    ((coinFlipRuns c acc r_rem).map (fun x : ℕ+ => x.val)).sum = acc + K + r_rem.val := by
  intro K
  induction K with
  | zero =>
    intro c acc r_rem
    have hemp : (Finset.univ.filter fun i : Fin 0 => c i = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i; exact i.elim0
    rw [hemp, Finset.card_empty]
    simp [coinFlipRuns, mkPNat_val]
  | succ K ih =>
    intro c acc r_rem
    have hcard : (Finset.univ.filter fun i : Fin (K + 1) => c i = true).card =
        (if c 0 = true then 1 else 0) +
        (Finset.univ.filter fun i : Fin K => Fin.tail c i = true).card := by
      have hc1 : ∀ S : Finset (Fin (K + 1)), S.card = ∑ i : Fin (K + 1), if i ∈ S then 1 else 0 := fun _ => by simp
      have hc2 : ∀ S : Finset (Fin K), S.card = ∑ i : Fin K, if i ∈ S then 1 else 0 := fun _ => by simp
      rw [hc1, hc2, Fin.sum_univ_succ]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    by_cases h0 : c 0 = true
    · have hrun : coinFlipRuns c acc r_rem =
          mkPNat (acc + 1) (Nat.succ_pos acc) :: coinFlipRuns (Fin.tail c) 0 r_rem := by
        simp [coinFlipRuns, h0]
      rw [hrun, hcard, ite_eq_left h0, List.length_cons, List.map_cons, List.sum_cons, mkPNat_val]
      obtain ⟨hlen, hsum⟩ := ih (Fin.tail c) 0 r_rem
      rw [hlen, hsum]
      omega
    · have hrun : coinFlipRuns c acc r_rem = coinFlipRuns (Fin.tail c) (acc + 1) r_rem := by
        simp [coinFlipRuns, h0]
      rw [hrun, hcard, ite_eq_right h0]
      obtain ⟨hlen, hsum⟩ := ih (Fin.tail c) (acc + 1) r_rem
      rw [hlen, hsum]
      omega

/-- `φ`-tilted biased `q`-adic Fourier transform `syrHatBiasedTilt q ρ m ξ φ`. -/
noncomputable def syrHatBiasedTilt (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) (ξ : ZMod (q ^ m)) (φ : ℝ) : ℂ :=
  ∑' u : Fin m → ℕ+,
    (wBiased ρ u : ℂ) * eReal (φ * (wordTotalSum u : ℝ)) * eQ q m (ξ * wordResidue q (q ^ m) u)

/-- Modulus `F_{m, ρ}(ξ, φ) = ‖syrHatBiasedTilt q ρ m ξ φ‖`. -/
noncomputable def FBiasedTilt (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) (ξ : ZMod (q ^ m)) (φ : ℝ) : ℝ :=
  ‖syrHatBiasedTilt q ρ m ξ φ‖

/-- Sup-norm envelope `M_{m, ρ}(φ) = sup_{q ∤ ξ} F_{m, ρ}(ξ, φ)`. -/
noncomputable def MBiasedTilt (q : ℕ) [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ) (m : ℕ) (φ : ℝ) : ℝ :=
  if h : 1 ≤ m then
    ((Finset.univ : Finset (ZMod (q ^ m))).filter fun ξ => ¬ q ∣ ξ.val).sup'
      (⟨(1 : ZMod (q ^ m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hqpow : 1 < q ^ m := by
          calc 1 < 3 := by decide
            _ ≤ q := hq3
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) h
        have : Fact (1 < q ^ m) := ⟨hqpow⟩
        rw [ZMod.val_one]; intro hd; exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)⟩⟩)
      (fun ξ => FBiasedTilt q ρ m ξ φ)
  else 1

/-- Stopped `φ`-tilted biased crossing-step average at depth `m' - j` with floor `m_bot` and shift `d`. -/
noncomputable def FBiasedTilt_stop (q : ℕ) [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ)
    (m' m_bot j d : ℕ) (ξ : ZMod (q ^ m')) (φ : ℝ) : ℝ :=
  if h : m_bot + 1 ≤ m' - j then
    ∑' a : ℕ, geomBiased ρ a *
      FBiasedTilt q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + a + 1)) φ
  else
    MBiasedTilt q hq3 ρ m_bot φ

private lemma FBiasedTilt_le_one {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (ξ : ZMod (q ^ m)) (φ : ℝ) :
    FBiasedTilt q ρ m ξ φ ≤ 1 := by
  unfold FBiasedTilt syrHatBiasedTilt
  have hnorm : ∀ u : Fin m → ℕ+,
      ‖(wBiased ρ u : ℂ) * eReal (φ * (wordTotalSum u : ℝ)) * eQ q m (ξ * wordResidue q (q ^ m) u)‖ =
      wBiased ρ u := fun u => by
    rw [norm_mul, norm_mul, norm_eReal, norm_eQ, mul_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wBiased_nonneg hρ0 hρ1 u)]
  calc ‖∑' u : Fin m → ℕ+, (wBiased ρ u : ℂ) * eReal (φ * (wordTotalSum u : ℝ)) *
          eQ q m (ξ * wordResidue q (q ^ m) u)‖
      ≤ ∑' u : Fin m → ℕ+, ‖(wBiased ρ u : ℂ) * eReal (φ * (wordTotalSum u : ℝ)) *
          eQ q m (ξ * wordResidue q (q ^ m) u)‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact summable_wBiased hρ0 hρ1 m)
    _ = ∑' u : Fin m → ℕ+, wBiased ρ u := tsum_congr hnorm
    _ = 1 := tsum_wBiased hρ0 hρ1 m

private lemma FBiasedTilt_one_step_le {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (m : ℕ) (ξ : ZMod (q ^ (m + 1))) (φ : ℝ) :
    FBiasedTilt q ρ (m + 1) ξ φ ≤
      ∑' a : ℕ, geomBiased ρ a * FBiasedTilt q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1)) φ := by
  unfold FBiasedTilt syrHatBiasedTilt
  let e : (ℕ × (Fin m → ℕ+)) ≃ (Fin (m + 1) → ℕ+) :=
    { toFun := fun p => Fin.cons (α := fun _ => ℕ+) (⟨p.1 + 1, Nat.succ_pos p.1⟩ : ℕ+) p.2
      invFun := fun u => ((u 0 : ℕ) - 1, Fin.tail u)
      left_inv := by
        rintro ⟨a, v⟩
        refine Prod.ext ?_ ?_
        · change ((Fin.cons (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v 0 : ℕ+) : ℕ) - 1 = a
          rw [Fin.cons_zero (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v]
          exact Nat.add_sub_cancel a 1
        · funext i
          exact Fin.cons_succ (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v i
      right_inv := fun u => by
        funext i
        refine Fin.cases ?_ ?_ i
        · apply Subtype.ext
          change ((Fin.cons (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u) 0 : ℕ+) : ℕ) = (u 0 : ℕ)
          rw [Fin.cons_zero (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u)]
          exact Nat.sub_add_cancel (u 0).pos
        · intro j
          exact Fin.cons_succ (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u) j }
  have hterm : ∀ (a : ℕ) (v : Fin m → ℕ+),
      (wBiased ρ (e (a, v)) : ℂ) * eReal (φ * (wordTotalSum (e (a, v)) : ℝ)) *
        eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (e (a, v))) =
      ((geomBiased ρ a : ℂ) * eReal (φ * ((a + 1 : ℕ) : ℝ)) *
        eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (a + 1))) *
      ((wBiased ρ v : ℂ) * eReal (φ * (wordTotalSum v : ℝ)) *
        eQ q m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1) * wordResidue q (q ^ m) v)) := by
    intro a v
    change (wBiased ρ (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) : ℂ) *
      eReal (φ * (wordTotalSum (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) : ℝ)) *
      eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v)) = _
    rw [wBiased_cons, Complex.ofReal_mul]
    have htail : Fin.tail (Fin.cons (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v) = v :=
      funext fun i => Fin.cons_succ (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v i
    have hsum_cons : wordTotalSum (Fin.cons (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v) =
        a + 1 + wordTotalSum v := by
      rw [wordTotalSum_cons, htail]; rfl
    have hY : wordResidue q (q ^ (m + 1)) (Fin.cons (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v) =
        invTwo (q ^ (m + 1)) ^ (a + 1) +
        (q : ZMod (q ^ (m + 1))) * (invTwo (q ^ (m + 1)) ^ (a + 1) *
          ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) := by
      have hc := pow_two_mul_pow_invTwo_qpow hq (m + 1) (wordTotalSum v)
      have hqeq : (q : ZMod (q ^ (m + 1))) *
          ((wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v) =
          (q : ZMod (q ^ (m + 1))) * ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1))) := by
        have hproj : projHom q (Nat.le_succ m)
            ((wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v) =
            wordResidue q (q ^ m) v := by
          rw [map_mul, map_pow, map_natCast, projHom_invTwo hq]; rfl
        have hdiff : projHom q (Nat.le_succ m)
            ((wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v -
              ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) = 0 := by
          rw [map_sub, hproj, map_natCast, ZMod.natCast_zmod_val, sub_self]
        set d := (wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v -
            ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))
        have hd0 : (d.val : ZMod (q ^ m)) = 0 := by
          rwa [← ZMod.natCast_zmod_val d, map_natCast] at hdiff
        have hdvd : q ^ m ∣ d.val := (ZMod.natCast_eq_zero_iff d.val (q ^ m)).mp hd0
        have hqd : (q : ZMod (q ^ (m + 1))) * d = 0 := by
          rw [← ZMod.natCast_zmod_val d]
          obtain ⟨t, ht⟩ := hdvd
          rw [ht]; push_cast
          have : (q : ZMod (q ^ (m + 1))) * ((q : ZMod (q ^ (m + 1))) ^ m * (t : ZMod (q ^ (m + 1)))) =
              ((q ^ (m + 1) : ℕ) : ZMod (q ^ (m + 1))) * (t : ZMod (q ^ (m + 1))) := by
            rw [pow_succ']; push_cast; ring
          rw [this, ZMod.natCast_self, zero_mul]
        exact sub_eq_zero.mp (by rw [← mul_sub]; exact hqd)
      unfold wordResidue
      rw [wordNum_cons, wordTotalSum_cons, htail]
      change (((2 ^ wordTotalSum v + q * wordNum q v : ℕ) : ZMod (q ^ (m + 1)))) *
        invTwo (q ^ (m + 1)) ^ (a + 1 + wordTotalSum v) = _
      push_cast
      rw [pow_add (invTwo (q ^ (m + 1))) (a + 1) (wordTotalSum v)]
      calc ((2 : ZMod (q ^ (m + 1))) ^ wordTotalSum v +
              (q : ZMod (q ^ (m + 1))) * (wordNum q v : ZMod (q ^ (m + 1)))) *
            (invTwo (q ^ (m + 1)) ^ (a + 1) * invTwo (q ^ (m + 1)) ^ wordTotalSum v)
          = ((2 : ZMod (q ^ (m + 1))) ^ wordTotalSum v * invTwo (q ^ (m + 1)) ^ wordTotalSum v) *
              invTwo (q ^ (m + 1)) ^ (a + 1) +
            invTwo (q ^ (m + 1)) ^ (a + 1) *
              ((q : ZMod (q ^ (m + 1))) * ((wordNum q v : ZMod (q ^ (m + 1))) *
                invTwo (q ^ (m + 1)) ^ wordTotalSum v)) := by ring
        _ = invTwo (q ^ (m + 1)) ^ (a + 1) +
            invTwo (q ^ (m + 1)) ^ (a + 1) *
              ((q : ZMod (q ^ (m + 1))) * ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) := by
            rw [hc, one_mul, hqeq]
        _ = _ := by unfold wordResidue; ring
    have he : eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v)) =
        eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (a + 1)) *
        eQ q m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1) * wordResidue q (q ^ m) v) := by
      rw [hY, mul_add, eQ_add]
      congr 1
      · unfold shiftFreqQ; rw [projHom_rfl]
      · have harg : ξ * ((q : ZMod (q ^ (m + 1))) * (invTwo (q ^ (m + 1)) ^ (a + 1) *
            ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1))))) =
          (q : ZMod (q ^ (m + 1))) * (shiftFreqQ q (m + 1) le_rfl ξ (a + 1) *
            ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) := by
          unfold shiftFreqQ; rw [projHom_rfl]; ring
        rw [harg, eQ_q_mul]
        congr 1
        rw [map_mul, map_natCast, ZMod.natCast_zmod_val]
        congr 1
        unfold shiftFreqQ
        rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo hq]
    rw [hsum_cons, he]
    have hadd_sum : φ * ((a + 1 + wordTotalSum v : ℕ) : ℝ) =
        φ * ((a + 1 : ℕ) : ℝ) + φ * (wordTotalSum v : ℝ) := by push_cast; ring
    rw [hadd_sum, eReal_add]; ring
  have hsumm_prod : Summable (fun p : ℕ × (Fin m → ℕ+) =>
      (wBiased ρ (e p) : ℂ) * eReal (φ * (wordTotalSum (e p) : ℝ)) *
        eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (e p))) := by
    refine Summable.of_norm_bounded (e.summable_iff.mpr (summable_wBiased hρ0 hρ1 (m + 1))) fun p => ?_
    rw [norm_mul, norm_mul, norm_eReal, norm_eQ, mul_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wBiased_nonneg hρ0 hρ1 (e p))]
    exact le_rfl
  rw [← e.tsum_eq, hsumm_prod.tsum_prod]
  have houter_summ : Summable (fun a : ℕ => geomBiased ρ a *
      ‖∑' v : Fin m → ℕ+, (wBiased ρ v : ℂ) * eReal (φ * (wordTotalSum v : ℝ)) *
        eQ q m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1) * wordResidue q (q ^ m) v)‖) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (norm_nonneg _))
      (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a)
        (FBiasedTilt_le_one hρ0 hρ1 m _ φ))
      (summable_geomBiased hρ0 hρ1)
  have hstep_norm : ∀ a : ℕ,
      ‖∑' v : Fin m → ℕ+, (wBiased ρ (e (a, v)) : ℂ) * eReal (φ * (wordTotalSum (e (a, v)) : ℝ)) *
        eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (e (a, v)))‖ =
      geomBiased ρ a * ‖∑' v : Fin m → ℕ+, (wBiased ρ v : ℂ) * eReal (φ * (wordTotalSum v : ℝ)) *
        eQ q m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1) * wordResidue q (q ^ m) v)‖ := by
    intro a
    simp_rw [hterm a, tsum_mul_left, norm_mul, norm_eReal, norm_eQ, mul_one,
             Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (geomBiased_nonneg hρ0 hρ1 a)]
  calc ‖∑' a : ℕ, ∑' v : Fin m → ℕ+, (wBiased ρ (e (a, v)) : ℂ) * eReal (φ * (wordTotalSum (e (a, v)) : ℝ)) *
          eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (e (a, v)))‖
      ≤ ∑' a : ℕ, ‖∑' v : Fin m → ℕ+, (wBiased ρ (e (a, v)) : ℂ) * eReal (φ * (wordTotalSum (e (a, v)) : ℝ)) *
          eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (e (a, v)))‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [hstep_norm]; exact houter_summ)
    _ = _ := tsum_congr hstep_norm

private lemma FBiasedTilt_le_MBiasedTilt {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ) {m : ℕ}
    (hm : 1 ≤ m) {ξ : ZMod (q ^ m)} (hξ : ¬ q ∣ ξ.val) (φ : ℝ) :
    FBiasedTilt q ρ m ξ φ ≤ MBiasedTilt q hq3 ρ m φ := by
  unfold MBiasedTilt
  rw [dite_eq_left hm]
  exact Finset.le_sup' (fun ξ' => FBiasedTilt q ρ m ξ' φ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩)

private lemma MBiasedTilt_antitone {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h12 : m₁ ≤ m₂) (φ : ℝ) :
    MBiasedTilt q hq3 ρ m₂ φ ≤ MBiasedTilt q hq3 ρ m₁ φ := by
  have hstep : ∀ k : ℕ, 1 ≤ k → MBiasedTilt q hq3 ρ (k + 1) φ ≤ MBiasedTilt q hq3 ρ k φ := by
    intro k hk
    unfold MBiasedTilt
    rw [dite_eq_left (by omega)]
    refine Finset.sup'_le _ _ fun ξ hξ => ?_
    have hndvd : ¬ q ∣ ξ.val := (Finset.mem_filter.mp hξ).2
    have h1s := FBiasedTilt_one_step_le hq hρ0 hρ1 k ξ φ
    have hsumm : Summable (fun a : ℕ => geomBiased ρ a *
        FBiasedTilt q ρ k (shiftFreqQ q k (Nat.le_succ k) ξ (a + 1)) φ) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (norm_nonneg _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiasedTilt_le_one hρ0 hρ1 k _ φ))
        (summable_geomBiased hρ0 hρ1)
    calc FBiasedTilt q ρ (k + 1) ξ φ
        ≤ ∑' a : ℕ, geomBiased ρ a * FBiasedTilt q ρ k (shiftFreqQ q k (Nat.le_succ k) ξ (a + 1)) φ := h1s
      _ ≤ ∑' a : ℕ, geomBiased ρ a * MBiasedTilt q hq3 ρ k φ := by
          refine Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left ?_ (geomBiased_nonneg hρ0 hρ1 a))
            hsumm ((summable_geomBiased hρ0 hρ1).mul_right _)
          have hsh : ¬ q ∣ (shiftFreqQ q k (Nat.le_succ k) ξ (a + 1)).val :=
            shiftFreqQ_not_dvd_q hq hk (Nat.le_succ k) hndvd (a + 1)
          exact FBiasedTilt_le_MBiasedTilt hq3 ρ hk hsh φ
      _ = MBiasedTilt q hq3 ρ k φ := by rw [tsum_mul_right, tsum_geomBiased hρ0 hρ1, one_mul]
      _ = _ := by unfold MBiasedTilt; rw [dite_eq_left hk]
  exact Nat.le_induction le_rfl (fun m hm ih => (hstep m (h1.trans hm)).trans ih) m₂ h12

/-- **Theorem 9 (`theorem_phi_uniform_coin_flip_crossing_sum`):**
    Exact `φ`-uniform coin-flip crossing sum independence (`Wave 264D` Theorem 1.1(1)):
    1. For EVERY coin-flip sequence `c : Fin K → Bool` and terminal overshoot `r_rem : ℕ+`, the
       crossing word lengths `coinFlipRuns c 0 r_rem` have length `J(c) + 1` and exact sum
       `K + r_rem`, 100% independent of `c` and `J(c)`;
    2. Lifting `Wave 252A` uniformly in `φ ∈ ℝ`, for EVERY odd `q ≥ 3`, `ρ ∈ (0, 1)`, `m_bot ≥ 1`,
       `m' ≥ m_bot + 1`, `q ∤ ξ`, and `K : ℕ`,
       `FBiasedTilt q ρ m' ξ φ ≤ ∑_{j=0}^K C(K, j) ρ^j (1-ρ)^{K-j} FBiasedTilt_stop q hq3 ρ m' m_bot j K ξ φ`. -/
theorem theorem_phi_uniform_coin_flip_crossing_sum {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m' m_bot : ℕ} (hbot : 1 ≤ m_bot)
    (hm' : m_bot + 1 ≤ m') {ξ : ZMod (q ^ m')} (hξ : ¬ q ∣ ξ.val) (K : ℕ) (φ : ℝ) :
    (∀ (c : Fin K → Bool) (r_rem : ℕ+),
      (coinFlipRuns c 0 r_rem).length = (Finset.univ.filter fun i : Fin K => c i = true).card + 1 ∧
      ((coinFlipRuns c 0 r_rem).map (fun x : ℕ+ => x.val)).sum = K + r_rem.val) ∧
    FBiasedTilt q ρ m' ξ φ ≤
      ∑ j ∈ Finset.range (K + 1),
        (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
          FBiasedTilt_stop q hq3 ρ m' m_bot j K ξ φ := by
  refine ⟨fun c r_rem => by simpa using coinFlipRuns_length_and_sum c 0 r_rem, ?_⟩
  have hcongr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ m') (h₂ : k₂ ≤ m') (e₁ e₂ : ℕ),
      e₁ = e₂ → FBiasedTilt q ρ k₁ (shiftFreqQ q k₁ h₁ ξ e₁) φ =
        FBiasedTilt q ρ k₂ (shiftFreqQ q k₂ h₂ ξ e₂) φ := by
    intro k₁ k₂ hk _ _ e₁ e₂ he; subst hk; subst he; rfl
  have hcoin_step : ∀ j d : ℕ,
      FBiasedTilt_stop q hq3 ρ m' m_bot j d ξ φ ≤
        ρ * FBiasedTilt_stop q hq3 ρ m' m_bot (j + 1) (d + 1) ξ φ +
        (1 - ρ) * FBiasedTilt_stop q hq3 ρ m' m_bot j (d + 1) ξ φ := by
    intro j d
    by_cases h1 : m_bot + 1 ≤ m' - j
    · have hsumm : Summable (fun a : ℕ => geomBiased ρ a *
          FBiasedTilt q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + a + 1)) φ) :=
        Summable.of_nonneg_of_le
          (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (norm_nonneg _))
          (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiasedTilt_le_one hρ0 hρ1 _ _ φ))
          (summable_geomBiased hρ0 hρ1)
      have hsplit : FBiasedTilt_stop q hq3 ρ m' m_bot j d ξ φ =
          ρ * FBiasedTilt q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + 1)) φ +
          (1 - ρ) * FBiasedTilt_stop q hq3 ρ m' m_bot j (d + 1) ξ φ := by
        unfold FBiasedTilt_stop
        rw [dite_eq_left h1, dite_eq_left h1, hsumm.tsum_eq_zero_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · unfold geomBiased; simp
        · have hstep : ∀ a : ℕ,
              geomBiased ρ (a + 1) *
                FBiasedTilt q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + (a + 1) + 1)) φ =
              (1 - ρ) * (geomBiased ρ a *
                FBiasedTilt q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + 1 + a + 1)) φ) := by
            intro a
            have hg : geomBiased ρ (a + 1) = (1 - ρ) * geomBiased ρ a := by
              unfold geomBiased; rw [pow_succ']; ring
            have hda : d + (a + 1) + 1 = d + 1 + a + 1 := by omega
            rw [hg, hda, mul_assoc]
          simp_rw [hstep, tsum_mul_left]
      rw [hsplit]
      have hρ_nn : 0 ≤ ρ := hρ0.le
      gcongr
      by_cases h2 : m_bot + 1 ≤ m' - (j + 1)
      · unfold FBiasedTilt_stop
        rw [dite_eq_left h2]
        set n₂ : ℕ := m' - (j + 1) - 1
        have hn : m' - j - 1 = n₂ + 1 := by omega
        have hstep := FBiasedTilt_one_step_le hq hρ0 hρ1 n₂
          (shiftFreqQ q (n₂ + 1) (by omega) ξ (d + 1)) φ
        rw [hcongr hn (by omega) (by omega) (d + 1) (d + 1) rfl]
        refine hstep.trans (le_of_eq ?_)
        refine tsum_congr fun a => ?_
        rw [shiftFreqQ_comp hq]
        exact congrArg (geomBiased ρ a * ·) (hcongr rfl (by omega) (by omega) _ _ (by omega))
      · unfold FBiasedTilt_stop
        rw [dite_eq_right h2]
        exact (FBiasedTilt_le_MBiasedTilt hq3 ρ (by omega)
          (shiftFreqQ_not_dvd_q hq (by omega) (by omega) hξ _) φ).trans
          (MBiasedTilt_antitone hq hq3 hρ0 hρ1 hbot (by omega) φ)
    · have h2 : ¬ m_bot + 1 ≤ m' - (j + 1) := by omega
      unfold FBiasedTilt_stop
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1]; ring_nf; exact le_rfl
  have hind : ∀ k : ℕ, ∀ j d : ℕ,
      FBiasedTilt_stop q hq3 ρ m' m_bot j d ξ φ ≤
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
            FBiasedTilt_stop q hq3 ρ m' m_bot (j + i) (d + k) ξ φ := by
    intro k
    induction k with
    | zero => intro j d; simp
    | succ k ih =>
      intro j d
      have hstep := hcoin_step j d
      have hih1 := ih (j + 1) (d + 1)
      have hih2 := ih j (d + 1)
      have hsum1 : ρ * (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
              FBiasedTilt_stop q hq3 ρ m' m_bot (j + 1 + i) (d + 1 + k) ξ φ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) *
              ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiasedTilt_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ φ := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : j + 1 + i = j + (i + 1) := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - (i + 1) = k - i := by omega
        rw [h1, h2, h3, pow_succ']; ring
      have hsum2 : (1 - ρ) * (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
              FBiasedTilt_stop q hq3 ρ m' m_bot (j + i) (d + 1 + k) ξ φ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ)) *
              ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiasedTilt_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ φ := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [↓reduceIte, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ k + 1 := by have := Finset.mem_range.mp hi; omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - i = (k - i) + 1 := by have := Finset.mem_range.mp hi; omega
        rw [ite_eq_right hne, h2, h3, pow_succ']; ring
      have hρ_nn : 0 ≤ ρ := hρ0.le
      have h1ρ_nn : 0 ≤ 1 - ρ := by linarith
      calc FBiasedTilt_stop q hq3 ρ m' m_bot j d ξ φ
          ≤ ρ * FBiasedTilt_stop q hq3 ρ m' m_bot (j + 1) (d + 1) ξ φ +
            (1 - ρ) * FBiasedTilt_stop q hq3 ρ m' m_bot j (d + 1) ξ φ := hstep
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hih1 hρ_nn)
              (mul_le_mul_of_nonneg_left hih2 h1ρ_nn)
        _ = ∑ i ∈ Finset.range (k + 2),
              ((if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) +
               (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ))) *
              ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiasedTilt_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ φ := by
              rw [hsum1, hsum2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ Finset.range (k + 2),
              (Nat.choose (k + 1) i : ℝ) * ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiasedTilt_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ φ := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_le : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
              congr 3
              cases i with
              | zero => simp
              | succ i' =>
                by_cases heq : i' + 1 = k + 1
                · have hi' : i' = k := by omega
                  subst hi'; simp
                · rw [ite_eq_right (Nat.succ_ne_zero i'), ite_eq_right heq, Nat.add_sub_cancel,
                      Nat.choose_succ_succ]; push_cast; ring
  have h0 : FBiasedTilt q ρ m' ξ φ ≤ FBiasedTilt_stop q hq3 ρ m' m_bot 0 0 ξ φ := by
    unfold FBiasedTilt_stop
    rw [dite_eq_left (by omega)]
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
    subst hm₁
    simpa [Nat.add_sub_cancel] using FBiasedTilt_one_step_le hq hρ0 hρ1 m₁ ξ φ
  simpa using h0.trans (hind K 0 0)

/-- Finite-cutoff unweighted transfer matrix `A_T` of a partial deterministic map `T : V → Option V`. -/
def cutoffUnweightedMat {V : Type*} [DecidableEq V] (T : V → Option V) : Matrix V V ℝ :=
  Matrix.of fun y x => if T x = some y then 1 else 0

/-- Finite-cutoff `s`-weighted transfer matrix `M_s(y, x) = (w(y) / w(x))^s · 1_{T(x) = some y}`. -/
noncomputable def cutoffWeightedMat {V : Type*} [DecidableEq V] (T : V → Option V)
    (w : V → ℝ) (s : ℝ) : Matrix V V ℝ :=
  Matrix.of fun y x => (w y / w x) ^ s * cutoffUnweightedMat T y x

/-- **Theorem 10 (`theorem_positivity_cutoff_s_invariant_fredholm_det`):**
    Exact `s`-invariance of the finite-cutoff characteristic polynomial, Fredholm determinant,
    and power traces via diagonal conjugacy (`Wave 264D` Theorem 2.1):
    for EVERY finite state space `V`, EVERY positive weight function `w : V → ℝ_{>0}`,
    EVERY partial deterministic map `T : V → Option V`, and EVERY `s ∈ ℝ`,
    `M_s = D_s A D_s⁻¹`, whence:
    1. `charpoly (M_s) = charpoly (A)`;
    2. `∀ z : ℝ, det (1 - z • M_s) = det (1 - z • A)`;
    3. `∀ k : ℕ, trace (M_s ^ k) = trace (A ^ k)`. -/
theorem theorem_positivity_cutoff_s_invariant_fredholm_det {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → Option V) (w : V → ℝ) (hw : ∀ x : V, 0 < w x) (s : ℝ) :
    (cutoffWeightedMat T w s).charpoly = (cutoffUnweightedMat T).charpoly ∧
    (∀ z : ℝ, (1 - z • cutoffWeightedMat T w s).det = (1 - z • cutoffUnweightedMat T).det) ∧
    (∀ k : ℕ, (cutoffWeightedMat T w s ^ k).trace = (cutoffUnweightedMat T ^ k).trace) := by
  let D : Matrix V V ℝ := Matrix.diagonal fun x => (w x) ^ s
  let Dinv : Matrix V V ℝ := Matrix.diagonal fun x => (w x) ^ (-s)
  have hDDinv : D * Dinv = 1 := by
    dsimp [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun x : V => (w x) ^ s * (w x) ^ (-s)) = fun _ => (1 : ℝ) := funext fun x => by
      rw [← Real.rpow_add (hw x), add_neg_cancel, Real.rpow_zero]
    rw [hfun, Matrix.diagonal_one]
  have hDinvD : Dinv * D = 1 := by
    dsimp [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun x : V => (w x) ^ (-s) * (w x) ^ s) = fun _ => (1 : ℝ) := funext fun x => by
      rw [← Real.rpow_add (hw x), neg_add_cancel, Real.rpow_zero]
    rw [hfun, Matrix.diagonal_one]
  have hconj : cutoffWeightedMat T w s = D * cutoffUnweightedMat T * Dinv := by
    ext y x
    dsimp [cutoffWeightedMat, D, Dinv]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [Real.div_rpow (hw y).le (hw x).le, Real.rpow_neg (hw x).le]
    ring
  have hdet_inv : D.det * Dinv.det = 1 := by
    rw [← Matrix.det_mul, hDDinv, Matrix.det_one]
  -- 1. Characteristic polynomial invariance via `Matrix.charpoly_mul_comm`.
  have hchar : (cutoffWeightedMat T w s).charpoly = (cutoffUnweightedMat T).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm (D * cutoffUnweightedMat T) Dinv, ← Matrix.mul_assoc,
        hDinvD, Matrix.one_mul]
  -- 2. Fredholm determinant `det (1 - z • M_s) = det (1 - z • A)` for every `z : ℝ`.
  have hfred : ∀ z : ℝ, (1 - z • cutoffWeightedMat T w s).det = (1 - z • cutoffUnweightedMat T).det := by
    intro z
    have hmat : (1 : Matrix V V ℝ) - z • cutoffWeightedMat T w s =
        D * (1 - z • cutoffUnweightedMat T) * Dinv := by
      rw [hconj, mul_sub, sub_mul, mul_one, hDDinv, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_mul]
    calc D.det * (1 - z • cutoffUnweightedMat T).det * Dinv.det
        = (D.det * Dinv.det) * (1 - z • cutoffUnweightedMat T).det := by ring
      _ = (1 - z • cutoffUnweightedMat T).det := by rw [hdet_inv, one_mul]
  -- 3. Power trace invariance `trace (M_s ^ k) = trace (A ^ k)` for every `k : ℕ`.
  have hpow_conj : ∀ k : ℕ, cutoffWeightedMat T w s ^ k = D * (cutoffUnweightedMat T ^ k) * Dinv := by
    intro k
    induction k with
    | zero => simp [hDDinv]
    | succ k ih =>
      rw [pow_succ, ih, hconj]
      calc D * cutoffUnweightedMat T ^ k * Dinv * (D * cutoffUnweightedMat T * Dinv)
          = D * cutoffUnweightedMat T ^ k * (Dinv * D) * cutoffUnweightedMat T * Dinv := by
              simp only [Matrix.mul_assoc]
        _ = D * (cutoffUnweightedMat T ^ k * cutoffUnweightedMat T) * Dinv := by
              rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D * cutoffUnweightedMat T ^ (k + 1) * Dinv := by rw [pow_succ]
  have htr : ∀ k : ℕ, (cutoffWeightedMat T w s ^ k).trace = (cutoffUnweightedMat T ^ k).trace := by
    intro k
    rw [hpow_conj k, Matrix.trace_mul_comm (D * cutoffUnweightedMat T ^ k) Dinv,
        ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
  exact ⟨hchar, hfred, htr⟩

/-- Odd part of a positive natural number obtained by stripping all factors of `2`. -/
private def oddPart2 (n : ℕ) : ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then oddPart2 (n / 2) else n
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private lemma oddPart2_mul_two (u : ℕ) (hu : u % 2 = 1) : oddPart2 (2 * u) = u := by
  have hpos : 0 < 2 * u := by omega
  rw [oddPart2, dite_eq_left ⟨hpos, by omega⟩, Nat.mul_div_right u (by decide)]
  rw [oddPart2, dite_eq_right (by omega)]

/-- Signed odd-to-odd `3x + c` Syracuse step for `c ∈ {+1, -1}` (matching `Collatz.Theory.syrStep` at `c = +1`). -/
def syrSignedStep (c : ℤ) (n : ℕ) : ℕ :=
  if c = 1 then Collatz.Theory.syrStep n
  else oddPart2 (3 * n - 1)

/-- `k`-fold iterate of `syrSignedStep c`. -/
def syrSignedIter (c : ℤ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => syrSignedIter c k (syrSignedStep c n)

/-- **Theorem 11 (`theorem_mersenne_odd_to_odd_essential_spectrum_witness`):**
    Exact odd-to-odd Mersenne essential-spectrum witness (`Wave 264D` Theorem 2.2(2)):
    1. Directly on `Collatz.Theory.syrIter` (`c = +1`): for ALL `k, m : ℕ`,
       `syrIter k (2^{k+1}(2m+1) - 1) = 2 · 3^k(2m+1) - 1`, and the ratio is `≥ (3/2)^k` for every `m`;
    2. For BOTH `c = +1` and `c = -1`, `syrSignedIter c k (Int.toNat (2^{k+1}(2m+1) - c)) = Int.toNat (2 · 3^k(2m+1) - c)`;
    3. For BOTH `c = +1` and `c = -1` and EVERY `s : ℝ`, the weighted ratio satisfies
       `((2 · 3^k(2m+1) - c) / (2^{k+1}(2m+1) - c))^s → ((3/2)^s)^k` as `m → ∞`! -/
theorem theorem_mersenne_odd_to_odd_essential_spectrum_witness (k : ℕ) :
    (∀ m : ℕ, Collatz.Theory.syrIter k (2 ^ (k + 1) * (2 * m + 1) - 1) =
        2 * 3 ^ k * (2 * m + 1) - 1) ∧
    (∀ m : ℕ, ((3 / 2 : ℝ) ^ k) ≤
        ((2 * 3 ^ k * (2 * m + 1) - 1 : ℕ) : ℝ) / ((2 ^ (k + 1) * (2 * m + 1) - 1 : ℕ) : ℝ)) ∧
    (∀ c : ℤ, (c = 1 ∨ c = -1) → ∀ m : ℕ,
      syrSignedIter c k (Int.toNat (2 ^ (k + 1) * (2 * m + 1) - c)) =
        Int.toNat (2 * 3 ^ k * (2 * m + 1) - c)) ∧
    (∀ c : ℤ, (c = 1 ∨ c = -1) → ∀ s : ℝ,
      Filter.Tendsto
        (fun m : ℕ => (((2 * 3 ^ k * (2 * m + 1) - c : ℤ) : ℝ) /
                       ((2 ^ (k + 1) * (2 * m + 1) - c : ℤ) : ℝ)) ^ s)
        Filter.atTop (nhds (((3 / 2 : ℝ) ^ s) ^ k))) := by
  -- Helper: single `syrStep` on `2^{j+1} * u - 1` (`j ≥ 1`, `u ≥ 1`).
  have hstep_plus : ∀ (j u : ℕ), 1 ≤ j → 1 ≤ u →
      Collatz.Theory.syrStep (2 ^ (j + 1) * u - 1) = 2 ^ j * (3 * u) - 1 := by
    intro j u hj hu
    set x : ℕ := 2 ^ (j + 1) * u - 1
    set y : ℕ := 2 ^ j * (3 * u) - 1
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    have h3x1 : 3 * x + 1 = 2 * y := by
      dsimp [x, y]
      set M : ℕ := 2 ^ j * u
      have hM : 1 ≤ M := by dsimp [M]; nlinarith
      have h1 : 2 ^ (j + 1) * u = 2 * M := by dsimp [M]; rw [pow_succ']; ring
      have h2 : 2 ^ j * (3 * u) = 3 * M := by dsimp [M]; ring
      rw [h1, h2]; omega
    have hy_odd : y % 2 = 1 := by
      dsimp [y]
      have hev : (2 ^ j * (3 * u)) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      have hge : 1 ≤ 2 ^ j * (3 * u) := by nlinarith
      omega
    have hf := Collatz.Theory.syrStep_factor x
    have hodd := Collatz.Theory.syrStep_odd x
    rw [h3x1] at hf
    have hexp1 : Collatz.Theory.syrExp x = 1 := by
      by_cases h0 : Collatz.Theory.syrExp x = 0
      · rw [h0, pow_zero, one_mul] at hf; omega
      · by_cases h2 : 2 ≤ Collatz.Theory.syrExp x
        · have hd4 : 4 ∣ 2 * y := by
            rw [← hf]
            exact dvd_mul_of_dvd_left (show 2 ^ 2 ∣ 2 ^ Collatz.Theory.syrExp x from Nat.pow_dvd_pow 2 h2) _
          omega
        · omega
    rw [hexp1, pow_one] at hf
    omega
  -- Inductive orbit on `Collatz.Theory.syrIter`.
  have hiter_plus : ∀ (n u : ℕ), 1 ≤ u →
      Collatz.Theory.syrIter n (2 ^ (n + 1) * u - 1) = 2 * 3 ^ n * u - 1 := by
    intro n
    induction n with
    | zero => intro u _; simp [Collatz.Theory.syrIter]
    | succ n ih =>
      intro u hu
      rw [Collatz.Theory.syrIter, hstep_plus (n + 1) u (by omega) hu, ih (3 * u) (by omega)]
      congr 1; rw [pow_succ]; ring
  -- Single `syrSignedStep (-1)` on `2^{j+1} * u + 1` (`j ≥ 1`, `u ≥ 1`).
  have hstep_minus : ∀ (j u : ℕ), 1 ≤ j → 1 ≤ u →
      syrSignedStep (-1) (2 ^ (j + 1) * u + 1) = 2 ^ j * (3 * u) + 1 := by
    intro j u hj hu
    unfold syrSignedStep
    rw [ite_eq_right (by decide : (-1 : ℤ) ≠ 1)]
    have h3x : 3 * (2 ^ (j + 1) * u + 1) - 1 = 2 * (2 ^ j * (3 * u) + 1) := by
      set M : ℕ := 2 ^ j * u
      have h1 : 2 ^ (j + 1) * u = 2 * M := by dsimp [M]; rw [pow_succ']; ring
      have h2 : 2 ^ j * (3 * u) = 3 * M := by dsimp [M]; ring
      rw [h1, h2]; omega
    have hy_odd : (2 ^ j * (3 * u) + 1) % 2 = 1 := by
      have hev : (2 ^ j * (3 * u)) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      omega
    rw [h3x, oddPart2_mul_two _ hy_odd]
  have hiter_minus : ∀ (n u : ℕ), 1 ≤ u →
      syrSignedIter (-1) n (2 ^ (n + 1) * u + 1) = 2 * 3 ^ n * u + 1 := by
    intro n
    induction n with
    | zero => intro u _; simp [syrSignedIter]
    | succ n ih =>
      intro u hu
      rw [syrSignedIter, hstep_minus (n + 1) u (by omega) hu, ih (3 * u) (by omega)]
      congr 1; rw [pow_succ]; ring
  have hsyr_eq_plus : ∀ n x, syrSignedIter 1 n x = Collatz.Theory.syrIter n x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; simp only [syrSignedIter, Collatz.Theory.syrIter, syrSignedStep, ↓reduceIte, ih]
  refine ⟨fun m => hiter_plus k (2 * m + 1) (by omega), ?_, ?_, ?_⟩
  · intro m
    set u : ℕ := 2 * m + 1
    have hu1 : 1 ≤ u := by omega
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hden_ge2 : 2 ≤ 2 ^ (k + 1) * u := by
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hnum_ge2 : 2 ≤ 2 * 3 ^ k * u := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      nlinarith
    have hden_pos : (0 : ℝ) < ((2 ^ (k + 1) * u - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 ^ (k + 1) * u - 1 by omega)
    rw [div_pow, div_le_div_iff₀ h2k_pos hden_pos]
    have hcast1 : ((2 ^ (k + 1) * u - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) * (u : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hcast2 : ((2 * 3 ^ k * u - 1 : ℕ) : ℝ) = 2 * (3 : ℝ) ^ k * (u : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast1, hcast2, pow_succ]
    have h32 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := by exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
    nlinarith
  · intro c hc m
    have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h3pos : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    rcases hc with rfl | rfl
    · rw [hsyr_eq_plus]
      have h1 : Int.toNat ((2 : ℤ) ^ (k + 1) * (2 * (m : ℤ) + 1) - 1) = 2 ^ (k + 1) * (2 * m + 1) - 1 := by
        have hge : 1 ≤ 2 ^ (k + 1) * (2 * m + 1) := by
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide); nlinarith
        have hcast : ((2 ^ (k + 1) * (2 * m + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) * (2 * (m : ℤ) + 1) - 1 := by
          rw [Int.ofNat_sub hge]; push_cast; rfl
        rw [← hcast, Int.toNat_natCast]
      have h2 : Int.toNat (2 * (3 : ℤ) ^ k * (2 * (m : ℤ) + 1) - 1) = 2 * 3 ^ k * (2 * m + 1) - 1 := by
        have hge : 1 ≤ 2 * 3 ^ k * (2 * m + 1) := by
          have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide); nlinarith
        have hcast : ((2 * 3 ^ k * (2 * m + 1) - 1 : ℕ) : ℤ) = 2 * (3 : ℤ) ^ k * (2 * (m : ℤ) + 1) - 1 := by
          rw [Int.ofNat_sub hge]; push_cast; rfl
        rw [← hcast, Int.toNat_natCast]
      rw [h1, h2]; exact hiter_plus k (2 * m + 1) (by omega)
    · have h1 : Int.toNat ((2 : ℤ) ^ (k + 1) * (2 * (m : ℤ) + 1) - (-1)) = 2 ^ (k + 1) * (2 * m + 1) + 1 := by
        have hcast : ((2 ^ (k + 1) * (2 * m + 1) + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) * (2 * (m : ℤ) + 1) - (-1) := by
          push_cast; ring
        rw [← hcast, Int.toNat_natCast]
      have h2 : Int.toNat (2 * (3 : ℤ) ^ k * (2 * (m : ℤ) + 1) - (-1)) = 2 * 3 ^ k * (2 * m + 1) + 1 := by
        have hcast : ((2 * 3 ^ k * (2 * m + 1) + 1 : ℕ) : ℤ) = 2 * (3 : ℤ) ^ k * (2 * (m : ℤ) + 1) - (-1) := by
          push_cast; ring
        rw [← hcast, Int.toNat_natCast]
      rw [h1, h2]; exact hiter_minus k (2 * m + 1) (by omega)
  · intro c _ s
    -- Ratio `(2 * 3^k * (2m + 1) - c) / (2^{k+1} * (2m + 1) - c) → (3/2)^k` as `m → ∞`!
    have hlim_ratio : Filter.Tendsto
        (fun m : ℕ => (((2 * 3 ^ k * (2 * m + 1) - c : ℤ) : ℝ) /
                       ((2 ^ (k + 1) * (2 * m + 1) - c : ℤ) : ℝ)))
        Filter.atTop (nhds ((3 / 2 : ℝ) ^ k)) := by
      have hinv : Filter.Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 1))⁻¹) Filter.atTop (nhds 0) := by
        have htop : Filter.Tendsto (fun m : ℕ => 2 * (m : ℝ) + 1) Filter.atTop Filter.atTop :=
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
        exact tendsto_inv_atTop_zero.comp htop
      have hnum : Filter.Tendsto (fun m : ℕ => 2 * (3 : ℝ) ^ k - (c : ℝ) * ((2 * (m : ℝ) + 1))⁻¹)
          Filter.atTop (nhds (2 * (3 : ℝ) ^ k - (c : ℝ) * 0)) :=
        tendsto_const_nhds.sub (hinv.const_mul (c : ℝ))
      have hden : Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ (k + 1) - (c : ℝ) * ((2 * (m : ℝ) + 1))⁻¹)
          Filter.atTop (nhds ((2 : ℝ) ^ (k + 1) - (c : ℝ) * 0)) :=
        tendsto_const_nhds.sub (hinv.const_mul (c : ℝ))
      simp only [mul_zero, sub_zero] at hnum hden
      have hdiv := hnum.div hden (pow_ne_zero (k + 1) (by norm_num))
      have hval : 2 * (3 : ℝ) ^ k / (2 : ℝ) ^ (k + 1) = (3 / 2 : ℝ) ^ k := by
        rw [pow_succ', div_pow]
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        field_simp [h2ne]
      rw [hval] at hdiv
      refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨0, fun m _ => ?_⟩)
      have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      dsimp only [Pi.div_apply]
      push_cast
      field_simp [h2m_pos.ne']
    have hcont : ContinuousAt (fun t : ℝ => t ^ s) ((3 / 2 : ℝ) ^ k) :=
      continuousAt_id.rpow_const (Or.inl (pow_ne_zero k (by norm_num)))
    have hlim := (hcont.tendsto.comp hlim_ratio)
    have hpow_eq : ((3 / 2 : ℝ) ^ k) ^ s = ((3 / 2 : ℝ) ^ s) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rwa [hpow_eq] at hlim

/-- Continuum Mellin symbol `K_s^{(q)} = q^{s - 1/2} / (2^{s + 1/2} - 1)`. -/
noncomputable def continuumMellinSymbol (q s : ℝ) : ℝ :=
  q ^ (s - 1 / 2) / (2 ^ (s + 1 / 2) - 1)

/-- Binary Shannon entropy in bits `H_2(p) = -(p ln p + (1 - p) ln(1 - p)) / ln 2`. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

/-- Universal critical Mellin exponent `s_*(q) = -log_2(1 - log_q 2) - 1/2`. -/
noncomputable def mellinCriticalS (q : ℝ) : ℝ :=
  -Real.log (1 - Real.log 2 / Real.log q) / Real.log 2 - 1 / 2

/-- **Theorem 12 (`theorem_universal_continuum_mellin_cramer_identity`):**
    Universal Continuum Mellin–Cramér Identity (`Wave 264D` Theorem 2.3(1)):
    1. For `q = 3` and every `s > -1/2`:
       `K_s^{(3)} < 1 ↔ s ∈ (1/2, 3/2)` (with `K_{1/2}^{(3)} = K_{3/2}^{(3)} = 1`);
    2. For EVERY real `q > 2`, setting `s_* = -log_2(1 - log_q 2) - 1/2`:
       - `s_* > -1/2`;
       - Exact minimum value: `K_{s_*}^{(q)} = q^{-(1 - H_2(log_q 2))}`;
       - Unique strict global minimum on `(-1/2, ∞)`: for every `s > -1/2` with `s ≠ s_*`,
         `K_{s_*}^{(q)} < K_s^{(q)}`! -/
theorem theorem_universal_continuum_mellin_cramer_identity :
    (∀ s : ℝ, -(1 / 2 : ℝ) < s →
      (continuumMellinSymbol 3 s < 1 ↔ (1 / 2 : ℝ) < s ∧ s < 3 / 2)) ∧
    (∀ q : ℝ, 2 < q →
      (-(1 / 2 : ℝ) < mellinCriticalS q) ∧
      continuumMellinSymbol q (mellinCriticalS q) =
        q ^ (-(1 - binaryEntropyBits (Real.log 2 / Real.log q))) ∧
      (∀ s : ℝ, -(1 / 2 : ℝ) < s → s ≠ mellinCriticalS q →
        continuumMellinSymbol q (mellinCriticalS q) < continuumMellinSymbol q s)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Part 1: `q = 3` exact contraction window `s ∈ (1/2, 3/2)` via strict convexity of `exp`.
  have hpart1 : ∀ s : ℝ, -(1 / 2 : ℝ) < s →
      (continuumMellinSymbol 3 s < 1 ↔ (1 / 2 : ℝ) < s ∧ s < 3 / 2) := by
    intro s hs
    have h2pos : 0 < (2 : ℝ) ^ (s + 1 / 2) - 1 := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (s + 1 / 2) :=
        Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    have h2pow_pos : 0 < (2 : ℝ) ^ (s + 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    -- `K_s^{(3)} < 1 ↔ g(s) < 1` where `g(s) = (1/2) (3/2)^{s - 1/2} + 2^{-(s + 1/2)}`.
    let g : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (x - 1 / 2) + (2 : ℝ) ^ (-(x + 1 / 2))
    have hiff_g : continuumMellinSymbol 3 s < 1 ↔ g s < 1 := by
      unfold continuumMellinSymbol
      rw [div_lt_one h2pos]
      have hg_mul : g s * (2 : ℝ) ^ (s + 1 / 2) = (3 : ℝ) ^ (s - 1 / 2) + 1 := by
        dsimp only [g]
        rw [add_mul, mul_assoc, Real.div_rpow (by norm_num) (by norm_num)]
        have h1 : (2 : ℝ) ^ (s + 1 / 2) = 2 * (2 : ℝ) ^ (s - 1 / 2) := by
          rw [show s + 1 / 2 = 1 + (s - 1 / 2) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
        have h2 : (2 : ℝ) ^ (-(s + 1 / 2)) * (2 : ℝ) ^ (s + 1 / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
        have h2s_ne : (2 : ℝ) ^ (s - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        rw [h2, h1]; field_simp [h2s_ne]
      constructor
      · intro h
        have hmul : g s * (2 : ℝ) ^ (s + 1 / 2) < 1 * (2 : ℝ) ^ (s + 1 / 2) := by linarith
        exact (mul_lt_mul_iff_left₀ h2pow_pos).mp hmul
      · intro h
        have hmul : g s * (2 : ℝ) ^ (s + 1 / 2) < 1 * (2 : ℝ) ^ (s + 1 / 2) :=
          (mul_lt_mul_iff_left₀ h2pow_pos).mpr h
        linarith
    have hg_half : g (1 / 2) = 1 := by
      dsimp only [g]
      have h1 : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
      have h2 : -((1 / 2 : ℝ) + 1 / 2) = -1 := by norm_num
      rw [h1, h2, Real.rpow_zero, Real.rpow_neg_one]; norm_num
    have hg_three_half : g (3 / 2) = 1 := by
      dsimp only [g]
      have h1 : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
      have h2 : -((3 / 2 : ℝ) + 1 / 2) = (-2 : ℝ) := by norm_num
      rw [h1, h2, Real.rpow_one, Real.rpow_neg (by norm_num),
          show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; norm_num
    -- Strict convexity of `g` on `ℝ` (sum of two strictly convex exponentials).
    have hg_sconv : StrictConvexOn ℝ Set.univ g := by
      have h1 : StrictConvexOn ℝ Set.univ (fun x : ℝ => (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (x - 1 / 2)) := by
        refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
        have hln : Real.log (3 / 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have hne : Real.log (3 / 2) * (x - 1 / 2) ≠ Real.log (3 / 2) * (y - 1 / 2) := by
          intro heq; exact hxy (by have := mul_left_cancel₀ hln heq; linarith)
        have hsc := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
        simp only [smul_eq_mul] at hsc ⊢
        have hrew : ∀ z : ℝ, (3 / 2 : ℝ) ^ (z - 1 / 2) = Real.exp (Real.log (3 / 2) * (z - 1 / 2)) :=
          fun z => by rw [Real.rpow_def_of_pos (by norm_num)]
        simp_rw [hrew]
        have hcomb : Real.log (3 / 2) * (a * x + b * y - 1 / 2) =
            a * (Real.log (3 / 2) * (x - 1 / 2)) + b * (Real.log (3 / 2) * (y - 1 / 2)) := by
          have : a * x + b * y - 1 / 2 = a * (x - 1 / 2) + b * (y - 1 / 2) := by
            calc a * x + b * y - 1 / 2 = a * x + b * y - (a + b) * (1 / 2) := by rw [hab, one_mul]
              _ = _ := by ring
          rw [this]; ring
        rw [hcomb]; linarith
      have h2 : StrictConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ (-(x + 1 / 2))) := by
        refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
        have hne : Real.log 2 * (-(x + 1 / 2)) ≠ Real.log 2 * (-(y + 1 / 2)) := by
          intro heq; exact hxy (by have := mul_left_cancel₀ hlog2_pos.ne' heq; linarith)
        have hsc := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
        simp only [smul_eq_mul] at hsc ⊢
        have hrew : ∀ z : ℝ, (2 : ℝ) ^ (-(z + 1 / 2)) = Real.exp (Real.log 2 * (-(z + 1 / 2))) :=
          fun z => by rw [Real.rpow_def_of_pos (by norm_num)]
        simp_rw [hrew]
        have hcomb : Real.log 2 * (-(a * x + b * y + 1 / 2)) =
            a * (Real.log 2 * (-(x + 1 / 2))) + b * (Real.log 2 * (-(y + 1 / 2))) := by
          have : -(a * x + b * y + 1 / 2) = a * (-(x + 1 / 2)) + b * (-(y + 1 / 2)) := by
            calc -(a * x + b * y + 1 / 2) = -(a * x + b * y + (a + b) * (1 / 2)) := by rw [hab, one_mul]
              _ = _ := by ring
          rw [this]; ring
        rw [hcomb]; exact hsc
      exact h1.add h2
    rw [hiff_g]
    constructor
    · intro hglt
      by_contra hnot
      have hcases : s ≤ 1 / 2 ∨ 3 / 2 ≤ s := by
        by_contra hc; push Not at hc; exact hnot hc
      rcases hcases with hle | hge
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith [hg_half]
        · set a : ℝ := 1 / (3 / 2 - s)
          set b : ℝ := (1 / 2 - s) / (3 / 2 - s)
          have hden : 0 < 3 / 2 - s := by linarith
          have ha : 0 < a := div_pos (by norm_num) hden
          have hb : 0 < b := div_pos (by linarith) hden
          have hab : a + b = 1 := by
            dsimp [a, b]; rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
          have hcomb : a * s + b * (3 / 2) = 1 / 2 := by
            dsimp [a, b]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
              div_eq_iff hden.ne']; ring
          have hsc := hg_sconv.2 (Set.mem_univ s) (Set.mem_univ (3 / 2)) (by linarith) ha hb hab
          simp only [smul_eq_mul, hcomb, hg_half, hg_three_half, mul_one] at hsc
          nlinarith
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith [hg_three_half]
        · set a : ℝ := (s - 3 / 2) / (s - 1 / 2)
          set b : ℝ := 1 / (s - 1 / 2)
          have hden : 0 < s - 1 / 2 := by linarith
          have ha : 0 < a := div_pos (by linarith) hden
          have hb : 0 < b := div_pos (by norm_num) hden
          have hab : a + b = 1 := by
            dsimp [a, b]; rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
          have hcomb : a * (1 / 2) + b * s = 3 / 2 := by
            dsimp [a, b]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
              div_eq_iff hden.ne']; ring
          have hsc := hg_sconv.2 (Set.mem_univ (1 / 2)) (Set.mem_univ s) (by linarith) ha hb hab
          simp only [smul_eq_mul, hcomb, hg_half, hg_three_half, mul_one] at hsc
          nlinarith
    · rintro ⟨h1, h2⟩
      set a : ℝ := 3 / 2 - s
      set b : ℝ := s - 1 / 2
      have ha : 0 < a := by dsimp [a]; linarith
      have hb : 0 < b := by dsimp [b]; linarith
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have hcomb : a * (1 / 2) + b * (3 / 2) = s := by dsimp [a, b]; ring
      have hsc := hg_sconv.2 (Set.mem_univ (1 / 2)) (Set.mem_univ (3 / 2)) (by norm_num) ha hb hab
      simp only [smul_eq_mul, hcomb, hg_half, hg_three_half, mul_one] at hsc
      linarith
  -- Part 2: Universal global minimum and exact Mellin–Cramér identity for ALL `q > 2`.
  refine ⟨hpart1, ?_⟩
  intro q hq
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hlog2_lt : Real.log 2 < Real.log q := Real.log_lt_log (by norm_num) hq
  set p : ℝ := Real.log 2 / Real.log q
  have hp0 : 0 < p := div_pos hlog2_pos hlogq_pos
  have hp1 : p < 1 := (div_lt_one hlogq_pos).mpr hlog2_lt
  have h1p0 : 0 < 1 - p := by linarith
  have hs_star_gt : -(1 / 2 : ℝ) < mellinCriticalS q := by
    unfold mellinCriticalS
    have hneg : Real.log (1 - p) < 0 := Real.log_neg h1p0 (by linarith)
    have hpos : 0 < -Real.log (1 - p) / Real.log 2 := div_pos (neg_pos.mpr hneg) hlog2_pos
    linarith
  -- Exact substitution `x = 2^{-(s + 1/2)} ∈ (0, 1)` giving
  -- `ln(K_s^{(q)}) = -ln q - (1/p) * ((1-p) ln x + p ln(1 - x))`!
  have hlog_K : ∀ s : ℝ, -(1 / 2 : ℝ) < s →
      let x : ℝ := (2 : ℝ) ^ (-(s + 1 / 2))
      0 < x ∧ x < 1 ∧
      Real.log (continuumMellinSymbol q s) =
        -Real.log q - p⁻¹ * ((1 - p) * Real.log x + p * Real.log (1 - x)) := by
    intro s hs
    set x : ℝ := (2 : ℝ) ^ (-(s + 1 / 2))
    have hx0 : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
    have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1x0 : 0 < 1 - x := by linarith
    have h2pos : 0 < (2 : ℝ) ^ (s + 1 / 2) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (s + 1 / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    have hq_rpow_pos : 0 < q ^ (s - 1 / 2) := Real.rpow_pos_of_pos hq_pos _
    have hlogx : Real.log x = -(s + 1 / 2) * Real.log 2 := by
      dsimp only [x]; rw [Real.log_rpow (by norm_num)]
    have h2_eq_inv : (2 : ℝ) ^ (s + 1 / 2) - 1 = (1 - x) / x := by
      have hmul : (2 : ℝ) ^ (s + 1 / 2) * x = 1 := by
        dsimp only [x]; rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      rw [eq_div_iff hx0.ne', sub_mul, one_mul, hmul]
    refine ⟨hx0, hx1, ?_⟩
    unfold continuumMellinSymbol
    rw [Real.log_div hq_rpow_pos.ne' h2pos.ne', h2_eq_inv, Real.log_div h1x0.ne' hx0.ne',
        Real.log_rpow hq_pos, hlogx]
    have hpinv : p⁻¹ = Real.log q / Real.log 2 := by dsimp [p]; rw [inv_div]
    rw [hpinv]; dsimp only [p]
    field_simp [hlog2_pos.ne', hlogq_pos.ne']
    ring
  -- At `s = mellinCriticalS q`, `x = 1 - p`!
  have hx_star : (2 : ℝ) ^ (-(mellinCriticalS q + 1 / 2)) = 1 - p := by
    unfold mellinCriticalS
    have hexp : -(-Real.log (1 - p) / Real.log 2 - 1 / 2 + 1 / 2) = Real.log (1 - p) / Real.log 2 := by ring
    rw [hexp, Real.rpow_def_of_pos (by norm_num)]
    have hcancel : Real.log 2 * (Real.log (1 - p) / Real.log 2) = Real.log (1 - p) :=
      mul_div_cancel₀ _ hlog2_pos.ne'
    rw [hcancel, Real.exp_log h1p0]
  have hK_pos : ∀ s : ℝ, -(1 / 2 : ℝ) < s → 0 < continuumMellinSymbol q s := by
    intro s hs
    unfold continuumMellinSymbol
    have h2pos : 0 < (2 : ℝ) ^ (s + 1 / 2) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (s + 1 / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    exact div_pos (Real.rpow_pos_of_pos hq_pos _) h2pos
  -- Exact value at `s = mellinCriticalS q`.
  have hmin_eq : continuumMellinSymbol q (mellinCriticalS q) =
      q ^ (-(1 - binaryEntropyBits p)) := by
    have hlog_eq : Real.log (continuumMellinSymbol q (mellinCriticalS q)) =
        Real.log (q ^ (-(1 - binaryEntropyBits p))) := by
      have hl := (hlog_K _ hs_star_gt).2.2
      rw [hx_star, show 1 - (1 - p) = p by ring] at hl
      rw [hl, Real.log_rpow hq_pos]
      unfold binaryEntropyBits
      have hpinv : p⁻¹ = Real.log q / Real.log 2 := by dsimp [p]; rw [inv_div]
      rw [hpinv]
      field_simp [hlog2_pos.ne', hlogq_pos.ne']
      ring
    exact Real.log_injOn_pos (hK_pos _ hs_star_gt) (Real.rpow_pos_of_pos hq_pos _) hlog_eq
  -- Strict global minimum via `Real.log_lt_sub_one_of_pos`!
  have hstrict : ∀ s : ℝ, -(1 / 2 : ℝ) < s → s ≠ mellinCriticalS q →
      continuumMellinSymbol q (mellinCriticalS q) < continuumMellinSymbol q s := by
    intro s hs hne
    obtain ⟨hx0, hx1, hlog_s⟩ := hlog_K s hs
    have hlog_star := (hlog_K _ hs_star_gt).2.2
    set x : ℝ := (2 : ℝ) ^ (-(s + 1 / 2))
    have hx_ne : x ≠ 1 - p := by
      intro heq
      rw [← hx_star] at heq
      have hlg := congrArg Real.log heq
      rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlg
      have hinj : -(s + 1 / 2) = -(mellinCriticalS q + 1 / 2) := mul_right_cancel₀ hlog2_pos.ne' hlg
      exact hne (by linarith)
    have h1x0 : 0 < 1 - x := by linarith
    have hq1_ne : x / (1 - p) ≠ 1 := by
      intro h1; exact hx_ne (by rw [div_eq_one_iff_eq h1p0.ne'] at h1; exact h1)
    have hq2_ne : (1 - x) / p ≠ 1 := by
      intro h1; exact hx_ne (by rw [div_eq_one_iff_eq hp0.ne'] at h1; linarith)
    have hlt1 : Real.log (x / (1 - p)) < x / (1 - p) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hx0 h1p0) hq1_ne
    have hlt2 : Real.log ((1 - x) / p) < (1 - x) / p - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos h1x0 hp0) hq2_ne
    rw [Real.log_div hx0.ne' h1p0.ne'] at hlt1
    rw [Real.log_div h1x0.ne' hp0.ne'] at hlt2
    have hkl : (1 - p) * (Real.log x - Real.log (1 - p)) + p * (Real.log (1 - x) - Real.log p) < 0 := by
      have hsum_rhs : (1 - p) * (x / (1 - p) - 1) + p * ((1 - x) / p - 1) = 0 := by
        field_simp [h1p0.ne', hp0.ne']; ring
      have h1 := mul_lt_mul_of_pos_left hlt1 h1p0
      have h2 := mul_lt_mul_of_pos_left hlt2 hp0
      linarith
    have hlog_lt : Real.log (continuumMellinSymbol q (mellinCriticalS q)) <
        Real.log (continuumMellinSymbol q s) := by
      rw [hlog_star, hx_star, show 1 - (1 - p) = p by ring, hlog_s]
      have hpinv_pos : 0 < p⁻¹ := inv_pos.mpr hp0
      have hdiff : ((1 - p) * Real.log x + p * Real.log (1 - x)) <
          ((1 - p) * Real.log (1 - p) + p * Real.log p) := by linarith
      have hmul := mul_lt_mul_of_pos_left hdiff hpinv_pos
      linarith
    exact (Real.log_lt_log_iff (hK_pos _ hs_star_gt) (hK_pos s hs)).mp hlog_lt
  exact ⟨hs_star_gt, hmin_eq, hstrict⟩

end Pillar3PhiCrossingFredholmMellin

end Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin

/-! ============================================================================================
## AXIOM AUDIT (ALL 13 TOP-LEVEL PUBLIC THEOREMS)
============================================================================================ -/

#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_sol_sparse_3pow_orthogonality
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_sol_eta_min_zero_all_L0
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_sol_universal_i_pow_LTE_flatness
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_sol_W2_zero_variance_witness
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_sol_2lacunary_difference_distinctness
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_sol_2step_parseval_ipr_exact_equivalence
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_climb_exact_RN_prefix_conditioning
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_climb_q3_unique_max_at_two_thirds
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_climb_biased_zero_collision_valuation
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_climb_bezout_denominator_lower_bound
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_phi_uniform_coin_flip_crossing_sum
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_positivity_cutoff_s_invariant_fredholm_det
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_mersenne_odd_to_odd_essential_spectrum_witness
#print axioms Collatz.Wave265.ClimbMixingParsevalIPRAndPositivityMellin.theorem_universal_continuum_mellin_cramer_identity
