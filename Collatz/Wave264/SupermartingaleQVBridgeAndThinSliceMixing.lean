import Collatz.Wave263.UniformHolderScalarBridgeAndLightConeRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Wave 264 — True-`G_∞` `SOL` Supermartingale Quadratic Variation Bridge, Exact Dual
# Recurrences & Convex-Mixture Barrier, Unconditional Thin-Climb Post-Horizon Haar Mixing,
# Exact Bézout `2`-Adic ↔ `3`-Adic Reciprocity, Postnikov–Korobov Zero-Sum, & Rigid-Monotone
# Harmonic-Affine Circuit Pinch

This standalone module (`Collatz.Wave264.SupermartingaleQVBridgeAndThinSliceMixing`)
formalizes 100% unconditionally (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms, zero floating-point grid bins, standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` only):

1. **Pillar 1 — True-`G_∞` `SOL` Supermartingale QV Bridge, Exact Dual Recurrences, & Convex-Mixture Barrier:**
   - `theorem_sol_product_martingale_and_antipodal_symmetry`: exact antipodal symmetry
     `Δ_k^{(u)}(θ + 1/2) = -Δ_k^{(u)}(θ)`, step bound `|Δ_k^{(u)}(θ)| ≤ 2‖u‖/(1+‖u‖²) ≤ 1`,
     and exact product martingale `f_n^{(u)}(ψ) = ∏_{k=1}^n (1 + Δ_k^{(u)}(2^{n-k} ψ))`.
   - `theorem_sol_supermartingale_qv_elementary_ineq`: exact elementary inequality
     `1/2 · ((1 + a)^q + (1 - a)^q) ≤ 1 - q(1-q)/2 · a² ≤ exp(-q(1-q)/2 · a²)` for `q ∈ (0, 1), a ∈ [-1, 1]`.
   - `theorem_sol_supermartingale_qv_bridge`: exact supermartingale expectation `∫_0^1 Z_n^{(u, q)} ≤ 1`
     and pure-Lebesgue Supermartingale QV Bridge
     `∫_0^1 (f_n^{(u)})^q ≤ exp(-q(1-q)/2 · T) + vol({ψ ∈ [0, 1] : S_n^{(u)}(ψ) < T})^{1 - q}`.
   - `theorem_sol_lebesgue_lyapunov_exact`: exact Lebesgue-averaged Lyapunov identity
     `∫_0^1 ln f_n^{(u)} = 1/2 · ∑_{k=1}^n ∫_0^1 ln(1 - (Δ_k^{(u)})²) ≤ -1/2 · ∑_{k=1}^n ∫_0^1 (Δ_k^{(u)})²`
     whenever `‖u‖ ≠ 1`.
   - `theorem_sol_Lblock_L1_variance_identity`: exact `L`-block `L¹`-variance identity
     `1 - E[X] = 1/2 · E[(X - 1)²] ≥ 1/8 · (E[|X² - 1|])²` for nonnegative `X` with `E[X²] = 1`.
   - `theorem_sol_w_n_parity_half_density_exact`: exact binomial identity
     `f_n^{(1)}(1/2) = 2^{-n} · (2 / n) · C(2n - 2, n - 1)` for all `n ≥ 1`.
   - `theorem_sol_first_bit_recurrence_B`: exact first-bit Recurrence B
     `v_{n+1, s}^{(u)}(ψ) = (1 + ‖u‖²)^{-1/2} (v_{n, s}^{(u)}(ψ) + 1_{s ≥ 1} u e(-2^n ψ) v_{n, s-1}^{(u)}(3ψ))`.
   - `theorem_sol_3adic_triangle_cancellation`: exact `3`-adic triangle cancellation
     `1/3 · ∑_{a=0}^2 v_n^{(u)}(ψ + a/3) = (1 + ‖u‖²)^{-n/2} e_0` for all `n ≥ 1`.
   - `theorem_sol_3lacunary_subgaussian_mgf`: exact `3`-lacunary sub-Gaussian MGF bound
     `∫_0^1 exp(ε ∑_{j=1}^M cos(2π m_j ψ)) dψ ≤ cosh(ε)^M ≤ exp(ε² M / 2)` when `m_{j+1} ≥ 3 m_j`.
   - `theorem_sol_convex_mixture_barrier`: for `f̃_n = 1/2 + 1/2 · f_n`, exact `(T_2)_*`-invariance
     and `∫_0^1 √(f̃_n(ψ)) dψ ≥ 1 / √2` for all `n`.

2. **Pillar 2 — Unconditional Thin-Climb Post-Horizon Haar Mixing & Exact Bézout Reciprocity:**
   - `theorem_thin_climb_2adic_injectivity`: strict `2`-adic injectivity of `A ↦ Q(A) mod 2^M`
     for all `M ≥ S` across all `C(S - 1, K - 1)` thin-climb words `W_{K, S}`.
   - `theorem_thin_climb_posthorizon_bit_bijection`: exact post-horizon congruence
     `x_K(w; c) ≡ 3^K (1 - 2 b_R(w; c)) (mod 2^R)` and exact bijection onto `(ℤ / 2^R ℤ)ˣ`.
   - `theorem_thin_climb_odd_parseval_exact`: exact odd-frequency Parseval identity
     `2^{-(M-1)} ∑_{ξ odd < 2^M} |Ŵ_{K, S}(ξ; 2^M)|² = 1 / C(S - 1, K - 1)` for all `M ≥ S + 1`.
   - `theorem_thin_climb_unconditional_L2_tv_mixing`: unconditional exponential `L²` TV mixing bound
     `E_{c odd < 2^{S+R}}[TV_R(W_{K, S}; c)] ≤ 2^{R - 2} ((S + R) ln 2 + 1) / √(C(S - 1, K - 1))`.
   - `theorem_bezout_2adic_3adic_reciprocity`: exact Bézout `2`-adic ↔ `3`-adic reciprocity inequality
     `‖Ŵ_{K, S}(-ℓ 3^{-K}; 2^{S+R}) - Ŵ_{K, S}^{(3)}(ℓ 2^{-(S+R)}; 3^K)‖ ≤ 2π ℓ / (3 · 2^{K + R - 2})`.

3. **Pillar 3 — Postnikov–Korobov Full-Period Zero-Sum & Rigid-Monotone Circuit Pinch:**
   - `theorem_pk_full_period_zero_sum`: exact zero full-period exponential sum
     `∑_{m=0}^{2^{L-2}-1} e(a · 3^m / 2^L) = 0` for every `L ≥ 4` and every odd integer `a`.
   - `theorem_rm_harmonic_affine_circuit_pinch`: exact harmonic + affine-compounding circuit ceiling
     linking `∑ 1 / x_r ≥ Λ` and `L_{r+1} ≤ θ L_r - 1`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace Collatz.Wave264.SupermartingaleQVBridgeAndThinSliceMixing

open scoped BigOperators
open Classical
open MeasureTheory
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion
open Collatz.Wave263.UniformHolderScalarBridgeAndLightConeRigidity

/-! ============================================================================================
## SHARED COMPLEX CHARACTER, WALK, AND INTEGRAL HELPERS
============================================================================================ -/

section SharedHelpers

private lemma eReal_mul_nat (x : ℝ) (n : ℕ) : eReal ((n : ℝ) * x) = eReal x ^ n := by
  induction n with
  | zero => simp [eReal_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eReal_add, ih, pow_succ]

private lemma eReal_conj (x : ℝ) : starRingEnd ℂ (eReal x) = eReal (-x) := by
  have h1 : eReal x * eReal (-x) = 1 := by
    rw [← eReal_add, add_neg_cancel, eReal_zero]
  have h2 : eReal x * starRingEnd ℂ (eReal x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eReal]; norm_num
  have hne : eReal x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma eReal_half : eReal (1 / 2 : ℝ) = -1 := by
  unfold eReal
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma eReal_neg_half : eReal (-(1 / 2 : ℝ)) = -1 := by
  have h : -(1 / 2 : ℝ) = (1 / 2 : ℝ) + ((-1 : ℤ) : ℝ) := by push_cast; ring
  rw [h, eReal_add_int, eReal_half]

private lemma eReal_odd_half {k : ℤ} (hk : k % 2 = 1) : eReal ((k : ℝ) / 2) = -1 := by
  have hdiv : k = 2 * (k / 2) + 1 := by omega
  have harg : (k : ℝ) / 2 = (1 / 2 : ℝ) + ((k / 2 : ℤ) : ℝ) := by
    have hR : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  rw [harg, eReal_add_int, eReal_half]

private lemma eReal_div_ne_one_of_not_dvd {a : ℤ} {N : ℕ} (hN : 0 < N) (hd : ¬ ((N : ℤ) ∣ a)) :
    eReal ((a : ℝ) / (N : ℝ)) ≠ 1 := by
  intro h
  unfold eReal at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcast : (((a : ℝ) / (N : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * (((a : ℝ) / (N : ℝ) : ℝ) : ℂ)
        = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) := by push_cast; ring
  have hreal : (a : ℝ) / (N : ℝ) = (k : ℝ) := Complex.ofReal_injective hcast
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmulR : (a : ℝ) = (N : ℝ) * (k : ℝ) := by
    have := (div_eq_iff hNne).mp hreal
    linarith
  have hmulZ : a = (N : ℤ) * k := by exact_mod_cast hmulR
  exact hd ⟨k, hmulZ⟩

private lemma sum_range_eReal_div_eq_zero {a : ℤ} {N M : ℕ} (hN : 0 < N)
    (hd : ¬ ((N : ℤ) ∣ a)) (hNM : N ∣ M) :
    ∑ r ∈ Finset.range M, eReal ((r : ℝ) * ((a : ℝ) / (N : ℝ))) = 0 := by
  set ζ : ℂ := eReal ((a : ℝ) / (N : ℝ))
  have hζ_ne : ζ ≠ 1 := eReal_div_ne_one_of_not_dvd hN hd
  obtain ⟨q, hq⟩ := hNM
  have hζM : ζ ^ M = 1 := by
    rw [← eReal_mul_nat, hq, Nat.cast_mul]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (N : ℝ) * (q : ℝ) * ((a : ℝ) / (N : ℝ)) = ((q * a : ℤ) : ℝ) := by
      push_cast; field_simp [hNne]
    rw [harg]
    exact eReal_int (q * a)
  have hrew : ∑ r ∈ Finset.range M, eReal ((r : ℝ) * ((a : ℝ) / (N : ℝ))) =
      ∑ r ∈ Finset.range M, ζ ^ r :=
    Finset.sum_congr rfl fun r _ => eReal_mul_nat _ r
  rw [hrew]
  have hgeom := mul_geom_sum ζ M
  rw [hζM, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma norm_eReal_sub (x y : ℝ) :
    ‖eReal x - eReal y‖ = 2 * |Real.sin (Real.pi * (x - y))| := by
  have hsq : ‖eReal x - eReal y‖ ^ 2 = (2 * |Real.sin (Real.pi * (x - y))|) ^ 2 := by
    have hre : (eReal x - eReal y).re = Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y) := by
      unfold eReal
      have hx : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hy : 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hx, hy, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                 Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      ring
    have him : (eReal x - eReal y).im = Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y) := by
      unfold eReal
      have hx : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hy : 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hx, hy, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                 Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, zero_add]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, mul_pow, sq_abs]
    have hcos_sub : Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) +
        Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) =
        Real.cos (2 * Real.pi * (x - y)) := by
      rw [show 2 * Real.pi * (x - y) = 2 * Real.pi * x - 2 * Real.pi * y by ring, Real.cos_sub]
    have hdouble : Real.cos (2 * Real.pi * (x - y)) = 1 - 2 * Real.sin (Real.pi * (x - y)) ^ 2 := by
      rw [show 2 * Real.pi * (x - y) = 2 * (Real.pi * (x - y)) by ring, Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (x - y))
      linarith
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
    nlinarith
  have hnn1 : 0 ≤ ‖eReal x - eReal y‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (Real.pi * (x - y))| := by positivity
  nlinarith

private lemma norm_eReal_sub_le (x y : ℝ) :
    ‖eReal x - eReal y‖ ≤ 2 * Real.pi * |x - y| := by
  rw [norm_eReal_sub]
  have hsin : |Real.sin (Real.pi * (x - y))| ≤ |Real.pi * (x - y)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

private lemma continuous_eReal : Continuous eReal := by
  unfold eReal
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (S : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hps_nn (hfa.trans hfga)

private def walkInit {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool := fun i => w i.castSucc
private def walkTail {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool := fun i => w i.succ
private def walkSnoc {n : ℕ} (w : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool := Fin.snoc w b
private def walkCons {n : ℕ} (b : Bool) (w : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons b w

private lemma solPrefixCount_castSucc' {n : ℕ} (w : Fin (n + 1) → Bool) (a : Fin n) :
    solPrefixCount w a.castSucc = solPrefixCount (walkInit w) a := by
  unfold solPrefixCount walkInit
  refine Finset.card_bij (fun (b : Fin (n + 1)) hb =>
      ⟨b.val, by
        have hlt : b < a.castSucc := (Finset.mem_filter.mp hb).2.1
        have : b.val < a.val := hlt
        omega⟩) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
    simpa [Fin.castSucc] using hwb
  · intro b₁ _ b₂ _ heq
    exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
  · intro b hb
    obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
    refine ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hwb⟩, Fin.ext rfl⟩

private lemma solPrefixCount_last' {n : ℕ} (w : Fin (n + 1) → Bool) :
    solPrefixCount w (Fin.last n) = solWeight (walkInit w) := by
  unfold solPrefixCount solWeight walkInit
  refine Finset.card_bij (fun (b : Fin (n + 1)) hb =>
      ⟨b.val, by
        have hlt : b < Fin.last n := (Finset.mem_filter.mp hb).2.1
        exact hlt⟩) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_, _, hwb⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Fin.castSucc] using hwb
  · intro b₁ _ b₂ _ heq
    exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
  · intro b hb
    obtain ⟨_, hwb⟩ := Finset.mem_filter.mp hb
    refine ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last b, hwb⟩,
      Fin.ext rfl⟩

private lemma solWeight_snoc_decomp' {n : ℕ} (w : Fin (n + 1) → Bool) :
    solWeight w = solWeight (walkInit w) + (if w (Fin.last n) = true then 1 else 0) := by
  unfold solWeight walkInit
  have hcard : ∀ (S : Finset (Fin (n + 1))), S.card = ∑ a : Fin (n + 1), if a ∈ S then 1 else 0 :=
    fun S => by simp
  have hcard' : ∀ (S : Finset (Fin n)), S.card = ∑ a : Fin n, if a ∈ S then 1 else 0 :=
    fun S => by simp
  rw [hcard, hcard', Fin.sum_univ_castSucc]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma solE_snoc_decomp' {n : ℕ} (w : Fin (n + 1) → Bool) :
    solE (n + 1) w = 2 * solE n (walkInit w) +
      if w (Fin.last n) = true then 3 ^ solWeight (walkInit w) else 0 := by
  unfold solE
  rw [Fin.sum_univ_castSucc]
  have hlast : (if w (Fin.last n) = true then
      2 ^ (n + 1 - 1 - (Fin.last n).val) * 3 ^ solPrefixCount w (Fin.last n) else 0) =
      if w (Fin.last n) = true then 3 ^ solWeight (walkInit w) else 0 := by
    simp [solPrefixCount_last']
  have hpref : ∑ a : Fin n,
      (if w a.castSucc = true then
        2 ^ (n + 1 - 1 - a.castSucc.val) * 3 ^ solPrefixCount w a.castSucc else 0) =
      2 * ∑ a : Fin n,
        (if walkInit w a = true then 2 ^ (n - 1 - a.val) * 3 ^ solPrefixCount (walkInit w) a else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [solPrefixCount_castSucc']
    by_cases hwa : w a.castSucc = true
    · have hwa' : walkInit w a = true := hwa
      simp only [hwa, hwa', ↓reduceIte, Fin.val_castSucc]
      have hexp : n + 1 - 1 - a.val = (n - 1 - a.val) + 1 := by omega
      rw [hexp, pow_succ]; ring
    · have hwa' : walkInit w a ≠ true := hwa
      simp [hwa, hwa']
  rw [hlast, hpref]

private lemma solPrefixCount_succ' {n : ℕ} (w : Fin (n + 1) → Bool) (a : Fin n) :
    solPrefixCount w a.succ =
      solPrefixCount (walkTail w) a + (if w 0 = true then 1 else 0) := by
  unfold solPrefixCount walkTail
  have hcard : ∀ (S : Finset (Fin (n + 1))), S.card = ∑ b : Fin (n + 1), if b ∈ S then 1 else 0 :=
    fun S => by simp
  have hcard' : ∀ (S : Finset (Fin n)), S.card = ∑ b : Fin n, if b ∈ S then 1 else 0 :=
    fun S => by simp
  rw [hcard, hcard', Fin.sum_univ_succ]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pos, Fin.succ_lt_succ_iff]
  rw [add_comm]

private lemma solWeight_cons_decomp' {n : ℕ} (w : Fin (n + 1) → Bool) :
    solWeight w = (if w 0 = true then 1 else 0) + solWeight (walkTail w) := by
  unfold solWeight walkTail
  have hcard : ∀ (S : Finset (Fin (n + 1))), S.card = ∑ a : Fin (n + 1), if a ∈ S then 1 else 0 :=
    fun S => by simp
  have hcard' : ∀ (S : Finset (Fin n)), S.card = ∑ a : Fin n, if a ∈ S then 1 else 0 :=
    fun S => by simp
  rw [hcard, hcard', Fin.sum_univ_succ]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma solE_cons_decomp' {n : ℕ} (w : Fin (n + 1) → Bool) :
    solE (n + 1) w =
      if w 0 = true then 2 ^ n + 3 * solE n (walkTail w) else solE n (walkTail w) := by
  unfold solE
  rw [Fin.sum_univ_succ]
  have h0 : solPrefixCount w 0 = 0 := by
    unfold solPrefixCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ h
    exact (Fin.not_lt_zero b) h.1
  by_cases hw0 : w 0 = true
  · simp only [hw0, ↓reduceIte, h0, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, pow_zero, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [solPrefixCount_succ', hw0]
    by_cases hwa : w a.succ = true
    · have hwa' : walkTail w a = true := hwa
      simp only [hwa, hwa', ↓reduceIte, Fin.val_succ]
      have hexp : n - (a.val + 1) = n - 1 - a.val := by omega
      rw [hexp, pow_succ]; ring
    · have hwa' : walkTail w a ≠ true := hwa
      simp [hwa, hwa']
  · have hw0f : w 0 = false := Bool.eq_false_iff.mpr hw0
    simp only [hw0f, Bool.false_eq_true, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [solPrefixCount_succ']
    by_cases hwa : w a.succ = true
    · have hwa' : walkTail w a = true := hwa
      simp only [hw0f, Bool.false_eq_true, hwa, hwa', ↓reduceIte, add_zero, Fin.val_succ, Nat.add_sub_cancel]
      have hexp : n - (a.val + 1) = n - 1 - a.val := by omega
      rw [hexp]
    · have hwa' : walkTail w a ≠ true := hwa
      simp [hwa, hwa']

private lemma walkInit_snoc' {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    walkInit (walkSnoc w b) = w := by ext i; simp [walkInit, walkSnoc, Fin.snoc_castSucc]

private lemma walkSnoc_last' {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    walkSnoc w b (Fin.last n) = b := by simp [walkSnoc, Fin.snoc_last]

private lemma walkTail_cons' {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    walkTail (walkCons b w) = w := by ext i; simp [walkTail, walkCons]

private lemma walkCons_zero' {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    walkCons b w 0 = b := by simp [walkCons]

private lemma walk_eq_snoc' {n : ℕ} (w : Fin (n + 1) → Bool) :
    w = walkSnoc (walkInit w) (w (Fin.last n)) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [walkSnoc]
  · intro j; simp [walkSnoc, walkInit]

private lemma walk_eq_cons' {n : ℕ} (w : Fin (n + 1) → Bool) :
    w = walkCons (w 0) (walkTail w) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [walkCons]
  · intro j; simp [walkCons, walkTail]

private lemma solWeight_le' (n : ℕ) (w : Fin n → Bool) : solWeight w ≤ n := by
  unfold solWeight
  calc (Finset.univ.filter fun a : Fin n => w a = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

private lemma card_solWeight_eq (n s : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool => solWeight w = s).card = Nat.choose n s := by
  have hbij : (Finset.univ.filter fun w : Fin n → Bool => solWeight w = s).card =
      (Finset.powersetCard s (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun i : Fin n => w i = true) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ heq
      ext i
      have hiff : w₁ i = true ↔ w₂ i = true := by
        have hmem := Finset.ext_iff.mp heq i
        simpa using hmem
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine ⟨fun i => decide (i ∈ T), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold solWeight
        have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ T) = true) = T := by
          ext i; simp
        rw [hfilt, hT.2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma intervalIntegrable_half_left {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 1) :
    IntervalIntegrable (fun θ => F (θ / 2)) volume 0 1 := by
  have hF1 : IntervalIntegrable F volume 0 (1 / 2) :=
    hF.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)))
  have hmul := hF1.comp_mul_left (c := (1 / 2 : ℝ))
  have ha : (0 : ℝ) / (1 / 2 : ℝ) = 0 := by norm_num
  have hb : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
  rw [ha, hb] at hmul
  have heq : (fun x : ℝ => F (1 / 2 * x)) = fun θ : ℝ => F (θ / 2) := by
    ext θ; congr 1; ring
  rwa [heq] at hmul

private lemma intervalIntegrable_half_right {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 1) :
    IntervalIntegrable (fun θ => F ((θ + 1) / 2)) volume 0 1 := by
  have hF2 : IntervalIntegrable F volume (1 / 2) 1 :=
    hF.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)) Set.right_mem_uIcc)
  have hshift : IntervalIntegrable (fun x => F (x + 1 / 2)) volume 0 (1 / 2) := by
    have := hF2.comp_add_right (1 / 2 : ℝ)
    convert this using 1 <;> norm_num
  have hmul := hshift.comp_mul_left (c := (1 / 2 : ℝ))
  have ha : (0 : ℝ) / (1 / 2 : ℝ) = 0 := by norm_num
  have hb : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
  rw [ha, hb] at hmul
  have heq : (fun x : ℝ => F (1 / 2 * x + 1 / 2)) = fun θ : ℝ => F ((θ + 1) / 2) := by
    ext θ; congr 1; ring
  rwa [heq] at hmul

private lemma intervalIntegral_halving_avg (F : ℝ → ℝ)
    (hF : IntervalIntegrable F volume 0 1) :
    ∫ ψ in (0 : ℝ)..1, F ψ =
      ∫ θ in (0 : ℝ)..1, (1 / 2 : ℝ) * (F (θ / 2) + F ((θ + 1) / 2)) := by
  have hF1 : IntervalIntegrable F volume 0 (1 / 2) :=
    hF.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)))
  have hF2 : IntervalIntegrable F volume (1 / 2) 1 :=
    hF.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)) Set.right_mem_uIcc)
  have hsplit : ∫ ψ in (0 : ℝ)..1, F ψ =
      (∫ ψ in (0 : ℝ)..(1 / 2), F ψ) + (∫ ψ in (1 / 2 : ℝ)..1, F ψ) :=
    (intervalIntegral.integral_add_adjacent_intervals hF1 hF2).symm
  have hleft : ∫ ψ in (0 : ℝ)..(1 / 2), F ψ =
      ∫ θ in (0 : ℝ)..1, (1 / 2 : ℝ) * F (θ / 2) := by
    have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ))
      (f := F) (by norm_num)
    simp only [zero_div, smul_eq_mul] at hcomp
    rw [intervalIntegral.integral_const_mul]
    linarith
  have hright : ∫ ψ in (1 / 2 : ℝ)..1, F ψ =
      ∫ θ in (0 : ℝ)..1, (1 / 2 : ℝ) * F ((θ + 1) / 2) := by
    have hshift := intervalIntegral.integral_comp_add_right F (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    have h0 : (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h0, h1] at hshift
    rw [← hshift]
    have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ))
      (f := fun x => F (x + 1 / 2)) (by norm_num)
    simp only [zero_div, smul_eq_mul] at hcomp
    have heq : (fun θ : ℝ => F (θ / 2 + 1 / 2)) = fun θ : ℝ => F ((θ + 1) / 2) := by
      ext θ; congr 1; ring
    rw [heq] at hcomp
    rw [intervalIntegral.integral_const_mul]
    linarith
  have hint1 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * F (θ / 2)) volume 0 1 :=
    (intervalIntegrable_half_left hF).const_mul (1 / 2)
  have hint2 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * F ((θ + 1) / 2)) volume 0 1 :=
    (intervalIntegrable_half_right hF).const_mul (1 / 2)
  rw [hsplit, hleft, hright, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun θ _ => by ring

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {C : ℝ}
    (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume := by
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by simp
    have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioc (0 : ℝ) 1) volume :=
      integrableOn_const hfin.ne
    exact hconst.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hint

end SharedHelpers

/-! ============================================================================================
## PILLAR 1: True-`G_∞` `SOL` Supermartingale QV Bridge, Exact Dual Recurrences,
## `3`-Adic Triangle Cancellation, `3`-Lacunary Sub-Gaussian MGF, & Convex-Mixture Barrier
============================================================================================ -/

section Pillar1SOLSupermartingaleAndRecurrences

/-- Weight-`s` walk character sum `P_{n, s}(ψ) = ∑_{|w| = s} e(-ψ · Ẽ_n(w))`. -/
noncomputable def solP (n s : ℕ) (ψ : ℝ) : ℂ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s),
    eReal (-(ψ * (solE n w : ℝ)))

/-- Normalized `SOL` state vector `v_{n, s}^{(u)}(ψ) = (1 + ‖u‖²)^{-n/2} u^s P_{n, s}(ψ)`. -/
noncomputable def solVec (n : ℕ) (u : ℂ) (ψ : ℝ) (s : ℕ) : ℂ :=
  (((solNormScale n u)⁻¹ : ℝ) : ℂ) * u ^ s * solP n s ψ

/-- Exact `SOL` scalar probability density `f_n^{(u)}(ψ) = ‖v_n^{(u)}(ψ)‖_2^2`. -/
noncomputable def solDensity (n : ℕ) (u : ℂ) (ψ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), ‖solVec n u ψ s‖ ^ 2

/-- Normalized unit vector `v̂_{n, s}^{(u)}(ψ) = v_{n, s}^{(u)}(ψ) / √(f_n^{(u)}(ψ))`
    (zero when `f_n^{(u)}(ψ) = 0`). -/
noncomputable def solUnitVec (n : ℕ) (u : ℂ) (ψ : ℝ) (s : ℕ) : ℂ :=
  if solDensity n u ψ = 0 then 0
  else (((Real.sqrt (solDensity n u ψ))⁻¹ : ℝ) : ℂ) * solVec n u ψ s

/-- Scale-invariant normalized step-asymmetry `Δ_k^{(u)}(θ)` (`Wave 263C` `(1.2)`). -/
noncomputable def solDelta (k : ℕ) (u : ℂ) (θ : ℝ) : ℝ :=
  if k = 0 then 0
  else (2 / (1 + ‖u‖ ^ 2)) *
    (∑ s ∈ Finset.Ico 1 k,
      u * eReal (-((3 : ℝ) ^ (s - 1) * θ)) *
        starRingEnd ℂ (solUnitVec (k - 1) u (2 * θ) s) *
        solUnitVec (k - 1) u (2 * θ) (s - 1)).re

/-- Cumulative quadratic variation `S_n^{(u)}(ψ) = ∑_{k=1}^n Δ_k^{(u)}(2^{n-k} ψ)²`. -/
noncomputable def solQV (n : ℕ) (u : ℂ) (ψ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (solDelta (j + 1) u ((2 : ℝ) ^ (n - 1 - j) * ψ)) ^ 2

/-- Supermartingale `Z_n^{(u, q)}(ψ) = (f_n^{(u)}(ψ))^q · exp(q(1-q)/2 · S_n^{(u)}(ψ))`. -/
noncomputable def solSupermart (n : ℕ) (u : ℂ) (q : ℝ) (ψ : ℝ) : ℝ :=
  (solDensity n u ψ) ^ q * Real.exp (q * (1 - q) / 2 * solQV n u ψ)

/-- Convex mixture density `f̃_n^{(u)}(ψ) = 1/2 + 1/2 · f_n^{(u)}(ψ)`. -/
noncomputable def solMixDensity (n : ℕ) (u : ℂ) (ψ : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (1 / 2 : ℝ) * solDensity n u ψ

private lemma solP_gt_eq_zero (n s : ℕ) (hs : n < s) (ψ : ℝ) : solP n s ψ = 0 := by
  unfold solP
  have hemp : Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _
    have := solWeight_le' n w
    omega
  rw [hemp, Finset.sum_empty]

private lemma solVec_gt_eq_zero (n s : ℕ) (hs : n < s) (u : ℂ) (ψ : ℝ) :
    solVec n u ψ s = 0 := by
  unfold solVec
  rw [solP_gt_eq_zero n s hs ψ, mul_zero]

private lemma solP_zero_zero (ψ : ℝ) : solP 0 0 ψ = 1 := by
  unfold solP
  have huniq : Finset.univ.filter (fun w : Fin 0 → Bool => solWeight w = 0) = {Fin.elim0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext i; exact i.elim0
    · intro hw; subst hw; simp [solWeight]
  rw [huniq, Finset.sum_singleton]
  simp [solE, eReal_zero]

private lemma solDensity_zero (u : ℂ) (ψ : ℝ) : solDensity 0 u ψ = 1 := by
  unfold solDensity solVec solNormScale
  simp [solP_zero_zero]

private lemma solDensity_nonneg (n : ℕ) (u : ℂ) (ψ : ℝ) : 0 ≤ solDensity n u ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma solP_add_one (n s : ℕ) (ψ : ℝ) : solP n s (ψ + 1) = solP n s ψ := by
  unfold solP
  refine Finset.sum_congr rfl fun w _ => ?_
  have harg : -((ψ + 1) * (solE n w : ℝ)) = -(ψ * (solE n w : ℝ)) + ((-(solE n w : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, eReal_add_int]

private lemma solVec_add_one (n : ℕ) (u : ℂ) (ψ : ℝ) (s : ℕ) :
    solVec n u (ψ + 1) s = solVec n u ψ s := by
  unfold solVec; rw [solP_add_one]

private lemma solDensity_add_one (n : ℕ) (u : ℂ) (ψ : ℝ) :
    solDensity n u (ψ + 1) = solDensity n u ψ := by
  unfold solDensity
  exact Finset.sum_congr rfl fun s _ => by rw [solVec_add_one]

private lemma solUnitVec_add_one (n : ℕ) (u : ℂ) (ψ : ℝ) (s : ℕ) :
    solUnitVec n u (ψ + 1) s = solUnitVec n u ψ s := by
  unfold solUnitVec
  rw [solDensity_add_one, solVec_add_one]

private lemma solDelta_add_one (k : ℕ) (u : ℂ) (θ : ℝ) :
    solDelta k u (θ + 1) = solDelta k u θ := by
  unfold solDelta
  split_ifs with hk
  · rfl
  · refine congrArg ((2 / (1 + ‖u‖ ^ 2)) * ·) (congrArg Complex.re ?_)
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : 2 * (θ + 1) = (2 * θ + 1) + 1 := by ring
    have he : eReal (-((3 : ℝ) ^ (s - 1) * (θ + 1))) = eReal (-((3 : ℝ) ^ (s - 1) * θ)) := by
      have harg : -((3 : ℝ) ^ (s - 1) * (θ + 1)) =
          -((3 : ℝ) ^ (s - 1) * θ) + ((-((3 ^ (s - 1) : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [harg, eReal_add_int]
    rw [he, h2, solUnitVec_add_one, solUnitVec_add_one, solUnitVec_add_one, solUnitVec_add_one]

private lemma solDelta_add_nat (k : ℕ) (u : ℂ) (θ : ℝ) (m : ℕ) :
    solDelta k u (θ + (m : ℝ)) = solDelta k u θ := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, solDelta_add_one, ih]

private lemma solQV_add_one (n : ℕ) (u : ℂ) (ψ : ℝ) :
    solQV n u (ψ + 1) = solQV n u ψ := by
  unfold solQV
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : (2 : ℝ) ^ (n - 1 - j) * (ψ + 1) =
      (2 : ℝ) ^ (n - 1 - j) * ψ + ((2 ^ (n - 1 - j) : ℕ) : ℝ) := by push_cast; ring
  rw [harg, solDelta_add_nat]

private lemma solSupermart_add_one (n : ℕ) (u : ℂ) (q : ℝ) (ψ : ℝ) :
    solSupermart n u q (ψ + 1) = solSupermart n u q ψ := by
  unfold solSupermart
  rw [solDensity_add_one, solQV_add_one]

private lemma solP_last_bit_recurrence (n s : ℕ) (θ : ℝ) :
    solP (n + 1) s θ =
      solP n s (2 * θ) +
        if 1 ≤ s then eReal (-((3 : ℝ) ^ (s - 1) * θ)) * solP n (s - 1) (2 * θ) else 0 := by
  unfold solP
  set W := Finset.univ.filter (fun w : Fin (n + 1) → Bool => solWeight w = s)
  set W0 := W.filter (fun w => w (Fin.last n) = false)
  set W1 := W.filter (fun w => w (Fin.last n) = true)
  have hpart : W = W0 ∪ W1 := by
    ext w; simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw; cases h : w (Fin.last n) <;> simp [hw]
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint W0 W1 := by
    rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; cases h2
  rw [hpart, Finset.sum_union hdisj]
  have hsum0 : ∑ w ∈ W0, eReal (-(θ * (solE (n + 1) w : ℝ))) =
      ∑ w' ∈ Finset.univ.filter (fun w' : Fin n → Bool => solWeight w' = s),
        eReal (-(2 * θ * (solE n w' : ℝ))) := by
    refine Finset.sum_bij (fun w _ => walkInit w) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hW, hlast⟩ := Finset.mem_filter.mp hw
      have hwt : solWeight w = s := (Finset.mem_filter.mp hW).2
      have hd := solWeight_snoc_decomp' w
      rw [hlast] at hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwt.symm.trans hd |>.symm⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      rw [walk_eq_snoc' w₁, walk_eq_snoc' w₂, h1, h2, heq]
    · intro w' hw'
      have hwt' : solWeight w' = s := (Finset.mem_filter.mp hw').2
      refine ⟨walkSnoc w' false, ?_, walkInit_snoc' w' false⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkSnoc_last' w' false⟩
      rw [solWeight_snoc_decomp', walkInit_snoc', walkSnoc_last']; simpa using hwt'
    · intro w hw
      have hlast : w (Fin.last n) = false := (Finset.mem_filter.mp hw).2
      rw [solE_snoc_decomp' w, hlast]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat]
      congr 1; ring
  have hsum1 : ∑ w ∈ W1, eReal (-(θ * (solE (n + 1) w : ℝ))) =
      if 1 ≤ s then
        eReal (-((3 : ℝ) ^ (s - 1) * θ)) *
          ∑ w' ∈ Finset.univ.filter (fun w' : Fin n → Bool => solWeight w' = s - 1),
            eReal (-(2 * θ * (solE n w' : ℝ)))
      else 0 := by
    by_cases hs : 1 ≤ s
    · simp only [hs, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_bij (fun w _ => walkInit w) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hW, hlast⟩ := Finset.mem_filter.mp hw
        have hwt : solWeight w = s := (Finset.mem_filter.mp hW).2
        have hd := solWeight_snoc_decomp' w
        rw [hlast] at hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [↓reduceIte] at hd; omega
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        rw [walk_eq_snoc' w₁, walk_eq_snoc' w₂, h1, h2, heq]
      · intro w' hw'
        have hwt' : solWeight w' = s - 1 := (Finset.mem_filter.mp hw').2
        refine ⟨walkSnoc w' true, ?_, walkInit_snoc' w' true⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkSnoc_last' w' true⟩
        rw [solWeight_snoc_decomp', walkInit_snoc', walkSnoc_last']; simp only [↓reduceIte]; omega
      · intro w hw
        obtain ⟨hW, hlast⟩ := Finset.mem_filter.mp hw
        have hwt : solWeight w = s := (Finset.mem_filter.mp hW).2
        have hwt_init : solWeight (walkInit w) = s - 1 := by
          have hd := solWeight_snoc_decomp' w; rw [hlast] at hd; simp only [↓reduceIte] at hd; omega
        rw [solE_snoc_decomp' w, hlast, hwt_init]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        rw [← eReal_add]; congr 1; ring
    · simp only [hs, ↓reduceIte]
      have hemp : W1 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hW hlast
        have hwt : solWeight w = s := (Finset.mem_filter.mp hW).2
        have hd := solWeight_snoc_decomp' w
        rw [hlast] at hd; simp only [↓reduceIte] at hd; omega
      rw [hemp, Finset.sum_empty]
  rw [hsum0, hsum1]

private lemma solVec_last_bit_recurrence (n : ℕ) (u : ℂ) (θ : ℝ) (s : ℕ) :
    solVec (n + 1) u θ s =
      (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        (solVec n u (2 * θ) s +
          if 1 ≤ s then u * eReal (-((3 : ℝ) ^ (s - 1) * θ)) * solVec n u (2 * θ) (s - 1) else 0) := by
  unfold solVec solNormScale
  rw [pow_succ, mul_inv, Complex.ofReal_mul, solP_last_bit_recurrence]
  by_cases hs : 1 ≤ s
  · simp only [hs, ↓reduceIte]
    have hpow : u ^ s = u * u ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
    rw [mul_add, hpow]; ring
  · simp only [hs, ↓reduceIte, add_zero]; ring

private lemma norm_sq_add_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re := by
  have h1 : (((‖a + b‖ ^ 2 : ℝ)) : ℂ) = (a + b) * starRingEnd ℂ (a + b) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (((‖a‖ ^ 2 : ℝ)) : ℂ) = a * starRingEnd ℂ a := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : (((‖b‖ ^ 2 : ℝ)) : ℂ) = b * starRingEnd ℂ b := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ((a + b) * starRingEnd ℂ (a + b)).re =
      (a * starRingEnd ℂ a).re + (b * starRingEnd ℂ b).re +
        (a * starRingEnd ℂ b).re + (b * starRingEnd ℂ a).re := by
    rw [map_add]
    have hexp : (a + b) * (starRingEnd ℂ a + starRingEnd ℂ b) =
        a * starRingEnd ℂ a + b * starRingEnd ℂ b + a * starRingEnd ℂ b + b * starRingEnd ℂ a := by
      ring
    rw [hexp]
    simp only [Complex.add_re]
  have hconj : (a * starRingEnd ℂ b).re = (starRingEnd ℂ a * b).re := by
    have : starRingEnd ℂ (a * starRingEnd ℂ b) = starRingEnd ℂ a * b := by
      rw [map_mul, Complex.conj_conj]
    rw [← this, Complex.conj_re]
  have hcomm : (b * starRingEnd ℂ a).re = (starRingEnd ℂ a * b).re := by rw [mul_comm]
  have hLHS : (((‖a + b‖ ^ 2 : ℝ)) : ℂ).re = ‖a + b‖ ^ 2 := Complex.ofReal_re _
  have hA : (((‖a‖ ^ 2 : ℝ)) : ℂ).re = ‖a‖ ^ 2 := Complex.ofReal_re _
  have hB : (((‖b‖ ^ 2 : ℝ)) : ℂ).re = ‖b‖ ^ 2 := Complex.ofReal_re _
  rw [← hLHS, h1, hre, ← h2, ← h3, hA, hB, hconj, hcomm]
  ring

private lemma solUnitVec_norm_sq_sum (n : ℕ) (u : ℂ) (ψ : ℝ) :
    ∑ s ∈ Finset.range (n + 1), ‖solUnitVec n u ψ s‖ ^ 2 =
      if solDensity n u ψ = 0 then 0 else 1 := by
  unfold solUnitVec
  by_cases h0 : solDensity n u ψ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < solDensity n u ψ := lt_of_le_of_ne (solDensity_nonneg n u ψ) (Ne.symm h0)
    have hsqrt_pos : 0 < Real.sqrt (solDensity n u ψ) := Real.sqrt_pos.mpr hpos
    have hterm : ∀ s : ℕ,
        ‖(((Real.sqrt (solDensity n u ψ))⁻¹ : ℝ) : ℂ) * solVec n u ψ s‖ ^ 2 =
        (solDensity n u ψ)⁻¹ * ‖solVec n u ψ s‖ ^ 2 := fun s => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hsqrt_pos), inv_pow, Real.sq_sqrt hpos.le]
    simp_rw [hterm, ← Finset.mul_sum]
    change (solDensity n u ψ)⁻¹ * solDensity n u ψ = 1
    exact inv_mul_cancel₀ h0

/-- **Theorem 1 (`theorem_sol_product_martingale_and_antipodal_symmetry`):**
    Exact antipodal symmetry, scale-invariant step bound, 1-step multiplicative law,
    and exact product-martingale representation (`Wave 263C` Theorem 1(1), `(1.3)`):
    for EVERY `n : ℕ`, `k ≥ 1`, `u : ℂ`, and `ψ θ : ℝ`:
    1. `solDelta k u (θ + 1 / 2) = -solDelta k u θ`,
    2. `|solDelta k u θ| ≤ 2 * ‖u‖ / (1 + ‖u‖ ^ 2)` and `|solDelta k u θ| ≤ 1`,
    3. `solDensity k u θ = solDensity (k - 1) u (2 * θ) * (1 + solDelta k u θ)`,
    4. `solDensity n u ψ = ∏ j ∈ Finset.range n, (1 + solDelta (j + 1) u (2^{n-1-j} * ψ))`. -/
theorem theorem_sol_product_martingale_and_antipodal_symmetry
    (n k : ℕ) (hk : 1 ≤ k) (u : ℂ) (ψ θ : ℝ) :
    solDelta k u (θ + 1 / 2) = -solDelta k u θ ∧
    |solDelta k u θ| ≤ 2 * ‖u‖ / (1 + ‖u‖ ^ 2) ∧
    |solDelta k u θ| ≤ 1 ∧
    solDensity k u θ = solDensity (k - 1) u (2 * θ) * (1 + solDelta k u θ) ∧
    solDensity n u ψ =
      ∏ j ∈ Finset.range n, (1 + solDelta (j + 1) u ((2 : ℝ) ^ (n - 1 - j) * ψ)) := by
  have hanti : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, solDelta m u (x + 1 / 2) = -solDelta m u x := by
    intro m hm x
    have hm0 : m ≠ 0 := by omega
    unfold solDelta
    simp only [hm0, ↓reduceIte]
    have h2 : 2 * (x + 1 / 2) = 2 * x + 1 := by ring
    have hsum :
        (∑ s ∈ Finset.Ico 1 m,
          u * eReal (-((3 : ℝ) ^ (s - 1) * (x + 1 / 2))) *
            starRingEnd ℂ (solUnitVec (m - 1) u (2 * (x + 1 / 2)) s) *
            solUnitVec (m - 1) u (2 * (x + 1 / 2)) (s - 1)) =
        -(∑ s ∈ Finset.Ico 1 m,
          u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
            starRingEnd ℂ (solUnitVec (m - 1) u (2 * x) s) *
            solUnitVec (m - 1) u (2 * x) (s - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h2, solUnitVec_add_one, solUnitVec_add_one]
      have h3odd : ((3 ^ (s - 1) : ℕ) : ℤ) % 2 = 1 := by
        have : Odd (3 ^ (s - 1)) := (by decide : Odd 3).pow
        exact_mod_cast Nat.odd_iff.mp this
      have hneg_odd : (-((3 ^ (s - 1) : ℕ) : ℤ)) % 2 = 1 := by omega
      have he : eReal (-((3 : ℝ) ^ (s - 1) * (x + 1 / 2))) = -eReal (-((3 : ℝ) ^ (s - 1) * x)) := by
        set k3 : ℤ := -((3 ^ (s - 1) : ℕ) : ℤ)
        have harg : -((3 : ℝ) ^ (s - 1) * (x + 1 / 2)) =
            -((3 : ℝ) ^ (s - 1) * x) + (k3 : ℝ) / 2 := by
          dsimp [k3]; push_cast; ring
        rw [harg, eReal_add, eReal_odd_half hneg_odd]; ring
      rw [he]; ring
    rw [hsum, Complex.neg_re]; ring
  have hbound : ∀ m : ℕ, ∀ x : ℝ, |solDelta m u x| ≤ 2 * ‖u‖ / (1 + ‖u‖ ^ 2) := by
    intro m x
    unfold solDelta
    split_ifs with hm
    · simp only [abs_zero]; positivity
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (1 + ‖u‖ ^ 2))]
      have hre_le : |(∑ s ∈ Finset.Ico 1 m,
          u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
            starRingEnd ℂ (solUnitVec (m - 1) u (2 * x) s) *
            solUnitVec (m - 1) u (2 * x) (s - 1)).re| ≤
          ‖u‖ * ∑ s ∈ Finset.Ico 1 m,
            ‖solUnitVec (m - 1) u (2 * x) s‖ * ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖ := by
        calc _ ≤ ‖∑ s ∈ Finset.Ico 1 m,
              u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                starRingEnd ℂ (solUnitVec (m - 1) u (2 * x) s) *
                solUnitVec (m - 1) u (2 * x) (s - 1)‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ s ∈ Finset.Ico 1 m,
              ‖u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                starRingEnd ℂ (solUnitVec (m - 1) u (2 * x) s) *
                solUnitVec (m - 1) u (2 * x) (s - 1)‖ := norm_sum_le _ _
          _ = ‖u‖ * ∑ s ∈ Finset.Ico 1 m,
              ‖solUnitVec (m - 1) u (2 * x) s‖ * ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [norm_mul, norm_eReal, mul_one, Complex.norm_conj]
              ring
      have hcs_le : ∑ s ∈ Finset.Ico 1 m,
            ‖solUnitVec (m - 1) u (2 * x) s‖ * ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖ ≤ 1 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 m)
          (fun s => ‖solUnitVec (m - 1) u (2 * x) s‖)
          (fun s => ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖)
        have hsumA : ∑ s ∈ Finset.Ico 1 m, ‖solUnitVec (m - 1) u (2 * x) s‖ ^ 2 ≤ 1 := by
          have hsub : Finset.Ico 1 m ⊆ Finset.range ((m - 1) + 1) := by
            intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
          calc ∑ s ∈ Finset.Ico 1 m, ‖solUnitVec (m - 1) u (2 * x) s‖ ^ 2
              ≤ ∑ s ∈ Finset.range ((m - 1) + 1), ‖solUnitVec (m - 1) u (2 * x) s‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
            _ ≤ 1 := by rw [solUnitVec_norm_sq_sum]; split_ifs <;> norm_num
        have hsumB : ∑ s ∈ Finset.Ico 1 m, ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖ ^ 2 ≤ 1 := by
          have hshift : ∑ s ∈ Finset.Ico 1 m, ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖ ^ 2 =
              ∑ t ∈ Finset.range (m - 1), ‖solUnitVec (m - 1) u (2 * x) t‖ ^ 2 := by
            refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
            · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
            · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Ico] at hs₁ hs₂; omega
            · intro t ht; refine ⟨t + 1, ?_, by omega⟩
              simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
            · intro s _; rfl
          rw [hshift]
          have hsub : Finset.range (m - 1) ⊆ Finset.range ((m - 1) + 1) :=
            Finset.range_mono (Nat.le_succ _)
          calc ∑ t ∈ Finset.range (m - 1), ‖solUnitVec (m - 1) u (2 * x) t‖ ^ 2
              ≤ ∑ t ∈ Finset.range ((m - 1) + 1), ‖solUnitVec (m - 1) u (2 * x) t‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
            _ ≤ 1 := by rw [solUnitVec_norm_sq_sum]; split_ifs <;> norm_num
        have hsq_le : (∑ s ∈ Finset.Ico 1 m,
            ‖solUnitVec (m - 1) u (2 * x) s‖ * ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖) ^ 2 ≤ 1 :=
          hcs.trans (by nlinarith [Finset.sum_nonneg (s := Finset.Ico 1 m) (f := fun s => ‖solUnitVec (m - 1) u (2 * x) s‖ ^ 2) (fun _ _ => sq_nonneg _)])
        have hnn : 0 ≤ ∑ s ∈ Finset.Ico 1 m,
            ‖solUnitVec (m - 1) u (2 * x) s‖ * ‖solUnitVec (m - 1) u (2 * x) (s - 1)‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith
      have hmul : (2 / (1 + ‖u‖ ^ 2)) *
          |(∑ s ∈ Finset.Ico 1 m,
            u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
              starRingEnd ℂ (solUnitVec (m - 1) u (2 * x) s) *
              solUnitVec (m - 1) u (2 * x) (s - 1)).re| ≤
          (2 / (1 + ‖u‖ ^ 2)) * (‖u‖ * 1) :=
        mul_le_mul_of_nonneg_left (hre_le.trans (mul_le_mul_of_nonneg_left hcs_le (norm_nonneg u)))
          (by positivity)
      calc _ ≤ (2 / (1 + ‖u‖ ^ 2)) * (‖u‖ * 1) := hmul
        _ = 2 * ‖u‖ / (1 + ‖u‖ ^ 2) := by ring
  have h2u_le_one : 2 * ‖u‖ / (1 + ‖u‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 1 + ‖u‖ ^ 2)]
    nlinarith [sq_nonneg (1 - ‖u‖)]
  have hstep : ∀ m : ℕ, ∀ x : ℝ,
      solDensity (m + 1) u x = solDensity m u (2 * x) * (1 + solDelta (m + 1) u x) := by
    intro m x
    have hden_pos : (0 : ℝ) < 1 + ‖u‖ ^ 2 := by positivity
    have hsqrt_sq : (Real.sqrt (1 + ‖u‖ ^ 2)) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt hden_pos.le
    -- Expand `solDensity (m + 1) u x` via `solVec_last_bit_recurrence`.
    have hexpand : solDensity (m + 1) u x =
        (1 + ‖u‖ ^ 2)⁻¹ *
          ((∑ s ∈ Finset.range (m + 2), ‖solVec m u (2 * x) s‖ ^ 2) +
           (∑ s ∈ Finset.range (m + 2),
              if 1 ≤ s then ‖u‖ ^ 2 * ‖solVec m u (2 * x) (s - 1)‖ ^ 2 else 0) +
           2 * (∑ s ∈ Finset.Ico 1 (m + 1),
              u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                starRingEnd ℂ (solVec m u (2 * x) s) *
                solVec m u (2 * x) (s - 1)).re) := by
      unfold solDensity
      have hterm : ∀ s ∈ Finset.range (m + 2),
          ‖solVec (m + 1) u x s‖ ^ 2 =
          (1 + ‖u‖ ^ 2)⁻¹ *
            (‖solVec m u (2 * x) s‖ ^ 2 +
             (if 1 ≤ s then ‖u‖ ^ 2 * ‖solVec m u (2 * x) (s - 1)‖ ^ 2 else 0) +
             2 * (if 1 ≤ s then
                    (u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                      starRingEnd ℂ (solVec m u (2 * x) s) *
                      solVec m u (2 * x) (s - 1)).re
                  else 0)) := by
        intro s _
        rw [solVec_last_bit_recurrence, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hden_pos)), inv_pow, hsqrt_sq,
            norm_sq_add_complex]
        congr 1
        by_cases hs : 1 ≤ s
        · simp only [hs, ↓reduceIte, norm_mul, norm_eReal, mul_one, mul_pow]
          congr 2; congr 1; ring
        · simp only [hs, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
            Complex.zero_re]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      rw [Complex.re_sum]
      have hrange : Finset.range (m + 2) = {0} ∪ Finset.Ico 1 (m + 1) ∪ {m + 1} := by
        ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_union, Finset.sum_union]
      · simp only [Finset.sum_singleton]
        have h0 : ¬ (1 ≤ 0) := by decide
        have hlast : solVec m u (2 * x) (m + 1) = 0 := solVec_gt_eq_zero m (m + 1) (by omega) u (2 * x)
        simp only [h0, ↓reduceIte, zero_add, Nat.le_add_left, hlast, map_zero, mul_zero, zero_mul,
                   Complex.zero_re, add_zero]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        simp [hs1]
      · rw [Finset.disjoint_singleton_left]; simp
      · rw [Finset.disjoint_singleton_right]; simp
    have hsumA : ∑ s ∈ Finset.range (m + 2), ‖solVec m u (2 * x) s‖ ^ 2 = solDensity m u (2 * x) := by
      rw [Finset.sum_range_succ, solVec_gt_eq_zero m (m + 1) (by omega), norm_zero,
          zero_pow (by decide : 2 ≠ 0), add_zero]
      rfl
    have hsumB : (∑ s ∈ Finset.range (m + 2),
          if 1 ≤ s then ‖u‖ ^ 2 * ‖solVec m u (2 * x) (s - 1)‖ ^ 2 else 0) =
        ‖u‖ ^ 2 * solDensity m u (2 * x) := by
      rw [Finset.sum_range_succ']
      have h0 : ¬ (1 ≤ 0) := by decide
      simp only [h0, ↓reduceIte, add_zero, Nat.le_add_left, Nat.add_sub_cancel]
      rw [← Finset.mul_sum]; rfl
    rw [hexpand, hsumA, hsumB]
    by_cases hf0 : solDensity m u (2 * x) = 0
    · have hall0 : ∀ s ∈ Finset.range (m + 1), solVec m u (2 * x) s = 0 := by
        intro s hs
        have hle : ‖solVec m u (2 * x) s‖ ^ 2 ≤ solDensity m u (2 * x) :=
          Finset.single_le_sum (f := fun t => ‖solVec m u (2 * x) t‖ ^ 2)
            (fun _ _ => sq_nonneg _) hs
        have hsq0 : ‖solVec m u (2 * x) s‖ ^ 2 = 0 := by linarith [sq_nonneg ‖solVec m u (2 * x) s‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hcross0 : (∑ s ∈ Finset.Ico 1 (m + 1),
          u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
            starRingEnd ℂ (solVec m u (2 * x) s) *
            solVec m u (2 * x) (s - 1)) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs' : s ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
        rw [hall0 s hs', map_zero, mul_zero, zero_mul]
      rw [hf0, hcross0, Complex.zero_re]
      ring
    · have hf_pos : 0 < solDensity m u (2 * x) :=
        lt_of_le_of_ne (solDensity_nonneg m u (2 * x)) (Ne.symm hf0)
      have hcross_eq :
          (∑ s ∈ Finset.Ico 1 (m + 1),
            u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
              starRingEnd ℂ (solUnitVec m u (2 * x) s) *
              solUnitVec m u (2 * x) (s - 1)).re =
          (solDensity m u (2 * x))⁻¹ *
            (∑ s ∈ Finset.Ico 1 (m + 1),
              u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                starRingEnd ℂ (solVec m u (2 * x) s) *
                solVec m u (2 * x) (s - 1)).re := by
        have hsum_unit :
            (∑ s ∈ Finset.Ico 1 (m + 1),
              u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                starRingEnd ℂ (solUnitVec m u (2 * x) s) *
                solUnitVec m u (2 * x) (s - 1)) =
            (((solDensity m u (2 * x))⁻¹ : ℝ) : ℂ) *
              (∑ s ∈ Finset.Ico 1 (m + 1),
                u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                  starRingEnd ℂ (solVec m u (2 * x) s) *
                  solVec m u (2 * x) (s - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          unfold solUnitVec
          simp only [hf0, ↓reduceIte, map_mul, Complex.conj_ofReal]
          have hsq : (((Real.sqrt (solDensity m u (2 * x)))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (solDensity m u (2 * x)))⁻¹ : ℝ) : ℂ) =
              (((solDensity m u (2 * x))⁻¹ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hf_pos.le]
          calc u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                ((((Real.sqrt (solDensity m u (2 * x)))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (solVec m u (2 * x) s)) *
                ((((Real.sqrt (solDensity m u (2 * x)))⁻¹ : ℝ) : ℂ) * solVec m u (2 * x) (s - 1))
              = ((((Real.sqrt (solDensity m u (2 * x)))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt (solDensity m u (2 * x)))⁻¹ : ℝ) : ℂ)) *
                (u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                  starRingEnd ℂ (solVec m u (2 * x) s) * solVec m u (2 * x) (s - 1)) := by ring
            _ = _ := by rw [hsq]
        rw [hsum_unit, Complex.re_ofReal_mul]
      have hdelta : solDelta (m + 1) u x =
          (2 / (1 + ‖u‖ ^ 2)) * ((solDensity m u (2 * x))⁻¹ *
            (∑ s ∈ Finset.Ico 1 (m + 1),
              u * eReal (-((3 : ℝ) ^ (s - 1) * x)) *
                starRingEnd ℂ (solVec m u (2 * x) s) *
                solVec m u (2 * x) (s - 1)).re) := by
        unfold solDelta
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hcross_eq]
      rw [hdelta]
      field_simp [hden_pos.ne', hf_pos.ne']
  have hprod : ∀ m : ℕ, ∀ x : ℝ,
      solDensity m u x =
        ∏ j ∈ Finset.range m, (1 + solDelta (j + 1) u ((2 : ℝ) ^ (m - 1 - j) * x)) := by
    intro m
    induction m with
    | zero => intro x; simp [solDensity_zero]
    | succ m ih =>
      intro x
      rw [hstep m x, ih (2 * x), Finset.prod_range_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hlt : j < m := Finset.mem_range.mp hj
        have hexp : m - j = (m - 1 - j) + 1 := by omega
        have harg : (2 : ℝ) ^ (m - 1 - j) * (2 * x) = (2 : ℝ) ^ (m + 1 - 1 - j) * x := by
          rw [Nat.add_sub_cancel, hexp, pow_succ]; ring
        rw [harg]
      · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  refine ⟨hanti k hk θ, hbound k θ, (hbound k θ).trans h2u_le_one, ?_, hprod n ψ⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Nat.add_sub_cancel]
  exact hstep m θ

/-- **Theorem 2 (`theorem_sol_supermartingale_qv_elementary_ineq`):**
    Exact elementary supermartingale inequality (`Wave 263C` Theorem 1(2)):
    for EVERY `q ∈ (0, 1)` and EVERY `a ∈ [-1, 1]`,
    `1/2 · ((1 + a)^q + (1 - a)^q) ≤ 1 - q(1-q)/2 · a² ≤ exp(-q(1-q)/2 · a²)`. -/
theorem theorem_sol_supermartingale_qv_elementary_ineq {q a : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : -1 ≤ a) (ha1 : a ≤ 1) :
    (1 / 2 : ℝ) * ((1 + a) ^ q + (1 - a) ^ q) ≤ 1 - q * (1 - q) / 2 * a ^ 2 ∧
    1 - q * (1 - q) / 2 * a ^ 2 ≤ Real.exp (-(q * (1 - q) / 2 * a ^ 2)) := by
  have hexp : 1 - q * (1 - q) / 2 * a ^ 2 ≤ Real.exp (-(q * (1 - q) / 2 * a ^ 2)) := by
    have := Real.add_one_le_exp (-(q * (1 - q) / 2 * a ^ 2))
    linarith
  refine ⟨?_, hexp⟩
  -- Reduce by symmetry to `t = |a| ∈ [0, 1]`.
  set t : ℝ := |a|
  have ht0 : 0 ≤ t := abs_nonneg a
  have ht1 : t ≤ 1 := abs_le.mpr ⟨ha0, ha1⟩
  have hsym : (1 + a) ^ q + (1 - a) ^ q = (1 + t) ^ q + (1 - t) ^ q := by
    rcases le_or_gt 0 a with ha | ha
    · rw [show t = a from abs_of_nonneg ha]
    · rw [show t = -a from abs_of_neg ha,
          show 1 + -a = 1 - a by ring, show 1 - -a = 1 + a by ring, add_comm]
  have hsq : a ^ 2 = t ^ 2 := (sq_abs a).symm
  rw [hsym, hsq]
  let g : ℝ → ℝ := fun x => (1 + x) ^ q + (1 - x) ^ q - 2 + q * (1 - q) * x ^ 2
  let g' : ℝ → ℝ := fun x => q * (1 + x) ^ (q - 1) - q * (1 - x) ^ (q - 1) + 2 * q * (1 - q) * x
  let g'' : ℝ → ℝ := fun x =>
    q * (q - 1) * (1 + x) ^ (q - 2) + q * (q - 1) * (1 - x) ^ (q - 2) + 2 * q * (1 - q)
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => (1 + y) ^ q) (q * (1 + x) ^ (q - 1)) x := by
      have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      convert hadd.rpow_const (p := q) (Or.inl h1p) using 1
      ring
    have hd2 : HasDerivAt (fun y : ℝ => (1 - y) ^ q) (-(q * (1 - x) ^ (q - 1))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert hsub.rpow_const (p := q) (Or.inl h1m) using 1
      ring
    have hd3 : HasDerivAt (fun y : ℝ => q * (1 - q) * y ^ 2) (q * (1 - q) * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (q * (1 - q))
    have htot := ((hd1.add hd2).sub_const 2).add hd3
    convert htot using 1
    dsimp [g']; ring
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' x) x := by
    intro x hx
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => q * (1 + y) ^ (q - 1))
        (q * ((q - 1) * (1 + x) ^ (q - 1 - 1))) x := by
      have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      convert (hadd.rpow_const (p := q - 1) (Or.inl h1p)).const_mul q using 1
      ring
    have hd2 : HasDerivAt (fun y : ℝ => q * (1 - y) ^ (q - 1))
        (q * (-(q - 1) * (1 - x) ^ (q - 1 - 1))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert (hsub.rpow_const (p := q - 1) (Or.inl h1m)).const_mul q using 1
      ring
    have hd3 : HasDerivAt (fun y : ℝ => 2 * q * (1 - q) * y) (2 * q * (1 - q) * 1) x :=
      (hasDerivAt_id x).const_mul (2 * q * (1 - q))
    have htot := (hd1.sub hd2).add hd3
    convert htot using 1
    dsimp [g'']
    have hq2 : q - 1 - 1 = q - 2 := by ring
    rw [hq2]; ring
  have hg''_nonpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g'' x ≤ 0 := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1x2_le1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    set u : ℝ := (1 + x) ^ ((q - 2) / 2)
    set v : ℝ := (1 - x) ^ ((q - 2) / 2)
    have hu2 : u ^ 2 = (1 + x) ^ (q - 2) := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1p.le]
      congr 1; ring
    have hv2 : v ^ 2 = (1 - x) ^ (q - 2) := by
      dsimp [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]
      congr 1; ring
    have huv : u * v = (1 - x ^ 2) ^ ((q - 2) / 2) := by
      dsimp [u, v]
      rw [← Real.mul_rpow h1p.le h1m.le]
      congr 1; ring
    have huv_ge1 : (1 : ℝ) ≤ u * v := by
      rw [huv]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1x2_pos h1x2_le1 (by linarith)
    have hsum_ge2 : 2 ≤ (1 + x) ^ (q - 2) + (1 - x) ^ (q - 2) := by
      rw [← hu2, ← hv2]; nlinarith [sq_nonneg (u - v)]
    have hfac : g'' x = q * (1 - q) * (2 - ((1 + x) ^ (q - 2) + (1 - x) ^ (q - 2))) := by
      dsimp [g'']; ring
    rw [hfac]
    have hqq : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
    nlinarith
  have hg'_cont : ContinuousOn g' (Set.Ico 0 1) := by
    intro x hx
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    refine ContinuousAt.continuousWithinAt ?_
    exact ((((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1p)).const_mul q).sub
      (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1m)).const_mul q)).add
      (continuousAt_id.const_mul (2 * q * (1 - q)))
  have hg'_anti : AntitoneOn g' (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hg'_cont ?_ ?_
    · rw [interior_Ico]
      exact fun x hx => (hg'_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      exact fun x hx => by rw [(hg'_deriv x hx).deriv]; exact hg''_nonpos x hx
  have hg'_nonpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g' x ≤ 0 := by
    intro x hx
    have hle := hg'_anti ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
    have hg'0 : g' 0 = 0 := by dsimp [g']; simp
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro x _
    refine ContinuousAt.continuousWithinAt ?_
    exact ((((continuousAt_const.add continuousAt_id).rpow_const (Or.inr hq0.le)).add
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hq0.le))).sub continuousAt_const).add
      ((continuousAt_id.pow 2).const_mul (q * (1 - q)))
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hg_deriv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => by
        rw [(hg_deriv x ⟨hx.1.le, hx.2⟩).deriv]
        exact hg'_nonpos x hx
  have hgt : g t ≤ g 0 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  dsimp [g] at hgt
  linarith

private lemma continuous_solP (n s : ℕ) : Continuous (solP n s) :=
  continuous_sum_finset _ _ fun _ _ =>
    continuous_eReal.comp (continuous_id.mul continuous_const).neg

private lemma continuous_solVec (n : ℕ) (u : ℂ) (s : ℕ) : Continuous (fun ψ => solVec n u ψ s) :=
  continuous_const.mul (continuous_solP n s)

private lemma continuous_solDensity (n : ℕ) (u : ℂ) : Continuous (solDensity n u) :=
  continuous_sum_finset _ _ fun s _ => ((continuous_solVec n u s).norm).pow 2

private lemma measurable_solUnitVec (n : ℕ) (u : ℂ) (s : ℕ) :
    Measurable (fun ψ => solUnitVec n u ψ s) := by
  unfold solUnitVec
  refine Measurable.ite ?_ measurable_const ?_
  · exact (continuous_solDensity n u).measurable (measurableSet_singleton 0)
  · exact ((Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sqrt.measurable.comp (continuous_solDensity n u).measurable).inv)).mul
      (continuous_solVec n u s).measurable)

private lemma measurable_solDelta (k : ℕ) (u : ℂ) : Measurable (solDelta k u) := by
  unfold solDelta
  split_ifs
  · exact measurable_const
  · refine measurable_const.mul (Complex.continuous_re.measurable.comp ?_)
    refine Finset.measurable_sum _ fun s _ => ?_
    have hm1 : Measurable (fun θ : ℝ => u * eReal (-((3 : ℝ) ^ (s - 1) * θ))) :=
      measurable_const.mul (continuous_eReal.measurable.comp
        ((measurable_const.mul measurable_id).neg))
    have hm2 : Measurable (fun θ : ℝ => starRingEnd ℂ (solUnitVec (k - 1) u (2 * θ) s)) :=
      Complex.continuous_conj.measurable.comp
        ((measurable_solUnitVec (k - 1) u s).comp (measurable_const.mul measurable_id))
    have hm3 : Measurable (fun θ : ℝ => solUnitVec (k - 1) u (2 * θ) (s - 1)) :=
      (measurable_solUnitVec (k - 1) u (s - 1)).comp (measurable_const.mul measurable_id)
    exact (hm1.mul hm2).mul hm3

private lemma measurable_solQV (n : ℕ) (u : ℂ) : Measurable (solQV n u) := by
  unfold solQV
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_solDelta (j + 1) u).comp (measurable_const.mul measurable_id)).pow_const 2

private lemma solDensity_le_two_pow (n : ℕ) (u : ℂ) (ψ : ℝ) :
    solDensity n u ψ ≤ (2 : ℝ) ^ n := by
  have hprod := (theorem_sol_product_martingale_and_antipodal_symmetry n 1 le_rfl u ψ ψ).2.2.2.2
  rw [hprod]
  have hle : ∀ j ∈ Finset.range n,
      0 ≤ 1 + solDelta (j + 1) u ((2 : ℝ) ^ (n - 1 - j) * ψ) ∧
      1 + solDelta (j + 1) u ((2 : ℝ) ^ (n - 1 - j) * ψ) ≤ 2 := fun j _ => by
    have hb := (theorem_sol_product_martingale_and_antipodal_symmetry n (j + 1) (by omega) u ψ
      ((2 : ℝ) ^ (n - 1 - j) * ψ)).2.2.1
    rw [abs_le] at hb
    constructor <;> linarith
  calc ∏ j ∈ Finset.range n, (1 + solDelta (j + 1) u ((2 : ℝ) ^ (n - 1 - j) * ψ))
      ≤ ∏ _j ∈ Finset.range n, (2 : ℝ) :=
        prod_le_prod_of_nonneg (Finset.range n) _ _ (fun j hj => (hle j hj).1) (fun j hj => (hle j hj).2)
    _ = (2 : ℝ) ^ n := by simp

private lemma solQV_nonneg_and_le (n : ℕ) (u : ℂ) (ψ : ℝ) :
    0 ≤ solQV n u ψ ∧ solQV n u ψ ≤ (n : ℝ) := by
  unfold solQV
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · calc ∑ j ∈ Finset.range n, (solDelta (j + 1) u ((2 : ℝ) ^ (n - 1 - j) * ψ)) ^ 2
        ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hb := (theorem_sol_product_martingale_and_antipodal_symmetry n (j + 1) (by omega) u ψ
            ((2 : ℝ) ^ (n - 1 - j) * ψ)).2.2.1
          rw [← sq_abs]
          nlinarith [abs_nonneg (solDelta (j + 1) u ((2 : ℝ) ^ (n - 1 - j) * ψ))]
      _ = (n : ℝ) := by simp

private lemma integral_solDensity_eq_one (n : ℕ) (u : ℂ) :
    ∫ ψ in (0 : ℝ)..1, solDensity n u ψ = 1 := by
  induction n with
  | zero =>
    simp [solDensity_zero]
  | succ n ih =>
    rw [intervalIntegral_halving_avg (solDensity (n + 1) u)
      ((continuous_solDensity (n + 1) u).intervalIntegrable 0 1)]
    have hpt : ∀ θ : ℝ,
        (1 / 2 : ℝ) * (solDensity (n + 1) u (θ / 2) + solDensity (n + 1) u ((θ + 1) / 2)) =
        solDensity n u θ := fun θ => by
      have h1 := (theorem_sol_product_martingale_and_antipodal_symmetry n (n + 1) (by omega) u θ (θ / 2)).2.2.2.1
      have h2 := (theorem_sol_product_martingale_and_antipodal_symmetry n (n + 1) (by omega) u θ ((θ + 1) / 2)).2.2.2.1
      have hanti := (theorem_sol_product_martingale_and_antipodal_symmetry n (n + 1) (by omega) u θ (θ / 2)).1
      have hhalf : θ / 2 + 1 / 2 = (θ + 1) / 2 := by ring
      rw [hhalf] at hanti
      have hmul1 : 2 * (θ / 2) = θ := by ring
      have hmul2 : 2 * ((θ + 1) / 2) = θ + 1 := by ring
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [h1, h2, hmul1, hmul2, solDensity_add_one, hanti]
      ring
    simp_rw [hpt]
    exact ih

/-- **Theorem 3 (`theorem_sol_supermartingale_qv_bridge`):**
    Exact supermartingale expectation bound and the **6-line pure-Lebesgue Supermartingale
    Quadratic Variation Bridge** (`Wave 263C` Theorem 1(2), `(1.4)`):
    for EVERY `n : ℕ`, `u : ℂ`, `q ∈ (0, 1)`, and `T : ℝ`:
    1. `∫ ψ in (0 : ℝ)..1, solSupermart n u q ψ ≤ 1`, and
    2. `∫ ψ in (0 : ℝ)..1, (solDensity n u ψ) ^ q ≤ exp(-q(1-q)/2 · T) + (volume.real {ψ ∈ Icc 0 1 | solQV n u ψ < T})^(1 - q)`. -/
theorem theorem_sol_supermartingale_qv_bridge (n : ℕ) (u : ℂ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (T : ℝ) :
    (∫ ψ in (0 : ℝ)..1, solSupermart n u q ψ) ≤ 1 ∧
    (∫ ψ in (0 : ℝ)..1, (solDensity n u ψ) ^ q) ≤
      Real.exp (-(q * (1 - q) / 2 * T)) +
        (volume.real {ψ ∈ Set.Icc (0 : ℝ) 1 | solQV n u ψ < T}) ^ (1 - q) := by
  have hZ_int : ∀ m : ℕ, IntervalIntegrable (solSupermart m u q) volume 0 1 := fun m => by
    refine intervalIntegrable_of_measurable_bounded
      (C := ((2 : ℝ) ^ m) ^ q * Real.exp (q * (1 - q) / 2 * (m : ℝ))) ?_ ?_
    · exact (((continuous_solDensity m u).measurable).pow_const q).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_solQV m u)))
    · intro ψ
      have hnn : 0 ≤ solSupermart m u q ψ := by
        unfold solSupermart
        exact mul_nonneg (Real.rpow_nonneg (solDensity_nonneg m u ψ) q) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold solSupermart
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) q)
      · exact Real.rpow_le_rpow (solDensity_nonneg m u ψ) (solDensity_le_two_pow m u ψ) hq0.le
      · refine Real.exp_le_exp.mpr ?_
        have hqq : 0 ≤ q * (1 - q) / 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left (solQV_nonneg_and_le m u ψ).2 hqq
  -- Part 1: Supermartingale expectation `∫_0^1 Z_m^{(u, q)} ≤ 1` by induction on `m`.
  have hsuper : ∀ m : ℕ, ∫ ψ in (0 : ℝ)..1, solSupermart m u q ψ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      have h1 : ∀ ψ : ℝ, solSupermart 0 u q ψ = 1 := fun ψ => by
        unfold solSupermart solQV
        simp [solDensity_zero]
      simp [h1]
    | succ m ih =>
      rw [intervalIntegral_halving_avg (solSupermart (m + 1) u q) (hZ_int (m + 1))]
      have hpt : ∀ θ : ℝ,
          (1 / 2 : ℝ) * (solSupermart (m + 1) u q (θ / 2) + solSupermart (m + 1) u q ((θ + 1) / 2)) ≤
          solSupermart m u q θ := fun θ => by
        set a : ℝ := solDelta (m + 1) u (θ / 2)
        have ha_bd := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ (θ / 2)).2.2.1
        have ha_mem : -1 ≤ a ∧ a ≤ 1 := abs_le.mp ha_bd
        have hanti := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ (θ / 2)).1
        have hhalf : θ / 2 + 1 / 2 = (θ + 1) / 2 := by ring
        rw [hhalf] at hanti
        have hd1 := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ (θ / 2)).2.2.2.1
        have hd2 := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ ((θ + 1) / 2)).2.2.2.1
        simp only [Nat.add_sub_cancel] at hd1 hd2
        have hm1 : 2 * (θ / 2) = θ := by ring
        have hm2 : 2 * ((θ + 1) / 2) = θ + 1 := by ring
        rw [hm1] at hd1
        rw [hm2, solDensity_add_one, hanti] at hd2
        have hqv1 : solQV (m + 1) u (θ / 2) = solQV m u θ + a ^ 2 := by
          unfold solQV
          rw [Finset.sum_range_succ]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < m := Finset.mem_range.mp hj
            have hexp : m - j = (m - 1 - j) + 1 := by omega
            have harg : (2 : ℝ) ^ (m + 1 - 1 - j) * (θ / 2) = (2 : ℝ) ^ (m - 1 - j) * θ := by
              rw [Nat.add_sub_cancel, hexp, pow_succ]; ring
            rw [harg]
          · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hqv2 : solQV (m + 1) u ((θ + 1) / 2) = solQV m u θ + a ^ 2 := by
          unfold solQV
          rw [Finset.sum_range_succ]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < m := Finset.mem_range.mp hj
            have hexp : m - j = (m - 1 - j) + 1 := by omega
            have harg : (2 : ℝ) ^ (m + 1 - 1 - j) * ((θ + 1) / 2) =
                (2 : ℝ) ^ (m - 1 - j) * (θ + 1) := by
              rw [Nat.add_sub_cancel, hexp, pow_succ]; ring
            rw [harg]
            have hper : (2 : ℝ) ^ (m - 1 - j) * (θ + 1) =
                (2 : ℝ) ^ (m - 1 - j) * θ + ((2 ^ (m - 1 - j) : ℕ) : ℝ) := by push_cast; ring
            rw [hper, solDelta_add_nat]
          · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, hanti, neg_sq]
        have hfnn : 0 ≤ solDensity m u θ := solDensity_nonneg m u θ
        have h1a : 0 ≤ 1 + a := by linarith [ha_mem.1]
        have h1ma : 0 ≤ 1 - a := by linarith [ha_mem.2]
        have heval :
            (1 / 2 : ℝ) * (solSupermart (m + 1) u q (θ / 2) + solSupermart (m + 1) u q ((θ + 1) / 2)) =
            solSupermart m u q θ * Real.exp (q * (1 - q) / 2 * a ^ 2) *
              ((1 / 2 : ℝ) * ((1 + a) ^ q + (1 - a) ^ q)) := by
          unfold solSupermart
          rw [hd1, hd2, hqv1, hqv2, Real.mul_rpow hfnn h1a,
              show 1 + -a = 1 - a by ring, Real.mul_rpow hfnn h1ma,
              mul_add (q * (1 - q) / 2), Real.exp_add]
          ring
        rw [heval]
        have helem := theorem_sol_supermartingale_qv_elementary_ineq hq0 hq1 ha_mem.1 ha_mem.2
        have hbase_nn : 0 ≤ solSupermart m u q θ * Real.exp (q * (1 - q) / 2 * a ^ 2) := by
          unfold solSupermart
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hfnn q) (Real.exp_pos _).le) (Real.exp_pos _).le
        have hle := mul_le_mul_of_nonneg_left (helem.1.trans helem.2) hbase_nn
        have hcancel : solSupermart m u q θ * Real.exp (q * (1 - q) / 2 * a ^ 2) *
            Real.exp (-(q * (1 - q) / 2 * a ^ 2)) = solSupermart m u q θ := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        linarith
      have hint_lhs : IntervalIntegrable
          (fun θ => (1 / 2 : ℝ) * (solSupermart (m + 1) u q (θ / 2) + solSupermart (m + 1) u q ((θ + 1) / 2)))
          volume 0 1 :=
        ((intervalIntegrable_half_left (hZ_int (m + 1))).add
          (intervalIntegrable_half_right (hZ_int (m + 1)))).const_mul (1 / 2)
      exact (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_lhs (hZ_int m)
        fun θ _ => hpt θ).trans ih
  refine ⟨hsuper n, ?_⟩
  -- Part 2: 6-line pure-Lebesgue Supermartingale QV Bridge via splitting on `{S_n < T}` + Young's inequality!
  set I : Set ℝ := Set.Icc (0 : ℝ) 1
  set A : Set ℝ := {ψ ∈ I | solQV n u ψ < T}
  set B : Set ℝ := {ψ ∈ I | T ≤ solQV n u ψ}
  have hA_meas : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_lt (measurable_solQV n u) measurable_const)
  have hB_meas : MeasurableSet B :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (measurable_solQV n u))
  have hI_eq : I = A ∪ B := by
    ext ψ; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hψ; rcases lt_or_ge (solQV n u ψ) T with h | h <;> [exact Or.inl ⟨hψ, h⟩; exact Or.inr ⟨hψ, h⟩]
    · rintro (⟨hψ, _⟩ | ⟨hψ, _⟩) <;> exact hψ
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ψ hA hB => not_lt.mpr hB.2 hA.2
  have hfq_cont : Continuous (fun ψ => (solDensity n u ψ) ^ q) :=
    (continuous_solDensity n u).rpow_const fun _ => Or.inr hq0.le
  have hfq_intI : IntegrableOn (fun ψ => (solDensity n u ψ) ^ q) I volume :=
    hfq_cont.continuousOn.integrableOn_Icc
  have hf_intI : IntegrableOn (solDensity n u) I volume :=
    (continuous_solDensity n u).continuousOn.integrableOn_Icc
  have hZ_intI : IntegrableOn (solSupermart n u q) I volume := by
    have hfin : volume I < ⊤ := by simp [I]
    have hconst : IntegrableOn (fun _ : ℝ => ((2 : ℝ) ^ n) ^ q * Real.exp (q * (1 - q) / 2 * (n : ℝ))) I volume :=
      integrableOn_const hfin.ne
    have hmeas : Measurable (solSupermart n u q) :=
      (((continuous_solDensity n u).measurable).pow_const q).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_solQV n u)))
    refine hconst.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ψ => ?_)
    have hnn : 0 ≤ solSupermart n u q ψ := by
      unfold solSupermart
      exact mul_nonneg (Real.rpow_nonneg (solDensity_nonneg n u ψ) q) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold solSupermart
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) q)
    · exact Real.rpow_le_rpow (solDensity_nonneg n u ψ) (solDensity_le_two_pow n u ψ) hq0.le
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (solQV_nonneg_and_le n u ψ).2 (by nlinarith))
  -- Convert `intervalIntegral` over `0..1` to `setIntegral` over `I = Icc 0 1`.
  have hInt_fq : ∫ ψ in (0 : ℝ)..1, (solDensity n u ψ) ^ q = ∫ ψ in I, (solDensity n u ψ) ^ q := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hInt_f : ∫ ψ in I, solDensity n u ψ = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_solDensity_eq_one n u
  have hInt_Z : ∫ ψ in I, solSupermart n u q ψ ≤ 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hsuper n
  -- Split `∫_I f^q = ∫_A f^q + ∫_B f^q`.
  rw [hInt_fq, hI_eq, MeasureTheory.setIntegral_union hdisj hB_meas
    (hfq_intI.mono_set (fun _ h => h.1)) (hfq_intI.mono_set (fun _ h => h.1))]
  -- Bound on `B`: `∫_B f^q ≤ exp(-q(1-q)/2 * T) * ∫_I Z_n ≤ exp(-q(1-q)/2 * T)`.
  have hboundB : ∫ ψ in B, (solDensity n u ψ) ^ q ≤ Real.exp (-(q * (1 - q) / 2 * T)) := by
    have hptB : ∀ ψ ∈ B, (solDensity n u ψ) ^ q ≤
        Real.exp (-(q * (1 - q) / 2 * T)) * solSupermart n u q ψ := by
      intro ψ hψ
      unfold solSupermart
      have hTle : q * (1 - q) / 2 * T ≤ q * (1 - q) / 2 * solQV n u ψ :=
        mul_le_mul_of_nonneg_left hψ.2 (by nlinarith)
      have hexp1 : 1 ≤ Real.exp (-(q * (1 - q) / 2 * T)) * Real.exp (q * (1 - q) / 2 * solQV n u ψ) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hnn := Real.rpow_nonneg (solDensity_nonneg n u ψ) q
      calc (solDensity n u ψ) ^ q = (solDensity n u ψ) ^ q * 1 := (mul_one _).symm
        _ ≤ (solDensity n u ψ) ^ q *
            (Real.exp (-(q * (1 - q) / 2 * T)) * Real.exp (q * (1 - q) / 2 * solQV n u ψ)) :=
            mul_le_mul_of_nonneg_left hexp1 hnn
        _ = Real.exp (-(q * (1 - q) / 2 * T)) *
            ((solDensity n u ψ) ^ q * Real.exp (q * (1 - q) / 2 * solQV n u ψ)) := by ring
    have hBI : B ⊆ I := fun _ h => h.1
    calc ∫ ψ in B, (solDensity n u ψ) ^ q
        ≤ ∫ ψ in B, Real.exp (-(q * (1 - q) / 2 * T)) * solSupermart n u q ψ := by
          refine MeasureTheory.setIntegral_mono_on (hfq_intI.mono_set hBI)
            ((hZ_intI.mono_set hBI).const_mul _) hB_meas hptB
      _ = Real.exp (-(q * (1 - q) / 2 * T)) * ∫ ψ in B, solSupermart n u q ψ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ Real.exp (-(q * (1 - q) / 2 * T)) * ∫ ψ in I, solSupermart n u q ψ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact MeasureTheory.setIntegral_mono_set hZ_intI
            (MeasureTheory.ae_of_all _ fun ψ => by
              unfold solSupermart
              exact mul_nonneg (Real.rpow_nonneg (solDensity_nonneg n u ψ) q) (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hBI)
      _ ≤ Real.exp (-(q * (1 - q) / 2 * T)) * 1 :=
          mul_le_mul_of_nonneg_left hInt_Z (Real.exp_pos _).le
      _ = Real.exp (-(q * (1 - q) / 2 * T)) := mul_one _
  -- Bound on `A`: `∫_A f^q ≤ (volume.real A)^(1 - q)` via 3-line weighted AM-GM (Young's inequality)!
  have hboundA : ∫ ψ in A, (solDensity n u ψ) ^ q ≤ (volume.real A) ^ (1 - q) := by
    have hvol_lt_top : volume A < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun _ h => h.1)) (by simp [I])
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := volume A)) with hvol0 | hvol_pos
    · have hvol_zero : volume A = 0 := by
        exact (ENNReal.toReal_eq_zero_iff (volume A)).mp hvol0.symm |>.resolve_right hvol_lt_top.ne
      have hzero : ∫ ψ in A, (solDensity n u ψ) ^ q = 0 := by
        rw [MeasureTheory.setIntegral_measure_zero _ hvol_zero]
      rw [hzero]
      exact Real.rpow_nonneg (ENNReal.toReal_nonneg) _
    · set v : ℝ := volume.real A
      have hv_pos : 0 < v := hvol_pos
      have hptA : ∀ ψ : ℝ, (solDensity n u ψ) ^ q ≤
          q * v ^ (1 - q) * solDensity n u ψ + (1 - q) * v ^ (-q) := by
        intro ψ
        have hfnn := solDensity_nonneg n u ψ
        have hamgm := Real.geom_mean_le_arith_mean2_weighted hq0.le (sub_nonneg.mpr hq1.le)
          (mul_nonneg (Real.rpow_nonneg hv_pos.le (1 - q)) hfnn)
          (Real.rpow_nonneg hv_pos.le (-q)) (by ring)
        have hlhs : (v ^ (1 - q) * solDensity n u ψ) ^ q * (v ^ (-q)) ^ (1 - q) =
            (solDensity n u ψ) ^ q := by
          rw [Real.mul_rpow (Real.rpow_nonneg hv_pos.le _) hfnn,
              ← Real.rpow_mul hv_pos.le, ← Real.rpow_mul hv_pos.le]
          calc v ^ ((1 - q) * q) * (solDensity n u ψ) ^ q * v ^ (-q * (1 - q))
              = (v ^ ((1 - q) * q) * v ^ (-q * (1 - q))) * (solDensity n u ψ) ^ q := by ring
            _ = v ^ ((1 - q) * q + -q * (1 - q)) * (solDensity n u ψ) ^ q := by
                rw [← Real.rpow_add hv_pos]
            _ = (solDensity n u ψ) ^ q := by
                have hz : (1 - q) * q + -q * (1 - q) = 0 := by ring
                rw [hz, Real.rpow_zero, one_mul]
        linarith
      have hfA : IntegrableOn (solDensity n u) A volume := hf_intI.mono_set (fun _ h => h.1)
      have hconstA : IntegrableOn (fun _ : ℝ => (1 - q) * v ^ (-q)) A volume :=
        integrableOn_const hvol_lt_top.ne
      have hsum_intA : IntegrableOn (fun ψ => q * v ^ (1 - q) * solDensity n u ψ + (1 - q) * v ^ (-q)) A volume :=
        (hfA.const_mul _).add hconstA
      have hfA_le1 : ∫ ψ in A, solDensity n u ψ ≤ 1 := by
        rw [← hInt_f]
        exact MeasureTheory.setIntegral_mono_set hf_intI
          (Filter.Eventually.of_forall (solDensity_nonneg n u))
          (Filter.Eventually.of_forall fun _ h => h.1)
      calc ∫ ψ in A, (solDensity n u ψ) ^ q
          ≤ ∫ ψ in A, (q * v ^ (1 - q) * solDensity n u ψ + (1 - q) * v ^ (-q)) :=
            MeasureTheory.setIntegral_mono_on (hfq_intI.mono_set (fun _ h => h.1)) hsum_intA hA_meas
              fun ψ _ => hptA ψ
        _ = (∫ ψ in A, q * v ^ (1 - q) * solDensity n u ψ) +
            (∫ _ψ in A, (1 - q) * v ^ (-q)) :=
            MeasureTheory.integral_add (hfA.const_mul _) hconstA
        _ = q * v ^ (1 - q) * (∫ ψ in A, solDensity n u ψ) +
            v * ((1 - q) * v ^ (-q)) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
        _ ≤ q * v ^ (1 - q) * 1 + v * ((1 - q) * v ^ (-q)) := by
            have hqvn : 0 ≤ q * v ^ (1 - q) := mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _)
            linarith [mul_le_mul_of_nonneg_left hfA_le1 hqvn]
        _ = v ^ (1 - q) := by
            have hvp : v * v ^ (-q) = v ^ (1 - q) := by
              calc v * v ^ (-q) = v ^ (1 : ℝ) * v ^ (-q) := by rw [Real.rpow_one]
                _ = v ^ (1 + -q) := (Real.rpow_add hv_pos 1 (-q)).symm
                _ = v ^ (1 - q) := by rw [sub_eq_add_neg]
            calc q * v ^ (1 - q) * 1 + v * ((1 - q) * v ^ (-q))
                = q * v ^ (1 - q) + (1 - q) * (v * v ^ (-q)) := by ring
              _ = q * v ^ (1 - q) + (1 - q) * v ^ (1 - q) := by rw [hvp]
              _ = v ^ (1 - q) := by ring
  linarith

/-- **Bonus Theorem (`theorem_sol_lebesgue_lyapunov_exact`):**
    Exact Lebesgue-averaged Lyapunov identity (`Wave 263C` Theorem 1(3), `(1.6)`):
    for EVERY `n : ℕ` and EVERY `u : ℂ` with `‖u‖ ≠ 1` (so `|Δ_k| ≤ 2‖u‖/(1+‖u‖²) < 1`
    and `f_n^{(u)}(ψ) > 0` strictly everywhere),
    `∫_0^1 ln f_n^{(u)}(ψ) dψ = 1/2 · ∑_{k=1}^n ∫_0^1 ln(1 - Δ_k^{(u)}(θ)²) dθ ≤ -1/2 · ∑_{k=1}^n ∫_0^1 Δ_k^{(u)}(θ)² dθ`. -/
theorem theorem_sol_lebesgue_lyapunov_exact (n : ℕ) (u : ℂ) (hu : ‖u‖ ≠ 1) :
    (∫ ψ in (0 : ℝ)..1, Real.log (solDensity n u ψ)) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
        ∫ θ in (0 : ℝ)..1, Real.log (1 - (solDelta (k + 1) u θ) ^ 2) ∧
    (∫ ψ in (0 : ℝ)..1, Real.log (solDensity n u ψ)) ≤
      -(1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
        ∫ θ in (0 : ℝ)..1, (solDelta (k + 1) u θ) ^ 2 := by
  set c : ℝ := 2 * ‖u‖ / (1 + ‖u‖ ^ 2)
  have hc_lt1 : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by positivity : (0 : ℝ) < 1 + ‖u‖ ^ 2)]
    have hne : 1 - ‖u‖ ≠ 0 := sub_ne_zero.mpr hu.symm
    nlinarith [sq_pos_of_ne_zero hne]
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hdelta_lt1 : ∀ m : ℕ, 1 ≤ m → ∀ θ : ℝ, |solDelta m u θ| ≤ c := fun m hm θ =>
    (theorem_sol_product_martingale_and_antipodal_symmetry n m hm u θ θ).2.1
  have hdens_pos : ∀ m : ℕ, ∀ ψ : ℝ, (1 - c) ^ m ≤ solDensity m u ψ := by
    intro m ψ
    have hprod := (theorem_sol_product_martingale_and_antipodal_symmetry m 1 le_rfl u ψ ψ).2.2.2.2
    rw [hprod]
    calc (1 - c) ^ m = ∏ _j ∈ Finset.range m, (1 - c) := by simp
      _ ≤ ∏ j ∈ Finset.range m, (1 + solDelta (j + 1) u ((2 : ℝ) ^ (m - 1 - j) * ψ)) := by
          refine prod_le_prod_of_nonneg (Finset.range m) _ _ (fun _ _ => h1mc_pos.le) fun j _ => ?_
          have hb := abs_le.mp (hdelta_lt1 (j + 1) (by omega) ((2 : ℝ) ^ (m - 1 - j) * ψ))
          linarith
  have hlog_int : ∀ m : ℕ, IntervalIntegrable (fun ψ => Real.log (solDensity m u ψ)) volume 0 1 := fun m => by
    have hcont : Continuous (fun ψ => Real.log (solDensity m u ψ)) :=
      (continuous_solDensity m u).log fun ψ => ne_of_gt (lt_of_lt_of_le (pow_pos h1mc_pos m) (hdens_pos m ψ))
    exact hcont.intervalIntegrable 0 1
  have hlogD_int : ∀ m : ℕ, 1 ≤ m →
      IntervalIntegrable (fun θ => Real.log (1 - (solDelta m u θ) ^ 2)) volume 0 1 := fun m hm => by
    refine intervalIntegrable_of_measurable_bounded (C := |Real.log (1 - c ^ 2)|) ?_ ?_
    · exact Real.measurable_log.comp (measurable_const.sub ((measurable_solDelta m u).pow_const 2))
    · intro θ
      have hb := hdelta_lt1 m hm θ
      have hsq : (solDelta m u θ) ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith
      have h1m_le1 : 1 - (solDelta m u θ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (solDelta m u θ)]
      have hlo : Real.log (1 - c ^ 2) ≤ Real.log (1 - (solDelta m u θ) ^ 2) :=
        Real.log_le_log h1mc2_pos (by linarith)
      have hhi : Real.log (1 - (solDelta m u θ) ^ 2) ≤ 0 :=
        Real.log_nonpos (by linarith) h1m_le1
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (1 - c ^ 2))]
      · linarith [abs_nonneg (Real.log (1 - c ^ 2))]
  have hD2_int : ∀ m : ℕ, 1 ≤ m →
      IntervalIntegrable (fun θ => (solDelta m u θ) ^ 2) volume 0 1 := fun m _ =>
    intervalIntegrable_of_measurable_bounded (C := 1) ((measurable_solDelta m u).pow_const 2) fun θ => by
      have hb := (theorem_sol_product_martingale_and_antipodal_symmetry n m (by omega) u θ θ).2.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (solDelta m u θ)]
  have hid : ∀ m : ℕ,
      (∫ ψ in (0 : ℝ)..1, Real.log (solDensity m u ψ)) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range m,
        ∫ θ in (0 : ℝ)..1, Real.log (1 - (solDelta (k + 1) u θ) ^ 2) := by
    intro m
    induction m with
    | zero => simp [solDensity_zero]
    | succ m ih =>
      rw [intervalIntegral_halving_avg (fun ψ => Real.log (solDensity (m + 1) u ψ)) (hlog_int (m + 1))]
      have hpt : ∀ θ : ℝ,
          (1 / 2 : ℝ) * (Real.log (solDensity (m + 1) u (θ / 2)) +
            Real.log (solDensity (m + 1) u ((θ + 1) / 2))) =
          Real.log (solDensity m u θ) +
            (1 / 2 : ℝ) * Real.log (1 - (solDelta (m + 1) u (θ / 2)) ^ 2) := by
        intro θ
        have h1 := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ (θ / 2)).2.2.2.1
        have h2 := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ ((θ + 1) / 2)).2.2.2.1
        have hanti := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ (θ / 2)).1
        have hhalf : θ / 2 + 1 / 2 = (θ + 1) / 2 := by ring
        rw [hhalf] at hanti
        simp only [Nat.add_sub_cancel] at h1 h2
        rw [show 2 * (θ / 2) = θ by ring] at h1
        rw [show 2 * ((θ + 1) / 2) = θ + 1 by ring, solDensity_add_one, hanti] at h2
        have hf_pos : 0 < solDensity m u θ := lt_of_lt_of_le (pow_pos h1mc_pos m) (hdens_pos m θ)
        have hb := abs_le.mp (hdelta_lt1 (m + 1) (by omega) (θ / 2))
        have h1p : 0 < 1 + solDelta (m + 1) u (θ / 2) := by linarith
        have h1m : 0 < 1 - solDelta (m + 1) u (θ / 2) := by linarith
        rw [h1, h2, Real.log_mul hf_pos.ne' h1p.ne',
            show 1 + -solDelta (m + 1) u (θ / 2) = 1 - solDelta (m + 1) u (θ / 2) by ring,
            Real.log_mul hf_pos.ne' h1m.ne',
            show 1 - (solDelta (m + 1) u (θ / 2)) ^ 2 =
              (1 + solDelta (m + 1) u (θ / 2)) * (1 - solDelta (m + 1) u (θ / 2)) by ring,
            Real.log_mul h1p.ne' h1m.ne']
        ring
      simp_rw [hpt]
      -- Note `ln(1 - Δ(θ/2)²)` has the same integral over `[0, 1]` as `ln(1 - Δ(θ)²)` by antipodal symmetry!
      have hhalf_int :
          ∫ θ in (0 : ℝ)..1, Real.log (1 - (solDelta (m + 1) u (θ / 2)) ^ 2) =
          ∫ θ in (0 : ℝ)..1, Real.log (1 - (solDelta (m + 1) u θ) ^ 2) := by
        rw [intervalIntegral_halving_avg (fun θ => Real.log (1 - (solDelta (m + 1) u θ) ^ 2))
          (hlogD_int (m + 1) (by omega))]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hanti := (theorem_sol_product_martingale_and_antipodal_symmetry m (m + 1) (by omega) u θ (θ / 2)).1
        rw [show θ / 2 + 1 / 2 = (θ + 1) / 2 by ring] at hanti
        rw [hanti, neg_sq]; ring
      have hlogD_half_int :
          IntervalIntegrable (fun θ => (1 / 2 : ℝ) * Real.log (1 - (solDelta (m + 1) u (θ / 2)) ^ 2)) volume 0 1 :=
        (intervalIntegrable_half_left (hlogD_int (m + 1) (by omega))).const_mul (1 / 2)
      rw [intervalIntegral.integral_add (hlog_int m) hlogD_half_int,
          intervalIntegral.integral_const_mul, hhalf_int, ih, Finset.sum_range_succ]
      ring
  refine ⟨hid n, ?_⟩
  rw [hid n]
  have hsum_le :
      ∑ k ∈ Finset.range n, ∫ θ in (0 : ℝ)..1, Real.log (1 - (solDelta (k + 1) u θ) ^ 2) ≤
      ∑ k ∈ Finset.range n, ∫ θ in (0 : ℝ)..1, -((solDelta (k + 1) u θ) ^ 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hlogD_int (k + 1) (by omega)) (hD2_int (k + 1) (by omega)).neg fun θ _ => ?_
    have hb := hdelta_lt1 (k + 1) (by omega) θ
    have hpos : 0 < 1 - (solDelta (k + 1) u θ) ^ 2 := by
      have : (solDelta (k + 1) u θ) ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  have hneg : ∑ k ∈ Finset.range n, ∫ θ in (0 : ℝ)..1, -((solDelta (k + 1) u θ) ^ 2) =
      -(∑ k ∈ Finset.range n, ∫ θ in (0 : ℝ)..1, (solDelta (k + 1) u θ) ^ 2) := by
    simp_rw [intervalIntegral.integral_neg, Finset.sum_neg_distrib]
  linarith

/-- **Theorem 4 (`theorem_sol_Lblock_L1_variance_identity`):**
    Exact 2-line `L`-block `L¹`-variance identity (`Wave 263C` Theorem 1(3), `(1.7)`):
    for any finite probability distribution `(s, w)` and any nonnegative `X : ι → ℝ` with `E[X²] = 1`,
    1. `1 - E[X] = (1 / 2) * E[(X - 1)²]`, and
    2. `(1 / 8) * (E[|X² - 1|])² ≤ 1 - E[X]`. -/
theorem theorem_sol_Lblock_L1_variance_identity {ι : Type*} (s : Finset ι) (w X : ι → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hX_nn : ∀ i ∈ s, 0 ≤ X i) (hX2 : ∑ i ∈ s, w i * (X i) ^ 2 = 1) :
    1 - ∑ i ∈ s, w i * X i = (1 / 2 : ℝ) * ∑ i ∈ s, w i * (X i - 1) ^ 2 ∧
    (1 / 8 : ℝ) * (∑ i ∈ s, w i * |(X i) ^ 2 - 1|) ^ 2 ≤ 1 - ∑ i ∈ s, w i * X i := by
  have hid : ∑ i ∈ s, w i * (X i - 1) ^ 2 = 2 * (1 - ∑ i ∈ s, w i * X i) := by
    have hpt : ∀ i ∈ s, w i * (X i - 1) ^ 2 = w i * (X i) ^ 2 - 2 * (w i * X i) + w i := fun i _ => by
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hX2, hw_sum]
    ring
  have h1 : 1 - ∑ i ∈ s, w i * X i = (1 / 2 : ℝ) * ∑ i ∈ s, w i * (X i - 1) ^ 2 := by linarith
  refine ⟨h1, ?_⟩
  have hEX_le1 : ∑ i ∈ s, w i * X i ≤ 1 := by
    have hnn : 0 ≤ ∑ i ∈ s, w i * (X i - 1) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (sq_nonneg _)
    linarith
  have hplus_le4 : ∑ i ∈ s, w i * (X i + 1) ^ 2 ≤ 4 := by
    have hpt : ∀ i ∈ s, w i * (X i + 1) ^ 2 = w i * (X i) ^ 2 + 2 * (w i * X i) + w i := fun i _ => by
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hX2, hw_sum]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i) * |X i - 1|) (fun i => Real.sqrt (w i) * (X i + 1))
  have hlhs : ∑ i ∈ s, (Real.sqrt (w i) * |X i - 1|) * (Real.sqrt (w i) * (X i + 1)) =
      ∑ i ∈ s, w i * |(X i) ^ 2 - 1| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hfac : |(X i) ^ 2 - 1| = |X i - 1| * (X i + 1) := by
      rw [show (X i) ^ 2 - 1 = (X i - 1) * (X i + 1) by ring, abs_mul,
          abs_of_nonneg (a := X i + 1) (by linarith [hX_nn i hi])]
    rw [hfac]
    calc (Real.sqrt (w i) * |X i - 1|) * (Real.sqrt (w i) * (X i + 1))
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (|X i - 1| * (X i + 1)) := by ring
      _ = w i * (|X i - 1| * (X i + 1)) := by rw [Real.mul_self_sqrt (hw_nn i hi)]
  have hrhs1 : ∑ i ∈ s, (Real.sqrt (w i) * |X i - 1|) ^ 2 = ∑ i ∈ s, w i * (X i - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw_nn i hi), sq_abs]
  have hrhs2 : ∑ i ∈ s, (Real.sqrt (w i) * (X i + 1)) ^ 2 = ∑ i ∈ s, w i * (X i + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw_nn i hi)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hnn_var : 0 ≤ ∑ i ∈ s, w i * (X i - 1) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (sq_nonneg _)
  nlinarith

/-- **Theorem 5 (`theorem_sol_w_n_parity_half_density_exact`):**
    Exact `w_n`-parity binomial identity (`Wave 263C` Theorem 2(1), `(2.2)`):
    for EVERY `n ≥ 1` and EVERY `u : ℂ` with `‖u‖ = 1` (in particular `u = 1`),
    `f_n^{(u)}(1/2) = 2^{-n} · (2 / n) · C(2n - 2, n - 1)`. -/
theorem theorem_sol_w_n_parity_half_density_exact (n : ℕ) (hn : 1 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) :
    solDensity n u (1 / 2) =
      ((2 : ℝ) ^ n)⁻¹ * ((2 / (n : ℝ)) * (Nat.choose (2 * n - 2) (n - 1) : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hnorm_sq : (solNormScale (m + 1) u) ^ 2 = (2 : ℝ) ^ (m + 1) := by
    unfold solNormScale
    rw [hu, one_pow, show (1 : ℝ) + 1 = 2 by norm_num, ← pow_mul, mul_comm (m + 1) 2,
        pow_mul, Real.sq_sqrt (by norm_num)]
  have hP_eval : ∀ s : ℕ,
      solP (m + 1) s (1 / 2) =
        (((Nat.choose m s : ℝ) - (if s = 0 then (0 : ℝ) else (Nat.choose m (s - 1) : ℝ))) : ℂ) := by
    intro s
    rw [solP_last_bit_recurrence]
    have hP1 : ∀ k : ℕ, solP m k (2 * (1 / 2 : ℝ)) = ((Nat.choose m k : ℝ) : ℂ) := fun k => by
      have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h2]
      unfold solP
      have hterm : ∀ w : Fin m → Bool, eReal (-(1 * (solE m w : ℝ))) = 1 := fun w => by
        rw [show -(1 * (solE m w : ℝ)) = ((-(solE m w : ℤ) : ℤ) : ℝ) by push_cast; ring]
        exact eReal_int _
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, card_solWeight_eq]
      push_cast; rfl
    rw [hP1 s]
    by_cases hs : s = 0
    · subst hs; simp
    · have hs1 : 1 ≤ s := by omega
      simp only [hs, hs1, ↓reduceIte, hP1 (s - 1)]
      have h3odd : (-((3 ^ (s - 1) : ℕ) : ℤ)) % 2 = 1 := by
        have : Odd (3 ^ (s - 1)) := (by decide : Odd 3).pow
        have h1 : ((3 ^ (s - 1) : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp this
        omega
      have he : eReal (-((3 : ℝ) ^ (s - 1) * (1 / 2 : ℝ))) = -1 := by
        have harg : -((3 : ℝ) ^ (s - 1) * (1 / 2 : ℝ)) =
            (((-((3 ^ (s - 1) : ℕ) : ℤ)) : ℝ) / 2) := by push_cast; ring
        rw [harg]
        exact eReal_odd_half h3odd
      rw [he]; push_cast; ring
  have hdens : solDensity (m + 1) u (1 / 2) =
      ((2 : ℝ) ^ (m + 1))⁻¹ *
        ∑ s ∈ Finset.range (m + 2),
          ((Nat.choose m s : ℝ) - (if s = 0 then (0 : ℝ) else (Nat.choose m (s - 1) : ℝ))) ^ 2 := by
    unfold solDensity solVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hP_eval s, norm_mul, norm_mul, mul_pow, mul_pow, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real,
        norm_pow, hu, one_pow, one_pow, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, inv_pow, hnorm_sq]
  rw [hdens]
  congr 1
  -- Evaluate the exact binomial sum via Vandermonde + Catalan identity!
  have hsum_nat :
      ∑ s ∈ Finset.range (m + 2),
        ((Nat.choose m s : ℝ) - (if s = 0 then (0 : ℝ) else (Nat.choose m (s - 1) : ℝ))) ^ 2 =
      2 * (Nat.choose (2 * m) m : ℝ) -
        if m = 0 then 0 else 2 * (Nat.choose (2 * m) (m - 1) : ℝ) := by
    have hsplit : ∀ s ∈ Finset.range (m + 2),
        ((Nat.choose m s : ℝ) - (if s = 0 then (0 : ℝ) else (Nat.choose m (s - 1) : ℝ))) ^ 2 =
        (Nat.choose m s : ℝ) ^ 2 +
          (if s = 0 then (0 : ℝ) else (Nat.choose m (s - 1) : ℝ) ^ 2) -
          2 * (if s = 0 then (0 : ℝ) else (Nat.choose m s : ℝ) * (Nat.choose m (s - 1) : ℝ)) := by
      intro s _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hS1 : ∑ s ∈ Finset.range (m + 2), (Nat.choose m s : ℝ) ^ 2 =
        (Nat.choose (2 * m) m : ℝ) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < m + 1),
          Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      have hvan := Nat.add_choose_eq m m m
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose m j) m] at hvan
      have hnat : Nat.choose (2 * m) m = ∑ s ∈ Finset.range (m + 1), Nat.choose m s * Nat.choose m s := by
        rw [two_mul, hvan]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
      rw [hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ => by push_cast; ring
    have hS2 : ∑ s ∈ Finset.range (m + 2),
        (if s = 0 then (0 : ℝ) else (Nat.choose m (s - 1) : ℝ) ^ 2) =
        (Nat.choose (2 * m) m : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hvan := Nat.add_choose_eq m m m
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose m j) m] at hvan
      have hnat : Nat.choose (2 * m) m = ∑ s ∈ Finset.range (m + 1), Nat.choose m s * Nat.choose m s := by
        rw [two_mul, hvan]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
      rw [hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ => by push_cast; ring
    have hS3 : ∑ s ∈ Finset.range (m + 2),
        (if s = 0 then (0 : ℝ) else (Nat.choose m s : ℝ) * (Nat.choose m (s - 1) : ℝ)) =
        if m = 0 then 0 else (Nat.choose (2 * m) (m - 1) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < m + 1),
          Nat.cast_zero, zero_mul, add_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp only [hm0, ↓reduceIte]
        have hvan := Nat.add_choose_eq m m (m - 1)
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => Nat.choose m i * Nat.choose m j) (m - 1),
          Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)] at hvan
        have hnat : Nat.choose (2 * m) (m - 1) =
            ∑ i ∈ Finset.range m, Nat.choose m (i + 1) * Nat.choose m i := by
          rw [two_mul, hvan]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : i < m := Finset.mem_range.mp hi
          have hsym : Nat.choose m (m - 1 - i) = Nat.choose m (i + 1) := by
            have := Nat.choose_symm (by omega : i + 1 ≤ m)
            rw [show m - (i + 1) = m - 1 - i by omega] at this
            exact this
          rw [hsym, mul_comm]
        rw [hnat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
    rw [hS1, hS2, hS3]
    split_ifs <;> ring
  rw [hsum_nat]
  have h2n : 2 * (m + 1) - 2 = 2 * m := by omega
  have hn1 : m + 1 - 1 = m := by omega
  rw [h2n, hn1]
  by_cases hm0 : m = 0
  · subst hm0; norm_num
  · simp only [hm0, ↓reduceIte]
    have hcat : Nat.choose (2 * m) m * m = Nat.choose (2 * m) (m - 1) * (m + 1) := by
      have h1 := Nat.choose_succ_right_eq (2 * m) (m - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), show 2 * m - (m - 1) = m + 1 by omega] at h1
      exact h1
    have hcatR : (Nat.choose (2 * m) m : ℝ) * (m : ℝ) =
        (Nat.choose (2 * m) (m - 1) : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hcat
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hm1_ne]
    linarith

/-- **Theorem 6 (`theorem_sol_first_bit_recurrence_B`):**
    Exact first-bit Recurrence B (`Wave 263C` Theorem 2(2), `(2.4)`):
    for EVERY `n : ℕ`, `u : ℂ`, `ψ : ℝ`, and `s : ℕ`,
    `v_{n+1, s}^{(u)}(ψ) = (1 + ‖u‖²)^{-1/2} · (v_{n, s}^{(u)}(ψ) + 1_{1 ≤ s} u e(-2^n ψ) v_{n, s-1}^{(u)}(3ψ))`. -/
theorem theorem_sol_first_bit_recurrence_B (n : ℕ) (u : ℂ) (ψ : ℝ) (s : ℕ) :
    solVec (n + 1) u ψ s =
      (((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        (solVec n u ψ s +
          if 1 ≤ s then u * eReal (-((2 : ℝ) ^ n * ψ)) * solVec n u (3 * ψ) (s - 1) else 0) := by
  have hP : solP (n + 1) s ψ =
      solP n s ψ +
        if 1 ≤ s then eReal (-((2 : ℝ) ^ n * ψ)) * solP n (s - 1) (3 * ψ) else 0 := by
    unfold solP
    set W := Finset.univ.filter (fun w : Fin (n + 1) → Bool => solWeight w = s)
    set W0 := W.filter (fun w => w 0 = false)
    set W1 := W.filter (fun w => w 0 = true)
    have hpart : W = W0 ∪ W1 := by
      ext w; simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw; cases h : w 0 <;> simp [hw]
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj : Disjoint W0 W1 := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; cases h2
    rw [hpart, Finset.sum_union hdisj]
    have hsum0 : ∑ w ∈ W0, eReal (-(ψ * (solE (n + 1) w : ℝ))) =
        ∑ w' ∈ Finset.univ.filter (fun w' : Fin n → Bool => solWeight w' = s),
          eReal (-(ψ * (solE n w' : ℝ))) := by
      refine Finset.sum_bij (fun w _ => walkTail w) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hW, h0⟩ := Finset.mem_filter.mp hw
        have hwt : solWeight w = s := (Finset.mem_filter.mp hW).2
        have hd := solWeight_cons_decomp' w
        rw [h0] at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwt.symm.trans hd |>.symm⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        rw [walk_eq_cons' w₁, walk_eq_cons' w₂, h1, h2, heq]
      · intro w' hw'
        have hwt' : solWeight w' = s := (Finset.mem_filter.mp hw').2
        refine ⟨walkCons false w', ?_, walkTail_cons' false w'⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkCons_zero' false w'⟩
        rw [solWeight_cons_decomp', walkCons_zero', walkTail_cons']; simpa using hwt'
      · intro w hw
        have h0 : w 0 = false := (Finset.mem_filter.mp hw).2
        rw [solE_cons_decomp' w, h0]; simp
    have hsum1 : ∑ w ∈ W1, eReal (-(ψ * (solE (n + 1) w : ℝ))) =
        if 1 ≤ s then
          eReal (-((2 : ℝ) ^ n * ψ)) *
            ∑ w' ∈ Finset.univ.filter (fun w' : Fin n → Bool => solWeight w' = s - 1),
              eReal (-(3 * ψ * (solE n w' : ℝ)))
        else 0 := by
      by_cases hs : 1 ≤ s
      · simp only [hs, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_bij (fun w _ => walkTail w) ?_ ?_ ?_ ?_
        · intro w hw
          obtain ⟨hW, h0⟩ := Finset.mem_filter.mp hw
          have hwt : solWeight w = s := (Finset.mem_filter.mp hW).2
          have hd := solWeight_cons_decomp' w
          rw [h0] at hd; simp only [↓reduceIte] at hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := (Finset.mem_filter.mp hw₁).2
          have h2 := (Finset.mem_filter.mp hw₂).2
          rw [walk_eq_cons' w₁, walk_eq_cons' w₂, h1, h2, heq]
        · intro w' hw'
          have hwt' : solWeight w' = s - 1 := (Finset.mem_filter.mp hw').2
          refine ⟨walkCons true w', ?_, walkTail_cons' true w'⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkCons_zero' true w'⟩
          rw [solWeight_cons_decomp', walkCons_zero', walkTail_cons']; simp only [↓reduceIte]; omega
        · intro w hw
          have h0 : w 0 = true := (Finset.mem_filter.mp hw).2
          rw [solE_cons_decomp' w, h0]
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
          rw [← eReal_add]; congr 1; ring
      · simp only [hs, ↓reduceIte]
        have hemp : W1 = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hW h0
          have hwt : solWeight w = s := (Finset.mem_filter.mp hW).2
          have hd := solWeight_cons_decomp' w
          rw [h0] at hd; simp only [↓reduceIte] at hd; omega
        rw [hemp, Finset.sum_empty]
    rw [hsum0, hsum1]
  unfold solVec solNormScale
  rw [pow_succ, mul_inv, Complex.ofReal_mul, hP]
  by_cases hs : 1 ≤ s
  · simp only [hs, ↓reduceIte]
    have hpow : u ^ s = u * u ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
    rw [mul_add, hpow]; ring
  · simp only [hs, ↓reduceIte, add_zero]; ring

/-- **Theorem 7 (`theorem_sol_3adic_triangle_cancellation`):**
    Exact `3`-adic triangle cancellation (`Wave 263C` Theorem 2(2), `(2.5)`):
    for EVERY `n ≥ 1`, `u : ℂ`, `ψ : ℝ`, and `s : ℕ`,
    `(1/3) ∑_{a=0}^2 v_{n, s}^{(u)}(ψ + a / 3) = (1 + ‖u‖²)^{-n/2} · 1_{s = 0}`. -/
theorem theorem_sol_3adic_triangle_cancellation (n : ℕ) (_hn : 1 ≤ n) (u : ℂ) (ψ : ℝ) (s : ℕ) :
    (3 : ℂ)⁻¹ * ∑ a ∈ Finset.range 3, solVec n u (ψ + (a : ℝ) / 3) s =
      if s = 0 then (((solNormScale n u)⁻¹ : ℝ) : ℂ) else 0 := by
  by_cases hs : s = 0
  · subst hs
    simp only [↓reduceIte]
    have hP0 : ∀ φ : ℝ, solP n 0 φ = 1 := fun φ => by
      unfold solP
      have huniq : Finset.univ.filter (fun w : Fin n → Bool => solWeight w = 0) = {fun _ => false} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hw
          ext i
          by_contra hne
          have ht : w i = true := by cases h : w i <;> simp_all
          have hpos : 0 < solWeight w := Finset.card_pos.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
          omega
        · intro hw; subst hw; simp [solWeight]
      rw [huniq, Finset.sum_singleton]
      simp [solE, eReal_zero]
    have hvec : ∀ a : ℕ, solVec n u (ψ + (a : ℝ) / 3) 0 = (((solNormScale n u)⁻¹ : ℝ) : ℂ) := fun a => by
      unfold solVec; rw [pow_zero, mul_one, hP0, mul_one]
    simp_rw [hvec, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    push_cast; field_simp [h3]
  · simp only [hs, ↓reduceIte]
    unfold solVec solP
    have hpull :
        ∑ a ∈ Finset.range 3,
          (((solNormScale n u)⁻¹ : ℝ) : ℂ) * u ^ s *
            ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s),
              eReal (-((ψ + (a : ℝ) / 3) * (solE n w : ℝ))) =
        (((solNormScale n u)⁻¹ : ℝ) : ℂ) * u ^ s *
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s),
            eReal (-(ψ * (solE n w : ℝ))) *
              ∑ a ∈ Finset.range 3, eReal ((a : ℝ) * (((-(solE n w : ℤ) : ℤ) : ℝ) / ((3 : ℕ) : ℝ))) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← eReal_add]; congr 1; push_cast; ring
    rw [hpull]
    have hzero : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s),
        eReal (-(ψ * (solE n w : ℝ))) *
          ∑ a ∈ Finset.range 3, eReal ((a : ℝ) * (((-(solE n w : ℤ) : ℤ) : ℝ) / ((3 : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hwt : 1 ≤ solWeight w := by
        have := (Finset.mem_filter.mp hw).2; omega
      have hndvd : ¬ (3 ∣ solE n w) := theorem_sol_3adic_nondivisibility n w hwt
      have hndvdZ : ¬ ((3 : ℤ) ∣ -(solE n w : ℤ)) := by
        intro ⟨q, hq⟩
        apply hndvd
        exact Int.ofNat_dvd.mp ⟨-q, by push_cast; linarith⟩
      rw [sum_range_eReal_div_eq_zero (by omega : 0 < 3) hndvdZ (dvd_refl 3), mul_zero]
    rw [hzero, mul_zero, mul_zero]

private lemma real_cosh_le_exp_half_sq (ε : ℝ) : Real.cosh ε ≤ Real.exp (ε ^ 2 / 2) := by
  -- Reduce to `t = |ε| ≥ 0` by evenness.
  set t : ℝ := |ε|
  have ht0 : 0 ≤ t := abs_nonneg ε
  have heven : Real.cosh ε = Real.cosh t := by
    rcases le_or_gt 0 ε with h | h
    · rw [show t = ε from abs_of_nonneg h]
    · rw [show t = -ε from abs_of_neg h, Real.cosh_neg]
  rw [heven, ← sq_abs ε]
  have hd_cosh : ∀ x : ℝ, HasDerivAt Real.cosh (Real.sinh x) x := fun x => by
    have hfun : Real.cosh = fun y => (Real.exp y + Real.exp (-y)) / 2 := funext Real.cosh_eq
    rw [hfun]
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-(Real.exp (-x))) x := by
      convert (hasDerivAt_neg x).exp using 1; ring
    convert (h1.add h2).div_const 2 using 1
    rw [Real.sinh_eq]; ring
  have hd_sinh : ∀ x : ℝ, HasDerivAt Real.sinh (Real.cosh x) x := fun x => by
    have hfun : Real.sinh = fun y => (Real.exp y - Real.exp (-y)) / 2 := funext Real.sinh_eq
    rw [hfun]
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-(Real.exp (-x))) x := by
      convert (hasDerivAt_neg x).exp using 1; ring
    convert (h1.sub h2).div_const 2 using 1
    rw [Real.cosh_eq]; ring
  -- Step 1: `sinh x ≤ x * cosh x` for `x ≥ 0`.
  let ψ : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (x * Real.sinh x) x := fun x => by
    have h1 : HasDerivAt (fun y => y * Real.cosh y) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (hd_cosh x)
    have h2 := h1.sub (hd_sinh x)
    convert h2 using 1; ring
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous ψ).continuousOn
      (fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hψ_deriv x).deriv]
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hsinh_nn : 0 ≤ Real.sinh x := by
      rw [Real.sinh_eq]
      have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      linarith
    exact mul_nonneg hx0 hsinh_nn
  have hsinh_le : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := fun x hx => by
    have := hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp [ψ] at this
    simp only [zero_mul, Real.sinh_zero, sub_self] at this
    linarith
  -- Step 2: `φ(x) = exp(-x²/2) * cosh x` is antitone on `[0, ∞)` with `φ(0) = 1`.
  let φ : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hφ_deriv : ∀ x : ℝ,
      HasDerivAt φ (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := fun x => by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-((2 * x ^ 1) / 2))) x :=
      (((hasDerivAt_pow 2 x).div_const 2).neg).exp
    have hmul := hexp.mul (hd_cosh x)
    convert hmul using 1; ring
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by fun_prop : Continuous φ).continuousOn
      (fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hφ_deriv x).deriv]
    rw [interior_Ici] at hx
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hsinh_le x (Set.mem_Ioi.mp hx).le))
  have hφt : φ t ≤ φ 0 := hφ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
  dsimp [φ] at hφt
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
             mul_one] at hφt
  have hmul := mul_le_mul_of_nonneg_left hφt (Real.exp_pos (t ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private lemma integral_eReal_int_mul (k : ℤ) :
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
      (continuous_eReal.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [mul_one, mul_zero, eReal_int k, eReal_zero, sub_self]

/-- **Theorem 8 (`theorem_sol_3lacunary_subgaussian_mgf`):**
    Exact 3-line `3`-lacunary sub-Gaussian MGF bound (`Wave 263C` Theorem 2(3)):
    for EVERY `M : ℕ`, EVERY `3`-lacunary sequence `m : Fin M → ℕ` with `m_0 ≥ 1` and
    `m_{j+1} ≥ 3 m_j`, and EVERY `ε : ℝ`,
    `∫_0^1 exp(ε ∑_{j=0}^{M-1} cos(2π m_j ψ)) dψ ≤ cosh(ε)^M ≤ exp(ε² M / 2)`. -/
theorem theorem_sol_3lacunary_subgaussian_mgf (M : ℕ) (m : Fin M → ℕ)
    (hm0 : ∀ h : 0 < M, 1 ≤ m ⟨0, h⟩)
    (hlac : ∀ (j : ℕ) (hj : j + 1 < M), 3 * m ⟨j, by omega⟩ ≤ m ⟨j + 1, hj⟩)
    (ε : ℝ) :
    (∫ ψ in (0 : ℝ)..1, Real.exp (ε * ∑ j : Fin M, Real.cos (2 * Real.pi * (m j : ℝ) * ψ))) ≤
      (Real.cosh ε) ^ M ∧
    (Real.cosh ε) ^ M ≤ Real.exp (ε ^ 2 * (M : ℝ) / 2) := by
  -- Second inequality: `cosh(ε)^M ≤ exp(ε² M / 2)`.
  have hsubg : (Real.cosh ε) ^ M ≤ Real.exp (ε ^ 2 * (M : ℝ) / 2) := by
    calc (Real.cosh ε) ^ M
        ≤ (Real.exp (ε ^ 2 / 2)) ^ M :=
          pow_le_pow_left₀ (Real.cosh_pos ε).le (real_cosh_le_exp_half_sq ε) M
      _ = Real.exp ((M : ℝ) * (ε ^ 2 / 2)) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp (ε ^ 2 * (M : ℝ) / 2) := by congr 1; ring
  refine ⟨?_, hsubg⟩
  -- Pointwise convexity bound: `exp(ε x) ≤ cosh ε + sinh ε * x` for `x ∈ [-1, 1]`.
  have hconv : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      Real.exp (ε * x) ≤ Real.cosh ε + Real.sinh ε * x := by
    intro x hx0 hx1
    have hw1 : 0 ≤ (1 + x) / 2 := by linarith
    have hw2 : 0 ≤ (1 - x) / 2 := by linarith
    have hwsum : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
    have hcomb : ((1 + x) / 2) * ε + ((1 - x) / 2) * (-ε) = ε * x := by ring
    have hcvx := convexOn_exp.2 (Set.mem_univ ε) (Set.mem_univ (-ε)) hw1 hw2 hwsum
    simp only [smul_eq_mul] at hcvx
    rw [hcomb] at hcvx
    have hrhs : ((1 + x) / 2) * Real.exp ε + ((1 - x) / 2) * Real.exp (-ε) =
        Real.cosh ε + Real.sinh ε * x := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith
  have hpt : ∀ ψ : ℝ,
      Real.exp (ε * ∑ j : Fin M, Real.cos (2 * Real.pi * (m j : ℝ) * ψ)) ≤
      ∏ j : Fin M, (Real.cosh ε + Real.sinh ε * Real.cos (2 * Real.pi * (m j : ℝ) * ψ)) := by
    intro ψ
    rw [Finset.mul_sum, Real.exp_sum]
    refine prod_le_prod_of_nonneg Finset.univ _ _ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
    exact hconv _ (Real.neg_one_le_cos _) (Real.cos_le_one _)
  -- Step 2: `3`-lacunary partial sum bound `2 * ∑_{j < k} m_j < m_k`.
  have hpsum : ∀ (k : ℕ) (hk : k < M),
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < k), m j) < m ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hemp : Finset.univ.filter (fun j : Fin M => j.val < 0) = ∅ := by
        ext j; simp
      rw [hemp, Finset.sum_empty, mul_zero]
      exact hm0 (by omega)
    | succ k ih =>
      intro hk
      have hsplit : Finset.univ.filter (fun j : Fin M => j.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin M => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin M) ∉ Finset.univ.filter (fun j : Fin M => j.val < k) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hprev := ih (by omega)
      have hstep := hlac k hk
      omega
  -- Step 3: Exact Riesz-product integral `∫_0^1 ∏_j (cosh ε + sinh ε cos(2π m_j ψ)) dψ = (cosh ε)^M`.
  have hriesz :
      ∫ ψ in (0 : ℝ)..1,
        ∏ j : Fin M, (Real.cosh ε + Real.sinh ε * Real.cos (2 * Real.pi * (m j : ℝ) * ψ)) =
      (Real.cosh ε) ^ M := by
    -- Lift to `ℂ` via `cos(2π m_j ψ) = (eReal(m_j ψ) + eReal(-m_j ψ)) / 2`.
    let sgn : Fin 3 → ℤ := fun t => if t.val = 0 then 0 else if t.val = 1 then 1 else -1
    let wt : Fin 3 → ℂ := fun t =>
      if t.val = 0 then (Real.cosh ε : ℂ) else ((Real.sinh ε / 2 : ℝ) : ℂ)
    have hfactor : ∀ (j : Fin M) (ψ : ℝ),
        ((Real.cosh ε + Real.sinh ε * Real.cos (2 * Real.pi * (m j : ℝ) * ψ) : ℝ) : ℂ) =
        ∑ t : Fin 3, wt t * eReal (((sgn t * (m j : ℤ) : ℤ) : ℝ) * ψ) := by
      intro j ψ
      rw [Fin.sum_univ_three]
      dsimp [wt, sgn]
      simp only [zero_mul, Int.cast_zero, one_mul, neg_mul, eReal_zero, mul_one]
      have hcos : ((Real.cos (2 * Real.pi * (m j : ℝ) * ψ) : ℝ) : ℂ) =
          (eReal ((m j : ℝ) * ψ) + eReal (-((m j : ℝ) * ψ))) / 2 := by
        unfold eReal
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((m j : ℝ) * ψ : ℝ) : ℂ) =
            ((2 * Real.pi * (m j : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-((m j : ℝ) * ψ) : ℝ) : ℂ) =
            -((2 * Real.pi * (m j : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, h2, Complex.ofReal_cos, Complex.cos]
      rw [Complex.ofReal_add, Complex.ofReal_mul, hcos]
      push_cast; ring
    have hprod_expand : ∀ ψ : ℝ,
        ((∏ j : Fin M, (Real.cosh ε + Real.sinh ε * Real.cos (2 * Real.pi * (m j : ℝ) * ψ)) : ℝ) : ℂ) =
        ∑ σ : Fin M → Fin 3,
          (∏ j : Fin M, wt (σ j)) * eReal (((∑ j : Fin M, sgn (σ j) * (m j : ℤ) : ℤ) : ℝ) * ψ) := by
      intro ψ
      rw [Complex.ofReal_prod]
      simp_rw [hfactor]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hprod_e : ∀ S : Finset (Fin M),
          ∏ j ∈ S, eReal (((sgn (σ j) * (m j : ℤ) : ℤ) : ℝ) * ψ) =
          eReal (((∑ j ∈ S, sgn (σ j) * (m j : ℤ) : ℤ) : ℝ) * ψ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [eReal_zero]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, ← eReal_add]
          congr 1; push_cast; ring
      exact hprod_e Finset.univ
    -- Key `3`-lacunary frequency uniqueness: `∑ j, sgn (σ j) * m j = 0 ↔ σ = 0`.
    have hfreq_zero : ∀ σ : Fin M → Fin 3,
        (∑ j : Fin M, sgn (σ j) * (m j : ℤ)) = 0 ↔ σ = fun _ => 0 := by
      intro σ
      constructor
      · intro hsum
        by_contra hne
        have hnz_nonempty : (Finset.univ.filter fun j : Fin M => σ j ≠ 0).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
          apply hne
          funext j
          by_contra hj
          exact hemp (Finset.mem_univ j) hj
        set jMax : Fin M := (Finset.univ.filter fun j : Fin M => σ j ≠ 0).max' hnz_nonempty
        have hjMax_ne : σ jMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hnz_nonempty)).2
        have hle_jMax : ∀ j : Fin M, σ j ≠ 0 → j ≤ jMax := fun j hj =>
          Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        have hsgn_abs : ∀ t : Fin 3, |sgn t| ≤ 1 := fun t => by
          fin_cases t <;> simp [sgn]
        have hsgn_nz : |sgn (σ jMax)| = 1 := by
          have hval : (σ jMax).val ≠ 0 := fun hv => hjMax_ne (Fin.ext hv)
          have hlt3 : (σ jMax).val < 3 := (σ jMax).isLt
          dsimp [sgn]
          have hcases : (σ jMax).val = 1 ∨ (σ jMax).val = 2 := by omega
          rcases hcases with h1 | h2
          · simp [h1]
          · simp [h2]
        have hrest_eq : ∑ j : Fin M, sgn (σ j) * (m j : ℤ) =
            sgn (σ jMax) * (m jMax : ℤ) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val),
                sgn (σ j) * (m j : ℤ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jMax)]
          congr 1
          refine (Finset.sum_subset ?_ ?_).symm
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, Finset.mem_univ j⟩
          · intro j hj hnot
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            have hσ0 : σ j = 0 := by
              by_contra hnz
              have hle := hle_jMax j hnz
              have : j.val ≤ jMax.val := hle
              exact hj (Fin.ext (by omega))
            simp [hσ0, sgn]
        rw [hrest_eq] at hsum
        have habs_top : |sgn (σ jMax) * (m jMax : ℤ)| = (m jMax : ℤ) := by
          rw [abs_mul, hsgn_nz, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have habs_tail :
            |∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), sgn (σ j) * (m j : ℤ)| ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), (m j : ℤ) := by
          calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val),
                |sgn (σ j) * (m j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), (m j : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_of_nonneg (a := (m j : ℤ)) (Nat.cast_nonneg _)]
                have h1 := hsgn_abs (σ j)
                nlinarith [Nat.cast_nonneg (α := ℤ) (m j)]
        have hlt_tail :
            (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), (m j : ℤ)) < (m jMax : ℤ) := by
          have hnat := hpsum jMax.val jMax.isLt
          have hcast : (2 : ℤ) * (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), (m j : ℤ)) <
              (m jMax : ℤ) := by exact_mod_cast hnat
          have hnn : (0 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), (m j : ℤ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
        have heq_abs : |sgn (σ jMax) * (m jMax : ℤ)| =
            |∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), sgn (σ j) * (m j : ℤ)| := by
          have : sgn (σ jMax) * (m jMax : ℤ) =
              -(∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < jMax.val), sgn (σ j) * (m j : ℤ)) := by
            linarith
          rw [this, abs_neg]
        linarith
      · intro h0; subst h0; simp [sgn]
    suffices hC :
        ((∫ ψ in (0 : ℝ)..1,
            ∏ j : Fin M, (Real.cosh ε + Real.sinh ε * Real.cos (2 * Real.pi * (m j : ℝ) * ψ)) : ℝ) : ℂ) =
        (((Real.cosh ε) ^ M : ℝ) : ℂ) by
      exact Complex.ofReal_injective hC
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hprod_expand]
    have hsum_int : ∀ S : Finset (Fin M → Fin 3),
        (∫ ψ in (0 : ℝ)..1,
          ∑ σ ∈ S, (∏ j : Fin M, wt (σ j)) *
            eReal (((∑ j : Fin M, sgn (σ j) * (m j : ℤ) : ℤ) : ℝ) * ψ)) =
        ∑ σ ∈ S, ∫ ψ in (0 : ℝ)..1,
          (∏ j : Fin M, wt (σ j)) *
            eReal (((∑ j : Fin M, sgn (σ j) * (m j : ℤ) : ℤ) : ℝ) * ψ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hcont_a : IntervalIntegrable
            (fun ψ : ℝ => (∏ j : Fin M, wt (a j)) *
              eReal (((∑ j : Fin M, sgn (a j) * (m j : ℤ) : ℤ) : ℝ) * ψ)) volume 0 1 :=
          (continuous_const.mul (continuous_eReal.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        have hcont_s : IntervalIntegrable
            (fun ψ : ℝ => ∑ σ ∈ s, (∏ j : Fin M, wt (σ j)) *
              eReal (((∑ j : Fin M, sgn (σ j) * (m j : ℤ) : ℤ) : ℝ) * ψ)) volume 0 1 :=
          (continuous_sum_finset s _ fun σ _ =>
            continuous_const.mul (continuous_eReal.comp
              (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add hcont_a hcont_s, ih]
    rw [hsum_int Finset.univ]
    have hterm : ∀ σ : Fin M → Fin 3,
        (∫ ψ in (0 : ℝ)..1,
          (∏ j : Fin M, wt (σ j)) * eReal (((∑ j : Fin M, sgn (σ j) * (m j : ℤ) : ℤ) : ℝ) * ψ)) =
        if σ = fun _ => 0 then (((Real.cosh ε) ^ M : ℝ) : ℂ) else 0 := by
      intro σ
      rw [intervalIntegral.integral_const_mul, integral_eReal_int_mul]
      by_cases h0 : σ = fun _ => 0
      · subst h0; simp [sgn, wt]
      · have hfnz : ∑ j : Fin M, sgn (σ j) * (m j : ℤ) ≠ 0 := fun hz => h0 ((hfreq_zero σ).mp hz)
        simp only [hfnz, h0, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin M => (0 : Fin 3))]
    simp
  rw [← hriesz]
  have hcont1 : Continuous (fun ψ : ℝ =>
      Real.exp (ε * ∑ j : Fin M, Real.cos (2 * Real.pi * (m j : ℝ) * ψ))) := by
    fun_prop
  have hcont2 : Continuous (fun ψ : ℝ =>
      ∏ j : Fin M, (Real.cosh ε + Real.sinh ε * Real.cos (2 * Real.pi * (m j : ℝ) * ψ))) := by
    fun_prop
  exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1) fun ψ _ => hpt ψ

/-- **Theorem 9 (`theorem_sol_convex_mixture_barrier`):**
    The 3-line `1/2 + 1/2 · f_n` Convex-Mixture Barrier (`Wave 263C` Theorem 3(1)):
    for EVERY `n : ℕ`, `u : ℂ`, and `ψ : ℝ`, `f̃_n = 1/2 + 1/2 · f_n` satisfies:
    1. `0 ≤ f̃_n(ψ)` and `∫_0^1 f̃_n(ψ) dψ = 1`,
    2. exact `(T_2)_*`-invariance `1/2 · (f̃_{n+1}(ψ/2) + f̃_{n+1}((ψ+1)/2)) = f̃_n(ψ)`, and
    3. `1 / √2 ≤ ∫_0^1 √(f̃_n(ψ)) dψ` uniformly for ALL `n`. -/
theorem theorem_sol_convex_mixture_barrier (n : ℕ) (u : ℂ) (ψ : ℝ) :
    0 ≤ solMixDensity n u ψ ∧
    (∫ θ in (0 : ℝ)..1, solMixDensity n u θ) = 1 ∧
    (1 / 2 : ℝ) * (solMixDensity (n + 1) u (ψ / 2) + solMixDensity (n + 1) u ((ψ + 1) / 2)) =
      solMixDensity n u ψ ∧
    (Real.sqrt 2)⁻¹ ≤ ∫ θ in (0 : ℝ)..1, Real.sqrt (solMixDensity n u θ) := by
  have hnn : ∀ θ : ℝ, 0 ≤ solMixDensity n u θ := fun θ => by
    unfold solMixDensity; linarith [solDensity_nonneg n u θ]
  have hint1 : (∫ θ in (0 : ℝ)..1, solMixDensity n u θ) = 1 := by
    unfold solMixDensity
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (((continuous_solDensity n u).intervalIntegrable 0 1).const_mul (1 / 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_solDensity_eq_one]
    norm_num
  have hinv :
      (1 / 2 : ℝ) * (solMixDensity (n + 1) u (ψ / 2) + solMixDensity (n + 1) u ((ψ + 1) / 2)) =
      solMixDensity n u ψ := by
    unfold solMixDensity
    have h1 := (theorem_sol_product_martingale_and_antipodal_symmetry n (n + 1) (by omega) u ψ (ψ / 2)).2.2.2.1
    have h2 := (theorem_sol_product_martingale_and_antipodal_symmetry n (n + 1) (by omega) u ψ ((ψ + 1) / 2)).2.2.2.1
    have hanti := (theorem_sol_product_martingale_and_antipodal_symmetry n (n + 1) (by omega) u ψ (ψ / 2)).1
    rw [show ψ / 2 + 1 / 2 = (ψ + 1) / 2 by ring] at hanti
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [show 2 * (ψ / 2) = ψ by ring] at h1
    rw [show 2 * ((ψ + 1) / 2) = ψ + 1 by ring, solDensity_add_one, hanti] at h2
    linarith
  have hbar : (Real.sqrt 2)⁻¹ ≤ ∫ θ in (0 : ℝ)..1, Real.sqrt (solMixDensity n u θ) := by
    have hpt : ∀ θ : ℝ, (Real.sqrt 2)⁻¹ ≤ Real.sqrt (solMixDensity n u θ) := fun θ => by
      have hhalf : (1 / 2 : ℝ) ≤ solMixDensity n u θ := by
        unfold solMixDensity; linarith [solDensity_nonneg n u θ]
      calc (Real.sqrt 2)⁻¹ = Real.sqrt (1 / 2 : ℝ) := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
        _ ≤ Real.sqrt (solMixDensity n u θ) := Real.sqrt_le_sqrt hhalf
    have hcont : Continuous (fun θ : ℝ => Real.sqrt (solMixDensity n u θ)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_solDensity n u)))
    have hconst : ∫ _θ in (0 : ℝ)..1, (Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      intervalIntegrable_const (hcont.intervalIntegrable 0 1) fun θ _ => hpt θ
  exact ⟨hnn ψ, hint1, hinv, hbar⟩

end Pillar1SOLSupermartingaleAndRecurrences

/-! ============================================================================================
## PILLAR 2: Unconditional Thin-Climb Post-Horizon Haar Mixing & Exact Bézout Reciprocity
## (`Wave 263D` Theorems 1.1–1.3)
============================================================================================ -/

section Pillar2ThinClimbMixingAndBezoutReciprocity

/-- Finite set of thin-climb words `W_{K, S}`, encoded as strictly increasing partial-halving
    vectors `A : Fin K → Fin S` with `A 0 = 0`. -/
def thinWordFinset (K S : ℕ) : Finset (Fin K → Fin S) :=
  Finset.univ.filter fun A : Fin K → Fin S =>
    StrictMono A ∧ ∀ h : 0 < K, (A ⟨0, h⟩).val = 0

/-- Natural-valued partial halving vector associated to `A : Fin K → Fin S`. -/
def thinWordVal {K S : ℕ} (A : Fin K → Fin S) : Fin K → ℕ :=
  fun j => (A j).val

/-- Carry polynomial `Q(A) = ∑_{j=0}^{K-1} 3^{K-1-j} · 2^{A_j}` on `thinWordFinset K S`. -/
def thinWordQ {K S : ℕ} (A : Fin K → Fin S) : ℕ :=
  monotoneCarryQ K (thinWordVal A)

/-- Modular inverse `(3^K)^{-1} mod 2^M ∈ {0, ..., 2^M - 1}`. -/
def invThreePowMod2 (K M : ℕ) : ℕ :=
  ((((3 : ZMod (2 ^ M)) ^ K)⁻¹)).val

/-- Exact lifted `2`-adic residue `N_R(A; c) = (2^S - c · (3^K)^{-1} Q(A)) mod 2^{S+R}`. -/
def thinLiftN (K S R c : ℕ) (A : Fin K → Fin S) : ℕ :=
  (((2 ^ S : ℕ) : ZMod (2 ^ (S + R))) -
    ((c : ZMod (2 ^ (S + R))) * (invThreePowMod2 K (S + R) : ZMod (2 ^ (S + R))) *
      (thinWordQ A : ZMod (2 ^ (S + R))))).val

/-- Exact minimal odd seed `x_0(A; c) = N_R(A; c) mod 2^{S+1}`. -/
def thinSeedX0 (K S R c : ℕ) (A : Fin K → Fin S) : ℕ :=
  thinLiftN K S R c A % 2 ^ (S + 1)

/-- Exact post-horizon top `R - 1` bits `b_R(A; c) = ⌊N_R(A; c) / 2^{S+1}⌋ ∈ {0, ..., 2^{R-1}-1}`. -/
def thinPostBit (K S R c : ℕ) (A : Fin K → Fin S) : ℕ :=
  thinLiftN K S R c A / 2 ^ (S + 1)

/-- Exact post-horizon integer `x_K(A; c) = (3^K x_0(A; c) + c Q(A)) / 2^S`. -/
def thinPostXK (K S R c : ℕ) (A : Fin K → Fin S) : ℕ :=
  (3 ^ K * thinSeedX0 K S R c A + c * thinWordQ A) / 2 ^ S

/-- `2`-adic Fourier transform `Ŵ_{K, S}(ξ; 2^M) = |W_{K, S}|^{-1} ∑_{w ∈ W_{K, S}} e(ξ Q(w) / 2^M)`. -/
noncomputable def thinCharSum (K S M : ℕ) (ξ : ℤ) : ℂ :=
  ((thinWordFinset K S).card : ℂ)⁻¹ *
    ∑ A ∈ thinWordFinset K S, eReal ((ξ : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ M)

/-- `3`-adic Fourier transform `Ŵ_{K, S}^{(3)}(η; 3^K) = |W_{K, S}|^{-1} ∑_{w ∈ W_{K, S}} e(η Q(w) / 3^K)`. -/
noncomputable def thinCharSum3 (K S : ℕ) (η : ℤ) : ℂ :=
  ((thinWordFinset K S).card : ℂ)⁻¹ *
    ∑ A ∈ thinWordFinset K S, eReal ((η : ℝ) * (thinWordQ A : ℝ) / (3 : ℝ) ^ K)

/-- Empirical probability that `b_R(A; c) = b` over `A ∈ thinWordFinset K S`. -/
noncomputable def thinBitProb (K S R c b : ℕ) : ℝ :=
  (((thinWordFinset K S).filter (fun A => thinPostBit K S R c A = b)).card : ℝ) /
    ((thinWordFinset K S).card : ℝ)

/-- Total variation distance `TV_R(W_{K, S}; c)` between `b_R(·; c)` and `Unif({0, ..., 2^{R-1}-1})`. -/
noncomputable def thinBitTV (K S R c : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ b ∈ Finset.range (2 ^ (R - 1)),
    |thinBitProb K S R c b - ((2 : ℝ) ^ (R - 1))⁻¹|

/-- Exact cardinality `|W_{K, S}| = C(S - 1, K - 1)` for all `1 ≤ K ≤ S`. -/
private lemma card_thinWordFinset (K S : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S) :
    (thinWordFinset K S).card = Nat.choose (S - 1) (K - 1) := by
  have hS : 1 ≤ S := by omega
  have hbij : (thinWordFinset K S).card =
      (Finset.powersetCard (K - 1) (Finset.Ico 1 S)).card := by
    refine Finset.card_bij
      (fun (A : Fin K → Fin S) _ =>
        (Finset.univ.filter fun j : Fin K => 0 < j.val).image fun j => (A j).val) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hmono, h0⟩ := (Finset.mem_filter.mp hA).2
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hj0 : 0 < j.val := (Finset.mem_filter.mp hj).2
        have hlt : (A ⟨0, by omega⟩) < A j := hmono (by simp [Fin.lt_def, hj0])
        have hltv : (A ⟨0, by omega⟩).val < (A j).val := hlt
        rw [h0 (by omega)] at hltv
        exact Finset.mem_Ico.mpr ⟨by omega, (A j).isLt⟩
      · rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq => hmono.injective (Fin.ext heq))]
        have hfilt : (Finset.univ.filter fun j : Fin K => 0 < j.val) =
            Finset.univ.erase ⟨0, by omega⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro hlt heq; rw [heq] at hlt; simp at hlt
          · intro hne
            by_contra h0
            exact hne (Fin.ext (by simp only; omega))
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · intro A₁ hA₁ A₂ hA₂ heq
      obtain ⟨hmono₁, h0₁⟩ := (Finset.mem_filter.mp hA₁).2
      obtain ⟨hmono₂, h0₂⟩ := (Finset.mem_filter.mp hA₂).2
      -- Both `A₁` and `A₂` are strictly increasing with the exact same image `insert 0 (...)`.
      have himg : Finset.image (fun j : Fin K => (A₁ j).val) Finset.univ =
          Finset.image (fun j : Fin K => (A₂ j).val) Finset.univ := by
        have hsplit : ∀ A : Fin K → Fin S, (∀ h : 0 < K, (A ⟨0, h⟩).val = 0) →
            Finset.image (fun j : Fin K => (A j).val) Finset.univ =
            insert 0 ((Finset.univ.filter fun j : Fin K => 0 < j.val).image fun j => (A j).val) := by
          intro A hA0
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
                     Finset.mem_filter]
          constructor
          · rintro ⟨j, rfl⟩
            by_cases hj : j.val = 0
            · left; have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this, hA0 (by omega)]
            · right; exact ⟨j, by omega, rfl⟩
          · rintro (rfl | ⟨j, _, rfl⟩)
            · exact ⟨⟨0, by omega⟩, hA0 (by omega)⟩
            · exact ⟨j, rfl⟩
        rw [hsplit A₁ h0₁, hsplit A₂ h0₂, heq]
      -- Two strictly monotone functions `Fin K → ℕ` with the same image Finset are equal.
      have hval_eq : ∀ j : Fin K, (A₁ j).val = (A₂ j).val := by
        set T : Finset ℕ := Finset.image (fun j : Fin K => (A₁ j).val) Finset.univ
        have hTcard : T.card = K := by
          dsimp [T]
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => hmono₁.injective (Fin.ext h)),
              Finset.card_univ, Fintype.card_fin]
        let e₁ : Fin K ↪o ℕ := OrderEmbedding.ofStrictMono (fun j => (A₁ j).val)
          (fun j₁ j₂ h => hmono₁ h)
        let e₂ : Fin K ↪o ℕ := OrderEmbedding.ofStrictMono (fun j => (A₂ j).val)
          (fun j₁ j₂ h => hmono₂ h)
        have hr1 : Set.range e₁ = (T : Set ℕ) := by
          ext x; simp [T, e₁, OrderEmbedding.ofStrictMono]
        have hr2 : Set.range e₂ = (T : Set ℕ) := by
          ext x; rw [show T = Finset.image (fun j : Fin K => (A₂ j).val) Finset.univ from himg]
          simp [e₂, OrderEmbedding.ofStrictMono]
        have heq_emb : e₁ = e₂ := by
          have h1 : e₁ = T.orderEmbOfFin hTcard := Finset.orderEmbOfFin_unique' hTcard (fun j => by
            have : e₁ j ∈ Set.range e₁ := Set.mem_range_self j
            rw [hr1] at this; exact this)
          have h2 : e₂ = T.orderEmbOfFin hTcard := Finset.orderEmbOfFin_unique' hTcard (fun j => by
            have : e₂ j ∈ Set.range e₂ := Set.mem_range_self j
            rw [hr2] at this; exact this)
          exact h1.trans h2.symm
        intro j
        exact congrArg (fun f : Fin K ↪o ℕ => f j) heq_emb
      ext j
      exact hval_eq j
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have h0not : (0 : ℕ) ∉ T := fun h0 => by
        have := (Finset.mem_Ico.mp (hT.1 h0)).1; omega
      set U : Finset ℕ := insert 0 T
      have hUcard : U.card = K := by
        rw [Finset.card_insert_of_notMem h0not, hT.2]; omega
      let emb : Fin K ↪o ℕ := U.orderEmbOfFin hUcard
      have hemb_lt : ∀ j : Fin K, emb j < S := fun j => by
        have hmem : emb j ∈ U := U.orderEmbOfFin_mem hUcard j
        rcases Finset.mem_insert.mp hmem with h0 | hTmem
        · rw [h0]; omega
        · exact (Finset.mem_Ico.mp (hT.1 hTmem)).2
      let A : Fin K → Fin S := fun j => ⟨emb j, hemb_lt j⟩
      have hA_mono : StrictMono A := fun j₁ j₂ h => emb.strictMono h
      have hA0 : (A ⟨0, by omega⟩).val = 0 := by
        have h0mem : (0 : ℕ) ∈ U := Finset.mem_insert_self 0 T
        have hle0 : emb ⟨0, by omega⟩ ≤ 0 := by
          have : ∃ j : Fin K, emb j = 0 := by
            have hrange : Set.range emb = (U : Set ℕ) := Finset.range_orderEmbOfFin U hUcard
            have : (0 : ℕ) ∈ Set.range emb := by rw [hrange]; exact h0mem
            exact this
          obtain ⟨j, hj⟩ := this
          have hmon : emb ⟨0, by omega⟩ ≤ emb j :=
            emb.monotone (show (⟨0, by omega⟩ : Fin K) ≤ j by simp [Fin.le_def])
          omega
        exact Nat.le_zero.mp hle0
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_mono, fun _ => hA0⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hmem : emb j ∈ U := U.orderEmbOfFin_mem hUcard j
        rcases Finset.mem_insert.mp hmem with h0 | hTmem
        · have hlt : emb ⟨0, by omega⟩ < emb j := emb.strictMono (by simp [Fin.lt_def, hj])
          have : (A ⟨0, by omega⟩).val < emb j := hlt
          rw [hA0, h0] at this; omega
        · exact hTmem
      · intro hxT
        have hxU : x ∈ U := Finset.mem_insert_of_mem hxT
        have hrange : Set.range emb = (U : Set ℕ) := Finset.range_orderEmbOfFin U hUcard
        have : x ∈ Set.range emb := by rw [hrange]; exact hxU
        obtain ⟨j, hj⟩ := this
        refine ⟨j, ?_, hj⟩
        by_contra h0
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hj0] at hj
        have : x = 0 := by rw [← hj]; exact hA0
        rw [this] at hxT
        exact h0not hxT
  rw [hbij, Finset.card_powersetCard, Nat.card_Ico]

/-- **Theorem 10 (`theorem_thin_climb_2adic_injectivity`):**
    Strict `2`-adic injectivity of `A ↦ Q(A) mod 2^M` (`Wave 263D` Theorem 1.1(1)):
    for EVERY `K ≥ 1`, `S ≥ K`, `M ≥ S`, and any two strictly monotone partial-halving vectors
    `A, B : Fin K → ℕ` bounded by `S`, if `monotoneCarryQ K A ≡ monotoneCarryQ K B [MOD 2^M]`,
    then `A = B`. In particular, `A ↦ thinWordQ A % 2^M` is injective on `thinWordFinset K S`
    of exact cardinality `C(S - 1, K - 1)`. -/
theorem theorem_thin_climb_2adic_injectivity (K S M : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S) (hSM : S ≤ M) :
    (∀ A B : Fin K → ℕ, StrictMono A → StrictMono B →
      (∀ j, A j < S) → (∀ j, B j < S) →
      monotoneCarryQ K A ≡ monotoneCarryQ K B [MOD 2 ^ M] → A = B) ∧
    (thinWordFinset K S).card = Nat.choose (S - 1) (K - 1) ∧
    Set.InjOn (fun A : Fin K → Fin S => thinWordQ A % 2 ^ M) (thinWordFinset K S : Set (Fin K → Fin S)) := by
  have hinj : ∀ A B : Fin K → ℕ, StrictMono A → StrictMono B →
      (∀ j, A j < S) → (∀ j, B j < S) →
      monotoneCarryQ K A ≡ monotoneCarryQ K B [MOD 2 ^ M] → A = B := by
    intro A B hAm hBm hAb hBb hmod
    by_contra hne
    have hdiff_ne : (Finset.univ.filter fun j : Fin K => A j ≠ B j).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      apply hne; ext j
      by_contra hj; exact hemp (Finset.mem_univ j) hj
    set j₀ : Fin K := (Finset.univ.filter fun j : Fin K => A j ≠ B j).min' hdiff_ne
    have hj₀_ne : A j₀ ≠ B j₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
    have hlt_eq : ∀ j : Fin K, j < j₀ → A j = B j := fun j hj => by
      by_contra hneq
      have hle : j₀ ≤ j := Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩)
      exact not_lt.mpr hle hj
    -- Helper: WLOG `A j₀ < B j₀` yields contradiction `2 ∣ 3^(K - 1 - j₀)`.
    have hcontra : ∀ X Y : Fin K → ℕ, StrictMono X → StrictMono Y →
        (∀ j, X j < S) → (∀ j, j < j₀ → X j = Y j) → X j₀ < Y j₀ →
        monotoneCarryQ K X ≡ monotoneCarryQ K Y [MOD 2 ^ M] → False := by
      intro X Y hXm hYm hXb hXYlt hXY0 hmodXY
      set a : ℕ := X j₀
      have ha1 : a + 1 ≤ M := by have := hXb j₀; omega
      have hmod_a1 : monotoneCarryQ K X ≡ monotoneCarryQ K Y [MOD 2 ^ (a + 1)] :=
        Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 ha1) hmodXY
      have hZ : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ ((monotoneCarryQ K X : ℤ) - (monotoneCarryQ K Y : ℤ)) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_a1.symm)
      have hdiff_sum : (monotoneCarryQ K X : ℤ) - (monotoneCarryQ K Y : ℤ) =
          ((3 ^ (K - 1 - j₀.val) * 2 ^ a : ℕ) : ℤ) - ((3 ^ (K - 1 - j₀.val) * 2 ^ Y j₀ : ℕ) : ℤ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin K => j₀ < j),
            (((3 ^ (K - 1 - j.val) * 2 ^ X j : ℕ) : ℤ) - ((3 ^ (K - 1 - j.val) * 2 ^ Y j : ℕ) : ℤ)) := by
        unfold monotoneCarryQ
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        congr 1
        refine (Finset.sum_subset ?_ ?_).symm
        · intro j hj
          have hgt : j₀ < j := (Finset.mem_filter.mp hj).2
          exact Finset.mem_erase.mpr ⟨ne_of_gt hgt, Finset.mem_univ j⟩
        · intro j hj hnot
          have hne_j : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hnotgt : ¬ (j₀ < j) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hltj : j < j₀ := lt_of_le_of_ne (not_lt.mp hnotgt) hne_j
          rw [hXYlt j hltj, sub_self]
      have hdvd_tail : ((2 ^ (a + 1) : ℕ) : ℤ) ∣
          ∑ j ∈ Finset.univ.filter (fun j : Fin K => j₀ < j),
            (((3 ^ (K - 1 - j.val) * 2 ^ X j : ℕ) : ℤ) - ((3 ^ (K - 1 - j.val) * 2 ^ Y j : ℕ) : ℤ)) := by
        refine Finset.dvd_sum fun j hj => ?_
        have hgt : j₀ < j := (Finset.mem_filter.mp hj).2
        have hXa : a + 1 ≤ X j := hXm hgt
        have hYa : a + 1 ≤ Y j := by have := hYm hgt; omega
        refine dvd_sub ?_ ?_
        · exact_mod_cast dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hXa) (3 ^ (K - 1 - j.val))
        · exact_mod_cast dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hYa) (3 ^ (K - 1 - j.val))
      have hdvd_Y0 : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ ((3 ^ (K - 1 - j₀.val) * 2 ^ Y j₀ : ℕ) : ℤ) := by
        exact_mod_cast dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : a + 1 ≤ Y j₀)) _
      rw [hdiff_sum] at hZ
      have hdvd_head : ((2 ^ (a + 1) : ℕ) : ℤ) ∣
          ((3 ^ (K - 1 - j₀.val) * 2 ^ a : ℕ) : ℤ) - ((3 ^ (K - 1 - j₀.val) * 2 ^ Y j₀ : ℕ) : ℤ) :=
        (dvd_add_left hdvd_tail).mp hZ
      have hdvd_X0 : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ ((3 ^ (K - 1 - j₀.val) * 2 ^ a : ℕ) : ℤ) :=
        (dvd_sub_left hdvd_Y0).mp hdvd_head
      have hdvd_nat : 2 ^ (a + 1) ∣ 3 ^ (K - 1 - j₀.val) * 2 ^ a := Int.ofNat_dvd.mp hdvd_X0
      rw [pow_succ', mul_comm (3 ^ (K - 1 - j₀.val))] at hdvd_nat
      have h2dvd3 : 2 ∣ 3 ^ (K - 1 - j₀.val) :=
        (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < 2) a)).mp (by
          simpa [mul_comm] using hdvd_nat)
      have hodd : 3 ^ (K - 1 - j₀.val) % 2 = 1 :=
        Nat.odd_iff.mp ((by decide : Odd 3).pow)
      omega
    rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
    · exact hcontra A B hAm hBm hAb hlt_eq hlt hmod
    · exact hcontra B A hBm hAm hBb (fun j hj => (hlt_eq j hj).symm) hgt hmod.symm
  refine ⟨hinj, card_thinWordFinset K S hK hKS, ?_⟩
  intro A hA B hB hmod
  obtain ⟨hAm, _⟩ := (Finset.mem_filter.mp hA).2
  obtain ⟨hBm, _⟩ := (Finset.mem_filter.mp hB).2
  have hveq : thinWordVal A = thinWordVal B :=
    hinj (thinWordVal A) (thinWordVal B) (fun i j h => hAm h) (fun i j h => hBm h)
      (fun j => (A j).isLt) (fun j => (B j).isLt) hmod
  ext j
  exact congrFun hveq j

/-- **Theorem 11 (`theorem_thin_climb_posthorizon_bit_bijection`):**
    Exact post-horizon bit bijection (`Wave 263D` Theorem 1.1(2), `(1.2)`):
    for EVERY `K ≥ 1`, `S ≥ K`, `R ≥ 1`, EVERY odd `c`, and EVERY `A ∈ thinWordFinset K S`:
    1. `x_0(A; c)` is odd and `2^S ∣ (3^K * x_0(A; c) + c * Q(A))`,
    2. `x_K(A; c)` is odd and `b_R(A; c) < 2^(R - 1)`,
    3. `(x_K(A; c) : ZMod (2^R)) = (3 : ZMod (2^R)) ^ K * (1 - 2 * (b_R(A; c) : ZMod (2^R)))`, and
    4. `b ↦ (3^K : ZMod (2^R)) * (1 - 2 * b)` is a bijection from `Fin (2^(R - 1))` onto
       the odd residue classes `{y : ZMod (2^R) | y.val % 2 = 1}`. -/
theorem theorem_thin_climb_posthorizon_bit_bijection (K S R c : ℕ)
    (hK : 1 ≤ K) (hKS : K ≤ S) (hR : 1 ≤ R) (hc : c % 2 = 1)
    (A : Fin K → Fin S) (hA : A ∈ thinWordFinset K S) :
    thinSeedX0 K S R c A % 2 = 1 ∧
    2 ^ S ∣ (3 ^ K * thinSeedX0 K S R c A + c * thinWordQ A) ∧
    thinPostXK K S R c A % 2 = 1 ∧
    thinPostBit K S R c A < 2 ^ (R - 1) ∧
    ((thinPostXK K S R c A : ℕ) : ZMod (2 ^ R)) =
      (3 : ZMod (2 ^ R)) ^ K * (1 - 2 * ((thinPostBit K S R c A : ℕ) : ZMod (2 ^ R))) ∧
    Set.BijOn (fun b : Fin (2 ^ (R - 1)) =>
        (3 : ZMod (2 ^ R)) ^ K * (1 - 2 * ((b.val : ℕ) : ZMod (2 ^ R))))
      Set.univ {y : ZMod (2 ^ R) | y.val % 2 = 1} := by
  set M : ℕ := S + R
  set N : ℕ := thinLiftN K S R c A
  set x0 : ℕ := thinSeedX0 K S R c A
  set bR : ℕ := thinPostBit K S R c A
  set Q : ℕ := thinWordQ A
  have h2SR_pos : 0 < 2 ^ M := pow_pos (by omega) M
  have h2S_pos : 0 < 2 ^ S := pow_pos (by omega) S
  have h2S1_pos : 0 < 2 ^ (S + 1) := pow_pos (by omega) (S + 1)
  have h2R_pos : 0 < 2 ^ R := pow_pos (by omega) R
  -- Step 1: Fundamental congruence `3^K * N + c * Q ≡ 3^K * 2^S [MOD 2^(S+R)]`.
  have hcop3M : Nat.Coprime (3 ^ K) (2 ^ M) := (by decide : Nat.Coprime 3 2).pow K M
  have hunit3M : IsUnit ((3 : ZMod (2 ^ M)) ^ K) := by
    have : ((3 : ZMod (2 ^ M)) ^ K) = ((3 ^ K : ℕ) : ZMod (2 ^ M)) := by push_cast; rfl
    rw [this]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop3M
  have h3inv : (3 : ZMod (2 ^ M)) ^ K * (invThreePowMod2 K M : ZMod (2 ^ M)) = 1 := by
    unfold invThreePowMod2
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit3M
  have hN_cast : (N : ZMod (2 ^ M)) =
      ((2 ^ S : ℕ) : ZMod (2 ^ M)) -
        (c : ZMod (2 ^ M)) * (invThreePowMod2 K M : ZMod (2 ^ M)) * (Q : ZMod (2 ^ M)) := by
    dsimp [N, thinLiftN, Q]
    exact ZMod.natCast_zmod_val _
  have hcongM_ZMod :
      ((3 ^ K * N + c * Q : ℕ) : ZMod (2 ^ M)) = ((3 ^ K * 2 ^ S : ℕ) : ZMod (2 ^ M)) := by
    push_cast at hN_cast ⊢
    rw [hN_cast]
    calc (3 : ZMod (2 ^ M)) ^ K *
          ((2 : ZMod (2 ^ M)) ^ S -
            (c : ZMod (2 ^ M)) * (invThreePowMod2 K M : ZMod (2 ^ M)) * (Q : ZMod (2 ^ M))) +
          (c : ZMod (2 ^ M)) * (Q : ZMod (2 ^ M))
        = (3 : ZMod (2 ^ M)) ^ K * (2 : ZMod (2 ^ M)) ^ S -
            ((3 : ZMod (2 ^ M)) ^ K * (invThreePowMod2 K M : ZMod (2 ^ M))) *
              ((c : ZMod (2 ^ M)) * (Q : ZMod (2 ^ M))) +
            (c : ZMod (2 ^ M)) * (Q : ZMod (2 ^ M)) := by ring
      _ = (3 : ZMod (2 ^ M)) ^ K * (2 : ZMod (2 ^ M)) ^ S := by rw [h3inv]; ring
  have hcongM : 3 ^ K * N + c * Q ≡ 3 ^ K * 2 ^ S [MOD 2 ^ M] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcongM_ZMod
  have hN_decomp : N = x0 + 2 ^ (S + 1) * bR := by
    dsimp [x0, bR, thinSeedX0, thinPostBit]
    have := Nat.mod_add_div N (2 ^ (S + 1))
    linarith
  have hN_lt : N < 2 ^ M := ZMod.val_lt _
  have hbR_lt : bR < 2 ^ (R - 1) := by
    dsimp [bR, thinPostBit]
    rw [Nat.div_lt_iff_lt_mul h2S1_pos, ← pow_add, show R - 1 + (S + 1) = M by omega]
    exact hN_lt
  -- Step 2: Reduce modulo `2^(S+1)` to get divisibility by `2^S` and oddness of `x_K`.
  have hcongS1 : 3 ^ K * x0 + c * Q ≡ 3 ^ K * 2 ^ S [MOD 2 ^ (S + 1)] := by
    have h1 : 3 ^ K * N + c * Q ≡ 3 ^ K * 2 ^ S [MOD 2 ^ (S + 1)] :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : S + 1 ≤ M)) hcongM
    rw [hN_decomp] at h1
    have hmul_zero : 3 ^ K * (2 ^ (S + 1) * bR) ≡ 0 [MOD 2 ^ (S + 1)] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨3 ^ K * bR, by ring⟩
    have h2 : 3 ^ K * x0 + c * Q + 3 ^ K * (2 ^ (S + 1) * bR) ≡ 3 ^ K * x0 + c * Q + 0 [MOD 2 ^ (S + 1)] :=
      Nat.ModEq.add_left _ hmul_zero
    have hrearr : 3 ^ K * (x0 + 2 ^ (S + 1) * bR) + c * Q =
        3 ^ K * x0 + c * Q + 3 ^ K * (2 ^ (S + 1) * bR) := by ring
    rw [hrearr] at h1
    rw [add_zero] at h2
    exact h2.symm.trans h1
  have hdvdS : 2 ^ S ∣ (3 ^ K * x0 + c * Q) := by
    have hS : 3 ^ K * x0 + c * Q ≡ 3 ^ K * 2 ^ S [MOD 2 ^ S] :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ S)) hcongS1
    rw [Nat.ModEq, Nat.mul_mod_left] at hS
    exact Nat.dvd_of_mod_eq_zero hS
  have hxK_mul : 2 ^ S * thinPostXK K S R c A = 3 ^ K * x0 + c * Q :=
    Nat.mul_div_cancel' hdvdS
  have hxK_odd : thinPostXK K S R c A % 2 = 1 := by
    have h1 : 2 ^ S * thinPostXK K S R c A ≡ 2 ^ S * 3 ^ K [MOD 2 ^ S * 2] := by
      rw [hxK_mul, mul_comm (2 ^ S) (3 ^ K), ← pow_succ]
      exact hcongS1
    rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
    have h2 : thinPostXK K S R c A % 2 = 3 ^ K % 2 :=
      Nat.eq_of_mul_eq_mul_left h2S_pos h1
    rw [h2]
    exact Nat.odd_iff.mp ((by decide : Odd 3).pow)
  -- Step 3: Oddness of `Q` and hence `x_0`.
  have hQ_odd : Q % 2 = 1 := by
    obtain ⟨hAm, hA0⟩ := (Finset.mem_filter.mp hA).2
    dsimp [Q, thinWordQ, monotoneCarryQ, thinWordVal]
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
    rw [Fin.sum_univ_succ]
    have h0 : (A 0).val = 0 := hA0 (by omega)
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, h0, pow_zero, mul_one]
    have heven : 2 ∣ ∑ i : Fin m, 3 ^ (m - (i.val + 1)) * 2 ^ (A i.succ).val := by
      refine Finset.dvd_sum fun i _ => ?_
      have hpos : 0 < (A i.succ).val := by
        have hlt : A 0 < A i.succ := hAm (Fin.succ_pos i)
        have hltv : (A 0).val < (A i.succ).val := hlt
        omega
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    obtain ⟨q, hq⟩ := heven
    simp only [Fin.val_succ]
    rw [hq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
    exact Nat.odd_iff.mp ((by decide : Odd 3).pow)
  have hx0_odd : x0 % 2 = 1 := by
    have h2dvd : 2 ∣ 3 ^ K * x0 + c * Q := dvd_trans (dvd_pow_self 2 (by omega : S ≠ 0)) hdvdS
    have h3odd : 3 ^ K % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
    have hmod2 : (3 ^ K * x0 + c * Q) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    rw [Nat.add_mod, Nat.mul_mod (3 ^ K) x0, Nat.mul_mod c Q, h3odd, hc, hQ_odd] at hmod2
    omega
  -- Step 4: Exact post-horizon congruence `x_K ≡ 3^K * (1 - 2 * b_R) (mod 2^R)`.
  have hcongR : ((thinPostXK K S R c A : ℕ) : ZMod (2 ^ R)) =
      (3 : ZMod (2 ^ R)) ^ K * (1 - 2 * ((bR : ℕ) : ZMod (2 ^ R))) := by
    have hM2 : 2 ^ S * (thinPostXK K S R c A + 2 * 3 ^ K * bR) ≡ 2 ^ S * 3 ^ K [MOD 2 ^ S * 2 ^ R] := by
      rw [← pow_add, show S + R = M by rfl]
      have hrearr : 2 ^ S * (thinPostXK K S R c A + 2 * 3 ^ K * bR) = 3 ^ K * N + c * Q := by
        rw [mul_add, hxK_mul, hN_decomp, pow_succ]; ring
      rw [hrearr, mul_comm (2 ^ S) (3 ^ K)]
      exact hcongM
    rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hM2
    have hmodR : thinPostXK K S R c A + 2 * 3 ^ K * bR ≡ 3 ^ K [MOD 2 ^ R] :=
      Nat.eq_of_mul_eq_mul_left h2S_pos hM2
    have hZMod := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodR
    push_cast at hZMod
    linear_combination hZMod
  -- Step 5: Exact bijection `b ↦ 3^K * (1 - 2 b)` onto `{y : ZMod (2^R) | y.val % 2 = 1}`.
  have hbij : Set.BijOn (fun b : Fin (2 ^ (R - 1)) =>
        (3 : ZMod (2 ^ R)) ^ K * (1 - 2 * ((b.val : ℕ) : ZMod (2 ^ R))))
      Set.univ {y : ZMod (2 ^ R) | y.val % 2 = 1} := by
    have hcop3R : Nat.Coprime (3 ^ K) (2 ^ R) := (by decide : Nat.Coprime 3 2).pow K R
    have hunit3R : IsUnit ((3 : ZMod (2 ^ R)) ^ K) := by
      have : ((3 : ZMod (2 ^ R)) ^ K) = ((3 ^ K : ℕ) : ZMod (2 ^ R)) := by push_cast; rfl
      rw [this]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop3R
    have hval_mod2 : ∀ z : ZMod (2 ^ R), z.val % 2 = 1 ↔ IsUnit z := fun z => by
      have hcast : ((z.val : ℕ) : ZMod (2 ^ R)) = z := ZMod.natCast_zmod_val z
      conv_rhs => rw [← hcast]
      rw [ZMod.isUnit_iff_coprime]
      have hcop : Nat.Coprime z.val (2 ^ R) ↔ Nat.Coprime z.val 2 :=
        Nat.coprime_pow_right_iff (by omega : 0 < R) z.val 2
      rw [hcop, Nat.coprime_two_right, Nat.odd_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro b _
      rw [Set.mem_ofPred_eq, hval_mod2]
      refine hunit3R.mul ?_
      rw [← hval_mod2]
      -- `1 - 2 b` is odd modulo `2^R` (`R ≥ 1`).
      have h2b_even : ((1 - 2 * ((b.val : ℕ) : ZMod (2 ^ R))).val) % 2 = 1 := by
        have hcast : ((1 + 2 * (2 ^ (R - 1) - b.val) : ℕ) : ZMod (2 ^ R)) =
            1 - 2 * ((b.val : ℕ) : ZMod (2 ^ R)) := by
          have hb_le : b.val ≤ 2 ^ (R - 1) := le_of_lt b.isLt
          have hpow : 2 * 2 ^ (R - 1) = 2 ^ R := by rw [← pow_succ', Nat.sub_add_cancel hR]
          have h2z : ((2 * 2 ^ (R - 1) : ℕ) : ZMod (2 ^ R)) = 0 := by
            rw [hpow, ZMod.natCast_self]
          have hsub : ((2 * (2 ^ (R - 1) - b.val) : ℕ) : ZMod (2 ^ R)) =
              ((2 * 2 ^ (R - 1) : ℕ) : ZMod (2 ^ R)) - ((2 * b.val : ℕ) : ZMod (2 ^ R)) := by
            rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left 2 hb_le)]
          push_cast [Nat.cast_add]
          rw [show (2 : ZMod (2 ^ R)) * (((2 ^ (R - 1) - b.val : ℕ) : ZMod (2 ^ R))) =
              ((2 * (2 ^ (R - 1) - b.val) : ℕ) : ZMod (2 ^ R)) by push_cast; rfl,
              hsub, h2z]
          push_cast; ring
        rw [← hcast, ZMod.val_natCast]
        have hdvd2 : 2 ∣ 2 ^ R := dvd_pow_self 2 (by omega)
        rw [Nat.mod_mod_of_dvd _ hdvd2]
        omega
      exact h2b_even
    · intro b₁ _ b₂ _ heq
      have hcancel := hunit3R.mul_left_cancel heq
      have h2eq : (2 : ZMod (2 ^ R)) * ((b₁.val : ℕ) : ZMod (2 ^ R)) =
          (2 : ZMod (2 ^ R)) * ((b₂.val : ℕ) : ZMod (2 ^ R)) := by linear_combination -hcancel
      have hmod : 2 * b₁.val ≡ 2 * b₂.val [MOD 2 ^ R] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact h2eq)
      rw [Nat.ModEq, show 2 ^ R = 2 * 2 ^ (R - 1) by rw [← pow_succ', Nat.sub_add_cancel hR],
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
      have hmod' : b₁.val % 2 ^ (R - 1) = b₂.val % 2 ^ (R - 1) :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmod
      rw [Nat.mod_eq_of_lt b₁.isLt, Nat.mod_eq_of_lt b₂.isLt] at hmod'
      exact Fin.ext hmod'
    · intro y hy
      rw [Set.mem_ofPred_eq, hval_mod2] at hy
      set z : ZMod (2 ^ R) := ((3 : ZMod (2 ^ R)) ^ K)⁻¹ * y
      have hinv3_unit : IsUnit (((3 : ZMod (2 ^ R)) ^ K)⁻¹) :=
        ⟨⟨((3 : ZMod (2 ^ R)) ^ K)⁻¹, (3 : ZMod (2 ^ R)) ^ K,
          by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit3R,
          ZMod.mul_inv_of_unit _ hunit3R⟩, rfl⟩
      have hz_unit : IsUnit z := hinv3_unit.mul hy
      have hz_odd : z.val % 2 = 1 := (hval_mod2 z).mpr hz_unit
      -- Write `1 - z = 2 * b` in `ZMod (2^R)` using `(1 - z).val` even!
      have h1mz_even : (1 - z).val % 2 = 0 := by
        have h2R_gt1 : 1 < 2 ^ R := by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hR
        have : Fact (1 < 2 ^ R) := ⟨h2R_gt1⟩
        have h1 : (z + (1 - z)).val = 1 := by
          rw [add_sub_cancel]; exact ZMod.val_one (2 ^ R)
        have hdvd2 : 2 ∣ 2 ^ R := dvd_pow_self 2 (by omega)
        have hsum_mod : (z.val + (1 - z).val) % 2 = 1 % 2 := by
          rw [← h1, ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd2]
        omega
      set bval : ℕ := (1 - z).val / 2
      have hbval_lt : bval < 2 ^ (R - 1) := by
        dsimp [bval]
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2), ← pow_succ, Nat.sub_add_cancel hR]
        exact ZMod.val_lt _
      refine ⟨⟨bval, hbval_lt⟩, Set.mem_univ _, ?_⟩
      have h2b : (2 : ZMod (2 ^ R)) * ((bval : ℕ) : ZMod (2 ^ R)) = 1 - z := by
        have hnat : 2 * bval = (1 - z).val := by dsimp [bval]; omega
        calc (2 : ZMod (2 ^ R)) * ((bval : ℕ) : ZMod (2 ^ R))
            = ((2 * bval : ℕ) : ZMod (2 ^ R)) := by push_cast; rfl
          _ = (((1 - z).val : ℕ) : ZMod (2 ^ R)) := by rw [hnat]
          _ = 1 - z := ZMod.natCast_zmod_val _
      dsimp only
      rw [h2b, sub_sub_cancel]
      dsimp [z]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit3R, one_mul]
  exact ⟨hx0_odd, hdvdS, hxK_odd, hbR_lt, hcongR, hbij⟩

/-- Full-range Parseval identity on `thinWordFinset K S` for any `N ≥ S`. -/
private lemma thin_climb_full_parseval (K S N : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S) (hSN : S ≤ N) :
    ((2 : ℝ) ^ N)⁻¹ * ∑ ξ ∈ Finset.range (2 ^ N), ‖thinCharSum K S N (ξ : ℤ)‖ ^ 2 =
      ((thinWordFinset K S).card : ℝ)⁻¹ := by
  have hcard_pos : 0 < (thinWordFinset K S).card := by
    rw [card_thinWordFinset K S hK hKS]
    exact Nat.choose_pos (by omega)
  have hcard_neC : ((thinWordFinset K S).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have h2N_neC : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  suffices hC :
      ((((2 : ℝ) ^ N)⁻¹ * ∑ ξ ∈ Finset.range (2 ^ N), ‖thinCharSum K S N (ξ : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      ((((thinWordFinset K S).card : ℝ)⁻¹ : ℝ) : ℂ) by
    exact Complex.ofReal_injective hC
  have hinj := (theorem_thin_climb_2adic_injectivity K S N hK hKS hSN).2.2
  have hexp : ∀ ξ : ℕ,
      (((‖thinCharSum K S N (ξ : ℤ)‖ ^ 2 : ℝ)) : ℂ) =
      (((thinWordFinset K S).card : ℂ) ^ 2)⁻¹ *
        ∑ A ∈ thinWordFinset K S, ∑ B ∈ thinWordFinset K S,
          eReal ((ξ : ℝ) * ((((thinWordQ A : ℤ) - (thinWordQ B : ℤ)) : ℝ) / ((2 ^ N : ℕ) : ℝ))) := by
    intro ξ
    unfold thinCharSum
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
    have hnormSq : (((‖∑ A ∈ thinWordFinset K S, eReal (((ξ : ℤ) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ N)‖ ^ 2 : ℝ)) : ℂ) =
        (∑ A ∈ thinWordFinset K S, eReal (((ξ : ℤ) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ N)) *
        starRingEnd ℂ (∑ B ∈ thinWordFinset K S, eReal (((ξ : ℤ) : ℝ) * (thinWordQ B : ℝ) / (2 : ℝ) ^ N)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnormSq, map_sum, Finset.sum_mul]
    refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [eReal_conj, ← eReal_add]
    congr 1; push_cast; ring
  have hcast_lhs :
      ((((2 : ℝ) ^ N)⁻¹ * ∑ ξ ∈ Finset.range (2 ^ N), ‖thinCharSum K S N (ξ : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      ((2 : ℂ) ^ N)⁻¹ * ∑ ξ ∈ Finset.range (2 ^ N), (((‖thinCharSum K S N (ξ : ℤ)‖ ^ 2 : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast_lhs]
  simp_rw [hexp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ A ∈ thinWordFinset K S, ∑ ξ ∈ Finset.range (2 ^ N), ∑ B ∈ thinWordFinset K S,
        eReal ((ξ : ℝ) * ((((thinWordQ A : ℤ) - (thinWordQ B : ℤ)) : ℝ) / ((2 ^ N : ℕ) : ℝ))) =
      ∑ A ∈ thinWordFinset K S, ∑ B ∈ thinWordFinset K S,
        ∑ ξ ∈ Finset.range (2 ^ N),
          eReal ((ξ : ℝ) * ((((thinWordQ A : ℤ) - (thinWordQ B : ℤ)) : ℝ) / ((2 ^ N : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ A ∈ thinWordFinset K S, ∀ B ∈ thinWordFinset K S,
      ∑ ξ ∈ Finset.range (2 ^ N),
        eReal ((ξ : ℝ) * ((((thinWordQ A : ℤ) - (thinWordQ B : ℤ)) : ℝ) / ((2 ^ N : ℕ) : ℝ))) =
      if A = B then ((2 : ℂ) ^ N) else 0 := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst hAB; simp [eReal_zero]
    · simp only [hAB, ↓reduceIte]
      have hndvd : ¬ (((2 ^ N : ℕ) : ℤ) ∣ ((thinWordQ A : ℤ) - (thinWordQ B : ℤ))) := by
        intro hdvd
        have hmod : thinWordQ A ≡ thinWordQ B [MOD 2 ^ N] :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd).symm
        exact hAB (hinj hA hB hmod)
      have hrew_int : ∀ ξ : ℕ,
          eReal ((ξ : ℝ) * ((((thinWordQ A : ℤ) - (thinWordQ B : ℤ)) : ℝ) / ((2 ^ N : ℕ) : ℝ))) =
          eReal ((ξ : ℝ) * (((((thinWordQ A : ℤ) - (thinWordQ B : ℤ) : ℤ) : ℝ)) / ((2 ^ N : ℕ) : ℝ))) :=
        fun _ => by push_cast; rfl
      rw [Finset.sum_congr rfl fun ξ _ => hrew_int ξ]
      exact sum_range_eReal_div_eq_zero (a := (thinWordQ A : ℤ) - (thinWordQ B : ℤ))
        (pow_pos (by omega : 0 < 2) N) hndvd (dvd_refl _)
  have hdiag :
      ∑ A ∈ thinWordFinset K S, ∑ B ∈ thinWordFinset K S,
        ∑ ξ ∈ Finset.range (2 ^ N),
          eReal ((ξ : ℝ) * ((((thinWordQ A : ℤ) - (thinWordQ B : ℤ)) : ℝ) / ((2 ^ N : ℕ) : ℝ))) =
      ((thinWordFinset K S).card : ℂ) * ((2 : ℂ) ^ N) := by
    have hstep1 :
        ∑ A ∈ thinWordFinset K S, ∑ B ∈ thinWordFinset K S,
          ∑ ξ ∈ Finset.range (2 ^ N),
            eReal ((ξ : ℝ) * ((((thinWordQ A : ℤ) - (thinWordQ B : ℤ)) : ℝ) / ((2 ^ N : ℕ) : ℝ))) =
        ∑ A ∈ thinWordFinset K S, ∑ B ∈ thinWordFinset K S,
          if A = B then ((2 : ℂ) ^ N) else 0 :=
      Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => hinner A hA B hB
    rw [hstep1]
    have hstep2 : ∀ A ∈ thinWordFinset K S,
        (∑ B ∈ thinWordFinset K S, if A = B then ((2 : ℂ) ^ N) else 0) = ((2 : ℂ) ^ N) := by
      intro A hA
      rw [Finset.sum_eq_single A]
      · simp
      · intro B _ hBA; simp [hBA.symm]
      · intro hnot; exact absurd hA hnot
    rw [Finset.sum_congr rfl hstep2, Finset.sum_const, nsmul_eq_mul]
  rw [hdiag]
  push_cast
  field_simp [h2N_neC, hcard_neC]

/-- **Theorem 12 (`theorem_thin_climb_odd_parseval_exact`):**
    Exact Odd-Frequency Parseval Identity (`Wave 263D` Theorem 1.2(1), `(1.3)`):
    for EVERY `K ≥ 1`, `S ≥ K`, and `M ≥ S + 1`,
    `2^{-(M - 1)} · ∑_{ξ odd < 2^M} ‖Ŵ_{K, S}(ξ; 2^M)‖² = (C(S - 1, K - 1))⁻¹`. -/
theorem theorem_thin_climb_odd_parseval_exact (K S M : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S)
    (hM : S + 1 ≤ M) :
    ((2 : ℝ) ^ (M - 1))⁻¹ *
      ∑ ξ ∈ (Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 1),
        ‖thinCharSum K S M (ξ : ℤ)‖ ^ 2 =
    ((Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ := by
  have hfullM := thin_climb_full_parseval K S M hK hKS (by omega)
  have hfullM1 := thin_climb_full_parseval K S (M - 1) hK hKS (by omega)
  have hpart : Finset.range (2 ^ M) =
      (Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 0) ∪
      (Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 1) := by
    ext ξ; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; rcases Nat.mod_two_eq_zero_or_one ξ with h0 | h1 <;> [exact Or.inl ⟨h, h0⟩; exact Or.inr ⟨h, h1⟩]
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint
      ((Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 0))
      ((Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 1)) := by
    rw [Finset.disjoint_filter]; intro ξ _ h0 h1; omega
  have heven : ∑ ξ ∈ (Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 0),
        ‖thinCharSum K S M (ξ : ℤ)‖ ^ 2 =
      ∑ η ∈ Finset.range (2 ^ (M - 1)), ‖thinCharSum K S (M - 1) (η : ℤ)‖ ^ 2 := by
    refine Finset.sum_bij (fun ξ _ => ξ / 2) ?_ ?_ ?_ ?_
    · intro ξ hξ
      obtain ⟨hlt, _⟩ := Finset.mem_filter.mp hξ
      rw [Finset.mem_range] at hlt ⊢
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2), ← pow_succ, Nat.sub_add_cancel (by omega)]
      exact hlt
    · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
      have h1 := (Finset.mem_filter.mp hξ₁).2
      have h2 := (Finset.mem_filter.mp hξ₂).2
      omega
    · intro η hη
      rw [Finset.mem_range] at hη
      refine ⟨2 * η, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩
      rw [show 2 ^ M = 2 * 2 ^ (M - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      omega
    · intro ξ hξ
      have h0 : ξ % 2 = 0 := (Finset.mem_filter.mp hξ).2
      have hξ_eq : (ξ : ℝ) = 2 * ((ξ / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ξ = 2 * (ξ / 2))
      have hpow : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
      unfold thinCharSum
      refine congrArg (((thinWordFinset K S).card : ℂ)⁻¹ * ·) ?_
      refine Finset.sum_congr rfl fun A _ => congrArg eReal ?_
      rw [Int.cast_natCast, Int.cast_natCast, hξ_eq, hpow]
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      field_simp [h2ne]
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
  have h2M1_pos : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := pow_pos (by norm_num) (M - 1)
  have hpow : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsumM : ∑ ξ ∈ Finset.range (2 ^ M), ‖thinCharSum K S M (ξ : ℤ)‖ ^ 2 =
      (2 : ℝ) ^ M * ((thinWordFinset K S).card : ℝ)⁻¹ := by
    have := congrArg ((2 : ℝ) ^ M * ·) hfullM
    rw [mul_inv_cancel_left₀ h2M_pos.ne'] at this
    exact this
  have hsumM1 : ∑ η ∈ Finset.range (2 ^ (M - 1)), ‖thinCharSum K S (M - 1) (η : ℤ)‖ ^ 2 =
      (2 : ℝ) ^ (M - 1) * ((thinWordFinset K S).card : ℝ)⁻¹ := by
    have := congrArg ((2 : ℝ) ^ (M - 1) * ·) hfullM1
    rw [mul_inv_cancel_left₀ h2M1_pos.ne'] at this
    exact this
  have hsplit : ∑ ξ ∈ Finset.range (2 ^ M), ‖thinCharSum K S M (ξ : ℤ)‖ ^ 2 =
      (∑ ξ ∈ (Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 0), ‖thinCharSum K S M (ξ : ℤ)‖ ^ 2) +
      (∑ ξ ∈ (Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 1), ‖thinCharSum K S M (ξ : ℤ)‖ ^ 2) := by
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  have hodd_sum : ∑ ξ ∈ (Finset.range (2 ^ M)).filter (fun ξ => ξ % 2 = 1),
      ‖thinCharSum K S M (ξ : ℤ)‖ ^ 2 = (2 : ℝ) ^ (M - 1) * ((thinWordFinset K S).card : ℝ)⁻¹ := by
    rw [hpow] at hsumM
    linarith [hsplit, heven, hsumM, hsumM1]
  rw [hodd_sum, inv_mul_cancel_left₀ h2M1_pos.ne', card_thinWordFinset K S hK hKS]

private lemma harmonic_sum_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico 1 (N + 1), ((k : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIco : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
      rw [hIco, Finset.sum_insert hnot]
      have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      linarith [ih hm1]

private lemma thinCharSum_periodic (K S M : ℕ) (ξ₁ ξ₂ : ℤ)
    (hmod : ((2 ^ M : ℕ) : ℤ) ∣ (ξ₁ - ξ₂)) :
    thinCharSum K S M ξ₁ = thinCharSum K S M ξ₂ := by
  obtain ⟨q, hq⟩ := hmod
  unfold thinCharSum
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  have harg : (ξ₁ : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ M =
      (ξ₂ : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ M + ((q * (thinWordQ A : ℤ) : ℤ) : ℝ) := by
    have hqR : (ξ₁ : ℝ) = (ξ₂ : ℝ) + (q : ℝ) * (2 : ℝ) ^ M := by
      have : ξ₁ = ξ₂ + ((2 ^ M : ℕ) : ℤ) * q := by linarith
      have hR : (ξ₁ : ℝ) = (ξ₂ : ℝ) + ((2 ^ M : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hqR]; push_cast
    have h2ne : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
    field_simp [h2ne]
  rw [harg, eReal_add_int]

private lemma card_odd_range_two_pow (M : ℕ) (hM : 1 ≤ M) :
    ((Finset.range (2 ^ M)).filter (fun c => c % 2 = 1)).card = 2 ^ (M - 1) := by
  have hbij : ((Finset.range (2 ^ M)).filter (fun c => c % 2 = 1)).card =
      (Finset.range (2 ^ (M - 1))).card := by
    refine Finset.card_bij (fun c _ => c / 2) ?_ ?_ ?_
    · intro c hc
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega : 0 < 2), ← pow_succ,
          Nat.sub_add_cancel hM]
      exact hlt
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨2 * k + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩, by omega⟩
      rw [show 2 ^ M = 2 * 2 ^ (M - 1) by rw [← pow_succ', Nat.sub_add_cancel hM]]
      omega
  rw [hbij, Finset.card_range]

/-- **Theorem 13 (`theorem_thin_climb_unconditional_L2_tv_mixing`):**
    Unconditional exponential `L²` post-horizon Haar mixing bound over odd offsets
    `c ∈ (ℤ / 2^{S+R} ℤ)ˣ` on the exponentially thin slice `W_{K, S}` (`Wave 263D` Theorem 1.2(2), `(1.4)`):
    for EVERY `K ≥ 1`, `S ≥ K`, and `R ≥ 2`,
    `2^{-(S+R-1)} · ∑_{c odd < 2^{S+R}} TV_R(W_{K, S}; c) ≤ 2^{R - 2} · ((S + R) ln 2 + 1) / √(C(S - 1, K - 1))`. -/
theorem theorem_thin_climb_unconditional_L2_tv_mixing (K S R : ℕ)
    (hK : 1 ≤ K) (hKS : K ≤ S) (hR : 2 ≤ R) :
    ((2 : ℝ) ^ (S + R - 1))⁻¹ *
      ∑ c ∈ (Finset.range (2 ^ (S + R))).filter (fun c => c % 2 = 1), thinBitTV K S R c ≤
    (2 : ℝ) ^ (R - 2) * (((S + R : ℕ) : ℝ) * Real.log 2 + 1) /
      Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ) := by
  set M : ℕ := S + R
  set N : ℕ := 2 ^ M
  set H : ℕ := 2 ^ (S + 1)
  set B : ℕ := 2 ^ (R - 1)
  set cKM : ℕ := invThreePowMod2 K M
  set OddC : Finset ℕ := (Finset.range N).filter (fun c => c % 2 = 1)
  have hM : S + 2 ≤ M := by omega
  have hNHB : N = B * H := by
    dsimp [N, B, H]; rw [← pow_add, show R - 1 + (S + 1) = M by omega]
  have hN_pos : 0 < N := pow_pos (by omega) M
  have hH_pos : 0 < H := pow_pos (by omega) (S + 1)
  have hB_pos : 0 < B := pow_pos (by omega) (R - 1)
  have hW_card : (thinWordFinset K S).card = Nat.choose (S - 1) (K - 1) :=
    card_thinWordFinset K S hK hKS
  have hW_pos : 0 < (thinWordFinset K S).card := by
    rw [hW_card]; exact Nat.choose_pos (by omega)
  have hOddC_card : OddC.card = 2 ^ (M - 1) := card_odd_range_two_pow M (by omega)
  have hcKM_odd : cKM % 2 = 1 := by
    have hcop : Nat.Coprime (3 ^ K) N := (by decide : Nat.Coprime 3 2).pow K M
    have hunit : IsUnit ((3 : ZMod N) ^ K) := by
      have : ((3 : ZMod N) ^ K) = ((3 ^ K : ℕ) : ZMod N) := by push_cast; rfl
      rw [this]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have hmul : (3 : ZMod N) ^ K * (cKM : ZMod N) = 1 := by
      dsimp [cKM, invThreePowMod2]
      rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hunit
    have hmod : 3 ^ K * cKM ≡ 1 [MOD N] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hmul)
    have hmod2 : (3 ^ K * cKM) % 2 = 1 % 2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) hmod
    rw [Nat.mul_mod, Nat.odd_iff.mp ((by decide : Odd 3).pow)] at hmod2
    omega
  -- Step 1: Discrete Fourier coefficients of the block indicator `b * H ≤ n < (b + 1) * H`.
  let fHat : ℕ → ℕ → ℂ := fun b ℓ =>
    ((N : ℂ)⁻¹) * ∑ j ∈ Finset.range H,
      eReal (-((ℓ : ℝ) * ((b * H + j : ℕ) : ℝ) / (N : ℝ)))
  -- Exact Fourier inversion on `n < N`:
  have hinv : ∀ (b : ℕ), b < B → ∀ (n : ℕ), n < N →
      (((if n / H = b then (1 : ℝ) else 0) - ((B : ℝ))⁻¹ : ℝ) : ℂ) =
      ∑ ℓ ∈ Finset.Ico 1 N, fHat b ℓ * eReal ((ℓ : ℝ) * (n : ℝ) / (N : ℝ)) := by
    intro b hb n hn
    have hsum_all : ∑ ℓ ∈ Finset.range N, fHat b ℓ * eReal ((ℓ : ℝ) * (n : ℝ) / (N : ℝ)) =
        if n / H = b then (1 : ℂ) else 0 := by
      have hrew : ∑ ℓ ∈ Finset.range N, fHat b ℓ * eReal ((ℓ : ℝ) * (n : ℝ) / (N : ℝ)) =
          ((N : ℂ)⁻¹) * ∑ j ∈ Finset.range H, ∑ ℓ ∈ Finset.range N,
            eReal ((ℓ : ℝ) * ((((n : ℤ) - ((b * H + j : ℕ) : ℤ)) : ℝ) / (N : ℝ))) := by
        dsimp [fHat]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
        rw [← eReal_add]; congr 1; push_cast; ring
      rw [hrew]
      have hinner : ∀ j ∈ Finset.range H,
          ∑ ℓ ∈ Finset.range N,
            eReal ((ℓ : ℝ) * ((((n : ℤ) - ((b * H + j : ℕ) : ℤ)) : ℝ) / (N : ℝ))) =
          if n = b * H + j then (N : ℂ) else 0 := by
        intro j hj
        have hjlt : j < H := Finset.mem_range.mp hj
        have hlt2 : b * H + j < N := by
          rw [hNHB]; nlinarith
        by_cases heq : n = b * H + j
        · subst heq; simp [eReal_zero]
        · simp only [heq, ↓reduceIte]
          have hndvd : ¬ ((N : ℤ) ∣ ((n : ℤ) - ((b * H + j : ℕ) : ℤ))) := by
            intro ⟨q, hq⟩
            have hltZ : |((n : ℤ) - ((b * H + j : ℕ) : ℤ))| < (N : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            have hq0 : q = 0 := by
              by_contra hqne
              have : (N : ℤ) ≤ |(N : ℤ) * q| := by
                rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (N : ℤ))]
                have : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
                nlinarith
              rw [← hq] at this; omega
            rw [hq0, mul_zero] at hq
            omega
          have hrew_int : ∀ ℓ : ℕ,
              eReal ((ℓ : ℝ) * ((((n : ℤ) - ((b * H + j : ℕ) : ℤ)) : ℝ) / (N : ℝ))) =
              eReal ((ℓ : ℝ) * (((((n : ℤ) - ((b * H + j : ℕ) : ℤ) : ℤ) : ℝ)) / (N : ℝ))) :=
            fun _ => by push_cast; rfl
          rw [Finset.sum_congr rfl fun ℓ _ => hrew_int ℓ]
          exact sum_range_eReal_div_eq_zero (a := (n : ℤ) - ((b * H + j : ℕ) : ℤ))
            hN_pos hndvd (dvd_refl N)
      have hsum_inner :
          ∑ j ∈ Finset.range H, ∑ ℓ ∈ Finset.range N,
            eReal ((ℓ : ℝ) * ((((n : ℤ) - ((b * H + j : ℕ) : ℤ)) : ℝ) / (N : ℝ))) =
          ∑ j ∈ Finset.range H, if n = b * H + j then (N : ℂ) else 0 :=
        Finset.sum_congr rfl hinner
      rw [hsum_inner]
      by_cases hdiv : n / H = b
      · simp only [hdiv, ↓reduceIte]
        set j₀ : ℕ := n % H
        have hj₀_mem : j₀ ∈ Finset.range H := Finset.mem_range.mpr (Nat.mod_lt n hH_pos)
        have hdecomp : n = b * H + j₀ := by
          have := Nat.div_add_mod n H
          rw [hdiv, mul_comm H b] at this; exact this.symm
        have hsingle : (∑ j ∈ Finset.range H, if n = b * H + j then (N : ℂ) else 0) = (N : ℂ) := by
          rw [Finset.sum_eq_single j₀]
          · simp only [hdecomp, ↓reduceIte]
          · intro j _ hne; simp only [show n ≠ b * H + j by omega, ↓reduceIte]
          · intro hnot; exact absurd hj₀_mem hnot
        rw [hsingle, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne')]
      · simp only [hdiv, ↓reduceIte]
        have hzero : ∑ j ∈ Finset.range H, (if n = b * H + j then (N : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < H := Finset.mem_range.mp hj
          have hne : n ≠ b * H + j := by
            intro heq; apply hdiv
            rw [heq, mul_comm b H, Nat.mul_add_div hH_pos, Nat.div_eq_of_lt hjlt, add_zero]
          simp only [hne, ↓reduceIte]
        rw [hzero, mul_zero]
    have hsplit0 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit0, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 N)] at hsum_all
    have hf0 : fHat b 0 * eReal ((0 : ℝ) * (n : ℝ) / (N : ℝ)) = ((B : ℂ))⁻¹ := by
      dsimp [fHat]
      have h0 : ∀ j : ℕ, eReal (-((0 : ℕ) * ((b * H + j : ℕ) : ℝ) / (N : ℝ))) = 1 := fun j => by
        simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, eReal_zero]
      have hsumH : ∑ j ∈ Finset.range H, eReal (-((0 : ℕ) * ((b * H + j : ℕ) : ℝ) / (N : ℝ))) = (H : ℂ) := by
        rw [Finset.sum_congr rfl fun j _ => h0 j, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have he0 : eReal ((0 : ℝ) * (n : ℝ) / (N : ℝ)) = 1 := by
        rw [zero_mul, zero_div, eReal_zero]
      rw [hsumH, he0, mul_one, hNHB, Nat.cast_mul]
      have hHne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
      have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      field_simp [hHne, hBne]
    rw [Nat.cast_zero, hf0] at hsum_all
    by_cases hdiv : n / H = b
    · simp only [hdiv, ↓reduceIte] at hsum_all ⊢
      push_cast; linear_combination -hsum_all
    · simp only [hdiv, ↓reduceIte] at hsum_all ⊢
      push_cast; linear_combination -hsum_all
  -- Step 2: Vanishing when `B ∣ ℓ` and `L¹` Fourier norm bound `∑_{ℓ=1}^{N-1} ‖fHat b ℓ‖ ≤ M ln 2 + 1`.
  have hfHat_vanish : ∀ (b ℓ : ℕ), ℓ ∈ Finset.Ico 1 N → B ∣ ℓ → fHat b ℓ = 0 := by
    intro b ℓ hℓ hdvd
    obtain ⟨q, rfl⟩ := hdvd
    have hq_pos : 0 < q := by have := (Finset.mem_Ico.mp hℓ).1; nlinarith
    have hq_lt : q < H := by have := (Finset.mem_Ico.mp hℓ).2; rw [hNHB] at this; nlinarith
    dsimp [fHat]
    have hpull : ∑ j ∈ Finset.range H, eReal (-(((B * q : ℕ) : ℝ) * ((b * H + j : ℕ) : ℝ) / (N : ℝ))) =
        eReal (-(((B * q : ℕ) : ℝ) * ((b * H : ℕ) : ℝ) / (N : ℝ))) *
          ∑ j ∈ Finset.range H, eReal ((j : ℝ) * (((-(q : ℤ) : ℤ) : ℝ) / (H : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← eReal_add]
      congr 1
      rw [hNHB]; push_cast
      have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      have hHne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
      field_simp [hBne, hHne]
      ring
    rw [hpull]
    have hndvd : ¬ ((H : ℤ) ∣ -(q : ℤ)) := by
      intro ⟨t, ht⟩
      have : (H : ℤ) ∣ (q : ℤ) := ⟨-t, by linarith⟩
      have hnat : H ∣ q := Int.ofNat_dvd.mp this
      have := Nat.le_of_dvd hq_pos hnat
      omega
    rw [sum_range_eReal_div_eq_zero hH_pos hndvd (dvd_refl H), mul_zero, mul_zero]
  have hfHat_L1 : ∀ b : ℕ, ∑ ℓ ∈ Finset.Ico 1 N, ‖fHat b ℓ‖ ≤ ((M : ℕ) : ℝ) * Real.log 2 + 1 := by
    intro b
    -- Pointwise bound: for `1 ≤ ℓ < N`, `‖fHat b ℓ‖ ≤ 1 / (N * |sin(π ℓ / N)|)`.
    have hpt_sin : ∀ ℓ ∈ Finset.Ico 1 N,
        ‖fHat b ℓ‖ ≤ (N * |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))|)⁻¹ := by
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have hℓN : ℓ < N := (Finset.mem_Ico.mp hℓ).2
      dsimp [fHat]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      set ζ : ℂ := eReal (-((ℓ : ℝ) / (N : ℝ)))
      have hpull : ∑ j ∈ Finset.range H, eReal (-((ℓ : ℝ) * ((b * H + j : ℕ) : ℝ) / (N : ℝ))) =
          eReal (-((ℓ : ℝ) * ((b * H : ℕ) : ℝ) / (N : ℝ))) * ∑ j ∈ Finset.range H, ζ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← eReal_mul_nat, ← eReal_add]
        congr 1; push_cast; ring
      rw [hpull, norm_mul, norm_eReal, one_mul]
      have hgeom : (ζ - 1) * ∑ j ∈ Finset.range H, ζ ^ j = ζ ^ H - 1 := mul_geom_sum ζ H
      have hnorm_diff : ‖ζ - 1‖ = 2 * |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))| := by
        have h1 : (1 : ℂ) = eReal 0 := eReal_zero.symm
        rw [h1, norm_eReal_sub]
        have harg : Real.pi * (-((ℓ : ℝ) / (N : ℝ)) - 0) = -(Real.pi * (ℓ : ℝ) / (N : ℝ)) := by ring
        rw [harg, Real.sin_neg, abs_neg]
      have hsin_pos : 0 < Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ)) := by
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · positivity
        · have hlt : (ℓ : ℝ) / (N : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hℓN)
          rw [mul_div_assoc]; nlinarith [Real.pi_pos]
      have hden_pos : 0 < ‖ζ - 1‖ := by
        rw [hnorm_diff, abs_of_pos hsin_pos]; positivity
      have hnum_le : ‖ζ ^ H - 1‖ ≤ 2 := by
        calc ‖ζ ^ H - 1‖ ≤ ‖ζ ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, norm_eReal, one_pow, norm_one]
          _ = 2 := by norm_num
      have hsum_le : ‖∑ j ∈ Finset.range H, ζ ^ j‖ ≤ (|Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))|)⁻¹ := by
        have hmul : ‖ζ - 1‖ * ‖∑ j ∈ Finset.range H, ζ ^ j‖ ≤ 2 := by
          rw [← norm_mul, hgeom]; exact hnum_le
        rw [hnorm_diff] at hmul
        have hsp : 0 < |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))| := abs_pos.mpr hsin_pos.ne'
        have h1 : |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))| * ‖∑ j ∈ Finset.range H, ζ ^ j‖ ≤ 1 := by
          linarith
        rw [← one_div, le_div_iff₀ hsp]
        linarith
      calc ((N : ℝ))⁻¹ * ‖∑ j ∈ Finset.range H, ζ ^ j‖
          ≤ ((N : ℝ))⁻¹ * (|Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))|)⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (N * |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))|)⁻¹ := by rw [mul_inv]
    -- Jordan's inequality: for `1 ≤ ℓ ≤ 2^(M-1)`, `‖fHat b ℓ‖ ≤ (2 * ℓ)⁻¹`.
    have hhalf_bd : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 2 ^ (M - 1) →
        ‖fHat b ℓ‖ ≤ (2 * (ℓ : ℝ))⁻¹ := by
      intro ℓ hℓ1 hℓh
      have hℓN : ℓ < N := by
        dsimp [N]
        have : 2 ^ (M - 1) < 2 ^ M := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hx_le : Real.pi * (ℓ : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
        have hpow : (N : ℝ) = 2 * (2 : ℝ) ^ (M - 1) := by
          dsimp [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]; push_cast; rfl
        have hℓR : (ℓ : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by exact_mod_cast hℓh
        rw [hpow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := pow_pos (by norm_num) (M - 1)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      have hjordan := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (ℓ : ℝ) / (N : ℝ)) hx_le
      have hsimp : 2 / Real.pi * (Real.pi * (ℓ : ℝ) / (N : ℝ)) = 2 * (ℓ : ℝ) / (N : ℝ) := by
        field_simp [Real.pi_ne_zero]
      rw [hsimp] at hjordan
      have hsin_ge : 2 * (ℓ : ℝ) ≤ (N : ℝ) * |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))| := by
        have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have hnn : 0 ≤ Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ)) := by
          linarith [show (0 : ℝ) ≤ 2 * (ℓ : ℝ) / (N : ℝ) by positivity]
        rw [abs_of_nonneg hnn]
        have := mul_le_mul_of_nonneg_left hjordan hN_posR.le
        rwa [mul_div_cancel₀ _ hN_posR.ne'] at this
      exact (hpt_sin ℓ (Finset.mem_Ico.mpr ⟨hℓ1, hℓN⟩)).trans
        (inv_anti₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ)) hsin_ge)
    -- Symmetry for `2^(M-1) < ℓ < N`: `‖fHat b ℓ‖ ≤ (2 * (N - ℓ))⁻¹`.
    have hsym_bd : ∀ ℓ : ℕ, 2 ^ (M - 1) < ℓ → ℓ < N →
        ‖fHat b ℓ‖ ≤ (2 * ((N - ℓ : ℕ) : ℝ))⁻¹ := by
      intro ℓ hℓ1 hℓN
      have hcomp_ge : 1 ≤ N - ℓ := by omega
      have hcomp_le : N - ℓ ≤ 2 ^ (M - 1) := by
        dsimp [N]
        have : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        omega
      have hsin_eq : |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))| =
          |Real.sin (Real.pi * ((N - ℓ : ℕ) : ℝ) / (N : ℝ))| := by
        have harg : Real.pi * (ℓ : ℝ) / (N : ℝ) = Real.pi - Real.pi * ((N - ℓ : ℕ) : ℝ) / (N : ℝ) := by
          rw [Nat.cast_sub hℓN.le]
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          field_simp [hNne]; ring
        rw [harg, Real.sin_pi_sub]
      have hx_le : Real.pi * ((N - ℓ : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
        have hpow : (N : ℝ) = 2 * (2 : ℝ) ^ (M - 1) := by
          dsimp [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]; push_cast; rfl
        have hℓR : ((N - ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by exact_mod_cast hcomp_le
        rw [hpow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := pow_pos (by norm_num) (M - 1)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      have hjordan := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * ((N - ℓ : ℕ) : ℝ) / (N : ℝ)) hx_le
      have hsimp : 2 / Real.pi * (Real.pi * ((N - ℓ : ℕ) : ℝ) / (N : ℝ)) =
          2 * ((N - ℓ : ℕ) : ℝ) / (N : ℝ) := by field_simp [Real.pi_ne_zero]
      rw [hsimp] at hjordan
      have hsin_ge : 2 * ((N - ℓ : ℕ) : ℝ) ≤ (N : ℝ) * |Real.sin (Real.pi * (ℓ : ℝ) / (N : ℝ))| := by
        rw [hsin_eq]
        have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have hnn : 0 ≤ Real.sin (Real.pi * ((N - ℓ : ℕ) : ℝ) / (N : ℝ)) := by
          linarith [show (0 : ℝ) ≤ 2 * ((N - ℓ : ℕ) : ℝ) / (N : ℝ) by positivity]
        rw [abs_of_nonneg hnn]
        have := mul_le_mul_of_nonneg_left hjordan hN_posR.le
        rwa [mul_div_cancel₀ _ hN_posR.ne'] at this
      exact (hpt_sin ℓ (Finset.mem_Ico.mpr ⟨by omega, hℓN⟩)).trans
        (inv_anti₀ (by positivity : (0 : ℝ) < 2 * ((N - ℓ : ℕ) : ℝ)) hsin_ge)
    -- Split `Ico 1 N` into `Ico 1 (2^(M-1))`, `{2^(M-1)}` (which vanishes since `B ∣ 2^(M-1)`!), and `Ico (2^(M-1)+1) N`.
    set half : ℕ := 2 ^ (M - 1)
    have hsplit : Finset.Ico 1 N =
        Finset.Ico 1 half ∪ {half} ∪ Finset.Ico (half + 1) N := by
      have h2half : N = 2 * half := by
        dsimp [N, half]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hhalf1 : 1 ≤ half := Nat.one_le_pow _ _ (by omega)
      ext ℓ; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Ico 1 half) {half} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hdisj2 : Disjoint (Finset.Ico 1 half ∪ {half}) (Finset.Ico (half + 1) N) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
    have hmid_zero : fHat b half = 0 := by
      refine hfHat_vanish b half ?_ ?_
      · simp only [Finset.mem_Ico]
        exact ⟨Nat.one_le_pow _ _ (by omega), Nat.pow_lt_pow_right (by omega) (by omega)⟩
      · exact Nat.pow_dvd_pow 2 (by omega : R - 1 ≤ M - 1)
    have hlow : ∑ ℓ ∈ Finset.Ico 1 half, ‖fHat b ℓ‖ ≤
        (1 / 2 : ℝ) * ∑ ℓ ∈ Finset.Ico 1 (half + 1), ((ℓ : ℝ))⁻¹ := by
      calc ∑ ℓ ∈ Finset.Ico 1 half, ‖fHat b ℓ‖
          ≤ ∑ ℓ ∈ Finset.Ico 1 half, (2 * (ℓ : ℝ))⁻¹ :=
            Finset.sum_le_sum fun ℓ hℓ => hhalf_bd ℓ (Finset.mem_Ico.mp hℓ).1 (Finset.mem_Ico.mp hℓ).2.le
        _ = (1 / 2 : ℝ) * ∑ ℓ ∈ Finset.Ico 1 half, ((ℓ : ℝ))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
        _ ≤ (1 / 2 : ℝ) * ∑ ℓ ∈ Finset.Ico 1 (half + 1), ((ℓ : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ _))
              fun _ _ _ => by positivity
    have hhigh : ∑ ℓ ∈ Finset.Ico (half + 1) N, ‖fHat b ℓ‖ ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico 1 (half + 1), ((k : ℝ))⁻¹ := by
      have hreidx : ∑ ℓ ∈ Finset.Ico (half + 1) N, (2 * ((N - ℓ : ℕ) : ℝ))⁻¹ =
          ∑ k ∈ Finset.Ico 1 half, (2 * (k : ℝ))⁻¹ := by
        have h2half : N = 2 * half := by
          dsimp [N, half]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        refine Finset.sum_bij (fun ℓ _ => N - ℓ) ?_ ?_ ?_ ?_
        · intro ℓ hℓ; simp only [Finset.mem_Ico] at hℓ ⊢; omega
        · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq; simp only [Finset.mem_Ico] at hℓ₁ hℓ₂; omega
        · intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkh : k < half := (Finset.mem_Ico.mp hk).2
          refine ⟨N - k, ?_, by omega⟩
          simp only [Finset.mem_Ico]; omega
        · intro ℓ _; rfl
      calc ∑ ℓ ∈ Finset.Ico (half + 1) N, ‖fHat b ℓ‖
          ≤ ∑ ℓ ∈ Finset.Ico (half + 1) N, (2 * ((N - ℓ : ℕ) : ℝ))⁻¹ :=
            Finset.sum_le_sum fun ℓ hℓ => hsym_bd ℓ (by have := (Finset.mem_Ico.mp hℓ).1; omega)
              (Finset.mem_Ico.mp hℓ).2
        _ = ∑ k ∈ Finset.Ico 1 half, (2 * (k : ℝ))⁻¹ := hreidx
        _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico 1 half, ((k : ℝ))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico 1 (half + 1), ((k : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ _))
              fun _ _ _ => by positivity
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
        hmid_zero, norm_zero, add_zero]
    have hharm := harmonic_sum_le_one_add_log half (Nat.one_le_pow _ _ (by omega))
    have hlog_half : Real.log (half : ℝ) ≤ ((M : ℕ) : ℝ) * Real.log 2 := by
      have h1 : Real.log (half : ℝ) = ((M - 1 : ℕ) : ℝ) * Real.log 2 := by
        dsimp [half]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [h1]
      have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      exact mul_le_mul_of_nonneg_right hle (Real.log_pos (by norm_num)).le
    linarith
  -- Step 3: For each non-vanishing frequency `ℓ ∈ Ico 1 N` (`¬ B ∣ ℓ`), average `‖Ŵ(-c cKM ℓ; 2^M)‖` over odd `c`.
  have hfreq_avg : ∀ ℓ ∈ Finset.Ico 1 N, ¬ (B ∣ ℓ) →
      ((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ ≤
        (Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ := by
    intro ℓ hℓ hndvdB
    have hℓ_pos : 0 < ℓ := (Finset.mem_Ico.mp hℓ).1
    -- Factor out the 2-adic valuation `v = ℓ.factorization 2` so `ℓ = 2^v * ℓ₀` with `ℓ₀` odd and `v ≤ R - 2`.
    set v : ℕ := ℓ.factorization 2
    have h2v_dvd : 2 ^ v ∣ ℓ := Nat.ordProj_dvd ℓ 2
    set ℓ₀ : ℕ := ℓ / 2 ^ v
    have hℓ_eq : ℓ = 2 ^ v * ℓ₀ := (Nat.mul_div_cancel' h2v_dvd).symm
    have hℓ₀_odd : ℓ₀ % 2 = 1 := by
      have hndvd2 : ¬ (2 ∣ ℓ₀) := by
        intro h2
        have h2v1 : 2 ^ (v + 1) ∣ ℓ := by
          obtain ⟨t, ht⟩ := h2
          exact ⟨t, by rw [hℓ_eq, ht, pow_succ]; ring⟩
        have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hℓ_pos.ne' |>.mp h2v1
        omega
      omega
    have hv_le : v ≤ R - 2 := by
      by_contra hgt
      have hR1 : R - 1 ≤ v := by omega
      exact hndvdB (dvd_trans (Nat.pow_dvd_pow 2 hR1) h2v_dvd)
    set M' : ℕ := M - v
    have hM'_ge : S + 1 ≤ M' := by omega
    -- Reduce `thinCharSum K S M (-c cKM ℓ) = thinCharSum K S M' (-c cKM ℓ₀)`.
    have hred : ∀ c : ℕ,
        thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ)) =
        thinCharSum K S M' (-((c * cKM * ℓ₀ : ℕ) : ℤ)) := fun c => by
      unfold thinCharSum
      congr 1
      refine Finset.sum_congr rfl fun A _ => ?_
      congr 1
      rw [hℓ_eq]
      have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ v * (2 : ℝ) ^ M' := by
        rw [← pow_add, show v + M' = M by omega]
      rw [hpow]; push_cast
      have h2v_ne : (2 : ℝ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
      field_simp [h2v_ne]
    -- Exact `L²` average over odd `c < 2^M` equals odd-frequency Parseval at `M'`!
    have hL2 : ((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ ^ 2 =
        ((Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ := by
      simp_rw [hred]
      set OddM' : Finset ℕ := (Finset.range (2 ^ M')).filter (fun ξ => ξ % 2 = 1)
      -- Map `c ∈ OddC` to `ξ(c) = (-c * cKM * ℓ₀ : ZMod (2^M')).val ∈ OddM'`; every fiber has size `2^v`!
      let φ : ℕ → ℕ := fun c =>
        ((-((c * cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))) : ZMod (2 ^ M')).val
      have hφ_mem : ∀ c ∈ OddC, φ c ∈ OddM' := by
        intro c hc
        have hc_odd : c % 2 = 1 := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        -- `-c * cKM * ℓ₀` is odd mod `2^M'` (since `M' ≥ 2` and `c, cKM, ℓ₀` are all odd).
        have hprod_odd : (c * cKM * ℓ₀) % 2 = 1 := by
          rw [Nat.mul_mod (c * cKM), Nat.mul_mod c cKM, hc_odd, hcKM_odd, hℓ₀_odd]
        have hdvd2 : 2 ∣ 2 ^ M' := dvd_pow_self 2 (by omega)
        have hsum0 : (φ c + c * cKM * ℓ₀) % 2 = 0 := by
          have hZ : (((φ c + c * cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))) = 0 := by
            rw [Nat.cast_add]; dsimp [φ]; rw [ZMod.natCast_zmod_val]; ring
          have hdvd : 2 ^ M' ∣ (φ c + c * cKM * ℓ₀) := (ZMod.natCast_eq_zero_iff _ _).mp hZ
          exact Nat.mod_eq_zero_of_dvd (dvd_trans hdvd2 hdvd)
        omega
      have hφ_eq : ∀ c ∈ OddC,
          thinCharSum K S M' (-((c * cKM * ℓ₀ : ℕ) : ℤ)) = thinCharSum K S M' (φ c : ℤ) := by
        intro c _
        refine thinCharSum_periodic K S M' _ _ ?_
        have hZ : (((-(c * cKM * ℓ₀ : ℤ) - (φ c : ℤ)) : ℤ) : ZMod (2 ^ M')) = 0 := by
          rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast]; dsimp [φ]
          rw [ZMod.natCast_zmod_val]; push_cast; ring
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
      -- Every `ξ ∈ OddM'` has exactly `2^v` preimages in `OddC`!
      have hfiber_card : ∀ ξ ∈ OddM', (OddC.filter fun c => φ c = ξ).card = 2 ^ v := by
        intro ξ hξ
        have hξ_lt : ξ < 2 ^ M' := Finset.mem_range.mp (Finset.mem_filter.mp hξ).1
        have hξ_odd : ξ % 2 = 1 := (Finset.mem_filter.mp hξ).2
        have hcop_a : Nat.Coprime (cKM * ℓ₀) (2 ^ M') := by
          have hodd_a : (cKM * ℓ₀) % 2 = 1 := by rw [Nat.mul_mod, hcKM_odd, hℓ₀_odd]
          exact (Nat.coprime_pow_right_iff (by omega : 0 < M') _ 2).mpr
            (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd_a))
        have hunit_a : IsUnit ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M')) :=
          (ZMod.isUnit_iff_coprime _ _).mpr hcop_a
        set c₀ : ℕ := (-((ξ : ZMod (2 ^ M')) * ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹)).val
        have hc₀_lt : c₀ < 2 ^ M' := ZMod.val_lt _
        have hc₀_odd : c₀ % 2 = 1 := by
          have hunit_ξ : IsUnit (ξ : ZMod (2 ^ M')) :=
            (ZMod.isUnit_iff_coprime _ _).mpr
              ((Nat.coprime_pow_right_iff (by omega : 0 < M') _ 2).mpr
                (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hξ_odd)))
          have hinv_a : IsUnit (((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹) :=
            ⟨⟨((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹, ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M')),
              by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit_a,
              ZMod.mul_inv_of_unit _ hunit_a⟩, rfl⟩
          have hunit_c₀ : IsUnit (c₀ : ZMod (2 ^ M')) := by
            dsimp [c₀]; rw [ZMod.natCast_zmod_val]
            exact (hunit_ξ.mul hinv_a).neg
          have hcop_c₀ := (ZMod.isUnit_iff_coprime _ _).mp hunit_c₀
          exact Nat.odd_iff.mp (Nat.coprime_two_right.mp
            ((Nat.coprime_pow_right_iff (by omega : 0 < M') _ 2).mp hcop_c₀))
        -- Characterize `φ c = ξ ↔ c % 2^M' = c₀`.
        have hiff : ∀ c : ℕ, φ c = ξ ↔ c % 2 ^ M' = c₀ := fun c => by
          constructor
          · intro hφc
            have h1 : (-(c : ZMod (2 ^ M'))) * ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M')) = (ξ : ZMod (2 ^ M')) := by
              have : (φ c : ZMod (2 ^ M')) = (ξ : ZMod (2 ^ M')) := congrArg Nat.cast hφc
              dsimp [φ] at this; rw [ZMod.natCast_zmod_val] at this
              push_cast at this ⊢; linear_combination this
            have h2 : (c : ZMod (2 ^ M')) = (c₀ : ZMod (2 ^ M')) := by
              dsimp [c₀]; rw [ZMod.natCast_zmod_val]
              calc (c : ZMod (2 ^ M'))
                  = -(-(c : ZMod (2 ^ M')) * (((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M')) *
                      ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹)) := by
                    rw [ZMod.mul_inv_of_unit _ hunit_a]; ring
                _ = -((-(c : ZMod (2 ^ M')) * ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))) *
                      ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹) := by ring
                _ = -((ξ : ZMod (2 ^ M')) * ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹) := by rw [h1]
            have hmod := (ZMod.natCast_eq_natCast_iff c c₀ (2 ^ M')).mp h2
            rw [Nat.ModEq, Nat.mod_eq_of_lt hc₀_lt] at hmod
            exact hmod
          · intro hmod
            have hZ : (c : ZMod (2 ^ M')) = (c₀ : ZMod (2 ^ M')) :=
              (ZMod.natCast_eq_natCast_iff c c₀ (2 ^ M')).mpr (by
                rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hc₀_lt])
            have hφZ : (-((c * cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))) = (ξ : ZMod (2 ^ M')) := by
              push_cast; rw [hZ]
              dsimp [c₀]; rw [ZMod.natCast_zmod_val]
              have hcast : ((cKM : ZMod (2 ^ M')) * (ℓ₀ : ZMod (2 ^ M'))) =
                  ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M')) := by push_cast; rfl
              calc -(-((ξ : ZMod (2 ^ M')) * ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹) *
                    (cKM : ZMod (2 ^ M')) * (ℓ₀ : ZMod (2 ^ M')))
                  = (ξ : ZMod (2 ^ M')) * (((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))⁻¹ *
                      ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M'))) := by rw [← hcast]; ring
                _ = (ξ : ZMod (2 ^ M')) := by rw [mul_comm _ ((cKM * ℓ₀ : ℕ) : ZMod (2 ^ M')),
                    ZMod.mul_inv_of_unit _ hunit_a, mul_one]
            dsimp [φ]; rw [hφZ, ZMod.val_natCast, Nat.mod_eq_of_lt hξ_lt]
        -- Biject fiber `{c ∈ OddC | φ c = ξ}` with `Finset.range (2^v)` via `t ↦ c₀ + t * 2^M'`.
        have hbij : (OddC.filter fun c => φ c = ξ).card = (Finset.range (2 ^ v)).card := by
          refine Finset.card_bij (fun c _ => c / 2 ^ M') ?_ ?_ ?_
          · intro c hc
            have hcN : c < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
            rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (pow_pos (by omega) M'), ← pow_add,
                show v + M' = M by omega]
            exact hcN
          · intro c₁ hc₁ c₂ hc₂ heq
            have h1 := (hiff c₁).mp (Finset.mem_filter.mp hc₁).2
            have h2 := (hiff c₂).mp (Finset.mem_filter.mp hc₂).2
            have hd1 := Nat.div_add_mod c₁ (2 ^ M')
            have hd2 := Nat.div_add_mod c₂ (2 ^ M')
            rw [heq, h1] at hd1; rw [h2] at hd2; linarith
          · intro t ht
            have ht_lt : t < 2 ^ v := Finset.mem_range.mp ht
            refine ⟨c₀ + t * 2 ^ M', ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
              · dsimp [N]
                rw [show 2 ^ M = 2 ^ v * 2 ^ M' by rw [← pow_add, show v + M' = M by omega]]
                nlinarith
              · have heven : (t * 2 ^ M') % 2 = 0 :=
                  Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) t)
                rw [Nat.add_mod, hc₀_odd, heven]
              · rw [hiff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc₀_lt]
            · rw [Nat.add_mul_div_right _ _ (pow_pos (by omega) M'), Nat.div_eq_of_lt hc₀_lt, zero_add]
        rw [hbij, Finset.card_range]
      -- Sum by fibers over `ξ ∈ OddM'`.
      have hfib_sum : ∑ c ∈ OddC, ‖thinCharSum K S M' (-((c * cKM * ℓ₀ : ℕ) : ℤ))‖ ^ 2 =
          (2 : ℝ) ^ v * ∑ ξ ∈ OddM', ‖thinCharSum K S M' (ξ : ℤ)‖ ^ 2 := by
        calc ∑ c ∈ OddC, ‖thinCharSum K S M' (-((c * cKM * ℓ₀ : ℕ) : ℤ))‖ ^ 2
            = ∑ c ∈ OddC, ‖thinCharSum K S M' (φ c : ℤ)‖ ^ 2 :=
              Finset.sum_congr rfl fun c hc => by rw [hφ_eq c hc]
          _ = ∑ ξ ∈ OddM', ∑ c ∈ OddC.filter (fun c => φ c = ξ), ‖thinCharSum K S M' (φ c : ℤ)‖ ^ 2 :=
              (Finset.sum_fiberwise_of_maps_to hφ_mem _).symm
          _ = ∑ ξ ∈ OddM', (2 : ℝ) ^ v * ‖thinCharSum K S M' (ξ : ℤ)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun ξ hξ => ?_
              have hcongr : ∑ c ∈ OddC.filter (fun c => φ c = ξ), ‖thinCharSum K S M' (φ c : ℤ)‖ ^ 2 =
                  ∑ _c ∈ OddC.filter (fun c => φ c = ξ), ‖thinCharSum K S M' (ξ : ℤ)‖ ^ 2 :=
                Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
              rw [hcongr, Finset.sum_const, hfiber_card ξ hξ, nsmul_eq_mul]; push_cast; rfl
          _ = (2 : ℝ) ^ v * ∑ ξ ∈ OddM', ‖thinCharSum K S M' (ξ : ℤ)‖ ^ 2 :=
              (Finset.mul_sum _ _ _).symm
      rw [hfib_sum]
      have hpow : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ v * (2 : ℝ) ^ (M' - 1) := by
        rw [← pow_add, show v + (M' - 1) = M - 1 by omega]
      rw [hpow, mul_inv, mul_comm ((2 : ℝ) ^ v)⁻¹, mul_assoc,
          inv_mul_cancel_left₀ (pow_ne_zero v (by norm_num))]
      exact theorem_thin_climb_odd_parseval_exact K S M' hK hKS hM'_ge
    -- Apply Cauchy–Schwarz over `c ∈ OddC`!
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq OddC (fun _ => (1 : ℝ))
      (fun c => ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hOddC_card] at hcs
    have h2M1_pos : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := pow_pos (by norm_num) (M - 1)
    have hcardR : ((2 ^ (M - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (M - 1) := by push_cast; rfl
    rw [hcardR] at hcs
    have hsq : (((2 : ℝ) ^ (M - 1))⁻¹ *
        ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖) ^ 2 ≤
        ((Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ := by
      rw [mul_pow, inv_pow, ← hL2]
      calc (((2 : ℝ) ^ (M - 1)) ^ 2)⁻¹ *
            (∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖) ^ 2
          ≤ (((2 : ℝ) ^ (M - 1)) ^ 2)⁻¹ *
            ((2 : ℝ) ^ (M - 1) * ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ ^ 2 := by
            field_simp [h2M1_pos.ne']
    have hnn_lhs : 0 ≤ ((2 : ℝ) ^ (M - 1))⁻¹ *
        ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hch_pos : (0 : ℝ) < (Nat.choose (S - 1) (K - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsq_rhs : ((Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ))⁻¹) ^ 2 =
        ((Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hch_pos.le]
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr hch_pos)]
  -- Step 4: Express `|thinBitProb K S R c b - B⁻¹|` via Fourier inversion and sum!
  have hprob_bd : ∀ (c b : ℕ), b < B →
      |thinBitProb K S R c b - ((B : ℝ))⁻¹| ≤
        ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
          ‖fHat b ℓ‖ * ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ := by
    intro c b hb
    have hdiffC :
        ((thinBitProb K S R c b - ((B : ℝ))⁻¹ : ℝ) : ℂ) =
        ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
          fHat b ℓ * eReal ((ℓ : ℝ) * ((2 ^ S : ℕ) : ℝ) / (N : ℝ)) *
            thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ)) := by
      have havg : ((thinBitProb K S R c b - ((B : ℝ))⁻¹ : ℝ) : ℂ) =
          ((thinWordFinset K S).card : ℂ)⁻¹ *
            ∑ A ∈ thinWordFinset K S,
              (((if thinLiftN K S R c A / H = b then (1 : ℝ) else 0) - ((B : ℝ))⁻¹ : ℝ) : ℂ) := by
        unfold thinBitProb thinPostBit
        have hcnt : ∑ A ∈ thinWordFinset K S,
            (if thinLiftN K S R c A / H = b then (1 : ℂ) else 0) =
            (((thinWordFinset K S).filter (fun A => thinLiftN K S R c A / H = b)).card : ℂ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
        have hite : ∀ A : Fin K → Fin S,
            (((if thinLiftN K S R c A / H = b then (1 : ℝ) else 0) - ((B : ℝ))⁻¹ : ℝ) : ℂ) =
            (if thinLiftN K S R c A / H = b then (1 : ℂ) else 0) - ((B : ℂ))⁻¹ := fun A => by
          split_ifs <;> simp
        simp_rw [hite]
        rw [Finset.sum_sub_distrib, hcnt, Finset.sum_const, nsmul_eq_mul, mul_sub]
        have hWne : ((thinWordFinset K S).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
        push_cast
        field_simp [hWne]
        rfl
      rw [havg]
      have hterm : ∀ A ∈ thinWordFinset K S,
          (((if thinLiftN K S R c A / H = b then (1 : ℝ) else 0) - ((B : ℝ))⁻¹ : ℝ) : ℂ) =
          ∑ ℓ ∈ Finset.Ico 1 N, fHat b ℓ * eReal ((ℓ : ℝ) * (thinLiftN K S R c A : ℝ) / (N : ℝ)) :=
        fun A _ => hinv b hb (thinLiftN K S R c A) (ZMod.val_lt _)
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
      have hsplit : ∑ ℓ ∈ Finset.Ico 1 N,
            ((thinWordFinset K S).card : ℂ)⁻¹ *
              ∑ A ∈ thinWordFinset K S, fHat b ℓ * eReal ((ℓ : ℝ) * (thinLiftN K S R c A : ℝ) / (N : ℝ)) =
          ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
            ((thinWordFinset K S).card : ℂ)⁻¹ *
              ∑ A ∈ thinWordFinset K S, fHat b ℓ * eReal ((ℓ : ℝ) * (thinLiftN K S R c A : ℝ) / (N : ℝ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ℓ hℓ hnot => ?_
        have hdvd : B ∣ ℓ := by
          simp only [Finset.mem_filter, not_and, not_not] at hnot
          exact hnot hℓ
        rw [hfHat_vanish b ℓ hℓ hdvd]
        simp
      rw [hsplit]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← Finset.mul_sum]
      unfold thinCharSum
      have hphase : ∀ A ∈ thinWordFinset K S,
          eReal ((ℓ : ℝ) * (thinLiftN K S R c A : ℝ) / (N : ℝ)) =
          eReal ((ℓ : ℝ) * ((2 ^ S : ℕ) : ℝ) / (N : ℝ)) *
            eReal (((-((c * cKM * ℓ : ℕ) : ℤ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ M) := by
        intro A _
        rw [← eReal_add]
        have hZMod : (thinLiftN K S R c A : ZMod N) =
            ((2 ^ S : ℕ) : ZMod N) - ((c * cKM * thinWordQ A : ℕ) : ZMod N) := by
          dsimp [thinLiftN, cKM]; rw [ZMod.natCast_zmod_val]; push_cast; rfl
        have hdvdN : (N : ℤ) ∣ ((thinLiftN K S R c A : ℤ) - (((2 ^ S : ℕ) : ℤ) - ((c * cKM * thinWordQ A : ℕ) : ℤ))) := by
          have h0 : ((((thinLiftN K S R c A : ℤ) - (((2 ^ S : ℕ) : ℤ) - ((c * cKM * thinWordQ A : ℕ) : ℤ))) : ℤ) : ZMod N) = 0 := by
            push_cast; rw [hZMod]; push_cast; ring
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
        obtain ⟨q, hq⟩ := hdvdN
        have harg : (ℓ : ℝ) * (thinLiftN K S R c A : ℝ) / (N : ℝ) =
            ((ℓ : ℝ) * ((2 ^ S : ℕ) : ℝ) / (N : ℝ) +
              (((-((c * cKM * ℓ : ℕ) : ℤ) : ℤ) : ℝ)) * (thinWordQ A : ℝ) / (2 : ℝ) ^ M) +
            (((ℓ : ℤ) * q : ℤ) : ℝ) := by
          have hR : (thinLiftN K S R c A : ℝ) =
              ((2 ^ S : ℕ) : ℝ) - ((c * cKM * thinWordQ A : ℕ) : ℝ) + (N : ℝ) * (q : ℝ) := by
            have : (thinLiftN K S R c A : ℤ) =
                ((2 ^ S : ℕ) : ℤ) - ((c * cKM * thinWordQ A : ℕ) : ℤ) + (N : ℤ) * q := by linarith
            exact_mod_cast this
          rw [hR]
          dsimp [N]
          push_cast
          have h2ne : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
          field_simp [h2ne]; ring
        rw [harg, eReal_add_int]
      rw [Finset.sum_congr rfl hphase, ← Finset.mul_sum]
      ring
    calc |thinBitProb K S R c b - ((B : ℝ))⁻¹|
        = ‖((thinBitProb K S R c b - ((B : ℝ))⁻¹ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
            fHat b ℓ * eReal ((ℓ : ℝ) * ((2 ^ S : ℕ) : ℝ) / (N : ℝ)) *
              thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ := by rw [hdiffC]
      _ ≤ ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
            ‖fHat b ℓ * eReal ((ℓ : ℝ) * ((2 ^ S : ℕ) : ℝ) / (N : ℝ)) *
              thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ := norm_sum_le _ _
      _ = ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
            ‖fHat b ℓ‖ * ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [norm_mul, norm_mul, norm_eReal, mul_one]
  -- Step 5: Average `thinBitTV K S R c` over `c ∈ OddC` and sum over `b ∈ range B`!
  have hB_avg : ∀ b ∈ Finset.range B,
      ((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, |thinBitProb K S R c b - ((B : ℝ))⁻¹| ≤
        (((M : ℕ) : ℝ) * Real.log 2 + 1) / Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ) := by
    intro b hb
    have h1 : ((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, |thinBitProb K S R c b - ((B : ℝ))⁻¹| ≤
        ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
          ‖fHat b ℓ‖ * (((2 : ℝ) ^ (M - 1))⁻¹ *
            ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖) := by
      calc _ ≤ ((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC,
            ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
              ‖fHat b ℓ‖ * ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun c _ => hprob_bd c b (Finset.mem_range.mp hb)) (by positivity)
        _ = ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
              ‖fHat b ℓ‖ * (((2 : ℝ) ^ (M - 1))⁻¹ *
                ∑ c ∈ OddC, ‖thinCharSum K S M (-((c * cKM * ℓ : ℕ) : ℤ))‖) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [← Finset.mul_sum]; ring
    calc _ ≤ ∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)),
          ‖fHat b ℓ‖ * (Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ :=
          h1.trans (Finset.sum_le_sum fun ℓ hℓ =>
            mul_le_mul_of_nonneg_left
              (hfreq_avg ℓ (Finset.mem_filter.mp hℓ).1 (Finset.mem_filter.mp hℓ).2) (norm_nonneg _))
      _ = (∑ ℓ ∈ (Finset.Ico 1 N).filter (fun ℓ => ¬ (B ∣ ℓ)), ‖fHat b ℓ‖) *
            (Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ ℓ ∈ Finset.Ico 1 N, ‖fHat b ℓ‖) *
            (Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)
            (by positivity)
      _ ≤ (((M : ℕ) : ℝ) * Real.log 2 + 1) * (Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (hfHat_L1 b) (by positivity)
      _ = (((M : ℕ) : ℝ) * Real.log 2 + 1) / Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ) := by
          rw [div_eq_mul_inv]
  have hTV_swap :
      ((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, thinBitTV K S R c =
      (1 / 2 : ℝ) * ∑ b ∈ Finset.range B,
        (((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, |thinBitProb K S R c b - ((B : ℝ))⁻¹|) := by
    unfold thinBitTV
    have hBcast : ((B : ℝ))⁻¹ = ((2 : ℝ) ^ (R - 1))⁻¹ := by dsimp [B]; push_cast; rfl
    simp_rw [hBcast, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    change ((2 : ℝ) ^ (M - 1))⁻¹ * ((1 / 2 : ℝ) *
        ∑ b ∈ Finset.range B, ∑ c ∈ OddC, |thinBitProb K S R c b - ((2 : ℝ) ^ (R - 1))⁻¹|) =
      (1 / 2 : ℝ) * (((2 : ℝ) ^ (M - 1))⁻¹ *
        ∑ b ∈ Finset.range B, ∑ c ∈ OddC, |thinBitProb K S R c b - ((2 : ℝ) ^ (R - 1))⁻¹|)
    ring
  rw [hTV_swap]
  calc (1 / 2 : ℝ) * ∑ b ∈ Finset.range B,
        (((2 : ℝ) ^ (M - 1))⁻¹ * ∑ c ∈ OddC, |thinBitProb K S R c b - ((B : ℝ))⁻¹|)
      ≤ (1 / 2 : ℝ) * ∑ _b ∈ Finset.range B,
          (((M : ℕ) : ℝ) * Real.log 2 + 1) / Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB_avg) (by norm_num)
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (R - 1) *
          ((((M : ℕ) : ℝ) * Real.log 2 + 1) / Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [B]; push_cast; rfl
    _ = (2 : ℝ) ^ (R - 2) * (((M : ℕ) : ℝ) * Real.log 2 + 1) /
          Real.sqrt (Nat.choose (S - 1) (K - 1) : ℝ) := by
        have hpowR : (2 : ℝ) ^ (R - 1) = 2 * (2 : ℝ) ^ (R - 2) := by
          rw [← pow_succ', show R - 2 + 1 = R - 1 by omega]
        rw [hpowR]; ring

/-- **Theorem 14 (`theorem_bezout_2adic_3adic_reciprocity`):**
    Exact Bézout `2`-adic ↔ `3`-adic reciprocity law (`Wave 263D` Theorem 1.3(1), `(1.5)`):
    for EVERY `K ≥ 1`, `S ≥ K`, `R ≥ 1`, and `ℓ : ℕ`, with
    `q = (-3^{-K}) mod 2^{S+R}` (`negInvThreePowMod2 K (S + R)`) and
    `r = (2^{-(S+R)}) mod 3^K` (`invTwoPowMod3 K (S + R)`),
    `‖Ŵ_{K, S}(ℓ · q; 2^{S+R}) - Ŵ_{K, S}^{(3)}(ℓ · r; 3^K)‖ ≤ 2π ℓ / (3 · 2^{K + R - 2})`. -/
theorem theorem_bezout_2adic_3adic_reciprocity (K S R ℓ : ℕ)
    (hK : 1 ≤ K) (hKS : K ≤ S) (hR : 1 ≤ R) :
    ‖thinCharSum K S (S + R) ((ℓ * negInvThreePowMod2 K (S + R) : ℕ) : ℤ) -
      thinCharSum3 K S ((ℓ * invTwoPowMod3 K (S + R) : ℕ) : ℤ)‖ ≤
    2 * Real.pi * (ℓ : ℝ) / (3 * (2 : ℝ) ^ (K + R - 2)) := by
  have hbez := (theorem_exact_2adic_times3_projection_identity K (S + R) hK (by omega)).2
  have hW_pos : 0 < (thinWordFinset K S).card := by
    rw [card_thinWordFinset K S hK hKS]; exact Nat.choose_pos (by omega)
  -- Upper bound on `thinWordQ A` from Wave 263's `theorem_monotone_carry_Q_max_exact`.
  have hQ_ub : ∀ A ∈ thinWordFinset K S,
      (thinWordQ A : ℝ) ≤ 2 * (2 : ℝ) ^ (S - K + 1) * (3 : ℝ) ^ (K - 1) := by
    intro A hA
    obtain ⟨hAm, hA0⟩ := (Finset.mem_filter.mp hA).2
    have hmax := (theorem_monotone_carry_Q_max_exact K S hK hKS (thinWordVal A)
      (hA0 (by omega)) (fun i j h => hAm h) (fun j => (A j).isLt)).1
    have h1 : thinWordQ A ≤ 3 ^ (K - 1) + 2 ^ (S - K + 1) * 3 ^ (K - 1) := by
      calc thinWordQ A
          ≤ 3 ^ (K - 1) + 2 ^ (S - K + 1) * (3 ^ (K - 1) - 2 ^ (K - 1)) := hmax
        _ ≤ 3 ^ (K - 1) + 2 ^ (S - K + 1) * 3 ^ (K - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    have h2 : 3 ^ (K - 1) + 2 ^ (S - K + 1) * 3 ^ (K - 1) ≤ 2 * 2 ^ (S - K + 1) * 3 ^ (K - 1) := by
      have hge1 : 1 ≤ 2 ^ (S - K + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact_mod_cast h1.trans h2
  -- Pointwise phase difference bound for every `A ∈ thinWordFinset K S`.
  have hpt : ∀ A ∈ thinWordFinset K S,
      ‖eReal ((((ℓ * negInvThreePowMod2 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ (S + R)) -
       eReal ((((ℓ * invTwoPowMod3 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (3 : ℝ) ^ K)‖ ≤
      2 * Real.pi * (ℓ : ℝ) / (3 * (2 : ℝ) ^ (K + R - 2)) := by
    intro A hA
    have hdiff_arg :
        ((((ℓ * negInvThreePowMod2 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ (S + R)) -
        ((((ℓ * invTwoPowMod3 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (3 : ℝ) ^ K) =
        -((ℓ : ℝ) * (thinWordQ A : ℝ) / ((2 : ℝ) ^ (S + R) * (3 : ℝ) ^ K)) := by
      push_cast
      have hsub : (negInvThreePowMod2 K (S + R) : ℝ) / (2 : ℝ) ^ (S + R) -
          (invTwoPowMod3 K (S + R) : ℝ) / (3 : ℝ) ^ K =
          -(1 / ((2 : ℝ) ^ (S + R) * (3 : ℝ) ^ K)) := by linarith [hbez]
      calc (ℓ : ℝ) * (negInvThreePowMod2 K (S + R) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ (S + R) -
            (ℓ : ℝ) * (invTwoPowMod3 K (S + R) : ℝ) * (thinWordQ A : ℝ) / (3 : ℝ) ^ K
          = (ℓ : ℝ) * (thinWordQ A : ℝ) *
              ((negInvThreePowMod2 K (S + R) : ℝ) / (2 : ℝ) ^ (S + R) -
               (invTwoPowMod3 K (S + R) : ℝ) / (3 : ℝ) ^ K) := by ring
        _ = (ℓ : ℝ) * (thinWordQ A : ℝ) * (-(1 / ((2 : ℝ) ^ (S + R) * (3 : ℝ) ^ K))) := by rw [hsub]
        _ = _ := by ring
    calc ‖eReal _ - eReal _‖
        ≤ 2 * Real.pi * |_ - _| := norm_eReal_sub_le _ _
      _ = 2 * Real.pi * ((ℓ : ℝ) * (thinWordQ A : ℝ) / ((2 : ℝ) ^ (S + R) * (3 : ℝ) ^ K)) := by
          rw [hdiff_arg, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ 2 * Real.pi * ((ℓ : ℝ) * (2 * (2 : ℝ) ^ (S - K + 1) * (3 : ℝ) ^ (K - 1)) /
            ((2 : ℝ) ^ (S + R) * (3 : ℝ) ^ K)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hQ_ub A hA) (Nat.cast_nonneg _)) (by positivity)
      _ = 2 * Real.pi * (ℓ : ℝ) / (3 * (2 : ℝ) ^ (K + R - 2)) := by
          have h2SR : (2 : ℝ) ^ (S + R) = 2 * (2 : ℝ) ^ (S - K + 1) * (2 : ℝ) ^ (K + R - 2) := by
            rw [← pow_succ', ← pow_add]
            congr 1; omega
          have h3K : (3 : ℝ) ^ K = 3 * (3 : ℝ) ^ (K - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hK]
          rw [h2SR, h3K]
          have hne1 : (2 : ℝ) ^ (S - K + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hne2 : (2 : ℝ) ^ (K + R - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hne3 : (3 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [hne1, hne2, hne3]
  unfold thinCharSum thinCharSum3
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  calc (((thinWordFinset K S).card : ℝ))⁻¹ *
        ‖∑ A ∈ thinWordFinset K S,
          (eReal ((((ℓ * negInvThreePowMod2 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ (S + R)) -
           eReal ((((ℓ * invTwoPowMod3 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (3 : ℝ) ^ K))‖
      ≤ (((thinWordFinset K S).card : ℝ))⁻¹ *
        ∑ A ∈ thinWordFinset K S,
          ‖eReal ((((ℓ * negInvThreePowMod2 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (2 : ℝ) ^ (S + R)) -
           eReal ((((ℓ * invTwoPowMod3 K (S + R) : ℕ) : ℤ) : ℝ) * (thinWordQ A : ℝ) / (3 : ℝ) ^ K)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (((thinWordFinset K S).card : ℝ))⁻¹ *
        ∑ _A ∈ thinWordFinset K S, (2 * Real.pi * (ℓ : ℝ) / (3 * (2 : ℝ) ^ (K + R - 2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = 2 * Real.pi * (ℓ : ℝ) / (3 * (2 : ℝ) ^ (K + R - 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hW_pos.ne')]

end Pillar2ThinClimbMixingAndBezoutReciprocity

/-! ============================================================================================
## PILLAR 3: Postnikov–Korobov Full-Period Zero-Sum & Rigid-Monotone Harmonic-Affine Circuit Pinch
## (`Wave 263B` Theorem 2 & `Wave 263D` Theorem 2.1)
============================================================================================ -/

section Pillar3PKZeroSumAndRMCircuitPinch

private lemma three_pow_two_pow_decomp (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℕ, u % 2 = 1 ∧ 3 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * u := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, rfl, by norm_num⟩
    · obtain ⟨u, hu_odd, hu_eq⟩ := ih (by omega)
      refine ⟨u + 2 ^ (k + 1) * u ^ 2, ?_, ?_⟩
      · have heven : (2 ^ (k + 1) * u ^ 2) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
        rw [Nat.add_mod, hu_odd, heven]
      · have hsq : 3 ^ (2 ^ (k + 1)) = (3 ^ (2 ^ k)) ^ 2 := by
          rw [pow_succ, pow_mul]
        rw [hsq, hu_eq]
        have hpow1 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
          rw [← pow_succ', show k + 1 + 2 = k + 2 + 1 by omega]
        have hpow2 : (2 ^ (k + 2)) ^ 2 = 2 ^ (k + 1 + 2) * 2 ^ (k + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        calc (1 + 2 ^ (k + 2) * u) ^ 2
            = 1 + 2 * 2 ^ (k + 2) * u + (2 ^ (k + 2)) ^ 2 * u ^ 2 := by ring
          _ = 1 + 2 ^ (k + 1 + 2) * u + 2 ^ (k + 1 + 2) * 2 ^ (k + 1) * u ^ 2 := by
              rw [hpow2, ← hpow1]
          _ = 1 + 2 ^ (k + 1 + 2) * (u + 2 ^ (k + 1) * u ^ 2) := by ring

/-- **Theorem 15 (`theorem_pk_full_period_zero_sum`):**
    Exact Postnikov–Korobov full-period zero exponential sum (`Wave 263B` Theorem 2(1)):
    for EVERY `L ≥ 4` and EVERY odd integer `a`,
    `∑_{m=0}^{2^{L-2}-1} e(a · 3^m / 2^L) = 0` AND
    `∑_{m=0}^{2^{L-2}-1} e(a · ((-3^{-m}) mod 2^L) / 2^L) = 0`. -/
theorem theorem_pk_full_period_zero_sum (L : ℕ) (hL : 4 ≤ L) (a : ℤ) (ha : a % 2 = 1) :
    (∑ m ∈ Finset.range (2 ^ (L - 2)), eReal ((a : ℝ) * (3 : ℝ) ^ m / (2 : ℝ) ^ L)) = 0 ∧
    (∑ m ∈ Finset.range (2 ^ (L - 2)),
      eReal ((a : ℝ) * (negInvThreePowMod2 m L : ℝ) / (2 : ℝ) ^ L)) = 0 := by
  obtain ⟨u, hu_odd, hu_eq⟩ := three_pow_two_pow_decomp (L - 3) (by omega)
  have hL3 : L - 3 + 2 = L - 1 := by omega
  rw [hL3] at hu_eq
  set H : ℕ := 2 ^ (L - 3)
  have h2H : 2 ^ (L - 2) = H + H := by
    dsimp [H]; rw [← two_mul, ← pow_succ', show L - 3 + 1 = L - 2 by omega]
  have hsplit : ∀ f : ℕ → ℂ,
      ∑ m ∈ Finset.range (2 ^ (L - 2)), f m =
        ∑ m ∈ Finset.range H, (f m + f (m + H)) := fun f => by
    rw [h2H, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by rw [add_comm H m]
  -- Part 1: Direct powers `3^m`.
  have hpart1 : ∑ m ∈ Finset.range (2 ^ (L - 2)), eReal ((a : ℝ) * (3 : ℝ) ^ m / (2 : ℝ) ^ L) = 0 := by
    rw [hsplit]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hpow : (3 : ℝ) ^ (m + H) = (3 : ℝ) ^ m * (1 + (2 : ℝ) ^ (L - 1) * (u : ℝ)) := by
      rw [pow_add]
      have huR : (3 : ℝ) ^ H = 1 + (2 : ℝ) ^ (L - 1) * (u : ℝ) := by exact_mod_cast hu_eq
      rw [huR]
    have h2L : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have harg : (a : ℝ) * (3 : ℝ) ^ (m + H) / (2 : ℝ) ^ L =
        (a : ℝ) * (3 : ℝ) ^ m / (2 : ℝ) ^ L +
          (((a * ((3 ^ m : ℕ) : ℤ) * (u : ℤ)) : ℤ) : ℝ) / 2 := by
      rw [hpow, h2L]; push_cast
      have hne : (2 : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne]
    have hodd_prod : (a * ((3 ^ m : ℕ) : ℤ) * (u : ℤ)) % 2 = 1 := by
      have h3odd : ((3 ^ m : ℕ) : ℤ) % 2 = 1 := by
        exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow)
      have huZ : (u : ℤ) % 2 = 1 := by exact_mod_cast hu_odd
      rw [Int.mul_emod, Int.mul_emod a, ha, h3odd, huZ]; norm_num
    rw [harg, eReal_add, eReal_odd_half hodd_prod]
    ring
  -- Part 2: Inverse powers `(-3^{-m}) mod 2^L`.
  have hpart2 : ∑ m ∈ Finset.range (2 ^ (L - 2)),
      eReal ((a : ℝ) * (negInvThreePowMod2 m L : ℝ) / (2 : ℝ) ^ L) = 0 := by
    rw [hsplit]
    refine Finset.sum_eq_zero fun m _ => ?_
    -- Show `negInvThreePowMod2 (m + H) L ≡ negInvThreePowMod2 m L + 2^(L-1) [MOD 2^L]`.
    have hZ : (negInvThreePowMod2 (m + H) L : ZMod (2 ^ L)) =
        (negInvThreePowMod2 m L : ZMod (2 ^ L)) + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by
      have hcop : Nat.Coprime (3 ^ (m + H)) (2 ^ L) := (by decide : Nat.Coprime 3 2).pow _ _
      have hunit : IsUnit ((3 : ZMod (2 ^ L)) ^ (m + H)) := by
        have : ((3 : ZMod (2 ^ L)) ^ (m + H)) = ((3 ^ (m + H) : ℕ) : ZMod (2 ^ L)) := by push_cast; rfl
        rw [this]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
      have hunit_m : IsUnit ((3 : ZMod (2 ^ L)) ^ m) := by
        have : ((3 : ZMod (2 ^ L)) ^ m) = ((3 ^ m : ℕ) : ZMod (2 ^ L)) := by push_cast; rfl
        rw [this]; exact (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 3 2).pow _ _)
      have h3H : ((3 : ZMod (2 ^ L)) ^ H) = 1 + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by
        have hcast : ((3 ^ H : ℕ) : ZMod (2 ^ L)) = ((1 + 2 ^ (L - 1) * u : ℕ) : ZMod (2 ^ L)) :=
          congrArg Nat.cast hu_eq
        push_cast at hcast
        have hu1 : ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) * (u : ZMod (2 ^ L)) =
            ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by
          have hu2 : u = 2 * (u / 2) + 1 := by omega
          have h2L0 : ((2 ^ L : ℕ) : ZMod (2 ^ L)) = 0 := ZMod.natCast_self _
          have hnat : 2 ^ (L - 1) * u = 2 ^ L * (u / 2) + 2 ^ (L - 1) := by
            conv_lhs => rw [hu2]
            rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
          have hc := congrArg (Nat.cast (R := ZMod (2 ^ L))) hnat
          push_cast at hc
          rw [show (2 : ZMod (2 ^ L)) ^ L = ((2 ^ L : ℕ) : ZMod (2 ^ L)) by push_cast; rfl,
              h2L0, zero_mul, zero_add] at hc
          simpa [Nat.cast_pow] using hc
        rw [hcast]
        push_cast
        exact congrArg (1 + ·) (by push_cast at hu1; exact hu1)
      have h2L_half : ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) * ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) = 0 := by
        have hdvd : 2 ^ L ∣ 2 ^ (L - 1) * 2 ^ (L - 1) := by
          rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
        have : ((2 ^ (L - 1) * 2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        simpa [Nat.cast_mul] using this
      have h3m_half : (3 : ZMod (2 ^ L)) ^ m * ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) =
          ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by
        have hodd3 : 3 ^ m % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
        have hnat : 3 ^ m * 2 ^ (L - 1) = (3 ^ m / 2) * 2 ^ L + 2 ^ (L - 1) := by
          have hdiv : 3 ^ m = 2 * (3 ^ m / 2) + 1 := by omega
          conv_lhs => rw [hdiv, add_mul, one_mul]
          have : 2 * (3 ^ m / 2) * 2 ^ (L - 1) = (3 ^ m / 2) * 2 ^ L := by
            calc 2 * (3 ^ m / 2) * 2 ^ (L - 1) = (3 ^ m / 2) * (2 * 2 ^ (L - 1)) := by ring
              _ = (3 ^ m / 2) * 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          linarith
        have hc := congrArg (Nat.cast (R := ZMod (2 ^ L))) hnat
        push_cast at hc
        rw [show (2 : ZMod (2 ^ L)) ^ L = ((2 ^ L : ℕ) : ZMod (2 ^ L)) by push_cast; rfl,
            ZMod.natCast_self, mul_zero, zero_add] at hc
        simpa using hc
      apply hunit.mul_left_cancel
      dsimp [negInvThreePowMod2]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_neg, ZMod.mul_inv_of_unit _ hunit,
          mul_add, pow_add, mul_assoc ((3 : ZMod (2 ^ L)) ^ m), mul_comm ((3 : ZMod (2 ^ L)) ^ H),
          ← mul_assoc ((3 : ZMod (2 ^ L)) ^ m), mul_neg, ZMod.mul_inv_of_unit _ hunit_m,
          h3H]
      have hlast : (3 : ZMod (2 ^ L)) ^ m * (1 + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) *
          ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) = ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by
        calc _ = (3 : ZMod (2 ^ L)) ^ m * ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) +
              (3 : ZMod (2 ^ L)) ^ m * (((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) *
                ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) := by ring
          _ = ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by rw [h2L_half, mul_zero, add_zero, h3m_half]
      have h2zero : ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) = 0 := by
        have : ((2 ^ (L - 1) + 2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) = 0 := by
          rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega), ZMod.natCast_self]
        simpa [Nat.cast_add] using this
      calc (-1 : ZMod (2 ^ L))
          = -1 * (1 + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) +
              ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by ring
        _ = -1 * (1 + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) +
              (3 : ZMod (2 ^ L)) ^ m * (1 + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) *
                ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) := by rw [hlast]
    have hdvd : ((2 ^ L : ℕ) : ℤ) ∣
        ((negInvThreePowMod2 (m + H) L : ℤ) - ((negInvThreePowMod2 m L : ℤ) + ((2 ^ (L - 1) : ℕ) : ℤ))) := by
      have h0 : ((((negInvThreePowMod2 (m + H) L : ℤ) -
          ((negInvThreePowMod2 m L : ℤ) + ((2 ^ (L - 1) : ℕ) : ℤ))) : ℤ) : ZMod (2 ^ L)) = 0 := by
        push_cast; rw [hZ]; push_cast; ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    obtain ⟨q, hq⟩ := hdvd
    have harg : (a : ℝ) * (negInvThreePowMod2 (m + H) L : ℝ) / (2 : ℝ) ^ L =
        ((a : ℝ) * (negInvThreePowMod2 m L : ℝ) / (2 : ℝ) ^ L + (a : ℝ) / 2) + ((a * q : ℤ) : ℝ) := by
      have hR : (negInvThreePowMod2 (m + H) L : ℝ) =
          (negInvThreePowMod2 m L : ℝ) + (2 : ℝ) ^ (L - 1) + (2 : ℝ) ^ L * (q : ℝ) := by
        have : (negInvThreePowMod2 (m + H) L : ℤ) =
            (negInvThreePowMod2 m L : ℤ) + ((2 ^ (L - 1) : ℕ) : ℤ) + ((2 ^ L : ℕ) : ℤ) * q := by linarith
        exact_mod_cast this
      rw [hR]
      have h2L : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [h2L]; push_cast
      have hne : (2 : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne]
    rw [harg, eReal_add_int, eReal_add, eReal_odd_half ha]
    ring
  exact ⟨hpart1, hpart2⟩

private lemma pow_sub_one_sum_le_pow_sum_sub_one {θ : ℝ} (hθ : 1 ≤ θ) {s : ℕ} (d : Fin s → ℕ) :
    ∑ i : Fin s, (θ ^ d i - 1) ≤ θ ^ (∑ i : Fin s, d i) - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, pow_add]
    have hih := ih (fun i => d i.succ)
    have h1 : 1 ≤ θ ^ d 0 := one_le_pow₀ hθ
    have h2 : 1 ≤ θ ^ (∑ i : Fin s, d i.succ) := one_le_pow₀ hθ
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- **Theorem 16 (`theorem_rm_harmonic_affine_circuit_pinch`):**
    Exact 3-line harmonic + affine-compounding circuit ceiling (`Wave 263D` Theorem 2.1, `(2.1)`):
    for ANY `m ≥ 1`, `θ > 1`, `X₀ > 0`, `Λ > 0`, and any `m`-circuit parameters `x, k, L : Fin m → ℝ`
    obeying:
    - floor `X₀ ≤ x r`,
    - harmonic sum `Λ ≤ ∑ r, (x r)⁻¹`,
    - `2`-adic length cap `k r ≤ L r ≤ log_2(x r)`, and
    - cyclic affine compounding `L_{(r+1) mod m} ≤ θ · L_r - 1`:
    1. `X₀ * Λ ≤ m` (global harmonic exclusion), and
    2. for EVERY integer `s` with `1 ≤ s ≤ m` and `((s - 1 : ℕ) : ℝ) / X₀ < Λ`, setting
       `c₀ = (θ - 1)⁻¹` and `L_cap = max c₀ (log_2((m - s + 1) / (Λ - (s - 1) / X₀)))`,
       `∑ r, k r ≤ (s - 1) * L_cap + ((θ^(m - s + 1) - 1) / (θ - 1)) * (L_cap - c₀) + (m - s + 1) * c₀`. -/
theorem theorem_rm_harmonic_affine_circuit_pinch (m : ℕ) (hm : 1 ≤ m)
    {θ X₀ Λ : ℝ} (hθ : 1 < θ) (hX₀ : 0 < X₀) (_hΛ : 0 < Λ)
    (x k L : Fin m → ℝ)
    (hx : ∀ r : Fin m, X₀ ≤ x r)
    (hHarm : Λ ≤ ∑ r : Fin m, (x r)⁻¹)
    (hk : ∀ r : Fin m, k r ≤ L r)
    (hLlog : ∀ r : Fin m, L r ≤ Real.logb 2 (x r))
    (hComp : ∀ r : Fin m, L ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ≤ θ * L r - 1) :
    X₀ * Λ ≤ (m : ℝ) ∧
    ∀ s : ℕ, 1 ≤ s → s ≤ m → ((s - 1 : ℕ) : ℝ) / X₀ < Λ →
      let c₀ : ℝ := (θ - 1)⁻¹
      let L_cap : ℝ := max c₀ (Real.logb 2 (((m - s + 1 : ℕ) : ℝ) / (Λ - ((s - 1 : ℕ) : ℝ) / X₀)))
      ∑ r : Fin m, k r ≤
        ((s - 1 : ℕ) : ℝ) * L_cap +
        ((θ ^ (m - s + 1) - 1) / (θ - 1)) * (L_cap - c₀) +
        ((m - s + 1 : ℕ) : ℝ) * c₀ := by
  -- Part 1: Harmonic exclusion `X₀ * Λ ≤ m`.
  have hharm_ex : X₀ * Λ ≤ (m : ℝ) := by
    have hsum_le : ∑ r : Fin m, (x r)⁻¹ ≤ (m : ℝ) * X₀⁻¹ := by
      calc ∑ r : Fin m, (x r)⁻¹
          ≤ ∑ _r : Fin m, X₀⁻¹ := Finset.sum_le_sum fun r _ => inv_anti₀ hX₀ (hx r)
        _ = (m : ℝ) * X₀⁻¹ := by simp
    have h1 : Λ ≤ (m : ℝ) * X₀⁻¹ := hHarm.trans hsum_le
    have h2 := mul_le_mul_of_nonneg_left h1 hX₀.le
    rw [mul_comm (m : ℝ) X₀⁻¹, ← mul_assoc, mul_inv_cancel₀ hX₀.ne', one_mul] at h2
    exact h2
  refine ⟨hharm_ex, ?_⟩
  -- Part 2: Pigeonhole on `s` smallest `x_r` + cyclic segment compounding + discrete convexity!
  intro s hs1 hsm hsΛ
  have : NeZero s := ⟨by omega⟩
  intro c₀ L_cap
  set M_cap : ℝ := ((m - s + 1 : ℕ) : ℝ) / (Λ - ((s - 1 : ℕ) : ℝ) / X₀)
  have hden_pos : 0 < Λ - ((s - 1 : ℕ) : ℝ) / X₀ := sub_pos.mpr hsΛ
  have hMcap_pos : 0 < M_cap := div_pos (Nat.cast_pos.mpr (by omega)) hden_pos
  -- Show there are at least `s` indices `r : Fin m` with `x r ≤ M_cap`!
  set Sgood : Finset (Fin m) := Finset.univ.filter fun r : Fin m => x r ≤ M_cap
  have hSgood_card : s ≤ Sgood.card := by
    by_contra hlt
    have hle : Sgood.card ≤ s - 1 := by omega
    set Sbad : Finset (Fin m) := Finset.univ.filter fun r : Fin m => ¬ (x r ≤ M_cap)
    have hpart : (Finset.univ : Finset (Fin m)) = Sgood ∪ Sbad := by
      ext r; simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint Sgood Sbad := by
      rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h2 h1
    have hcard_bad : Sbad.card = m - Sgood.card := by
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [← hpart, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    have hbad_ge : m - s + 1 ≤ Sbad.card := by omega
    have hsum_good : ∑ r ∈ Sgood, (x r)⁻¹ ≤ ((Sgood.card : ℕ) : ℝ) / X₀ := by
      calc ∑ r ∈ Sgood, (x r)⁻¹
          ≤ ∑ _r ∈ Sgood, X₀⁻¹ := Finset.sum_le_sum fun r _ => inv_anti₀ hX₀ (hx r)
        _ = ((Sgood.card : ℕ) : ℝ) / X₀ := by simp [div_eq_mul_inv]
    have hsum_bad : ∑ r ∈ Sbad, (x r)⁻¹ < ((Sbad.card : ℕ) : ℝ) / M_cap := by
      have hSbad_ne : Sbad.Nonempty := Finset.card_pos.mp (by omega)
      calc ∑ r ∈ Sbad, (x r)⁻¹
          < ∑ _r ∈ Sbad, M_cap⁻¹ :=
            Finset.sum_lt_sum_of_nonempty hSbad_ne fun r hr =>
              inv_strictAnti₀ hMcap_pos (lt_of_not_ge (Finset.mem_filter.mp hr).2)
        _ = ((Sbad.card : ℕ) : ℝ) / M_cap := by simp [div_eq_mul_inv]
    have htot : Λ < ((Sgood.card : ℕ) : ℝ) / X₀ + ((Sbad.card : ℕ) : ℝ) / M_cap := by
      have hsp : ∑ r : Fin m, (x r)⁻¹ = (∑ r ∈ Sgood, (x r)⁻¹) + (∑ r ∈ Sbad, (x r)⁻¹) := by
        conv_lhs => rw [hpart]
        exact Finset.sum_union hdisj
      linarith
    -- Check `Sgood.card / X₀ + Sbad.card / M_cap ≤ Λ`!
    -- Since `Λ - (s-1)/X₀ ≤ (m - s + 1)/X₀`, we have `X₀ ≤ M_cap`, so moving `a = (s - 1) - Sgood.card ≥ 0`
    -- terms from `1/M_cap` to `1/X₀` only INCREASES the RHS to `(s-1)/X₀ + (m - s + 1)/M_cap = Λ`!
    have hX₀_le_M : X₀ ≤ M_cap := by
      dsimp [M_cap]
      rw [le_div_iff₀ hden_pos]
      have hs_eq : ((m - s + 1 : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (by omega : m - s + 1 + (s - 1) = m)
      have hmul : X₀ * (Λ - ((s - 1 : ℕ) : ℝ) / X₀) = X₀ * Λ - ((s - 1 : ℕ) : ℝ) := by
        field_simp [hX₀.ne']
      linarith
    have hinv_le : M_cap⁻¹ ≤ X₀⁻¹ := inv_anti₀ hX₀ hX₀_le_M
    have hdiff_nn : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) - ((Sgood.card : ℕ) : ℝ) := by
      have : (Sgood.card : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hcard_eq : ((Sbad.card : ℕ) : ℝ) = ((m - s + 1 : ℕ) : ℝ) +
        (((s - 1 : ℕ) : ℝ) - ((Sgood.card : ℕ) : ℝ)) := by
      have hnat : Sbad.card + Sgood.card = (m - s + 1) + (s - 1) := by omega
      have hR : ((Sbad.card : ℕ) : ℝ) + ((Sgood.card : ℕ) : ℝ) =
          ((m - s + 1 : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hupper : ((Sgood.card : ℕ) : ℝ) / X₀ + ((Sbad.card : ℕ) : ℝ) / M_cap ≤ Λ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, hcard_eq]
      have hM_exact : ((m - s + 1 : ℕ) : ℝ) * M_cap⁻¹ = Λ - ((s - 1 : ℕ) : ℝ) / X₀ := by
        dsimp [M_cap]; field_simp [hden_pos.ne', (Nat.cast_ne_zero.mpr (by omega : m - s + 1 ≠ 0) : ((m - s + 1 : ℕ) : ℝ) ≠ 0)]
      have hbound : (((s - 1 : ℕ) : ℝ) - ((Sgood.card : ℕ) : ℝ)) * M_cap⁻¹ ≤
          (((s - 1 : ℕ) : ℝ) - ((Sgood.card : ℕ) : ℝ)) * X₀⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le hdiff_nn
      have hsumX : ((Sgood.card : ℕ) : ℝ) * X₀⁻¹ +
          (((s - 1 : ℕ) : ℝ) - ((Sgood.card : ℕ) : ℝ)) * X₀⁻¹ = ((s - 1 : ℕ) : ℝ) / X₀ := by
        rw [div_eq_mul_inv]; ring
      linarith
    linarith
  -- Choose an exact `s`-element subset `S ⊆ Sgood` where every `r ∈ S` satisfies `L r ≤ L_cap`.
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hSgood_card
  have hS_cap : ∀ r ∈ S, L r ≤ L_cap := by
    intro r hr
    have hxr : x r ≤ M_cap := (Finset.mem_filter.mp (hS_sub hr)).2
    have hx_pos : 0 < x r := lt_of_lt_of_le hX₀ (hx r)
    have hlog_le : Real.logb 2 (x r) ≤ Real.logb 2 M_cap :=
      Real.logb_le_logb_of_le (by norm_num) hx_pos hxr
    exact (hLlog r).trans (hlog_le.trans (le_max_right c₀ _))
  -- Order `S` via `S.orderEmbOfFin hS_card : Fin s ↪o Fin m` and shift cyclically so `emb 0` sits at `0`.
  let emb : Fin s ↪o Fin m := S.orderEmbOfFin hS_card
  set r₀ : ℕ := (emb ⟨0, by omega⟩).val
  -- Define shifted positions `p : Fin s → ℕ` with `0 = p 0 < p 1 < ... < p (s - 1) < m`.
  let p : Fin s → ℕ := fun i => (emb i).val - r₀
  have hp_mono : StrictMono p := by
    intro i j hij
    have hlt : (emb i).val < (emb j).val := emb.strictMono hij
    have hge : r₀ ≤ (emb i).val := emb.monotone (Fin.zero_le i)
    dsimp [p]; omega
  have hp0 : p ⟨0, by omega⟩ = 0 := by dsimp [p, r₀]; omega
  have hp_lt : ∀ i : Fin s, p i < m := fun i => by
    dsimp [p]; have := (emb i).isLt; omega
  -- Define positive segment lengths `c : Fin s → ℕ` summing to `m`.
  let segLen : Fin s → ℕ := fun i =>
    if h : i.val + 1 < s then p ⟨i.val + 1, h⟩ - p i else m - p i
  have hseg_pos : ∀ i : Fin s, 1 ≤ segLen i := by
    intro i; dsimp [segLen]
    split_ifs with h
    · have := hp_mono (show i < ⟨i.val + 1, h⟩ by simp [Fin.lt_def])
      omega
    · have := hp_lt i; omega
  have hseg_sum : ∑ i : Fin s, segLen i = m := by
    -- Telescope `∑_{i < k} segLen i = p k` for `k < s`, and `m` for `k = s`.
    have hpref : ∀ (n : ℕ) (hn : n ≤ s),
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < n), segLen i =
          if h : n < s then p ⟨n, h⟩ else m := by
      intro n
      induction n with
      | zero =>
        intro _
        have hemp : Finset.univ.filter (fun i : Fin s => i.val < 0) = ∅ := by ext i; simp
        rw [hemp, Finset.sum_empty]
        simp only [show 0 < s by omega, ↓reduceDIte]
        exact hp0.symm
      | succ n ih =>
        intro hn
        have hpart : Finset.univ.filter (fun i : Fin s => i.val < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun i : Fin s => i.val < n)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨n, by omega⟩ : Fin s) ∉ Finset.univ.filter (fun i : Fin s => i.val < n) := by
          simp
        rw [hpart, Finset.sum_insert hnot, ih (by omega)]
        simp only [show n < s by omega, ↓reduceDIte]
        dsimp [segLen]
        by_cases hn1 : n + 1 < s
        · simp only [hn1, ↓reduceDIte]
          have hlt := hp_mono (show (⟨n, by omega⟩ : Fin s) < ⟨n + 1, hn1⟩ by simp [Fin.lt_def])
          omega
        · simp only [hn1, ↓reduceDIte]
          have hlt := hp_lt ⟨n, by omega⟩
          omega
    have hfull := hpref s le_rfl
    have hall : Finset.univ.filter (fun i : Fin s => i.val < s) = Finset.univ := by
      ext i; simp
    rw [hall] at hfull
    simpa [lt_irrefl] using hfull
  -- Step-by-step compounding bound along any cyclic chain starting from `r ∈ S`:
  have hchain : ∀ (r : Fin m) (hr : r ∈ S) (j : ℕ),
      L ⟨(r.val + j) % m, Nat.mod_lt _ (by omega)⟩ - c₀ ≤ θ ^ j * (L_cap - c₀) := by
    intro r hr j
    induction j with
    | zero =>
      simp only [add_zero, Nat.mod_eq_of_lt r.isLt, Fin.eta, pow_zero, one_mul]
      linarith [hS_cap r hr]
    | succ j ih =>
      set rj : Fin m := ⟨(r.val + j) % m, Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨(r.val + (j + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(rj.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp [rj]; rw [Nat.mod_add_mod, add_assoc]
      rw [hidx]
      have hstep := hComp rj
      have hc0_eq : θ * c₀ - 1 = c₀ := by
        dsimp [c₀]; field_simp [(sub_pos.mpr hθ).ne']; ring
      have hsub : L ⟨(rj.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - c₀ ≤ θ * (L rj - c₀) := by
        linarith
      calc L ⟨(rj.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - c₀
          ≤ θ * (L rj - c₀) := hsub
        _ ≤ θ * (θ ^ j * (L_cap - c₀)) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = θ ^ (j + 1) * (L_cap - c₀) := by rw [pow_succ']; ring
  -- Bound each segment sum `∑_{j < segLen i} L((emb i + j) mod m)`.
  have hseg_bd : ∀ i : Fin s,
      ∑ j ∈ Finset.range (segLen i),
        L ⟨((emb i).val + j) % m, Nat.mod_lt _ (by omega)⟩ ≤
      ((θ ^ segLen i - 1) / (θ - 1)) * (L_cap - c₀) + (segLen i : ℝ) * c₀ := by
    intro i
    have hmem : emb i ∈ S := S.orderEmbOfFin_mem hS_card i
    have hpt : ∀ j ∈ Finset.range (segLen i),
        L ⟨((emb i).val + j) % m, Nat.mod_lt _ (by omega)⟩ ≤ θ ^ j * (L_cap - c₀) + c₀ := fun j _ => by
      linarith [hchain (emb i) hmem j]
    calc ∑ j ∈ Finset.range (segLen i),
          L ⟨((emb i).val + j) % m, Nat.mod_lt _ (by omega)⟩
        ≤ ∑ j ∈ Finset.range (segLen i), (θ ^ j * (L_cap - c₀) + c₀) := Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range (segLen i), θ ^ j) * (L_cap - c₀) + (segLen i : ℝ) * c₀ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((θ ^ segLen i - 1) / (θ - 1)) * (L_cap - c₀) + (segLen i : ℝ) * c₀ := by
          have hgeom := mul_geom_sum θ (segLen i)
          have hsum : ∑ j ∈ Finset.range (segLen i), θ ^ j = (θ ^ segLen i - 1) / (θ - 1) := by
            rw [eq_div_iff (sub_pos.mpr hθ).ne', mul_comm]; exact hgeom
          rw [hsum]
  -- Partition `∑ r : Fin m, L r` across the `s` segments!
  have hL_part : ∑ r : Fin m, L r =
      ∑ i : Fin s, ∑ j ∈ Finset.range (segLen i),
        L ⟨((emb i).val + j) % m, Nat.mod_lt _ (by omega)⟩ := by
    -- Reindex `r : Fin m` as `(r₀ + t) % m` for `t ∈ range m`, then partition `range m` into `[p i, p i + segLen i)`.
    have hcyc : ∑ r : Fin m, L r =
        ∑ t ∈ Finset.range m, L ⟨(r₀ + t) % m, Nat.mod_lt _ (by omega)⟩ := by
      refine Finset.sum_bij (fun r _ => (r.val + m - r₀) % m) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro r₁ _ r₂ _ heq
        have hr₀ : r₀ < m := (emb ⟨0, by omega⟩).isLt
        have h1 : r₁.val < m := r₁.isLt
        have h2 : r₂.val < m := r₂.isLt
        have hmod : (r₁.val + m - r₀) % m = (r₂.val + m - r₀) % m := heq
        by_cases c1 : r₀ ≤ r₁.val <;> by_cases c2 : r₀ ≤ r₂.val
        · have e1 : (r₁.val + m - r₀) % m = r₁.val - r₀ := by
            rw [show r₁.val + m - r₀ = (r₁.val - r₀) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          have e2 : (r₂.val + m - r₀) % m = r₂.val - r₀ := by
            rw [show r₂.val + m - r₀ = (r₂.val - r₀) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [e1, e2] at hmod; exact Fin.ext (by omega)
        · have e1 : (r₁.val + m - r₀) % m = r₁.val - r₀ := by
            rw [show r₁.val + m - r₀ = (r₁.val - r₀) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          have e2 : (r₂.val + m - r₀) % m = r₂.val + m - r₀ := Nat.mod_eq_of_lt (by omega)
          rw [e1, e2] at hmod; omega
        · have e1 : (r₁.val + m - r₀) % m = r₁.val + m - r₀ := Nat.mod_eq_of_lt (by omega)
          have e2 : (r₂.val + m - r₀) % m = r₂.val - r₀ := by
            rw [show r₂.val + m - r₀ = (r₂.val - r₀) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [e1, e2] at hmod; omega
        · have e1 : (r₁.val + m - r₀) % m = r₁.val + m - r₀ := Nat.mod_eq_of_lt (by omega)
          have e2 : (r₂.val + m - r₀) % m = r₂.val + m - r₀ := Nat.mod_eq_of_lt (by omega)
          rw [e1, e2] at hmod; exact Fin.ext (by omega)
      · intro t ht
        have ht_lt : t < m := Finset.mem_range.mp ht
        refine ⟨⟨(r₀ + t) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        have hr₀ : r₀ < m := (emb ⟨0, by omega⟩).isLt
        by_cases hsum : r₀ + t < m
        · rw [Nat.mod_eq_of_lt hsum, show r₀ + t + m - r₀ = t + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
        · have hmod_sub : (r₀ + t) % m = r₀ + t - m := by
            have h1 : r₀ + t = (r₀ + t - m) + m := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_sub, show r₀ + t - m + m - r₀ = t by omega, Nat.mod_eq_of_lt ht_lt]
      · intro r _
        congr 1; ext
        dsimp only
        have hr₀ : r₀ < m := (emb ⟨0, by omega⟩).isLt
        have hr : r.val < m := r.isLt
        by_cases hc : r₀ ≤ r.val
        · have h1 : (r.val + m - r₀) % m = r.val - r₀ := by
            rw [show r.val + m - r₀ = (r.val - r₀) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [h1, show r₀ + (r.val - r₀) = r.val by omega, Nat.mod_eq_of_lt hr]
        · have h1 : (r.val + m - r₀) % m = r.val + m - r₀ := Nat.mod_eq_of_lt (by omega)
          rw [h1, show r₀ + (r.val + m - r₀) = r.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [hcyc]
    -- Partition `Finset.range m` by `i : Fin s ↦ Finset.Ico (p i) (p i + segLen i)`.
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s))
        (fun i => Finset.Ico (p i) (p i + segLen i)) := by
      intro i _ j _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t hti htj
      simp only [Finset.mem_Ico] at hti htj
      have hnext : ∀ a b : Fin s, a < b → p a + segLen a ≤ p b := by
        intro a b hab
        have ha1 : a.val + 1 < s := by have := b.isLt; have : a.val < b.val := hab; omega
        have hseg : p a + segLen a = p ⟨a.val + 1, ha1⟩ := by
          dsimp [segLen]; simp only [ha1, ↓reduceDIte]
          have hlt := hp_mono (show a < ⟨a.val + 1, ha1⟩ by simp [Fin.lt_def])
          omega
        rw [hseg]
        exact hp_mono.monotone (show (⟨a.val + 1, ha1⟩ : Fin s) ≤ b by simp [Fin.le_def]; exact hab)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hnext i j hlt; omega
      · have := hnext j i hgt; omega
    have hcover : Finset.univ.biUnion (fun i : Fin s => Finset.Ico (p i) (p i + segLen i)) =
        Finset.range m := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨i, _, ht2⟩
        dsimp [segLen] at ht2
        split_ifs at ht2 with h
        · have := hp_lt ⟨i.val + 1, h⟩
          have hlt := hp_mono (show i < ⟨i.val + 1, h⟩ by simp [Fin.lt_def])
          omega
        · have := hp_lt i; omega
      · intro htm
        have hne : (Finset.univ.filter fun i : Fin s => p i ≤ t).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp0]; omega⟩⟩
        set iMax : Fin s := (Finset.univ.filter fun i : Fin s => p i ≤ t).max' hne
        have hi_le : p iMax ≤ t := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        refine ⟨iMax, hi_le, ?_⟩
        dsimp [segLen]
        split_ifs with h
        · have hgt : t < p ⟨iMax.val + 1, h⟩ := by
            by_contra hle
            have hmem : (⟨iMax.val + 1, h⟩ : Fin s) ∈ Finset.univ.filter (fun i : Fin s => p i ≤ t) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
            have hle_max := Finset.le_max' _ _ hmem
            have : iMax.val + 1 ≤ iMax.val := hle_max
            omega
          omega
        · omega
    rw [← hcover, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_bij (fun t _ => t - p i) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
    · intro j hj; refine ⟨p i + j, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro t ht
      have hge : p i ≤ t := (Finset.mem_Ico.mp ht).1
      have hge0 : r₀ ≤ (emb i).val := emb.monotone (Fin.zero_le i)
      have hpi : p i = (emb i).val - r₀ := rfl
      congr 1; ext
      dsimp only; congr 1; omega
  -- Combine segment bounds with discrete convexity `∑ (θ^{segLen i} - 1) ≤ (s-1)(θ-1) + (θ^{m-s+1} - 1)`!
  have hconv : ∑ i : Fin s, (θ ^ segLen i - 1) ≤
      ((s - 1 : ℕ) : ℝ) * (θ - 1) + (θ ^ (m - s + 1) - 1) := by
    let d : Fin s → ℕ := fun i => segLen i - 1
    have hd_sum : ∑ i : Fin s, d i = m - s := by
      have h1 : ∑ i : Fin s, (d i + 1) = m := by
        rw [← hseg_sum]
        refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hseg_pos i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at h1
      omega
    have hpow_le := pow_sub_one_sum_le_pow_sum_sub_one hθ.le d
    rw [hd_sum] at hpow_le
    have hmul := mul_le_mul_of_nonneg_left hpow_le (by linarith : (0 : ℝ) ≤ θ)
    rw [Finset.mul_sum] at hmul
    have hlhs : ∑ i : Fin s, θ * (θ ^ d i - 1) =
        (∑ i : Fin s, (θ ^ segLen i - 1)) - (s : ℝ) * (θ - 1) := by
      have hpt : ∀ i : Fin s, θ * (θ ^ d i - 1) = (θ ^ segLen i - 1) - (θ - 1) := fun i => by
        have : θ * θ ^ d i = θ ^ segLen i := by
          rw [← pow_succ', show d i + 1 = segLen i from Nat.sub_add_cancel (hseg_pos i)]
        linarith
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrhs : θ * (θ ^ (m - s) - 1) = (θ ^ (m - s + 1) - 1) - (θ - 1) := by
      have : θ * θ ^ (m - s) = θ ^ (m - s + 1) := by rw [← pow_succ']
      linarith
    have hs_cast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast Nat.sub_add_cancel hs1
    nlinarith
  have hLcap_ge : 0 ≤ L_cap - c₀ := sub_nonneg.mpr (le_max_left c₀ _)
  calc ∑ r : Fin m, k r
      ≤ ∑ r : Fin m, L r := Finset.sum_le_sum fun r _ => hk r
    _ = ∑ i : Fin s, ∑ j ∈ Finset.range (segLen i),
          L ⟨((emb i).val + j) % m, Nat.mod_lt _ (by omega)⟩ := hL_part
    _ ≤ ∑ i : Fin s, (((θ ^ segLen i - 1) / (θ - 1)) * (L_cap - c₀) + (segLen i : ℝ) * c₀) :=
        Finset.sum_le_sum fun i _ => hseg_bd i
    _ = ((∑ i : Fin s, (θ ^ segLen i - 1)) / (θ - 1)) * (L_cap - c₀) + (m : ℝ) * c₀ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
        have hcast : (∑ i : Fin s, (segLen i : ℝ)) = (m : ℝ) := by exact_mod_cast hseg_sum
        rw [hcast]
    _ ≤ ((((s - 1 : ℕ) : ℝ) * (θ - 1) + (θ ^ (m - s + 1) - 1)) / (θ - 1)) * (L_cap - c₀) +
          (m : ℝ) * c₀ := by
        have hterm := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hconv (sub_pos.mpr hθ).le) hLcap_ge
        linarith
    _ = ((s - 1 : ℕ) : ℝ) * L_cap +
        ((θ ^ (m - s + 1) - 1) / (θ - 1)) * (L_cap - c₀) +
        ((m - s + 1 : ℕ) : ℝ) * c₀ := by
        have hm_eq : ((s - 1 : ℕ) : ℝ) + ((m - s + 1 : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast (by omega : s - 1 + (m - s + 1) = m)
        rw [← hm_eq]
        field_simp [(sub_pos.mpr hθ).ne']
        ring

end Pillar3PKZeroSumAndRMCircuitPinch

/-! ============================================================================================
## AXIOM AUDIT (ALL 17 TOP-LEVEL PUBLIC THEOREMS)
============================================================================================ -/

#print axioms theorem_sol_product_martingale_and_antipodal_symmetry
#print axioms theorem_sol_supermartingale_qv_elementary_ineq
#print axioms theorem_sol_supermartingale_qv_bridge
#print axioms theorem_sol_lebesgue_lyapunov_exact
#print axioms theorem_sol_Lblock_L1_variance_identity
#print axioms theorem_sol_w_n_parity_half_density_exact
#print axioms theorem_sol_first_bit_recurrence_B
#print axioms theorem_sol_3adic_triangle_cancellation
#print axioms theorem_sol_3lacunary_subgaussian_mgf
#print axioms theorem_sol_convex_mixture_barrier
#print axioms theorem_thin_climb_2adic_injectivity
#print axioms theorem_thin_climb_posthorizon_bit_bijection
#print axioms theorem_thin_climb_odd_parseval_exact
#print axioms theorem_thin_climb_unconditional_L2_tv_mixing
#print axioms theorem_bezout_2adic_3adic_reciprocity
#print axioms theorem_pk_full_period_zero_sum
#print axioms theorem_rm_harmonic_affine_circuit_pinch

end Collatz.Wave264.SupermartingaleQVBridgeAndThinSliceMixing
