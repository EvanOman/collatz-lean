import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion

/-!
# Wave 263 — True-`G_∞` `SOL` Uniform Hölder Scalar Concentration Bridge,
# Exact Perron–Frobenius Invariance, `2`-Adic `×3` Projection & Bit-Run Repulsion,
# `K`-Step Martingale Orthogonality, Rigid-Monotone Carry Bounds, & Exact `2`-Adic
# Causal Light-Cone Rigidity on Frozen `Collatz.Theory.syrIter`

This standalone module (`Collatz.Wave263.UniformHolderScalarBridgeAndLightConeRigidity`)
formalizes 100% unconditionally (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms, zero floating-point grid bins, standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` only):

1. **Pillar 1 — True-`G_∞` `SOL` Uniform Hölder Bridge, Perron–Frobenius Invariance, & Exact Discrete Identities:**
   - `theorem_sol_2adic_injectivity`: exact `2`-adic injectivity of `solE n` on fixed-weight walks.
   - `theorem_sol_2adic_difference_isometry`: exact `2`-adic difference isometry `(1.2)`.
   - `theorem_sol_F2_le_one`: uniform `L^2` normalization bound `solF2 n u α ≤ 1`.
   - `theorem_sol_Z_moment_uniform_bound`: subadditive `Z_n` moment bound `E[Z_n^s] ≤ C_s(u)`
     whenever `ρ_u(s) = q_u 2^{-s} + p_u (3/2)^s < 1`.
   - `theorem_sol_Z_moment_unit_half`: concrete instantiation at `‖u‖ = 1, s = 1/2`.
   - `theorem_sol_uniform_holder_continuity`: `n`-uniform Hölder continuity `(1.3)` of `F_n^{(2)}(α)`.
   - `theorem_sol_sup_to_haar_scalar_bridge` & `theorem_sol_sup_to_haar_unit_half`:
     exact `sup_α`-to-Haar scalar concentration bridge `(1.4)`.
   - `theorem_sol_perron_frobenius_T2_invariance`: exact real-space Perron–Frobenius identity `(1.5)`.
   - `theorem_sol_3adic_shift_Kk_mod3`: exact arithmetic shift congruence `K_k ≡ -(-1)^L (mod 3)` and `3 ∤ K_k`.
   - `theorem_sol_2adic_suffix_dvd_iff` & `theorem_sol_2adic_suffix_annihilation_rg`:
     exact `2`-adic suffix-annihilation RG identity `(3.2)`.
   - `theorem_sol_blockOp_step_recurrence` & `theorem_sol_L3_exact_flatness_witness`:
     exact 1-step transfer recurrence and zero-float `L = 3, u = 1` flatness `‖B_3(r/8)(i^s)‖_2^2 = 32`.

2. **Pillar 2 — `2`-Adic `×3` Projection, Pairwise Bit-Run Repulsion, ABC Radical Bound, & `K`-Step Martingale Orthogonality:**
   - `theorem_exact_2adic_times3_projection_identity` & `theorem_exact_2adic_projection_error_bound`:
     exact identity `((2^{-S}) mod 3^M)/3^M = ((-3^{-M}) mod 2^S)/2^S + 1/(2^S 3^M)`.
   - `theorem_bitrun_same_run_island`, `theorem_unconditional_pairwise_bitrun_repulsion`, &
     `theorem_unconditional_pairwise_bitrun_repulsion_log2`:
     unconditional pairwise bit-run repulsion (integer and exact `log_2` forms).
   - `theorem_bitrun_exact_zero_eps_abc_radical`: exact coprime ABC triple `A + 1 = C` with
     `rad(A C) ≤ (3 / d) * (C / 2^R)`.
   - `theorem_2adic_Kstep_martingale_orthogonality` & `theorem_2adic_Kstep_martingale_L2_identity`:
     exact zero cross-correlation of distinct `K`-step parity paths averaged over all `2^{D-1}` residues.

3. **Pillar 3 — Rigid-Monotone Positive Carry Bounds & Exact `2`-Adic Causal Light-Cone on Frozen `Collatz.Theory.syrIter`:**
   - `theorem_monotone_carry_Q_min_exact` & `theorem_monotone_carry_Q_max_exact`:
     exact sharp bounds `3^K - 2^K ≤ Q(A) ≤ 3^{K-1} + 2^{S-K+1}(3^{K-1} - 2^{K-1})` with exact attainment.
   - `theorem_sharp_2adic_causal_lightcone_invariance_and_wedge` & `theorem_sharp_2adic_lightcone_xor_wedge`:
     exact `2`-adic light-cone path invariance and linear wedge `2^{S_T}(x'_T - x_T) = ± 3^T 2^b`
     directly on frozen `Collatz.Theory.syrIter` / `syrPath`.
   - `theorem_sharp_2adic_causal_lightcone_deterministic_flip` &
     `theorem_sharp_2adic_causal_lightcone_exact_impact_direction`:
     100% deterministic valuation flip at the exact impact step `T^*`.
   - `theorem_syrIter_mod3_parity_law`: exact `3 ∣ (syrIter k x + 1) ↔ syrExp (syrIter (k-1) x) % 2 = 1`
     and `3 ∣ (syrIter k x - 1) ↔ syrExp (syrIter (k-1) x) % 2 = 0` on frozen `Collatz.Theory.syrIter`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 400000

namespace Collatz.Wave263.UniformHolderScalarBridgeAndLightConeRigidity

open scoped BigOperators
open Classical
open Collatz.Theory
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman (eQ syrHat)
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
open Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov
open Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion

/-! ============================================================================================
## SHARED COMPLEX CHARACTER, REAL ANALYSIS, & BINARY WALK HELPERS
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

private lemma norm_sq_eReal_sub (x y : ℝ) :
    ‖eReal x - eReal y‖ ^ 2 = 4 * Real.sin (Real.pi * (x - y)) ^ 2 := by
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
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hcos_sub : Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) +
      Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) =
      Real.cos (2 * Real.pi * (x - y)) := by
    rw [show 2 * Real.pi * (x - y) = 2 * Real.pi * x - 2 * Real.pi * y by ring, Real.cos_sub]
  have hdouble : Real.cos (2 * Real.pi * (x - y)) = 1 - 2 * Real.sin (Real.pi * (x - y)) ^ 2 := by
    rw [show 2 * Real.pi * (x - y) = 2 * (Real.pi * (x - y)) by ring, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * (x - y))
    linarith
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
  nlinarith

private lemma rpow_add_le_add_rpow_of_le_one {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (a + b) ^ s ≤ a ^ s + b ^ s := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hs0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hs0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb_le : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have ha_ge : a / (a + b) ≤ (a / (a + b)) ^ s := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab) ha_le hs1
    simpa [Real.rpow_one] using h1
  have hb_ge : b / (a + b) ≤ (b / (a + b)) ^ s := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab) hb_le hs1
    simpa [Real.rpow_one] using h1
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ s + (b / (a + b)) ^ s := by
    have hfrac : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  rw [Real.div_rpow ha_pos.le hab.le, Real.div_rpow hb_pos.le hab.le] at hsum
  have hpow_pos : 0 < (a + b) ^ s := Real.rpow_pos_of_pos hab s
  have hmul := mul_le_mul_of_nonneg_right hsum hpow_pos.le
  rw [one_mul, add_mul, div_mul_cancel₀ _ hpow_pos.ne', div_mul_cancel₀ _ hpow_pos.ne'] at hmul
  exact hmul

private lemma sin_sq_le_abs_rpow (x : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Real.sin x ^ 2 ≤ |x| ^ s := by
  by_cases hx : 1 ≤ |x|
  · have h1 : Real.sin x ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq x
      nlinarith [sq_nonneg (Real.cos x)]
    have h2 : (1 : ℝ) ≤ |x| ^ s := Real.one_le_rpow hx hs0.le
    exact h1.trans h2
  · have hxlt : |x| < 1 := not_le.mp hx
    rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
    · have hx0 : x = 0 := abs_eq_zero.mp h0.symm
      subst hx0
      simp [Real.zero_rpow hs0.ne']
    · have hsin : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
      have hsq : Real.sin x ^ 2 ≤ |x| ^ 2 := by
        rw [← sq_abs (Real.sin x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have hle1 : |x| ^ 2 ≤ |x| := by nlinarith
      have hle_s : |x| ≤ |x| ^ s := by
        have := Real.rpow_le_rpow_of_exponent_ge hpos hxlt.le hs1
        simpa [Real.rpow_one] using this
      exact hsq.trans (hle1.trans hle_s)

private lemma cauchy_schwarz_finset {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ S, f i * g i) ^ 2 ≤ (∑ i ∈ S, f i ^ 2) * (∑ i ∈ S, g i ^ 2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq S f g

private lemma abs_sqrt_sum_sub_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    |Real.sqrt (∑ i ∈ S, ‖a i‖ ^ 2) - Real.sqrt (∑ i ∈ S, ‖b i‖ ^ 2)| ≤
      Real.sqrt (∑ i ∈ S, ‖a i - b i‖ ^ 2) := by
  have htri : ∀ x y : ι → ℂ,
      Real.sqrt (∑ i ∈ S, ‖x i‖ ^ 2) ≤
        Real.sqrt (∑ i ∈ S, ‖y i‖ ^ 2) + Real.sqrt (∑ i ∈ S, ‖x i - y i‖ ^ 2) := by
    intro x y
    have hnn1 : 0 ≤ ∑ i ∈ S, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i ∈ S, ‖x i - y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs := cauchy_schwarz_finset S (fun i => ‖y i‖) (fun i => ‖x i - y i‖)
    have hprod : ∑ i ∈ S, ‖y i‖ * ‖x i - y i‖ ≤
        Real.sqrt (∑ i ∈ S, ‖y i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖x i - y i‖ ^ 2) := by
      have hnn_sum : 0 ≤ ∑ i ∈ S, ‖y i‖ * ‖x i - y i‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_mul hnn1]
      exact Real.le_sqrt_of_sq_le hcs
    have hsq : ∑ i ∈ S, ‖x i‖ ^ 2 ≤
        (Real.sqrt (∑ i ∈ S, ‖y i‖ ^ 2) + Real.sqrt (∑ i ∈ S, ‖x i - y i‖ ^ 2)) ^ 2 := by
      have hpt : ∀ i ∈ S, ‖x i‖ ^ 2 ≤ ‖y i‖ ^ 2 + 2 * (‖y i‖ * ‖x i - y i‖) + ‖x i - y i‖ ^ 2 := by
        intro i _
        have ht : ‖x i‖ ≤ ‖y i‖ + ‖x i - y i‖ := by
          have := norm_add_le (y i) (x i - y i)
          simpa [add_sub_cancel] using this
        have hsq' := pow_le_pow_left₀ (norm_nonneg _) ht 2
        linarith
      calc ∑ i ∈ S, ‖x i‖ ^ 2
          ≤ ∑ i ∈ S, (‖y i‖ ^ 2 + 2 * (‖y i‖ * ‖x i - y i‖) + ‖x i - y i‖ ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (∑ i ∈ S, ‖y i‖ ^ 2) + 2 * (∑ i ∈ S, ‖y i‖ * ‖x i - y i‖) + (∑ i ∈ S, ‖x i - y i‖ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (∑ i ∈ S, ‖y i‖ ^ 2) +
              2 * (Real.sqrt (∑ i ∈ S, ‖y i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖x i - y i‖ ^ 2)) +
              (∑ i ∈ S, ‖x i - y i‖ ^ 2) := by linarith
        _ = (Real.sqrt (∑ i ∈ S, ‖y i‖ ^ 2) + Real.sqrt (∑ i ∈ S, ‖x i - y i‖ ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
            ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  rw [abs_le]
  have h1 := htri a b
  have h2 := htri b a
  have hsym : ∑ i ∈ S, ‖b i - a i‖ ^ 2 = ∑ i ∈ S, ‖a i - b i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
  rw [hsym] at h2
  constructor <;> linarith

/-- Split `w : Fin (n + 1) → Bool` by its last coordinate `Fin.last n`. -/
private def walkInit {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => w i.castSucc

/-- Split `w : Fin (n + 1) → Bool` by its first coordinate `0`. -/
private def walkTail {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => w i.succ

/-- Append a last bit `b` to `w : Fin n → Bool`. -/
private def walkSnoc {n : ℕ} (w : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc w b

/-- Prepend a first bit `b` to `w : Fin n → Bool`. -/
private def walkCons {n : ℕ} (b : Bool) (w : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons b w

private lemma solPrefixCount_castSucc {n : ℕ} (w : Fin (n + 1) → Bool) (a : Fin n) :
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

private lemma solPrefixCount_last {n : ℕ} (w : Fin (n + 1) → Bool) :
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

private lemma solWeight_snoc_decomp {n : ℕ} (w : Fin (n + 1) → Bool) :
    solWeight w = solWeight (walkInit w) + (if w (Fin.last n) = true then 1 else 0) := by
  unfold solWeight walkInit
  have hcard : ∀ (S : Finset (Fin (n + 1))), S.card = ∑ a : Fin (n + 1), if a ∈ S then 1 else 0 :=
    fun S => by simp
  have hcard' : ∀ (S : Finset (Fin n)), S.card = ∑ a : Fin n, if a ∈ S then 1 else 0 :=
    fun S => by simp
  rw [hcard, hcard', Fin.sum_univ_castSucc]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma solE_snoc_decomp {n : ℕ} (w : Fin (n + 1) → Bool) :
    solE (n + 1) w = 2 * solE n (walkInit w) +
      if w (Fin.last n) = true then 3 ^ solWeight (walkInit w) else 0 := by
  unfold solE
  rw [Fin.sum_univ_castSucc]
  have hlast : (if w (Fin.last n) = true then
      2 ^ (n + 1 - 1 - (Fin.last n).val) * 3 ^ solPrefixCount w (Fin.last n) else 0) =
      if w (Fin.last n) = true then 3 ^ solWeight (walkInit w) else 0 := by
    simp [solPrefixCount_last]
  have hpref : ∑ a : Fin n,
      (if w a.castSucc = true then
        2 ^ (n + 1 - 1 - a.castSucc.val) * 3 ^ solPrefixCount w a.castSucc else 0) =
      2 * ∑ a : Fin n,
        (if walkInit w a = true then 2 ^ (n - 1 - a.val) * 3 ^ solPrefixCount (walkInit w) a else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [solPrefixCount_castSucc]
    by_cases hwa : w a.castSucc = true
    · have hwa' : walkInit w a = true := hwa
      simp only [hwa, hwa', ↓reduceIte, Fin.val_castSucc]
      have hexp : n + 1 - 1 - a.val = (n - 1 - a.val) + 1 := by omega
      rw [hexp, pow_succ]; ring
    · have hwa' : walkInit w a ≠ true := hwa
      simp [hwa, hwa']
  rw [hlast, hpref]

private lemma solPrefixCount_succ {n : ℕ} (w : Fin (n + 1) → Bool) (a : Fin n) :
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

private lemma solWeight_cons_decomp {n : ℕ} (w : Fin (n + 1) → Bool) :
    solWeight w = (if w 0 = true then 1 else 0) + solWeight (walkTail w) := by
  unfold solWeight walkTail
  have hcard : ∀ (S : Finset (Fin (n + 1))), S.card = ∑ a : Fin (n + 1), if a ∈ S then 1 else 0 :=
    fun S => by simp
  have hcard' : ∀ (S : Finset (Fin n)), S.card = ∑ a : Fin n, if a ∈ S then 1 else 0 :=
    fun S => by simp
  rw [hcard, hcard', Fin.sum_univ_succ]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma solE_cons_decomp {n : ℕ} (w : Fin (n + 1) → Bool) :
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
    rw [solPrefixCount_succ, hw0]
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
    rw [solPrefixCount_succ]
    by_cases hwa : w a.succ = true
    · have hwa' : walkTail w a = true := hwa
      simp only [hw0f, Bool.false_eq_true, hwa, hwa', ↓reduceIte, add_zero, Fin.val_succ, Nat.add_sub_cancel]
      have hexp : n - (a.val + 1) = n - 1 - a.val := by omega
      rw [hexp]
    · have hwa' : walkTail w a ≠ true := hwa
      simp [hwa, hwa']

private lemma walkInit_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    walkInit (walkSnoc w b) = w := by
  ext i; simp [walkInit, walkSnoc, Fin.snoc_castSucc]

private lemma walkSnoc_last {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    walkSnoc w b (Fin.last n) = b := by
  simp [walkSnoc, Fin.snoc_last]

private lemma walkTail_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    walkTail (walkCons b w) = w := by
  ext i; simp [walkTail, walkCons]

private lemma walkCons_zero {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    walkCons b w 0 = b := by
  simp [walkCons]

private lemma walk_eq_snoc {n : ℕ} (w : Fin (n + 1) → Bool) :
    w = walkSnoc (walkInit w) (w (Fin.last n)) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [walkSnoc]
  · intro j; simp [walkSnoc, walkInit]

private lemma walk_eq_cons {n : ℕ} (w : Fin (n + 1) → Bool) :
    w = walkCons (w 0) (walkTail w) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [walkCons]
  · intro j; simp [walkCons, walkTail]

private lemma sum_walks_cons {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → α) :
    ∑ w : Fin (n + 1) → Bool, f w =
      (∑ w' : Fin n → Bool, f (walkCons false w')) +
      (∑ w' : Fin n → Bool, f (walkCons true w')) := by
  have hpart : (Finset.univ : Finset (Fin (n + 1) → Bool)) =
      (Finset.univ.filter (fun w : Fin (n + 1) → Bool => w 0 = false)) ∪
      (Finset.univ.filter (fun w : Fin (n + 1) → Bool => w 0 = true)) := by
    ext w; cases w 0 <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter (fun w : Fin (n + 1) → Bool => w 0 = false))
      (Finset.univ.filter (fun w : Fin (n + 1) → Bool => w 0 = true)) := by
    rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; cases h2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun w _ => walkTail w) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ 0 = false := (Finset.mem_filter.mp hw₁).2
      have h2 : w₂ 0 = false := (Finset.mem_filter.mp hw₂).2
      rw [walk_eq_cons w₁, walk_eq_cons w₂, h1, h2, heq]
    · intro w' _
      exact ⟨walkCons false w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, walkCons_zero _ _⟩,
        walkTail_cons _ _⟩
    · intro w hw
      have h0 : w 0 = false := (Finset.mem_filter.mp hw).2
      conv_lhs => rw [walk_eq_cons w, h0]
  · refine Finset.sum_bij (fun w _ => walkTail w) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ 0 = true := (Finset.mem_filter.mp hw₁).2
      have h2 : w₂ 0 = true := (Finset.mem_filter.mp hw₂).2
      rw [walk_eq_cons w₁, walk_eq_cons w₂, h1, h2, heq]
    · intro w' _
      exact ⟨walkCons true w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, walkCons_zero _ _⟩,
        walkTail_cons _ _⟩
    · intro w hw
      have h0 : w 0 = true := (Finset.mem_filter.mp hw).2
      conv_lhs => rw [walk_eq_cons w, h0]

end SharedHelpers

/-! ============================================================================================
## PILLAR 1: True-`G_∞` `SOL` Uniform Hölder Bridge, Perron–Frobenius Invariance,
## & Exact Discrete Identities (`Wave 262C` Theorems 1–3)
============================================================================================ -/

section Pillar1SOLHolderAndPerronFrobenius

/-- Normalized binary walk frequency `Z_n(w) = Ẽ_n(w) / 2^n`. -/
noncomputable def solZ (n : ℕ) (w : Fin n → Bool) : ℝ :=
  (solE n w : ℝ) / (2 : ℝ) ^ n

/-- Bernoulli parameter `p_u = ‖u‖² / (1 + ‖u‖²)`. -/
noncomputable def solPu (u : ℂ) : ℝ :=
  ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)

/-- Complementary Bernoulli parameter `q_u = 1 / (1 + ‖u‖²) = 1 - p_u`. -/
noncomputable def solQu (u : ℂ) : ℝ :=
  1 / (1 + ‖u‖ ^ 2)

/-- Exact product Bernoulli weight `p_u^{|w|} q_u^{n - |w|}` on `{0, 1}^n`. -/
noncomputable def solBernWeight (u : ℂ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  solPu u ^ solWeight w * solQu u ^ (n - solWeight w)

/-- Positive normalization factor `(1 + ‖u‖²)^{n/2} = (√(1 + ‖u‖²))^n`. -/
noncomputable def solNormScale (n : ℕ) (u : ℂ) : ℝ :=
  (Real.sqrt (1 + ‖u‖ ^ 2)) ^ n

/-- Normalized block transfer operator `B̃_n(φ) = (1 + ‖u‖²)^{-n/2} B_n(φ)`. -/
noncomputable def solNormBlockOp (n : ℕ) (u : ℂ) (φ : ℝ) (v : ℤ → ℂ) (j : ℤ) : ℂ :=
  (((solNormScale n u)⁻¹ : ℝ) : ℂ) * solBlockOp n u φ v j

/-- Exact scalar probability density `f_n^{(u)}(φ) = ‖B̃_n(φ) e_0‖_2^2`. -/
noncomputable def solColL2Sq (n : ℕ) (u : ℂ) (φ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), ‖solNormBlockOp n u φ (solBasisVec 0) (s : ℤ)‖ ^ 2

/-- Discrete `2^n`-lattice averaged `L^2` norm `F_n^{(2)}(α)`. -/
noncomputable def solF2 (n : ℕ) (u : ℂ) (α : ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
    Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n))

/-- Discrete `2^n`-lattice averaged unnormalized `L^1` norm `F_n(α)`. -/
noncomputable def solF1 (n : ℕ) (u : ℂ) (α : ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
    ∑ s ∈ Finset.range (n + 1), ‖solBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖

/-- Exact scalar Haar concentration integral `J_n(u) = ∫_0^1 F_n^{(2)}(α) dα`. -/
noncomputable def solJ (n : ℕ) (u : ℂ) : ℝ :=
  ∫ α in (0 : ℝ)..1, solF2 n u α

/-- Discrete `2^n`-lattice averaged squared `L^2` difference between `α` and `β`. -/
noncomputable def solDiffL2Sq (n : ℕ) (u : ℂ) (α β : ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
    ∑ s ∈ Finset.range (n + 1),
      ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ) -
       solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖ ^ 2

/-- Subadditive contraction factor `ρ_u(s) = q_u 2^{-s} + p_u (3/2)^s`. -/
noncomputable def solRho (u : ℂ) (s : ℝ) : ℝ :=
  solQu u * (2 : ℝ) ^ (-s) + solPu u * ((3 : ℝ) / 2) ^ s

/-- Uniform `Z_n^s` moment ceiling `C_s(u) = p_u 2^{-s} / (1 - ρ_u(s))`. -/
noncomputable def solCs (u : ℂ) (s : ℝ) : ℝ :=
  solPu u * (2 : ℝ) ^ (-s) / (1 - solRho u s)

/-- Uniform Hölder constant `K_H(u, s) = 2 (3π)^{s/2} √(C_s(u))`. -/
noncomputable def solKH (u : ℂ) (s : ℝ) : ℝ :=
  2 * (3 * Real.pi) ^ (s / 2) * Real.sqrt (solCs u s)

private lemma solWeight_le (n : ℕ) (w : Fin n → Bool) : solWeight w ≤ n := by
  unfold solWeight
  calc (Finset.univ.filter fun a : Fin n => w a = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

private lemma solNormScale_pos (n : ℕ) (u : ℂ) : 0 < solNormScale n u := by
  unfold solNormScale
  have h1 : 0 < 1 + ‖u‖ ^ 2 := by positivity
  exact pow_pos (Real.sqrt_pos.mpr h1) n

private lemma solNormScale_sq (n : ℕ) (u : ℂ) :
    solNormScale n u ^ 2 = (1 + ‖u‖ ^ 2) ^ n := by
  unfold solNormScale
  rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖u‖ ^ 2)]

private lemma solBernWeight_eq (u : ℂ) {n : ℕ} (w : Fin n → Bool) :
    solBernWeight u w = (‖u‖ ^ 2) ^ solWeight w / (1 + ‖u‖ ^ 2) ^ n := by
  unfold solBernWeight solPu solQu
  rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
      Nat.add_sub_of_le (solWeight_le n w)]

private lemma solBernWeight_nonneg (u : ℂ) {n : ℕ} (w : Fin n → Bool) :
    0 ≤ solBernWeight u w := by
  rw [solBernWeight_eq]; positivity

private lemma solPu_add_solQu (u : ℂ) : solPu u + solQu u = 1 := by
  unfold solPu solQu
  have hpos : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]; ring

private lemma sum_solBernWeight_eq_one (n : ℕ) (u : ℂ) :
    ∑ w : Fin n → Bool, solBernWeight u w = 1 := by
  induction n with
  | zero =>
    have huniq : ∀ w : Fin 0 → Bool, w = Fin.elim0 := fun w => funext fun i => i.elim0
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [solBernWeight, solWeight]
    · intro w _ hne; exact absurd (huniq w) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ n ih =>
    rw [sum_walks_cons]
    have h0 : ∀ w' : Fin n → Bool,
        solBernWeight u (walkCons false w') = solQu u * solBernWeight u w' := fun w' => by
      rw [solBernWeight_eq, solBernWeight_eq, solWeight_cons_decomp, walkCons_zero, walkTail_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, solQu, pow_succ]
      have hpos : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    have h1 : ∀ w' : Fin n → Bool,
        solBernWeight u (walkCons true w') = solPu u * solBernWeight u w' := fun w' => by
      rw [solBernWeight_eq, solBernWeight_eq, solWeight_cons_decomp, walkCons_zero, walkTail_cons]
      simp only [↓reduceIte, solPu, pow_succ, add_comm 1]
      have hpos : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    simp_rw [h0, h1, ← Finset.mul_sum, ih, mul_one]
    rw [add_comm, solPu_add_solQu]

private lemma solBlockOp_basisVec_zero (n : ℕ) (u : ℂ) (φ : ℝ) {s : ℕ} (hs : s ≤ n) :
    solBlockOp n u φ (solBasisVec 0) (s : ℤ) = solBlockKernel n u φ 0 s := by
  unfold solBlockOp solBasisVec
  rw [Finset.sum_eq_single s]
  · simp
  · intro r' _ hne
    have hneq : (s : ℤ) - (r' : ℤ) ≠ 0 := by omega
    simp [hneq]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hnot

/-- **Theorem 1 (`theorem_sol_2adic_injectivity`):**
    Exact `2`-adic injectivity of `solE n` on fixed-weight walks:
    if `w, w' : Fin n → Bool` satisfy `solWeight w = solWeight w'` and
    `solE n w ≡ solE n w' [MOD 2^n]`, then `w = w'`. -/
theorem theorem_sol_2adic_injectivity (n : ℕ) (w w' : Fin n → Bool)
    (hwt : solWeight w = solWeight w')
    (hmod : solE n w ≡ solE n w' [MOD 2 ^ n]) :
    w = w' := by
  induction n with
  | zero => ext i; exact i.elim0
  | succ n ih =>
    have hE := solE_snoc_decomp w
    have hE' := solE_snoc_decomp w'
    -- Reduce modulo `2` to identify the last bit.
    have hmod2 : solE (n + 1) w % 2 = solE (n + 1) w' % 2 := by
      have hdvd : 2 ∣ 2 ^ (n + 1) := dvd_pow_self 2 (by omega)
      exact Nat.ModEq.of_dvd hdvd hmod
    have h3odd : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
      have : Odd (3 ^ k) := (by decide : Odd 3).pow
      exact Nat.odd_iff.mp this
    have hpar : ∀ x : Fin (n + 1) → Bool, solE (n + 1) x % 2 = if x (Fin.last n) = true then 1 else 0 := by
      intro x
      rw [solE_snoc_decomp]
      split_ifs <;> simp [Nat.add_mod, h3odd]
    rw [hpar w, hpar w'] at hmod2
    have hlast : w (Fin.last n) = w' (Fin.last n) := by
      cases hw : w (Fin.last n) <;> cases hw' : w' (Fin.last n) <;> simp_all
    have hwt_init : solWeight (walkInit w) = solWeight (walkInit w') := by
      have h1 := solWeight_snoc_decomp w
      have h2 := solWeight_snoc_decomp w'
      rw [hlast] at h1
      omega
    have hmod_init : solE n (walkInit w) ≡ solE n (walkInit w') [MOD 2 ^ n] := by
      rw [hE, hE', hlast, hwt_init] at hmod
      have hcancel := Nat.ModEq.add_right_cancel'
        (if w' (Fin.last n) = true then 3 ^ solWeight (walkInit w') else 0) hmod
      rw [Nat.ModEq] at hcancel ⊢
      rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hcancel
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hcancel
    have hinit : walkInit w = walkInit w' := ih (walkInit w) (walkInit w') hwt_init hmod_init
    rw [walk_eq_snoc w, walk_eq_snoc w', hinit, hlast]

/-- Fast Parseval orthogonality over `2^n` lattice shifts on any fixed-weight walk subset `Wset`. -/
private lemma parseval_solE_slice (n s : ℕ) (Wset : Finset (Fin n → Bool))
    (hW : ∀ w ∈ Wset, solWeight w = s) (c : (Fin n → Bool) → ℂ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
      ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2 =
    ∑ w ∈ Wset, ‖c w‖ ^ 2 := by
  have h2n_neC : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  suffices hC :
      ((((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
        ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ w ∈ Wset, ‖c w‖ ^ 2 : ℝ) : ℂ) by
    exact Complex.ofReal_injective hC
  have hexpand : ∀ r : ℕ,
      (‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2 : ℂ) =
      ∑ w₁ ∈ Wset, ∑ w₂ ∈ Wset,
        c w₁ * starRingEnd ℂ (c w₂) *
          eReal ((r : ℝ) * ((((3 * ((solE n w₂ : ℤ) - (solE n w₁ : ℤ)) : ℤ) : ℝ)) / ((2 ^ n : ℕ) : ℝ))) := by
    intro r
    have h1 : (‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2 : ℂ) =
        (∑ w₁ ∈ Wset, c w₁ * eReal (-((r : ℝ) * (3 * (solE n w₁ : ℝ)) / (2 : ℝ) ^ n))) *
        starRingEnd ℂ (∑ w₂ ∈ Wset, c w₂ * eReal (-((r : ℝ) * (3 * (solE n w₂ : ℝ)) / (2 : ℝ) ^ n))) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [h1, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [map_mul, eReal_conj]
    calc c w₁ * eReal (-((r : ℝ) * (3 * (solE n w₁ : ℝ)) / (2 : ℝ) ^ n)) *
          (starRingEnd ℂ (c w₂) * eReal (- -((r : ℝ) * (3 * (solE n w₂ : ℝ)) / (2 : ℝ) ^ n)))
        = c w₁ * starRingEnd ℂ (c w₂) *
          (eReal (-((r : ℝ) * (3 * (solE n w₁ : ℝ)) / (2 : ℝ) ^ n)) *
           eReal ((r : ℝ) * (3 * (solE n w₂ : ℝ)) / (2 : ℝ) ^ n)) := by rw [neg_neg]; ring
      _ = c w₁ * starRingEnd ℂ (c w₂) *
          eReal ((r : ℝ) * ((((3 * ((solE n w₂ : ℤ) - (solE n w₁ : ℤ)) : ℤ) : ℝ)) / ((2 ^ n : ℕ) : ℝ))) := by
          rw [← eReal_add]; congr 2; push_cast; ring
  push_cast
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∑ w₁ ∈ Wset, ∑ r ∈ Finset.range (2 ^ n), ∑ w₂ ∈ Wset,
        c w₁ * starRingEnd ℂ (c w₂) *
          eReal ((r : ℝ) * ((((3 * ((solE n w₂ : ℤ) - (solE n w₁ : ℤ)) : ℤ) : ℝ)) / ((2 ^ n : ℕ) : ℝ))) =
      ∑ w₁ ∈ Wset, ∑ w₂ ∈ Wset,
        c w₁ * starRingEnd ℂ (c w₂) *
          ∑ r ∈ Finset.range (2 ^ n),
            eReal ((r : ℝ) * ((((3 * ((solE n w₂ : ℤ) - (solE n w₁ : ℤ)) : ℤ) : ℝ)) / ((2 ^ n : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  have hinner : ∀ w₁ ∈ Wset, ∀ w₂ ∈ Wset,
      ∑ r ∈ Finset.range (2 ^ n),
        eReal ((r : ℝ) * ((((3 * ((solE n w₂ : ℤ) - (solE n w₁ : ℤ)) : ℤ) : ℝ)) / ((2 ^ n : ℕ) : ℝ))) =
      if w₁ = w₂ then ((2 : ℂ) ^ n) else 0 := by
    intro w₁ hw₁ w₂ hw₂
    by_cases heq : w₁ = w₂
    · subst heq; simp [eReal_zero]
    · simp only [heq, ↓reduceIte]
      have hndvd : ¬ (((2 ^ n : ℕ) : ℤ) ∣ 3 * ((solE n w₂ : ℤ) - (solE n w₁ : ℤ))) := by
        intro hdvd
        have hcop : IsCoprime ((2 ^ n : ℕ) : ℤ) (3 : ℤ) := by
          exact_mod_cast ((by decide : Nat.Coprime 2 3).pow_left n).isCoprime
        have hdvd_diff : ((2 ^ n : ℕ) : ℤ) ∣ ((solE n w₂ : ℤ) - (solE n w₁ : ℤ)) :=
          hcop.dvd_of_dvd_mul_left hdvd
        have hmod : solE n w₁ ≡ solE n w₂ [MOD 2 ^ n] :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_diff)
        exact heq (theorem_sol_2adic_injectivity n w₁ w₂ ((hW w₁ hw₁).trans (hW w₂ hw₂).symm) hmod)
      exact sum_range_eReal_div_eq_zero (pow_pos (by omega : 0 < 2) n) hndvd (dvd_refl _)
  have hdiag : ∑ w₁ ∈ Wset, ∑ w₂ ∈ Wset,
        c w₁ * starRingEnd ℂ (c w₂) *
          ∑ r ∈ Finset.range (2 ^ n),
            eReal ((r : ℝ) * ((((3 * ((solE n w₂ : ℤ) - (solE n w₁ : ℤ)) : ℤ) : ℝ)) / ((2 ^ n : ℕ) : ℝ))) =
      ((2 : ℂ) ^ n) * ∑ w ∈ Wset, ((‖c w‖ ^ 2 : ℝ) : ℂ) := by
    calc _ = ∑ w₁ ∈ Wset, ∑ w₂ ∈ Wset,
          c w₁ * starRingEnd ℂ (c w₂) * (if w₁ = w₂ then ((2 : ℂ) ^ n) else 0) := by
            refine Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
            rw [hinner w₁ hw₁ w₂ hw₂]
      _ = ∑ w₁ ∈ Wset, c w₁ * starRingEnd ℂ (c w₁) * ((2 : ℂ) ^ n) := by
            refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
            rw [Finset.sum_eq_single w₁]
            · simp
            · intro w₂ _ hne; simp [hne.symm]
            · intro hnot; exact absurd hw₁ hnot
      _ = ((2 : ℂ) ^ n) * ∑ w ∈ Wset, ((‖c w‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [hdiag, inv_mul_cancel_left₀ h2n_neC]
  push_cast; rfl

private lemma solBlockKernel_eq_filter_sum (L : ℕ) (u : ℂ) (φ : ℝ) (i : ℤ) (r : ℕ) :
    solBlockKernel L u φ i r =
      u ^ r * ∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool => solWeight w = r),
        eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) := rfl

/-- **Theorem 2 (`theorem_sol_2adic_difference_isometry`):**
    Exact `2`-adic difference isometry (`Wave 262C` `(1.2)`):
    for EVERY `n : ℕ`, `u : ℂ`, `α, β : ℝ`,
    `2^{-n} ∑_{r=0}^{2^n-1} ‖(B̃_n((α+r)/2^n) - B̃_n((β+r)/2^n)) e_0‖_2^2`
    `= ∑_{w ∈ {0,1}^n} p_u^{|w|} q_u^{n-|w|} · 4 sin²(3π(β - α) Z_n(w))`. -/
theorem theorem_sol_2adic_difference_isometry (n : ℕ) (u : ℂ) (α β : ℝ) :
    solDiffL2Sq n u α β =
      ∑ w : Fin n → Bool, solBernWeight u w * (4 * Real.sin (3 * Real.pi * (β - α) * solZ n w) ^ 2) := by
  have hscale_sq : (solNormScale n u) ^ 2 = (1 + ‖u‖ ^ 2) ^ n := solNormScale_sq n u
  have hslice : ∀ s ∈ Finset.range (n + 1),
      ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
        ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ) -
         solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖ ^ 2 =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s),
        solBernWeight u w * (4 * Real.sin (3 * Real.pi * (β - α) * solZ n w) ^ 2) := by
    intro s hs
    have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let Wset : Finset (Fin n → Bool) := Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s)
    let c : (Fin n → Bool) → ℂ := fun w =>
      eReal (-(3 * α * solZ n w)) - eReal (-(3 * β * solZ n w))
    have hc_norm : ∀ w : Fin n → Bool,
        ‖c w‖ ^ 2 = 4 * Real.sin (3 * Real.pi * (β - α) * solZ n w) ^ 2 := fun w => by
      dsimp [c]; rw [norm_sq_eReal_sub]
      have harg : Real.pi * (-(3 * α * solZ n w) - -(3 * β * solZ n w)) =
          3 * Real.pi * (β - α) * solZ n w := by ring
      rw [harg]
    have hdiff_eval : ∀ r : ℕ,
        ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ) -
         solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖ ^ 2 =
        ((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s *
          ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2 := by
      intro r
      unfold solNormBlockOp
      rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (solNormScale_pos n u)), inv_pow, hscale_sq,
          solBlockOp_basisVec_zero n u _ hs_le, solBlockOp_basisVec_zero n u _ hs_le,
          solBlockKernel_eq_filter_sum, solBlockKernel_eq_filter_sum,
          ← mul_sub, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2, pow_mul]
      have hsum_eq :
          (∑ w ∈ Wset, eReal (-(((α + (r : ℝ)) / (2 : ℝ) ^ n) * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE n w : ℝ)))) -
          (∑ w ∈ Wset, eReal (-(((β + (r : ℝ)) / (2 : ℝ) ^ n) * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE n w : ℝ)))) =
          ∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp [c, solZ]
        have harg1 : -(((α + (r : ℝ)) / (2 : ℝ) ^ n) * (3 : ℝ) ^ (1 : ℤ) * (solE n w : ℝ)) =
            -(3 * α * ((solE n w : ℝ) / (2 : ℝ) ^ n)) + (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n)) := by
          simp only [zpow_one]; ring
        have harg2 : -(((β + (r : ℝ)) / (2 : ℝ) ^ n) * (3 : ℝ) ^ (1 : ℤ) * (solE n w : ℝ)) =
            -(3 * β * ((solE n w : ℝ) / (2 : ℝ) ^ n)) + (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n)) := by
          simp only [zpow_one]; ring
        rw [harg1, harg2, eReal_add, eReal_add, sub_mul]
      exact (congrArg (fun z : ℂ => ((1 + ‖u‖ ^ 2) ^ n)⁻¹ * ((‖u‖ ^ 2) ^ s * ‖z‖ ^ 2)) hsum_eq).trans (by ring)
    simp_rw [hdiff_eval, ← Finset.mul_sum]
    have hparseval := parseval_solE_slice n s Wset (fun w hw => (Finset.mem_filter.mp hw).2) c
    calc ((2 : ℝ) ^ n)⁻¹ * (((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s *
          ∑ r ∈ Finset.range (2 ^ n),
            ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2)
        = (((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s) *
          (((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
            ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2) := by ring
      _ = (((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s) * ∑ w ∈ Wset, ‖c w‖ ^ 2 := by rw [hparseval]
      _ = ∑ w ∈ Wset, solBernWeight u w * (4 * Real.sin (3 * Real.pi * (β - α) * solZ n w) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwt : solWeight w = s := (Finset.mem_filter.mp hw).2
          rw [hc_norm w, solBernWeight_eq, hwt, div_eq_inv_mul]
  unfold solDiffL2Sq
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl hslice]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := solWeight) (t := Finset.range (n + 1))
      (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (solWeight_le n w)))]

/-- **Theorem 3 (`theorem_sol_F2_le_one`):**
    Exact `L^2` normalization: for EVERY `n : ℕ`, `u : ℂ`, `α : ℝ`,
    `0 ≤ solF2 n u α` and `solF2 n u α ≤ 1`. -/
theorem theorem_sol_F2_le_one (n : ℕ) (u : ℂ) (α : ℝ) :
    0 ≤ solF2 n u α ∧ solF2 n u α ≤ 1 := by
  have hnn : 0 ≤ solF2 n u α := by
    unfold solF2
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have havg_one :
      ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
        solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) = 1 := by
    have hscale_sq : (solNormScale n u) ^ 2 = (1 + ‖u‖ ^ 2) ^ n := solNormScale_sq n u
    have hslice : ∀ s ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
          ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖ ^ 2 =
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s), solBernWeight u w := by
      intro s hs
      have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      let Wset : Finset (Fin n → Bool) := Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s)
      let c : (Fin n → Bool) → ℂ := fun w => eReal (-(3 * α * solZ n w))
      have hterm : ∀ r : ℕ,
          ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖ ^ 2 =
          ((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s *
            ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2 := fun r => by
        unfold solNormBlockOp
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (solNormScale_pos n u)), inv_pow, hscale_sq,
            solBlockOp_basisVec_zero n u _ hs_le, solBlockKernel_eq_filter_sum,
            norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2, pow_mul]
        have hsum_eq :
            ∑ w ∈ Wset, eReal (-(((α + (r : ℝ)) / (2 : ℝ) ^ n) * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE n w : ℝ))) =
            ∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp [c, solZ]
          rw [← eReal_add]; congr 1; simp only [zpow_one]; ring
        exact (congrArg (fun z : ℂ => ((1 + ‖u‖ ^ 2) ^ n)⁻¹ * ((‖u‖ ^ 2) ^ s * ‖z‖ ^ 2)) hsum_eq).trans (by ring)
      simp_rw [hterm, ← Finset.mul_sum]
      have hparseval := parseval_solE_slice n s Wset (fun w hw => (Finset.mem_filter.mp hw).2) c
      have hcnorm : ∀ w ∈ Wset, ‖c w‖ ^ 2 = 1 := fun w _ => by
        dsimp [c]; rw [norm_eReal, one_pow]
      calc ((2 : ℝ) ^ n)⁻¹ * (((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s *
            ∑ r ∈ Finset.range (2 ^ n),
              ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2)
          = (((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s) *
            (((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
              ‖∑ w ∈ Wset, c w * eReal (-((r : ℝ) * (3 * (solE n w : ℝ)) / (2 : ℝ) ^ n))‖ ^ 2) := by ring
        _ = (((1 + ‖u‖ ^ 2) ^ n)⁻¹ * (‖u‖ ^ 2) ^ s) * ∑ w ∈ Wset, ‖c w‖ ^ 2 := by rw [hparseval]
        _ = ∑ w ∈ Wset, solBernWeight u w := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [hcnorm w hw, mul_one, solBernWeight_eq, (Finset.mem_filter.mp hw).2, div_eq_inv_mul]
    unfold solColL2Sq
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_congr rfl hslice]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := solWeight) (t := Finset.range (n + 1))
      (f := fun w : Fin n → Bool => solBernWeight u w)
      (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (solWeight_le n w)))
    rw [hpart, sum_solBernWeight_eq_one]
  -- Cauchy–Schwarz over `r ∈ range (2^n)`: `(solF2 n u α)^2 ≤ 1`.
  have hsq : solF2 n u α ^ 2 ≤ 1 := by
    unfold solF2
    have hcs := cauchy_schwarz_finset (Finset.range (2 ^ n))
      (fun _ => (1 : ℝ)) (fun r => Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hsq_sqrt : ∀ r : ℕ,
        Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)) ^ 2 =
          solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) := fun r =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq_sqrt] at hcs
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have h2n_eq : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [h2n_eq] at hcs
    rw [mul_pow, inv_pow]
    calc (((2 : ℝ) ^ n) ^ 2)⁻¹ * (∑ r ∈ Finset.range (2 ^ n),
            Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n))) ^ 2
        ≤ (((2 : ℝ) ^ n) ^ 2)⁻¹ * ((2 : ℝ) ^ n * ∑ r ∈ Finset.range (2 ^ n),
            solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
            solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) := by field_simp [h2n_pos.ne']
      _ = 1 := havg_one
  exact ⟨hnn, by nlinarith⟩

/-- **Theorem 4 (`theorem_sol_Z_moment_uniform_bound`):**
    Subadditive `n`-uniform moment bound (`Wave 261C` Theorem 1(1) / `Wave 262C` Theorem 1):
    for EVERY `u : ℂ`, `s ∈ (0, 1]` with `ρ_u(s) = q_u 2^{-s} + p_u (3/2)^s < 1`, and EVERY `n : ℕ`,
    `∑_{w ∈ {0,1}^n} p_u^{|w|} q_u^{n-|w|} Z_n(w)^s ≤ C_s(u) := p_u 2^{-s} / (1 - ρ_u(s))`. -/
theorem theorem_sol_Z_moment_uniform_bound (n : ℕ) (u : ℂ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hρ : solRho u s < 1) :
    ∑ w : Fin n → Bool, solBernWeight u w * (solZ n w) ^ s ≤ solCs u s := by
  have h1ρ : 0 < 1 - solRho u s := sub_pos.mpr hρ
  have hCs_nn : 0 ≤ solCs u s := by
    unfold solCs solPu
    exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)) h1ρ.le
  induction n with
  | zero =>
    have huniq : ∀ w : Fin 0 → Bool, w = Fin.elim0 := fun w => funext fun i => i.elim0
    rw [Finset.sum_eq_single Fin.elim0]
    · simp only [solZ, solE, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_div,
        Real.zero_rpow hs0.ne', mul_zero]
      exact hCs_nn
    · intro w _ hne; exact absurd (huniq w) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ n ih =>
    rw [sum_walks_cons]
    have hZ0 : ∀ w' : Fin n → Bool,
        solZ (n + 1) (walkCons false w') = (2 : ℝ)⁻¹ * solZ n w' := fun w' => by
      unfold solZ
      rw [solE_cons_decomp, walkCons_zero, walkTail_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, pow_succ]
      ring
    have hZ1 : ∀ w' : Fin n → Bool,
        solZ (n + 1) (walkCons true w') = (2 : ℝ)⁻¹ + ((3 : ℝ) / 2) * solZ n w' := fun w' => by
      unfold solZ
      rw [solE_cons_decomp, walkCons_zero, walkTail_cons]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2n]
    have hB0 : ∀ w' : Fin n → Bool,
        solBernWeight u (walkCons false w') = solQu u * solBernWeight u w' := fun w' => by
      rw [solBernWeight_eq, solBernWeight_eq, solWeight_cons_decomp, walkCons_zero, walkTail_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, solQu, pow_succ]
      have hpos : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    have hB1 : ∀ w' : Fin n → Bool,
        solBernWeight u (walkCons true w') = solPu u * solBernWeight u w' := fun w' => by
      rw [solBernWeight_eq, solBernWeight_eq, solWeight_cons_decomp, walkCons_zero, walkTail_cons]
      simp only [↓reduceIte, solPu, pow_succ, add_comm 1]
      have hpos : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    have hinv2_rpow : ((2 : ℝ)⁻¹) ^ s = (2 : ℝ) ^ (-s) := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    have hpart0 :
        ∑ w' : Fin n → Bool, solBernWeight u (walkCons false w') * (solZ (n + 1) (walkCons false w')) ^ s =
        solQu u * (2 : ℝ) ^ (-s) * ∑ w' : Fin n → Bool, solBernWeight u w' * (solZ n w') ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [hB0, hZ0, Real.mul_rpow (by norm_num) (by unfold solZ; positivity), hinv2_rpow]
      ring
    have hpart1 :
        ∑ w' : Fin n → Bool, solBernWeight u (walkCons true w') * (solZ (n + 1) (walkCons true w')) ^ s ≤
        solPu u * (2 : ℝ) ^ (-s) +
          solPu u * ((3 : ℝ) / 2) ^ s * ∑ w' : Fin n → Bool, solBernWeight u w' * (solZ n w') ^ s := by
      calc ∑ w' : Fin n → Bool, solBernWeight u (walkCons true w') * (solZ (n + 1) (walkCons true w')) ^ s
          ≤ ∑ w' : Fin n → Bool, solPu u * solBernWeight u w' *
              ((2 : ℝ) ^ (-s) + ((3 : ℝ) / 2) ^ s * (solZ n w') ^ s) := by
            refine Finset.sum_le_sum fun w' _ => ?_
            rw [hB1, hZ1]
            have hZnn : 0 ≤ solZ n w' := by unfold solZ; positivity
            have hsub := rpow_add_le_add_rpow_of_le_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hZnn) hs0 hs1
            rw [hinv2_rpow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hZnn] at hsub
            exact mul_le_mul_of_nonneg_left hsub (mul_nonneg (by unfold solPu; positivity) (solBernWeight_nonneg u w'))
        _ = solPu u * (2 : ℝ) ^ (-s) * (∑ w' : Fin n → Bool, solBernWeight u w') +
            solPu u * ((3 : ℝ) / 2) ^ s * (∑ w' : Fin n → Bool, solBernWeight u w' * (solZ n w') ^ s) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun w' _ => by ring
        _ = solPu u * (2 : ℝ) ^ (-s) +
            solPu u * ((3 : ℝ) / 2) ^ s * (∑ w' : Fin n → Bool, solBernWeight u w' * (solZ n w') ^ s) := by
            rw [sum_solBernWeight_eq_one, mul_one]
    have hρ_nn : 0 ≤ solRho u s := by
      unfold solRho solQu solPu
      exact add_nonneg
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _))
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _))
    have hstep :
        (∑ w' : Fin n → Bool, solBernWeight u (walkCons false w') * (solZ (n + 1) (walkCons false w')) ^ s) +
        (∑ w' : Fin n → Bool, solBernWeight u (walkCons true w') * (solZ (n + 1) (walkCons true w')) ^ s) ≤
        solPu u * (2 : ℝ) ^ (-s) + solRho u s * (∑ w' : Fin n → Bool, solBernWeight u w' * (solZ n w') ^ s) := by
      rw [hpart0]; unfold solRho; linarith
    have hfp : solPu u * (2 : ℝ) ^ (-s) + solRho u s * solCs u s = solCs u s := by
      unfold solCs; field_simp [h1ρ.ne']; ring
    calc _ ≤ solPu u * (2 : ℝ) ^ (-s) + solRho u s * (∑ w' : Fin n → Bool, solBernWeight u w' * (solZ n w') ^ s) := hstep
      _ ≤ solPu u * (2 : ℝ) ^ (-s) + solRho u s * solCs u s := by nlinarith
      _ = solCs u s := hfp

/-- **Theorem 5 (`theorem_sol_Z_moment_unit_half`):**
    Concrete instantiation of `theorem_sol_Z_moment_uniform_bound` at `‖u‖ = 1, s = 1/2`:
    proves unconditionally `ρ_u(1/2) < 1`, `C_{1/2}(u) = (2√2 - 1 - √3)⁻¹`, and
    `∑_w 2^{-n} √(Z_n(w)) ≤ (2√2 - 1 - √3)⁻¹` for EVERY `n : ℕ`. -/
theorem theorem_sol_Z_moment_unit_half (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) :
    solRho u (1 / 2) < 1 ∧
    solCs u (1 / 2) = (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ ∧
    ∑ w : Fin n → Bool, solBernWeight u w * Real.sqrt (solZ n w) ≤
      (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := by
  have hp : solPu u = 1 / 2 := by unfold solPu; rw [hu]; norm_num
  have hq : solQu u = 1 / 2 := by unfold solQu; rw [hu]; norm_num
  have h2neg : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have h32 : ((3 : ℝ) / 2) ^ (1 / 2 : ℝ) = Real.sqrt 3 / Real.sqrt 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith
  have hden_pos : 0 < 2 * Real.sqrt 2 - 1 - Real.sqrt 3 := by
    have hsum_lt : 1 + Real.sqrt 3 < 2 * Real.sqrt 2 := by
      have hsq_lt : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
        nlinarith [hsq2, hsq3, hsqrt3_lt2]
      nlinarith
    linarith
  have hρ_eq : solRho u (1 / 2) = (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
    unfold solRho
    rw [hp, hq, h2neg, h32]
    field_simp [hsqrt2_pos.ne']
  have hρ_lt : solRho u (1 / 2) < 1 := by
    rw [hρ_eq, div_lt_one (by positivity)]
    linarith
  have hCs_eq : solCs u (1 / 2) = (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := by
    unfold solCs
    rw [hp, h2neg, hρ_eq]
    have h1ρ : 1 - (1 + Real.sqrt 3) / (2 * Real.sqrt 2) =
        (2 * Real.sqrt 2 - 1 - Real.sqrt 3) / (2 * Real.sqrt 2) := by
      field_simp [hsqrt2_pos.ne']; ring
    rw [h1ρ]
    field_simp [hsqrt2_pos.ne', hden_pos.ne']
  have hmom := theorem_sol_Z_moment_uniform_bound n u (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hρ_lt
  rw [hCs_eq] at hmom
  have hsqrt_eq : ∀ w : Fin n → Bool, (solZ n w) ^ (1 / 2 : ℝ) = Real.sqrt (solZ n w) := fun w =>
    (Real.sqrt_eq_rpow (solZ n w)).symm
  simp_rw [hsqrt_eq] at hmom
  exact ⟨hρ_lt, hCs_eq, hmom⟩

/-- **Theorem 6 (`theorem_sol_uniform_holder_continuity`):**
    Exact `n`-uniform Hölder continuity (`Wave 262C` `(1.3)`):
    for EVERY `n : ℕ`, `u : ℂ`, `s ∈ (0, 1]` with `ρ_u(s) < 1`, and EVERY `α, β : ℝ`,
    `|F_n^{(2)}(α) - F_n^{(2)}(β)| ≤ K_H(u, s) · |α - β|^{s/2}`. -/
theorem theorem_sol_uniform_holder_continuity (n : ℕ) (u : ℂ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hρ : solRho u s < 1) (α β : ℝ) :
    |solF2 n u α - solF2 n u β| ≤ solKH u s * |α - β| ^ (s / 2) := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have h1ρ : 0 < 1 - solRho u s := sub_pos.mpr hρ
  have hCs_nn : 0 ≤ solCs u s := by
    unfold solCs solPu
    exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)) h1ρ.le
  -- Step 1: Triangle inequality + coordinatewise `ℓ^2` reverse triangle inequality + Cauchy–Schwarz over `r`.
  have hstep1 : |solF2 n u α - solF2 n u β| ≤ Real.sqrt (solDiffL2Sq n u α β) := by
    unfold solF2
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h2n_pos), ← Finset.sum_sub_distrib]
    have htri : |∑ r ∈ Finset.range (2 ^ n),
          (Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)) -
           Real.sqrt (solColL2Sq n u ((β + (r : ℝ)) / (2 : ℝ) ^ n)))| ≤
        ∑ r ∈ Finset.range (2 ^ n),
          Real.sqrt (∑ j ∈ Finset.range (n + 1),
            ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
             solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2) := by
      calc _ ≤ ∑ r ∈ Finset.range (2 ^ n),
            |Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)) -
             Real.sqrt (solColL2Sq n u ((β + (r : ℝ)) / (2 : ℝ) ^ n))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun r _ => abs_sqrt_sum_sub_le (Finset.range (n + 1)) _ _
    have hcs := cauchy_schwarz_finset (Finset.range (2 ^ n)) (fun _ => (1 : ℝ)) (fun r =>
      Real.sqrt (∑ j ∈ Finset.range (n + 1),
        ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
         solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hsq_sqrt : ∀ r : ℕ,
        Real.sqrt (∑ j ∈ Finset.range (n + 1),
          ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
           solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2) ^ 2 =
        ∑ j ∈ Finset.range (n + 1),
          ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
           solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2 := fun r =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq_sqrt] at hcs
    have hsum_le :
        ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
          Real.sqrt (∑ j ∈ Finset.range (n + 1),
            ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
             solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2) ≤
        Real.sqrt (solDiffL2Sq n u α β) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, inv_pow]
      have h2n_eq : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [h2n_eq] at hcs
      unfold solDiffL2Sq
      calc (((2 : ℝ) ^ n) ^ 2)⁻¹ * (∑ r ∈ Finset.range (2 ^ n),
              Real.sqrt (∑ j ∈ Finset.range (n + 1),
                ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
                 solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2)) ^ 2
          ≤ (((2 : ℝ) ^ n) ^ 2)⁻¹ * ((2 : ℝ) ^ n * ∑ r ∈ Finset.range (2 ^ n),
              ∑ j ∈ Finset.range (n + 1),
                ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
                 solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
              ∑ j ∈ Finset.range (n + 1),
                ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ) -
                 solNormBlockOp n u ((β + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (j : ℤ)‖ ^ 2 := by
            field_simp [h2n_pos.ne']
    exact (mul_le_mul_of_nonneg_left htri (inv_pos.mpr h2n_pos).le).trans hsum_le
  -- Step 2: Apply exact 2-adic difference isometry + `sin²(x) ≤ |x|^s` + uniform `Z_n` moment bound.
  have hstep2 : solDiffL2Sq n u α β ≤ (solKH u s * |α - β| ^ (s / 2)) ^ 2 := by
    rw [theorem_sol_2adic_difference_isometry]
    have hpt : ∀ w : Fin n → Bool,
        solBernWeight u w * (4 * Real.sin (3 * Real.pi * (β - α) * solZ n w) ^ 2) ≤
        4 * (3 * Real.pi) ^ s * |α - β| ^ s * (solBernWeight u w * (solZ n w) ^ s) := by
      intro w
      have hZnn : 0 ≤ solZ n w := by unfold solZ; positivity
      have hsin := sin_sq_le_abs_rpow (3 * Real.pi * (β - α) * solZ n w) hs0 hs1
      have habs : |3 * Real.pi * (β - α) * solZ n w| = (3 * Real.pi) * |α - β| * solZ n w := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi),
            abs_sub_comm, abs_of_nonneg hZnn]
      rw [habs, Real.mul_rpow (mul_nonneg (by positivity) (abs_nonneg _)) hZnn,
          Real.mul_rpow (by positivity) (abs_nonneg _)] at hsin
      have hbw := solBernWeight_nonneg u w
      have hmul := mul_le_mul_of_nonneg_left hsin (by linarith : (0 : ℝ) ≤ 4 * solBernWeight u w)
      linarith
    have hsum_le :
        ∑ w : Fin n → Bool, solBernWeight u w * (4 * Real.sin (3 * Real.pi * (β - α) * solZ n w) ^ 2) ≤
        4 * (3 * Real.pi) ^ s * |α - β| ^ s * solCs u s := by
      calc _ ≤ ∑ w : Fin n → Bool,
            4 * (3 * Real.pi) ^ s * |α - β| ^ s * (solBernWeight u w * (solZ n w) ^ s) :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = 4 * (3 * Real.pi) ^ s * |α - β| ^ s *
            ∑ w : Fin n → Bool, solBernWeight u w * (solZ n w) ^ s := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (3 * Real.pi) ^ s * |α - β| ^ s * solCs u s := by
            refine mul_le_mul_of_nonneg_left
              (theorem_sol_Z_moment_uniform_bound n u hs0 hs1 hρ) ?_
            exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
              (Real.rpow_nonneg (abs_nonneg _) _)
    have hrhs : (solKH u s * |α - β| ^ (s / 2)) ^ 2 = 4 * (3 * Real.pi) ^ s * |α - β| ^ s * solCs u s := by
      unfold solKH
      have h3pi : ((3 * Real.pi) ^ (s / 2)) ^ 2 = (3 * Real.pi) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have habs : (|α - β| ^ (s / 2)) ^ 2 = |α - β| ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      calc (2 * (3 * Real.pi) ^ (s / 2) * Real.sqrt (solCs u s) * |α - β| ^ (s / 2)) ^ 2
          = 4 * ((3 * Real.pi) ^ (s / 2)) ^ 2 * (|α - β| ^ (s / 2)) ^ 2 * (Real.sqrt (solCs u s)) ^ 2 := by ring
        _ = 4 * (3 * Real.pi) ^ s * |α - β| ^ s * solCs u s := by
            rw [h3pi, habs, Real.sq_sqrt hCs_nn]
    rw [hrhs]
    exact hsum_le
  have hKH_nn : 0 ≤ solKH u s * |α - β| ^ (s / 2) := by
    unfold solKH
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  exact hstep1.trans (Real.sqrt_le_iff.mpr ⟨hKH_nn, hstep2⟩)

private lemma solColL2Sq_add_one (n : ℕ) (u : ℂ) (φ : ℝ) :
    solColL2Sq n u (φ + 1) = solColL2Sq n u φ := by
  unfold solColL2Sq solNormBlockOp
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [solBlockOp_basisVec_zero n u (φ + 1) hs_le, solBlockOp_basisVec_zero n u φ hs_le,
      solBlockKernel_eq_filter_sum, solBlockKernel_eq_filter_sum]
  have hsum_eq :
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s),
        eReal (-((φ + 1) * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE n w : ℝ))) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => solWeight w = s),
        eReal (-(φ * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE n w : ℝ))) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have harg : -((φ + 1) * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE n w : ℝ)) =
        -(φ * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE n w : ℝ)) + ((-(3 * solE n w : ℤ) : ℤ) : ℝ) := by
      simp only [zero_add, zpow_one]; push_cast; ring
    rw [harg, eReal_add_int]
  exact congrArg (fun z : ℂ => ‖(((solNormScale n u)⁻¹ : ℝ) : ℂ) * (u ^ s * z)‖ ^ 2) hsum_eq

private lemma solF2_add_one (n : ℕ) (u : ℂ) (α : ℝ) :
    solF2 n u (α + 1) = solF2 n u α := by
  unfold solF2
  apply congrArg (((2 : ℝ) ^ n)⁻¹ * ·)
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  let g : ℕ → ℝ := fun r => Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n))
  have hshift : ∀ r : ℕ,
      Real.sqrt (solColL2Sq n u ((α + 1 + (r : ℝ)) / (2 : ℝ) ^ n)) = g (r + 1) := fun r => by
    dsimp [g]
    have harg : (α + 1 + (r : ℝ)) / (2 : ℝ) ^ n = (α + ((r + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n := by
      push_cast; ring
    rw [harg]
  simp_rw [hshift]
  have hwrap : g (2 ^ n) = g 0 := by
    dsimp [g]
    have harg : (α + ((2 ^ n : ℕ) : ℝ)) / (2 : ℝ) ^ n = (α + (0 : ℕ)) / (2 : ℝ) ^ n + 1 := by
      push_cast; field_simp [h2n_ne]; ring
    rw [harg, solColL2Sq_add_one]
  -- Telescoping shift `∑_{r < N} g(r+1) = ∑_{r < N} g(r)` when `g N = g 0`.
  have hsum_shift : ∀ N : ℕ, g N = g 0 → ∑ r ∈ Finset.range N, g (r + 1) = ∑ r ∈ Finset.range N, g r := by
    intro N hN
    induction N with
    | zero => simp
    | succ N _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hN]
  exact hsum_shift (2 ^ n) hwrap

private lemma solF2_add_int (n : ℕ) (u : ℂ) (α : ℝ) (k : ℤ) :
    solF2 n u (α + (k : ℝ)) = solF2 n u α := by
  have hnat : ∀ m : ℕ, solF2 n u (α + (m : ℝ)) = solF2 n u α := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, solF2_add_one, ih]
  cases k with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    have h1 := hnat (m + 1)
    have h2 : solF2 n u ((α + ((Int.negSucc m : ℤ) : ℝ)) + ((m + 1 : ℕ) : ℝ)) =
        solF2 n u (α + ((Int.negSucc m : ℤ) : ℝ)) := by
      have := fun β => (show ∀ r : ℕ, solF2 n u (β + (r : ℝ)) = solF2 n u β by
        intro r; induction r with
        | zero => simp
        | succ r ihr => rw [Nat.cast_succ, ← add_assoc, solF2_add_one, ihr])
      exact this (α + ((Int.negSucc m : ℤ) : ℝ)) (m + 1)
    have harg : α + ((Int.negSucc m : ℤ) : ℝ) + ((m + 1 : ℕ) : ℝ) = α := by
      push_cast; ring
    rw [harg] at h2
    exact h2.symm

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

private lemma solF2_continuous (n : ℕ) (u : ℂ) : Continuous (solF2 n u) := by
  have heReal_cont : Continuous eReal := by
    unfold eReal
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hker_cont : ∀ (i : ℤ) (r : ℕ), Continuous (fun φ : ℝ => solBlockKernel n u φ i r) := fun i r => by
    unfold solBlockKernel
    refine continuous_const.mul (continuous_sum_finset _ _ fun w _ => ?_)
    exact heReal_cont.comp (((continuous_id.mul continuous_const).mul continuous_const).neg)
  have hop_cont : ∀ (s : ℕ), Continuous (fun φ : ℝ => solNormBlockOp n u φ (solBasisVec 0) (s : ℤ)) := fun s => by
    unfold solNormBlockOp solBlockOp
    exact continuous_const.mul (continuous_sum_finset _ _ fun r _ => continuous_const.mul (hker_cont _ r))
  have hcol_cont : Continuous (fun φ : ℝ => solColL2Sq n u φ) :=
    continuous_sum_finset (Finset.range (n + 1))
      (fun s φ => ‖solNormBlockOp n u φ (solBasisVec 0) (s : ℤ)‖ ^ 2)
      (fun s _ => ((hop_cont s).norm).pow 2)
  have hsum_cont : Continuous (fun α : ℝ =>
      ∑ r ∈ Finset.range (2 ^ n), Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n))) :=
    continuous_sum_finset (Finset.range (2 ^ n))
      (fun r α => Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)))
      (fun r _ => Real.continuous_sqrt.comp (hcol_cont.comp ((continuous_id.add continuous_const).div_const _)))
  exact continuous_const.mul hsum_cont

private lemma periodic_integral_eq_zero_one (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_per : ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ)) = f x) (a : ℝ) :
    ∫ x in a..(a + 1), f x = ∫ x in (0 : ℝ)..1, f x := by
  set k : ℤ := ⌊a⌋
  set b : ℝ := a - (k : ℝ)
  have h1 : ∫ x in a..(a + 1), f x = ∫ x in b..(b + 1), f x := by
    have hshift := intervalIntegral.integral_comp_add_right f (k : ℝ) (a := b) (b := b + 1)
    have hfeq : (fun x => f (x + (k : ℝ))) = f := funext fun x => hf_per x k
    rw [hfeq] at hshift
    have hb1 : b + (k : ℝ) = a := by dsimp [b]; ring
    have hb2 : b + 1 + (k : ℝ) = a + 1 := by dsimp [b]; ring
    rw [hb1, hb2] at hshift
    exact hshift.symm
  have h2 : ∫ x in b..(b + 1), f x = (∫ x in b..1, f x) + (∫ x in 1..(b + 1), f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable b 1) (hf_cont.intervalIntegrable 1 (b + 1))).symm
  have h3 : ∫ x in 1..(b + 1), f x = ∫ x in (0 : ℝ)..b, f x := by
    have hshift := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := 0) (b := b)
    have hfeq : (fun x => f (x + 1)) = f := funext fun x => by simpa using hf_per x 1
    rw [hfeq, zero_add] at hshift
    exact hshift.symm
  have h4 : (∫ x in (0 : ℝ)..b, f x) + (∫ x in b..1, f x) = ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 b) (hf_cont.intervalIntegrable b 1)
  linarith

private lemma solF1_div_normScale_le (n : ℕ) (u : ℂ) (α : ℝ) :
    solF1 n u α / solNormScale n u ≤ Real.sqrt ((n : ℝ) + 1) * solF2 n u α := by
  have hscale_pos : 0 < solNormScale n u := solNormScale_pos n u
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hrow : ∀ r : ℕ,
      (∑ s ∈ Finset.range (n + 1),
        ‖solBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖) * (solNormScale n u)⁻¹ ≤
      Real.sqrt ((n : ℝ) + 1) * Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)) := by
    intro r
    have hpt : (∑ s ∈ Finset.range (n + 1),
          ‖solBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖) * (solNormScale n u)⁻¹ =
        ∑ s ∈ Finset.range (n + 1),
          ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold solNormBlockOp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos), mul_comm]
    rw [hpt]
    have hcs := cauchy_schwarz_finset (Finset.range (n + 1)) (fun _ => (1 : ℝ)) (fun s =>
      ‖solNormBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hcard : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcard] at hcs
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact Real.le_sqrt_of_sq_le hcs
  unfold solF1 solF2
  calc (((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
          ∑ s ∈ Finset.range (n + 1),
            ‖solBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖) / solNormScale n u
      = ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
          (∑ s ∈ Finset.range (n + 1),
            ‖solBlockOp n u ((α + (r : ℝ)) / (2 : ℝ) ^ n) (solBasisVec 0) (s : ℤ)‖) * (solNormScale n u)⁻¹ := by
        rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
          Real.sqrt ((n : ℝ) + 1) * Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hrow r) (inv_pos.mpr h2n_pos).le
    _ = Real.sqrt ((n : ℝ) + 1) * (((2 : ℝ) ^ n)⁻¹ * ∑ r ∈ Finset.range (2 ^ n),
          Real.sqrt (solColL2Sq n u ((α + (r : ℝ)) / (2 : ℝ) ^ n))) := by
        rw [← Finset.mul_sum]; ring

/-- **Theorem 7 (`theorem_sol_sup_to_haar_scalar_bridge`):**
    Exact `sup_α`-to-Haar scalar concentration bridge (`Wave 262C` `(1.4)`):
    for EVERY `n : ℕ`, `u ≠ 0`, `s ∈ (0, 1]` with `ρ_u(s) < 1`, `γ = s / 2`, and `α₀ : ℝ`,
    whenever `F_n^{(2)}(α₀) ≤ 2 K_H(u, s) (1/2)^γ` (automatic whenever `2^γ ≤ 2 K_H(u, s)`),
    1. `F_n^{(2)}(α₀)^{1 + 1/γ} ≤ (2 K_H(u, s))^{1/γ} · J_n(u)`, and
    2. `F_n(α₀) / (1 + ‖u‖²)^{n/2} ≤ √(n + 1) · (2 K_H(u, s))^{1/(1 + γ)} · J_n(u)^{γ/(1 + γ)}`. -/
theorem theorem_sol_sup_to_haar_scalar_bridge
    (n : ℕ) (u : ℂ) (hu : u ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hρ : solRho u s < 1)
    (α₀ : ℝ) (harc : solF2 n u α₀ ≤ 2 * solKH u s * (1 / 2 : ℝ) ^ (s / 2)) :
    let γ : ℝ := s / 2
    (solF2 n u α₀) ^ (1 + 1 / γ) ≤ (2 * solKH u s) ^ (1 / γ) * solJ n u ∧
    solF1 n u α₀ / solNormScale n u ≤
      Real.sqrt ((n : ℝ) + 1) * (2 * solKH u s) ^ (1 / (1 + γ)) * (solJ n u) ^ (γ / (1 + γ)) := by
  intro γ
  have hγ_pos : 0 < γ := half_pos hs0
  have h1ρ : 0 < 1 - solRho u s := sub_pos.mpr hρ
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hPu_pos : 0 < solPu u := by unfold solPu; positivity
  have hCs_pos : 0 < solCs u s := by
    unfold solCs
    exact div_pos (mul_pos hPu_pos (Real.rpow_pos_of_pos (by norm_num) _)) h1ρ
  have hKH_pos : 0 < solKH u s := by
    unfold solKH
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.sqrt_pos.mpr hCs_pos)
  set M : ℝ := solF2 n u α₀
  have hM_nn : 0 ≤ M := (theorem_sol_F2_le_one n u α₀).1
  have hJ_nn : 0 ≤ solJ n u := by
    unfold solJ
    exact intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun α _ =>
      (theorem_sol_F2_le_one n u α).1
  -- Core integral bound: `M^{1 + 1/γ} ≤ (2 K_H)^{1/γ} * J_n(u)`.
  have hcore : M ^ (1 + 1 / γ) ≤ (2 * solKH u s) ^ (1 / γ) * solJ n u := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · rw [← hM0, Real.zero_rpow (by positivity : (1 + 1 / γ) ≠ 0)]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hJ_nn
    · set δ : ℝ := (M / (2 * solKH u s)) ^ (1 / γ)
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hM_pos (by positivity)) _
      have hδ_le : δ ≤ 1 / 2 := by
        have hfrac : M / (2 * solKH u s) ≤ (1 / 2 : ℝ) ^ γ :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [harc])
        calc δ = (M / (2 * solKH u s)) ^ (1 / γ) := rfl
          _ ≤ ((1 / 2 : ℝ) ^ γ) ^ (1 / γ) :=
              Real.rpow_le_rpow (div_nonneg hM_pos.le (by positivity)) hfrac (by positivity)
          _ = (1 / 2 : ℝ) ^ (γ * (1 / γ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = 1 / 2 := by rw [mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
      have hδγ : solKH u s * δ ^ γ = M / 2 := by
        dsimp [δ]
        rw [← Real.rpow_mul (div_nonneg hM_pos.le (by positivity)),
            one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
        field_simp [hKH_pos.ne']
      have hpt : ∀ α ∈ Set.Icc (α₀ - δ) (α₀ + δ), M / 2 ≤ solF2 n u α := by
        intro α hα
        have hdist : |α - α₀| ≤ δ := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
        have hhold := theorem_sol_uniform_holder_continuity n u hs0 hs1 hρ α α₀
        have hpow : |α - α₀| ^ γ ≤ δ ^ γ := Real.rpow_le_rpow (abs_nonneg _) hdist hγ_pos.le
        have hsub : M - solF2 n u α ≤ M / 2 := by
          have h1 : solF2 n u α₀ - solF2 n u α ≤ solKH u s * |α - α₀| ^ γ := by
            have := (abs_le.mp hhold).1
            linarith
          nlinarith
        linarith
      have hcont := solF2_continuous n u
      have hJ_eq : solJ n u = ∫ α in (α₀ - 1 / 2)..(α₀ + 1 / 2), solF2 n u α := by
        unfold solJ
        have := periodic_integral_eq_zero_one (solF2 n u) hcont (solF2_add_int n u) (α₀ - 1 / 2)
        have hadd : α₀ - 1 / 2 + 1 = α₀ + 1 / 2 := by ring
        rw [hadd] at this
        exact this.symm
      have hsub_int : ∫ α in (α₀ - δ)..(α₀ + δ), solF2 n u α ≤ solJ n u := by
        rw [hJ_eq]
        have hsplit1 :
            ∫ α in (α₀ - 1 / 2)..(α₀ + 1 / 2), solF2 n u α =
            (∫ α in (α₀ - 1 / 2)..(α₀ - δ), solF2 n u α) +
            (∫ α in (α₀ - δ)..(α₀ + δ), solF2 n u α) +
            (∫ α in (α₀ + δ)..(α₀ + 1 / 2), solF2 n u α) := by
          have ha := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (α₀ - 1 / 2) (α₀ - δ))
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (α₀ - δ) (α₀ + δ))
          have hb := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (α₀ - 1 / 2) (α₀ + δ))
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (α₀ + δ) (α₀ + 1 / 2))
          linarith
        have hnnL : 0 ≤ ∫ α in (α₀ - 1 / 2)..(α₀ - δ), solF2 n u α :=
          intervalIntegral.integral_nonneg (by linarith) fun α _ => (theorem_sol_F2_le_one n u α).1
        have hnnR : 0 ≤ ∫ α in (α₀ + δ)..(α₀ + 1 / 2), solF2 n u α :=
          intervalIntegral.integral_nonneg (by linarith) fun α _ => (theorem_sol_F2_le_one n u α).1
        linarith
      have hlower : M * δ ≤ ∫ α in (α₀ - δ)..(α₀ + δ), solF2 n u α := by
        have hconst : ∫ _α in (α₀ - δ)..(α₀ + δ), (M / 2 : ℝ) = M * δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_const) (hcont.intervalIntegrable _ _) hpt
      have hMδ : M * δ ≤ solJ n u := hlower.trans hsub_int
      have hMpow : M ^ (1 + 1 / γ) = M * M ^ (1 / γ) := by
        rw [Real.rpow_add hM_pos, Real.rpow_one]
      have hδ_eq : δ = M ^ (1 / γ) / (2 * solKH u s) ^ (1 / γ) :=
        Real.div_rpow hM_pos.le (by positivity) _
      rw [hδ_eq] at hMδ
      have h2KH_pos : 0 < (2 * solKH u s) ^ (1 / γ) := Real.rpow_pos_of_pos (by positivity) _
      have hmul := mul_le_mul_of_nonneg_left hMδ h2KH_pos.le
      rw [hMpow]
      have hsimp : (2 * solKH u s) ^ (1 / γ) * (M * (M ^ (1 / γ) / (2 * solKH u s) ^ (1 / γ))) =
          M * M ^ (1 / γ) := by field_simp [h2KH_pos.ne']
      linarith
  -- Deduce Part 2 by taking `γ / (1 + γ)`-th power and multiplying by `√(n + 1)`.
  have hF2_ub : M ≤ (2 * solKH u s) ^ (1 / (1 + γ)) * (solJ n u) ^ (γ / (1 + γ)) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn _) hcore
      (by positivity : (0 : ℝ) ≤ γ / (1 + γ))
    have hexp1 : (1 + 1 / γ) * (γ / (1 + γ)) = 1 := by
      field_simp [hγ_pos.ne', (by linarith : 1 + γ ≠ 0)]; ring
    have hexp2 : (1 / γ) * (γ / (1 + γ)) = 1 / (1 + γ) := by
      field_simp [hγ_pos.ne', (by linarith : 1 + γ ≠ 0)]
    rw [← Real.rpow_mul hM_nn, hexp1, Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hJ_nn,
        ← Real.rpow_mul (by positivity), hexp2] at hpow
    exact hpow
  have hF1_ub : solF1 n u α₀ / solNormScale n u ≤
      Real.sqrt ((n : ℝ) + 1) * (2 * solKH u s) ^ (1 / (1 + γ)) * (solJ n u) ^ (γ / (1 + γ)) := by
    calc solF1 n u α₀ / solNormScale n u
        ≤ Real.sqrt ((n : ℝ) + 1) * M := solF1_div_normScale_le n u α₀
      _ ≤ Real.sqrt ((n : ℝ) + 1) * ((2 * solKH u s) ^ (1 / (1 + γ)) * (solJ n u) ^ (γ / (1 + γ))) :=
          mul_le_mul_of_nonneg_left hF2_ub (Real.sqrt_nonneg _)
      _ = Real.sqrt ((n : ℝ) + 1) * (2 * solKH u s) ^ (1 / (1 + γ)) * (solJ n u) ^ (γ / (1 + γ)) := by
          ring
  exact ⟨hcore, hF1_ub⟩

/-- **Theorem 8 (`theorem_sol_sup_to_haar_unit_half`):**
    100% zero-threshold `sup_α`-to-Haar scalar concentration bridge at `‖u‖ = 1, s = 1/2`:
    for EVERY `n : ℕ` and EVERY `u : ℂ` with `‖u‖ = 1`,
    `⨆ α : ℝ, F_n(α) / 2^{n/2} ≤ √(n + 1) · (2 K_H(u, 1/2))^{4/5} · J_n(u)^{1/5}`. -/
theorem theorem_sol_sup_to_haar_unit_half (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) :
    (⨆ α : ℝ, solF1 n u α / solNormScale n u) ≤
      Real.sqrt ((n : ℝ) + 1) * (2 * solKH u (1 / 2)) ^ ((4 : ℝ) / 5) * (solJ n u) ^ ((1 : ℝ) / 5) := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  obtain ⟨hρ, hCs, _⟩ := theorem_sol_Z_moment_unit_half n u hu
  -- Prove unconditionally `1 ≤ 2 * solKH u (1/2) * (1/2)^(1/4)` (so `harc` holds for ALL `α`).
  have hKH_ge : (1 : ℝ) ≤ 2 * solKH u (1 / 2) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / 2) := by
    have hCs_ge1 : (1 : ℝ) ≤ solCs u (1 / 2) := by
      rw [hCs]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith
      have hsqrt3_gt : 1 < Real.sqrt 3 := by nlinarith
      have hsqrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith
      have hpos : 0 < 2 * Real.sqrt 2 - 1 - Real.sqrt 3 := by
        have : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by nlinarith
        nlinarith
      have hle1 : 2 * Real.sqrt 2 - 1 - Real.sqrt 3 ≤ 1 := by linarith
      exact (one_le_inv₀ hpos).mpr hle1
    have h3pi_gt1 : (1 : ℝ) ≤ 3 * Real.pi := by linarith [Real.two_le_pi]
    have hrpow1 : (1 : ℝ) ≤ (3 * Real.pi) ^ ((1 / 2 : ℝ) / 2) :=
      Real.one_le_rpow h3pi_gt1 (by norm_num)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (solCs u (1 / 2)) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (solCs u (1 / 2)) := Real.sqrt_le_sqrt hCs_ge1
    have hKH_ge2 : (2 : ℝ) ≤ solKH u (1 / 2) := by
      unfold solKH; nlinarith
    have hhalf_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / 2) := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 / 2 : ℝ) / 2 ≤ 1)
      simpa [Real.rpow_one] using this
    nlinarith
  have hpoint : ∀ α : ℝ,
      solF1 n u α / solNormScale n u ≤
        Real.sqrt ((n : ℝ) + 1) * (2 * solKH u (1 / 2)) ^ ((4 : ℝ) / 5) * (solJ n u) ^ ((1 : ℝ) / 5) := by
    intro α
    have harc : solF2 n u α ≤ 2 * solKH u (1 / 2) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / 2) :=
      (theorem_sol_F2_le_one n u α).2.trans hKH_ge
    have hbr := (theorem_sol_sup_to_haar_scalar_bridge n u hu_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hρ α harc).2
    have he1 : (1 : ℝ) / (1 + (1 / 2 : ℝ) / 2) = 4 / 5 := by norm_num
    have he2 : ((1 / 2 : ℝ) / 2) / (1 + (1 / 2 : ℝ) / 2) = 1 / 5 := by norm_num
    simpa only [he1, he2] using hbr
  exact ciSup_le hpoint

/-- **Theorem 9 (`theorem_sol_perron_frobenius_T2_invariance`):**
    Exact real-space Perron–Frobenius invariance `(T_2)_* μ_n^{(u)} = μ_{n-1}^{(u)}` (`Wave 262C` `(1.5)`):
    for EVERY `n : ℕ`, `u : ℂ`, and `ψ : ℝ`,
    `1/2 · (f_{n+1}^{(u)}(ψ / 2) + f_{n+1}^{(u)}((ψ + 1) / 2)) = f_n^{(u)}(ψ)`. -/
theorem theorem_sol_perron_frobenius_T2_invariance (n : ℕ) (u : ℂ) (ψ : ℝ) :
    (1 / 2 : ℝ) * (solColL2Sq (n + 1) u (ψ / 2) + solColL2Sq (n + 1) u ((ψ + 1) / 2)) =
      solColL2Sq n u ψ := by
  let P : ℕ → ℕ → ℝ → ℂ := fun m s φ =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => solWeight w = s),
      eReal (-(φ * 3 * (solE m w : ℝ)))
  have hcol : ∀ (m : ℕ) (φ : ℝ),
      solColL2Sq m u φ =
        ((1 + ‖u‖ ^ 2) ^ m)⁻¹ * ∑ s ∈ Finset.range (m + 1), (‖u‖ ^ 2) ^ s * ‖P m s φ‖ ^ 2 := by
    intro m φ
    unfold solColL2Sq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    unfold solNormBlockOp
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (solNormScale_pos m u)), inv_pow, solNormScale_sq,
        solBlockOp_basisVec_zero m u φ hs_le]
    unfold solBlockKernel
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm s 2, pow_mul]
    have hsum_eq :
        ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => solWeight w = s),
          eReal (-(φ * (3 : ℝ) ^ ((0 : ℤ) + 1) * (solE m w : ℝ))) = P m s φ := by
      dsimp [P]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [zpow_one]
    exact congrArg (fun z : ℂ => ((1 + ‖u‖ ^ 2) ^ m)⁻¹ * ((‖u‖ ^ 2) ^ s * ‖z‖ ^ 2)) hsum_eq
  -- Split `P (n+1) s (ψ/2)` and `P (n+1) s ((ψ+1)/2)` by the last bit `w (Fin.last n)`.
  have hsplitP : ∀ s : ℕ,
      (1 / 2 : ℝ) * (‖P (n + 1) s (ψ / 2)‖ ^ 2 + ‖P (n + 1) s ((ψ + 1) / 2)‖ ^ 2) =
      ‖P n s ψ‖ ^ 2 + (if 1 ≤ s then ‖P n (s - 1) ψ‖ ^ 2 else 0) := by
    intro s
    let A : ℂ := P n s ψ
    let B : ℂ := if 1 ≤ s then eReal (-(ψ / 2 * 3 * ((3 ^ (s - 1) : ℕ) : ℝ))) * P n (s - 1) ψ else 0
    have hP_eval : ∀ (ε : ℝ) (hε : ε = 0 ∨ ε = 1),
        P (n + 1) s ((ψ + ε) / 2) = A + (if ε = 0 then 1 else -1) * B := by
      intro ε hε
      dsimp [P]
      set W := Finset.univ.filter (fun w : Fin (n + 1) → Bool => solWeight w = s)
      set W0 := W.filter (fun w => w (Fin.last n) = false)
      set W1 := W.filter (fun w => w (Fin.last n) = true)
      have hWpart : W = W0 ∪ W1 := by
        ext w; simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hw; cases h : w (Fin.last n) <;> simp [hw]
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hWdisj : Disjoint W0 W1 := by
        rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; cases h2
      rw [hWpart, Finset.sum_union hWdisj]
      have hsum0 : ∑ w ∈ W0, eReal (-((ψ + ε) / 2 * 3 * (solE (n + 1) w : ℝ))) = A := by
        dsimp [A, P]
        refine Finset.sum_bij (fun w _ => walkInit w) ?_ ?_ ?_ ?_
        · intro w hw
          obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
          have hwt : solWeight w = s := (Finset.mem_filter.mp hWmem).2
          have := solWeight_snoc_decomp w
          rw [hlast] at this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwt.symm.trans this |>.symm⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := (Finset.mem_filter.mp hw₁).2
          have h2 := (Finset.mem_filter.mp hw₂).2
          rw [walk_eq_snoc w₁, walk_eq_snoc w₂, h1, h2, heq]
        · intro w' hw'
          have hwt' : solWeight w' = s := (Finset.mem_filter.mp hw').2
          refine ⟨walkSnoc w' false, ?_, walkInit_snoc w' false⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkSnoc_last w' false⟩
          rw [solWeight_snoc_decomp, walkInit_snoc, walkSnoc_last]; simpa using hwt'
        · intro w hw
          have hlast := (Finset.mem_filter.mp hw).2
          rw [solE_snoc_decomp, hlast]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat]
          rcases hε with rfl | rfl
          · congr 1; ring
          · have harg : -((ψ + 1) / 2 * 3 * (2 * (solE n (walkInit w) : ℝ))) =
                -(ψ * 3 * (solE n (walkInit w) : ℝ)) + ((-(3 * solE n (walkInit w) : ℤ) : ℤ) : ℝ) := by
              push_cast; ring
            rw [harg, eReal_add_int]
      have hsum1 : ∑ w ∈ W1, eReal (-((ψ + ε) / 2 * 3 * (solE (n + 1) w : ℝ))) =
          (if ε = 0 then 1 else -1) * B := by
        by_cases hs1 : 1 ≤ s
        · dsimp [B, P]
          simp only [hs1, ↓reduceIte]
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_bij (fun w _ => walkInit w) ?_ ?_ ?_ ?_
          · intro w hw
            obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
            have hwt : solWeight w = s := (Finset.mem_filter.mp hWmem).2
            have hdec := solWeight_snoc_decomp w
            rw [hlast] at hdec
            simp only [↓reduceIte] at hdec
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have h1 := (Finset.mem_filter.mp hw₁).2
            have h2 := (Finset.mem_filter.mp hw₂).2
            rw [walk_eq_snoc w₁, walk_eq_snoc w₂, h1, h2, heq]
          · intro w' hw'
            have hwt' : solWeight w' = s - 1 := (Finset.mem_filter.mp hw').2
            refine ⟨walkSnoc w' true, ?_, walkInit_snoc w' true⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkSnoc_last w' true⟩
            rw [solWeight_snoc_decomp, walkInit_snoc, walkSnoc_last]
            simp only [↓reduceIte]; omega
          · intro w hw
            obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
            have hwt : solWeight w = s := (Finset.mem_filter.mp hWmem).2
            have hdec := solWeight_snoc_decomp w
            rw [hlast] at hdec; simp only [↓reduceIte] at hdec
            have hwt_init : solWeight (walkInit w) = s - 1 := by omega
            rw [solE_snoc_decomp, hlast, hwt_init]
            simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            rcases hε with rfl | rfl
            · simp only [↓reduceIte, one_mul, ← eReal_add]
              congr 1; ring
            · simp only [one_ne_zero, ↓reduceIte, neg_one_mul]
              have hodd : Odd (3 * 3 ^ (s - 1)) := (by decide : Odd 3).mul (by decide : Odd 3).pow
              obtain ⟨m, hm⟩ := hodd
              have harg : -((ψ + 1) / 2 * 3 * (2 * (solE n (walkInit w) : ℝ) + ((3 ^ (s - 1) : ℕ) : ℝ))) =
                  (-(ψ / 2 * 3 * ((3 ^ (s - 1) : ℕ) : ℝ)) + -(ψ * 3 * (solE n (walkInit w) : ℝ))) +
                  (1 / 2 : ℝ) + ((-(3 * solE n (walkInit w) + m + 1 : ℤ) : ℤ) : ℝ) := by
                have hmR : (3 : ℝ) * ((3 ^ (s - 1) : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
                  exact_mod_cast hm
                push_cast at hmR ⊢
                nlinarith
              rw [harg, eReal_add_int, eReal_add, eReal_add, eReal_half]
              ring
        · have hs0 : s = 0 := by omega
          subst hs0
          have hW1_empty : W1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
            have hwt : solWeight w = 0 := (Finset.mem_filter.mp hWmem).2
            have hdec := solWeight_snoc_decomp w
            rw [hlast] at hdec; simp only [↓reduceIte] at hdec
            omega
          rw [hW1_empty, Finset.sum_empty]
          dsimp [B]; simp
      rw [hsum0, hsum1]
    have hplus := hP_eval 0 (.inl rfl)
    have hminus := hP_eval 1 (.inr rfl)
    simp only [add_zero, ↓reduceIte, one_mul] at hplus
    simp only [one_ne_zero, ↓reduceIte, neg_one_mul] at hminus
    rw [hplus, hminus]
    -- Parallelogram law `1/2 * (‖A + B‖² + ‖A - B‖²) = ‖A‖² + ‖B‖²`.
    have hpara : (1 / 2 : ℝ) * (‖A + B‖ ^ 2 + ‖A + -B‖ ^ 2) = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
      have h1 : ‖A + B‖ ^ 2 = (A + B).re ^ 2 + (A + B).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : ‖A + -B‖ ^ 2 = (A + -B).re ^ 2 + (A + -B).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hA : ‖A‖ ^ 2 = A.re ^ 2 + A.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hB : ‖B‖ ^ 2 = B.re ^ 2 + B.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1, h2, hA, hB]
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [hpara]
    congr 1
    dsimp [B]
    split_ifs
    · rw [norm_mul, norm_eReal, one_mul]
    · simp
  -- Substitute `hsplitP` and collect `s = 0..n+1`.
  rw [hcol (n + 1) (ψ / 2), hcol (n + 1) ((ψ + 1) / 2), hcol n ψ]
  have hcombine :
      (1 / 2 : ℝ) *
        (((1 + ‖u‖ ^ 2) ^ (n + 1))⁻¹ * ∑ s ∈ Finset.range (n + 2), (‖u‖ ^ 2) ^ s * ‖P (n + 1) s (ψ / 2)‖ ^ 2 +
         ((1 + ‖u‖ ^ 2) ^ (n + 1))⁻¹ * ∑ s ∈ Finset.range (n + 2), (‖u‖ ^ 2) ^ s * ‖P (n + 1) s ((ψ + 1) / 2)‖ ^ 2) =
      ((1 + ‖u‖ ^ 2) ^ (n + 1))⁻¹ *
        ∑ s ∈ Finset.range (n + 2),
          (‖u‖ ^ 2) ^ s * ((1 / 2 : ℝ) * (‖P (n + 1) s (ψ / 2)‖ ^ 2 + ‖P (n + 1) s ((ψ + 1) / 2)‖ ^ 2)) := by
    rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hcombine]
  simp_rw [hsplitP, mul_add, Finset.sum_add_distrib]
  have hP_zero_top : P n (n + 1) ψ = 0 := by
    dsimp [P]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwt : solWeight w = n + 1 := (Finset.mem_filter.mp hw).2
    have hle := solWeight_le n w
    omega
  have hsum1 :
      ∑ s ∈ Finset.range (n + 2), (‖u‖ ^ 2) ^ s * ‖P n s ψ‖ ^ 2 =
      ∑ s ∈ Finset.range (n + 1), (‖u‖ ^ 2) ^ s * ‖P n s ψ‖ ^ 2 := by
    rw [Finset.sum_range_succ, hP_zero_top, norm_zero, zero_pow (by decide), mul_zero, add_zero]
  have hsum2 :
      ∑ s ∈ Finset.range (n + 2), (‖u‖ ^ 2) ^ s * (if 1 ≤ s then ‖P n (s - 1) ψ‖ ^ 2 else 0) =
      ‖u‖ ^ 2 * ∑ s ∈ Finset.range (n + 1), (‖u‖ ^ 2) ^ s * ‖P n s ψ‖ ^ 2 := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have hnot10 : ¬ (1 ≤ 0) := by omega
    simp only [hnot10, ↓reduceIte, mul_zero, add_zero, Nat.add_sub_cancel, Nat.le_add_left]
    refine Finset.sum_congr rfl fun s _ => by rw [pow_succ]; ring
  rw [hsum1, hsum2]
  have hpos : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hpos]

/-- **Theorem 10 (`theorem_sol_3adic_shift_Kk_mod3`):**
    Exact arithmetic `3`-adic lattice-shift congruence (`Wave 262C` Theorem 3(1)):
    for EVERY `L : ℕ`, `k ≥ 1`, and ANY integers `q_k, K_k` satisfying
    `3^k * q_k = 1 + K_k * 2^L`, we have `K_k ≡ -(-1)^L [ZMOD 3]` and `¬ ((3 : ℤ) ∣ K_k)`. -/
theorem theorem_sol_3adic_shift_Kk_mod3 (L k : ℕ) (hk : 1 ≤ k) (q_k K_k : ℤ)
    (heq : (3 : ℤ) ^ k * q_k = 1 + K_k * (2 : ℤ) ^ L) :
    K_k ≡ -((-1 : ℤ) ^ L) [ZMOD 3] ∧ ¬ ((3 : ℤ) ∣ K_k) := by
  have h3dvd : (3 : ℤ) ∣ (3 : ℤ) ^ k * q_k :=
    dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) _
  have h2mod : (2 : ℤ) ^ L ≡ (-1 : ℤ) ^ L [ZMOD 3] :=
    Int.ModEq.pow L (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])
  have hsum : 1 + K_k * (-1 : ℤ) ^ L ≡ 0 [ZMOD 3] := by
    have h1 : 1 + K_k * (2 : ℤ) ^ L ≡ 0 [ZMOD 3] := by
      rw [← heq]; exact Int.modEq_zero_iff_dvd.mpr h3dvd
    have h2 : 1 + K_k * (2 : ℤ) ^ L ≡ 1 + K_k * (-1 : ℤ) ^ L [ZMOD 3] :=
      Int.ModEq.add_left 1 (Int.ModEq.mul_left K_k h2mod)
    exact h2.symm.trans h1
  have hmul := Int.ModEq.mul_right ((-1 : ℤ) ^ L) hsum
  have hsq : (-1 : ℤ) ^ L * (-1 : ℤ) ^ L = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hlin : (-1 : ℤ) ^ L + K_k ≡ 0 [ZMOD 3] := by
    have hrew : (1 + K_k * (-1 : ℤ) ^ L) * (-1 : ℤ) ^ L = (-1 : ℤ) ^ L + K_k := by
      calc (1 + K_k * (-1 : ℤ) ^ L) * (-1 : ℤ) ^ L
          = (-1 : ℤ) ^ L + K_k * ((-1 : ℤ) ^ L * (-1 : ℤ) ^ L) := by ring
        _ = (-1 : ℤ) ^ L + K_k := by rw [hsq, mul_one]
    simpa only [hrew, zero_mul] using hmul
  have hcongr : K_k ≡ -((-1 : ℤ) ^ L) [ZMOD 3] := by
    have hsub := Int.ModEq.sub_right ((-1 : ℤ) ^ L) hlin
    simpa [add_sub_cancel_left] using hsub
  have hndvd : ¬ ((3 : ℤ) ∣ K_k) := by
    intro hdvd
    have h0 : K_k ≡ 0 [ZMOD 3] := Int.modEq_zero_iff_dvd.mpr hdvd
    have hbad : (-((-1 : ℤ) ^ L)) ≡ 0 [ZMOD 3] := hcongr.symm.trans h0
    have h3u : (3 : ℤ) ∣ (-((-1 : ℤ) ^ L)) := Int.modEq_zero_iff_dvd.mp hbad
    rcases neg_one_pow_eq_or ℤ L with h | h <;> (rw [h] at h3u; omega)
  exact ⟨hcongr, hndvd⟩

/-- **Theorem 11 (`theorem_sol_2adic_suffix_dvd_iff`):**
    Exact `2`-adic suffix divisibility characterization (`Wave 262C` Theorem 3(2)):
    for EVERY `L : ℕ`, `m ≤ L`, and binary walk `w : Fin L → Bool`,
    `2^m ∣ solE L w ↔ ∀ a : Fin L, L - m ≤ a.val → w a = false`. -/
theorem theorem_sol_2adic_suffix_dvd_iff (L m : ℕ) (hm : m ≤ L) (w : Fin L → Bool) :
    2 ^ m ∣ solE L w ↔ ∀ a : Fin L, L - m ≤ a.val → w a = false := by
  induction m generalizing L with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.sub_zero, true_iff]
    intro a ha; exact absurd ha (not_le.mpr a.isLt)
  | succ m ih =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hm' : m ≤ L' := by omega
    have h3odd : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => Nat.odd_iff.mp (by decide : Odd 3).pow
    constructor
    · intro hdvd
      have h2dvd : 2 ∣ solE (L' + 1) w := (dvd_pow_self 2 (by omega : m + 1 ≠ 0)).trans hdvd
      have hlast : w (Fin.last L') = false := by
        rw [solE_snoc_decomp] at h2dvd
        cases h : w (Fin.last L')
        · rfl
        · simp only [h, ↓reduceIte] at h2dvd
          have hmod := Nat.mod_eq_zero_of_dvd h2dvd
          rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, h3odd] at hmod
          omega
      rw [solE_snoc_decomp, hlast] at hdvd
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdvd
      rw [pow_succ'] at hdvd
      have hdvd_init : 2 ^ m ∣ solE L' (walkInit w) :=
        (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd
      have hinit := (ih L' hm' (walkInit w)).mp hdvd_init
      intro a ha
      refine Fin.lastCases (fun _ => hlast) (fun j hj => ?_) a ha
      exact hinit j (by simp only [Fin.val_castSucc] at hj; omega)
    · intro hall
      have hlast : w (Fin.last L') = false := hall (Fin.last L') (by simp)
      have hinit : ∀ j : Fin L', L' - m ≤ j.val → walkInit w j = false := fun j hj =>
        hall j.castSucc (by simp only [Fin.val_castSucc]; omega)
      have hdvd_init : 2 ^ m ∣ solE L' (walkInit w) := (ih L' hm' (walkInit w)).mpr hinit
      rw [solE_snoc_decomp, hlast]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ']
      exact Nat.mul_dvd_mul_left 2 hdvd_init

/-- Truncate a binary walk `w : Fin L → Bool` to its prefix of length `L - m` (`m ≤ L`). -/
private def walkTrunc {L m : ℕ} (hm : m ≤ L) (w : Fin L → Bool) : Fin (L - m) → Bool :=
  fun a => w ⟨a.val, by omega⟩

/-- Zero-pad a binary walk `w' : Fin (L - m) → Bool` by `m` trailing `false` bits. -/
private def walkZeroPad {L m : ℕ} (_hm : m ≤ L) (w' : Fin (L - m) → Bool) : Fin L → Bool :=
  fun a => if h : a.val < L - m then w' ⟨a.val, h⟩ else false

private lemma solE_and_weight_of_zero_suffix {L m : ℕ} (hm : m ≤ L) (w : Fin L → Bool)
    (hsuf : ∀ a : Fin L, L - m ≤ a.val → w a = false) :
    solWeight w = solWeight (walkTrunc hm w) ∧ solE L w = 2 ^ m * solE (L - m) (walkTrunc hm w) := by
  have hwt : solWeight w = solWeight (walkTrunc hm w) := by
    unfold solWeight walkTrunc
    refine Finset.card_bij (fun a ha =>
        ⟨a.val, by
          have hwa : w a = true := (Finset.mem_filter.mp ha).2
          by_contra hge
          have hf := hsuf a (by omega)
          rw [hf] at hwa; cases hwa⟩) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin (L - m) => x.val) heq)
    · intro a ha
      refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩,
        Fin.ext rfl⟩
  have hpref : ∀ a : Fin (L - m),
      solPrefixCount w ⟨a.val, by omega⟩ = solPrefixCount (walkTrunc hm w) a := by
    intro a
    unfold solPrefixCount walkTrunc
    refine Finset.card_bij (fun b hb =>
        ⟨b.val, by
          have hlt : b < (⟨a.val, by omega⟩ : Fin L) := (Finset.mem_filter.mp hb).2.1
          have : b.val < a.val := hlt
          omega⟩) ?_ ?_ ?_
    · intro b hb
      obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hwb⟩
    · intro b₁ _ b₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin (L - m) => x.val) heq)
    · intro b hb
      obtain ⟨_, hlt, hwb⟩ := Finset.mem_filter.mp hb
      refine ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hwb⟩, Fin.ext rfl⟩
  have hE : solE L w = 2 ^ m * solE (L - m) (walkTrunc hm w) := by
    unfold solE
    rw [Finset.mul_sum]
    have hsplit : ∑ a : Fin L, (if w a = true then 2 ^ (L - 1 - a.val) * 3 ^ solPrefixCount w a else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin L => a.val < L - m),
          (if w a = true then 2 ^ (L - 1 - a.val) * 3 ^ solPrefixCount w a else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin L => a.val < L - m)]
      have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin L => ¬ a.val < L - m),
          (if w a = true then 2 ^ (L - 1 - a.val) * 3 ^ solPrefixCount w a else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hge : L - m ≤ a.val := by have := (Finset.mem_filter.mp ha).2; omega
        simp [hsuf a hge]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ heq; exact Fin.ext (congrArg (fun x : Fin (L - m) => x.val) heq)
    · intro a _
      exact ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩
    · intro a ha
      have hlt : a.val < L - m := (Finset.mem_filter.mp ha).2
      have hpr := hpref ⟨a.val, hlt⟩
      have haeq : (⟨a.val, by omega⟩ : Fin L) = a := Fin.ext rfl
      rw [haeq] at hpr
      rw [hpr]
      by_cases hwa : w a = true
      · have hwa' : walkTrunc hm w ⟨a.val, hlt⟩ = true := hwa
        simp only [hwa, hwa', ↓reduceIte]
        have hexp : L - 1 - a.val = m + (L - m - 1 - a.val) := by omega
        rw [hexp, pow_add]; ring
      · have hwa' : walkTrunc hm w ⟨a.val, hlt⟩ ≠ true := hwa
        simp [hwa, hwa']
  exact ⟨hwt, hE⟩

/-- **Theorem 12 (`theorem_sol_2adic_suffix_annihilation_rg`):**
    Exact `2`-adic suffix-annihilation RG identity (`Wave 262C` `(3.2)`):
    for EVERY `L : ℕ`, `m ≤ L`, `φ : ℝ`, `u : ℂ`, `v : ℤ → ℂ`, and `j : ℤ` with `(L : ℤ) - 1 ≤ j`,
    `2^{-m} ∑_{a=0}^{2^m - 1} B̃_L(φ + a / 2^m) v (j) = (1 + ‖u‖²)^{-m/2} B̃_{L - m}(2^m φ) v (j)`. -/
theorem theorem_sol_2adic_suffix_annihilation_rg
    (L m : ℕ) (hm : m ≤ L) (u : ℂ) (φ : ℝ) (v : ℤ → ℂ) (j : ℤ) (hj : (L : ℤ) - 1 ≤ j) :
    ((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
        solNormBlockOp L u (φ + (a : ℝ) / (2 : ℝ) ^ m) v j =
      (((solNormScale m u)⁻¹ : ℝ) : ℂ) * solNormBlockOp (L - m) u ((2 : ℝ) ^ m * φ) v j := by
  have hscale : solNormScale L u = solNormScale m u * solNormScale (L - m) u := by
    unfold solNormScale
    rw [← pow_add, Nat.add_sub_of_le hm]
  -- Reduce to the unnormalized operator identity `2^{-m} ∑_a B_L(φ + a/2^m) v j = B_{L-m}(2^m φ) v j`.
  suffices hunnorm :
      ((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
          solBlockOp L u (φ + (a : ℝ) / (2 : ℝ) ^ m) v j =
        solBlockOp (L - m) u ((2 : ℝ) ^ m * φ) v j by
    unfold solNormBlockOp
    rw [← Finset.mul_sum, mul_left_comm, hunnorm, hscale, mul_inv]
    push_cast; ring
  have h2m_neC : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  -- Kernel identity for every `i ≥ -1` and `r ≤ L`.
  have hker : ∀ (i : ℤ) (_hi : -1 ≤ i) (r : ℕ) (_hr : r ≤ L),
      ((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
          solBlockKernel L u (φ + (a : ℝ) / (2 : ℝ) ^ m) i r =
        if r ≤ L - m then solBlockKernel (L - m) u ((2 : ℝ) ^ m * φ) i r else 0 := by
    intro i hi r _hr
    set Wset : Finset (Fin L → Bool) := Finset.univ.filter (fun w : Fin L → Bool => solWeight w = r)
    have hswap :
        ((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
            solBlockKernel L u (φ + (a : ℝ) / (2 : ℝ) ^ m) i r =
        u ^ r * ∑ w ∈ Wset,
          eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
            (((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
              eReal (-((a : ℝ) / (2 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) := by
      unfold solBlockKernel
      rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      have hfac : ∀ a : ℕ,
          eReal (-((φ + (a : ℝ) / (2 : ℝ) ^ m) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) =
          eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
          eReal (-((a : ℝ) / (2 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) := fun a => by
        rw [← eReal_add]; congr 1; ring
      simp_rw [hfac, ← Finset.mul_sum]; ring
    rw [hswap]
    have hi1_nat : (i + 1 : ℤ) = ((i + 1).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have h3pow : (3 : ℝ) ^ (i + 1) = ((3 ^ (i + 1).toNat : ℕ) : ℝ) := by
      conv_lhs => rw [hi1_nat, zpow_natCast]
      norm_cast
    have hinner : ∀ w ∈ Wset,
        ((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
          eReal (-((a : ℝ) / (2 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) =
        if 2 ^ m ∣ solE L w then 1 else 0 := by
      intro w _
      by_cases hd : 2 ^ m ∣ solE L w
      · simp only [hd, ↓reduceIte]
        obtain ⟨q, hq⟩ := hd
        have hall1 : ∀ a : ℕ,
            eReal (-((a : ℝ) / (2 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) = 1 := fun a => by
          rw [h3pow, hq]
          have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
          have harg : -((a : ℝ) / (2 : ℝ) ^ m * ((3 ^ (i + 1).toNat : ℕ) : ℝ) * ((2 ^ m * q : ℕ) : ℝ)) =
              ((-(a * 3 ^ (i + 1).toNat * q : ℤ) : ℤ) : ℝ) := by
            push_cast; field_simp [h2ne]
          rw [harg]; exact eReal_int _
        rw [Finset.sum_congr rfl fun a _ => hall1 a]
        simp [h2m_neC]
      · simp only [hd, ↓reduceIte]
        have hndvdZ : ¬ (((2 ^ m : ℕ) : ℤ) ∣ -(3 ^ (i + 1).toNat * solE L w : ℤ)) := by
          intro hdiv
          have hdiv' : ((2 ^ m : ℕ) : ℤ) ∣ (3 ^ (i + 1).toNat : ℤ) * (solE L w : ℤ) := by
            have := dvd_neg.mp hdiv
            simpa using this
          have hcop : IsCoprime ((2 ^ m : ℕ) : ℤ) ((3 ^ (i + 1).toNat : ℕ) : ℤ) := by
            exact_mod_cast ((by decide : Nat.Coprime 2 3).pow m (i + 1).toNat).isCoprime
          exact hd (Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdiv')))
        have hrew : ∀ a : ℕ,
            eReal (-((a : ℝ) / (2 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) =
            eReal ((a : ℝ) * (((-(3 ^ (i + 1).toNat * solE L w : ℤ) : ℤ) : ℝ) / ((2 ^ m : ℕ) : ℝ))) := fun a => by
          rw [h3pow]; congr 1; push_cast; ring
        simp_rw [hrew]
        rw [sum_range_eReal_div_eq_zero (pow_pos (by omega : 0 < 2) m) hndvdZ (dvd_refl _), mul_zero]
    have hfilt :
        ∑ w ∈ Wset, eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
          (((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
            eReal (-((a : ℝ) / (2 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) =
        ∑ w ∈ Wset.filter (fun w => 2 ^ m ∣ solE L w),
          eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hinner w hw]
      split_ifs <;> simp
    rw [hfilt]
    by_cases hrLm : r ≤ L - m
    · simp only [hrLm, ↓reduceIte]
      unfold solBlockKernel
      congr 1
      refine Finset.sum_bij (fun w _ => walkTrunc hm w) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hWmem, hdvd⟩ := Finset.mem_filter.mp hw
        have hwt : solWeight w = r := (Finset.mem_filter.mp hWmem).2
        have hsuf := (theorem_sol_2adic_suffix_dvd_iff L m hm w).mp hdvd
        have hwt_eq := (solE_and_weight_of_zero_suffix hm w hsuf).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hsuf₁ := (theorem_sol_2adic_suffix_dvd_iff L m hm w₁).mp (Finset.mem_filter.mp hw₁).2
        have hsuf₂ := (theorem_sol_2adic_suffix_dvd_iff L m hm w₂).mp (Finset.mem_filter.mp hw₂).2
        ext a
        by_cases ha : a.val < L - m
        · exact congrFun heq ⟨a.val, ha⟩
        · rw [hsuf₁ a (by omega), hsuf₂ a (by omega)]
      · intro w' hw'
        have hwt' : solWeight w' = r := (Finset.mem_filter.mp hw').2
        let w := walkZeroPad hm w'
        have hsuf : ∀ a : Fin L, L - m ≤ a.val → w a = false := fun a ha => by
          dsimp [w, walkZeroPad]; simp [show ¬ a.val < L - m by omega]
        have htr : walkTrunc hm w = w' := by
          ext a; dsimp [walkTrunc, w, walkZeroPad]; simp [a.isLt]
        have ⟨hwt_w, _⟩ := solE_and_weight_of_zero_suffix hm w hsuf
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwt_w, htr, hwt']⟩,
          (theorem_sol_2adic_suffix_dvd_iff L m hm w).mpr hsuf⟩, htr⟩
      · intro w hw
        have hsuf := (theorem_sol_2adic_suffix_dvd_iff L m hm w).mp (Finset.mem_filter.mp hw).2
        have hE_eq := (solE_and_weight_of_zero_suffix hm w hsuf).2
        rw [hE_eq]; congr 1; push_cast; ring
    · simp only [hrLm, ↓reduceIte]
      have hempty : Wset.filter (fun w => 2 ^ m ∣ solE L w) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hWmem, hdvd⟩ := Finset.mem_filter.mp hw
        have hwt : solWeight w = r := (Finset.mem_filter.mp hWmem).2
        have hsuf := (theorem_sol_2adic_suffix_dvd_iff L m hm w).mp hdvd
        have hwt_eq := (solE_and_weight_of_zero_suffix hm w hsuf).1
        have hle := solWeight_le (L - m) (walkTrunc hm w)
        omega
      rw [hempty, Finset.sum_empty, mul_zero]
  unfold solBlockOp
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.range (L + 1),
      ((2 : ℂ) ^ m)⁻¹ * ∑ a ∈ Finset.range (2 ^ m),
        v (j - (r : ℤ)) * solBlockKernel L u (φ + (a : ℝ) / (2 : ℝ) ^ m) (j - (r : ℤ)) r =
      if r ≤ L - m then
        v (j - (r : ℤ)) * solBlockKernel (L - m) u ((2 : ℝ) ^ m * φ) (j - (r : ℤ)) r
      else 0 := by
    intro r hr
    have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.mul_sum, mul_left_comm, hker (j - (r : ℤ)) (by omega) r hrL]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt_eq : (Finset.range (L + 1)).filter (fun r => r ≤ L - m) = Finset.range (L - m + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt_eq]

/-- **Theorem 13 (`theorem_sol_blockOp_step_recurrence`):**
    Exact 1-step transfer recurrence for `solBlockOp`:
    for EVERY `L : ℕ`, `u : ℂ`, `φ : ℝ`, `v : ℤ → ℂ`, and `j : ℤ`,
    `B_{L+1}(φ) v (j) = B_L(2 φ) v (j) + u · e(-φ · 3^j) · B_L(2 φ) v (j - 1)`. -/
theorem theorem_sol_blockOp_step_recurrence (L : ℕ) (u : ℂ) (φ : ℝ) (v : ℤ → ℂ) (j : ℤ) :
    solBlockOp (L + 1) u φ v j =
      solBlockOp L u (2 * φ) v j +
      u * eReal (-(φ * (3 : ℝ) ^ j)) * solBlockOp L u (2 * φ) v (j - 1) := by
  -- Split `solBlockKernel (L + 1) u φ i r` by the last bit `w (Fin.last L)`.
  have hker : ∀ (i : ℤ) (r : ℕ),
      solBlockKernel (L + 1) u φ i r =
        (if r ≤ L then solBlockKernel L u (2 * φ) i r else 0) +
        (if 1 ≤ r then
          u * eReal (-(φ * (3 : ℝ) ^ (i + (r : ℤ)))) * solBlockKernel L u (2 * φ) i (r - 1)
         else 0) := by
    intro i r
    unfold solBlockKernel
    set W := Finset.univ.filter (fun w : Fin (L + 1) → Bool => solWeight w = r)
    set W0 := W.filter (fun w => w (Fin.last L) = false)
    set W1 := W.filter (fun w => w (Fin.last L) = true)
    have hWpart : W = W0 ∪ W1 := by
      ext w; simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw; cases h : w (Fin.last L) <;> simp [hw]
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hWdisj : Disjoint W0 W1 := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; cases h2
    rw [hWpart, Finset.sum_union hWdisj, mul_add]
    congr 1
    · by_cases hrL : r ≤ L
      · simp only [hrL, ↓reduceIte]
        congr 1
        refine Finset.sum_bij (fun w _ => walkInit w) ?_ ?_ ?_ ?_
        · intro w hw
          obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
          have hwt := (Finset.mem_filter.mp hWmem).2
          have hdec := solWeight_snoc_decomp w
          rw [hlast] at hdec
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwt.symm.trans hdec |>.symm⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := (Finset.mem_filter.mp hw₁).2
          have h2 := (Finset.mem_filter.mp hw₂).2
          rw [walk_eq_snoc w₁, walk_eq_snoc w₂, h1, h2, heq]
        · intro w' hw'
          have hwt' := (Finset.mem_filter.mp hw').2
          refine ⟨walkSnoc w' false, ?_, walkInit_snoc w' false⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkSnoc_last w' false⟩
          rw [solWeight_snoc_decomp, walkInit_snoc, walkSnoc_last]; simpa using hwt'
        · intro w hw
          have hlast := (Finset.mem_filter.mp hw).2
          rw [solE_snoc_decomp, hlast]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat]
          congr 1; ring
      · simp only [hrL, ↓reduceIte]
        have hW0_empty : W0 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
          have hwt := (Finset.mem_filter.mp hWmem).2
          have hdec := solWeight_snoc_decomp w
          rw [hlast] at hdec; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdec
          have hle := solWeight_le L (walkInit w)
          omega
        rw [hW0_empty, Finset.sum_empty, mul_zero]
    · by_cases hr1 : 1 ≤ r
      · simp only [hr1, ↓reduceIte]
        have hupow : u ^ r = u * u ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        rw [hupow]
        have hfactor :
            u * eReal (-(φ * (3 : ℝ) ^ (i + (r : ℤ)))) *
              (u ^ (r - 1) * ∑ w' ∈ Finset.univ.filter (fun w : Fin L → Bool => solWeight w = r - 1),
                eReal (-(2 * φ * (3 : ℝ) ^ (i + 1) * (solE L w' : ℝ)))) =
            u * u ^ (r - 1) *
              ∑ w' ∈ Finset.univ.filter (fun w : Fin L → Bool => solWeight w = r - 1),
                eReal (-(φ * (3 : ℝ) ^ (i + (r : ℤ)))) *
                eReal (-(2 * φ * (3 : ℝ) ^ (i + 1) * (solE L w' : ℝ))) := by
          rw [← Finset.mul_sum]; ring
        rw [hfactor]; congr 1
        refine Finset.sum_bij (fun w _ => walkInit w) ?_ ?_ ?_ ?_
        · intro w hw
          obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
          have hwt := (Finset.mem_filter.mp hWmem).2
          have hdec := solWeight_snoc_decomp w
          rw [hlast] at hdec; simp only [↓reduceIte] at hdec
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := (Finset.mem_filter.mp hw₁).2
          have h2 := (Finset.mem_filter.mp hw₂).2
          rw [walk_eq_snoc w₁, walk_eq_snoc w₂, h1, h2, heq]
        · intro w' hw'
          have hwt' := (Finset.mem_filter.mp hw').2
          refine ⟨walkSnoc w' true, ?_, walkInit_snoc w' true⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, walkSnoc_last w' true⟩
          rw [solWeight_snoc_decomp, walkInit_snoc, walkSnoc_last]
          simp only [↓reduceIte]; omega
        · intro w hw
          obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
          have hwt := (Finset.mem_filter.mp hWmem).2
          have hdec := solWeight_snoc_decomp w
          rw [hlast] at hdec; simp only [↓reduceIte] at hdec
          have hwt_init : solWeight (walkInit w) = r - 1 := by omega
          rw [solE_snoc_decomp, hlast, hwt_init, ← eReal_add]
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          congr 1
          have h3pow : (3 : ℝ) ^ (i + 1) * ((3 ^ (r - 1) : ℕ) : ℝ) = (3 : ℝ) ^ (i + (r : ℤ)) := by
            have hrZ : (i + (r : ℤ)) = (i + 1) + ((r - 1 : ℕ) : ℤ) := by omega
            conv_rhs => rw [hrZ, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
            push_cast; rfl
          calc -(φ * (3 : ℝ) ^ (i + 1) * (2 * (solE L (walkInit w) : ℝ) + ((3 ^ (r - 1) : ℕ) : ℝ)))
              = -(φ * ((3 : ℝ) ^ (i + 1) * ((3 ^ (r - 1) : ℕ) : ℝ))) +
                -(2 * φ * (3 : ℝ) ^ (i + 1) * (solE L (walkInit w) : ℝ)) := by ring
            _ = -(φ * (3 : ℝ) ^ (i + (r : ℤ))) +
                -(2 * φ * (3 : ℝ) ^ (i + 1) * (solE L (walkInit w) : ℝ)) := by rw [h3pow]
      · simp only [hr1, ↓reduceIte]
        have hr0 : r = 0 := by omega
        subst hr0
        have hW1_empty : W1 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hWmem, hlast⟩ := Finset.mem_filter.mp hw
          have hwt := (Finset.mem_filter.mp hWmem).2
          have hdec := solWeight_snoc_decomp w
          rw [hlast] at hdec; simp only [↓reduceIte] at hdec
          omega
        rw [hW1_empty, Finset.sum_empty, mul_zero]
  unfold solBlockOp
  simp_rw [hker, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ]
    have htop : ¬ (L + 1 ≤ L) := by omega
    simp only [htop, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [hrL]
  · rw [Finset.sum_range_succ', Finset.mul_sum]
    have hnot10 : ¬ (1 ≤ 0) := by omega
    simp only [hnot10, ↓reduceIte, mul_zero, add_zero, Nat.le_add_left,
               Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsub : j - ((r + 1 : ℕ) : ℤ) = (j - 1) - (r : ℤ) := by push_cast; ring
    have hadd : j - ((r + 1 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) = j := by ring
    rw [hadd, hsub]; ring

private lemma eReal_neg_quarter_eq (n : ℤ) :
    eReal (-((n : ℝ) / 4)) = (-Complex.I) ^ n := by
  have h1 : eReal (-(1 / 4 : ℝ)) = -Complex.I := by
    unfold eReal
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 4 : ℝ) : ℝ) : ℂ) =
        -(Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hpos : ∀ m : ℕ, eReal (-((m : ℝ) / 4)) = (-Complex.I) ^ m := fun m => by
    have : -((m : ℝ) / 4) = (m : ℝ) * (-(1 / 4 : ℝ)) := by ring
    rw [this, eReal_mul_nat, h1]
  cases n with
  | ofNat m => simpa [zpow_natCast] using hpos m
  | negSucc m =>
    have hneg : -(((Int.negSucc m : ℤ) : ℝ) / 4) = -(-(((m + 1 : ℕ) : ℝ) / 4)) := by
      push_cast; ring
    rw [hneg, eReal_neg, hpos (m + 1), zpow_negSucc]

private lemma negI_zpow_mod4 (a b : ℤ) (h : a % 4 = b % 4) :
    (-Complex.I) ^ a = (-Complex.I) ^ b := by
  have h4 : (-Complex.I) ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
      _ = 1 := by norm_num
  have hdiv : (4 : ℤ) ∣ a - b := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have ha : a = b + 4 * k := by linarith
  have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [ha, zpow_add₀ hne, zpow_mul, h4, one_zpow, mul_one]

private lemma solBlockOp_L2_add_one (φ : ℝ) (v : ℤ → ℂ) (j : ℤ) (hj : 1 ≤ j) :
    solBlockOp 2 1 (φ + 1) v j = solBlockOp 2 1 φ v j := by
  unfold solBlockOp solBlockKernel
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  have hi_nn : 0 ≤ j - (r : ℤ) + 1 := by omega
  have h3pow : (3 : ℝ) ^ (j - (r : ℤ) + 1) = ((3 ^ (j - (r : ℤ) + 1).toNat : ℕ) : ℝ) := by
    conv_lhs => rw [← Int.toNat_of_nonneg hi_nn, zpow_natCast]
    norm_cast
  have harg : -((φ + 1) * (3 : ℝ) ^ (j - (r : ℤ) + 1) * (solE 2 w : ℝ)) =
      -(φ * (3 : ℝ) ^ (j - (r : ℤ) + 1) * (solE 2 w : ℝ)) +
      ((-(3 ^ (j - (r : ℤ) + 1).toNat * solE 2 w : ℤ) : ℤ) : ℝ) := by
    rw [h3pow]; push_cast; ring
  rw [harg, eReal_add_int]

private lemma solBlockOp_L2_eval_mod4 (r : ℕ) (j : ℤ) (hj : 1 ≤ j) :
    solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) j =
      Complex.I ^ j *
        (if j.toNat % 2 = 0 then
          (1 : ℂ) - Complex.I * ((-Complex.I) ^ (r : ℤ) + (-Complex.I) ^ (2 * (r : ℤ)))
            - (-Complex.I) ^ (3 * (r : ℤ))
         else
          (1 : ℂ) - Complex.I * ((-Complex.I) ^ (3 * (r : ℤ)) + (-Complex.I) ^ (2 * (r : ℤ)))
            - (-Complex.I) ^ (r : ℤ)) := by
  unfold solBlockOp solBlockKernel
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  let w00 : Fin 2 → Bool := ![false, false]
  let w10 : Fin 2 → Bool := ![true, false]
  let w01 : Fin 2 → Bool := ![false, true]
  let w11 : Fin 2 → Bool := ![true, true]
  have hF0 : Finset.univ.filter (fun w : Fin 2 → Bool => solWeight w = 0) = {w00} := by decide
  have hF1 : Finset.univ.filter (fun w : Fin 2 → Bool => solWeight w = 1) = {w10, w01} := by decide
  have hF2 : Finset.univ.filter (fun w : Fin 2 → Bool => solWeight w = 2) = {w11} := by decide
  have hE00 : solE 2 w00 = 0 := by decide
  have hE10 : solE 2 w10 = 2 := by decide
  have hE01 : solE 2 w01 = 1 := by decide
  have hE11 : solE 2 w11 = 5 := by decide
  have hne10 : w10 ≠ w01 := by decide
  rw [hF0, hF1, hF2, Finset.sum_singleton, Finset.sum_pair hne10, Finset.sum_singleton]
  rw [hE00, hE10, hE01, hE11]
  simp only [one_pow, one_mul, Nat.cast_zero, sub_zero, mul_zero, neg_zero, eReal_zero, mul_one,
    Nat.cast_ofNat, Nat.cast_one]
  have hIj1 : Complex.I ^ (j - 1) = Complex.I ^ j * (-Complex.I) := by
    rw [sub_eq_add_neg, zpow_add₀ Complex.I_ne_zero, zpow_neg_one, Complex.inv_I]
  have hIj2 : Complex.I ^ (j - 2) = Complex.I ^ j * (-1) := by
    rw [sub_eq_add_neg, zpow_add₀ Complex.I_ne_zero]
    have h2 : Complex.I ^ (-2 : ℤ) = -1 := by
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, Complex.I_sq]; norm_num
    rw [h2]
  have hj_nat : (j : ℤ) = (j.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hj1_nat : j - 1 = ((j - 1).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have h3j : (3 : ℝ) ^ (j - 1 + 1) = ((3 ^ j.toNat : ℕ) : ℝ) := by
    conv_lhs => rw [sub_add_cancel, hj_nat, zpow_natCast]
    norm_cast
  have h3j1 : (3 : ℝ) ^ (j - 2 + 1) = ((3 ^ (j - 1).toNat : ℕ) : ℝ) := by
    have : j - 2 + 1 = j - 1 := by omega
    conv_lhs => rw [this, hj1_nat, zpow_natCast]
    norm_cast
  rw [hIj1, hIj2, h3j, h3j1]
  have he1 : eReal (-((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ) * 2)) =
      (-Complex.I) ^ ((r : ℤ) * (2 * 3 ^ j.toNat)) := by
    have : -((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ) * 2) =
        -((((r : ℤ) * (2 * 3 ^ j.toNat) : ℤ) : ℝ) / 4) := by push_cast; ring
    rw [this, eReal_neg_quarter_eq]
  have he2 : eReal (-((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ))) =
      (-Complex.I) ^ ((r : ℤ) * 3 ^ j.toNat) := by
    have : -((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ)) =
        -((((r : ℤ) * 3 ^ j.toNat : ℤ) : ℝ) / 4) := by push_cast; ring
    rw [this, eReal_neg_quarter_eq]
  have he3 : eReal (-((r : ℝ) / 4 * ((3 ^ (j - 1).toNat : ℕ) : ℝ) * 5)) =
      (-Complex.I) ^ ((r : ℤ) * (5 * 3 ^ (j - 1).toNat)) := by
    have : -((r : ℝ) / 4 * ((3 ^ (j - 1).toNat : ℕ) : ℝ) * 5) =
        -((((r : ℤ) * (5 * 3 ^ (j - 1).toNat) : ℤ) : ℝ) / 4) := by push_cast; ring
    rw [this, eReal_neg_quarter_eq]
  rw [he1, he2, he3]
  have h3mod : ∀ m : ℕ, (3 ^ m : ℤ) % 4 = if m % 2 = 0 then 1 else 3 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Int.mul_emod, ih]; split_ifs <;> omega
  have hj1_toNat : (j - 1).toNat = j.toNat - 1 := by omega
  have hj_pos : 1 ≤ j.toNat := by omega
  rw [hj1_toNat]
  have hm1 := h3mod j.toNat
  have hm2 := h3mod (j.toNat - 1)
  by_cases heven : j.toNat % 2 = 0
  · simp only [heven, ↓reduceIte] at hm1 ⊢
    have hodd : ¬ (j.toNat - 1) % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte] at hm2
    have hA : (-Complex.I) ^ ((r : ℤ) * 3 ^ j.toNat) = (-Complex.I) ^ (r : ℤ) :=
      negI_zpow_mod4 _ _ (by rw [Int.mul_emod, hm1, mul_one, Int.emod_emod])
    have hB : (-Complex.I) ^ ((r : ℤ) * (2 * 3 ^ j.toNat)) = (-Complex.I) ^ (2 * (r : ℤ)) :=
      negI_zpow_mod4 _ _ (by
        rw [show (r : ℤ) * (2 * 3 ^ j.toNat) = 2 * (r : ℤ) * 3 ^ j.toNat by ring,
            Int.mul_emod, hm1, mul_one, Int.emod_emod])
    have hC : (-Complex.I) ^ ((r : ℤ) * (5 * 3 ^ (j.toNat - 1))) = (-Complex.I) ^ (3 * (r : ℤ)) :=
      negI_zpow_mod4 _ _ (by
        rw [show (r : ℤ) * (5 * 3 ^ (j.toNat - 1)) = (r : ℤ) * 5 * 3 ^ (j.toNat - 1) by ring,
            Int.mul_emod, hm2]; omega)
    rw [hA, hB, hC]; ring
  · simp only [heven, ↓reduceIte] at hm1 ⊢
    have heven2 : (j.toNat - 1) % 2 = 0 := by omega
    simp only [heven2, ↓reduceIte] at hm2
    have hA : (-Complex.I) ^ ((r : ℤ) * 3 ^ j.toNat) = (-Complex.I) ^ (3 * (r : ℤ)) :=
      negI_zpow_mod4 _ _ (by rw [Int.mul_emod, hm1]; omega)
    have hB : (-Complex.I) ^ ((r : ℤ) * (2 * 3 ^ j.toNat)) = (-Complex.I) ^ (2 * (r : ℤ)) :=
      negI_zpow_mod4 _ _ (by
        rw [show (r : ℤ) * (2 * 3 ^ j.toNat) = (r : ℤ) * 2 * 3 ^ j.toNat by ring,
            Int.mul_emod, hm1]; omega)
    have hC : (-Complex.I) ^ ((r : ℤ) * (5 * 3 ^ (j.toNat - 1))) = (-Complex.I) ^ (r : ℤ) :=
      negI_zpow_mod4 _ _ (by
        rw [show (r : ℤ) * (5 * 3 ^ (j.toNat - 1)) = (r : ℤ) * 5 * 3 ^ (j.toNat - 1) by ring,
            Int.mul_emod, hm2]; omega)
    rw [hA, hB, hC]; ring

/-- **Theorem 14 (`theorem_sol_L3_exact_flatness_witness`):**
    Exact zero-float `L = 3, u = 1` flatness witness (`Wave 262C` Theorem 3(4)):
    on the period-`4` vector `v(s) = i^s`, for EVERY `r ∈ {0, ..., 7}` and EVERY 4-point
    window `[j₀, j₀ + 4)` (`j₀ ≥ 2`),
    `∑_{j = j₀}^{j₀ + 3} ‖(B_3(r / 8) v)(j)‖² = 8 · ∑_{j = j₀}^{j₀ + 3} ‖v(j)‖² = 32` identically! -/
theorem theorem_sol_L3_exact_flatness_witness (r : ℕ) (hr : r < 8) (j₀ : ℤ) (hj₀ : 2 ≤ j₀) :
    ∑ j ∈ Finset.Ico j₀ (j₀ + 4),
      ‖solBlockOp 3 1 ((r : ℝ) / 8) (fun s : ℤ => Complex.I ^ s) j‖ ^ 2 =
    8 * ∑ j ∈ Finset.Ico j₀ (j₀ + 4), ‖(Complex.I : ℂ) ^ j‖ ^ 2 := by
  let v : ℤ → ℂ := fun s => Complex.I ^ s
  have hv_sum : ∑ j ∈ Finset.Ico j₀ (j₀ + 4), ‖v j‖ ^ 2 = 4 := by
    have h1 : ∀ j : ℤ, ‖v j‖ ^ 2 = 1 := fun j => by
      dsimp [v]; rw [norm_zpow, Complex.norm_I, one_zpow, one_pow]
    simp_rw [h1, Finset.sum_const, Int.card_Ico]; norm_num
  rw [hv_sum]
  change ∑ j ∈ Finset.Ico j₀ (j₀ + 4), ‖solBlockOp 3 1 ((r : ℝ) / 8) v j‖ ^ 2 = 8 * 4
  -- Reduce `B_3(r/8)` to `B_2(r/4)` via `theorem_sol_blockOp_step_recurrence`.
  have hstep : ∀ j : ℤ,
      solBlockOp 3 1 ((r : ℝ) / 8) v j =
        solBlockOp 2 1 ((r : ℝ) / 4) v j +
        eReal (-((r : ℝ) / 8 * (3 : ℝ) ^ j)) * solBlockOp 2 1 ((r : ℝ) / 4) v (j - 1) := fun j => by
    have h := theorem_sol_blockOp_step_recurrence 2 1 ((r : ℝ) / 8) v j
    have h2 : 2 * ((r : ℝ) / 8) = (r : ℝ) / 4 := by ring
    simpa [h2] using h
  simp_rw [hstep]
  have h2pow : (-Complex.I) ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, neg_sq, Complex.I_sq]
  have h3pow : (-Complex.I) ^ (3 : ℤ) = Complex.I := by
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, pow_succ, neg_sq, Complex.I_sq]; ring
  -- Split into odd `r` (disjoint supports: instant `16 + 16 = 32` via Wave 262!) and even `r` (`r/8 = k/4`).
  by_cases hodd : r % 2 = 1
  · -- Odd `r ∈ {1, 3, 5, 7}`: `B_2(r/4) v j = 0 ∨ B_2(r/4) v (j - 1) = 0` for every `j ≥ 2`!
    set r' : ℕ := r % 4
    have hr'_lt : r' < 4 := Nat.mod_lt r (by omega)
    have hr'_cases : r' = 1 ∨ r' = 3 := by omega
    have hshift_L2 : ∀ j : ℤ, 1 ≤ j →
        solBlockOp 2 1 ((r : ℝ) / 4) v j = solBlockOp 2 1 ((r' : ℝ) / 4) v j := by
      intro j hj
      by_cases hr4 : r < 4
      · have : r' = r := Nat.mod_eq_of_lt hr4
        rw [this]
      · have : r' = r - 4 := by omega
        have harg : (r : ℝ) / 4 = (r' : ℝ) / 4 + 1 := by
          have hrR : (r : ℝ) = (r' : ℝ) + 4 := by exact_mod_cast (by omega : r = r' + 4)
          rw [hrR]; ring
        rw [harg, solBlockOp_L2_add_one _ _ _ hj]
    have hdisj : ∀ j : ℤ, 2 ≤ j →
        solBlockOp 2 1 ((r : ℝ) / 4) v j = 0 ∨ solBlockOp 2 1 ((r : ℝ) / 4) v (j - 1) = 0 := by
      intro j hj
      rw [hshift_L2 j (by omega), hshift_L2 (j - 1) (by omega),
          solBlockOp_L2_eval_mod4 r' j (by omega), solBlockOp_L2_eval_mod4 r' (j - 1) (by omega)]
      have hsub_toNat : (j - 1).toNat = j.toNat - 1 := by omega
      rw [hsub_toNat]
      rcases hr'_cases with hr1 | hr3
      · rw [hr1]
        have hzero : (1 : ℂ) - Complex.I * ((-Complex.I) ^ (1 : ℤ) + (-Complex.I) ^ (2 * (1 : ℤ)))
            - (-Complex.I) ^ (3 * (1 : ℤ)) = 0 := by
          simp only [mul_one, zpow_one, h2pow, h3pow]; linear_combination Complex.I_sq
        simp only [Nat.cast_one]
        by_cases he : j.toNat % 2 = 0
        · left; simp only [he, ↓reduceIte]; rw [hzero, mul_zero]
        · right; have he1 : (j.toNat - 1) % 2 = 0 := by omega
          simp only [he1, ↓reduceIte]; rw [hzero, mul_zero]
      · rw [hr3]
        have h6 : (-Complex.I) ^ (2 * (3 : ℤ)) = -1 :=
          (negI_zpow_mod4 _ 2 (by omega)).trans h2pow
        have h9 : (-Complex.I) ^ (3 * (3 : ℤ)) = -Complex.I :=
          (negI_zpow_mod4 _ 1 (by omega)).trans (zpow_one _)
        have hzero : (1 : ℂ) - Complex.I * ((-Complex.I) ^ (3 * (3 : ℤ)) + (-Complex.I) ^ (2 * (3 : ℤ)))
            - (-Complex.I) ^ (3 : ℤ) = 0 := by
          rw [h9, h6, h3pow]; linear_combination Complex.I_sq
        simp only [Nat.cast_ofNat]
        by_cases he : j.toNat % 2 = 0
        · right; have ho1 : ¬ (j.toNat - 1) % 2 = 0 := by omega
          simp only [ho1, ↓reduceIte]; rw [hzero, mul_zero]
        · left; simp only [he, ↓reduceIte]; rw [hzero, mul_zero]
    have hnorm_add : ∀ j ∈ Finset.Ico j₀ (j₀ + 4),
        ‖solBlockOp 2 1 ((r : ℝ) / 4) v j +
          eReal (-((r : ℝ) / 8 * (3 : ℝ) ^ j)) * solBlockOp 2 1 ((r : ℝ) / 4) v (j - 1)‖ ^ 2 =
        ‖solBlockOp 2 1 ((r' : ℝ) / 4) v j‖ ^ 2 + ‖solBlockOp 2 1 ((r' : ℝ) / 4) v (j - 1)‖ ^ 2 := by
      intro j hj
      have hj2 : 2 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      rcases hdisj j hj2 with h0 | h1
      · have h0' : solBlockOp 2 1 ((r' : ℝ) / 4) v j = 0 := by
          rwa [hshift_L2 j (by omega)] at h0
        rw [h0, zero_add, norm_mul, norm_eReal, one_mul, hshift_L2 (j - 1) (by omega),
            h0', norm_zero, zero_pow (by decide), zero_add]
      · have h1' : solBlockOp 2 1 ((r' : ℝ) / 4) v (j - 1) = 0 := by
          rwa [hshift_L2 (j - 1) (by omega)] at h1
        rw [h1, mul_zero, add_zero, hshift_L2 j (by omega),
            h1', norm_zero, zero_pow (by decide), add_zero]
    rw [Finset.sum_congr rfl hnorm_add, Finset.sum_add_distrib]
    have hsum1 := theorem_sol_L2_exact_flatness_witness r' hr'_lt j₀ (by omega)
    have hsum2 := theorem_sol_L2_exact_flatness_witness r' hr'_lt (j₀ - 1) (by omega)
    have hshift_sum :
        ∑ j ∈ Finset.Ico j₀ (j₀ + 4), ‖solBlockOp 2 1 ((r' : ℝ) / 4) v (j - 1)‖ ^ 2 =
        ∑ j ∈ Finset.Ico (j₀ - 1) (j₀ - 1 + 4), ‖solBlockOp 2 1 ((r' : ℝ) / 4) v j‖ ^ 2 := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro _ _; rfl
    have hv_sum1 : ∑ j ∈ Finset.Ico j₀ (j₀ + 4), ‖(Complex.I : ℂ) ^ j‖ ^ 2 = 4 := hv_sum
    have hv_sum2 : ∑ j ∈ Finset.Ico (j₀ - 1) (j₀ - 1 + 4), ‖(Complex.I : ℂ) ^ j‖ ^ 2 = 4 := by
      have h1 : ∀ j : ℤ, ‖(Complex.I : ℂ) ^ j‖ ^ 2 = 1 := fun j => by
        rw [norm_zpow, Complex.norm_I, one_zpow, one_pow]
      simp_rw [h1, Finset.sum_const, Int.card_Ico]; norm_num
    rw [hshift_sum, hsum1, hsum2, hv_sum1, hv_sum2]
    norm_num
  · -- Even `r = 2 * k` (`k ∈ {0, 1, 2, 3}`): pure powers of `-I`, zero `√2`!
    have heven_cases : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 := by omega
    have hIco : Finset.Ico j₀ (j₀ + 4) = {j₀, j₀ + 1, j₀ + 2, j₀ + 3} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    have hIj1 : ∀ j : ℤ, Complex.I ^ (j - 1) = Complex.I ^ j * (-Complex.I) := fun j => by
      rw [sub_eq_add_neg, zpow_add₀ Complex.I_ne_zero, zpow_neg_one, Complex.inv_I]
    have h3mod4 : ∀ m : ℕ, (3 ^ m : ℤ) % 4 = if m % 2 = 0 then 1 else 3 := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Int.mul_emod, ih]; split_ifs <;> omega
    -- Helper: evaluate `B_2(0)` and `B_2(2/4)` on `v`.
    have hL2_0 : ∀ j : ℤ, 1 ≤ j → solBlockOp 2 1 0 v j = Complex.I ^ j * (-2 * Complex.I) := by
      intro j hj
      have h := solBlockOp_L2_eval_mod4 0 j hj
      simp only [Nat.cast_zero, zero_div, mul_zero, zpow_zero, ite_self] at h
      rw [h]; ring
    have hL2_2 : ∀ j : ℤ, 1 ≤ j → solBlockOp 2 1 ((2 : ℝ) / 4) v j = Complex.I ^ j * 2 := by
      intro j hj
      have h := solBlockOp_L2_eval_mod4 2 j hj
      have h4 : (-Complex.I) ^ (2 * (2 : ℤ)) = 1 :=
        (negI_zpow_mod4 _ 0 (by omega)).trans (zpow_zero _)
      have h6 : (-Complex.I) ^ (3 * (2 : ℤ)) = -1 :=
        (negI_zpow_mod4 _ 2 (by omega)).trans h2pow
      simp only [Nat.cast_ofNat] at h
      rw [h2pow, h4, h6, ite_self] at h
      rw [h]; ring
    have hL2_4 : ∀ j : ℤ, 1 ≤ j → solBlockOp 2 1 ((4 : ℝ) / 4) v j = Complex.I ^ j * (-2 * Complex.I) := by
      intro j hj
      rw [show ((4 : ℝ) / 4) = 0 + 1 by norm_num, solBlockOp_L2_add_one _ _ _ hj]
      exact hL2_0 j hj
    have hL2_6 : ∀ j : ℤ, 1 ≤ j → solBlockOp 2 1 ((6 : ℝ) / 4) v j = Complex.I ^ j * 2 := by
      intro j hj
      rw [show ((6 : ℝ) / 4) = (2 : ℝ) / 4 + 1 by norm_num, solBlockOp_L2_add_one _ _ _ hj]
      exact hL2_2 j hj
    have hpair_even : ∀ j : ℤ, 2 ≤ j →
        ‖solBlockOp 2 1 ((r : ℝ) / 4) v j +
          eReal (-((r : ℝ) / 8 * (3 : ℝ) ^ j)) * solBlockOp 2 1 ((r : ℝ) / 4) v (j - 1)‖ ^ 2 +
        ‖solBlockOp 2 1 ((r : ℝ) / 4) v (j + 1) +
          eReal (-((r : ℝ) / 8 * (3 : ℝ) ^ (j + 1))) * solBlockOp 2 1 ((r : ℝ) / 4) v j‖ ^ 2 = 16 := by
      intro j hj
      have h3j : ∀ k : ℤ, 0 ≤ k → (3 : ℝ) ^ k = ((3 ^ k.toNat : ℕ) : ℝ) := fun k hk => by
        conv_lhs => rw [← Int.toNat_of_nonneg hk, zpow_natCast]
        norm_cast
      rcases heven_cases with rfl | rfl | rfl | rfl
      · -- r = 0
        have hev : ∀ k : ℤ, 2 ≤ k →
            ‖solBlockOp 2 1 ((0 : ℝ) / 4) v k +
              eReal (-((0 : ℝ) / 8 * (3 : ℝ) ^ k)) * solBlockOp 2 1 ((0 : ℝ) / 4) v (k - 1)‖ ^ 2 = 8 := by
          intro k hk
          simp only [zero_div, zero_mul, neg_zero, eReal_zero, one_mul]
          rw [hL2_0 k (by omega), hL2_0 (k - 1) (by omega), hIj1 k]
          have hfac : Complex.I ^ k * (-2 * Complex.I) + Complex.I ^ k * -Complex.I * (-2 * Complex.I) =
              Complex.I ^ k * (-2 - 2 * Complex.I) := by linear_combination 2 * Complex.I ^ k * Complex.I_sq
          rw [hfac, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
              ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
        simp only [Nat.cast_zero]
        have h2 := hev (j + 1) (by omega); rw [add_sub_cancel_right] at h2
        rw [hev j hj, h2]; norm_num
      · -- r = 2: `r/8 = 1/4`
        have hev : ∀ k : ℤ, 2 ≤ k →
            ‖solBlockOp 2 1 ((2 : ℝ) / 4) v k +
              eReal (-((2 : ℝ) / 8 * (3 : ℝ) ^ k)) * solBlockOp 2 1 ((2 : ℝ) / 4) v (k - 1)‖ ^ 2 =
            if k.toNat % 2 = 0 then 0 else 16 := by
          intro k hk
          rw [hL2_2 k (by omega), hL2_2 (k - 1) (by omega), hIj1 k, h3j k (by omega)]
          have hexp : eReal (-((2 : ℝ) / 8 * ((3 ^ k.toNat : ℕ) : ℝ))) =
              (-Complex.I) ^ (3 ^ k.toNat : ℤ) := by
            have : -((2 : ℝ) / 8 * ((3 ^ k.toNat : ℕ) : ℝ)) =
                -((((3 ^ k.toNat : ℤ) : ℝ)) / 4) := by push_cast; ring
            rw [this, eReal_neg_quarter_eq]
          rw [hexp]
          have hm := h3mod4 k.toNat
          by_cases he : k.toNat % 2 = 0
          · simp only [he, ↓reduceIte] at hm ⊢
            rw [negI_zpow_mod4 _ 1 (by omega), zpow_one]
            have h0 : Complex.I ^ k * 2 + -Complex.I * (Complex.I ^ k * -Complex.I * 2) = 0 := by
              linear_combination 2 * Complex.I ^ k * Complex.I_sq
            rw [h0]; simp
          · simp only [he, ↓reduceIte] at hm ⊢
            rw [negI_zpow_mod4 _ 3 (by omega), h3pow]
            have h4 : Complex.I ^ k * 2 + Complex.I * (Complex.I ^ k * -Complex.I * 2) = Complex.I ^ k * 4 := by
              linear_combination -2 * Complex.I ^ k * Complex.I_sq
            rw [h4, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul]; norm_num
        simp only [Nat.cast_ofNat]
        have h2 := hev (j + 1) (by omega); rw [add_sub_cancel_right] at h2
        rw [hev j hj, h2]
        by_cases he : j.toNat % 2 = 0
        · have ho : ¬ (j + 1).toNat % 2 = 0 := by omega
          simp [he, ho]
        · have he1 : (j + 1).toNat % 2 = 0 := by omega
          simp [he, he1]
      · -- r = 4: `r/8 = 1/2`
        have hev : ∀ k : ℤ, 2 ≤ k →
            ‖solBlockOp 2 1 ((4 : ℝ) / 4) v k +
              eReal (-((4 : ℝ) / 8 * (3 : ℝ) ^ k)) * solBlockOp 2 1 ((4 : ℝ) / 4) v (k - 1)‖ ^ 2 = 8 := by
          intro k hk
          rw [hL2_4 k (by omega), hL2_4 (k - 1) (by omega), hIj1 k, h3j k (by omega)]
          have hexp : eReal (-((4 : ℝ) / 8 * ((3 ^ k.toNat : ℕ) : ℝ))) = -1 := by
            have hodd3 : Odd (3 ^ k.toNat) := (by decide : Odd 3).pow
            obtain ⟨m, hm⟩ := hodd3
            have harg : -((4 : ℝ) / 8 * ((3 ^ k.toNat : ℕ) : ℝ)) =
                (1 / 2 : ℝ) + ((-(m + 1 : ℤ) : ℤ) : ℝ) := by
              have hmR : ((3 ^ k.toNat : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
              rw [hmR]; push_cast; ring
            rw [harg, eReal_add_int, eReal_half]
          rw [hexp]
          have hfac : Complex.I ^ k * (-2 * Complex.I) + -1 * (Complex.I ^ k * -Complex.I * (-2 * Complex.I)) =
              Complex.I ^ k * (2 - 2 * Complex.I) := by linear_combination -2 * Complex.I ^ k * Complex.I_sq
          rw [hfac, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
              ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
        simp only [Nat.cast_ofNat]
        have h2 := hev (j + 1) (by omega); rw [add_sub_cancel_right] at h2
        rw [hev j hj, h2]; norm_num
      · -- r = 6: `r/8 = 3/4`
        have hev : ∀ k : ℤ, 2 ≤ k →
            ‖solBlockOp 2 1 ((6 : ℝ) / 4) v k +
              eReal (-((6 : ℝ) / 8 * (3 : ℝ) ^ k)) * solBlockOp 2 1 ((6 : ℝ) / 4) v (k - 1)‖ ^ 2 =
            if k.toNat % 2 = 0 then 16 else 0 := by
          intro k hk
          rw [hL2_6 k (by omega), hL2_6 (k - 1) (by omega), hIj1 k, h3j k (by omega)]
          have hexp : eReal (-((6 : ℝ) / 8 * ((3 ^ k.toNat : ℕ) : ℝ))) =
              (-Complex.I) ^ (3 * (3 ^ k.toNat : ℤ)) := by
            have : -((6 : ℝ) / 8 * ((3 ^ k.toNat : ℕ) : ℝ)) =
                -((((3 * (3 ^ k.toNat : ℤ) : ℤ) : ℝ)) / 4) := by push_cast; ring
            rw [this, eReal_neg_quarter_eq]
          rw [hexp]
          have hm := h3mod4 k.toNat
          by_cases he : k.toNat % 2 = 0
          · simp only [he, ↓reduceIte] at hm ⊢
            rw [negI_zpow_mod4 _ 3 (by rw [Int.mul_emod, hm]; omega), h3pow]
            have h4 : Complex.I ^ k * 2 + Complex.I * (Complex.I ^ k * -Complex.I * 2) = Complex.I ^ k * 4 := by
              linear_combination -2 * Complex.I ^ k * Complex.I_sq
            rw [h4, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul]; norm_num
          · simp only [he, ↓reduceIte] at hm ⊢
            rw [negI_zpow_mod4 _ 1 (by rw [Int.mul_emod, hm]; omega), zpow_one]
            have h0 : Complex.I ^ k * 2 + -Complex.I * (Complex.I ^ k * -Complex.I * 2) = 0 := by
              linear_combination 2 * Complex.I ^ k * Complex.I_sq
            rw [h0]; simp
        simp only [Nat.cast_ofNat]
        have h2 := hev (j + 1) (by omega); rw [add_sub_cancel_right] at h2
        rw [hev j hj, h2]
        by_cases he : j.toNat % 2 = 0
        · have ho : ¬ (j + 1).toNat % 2 = 0 := by omega
          simp [he, ho]
        · have he1 : (j + 1).toNat % 2 = 0 := by omega
          simp [he, he1]
    rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]
    have hp1 := hpair_even j₀ hj₀
    have hp2 := hpair_even (j₀ + 2) (by omega)
    rw [show j₀ + 2 + 1 = j₀ + 3 by omega] at hp2
    have hs1 : j₀ + 1 - 1 = j₀ := by omega
    have hs2 : j₀ + 3 - 1 = j₀ + 2 := by omega
    rw [hs1, hs2]
    linarith [hp1, hp2]

end Pillar1SOLHolderAndPerronFrobenius

/-! ============================================================================================
## PILLAR 2: `2`-Adic `×3` Projection Identity, Unconditional Pairwise Bit-Run Repulsion,
## Exact Zero-`ε` ABC Radical Bound, & Universal `K`-Step `2`-Adic Martingale Orthogonality
## (`Wave 262B` Theorems 1–3)
============================================================================================ -/

section Pillar2ProjectionRepulsionABCAndMartingale

/-- Canonical residue `(2^{-S}) mod 3^M ∈ {0, ..., 3^M - 1}`. -/
def invTwoPowMod3 (M S : ℕ) : ℕ :=
  ((((2 : ZMod (3 ^ M)) ^ S)⁻¹)).val

/-- Canonical residue `(-3^{-M}) mod 2^S ∈ {0, ..., 2^S - 1}`. -/
def negInvThreePowMod2 (M S : ℕ) : ℕ :=
  (-(((3 : ZMod (2 ^ S)) ^ M)⁻¹)).val

/-- **Theorem 15 (`theorem_exact_2adic_times3_projection_identity`):**
    Exact `2`-adic `×3` projection identity (`Wave 262B` Theorem 1(1)):
    for EVERY `M ≥ 1` and EVERY `S ≥ 1`,
    1. `2^S * ((2^{-S}) mod 3^M) = 1 + ((-3^{-M}) mod 2^S) * 3^M`, and
    2. `((2^{-S}) mod 3^M : ℝ) / 3^M = ((-3^{-M}) mod 2^S : ℝ) / 2^S + 1 / (2^S * 3^M)`. -/
theorem theorem_exact_2adic_times3_projection_identity (M S : ℕ) (hM : 1 ≤ M) (_hS : 1 ≤ S) :
    2 ^ S * invTwoPowMod3 M S = 1 + negInvThreePowMod2 M S * 3 ^ M ∧
    (invTwoPowMod3 M S : ℝ) / (3 : ℝ) ^ M =
      (negInvThreePowMod2 M S : ℝ) / (2 : ℝ) ^ S + 1 / ((2 : ℝ) ^ S * (3 : ℝ) ^ M) := by
  have h3M_gt1 : 1 < 3 ^ M := by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ M := Nat.pow_le_pow_right (by omega) hM
  have h2S_pos : 0 < 2 ^ S := pow_pos (by omega) S
  have h3M_pos : 0 < 3 ^ M := pow_pos (by omega) M
  set r : ℕ := invTwoPowMod3 M S
  set q : ℕ := negInvThreePowMod2 M S
  have hr_lt : r < 3 ^ M := ZMod.val_lt _
  have hq_lt : q < 2 ^ S := ZMod.val_lt _
  -- `2^S * r ≡ 1 (mod 3^M)`.
  have hcop23 : Nat.Coprime (2 ^ S) (3 ^ M) := (by decide : Nat.Coprime 2 3).pow S M
  have hunit2 : IsUnit ((2 : ZMod (3 ^ M)) ^ S) := by
    have : ((2 : ZMod (3 ^ M)) ^ S) = ((2 ^ S : ℕ) : ZMod (3 ^ M)) := by push_cast; rfl
    rw [this]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop23
  have hr_mul : (2 : ZMod (3 ^ M)) ^ S * (r : ZMod (3 ^ M)) = 1 := by
    dsimp [r, invTwoPowMod3]
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit2
  have h2Sr_pos : 1 ≤ 2 ^ S * r := by
    by_contra h0
    have hr0 : r = 0 := by
      have : 2 ^ S * r = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left h2S_pos.ne'
    rw [hr0, Nat.cast_zero, mul_zero] at hr_mul
    have : NeZero (3 ^ M) := ⟨h3M_pos.ne'⟩
    have : Nontrivial (ZMod (3 ^ M)) := ZMod.nontrivial_iff.mpr h3M_gt1.ne'
    exact zero_ne_one hr_mul
  have hdvd : 3 ^ M ∣ 2 ^ S * r - 1 := by
    have hcast : (((2 ^ S * r - 1 : ℕ) : ZMod (3 ^ M))) = 0 := by
      rw [Nat.cast_sub h2Sr_pos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hr_mul, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  obtain ⟨q', hq'⟩ := hdvd
  have hmul_eq : 2 ^ S * r = 1 + q' * 3 ^ M := by
    rw [mul_comm q' (3 ^ M)]; omega
  have hq'_lt : q' < 2 ^ S := by
    have h1 : 1 + q' * 3 ^ M < 2 ^ S * 3 ^ M := by
      rw [← hmul_eq]; exact Nat.mul_lt_mul_of_pos_left hr_lt h2S_pos
    nlinarith
  -- Identify `q' = q` modulo `2^S`.
  have hunit3 : IsUnit ((3 : ZMod (2 ^ S)) ^ M) := by
    have : ((3 : ZMod (2 ^ S)) ^ M) = ((3 ^ M : ℕ) : ZMod (2 ^ S)) := by push_cast; rfl
    rw [this]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop23.symm
  have hq'_mod : (q' : ZMod (2 ^ S)) = -(((3 : ZMod (2 ^ S)) ^ M)⁻¹) := by
    have hcast := congrArg (Nat.cast (R := ZMod (2 ^ S))) hmul_eq
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
    have h2zero : ((2 : ZMod (2 ^ S)) ^ S) = 0 := by
      have : ((2 : ZMod (2 ^ S)) ^ S) = ((2 ^ S : ℕ) : ZMod (2 ^ S)) := by push_cast; rfl
      rw [this, ZMod.natCast_self]
    rw [h2zero, zero_mul] at hcast
    have hq3 : (q' : ZMod (2 ^ S)) * (3 : ZMod (2 ^ S)) ^ M = -1 := by
      linear_combination -hcast
    calc (q' : ZMod (2 ^ S))
        = (q' : ZMod (2 ^ S)) * ((3 : ZMod (2 ^ S)) ^ M * ((3 : ZMod (2 ^ S)) ^ M)⁻¹) := by
          rw [ZMod.mul_inv_of_unit _ hunit3, mul_one]
      _ = ((q' : ZMod (2 ^ S)) * (3 : ZMod (2 ^ S)) ^ M) * ((3 : ZMod (2 ^ S)) ^ M)⁻¹ := by ring
      _ = -(((3 : ZMod (2 ^ S)) ^ M)⁻¹) := by rw [hq3]; ring
  have hq'_eq : q' = q := by
    have := congrArg ZMod.val hq'_mod
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq'_lt] at this
    exact this
  rw [hq'_eq] at hmul_eq
  refine ⟨hmul_eq, ?_⟩
  have hmulR : (2 : ℝ) ^ S * (r : ℝ) = 1 + (q : ℝ) * (3 : ℝ) ^ M := by exact_mod_cast hmul_eq
  have h2ne : (2 : ℝ) ^ S ≠ 0 := pow_ne_zero S (by norm_num)
  have h3ne : (3 : ℝ) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
  field_simp [h2ne, h3ne]
  linarith

/-- **Theorem 16 (`theorem_exact_2adic_projection_error_bound`):**
    Exact `2^{-m}` projection closeness along every reachable state `(t, S)` (`S ≥ t`, `t < m`):
    `|(2^{-S} mod 3^{m-t})/3^{m-t} - (-3^{-(m-t)} mod 2^S)/2^S| ≤ 2^{-m}`. -/
theorem theorem_exact_2adic_projection_error_bound (m t S : ℕ) (ht : t < m) (hSt : t ≤ S) :
    |(invTwoPowMod3 (m - t) S : ℝ) / (3 : ℝ) ^ (m - t) -
      (negInvThreePowMod2 (m - t) S : ℝ) / (2 : ℝ) ^ S| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  by_cases hS0 : S = 0
  · have ht0 : t = 0 := by omega
    subst hS0; subst ht0
    have h1 : invTwoPowMod3 m 0 = 1 := by
      unfold invTwoPowMod3
      have h3m_gt1 : 1 < 3 ^ m := by
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have : NeZero (3 ^ m) := ⟨by omega⟩
      simp [ZMod.val_one'' h3m_gt1.ne']
    have h2 : negInvThreePowMod2 m 0 = 0 := by
      unfold negInvThreePowMod2
      have hlt := ZMod.val_lt (-(((3 : ZMod (2 ^ 0)) ^ m)⁻¹))
      simp only [pow_zero] at hlt
      omega
    rw [Nat.sub_zero, h1, h2]
    simp only [Nat.cast_one, Nat.cast_zero, pow_zero, zero_div, sub_zero]
    rw [abs_of_pos (by positivity), one_div]
    exact inv_anti₀ (pow_pos (by norm_num) m) (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  · have hproj := (theorem_exact_2adic_times3_projection_identity (m - t) S (by omega) (by omega)).2
    have hdiff :
        (invTwoPowMod3 (m - t) S : ℝ) / (3 : ℝ) ^ (m - t) -
        (negInvThreePowMod2 (m - t) S : ℝ) / (2 : ℝ) ^ S =
        1 / ((2 : ℝ) ^ S * (3 : ℝ) ^ (m - t)) := by linarith
    rw [hdiff, abs_of_pos (by positivity), one_div]
    refine inv_anti₀ (pow_pos (by norm_num) m) ?_
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ t * (2 : ℝ) ^ (m - t) := by
          rw [← pow_add, Nat.add_sub_of_le ht.le]
      _ ≤ (2 : ℝ) ^ S * (3 : ℝ) ^ (m - t) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hSt)
            (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

/-- **Theorem 17 (`theorem_bitrun_same_run_island`):**
    Case 1 of `Wave 262B` Theorem 2(1) (same-run / zero-wraparound island):
    if `3^{M₁} k₁ + 1 = 2^{S₁ + R₁} q₁`, `3^{M₂} k₂ + 1 = 2^{S₂ + R₂} q₂` (`M₂ ≤ M₁`),
    and `k₂ = 3^{M₁ - M₂} k₁`, then identically `2^{S₁ + R₁} q₁ = 2^{S₂ + R₂} q₂`. -/
theorem theorem_bitrun_same_run_island
    (M₁ M₂ S₁ S₂ R₁ R₂ : ℕ) (hM : M₂ ≤ M₁) (k₁ q₁ k₂ q₂ : ℤ)
    (h1 : (3 : ℤ) ^ M₁ * k₁ + 1 = (2 : ℤ) ^ (S₁ + R₁) * q₁)
    (h2 : (3 : ℤ) ^ M₂ * k₂ + 1 = (2 : ℤ) ^ (S₂ + R₂) * q₂)
    (hsame : k₂ = (3 : ℤ) ^ (M₁ - M₂) * k₁) :
    (2 : ℤ) ^ (S₁ + R₁) * q₁ = (2 : ℤ) ^ (S₂ + R₂) * q₂ := by
  rw [← h1, ← h2, hsame, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hM]

/-- **Theorem 18 (`theorem_unconditional_pairwise_bitrun_repulsion`):**
    Unconditional Pairwise Bit-Run Repulsion (`Wave 262B` Theorem 2(1), exact integer form):
    for ANY two distinct `d`-quiet runs (`k₂ ≠ 3^{M₁ - M₂} k₁`, `M₂ ≤ M₁`, `S₁ ≤ S₂`, `d ≥ 1`)
    satisfying `3^{M_i} k_i + 1 = 2^{S_i + R_i} q_i` and `2 d |k_i| < 2^{S_i}`,
    `d * 2^{min(R₁, (S₂ - S₁) + R₂)} < max(3^{M₁ - M₂}, 2^{S₂ - S₁})`. -/
theorem theorem_unconditional_pairwise_bitrun_repulsion
    (M₁ M₂ S₁ S₂ R₁ R₂ d : ℕ) (hM : M₂ ≤ M₁) (hS : S₁ ≤ S₂) (hd : 1 ≤ d)
    (k₁ q₁ k₂ q₂ : ℤ)
    (h1 : (3 : ℤ) ^ M₁ * k₁ + 1 = (2 : ℤ) ^ (S₁ + R₁) * q₁)
    (h2 : (3 : ℤ) ^ M₂ * k₂ + 1 = (2 : ℤ) ^ (S₂ + R₂) * q₂)
    (hk1 : 2 * (d : ℤ) * |k₁| < (2 : ℤ) ^ S₁)
    (hk2 : 2 * (d : ℤ) * |k₂| < (2 : ℤ) ^ S₂)
    (hdist : k₂ ≠ (3 : ℤ) ^ (M₁ - M₂) * k₁) :
    (d : ℤ) * (2 : ℤ) ^ min R₁ ((S₂ - S₁) + R₂) <
      max ((3 : ℤ) ^ (M₁ - M₂)) ((2 : ℤ) ^ (S₂ - S₁)) := by
  set ΔM : ℕ := M₁ - M₂
  set ΔS : ℕ := S₂ - S₁
  set m : ℕ := min (S₁ + R₁) (S₂ + R₂)
  have hsub : (3 : ℤ) ^ M₂ * ((3 : ℤ) ^ ΔM * k₁ - k₂) =
      (2 : ℤ) ^ (S₁ + R₁) * q₁ - (2 : ℤ) ^ (S₂ + R₂) * q₂ := by
    have h3split : (3 : ℤ) ^ M₁ = (3 : ℤ) ^ M₂ * (3 : ℤ) ^ ΔM := by
      rw [← pow_add, Nat.add_sub_of_le hM]
    rw [h3split] at h1
    linarith [h1, h2]
  have hdvd_rhs : ((2 ^ m : ℕ) : ℤ) ∣ (2 : ℤ) ^ (S₁ + R₁) * q₁ - (2 : ℤ) ^ (S₂ + R₂) * q₂ := by
    have h1d : ((2 ^ m : ℕ) : ℤ) ∣ (2 : ℤ) ^ (S₁ + R₁) * q₁ := by
      refine dvd_mul_of_dvd_left ?_ q₁
      exact_mod_cast Nat.pow_dvd_pow 2 (min_le_left (S₁ + R₁) (S₂ + R₂))
    have h2d : ((2 ^ m : ℕ) : ℤ) ∣ (2 : ℤ) ^ (S₂ + R₂) * q₂ := by
      refine dvd_mul_of_dvd_left ?_ q₂
      exact_mod_cast Nat.pow_dvd_pow 2 (min_le_right (S₁ + R₁) (S₂ + R₂))
    exact dvd_sub h1d h2d
  rw [← hsub] at hdvd_rhs
  have hcop : IsCoprime ((2 ^ m : ℕ) : ℤ) ((3 ^ M₂ : ℕ) : ℤ) := by
    exact_mod_cast ((by decide : Nat.Coprime 2 3).pow m M₂).isCoprime
  have hdvd_diff : ((2 ^ m : ℕ) : ℤ) ∣ ((3 : ℤ) ^ ΔM * k₁ - k₂) :=
    hcop.dvd_of_dvd_mul_left (by simpa using hdvd_rhs)
  have hne : (3 : ℤ) ^ ΔM * k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hdist.symm
  have hlb : (2 : ℤ) ^ m ≤ |(3 : ℤ) ^ ΔM * k₁ - k₂| := by
    obtain ⟨t, ht⟩ := hdvd_diff
    have ht_ne : t ≠ 0 := by intro ht0; rw [ht0, mul_zero] at ht; exact hne ht
    have ht1 : 1 ≤ |t| := Int.one_le_abs ht_ne
    have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    rw [ht, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ))]
    push_cast; nlinarith
  have hub : 2 * (d : ℤ) * |(3 : ℤ) ^ ΔM * k₁ - k₂| <
      2 * max ((3 : ℤ) ^ ΔM) ((2 : ℤ) ^ ΔS) * (2 : ℤ) ^ S₁ := by
    have htri : |(3 : ℤ) ^ ΔM * k₁ - k₂| ≤ (3 : ℤ) ^ ΔM * |k₁| + |k₂| := by
      calc |(3 : ℤ) ^ ΔM * k₁ - k₂|
          ≤ |(3 : ℤ) ^ ΔM * k₁| + |k₂| := abs_sub _ _
        _ = (3 : ℤ) ^ ΔM * |k₁| + |k₂| := by rw [abs_mul, abs_of_pos (by positivity)]
    have h2S2 : (2 : ℤ) ^ S₂ = (2 : ℤ) ^ ΔS * (2 : ℤ) ^ S₁ := by
      rw [← pow_add, add_comm, Nat.add_sub_of_le hS]
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ ΔM := by positivity
    have h2S1_pos : (0 : ℤ) < (2 : ℤ) ^ S₁ := by positivity
    have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have hlt1 : 2 * (d : ℤ) * ((3 : ℤ) ^ ΔM * |k₁|) < (3 : ℤ) ^ ΔM * (2 : ℤ) ^ S₁ := by
      have := mul_lt_mul_of_pos_left hk1 h3pos
      linarith
    have hsum_lt : 2 * (d : ℤ) * |(3 : ℤ) ^ ΔM * k₁ - k₂| <
        ((3 : ℤ) ^ ΔM + (2 : ℤ) ^ ΔS) * (2 : ℤ) ^ S₁ := by
      have h1' : 2 * (d : ℤ) * |(3 : ℤ) ^ ΔM * k₁ - k₂| ≤
          2 * (d : ℤ) * ((3 : ℤ) ^ ΔM * |k₁|) + 2 * (d : ℤ) * |k₂| := by nlinarith
      rw [h2S2] at hk2
      linarith
    have hmax : (3 : ℤ) ^ ΔM + (2 : ℤ) ^ ΔS ≤ 2 * max ((3 : ℤ) ^ ΔM) ((2 : ℤ) ^ ΔS) := by
      have := le_max_left ((3 : ℤ) ^ ΔM) ((2 : ℤ) ^ ΔS)
      have := le_max_right ((3 : ℤ) ^ ΔM) ((2 : ℤ) ^ ΔS)
      linarith
    nlinarith
  have hm_eq : m = S₁ + min R₁ (ΔS + R₂) := by
    dsimp [m, ΔS]; omega
  rw [hm_eq, pow_add] at hlb
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have h2S1_pos : (0 : ℤ) < (2 : ℤ) ^ S₁ := by positivity
  have hcomb : 2 * (d : ℤ) * ((2 : ℤ) ^ S₁ * (2 : ℤ) ^ min R₁ (ΔS + R₂)) <
      2 * max ((3 : ℤ) ^ ΔM) ((2 : ℤ) ^ ΔS) * (2 : ℤ) ^ S₁ := by
    nlinarith
  nlinarith

/-- **Theorem 19 (`theorem_unconditional_pairwise_bitrun_repulsion_log2`):**
    Exact `log₂` form of `theorem_unconditional_pairwise_bitrun_repulsion` (`Wave 262B` `(2.2)`):
    `min(R₁, (S₂ - S₁) + R₂) < max((M₁ - M₂) * log₂ 3, S₂ - S₁) - log₂ d`. -/
theorem theorem_unconditional_pairwise_bitrun_repulsion_log2
    (M₁ M₂ S₁ S₂ R₁ R₂ d : ℕ) (hM : M₂ ≤ M₁) (hS : S₁ ≤ S₂) (hd : 1 ≤ d)
    (k₁ q₁ k₂ q₂ : ℤ)
    (h1 : (3 : ℤ) ^ M₁ * k₁ + 1 = (2 : ℤ) ^ (S₁ + R₁) * q₁)
    (h2 : (3 : ℤ) ^ M₂ * k₂ + 1 = (2 : ℤ) ^ (S₂ + R₂) * q₂)
    (hk1 : 2 * (d : ℤ) * |k₁| < (2 : ℤ) ^ S₁)
    (hk2 : 2 * (d : ℤ) * |k₂| < (2 : ℤ) ^ S₂)
    (hdist : k₂ ≠ (3 : ℤ) ^ (M₁ - M₂) * k₁) :
    ((min R₁ ((S₂ - S₁) + R₂) : ℕ) : ℝ) <
      max (((M₁ - M₂ : ℕ) : ℝ) * Real.logb 2 3) ((S₂ - S₁ : ℕ) : ℝ) - Real.logb 2 (d : ℝ) := by
  have hint := theorem_unconditional_pairwise_bitrun_repulsion M₁ M₂ S₁ S₂ R₁ R₂ d
    hM hS hd k₁ q₁ k₂ q₂ h1 h2 hk1 hk2 hdist
  have hR : (d : ℝ) * (2 : ℝ) ^ min R₁ ((S₂ - S₁) + R₂) <
      max ((3 : ℝ) ^ (M₁ - M₂)) ((2 : ℝ) ^ (S₂ - S₁)) := by
    have hcast : ((d : ℤ) * (2 : ℤ) ^ min R₁ ((S₂ - S₁) + R₂) : ℝ) <
        ((max ((3 : ℤ) ^ (M₁ - M₂)) ((2 : ℤ) ^ (S₂ - S₁)) : ℤ) : ℝ) := by exact_mod_cast hint
    simpa [Int.cast_max] using hcast
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2min_pos : (0 : ℝ) < (2 : ℝ) ^ min R₁ ((S₂ - S₁) + R₂) := by positivity
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (mul_pos hd_pos h2min_pos) hR
  rw [Real.logb_mul hd_pos.ne' h2min_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hmax_log : Real.logb 2 (max ((3 : ℝ) ^ (M₁ - M₂)) ((2 : ℝ) ^ (S₂ - S₁))) =
      max (((M₁ - M₂ : ℕ) : ℝ) * Real.logb 2 3) ((S₂ - S₁ : ℕ) : ℝ) := by
    rcases le_total ((3 : ℝ) ^ (M₁ - M₂)) ((2 : ℝ) ^ (S₂ - S₁)) with hle | hle
    · rw [max_eq_right hle]
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog_le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, max_eq_right hlog_le]
    · rw [max_eq_left hle]
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog_le
      rw [Real.logb_pow, max_eq_left hlog_le]
  rw [hmax_log] at hlog
  linarith

/-- Squarefree radical `rad(n) = ∏_{p ∣ n} p` of a natural number `n`. -/
def natRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

private lemma natRad_le_self {n : ℕ} (hn : 1 ≤ n) : natRad n ≤ n := by
  unfold natRad
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  exact Nat.le_of_dvd (by omega) hdvd

private lemma natRad_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    natRad (a * b) ≤ natRad a * natRad b := by
  unfold natRad
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  rw [hpf]
  have hmul : (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) =
      (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
    Finset.prod_union_inter
  have hinter_pos : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) :=
        Nat.le_mul_of_pos_right _ hinter_pos
    _ = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := hmul

private lemma natRad_prime_pow_le {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    natRad (p ^ k) ≤ p := by
  cases k with
  | zero =>
    unfold natRad; simp [hp.one_le]
  | succ k =>
    unfold natRad
    rw [Nat.primeFactors_pow p (Nat.succ_ne_zero k), hp.primeFactors, Finset.prod_singleton]

/-- **Theorem 20 (`theorem_bitrun_exact_zero_eps_abc_radical`):**
    Exact zero-`ε` ABC radical bound (`Wave 262B` Theorem 2(2)):
    any `R`-deep `d`-quiet state `3^M * k + 1 = 2^{S + R} * q` (`M ≥ 1, S ≥ 1, d ≥ 1`,
    `k ≠ 0, q ≠ 0`, `2 d |3^M k + 1| < 2^S 3^M`) produces an explicit coprime ABC triple
    `A + 1 = C` (`A ≥ 1, C ≥ 2, Nat.Coprime A C`) satisfying
    `d * 2^R * natRad (A * C) < 3 * C` and `(natRad (A * C) : ℝ) ≤ (3 / d) * (C / 2^R)`. -/
theorem theorem_bitrun_exact_zero_eps_abc_radical
    (M S R d : ℕ) (hM : 1 ≤ M) (hS : 1 ≤ S) (hd : 1 ≤ d)
    (k q : ℤ) (hk0 : k ≠ 0) (_hq0 : q ≠ 0)
    (heq : (3 : ℤ) ^ M * k + 1 = (2 : ℤ) ^ (S + R) * q)
    (hquiet : 2 * (d : ℤ) * |(3 : ℤ) ^ M * k + 1| < (2 : ℤ) ^ S * (3 : ℤ) ^ M) :
    ∃ A C : ℕ, 1 ≤ A ∧ A + 1 = C ∧ Nat.Coprime A C ∧
      d * 2 ^ R * natRad (A * C) < 3 * C ∧
      (natRad (A * C) : ℝ) ≤ (3 / (d : ℝ)) * ((C : ℝ) / (2 : ℝ) ^ R) := by
  have _ := hM
  have _ := hS
  have hrad_bound : ∀ (A C kN qN : ℕ), 1 ≤ A → A + 1 = C → 1 ≤ kN → 1 ≤ qN →
      A * C = 2 ^ (S + R) * 3 ^ M * kN * qN →
      2 * d * A < 2 ^ S * 3 ^ M →
      d * 2 ^ R * natRad (A * C) < 3 * C := by
    intro A C kN qN hA1 hAC hkN hqN hprod hA_lt
    have hrad : natRad (A * C) ≤ 6 * kN * qN := by
      rw [hprod]
      have h1 := natRad_mul_le (a := 2 ^ (S + R) * 3 ^ M * kN) (b := qN) (Nat.succ_le_of_lt (by positivity)) hqN
      have h2 := natRad_mul_le (a := 2 ^ (S + R) * 3 ^ M) (b := kN) (Nat.succ_le_of_lt (by positivity)) hkN
      have h3 := natRad_mul_le (a := 2 ^ (S + R)) (b := 3 ^ M) (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity))
      have hr2 : natRad (2 ^ (S + R)) ≤ 2 := natRad_prime_pow_le Nat.prime_two (S + R)
      have hr3 : natRad (3 ^ M) ≤ 3 := natRad_prime_pow_le (by decide : Nat.Prime 3) M
      have hrk : natRad kN ≤ kN := natRad_le_self hkN
      have hrq : natRad qN ≤ qN := natRad_le_self hqN
      have h23 : natRad (2 ^ (S + R) * 3 ^ M) ≤ 6 := by
        calc natRad (2 ^ (S + R) * 3 ^ M) ≤ natRad (2 ^ (S + R)) * natRad (3 ^ M) := h3
          _ ≤ 2 * 3 := Nat.mul_le_mul hr2 hr3
          _ = 6 := rfl
      calc natRad (2 ^ (S + R) * 3 ^ M * kN * qN)
          ≤ natRad (2 ^ (S + R) * 3 ^ M * kN) * natRad qN := h1
        _ ≤ (natRad (2 ^ (S + R) * 3 ^ M) * natRad kN) * natRad qN := Nat.mul_le_mul_right _ h2
        _ ≤ (6 * kN) * qN := Nat.mul_le_mul (Nat.mul_le_mul h23 hrk) hrq
    have hCpos : 0 < C := by omega
    have h2S3M_pos : 0 < 2 ^ S * 3 ^ M := by positivity
    have hbig : (d * 2 ^ R * (6 * kN * qN)) * (2 ^ S * 3 ^ M) < (3 * C) * (2 ^ S * 3 ^ M) := by
      have hlhs : (d * 2 ^ R * (6 * kN * qN)) * (2 ^ S * 3 ^ M) = 3 * (2 * d * A) * C := by
        calc (d * 2 ^ R * (6 * kN * qN)) * (2 ^ S * 3 ^ M)
            = 3 * (2 * d) * (2 ^ (S + R) * 3 ^ M * kN * qN) := by rw [pow_add]; ring
          _ = 3 * (2 * d) * (A * C) := by rw [← hprod]
          _ = 3 * (2 * d * A) * C := by ring
      rw [hlhs]
      have hlt' : 3 * (2 * d * A) < 3 * (2 ^ S * 3 ^ M) := Nat.mul_lt_mul_of_pos_left hA_lt (by omega)
      calc 3 * (2 * d * A) * C < 3 * (2 ^ S * 3 ^ M) * C := Nat.mul_lt_mul_of_pos_right hlt' hCpos
        _ = (3 * C) * (2 ^ S * 3 ^ M) := by ring
    have hstrict : d * 2 ^ R * (6 * kN * qN) < 3 * C := Nat.lt_of_mul_lt_mul_right hbig
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (d * 2 ^ R) hrad) hstrict
  have hreal_of_nat : ∀ {A C : ℕ}, d * 2 ^ R * natRad (A * C) < 3 * C →
      (natRad (A * C) : ℝ) ≤ (3 / (d : ℝ)) * ((C : ℝ) / (2 : ℝ) ^ R) := by
    intro A C hlt
    have hR : (d : ℝ) * (2 : ℝ) ^ R * (natRad (A * C) : ℝ) ≤ 3 * (C : ℝ) := by
      exact_mod_cast hlt.le
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hd_pos h2R_pos)]
    linarith
  rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
  · -- Case `k < 0`: `q < 0`, `A = 2^{S+R} (-q)`, `C = 3^M (-k)`, `A + 1 = C`.
    have hq_neg : q < 0 := by
      have h3k : (3 : ℤ) ^ M * k + 1 ≤ -2 := by
        have h3ge : (3 : ℤ) ≤ (3 : ℤ) ^ M := by
          have : 3 ≤ 3 ^ M := by
            calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ M := Nat.pow_le_pow_right (by omega) hM
          exact_mod_cast this
        nlinarith
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (S + R) := by positivity
      nlinarith
    set kN : ℕ := (-k).toNat
    set qN : ℕ := (-q).toNat
    have hkN1 : 1 ≤ kN := by omega
    have hqN1 : 1 ≤ qN := by omega
    have hk_eq : k = -(kN : ℤ) := by dsimp [kN]; omega
    have hq_eq : q = -(qN : ℤ) := by dsimp [qN]; omega
    set A : ℕ := 2 ^ (S + R) * qN
    set C : ℕ := 3 ^ M * kN
    have hA1 : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
    have hAC : A + 1 = C := by
      have hZ : (A : ℤ) + 1 = (C : ℤ) := by
        dsimp [A, C]; rw [hk_eq, hq_eq] at heq; linarith
      exact_mod_cast hZ
    have hcop : Nat.Coprime A C := by
      rw [← hAC]; exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right A)
    have hprod : A * C = 2 ^ (S + R) * 3 ^ M * kN * qN := by dsimp [A, C]; ring
    have hA_lt : 2 * d * A < 2 ^ S * 3 ^ M := by
      have hneg_eq : (3 : ℤ) ^ M * k + 1 = -(A : ℤ) := by
        dsimp [A]; rw [hq_eq] at heq; linarith
      rw [hneg_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg A)] at hquiet
      exact_mod_cast hquiet
    have hlt := hrad_bound A C kN qN hA1 hAC hkN1 hqN1 hprod hA_lt
    exact ⟨A, C, hA1, hAC, hcop, hlt, hreal_of_nat hlt⟩
  · -- Case `k > 0`: `q > 0`, `A = 3^M k`, `C = 2^{S+R} q`, `A + 1 = C`.
    have hq_pos : 0 < q := by
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (S + R) := by positivity
      have h3pos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
      nlinarith
    set kN : ℕ := k.toNat
    set qN : ℕ := q.toNat
    have hkN1 : 1 ≤ kN := by omega
    have hqN1 : 1 ≤ qN := by omega
    have hk_eq : k = (kN : ℤ) := by dsimp [kN]; omega
    have hq_eq : q = (qN : ℤ) := by dsimp [qN]; omega
    set A : ℕ := 3 ^ M * kN
    set C : ℕ := 2 ^ (S + R) * qN
    have hA1 : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
    have hAC : A + 1 = C := by
      have hZ : (A : ℤ) + 1 = (C : ℤ) := by
        dsimp [A, C]; rw [hk_eq, hq_eq] at heq; linarith
      exact_mod_cast hZ
    have hcop : Nat.Coprime A C := by
      rw [← hAC]; exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right A)
    have hprod : A * C = 2 ^ (S + R) * 3 ^ M * kN * qN := by dsimp [A, C]; ring
    have hA_lt : 2 * d * A < 2 ^ S * 3 ^ M := by
      have hC_eq : (3 : ℤ) ^ M * k + 1 = (C : ℤ) := by
        dsimp [C]; rw [hq_eq] at heq; linarith
      rw [hC_eq, abs_of_nonneg (Nat.cast_nonneg C)] at hquiet
      have hC_lt : 2 * d * C < 2 ^ S * 3 ^ M := by exact_mod_cast hquiet
      have hA_lt_C : A < C := by omega
      nlinarith
    have hlt := hrad_bound A C kN qN hA1 hAC hkN1 hqN1 hprod hA_lt
    exact ⟨A, C, hA1, hAC, hcop, hlt, hreal_of_nat hlt⟩

/-- Partial sum `s_r(a) = a_0 + ... + a_r` for a `K`-step parity composition `a : Fin K → ℕ`
    and index `r : Fin (K - 1)`. -/
def compPartialSum {K : ℕ} (a : Fin K → ℕ) (r : Fin (K - 1)) : ℕ :=
  ∑ j : Fin (r.val + 1), a ⟨j.val, by omega⟩

/-- Exact `K`-step martingale phase `Ψ(a; S, u₀, w)` on extension `z = u₀ + 2^S * w`. -/
noncomputable def martingalePhase (K S u₀ w : ℕ) (a : Fin K → ℕ) : ℝ :=
  ∑ r : Fin (K - 1),
    ((3 ^ r.val * (u₀ + 2 ^ S * w) : ℕ) : ℝ) / (2 : ℝ) ^ (S + compPartialSum a r)

/-- Predicate that `a : Fin K → ℕ` is a positive `K`-step composition of `D`. -/
def IsPosComp (K D : ℕ) (a : Fin K → ℕ) : Prop :=
  (∀ i : Fin K, 1 ≤ a i) ∧ ∑ i : Fin K, a i = D

private lemma compPartialSum_strictMono {K D : ℕ} {a : Fin K → ℕ} (ha : IsPosComp K D a) :
    StrictMono (compPartialSum a) := by
  intro r₁ r₂ hlt
  unfold compPartialSum
  have hle : r₁.val + 1 < r₂.val + 1 := Nat.succ_lt_succ hlt
  have h1 : (∑ j : Fin (r₁.val + 1), a ⟨j.val, by omega⟩) =
      ∑ j ∈ Finset.range (r₁.val + 1), if h : j < K then a ⟨j, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [show j.val < K by omega]
  have h2 : (∑ j : Fin (r₂.val + 1), a ⟨j.val, by omega⟩) =
      ∑ j ∈ Finset.range (r₂.val + 1), if h : j < K then a ⟨j, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [show j.val < K by omega]
  rw [h1, h2]
  have hsub : Finset.range (r₁.val + 1) ⊆ Finset.range (r₂.val + 1) :=
    Finset.range_mono hle.le
  have hmem : r₁.val + 1 ∈ Finset.range (r₂.val + 1) \ Finset.range (r₁.val + 1) := by
    simp only [Finset.mem_sdiff, Finset.mem_range]; omega
  have hsplit := Finset.sum_sdiff hsub
    (f := fun j => if h : j < K then a ⟨j, h⟩ else 0)
  have hpos : 0 < (if h : r₁.val + 1 < K then a ⟨r₁.val + 1, h⟩ else 0) := by
    have hk : r₁.val + 1 < K := by omega
    simp only [hk, ↓reduceDIte]
    have := ha.1 ⟨r₁.val + 1, hk⟩
    omega
  have hsdiff_pos : 0 < ∑ j ∈ Finset.range (r₂.val + 1) \ Finset.range (r₁.val + 1),
      if h : j < K then a ⟨j, h⟩ else 0 :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => if h : j < K then a ⟨j, h⟩ else 0)
      (fun _ _ => Nat.zero_le _) hmem)
  omega

private lemma compPartialSum_bounds {K D : ℕ} {a : Fin K → ℕ} (ha : IsPosComp K D a)
    (r : Fin (K - 1)) :
    1 ≤ compPartialSum a r ∧ compPartialSum a r ≤ D - 1 := by
  have hK : 2 ≤ K := by have := r.isLt; omega
  have hsum_range : ∀ (m : ℕ) (hm : m ≤ K),
      (∑ j : Fin m, a ⟨j.val, by omega⟩) =
        ∑ j ∈ Finset.range m, if h : j < K then a ⟨j, h⟩ else 0 := fun m hm => by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [show j.val < K by omega]
  have hD : ∑ j ∈ Finset.range K, (if h : j < K then a ⟨j, h⟩ else 0) = D := by
    rw [← ha.2, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  have hge1 : 1 ≤ compPartialSum a r := by
    unfold compPartialSum
    have h0 : a ⟨0, by omega⟩ ≤ ∑ j : Fin (r.val + 1), a ⟨j.val, by omega⟩ :=
      Finset.single_le_sum (f := fun j : Fin (r.val + 1) => a ⟨j.val, by omega⟩)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (r.val + 1)))
    have := ha.1 ⟨0, by omega⟩
    omega
  have hleD1 : compPartialSum a r ≤ D - 1 := by
    unfold compPartialSum
    rw [hsum_range (r.val + 1) (by omega)]
    have hsub : Finset.range (r.val + 1) ⊆ Finset.range K := Finset.range_mono (by omega)
    have hsplit := Finset.sum_sdiff hsub (f := fun j => if h : j < K then a ⟨j, h⟩ else 0)
    rw [hD] at hsplit
    have hlast_mem : K - 1 ∈ Finset.range K \ Finset.range (r.val + 1) := by
      simp only [Finset.mem_sdiff, Finset.mem_range]; omega
    have hlast_ge1 : 1 ≤ (if h : K - 1 < K then a ⟨K - 1, h⟩ else 0) := by
      have hk : K - 1 < K := by omega
      simp only [hk, ↓reduceDIte]
      exact ha.1 ⟨K - 1, hk⟩
    have hsdiff_ge1 : 1 ≤ ∑ j ∈ Finset.range K \ Finset.range (r.val + 1),
        if h : j < K then a ⟨j, h⟩ else 0 :=
      le_trans hlast_ge1 (Finset.single_le_sum (f := fun j => if h : j < K then a ⟨j, h⟩ else 0)
        (fun _ _ => Nat.zero_le _) hlast_mem)
    omega
  exact ⟨hge1, hleD1⟩

private lemma exists_diff_compPartialSum {K D : ℕ} (hK : 2 ≤ K) {a a' : Fin K → ℕ}
    (ha : IsPosComp K D a) (ha' : IsPosComp K D a') (hne : a ≠ a') :
    ∃ r : Fin (K - 1), compPartialSum a r ≠ compPartialSum a' r := by
  by_contra hall
  push Not at hall
  have hsum_range : ∀ (f : Fin K → ℕ) (m : ℕ) (hm : m ≤ K),
      (∑ j : Fin m, f ⟨j.val, by omega⟩) =
        ∑ j ∈ Finset.range m, if h : j < K then f ⟨j, h⟩ else 0 := fun f m hm => by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [show j.val < K by omega]
  have heq_prefix : ∀ m : ℕ, m ≤ K →
      (∑ j ∈ Finset.range m, if h : j < K then a ⟨j, h⟩ else 0) =
      (∑ j ∈ Finset.range m, if h : j < K then a' ⟨j, h⟩ else 0) := by
    intro m hm
    cases m with
    | zero => simp
    | succ m =>
      by_cases hmK : m < K - 1
      · have h := hall ⟨m, hmK⟩
        unfold compPartialSum at h
        rw [hsum_range a (m + 1) hm, hsum_range a' (m + 1) hm] at h
        exact h
      · have hm_eq : m + 1 = K := by omega
        rw [hm_eq]
        have h1 : (∑ j ∈ Finset.range K, if h : j < K then a ⟨j, h⟩ else 0) = D := by
          rw [← ha.2, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
        have h2 : (∑ j ∈ Finset.range K, if h : j < K then a' ⟨j, h⟩ else 0) = D := by
          rw [← ha'.2, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
        rw [h1, h2]
  apply hne
  ext i
  have h1 := heq_prefix (i.val + 1) (by omega)
  have h0 := heq_prefix i.val (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h0] at h1
  simp only [i.isLt, ↓reduceDIte, Fin.eta] at h1
  omega

/-- **Theorem 21 (`theorem_2adic_Kstep_martingale_orthogonality`):**
    Universal Exact `K`-Step `2`-Adic Martingale Orthogonality (`Wave 262B` Theorem 3(1)):
    for EVERY `K ≥ 2`, `D ≥ K`, `S : ℕ`, `u₀ : ℕ`, and ANY two distinct positive `K`-step
    compositions `a ≠ a'` of `D`, the cross-correlation averaged over all `2^{D - 1}` extensions
    `w ∈ {0, ..., 2^{D - 1} - 1}` (in particular over all `2^{D - 1}` odd residues `2w + 1` mod `2^D`
    at `S = 1, u₀ = 1`) vanishes **IDENTICALLY**:
    `∑_{w < 2^{D - 1}} e(Ψ(a; S, u₀, w) - Ψ(a'; S, u₀, w)) = 0`. -/
theorem theorem_2adic_Kstep_martingale_orthogonality
    (K D S u₀ : ℕ) (hK : 2 ≤ K) (hD : K ≤ D)
    (a a' : Fin K → ℕ) (ha : IsPosComp K D a) (ha' : IsPosComp K D a') (hne : a ≠ a') :
    ∑ w ∈ Finset.range (2 ^ (D - 1)),
      eReal (martingalePhase K S u₀ w a - martingalePhase K S u₀ w a') = 0 := by
  have _ := hD
  -- Find the maximal index `r*` where `compPartialSum a r* ≠ compPartialSum a' r*`.
  set diffSet : Finset (Fin (K - 1)) :=
    Finset.univ.filter fun r : Fin (K - 1) => compPartialSum a r ≠ compPartialSum a' r
  have hne_diff : diffSet.Nonempty := by
    obtain ⟨r, hr⟩ := exists_diff_compPartialSum hK ha ha' hne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  set rStar : Fin (K - 1) := diffSet.max' hne_diff
  have hrStar_ne : compPartialSum a rStar ≠ compPartialSum a' rStar :=
    (Finset.mem_filter.mp (Finset.max'_mem diffSet hne_diff)).2
  have hrStar_max : ∀ r : Fin (K - 1), rStar < r → compPartialSum a r = compPartialSum a' r := by
    intro r hr
    by_contra hne_r
    have hmem : r ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne_r⟩
    exact not_lt.mpr (Finset.le_max' diffSet r hmem) hr
  -- Core pairing proof assuming `compPartialSum b' rStar < compPartialSum b rStar`.
  have hvanish_gt : ∀ (b b' : Fin K → ℕ), IsPosComp K D b → IsPosComp K D b' →
      (∀ r : Fin (K - 1), rStar < r → compPartialSum b r = compPartialSum b' r) →
      compPartialSum b' rStar < compPartialSum b rStar →
      ∑ w ∈ Finset.range (2 ^ (D - 1)),
        eReal (martingalePhase K S u₀ w b - martingalePhase K S u₀ w b') = 0 := by
    intro b b' hb hb' hmax hgt
    set jStar : ℕ := compPartialSum b rStar - 1
    have hb_bnds := compPartialSum_bounds hb rStar
    have hj_lt : jStar < D - 1 := by omega
    -- Show shifting `w ↦ w + 2^{jStar}` flips the sign of `eReal (Ψ(b) - Ψ(b'))`.
    have hflip : ∀ w : ℕ,
        eReal (martingalePhase K S u₀ (w + 2 ^ jStar) b - martingalePhase K S u₀ (w + 2 ^ jStar) b') =
        -eReal (martingalePhase K S u₀ w b - martingalePhase K S u₀ w b') := by
      intro w
      -- Compute the difference of phases between `w + 2^{jStar}` and `w`.
      have hdiff_eq :
          (martingalePhase K S u₀ (w + 2 ^ jStar) b - martingalePhase K S u₀ (w + 2 ^ jStar) b') -
          (martingalePhase K S u₀ w b - martingalePhase K S u₀ w b') =
          ∑ r : Fin (K - 1),
            (((3 ^ r.val : ℕ) : ℝ) * ((2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b r) -
                                      (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b' r))) := by
        unfold martingalePhase
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h2S : (2 : ℝ) ^ S ≠ 0 := pow_ne_zero S (by norm_num)
        have h2b : (2 : ℝ) ^ (compPartialSum b r) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2b' : (2 : ℝ) ^ (compPartialSum b' r) ≠ 0 := pow_ne_zero _ (by norm_num)
        push_cast
        rw [pow_add (2 : ℝ) S (compPartialSum b r), pow_add (2 : ℝ) S (compPartialSum b' r)]
        field_simp [h2S, h2b, h2b']; ring
      -- Every `r ≠ rStar` contributes an integer; `r = rStar` contributes `int + 1/2`.
      have hterm_ne : ∀ r ∈ Finset.univ.erase rStar,
          ∃ z : ℤ, ((3 ^ r.val : ℕ) : ℝ) *
            ((2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b r) -
             (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b' r)) = (z : ℝ) := by
        intro r hr
        have hne_r : r ≠ rStar := (Finset.mem_erase.mp hr).1
        rcases lt_or_gt_of_ne hne_r with hlt | hgt_r
        · -- `r < rStar`: both `compPartialSum b r ≤ jStar` and `compPartialSum b' r ≤ jStar`.
          have h1 : compPartialSum b r ≤ jStar := by
            have := compPartialSum_strictMono hb hlt; omega
          have h2 : compPartialSum b' r ≤ jStar := by
            have := compPartialSum_strictMono hb' hlt; omega
          refine ⟨(3 ^ r.val : ℤ) * ((2 ^ (jStar - compPartialSum b r) : ℤ) -
                                     (2 ^ (jStar - compPartialSum b' r) : ℤ)), ?_⟩
          have hd1 : (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b r) =
              (2 : ℝ) ^ (jStar - compPartialSum b r) := by
            rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) h1]
          have hd2 : (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b' r) =
              (2 : ℝ) ^ (jStar - compPartialSum b' r) := by
            rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) h2]
          rw [hd1, hd2]; push_cast; ring
        · -- `r > rStar`: `compPartialSum b r = compPartialSum b' r`, so difference is `0`.
          refine ⟨0, ?_⟩
          rw [hmax r hgt_r, sub_self, mul_zero]; simp
      have hrest_int : ∃ Z : ℤ,
          ∑ r ∈ Finset.univ.erase rStar,
            (((3 ^ r.val : ℕ) : ℝ) * ((2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b r) -
                                      (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b' r))) = (Z : ℝ) := by
        choose f hf using hterm_ne
        refine ⟨∑ r ∈ (Finset.univ.erase rStar).attach, f r.val r.property, ?_⟩
        rw [Int.cast_sum, ← Finset.sum_attach (Finset.univ.erase rStar)]
        exact Finset.sum_congr rfl fun r _ => hf r.val r.property
      obtain ⟨Z, hZ⟩ := hrest_int
      have hrStar_term : ∃ Z₀ : ℤ,
          ((3 ^ rStar.val : ℕ) : ℝ) *
            ((2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b rStar) -
             (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b' rStar)) = (Z₀ : ℝ) + 1 / 2 := by
        have hodd3 : Odd (3 ^ rStar.val) := (by decide : Odd 3).pow
        obtain ⟨m, hm⟩ := hodd3
        have hb'_le : compPartialSum b' rStar ≤ jStar := by omega
        have hd1 : (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b rStar) = 1 / 2 := by
          have hpow : (2 : ℝ) ^ (compPartialSum b rStar) = (2 : ℝ) ^ jStar * 2 := by
            rw [← pow_succ, show jStar + 1 = compPartialSum b rStar by omega]
          rw [hpow]; field_simp [pow_ne_zero jStar (by norm_num : (2 : ℝ) ≠ 0)]
        have hd2 : (2 : ℝ) ^ jStar / (2 : ℝ) ^ (compPartialSum b' rStar) =
            (2 : ℝ) ^ (jStar - compPartialSum b' rStar) := by
          rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hb'_le]
        refine ⟨(m : ℤ) - (3 ^ rStar.val : ℤ) * (2 ^ (jStar - compPartialSum b' rStar) : ℤ), ?_⟩
        rw [hd1, hd2]
        have hmR : (3 : ℝ) ^ rStar.val = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        push_cast
        calc (3 : ℝ) ^ rStar.val * (1 / 2 - (2 : ℝ) ^ (jStar - compPartialSum b' rStar))
            = (2 * (m : ℝ) + 1) * (1 / 2) - (3 : ℝ) ^ rStar.val * (2 : ℝ) ^ (jStar - compPartialSum b' rStar) := by
              rw [mul_sub, ← hmR]
          _ = ((m : ℝ) - (3 : ℝ) ^ rStar.val * (2 : ℝ) ^ (jStar - compPartialSum b' rStar)) + 1 / 2 := by
              ring
      obtain ⟨Z₀, hZ₀⟩ := hrStar_term
      have htot :
          martingalePhase K S u₀ (w + 2 ^ jStar) b - martingalePhase K S u₀ (w + 2 ^ jStar) b' =
          (martingalePhase K S u₀ w b - martingalePhase K S u₀ w b') + 1 / 2 + ((Z₀ + Z : ℤ) : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar), hZ₀, hZ] at hdiff_eq
        push_cast; linarith
      rw [htot, eReal_add_int, eReal_add, eReal_half]; ring
    -- Partition `Finset.range (2^(D - 1))` into `W0` (`(w / 2^jStar) % 2 = 0`) and `W1` (`= 1`).
    set N : ℕ := 2 ^ (D - 1)
    set W0 : Finset ℕ := (Finset.range N).filter (fun w => (w / 2 ^ jStar) % 2 = 0)
    set W1 : Finset ℕ := (Finset.range N).filter (fun w => (w / 2 ^ jStar) % 2 = 1)
    have hpart : Finset.range N = W0 ∪ W1 := by
      ext w
      simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw; rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ jStar) with h0 | h1
        · exact Or.inl ⟨hw, h0⟩
        · exact Or.inr ⟨hw, h1⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj : Disjoint W0 W1 := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; omega
    have hbij : ∑ w ∈ W1, eReal (martingalePhase K S u₀ w b - martingalePhase K S u₀ w b') =
        ∑ w ∈ W0, eReal (martingalePhase K S u₀ (w + 2 ^ jStar) b - martingalePhase K S u₀ (w + 2 ^ jStar) b') := by
      symm
      refine Finset.sum_bij (fun w _ => w + 2 ^ jStar) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwN, hbit0⟩ := Finset.mem_filter.mp hw
        have hw_lt : w < N := Finset.mem_range.mp hwN
        have h2j_pos : 0 < 2 ^ jStar := pow_pos (by omega) jStar
        have hdiv_add : (w + 2 ^ jStar) / 2 ^ jStar = w / 2 ^ jStar + 1 := by
          rw [Nat.add_div_right w h2j_pos]
        have hbit1 : ((w + 2 ^ jStar) / 2 ^ jStar) % 2 = 1 := by omega
        have hlt_N : w + 2 ^ jStar < N := by
          have hdvd : 2 ^ (jStar + 1) ∣ N := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hdvd
          have hqN : N = 2 ^ jStar * (2 * q) := by
            rw [hq, pow_succ]; ring
          have hdiv_lt : w / 2 ^ jStar < 2 * q := by
            have := Nat.div_lt_of_lt_mul (by rwa [← hqN] : w < 2 ^ jStar * (2 * q))
            exact this
          have hdiv_le : w / 2 ^ jStar + 1 < 2 * q := by omega
          have hrem : w % 2 ^ jStar < 2 ^ jStar := Nat.mod_lt w h2j_pos
          have hw_eq : w = 2 ^ jStar * (w / 2 ^ jStar) + w % 2 ^ jStar := (Nat.div_add_mod w (2 ^ jStar)).symm
          have hbound : 2 ^ jStar * (w / 2 ^ jStar + 1) + w % 2 ^ jStar < 2 ^ jStar * (2 * q) := by
            calc 2 ^ jStar * (w / 2 ^ jStar + 1) + w % 2 ^ jStar
                < 2 ^ jStar * (w / 2 ^ jStar + 1) + 2 ^ jStar := Nat.add_lt_add_left hrem _
              _ = 2 ^ jStar * (w / 2 ^ jStar + 2) := by ring
              _ ≤ 2 ^ jStar * (2 * q) := Nat.mul_le_mul_left _ (by omega)
          rw [hqN]
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_N, hbit1⟩
      · intro w₁ _ w₂ _ heq; omega
      · intro w hw
        obtain ⟨hwN, hbit1⟩ := Finset.mem_filter.mp hw
        have hw_lt : w < N := Finset.mem_range.mp hwN
        have h2j_pos : 0 < 2 ^ jStar := pow_pos (by omega) jStar
        have hge : 2 ^ jStar ≤ w := by
          have hq_ne : w / 2 ^ jStar ≠ 0 := fun h0 => by rw [h0] at hbit1; simp at hbit1
          have hpos : 1 ≤ w / 2 ^ jStar := Nat.pos_of_ne_zero hq_ne
          have hmul : 2 ^ jStar ≤ 2 ^ jStar * (w / 2 ^ jStar) := Nat.le_mul_of_pos_right _ hpos
          have hdm := Nat.div_add_mod w (2 ^ jStar)
          omega
        refine ⟨w - 2 ^ jStar, ?_, Nat.sub_add_cancel hge⟩
        have hdiv_sub : (w - 2 ^ jStar) / 2 ^ jStar + 1 = w / 2 ^ jStar := by
          have := Nat.add_div_right (w - 2 ^ jStar) h2j_pos
          rw [Nat.sub_add_cancel hge] at this
          exact this.symm
        have hlt' : w - 2 ^ jStar < N := lt_trans (Nat.sub_lt (by omega) h2j_pos) hw_lt
        have hmod0 : (w - 2 ^ jStar) / 2 ^ jStar % 2 = 0 := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hmod0⟩
      · intro _ _; rfl
    rw [hpart, Finset.sum_union hdisj, hbij]
    simp_rw [hflip, Finset.sum_neg_distrib, add_neg_cancel]
  rcases lt_or_gt_of_ne hrStar_ne with hlt | hgt
  · -- Swap `a` and `a'`, take complex conjugate!
    have h0 := hvanish_gt a' a ha' ha (fun r hr => (hrStar_max r hr).symm) hlt
    have hconj := congrArg (starRingEnd ℂ) h0
    rw [map_sum, map_zero] at hconj
    rw [← hconj]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [eReal_conj]; congr 1; ring
  · exact hvanish_gt a a' ha ha' hrStar_max hgt

/-- **Theorem 22 (`theorem_2adic_Kstep_martingale_L2_identity`):**
    Exact `L^2` martingale variance identity (`Wave 262B` `(3.1)`):
    for EVERY `K ≥ 2`, `D ≥ K`, `S : ℕ`, `u₀ : ℕ`, and ANY finite set `𝒜` of positive
    `K`-step compositions of `D`,
    `2^{-(D - 1)} ∑_{w < 2^{D - 1}} ‖∑_{a ∈ 𝒜} e(Ψ(a; S, u₀, w))‖² = 𝒜.card` identically! -/
theorem theorem_2adic_Kstep_martingale_L2_identity
    (K D S u₀ : ℕ) (hK : 2 ≤ K) (hD : K ≤ D)
    (𝒜 : Finset (Fin K → ℕ)) (h𝒜 : ∀ a ∈ 𝒜, IsPosComp K D a) :
    ((2 : ℝ) ^ (D - 1))⁻¹ * ∑ w ∈ Finset.range (2 ^ (D - 1)),
      ‖∑ a ∈ 𝒜, eReal (martingalePhase K S u₀ w a)‖ ^ 2 = (𝒜.card : ℝ) := by
  have h2neC : ((2 : ℂ) ^ (D - 1)) ≠ 0 := pow_ne_zero (D - 1) (by norm_num)
  suffices hC :
      ((((2 : ℝ) ^ (D - 1))⁻¹ * ∑ w ∈ Finset.range (2 ^ (D - 1)),
        ‖∑ a ∈ 𝒜, eReal (martingalePhase K S u₀ w a)‖ ^ 2 : ℝ) : ℂ) = (𝒜.card : ℂ) by
    exact Complex.ofReal_injective (by simpa using hC)
  have hexpand : ∀ w : ℕ,
      (‖∑ a ∈ 𝒜, eReal (martingalePhase K S u₀ w a)‖ ^ 2 : ℂ) =
      ∑ a ∈ 𝒜, ∑ a' ∈ 𝒜, eReal (martingalePhase K S u₀ w a - martingalePhase K S u₀ w a') := by
    intro w
    have h1 : (‖∑ a ∈ 𝒜, eReal (martingalePhase K S u₀ w a)‖ ^ 2 : ℂ) =
        (∑ a ∈ 𝒜, eReal (martingalePhase K S u₀ w a)) *
        starRingEnd ℂ (∑ a' ∈ 𝒜, eReal (martingalePhase K S u₀ w a')) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [h1, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [eReal_conj, ← eReal_add, sub_eq_add_neg]
  push_cast
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∑ a ∈ 𝒜, ∑ w ∈ Finset.range (2 ^ (D - 1)), ∑ a' ∈ 𝒜,
        eReal (martingalePhase K S u₀ w a - martingalePhase K S u₀ w a') =
      ∑ a ∈ 𝒜, ∑ a' ∈ 𝒜, ∑ w ∈ Finset.range (2 ^ (D - 1)),
        eReal (martingalePhase K S u₀ w a - martingalePhase K S u₀ w a') :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ a ∈ 𝒜, ∀ a' ∈ 𝒜,
      ∑ w ∈ Finset.range (2 ^ (D - 1)),
        eReal (martingalePhase K S u₀ w a - martingalePhase K S u₀ w a') =
      if a = a' then ((2 : ℂ) ^ (D - 1)) else 0 := by
    intro a ha a' ha'
    by_cases heq : a = a'
    · subst heq; simp [sub_self, eReal_zero]
    · simp only [heq, ↓reduceIte]
      exact theorem_2adic_Kstep_martingale_orthogonality K D S u₀ hK hD a a' (h𝒜 a ha) (h𝒜 a' ha') heq
  have hsum_eq : ∑ a ∈ 𝒜, ∑ a' ∈ 𝒜, ∑ w ∈ Finset.range (2 ^ (D - 1)),
        eReal (martingalePhase K S u₀ w a - martingalePhase K S u₀ w a') =
      ((2 : ℂ) ^ (D - 1)) * (𝒜.card : ℂ) := by
    calc _ = ∑ a ∈ 𝒜, ∑ a' ∈ 𝒜, if a = a' then ((2 : ℂ) ^ (D - 1)) else 0 :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => hinner a ha a' ha'
      _ = ∑ a ∈ 𝒜, ((2 : ℂ) ^ (D - 1)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_ite_eq 𝒜 a]; simp [ha]
      _ = ((2 : ℂ) ^ (D - 1)) * (𝒜.card : ℂ) := by simp [mul_comm]
  rw [hsum_eq, inv_mul_cancel_left₀ h2neC]

end Pillar2ProjectionRepulsionABCAndMartingale

/-! ============================================================================================
## PILLAR 3: Rigid-Monotone Positive Carry Bounds & Exact `2`-Adic Causal Light-Cone
## Directly on Frozen `Collatz.Theory.syrIter` (`Wave 262D` Theorems 1A & 2A–2B)
============================================================================================ -/

section Pillar3MonotoneCarryAndLightCone

/-- Positive carry polynomial `Q(A) = ∑_{j=0}^{K-1} 3^{K-1-j} · 2^{A_j}`. -/
def monotoneCarryQ (K : ℕ) (A : Fin K → ℕ) : ℕ :=
  ∑ j : Fin K, 3 ^ (K - 1 - j.val) * 2 ^ A j

private lemma sum_three_two_geom (K : ℕ) :
    ∑ j : Fin K, 3 ^ (K - 1 - j.val) * 2 ^ j.val = 3 ^ K - 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Fin.val_castSucc]
    have hpref : ∑ j : Fin K, 3 ^ (K - j.val) * 2 ^ j.val =
        3 * ∑ j : Fin K, 3 ^ (K - 1 - j.val) * 2 ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : K - j.val = (K - 1 - j.val) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hpref, ih]
    have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
    have h23' : 2 ^ (K + 1) ≤ 3 ^ (K + 1) := Nat.pow_le_pow_left (by decide) (K + 1)
    rw [pow_succ 3 K, pow_succ 2 K]
    omega

private lemma strictMono_lower_and_upper {K S : ℕ} {A : Fin K → ℕ}
    (hmono : StrictMono A) (hbound : ∀ j : Fin K, A j < S) (j : Fin K) :
    j.val ≤ A j ∧ A j ≤ S - K + j.val := by
  have hlo : ∀ m : ℕ, (hm : m < K) → m ≤ A ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hlt : A ⟨m, by omega⟩ < A ⟨m + 1, hm⟩ := hmono (by simp [Fin.lt_def])
      omega
  have hhi : ∀ d : ℕ, (hd : d < K) → A ⟨K - 1 - d, by omega⟩ + d ≤ S - 1 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := hbound ⟨K - 1 - 0, by omega⟩
      omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hlt : A ⟨K - 1 - (d + 1), by omega⟩ < A ⟨K - 1 - d, by omega⟩ :=
        hmono (by simp [Fin.lt_def]; omega)
      omega
  have hlo_j : j.val ≤ A j := hlo j.val j.isLt
  have hhi_j : A j + (K - 1 - j.val) ≤ S - 1 := by
    have h := hhi (K - 1 - j.val) (by omega)
    have hidx : (⟨K - 1 - (K - 1 - j.val), by omega⟩ : Fin K) = j := Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact h
  have hKS : K ≤ S := by
    have h0 := hlo (K - 1) (by omega)
    have h1 := hbound ⟨K - 1, by omega⟩
    omega
  exact ⟨hlo_j, by omega⟩

/-- **Theorem 23 (`theorem_monotone_carry_Q_min_exact`):**
    Exact positive-monotone floor (`Wave 262D` Theorem 1A(1)):
    for EVERY `K ≥ 1` and ANY strictly monotone `A : Fin K → ℕ` with `A 0 = 0`,
    `3^K - 2^K ≤ monotoneCarryQ K A`, with exact equality at `A j = j.val`. -/
theorem theorem_monotone_carry_Q_min_exact (K : ℕ) (hK : 1 ≤ K) (A : Fin K → ℕ)
    (hmono : StrictMono A) :
    3 ^ K - 2 ^ K ≤ monotoneCarryQ K A ∧
    monotoneCarryQ K (fun j : Fin K => j.val) = 3 ^ K - 2 ^ K := by
  have _ := hK
  have hlo : ∀ m : ℕ, (hm : m < K) → m ≤ A ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hlt : A ⟨m, by omega⟩ < A ⟨m + 1, hm⟩ := hmono (by simp [Fin.lt_def])
      omega
  have heq : monotoneCarryQ K (fun j : Fin K => j.val) = 3 ^ K - 2 ^ K := sum_three_two_geom K
  have hle : monotoneCarryQ K (fun j : Fin K => j.val) ≤ monotoneCarryQ K A := by
    unfold monotoneCarryQ
    refine Finset.sum_le_sum fun j _ => ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hlo j.val j.isLt))
  rw [heq] at hle
  exact ⟨hle, heq⟩

/-- **Theorem 24 (`theorem_monotone_carry_Q_max_exact`):**
    Exact positive-monotone ceiling (`Wave 262D` Theorem 1A(1)):
    for EVERY `1 ≤ K ≤ S` and ANY strictly monotone `A : Fin K → ℕ` with `A 0 = 0` and `∀ j, A j < S`,
    `monotoneCarryQ K A ≤ 3^{K - 1} + 2^{S - K + 1} * (3^{K - 1} - 2^{K - 1})`,
    with exact equality at the 1-circuit ceiling word `A_max(0) = 0, A_max(j) = S - K + j`. -/
theorem theorem_monotone_carry_Q_max_exact (K S : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S)
    (A : Fin K → ℕ) (hA0 : A ⟨0, by omega⟩ = 0) (hmono : StrictMono A)
    (hbound : ∀ j : Fin K, A j < S) :
    monotoneCarryQ K A ≤ 3 ^ (K - 1) + 2 ^ (S - K + 1) * (3 ^ (K - 1) - 2 ^ (K - 1)) ∧
    monotoneCarryQ K (fun j : Fin K => if j.val = 0 then 0 else S - K + j.val) =
      3 ^ (K - 1) + 2 ^ (S - K + 1) * (3 ^ (K - 1) - 2 ^ (K - 1)) := by
  let Amax : Fin K → ℕ := fun j => if j.val = 0 then 0 else S - K + j.val
  have hle_max : ∀ j : Fin K, A j ≤ Amax j := by
    intro j
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq, hA0]; simp [Amax]
    · simp only [Amax, hj0, ↓reduceIte]
      exact (strictMono_lower_and_upper hmono hbound j).2
  have heval_max : monotoneCarryQ K Amax =
      3 ^ (K - 1) + 2 ^ (S - K + 1) * (3 ^ (K - 1) - 2 ^ (K - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
    unfold monotoneCarryQ
    rw [Fin.sum_univ_succ]
    simp only [Amax, Fin.val_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one,
               Fin.val_succ, Nat.succ_ne_zero]
    congr 1
    have htail : ∑ i : Fin m, 3 ^ (m - (i.val + 1)) * 2 ^ (S - (m + 1) + (i.val + 1)) =
        2 ^ (S - (m + 1) + 1) * ∑ i : Fin m, 3 ^ (m - 1 - i.val) * 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp1 : m - (i.val + 1) = m - 1 - i.val := by omega
      have hexp2 : S - (m + 1) + (i.val + 1) = (S - (m + 1) + 1) + i.val := by omega
      rw [hexp1, hexp2, pow_add]; ring
    rw [htail, sum_three_two_geom m]
  have hle : monotoneCarryQ K A ≤ monotoneCarryQ K Amax := by
    unfold monotoneCarryQ
    refine Finset.sum_le_sum fun j _ => ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hle_max j))
  rw [heval_max] at hle
  exact ⟨hle, heval_max⟩

/-- Single-step exact `2`-adic light-cone invariance and linear wedge for any odd multiplier `m`. -/
private lemma syrStep_lightcone_step (x x' b m : ℕ) (σ : ℤ)
    (_hσ : σ = 1 ∨ σ = -1) (_hm : m % 2 = 1)
    (hdiff : (x' : ℤ) - (x : ℤ) = σ * (m : ℤ) * (2 : ℤ) ^ b)
    (hlt : syrExp x < b) :
    syrExp x' = syrExp x ∧
    (syrStep x' : ℤ) - (syrStep x : ℤ) = σ * ((3 * m : ℕ) : ℤ) * (2 : ℤ) ^ (b - syrExp x) := by
  have hfac := syrStep_factor x
  have hfac' := syrStep_factor x'
  have hodd := syrStep_odd x
  have hodd' := syrStep_odd x'
  set a : ℕ := syrExp x
  set u : ℕ := syrStep x
  have h3x' : (3 * x' + 1 : ℤ) = (2 : ℤ) ^ a * ((u : ℤ) + σ * (3 * m : ℤ) * (2 : ℤ) ^ (b - a)) := by
    have hfacZ : (2 : ℤ) ^ a * (u : ℤ) = 3 * (x : ℤ) + 1 := by exact_mod_cast hfac
    have h2b : (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    calc (3 * x' + 1 : ℤ)
        = (3 * (x : ℤ) + 1) + 3 * ((x' : ℤ) - (x : ℤ)) := by ring
      _ = (2 : ℤ) ^ a * (u : ℤ) + 3 * (σ * (m : ℤ) * ((2 : ℤ) ^ a * (2 : ℤ) ^ (b - a))) := by
          rw [hfacZ, hdiff, h2b]
      _ = (2 : ℤ) ^ a * ((u : ℤ) + σ * (3 * m : ℤ) * (2 : ℤ) ^ (b - a)) := by ring
  set vZ : ℤ := (u : ℤ) + σ * (3 * m : ℤ) * (2 : ℤ) ^ (b - a)
  have hvZ_pos : 0 < vZ := by
    have hpos : (0 : ℤ) < 3 * (x' : ℤ) + 1 := by positivity
    have h2a_pos : (0 : ℤ) < (2 : ℤ) ^ a := by positivity
    nlinarith
  have hvZ_odd : vZ % 2 = 1 := by
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (b - a) := by
      exact_mod_cast dvd_pow_self 2 (by omega : b - a ≠ 0)
    obtain ⟨t, ht⟩ := h2dvd
    have hu_odd : (u : ℤ) % 2 = 1 := by exact_mod_cast hodd
    have : vZ = (u : ℤ) + 2 * (σ * (3 * m : ℤ) * t) := by dsimp [vZ]; rw [ht]; ring
    rw [this]; omega
  set v : ℕ := vZ.toNat
  have hv_cast : (v : ℤ) = vZ := Int.toNat_of_nonneg hvZ_pos.le
  have hv_odd : v % 2 = 1 := by omega
  have hfac_v : 2 ^ a * v = 3 * x' + 1 := by
    have : ((2 ^ a * v : ℕ) : ℤ) = ((3 * x' + 1 : ℕ) : ℤ) := by
      push_cast; rw [hv_cast, ← h3x']
    exact_mod_cast this
  -- Uniqueness of `(syrExp x', syrStep x')`: `2^a * v = 2^(syrExp x') * syrStep x'` with `v, syrStep x'` odd.
  have huniq : a = syrExp x' ∧ v = syrStep x' := by
    have heq : 2 ^ a * v = 2 ^ syrExp x' * syrStep x' := hfac_v.trans hfac'.symm
    have h2odd : ∀ k w₁ w₂ : ℕ, w₁ % 2 = 1 → w₂ % 2 = 1 → 2 ^ k * w₁ = w₂ → k = 0 ∧ w₁ = w₂ := by
      intro k w₁ w₂ hw₁ hw₂ h
      cases k with
      | zero => simp at h; exact ⟨rfl, h⟩
      | succ k =>
        rw [pow_succ', mul_assoc] at h
        omega
    rcases le_total a (syrExp x') with hle | hle
    · have hdiv : 2 ^ a * v = 2 ^ a * (2 ^ (syrExp x' - a) * syrStep x') := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, heq]
      have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) a) hdiv
      have ⟨hk0, hvw⟩ := h2odd (syrExp x' - a) (syrStep x') v hodd' hv_odd hcancel.symm
      exact ⟨by omega, hvw.symm⟩
    · have hdiv : 2 ^ syrExp x' * (2 ^ (a - syrExp x') * v) = 2 ^ syrExp x' * syrStep x' := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, heq]
      have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (syrExp x')) hdiv
      have ⟨hk0, hvw⟩ := h2odd (a - syrExp x') v (syrStep x') hv_odd hodd' hcancel
      exact ⟨by omega, hvw⟩
  refine ⟨huniq.1.symm, ?_⟩
  rw [← huniq.2, hv_cast]
  dsimp [vZ, u, a]
  ring

/-- **Theorem 25 (`theorem_sharp_2adic_causal_lightcone_invariance_and_wedge`):**
    Exact Sharp `2`-Adic Causal Light-Cone & Linear Wedge Theorem directly on frozen
    `Collatz.Theory.syrIter` / `syrPath` (`Wave 262D` Theorem 2A(1)):
    for EVERY `x x' b T : ℕ` and `σ ∈ {1, -1}` with `(x' : ℤ) - (x : ℤ) = σ * 2^b`,
    if `(syrPath T x).sum < b`, then:
    1. `syrPath T x' = syrPath T x`, AND
    2. `(2 : ℤ) ^ (syrPath T x).sum * ((syrIter T x' : ℤ) - (syrIter T x : ℤ)) = σ * 3^T * 2^b`. -/
theorem theorem_sharp_2adic_causal_lightcone_invariance_and_wedge
    (x x' b T : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hdiff : (x' : ℤ) - (x : ℤ) = σ * (2 : ℤ) ^ b)
    (hcone : (syrPath T x).sum < b) :
    syrPath T x' = syrPath T x ∧
    (2 : ℤ) ^ (syrPath T x).sum * ((syrIter T x' : ℤ) - (syrIter T x : ℤ)) =
      σ * (3 : ℤ) ^ T * (2 : ℤ) ^ b := by
  -- Generalize to arbitrary odd multiplier `m` for clean induction on `T`.
  suffices hgen : ∀ (T x x' b m : ℕ), m % 2 = 1 →
      (x' : ℤ) - (x : ℤ) = σ * (m : ℤ) * (2 : ℤ) ^ b →
      (syrPath T x).sum < b →
      syrPath T x' = syrPath T x ∧
      (2 : ℤ) ^ (syrPath T x).sum * ((syrIter T x' : ℤ) - (syrIter T x : ℤ)) =
        σ * (m : ℤ) * (3 : ℤ) ^ T * (2 : ℤ) ^ b by
    have h := hgen T x x' b 1 (by decide) (by simpa using hdiff) hcone
    simpa using h
  intro T
  induction T with
  | zero =>
    intro x x' b m _ hd _
    simp [syrPath, syrIter, hd]
  | succ T ih =>
    intro x x' b m hm hd hc
    simp only [syrPath, List.sum_cons] at hc ⊢
    have hlt1 : syrExp x < b := by omega
    obtain ⟨hexp, hstep_diff⟩ := syrStep_lightcone_step x x' b m σ hσ hm hd hlt1
    have h3m_odd : (3 * m) % 2 = 1 := by omega
    have hc' : (syrPath T (syrStep x)).sum < b - syrExp x := by omega
    obtain ⟨hpath_tail, hwedge_tail⟩ := ih (syrStep x) (syrStep x') (b - syrExp x) (3 * m)
      h3m_odd hstep_diff hc'
    refine ⟨?_, ?_⟩
    · rw [hexp, hpath_tail]
    · simp only [syrIter]
      rw [pow_add, mul_assoc, hwedge_tail]
      have h2b : (2 : ℤ) ^ syrExp x * (2 : ℤ) ^ (b - syrExp x) = (2 : ℤ) ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hlt1.le]
      rw [pow_succ']
      calc (2 : ℤ) ^ syrExp x * (σ * (3 * (m : ℤ)) * (3 : ℤ) ^ T * (2 : ℤ) ^ (b - syrExp x))
          = σ * (m : ℤ) * (3 * (3 : ℤ) ^ T) * ((2 : ℤ) ^ syrExp x * (2 : ℤ) ^ (b - syrExp x)) := by ring
        _ = σ * (m : ℤ) * (3 * (3 : ℤ) ^ T) * (2 : ℤ) ^ b := by rw [h2b]

private lemma nat_xor_two_pow_sub (x b : ℕ) :
    ((x ^^^ 2 ^ b : ℕ) : ℤ) - (x : ℤ) =
      (if Nat.testBit x b then (-1 : ℤ) else 1) * (2 : ℤ) ^ b := by
  -- Induction on `b` via `x = 2 * (x / 2) + x % 2`.
  have hmain : ∀ (b x : ℕ),
      (Nat.testBit x b = true → (x ^^^ 2 ^ b) + 2 ^ b = x) ∧
      (Nat.testBit x b = false → x ^^^ 2 ^ b = x + 2 ^ b) := by
    intro b
    induction b with
    | zero =>
      intro x
      have hx_div : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have hxor_div : (x ^^^ 1) / 2 = x / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_div_two, Nat.testBit_xor, show (1 : ℕ) = 2 ^ 0 by rfl,
            Nat.testBit_two_pow, Nat.testBit_div_two]
        simp
      have hxor_mod : (x ^^^ 1) % 2 = ((x % 2) ^^^ 1) := by
        have h1 := Nat.testBit_zero (x ^^^ 1)
        have h2 := Nat.testBit_zero x
        have htb1 : Nat.testBit 1 0 = true := by decide
        rw [Nat.testBit_xor, htb1, h2] at h1
        simp only [Bool.xor_true] at h1
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1x <;>
          rcases Nat.mod_two_eq_zero_or_one (x ^^^ 1) with h0' | h1'
        · rw [h0, h0'] at h1; exact absurd h1 (by decide)
        · rw [h0, h1']; decide
        · rw [h1x, h0']; decide
        · rw [h1x, h1'] at h1; exact absurd h1 (by decide)
      have hdm' : x ^^^ 1 = 2 * (x / 2) + ((x % 2) ^^^ 1) := by
        have := (Nat.div_add_mod (x ^^^ 1) 2).symm
        rwa [hxor_div, hxor_mod] at this
      have htb0 : Nat.testBit x 0 = decide (x % 2 = 1) := by
        rw [Nat.testBit_zero]
      constructor
      · intro ht
        rw [htb0] at ht
        have hx1 : x % 2 = 1 := of_decide_eq_true ht
        simp only [pow_zero]
        have h11 : (1 : ℕ) ^^^ 1 = 0 := by decide
        rw [hdm', hx1, h11]; omega
      · intro hf
        rw [htb0] at hf
        have hx0 : x % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact h0
          · simp [h1] at hf
        simp only [pow_zero]
        have h01 : (0 : ℕ) ^^^ 1 = 1 := by decide
        rw [hdm', hx0, h01]; omega
    | succ b ih =>
      intro x
      have htb : Nat.testBit x (b + 1) = Nat.testBit (x / 2) b := by
        rw [← Nat.testBit_div_two]
      have hxor_div : (x ^^^ 2 ^ (b + 1)) / 2 = (x / 2) ^^^ 2 ^ b := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow,
            Nat.testBit_two_pow, Nat.testBit_div_two]
        simp [Nat.add_right_cancel_iff]
      have hxor_mod : (x ^^^ 2 ^ (b + 1)) % 2 = x % 2 := by
        have h1 := Nat.testBit_zero (x ^^^ 2 ^ (b + 1))
        have h2 := Nat.testBit_zero x
        rw [Nat.testBit_xor, Nat.testBit_two_pow] at h1
        simp only [Nat.succ_ne_zero, decide_false, Bool.xor_false] at h1
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1x <;>
          rcases Nat.mod_two_eq_zero_or_one (x ^^^ 2 ^ (b + 1)) with h0' | h1' <;> simp_all
      have hdm : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have hdm' : x ^^^ 2 ^ (b + 1) = 2 * ((x / 2) ^^^ 2 ^ b) + x % 2 := by
        have := (Nat.div_add_mod (x ^^^ 2 ^ (b + 1)) 2).symm
        rwa [hxor_div, hxor_mod] at this
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
      constructor
      · intro ht
        rw [htb] at ht
        have hrec := (ih (x / 2)).1 ht
        rw [hdm', hpow]; omega
      · intro hf
        rw [htb] at hf
        have hrec := (ih (x / 2)).2 hf
        rw [hdm', hpow]; omega
  by_cases hbit : Nat.testBit x b = true
  · simp only [hbit, ↓reduceIte, neg_one_mul]
    have hZ : ((x ^^^ 2 ^ b : ℕ) : ℤ) + (2 : ℤ) ^ b = (x : ℤ) := by
      exact_mod_cast (hmain b x).1 hbit
    linarith
  · have hfalse : Nat.testBit x b = false := Bool.eq_false_iff.mpr hbit
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hZ : ((x ^^^ 2 ^ b : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ b := by
      exact_mod_cast (hmain b x).2 hfalse
    linarith

/-- **Theorem 26 (`theorem_sharp_2adic_lightcone_xor_wedge`):**
    Exact single-bit-flip (`x' = x ^^^ 2^b`) instantiation of the `2`-adic causal light-cone
    directly on frozen `Collatz.Theory.syrIter` / `syrPath`:
    if `(syrPath T x).sum < b`, then `syrPath T (x ^^^ 2^b) = syrPath T x` AND
    `2^{S_T(x)} * (syrIter T (x ^^^ 2^b) - syrIter T x) = ± 3^T * 2^b`. -/
theorem theorem_sharp_2adic_lightcone_xor_wedge (x b T : ℕ) (hcone : (syrPath T x).sum < b) :
    syrPath T (x ^^^ 2 ^ b) = syrPath T x ∧
    (2 : ℤ) ^ (syrPath T x).sum * ((syrIter T (x ^^^ 2 ^ b) : ℤ) - (syrIter T x : ℤ)) =
      (if Nat.testBit x b then (-1 : ℤ) else 1) * (3 : ℤ) ^ T * (2 : ℤ) ^ b := by
  have hσ : (if Nat.testBit x b then (-1 : ℤ) else 1) = 1 ∨
            (if Nat.testBit x b then (-1 : ℤ) else 1) = -1 := by
    split_ifs <;> simp
  exact theorem_sharp_2adic_causal_lightcone_invariance_and_wedge
    x (x ^^^ 2 ^ b) b T _ hσ (nat_xor_two_pow_sub x b) hcone

/-- **Theorem 27 (`theorem_sharp_2adic_causal_lightcone_exact_impact_direction`):**
    Exact first-impact valuation law at `T^* ≥ 1` (`S_{T^*-1}(x) < b ≤ S_{T^*}(x)`)
    directly on frozen `Collatz.Theory.syrIter` (`Wave 262D` Theorem 2A(2)):
    1. If `b < (syrPath T x).sum`, then `syrExp (syrIter (T - 1) x') = b - (syrPath (T - 1) x).sum < syrExp (syrIter (T - 1) x)`;
    2. If `b = (syrPath T x).sum`, then `syrExp (syrIter (T - 1) x) < syrExp (syrIter (T - 1) x')`. -/
theorem theorem_sharp_2adic_causal_lightcone_exact_impact_direction
    (x x' b T : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hT : 1 ≤ T)
    (hdiff : (x' : ℤ) - (x : ℤ) = σ * (2 : ℤ) ^ b)
    (hbefore : (syrPath (T - 1) x).sum < b)
    (_himpact : b ≤ (syrPath T x).sum) :
    (b < (syrPath T x).sum →
      syrExp (syrIter (T - 1) x') = b - (syrPath (T - 1) x).sum ∧
      syrExp (syrIter (T - 1) x') < syrExp (syrIter (T - 1) x)) ∧
    (b = (syrPath T x).sum →
      syrExp (syrIter (T - 1) x) < syrExp (syrIter (T - 1) x')) := by
  set T₀ : ℕ := T - 1
  have hT_eq : T = T₀ + 1 := (Nat.sub_add_cancel hT).symm
  set y : ℕ := syrIter T₀ x
  set y' : ℕ := syrIter T₀ x'
  set S₀ : ℕ := (syrPath T₀ x).sum
  have hsumT : (syrPath T x).sum = S₀ + syrExp y := by
    rw [hT_eq, theorem_syrPath_add T₀ 1 x, List.sum_append]
    simp [syrPath, S₀, y]
  have hwedge := (theorem_sharp_2adic_causal_lightcone_invariance_and_wedge x x' b T₀ σ hσ hdiff hbefore).2
  have hy_diff : (y' : ℤ) - (y : ℤ) = σ * (3 : ℤ) ^ T₀ * (2 : ℤ) ^ (b - S₀) := by
    have h2S₀ : (2 : ℤ) ^ S₀ ≠ 0 := pow_ne_zero S₀ (by norm_num)
    have h2b : (2 : ℤ) ^ b = (2 : ℤ) ^ S₀ * (2 : ℤ) ^ (b - S₀) := by
      rw [← pow_add, Nat.add_sub_of_le hbefore.le]
    apply mul_left_cancel₀ h2S₀
    calc (2 : ℤ) ^ S₀ * ((y' : ℤ) - (y : ℤ))
        = σ * (3 : ℤ) ^ T₀ * (2 : ℤ) ^ b := hwedge
      _ = (2 : ℤ) ^ S₀ * (σ * (3 : ℤ) ^ T₀ * (2 : ℤ) ^ (b - S₀)) := by rw [h2b]; ring
  set r : ℕ := b - S₀
  set a : ℕ := syrExp y
  set u : ℕ := syrStep y
  have hfac := syrStep_factor y
  have hfac' := syrStep_factor y'
  have hodd := syrStep_odd y
  have hodd' := syrStep_odd y'
  have h3y' : (3 * y' + 1 : ℤ) = (2 : ℤ) ^ a * (u : ℤ) + σ * (3 : ℤ) ^ (T₀ + 1) * (2 : ℤ) ^ r := by
    have hfacZ : (2 : ℤ) ^ a * (u : ℤ) = 3 * (y : ℤ) + 1 := by exact_mod_cast hfac
    calc (3 * y' + 1 : ℤ)
        = (3 * (y : ℤ) + 1) + 3 * ((y' : ℤ) - (y : ℤ)) := by ring
      _ = (2 : ℤ) ^ a * (u : ℤ) + 3 * (σ * (3 : ℤ) ^ T₀ * (2 : ℤ) ^ r) := by rw [hfacZ, hy_diff]
      _ = (2 : ℤ) ^ a * (u : ℤ) + σ * (3 : ℤ) ^ (T₀ + 1) * (2 : ℤ) ^ r := by rw [pow_succ']; ring
  have h3oddZ : ((3 : ℤ) ^ (T₀ + 1)) % 2 = 1 := by
    have : Odd (3 ^ (T₀ + 1)) := (by decide : Odd 3).pow
    exact_mod_cast Nat.odd_iff.mp this
  have hσ3_odd : (σ * (3 : ℤ) ^ (T₀ + 1)) % 2 = 1 := by
    rcases hσ with rfl | rfl <;> omega
  constructor
  · -- Case 1: `b < S_T(x)`, i.e. `r < a`.
    intro hlt
    have hra : r < a := by omega
    have h2a : (2 : ℤ) ^ a = (2 : ℤ) ^ r * (2 : ℤ) ^ (a - r) := by
      rw [← pow_add, Nat.add_sub_of_le hra.le]
    set vZ : ℤ := (2 : ℤ) ^ (a - r) * (u : ℤ) + σ * (3 : ℤ) ^ (T₀ + 1)
    have h3y'_fac : (3 * y' + 1 : ℤ) = (2 : ℤ) ^ r * vZ := by
      rw [h3y', h2a]; dsimp [vZ]; ring
    have hvZ_pos : 0 < vZ := by
      have hpos : (0 : ℤ) < 3 * (y' : ℤ) + 1 := by positivity
      have h2r_pos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
      nlinarith
    have hvZ_odd : vZ % 2 = 1 := by
      have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (a - r) := by
        exact_mod_cast dvd_pow_self 2 (by omega : a - r ≠ 0)
      obtain ⟨t, ht⟩ := h2dvd
      have : vZ = 2 * (t * (u : ℤ)) + σ * (3 : ℤ) ^ (T₀ + 1) := by dsimp [vZ]; rw [ht]; ring
      rw [this]; omega
    set v : ℕ := vZ.toNat
    have hv_cast : (v : ℤ) = vZ := Int.toNat_of_nonneg hvZ_pos.le
    have hv_odd : v % 2 = 1 := by omega
    have hfac_v : 2 ^ r * v = 2 ^ syrExp y' * syrStep y' := by
      have hZ : ((2 ^ r * v : ℕ) : ℤ) = ((3 * y' + 1 : ℕ) : ℤ) := by
        push_cast; rw [hv_cast, ← h3y'_fac]
      exact (by exact_mod_cast hZ : 2 ^ r * v = 3 * y' + 1).trans hfac'.symm
    have h2odd : ∀ k w₁ w₂ : ℕ, w₁ % 2 = 1 → w₂ % 2 = 1 → 2 ^ k * w₁ = w₂ → k = 0 := by
      intro k w₁ w₂ _ hw₂ h
      cases k with
      | zero => rfl
      | succ k => rw [pow_succ', mul_assoc] at h; omega
    have hexp_eq : syrExp y' = r := by
      rcases le_total r (syrExp y') with hle | hle
      · have hdiv : 2 ^ r * v = 2 ^ r * (2 ^ (syrExp y' - r) * syrStep y') := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, hfac_v]
        have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) r) hdiv
        have hk0 := h2odd (syrExp y' - r) (syrStep y') v hodd' hv_odd hcancel.symm
        omega
      · have hdiv : 2 ^ syrExp y' * (2 ^ (r - syrExp y') * v) = 2 ^ syrExp y' * syrStep y' := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, hfac_v]
        have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (syrExp y')) hdiv
        have hk0 := h2odd (r - syrExp y') v (syrStep y') hv_odd hodd' hcancel
        omega
    exact ⟨hexp_eq, by omega⟩
  · -- Case 2: `b = S_T(x)`, i.e. `r = a`. Then `2^{a+1} ∣ 3 * y' + 1`, so `a < syrExp y'`.
    intro heq_b
    have hra : r = a := by omega
    rw [hra] at h3y'
    have hu_oddZ : (u : ℤ) % 2 = 1 := by exact_mod_cast hodd
    have heven : (2 : ℤ) ∣ (u : ℤ) + σ * (3 : ℤ) ^ (T₀ + 1) := by
      refine Int.dvd_iff_emod_eq_zero.mpr ?_; omega
    obtain ⟨w, hw⟩ := heven
    have hdvdZ : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ ((3 * y' + 1 : ℕ) : ℤ) := by
      refine ⟨w, ?_⟩
      push_cast
      rw [pow_succ, show (2 : ℤ) ^ a * 2 * w = (2 : ℤ) ^ a * (2 * w) by ring, ← hw]
      linarith [h3y']
    have hdvdN : 2 ^ (a + 1) ∣ 3 * y' + 1 := Int.ofNat_dvd.mp hdvdZ
    by_contra hnot
    have hle : syrExp y' ≤ a := by omega
    have hdvd_next : 2 ^ (syrExp y' + 1) ∣ 3 * y' + 1 :=
      (Nat.pow_dvd_pow 2 (Nat.succ_le_succ hle)).trans hdvdN
    exact (syrExp_exact y').2 hdvd_next

/-- **Theorem 28 (`theorem_sharp_2adic_causal_lightcone_deterministic_flip`):**
    100% Deterministic First-Impact Flip Theorem directly on frozen `Collatz.Theory.syrIter`
    (`Wave 262D` Theorem 2A(2)):
    for EVERY `x x' b T : ℕ`, `σ ∈ {1, -1}` with `(x' : ℤ) - (x : ℤ) = σ * 2^b`, and `T ≥ 1`,
    if `(syrPath (T - 1) x).sum < b ≤ (syrPath T x).sum`, then
    `syrExp (syrIter (T - 1) x') ≠ syrExp (syrIter (T - 1) x)`. -/
theorem theorem_sharp_2adic_causal_lightcone_deterministic_flip
    (x x' b T : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hT : 1 ≤ T)
    (hdiff : (x' : ℤ) - (x : ℤ) = σ * (2 : ℤ) ^ b)
    (hbefore : (syrPath (T - 1) x).sum < b)
    (himpact : b ≤ (syrPath T x).sum) :
    syrExp (syrIter (T - 1) x') ≠ syrExp (syrIter (T - 1) x) := by
  have hdir := theorem_sharp_2adic_causal_lightcone_exact_impact_direction
    x x' b T σ hσ hT hdiff hbefore himpact
  rcases lt_or_eq_of_le himpact with hlt | heq
  · exact (hdir.1 hlt).2.ne
  · exact (hdir.2 heq).ne'

/-- **Theorem 29 (`theorem_syrIter_mod3_parity_law`):**
    Exact `3`-adic parity law directly on frozen `Collatz.Theory.syrIter` (`Wave 262D` Theorem 2B(1)):
    for EVERY `x : ℕ` and EVERY `k ≥ 1`,
    1. `3 ∣ (syrIter k x + 1) ↔ syrExp (syrIter (k - 1) x) % 2 = 1`, AND
    2. `3 ∣ (syrIter k x - 1) ↔ syrExp (syrIter (k - 1) x) % 2 = 0`. -/
theorem theorem_syrIter_mod3_parity_law (x k : ℕ) (hk : 1 ≤ k) :
    (3 ∣ syrIter k x + 1 ↔ syrExp (syrIter (k - 1) x) % 2 = 1) ∧
    (3 ∣ syrIter k x - 1 ↔ syrExp (syrIter (k - 1) x) % 2 = 0) := by
  set y : ℕ := syrIter (k - 1) x
  have hstep : syrIter k x = syrStep y := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk_eq, theorem_syrIter_add (k - 1) 1 x]
    rfl
  rw [hstep]
  have hfac := syrStep_factor y
  have hodd := syrStep_odd y
  have hpos : 1 ≤ syrStep y := by omega
  have h2pow_mod3 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
  have hmod := congrArg (· % 3) hfac
  rw [Nat.mul_mod, h2pow_mod3 (syrExp y)] at hmod
  have hrhs : (3 * y + 1) % 3 = 1 := by omega
  rw [hrhs] at hmod
  by_cases he : syrExp y % 2 = 0
  · simp only [he, ↓reduceIte, one_mul, Nat.mod_mod] at hmod
    constructor
    · constructor
      · intro hd; omega
      · intro h1; omega
    · constructor
      · intro _; exact he
      · intro _; omega
  · simp only [he, ↓reduceIte] at hmod
    have hmod_step : syrStep y % 3 = 2 := by omega
    constructor
    · constructor
      · intro _; omega
      · intro _; omega
    · constructor
      · intro hd; omega
      · intro h0; omega

end Pillar3MonotoneCarryAndLightCone

end Collatz.Wave263.UniformHolderScalarBridgeAndLightConeRigidity

/-! ============================================================================================
## AXIOM AUDIT (`#print axioms` ON EVERY TOP-LEVEL PUBLIC THEOREM)
============================================================================================ -/

section AxiomAudit
open Collatz.Wave263.UniformHolderScalarBridgeAndLightConeRigidity

#print axioms theorem_sol_2adic_injectivity
#print axioms theorem_sol_2adic_difference_isometry
#print axioms theorem_sol_F2_le_one
#print axioms theorem_sol_Z_moment_uniform_bound
#print axioms theorem_sol_Z_moment_unit_half
#print axioms theorem_sol_uniform_holder_continuity
#print axioms theorem_sol_sup_to_haar_scalar_bridge
#print axioms theorem_sol_sup_to_haar_unit_half
#print axioms theorem_sol_perron_frobenius_T2_invariance
#print axioms theorem_sol_3adic_shift_Kk_mod3
#print axioms theorem_sol_2adic_suffix_dvd_iff
#print axioms theorem_sol_2adic_suffix_annihilation_rg
#print axioms theorem_sol_blockOp_step_recurrence
#print axioms theorem_sol_L3_exact_flatness_witness
#print axioms theorem_exact_2adic_times3_projection_identity
#print axioms theorem_exact_2adic_projection_error_bound
#print axioms theorem_bitrun_same_run_island
#print axioms theorem_unconditional_pairwise_bitrun_repulsion
#print axioms theorem_unconditional_pairwise_bitrun_repulsion_log2
#print axioms theorem_bitrun_exact_zero_eps_abc_radical
#print axioms theorem_2adic_Kstep_martingale_orthogonality
#print axioms theorem_2adic_Kstep_martingale_L2_identity
#print axioms theorem_monotone_carry_Q_min_exact
#print axioms theorem_monotone_carry_Q_max_exact
#print axioms theorem_sharp_2adic_causal_lightcone_invariance_and_wedge
#print axioms theorem_sharp_2adic_lightcone_xor_wedge
#print axioms theorem_sharp_2adic_causal_lightcone_exact_impact_direction
#print axioms theorem_sharp_2adic_causal_lightcone_deterministic_flip
#print axioms theorem_syrIter_mod3_parity_law

end AxiomAudit
