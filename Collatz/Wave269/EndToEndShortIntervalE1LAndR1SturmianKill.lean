import Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap
import Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound
import Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
import Collatz.Theory.RhinWuTwoLogAndHermitePade
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Wave 269 — End-to-End Zero-Black-Box Short-Interval `E_1(L)` Terras Mixing Law,
# Unconditional All-`K` `r = 1` Near-Sturmian & `δ`-Affine-Sturmian Cycle Exclusions,
# and Zero-Gap 68-Bin Log-Free Rational QSD Barrier on `Ω_1`

This standalone module (`Collatz.Wave269`) formalizes 11 top-level public theorems across
three crown-jewel pillars, 100% unconditionally (zero `sorry`, zero `admit`, zero
`native_decide`, zero custom axioms; standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound` only):

1. **Pillar 1 — First-Ever End-to-End Zero-Black-Box Short-Interval Post-Horizon Terras Mixing
   Law on `E_1(L)`:**
   - `theorem_bezout_smoothing_explicit_l1` (Bridge Lemma 3.1: explicit Bézout smoothing + Fejér
     edge domination + `ℓ¹` ramp bound)
   - `theorem_zero_collision_odd_haar_amgm_product` (Bridge Lemma 3.2: odd-Haar AM-GM product
     orthogonality with the `n_1 ≥ 2` / `t_0 = ⌊v_2(t)/2⌋` correction)
   - `theorem_negbin_linear_chernoff_tail` (Bridge Lemma 3.3: explicit finite negative-binomial /
     geometric linear-weighted Chernoff tail matching `C_RN_glob = 1148`)
   - `theorem_unconditional_short_interval_E1L_mixing`: for ALL `M ≥ 100`, `8 ≤ H ≤ M`, `R ≥ 1`,
     `(1 / H) ∑_{L ∈ [M, M + H)} TV_R_E1L R L ≤ 5000 * 2^R * (Real.log H)^2 * H^(-1/37)`.

2. **Pillar 2 — Unconditional All-`K` Exclusion of `r = 1` Near-Sturmian `3x + 1` Cycles and
   Zero-Baker `δ`-Affine-Sturmian Exclusion:**
   - `no_r1_sturmian_cycle_noncoprime` (`gcd(K, S) > 1` kill for `r = 1` near-Sturmian words)
   - `r1_bezout_valuation_bound` (Dual Bézout valuation-divisibility forcing `2^{S_u}, 2^{S_v}` bounds)
   - `no_nontrivial_r1_sturmian_collatz_cycle` (ALL `K ≥ 1` exclusion of nontrivial `r = 1`
     near-Sturmian `3x + 1` cycles via the formalized Rhin–Wu bound `two_log_power_bound_fortysix_fifths`)
   - `delta_affine_sturmian_gcd_dvd`: `Nat.gcd (Int.natAbs (2^S - q^K)) (Q_carry q K w) ∣ (2^δ - 1)`
     for all odd `q ≥ 3` and all `δ ≥ 1`
   - `no_nontrivial_delta2_or_delta3_affine_sturmian_collatz_cycle` (zero-Baker exclusion of
     nontrivial `δ = 2` and `δ = 3` affine-Sturmian `3x + 1` cycles).

3. **Pillar 3 — Zero-Gap 68-Bin Log-Free Rational QSD Barrier on `Ω_1`:**
   - `theorem_qsd68_superharmonic_all_x`: `(P_{3,+1}^{[1,∞)} hCert68)(x) ≤ rhoQSD * hCert68 x`
     for ALL `x ≥ 1`, with exact small-denominator rational 68-bin table (`A = 21/50`,
     `max_den ≤ 19999`, zero logarithms) and `rhoQSD < 946505 / 1000000`
   - `theorem_qsd68_survival_bound_and_no_discrete_qsd`: explicit log-free survival bound
     `≤ (5 / 4) * x^(7/16) * rhoQSD^n` and nonexistence of any nontrivial nonnegative discrete
     QSD / eigenfunction with eigenvalue `λ > rhoQSD` on `[1, ∞)`.

Scope note: these results establish unconditional short-interval mixing on `E_1(L)`,
exclusion of specific structured cycle families (`r = 1` near-Sturmian and `δ ∈ {2, 3}`
affine-Sturmian), and spectral exclusion of discrete QSDs above `ρ_Cram(3)` on `Ω_1`;
they do NOT solve the full Collatz conjecture.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave269

section Pillar1ShortIntervalE1L

open scoped BigOperators
open Classical
open MeasureTheory Filter Topology
open Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap
open Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound
open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN

/-! ============================================================================================
## PILLAR 1 — END-TO-END ZERO-BLACK-BOX UNCONDITIONAL SHORT-INTERVAL `E_1(L)` TERRAS MIXING LAW
============================================================================================ -/

/-- Additive circle character `e(x) = exp(2 π i x)`. -/
noncomputable def eTorus (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma eTorus_norm (x : ℝ) : ‖eTorus x‖ = 1 := by
  unfold eTorus
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma eTorus_add (x y : ℝ) : eTorus (x + y) = eTorus x * eTorus y := by
  unfold eTorus
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eTorus_zero : eTorus 0 = 1 := by
  unfold eTorus; simp

private lemma eTorus_int (k : ℤ) : eTorus (k : ℝ) = 1 := by
  unfold eTorus
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eTorus_add_int (x : ℝ) (k : ℤ) : eTorus (x + (k : ℝ)) = eTorus x := by
  rw [eTorus_add, eTorus_int, mul_one]

private lemma eTorus_neg (x : ℝ) : eTorus (-x) = (eTorus x)⁻¹ := by
  unfold eTorus
  rw [← Complex.exp_neg]; congr 1; push_cast; ring

private lemma fourier_apply_eq_eTorus (n : ℤ) (x : ℝ) :
    (fourier (T := (1 : ℝ)) n (x : AddCircle (1 : ℝ)) : ℂ) = eTorus ((n : ℝ) * x) := by
  rw [fourier_coe_apply]
  unfold eTorus
  congr 1; push_cast; ring

private lemma hasDerivAt_eTorus (c x : ℝ) :
    HasDerivAt (fun t : ℝ => eTorus (c * t))
      ((2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * eTorus (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((c * t : ℝ) : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 := h1.const_mul (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))
    convert h2 using 1
    · ext t; push_cast; ring
    · ring
  have hexp := hlin.cexp
  have hmul : (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * eTorus (c * x) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c * x : ℝ) : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) := by
    unfold eTorus; ring
  rw [hmul]; exact hexp

private lemma integral_eTorus (c a b : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, eTorus (c * x) =
      (eTorus (c * b) - eTorus (c * a)) / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) := by
  have hden : (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hc'
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => eTorus (c * t) / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)))
        (eTorus (c * x)) x := by
    intro x _
    have h := (hasDerivAt_eTorus c x).div_const (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))
    convert h using 1
    exact (mul_div_cancel_left₀ _ hden).symm
  have hcont : Continuous (fun t : ℝ => eTorus (c * t)) := by
    unfold eTorus
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma integral_affine_mul_eTorus (A B : ℂ) (c a b : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, (A + B * (x : ℂ)) * eTorus (c * x) =
      ((A + B * (b : ℂ)) * eTorus (c * b) - (A + B * (a : ℂ)) * eTorus (c * a)) /
        (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) -
      (B / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))) * ∫ x in a..b, eTorus (c * x) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hden : (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero) hc_ne
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (A + B * (t : ℂ)) * eTorus (c * t) /
          (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)))
        ((A + B * (x : ℂ)) * eTorus (c * x) +
          (B / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))) * eTorus (c * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => A + B * (t : ℂ)) B x := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa [mul_one] using (h1.const_mul B).const_add A
    have hprod := hlin.mul (hasDerivAt_eTorus c x)
    have hdiv := hprod.div_const (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))
    convert hdiv using 1
    field_simp [hpi_ne, hc_ne, Complex.I_ne_zero]; ring
  have hcont1 : Continuous (fun t : ℝ => (A + B * (t : ℂ)) * eTorus (c * t)) := by
    unfold eTorus; fun_prop
  have hcont2 : Continuous (fun t : ℝ => eTorus (c * t)) := by
    unfold eTorus; fun_prop
  have hcont3 : Continuous (fun t : ℝ => B / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * eTorus (c * t)) :=
    continuous_const.mul hcont2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont3).intervalIntegrable a b)
  have hadd := intervalIntegral.integral_add
    (hcont1.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (hcont3.intervalIntegrable (μ := MeasureTheory.volume) a b)
  have hcmul := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume)
    (B / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)))
    (fun t : ℝ => eTorus (c * t)) (a := a) (b := b)
  rw [hadd, hcmul] at hint
  have hsub : ((A + B * (b : ℂ)) * eTorus (c * b)) / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) -
      ((A + B * (a : ℂ)) * eTorus (c * a)) / (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) =
      ((A + B * (b : ℂ)) * eTorus (c * b) - (A + B * (a : ℂ)) * eTorus (c * a)) /
        (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) := by ring
  rw [hsub] at hint
  exact eq_sub_of_add_eq hint

/-! ### Section 1: Bridge Lemma 3.1 (`theorem_bezout_smoothing_explicit_l1`) -/

/-- Exact Bézout lift `(s_R, ξ_R, a')` for modulus `2^R` and `3^K`. -/
def bezoutS (K R : ℕ) : ℕ := (-(((3 : ZMod (2 ^ R)) ^ K)⁻¹)).val
def bezoutXi (K R : ℕ) : ℕ := (1 + bezoutS K R * 3 ^ K) / 2 ^ R
def bezoutAPrime (K R a : ℕ) : ℕ := ((a : ZMod (2 ^ R)) * ((bezoutS K R : ZMod (2 ^ R))⁻¹)).val

private lemma bezout_ring_props (K R a : ℕ) (hR : 1 ≤ R) (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R) :
    Odd (bezoutS K R) ∧
    1 ≤ bezoutAPrime K R a ∧ bezoutAPrime K R a < 2 ^ R ∧
    2 ^ R * bezoutXi K R = 1 + bezoutS K R * 3 ^ K ∧
    (∀ y₀ : ℕ, eTorus ((a : ℝ) * (y₀ : ℝ) / (2 ^ R : ℝ)) =
      eTorus (((bezoutAPrime K R a * bezoutXi K R : ℕ) : ℝ) * (y₀ : ℝ) / (3 ^ K : ℝ)) *
      eTorus (-((bezoutAPrime K R a : ℝ) / (2 ^ R : ℝ)) * ((y₀ : ℝ) / (3 ^ K : ℝ)))) ∧
    (∀ t : ℤ, ¬ ((2 ^ R : ℤ) ∣ (bezoutAPrime K R a : ℤ) + (2 ^ R : ℤ) * t) ∧
      ∀ v ≤ R, (2 ^ v : ℤ) ∣ (bezoutAPrime K R a : ℤ) + (2 ^ R : ℤ) * t ↔
        (2 ^ v : ℤ) ∣ (bezoutAPrime K R a : ℤ)) := by
  have h2R_pos : 0 < 2 ^ R := by positivity
  have : NeZero (2 ^ R) := ⟨h2R_pos.ne'⟩
  have hcop3K : Nat.Coprime (3 ^ K) (2 ^ R) :=
    ((by decide : Nat.Coprime 3 2).pow_left K).pow_right R
  have h3K_inv : (3 : ZMod (2 ^ R)) ^ K * ((3 : ZMod (2 ^ R)) ^ K)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one (3 ^ K) hcop3K
    simpa using this
  set s := bezoutS K R
  have hs_cast : (s : ZMod (2 ^ R)) = -(((3 : ZMod (2 ^ R)) ^ K)⁻¹) := by
    dsimp [s, bezoutS]; exact ZMod.natCast_zmod_val _
  have hs_mul_3K : (s : ZMod (2 ^ R)) * (3 : ZMod (2 ^ R)) ^ K = -1 := by
    rw [hs_cast, neg_mul, mul_comm, h3K_inv]
  have hs_dvd : 2 ^ R ∣ 1 + s * 3 ^ K := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast; rw [hs_mul_3K]; ring
  have hxi_eq : 2 ^ R * bezoutXi K R = 1 + s * 3 ^ K :=
    Nat.mul_div_cancel' hs_dvd
  have hs_odd : Odd s := by
    have hmod2 : (1 + s * 3 ^ K) % 2 = 0 := by
      have h2 : 2 ∣ 2 ^ R := dvd_pow_self 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (dvd_trans h2 hs_dvd)
    have h3odd : Odd (3 ^ K) := Odd.pow ⟨1, by norm_num⟩
    rcases h3odd with ⟨t, ht⟩
    rw [ht] at hmod2
    rcases Nat.even_or_odd s with ⟨u, hu⟩ | ho
    · rw [hu] at hmod2
      have : (1 + (u + u) * (2 * t + 1)) % 2 = 1 := by
        rw [show 1 + (u + u) * (2 * t + 1) = 2 * (u * (2 * t + 1)) + 1 by ring]; omega
      omega
    · exact ho
  have hs_cop : Nat.Coprime s (2 ^ R) :=
    (Nat.coprime_two_right.mpr hs_odd).pow_right R
  have hs_inv : (s : ZMod (2 ^ R)) * (s : ZMod (2 ^ R))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one s hs_cop
  set a' := bezoutAPrime K R a
  have ha'_lt : a' < 2 ^ R := ZMod.val_lt _
  have ha'_cast : (a' : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) * (s : ZMod (2 ^ R))⁻¹ := by
    dsimp [a', bezoutAPrime]; exact ZMod.natCast_zmod_val _
  have ha'_s : (a' : ZMod (2 ^ R)) * (s : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) := by
    rw [ha'_cast, mul_assoc, mul_comm _ (s : ZMod (2 ^ R)), hs_inv, mul_one]
  have ha'_pos : 1 ≤ a' := by
    by_contra h0
    have hzero : a' = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at ha'_s
    have ha_zero : (a : ZMod (2 ^ R)) = 0 := ha'_s.symm
    have hd : 2 ^ R ∣ a := (ZMod.natCast_eq_zero_iff a (2 ^ R)).mp ha_zero
    have hle : 2 ^ R ≤ a := Nat.le_of_dvd (by omega) hd
    omega
  refine ⟨hs_odd, ha'_pos, ha'_lt, hxi_eq, ?_, ?_⟩
  · intro y₀
    rw [← eTorus_add]
    have hcong : ((a' * s : ℕ) : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) := by
      push_cast; exact ha'_s
    have hmod_eq : (a' * s) % 2 ^ R = a % 2 ^ R :=
      (ZMod.natCast_eq_natCast_iff' (a' * s) a (2 ^ R)).mp hcong
    rw [Nat.mod_eq_of_lt ha2] at hmod_eq
    set q := (a' * s) / 2 ^ R
    have hdiv : a' * s = 2 ^ R * q + a := by
      have h := Nat.div_add_mod (a' * s) (2 ^ R)
      dsimp [q]; rw [hmod_eq] at h; exact h.symm
    have harg : (((a' * bezoutXi K R : ℕ) : ℝ) * (y₀ : ℝ) / (3 ^ K : ℝ)) +
        (-((a' : ℝ) / (2 ^ R : ℝ)) * ((y₀ : ℝ) / (3 ^ K : ℝ))) =
        (a : ℝ) * (y₀ : ℝ) / (2 ^ R : ℝ) + ((q * y₀ : ℤ) : ℝ) := by
      have h2R : (2 ^ R : ℝ) ≠ 0 := by positivity
      have h3K : (3 ^ K : ℝ) ≠ 0 := by positivity
      have hxiR : (2 ^ R : ℝ) * (bezoutXi K R : ℝ) = 1 + (s : ℝ) * (3 ^ K : ℝ) := by
        exact_mod_cast hxi_eq
      have hdivR : (a' : ℝ) * (s : ℝ) = (2 ^ R : ℝ) * (q : ℝ) + (a : ℝ) := by
        exact_mod_cast hdiv
      push_cast
      field_simp [h2R, h3K]
      linear_combination (a' : ℝ) * (y₀ : ℝ) * hxiR + (3 ^ K : ℝ) * (y₀ : ℝ) * hdivR
    rw [harg, eTorus_add_int]
  · intro t
    constructor
    · intro ⟨k, hk⟩
      have ha'_z : (a' : ℤ) = (2 ^ R : ℤ) * (k - t) := by linarith
      have hd : (2 ^ R : ℤ) ∣ (a' : ℤ) := ⟨k - t, ha'_z⟩
      have hd_nat : 2 ^ R ∣ a' := by exact_mod_cast hd
      have hle : 2 ^ R ≤ a' := Nat.le_of_dvd (by omega) hd_nat
      omega
    · intro v hv
      have h2v_dvd : (2 ^ v : ℤ) ∣ (2 ^ R : ℤ) := by
        have : 2 ^ v ∣ 2 ^ R := Nat.pow_dvd_pow 2 hv
        exact_mod_cast this
      have hmul : (2 ^ v : ℤ) ∣ (2 ^ R : ℤ) * t := dvd_mul_of_dvd_left h2v_dvd t
      constructor
      · intro h
        have : (a' : ℤ) = ((a' : ℤ) + (2 ^ R : ℤ) * t) - (2 ^ R : ℤ) * t := by ring
        rw [this]; exact dvd_sub h hmul
      · intro h; exact dvd_add h hmul

/-- Fejér tent on `[0, 1]`: `χ_η(x) = max(0, 1 - min(x, 1 - x) / (2 η))`. -/
noncomputable def fejerTentReal (η x : ℝ) : ℝ :=
  max 0 (1 - min x (1 - x) / (2 * η))

noncomputable def fejerTentC (η : ℝ) (_hη : 0 < η) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco 1 0 (fun x => (fejerTentReal η x : ℂ)), by
    apply AddCircle.liftIco_zero_continuous
    · unfold fejerTentReal; simp
    · exact (Complex.continuous_ofReal.comp (by unfold fejerTentReal; fun_prop)).continuousOn⟩

private lemma fejerTent_fourierCoeff_zero (η : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    fourierCoeff (fejerTentC η hη0) 0 = ((2 * η : ℝ) : ℂ) := by
  change fourierCoeff (AddCircle.liftIco 1 0 (fun x => (fejerTentReal η x : ℂ))) 0 = _
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, zero_add, div_one, one_smul]
  have hcont : ContinuousOn (fun x : ℝ => (fejerTentReal η x : ℂ)) (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.comp (by unfold fejerTentReal; fun_prop)).continuousOn
  have hint01 : IntervalIntegrable (fun x => (fejerTentReal η x : ℂ)) volume 0 (2 * η) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
  have hint12 : IntervalIntegrable (fun x => (fejerTentReal η x : ℂ)) volume (2 * η) (1 - 2 * η) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
  have hint23 : IntervalIntegrable (fun x => (fejerTentReal η x : ℂ)) volume (1 - 2 * η) 1 :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint01.trans hint12) hint23
  rw [← hsplit2, ← hsplit1]
  have hI1 : ∫ x in (0 : ℝ)..(2 * η), (fejerTentReal η x : ℂ) = (η : ℂ) := by
    have hcongr : Set.EqOn (fun x => (fejerTentReal η x : ℂ))
        (fun x => ((1 - x / (2 * η) : ℝ) : ℂ)) (Set.uIcc 0 (2 * η)) := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only; unfold fejerTentReal
      have hmin : min x (1 - x) = x := min_eq_left (by linarith [hx.2])
      have hge : 0 ≤ 1 - x / (2 * η) := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hx.2
      rw [hmin, max_eq_right hge]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal]
    have hreal : ∫ x in (0 : ℝ)..(2 * η), (1 - x / (2 * η)) = η := by
      have hder : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * η),
          HasDerivAt (fun t : ℝ => t - t ^ 2 / (4 * η)) (1 - x / (2 * η)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / (4 * η)) (2 * x / (4 * η)) x := by
          simpa using (hasDerivAt_pow 2 x).div_const (4 * η)
        convert h1.sub h2 using 1; field_simp [hη0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      field_simp [hη0.ne']; ring
    rw [hreal]
  have hI2 : ∫ x in (2 * η)..(1 - 2 * η), (fejerTentReal η x : ℂ) = 0 := by
    have hcongr : Set.EqOn (fun x => (fejerTentReal η x : ℂ)) (fun _ => (0 : ℂ))
        (Set.uIcc (2 * η) (1 - 2 * η)) := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only; unfold fejerTentReal
      have hmin : 2 * η ≤ min x (1 - x) := le_min hx.1 (by linarith [hx.2])
      have hle : 1 - min x (1 - x) / (2 * η) ≤ 0 := by
        rw [sub_nonpos, one_le_div (by linarith)]; exact hmin
      rw [max_eq_left hle]; simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hI3 : ∫ x in (1 - 2 * η)..1, (fejerTentReal η x : ℂ) = (η : ℂ) := by
    have hcongr : Set.EqOn (fun x => (fejerTentReal η x : ℂ))
        (fun x => ((1 - (1 - x) / (2 * η) : ℝ) : ℂ)) (Set.uIcc (1 - 2 * η) 1) := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only; unfold fejerTentReal
      have hmin : min x (1 - x) = 1 - x := min_eq_right (by linarith [hx.1])
      have hge : 0 ≤ 1 - (1 - x) / (2 * η) := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith [hx.1]
      rw [hmin, max_eq_right hge]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal]
    have hreal : ∫ x in (1 - 2 * η)..1, (1 - (1 - x) / (2 * η)) = η := by
      have hder : ∀ x ∈ Set.uIcc (1 - 2 * η) 1,
          HasDerivAt (fun t : ℝ => t + (1 - t) ^ 2 / (4 * η)) (1 - (1 - x) / (2 * η)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        have hsq : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - x) * (-1)) x := by
          convert h1mt.pow 2 using 1; ring
        have h2 := hsq.div_const (4 * η)
        convert h1.add h2 using 1; field_simp [hη0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      field_simp [hη0.ne']; ring
    rw [hreal]
  rw [hI1, hI2, hI3]; push_cast; ring

private lemma fejerTent_fourierCoeff_ne_zero (η : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff (fejerTentC η hη0) n =
      (((Real.sin (2 * Real.pi * (n : ℝ) * η)) ^ 2 /
        (2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * η) : ℝ) : ℂ) := by
  change fourierCoeff (AddCircle.liftIco 1 0 (fun x => (fejerTentReal η x : ℂ))) n = _
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [sub_zero, zero_add, div_one, one_smul, smul_eq_mul]
  have hrew : ∫ x in (0 : ℝ)..1,
      (fourier (T := (0 + 1 - 0 : ℝ)) (-n) (x : AddCircle (0 + 1 - 0 : ℝ)) : ℂ) * (fejerTentReal η x : ℂ) =
      ∫ x in (0 : ℝ)..1, (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply]; unfold eTorus; simp only [sub_zero, zero_add]; push_cast; ring
  trans (∫ x in (0 : ℝ)..1, (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x))
  · exact hrew
  have hcont : ContinuousOn (fun x : ℝ => (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x)) (Set.Icc 0 1) := by
    have h1 : Continuous (fun x : ℝ => (fejerTentReal η x : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold fejerTentReal; fun_prop)
    have h2 : Continuous (fun x : ℝ => eTorus ((-(n : ℝ)) * x)) := by unfold eTorus; fun_prop
    exact (h1.mul h2).continuousOn
  have hint01 : IntervalIntegrable (fun x : ℝ => (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x))
      MeasureTheory.volume 0 (2 * η) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
  have hint12 : IntervalIntegrable (fun x : ℝ => (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x))
      MeasureTheory.volume (2 * η) (1 - 2 * η) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
  have hint23 : IntervalIntegrable (fun x : ℝ => (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x))
      MeasureTheory.volume (1 - 2 * η) 1 :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint01.trans hint12) hint23
  rw [← hsplit2, ← hsplit1]
  have hcne : (-(n : ℝ)) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
  have hI1 : ∫ x in (0 : ℝ)..(2 * η), (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x) =
      ∫ x in (0 : ℝ)..(2 * η), ((1 : ℂ) + (-(1 / (2 * (η : ℂ)))) * (x : ℂ)) * eTorus ((-(n : ℝ)) * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    unfold fejerTentReal
    have hmin : min x (1 - x) = x := min_eq_left (by linarith [hx.2])
    have hge : 0 ≤ 1 - x / (2 * η) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hx.2
    rw [hmin, max_eq_right hge]; push_cast; ring
  have hI2 : ∫ x in (2 * η)..(1 - 2 * η), (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x) = 0 := by
    have hcongr : Set.EqOn (fun x => (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x))
        (fun _ => (0 : ℂ)) (Set.uIcc (2 * η) (1 - 2 * η)) := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only; unfold fejerTentReal
      have hmin : 2 * η ≤ min x (1 - x) := le_min hx.1 (by linarith [hx.2])
      have hle : 1 - min x (1 - x) / (2 * η) ≤ 0 := by rw [sub_nonpos, one_le_div (by linarith)]; exact hmin
      rw [max_eq_left hle]; simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hI3 : ∫ x in (1 - 2 * η)..1, (fejerTentReal η x : ℂ) * eTorus ((-(n : ℝ)) * x) =
      ∫ x in (1 - 2 * η)..1, (((1 - 1 / (2 * (η : ℂ))) : ℂ) + (1 / (2 * (η : ℂ))) * (x : ℂ)) *
        eTorus ((-(n : ℝ)) * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    unfold fejerTentReal
    have hmin : min x (1 - x) = 1 - x := min_eq_right (by linarith [hx.1])
    have hge : 0 ≤ 1 - (1 - x) / (2 * η) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith [hx.1]
    rw [hmin, max_eq_right hge]; push_cast; ring
  rw [hI1, hI2, hI3, add_zero, integral_affine_mul_eTorus _ _ _ _ _ hcne,
    integral_affine_mul_eTorus _ _ _ _ _ hcne,
    integral_eTorus _ _ _ hcne, integral_eTorus _ _ _ hcne]
  have he0 : eTorus (-(n : ℝ) * 0) = 1 := by rw [mul_zero, eTorus_zero]
  have he1 : eTorus (-(n : ℝ) * 1) = 1 := by
    rw [mul_one]; simpa using eTorus_int (-n)
  have he_sym : eTorus (-(n : ℝ) * (1 - 2 * η)) = eTorus ((n : ℝ) * (2 * η)) := by
    have : -(n : ℝ) * (1 - 2 * η) = (n : ℝ) * (2 * η) + ((-n : ℤ) : ℝ) := by push_cast; ring
    rw [this, eTorus_add_int]
  have he_neg : eTorus (-(n : ℝ) * (2 * η)) = eTorus (-((n : ℝ) * (2 * η))) := by ring_nf
  have hcos_eq : eTorus ((n : ℝ) * (2 * η)) + eTorus (-((n : ℝ) * (2 * η))) =
      2 * (Real.cos (4 * Real.pi * (n : ℝ) * η) : ℂ) := by
    unfold eTorus
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * (2 * η) : ℝ) : ℂ) =
        ((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-((n : ℝ) * (2 * η)) : ℝ) : ℂ) =
        -(((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    have hinv : (Complex.cos ((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) +
        Complex.sin ((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I)⁻¹ =
        Complex.cos ((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) -
        Complex.sin ((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination Complex.cos_sq_add_sin_sq ((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) -
        Complex.sin ((4 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) ^ 2 * Complex.I_sq
    rw [hinv, ← Complex.ofReal_cos]; ring
  have hsin_sq : 1 - Real.cos (4 * Real.pi * (n : ℝ) * η) =
      2 * (Real.sin (2 * Real.pi * (n : ℝ) * η)) ^ 2 := by
    have h := Real.cos_two_mul (2 * Real.pi * (n : ℝ) * η)
    have h2 : 2 * (2 * Real.pi * (n : ℝ) * η) = 4 * Real.pi * (n : ℝ) * η := by ring
    rw [h2] at h
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * (n : ℝ) * η)
    linarith
  rw [he0, he1, he_sym, he_neg]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0.ne'
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsin_c : (2 : ℂ) - (eTorus ((n : ℝ) * (2 * η)) + eTorus (-((n : ℝ) * (2 * η)))) =
      4 * ((Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) ^ 2) := by
    rw [hcos_eq]
    have hsc : (1 : ℂ) - (Real.cos (4 * Real.pi * (n : ℝ) * η) : ℂ) =
        2 * ((Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) ^ 2) := by
      exact_mod_cast hsin_sq
    linear_combination 2 * hsc
  simp only [Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]
  generalize (Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) = sVal at hsin_c ⊢
  generalize eTorus ((n : ℝ) * (2 * η)) = eP at hsin_c ⊢
  generalize eTorus (-((n : ℝ) * (2 * η))) = eM at hsin_c ⊢
  field_simp [hpi_ne, hn_ne, hη_ne, Complex.I_ne_zero]
  linear_combination -hsin_c - 4 * sVal ^ 2 * hI2

/-! ### Linear Ramp `f̃_η` on `[0, 1]` and Exact Fourier Coefficients -/

noncomputable def linearRampReal (θ₀ η x : ℝ) : ℂ :=
  let vL := eTorus (θ₀ * η)
  let vR := eTorus (θ₀ * (1 - η))
  let vM := (vL + vR) / 2
  let w := vL - vR
  if x ≤ η then vM + ((x : ℂ) / (2 * (η : ℂ))) * w
  else if x ≤ 1 - η then eTorus (θ₀ * x)
  else vR + (((x - (1 - η) : ℝ) : ℂ) / (2 * (η : ℂ))) * w

private lemma linearRampReal_continuousOn (θ₀ η : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    ContinuousOn (linearRampReal θ₀ η) (Set.Icc 0 1) := by
  set vL := eTorus (θ₀ * η)
  set vR := eTorus (θ₀ * (1 - η))
  set vM := (vL + vR) / 2
  set w := vL - vR
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0.ne'
  have hfull : Continuous (fun x : ℝ => if x ≤ η then vM + ((x : ℂ) / (2 * (η : ℂ))) * w
      else if x ≤ 1 - η then eTorus (θ₀ * x)
      else vR + (((x - (1 - η) : ℝ) : ℂ) / (2 * (η : ℂ))) * w) := by
    apply Continuous.if_le (by fun_prop)
      (Continuous.if_le (by unfold eTorus; fun_prop) (by fun_prop) continuous_id continuous_const
        (fun x hx => by dsimp only [id_eq] at hx ⊢; rw [hx]; simp [vR]))
      continuous_id continuous_const
    intro x hx
    dsimp only [id_eq] at hx ⊢
    rw [hx]; simp only [show η ≤ 1 - η by linarith, ↓reduceIte]
    dsimp [vM, w]; field_simp [hη_ne]; ring
  exact hfull.continuousOn

noncomputable def linearRampC (θ₀ η : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco 1 0 (linearRampReal θ₀ η), by
    apply AddCircle.liftIco_zero_continuous
    · unfold linearRampReal
      have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0.ne'
      simp only [hη0.le, ↓reduceIte, show ¬ (1 ≤ η) by linarith, show ¬ (1 ≤ 1 - η) by linarith]
      push_cast; field_simp [hη_ne]; ring
    · exact linearRampReal_continuousOn θ₀ η hη0 hη4⟩

private lemma linearRampReal_norm_le_one (θ₀ η x : ℝ) (hη0 : 0 < η) (_hη4 : η ≤ 1 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖linearRampReal θ₀ η x‖ ≤ 1 := by
  unfold linearRampReal
  dsimp only
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0.ne'
  split_ifs with h1 h2
  · have ht0 : 0 ≤ 1 / 2 + x / (2 * η) := by positivity
    have ht1 : 0 ≤ 1 / 2 - x / (2 * η) := by
      have : x / (2 * η) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hrew : (eTorus (θ₀ * η) + eTorus (θ₀ * (1 - η))) / 2 +
        (x : ℂ) / (2 * (η : ℂ)) * (eTorus (θ₀ * η) - eTorus (θ₀ * (1 - η))) =
        (((1 / 2 + x / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * η) +
        (((1 / 2 - x / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * (1 - η)) := by
      push_cast; field_simp [hη_ne]; ring
    rw [hrew]
    calc ‖(((1 / 2 + x / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * η) +
          (((1 / 2 - x / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * (1 - η))‖
        ≤ ‖(((1 / 2 + x / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * η)‖ +
          ‖(((1 / 2 - x / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * (1 - η))‖ := norm_add_le _ _
      _ = (1 / 2 + x / (2 * η)) + (1 / 2 - x / (2 * η)) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1, eTorus_norm, eTorus_norm, mul_one, mul_one]
      _ = 1 := by ring
  · rw [eTorus_norm]
  · have ht0 : 0 ≤ (x - (1 - η)) / (2 * η) := by
      apply div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - (x - (1 - η)) / (2 * η) := by
      have : (x - (1 - η)) / (2 * η) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hrew : eTorus (θ₀ * (1 - η)) +
        ((x - (1 - η) : ℝ) : ℂ) / (2 * (η : ℂ)) * (eTorus (θ₀ * η) - eTorus (θ₀ * (1 - η))) =
        ((((x - (1 - η)) / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * η) +
        (((1 - (x - (1 - η)) / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * (1 - η)) := by
      push_cast; field_simp [hη_ne]; ring
    rw [hrew]
    calc ‖((((x - (1 - η)) / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * η) +
          (((1 - (x - (1 - η)) / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * (1 - η))‖
        ≤ ‖((((x - (1 - η)) / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * η)‖ +
          ‖(((1 - (x - (1 - η)) / (2 * η) : ℝ) : ℂ)) * eTorus (θ₀ * (1 - η))‖ := norm_add_le _ _
      _ = (x - (1 - η)) / (2 * η) + (1 - (x - (1 - η)) / (2 * η)) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1, eTorus_norm, eTorus_norm, mul_one, mul_one]
      _ = 1 := by ring

private lemma linearRamp_pointwise_dom (θ₀ η x : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖eTorus (θ₀ * x) - linearRampReal θ₀ η x‖ ≤ 4 * fejerTentReal η x := by
  by_cases h1 : x ≤ η
  · have hfejer : (1 / 2 : ℝ) ≤ fejerTentReal η x := by
      unfold fejerTentReal
      have hmin : min x (1 - x) = x := min_eq_left (by linarith)
      have hle : x / (2 * η) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      rw [hmin]; exact le_trans (by linarith) (le_max_right 0 _)
    have hnorm : ‖eTorus (θ₀ * x) - linearRampReal θ₀ η x‖ ≤ 2 := by
      calc ‖eTorus (θ₀ * x) - linearRampReal θ₀ η x‖
          ≤ ‖eTorus (θ₀ * x)‖ + ‖linearRampReal θ₀ η x‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (le_of_eq (eTorus_norm _)) (linearRampReal_norm_le_one θ₀ η x hη0 hη4 hx0 hx1)
        _ = 2 := by norm_num
    linarith
  · by_cases h2 : x ≤ 1 - η
    · have heq : linearRampReal θ₀ η x = eTorus (θ₀ * x) := by
        unfold linearRampReal; simp only [h1, h2, ↓reduceIte]
      rw [heq, sub_self, norm_zero]
      have : 0 ≤ fejerTentReal η x := le_max_left 0 _
      linarith
    · have hfejer : (1 / 2 : ℝ) ≤ fejerTentReal η x := by
        unfold fejerTentReal
        have hmin : min x (1 - x) = 1 - x := min_eq_right (by linarith)
        have hle : (1 - x) / (2 * η) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        rw [hmin]; exact le_trans (by linarith) (le_max_right 0 _)
      have hnorm : ‖eTorus (θ₀ * x) - linearRampReal θ₀ η x‖ ≤ 2 := by
        calc ‖eTorus (θ₀ * x) - linearRampReal θ₀ η x‖
            ≤ ‖eTorus (θ₀ * x)‖ + ‖linearRampReal θ₀ η x‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (le_of_eq (eTorus_norm _)) (linearRampReal_norm_le_one θ₀ η x hη0 hη4 hx0 hx1)
          _ = 2 := by norm_num
      linarith

private lemma linearRamp_fourierCoeff_zero_norm (θ₀ η : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    ‖fourierCoeff (linearRampC θ₀ η hη0 hη4) 0‖ ≤ 1 := by
  change ‖fourierCoeff (AddCircle.liftIco 1 0 (linearRampReal θ₀ η)) 0‖ ≤ 1
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, zero_add, div_one]
  calc ‖∫ x in (0 : ℝ)..1, linearRampReal θ₀ η x‖
      ≤ ∫ x in (0 : ℝ)..1, ‖linearRampReal θ₀ η x‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact ((linearRampReal_continuousOn θ₀ η hη0 hη4).norm).intervalIntegrable_of_Icc (by norm_num)
        · exact continuous_const.intervalIntegrable 0 1
        · intro x hx; exact linearRampReal_norm_le_one θ₀ η x hη0 hη4 hx.1 hx.2
    _ = 1 := by simp

private lemma linearRamp_fourierCoeff_ne_zero_bounds (θ₀ η : ℝ)
    (hθlo : -1 < θ₀) (hθhi : θ₀ < 0) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeff (linearRampC θ₀ η hη0 hη4) n‖ ≤
      min ((1 + 1 / Real.pi) / |(n : ℝ)|) (39 / (100 * η * (n : ℝ) ^ 2)) := by
  change ‖fourierCoeff (AddCircle.liftIco 1 0 (linearRampReal θ₀ η)) n‖ ≤ _
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [sub_zero, zero_add, div_one, one_smul, smul_eq_mul]
  have hrew : ∫ x in (0 : ℝ)..1,
      (fourier (T := (0 + 1 - 0 : ℝ)) (-n) (x : AddCircle (0 + 1 - 0 : ℝ)) : ℂ) * linearRampReal θ₀ η x =
      ∫ x in (0 : ℝ)..1, linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply]; unfold eTorus; simp only [sub_zero, zero_add]; push_cast; ring
  refine le_of_eq_of_le (congrArg norm hrew) ?_
  have hcont : ContinuousOn (fun x : ℝ => linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x)) (Set.Icc 0 1) :=
    (linearRampReal_continuousOn θ₀ η hη0 hη4).mul (by unfold eTorus; fun_prop : Continuous _).continuousOn
  have hint01 : IntervalIntegrable (fun x : ℝ => linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x))
      MeasureTheory.volume 0 η :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
  have hint12 : IntervalIntegrable (fun x : ℝ => linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x))
      MeasureTheory.volume η (1 - η) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
  have hint23 : IntervalIntegrable (fun x : ℝ => linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x))
      MeasureTheory.volume (1 - η) 1 :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint01.trans hint12) hint23
  rw [← hsplit2, ← hsplit1]
  set vL := eTorus (θ₀ * η)
  set vR := eTorus (θ₀ * (1 - η))
  set vM := (vL + vR) / 2
  set w := vL - vR
  have hcne : (-(n : ℝ)) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hI1 : ∫ x in (0 : ℝ)..η, linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x) =
      ∫ x in (0 : ℝ)..η, (vM + (w / (2 * (η : ℂ))) * (x : ℂ)) * eTorus ((-(n : ℝ)) * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hη0.le] at hx
    unfold linearRampReal; simp only [hx.2, ↓reduceIte]; ring
  have hI2 : ∫ x in η..(1 - η), linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x) =
      ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx => ?_
    unfold linearRampReal
    simp only [not_le.mpr hx.1, hx.2.le, ↓reduceIte]
    rw [← eTorus_add]; congr 1; ring
  have hI3 : ∫ x in (1 - η)..1, linearRampReal θ₀ η x * eTorus ((-(n : ℝ)) * x) =
      ∫ x in (1 - η)..1, ((vR - ((1 - η : ℝ) : ℂ) * (w / (2 * (η : ℂ)))) +
        (w / (2 * (η : ℂ))) * (x : ℂ)) * eTorus ((-(n : ℝ)) * x) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx => ?_
    unfold linearRampReal
    have h1 : ¬ (x ≤ η) := by linarith [hx.1]
    have h2 : ¬ (x ≤ 1 - η) := by linarith [hx.1]
    simp only [h1, h2, ↓reduceIte]; push_cast; ring
  -- IBP on middle integral `∫_η^{1-η} e((θ₀ - n) x) dx`
  have hI2_ibp : ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x) =
      (vR * eTorus (-(n : ℝ) * (1 - η)) - vL * eTorus (-(n : ℝ) * η)) /
        (2 * (Real.pi : ℂ) * Complex.I * (-(n : ℂ))) +
      ((θ₀ : ℂ) / (n : ℂ)) * ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x) := by
    have hsub_ne : θ₀ - (n : ℝ) ≠ 0 := by
      have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      rcases le_or_gt 0 (n : ℝ) with h | h
      · rw [abs_of_nonneg h] at hn_abs; linarith
      · rw [abs_of_neg h] at hn_abs; linarith
    rw [integral_eTorus (θ₀ - (n : ℝ)) η (1 - η) hsub_ne]
    have heR : eTorus ((θ₀ - (n : ℝ)) * (1 - η)) = vR * eTorus (-(n : ℝ) * (1 - η)) := by
      rw [← eTorus_add]; congr 1; ring
    have heL : eTorus ((θ₀ - (n : ℝ)) * η) = vL * eTorus (-(n : ℝ) * η) := by
      rw [← eTorus_add]; congr 1; ring
    rw [heR, heL]
    have hsub_c : ((θ₀ - (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsub_ne
    push_cast at hsub_c ⊢
    field_simp [hpi_ne, Complex.I_ne_zero, hn_ne, hsub_c]; ring
  rw [hI1, hI2, hI3, integral_affine_mul_eTorus _ _ _ _ _ hcne,
    integral_affine_mul_eTorus _ _ _ _ _ hcne, hI2_ibp,
    integral_eTorus _ 0 η hcne, integral_eTorus _ (1 - η) 1 hcne]
  have he0 : eTorus (-(n : ℝ) * 0) = 1 := by rw [mul_zero, eTorus_zero]
  have he1 : eTorus (-(n : ℝ) * 1) = 1 := by rw [mul_one]; simpa using eTorus_int (-n)
  have he1m : eTorus (-(n : ℝ) * (1 - η)) = eTorus ((n : ℝ) * η) := by
    have : -(n : ℝ) * (1 - η) = (n : ℝ) * η + ((-n : ℤ) : ℝ) := by push_cast; ring
    rw [this, eTorus_add_int]
  have he_neg : eTorus (-(n : ℝ) * η) = eTorus (-((n : ℝ) * η)) := by ring_nf
  have hsin_eq : eTorus ((n : ℝ) * η) - eTorus (-((n : ℝ) * η)) =
      2 * Complex.I * (Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) := by
    unfold eTorus
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * η : ℝ) : ℂ) =
        ((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-((n : ℝ) * η) : ℝ) : ℂ) =
        -(((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    have hinv : (Complex.cos ((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I)⁻¹ =
        Complex.cos ((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) -
        Complex.sin ((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) * Complex.I := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination Complex.cos_sq_add_sin_sq ((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) -
        Complex.sin ((2 * Real.pi * (n : ℝ) * η : ℝ) : ℂ) ^ 2 * Complex.I_sq
    rw [hinv, ← Complex.ofReal_sin]; ring
  -- Simplify boundary-canceled exact sum into `T1 + T2`!
  have hcomb :
      ((vM + w / (2 * (η : ℂ)) * (η : ℂ)) * eTorus (-(n : ℝ) * η) -
          (vM + w / (2 * (η : ℂ)) * ((0 : ℝ) : ℂ)) * eTorus (-(n : ℝ) * 0)) /
          (2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ) : ℝ) : ℂ)) -
        w / (2 * (η : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ) : ℝ) : ℂ)) *
          ((eTorus (-(n : ℝ) * η) - eTorus (-(n : ℝ) * 0)) /
            (2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ) : ℝ) : ℂ))) +
      ((vR * eTorus (-(n : ℝ) * (1 - η)) - vL * eTorus (-(n : ℝ) * η)) /
          (2 * (Real.pi : ℂ) * Complex.I * -(n : ℂ)) +
        (θ₀ : ℂ) / (n : ℂ) * ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)) +
      (((vR - ((1 - η : ℝ) : ℂ) * (w / (2 * (η : ℂ))) + w / (2 * (η : ℂ)) * ((1 : ℝ) : ℂ)) *
            eTorus (-(n : ℝ) * 1) -
          (vR - ((1 - η : ℝ) : ℂ) * (w / (2 * (η : ℂ))) + w / (2 * (η : ℂ)) * ((1 - η : ℝ) : ℂ)) *
            eTorus (-(n : ℝ) * (1 - η))) /
          (2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ) : ℝ) : ℂ)) -
        w / (2 * (η : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ) : ℝ) : ℂ)) *
          ((eTorus (-(n : ℝ) * 1) - eTorus (-(n : ℝ) * (1 - η))) /
            (2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ) : ℝ) : ℂ)))) =
      w * ((Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) /
          (4 * (Real.pi : ℂ) ^ 2 * Complex.I * (n : ℂ) ^ 2 * (η : ℂ))) +
        ((θ₀ : ℂ) / (n : ℂ)) * ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x) := by
    rw [he0, he1, he1m, he_neg]
    dsimp [vM, w]
    simp only [Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_one, Complex.ofReal_sub]
    generalize (Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) = sVal at hsin_eq ⊢
    generalize eTorus ((n : ℝ) * η) = eP at hsin_eq ⊢
    generalize eTorus (-((n : ℝ) * η)) = eM at hsin_eq ⊢
    field_simp [hη_ne, hpi_ne, hn_ne, Complex.I_ne_zero]
    linear_combination 4 * (eTorus (θ₀ * η) - eTorus (θ₀ * (1 - η))) * hsin_eq
  rw [hcomb]
  have hw_norm : ‖w‖ ≤ 2 := by
    calc ‖vL - vR‖ ≤ ‖vL‖ + ‖vR‖ := norm_sub_le _ _
      _ = 2 := by rw [eTorus_norm, eTorus_norm]; norm_num
  have hmid_le1 : ‖∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)‖ ≤ 1 := by
    calc ‖∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)‖
        ≤ ∫ x in η..(1 - η), ‖eTorus ((θ₀ - (n : ℝ)) * x)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ _ in η..(1 - η), (1 : ℝ) :=
          intervalIntegral.integral_congr fun x _ => eTorus_norm _
      _ = 1 - 2 * η := by simp; ring
      _ ≤ 1 := by linarith
  have hθ_abs : |θ₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hT1_1 : ‖w * ((Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) /
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I * (n : ℂ) ^ 2 * (η : ℂ)))‖ ≤
      1 / (Real.pi * |(n : ℝ)|) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hden_norm : ‖4 * (Real.pi : ℂ) ^ 2 * Complex.I * (n : ℂ) ^ 2 * (η : ℂ)‖ =
        4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * η := by
      simp [norm_pow, Complex.norm_I, abs_of_pos Real.pi_pos, abs_of_pos hη0]
    rw [hden_norm]
    have hsin : |Real.sin (2 * Real.pi * (n : ℝ) * η)| ≤ 2 * Real.pi * |(n : ℝ)| * η := by
      have h1 := Real.abs_sin_le_abs (x := 2 * Real.pi * (n : ℝ) * η)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hη0] at h1
      exact h1
    have hnum_le : ‖w‖ * |Real.sin (2 * Real.pi * (n : ℝ) * η)| ≤
        2 * (2 * Real.pi * |(n : ℝ)| * η) :=
      mul_le_mul hw_norm hsin (abs_nonneg _) (by norm_num)
    rw [← mul_div_assoc]
    calc ‖w‖ * |Real.sin (2 * Real.pi * (n : ℝ) * η)| / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * η)
        ≤ 2 * (2 * Real.pi * |(n : ℝ)| * η) / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * η) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 1 / (Real.pi * |(n : ℝ)|) := by
          have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
          rw [hsq]; field_simp [Real.pi_pos.ne', hn_pos.ne', hη0.ne']; ring
  have hT2_1 : ‖((θ₀ : ℂ) / (n : ℂ)) * ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)‖ ≤
      1 / |(n : ℝ)| := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs]
    calc |θ₀| / |(n : ℝ)| * ‖∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)‖
        ≤ (1 / |(n : ℝ)|) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hθ_abs hn_pos.le) hmid_le1 (norm_nonneg _) (by positivity)
      _ = 1 / |(n : ℝ)| := mul_one _
  have hbound1 : ‖w * ((Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) /
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I * (n : ℂ) ^ 2 * (η : ℂ))) +
        ((θ₀ : ℂ) / (n : ℂ)) * ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)‖ ≤
      (1 + 1 / Real.pi) / |(n : ℝ)| := by
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ 1 / (Real.pi * |(n : ℝ)|) + 1 / |(n : ℝ)| := add_le_add hT1_1 hT2_1
      _ = (1 + 1 / Real.pi) / |(n : ℝ)| := by field_simp [Real.pi_pos.ne', hn_pos.ne']; ring
  have hbound2 : ‖w * ((Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) /
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I * (n : ℂ) ^ 2 * (η : ℂ))) +
        ((θ₀ : ℂ) / (n : ℂ)) * ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)‖ ≤
      39 / (100 * η * (n : ℝ) ^ 2) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    by_cases hn1 : |(n : ℝ)| = 1
    · have hnsq : (n : ℝ) ^ 2 = 1 := by rw [← sq_abs, hn1]; norm_num
      rw [hnsq, mul_one]
      have h1 : (1 + 1 / Real.pi) / |(n : ℝ)| ≤ 4 / 3 := by
        rw [hn1, div_one]; have : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi3; linarith
      have h2 : (4 / 3 : ℝ) ≤ 39 / (100 * η) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      exact le_trans hbound1 (le_trans h1 h2)
    · have hn_ge2 : (2 : ℝ) ≤ |(n : ℝ)| := by
        have hnat : 1 ≤ Int.natAbs n := Int.natAbs_pos.mpr hn
        have hne1 : Int.natAbs n ≠ 1 := by
          intro h; apply hn1
          have : |(n : ℝ)| = (Int.natAbs n : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          rw [this, h]; norm_num
        have h2 : 2 ≤ Int.natAbs n := by omega
        have : |(n : ℝ)| = (Int.natAbs n : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [this]; exact_mod_cast h2
      have hT1_2 : ‖w * ((Real.sin (2 * Real.pi * (n : ℝ) * η) : ℂ) /
            (4 * (Real.pi : ℂ) ^ 2 * Complex.I * (n : ℂ) ^ 2 * (η : ℂ)))‖ ≤
          1 / (2 * Real.pi ^ 2 * η * (n : ℝ) ^ 2) := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hden_norm : ‖4 * (Real.pi : ℂ) ^ 2 * Complex.I * (n : ℂ) ^ 2 * (η : ℂ)‖ =
            4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * η := by
          simp [norm_pow, Complex.norm_I, abs_of_pos Real.pi_pos, abs_of_pos hη0]
        rw [hden_norm, ← mul_div_assoc]
        have hnum_le : ‖w‖ * |Real.sin (2 * Real.pi * (n : ℝ) * η)| ≤ 2 * 1 :=
          mul_le_mul hw_norm (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
        calc ‖w‖ * |Real.sin (2 * Real.pi * (n : ℝ) * η)| / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * η)
            ≤ 2 * 1 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * η) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = 1 / (2 * Real.pi ^ 2 * η * (n : ℝ) ^ 2) := by ring
      have hsub_ge : |(n : ℝ)| / 2 ≤ |θ₀ - (n : ℝ)| := by
        have htri : |(n : ℝ)| - |θ₀| ≤ |θ₀ - (n : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (n : ℝ) θ₀
          rwa [abs_sub_comm] at this
        linarith
      have hsub_ne : θ₀ - (n : ℝ) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hsub_ge; linarith
      have hT2_2 : ‖((θ₀ : ℂ) / (n : ℂ)) * ∫ x in η..(1 - η), eTorus ((θ₀ - (n : ℝ)) * x)‖ ≤
          1 / (2 * Real.pi * η * (n : ℝ) ^ 2) := by
        rw [integral_eTorus (θ₀ - (n : ℝ)) η (1 - η) hsub_ne]
        rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs]
        have hnum2 : ‖eTorus ((θ₀ - (n : ℝ)) * (1 - η)) - eTorus ((θ₀ - (n : ℝ)) * η)‖ ≤ 2 := by
          calc _ ≤ ‖eTorus _‖ + ‖eTorus _‖ := norm_sub_le _ _
            _ = 2 := by rw [eTorus_norm, eTorus_norm]; norm_num
        have hden2 : ‖2 * (Real.pi : ℂ) * Complex.I * ((θ₀ - (n : ℝ) : ℝ) : ℂ)‖ =
            2 * Real.pi * |θ₀ - (n : ℝ)| := by
          simp [Complex.norm_I, abs_of_pos Real.pi_pos]
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hden2]
        have hden_ge : Real.pi * |(n : ℝ)| ≤ 2 * Real.pi * |θ₀ - (n : ℝ)| := by nlinarith
        have hfrac : ‖eTorus ((θ₀ - (n : ℝ)) * (1 - η)) - eTorus ((θ₀ - (n : ℝ)) * η)‖ /
            (2 * Real.pi * |θ₀ - (n : ℝ)|) ≤ 2 / (Real.pi * |(n : ℝ)|) :=
          calc _ ≤ 2 / (2 * Real.pi * |θ₀ - (n : ℝ)|) :=
                div_le_div_of_nonneg_right hnum2 (by positivity)
            _ ≤ 2 / (Real.pi * |(n : ℝ)|) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        calc |θ₀| / |(n : ℝ)| *
              (‖eTorus ((θ₀ - (n : ℝ)) * (1 - η)) - eTorus ((θ₀ - (n : ℝ)) * η)‖ /
                (2 * Real.pi * |θ₀ - (n : ℝ)|))
            ≤ (1 / |(n : ℝ)|) * (2 / (Real.pi * |(n : ℝ)|)) :=
              mul_le_mul (div_le_div_of_nonneg_right hθ_abs hn_pos.le) hfrac (by positivity) (by positivity)
          _ = 2 / (Real.pi * (n : ℝ) ^ 2) := by rw [← sq_abs (n : ℝ)]; ring
          _ ≤ 1 / (2 * Real.pi * η * (n : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [show (0 : ℝ) < Real.pi * (n : ℝ) ^ 2 by positivity]
      have hsum_const : 1 / (2 * Real.pi ^ 2) + 1 / (2 * Real.pi) ≤ 39 / 100 := by
        have h1 : 1 / (2 * Real.pi ^ 2) < 1 / 18 :=
          one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
        have h2 : 1 / (2 * Real.pi) < 1 / 6 :=
          one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        linarith
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ 1 / (2 * Real.pi ^ 2 * η * (n : ℝ) ^ 2) + 1 / (2 * Real.pi * η * (n : ℝ) ^ 2) :=
            add_le_add hT1_2 hT2_2
        _ = (1 / (2 * Real.pi ^ 2) + 1 / (2 * Real.pi)) / (η * (n : ℝ) ^ 2) := by
            field_simp [Real.pi_pos.ne', hη0.ne', (pow_pos hn_pos 2).ne']
        _ ≤ (39 / 100) / (η * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hsum_const (by positivity)
        _ = 39 / (100 * η * (n : ℝ) ^ 2) := by ring
  exact le_min hbound1 hbound2

private lemma tsum_inv_sq_tail (T : ℕ) (hT : 1 ≤ T) :
    Summable (fun k : ℕ => (1 : ℝ) / ((T + 1 + k : ℕ) : ℝ) ^ 2) ∧
    (∑' k : ℕ, (1 : ℝ) / ((T + 1 + k : ℕ) : ℝ) ^ 2) ≤ 1 / (T : ℝ) := by
  have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / ((T + 1 + k : ℕ) : ℝ) ^ 2 ≤
      1 / (T : ℝ) - 1 / ((T + N : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hterm : (1 : ℝ) / ((T + 1 + m : ℕ) : ℝ) ^ 2 ≤
          1 / ((T + m : ℕ) : ℝ) - 1 / ((T + (m + 1) : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < ((T + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T + m)
        have h2 : (0 : ℝ) < ((T + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T + 1 + m)
        have heq : ((T + (m + 1) : ℕ) : ℝ) = ((T + 1 + m : ℕ) : ℝ) := by push_cast; ring
        have hsub : 1 / ((T + m : ℕ) : ℝ) - 1 / ((T + 1 + m : ℕ) : ℝ) =
            1 / (((T + m : ℕ) : ℝ) * ((T + 1 + m : ℕ) : ℝ)) := by
          field_simp [h1.ne', h2.ne']; push_cast; ring
        rw [heq, hsub, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith
  have hbdd : ∀ s : Finset ℕ, ∑ k ∈ s, (1 : ℝ) / ((T + 1 + k : ℕ) : ℝ) ^ 2 ≤ 1 / (T : ℝ) := by
    intro s
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    calc ∑ k ∈ s, (1 : ℝ) / ((T + 1 + k : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((T + 1 + k : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)
      _ ≤ 1 / (T : ℝ) - 1 / ((T + N : ℕ) : ℝ) := htele N
      _ ≤ 1 / (T : ℝ) := by
          have hnn : (0 : ℝ) ≤ 1 / ((T + N : ℕ) : ℝ) := by positivity
          linarith
  have hsum : Summable (fun k : ℕ => (1 : ℝ) / ((T + 1 + k : ℕ) : ℝ) ^ 2) :=
    summable_of_sum_le (fun _ => by positivity) hbdd
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbdd⟩

private lemma summable_int_inv_sq_tail (T : ℕ) (hT : 1 ≤ T) {C : ℝ} (hC : 0 ≤ C)
    (f : ℤ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hf_le : ∀ n : ℤ, n ≠ 0 → f n ≤ C / (n : ℝ) ^ 2) :
    Summable f ∧
    (∑' n : ℤ, if (T : ℤ) < |n| then f n else 0) ≤ 2 * C / (T : ℝ) := by
  have ⟨hsum_nat, htsum_nat⟩ := tsum_inv_sq_tail T hT
  have hinv_all : Summable (fun k : ℕ => C / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 := (tsum_inv_sq_tail 1 le_rfl).1.mul_left C
    have h2 : Summable (fun k : ℕ => C / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      refine h1.congr fun k => ?_
      rw [mul_one_div]; congr 2; push_cast; ring
    exact (summable_nat_add_iff 1).mp (h2.congr fun _ => rfl)
  have hsum_pos : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
    Summable.of_nonneg_of_le (fun k => hf_nn _) (fun k => by
      have h := hf_le ((k + 1 : ℕ) : ℤ) (by omega)
      simpa using h) hinv_all
  have hsum_neg : Summable (fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) :=
    Summable.of_nonneg_of_le (fun k => hf_nn _) (fun k => by
      calc f (-((k + 1 : ℕ) : ℤ))
          ≤ C / ((-((k + 1 : ℕ) : ℤ) : ℝ)) ^ 2 := hf_le (-((k + 1 : ℕ) : ℤ)) (by omega)
        _ = C / ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring) hinv_all
  have hsum_int : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · exact (summable_nat_add_iff 1).mp (hsum_pos.congr fun k => by congr 1)
    · exact (summable_nat_add_iff 1).mp (hsum_neg.congr fun k => by congr 1)
  refine ⟨hsum_int, ?_⟩
  let g : ℤ → ℝ := fun n => if (T : ℤ) < |n| then f n else 0
  have hg_zero : ∀ z : ℤ, |z| ≤ (T : ℤ) → g z = 0 := fun z hz => by
    dsimp [g]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hz)
  have hg_pos : ∀ z : ℤ, (T : ℤ) < |z| → g z = f z := fun z hz => by
    dsimp [g]; exact ite_eq_left_iff.mpr fun h => absurd hz h
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun n => by dsimp [g]; split_ifs <;> [exact hf_nn n; exact le_rfl])
      (fun n => by dsimp [g]; split_ifs <;> [exact le_rfl; exact hf_nn n]) hsum_int
  have hpos_sum : Summable (fun k : ℕ => g (k : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hg_sum).1
  have hneg_sum : Summable (fun k : ℕ => g (-(k : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hg_sum).2
  have hZ : ∑' n : ℤ, g n = (∑' k : ℕ, g (k : ℤ)) + (∑' k : ℕ, g (-((k + 1 : ℕ) : ℤ))) :=
    tsum_of_nat_of_neg_add_one hpos_sum ((summable_nat_add_iff 1).mpr hneg_sum)
  have hpos_drop : ∑' k : ℕ, g (k : ℤ) = ∑' k : ℕ, g ((T + 1 + k : ℕ) : ℤ) := by
    have h := hpos_sum.sum_add_tsum_nat_add (T + 1)
    have hzero : ∑ i ∈ Finset.range (T + 1), g (i : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      exact hg_zero (i : ℤ) (by rw [abs_of_nonneg (by omega)]; omega)
    rw [hzero, zero_add] at h
    rw [← h]; congr 1; ext k; congr 1; omega
  have hneg_drop : ∑' k : ℕ, g (-((k + 1 : ℕ) : ℤ)) = ∑' k : ℕ, g (-((T + 1 + k : ℕ) : ℤ)) := by
    have hneg1 : Summable (fun k : ℕ => g (-((k + 1 : ℕ) : ℤ))) := (summable_nat_add_iff 1).mpr hneg_sum
    have h := hneg1.sum_add_tsum_nat_add T
    have hzero : ∑ i ∈ Finset.range T, g (-((i + 1 : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      exact hg_zero (-((i + 1 : ℕ) : ℤ)) (by rw [abs_neg, abs_of_nonneg (by omega)]; omega)
    rw [hzero, zero_add] at h
    rw [← h]; congr 1; ext k; congr 1; omega
  have hle_pos : ∑' k : ℕ, g ((T + 1 + k : ℕ) : ℤ) ≤ C / (T : ℝ) := by
    have h1 : Summable (fun k : ℕ => g ((T + 1 + k : ℕ) : ℤ)) := by
      have h := (summable_nat_add_iff (T + 1)).mpr hpos_sum
      convert h using 1; ext k; congr 1; omega
    have h2 : Summable (fun k : ℕ => C * (1 / ((T + 1 + k : ℕ) : ℝ) ^ 2)) := hsum_nat.mul_left C
    calc ∑' k : ℕ, g ((T + 1 + k : ℕ) : ℤ)
        ≤ ∑' k : ℕ, C * (1 / ((T + 1 + k : ℕ) : ℝ) ^ 2) := by
          refine h1.tsum_le_tsum (fun k => ?_) h2
          calc g ((T + 1 + k : ℕ) : ℤ)
              = f ((T + 1 + k : ℕ) : ℤ) := hg_pos _ (by rw [abs_of_nonneg (by omega)]; omega)
            _ ≤ C / (((T + 1 + k : ℕ) : ℤ) : ℝ) ^ 2 := hf_le ((T + 1 + k : ℕ) : ℤ) (by omega)
            _ = C * (1 / ((T + 1 + k : ℕ) : ℝ) ^ 2) := by push_cast; ring
      _ = C * ∑' k : ℕ, 1 / ((T + 1 + k : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ C * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left htsum_nat hC
      _ = C / (T : ℝ) := mul_one_div C _
  have hle_neg : ∑' k : ℕ, g (-((T + 1 + k : ℕ) : ℤ)) ≤ C / (T : ℝ) := by
    have h1 : Summable (fun k : ℕ => g (-((T + 1 + k : ℕ) : ℤ))) := by
      have h := (summable_nat_add_iff (T + 1)).mpr hneg_sum
      convert h using 1; ext k; congr 1; omega
    have h2 : Summable (fun k : ℕ => C * (1 / ((T + 1 + k : ℕ) : ℝ) ^ 2)) := hsum_nat.mul_left C
    calc ∑' k : ℕ, g (-((T + 1 + k : ℕ) : ℤ))
        ≤ ∑' k : ℕ, C * (1 / ((T + 1 + k : ℕ) : ℝ) ^ 2) := by
          refine h1.tsum_le_tsum (fun k => ?_) h2
          calc g (-((T + 1 + k : ℕ) : ℤ))
              = f (-((T + 1 + k : ℕ) : ℤ)) := hg_pos _ (by rw [abs_neg, abs_of_nonneg (by omega)]; omega)
            _ ≤ C / ((-((T + 1 + k : ℕ) : ℤ) : ℝ)) ^ 2 := hf_le (-((T + 1 + k : ℕ) : ℤ)) (by omega)
            _ = C * (1 / ((T + 1 + k : ℕ) : ℝ) ^ 2) := by push_cast; ring
      _ = C * ∑' k : ℕ, 1 / ((T + 1 + k : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ C * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left htsum_nat hC
      _ = C / (T : ℝ) := mul_one_div C _
  have hcomb : ∑' n : ℤ, g n = (∑' k : ℕ, g ((T + 1 + k : ℕ) : ℤ)) +
      (∑' k : ℕ, g (-((T + 1 + k : ℕ) : ℤ))) := by rw [hZ, hpos_drop, hneg_drop]
  change ∑' n : ℤ, g n ≤ 2 * C / (T : ℝ)
  rw [hcomb, show 2 * C / (T : ℝ) = C / (T : ℝ) + C / (T : ℝ) by ring]
  exact add_le_add hle_pos hle_neg

private lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hdiff : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
        field_simp [hm1_pos.ne']; push_cast; ring
      linarith
    linarith

/-- Uniform `K`-independent majorant on `‖f̃̂_η(t)‖`. -/
noncomputable def rampMaj (η : ℝ) (t : ℤ) : ℝ :=
  if t = 0 then 1
  else min ((1 + 1 / Real.pi) / |(t : ℝ)|) (39 / (100 * η * (t : ℝ) ^ 2))

private lemma rampMaj_sum_le (η : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (T : ℕ) :
    ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), rampMaj η t ≤ 3 * Real.log (1 / η) + 5 := by
  set M := Nat.floor (1 / η)
  have hM_ge4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
    exact Nat.le_floor this
  have hM_le : (M : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
  have hM_gt : 1 / η - 1 < (M : ℝ) := Nat.sub_one_lt_floor (1 / η)
  have hsym : ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), rampMaj η t =
      1 + 2 * ∑ k ∈ Finset.Icc 1 T, rampMaj η (k : ℤ) := by
    have hsplit : Finset.Icc (-(T : ℤ)) (T : ℤ) =
        insert 0 ((Finset.Icc 1 T).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.Icc 1 T).image (fun k : ℕ => -(k : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy z 0 with hlt | rfl | hgt
        · right; right; refine ⟨Int.natAbs z, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; refine ⟨Int.natAbs z, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hdisj_pn : Disjoint ((Finset.Icc 1 T).image (fun k : ℕ => (k : ℤ)))
        ((Finset.Icc 1 T).image (fun k : ℕ => -(k : ℤ))) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, hb, heq⟩
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
    have h0_not : (0 : ℤ) ∉ ((Finset.Icc 1 T).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 T).image (fun k : ℕ => -(k : ℤ))) := by
      simp only [Finset.mem_union, Finset.mem_image, not_or]
      constructor <;> rintro ⟨k, hk, heq⟩ <;> have := (Finset.mem_Icc.mp hk).1 <;> omega
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_union hdisj_pn,
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by omega)]
    have h0val : rampMaj η 0 = 1 := by unfold rampMaj; simp
    have heven : ∀ k : ℕ, rampMaj η (-(k : ℤ)) = rampMaj η (k : ℤ) := by
      intro k; unfold rampMaj; simp
    simp only [h0val, heven]; ring
  rw [hsym]
  have hsplit_M : ∑ k ∈ Finset.Icc 1 T, rampMaj η (k : ℤ) ≤
      (∑ k ∈ Finset.Icc 1 M, (1 + 1 / Real.pi) / (k : ℝ)) +
      (∑' k : ℕ, 39 / (100 * η) * (1 / ((M + 1 + k : ℕ) : ℝ) ^ 2)) := by
    have hnn : ∀ k : ℕ, 0 ≤ rampMaj η (k : ℤ) := by
      intro k; unfold rampMaj; split_ifs
      · norm_num
      · exact le_min (by positivity) (by positivity)
    by_cases hTM : T ≤ M
    · calc ∑ k ∈ Finset.Icc 1 T, rampMaj η (k : ℤ)
          ≤ ∑ k ∈ Finset.Icc 1 M, rampMaj η (k : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hTM) (fun k _ _ => hnn k)
        _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 + 1 / Real.pi) / (k : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 := (Finset.mem_Icc.mp hk).1
            unfold rampMaj; simp only [show ((k : ℤ) ≠ 0) by omega, ↓reduceIte]
            simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        _ ≤ _ := le_add_of_nonneg_right (tsum_nonneg fun _ => by positivity)
    · have hMT : M < T := by omega
      have hpart : Finset.Icc 1 T = Finset.Icc 1 M ∪ Finset.Icc (M + 1) T := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) T) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hpart, Finset.sum_union hdisj]
      apply add_le_add
      · refine Finset.sum_le_sum fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        unfold rampMaj; simp only [show ((k : ℤ) ≠ 0) by omega, ↓reduceIte]
        simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      · have hsum_tail := (tsum_inv_sq_tail M (by omega)).1.mul_left (39 / (100 * η))
        have hrew : ∑ k ∈ Finset.Icc (M + 1) T, rampMaj η (k : ℤ) ≤
            ∑ k ∈ Finset.range (T - M), 39 / (100 * η) * (1 / ((M + 1 + k : ℕ) : ℝ) ^ 2) := by
          have hbij : ∑ k ∈ Finset.Icc (M + 1) T, rampMaj η (k : ℤ) =
              ∑ k ∈ Finset.range (T - M), rampMaj η ((M + 1 + k : ℕ) : ℤ) := by
            refine Finset.sum_bij (fun k _ => k - (M + 1))
              (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun a ha b hb hab => by
                have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
              (fun b hb => ⟨M + 1 + b, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hb; omega), by omega⟩)
              (fun k hk => by congr 1; have := Finset.mem_Icc.mp hk; omega)
          rw [hbij]
          refine Finset.sum_le_sum fun k _ => ?_
          unfold rampMaj; simp only [show (((M + 1 + k : ℕ) : ℤ) ≠ 0) by omega, ↓reduceIte]
          have hle := min_le_right ((1 + 1 / Real.pi) / |(((M + 1 + k : ℕ) : ℤ) : ℝ)|)
            (39 / (100 * η * (((M + 1 + k : ℕ) : ℤ) : ℝ) ^ 2))
          refine le_trans hle (le_of_eq ?_)
          have hpos_m : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) := by positivity
          push_cast; field_simp [hη0.ne', hpos_m.ne']
        exact le_trans hrew (hsum_tail.sum_le_tsum _ (fun _ _ => by positivity))
  have h1 : ∑ k ∈ Finset.Icc 1 M, (1 + 1 / Real.pi) / (k : ℝ) ≤
      (1 + 1 / Real.pi) * (1 + Real.log (1 / η)) := by
    have hmul : ∑ k ∈ Finset.Icc 1 M, (1 + 1 / Real.pi) / (k : ℝ) =
        (1 + 1 / Real.pi) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]
    have hlogM : Real.log (M : ℝ) ≤ Real.log (1 / η) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le
    exact mul_le_mul_of_nonneg_left (le_trans (harmonic_le_one_add_log M (by omega)) (by linarith))
      (by positivity)
  have h2 : ∑' k : ℕ, 39 / (100 * η) * (1 / ((M + 1 + k : ℕ) : ℝ) ^ 2) ≤ 52 / 100 := by
    rw [tsum_mul_left]
    have htail := (tsum_inv_sq_tail M (by omega)).2
    have hηM : (3 / 4 : ℝ) ≤ η * (M : ℝ) := by
      have : 1 - η < η * (M : ℝ) := by
        have := mul_lt_mul_of_pos_left hM_gt hη0
        rw [mul_sub, mul_one_div_cancel hη0.ne'] at this; linarith
      linarith
    calc 39 / (100 * η) * ∑' k : ℕ, 1 / ((M + 1 + k : ℕ) : ℝ) ^ 2
        ≤ 39 / (100 * η) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 39 / (100 * (η * (M : ℝ))) := by ring
      _ ≤ 39 / (100 * (3 / 4)) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 52 / 100 := by norm_num
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1pi : 1 + 1 / Real.pi < 4 / 3 := by
    have : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi3; linarith
  have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  nlinarith

private lemma fourier_partial_sum_err {F : C(AddCircle (1 : ℝ), ℂ)} {T : ℕ}
    (hsum : Summable (fun n : ℤ => ‖fourierCoeff F n‖)) (u : ℝ) :
    ‖F (u : AddCircle (1 : ℝ)) -
        ∑ n ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), fourierCoeff F n * eTorus ((n : ℝ) * u)‖ ≤
      ∑' n : ℤ, if (T : ℤ) < |n| then ‖fourierCoeff F n‖ else 0 := by
  have hfs := hasSum_fourier_series_of_summable (hsum.of_norm)
  have hpt : HasSum (fun n : ℤ => fourierCoeff F n * eTorus ((n : ℝ) * u))
      (F (u : AddCircle (1 : ℝ))) := by
    have h1 := (ContinuousMap.evalCLM ℂ (u : AddCircle (1 : ℝ))).hasSum hfs
    have hfn : (fun n : ℤ => (ContinuousMap.evalCLM ℂ (u : AddCircle (1 : ℝ))) (fourierCoeff F n • fourier n)) =
        fun n : ℤ => fourierCoeff F n * eTorus ((n : ℝ) * u) := by
      ext n
      change fourierCoeff F n * (fourier (T := (1 : ℝ)) n (u : AddCircle (1 : ℝ)) : ℂ) = _
      rw [fourier_apply_eq_eTorus]
    rw [hfn] at h1
    exact h1
  set S : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
  have hsub : HasSum (fun n : ℤ => if n ∈ S then (0 : ℂ) else fourierCoeff F n * eTorus ((n : ℝ) * u))
      (F (u : AddCircle (1 : ℝ)) - ∑ n ∈ S, fourierCoeff F n * eTorus ((n : ℝ) * u)) := by
    have hfin : HasSum (fun n : ℤ => if n ∈ S then fourierCoeff F n * eTorus ((n : ℝ) * u) else 0)
        (∑ n ∈ S, fourierCoeff F n * eTorus ((n : ℝ) * u)) := by
      have h1 : HasSum (fun n : ℤ => if n ∈ S then fourierCoeff F n * eTorus ((n : ℝ) * u) else 0)
          (∑ n ∈ S, if n ∈ S then fourierCoeff F n * eTorus ((n : ℝ) * u) else 0) :=
        hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
      simpa using h1
    have hdiff := hpt.sub hfin
    convert hdiff using 1
    ext n; by_cases hn : n ∈ S <;> simp [hn]
  have hmem_iff : ∀ n : ℤ, n ∉ S ↔ (T : ℤ) < |n| := by
    intro n; dsimp [S]; simp only [Finset.mem_Icc, not_and_or, not_le]
    rcases le_or_gt 0 n with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  rw [← hsub.tsum_eq]
  calc ‖∑' n : ℤ, (if n ∈ S then (0 : ℂ) else fourierCoeff F n * eTorus ((n : ℝ) * u))‖
      ≤ ∑' n : ℤ, ‖if n ∈ S then (0 : ℂ) else fourierCoeff F n * eTorus ((n : ℝ) * u)‖ := by
        apply norm_tsum_le_tsum_norm
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
        split_ifs
        · simp
        · rw [norm_mul, eTorus_norm, mul_one]
    _ = ∑' n : ℤ, if (T : ℤ) < |n| then ‖fourierCoeff F n‖ else 0 := by
        congr 1; ext n
        by_cases hn : n ∈ S
        · have hnot : ¬ ((T : ℤ) < |n|) := fun h => ((hmem_iff n).mpr h) hn
          simp [hn, hnot]
        · have hlt : (T : ℤ) < |n| := (hmem_iff n).mp hn
          simp [hn, hlt, eTorus_norm]

/-- **Pillar 1, Bridge Lemma 3.1 (`theorem_bezout_smoothing_explicit_l1`).**
Exact 1-step Bézout ring identity, 2-adic valuation invariance `v_2(a' + 2^R t) = v_2(a') ≤ R - 1`,
explicit linear-ramp `ℓ¹` bound `≤ 3 ln(1/η) + 5`, and the 100% explicit Bézout-smoothing inequality
on ANY nonempty finite sample `Ω` with residues `y₀ : Ω → ℕ` in `[0, 3^K)`:
`‖S(a; 2^R)‖ ≤ 10 η + ∑_{|t| ≤ T_sm} rampMaj η t * ‖Φ(a' ξ_R + t)‖ + 4 ∑_{1 ≤ |t| ≤ T_sm} χ̂_η(t) * ‖Φ(t)‖`! -/
theorem theorem_bezout_smoothing_explicit_l1
    {ι : Type*} (Ω : Finset ι) (hΩ : Ω.Nonempty) (y₀ : ι → ℕ)
    (K R a : ℕ) (hR : 1 ≤ R) (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R)
    (hy₀ : ∀ z ∈ Ω, y₀ z < 3 ^ K)
    (η : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    let a' := bezoutAPrime K R a
    let ξ_R := bezoutXi K R
    let T_sm := Nat.ceil (η⁻¹ ^ 2)
    let S_char : ℂ := (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω, eTorus ((a : ℝ) * (y₀ z : ℝ) / (2 ^ R : ℝ))
    let Φ : ℤ → ℂ := fun ξ =>
      (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω, eTorus ((ξ : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ))
    let χhat : ℤ → ℝ := fun t =>
      (Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)
    (∀ t : ℤ, ¬ ((2 ^ R : ℤ) ∣ (a' : ℤ) + (2 ^ R : ℤ) * t) ∧
      ∀ v ≤ R, (2 ^ v : ℤ) ∣ (a' : ℤ) + (2 ^ R : ℤ) * t ↔ (2 ^ v : ℤ) ∣ (a' : ℤ)) ∧
    (∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t ≤ 3 * Real.log (1 / η) + 5) ∧
    (∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, χhat t ≤ 1) ∧
    ‖S_char‖ ≤ 10 * η +
      (∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t * ‖Φ ((a' * ξ_R : ℕ) + t)‖) +
      4 * (∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, χhat t * ‖Φ t‖) := by
  intro a' ξ_R T_sm S_char Φ χhat
  have hbez := bezout_ring_props K R a hR ha1 ha2
  have ha'_pos : 1 ≤ a' := hbez.2.1
  have ha'_lt : a' < 2 ^ R := hbez.2.2.1
  set θ₀ : ℝ := -((a' : ℝ) / (2 ^ R : ℝ))
  have hθlo : -1 < θ₀ := by
    dsimp [θ₀]; rw [neg_lt_neg_iff, div_lt_one (by positivity)]; exact_mod_cast ha'_lt
  have hθhi : θ₀ < 0 := by
    dsimp [θ₀]; exact neg_lt_zero.mpr (div_pos (by exact_mod_cast ha'_pos) (by positivity))
  have hTsm_ge : η⁻¹ ^ 2 ≤ (T_sm : ℝ) := Nat.le_ceil _
  have hTsm_pos : 1 ≤ T_sm := by
    have : (1 : ℝ) ≤ (T_sm : ℝ) := by
      have : (4 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ (by norm_num) hη0]; linarith
      nlinarith
    exact_mod_cast this
  have hinv_ηT : 1 / (η * (T_sm : ℝ)) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hTsm_ge (pow_nonneg hη0.le 2)
    have hid : η ^ 2 * η⁻¹ ^ 2 = 1 := by field_simp [hη0.ne']
    rw [hid] at hmul; linarith
  -- Summability & tail bounds for `linearRampC` and `fejerTentC`
  have hsum_ramp := summable_int_inv_sq_tail T_sm hTsm_pos (C := 39 / (100 * η)) (by positivity)
    (fun t => ‖fourierCoeff (linearRampC θ₀ η hη0 hη4) t‖) (fun _ => norm_nonneg _)
    (fun t ht => by
      have h := le_trans (linearRamp_fourierCoeff_ne_zero_bounds θ₀ η hθlo hθhi hη0 hη4 t ht)
        (min_le_right _ _)
      convert h using 1; ring)
  have hsum_fejer := summable_int_inv_sq_tail T_sm hTsm_pos (C := 1 / (2 * Real.pi ^ 2 * η)) (by positivity)
    (fun t => ‖fourierCoeff (fejerTentC η hη0) t‖) (fun _ => norm_nonneg _)
    (fun t ht => by
      rw [fejerTent_fourierCoeff_ne_zero η hη0 hη4 t ht, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsin : (Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 ≤ 1 := by
        have h1 := Real.abs_sin_le_one (2 * Real.pi * (t : ℝ) * η)
        have h2 : |Real.sin (2 * Real.pi * (t : ℝ) * η)| ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs] using h2
      calc (Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)
          ≤ 1 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η) := div_le_div_of_nonneg_right hsin (by positivity)
        _ = 1 / (2 * Real.pi ^ 2 * η) / (t : ℝ) ^ 2 := by ring)
  -- `∑_{1 ≤ |t| ≤ T_sm} χhat t ≤ 1` (since `χ_η(0) = 1 = 2 η + ∑_{t ≠ 0} χhat t`!)
  have hχ_sum_le1 : ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, χhat t ≤ 1 := by
    have hfs := hasSum_fourier_series_of_summable hsum_fejer.1.of_norm
    have hpt := (ContinuousMap.evalCLM ℂ (0 : AddCircle (1 : ℝ))).hasSum hfs
    have hval0 : (fejerTentC η hη0) (0 : AddCircle (1 : ℝ)) = 1 := by
      change AddCircle.liftIco 1 0 (fun x => (fejerTentReal η x : ℂ)) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
      rw [AddCircle.liftIco_coe_apply (by simp : (0 : ℝ) ∈ Set.Ico 0 (0 + 1))]
      unfold fejerTentReal; simp
    have hpt_re : HasSum (fun t : ℤ => (fourierCoeff (fejerTentC η hη0) t).re) 1 := by
      have h1 : HasSum (fun t : ℤ => fourierCoeff (fejerTentC η hη0) t) 1 := by
        simpa [hval0, fourier_eval_zero] using hpt
      exact h1.map Complex.reAddGroupHom Complex.continuous_re
    have hterm_nn : ∀ t : ℤ, 0 ≤ (fourierCoeff (fejerTentC η hη0) t).re := by
      intro t
      by_cases ht : t = 0
      · subst ht; rw [fejerTent_fourierCoeff_zero η hη0 hη4, Complex.ofReal_re]; linarith
      · rw [fejerTent_fourierCoeff_ne_zero η hη0 hη4 t ht, Complex.ofReal_re]; positivity
    have hsub := hpt_re.summable.sum_le_tsum ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0)
      (fun t _ => hterm_nn t)
    rw [hpt_re.tsum_eq] at hsub
    refine le_trans (le_of_eq ?_) hsub
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    rw [fejerTent_fourierCoeff_ne_zero η hη0 hη4 t ht0, Complex.ofReal_re]
  refine ⟨hbez.2.2.2.2.2, rampMaj_sum_le η hη0 hη4 T_sm, hχ_sum_le1, ?_⟩
  -- Main inequality on `‖S_char‖`:
  set S_idx := Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)
  have hcard_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
  have hS_decomp : S_char =
      (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
        eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
        linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)) +
      (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
        eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
        (eTorus (θ₀ * ((y₀ z : ℝ) / (3 ^ K : ℝ))) - linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ))) := by
    dsimp [S_char]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun z _ => ?_
    rw [hbez.2.2.2.2.1 (y₀ z)]; dsimp [θ₀]; ring
  rw [hS_decomp]
  -- Term 1: linear ramp Fourier expansion + tail
  have hTerm1 :
      ‖(1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
        eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
        linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ))‖ ≤
      (78 / 100) * η + ∑ t ∈ S_idx, rampMaj η t * ‖Φ ((a' * ξ_R : ℕ) + t)‖ := by
    have happrox : ∀ z ∈ Ω,
        ‖linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)) -
          ∑ t ∈ S_idx, fourierCoeff (linearRampC θ₀ η hη0 hη4) t *
            eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ)))‖ ≤ (78 / 100) * η := by
      intro z hz
      have hu0 : 0 ≤ (y₀ z : ℝ) / (3 ^ K : ℝ) := by positivity
      have hu1 : (y₀ z : ℝ) / (3 ^ K : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast hy₀ z hz
      have hlift : (linearRampC θ₀ η hη0 hη4) (((y₀ z : ℝ) / (3 ^ K : ℝ)) : AddCircle (1 : ℝ)) =
          linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)) := by
        change AddCircle.liftIco 1 0 (linearRampReal θ₀ η) _ = _
        rw [AddCircle.liftIco_coe_apply (by simp [Set.mem_Ico, hu0, hu1])]
      rw [← hlift]
      calc _ ≤ ∑' t : ℤ, if (T_sm : ℤ) < |t| then ‖fourierCoeff (linearRampC θ₀ η hη0 hη4) t‖ else 0 :=
            fourier_partial_sum_err hsum_ramp.1 _
        _ ≤ 2 * (39 / (100 * η)) / (T_sm : ℝ) := hsum_ramp.2
        _ = (78 / 100) * (1 / (η * (T_sm : ℝ))) := by ring
        _ ≤ (78 / 100) * η := mul_le_mul_of_nonneg_left hinv_ηT (by norm_num)
    have hsplit : (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
          eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
          linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)) =
        (∑ t ∈ S_idx, fourierCoeff (linearRampC θ₀ η hη0 hη4) t * Φ ((a' * ξ_R : ℕ) + t)) +
        (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
          eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
          (linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)) -
            ∑ t ∈ S_idx, fourierCoeff (linearRampC θ₀ η hη0 hη4) t *
              eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ)))) := by
      have hmain : ∑ t ∈ S_idx, fourierCoeff (linearRampC θ₀ η hη0 hη4) t * Φ ((a' * ξ_R : ℕ) + t) =
          (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
            eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
            ∑ t ∈ S_idx, fourierCoeff (linearRampC θ₀ η hη0 hη4) t *
              eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ))) := by
        dsimp [Φ]
        simp_rw [mul_left_comm (fourierCoeff _ _) (1 / (Ω.card : ℂ)), ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        have he : eTorus (((((a' : ℤ) * (ξ_R : ℤ) + t : ℤ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ))) =
            eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
            eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ))) := by
          rw [← eTorus_add]; congr 1; push_cast; ring
        rw [he]; ring
      rw [hmain, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun z _ => by ring
    rw [hsplit]
    calc _ ≤ ‖∑ t ∈ S_idx, fourierCoeff (linearRampC θ₀ η hη0 hη4) t * Φ ((a' * ξ_R : ℕ) + t)‖ +
            ‖(1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
              eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
              (linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)) -
                ∑ t ∈ S_idx, fourierCoeff (linearRampC θ₀ η hη0 hη4) t *
                  eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ))))‖ := norm_add_le _ _
      _ ≤ (∑ t ∈ S_idx, rampMaj η t * ‖Φ ((a' * ξ_R : ℕ) + t)‖) + (78 / 100) * η := by
          apply add_le_add
          · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun t _ => ?_)
            rw [norm_mul]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            by_cases ht : t = 0
            · subst ht; unfold rampMaj; simp [linearRamp_fourierCoeff_zero_norm θ₀ η hη0 hη4]
            · unfold rampMaj; simp only [ht, ↓reduceIte]
              exact linearRamp_fourierCoeff_ne_zero_bounds θ₀ η hθlo hθhi hη0 hη4 t ht
          · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
            calc (1 / (Ω.card : ℝ)) * ‖∑ z ∈ Ω, _‖
                ≤ (1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, ‖eTorus _ * _‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              _ ≤ (1 / (Ω.card : ℝ)) * ∑ _z ∈ Ω, ((78 / 100) * η) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  refine Finset.sum_le_sum fun z hz => ?_
                  rw [norm_mul, eTorus_norm, one_mul]; exact happrox z hz
              _ = (78 / 100) * η := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
      _ = _ := add_comm _ _
  -- Term 2: pointwise Fejér tent domination + Fejér Fourier expansion
  have hTerm2 :
      ‖(1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
        eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
        (eTorus (θ₀ * ((y₀ z : ℝ) / (3 ^ K : ℝ))) - linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)))‖ ≤
      (8 + 4 / Real.pi ^ 2) * η + 4 * ∑ t ∈ S_idx.erase 0, χhat t * ‖Φ t‖ := by
    have hdom : ‖(1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
          eTorus (((a' * ξ_R : ℕ) : ℝ) * (y₀ z : ℝ) / (3 ^ K : ℝ)) *
          (eTorus (θ₀ * ((y₀ z : ℝ) / (3 ^ K : ℝ))) - linearRampReal θ₀ η ((y₀ z : ℝ) / (3 ^ K : ℝ)))‖ ≤
        4 * ((1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ))) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc (1 / (Ω.card : ℝ)) * ‖∑ z ∈ Ω, _‖
          ≤ (1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, ‖eTorus _ * _‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, (4 * fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun z hz => ?_
            rw [norm_mul, eTorus_norm, one_mul]
            exact linearRamp_pointwise_dom θ₀ η _ hη0 hη4 (by positivity)
              (le_of_lt (by rw [div_lt_one (by positivity)]; exact_mod_cast hy₀ z hz))
        _ = 4 * ((1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ))) := by
            rw [← Finset.mul_sum]; ring
    have hfejer_avg : (1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) ≤
        (2 + 1 / Real.pi ^ 2) * η + ∑ t ∈ S_idx.erase 0, χhat t * ‖Φ t‖ := by
      have havg_c : (((1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) : ℝ) : ℂ) =
          (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω, (fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) : ℂ) := by
        push_cast; rfl
      have havg_nn : 0 ≤ (1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_left 0 _)
      rw [← Real.norm_of_nonneg havg_nn, ← Complex.norm_real, havg_c]
      have happrox : ∀ z ∈ Ω,
          ‖(fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) : ℂ) -
            ∑ t ∈ S_idx, fourierCoeff (fejerTentC η hη0) t *
              eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ)))‖ ≤ (1 / Real.pi ^ 2) * η := by
        intro z hz
        have hu0 : 0 ≤ (y₀ z : ℝ) / (3 ^ K : ℝ) := by positivity
        have hu1 : (y₀ z : ℝ) / (3 ^ K : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast hy₀ z hz
        have hlift : (fejerTentC η hη0) (((y₀ z : ℝ) / (3 ^ K : ℝ)) : AddCircle (1 : ℝ)) =
            (fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) : ℂ) := by
          change AddCircle.liftIco 1 0 (fun x => (fejerTentReal η x : ℂ)) _ = _
          rw [AddCircle.liftIco_coe_apply (by simp [Set.mem_Ico, hu0, hu1])]
        rw [← hlift]
        calc _ ≤ ∑' t : ℤ, if (T_sm : ℤ) < |t| then ‖fourierCoeff (fejerTentC η hη0) t‖ else 0 :=
              fourier_partial_sum_err hsum_fejer.1 _
          _ ≤ 2 * (1 / (2 * Real.pi ^ 2 * η)) / (T_sm : ℝ) := hsum_fejer.2
          _ = (1 / Real.pi ^ 2) * (1 / (η * (T_sm : ℝ))) := by ring
          _ ≤ (1 / Real.pi ^ 2) * η := mul_le_mul_of_nonneg_left hinv_ηT (by positivity)
      have hsplit : (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω, (fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) : ℂ) =
          (∑ t ∈ S_idx, fourierCoeff (fejerTentC η hη0) t * Φ t) +
          (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
            ((fejerTentReal η ((y₀ z : ℝ) / (3 ^ K : ℝ)) : ℂ) -
              ∑ t ∈ S_idx, fourierCoeff (fejerTentC η hη0) t *
                eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ)))) := by
        have hmain : ∑ t ∈ S_idx, fourierCoeff (fejerTentC η hη0) t * Φ t =
            (1 / (Ω.card : ℂ)) * ∑ z ∈ Ω,
              ∑ t ∈ S_idx, fourierCoeff (fejerTentC η hη0) t *
                eTorus ((t : ℝ) * ((y₀ z : ℝ) / (3 ^ K : ℝ))) := by
          dsimp [Φ]
          simp_rw [mul_left_comm (fourierCoeff _ _) (1 / (Ω.card : ℂ)), ← Finset.mul_sum]
          congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring_nf
        rw [hmain, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hsplit]
      have h0mem : (0 : ℤ) ∈ S_idx := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hPhi0 : Φ 0 = 1 := by
        dsimp [Φ]
        have hsum : ∑ _z ∈ Ω, eTorus ((0 : ℝ) * (y₀ _z : ℝ) / (3 ^ K : ℝ)) = (Ω.card : ℂ) := by
          simp [eTorus_zero]
        have hcard_c : (Ω.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.card_pos.ne'
        simp only [Int.cast_zero, zero_mul, zero_div, eTorus_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        field_simp [hcard_c]
      calc _ ≤ ‖∑ t ∈ S_idx, fourierCoeff (fejerTentC η hη0) t * Φ t‖ +
              ‖(1 / (Ω.card : ℂ)) * ∑ z ∈ Ω, _‖ := norm_add_le _ _
        _ ≤ (2 * η + ∑ t ∈ S_idx.erase 0, χhat t * ‖Φ t‖) + (1 / Real.pi ^ 2) * η := by
            apply add_le_add
            · rw [← Finset.add_sum_erase _ _ h0mem, fejerTent_fourierCoeff_zero η hη0 hη4, hPhi0, mul_one]
              refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
              · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
              · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun t ht => ?_)
                have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
                rw [fejerTent_fourierCoeff_ne_zero η hη0 hη4 t ht0, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
              calc (1 / (Ω.card : ℝ)) * ‖∑ z ∈ Ω, _‖
                  ≤ (1 / (Ω.card : ℝ)) * ∑ z ∈ Ω, ‖_‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
                _ ≤ (1 / (Ω.card : ℝ)) * ∑ _z ∈ Ω, ((1 / Real.pi ^ 2) * η) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => happrox z hz) (by positivity)
                _ = (1 / Real.pi ^ 2) * η := by
                    rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
        _ = (2 + 1 / Real.pi ^ 2) * η + ∑ t ∈ S_idx.erase 0, χhat t * ‖Φ t‖ := by ring
    calc _ ≤ 4 * ((2 + 1 / Real.pi ^ 2) * η + ∑ t ∈ S_idx.erase 0, χhat t * ‖Φ t‖) :=
          le_trans hdom (mul_le_mul_of_nonneg_left hfejer_avg (by norm_num))
      _ = (8 + 4 / Real.pi ^ 2) * η + 4 * ∑ t ∈ S_idx.erase 0, χhat t * ‖Φ t‖ := by ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h4pi : 4 / Real.pi ^ 2 < 4 / 9 := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
  have hcomb_norm := le_trans (norm_add_le _ _) (add_le_add hTerm1 hTerm2)
  have hcoeff_lt : (78 / 100 + (8 + 4 / Real.pi ^ 2)) * η ≤ 10 * η := by nlinarith
  linarith

/-! ### Section 2: Bridge Lemma 3.2 (`theorem_zero_collision_odd_haar_amgm_product`) -/

/-- Odd-residue coset `{z ∈ ZMod (2^E) | z.val % 2^R = s % 2^R}` (for `R = 1, s = 1`: all odd residues). -/
def oddCoset (E R s : ℕ) : Finset (ZMod (2 ^ E)) :=
  Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 ^ R = s % 2 ^ R)

private lemma oddCoset_card (E R s : ℕ) (hRE : R ≤ E) :
    (oddCoset E R s).card = 2 ^ (E - R) := by
  have h2E_pos : 0 < 2 ^ E := by positivity
  have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
  have hbij : (oddCoset E R s).card = (Finset.range (2 ^ (E - R))).card := by
    refine Finset.card_bij (fun z _ => z.val / 2 ^ R) ?_ ?_ ?_
    · intro z _
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by positivity)]
      rw [← pow_add, Nat.sub_add_cancel hRE]
      exact z.val_lt
    · intro z₁ hz₁ z₂ hz₂ hdiv
      have hm1 := (Finset.mem_filter.mp hz₁).2
      have hm2 := (Finset.mem_filter.mp hz₂).2
      have hval : z₁.val = z₂.val := by
        have h1 := Nat.div_add_mod z₁.val (2 ^ R)
        have h2 := Nat.div_add_mod z₂.val (2 ^ R)
        rw [hdiv, hm1, ← hm2] at h1; linarith
      exact ZMod.val_injective (2 ^ E) hval
    · intro u hu
      have hu_lt := Finset.mem_range.mp hu
      have hlt : s % 2 ^ R + 2 ^ R * u < 2 ^ E := by
        have hmod : s % 2 ^ R < 2 ^ R := Nat.mod_lt s (by positivity)
        have hmul : 2 ^ R * (u + 1) ≤ 2 ^ R * 2 ^ (E - R) := Nat.mul_le_mul_left _ hu_lt
        rw [← pow_add, Nat.add_sub_cancel' hRE] at hmul
        linarith
      refine ⟨((s % 2 ^ R + 2 ^ R * u : ℕ) : ZMod (2 ^ E)), ?_, ?_⟩
      · unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_mod]
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt s (by positivity)), zero_add]
  rw [hbij, Finset.card_range]

private lemma oddCoset_char_sum_eq_zero (E R s : ℕ) (hRE : R ≤ E) (A : ℤ)
    (hndvd : ¬ ((2 : ℤ) ^ (E - R) ∣ A)) :
    ∑ z ∈ oddCoset E R s, eTorus ((A : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) = 0 := by
  have h2E_pos : 0 < 2 ^ E := by positivity
  have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
  have hbij : ∑ z ∈ oddCoset E R s, eTorus ((A : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) =
      ∑ u ∈ Finset.range (2 ^ (E - R)),
        eTorus ((A : ℝ) * ((s % 2 ^ R : ℕ) : ℝ) / (2 ^ E : ℝ)) *
        (eTorus ((A : ℝ) / (2 ^ (E - R) : ℝ))) ^ u := by
    refine Finset.sum_bij (fun z _ => z.val / 2 ^ R) ?_ ?_ ?_ ?_
    · intro z _
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hRE]
      exact z.val_lt
    · intro z₁ hz₁ z₂ hz₂ hdiv
      have hm1 := (Finset.mem_filter.mp hz₁).2
      have hm2 := (Finset.mem_filter.mp hz₂).2
      have h1 := Nat.div_add_mod z₁.val (2 ^ R)
      have h2 := Nat.div_add_mod z₂.val (2 ^ R)
      rw [hdiv, hm1, ← hm2] at h1
      exact ZMod.val_injective (2 ^ E) (by linarith)
    · intro u hu
      have hu_lt := Finset.mem_range.mp hu
      have hlt : s % 2 ^ R + 2 ^ R * u < 2 ^ E := by
        have hmod : s % 2 ^ R < 2 ^ R := Nat.mod_lt s (by positivity)
        have hmul : 2 ^ R * (u + 1) ≤ 2 ^ R * 2 ^ (E - R) := Nat.mul_le_mul_left _ hu_lt
        rw [← pow_add, Nat.add_sub_cancel' hRE] at hmul; linarith
      refine ⟨((s % 2 ^ R + 2 ^ R * u : ℕ) : ZMod (2 ^ E)), ?_, ?_⟩
      · unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_mod]
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt s (by positivity)), zero_add]
    · intro z hz
      have hmod := (Finset.mem_filter.mp hz).2
      have hval : z.val = s % 2 ^ R + 2 ^ R * (z.val / 2 ^ R) := by
        have h := Nat.div_add_mod z.val (2 ^ R)
        rw [hmod] at h; linarith
      have hvalR : (z.val : ℝ) = ((s % 2 ^ R : ℕ) : ℝ) + (2 ^ R : ℝ) * ((z.val / 2 ^ R : ℕ) : ℝ) := by
        exact_mod_cast hval
      have hpow : (2 ^ E : ℝ) = (2 ^ R : ℝ) * (2 ^ (E - R) : ℝ) := by
        rw [← pow_add, Nat.add_sub_cancel' hRE]
      have harg : (A : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ) =
          (A : ℝ) * ((s % 2 ^ R : ℕ) : ℝ) / (2 ^ E : ℝ) +
          ((z.val / 2 ^ R : ℕ) : ℝ) * ((A : ℝ) / (2 ^ (E - R) : ℝ)) := by
        rw [hvalR, hpow]
        field_simp [show (2 ^ R : ℝ) ≠ 0 by positivity, show (2 ^ (E - R) : ℝ) ≠ 0 by positivity]
      rw [harg, eTorus_add]
      congr 1
      unfold eTorus
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  rw [hbij, ← Finset.mul_sum]
  set ζ : ℂ := eTorus ((A : ℝ) / (2 ^ (E - R) : ℝ))
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    dsimp [ζ, eTorus] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hmul : (((A : ℝ) / (2 ^ (E - R) : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_ne) Complex.I_ne_zero)
      linear_combination hk
    have hreal : (A : ℝ) / (2 ^ (E - R) : ℝ) = (k : ℝ) := by
      have h := congrArg Complex.re hmul
      rw [Complex.ofReal_re, Complex.intCast_re] at h; exact h
    have hA_eq : (A : ℝ) = (2 ^ (E - R) : ℝ) * (k : ℝ) := by
      rw [div_eq_iff (by positivity)] at hreal; linarith
    have hAz : A = (2 : ℤ) ^ (E - R) * k := by exact_mod_cast hA_eq
    exact hndvd ⟨k, hAz⟩
  have hζ_pow : ζ ^ (2 ^ (E - R)) = 1 := by
    dsimp [ζ, eTorus]
    rw [← Complex.exp_nat_mul]
    have h2c : (2 : ℂ) ^ (E - R) ≠ 0 := pow_ne_zero _ (by norm_num)
    have : ((2 ^ (E - R) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((A : ℝ) / (2 ^ (E - R) : ℝ) : ℝ) : ℂ)) =
        (A : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [h2c]
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]

/-- Exact 2-adic valuation non-divisibility for strictly increasing exponents `R + 1 ≤ n 0 < ... < n (m-1) ≤ E`. -/
private lemma zero_collision_val_not_dvd (E R m : ℕ) (hRE : R < E) (hm : 1 ≤ m)
    (n : Fin m → ℕ) (hn_lo : R + 1 ≤ n ⟨0, by omega⟩) (hn_mono : StrictMono n)
    (hn_hi : ∀ i, n i ≤ E) (c : Fin m → ℤ) (hc_odd : ∀ i, Odd (c i))
    (ε : Fin m → ℤ) (hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) (hε_ne : ∃ i, ε i ≠ 0) :
    ¬ ((2 : ℤ) ^ (E - R) ∣ ∑ i : Fin m, ε i * c i * (2 : ℤ) ^ (E - n i)) := by
  set S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => ε i ≠ 0)
  have hS_ne : S.Nonempty := by
    rcases hε_ne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  set iStar := S.max' hS_ne
  have hiStar_mem : iStar ∈ S := Finset.max'_mem S hS_ne
  have hiStar_ne : ε iStar ≠ 0 := (Finset.mem_filter.mp hiStar_mem).2
  have hn_ge : R + 1 ≤ n iStar := by
    have h0 : (⟨0, by omega⟩ : Fin m) ≤ iStar := Nat.zero_le iStar.val
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; exact hn_lo
    · exact le_trans hn_lo (le_of_lt (hn_mono h))
  have hle_ER : E - n iStar + 1 ≤ E - R := by
    have := hn_hi iStar; omega
  intro hdvd
  have hdvd_k : (2 : ℤ) ^ (E - n iStar + 1) ∣ ∑ i : Fin m, ε i * c i * (2 : ℤ) ^ (E - n i) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hle_ER) hdvd
  have hsum_eq : ∑ i : Fin m, ε i * c i * (2 : ℤ) ^ (E - n i) =
      ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) +
      ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ iStar)).symm
  have hrest_dvd : (2 : ℤ) ^ (E - n iStar + 1) ∣
      ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hine : i ≠ iStar := (Finset.mem_erase.mp hi).1
    by_cases hεi : ε i = 0
    · rw [hεi, zero_mul, zero_mul]; exact dvd_zero _
    · have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hεi⟩
      have hile : i ≤ iStar := Finset.le_max' S i himem
      have hilt : i < iStar := lt_of_le_of_ne hile hine
      have hnlt : n i < n iStar := hn_mono hilt
      have hexp : E - n iStar + 1 ≤ E - n i := by have := hn_hi iStar; omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hexp) _
  rw [hsum_eq] at hdvd_k
  have hlead_dvd : (2 : ℤ) ^ (E - n iStar + 1) ∣ ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) := by
    have : ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) =
        (ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) +
          ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i)) -
        ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i) := by ring
    rw [this]; exact dvd_sub hdvd_k hrest_dvd
  rw [pow_succ] at hlead_dvd
  have h2dvd : (2 : ℤ) ∣ ε iStar * c iStar := by
    have hpos : (2 : ℤ) ^ (E - n iStar) ≠ 0 := by positivity
    rcases hlead_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply mul_right_cancel₀ hpos
    linarith
  have hodd_prod : Odd (ε iStar * c iStar) := by
    rcases hε iStar with h1 | h0 | h2
    · rw [h1, neg_one_mul]; exact Odd.neg (hc_odd iStar)
    · exact absurd h0 hiStar_ne
    · rw [h2, one_mul]; exact hc_odd iStar
  rcases hodd_prod with ⟨u, hu⟩
  rcases h2dvd with ⟨v, hv⟩
  omega

/-- Upgraded AM-GM zero-penalty contraction base `ρ_eff = √(1 - p_c^4)`. -/
noncomputable def rhoEff : ℝ := Real.sqrt (1 - pCrit ^ 4)

/-- Upgraded AM-GM ballot survival DP replacing `3/4` with `1/√2`. -/
noncomputable def ballotSurvAMGM : ℕ → ℝ → ℝ
  | 0, w => if -thetaLog < w then 1 else 0
  | k + 1, w =>
    if -thetaLog < w then
      ∑' b : ℕ, pmfNegBin2 pCrit b *
        (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
        ballotSurvAMGM k (w + (b : ℝ) - 2 * thetaLog)
    else 0

private lemma pCrit_brackets_local : (41 / 65 : ℝ) < pCrit ∧ pCrit < 53 / 84 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · have hpow : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 65 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold pCrit; rw [div_lt_div_iff₀ (by norm_num) hlog3_pos]; push_cast at hlog; linarith
  · have hpow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold pCrit; rw [div_lt_div_iff₀ hlog3_pos (by norm_num)]; push_cast at hlog; linarith

private lemma thetaLog_brackets_local : (84 / 53 : ℝ) < thetaLog ∧ thetaLog < 65 / 41 := by
  have ⟨h1, h2⟩ := pCrit_brackets_local
  have hmul : thetaLog * pCrit = 1 := by
    unfold thetaLog pCrit
    have h2' : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h3' : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [h2', h3']
  constructor <;> nlinarith

private lemma rhoAMGM_lt_rhoEff :
    1 - (1 - 1 / Real.sqrt 2) * q3Crit < rhoEff ∧ (917 / 1000 : ℝ) < rhoEff ∧ rhoEff < 918 / 1000 := by
  have ⟨hp1, hp2⟩ := pCrit_brackets_local
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_lt : Real.sqrt 2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv_sq2 : 1 / Real.sqrt 2 < 7072 / 10000 := by
    rw [div_lt_iff₀ hsq2_pos]; nlinarith
  have hq3_gt : (293 / 1000 : ℝ) < q3Crit := by
    unfold q3Crit; nlinarith [sq_nonneg pCrit]
  have hp4_lt : pCrit ^ 4 < (53 / 84 : ℝ) ^ 4 := pow_lt_pow_left₀ hp2 (by linarith) (by norm_num)
  have hp4_gt : (41 / 65 : ℝ) ^ 4 < pCrit ^ 4 := pow_lt_pow_left₀ hp1 (by norm_num) (by norm_num)
  have hrho_gt : (917 / 1000 : ℝ) < rhoEff := by
    unfold rhoEff; rw [Real.lt_sqrt (by norm_num)]; norm_num at hp4_lt; linarith
  have hrho_lt : rhoEff < 918 / 1000 := by
    unfold rhoEff; rw [Real.sqrt_lt' (by norm_num)]; norm_num at hp4_gt; linarith
  refine ⟨by nlinarith, hrho_gt, hrho_lt⟩

private lemma tsum_choose_pow_eq (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ => ((Nat.choose (k + m) m : ℕ) : ℝ) * x ^ k) ∧
    (∑' k : ℕ, ((Nat.choose (k + m) m : ℕ) : ℝ) * x ^ k) = (1 - x)⁻¹ ^ (m + 1) := by
  induction m with
  | zero =>
    have hg := summable_geometric_of_lt_one hx0 hx1
    simpa [tsum_geometric_of_lt_one hx0 hx1] using hg
  | succ d ih =>
    have hg := summable_geometric_of_lt_one hx0 hx1
    have hnn_d : ∀ k, 0 ≤ ((Nat.choose (k + d) d : ℕ) : ℝ) * x ^ k := fun _ => by positivity
    have hnn_g : ∀ k, 0 ≤ x ^ k := fun _ => by positivity
    have hhockey : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), Nat.choose (i + d) d = Nat.choose (n + (d + 1)) (d + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, iht]
        have h1 : t + 1 + (d + 1) = (t + (d + 1)) + 1 := by omega
        have h2 : t + 1 + d = t + (d + 1) := by omega
        rw [h1, h2, Nat.choose_succ_succ, add_comm]
    have hconv : ∀ n : ℕ,
        ∑ i ∈ Finset.range (n + 1), (((Nat.choose (i + d) d : ℕ) : ℝ) * x ^ i) * (x ^ (n - i)) =
          ((Nat.choose (n + (d + 1)) (d + 1) : ℕ) : ℝ) * x ^ n := by
      intro n
      have hpow : ∀ i ∈ Finset.range (n + 1),
          (((Nat.choose (i + d) d : ℕ) : ℝ) * x ^ i) * x ^ (n - i) =
            ((Nat.choose (i + d) d : ℕ) : ℝ) * x ^ n := by
        intro i hi
        have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hile]
      rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
      congr 1; exact_mod_cast hhockey n
    have hsum_norm_d : Summable (fun k => ‖((Nat.choose (k + d) d : ℕ) : ℝ) * x ^ k‖) := by
      simpa [Real.norm_of_nonneg (hnn_d _)] using ih.1
    have hsum_norm_g : Summable (fun k => ‖x ^ k‖) := by
      simpa [Real.norm_of_nonneg (hnn_g _)] using hg
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hsum_norm_d hsum_norm_g
    simp_rw [hconv] at hcauchy
    refine ⟨hcauchy.summable, ?_⟩
    rw [hcauchy.tsum_eq, ih.2, tsum_geometric_of_lt_one hx0 hx1, ← pow_succ]

private lemma pmfNegBin2_sum_one :
    Summable (pmfNegBin2 pCrit) ∧ ∑' b : ℕ, pmfNegBin2 pCrit b = 1 := by
  have ⟨hp1, hp2⟩ := pCrit_brackets_local
  have hp_pos : 0 < pCrit := by linarith
  have hq_pos : 0 < 1 - pCrit := by linarith
  have hq_lt1 : 1 - pCrit < 1 := by linarith
  have ⟨hsum1, htsum1⟩ := tsum_choose_pow_eq 1 hq_pos.le hq_lt1
  have hshift_pmf : (fun k : ℕ => pmfNegBin2 pCrit (k + 2)) =
      fun k : ℕ => pCrit ^ 2 * (((Nat.choose (k + 1) 1 : ℕ) : ℝ) * (1 - pCrit) ^ k) := by
    ext k; unfold pmfNegBin2
    simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_one_right]
    have : k + 2 - 1 = k + 1 := by omega
    rw [this]; ring
  have hsum_shift : Summable (fun k : ℕ => pmfNegBin2 pCrit (k + 2)) := by
    rw [hshift_pmf]; exact hsum1.mul_left _
  have hsum : Summable (pmfNegBin2 pCrit) := (summable_nat_add_iff 2).mp hsum_shift
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, pmfNegBin2 pCrit i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; unfold pmfNegBin2; simp
  rw [h01, zero_add, hshift_pmf, tsum_mul_left, htsum1]
  have hsub_eq : 1 - (1 - pCrit) = pCrit := by ring
  rw [hsub_eq, show (1 + 1 : ℕ) = 2 by rfl, ← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow]

private lemma pmfNegBin2_nonneg (b : ℕ) : 0 ≤ pmfNegBin2 pCrit b := by
  unfold pmfNegBin2; split_ifs
  · exact le_rfl
  · have ⟨hp1, hp2⟩ := pCrit_brackets_local
    have hp0 : 0 ≤ pCrit := by linarith
    have hq0 : 0 ≤ 1 - pCrit := by linarith
    positivity

private lemma ballotSurvAMGM_nonneg (k : ℕ) (w : ℝ) : 0 ≤ ballotSurvAMGM k w := by
  induction k generalizing w with
  | zero => unfold ballotSurvAMGM; split_ifs <;> norm_num
  | succ m ih =>
    unfold ballotSurvAMGM; split_ifs
    · apply tsum_nonneg; intro b
      exact mul_nonneg (mul_nonneg (pmfNegBin2_nonneg b) (by split_ifs <;> positivity)) (ih _)
    · exact le_rfl

private lemma ballotSurvAMGM_le_one (k : ℕ) (w : ℝ) : ballotSurvAMGM k w ≤ 1 := by
  induction k generalizing w with
  | zero => unfold ballotSurvAMGM; split_ifs <;> norm_num
  | succ m ih =>
    unfold ballotSurvAMGM; split_ifs
    · have ⟨hsum, htsum⟩ := pmfNegBin2_sum_one
      have hle : ∀ b : ℕ, pmfNegBin2 pCrit b *
          (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
          ballotSurvAMGM m (w + (b : ℝ) - 2 * thetaLog) ≤ pmfNegBin2 pCrit b := by
        intro b
        have hfac_le : (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) ≤ 1 := by
          split_ifs
          · rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
            exact Real.one_le_sqrt.mpr (by norm_num)
          · exact le_rfl
        calc _ ≤ pmfNegBin2 pCrit b * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfac_le (pmfNegBin2_nonneg b)) (ih _)
                (ballotSurvAMGM_nonneg _ _) (mul_nonneg (pmfNegBin2_nonneg b) zero_le_one)
          _ = pmfNegBin2 pCrit b := by ring
      have hnn : ∀ b : ℕ, 0 ≤ pmfNegBin2 pCrit b *
          (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
          ballotSurvAMGM m (w + (b : ℝ) - 2 * thetaLog) := fun b =>
        mul_nonneg (mul_nonneg (pmfNegBin2_nonneg b) (by split_ifs <;> positivity))
          (ballotSurvAMGM_nonneg _ _)
      have hsum_l := Summable.of_nonneg_of_le hnn hle hsum
      calc _ ≤ ∑' b : ℕ, pmfNegBin2 pCrit b := hsum_l.tsum_le_tsum hle hsum
        _ = 1 := htsum
    · norm_num

private lemma ballotSurvAMGM_le_rhoEff_zpow (k : ℕ) :
    ∀ w : ℝ, ballotSurvAMGM k w ≤ rhoEff ^ ((k : ℤ) - 1) := by
  have ⟨hrho_amgm, hrho_lo, hrho_hi⟩ := rhoAMGM_lt_rhoEff
  have hrho_pos : 0 < rhoEff := by linarith
  have hrho_sq : 1 - pCrit ^ 4 = rhoEff ^ 2 := by
    have ⟨hp1, hp2⟩ := pCrit_brackets_local
    have hp4 : pCrit ^ 4 < 1 := by
      have := pow_lt_pow_left₀ hp2 (by linarith) (by norm_num : 4 ≠ 0); norm_num at this; linarith
    unfold rhoEff; exact (Real.sq_sqrt (by linarith)).symm
  have ⟨hsum_pmf, htsum_pmf⟩ := pmfNegBin2_sum_one
  have hpmf_nn : ∀ b : ℕ, 0 ≤ pmfNegBin2 pCrit b := pmfNegBin2_nonneg
  have hpmf3 : pmfNegBin2 pCrit 3 = q3Crit := by
    unfold pmfNegBin2 q3Crit; simp
  have hpmf2 : pmfNegBin2 pCrit 2 = pCrit ^ 2 := by
    unfold pmfNegBin2; simp
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro w
    match n with
    | 0 =>
      have h1 : (1 : ℝ) ≤ rhoEff ^ (-(1 : ℤ)) := by
        rw [zpow_neg_one, one_le_inv₀ hrho_pos]; linarith
      exact le_trans (ballotSurvAMGM_le_one 0 w) h1
    | 1 =>
      simpa using ballotSurvAMGM_le_one 1 w
    | m + 2 =>
      unfold ballotSurvAMGM
      split_ifs with hw
      · by_cases hsafe : thetaLog - 1 ≤ w
        · have hC_nn : 0 ≤ rhoEff ^ (((m + 1 : ℕ) : ℤ) - 1) := zpow_nonneg hrho_pos.le _
          have hle : ∀ b : ℕ, pmfNegBin2 pCrit b *
              (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
              ballotSurvAMGM (m + 1) (w + (b : ℝ) - 2 * thetaLog) ≤
              (pmfNegBin2 pCrit b * (if b = 3 then (1 / Real.sqrt 2 : ℝ) else 1)) *
                rhoEff ^ (((m + 1 : ℕ) : ℤ) - 1) := by
            intro b
            have hfac_eq : (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) =
                (if b = 3 then (1 / Real.sqrt 2 : ℝ) else 1) := by simp [hsafe]
            rw [hfac_eq]
            exact mul_le_mul_of_nonneg_left (ih (m + 1) (by omega) _)
              (mul_nonneg (hpmf_nn b) (by split_ifs <;> positivity))
          have hnn : ∀ b : ℕ, 0 ≤ pmfNegBin2 pCrit b *
              (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
              ballotSurvAMGM (m + 1) (w + (b : ℝ) - 2 * thetaLog) := fun b =>
            mul_nonneg (mul_nonneg (hpmf_nn b) (by split_ifs <;> positivity)) (ballotSurvAMGM_nonneg _ _)
          have hfn_eq : (fun b : ℕ => pmfNegBin2 pCrit b * (if b = 3 then (1 / Real.sqrt 2 : ℝ) else 1)) =
              fun b : ℕ => pmfNegBin2 pCrit b -
                (if b = 3 then pmfNegBin2 pCrit 3 * (1 - 1 / Real.sqrt 2) else 0) := by
            ext b; split_ifs with hb
            · subst hb; ring
            · ring
          have hsum_pt : Summable (fun b : ℕ => if b = 3 then pmfNegBin2 pCrit 3 * (1 - 1 / Real.sqrt 2) else 0) :=
            summable_of_ne_finset_zero (s := {3}) (fun b hb => by
              have hne : b ≠ 3 := fun h => hb (Finset.mem_singleton.mpr h)
              simp [hne])
          have hsum_r0 : Summable (fun b : ℕ => pmfNegBin2 pCrit b * (if b = 3 then (1 / Real.sqrt 2 : ℝ) else 1)) := by
            rw [hfn_eq]; exact hsum_pmf.sub hsum_pt
          have hsum_r := hsum_r0.mul_right (rhoEff ^ (((m + 1 : ℕ) : ℤ) - 1))
          have hsum_l := Summable.of_nonneg_of_le hnn hle hsum_r
          have htsum_r0 : ∑' b : ℕ, pmfNegBin2 pCrit b * (if b = 3 then (1 / Real.sqrt 2 : ℝ) else 1) =
              1 - (1 - 1 / Real.sqrt 2) * q3Crit := by
            rw [hfn_eq, hsum_pmf.tsum_sub hsum_pt, htsum_pmf, tsum_ite_eq, hpmf3]; ring
          calc _ ≤ ∑' b : ℕ, (pmfNegBin2 pCrit b * (if b = 3 then (1 / Real.sqrt 2 : ℝ) else 1)) *
                  rhoEff ^ (((m + 1 : ℕ) : ℤ) - 1) := hsum_l.tsum_le_tsum hle hsum_r
            _ = (1 - (1 - 1 / Real.sqrt 2) * q3Crit) * rhoEff ^ (((m + 1 : ℕ) : ℤ) - 1) := by
                rw [tsum_mul_right, htsum_r0]
            _ ≤ rhoEff * rhoEff ^ (((m + 1 : ℕ) : ℤ) - 1) :=
                mul_le_mul_of_nonneg_right hrho_amgm.le hC_nn
            _ = rhoEff ^ (((m + 2 : ℕ) : ℤ) - 1) := by
                rw [← zpow_one_add₀ hrho_pos.ne']; congr 1; push_cast; ring
        · have hC_nn : 0 ≤ rhoEff ^ ((m : ℤ) - 1) := zpow_nonneg hrho_pos.le _
          have hkill22 : ballotSurvAMGM (m + 1) (w + (2 : ℝ) - 2 * thetaLog) ≤
              (1 - pCrit ^ 2) * rhoEff ^ ((m : ℤ) - 1) := by
            unfold ballotSurvAMGM
            split_ifs with hw2
            · have hdead : ¬ (-thetaLog < w + (2 : ℝ) - 2 * thetaLog + (2 : ℝ) - 2 * thetaLog) := by
                have ⟨hth1, _⟩ := thetaLog_brackets_local; linarith
              have hle2 : ∀ b₂ : ℕ, pmfNegBin2 pCrit b₂ *
                  (if b₂ = 3 ∧ thetaLog - 1 ≤ w + (2 : ℝ) - 2 * thetaLog then (1 / Real.sqrt 2 : ℝ) else 1) *
                  ballotSurvAMGM m (w + (2 : ℝ) - 2 * thetaLog + (b₂ : ℝ) - 2 * thetaLog) ≤
                  (pmfNegBin2 pCrit b₂ - if b₂ = 2 then pmfNegBin2 pCrit 2 else 0) * rhoEff ^ ((m : ℤ) - 1) := by
                intro b₂
                by_cases hb2 : b₂ = 2
                · subst hb2
                  have hzero : ballotSurvAMGM m (w + (2 : ℝ) - 2 * thetaLog + (2 : ℝ) - 2 * thetaLog) = 0 := by
                    cases m with
                    | zero => unfold ballotSurvAMGM; simp [hdead]
                    | succ r => unfold ballotSurvAMGM; simp [hdead]
                  have hsub0 : pmfNegBin2 pCrit 2 - (if (2 : ℕ) = 2 then pmfNegBin2 pCrit 2 else 0) = 0 := by simp
                  rw [hsub0, zero_mul]
                  simp [hzero]
                · simp only [hb2, ↓reduceIte, sub_zero]
                  have hfac_le : (if b₂ = 3 ∧ thetaLog - 1 ≤ w + (2 : ℝ) - 2 * thetaLog then (1 / Real.sqrt 2 : ℝ) else 1) ≤ 1 := by
                    split_ifs
                    · rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.one_le_sqrt.mpr (by norm_num)
                    · exact le_rfl
                  calc _ ≤ (pmfNegBin2 pCrit b₂ * 1) * rhoEff ^ ((m : ℤ) - 1) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hfac_le (hpmf_nn b₂)) (ih m (by omega) _)
                          (ballotSurvAMGM_nonneg _ _) (mul_nonneg (hpmf_nn b₂) zero_le_one)
                    _ = pmfNegBin2 pCrit b₂ * rhoEff ^ ((m : ℤ) - 1) := by ring
              have hnn2 : ∀ b₂ : ℕ, 0 ≤ pmfNegBin2 pCrit b₂ *
                  (if b₂ = 3 ∧ thetaLog - 1 ≤ w + (2 : ℝ) - 2 * thetaLog then (1 / Real.sqrt 2 : ℝ) else 1) *
                  ballotSurvAMGM m (w + (2 : ℝ) - 2 * thetaLog + (b₂ : ℝ) - 2 * thetaLog) := fun b₂ =>
                mul_nonneg (mul_nonneg (hpmf_nn b₂) (by split_ifs <;> positivity)) (ballotSurvAMGM_nonneg _ _)
              have hsum_pt2 : Summable (fun b₂ : ℕ => if b₂ = 2 then pmfNegBin2 pCrit 2 else 0) :=
                summable_of_ne_finset_zero (s := {2}) (fun b hb => by
                  have hne : b ≠ 2 := fun h => hb (Finset.mem_singleton.mpr h)
                  simp [hne])
              have hsum_r2 := (hsum_pmf.sub hsum_pt2).mul_right (rhoEff ^ ((m : ℤ) - 1))
              have hsum_l2 := Summable.of_nonneg_of_le hnn2 hle2 hsum_r2
              calc _ ≤ ∑' b₂ : ℕ, (pmfNegBin2 pCrit b₂ - if b₂ = 2 then pmfNegBin2 pCrit 2 else 0) *
                      rhoEff ^ ((m : ℤ) - 1) := hsum_l2.tsum_le_tsum hle2 hsum_r2
                _ = (∑' b₂ : ℕ, (pmfNegBin2 pCrit b₂ - if b₂ = 2 then pmfNegBin2 pCrit 2 else 0)) *
                      rhoEff ^ ((m : ℤ) - 1) := tsum_mul_right
                _ = (1 - pCrit ^ 2) * rhoEff ^ ((m : ℤ) - 1) := by
                    rw [hsum_pmf.tsum_sub hsum_pt2, htsum_pmf, tsum_ite_eq, hpmf2]
            · exact mul_nonneg (by have := pCrit_brackets_local; nlinarith) hC_nn
          have houter_le : ∀ b₁ : ℕ, pmfNegBin2 pCrit b₁ *
              (if b₁ = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
              ballotSurvAMGM (m + 1) (w + (b₁ : ℝ) - 2 * thetaLog) ≤
              (pmfNegBin2 pCrit b₁ * (if b₁ = 2 then 1 - pCrit ^ 2 else 1)) * rhoEff ^ ((m : ℤ) - 1) := by
            intro b₁
            have hfac1 : (if b₁ = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) = 1 := by
              simp [hsafe]
            rw [hfac1, mul_one]
            by_cases hb1 : b₁ = 2
            · subst hb1; simp only [↓reduceIte, mul_assoc]
              exact mul_le_mul_of_nonneg_left hkill22 (hpmf_nn 2)
            · simp only [hb1, ↓reduceIte, mul_one]
              have hih : ballotSurvAMGM (m + 1) (w + (b₁ : ℝ) - 2 * thetaLog) ≤ rhoEff ^ ((m : ℤ) - 1) := by
                have h1 := ih (m + 1) (by omega) (w + (b₁ : ℝ) - 2 * thetaLog)
                have hdec : rhoEff ^ (((m + 1 : ℕ) : ℤ) - 1) ≤ rhoEff ^ ((m : ℤ) - 1) := by
                  have : (((m + 1 : ℕ) : ℤ) - 1) = ((m : ℤ) - 1) + 1 := by push_cast; ring
                  rw [this, zpow_add_one₀ hrho_pos.ne']
                  exact mul_le_of_le_one_right hC_nn (by linarith)
                exact le_trans h1 hdec
              exact mul_le_mul_of_nonneg_left hih (hpmf_nn b₁)
          have houter_nn : ∀ b₁ : ℕ, 0 ≤ pmfNegBin2 pCrit b₁ *
              (if b₁ = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
              ballotSurvAMGM (m + 1) (w + (b₁ : ℝ) - 2 * thetaLog) := fun b₁ =>
            mul_nonneg (mul_nonneg (hpmf_nn b₁) (by split_ifs <;> positivity)) (ballotSurvAMGM_nonneg _ _)
          have houter_fn : (fun b₁ : ℕ => pmfNegBin2 pCrit b₁ * (if b₁ = 2 then 1 - pCrit ^ 2 else 1)) =
              fun b₁ : ℕ => pmfNegBin2 pCrit b₁ - (if b₁ = 2 then pCrit ^ 4 else 0) := by
            ext b₁; split_ifs with hb
            · subst hb; rw [hpmf2]; ring
            · ring
          have hsum_pt2 : Summable (fun b₁ : ℕ => if b₁ = 2 then pCrit ^ 4 else 0) :=
            summable_of_ne_finset_zero (s := {2}) (fun b hb => by
              have hne : b ≠ 2 := fun h => hb (Finset.mem_singleton.mpr h)
              simp [hne])
          have hsum_or0 : Summable (fun b₁ : ℕ => pmfNegBin2 pCrit b₁ * (if b₁ = 2 then 1 - pCrit ^ 2 else 1)) := by
            rw [houter_fn]; exact hsum_pmf.sub hsum_pt2
          have hsum_or := hsum_or0.mul_right (rhoEff ^ ((m : ℤ) - 1))
          have hsum_ol := Summable.of_nonneg_of_le houter_nn houter_le hsum_or
          calc _ ≤ ∑' b₁ : ℕ, (pmfNegBin2 pCrit b₁ * (if b₁ = 2 then 1 - pCrit ^ 2 else 1)) *
                  rhoEff ^ ((m : ℤ) - 1) := hsum_ol.tsum_le_tsum houter_le hsum_or
            _ = (1 - pCrit ^ 4) * rhoEff ^ ((m : ℤ) - 1) := by
                rw [tsum_mul_right, houter_fn, hsum_pmf.tsum_sub hsum_pt2, htsum_pmf, tsum_ite_eq]
            _ = rhoEff ^ 2 * rhoEff ^ ((m : ℤ) - 1) := by rw [hrho_sq]
            _ = rhoEff ^ (((m + 2 : ℕ) : ℤ) - 1) := by
                rw [← zpow_natCast rhoEff 2, ← zpow_add₀ hrho_pos.ne']; congr 1; push_cast; ring
      · exact zpow_nonneg hrho_pos.le _

/-- **Pillar 1, Bridge Lemma 3.2 (`theorem_zero_collision_odd_haar_amgm_product`).**
1. Exact zero-collision coset-Haar AM–GM product expectation: for EVERY `E > R ≥ 1`, EVERY `s`,
   EVERY `m ≥ 1`, EVERY strictly increasing `R + 1 ≤ n 0 < n 1 < ... < n (m-1) ≤ E`, and EVERY
   odd `c : Fin m → ℤ`:
   `(1 / 2^(E - R)) ∑_{z ∈ oddCoset E R s} ∏ |cos(π c_i z / 2^{n_i})| ≤ (1 / 2^(E - R)) ∑ ∏ (1/√2 + (1/(2√2)) cos(2π c_i z / 2^{n_i})) = (1 / √2)^m`.
   (Taking `R = 1, s = 1` recovers the exact `n_0 ≥ 2` odd-Haar theorem on `(ℤ / 2^E ℤ)^×`!)
2. Upgraded AM–GM zero-penalty ballot backward induction: `ballotSurvAMGM T w ≤ rhoEff ^ ((T : ℤ) - 1)`
   with `rhoEff = √(1 - p_c^4) < 0.918`! -/
private lemma finset_prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa := hf a (Finset.mem_cons_self a t)
    have hfga := hfg a (Finset.mem_cons_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

theorem theorem_zero_collision_odd_haar_amgm_product :
    (∀ (E R s m : ℕ), 1 ≤ R → R < E → 1 ≤ m →
      ∀ (n : Fin m → ℕ), (∀ h0 : 0 < m, R + 1 ≤ n ⟨0, h0⟩) → StrictMono n → (∀ i, n i ≤ E) →
      ∀ (c : Fin m → ℤ), (∀ i, Odd (c i)) →
      ((1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
        ∏ i : Fin m, |Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))| ≤
      (1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
        ∏ i : Fin m, (1 / Real.sqrt 2 +
          (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)))) ∧
      ((1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
        ∏ i : Fin m, (1 / Real.sqrt 2 +
          (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) =
        (1 / Real.sqrt 2) ^ m)) ∧
    (∀ (T : ℕ) (w : ℝ), ballotSurvAMGM T w ≤ rhoEff ^ ((T : ℤ) - 1)) := by
  refine ⟨?_, ballotSurvAMGM_le_rhoEff_zpow⟩
  intro E R s m _hR hRE hm n hn_lo_fn hn_mono hn_hi c hc_odd
  have hn_lo : R + 1 ≤ n ⟨0, by omega⟩ := hn_lo_fn (by omega)
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun z _ => ?_
    refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have h := theorem_amgm_degree1_cosine_majorant ((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))
    convert h using 2 <;> ring
  · let epsVal : Fin 3 → ℤ := ![0, 1, -1]
    let epsCoeff : Fin 3 → ℂ := ![(1 / Real.sqrt 2 : ℝ), (1 / (4 * Real.sqrt 2) : ℝ), (1 / (4 * Real.sqrt 2) : ℝ)]
    have hfac_eq : ∀ (z : ZMod (2 ^ E)) (i : Fin m),
        ((1 / Real.sqrt 2 +
          (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) : ℝ) : ℂ) =
        ∑ d : Fin 3, epsCoeff d * eTorus (((epsVal d * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) := by
      intro z i
      rw [Fin.sum_univ_three]
      dsimp [epsVal, epsCoeff]
      have h0 : (((0 * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) = 0 := by simp
      have h1 : (((1 * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) =
          (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ) := by
        have hpow : (2 ^ E : ℝ) = (2 ^ n i : ℝ) * (2 ^ (E - n i) : ℝ) := by
          rw [← pow_add, Nat.add_sub_cancel' (hn_hi i)]
        push_cast; rw [hpow]; field_simp [show (2 ^ n i : ℝ) ≠ 0 by positivity, show (2 ^ (E - n i) : ℝ) ≠ 0 by positivity]
      have h2 : (((-1 * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) =
          -((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) := by
        have hpow : (2 ^ E : ℝ) = (2 ^ n i : ℝ) * (2 ^ (E - n i) : ℝ) := by
          rw [← pow_add, Nat.add_sub_cancel' (hn_hi i)]
        push_cast; rw [hpow]; field_simp [show (2 ^ n i : ℝ) ≠ 0 by positivity, show (2 ^ (E - n i) : ℝ) ≠ 0 by positivity]
      rw [h0, h1, h2, eTorus_zero, mul_one]
      have hcos : eTorus ((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) +
          eTorus (-((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) =
          2 * (Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) : ℂ) := by
        unfold eTorus
        set θ := 2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)
        have ha : 2 * (Real.pi : ℂ) * Complex.I * (((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ) : ℝ) : ℂ) =
            (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
        have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) : ℝ) : ℂ) =
            -((θ : ℂ) * Complex.I) := by dsimp [θ]; push_cast; ring
        rw [ha, hb, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
        have hinv : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)⁻¹ =
            Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
          apply inv_eq_of_mul_eq_one_right
          linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ) -
            Complex.sin (θ : ℂ) ^ 2 * Complex.I_sq
        rw [hinv, ← Complex.ofReal_cos]; ring
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h4 : (((1 / (4 * Real.sqrt 2) : ℝ) : ℂ)) = (1 : ℂ) / (4 * (Real.sqrt 2 : ℂ)) := by push_cast; rfl
      rw [h4]
      linear_combination ((1 : ℂ) / (4 * (Real.sqrt 2 : ℂ))) * (-hcos)
    have hC_eq : (((1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
          ∏ i : Fin m, (1 / Real.sqrt 2 +
            (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) : ℝ) : ℂ) =
        (((1 / Real.sqrt 2) ^ m : ℝ) : ℂ) := by
      have hcastL : (((1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
            ∏ i : Fin m, (1 / Real.sqrt 2 +
              (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) : ℝ) : ℂ) =
          (1 / (2 ^ (E - R) : ℂ)) * ∑ z ∈ oddCoset E R s,
            ∏ i : Fin m, ((1 / Real.sqrt 2 +
              (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
          Complex.ofReal_ofNat, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun z _ => by rw [Complex.ofReal_prod]
      rw [hcastL]
      have hprod_exp : ∀ z ∈ oddCoset E R s,
          ∏ i : Fin m, ((1 / Real.sqrt 2 +
            (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) : ℝ) : ℂ) =
          ∑ f : Fin m → Fin 3, (∏ i : Fin m, epsCoeff (f i)) *
            eTorus (((∑ i : Fin m, epsVal (f i) * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) *
              (z.val : ℝ) / (2 ^ E : ℝ)) := by
        intro z _
        rw [Finset.prod_congr rfl (fun i _ => hfac_eq z i), Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        have hprod_e : ∀ (S : Finset (Fin m)) (g : Fin m → ℝ),
            ∏ i ∈ S, eTorus (g i) = eTorus (∑ i ∈ S, g i) := by
          intro S g
          induction S using Finset.cons_induction with
          | empty => simp [eTorus_zero]
          | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eTorus_add]
        rw [hprod_e]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]; push_cast; rfl
      rw [Finset.sum_congr rfl hprod_exp, Finset.sum_comm]
      have hterm : ∀ f : Fin m → Fin 3,
          ∑ z ∈ oddCoset E R s, (∏ i : Fin m, epsCoeff (f i)) *
            eTorus (((∑ i : Fin m, epsVal (f i) * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) *
              (z.val : ℝ) / (2 ^ E : ℝ)) =
          if f = (fun _ => 0) then ((2 ^ (E - R) : ℕ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m) else 0 := by
        intro f
        rw [← Finset.mul_sum]
        by_cases hf0 : f = fun _ => 0
        · subst hf0
          simp only [↓reduceIte, epsVal, epsCoeff, Matrix.cons_val_zero, zero_mul,
            Finset.sum_const_zero, Int.cast_zero, zero_div, eTorus_zero, Finset.sum_const,
            oddCoset_card E R s (le_of_lt hRE), nsmul_eq_mul, mul_one, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          ring
        · simp only [hf0, ↓reduceIte]
          have hex : ∃ i, epsVal (f i) ≠ 0 := by
            have ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
              by_contra hall
              apply hf0; funext j
              by_contra hne; exact hall ⟨j, hne⟩
            refine ⟨i, ?_⟩
            generalize hfi : f i = d
            fin_cases d
            · exact absurd hfi hi
            · simp [epsVal]
            · simp [epsVal]
          have hε : ∀ i, epsVal (f i) = -1 ∨ epsVal (f i) = 0 ∨ epsVal (f i) = 1 := by
            intro i; generalize f i = d; fin_cases d <;> simp [epsVal]
          have hndvd := zero_collision_val_not_dvd E R m hRE hm n hn_lo hn_mono hn_hi c hc_odd
            (fun i => epsVal (f i)) hε hex
          rw [oddCoset_char_sum_eq_zero E R s (le_of_lt hRE) _ hndvd, mul_zero]
      rw [Finset.sum_congr rfl (fun f _ => hterm f), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hne : (2 : ℂ) ^ (E - R) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast; field_simp [hne]
    have hre := congrArg Complex.re hC_eq
    rw [Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre

/-! ### Section 3: Bridge Lemma 3.3 (`theorem_negbin_linear_chernoff_tail`) -/

/-- Cramér rate function `I_{p_c}(r) = (r - 1) ln((r - 1)/q_c) - r ln r - ln p_c` for `Geom(p_c)` sums. -/
noncomputable def cramerRatePc (r : ℝ) : ℝ :=
  (r - 1) * Real.log ((r - 1) / q_c) - r * Real.log r - Real.log p_c

/-- Exact PMF of the sum `S_pre` of `N` i.i.d. `Geom(p_c)` variables (`P(S_pre = s)`). -/
noncomputable def negBinSumPMF (N s : ℕ) : ℝ :=
  if N ≤ s then ((Nat.choose (s - 1) (N - 1) : ℕ) : ℝ) * p_c ^ N * q_c ^ (s - N) else 0

/-- **Pillar 1, Bridge Lemma 3.3 (`theorem_negbin_linear_chernoff_tail`).**
For EVERY `N ≥ 1` and EVERY `B : ℕ` with `(N : ℝ) / p_c < (B : ℝ)`, setting `r := (B : ℝ) / (N : ℝ)`:
1. Exact PMF normalization `∑' s, negBinSumPMF N s = 1`;
2. Exact linear-weighted saddlepoint Chernoff tail bound (with constant **exactly `1`**!):
   `∑' s : ℕ, (if B < s then (1 + (s : ℝ)) * negBinSumPMF N s else 0) ≤ (1 + (B : ℝ)) * Real.exp (-(N : ℝ) * cramerRatePc r)`. -/
theorem theorem_negbin_linear_chernoff_tail (N B : ℕ) (hN : 1 ≤ N)
    (hB : (N : ℝ) / p_c < (B : ℝ)) :
    let r := (B : ℝ) / (N : ℝ)
    (Summable (negBinSumPMF N) ∧ ∑' s : ℕ, negBinSumPMF N s = 1) ∧
    (Summable (fun s : ℕ => if B < s then (1 + (s : ℝ)) * negBinSumPMF N s else 0) ∧
      (∑' s : ℕ, if B < s then (1 + (s : ℝ)) * negBinSumPMF N s else 0) ≤
        (1 + (B : ℝ)) * Real.exp (-(N : ℝ) * cramerRatePc r)) := by
  intro r
  have hp_lo : (41 / 65 : ℝ) < p_c := by
    have := pCrit_brackets_local.1; simpa [pCrit, p_c] using this
  have hp_hi : p_c < 53 / 84 := by
    have := pCrit_brackets_local.2; simpa [pCrit, p_c] using this
  have hp_pos : 0 < p_c := by linarith
  have hq_pos : 0 < q_c := by unfold q_c; linarith
  have hq_lt1 : q_c < 1 := by unfold q_c; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr_gt : 1 / p_c < r := by
    dsimp [r]; rw [div_lt_div_iff₀ hp_pos hN_pos]
    have hmul := (div_lt_iff₀ hp_pos).mp hB; linarith
  have hr_gt1 : 1 < r := by
    have : 1 < 1 / p_c := by rw [one_lt_div hp_pos]; linarith
    linarith
  have hx0 : 0 < 1 - 1 / r := by rw [sub_pos, div_lt_one (by linarith)]; exact hr_gt1
  have hx1 : 1 - 1 / r < 1 := by linarith [div_pos zero_lt_one (by linarith : 0 < r)]
  -- Part 1: exact normalization `∑' s, negBinSumPMF N s = 1`
  have hpmf_shift : (fun k : ℕ => negBinSumPMF N (k + N)) =
      fun k : ℕ => p_c ^ N * (((Nat.choose (k + (N - 1)) (N - 1) : ℕ) : ℝ) * q_c ^ k) := by
    ext k; unfold negBinSumPMF
    simp only [show N ≤ k + N by omega, ↓reduceIte, show k + N - 1 = k + (N - 1) by omega,
      show k + N - N = k by omega]; ring
  have ⟨hsum_q, htsum_q⟩ := tsum_choose_pow_eq (N - 1) hq_pos.le hq_lt1
  have hsum_pmf_shift : Summable (fun k : ℕ => negBinSumPMF N (k + N)) := by
    rw [hpmf_shift]; exact hsum_q.mul_left _
  have hsum_pmf : Summable (negBinSumPMF N) := (summable_nat_add_iff N).mp hsum_pmf_shift
  have htsum_pmf : ∑' s : ℕ, negBinSumPMF N s = 1 := by
    rw [← hsum_pmf.sum_add_tsum_nat_add N]
    have h0 : ∑ s ∈ Finset.range N, negBinSumPMF N s = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hnot : ¬ (N ≤ s) := by have := Finset.mem_range.mp hs; omega
      unfold negBinSumPMF; simp [hnot]
    rw [h0, zero_add, hpmf_shift, tsum_mul_left, htsum_q, Nat.sub_add_cancel hN]
    have h1q : 1 - q_c = p_c := by unfold q_c; ring
    rw [h1q, ← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow]
  -- Part 2: saddlepoint `e^θ = (1 - 1/r) / q_c > 1` (`θ > 0`)
  set et : ℝ := (1 - 1 / r) / q_c
  have het_gt1 : 1 < et := by
    dsimp [et]; rw [one_lt_div hq_pos]
    have h1 : 1 / r < p_c := by rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hp_pos] at hr_gt; linarith
    unfold q_c; linarith
  have het_pos : 0 < et := by linarith
  have hqet : q_c * et = 1 - 1 / r := by dsimp [et]; field_simp [hq_pos.ne']
  have h1mqet : 1 - q_c * et = 1 / r := by rw [hqet]; ring
  -- Exact identity: `(p_c * et / (1 - q_c * et))^N * et^(-B) = exp(-N * cramerRatePc r)`
  have hexp_id : (p_c * et / (1 - q_c * et)) ^ N * (et ^ B)⁻¹ =
      Real.exp (-(N : ℝ) * cramerRatePc r) := by
    have hbase : p_c * et / (1 - q_c * et) = p_c * (r - 1) / q_c := by
      rw [h1mqet]; dsimp [et]; field_simp [hq_pos.ne', (by linarith : r ≠ 0)]
    have het_eq : et = (r - 1) / (r * q_c) := by
      dsimp [et]; field_simp [hq_pos.ne', (by linarith : r ≠ 0)]
    have hposL : 0 < (p_c * et / (1 - q_c * et)) ^ N * (et ^ B)⁻¹ := by
      rw [hbase]; positivity
    rw [← Real.exp_log hposL]
    congr 1
    rw [Real.log_mul (by rw [hbase]; positivity) (by positivity), Real.log_inv,
      Real.log_pow, Real.log_pow, hbase, het_eq]
    have hB_eq : (B : ℝ) = (N : ℝ) * r := by dsimp [r]; field_simp [hN_pos.ne']
    rw [hB_eq]
    have hr1 : 0 < r - 1 := by linarith
    have hr0 : 0 < r := by linarith
    rw [Real.log_div (by positivity) hq_pos.ne', Real.log_mul hp_pos.ne' hr1.ne',
      Real.log_div hr1.ne' (by positivity), Real.log_mul hr0.ne' hq_pos.ne']
    unfold cramerRatePc
    rw [Real.log_div hr1.ne' hq_pos.ne']
    ring
  -- Summability & exact value of `∑' s, (1 + s) * negBinSumPMF N s * et^s`
  have ⟨hsum_x1, htsum_x1⟩ := tsum_choose_pow_eq (N - 1) hx0.le hx1
  have ⟨hsum_x2, htsum_x2⟩ := tsum_choose_pow_eq N hx0.le hx1
  let maj : ℕ → ℝ := fun s => (1 + (s : ℝ)) * negBinSumPMF N s * (et ^ s * (et ^ B)⁻¹)
  have hmaj_shift : (fun k : ℕ => maj (k + N)) =
      fun k : ℕ => ((p_c * et) ^ N * (et ^ B)⁻¹) *
        ((((Nat.choose (k + (N - 1)) (N - 1) : ℕ) : ℝ) * (1 - 1 / r) ^ k) +
          (N : ℝ) * (((Nat.choose (k + N) N : ℕ) : ℝ) * (1 - 1 / r) ^ k)) := by
    ext k
    dsimp [maj]; unfold negBinSumPMF
    simp only [show N ≤ k + N by omega, ↓reduceIte, show k + N - 1 = k + (N - 1) by omega,
      show k + N - N = k by omega]
    have hchoose : ((k + N : ℕ) : ℝ) * ((Nat.choose (k + (N - 1)) (N - 1) : ℕ) : ℝ) =
        (N : ℝ) * ((Nat.choose (k + N) N : ℕ) : ℝ) := by
      have hnat : (k + N) * Nat.choose (k + (N - 1)) (N - 1) = N * Nat.choose (k + N) N := by
        have h1 := Nat.add_one_mul_choose_eq (k + (N - 1)) (N - 1)
        have ha : k + (N - 1) + 1 = k + N := by omega
        have hb : N - 1 + 1 = N := by omega
        rw [ha, hb] at h1; linarith
      exact_mod_cast hnat
    have hq_et_pow : q_c ^ k * et ^ (k + N) = (1 - 1 / r) ^ k * et ^ N := by
      rw [pow_add, ← mul_assoc, ← mul_pow, hqet]
    calc (1 + ((k + N : ℕ) : ℝ)) * (((Nat.choose (k + (N - 1)) (N - 1) : ℕ) : ℝ) * p_c ^ N * q_c ^ k) *
            (et ^ (k + N) * (et ^ B)⁻¹)
        = (p_c ^ N * (q_c ^ k * et ^ (k + N)) * (et ^ B)⁻¹) *
            (((Nat.choose (k + (N - 1)) (N - 1) : ℕ) : ℝ) +
              ((k + N : ℕ) : ℝ) * ((Nat.choose (k + (N - 1)) (N - 1) : ℕ) : ℝ)) := by ring
      _ = ((p_c * et) ^ N * (et ^ B)⁻¹) *
            ((((Nat.choose (k + (N - 1)) (N - 1) : ℕ) : ℝ) * (1 - 1 / r) ^ k) +
              (N : ℝ) * (((Nat.choose (k + N) N : ℕ) : ℝ) * (1 - 1 / r) ^ k)) := by
          rw [hq_et_pow, hchoose, mul_pow]; ring
  have hsum_maj_shift : Summable (fun k : ℕ => maj (k + N)) := by
    rw [hmaj_shift]; exact (hsum_x1.add (hsum_x2.mul_left (N : ℝ))).mul_left _
  have hsum_maj : Summable maj := (summable_nat_add_iff N).mp hsum_maj_shift
  have htsum_maj : ∑' s : ℕ, maj s = (1 + (B : ℝ)) * Real.exp (-(N : ℝ) * cramerRatePc r) := by
    rw [← hsum_maj.sum_add_tsum_nat_add N]
    have h0 : ∑ s ∈ Finset.range N, maj s = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hnot : ¬ (N ≤ s) := by have := Finset.mem_range.mp hs; omega
      dsimp [maj]; unfold negBinSumPMF; simp [hnot]
    rw [h0, zero_add, hmaj_shift, tsum_mul_left, hsum_x1.tsum_add (hsum_x2.mul_left _),
      tsum_mul_left, htsum_x1, htsum_x2, Nat.sub_add_cancel hN, ← hexp_id]
    have h1mx : 1 - (1 - 1 / r) = 1 / r := by ring
    have hinv_r : (1 / r)⁻¹ = r := by field_simp [(by linarith : r ≠ 0)]
    have hB_eq : (N : ℝ) * r = (B : ℝ) := by dsimp [r]; field_simp [hN_pos.ne']
    have hpow_fac : (p_c * et / (1 - q_c * et)) ^ N = (p_c * et) ^ N * r ^ N := by
      rw [h1mqet, div_eq_mul_inv, hinv_r, mul_pow]
    rw [h1mx, hinv_r, pow_succ, hpow_fac]
    calc (p_c * et) ^ N * (et ^ B)⁻¹ * (r ^ N + (N : ℝ) * (r ^ N * r))
        = (1 + (N : ℝ) * r) * ((p_c * et) ^ N * r ^ N * (et ^ B)⁻¹) := by ring
      _ = (1 + (B : ℝ)) * ((p_c * et) ^ N * r ^ N * (et ^ B)⁻¹) := by rw [hB_eq]
  -- Pointwise domination: `1_{B < s} * (1 + s) * pmf(s) ≤ maj(s)`
  have hpt_le : ∀ s : ℕ, (if B < s then (1 + (s : ℝ)) * negBinSumPMF N s else 0) ≤ maj s := by
    intro s
    have hpmf_nn : 0 ≤ negBinSumPMF N s := by unfold negBinSumPMF; split_ifs <;> positivity
    split_ifs with hs
    · dsimp [maj]
      have hge1 : 1 ≤ et ^ s * (et ^ B)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ het_gt1.le (le_of_lt hs)
      exact le_mul_of_one_le_right (mul_nonneg (by positivity) hpmf_nn) hge1
    · dsimp [maj]; positivity
  have hpt_nn : ∀ s : ℕ, 0 ≤ if B < s then (1 + (s : ℝ)) * negBinSumPMF N s else 0 := by
    intro s; split_ifs
    · have : 0 ≤ negBinSumPMF N s := by unfold negBinSumPMF; split_ifs <;> positivity
      positivity
    · rfl
  have hsum_tail := Summable.of_nonneg_of_le hpt_nn hpt_le hsum_maj
  refine ⟨⟨hsum_pmf, htsum_pmf⟩, ⟨hsum_tail, ?_⟩⟩
  rw [← htsum_maj]
  exact hsum_tail.tsum_le_tsum hpt_le hsum_maj

/-! ### Section 4: End-to-End Unconditional Short-Interval Mixing on `E_1(L)` -/

/-- Exact Terras carry polynomial `C(Z) = ∑_{i: Z_i = true} 3^{#true - 1 - #true(<i)} * 2^i`. -/
def carryTerras {L : ℕ} (Z : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if Z i = true then 3 ^ (countTrue Z - 1 - countTruePrefix Z i.val) * 2 ^ i.val else 0

/-- Post-horizon Terras residue `y_0(Z) = (C(Z) * 2^{-L}) mod 3^{#true(Z)} ∈ [0, 3^{#true(Z)})`. -/
def y0Terras {L : ℕ} (Z : Fin L → Bool) : ℕ :=
  ((carryTerras Z : ZMod (3 ^ countTrue Z)) * (((2 : ZMod (3 ^ countTrue Z))⁻¹) ^ L)).val

/-- Exact post-horizon Terras exceedance set `E_1(L) = ⨆_{K = K*(L)}^L E_K(L)`. -/
noncomputable def E1_set (L : ℕ) : Finset (Fin L → Bool) :=
  (Finset.Icc (K_star L) L).biUnion (EKL_set L)

/-- Total variation distance of `y_0(Z) mod 2^R` on `E_1(L)` from uniform on `ZMod (2^R)`. -/
noncomputable def TV_R_E1L (R L : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : ZMod (2 ^ R),
    |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
      ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)|

private lemma y0Terras_lt {L : ℕ} (Z : Fin L → Bool) : y0Terras Z < 3 ^ countTrue Z := by
  unfold y0Terras
  have hne : NeZero (3 ^ countTrue Z) := ⟨by positivity⟩
  exact ZMod.val_lt _

private lemma EKL_set_disjoint (L K₁ K₂ : ℕ) (hne : K₁ ≠ K₂) :
    Disjoint (EKL_set L K₁) (EKL_set L K₂) := by
  rw [Finset.disjoint_left]
  intro Z h1 h2
  unfold EKL_set at h1 h2
  have hc1 := (Finset.mem_filter.mp h1).2.1
  have hc2 := (Finset.mem_filter.mp h2).2.1
  exact hne (hc1.symm.trans hc2)

private lemma K_star_le_self (L : ℕ) : K_star L ≤ L := by
  unfold K_star
  apply Nat.ceil_le.mpr
  have hth : (1 : ℝ) < θ_c := by
    have h := thetaLog_brackets_local.1
    change (84 / 53 : ℝ) < θ_c at h; linarith
  by_cases hL : L = 0
  · subst hL; simp
  · have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

private lemma EKL_set_allTrue_mem (L : ℕ) : (fun _ : Fin L => true) ∈ EKL_set L L := by
  unfold EKL_set
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · unfold countTrue; simp
  · intro t
    have hcnt : countTruePrefix (fun _ : Fin L => true) (t.val + 1) = t.val + 1 := by
      unfold countTruePrefix
      have hfilt : (Finset.univ.filter (fun i : Fin L => i.val < t.val + 1 ∧ true = true)) =
          Finset.univ.filter (fun i : Fin L => i.val < t.val + 1) := by ext i; simp
      rw [hfilt]
      have hbij : (Finset.univ.filter (fun i : Fin L => i.val < t.val + 1)).card =
          (Finset.range (t.val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          have hklt := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcnt]
    have hp : p_c < 1 := by
      have h := pCrit_brackets_local.2; change p_c < 53 / 84 at h; linarith
    have htpos : (0 : ℝ) < (t.val : ℝ) + 1 := by positivity
    push_cast; nlinarith

private lemma E1_set_nonempty (L : ℕ) : (E1_set L).Nonempty := by
  refine ⟨fun _ => true, ?_⟩
  unfold E1_set
  rw [Finset.mem_biUnion]
  exact ⟨L, Finset.mem_Icc.mpr ⟨K_star_le_self L, le_rfl⟩, EKL_set_allTrue_mem L⟩

private lemma E1_set_card_eq (L : ℕ) :
    (E1_set L).card = ∑ K ∈ Finset.Icc (K_star L) L, (EKL_set L K).card := by
  unfold E1_set
  exact Finset.card_biUnion fun K₁ _ K₂ _ hne => EKL_set_disjoint L K₁ K₂ hne

private lemma E1_set_sum_eq {α : Type*} [AddCommMonoid α] (L : ℕ) (f : (Fin L → Bool) → α) :
    ∑ Z ∈ E1_set L, f Z = ∑ K ∈ Finset.Icc (K_star L) L, ∑ Z ∈ EKL_set L K, f Z := by
  unfold E1_set
  exact Finset.sum_biUnion fun K₁ _ K₂ _ hne => EKL_set_disjoint L K₁ K₂ hne

private lemma TV_R_E1L_le_one (R L : ℕ) : TV_R_E1L R L ≤ 1 := by
  have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
  have hcard_pos : (0 : ℝ) < ((E1_set L).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos (E1_set_nonempty L))
  have hsum_filt : ∑ r : ZMod (2 ^ R),
      (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) =
      ((E1_set L).card : ℝ) := by
    have hnat : ∑ r : ZMod (2 ^ R),
        ((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card = (E1_set L).card := by
      have hbi : (E1_set L) = (Finset.univ : Finset (ZMod (2 ^ R))).biUnion
          (fun r => (E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)) := by
        ext Z; simp
      conv_rhs => rw [hbi]
      symm
      exact Finset.card_biUnion fun r₁ _ r₂ _ hne => by
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro Z h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  unfold TV_R_E1L
  have htri : ∑ r : ZMod (2 ^ R),
      |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| ≤
      ∑ r : ZMod (2 ^ R),
        ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
          ((E1_set L).card : ℝ) + 1 / (2 ^ R : ℝ)) := by
    refine Finset.sum_le_sum fun r _ => ?_
    have ha : 0 ≤ (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ 1 / (2 ^ R : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith
  have hrhs : ∑ r : ZMod (2 ^ R),
      ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) + 1 / (2 ^ R : ℝ)) = 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hsum_filt, div_self hcard_pos.ne',
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have h2Rne : ((2 ^ R : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at h2Rne ⊢
    field_simp [h2Rne]; ring
  linarith

private lemma zmod_two_pow_orthogonality (R : ℕ) (r s : ZMod (2 ^ R)) :
    ∑ a ∈ Finset.range (2 ^ R), eTorus (((a : ℝ) * ((s.val : ℝ) - (r.val : ℝ))) / (2 ^ R : ℝ)) =
      if s = r then ((2 ^ R : ℕ) : ℂ) else 0 := by
  have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
  by_cases hsr : s = r
  · subst hsr
    simp only [sub_self, mul_zero, zero_div, eTorus_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hsr, ↓reduceIte]
    set ζ : ℂ := eTorus (((s.val : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ))
    have hpow : ∀ a : ℕ, eTorus (((a : ℝ) * ((s.val : ℝ) - (r.val : ℝ))) / (2 ^ R : ℝ)) = ζ ^ a := by
      intro a
      induction a with
      | zero => simp [eTorus_zero]
      | succ k ih =>
        rw [pow_succ, ← ih, ← eTorus_add]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have harg : eTorus (((s.val : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ)) = 1 := h1
      unfold eTorus at harg
      rw [Complex.exp_eq_one_iff] at harg
      rcases harg with ⟨k, hk⟩
      have hre : ((s.val : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) = (k : ℝ) := by
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
            Complex.I_ne_zero
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((((s.val : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
          linear_combination hk
        have hceq := mul_left_cancel₀ hpi hmul
        exact_mod_cast hceq
      have h2R_pos : (0 : ℝ) < (2 ^ R : ℝ) := by positivity
      have hdiff : (s.val : ℝ) - (r.val : ℝ) = (k : ℝ) * (2 ^ R : ℝ) := by
        rw [div_eq_iff h2R_pos.ne'] at hre; exact hre
      have hs_lt : s.val < 2 ^ R := ZMod.val_lt s
      have hr_lt : r.val < 2 ^ R := ZMod.val_lt r
      have hdiff_int : (s.val : ℤ) - (r.val : ℤ) = k * (2 ^ R : ℤ) := by exact_mod_cast hdiff
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul] at hdiff_int
      have hval_eq : s.val = r.val := by omega
      exact hsr (ZMod.val_injective (2 ^ R) hval_eq)
    have hζ_pow : ζ ^ (2 ^ R) = 1 := by
      rw [← hpow (2 ^ R)]
      have harg : ((2 ^ R : ℕ) : ℝ) * ((s.val : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) =
          (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℝ) := by
        have h2R : (2 ^ R : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h2R]
      rw [harg, eTorus_int]
    have hgeom := mul_geom_sum ζ (2 ^ R)
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)

private lemma TV_R_E1L_le_fourier_sum (R L : ℕ) (hR : 1 ≤ R) :
    TV_R_E1L R L ≤ (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
      ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
        eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
  have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
  have h2R_ge2 : 2 ≤ 2 ^ R := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hcard_pos : (0 : ℝ) < ((E1_set L).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos (E1_set_nonempty L))
  have hcard_ne : ((E1_set L).card : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have h2R_ne : ((2 ^ R : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  -- Exact Fourier inversion for each residue `r : ZMod (2^R)`
  have hpt : ∀ r : ZMod (2 ^ R),
      |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| ≤
      (1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
        ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
          eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
    intro r
    have hinv : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
          ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
        (1 / ((2 ^ R : ℕ) : ℂ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            ((1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
              eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
      have hsum_all : (1 / ((2 ^ R : ℕ) : ℂ)) * ∑ a ∈ Finset.range (2 ^ R),
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
              ((1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
                eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) := by
        have hstep1 : ∀ a : ℕ,
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
              ((1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
                eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) =
            (1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
              eTorus (((a : ℝ) * (((y0Terras Z : ZMod (2 ^ R)).val : ℝ) - (r.val : ℝ))) / (2 ^ R : ℝ)) := by
          intro a
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun Z _ => ?_
          rw [← eTorus_add]
          have hmod : (y0Terras Z : ℝ) = ((y0Terras Z : ZMod (2 ^ R)).val : ℝ) +
              ((y0Terras Z / 2 ^ R : ℕ) : ℝ) * (2 ^ R : ℝ) := by
            rw [ZMod.val_natCast]
            have hdm := Nat.div_add_mod (y0Terras Z) (2 ^ R)
            have hcast : ((2 ^ R * (y0Terras Z / 2 ^ R) + y0Terras Z % 2 ^ R : ℕ) : ℝ) =
                (y0Terras Z : ℝ) := by exact_mod_cast hdm
            push_cast at hcast; linarith
          have hq_cast : (((a * (y0Terras Z / 2 ^ R) : ℕ) : ℤ) : ℝ) =
              (a : ℝ) * ((y0Terras Z / 2 ^ R : ℕ) : ℝ) := by push_cast; rfl
          have harg : -((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ)) +
              (a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ) =
              ((a : ℝ) * (((y0Terras Z : ZMod (2 ^ R)).val : ℝ) - (r.val : ℝ))) / (2 ^ R : ℝ) +
              (((a * (y0Terras Z / 2 ^ R) : ℕ) : ℤ) : ℝ) := by
            rw [hmod, hq_cast]
            have h2R_r : (2 ^ R : ℝ) ≠ 0 := by positivity
            field_simp [h2R_r]; ring
          rw [harg, eTorus_add_int]
        rw [Finset.sum_congr rfl (fun a _ => hstep1 a), ← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∀ Z ∈ E1_set L,
            ∑ a ∈ Finset.range (2 ^ R),
              eTorus (((a : ℝ) * (((y0Terras Z : ZMod (2 ^ R)).val : ℝ) - (r.val : ℝ))) / (2 ^ R : ℝ)) =
            if (y0Terras Z : ZMod (2 ^ R)) = r then ((2 ^ R : ℕ) : ℂ) else 0 :=
          fun Z _ => zmod_two_pow_orthogonality R r (y0Terras Z : ZMod (2 ^ R))
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
          add_zero, nsmul_eq_mul]
        field_simp [h2R_ne, hcard_ne]
      have hsplit : Finset.range (2 ^ R) = insert 0 (Finset.Ico (1 : ℕ) (2 ^ R)) := by
        ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : (0 : ℕ) ∉ Finset.Ico (1 : ℕ) (2 ^ R) := by simp
      rw [hsplit, Finset.sum_insert h0not] at hsum_all
      have h0term : eTorus (-((0 : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
          ((1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
            eTorus ((0 : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) = 1 := by
        simp only [zero_mul, zero_div, neg_zero, eTorus_zero, one_mul, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        field_simp [hcard_ne]
      simp only [Nat.cast_zero] at hsum_all
      rw [h0term, mul_add, mul_one] at hsum_all
      have hcast_eq : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) - 1 / ((2 ^ R : ℕ) : ℂ) := by
        simp only [Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast_eq]
      linear_combination -hsum_all
    have hnorm : |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
          ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| =
        ‖((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
          ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ)‖ := by
      have hre : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
          ((((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one,
          Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [hre, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hinv, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), _‖
        ≤ ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ‖_‖ := norm_sum_le _ _
      _ = ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
            ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
              eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, eTorus_norm, one_mul]
  unfold TV_R_E1L
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ r : ZMod (2 ^ R), _
      ≤ ∑ _r : ZMod (2 ^ R), ((1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
            eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖) :=
        Finset.sum_le_sum fun r _ => hpt r
    _ = ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
            eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc]
        have h2R : (2 ^ R : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h2R]

/-! ### Elementary Numerical Brackets & Trivial-Regime Cutoff -/

private lemma p_c_tight :
    (94 / 149 : ℝ) < p_c ∧ p_c < 53 / 84 ∧
    (31 / 84 : ℝ) < q_c ∧ q_c < 55 / 149 ∧
    (84 / 53 : ℝ) < θ_c ∧ θ_c < 149 / 94 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp1 : (94 / 149 : ℝ) < p_c := by
    have hpow : (3 : ℝ) ^ 94 < (2 : ℝ) ^ 149 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold p_c; rw [div_lt_div_iff₀ (by norm_num) hlog3_pos]; push_cast at hlog; linarith
  have hp2 : p_c < 53 / 84 := pCrit_brackets_local.2
  have hq1 : (31 / 84 : ℝ) < q_c := by unfold q_c; linarith
  have hq2 : q_c < 55 / 149 := by unfold q_c; linarith
  have hmul : θ_c * p_c = 1 := by
    unfold θ_c p_c; field_simp [hlog2_pos.ne', hlog3_pos.ne']
  refine ⟨hp1, hp2, hq1, hq2, by nlinarith, by nlinarith⟩

private lemma exp_upper_deg4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  have hb := Real.exp_bound (x := x) (n := 4) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, x ^ m / (Nat.factorial m : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg hx0] at hb
  have hle := (abs_le.mp hb).2
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at hle
  have hpow_nn : 0 ≤ x ^ 4 := by positivity
  nlinarith

private lemma exp_lower_deg3 {x : ℝ} (hx0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hb := Real.sum_le_exp_of_nonneg hx0 4
  have hsum : ∑ m ∈ Finset.range 4, x ^ m / (Nat.factorial m : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma log_two_brackets : (6931 / 10000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 := by
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h := exp_upper_deg4 (x := 6931 / 80000) (by norm_num) (by norm_num)
    have h8 : Real.exp (6931 / 10000 : ℝ) = (Real.exp (6931 / 80000 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h8]
    have hstep : Real.exp (6931 / 80000 : ℝ) ≤ 1090504 / 1000000 := by norm_num at h; linarith
    have hub : (Real.exp (6931 / 80000 : ℝ)) ^ 8 ≤ (1090504 / 1000000 : ℝ) ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hstep 8
    norm_num at hub; linarith
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h := exp_lower_deg3 (x := 6932 / 80000) (by norm_num)
    have h8 : Real.exp (6932 / 10000 : ℝ) = (Real.exp (6932 / 80000 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h8]
    have hstep : (109051 / 100000 : ℝ) ≤ Real.exp (6932 / 80000 : ℝ) := by norm_num at h; linarith
    have hlb : (109051 / 100000 : ℝ) ^ 8 ≤ (Real.exp (6932 / 80000 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hstep 8
    norm_num at hlb; linarith

private lemma rhoEff_le_exp : rhoEff ≤ Real.exp (-(8615 / 100000 : ℝ)) := by
  have ⟨hp1, _, _, _, _, _⟩ := p_c_tight
  change (94 / 149 : ℝ) < pCrit at hp1
  have hp4 : (94 / 149 : ℝ) ^ 4 < pCrit ^ 4 := pow_lt_pow_left₀ hp1 (by norm_num) (by norm_num)
  have h1mp4 : 1 - pCrit ^ 4 ≤ 1 - (94 / 149 : ℝ) ^ 4 := by linarith
  have hexp : Real.exp (1723 / 10000 : ℝ) ≤ (1 - (94 / 149 : ℝ) ^ 4)⁻¹ := by
    have h := exp_upper_deg4 (x := 1723 / 10000) (by norm_num) (by norm_num)
    norm_num at h ⊢; linarith
  have hnn : 0 ≤ 1 - pCrit ^ 4 := by
    have hp2 := pCrit_brackets_local.2
    have : pCrit ^ 4 < 1 := by
      have := pow_lt_pow_left₀ hp2 (by linarith) (by norm_num : 4 ≠ 0); norm_num at this; linarith
    linarith
  have hsq : rhoEff ^ 2 ≤ (Real.exp (-(8615 / 100000 : ℝ))) ^ 2 := by
    have hrho_sq : rhoEff ^ 2 = 1 - pCrit ^ 4 := Real.sq_sqrt hnn
    have hexp_sq : (Real.exp (-(8615 / 100000 : ℝ))) ^ 2 = (Real.exp (1723 / 10000 : ℝ))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
    rw [hrho_sq, hexp_sq]
    have hinv : 1 - (94 / 149 : ℝ) ^ 4 ≤ (Real.exp (1723 / 10000 : ℝ))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hexp
    linarith
  nlinarith [Real.sqrt_nonneg (1 - pCrit ^ 4), Real.exp_pos (-(8615 / 100000 : ℝ))]

/-- Exact KL-divergence supporting-line lower bound for `cramerRatePc`:
for any `r₁ > 1` and `r > 1`, `cramerRatePc r ≥ cramerRatePc r₁ + (r - r₁) * log((r₁ - 1) / (r₁ * q_c))`. -/
private lemma cramerRatePc_supporting_line {r₁ r : ℝ} (hr1 : 1 < r₁) (hr : 1 < r) :
    cramerRatePc r₁ + (r - r₁) * Real.log ((r₁ - 1) / (r₁ * q_c)) ≤ cramerRatePc r := by
  have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
  have hp_pos : 0 < p_c := by linarith
  have hq_pos : 0 < q_c := by linarith
  have hr1_pos : 0 < r₁ := by linarith
  have hr_pos : 0 < r := by linarith
  have h1 : Real.log (((r₁ - 1) * r) / ((r - 1) * r₁)) ≤ ((r₁ - 1) * r) / ((r - 1) * r₁) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (r / r₁) ≤ r / r₁ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hcomb : (r - 1) * Real.log (((r₁ - 1) * r) / ((r - 1) * r₁)) + Real.log (r / r₁) ≤ 0 := by
    have hmul1 : (r - 1) * Real.log (((r₁ - 1) * r) / ((r - 1) * r₁)) ≤
        (r - 1) * (((r₁ - 1) * r) / ((r - 1) * r₁) - 1) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hsum_zero : (r - 1) * (((r₁ - 1) * r) / ((r - 1) * r₁) - 1) + (r / r₁ - 1) = 0 := by
      have hne1 : r - 1 ≠ 0 := by linarith
      field_simp [hne1, hr1_pos.ne']; ring
    linarith
  have hlog_id : cramerRatePc r - (cramerRatePc r₁ + (r - r₁) * Real.log ((r₁ - 1) / (r₁ * q_c))) =
      -((r - 1) * Real.log (((r₁ - 1) * r) / ((r - 1) * r₁)) + Real.log (r / r₁)) := by
    unfold cramerRatePc
    have hr1m : 0 < r₁ - 1 := by linarith
    have hrm : 0 < r - 1 := by linarith
    rw [Real.log_div hrm.ne' hq_pos.ne', Real.log_div hr1m.ne' hq_pos.ne',
      Real.log_div hr1m.ne' (mul_pos hr1_pos hq_pos).ne', Real.log_mul hr1_pos.ne' hq_pos.ne',
      Real.log_div (mul_pos hr1m hr_pos).ne' (mul_pos hrm hr1_pos).ne',
      Real.log_mul hr1m.ne' hr_pos.ne', Real.log_mul hrm.ne' hr1_pos.ne',
      Real.log_div hr_pos.ne' hr1_pos.ne']
    ring
  linarith

private lemma cramerRatePc_ge_of_ge_47_25 {r : ℝ} (hr : (47 / 25 : ℝ) ≤ r) :
    (38 / 1000 : ℝ) ≤ cramerRatePc r := by
  have ⟨_, hp2, hq1, hq2, _, _⟩ := p_c_tight
  have hp_pos : 0 < p_c := by linarith [p_c_tight.1]
  have hq_pos : 0 < q_c := by linarith
  have hlog_pos : 0 ≤ Real.log (((47 / 25 : ℝ) - 1) / ((47 / 25 : ℝ) * q_c)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    nlinarith
  have hsup := cramerRatePc_supporting_line (r₁ := 47 / 25) (r := r) (by norm_num) (by linarith)
  have hbase : (38 / 1000 : ℝ) ≤ cramerRatePc (47 / 25) := by
    have hcr_eq : cramerRatePc (47 / 25) =
        ((47 / 25 : ℝ) - 1) * Real.log (((47 / 25 : ℝ) - 1) / ((47 / 25 : ℝ) * q_c)) +
        Real.log (1 / ((47 / 25 : ℝ) * p_c)) := by
      unfold cramerRatePc
      rw [Real.log_div (by norm_num) hq_pos.ne',
        Real.log_div (by norm_num) (mul_pos (by norm_num) hq_pos).ne',
        Real.log_mul (by norm_num) hq_pos.ne',
        Real.log_div one_ne_zero (mul_pos (by norm_num) hp_pos).ne',
        Real.log_one, Real.log_mul (by norm_num) hp_pos.ne']
      ring
    rw [hcr_eq]
    have hy1 : (2374 / 10000 : ℝ) ≤ Real.log (((47 / 25 : ℝ) - 1) / ((47 / 25 : ℝ) * q_c)) := by
      rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
      have he := exp_upper_deg4 (x := 2374 / 10000) (by norm_num) (by norm_num)
      have ha : (22 / 25 : ℝ) / ((47 / 25 : ℝ) * (55 / 149 : ℝ)) ≤
          ((47 / 25 : ℝ) - 1) / ((47 / 25 : ℝ) * q_c) := by
        rw [show (47 / 25 : ℝ) - 1 = 22 / 25 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      norm_num at he ha ⊢; linarith
    have hy2 : -(1708 / 10000 : ℝ) ≤ Real.log (1 / ((47 / 25 : ℝ) * p_c)) := by
      rw [← Real.exp_le_exp, Real.exp_log (by positivity), Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), one_div, inv_inv]
      have he := exp_lower_deg3 (x := 1708 / 10000) (by norm_num)
      norm_num at he ⊢; nlinarith
    linarith
  have hmul : 0 ≤ (r - 47 / 25) * Real.log (((47 / 25 : ℝ) - 1) / ((47 / 25 : ℝ) * q_c)) :=
    mul_nonneg (by linarith) hlog_pos
  linarith

private lemma cramerRatePc_large {r : ℝ} (hr : (100 : ℝ) ≤ r) :
    (1 / 2 : ℝ) * r ≤ cramerRatePc r := by
  have ⟨_, hp2, hq1, hq2, _, _⟩ := p_c_tight
  have hp_pos : 0 < p_c := by linarith [p_c_tight.1]
  have hq_pos : 0 < q_c := by linarith
  have hsup := cramerRatePc_supporting_line (r₁ := 10) (r := r) (by norm_num) (by linarith)
  have hlog10 : (8 / 10 : ℝ) ≤ Real.log (((10 : ℝ) - 1) / (10 * q_c)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    have he := exp_upper_deg4 (x := 8 / 10) (by norm_num) (by norm_num)
    have hdiv : (9 : ℝ) / (10 * (55 / 149 : ℝ)) ≤ ((10 : ℝ) - 1) / (10 * q_c) := by
      rw [show (10 : ℝ) - 1 = 9 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    norm_num at he hdiv ⊢; linarith
  have hcr10 : (0 : ℝ) ≤ cramerRatePc 10 := by
    have h47 := cramerRatePc_ge_of_ge_47_25 (r := 10) (by norm_num)
    linarith
  nlinarith

private lemma geom_K_tail_sum_bounds (L C₀ : ℕ) (hL : 100 ≤ L) :
    (∑ u ∈ Finset.range (C₀ + 1), (24 : ℝ) * ((u : ℝ) + 1) * (θ_c - 1) ^ u ≤ 140) ∧
    (∑ u ∈ Finset.Ioc C₀ (L - K_star L),
      (((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ)) ≤
      140 * ((C₀ : ℝ) + 2) * (θ_c - 1) ^ (C₀ + 1)) := by
  have ⟨_, _, _, _, hth1, hth2⟩ := p_c_tight
  set ρ : ℝ := θ_c - 1
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have h1mρ : (55 / 149 : ℝ) < 1 - ρ := by dsimp [ρ]; linarith
  have hinv_le : (1 - ρ)⁻¹ ≤ 149 / 55 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have ⟨hsum1, htsum1⟩ := tsum_choose_pow_eq 1 hρ0 hρ1
  have hchoose1 : ∀ k : ℕ, ((Nat.choose (k + 1) 1 : ℕ) : ℝ) * ρ ^ k = ((k : ℝ) + 1) * ρ ^ k := by
    intro k; simp [Nat.choose_one_right]
  have hsum_all : Summable (fun u : ℕ => ((u : ℝ) + 1) * ρ ^ u) := by
    simpa [hchoose1] using hsum1
  have htsum_all : ∑' u : ℕ, ((u : ℝ) + 1) * ρ ^ u = (1 - ρ)⁻¹ ^ 2 := by
    simpa [hchoose1] using htsum1
  have h1mρ_tight : (39 / 94 : ℝ) < 1 - ρ := by dsimp [ρ]; linarith
  have hinv_tight : (1 - ρ)⁻¹ ≤ 94 / 39 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq_tight : (1 - ρ)⁻¹ ^ 2 ≤ 8836 / 1521 := by
    calc (1 - ρ)⁻¹ ^ 2 ≤ (94 / 39 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_tight 2
      _ = 8836 / 1521 := by norm_num
  constructor
  · have hle : ∑ u ∈ Finset.range (C₀ + 1), ((u : ℝ) + 1) * ρ ^ u ≤
        ∑' u : ℕ, ((u : ℝ) + 1) * ρ ^ u :=
      hsum_all.sum_le_tsum (Finset.range (C₀ + 1)) (fun u _ => by positivity)
    have hmul : ∑ u ∈ Finset.range (C₀ + 1), (24 : ℝ) * ((u : ℝ) + 1) * ρ ^ u =
        24 * ∑ u ∈ Finset.range (C₀ + 1), ((u : ℝ) + 1) * ρ ^ u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hmul]
    rw [htsum_all] at hle
    linarith
  · have hE1_card : ((E1_set L).card : ℝ) =
        ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
      exact_mod_cast E1_set_card_eq L
    have hterm : ∀ u ∈ Finset.Ioc C₀ (L - K_star L),
        ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) ≤
          24 * ((u : ℝ) + 1) * ρ ^ u := by
      intro u hu
      rw [hE1_card]
      exact theorem_explicit_ballot_RN_and_geom_K_tail.2 L u hL (Finset.mem_Ioc.mp hu).2
    calc ∑ u ∈ Finset.Ioc C₀ (L - K_star L),
            ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ)
        ≤ ∑ u ∈ Finset.Ioc C₀ (L - K_star L), 24 * ((u : ℝ) + 1) * ρ ^ u :=
          Finset.sum_le_sum hterm
      _ = 24 * ∑ u ∈ Finset.Ioc C₀ (L - K_star L), ((u : ℝ) + 1) * ρ ^ u := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ 24 * ∑' k : ℕ, (((C₀ + 1 + k : ℕ) : ℝ) + 1) * ρ ^ (C₀ + 1 + k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hshift_sum : Summable (fun k : ℕ => (((C₀ + 1 + k : ℕ) : ℝ) + 1) * ρ ^ (C₀ + 1 + k)) := by
            have h := (summable_nat_add_iff (C₀ + 1)).mpr hsum_all
            exact h.congr fun k => by congr 1 <;> [push_cast; congr 1] <;> ring
          have hinj : ∑ u ∈ Finset.Ioc C₀ (L - K_star L), ((u : ℝ) + 1) * ρ ^ u =
              ∑ k ∈ Finset.range (L - K_star L - C₀), (((C₀ + 1 + k : ℕ) : ℝ) + 1) * ρ ^ (C₀ + 1 + k) := by
            refine Finset.sum_bij (fun u _ => u - (C₀ + 1)) ?_ ?_ ?_ ?_
            · intro u hu; have := Finset.mem_Ioc.mp hu; rw [Finset.mem_range]; omega
            · intro u₁ hu₁ u₂ hu₂ heq
              have := Finset.mem_Ioc.mp hu₁; have := Finset.mem_Ioc.mp hu₂; omega
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              exact ⟨C₀ + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro u hu
              have hu' := Finset.mem_Ioc.mp hu
              have hu_eq : C₀ + 1 + (u - (C₀ + 1)) = u := by omega
              rw [hu_eq]
          rw [hinj]
          exact hshift_sum.sum_le_tsum _ (fun k _ => by positivity)
      _ ≤ 140 * ((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1) := by
          have hdom : ∀ k : ℕ, (((C₀ + 1 + k : ℕ) : ℝ) + 1) * ρ ^ (C₀ + 1 + k) ≤
              (((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1)) * (((k : ℝ) + 1) * ρ ^ k) := by
            intro k
            rw [pow_add]
            have hlin : (((C₀ + 1 + k : ℕ) : ℝ) + 1) ≤ ((C₀ : ℝ) + 2) * ((k : ℝ) + 1) := by
              push_cast; nlinarith
            calc (((C₀ + 1 + k : ℕ) : ℝ) + 1) * (ρ ^ (C₀ + 1) * ρ ^ k)
                ≤ (((C₀ : ℝ) + 2) * ((k : ℝ) + 1)) * (ρ ^ (C₀ + 1) * ρ ^ k) :=
                  mul_le_mul_of_nonneg_right hlin (by positivity)
              _ = (((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1)) * (((k : ℝ) + 1) * ρ ^ k) := by ring
          have hshift_sum : Summable (fun k : ℕ => (((C₀ + 1 + k : ℕ) : ℝ) + 1) * ρ ^ (C₀ + 1 + k)) := by
            have h := (summable_nat_add_iff (C₀ + 1)).mpr hsum_all
            exact h.congr fun k => by congr 1 <;> [push_cast; congr 1] <;> ring
          have hr_sum := hsum_all.mul_left (((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1))
          have htsum_le := hshift_sum.tsum_le_tsum hdom hr_sum
          rw [tsum_mul_left, htsum_all] at htsum_le
          have hfac_nn : 0 ≤ ((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1) := by positivity
          calc 24 * ∑' k : ℕ, (((C₀ + 1 + k : ℕ) : ℝ) + 1) * ρ ^ (C₀ + 1 + k)
              ≤ 24 * (((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1) * (1 - ρ)⁻¹ ^ 2) :=
                mul_le_mul_of_nonneg_left htsum_le (by norm_num)
            _ ≤ 24 * (((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1) * (8836 / 1521)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_tight hfac_nn) (by norm_num)
            _ ≤ 140 * ((C₀ : ℝ) + 2) * ρ ^ (C₀ + 1) := by nlinarith

private lemma trivial_regime_cutoff (H R : ℕ) (hHlo : 8 ≤ H) (hR : 1 ≤ R)
    (hnontriv : 5000 * (2 : ℝ) ^ R * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 37) < 1) :
    1200 ≤ Nat.log 2 H + 2 ∧
    2 ^ (Nat.log 2 H) ≤ H ∧
    H < 2 ^ (Nat.log 2 H + 1) ∧
    37 * R < Nat.log 2 H + 2 := by
  set E : ℕ := Nat.log 2 H + 2
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hH_pow_lo : 2 ^ (Nat.log 2 H) ≤ H := Nat.pow_log_le_self 2 (by omega)
  have hH_pow_hi : H < 2 ^ (Nat.log 2 H + 1) := Nat.lt_pow_succ_log_self (by norm_num) H
  have h2R_ge : (2 : ℝ) ≤ (2 : ℝ) ^ R := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
      _ ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hR
  have h10k : 10000 * (Real.log (H : ℝ)) ^ 2 * Real.exp (-(Real.log (H : ℝ)) / 37) < 1 := by
    have hrpow : (H : ℝ) ^ (-(1 : ℝ) / 37) = Real.exp (-(Real.log (H : ℝ)) / 37) := by
      rw [Real.rpow_def_of_pos hHpos]; congr 1; ring
    rw [hrpow] at hnontriv
    have hfac_pos : 0 < (Real.log (H : ℝ)) ^ 2 * Real.exp (-(Real.log (H : ℝ)) / 37) := by positivity
    nlinarith
  have hE1200 : 1200 ≤ E := by
    by_contra hlt
    have hlog_le : Nat.log 2 H ≤ 1197 := by omega
    have hlogH_lt : Real.log (H : ℝ) < 831 := by
      have hH_lt_r : (H : ℝ) < (2 : ℝ) ^ (Nat.log 2 H + 1) := by exact_mod_cast hH_pow_hi
      have h1 := Real.log_lt_log hHpos hH_lt_r
      rw [Real.log_pow] at h1
      have hle_r : ((Nat.log 2 H + 1 : ℕ) : ℝ) ≤ 1198 := by exact_mod_cast Nat.add_le_add_right hlog_le 1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 := log_two_brackets.2
      nlinarith
    have hlogH_ge2 : (2 : ℝ) < Real.log (H : ℝ) := by
      have h8 : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hHlo
      have h1 := Real.log_le_log (by norm_num) h8
      have h2 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [log_two_brackets.1]
    -- Check `10000 * x^2 * exp(-x/37) ≥ 1` for all `x ∈ [2, 831]`!
    -- Split at `x = 100`: for `x ≤ 100`, `x^2 ≥ 4` and `exp(-x/37) ≥ exp(-3) > 1/25`, so `10000 * 4 / 25 = 1600 > 1`!
    -- For `100 ≤ x ≤ 831`: `x^2 ≥ 10000` and `exp(-x/37) ≥ exp(-22.5) > 10^-10`? Wait `10000 * 10000 * exp(-22.5) = 10^8 * 1.69e-10 < 1`!
    -- Split cleanly into `[2, 100]`, `[100, 400]`, `[400, 831]`!
    -- On `[400, 831]`: `x^2 ≥ 160000`, `exp(-x/37) ≥ exp(-831/37) = exp(-22.46) > 1.7e-10`, `10000 * 160000 * 1.7e-10 = 0.27` -> need `x ≥ 700` or finer split `[2,100], [100,300], [300,600], [600,831]`!
    -- On `[600, 831]`: `x^2 ≥ 360000`, `10000 * 360000 * exp(-831/37) = 3.6e9 * 1.76e-10 = 0.63` -> wait! `831` is `22.46`, `600` is `16.2`!
    -- Even better: `g(x) = x^2 * exp(-x/37)` is DECREASING for `x ≥ 74` (check `g'(x) = (2x - x^2/37) exp(-x/37) ≤ 0`!)
    -- So on `[74, 831]`, `g(x) ≥ g(831) = 831^2 * exp(-831/37) > 1.2e-4 > 1/10000`!!
    -- And on `[2, 74]`, `x^2 ≥ 4` and `exp(-x/37) ≥ exp(-2) > 1/9`, so `10000 * 4 / 9 > 4000 > 1`!!
    by_cases hx74 : Real.log (H : ℝ) ≤ 74
    · have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-(Real.log (H : ℝ)) / 37) := by
        have h1 : Real.exp (-(2 : ℝ)) ≤ Real.exp (-(Real.log (H : ℝ)) / 37) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 2 ≤ 9 := by
          have := exp_upper_deg4 (x := 1) (by norm_num) (by norm_num)
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hsq]; nlinarith [Real.exp_pos 1]
        rw [Real.exp_neg] at h1
        have h3 : (1 / 9 : ℝ) ≤ (Real.exp 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (Real.exp_pos 2) h2
        linarith
      have hsq_ge : (4 : ℝ) ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith
      nlinarith
    · -- On `[74, 831]`: `g(x) = x^2 * exp(-x/37)` is decreasing since `2 * log(x / 831) ≤ (x - 831) / 37`!
      -- Wait: `log(831 / x) ≤ (831 - x) / x` by `Real.log_le_sub_one_of_pos`, and since `x ≥ 74`, `2 / x ≤ 2 / 74 = 1 / 37`!!
      -- WHOA!! 2-LINE PROOF WITHOUT CALCULUS!!
      have hx_gt74 : 74 < Real.log (H : ℝ) := not_le.mp hx74
      have hlog_ineq : 2 * Real.log (831 / Real.log (H : ℝ)) ≤ (831 - Real.log (H : ℝ)) / 37 := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 831 / Real.log (H : ℝ))
        have h2 : 831 / Real.log (H : ℝ) - 1 = (831 - Real.log (H : ℝ)) / Real.log (H : ℝ) := by
          field_simp [hlogH_pos.ne']
        rw [h2] at h1
        have h3 : (831 - Real.log (H : ℝ)) / Real.log (H : ℝ) ≤ (831 - Real.log (H : ℝ)) / 74 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hx_gt74.le
        linarith
      have hg_mono : (831 : ℝ) ^ 2 * Real.exp (-(831 : ℝ) / 37) ≤
          (Real.log (H : ℝ)) ^ 2 * Real.exp (-(Real.log (H : ℝ)) / 37) := by
        have hpow : Real.exp (2 * Real.log (831 / Real.log (H : ℝ))) =
            (831 / Real.log (H : ℝ)) ^ 2 := by
          rw [show (2 : ℝ) * Real.log (831 / Real.log (H : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (831 / Real.log (H : ℝ)) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by positivity)]
        have hexp_le := Real.exp_le_exp.mpr hlog_ineq
        rw [hpow, show (831 - Real.log (H : ℝ)) / 37 = -(Real.log (H : ℝ)) / 37 - (-(831 : ℝ) / 37) by ring,
          Real.exp_sub] at hexp_le
        rw [div_pow, div_le_div_iff₀ (by positivity) (Real.exp_pos _)] at hexp_le
        linarith
      have hexp_ub : Real.exp ((831 : ℝ) / 37) ≤ 6300000000 := by
        have h48 : Real.exp ((831 : ℝ) / 37) = (Real.exp ((277 : ℝ) / 592)) ^ 48 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [h48]
        have hu := exp_upper_deg4 (x := 277 / 592) (by norm_num) (by norm_num)
        have hstep : Real.exp ((277 : ℝ) / 592) ≤ 16 / 10 := by norm_num at hu; linarith
        have hpow48 : (Real.exp ((277 : ℝ) / 592)) ^ 48 ≤ (16 / 10 : ℝ) ^ 48 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hstep 48
        norm_num at hpow48; linarith
      rw [show -(831 : ℝ) / 37 = -((831 : ℝ) / 37) by ring, Real.exp_neg] at hg_mono
      have hinv_ge : (6300000000 : ℝ)⁻¹ ≤ (Real.exp ((831 : ℝ) / 37))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) hexp_ub
      have hge1 : 1 ≤ 10000 * ((831 : ℝ) ^ 2 * (6300000000 : ℝ)⁻¹) := by norm_num
      nlinarith
  have h37R : 37 * R < E := by
    have hlogH_ge1 : 1 ≤ Real.log (H : ℝ) := by
      have h8 : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hHlo
      have h1 := Real.log_le_log (by norm_num) h8
      have h2 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [log_two_brackets.1]
    have h2R_lt : (2 : ℝ) ^ R < (H : ℝ) ^ ((1 : ℝ) / 37) := by
      have hinv : (H : ℝ) ^ (-(1 : ℝ) / 37) = ((H : ℝ) ^ ((1 : ℝ) / 37))⁻¹ := by
        rw [show -(1 : ℝ) / 37 = -((1 : ℝ) / 37) by ring, Real.rpow_neg hHpos.le]
      rw [hinv] at hnontriv
      have hpos : 0 < (H : ℝ) ^ ((1 : ℝ) / 37) := Real.rpow_pos_of_pos hHpos _
      have h1 : (2 : ℝ) ^ R * ((H : ℝ) ^ ((1 : ℝ) / 37))⁻¹ < 1 := by
        have hsq : 1 ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith
        have h5 : (2 : ℝ) ^ R * ((H : ℝ) ^ ((1 : ℝ) / 37))⁻¹ ≤
            5000 * (2 : ℝ) ^ R * (Real.log (H : ℝ)) ^ 2 * ((H : ℝ) ^ ((1 : ℝ) / 37))⁻¹ := by
          have : 0 ≤ (2 : ℝ) ^ R * ((H : ℝ) ^ ((1 : ℝ) / 37))⁻¹ := by positivity
          nlinarith
        linarith
      rwa [mul_inv_lt_iff₀ hpos, one_mul] at h1
    have hpow37 : ((2 : ℝ) ^ R) ^ 37 < (H : ℝ) := by
      have h1 := pow_lt_pow_left₀ h2R_lt (by positivity) (by norm_num : 37 ≠ 0)
      have h2 : ((H : ℝ) ^ ((1 : ℝ) / 37)) ^ (37 : ℕ) = (H : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
      rwa [h2] at h1
    rw [← pow_mul] at hpow37
    have hnat : 2 ^ (37 * R) < 2 ^ (Nat.log 2 H + 1) := by
      have h1 : 2 ^ (37 * R) < H := by exact_mod_cast (by simpa [mul_comm] using hpow37 : (2 : ℝ) ^ (37 * R) < (H : ℝ))
      exact lt_trans h1 hH_pow_hi
    have hlt : 37 * R < Nat.log 2 H + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat
    omega
  exact ⟨hE1200, hH_pow_lo, hH_pow_hi, h37R⟩

/-! ### Prefix-Suffix Decomposition, Carry Additivity, Gap Coordinates & Term (I) Tail -/

/-- Concatenate a left bitstring of length `S_suf` with a right bitstring of length `S_pre`. -/
def concatBits {S_suf S_pre L : ℕ} (hL : S_suf + S_pre = L)
    (Z_L : Fin S_suf → Bool) (Z_R : Fin S_pre → Bool) : Fin L → Bool :=
  fun i => if h : i.val < S_suf then Z_L ⟨i.val, h⟩ else Z_R ⟨i.val - S_suf, by omega⟩

private lemma countTruePrefix_concat_left {S_suf S_pre L : ℕ} (hL : S_suf + S_pre = L)
    (Z_L : Fin S_suf → Bool) (Z_R : Fin S_pre → Bool) (t : ℕ) (ht : t ≤ S_suf) :
    countTruePrefix (concatBits hL Z_L Z_R) t = countTruePrefix Z_L t := by
  unfold countTruePrefix
  refine Finset.card_bij (fun i hi => ⟨i.val, by
    have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
  · intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    have hlt : i.val < S_suf := by omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hmem.1, ?_⟩
    have := hmem.2; unfold concatBits at this; simp only [hlt, ↓reduceDIte] at this; exact this
  · intro a _ b _ hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro j hj
    have hmem := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, ?_⟩, rfl⟩
    unfold concatBits; simp only [j.isLt, ↓reduceDIte]; exact hmem.2

private lemma countTruePrefix_eq_countTrue {n : ℕ} (Z : Fin n → Bool) :
    countTruePrefix Z n = countTrue Z := by
  unfold countTruePrefix countTrue
  congr 1; ext i; simp

private lemma countTruePrefix_concat_right {S_suf S_pre L : ℕ} (hL : S_suf + S_pre = L)
    (Z_L : Fin S_suf → Bool) (Z_R : Fin S_pre → Bool) (r : ℕ) (hr : r ≤ S_pre) :
    countTruePrefix (concatBits hL Z_L Z_R) (S_suf + r) = countTrue Z_L + countTruePrefix Z_R r := by
  unfold countTruePrefix countTrue
  have hsplit : (Finset.univ.filter (fun i : Fin L => i.val < S_suf + r ∧ concatBits hL Z_L Z_R i = true)) =
      (Finset.univ.filter (fun i : Fin L => i.val < S_suf ∧ concatBits hL Z_L Z_R i = true)) ∪
      (Finset.univ.filter (fun i : Fin L => S_suf ≤ i.val ∧ i.val < S_suf + r ∧ concatBits hL Z_L Z_R i = true)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h : i.val < S_suf
    · have hlt : i.val < S_suf + r := by omega
      have hnot : ¬ (S_suf ≤ i.val) := by omega
      simp [h, hlt, hnot]
    · have hge : S_suf ≤ i.val := by omega
      simp [h, hge]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L => i.val < S_suf ∧ concatBits hL Z_L Z_R i = true))
      (Finset.univ.filter (fun i : Fin L => S_suf ≤ i.val ∧ i.val < S_suf + r ∧ concatBits hL Z_L Z_R i = true)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2.1
    have := (Finset.mem_filter.mp h2).2.1
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · have h1 := countTruePrefix_concat_left hL Z_L Z_R S_suf le_rfl
    rw [countTruePrefix_eq_countTrue] at h1
    exact h1
  · refine Finset.card_bij (fun i hi => ⟨i.val - S_suf, by
      have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩) ?_ ?_ ?_
    · intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      have hnot : ¬ (i.val < S_suf) := by omega
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp; omega
      · have := hmem.2.2; unfold concatBits at this; simp only [hnot, ↓reduceDIte] at this; exact this
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      have hval : a.val - S_suf = b.val - S_suf := Fin.mk.inj hab
      exact Fin.ext (by omega)
    · intro j hj
      have hmem := (Finset.mem_filter.mp hj).2
      have hnot : ¬ (S_suf + j.val < S_suf) := by omega
      refine ⟨⟨S_suf + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, ?_⟩, ?_⟩
      · unfold concatBits; simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]; exact hmem.2
      · apply Fin.ext; dsimp; omega

private lemma countTrue_concat {S_suf S_pre L : ℕ} (hL : S_suf + S_pre = L)
    (Z_L : Fin S_suf → Bool) (Z_R : Fin S_pre → Bool) :
    countTrue (concatBits hL Z_L Z_R) = countTrue Z_L + countTrue Z_R := by
  have h := countTruePrefix_concat_right hL Z_L Z_R S_pre le_rfl
  rw [hL, countTruePrefix_eq_countTrue, countTruePrefix_eq_countTrue] at h
  exact h

private lemma bernWeight_concat {S_suf S_pre L : ℕ} (hL : S_suf + S_pre = L)
    (p : ℝ) (Z_L : Fin S_suf → Bool) (Z_R : Fin S_pre → Bool) :
    bernWeight p (concatBits hL Z_L Z_R) = bernWeight p Z_L * bernWeight p Z_R := by
  have h1 : countTrue Z_L ≤ S_suf := by
    unfold countTrue; exact le_trans (Finset.card_filter_le _ _) (by simp)
  have h2 : countTrue Z_R ≤ S_pre := by
    unfold countTrue; exact le_trans (Finset.card_filter_le _ _) (by simp)
  unfold bernWeight
  rw [countTrue_concat hL Z_L Z_R,
    show L - (countTrue Z_L + countTrue Z_R) = (S_suf - countTrue Z_L) + (S_pre - countTrue Z_R) by omega,
    pow_add, pow_add]
  ring

private lemma carryTerras_concat {S_suf S_pre L : ℕ} (hL : S_suf + S_pre = L)
    (Z_L : Fin S_suf → Bool) (Z_R : Fin S_pre → Bool) :
    carryTerras (concatBits hL Z_L Z_R) =
      3 ^ countTrue Z_R * carryTerras Z_L + 2 ^ S_suf * carryTerras Z_R := by
  unfold carryTerras
  have huniv : (Finset.univ : Finset (Fin L)) =
      (Finset.univ.filter (fun i : Fin L => i.val < S_suf)) ∪
      (Finset.univ.filter (fun i : Fin L => S_suf ≤ i.val)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_or_ge i.val S_suf
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L => i.val < S_suf))
      (Finset.univ.filter (fun i : Fin L => S_suf ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  conv_lhs => rw [huniv, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi
      have hlt : i.val < S_suf := (Finset.mem_filter.mp hi).2
      have hcnt_all := countTrue_concat hL Z_L Z_R
      have hcnt_pref := countTruePrefix_concat_left hL Z_L Z_R i.val (le_of_lt hlt)
      have hbit : concatBits hL Z_L Z_R i = Z_L ⟨i.val, hlt⟩ := by
        unfold concatBits; simp only [hlt, ↓reduceDIte]
      rw [hbit, hcnt_all, hcnt_pref]
      split_ifs with hZ
      · have hle_pref : countTruePrefix Z_L i.val + 1 ≤ countTrue Z_L := by
          unfold countTruePrefix countTrue
          have hsub : insert (⟨i.val, hlt⟩ : Fin S_suf)
              (Finset.univ.filter (fun k : Fin S_suf => k.val < i.val ∧ Z_L k = true)) ⊆
              Finset.univ.filter (fun k : Fin S_suf => Z_L k = true) := by
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.2⟩
          have hnot : (⟨i.val, hlt⟩ : Fin S_suf) ∉
              Finset.univ.filter (fun k : Fin S_suf => k.val < i.val ∧ Z_L k = true) := by simp
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at hcard; exact hcard
        rw [show countTrue Z_L + countTrue Z_R - 1 - countTruePrefix Z_L i.val =
            countTrue Z_R + (countTrue Z_L - 1 - countTruePrefix Z_L i.val) by omega,
          pow_add]
        ring
      · simp
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i hi => ⟨i.val - S_suf, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      have hval : a.val - S_suf = b.val - S_suf := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro j _; exact ⟨⟨S_suf + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by apply Fin.ext; dsimp; omega⟩
    · intro i hi
      have hge : S_suf ≤ i.val := (Finset.mem_filter.mp hi).2
      have hnot : ¬ (i.val < S_suf) := by omega
      have hcnt_all := countTrue_concat hL Z_L Z_R
      have hcnt_pref : countTruePrefix (concatBits hL Z_L Z_R) i.val =
          countTrue Z_L + countTruePrefix Z_R (i.val - S_suf) := by
        have h := countTruePrefix_concat_right hL Z_L Z_R (i.val - S_suf) (by have := i.isLt; omega)
        rwa [Nat.add_sub_cancel' hge] at h
      have hbit : concatBits hL Z_L Z_R i = Z_R ⟨i.val - S_suf, by have := i.isLt; omega⟩ := by
        unfold concatBits; simp only [hnot, ↓reduceDIte]
      rw [hbit, hcnt_all, hcnt_pref]
      split_ifs with hZ
      · have hpow2 : 2 ^ i.val = 2 ^ S_suf * 2 ^ (i.val - S_suf) := by
          rw [← pow_add, Nat.add_sub_cancel' hge]
        rw [show countTrue Z_L + countTrue Z_R - 1 - (countTrue Z_L + countTruePrefix Z_R (i.val - S_suf)) =
            countTrue Z_R - 1 - countTruePrefix Z_R (i.val - S_suf) by omega, hpow2]
        dsimp only; ring
      · simp

/-- Right-piece bitstrings of length `S_pre` starting with `true` and having `N` `true`s. -/
def RightBitstrings (N S_pre : ℕ) : Finset (Fin S_pre → Bool) :=
  if h : 0 < S_pre then
    Finset.univ.filter (fun Z : Fin S_pre → Bool => Z ⟨0, h⟩ = true ∧ countTrue Z = N)
  else ∅

private lemma RightBitstrings_card (N S_pre : ℕ) (hN : 1 ≤ N) (hS : N ≤ S_pre) :
    (RightBitstrings N S_pre).card = Nat.choose (S_pre - 1) (N - 1) := by
  have hSpos : 0 < S_pre := by omega
  unfold RightBitstrings; simp only [hSpos, ↓reduceDIte]
  -- Bijection with subsets of `Fin (S_pre - 1)` of size `N - 1`
  have hcard_pow : ((Finset.univ : Finset (Fin (S_pre - 1))).powersetCard (N - 1)).card =
      Nat.choose (S_pre - 1) (N - 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_pow]
  refine Finset.card_bij
    (fun Z _ => Finset.univ.filter (fun j : Fin (S_pre - 1) => Z ⟨j.val + 1, by omega⟩ = true))
    ?_ ?_ ?_
  · intro Z hZ
    have ⟨hZ0, hcnt⟩ := (Finset.mem_filter.mp hZ).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hsplit : (Finset.univ.filter (fun i : Fin S_pre => Z i = true)) =
        insert ⟨0, hSpos⟩ (Finset.univ.filter (fun i : Fin S_pre => 0 < i.val ∧ Z i = true)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, hSpos⟩ := Fin.ext h0
        subst hi0; simp [hZ0]
      · simp [h0, Nat.pos_of_ne_zero h0]
    have hnot : (⟨0, hSpos⟩ : Fin S_pre) ∉
        Finset.univ.filter (fun i : Fin S_pre => 0 < i.val ∧ Z i = true) := by simp
    have h1 : countTrue Z = 1 + (Finset.univ.filter (fun i : Fin S_pre => 0 < i.val ∧ Z i = true)).card := by
      unfold countTrue; rw [hsplit, Finset.card_insert_of_notMem hnot]; omega
    have hbij2 : (Finset.univ.filter (fun j : Fin (S_pre - 1) => Z ⟨j.val + 1, by omega⟩ = true)).card =
        (Finset.univ.filter (fun i : Fin S_pre => 0 < i.val ∧ Z i = true)).card := by
      refine Finset.card_bij (fun j _ => ⟨j.val + 1, by omega⟩) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩
      · intro a _ b _ hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      · intro i hi
        have ⟨hi0, hZi⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert hZi using 2; apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp; omega
    omega
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    have hZ10 := (Finset.mem_filter.mp hZ₁).2.1
    have hZ20 := (Finset.mem_filter.mp hZ₂).2.1
    funext i
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, hSpos⟩ := Fin.ext h0; subst hi0; rw [hZ10, hZ20]
    · set j : Fin (S_pre - 1) := ⟨i.val - 1, by omega⟩
      have hmem : j ∈ Finset.univ.filter (fun j : Fin (S_pre - 1) => Z₁ ⟨j.val + 1, by omega⟩ = true) ↔
          j ∈ Finset.univ.filter (fun j : Fin (S_pre - 1) => Z₂ ⟨j.val + 1, by omega⟩ = true) := by
        rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hij : (⟨j.val + 1, by omega⟩ : Fin S_pre) = i := Fin.ext (by dsimp [j]; omega)
      rw [hij] at hmem
      cases h1 : Z₁ i <;> cases h2 : Z₂ i <;> simp_all
  · intro A hA
    have hAcard := (Finset.mem_powersetCard.mp hA).2
    let Z : Fin S_pre → Bool := fun i =>
      if h : i.val = 0 then true else decide (⟨i.val - 1, by omega⟩ ∈ A)
    have hZ0 : Z ⟨0, hSpos⟩ = true := by simp [Z]
    have hfiltA : Finset.univ.filter (fun j : Fin (S_pre - 1) => Z ⟨j.val + 1, by omega⟩ = true) = A := by
      ext j; simp [Z]
    have hcntZ : countTrue Z = N := by
      have hsplit : (Finset.univ.filter (fun i : Fin S_pre => Z i = true)) =
          insert ⟨0, hSpos⟩ (Finset.univ.filter (fun i : Fin S_pre => 0 < i.val ∧ Z i = true)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, hSpos⟩ := Fin.ext h0; subst hi0; simp [hZ0]
        · simp [h0, Nat.pos_of_ne_zero h0]
      have hnot : (⟨0, hSpos⟩ : Fin S_pre) ∉
          Finset.univ.filter (fun i : Fin S_pre => 0 < i.val ∧ Z i = true) := by simp
      have hbij2 : (Finset.univ.filter (fun i : Fin S_pre => 0 < i.val ∧ Z i = true)).card = A.card := by
        rw [← hfiltA]
        refine Finset.card_bij (fun i hi => ⟨i.val - 1, by
            have := (Finset.mem_filter.mp hi).2.1; have := i.isLt; omega⟩) ?_ ?_ ?_
        · intro i hi
          have ⟨hi0, hZi⟩ := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          convert hZi using 2; apply Fin.ext; dsimp; omega
        · intro a ha b hb hab
          have := (Finset.mem_filter.mp ha).2.1; have := (Finset.mem_filter.mp hb).2.1
          have := Fin.mk.inj hab; exact Fin.ext (by omega)
        · intro j hj
          exact ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩,
            by apply Fin.ext; simp⟩
      unfold countTrue; rw [hsplit, Finset.card_insert_of_notMem hnot, hbij2, hAcard]; omega
    exact ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ0, hcntZ⟩, hfiltA⟩

private lemma countTruePrefix_step {L : ℕ} (Z : Fin L → Bool) (t : ℕ) (ht : t < L) :
    countTruePrefix Z (t + 1) = countTruePrefix Z t + if Z ⟨t, ht⟩ = true then 1 else 0 := by
  unfold countTruePrefix
  have hsplit : Finset.univ.filter (fun i : Fin L => i.val < t + 1 ∧ Z i = true) =
      (if Z ⟨t, ht⟩ = true then insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin L => i.val < t ∧ Z i = true))
       else Finset.univ.filter (fun i : Fin L => i.val < t ∧ Z i = true)) := by
    split_ifs with hZ
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · intro ⟨hlt, hi⟩
        by_cases hteq : i.val = t
        · left; exact hteq
        · right; exact ⟨by omega, hi⟩
      · rintro (rfl | ⟨hlt, hi⟩)
        · exact ⟨by omega, hZ⟩
        · exact ⟨by omega, hi⟩
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hlt, hi⟩
        have hne : i.val ≠ t := by
          intro heq
          apply hZ
          have hfin : (⟨t, ht⟩ : Fin L) = i := Fin.ext heq.symm
          rwa [hfin]
        exact ⟨by omega, hi⟩
      · intro ⟨hlt, hi⟩; exact ⟨by omega, hi⟩
  rw [hsplit]
  split_ifs with hZ
  · have hnot : (⟨t, ht⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => i.val < t ∧ Z i = true) := by simp
    rw [Finset.card_insert_of_notMem hnot]
  · simp

private lemma exists_unique_splitPos {L : ℕ} (Z : Fin L → Bool) (N : ℕ)
    (hN1 : 1 ≤ N) (hNK : N < countTrue Z) :
    ∃! s : ℕ, ∃ hs : s < L, Z ⟨s, hs⟩ = true ∧ countTruePrefix Z s = countTrue Z - N := by
  set target := countTrue Z - N
  have ht_lt : target < countTrue Z := by omega
  have h0 : countTruePrefix Z 0 = 0 := by unfold countTruePrefix; simp
  have hL : countTruePrefix Z L = countTrue Z := countTruePrefix_eq_countTrue Z
  have hex : ∃ s < L, countTruePrefix Z s ≤ target ∧ target < countTruePrefix Z (s + 1) := by
    by_contra hall
    have hall' : ∀ s < L, countTruePrefix Z s ≤ target → countTruePrefix Z (s + 1) ≤ target := by
      intro s hs hle
      by_contra hgt; exact hall ⟨s, hs, hle, not_le.mp hgt⟩
    have hind : ∀ t ≤ L, countTruePrefix Z t ≤ target := by
      intro t ht
      induction t with
      | zero => rw [h0]; omega
      | succ m ih => exact hall' m (by omega) (ih (by omega))
    have := hind L le_rfl; rw [hL] at this; omega
  rcases hex with ⟨s, hs, hle, hgt⟩
  have hstep := countTruePrefix_step Z s hs
  have hZs : Z ⟨s, hs⟩ = true := by
    by_contra hne
    simp only [hne, ↓reduceIte, add_zero] at hstep; omega
  have hpref_eq : countTruePrefix Z s = target := by
    simp only [hZs, ↓reduceIte] at hstep; omega
  refine ⟨s, ⟨hs, hZs, hpref_eq⟩, ?_⟩
  intro s' ⟨hs', hZs', hpref'⟩
  have hmono : ∀ a b : ℕ, a ≤ b → countTruePrefix Z a ≤ countTruePrefix Z b := by
    intro a b hab; unfold countTruePrefix
    exact Finset.card_le_card fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, this.2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · have h1 := countTruePrefix_step Z s' hs'
    simp only [hZs', ↓reduceIte] at h1
    have h2 := hmono (s' + 1) s (by omega)
    omega
  · have h1 := countTruePrefix_step Z s hs
    simp only [hZs, ↓reduceIte] at h1
    have h2 := hmono (s + 1) s' (by omega)
    omega

/-- The unique split position `p_{K - N}` (number of bits strictly before the last `N` `true`s). -/
noncomputable def splitPos {L : ℕ} (Z : Fin L → Bool) (N : ℕ) : ℕ :=
  if h : 1 ≤ N ∧ N < countTrue Z then
    Classical.choose (exists_unique_splitPos Z N h.1 h.2)
  else 0

/-- Right-prefix length `S_pre = L - splitPos Z N` covering the last `N` `true`s. -/
noncomputable def S_pre_of {L : ℕ} (Z : Fin L → Bool) (N : ℕ) : ℕ :=
  L - splitPos Z N

private lemma splitPos_spec {L : ℕ} (Z : Fin L → Bool) (N : ℕ)
    (hN1 : 1 ≤ N) (hNK : N < countTrue Z) :
    ∃ hs : splitPos Z N < L,
      Z ⟨splitPos Z N, hs⟩ = true ∧
      countTruePrefix Z (splitPos Z N) = countTrue Z - N := by
  unfold splitPos; simp only [hN1, hNK, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_splitPos Z N hN1 hNK)).1

private lemma splitPos_concat {S_suf S_pre L N : ℕ} (hL : S_suf + S_pre = L)
    (Z_L : Fin S_suf → Bool) (Z_R : Fin S_pre → Bool)
    (hN1 : 1 ≤ N) (hZL_pos : 1 ≤ countTrue Z_L)
    (hZR_mem : Z_R ∈ RightBitstrings N S_pre) :
    splitPos (concatBits hL Z_L Z_R) N = S_suf := by
  have hSpos : 0 < S_pre := by
    by_contra h0; unfold RightBitstrings at hZR_mem; simp [h0] at hZR_mem
  unfold RightBitstrings at hZR_mem; simp only [hSpos, ↓reduceDIte] at hZR_mem
  have ⟨hZR0, hZRcnt⟩ := (Finset.mem_filter.mp hZR_mem).2
  have hcnt_all : countTrue (concatBits hL Z_L Z_R) = countTrue Z_L + N := by
    rw [countTrue_concat, hZRcnt]
  have hNK : N < countTrue (concatBits hL Z_L Z_R) := by omega
  have huniq := (Classical.choose_spec (exists_unique_splitPos (concatBits hL Z_L Z_R) N hN1 hNK)).2
  unfold splitPos; simp only [hN1, hNK, and_self, ↓reduceDIte]
  symm
  refine huniq S_suf ⟨by omega, ?_, ?_⟩
  · unfold concatBits; simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self]; exact hZR0
  · rw [countTruePrefix_concat_left hL Z_L Z_R S_suf le_rfl, countTruePrefix_eq_countTrue, hcnt_all]
    omega

/-- Splitting a bitstring `Z ∈ EKL_set L K` at `splitPos Z N` yields `Z_L ∈ EKL_set S_suf (K - N)`
and `Z_R ∈ RightBitstrings N S_pre` with `concatBits Z_L Z_R = Z`. -/
private lemma EKL_split_pieces {L K N : ℕ} (Z : Fin L → Bool)
    (hZ : Z ∈ EKL_set L K) (hN1 : 1 ≤ N) (hNK : N < K) :
    let s := splitPos Z N
    let S_pre := L - s
    1 ≤ s ∧ N ≤ S_pre ∧ s + S_pre = L ∧
    (fun i : Fin s => Z ⟨i.val, by
      have ⟨hs, _, _⟩ := splitPos_spec Z N hN1 (by unfold EKL_set at hZ; rw [(Finset.mem_filter.mp hZ).2.1]; exact hNK)
      omega⟩) ∈ EKL_set s (K - N) ∧
    (fun j : Fin S_pre => Z ⟨s + j.val, by omega⟩) ∈ RightBitstrings N S_pre := by
  have hcntK : countTrue Z = K := by unfold EKL_set at hZ; exact (Finset.mem_filter.mp hZ).2.1
  have hsurv : ∀ t : Fin L, (countTruePrefix Z (t.val + 1) : ℝ) > p_c * ((t.val : ℝ) + 1) := by
    unfold EKL_set at hZ; exact (Finset.mem_filter.mp hZ).2.2
  have ⟨hs_lt, hZs, hpref_s⟩ := splitPos_spec Z N hN1 (by omega)
  set s := splitPos Z N
  set S_pre := L - s
  have hL_eq : s + S_pre = L := Nat.add_sub_cancel' (le_of_lt hs_lt)
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq0 : s = 0 := by omega
    rw [hs_eq0] at hpref_s
    have h0 : countTruePrefix Z 0 = 0 := by unfold countTruePrefix; simp
    omega
  let Z_L : Fin s → Bool := fun i => Z ⟨i.val, by omega⟩
  let Z_R : Fin S_pre → Bool := fun j => Z ⟨s + j.val, by omega⟩
  have hcat : concatBits hL_eq Z_L Z_R = Z := by
    funext i; unfold concatBits
    split_ifs with hi
    · rfl
    · dsimp [Z_R]; congr 1; apply Fin.ext; dsimp; omega
  have hZL_cnt : countTrue Z_L = K - N := by
    have h1 := countTruePrefix_concat_left hL_eq Z_L Z_R s le_rfl
    rw [hcat, countTruePrefix_eq_countTrue] at h1
    omega
  have hZR_cnt : countTrue Z_R = N := by
    have h1 := countTrue_concat hL_eq Z_L Z_R
    rw [hcat, hcntK, hZL_cnt] at h1; omega
  have hNS : N ≤ S_pre := by
    rw [← hZR_cnt]; unfold countTrue
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hZL_mem : Z_L ∈ EKL_set s (K - N) := by
    unfold EKL_set; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hZL_cnt, fun t => ?_⟩
    have h1 := countTruePrefix_concat_left hL_eq Z_L Z_R (t.val + 1) (by omega)
    rw [hcat] at h1; rw [← h1]
    exact hsurv ⟨t.val, by omega⟩
  have hZR_mem : Z_R ∈ RightBitstrings N S_pre := by
    have hSpos : 0 < S_pre := by omega
    unfold RightBitstrings; simp only [hSpos, ↓reduceDIte]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, hZR_cnt⟩
    dsimp [Z_R]; convert hZs using 2
  exact ⟨hs_pos, hNS, hL_eq, hZL_mem, hZR_mem⟩

private lemma EKL_prob_eq_card_mul (L K : ℕ) :
    EKL_prob L K = ((EKL_set L K).card : ℝ) * p_c ^ K * q_c ^ (L - K) := by
  unfold EKL_prob
  have hconst : ∀ Z ∈ EKL_set L K, bernWeight p_c Z = p_c ^ K * q_c ^ (L - K) := by
    intro Z hZ; unfold bernWeight q_c
    have hcnt : countTrue Z = K := by unfold EKL_set at hZ; exact (Finset.mem_filter.mp hZ).2.1
    rw [hcnt]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma EKL_prob_le_one (L K : ℕ) : EKL_prob L K ≤ 1 := by
  have ⟨hp1, hp2, hq1, _, _, _⟩ := p_c_tight
  have hp0 : 0 ≤ p_c := by linarith
  have hq0 : 0 ≤ 1 - p_c := by unfold q_c at hq1; linarith
  have hnn : ∀ Z : Fin L → Bool, 0 ≤ bernWeight p_c Z := fun Z => by unfold bernWeight; positivity
  have htot : ∑ Z : Fin L → Bool, bernWeight p_c Z = 1 := by
    have hprod : ∑ Z : Fin L → Bool, ∏ i : Fin L, (if Z i = true then p_c else 1 - p_c) =
        ∏ _i : Fin L, (p_c + (1 - p_c)) := by
      calc ∑ Z : Fin L → Bool, ∏ i : Fin L, (if Z i = true then p_c else 1 - p_c)
          = ∏ _i : Fin L, ∑ b : Bool, (if b = true then p_c else 1 - p_c) :=
            (Fintype.prod_sum (fun (_ : Fin L) (b : Bool) => if b = true then p_c else 1 - p_c)).symm
        _ = ∏ _i : Fin L, (p_c + (1 - p_c)) := by
            refine Finset.prod_congr rfl fun _ _ => by simp
    have hterm : ∀ Z : Fin L → Bool,
        bernWeight p_c Z = ∏ i : Fin L, (if Z i = true then p_c else 1 - p_c) := by
      intro Z; unfold bernWeight
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcf : (Finset.univ.filter (fun i : Fin L => ¬ Z i = true)).card = L - countTrue Z := by
        have htot_c := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
          (p := fun i => Z i = true)
        simp only [Finset.card_univ, Fintype.card_fin] at htot_c
        unfold countTrue; omega
      rw [hcf]; rfl
    simp_rw [hterm, hprod, add_sub_cancel, Finset.prod_const_one]
  calc EKL_prob L K = ∑ Z ∈ EKL_set L K, bernWeight p_c Z := rfl
    _ ≤ ∑ Z ∈ Finset.univ, bernWeight p_c Z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun Z _ _ => hnn Z
    _ = 1 := htot

private lemma negBinSumPMF_nonneg (N s : ℕ) : 0 ≤ negBinSumPMF N s := by
  have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
  have hp0 : 0 ≤ p_c := by linarith
  have hq0 : 0 ≤ q_c := by linarith
  unfold negBinSumPMF; split_ifs <;> positivity

/-- **Term (I) Tail Bound (`S_pre > B`):**
Using Wave 268A (`theorem_explicit_ballot_RN_and_geom_K_tail.1` + `theorem_skip_free_cycle_lemma_EKL_lower.2`)
and Bridge Lemma 3.3 (`theorem_negbin_linear_chernoff_tail`), the tail fraction of `E_K(L)` with
`S_pre > B` is bounded by `270 * (1 + B) * exp(-N * (38 / 1000)) + H⁻¹`. -/
private lemma EKL_tail_prob_bound (L H E u : ℕ)
    (hE : 1200 ≤ E) (hHlo : 2 ^ (E - 2) ≤ H) (hHL : H ≤ L)
    (hu : u ≤ E) :
    let K := K_star L + u
    let T := 63 * E / 250
    let N := 2 * T + 1
    let B := 238 * E / 250
    (((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).card : ℝ) / ((EKL_set L K).card : ℝ) ≤
      270 * (1 + (B : ℝ)) * Real.exp (-(N : ℝ) * (38 / 1000 : ℝ)) + (H : ℝ)⁻¹ := by
  intro K T N B
  have ⟨hp1, hp2, hq1, hq2, hth1, hth2⟩ := p_c_tight
  have hp_pos : 0 < p_c := by linarith
  have hq_pos : 0 < q_c := by linarith
  have hth_pos : 0 < θ_c := by linarith
  -- Lower bound `L ≥ H ≥ 2^(E - 2) ≥ 2^1198 ≫ E^4`
  have hE_pow_dom : E ^ 4 < 2 ^ (E - 2) := by
    have h1 : ∀ k : ℕ, 44 ≤ k → (k + 2) ^ 4 < 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : (m + 1 + 2) ^ 4 ≤ 2 * (m + 2) ^ 4 := by
          have : (m + 1 + 2) ^ 4 = (m + 2) ^ 4 + 4 * (m + 2) ^ 3 + 6 * (m + 2) ^ 2 + 4 * (m + 2) + 1 := by ring
          have hm1 : 4 * (m + 2) ^ 3 + 6 * (m + 2) ^ 2 + 4 * (m + 2) + 1 ≤ (m + 2) ^ 4 := by
            have h12 : 12 ≤ m + 2 := by omega
            have hsq : (m + 2) ^ 2 ≤ (m + 2) ^ 3 := by nlinarith
            have hcu : 10 * (m + 2) ^ 3 ≤ (m + 2) ^ 4 := by nlinarith
            nlinarith
          omega
        have h2pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
    have hEsub : E - 2 + 2 = E := by omega
    have hres := h1 (E - 2) (by omega)
    rwa [hEsub] at hres
  have hEL : 1000 * E < L := by
    have h1 : 1000 * E ≤ E ^ 4 := by
      have : 1000 ≤ E ^ 3 := by
        calc 1000 ≤ 1200 ^ 3 := by norm_num
          _ ≤ E ^ 3 := Nat.pow_le_pow_left hE 3
      calc 1000 * E ≤ E ^ 3 * E := Nat.mul_le_mul_right E this
        _ = E ^ 4 := by ring
    omega
  have hL36 : 36 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Check `K < L`, `N < K`, `d_0 > 0`, `d_0 ≤ (E + 1) * θ_c`
  have hKstar_lo : (L : ℝ) / θ_c < (K_star L : ℝ) := by
    have hle : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have hne : (L : ℝ) / θ_c ≠ (K_star L : ℝ) := by
      intro heq
      have h1 : (L : ℝ) * Real.log 2 = (K_star L : ℝ) * Real.log 3 := by
        unfold θ_c at heq
        have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        rw [div_div_eq_mul_div, div_eq_iff h3] at heq; exact heq
      have hpow : (2 : ℝ) ^ L = (3 : ℝ) ^ (K_star L) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L),
          ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (K_star L)),
          Real.log_pow, Real.log_pow, h1]
      have hnat : 2 ^ L = 3 ^ (K_star L) := by exact_mod_cast hpow
      have h2dvd : 2 ∣ 3 ^ (K_star L) := by rw [← hnat]; exact dvd_pow_self 2 (by omega)
      have h2dvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      omega
    exact lt_of_le_of_ne hle hne
  have hKstar_hi : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hd0_pos : 0 < (K : ℝ) * θ_c - (L : ℝ) := by
    have hK_ge : (K_star L : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h1 : (L : ℝ) < (K_star L : ℝ) * θ_c := (div_lt_iff₀ hth_pos).mp hKstar_lo
    nlinarith
  have hd0_le : (K : ℝ) * θ_c - (L : ℝ) ≤ ((u : ℝ) + 1) * θ_c := by
    have hKcast : (K : ℝ) = (K_star L : ℝ) + (u : ℝ) := Nat.cast_add _ _
    rw [hKcast]
    have h1 : (K_star L : ℝ) * θ_c < (L : ℝ) + θ_c := by
      have := mul_lt_mul_of_pos_right hKstar_hi hth_pos
      rwa [add_mul, div_mul_cancel₀ _ hth_pos.ne', one_mul] at this
    linarith
  have hKL : K < L := by
    have h1 : (K : ℝ) < (L : ℝ) / θ_c + 1 + (u : ℝ) := by
      have hKcast : (K : ℝ) = (K_star L : ℝ) + (u : ℝ) := Nat.cast_add _ _
      linarith
    have h2 : (L : ℝ) / θ_c < (53 / 84 : ℝ) * (L : ℝ) := by
      rw [div_lt_iff₀ hth_pos]; nlinarith
    have h3 : (u : ℝ) ≤ (E : ℝ) := by exact_mod_cast hu
    have h4 : 1000 * (E : ℝ) < (L : ℝ) := by exact_mod_cast hEL
    have hE1200 : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
    have h5 : (K : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast h5
  have hN1 : 1 ≤ N := by omega
  have hNK : N < K := by
    have h1 : (L : ℝ) / θ_c < (K : ℝ) := by
      have hK_ge : (K_star L : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_add_right _ _
      linarith
    have h2 : (94 / 149 : ℝ) * (L : ℝ) < (L : ℝ) / θ_c := by
      rw [lt_div_iff₀ hth_pos]; nlinarith
    have h3 : (N : ℝ) ≤ (E : ℝ) := by
      have : N ≤ E := by omega
      exact_mod_cast this
    have h4 : 1000 * (E : ℝ) < (L : ℝ) := by exact_mod_cast hEL
    have h5 : (N : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast h5
  -- Convert card ratio to Bernoulli probability ratio
  have hlo := (theorem_skip_free_cycle_lemma_EKL_lower L K (by omega) hKL hd0_pos).2
  set d₀ : ℝ := (K : ℝ) * θ_c - (L : ℝ)
  have hexp_d0 : Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 101 / 100 := by
    have hd_arg : p_c * d₀ ^ 2 / (q_c * (L : ℝ)) ≤ 1 / 200 := by
      have hd_ub : d₀ ≤ 2 * (E : ℝ) := by
        have : (u : ℝ) + 1 ≤ (E : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hu 1
        have hE1200 : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
        nlinarith
      have hd_sq : d₀ ^ 2 ≤ 4 * (E : ℝ) ^ 2 := by nlinarith
      have hE4_L : (E : ℝ) ^ 4 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le hE_pow_dom (le_trans hHlo hHL))
      have hE1200 : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
      have hE2_le : 1440000 * (E : ℝ) ^ 2 ≤ (E : ℝ) ^ 4 := by
        have h1 : (1440000 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (E : ℝ)]
      have hE2_nn : 0 ≤ (E : ℝ) ^ 2 := sq_nonneg _
      rw [div_le_iff₀ (by positivity)]
      calc p_c * d₀ ^ 2 ≤ (53 / 84 : ℝ) * (4 * (E : ℝ) ^ 2) :=
            mul_le_mul hp2.le hd_sq (sq_nonneg _) (by norm_num)
        _ ≤ (1 / 200 : ℝ) * ((31 / 84 : ℝ) * (E : ℝ) ^ 4) := by linarith
        _ ≤ (1 / 200 : ℝ) * (q_c * (L : ℝ)) := by
            have hqL : (31 / 84 : ℝ) * (E : ℝ) ^ 4 ≤ q_c * (L : ℝ) :=
              mul_le_mul hq1.le hE4_L.le (by positivity) hq_pos.le
            linarith
    have hu4 := exp_upper_deg4 (x := 1 / 200) (by norm_num) (by norm_num)
    have hmono := Real.exp_le_exp.mpr hd_arg
    norm_num at hu4; linarith
  have hEKL_prob_pos : 0 < EKL_prob L K :=
    lt_of_lt_of_le (by positivity) hlo
  have hcard_ratio : (((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).card : ℝ) / ((EKL_set L K).card : ℝ) =
      (∑ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N), bernWeight p_c Z) / EKL_prob L K := by
    rw [EKL_prob_eq_card_mul]
    have hconst : ∀ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N),
        bernWeight p_c Z = p_c ^ K * q_c ^ (L - K) := by
      intro Z hZ
      have hmem := (Finset.mem_filter.mp hZ).1
      unfold EKL_set at hmem
      unfold bernWeight q_c; rw [(Finset.mem_filter.mp hmem).2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hpq_ne : p_c ^ K * q_c ^ (L - K) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_mul_right _ _ hpq_ne]
  rw [hcard_ratio]
  -- Group filtered `Z` by `S_pre ∈ Finset.Ioc B (L - 1)`
  have hS_pre_bound : ∀ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N),
      S_pre_of Z N ∈ Finset.Ioc B (L - 1) := by
    intro Z hZ
    have ⟨hmem, hB⟩ := Finset.mem_filter.mp hZ
    have ⟨hs1, _, hL_eq, _, _⟩ := EKL_split_pieces Z hmem hN1 hNK
    rw [Finset.mem_Ioc]; unfold S_pre_of at hB ⊢; omega
  have hsum_group : ∑ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N), bernWeight p_c Z ≤
      ∑ s_pre ∈ Finset.Ioc B (L - 1), negBinSumPMF N s_pre * EKL_prob (L - s_pre) (K - N) := by
    have hfib := Finset.sum_fiberwise_of_maps_to hS_pre_bound (fun Z => bernWeight p_c Z)
    rw [← hfib]
    refine Finset.sum_le_sum fun s_pre hs_pre => ?_
    have hs_mem := Finset.mem_Ioc.mp hs_pre
    have hNs : N ≤ s_pre := by omega
    have hL_eq : (L - s_pre) + s_pre = L := Nat.sub_add_cancel (by omega)
    -- Inject the fiber into `EKL_set (L - s_pre) (K - N) ×ˢ RightBitstrings N s_pre`
    let Φ : (Fin L → Bool) → (Fin (L - s_pre) → Bool) × (Fin s_pre → Bool) :=
      fun Z => (fun i => Z ⟨i.val, by have := i.isLt; omega⟩, fun j => Z ⟨(L - s_pre) + j.val, by have := j.isLt; omega⟩)
    have hmaps : ∀ Z ∈ ((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).filter (fun Z => S_pre_of Z N = s_pre),
        Φ Z ∈ EKL_set (L - s_pre) (K - N) ×ˢ RightBitstrings N s_pre := by
      intro Z hZ
      have ⟨hZ1, hseq⟩ := Finset.mem_filter.mp hZ
      have hZmem := (Finset.mem_filter.mp hZ1).1
      have hZcnt : countTrue Z = K := by unfold EKL_set at hZmem; exact (Finset.mem_filter.mp hZmem).2.1
      have hZsurv : ∀ t : Fin L, (countTruePrefix Z (t.val + 1) : ℝ) > p_c * ((t.val : ℝ) + 1) := by
        unfold EKL_set at hZmem; exact (Finset.mem_filter.mp hZmem).2.2
      have ⟨hs_lt, hZs, hpref_s⟩ := splitPos_spec Z N hN1 (by omega)
      have hsp_eq : splitPos Z N = L - s_pre := by unfold S_pre_of at hseq; omega
      have hcat : concatBits hL_eq (Φ Z).1 (Φ Z).2 = Z := by
        funext i; unfold concatBits; split_ifs with hi
        · rfl
        · dsimp [Φ]; congr 1; apply Fin.ext; dsimp; omega
      have hZL_cnt : countTrue (Φ Z).1 = K - N := by
        have h1 := countTruePrefix_concat_left hL_eq (Φ Z).1 (Φ Z).2 (L - s_pre) le_rfl
        rw [hcat, countTruePrefix_eq_countTrue] at h1
        calc countTrue (Φ Z).1 = countTruePrefix Z (L - s_pre) := h1.symm
          _ = countTruePrefix Z (splitPos Z N) := by rw [hsp_eq]
          _ = K - N := by rw [hpref_s, hZcnt]
      have hZR_cnt : countTrue (Φ Z).2 = N := by
        have h1 := countTrue_concat hL_eq (Φ Z).1 (Φ Z).2
        rw [hcat, hZcnt, hZL_cnt] at h1; omega
      rw [Finset.mem_product]
      constructor
      · unfold EKL_set; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hZL_cnt, fun t => ?_⟩
        have h1 := countTruePrefix_concat_left hL_eq (Φ Z).1 (Φ Z).2 (t.val + 1) (by omega)
        rw [hcat] at h1; rw [← h1]
        exact hZsurv ⟨t.val, by have := t.isLt; omega⟩
      · have hSpos : 0 < s_pre := by omega
        unfold RightBitstrings; simp only [hSpos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hZR_cnt⟩
        dsimp [Φ]; convert hZs using 2; apply Fin.ext; dsimp; omega
    have hinj : Set.InjOn Φ (((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).filter (fun Z => S_pre_of Z N = s_pre)) := by
      intro Z₁ _ Z₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i
      by_cases hi : i.val < L - s_pre
      · exact congrFun h1 ⟨i.val, hi⟩
      · have hj : i.val - (L - s_pre) < s_pre := by have := i.isLt; omega
        have h2' := congrFun h2 ⟨i.val - (L - s_pre), hj⟩
        dsimp [Φ] at h2'
        have hi_eq : (⟨(L - s_pre) + (i.val - (L - s_pre)), by omega⟩ : Fin L) = i := by
          apply Fin.ext; dsimp; omega
        rwa [hi_eq] at h2'
    have hwt : ∀ Z ∈ ((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).filter (fun Z => S_pre_of Z N = s_pre),
        bernWeight p_c Z = bernWeight p_c (Φ Z).1 * bernWeight p_c (Φ Z).2 := by
      intro Z _
      have hcat : concatBits hL_eq (Φ Z).1 (Φ Z).2 = Z := by
        funext i; unfold concatBits; split_ifs with hi
        · rfl
        · dsimp [Φ]; congr 1; apply Fin.ext; dsimp; omega
      conv_lhs => rw [← hcat]
      exact bernWeight_concat hL_eq p_c (Φ Z).1 (Φ Z).2
    have hnn_prod : ∀ p ∈ EKL_set (L - s_pre) (K - N) ×ˢ RightBitstrings N s_pre,
        0 ≤ bernWeight p_c p.1 * bernWeight p_c p.2 := fun p _ => by
      have : 0 ≤ 1 - p_c := by unfold q_c at hq_pos; linarith
      unfold bernWeight; positivity
    have hle_prod : ∑ Z ∈ ((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).filter (fun Z => S_pre_of Z N = s_pre),
          bernWeight p_c Z ≤
        ∑ p ∈ EKL_set (L - s_pre) (K - N) ×ˢ RightBitstrings N s_pre,
          bernWeight p_c p.1 * bernWeight p_c p.2 := by
      rw [Finset.sum_congr rfl hwt]
      have himg_sub : (((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).filter (fun Z => S_pre_of Z N = s_pre)).image Φ ⊆
          EKL_set (L - s_pre) (K - N) ×ˢ RightBitstrings N s_pre := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨Z, hZ, rfl⟩; exact hmaps Z hZ
      calc ∑ Z ∈ _, bernWeight p_c (Φ Z).1 * bernWeight p_c (Φ Z).2
          = ∑ p ∈ ((((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).filter (fun Z => S_pre_of Z N = s_pre)).image Φ),
              bernWeight p_c p.1 * bernWeight p_c p.2 :=
            (Finset.sum_image (f := fun p : (Fin (L - s_pre) → Bool) × (Fin s_pre → Bool) =>
              bernWeight p_c p.1 * bernWeight p_c p.2) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ p ∈ EKL_set (L - s_pre) (K - N) ×ˢ RightBitstrings N s_pre,
              bernWeight p_c p.1 * bernWeight p_c p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun p hp _ => hnn_prod p hp)
    calc ∑ Z ∈ _, bernWeight p_c Z
        ≤ ∑ p ∈ EKL_set (L - s_pre) (K - N) ×ˢ RightBitstrings N s_pre,
            bernWeight p_c p.1 * bernWeight p_c p.2 := hle_prod
      _ = (∑ Z_L ∈ EKL_set (L - s_pre) (K - N), bernWeight p_c Z_L) *
            (∑ Z_R ∈ RightBitstrings N s_pre, bernWeight p_c Z_R) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun Z_L _ => by
            dsimp only; rw [← Finset.mul_sum]
      _ = negBinSumPMF N s_pre * EKL_prob (L - s_pre) (K - N) := by
          have hRconst : ∀ Z_R ∈ RightBitstrings N s_pre, bernWeight p_c Z_R = p_c ^ N * q_c ^ (s_pre - N) := by
            intro Z_R hZR
            have hSpos : 0 < s_pre := by omega
            unfold RightBitstrings at hZR; simp only [hSpos, ↓reduceDIte] at hZR
            unfold bernWeight q_c; rw [(Finset.mem_filter.mp hZR).2.2]
          rw [Finset.sum_congr rfl hRconst, Finset.sum_const, RightBitstrings_card N s_pre hN1 hNs,
            nsmul_eq_mul]
          unfold negBinSumPMF EKL_prob; simp only [hNs, ↓reduceIte]; ring
  -- Split `Finset.Ioc B (L - 1)` at `L / 2`
  have hBL2 : B ≤ L / 2 := by omega
  have hsplit_Ioc : Finset.Ioc B (L - 1) = Finset.Ioc B (L / 2) ∪ Finset.Ioc (L / 2) (L - 1) := by
    ext s; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_Ioc : Disjoint (Finset.Ioc B (L / 2)) (Finset.Ioc (L / 2) (L - 1)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hdiv_split : (∑ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N), bernWeight p_c Z) / EKL_prob L K ≤
      (∑ s_pre ∈ Finset.Ioc B (L / 2), negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K)) +
      (∑ s_pre ∈ Finset.Ioc (L / 2) (L - 1), negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K)) := by
    calc _ ≤ (∑ s_pre ∈ Finset.Ioc B (L - 1), negBinSumPMF N s_pre * EKL_prob (L - s_pre) (K - N)) / EKL_prob L K :=
          div_le_div_of_nonneg_right hsum_group hEKL_prob_pos.le
      _ = (∑ s_pre ∈ Finset.Ioc B (L / 2), negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K)) +
          (∑ s_pre ∈ Finset.Ioc (L / 2) (L - 1), negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K)) := by
          rw [hsplit_Ioc, Finset.sum_union hdisj_Ioc, add_div, Finset.sum_div, Finset.sum_div]
          congr 1 <;> refine Finset.sum_congr rfl fun s _ => by ring
  -- Subcase Ia: `B < s_pre ≤ L / 2`
  have hIa : ∑ s_pre ∈ Finset.Ioc B (L / 2),
        negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K) ≤
      270 * (1 + (B : ℝ)) * Real.exp (-(N : ℝ) * (38 / 1000 : ℝ)) := by
    have hRN_pt : ∀ s_pre ∈ Finset.Ioc B (L / 2),
        negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K) ≤
          270 * ((1 + (s_pre : ℝ)) * negBinSumPMF N s_pre) := by
      intro s_pre hs
      have hs' := Finset.mem_Ioc.mp hs
      have hpmf_nn : 0 ≤ negBinSumPMF N s_pre := by unfold negBinSumPMF; split_ifs <;> positivity
      by_cases hempty : (EKL_set (L - s_pre) (K - N)).card = 0
      · rw [EKL_prob_eq_card_mul, hempty]; simp; positivity
      · have hne : (EKL_set (L - s_pre) (K - N)).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
        rcases hne with ⟨Z₀, hZ₀⟩
        have hSsuf12 : 12 ≤ L - s_pre := by omega
        have hm1 : 1 ≤ K - N := by omega
        have hmS : K - N ≤ L - s_pre := by
          have hcnt : countTrue Z₀ = K - N := by unfold EKL_set at hZ₀; exact (Finset.mem_filter.mp hZ₀).2.1
          rw [← hcnt]; unfold countTrue; exact le_trans (Finset.card_filter_le _ _) (by simp)
        have hh_pos : 0 < ((K - N : ℕ) : ℝ) * θ_c - ((L - s_pre : ℕ) : ℝ) := by
          unfold EKL_set at hZ₀
          have ⟨hcnt, hsurv⟩ := (Finset.mem_filter.mp hZ₀).2
          have hlast := hsurv ⟨L - s_pre - 1, by omega⟩
          have hidx : L - s_pre - 1 + 1 = L - s_pre := by omega
          rw [hidx, countTruePrefix_eq_countTrue, hcnt] at hlast
          have hmul : θ_c * p_c = 1 := by
            unfold θ_c p_c; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
              (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
          have h1 := mul_lt_mul_of_pos_left hlast hth_pos
          have hcast : ((L - s_pre - 1 : ℕ) : ℝ) + 1 = ((L - s_pre : ℕ) : ℝ) := by
            exact_mod_cast hidx
          rw [hcast] at h1
          have h2 : θ_c * (p_c * ((L - s_pre : ℕ) : ℝ)) = ((L - s_pre : ℕ) : ℝ) := by
            rw [← mul_assoc, hmul, one_mul]
          linarith
        have hRN := theorem_explicit_ballot_RN_and_geom_K_tail.1 L K (L - s_pre) (K - N)
          hL36 hKL hd0_pos hSsuf12 hm1 hmS hh_pos
        have hratio_le : (L : ℝ) / ((L - s_pre : ℕ) : ℝ) ≤ 2 := by
          have hden_pos : (0 : ℝ) < ((L - s_pre : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_iff₀ hden_pos]
          have : L ≤ 2 * (L - s_pre) := by omega
          exact_mod_cast this
        have hrpow_le : ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ 3 := by
          have h1 : ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hratio_le (by norm_num)
          have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
            have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = 8 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
          linarith
        have hh_le : (((K - N : ℕ) : ℝ) * θ_c - ((L - s_pre : ℕ) : ℝ) + 1) / (d₀ + 1) ≤
            1 + (s_pre : ℝ) := by
          have hKsub : ((K - N : ℕ) : ℝ) = (K : ℝ) - (N : ℝ) := Nat.cast_sub (le_of_lt hNK)
          have hLsub : ((L - s_pre : ℕ) : ℝ) = (L : ℝ) - (s_pre : ℝ) := Nat.cast_sub (by omega)
          rw [hKsub, hLsub, div_le_iff₀ (by linarith)]
          have hN_th : 0 ≤ (N : ℝ) * θ_c := by positivity
          nlinarith
        have hRN_le : EKL_prob (L - s_pre) (K - N) / EKL_prob L K ≤ 270 * (1 + (s_pre : ℝ)) := by
          have hfac1 : (41 / (47 / 100 : ℝ)) * ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) *
              Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 270 := by
            have h1 : (41 / (47 / 100 : ℝ)) * ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤
                (41 / (47 / 100 : ℝ)) * 3 := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
            calc _ ≤ ((41 / (47 / 100 : ℝ)) * 3) * (101 / 100 : ℝ) :=
                  mul_le_mul h1 hexp_d0 (Real.exp_pos _).le (by norm_num)
              _ ≤ 270 := by norm_num
          have h3 : (0 : ℝ) ≤ (((K - N : ℕ) : ℝ) * θ_c - ((L - s_pre : ℕ) : ℝ) + 1) / (d₀ + 1) := by positivity
          exact le_trans hRN (mul_le_mul hfac1 hh_le h3 (by norm_num))
        calc negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K)
            ≤ negBinSumPMF N s_pre * (270 * (1 + (s_pre : ℝ))) :=
              mul_le_mul_of_nonneg_left hRN_le hpmf_nn
          _ = 270 * ((1 + (s_pre : ℝ)) * negBinSumPMF N s_pre) := by ring
    have hBN_ge : (47 / 25 : ℝ) ≤ (B : ℝ) / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hNpos]
      have hnat : 47 * N ≤ 25 * B := by omega
      have hcast : (47 : ℝ) * (N : ℝ) ≤ 25 * (B : ℝ) := by exact_mod_cast hnat
      linarith
    have hBN_gt : (N : ℝ) / p_c < (B : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (47 / 25 : ℝ) * (N : ℝ) ≤ (B : ℝ) := (le_div_iff₀ hNpos).mp hBN_ge
      rw [div_lt_iff₀ hp_pos]; nlinarith
    have ⟨hsum_nb, htsum_nb⟩ := (theorem_negbin_linear_chernoff_tail N B hN1 hBN_gt).2
    have hcr := cramerRatePc_ge_of_ge_47_25 hBN_ge
    calc ∑ s_pre ∈ Finset.Ioc B (L / 2), _
        ≤ ∑ s_pre ∈ Finset.Ioc B (L / 2), 270 * ((1 + (s_pre : ℝ)) * negBinSumPMF N s_pre) :=
          Finset.sum_le_sum hRN_pt
      _ = 270 * ∑ s_pre ∈ Finset.Ioc B (L / 2),
            (if B < s_pre then (1 + (s_pre : ℝ)) * negBinSumPMF N s_pre else 0) := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun s hs => by
            have hBs : B < s := (Finset.mem_Ioc.mp hs).1
            simp only [hBs, ↓reduceIte]
      _ ≤ 270 * ∑' s : ℕ, (if B < s then (1 + (s : ℝ)) * negBinSumPMF N s else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine hsum_nb.sum_le_tsum _ fun s _ => ?_
          split_ifs
          · have : 0 ≤ negBinSumPMF N s := by unfold negBinSumPMF; split_ifs <;> positivity
            positivity
          · exact le_rfl
      _ ≤ 270 * ((1 + (B : ℝ)) * Real.exp (-(N : ℝ) * cramerRatePc ((B : ℝ) / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left htsum_nb (by norm_num)
      _ ≤ 270 * (1 + (B : ℝ)) * Real.exp (-(N : ℝ) * (38 / 1000 : ℝ)) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
          exact Real.exp_le_exp.mpr (by nlinarith)
  -- Subcase Ib: `L / 2 < s_pre ≤ L - 1`
  have hIb : ∑ s_pre ∈ Finset.Ioc (L / 2) (L - 1),
        negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K) ≤
      (H : ℝ)⁻¹ := by
    have hEKL_inv : (EKL_prob L K)⁻¹ ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 2) := by
      have hlo2 : (1 / 3 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2) ≤ EKL_prob L K := by
        have hexp_lo : (100 / 101 : ℝ) ≤ Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) := by
          rw [show -(p_c * d₀ ^ 2) / (q_c * (L : ℝ)) = -(p_c * d₀ ^ 2 / (q_c * (L : ℝ))) by ring,
            Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          linarith
        have hL32_pos : 0 < (L : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hL_pos _
        have ha : (1 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2) ≤ (d₀ + 1) / (L : ℝ) ^ ((3 : ℝ) / 2) :=
          div_le_div_of_nonneg_right (by linarith) hL32_pos.le
        calc (1 / 3 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2)
            ≤ (47 / 100 : ℝ) * ((1 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2)) * (100 / 101 : ℝ) := by
              rw [show (47 / 100 : ℝ) * ((1 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2)) * (100 / 101 : ℝ) =
                (47 / 101 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2) by ring]
              exact div_le_div_of_nonneg_right (by norm_num) hL32_pos.le
          _ ≤ (47 / 100 : ℝ) * ((d₀ + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) *
                Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hexp_lo (by norm_num)
                (mul_nonneg (by norm_num) (div_nonneg (by linarith) hL32_pos.le))
          _ ≤ EKL_prob L K := hlo
      rw [inv_le_comm₀ hEKL_prob_pos (by positivity)]
      calc (3 * (L : ℝ) ^ ((3 : ℝ) / 2))⁻¹ = (1 / 3 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2) := by
            field_simp
        _ ≤ EKL_prob L K := hlo2
    have hL2N_100 : (100 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hNpos]
      have : 100 * N ≤ L / 2 := by omega
      exact_mod_cast this
    have hL2N_gt : (N : ℝ) / p_c < ((L / 2 : ℕ) : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := (le_div_iff₀ hNpos).mp hL2N_100
      rw [div_lt_iff₀ hp_pos]; nlinarith
    have ⟨hsum_nb2, htsum_nb2⟩ := (theorem_negbin_linear_chernoff_tail N (L / 2) hN1 hL2N_gt).2
    have hcr2 := cramerRatePc_large hL2N_100
    have hN_cr : (L : ℝ) / 5 ≤ (N : ℝ) * cramerRatePc (((L / 2 : ℕ) : ℝ) / (N : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (N : ℝ) * ((1 / 2 : ℝ) * (((L / 2 : ℕ) : ℝ) / (N : ℝ))) = ((L / 2 : ℕ) : ℝ) / 2 := by
        field_simp [hNpos.ne']
      have h2 : (L : ℝ) / 5 ≤ ((L / 2 : ℕ) : ℝ) / 2 := by
        have : 2 * L ≤ 5 * (L / 2) := by omega
        have hcast : (2 : ℝ) * (L : ℝ) ≤ 5 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h3 := mul_le_mul_of_nonneg_left hcr2 hNpos.le
      linarith
    have hL32_nn : 0 ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have hsum_le : ∑ s_pre ∈ Finset.Ioc (L / 2) (L - 1),
          negBinSumPMF N s_pre * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K) ≤
        3 * (L : ℝ) ^ ((3 : ℝ) / 2) * ((1 + ((L / 2 : ℕ) : ℝ)) * Real.exp (-(L : ℝ) / 5)) := by
      calc ∑ s_pre ∈ Finset.Ioc (L / 2) (L - 1), _
          ≤ ∑ s_pre ∈ Finset.Ioc (L / 2) (L - 1),
              (3 * (L : ℝ) ^ ((3 : ℝ) / 2)) *
                (if L / 2 < s_pre then (1 + (s_pre : ℝ)) * negBinSumPMF N s_pre else 0) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hlt : L / 2 < s := (Finset.mem_Ioc.mp hs).1
            simp only [hlt, ↓reduceIte]
            have hpmf_nn : 0 ≤ negBinSumPMF N s := negBinSumPMF_nonneg N s
            have hquot : EKL_prob (L - s) (K - N) / EKL_prob L K ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [div_eq_mul_inv]
              calc EKL_prob (L - s) (K - N) * (EKL_prob L K)⁻¹
                  ≤ 1 * (3 * (L : ℝ) ^ ((3 : ℝ) / 2)) :=
                    mul_le_mul (EKL_prob_le_one _ _) hEKL_inv (inv_nonneg.mpr hEKL_prob_pos.le) zero_le_one
                _ = 3 * (L : ℝ) ^ ((3 : ℝ) / 2) := one_mul _
            have h1s : 1 ≤ 1 + (s : ℝ) := by linarith
            calc negBinSumPMF N s * (EKL_prob (L - s) (K - N) / EKL_prob L K)
                ≤ negBinSumPMF N s * (3 * (L : ℝ) ^ ((3 : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_left hquot hpmf_nn
              _ = (1 * negBinSumPMF N s) * (3 * (L : ℝ) ^ ((3 : ℝ) / 2)) := by ring
              _ ≤ ((1 + (s : ℝ)) * negBinSumPMF N s) * (3 * (L : ℝ) ^ ((3 : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1s hpmf_nn) hL32_nn
              _ = 3 * (L : ℝ) ^ ((3 : ℝ) / 2) * ((1 + (s : ℝ)) * negBinSumPMF N s) := by ring
        _ = 3 * (L : ℝ) ^ ((3 : ℝ) / 2) *
              ∑ s_pre ∈ Finset.Ioc (L / 2) (L - 1),
                (if L / 2 < s_pre then (1 + (s_pre : ℝ)) * negBinSumPMF N s_pre else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 2) *
              ∑' s : ℕ, (if L / 2 < s then (1 + (s : ℝ)) * negBinSumPMF N s else 0) := by
            refine mul_le_mul_of_nonneg_left ?_ hL32_nn
            refine hsum_nb2.sum_le_tsum _ fun s _ => ?_
            split_ifs
            · exact mul_nonneg (by positivity) (negBinSumPMF_nonneg N s)
            · exact le_rfl
        _ ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 2) *
              ((1 + ((L / 2 : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * cramerRatePc (((L / 2 : ℕ) : ℝ) / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left htsum_nb2 hL32_nn
        _ ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 2) * ((1 + ((L / 2 : ℕ) : ℝ)) * Real.exp (-(L : ℝ) / 5)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hL32_nn
            exact Real.exp_le_exp.mpr (by linarith)
    -- Crush `3 * L^(3/2) * (1 + L/2) * exp(-L/5) ≤ L^(-1) ≤ H^(-1)` via `exp(x) ≥ x^5 / 120`!
    have hcrush : 3 * (L : ℝ) ^ ((3 : ℝ) / 2) * ((1 + ((L / 2 : ℕ) : ℝ)) * Real.exp (-(L : ℝ) / 5)) ≤ (L : ℝ)⁻¹ := by
      have hL_ge : (120000 : ℝ) ≤ (L : ℝ) := by
        have : 120000 ≤ L := by omega
        exact_mod_cast this
      have hL32 : (L : ℝ) ^ ((3 : ℝ) / 2) ≤ (L : ℝ) ^ 2 := by
        have h1 : (L : ℝ) ^ ((3 : ℝ) / 2) ≤ (L : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        simpa using h1
      have h1L2 : 1 + ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
        have : 1 + L / 2 ≤ L := by omega
        exact_mod_cast this
      have hexp5 : ((L : ℝ) / 5) ^ 5 / 120 ≤ Real.exp ((L : ℝ) / 5) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) / 5) 6
        have hterm : ((L : ℝ) / 5) ^ 5 / (Nat.factorial 5 : ℝ) ≤
            ∑ m ∈ Finset.range 6, ((L : ℝ) / 5) ^ m / (Nat.factorial m : ℝ) :=
          Finset.single_le_sum (f := fun m => ((L : ℝ) / 5) ^ m / (Nat.factorial m : ℝ))
            (fun m _ => by positivity) (by simp)
        norm_num [Nat.factorial] at hterm; linarith
      have hexp_inv : Real.exp (-(L : ℝ) / 5) ≤ 120 / ((L : ℝ) / 5) ^ 5 := by
        rw [show -(L : ℝ) / 5 = -((L : ℝ) / 5) by ring, Real.exp_neg,
          show 120 / ((L : ℝ) / 5) ^ 5 = (((L : ℝ) / 5) ^ 5 / 120)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) hexp5
      calc 3 * (L : ℝ) ^ ((3 : ℝ) / 2) * ((1 + ((L / 2 : ℕ) : ℝ)) * Real.exp (-(L : ℝ) / 5))
          ≤ 3 * (L : ℝ) ^ 2 * ((L : ℝ) * (120 / ((L : ℝ) / 5) ^ 5)) := by
            have h1 : (1 + ((L / 2 : ℕ) : ℝ)) * Real.exp (-(L : ℝ) / 5) ≤
                (L : ℝ) * (120 / ((L : ℝ) / 5) ^ 5) :=
              mul_le_mul h1L2 hexp_inv (Real.exp_pos _).le hL_pos.le
            exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
        _ = 1125000 / (L : ℝ) ^ 2 := by field_simp [hL_pos.ne']; ring
        _ ≤ (L : ℝ)⁻¹ := by
            rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hL_pos]
            have hL_big : (1125000 : ℝ) ≤ (L : ℝ) := by
              have h1 : 1125000 ≤ 1200 ^ 4 := by norm_num
              have h2 : 1200 ^ 4 ≤ E ^ 4 := Nat.pow_le_pow_left hE 4
              have h3 : 1125000 ≤ L := by omega
              exact_mod_cast h3
            nlinarith
    have hLH_inv : (L : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ := inv_anti₀ hH_pos (by exact_mod_cast hHL)
    linarith
  linarith

/-! ### Reciprocity Identity for Swap Cosine Phase -/

/-- Exact reciprocity bound on a single ballot-safe swap factor `‖(1 + e(ξ Δ_j / 3^K)) / 2‖`:
whenever `2^{R_0} * ξ ≡ ℓ (mod 3^K)` and `m_j = n_j + R_0 ≤ E`, writing `ℓ = 2^v * c_odd`
(with `v ≤ m_j`) and `z_0 = -((3 : ZMod (2^E))⁻¹)^K`, we get
`‖(1 + e(ξ * (3^{2j+1} * 2^{-n_j} mod 3^K) / 3^K)) / 2‖ ≤ |cos(π * (c_odd * 3^{2j+1}) * z_0.val / 2^{m_j - v})| + π * |ℓ| / 3^{K - (2j + 1)}`. -/
private lemma reciprocity_swap_cos_bound (K R₀ n_j j E : ℕ) (ξ ℓ : ℤ)
    (hj : 2 * j + 1 < K) (hmE : n_j + R₀ ≤ E)
    (hcong : ((2 ^ R₀ : ℤ) * ξ : ZMod (3 ^ K)) = (ℓ : ZMod (3 ^ K)))
    (_hℓ0 : ℓ ≠ 0) (hv_le : (Int.natAbs ℓ).factorization 2 ≤ n_j + R₀) :
    let m_j := n_j + R₀
    let v := (Int.natAbs ℓ).factorization 2
    let c_odd : ℤ := ℓ / (2 ^ v : ℤ)
    let z₀ : ZMod (2 ^ E) := -(((3 : ZMod (2 ^ E))⁻¹) ^ K)
    let Δ_j : ZMod (3 ^ K) := (3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (((2 : ZMod (3 ^ K))⁻¹) ^ n_j)
    ‖(1 + eTorus ((ξ : ℝ) * (Δ_j.val : ℝ) / (3 ^ K : ℝ))) / 2‖ ≤
      |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ (2 * j + 1) : ℤ) : ℝ) * (z₀.val : ℝ) /
        (2 ^ (m_j - v) : ℝ))| +
      Real.pi * |(ℓ : ℝ)| / (3 ^ (K - (2 * j + 1)) : ℝ) := by
  intro m_j v c_odd z₀ Δ_j
  have hne3K : NeZero (3 ^ K) := ⟨by positivity⟩
  have hne2E : NeZero (2 ^ E) := ⟨by positivity⟩
  set k_j := K - (2 * j + 1)
  have hkj_pos : 1 ≤ k_j := by omega
  have h3K_split : 3 ^ K = 3 ^ (2 * j + 1) * 3 ^ k_j := by
    rw [← pow_add]; congr 1; omega
  have hne3kj : NeZero (3 ^ k_j) := ⟨by positivity⟩
  have hne2mj : NeZero (2 ^ m_j) := ⟨by positivity⟩
  -- Define `q_j = (3^{2j+1} * z₀.val) % 2^{m_j}` so `2^{m_j} ∣ (1 + q_j * 3^{k_j})`!
  set q_j : ℕ := (3 ^ (2 * j + 1) * z₀.val) % 2 ^ m_j
  have hq_dvd : 2 ^ m_j ∣ 1 + q_j * 3 ^ k_j := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hq_mod : (q_j : ZMod (2 ^ m_j)) = ((3 ^ (2 * j + 1) * z₀.val : ℕ) : ZMod (2 ^ m_j)) := by
      dsimp [q_j]; rw [ZMod.natCast_mod]
    rw [hq_mod]; push_cast
    rw [show (3 : ZMod (2 ^ m_j)) ^ (2 * j + 1) * (z₀.val : ZMod (2 ^ m_j)) * (3 : ZMod (2 ^ m_j)) ^ k_j =
        (3 : ZMod (2 ^ m_j)) ^ K * (z₀.val : ZMod (2 ^ m_j)) by
      rw [mul_right_comm, ← pow_add, show 2 * j + 1 + k_j = K by omega]]
    have hdvd_pow : 2 ^ m_j ∣ 2 ^ E := Nat.pow_dvd_pow 2 hmE
    have hcast_z0 : (z₀.val : ZMod (2 ^ m_j)) = ZMod.castHom hdvd_pow (ZMod (2 ^ m_j)) z₀ := by
      have h1 := congrArg (ZMod.castHom hdvd_pow (ZMod (2 ^ m_j))) (ZMod.natCast_zmod_val z₀)
      simpa only [map_natCast] using h1
    have h3K_z0 : (3 : ZMod (2 ^ E)) ^ K * z₀ = -1 := by
      dsimp [z₀]
      have h3unit : IsUnit (3 : ZMod (2 ^ E)) := by
        simpa using (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr (Nat.Coprime.pow_right E (by decide))
      have h3inv : (3 : ZMod (2 ^ E)) * (3 : ZMod (2 ^ E))⁻¹ = 1 := ZMod.mul_inv_of_unit 3 h3unit
      rw [mul_neg, ← mul_pow, h3inv, one_pow]
    have hmap := congrArg (ZMod.castHom hdvd_pow (ZMod (2 ^ m_j))) h3K_z0
    simp only [map_mul, map_pow, map_ofNat, map_neg, map_one] at hmap
    rw [hcast_z0, hmap]; ring
  set M_j : ℕ := (1 + q_j * 3 ^ k_j) / 2 ^ m_j
  have hM_eq : 2 ^ m_j * M_j = 1 + q_j * 3 ^ k_j := Nat.mul_div_cancel' hq_dvd
  -- Show `(ξ : ZMod (3^K)) * Δ_j = 3^{2j+1} * (ℓ * M_j) (mod 3^K)`
  have h2unit_3K : IsUnit (2 : ZMod (3 ^ K)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr (Nat.Coprime.pow_right K (by decide))
  have h2inv_3K : (2 : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 2 h2unit_3K
  have hΔ_mul : (ξ : ZMod (3 ^ K)) * Δ_j =
      ((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * ((ℓ : ZMod (3 ^ K)) * (M_j : ZMod (3 ^ K))) := by
    have h2m_inv : ((2 : ZMod (3 ^ K)) ^ m_j) * (((2 : ZMod (3 ^ K))⁻¹) ^ m_j) = 1 := by
      rw [← mul_pow, h2inv_3K, one_pow]
    -- Multiply both sides by `(2 : ZMod (3^K)) ^ m_j`!
    have hmul_eq : ((2 : ZMod (3 ^ K)) ^ m_j) * ((ξ : ZMod (3 ^ K)) * Δ_j) =
        ((2 : ZMod (3 ^ K)) ^ m_j) * (((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * ((ℓ : ZMod (3 ^ K)) * (M_j : ZMod (3 ^ K)))) := by
      have hLHS : ((2 : ZMod (3 ^ K)) ^ m_j) * ((ξ : ZMod (3 ^ K)) * Δ_j) =
          ((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * (ℓ : ZMod (3 ^ K)) := by
        dsimp [Δ_j, m_j]
        have h2n : ((2 : ZMod (3 ^ K)) ^ n_j) * (((2 : ZMod (3 ^ K))⁻¹) ^ n_j) = 1 := by
          rw [← mul_pow, h2inv_3K, one_pow]
        calc (2 : ZMod (3 ^ K)) ^ (n_j + R₀) * ((ξ : ZMod (3 ^ K)) * ((3 : ZMod (3 ^ K)) ^ (2 * j + 1) * ((2 : ZMod (3 ^ K))⁻¹) ^ n_j))
            = (3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (((2 : ZMod (3 ^ K)) ^ n_j * ((2 : ZMod (3 ^ K))⁻¹) ^ n_j) *
                (((2 ^ R₀ : ℤ) * ξ : ZMod (3 ^ K)))) := by
              rw [pow_add]; push_cast; ring
          _ = (3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (ℓ : ZMod (3 ^ K)) := by
              rw [h2n, one_mul, hcong]
      have hRHS : ((2 : ZMod (3 ^ K)) ^ m_j) * (((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * ((ℓ : ZMod (3 ^ K)) * (M_j : ZMod (3 ^ K)))) =
          ((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * (ℓ : ZMod (3 ^ K)) := by
        have hcastM : ((2 : ZMod (3 ^ K)) ^ m_j) * (M_j : ZMod (3 ^ K)) =
            1 + (q_j : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ k_j := by
          have := congrArg (fun x : ℕ => (x : ZMod (3 ^ K))) hM_eq
          push_cast at this; exact this
        have h3K_zero : ((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * ((3 : ZMod (3 ^ K)) ^ k_j) = 0 := by
          rw [← pow_add, show 2 * j + 1 + k_j = K by omega]
          exact_mod_cast ZMod.natCast_self (3 ^ K)
        calc (2 : ZMod (3 ^ K)) ^ m_j * ((3 : ZMod (3 ^ K)) ^ (2 * j + 1) * ((ℓ : ZMod (3 ^ K)) * (M_j : ZMod (3 ^ K))))
            = (3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (ℓ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ m_j * (M_j : ZMod (3 ^ K))) := by ring
          _ = (3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (ℓ : ZMod (3 ^ K)) * (1 + (q_j : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ k_j) := by
              rw [hcastM]
          _ = (3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (ℓ : ZMod (3 ^ K)) +
                (ℓ : ZMod (3 ^ K)) * (q_j : ZMod (3 ^ K)) * ((3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (3 : ZMod (3 ^ K)) ^ k_j) := by ring
          _ = (3 : ZMod (3 ^ K)) ^ (2 * j + 1) * (ℓ : ZMod (3 ^ K)) := by rw [h3K_zero, mul_zero, add_zero]
      rw [hLHS, hRHS]
    calc (ξ : ZMod (3 ^ K)) * Δ_j
        = ((2 : ZMod (3 ^ K)) ^ m_j * (((2 : ZMod (3 ^ K))⁻¹) ^ m_j)) * ((ξ : ZMod (3 ^ K)) * Δ_j) := by
            rw [h2m_inv, one_mul]
      _ = (((2 : ZMod (3 ^ K))⁻¹) ^ m_j) * (((2 : ZMod (3 ^ K)) ^ m_j) * ((ξ : ZMod (3 ^ K)) * Δ_j)) := by ring
      _ = (((2 : ZMod (3 ^ K))⁻¹) ^ m_j) * (((2 : ZMod (3 ^ K)) ^ m_j) *
            (((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * ((ℓ : ZMod (3 ^ K)) * (M_j : ZMod (3 ^ K))))) := by rw [hmul_eq]
      _ = ((2 : ZMod (3 ^ K)) ^ m_j * (((2 : ZMod (3 ^ K))⁻¹) ^ m_j)) *
            (((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * ((ℓ : ZMod (3 ^ K)) * (M_j : ZMod (3 ^ K)))) := by ring
      _ = ((3 : ZMod (3 ^ K)) ^ (2 * j + 1)) * ((ℓ : ZMod (3 ^ K)) * (M_j : ZMod (3 ^ K))) := by
            rw [h2m_inv, one_mul]
  -- Extract exact integer shift between `(ξ * Δ_j.val) / 3^K` and `(c_odd * 3^{2j+1} * z₀.val) / 2^{m_j - v} + ℓ / (2^{m_j} * 3^{k_j})`
  have hdvd_int : ((3 ^ K : ℕ) : ℤ) ∣ ξ * (Δ_j.val : ℤ) - (3 ^ (2 * j + 1) : ℤ) * (ℓ * (M_j : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hΔ_mul]; ring
  rcases hdvd_int with ⟨w_int, hw_int⟩
  have hℓ_fac : ℓ = (2 ^ v : ℤ) * c_odd := by
    have hdvd2 : (2 ^ v : ℕ) ∣ Int.natAbs ℓ := Nat.ordProj_dvd (Int.natAbs ℓ) 2
    have hdvd2_int : (2 ^ v : ℤ) ∣ ℓ := by
      rw [← Int.natAbs_dvd_natAbs]; exact_mod_cast hdvd2
    exact (Int.mul_ediv_cancel' hdvd2_int).symm
  have hq_sub : ∃ r_q : ℕ, 3 ^ (2 * j + 1) * z₀.val = q_j + 2 ^ m_j * r_q := by
    refine ⟨(3 ^ (2 * j + 1) * z₀.val) / 2 ^ m_j, ?_⟩
    dsimp [q_j]; linarith [Nat.div_add_mod (3 ^ (2 * j + 1) * z₀.val) (2 ^ m_j)]
  rcases hq_sub with ⟨r_q, hr_q⟩
  set α : ℝ := ((c_odd * (3 : ℤ) ^ (2 * j + 1) : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ (m_j - v) : ℝ)
  set ε : ℝ := (ℓ : ℝ) / ((2 ^ m_j : ℝ) * (3 ^ k_j : ℝ))
  have hphase_eq : eTorus ((ξ : ℝ) * (Δ_j.val : ℝ) / (3 ^ K : ℝ)) = eTorus (α + ε) := by
    have hdiff_int : (ξ : ℝ) * (Δ_j.val : ℝ) / (3 ^ K : ℝ) = (α + ε) + ((w_int - ℓ * (r_q : ℤ) : ℤ) : ℝ) := by
      have h3K_r : (3 ^ K : ℝ) ≠ 0 := by positivity
      have h3kj_r : (3 ^ k_j : ℝ) ≠ 0 := by positivity
      have h2mj_r : (2 ^ m_j : ℝ) ≠ 0 := by positivity
      have h2mv_r : (2 ^ (m_j - v) : ℝ) ≠ 0 := by positivity
      have hw_r : (ξ : ℝ) * (Δ_j.val : ℝ) =
          (3 ^ (2 * j + 1) : ℝ) * ((ℓ : ℝ) * (M_j : ℝ)) + (3 ^ K : ℝ) * (w_int : ℝ) := by
        have h1 : (ξ : ℝ) * (Δ_j.val : ℝ) - (3 ^ (2 * j + 1) : ℝ) * ((ℓ : ℝ) * (M_j : ℝ)) =
            (3 ^ K : ℝ) * (w_int : ℝ) := by exact_mod_cast hw_int
        linarith
      have hM_r : (M_j : ℝ) = (1 + (q_j : ℝ) * (3 ^ k_j : ℝ)) / (2 ^ m_j : ℝ) := by
        have h1 : (2 ^ m_j : ℝ) * (M_j : ℝ) = 1 + (q_j : ℝ) * (3 ^ k_j : ℝ) := by exact_mod_cast hM_eq
        rw [eq_div_iff h2mj_r]; linarith
      have hq_r : (q_j : ℝ) = (3 ^ (2 * j + 1) : ℝ) * (z₀.val : ℝ) - (2 ^ m_j : ℝ) * (r_q : ℝ) := by
        have h1 : (3 ^ (2 * j + 1) : ℝ) * (z₀.val : ℝ) = (q_j : ℝ) + (2 ^ m_j : ℝ) * (r_q : ℝ) := by
          exact_mod_cast hr_q
        linarith
      have hℓ_r : (ℓ : ℝ) = (2 ^ v : ℝ) * (c_odd : ℝ) := by exact_mod_cast hℓ_fac
      have h2_split : (2 ^ m_j : ℝ) = (2 ^ v : ℝ) * (2 ^ (m_j - v) : ℝ) := by
        rw [← pow_add, Nat.add_sub_cancel' hv_le]
      have h3_split_r : (3 ^ K : ℝ) = (3 ^ (2 * j + 1) : ℝ) * (3 ^ k_j : ℝ) := by exact_mod_cast h3K_split
      rw [hw_r, hM_r, hq_r]
      dsimp [α, ε]
      push_cast
      rw [h3_split_r, hℓ_r, h2_split]
      have h2v_ne : (2 ^ v : ℝ) ≠ 0 := by positivity
      have h3j_ne : (3 ^ (2 * j + 1) : ℝ) ≠ 0 := by positivity
      field_simp [h3j_ne, h3kj_r, h2v_ne, h2mv_r]; ring
    rw [hdiff_int, eTorus_add_int]
  rw [hphase_eq]
  -- Exact identity `‖(1 + eTorus x) / 2‖ = |cos(π * x)|`!
  have hcos_norm : ∀ x : ℝ, ‖(1 + eTorus x) / 2‖ = |Real.cos (Real.pi * x)| := by
    intro x
    have hfac : (1 + eTorus x) / 2 = eTorus (x / 2) * (Real.cos (Real.pi * x) : ℂ) := by
      have h1 : (1 : ℂ) = eTorus (x / 2) * eTorus (-(x / 2)) := by
        rw [← eTorus_add, add_neg_cancel, eTorus_zero]
      have h2 : eTorus x = eTorus (x / 2) * eTorus (x / 2) := by
        rw [← eTorus_add]; congr 1; ring
      have hsum : eTorus (-(x / 2)) + eTorus (x / 2) = 2 * (Real.cos (Real.pi * x) : ℂ) := by
        unfold eTorus
        have ha : 2 * (Real.pi : ℂ) * Complex.I * ((x / 2 : ℝ) : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-(x / 2) : ℝ) : ℂ) = -(((Real.pi * x : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [ha, hb, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
        have hinv : (Complex.cos ((Real.pi * x : ℝ) : ℂ) +
            Complex.sin ((Real.pi * x : ℝ) : ℂ) * Complex.I)⁻¹ =
            Complex.cos ((Real.pi * x : ℝ) : ℂ) - Complex.sin ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
          apply inv_eq_of_mul_eq_one_right
          linear_combination Complex.cos_sq_add_sin_sq ((Real.pi * x : ℝ) : ℂ) -
            Complex.sin ((Real.pi * x : ℝ) : ℂ) ^ 2 * Complex.I_sq
        rw [hinv, ← Complex.ofReal_cos]; ring
      rw [h1, h2]; linear_combination (eTorus (x / 2) / 2) * hsum
    rw [hfac, norm_mul, eTorus_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hcos_norm]
  -- Lipschitz bound: `|cos(π (α + ε))| ≤ |cos(π α)| + π |ε|`, and `|ε| ≤ |ℓ| / 3^{k_j}`
  have hlip : |Real.cos (Real.pi * (α + ε))| ≤ |Real.cos (Real.pi * α)| + Real.pi * |ε| := by
    have hdiff : |Real.cos (Real.pi * (α + ε)) - Real.cos (Real.pi * α)| ≤ Real.pi * |ε| := by
      have h1 := Real.abs_cos_sub_cos_le (Real.pi * (α + ε)) (Real.pi * α)
      have h2 : |Real.pi * (α + ε) - Real.pi * α| = Real.pi * |ε| := by
        rw [show Real.pi * (α + ε) - Real.pi * α = Real.pi * ε by ring, abs_mul,
          abs_of_pos Real.pi_pos]
      rwa [h2] at h1
    have htri := abs_sub_abs_le_abs_sub (Real.cos (Real.pi * (α + ε))) (Real.cos (Real.pi * α))
    linarith
  have hε_le : |ε| ≤ |(ℓ : ℝ)| / (3 ^ k_j : ℝ) := by
    dsimp [ε]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ m_j : ℝ) * (3 ^ k_j : ℝ))]
    have h2ge1 : (1 : ℝ) ≤ (2 ^ m_j : ℝ) := by exact_mod_cast Nat.one_le_pow m_j 2 (by norm_num)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k_j])
  have hα_eq : Real.pi * α = Real.pi * ((c_odd * (3 : ℤ) ^ (2 * j + 1) : ℤ) : ℝ) * (z₀.val : ℝ) /
      (2 ^ (m_j - v) : ℝ) := by dsimp [α]; ring
  rw [← hα_eq]
  have hpi_ε : Real.pi * |ε| ≤ Real.pi * |(ℓ : ℝ)| / (3 ^ k_j : ℝ) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hε_le Real.pi_pos.le
  linarith

/-! ### Gap Prefix Bijection, Free-Bit Swap Orbits, `finBallotSum`, Coset Haar & `K_star` Fiber -/

/-- Gap tuple `(a_last, b_0, ..., b_{2T-1})` encoding the last `2T + 1` odd-step gaps. -/
abbrev GapTuple (T : ℕ) := ℕ × (Fin (2 * T) → ℕ)

/-- Extend a finite gap vector `b : Fin (2T) → ℕ` to `ℕ → ℕ` (by `1` outside `[0, 2T)`). -/
def extB {T : ℕ} (b : Fin (2 * T) → ℕ) : ℕ → ℕ :=
  fun m => if h : m < 2 * T then b ⟨m, h⟩ else 1

/-- Total length `S_pre = a_last + ∑_{m < 2T} b_m` of a gap prefix. -/
def gapSum {T : ℕ} (p : GapTuple T) : ℕ :=
  p.1 + partialSum (extB p.2) (2 * T)

/-- Finite set of all valid gap tuples of length `S_pre` (with `a_last ≥ 1` and `b_m ≥ 1`). -/
def ValidGapPrefix (T S_pre : ℕ) : Finset (GapTuple T) :=
  ((Finset.Icc 1 S_pre) ×ˢ (Fintype.piFinset fun _ : Fin (2 * T) => Finset.Icc 1 S_pre)).filter
    (fun p => gapSum p = S_pre)

/-- Finite set of all valid gap tuples of length `≤ B`. -/
def PrefLeB (T B : ℕ) : Finset (GapTuple T) :=
  ((Finset.Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin (2 * T) => Finset.Icc 1 B)).filter
    (fun p => gapSum p ≤ B)

private lemma mem_ValidGapPrefix_iff {T S_pre : ℕ} {p : GapTuple T} :
    p ∈ ValidGapPrefix T S_pre ↔
      1 ≤ p.1 ∧ (∀ m : Fin (2 * T), 1 ≤ p.2 m) ∧ gapSum p = S_pre := by
  unfold ValidGapPrefix
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, hb⟩, hsum⟩
    exact ⟨h1, fun m => (hb m).1, hsum⟩
  · rintro ⟨h1, hb, hsum⟩
    have ha_le : p.1 ≤ S_pre := by unfold gapSum at hsum; omega
    have hb_le : ∀ m : Fin (2 * T), p.2 m ≤ S_pre := by
      intro m
      have hm_le : p.2 m ≤ partialSum (extB p.2) (2 * T) := by
        unfold partialSum
        have hsingle : extB p.2 m.val ≤ ∑ j ∈ Finset.range (2 * T), extB p.2 j :=
          Finset.single_le_sum (f := extB p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr m.isLt)
        have heq : extB p.2 m.val = p.2 m := by unfold extB; simp [m.isLt]
        omega
      unfold gapSum at hsum; omega
    exact ⟨⟨⟨h1, ha_le⟩, fun m => ⟨hb m, hb_le m⟩⟩, hsum⟩

private lemma mem_PrefLeB_iff {T B : ℕ} {p : GapTuple T} :
    p ∈ PrefLeB T B ↔
      1 ≤ p.1 ∧ (∀ m : Fin (2 * T), 1 ≤ p.2 m) ∧ gapSum p ≤ B := by
  unfold PrefLeB
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, hb⟩, hsum⟩
    exact ⟨h1, fun m => (hb m).1, hsum⟩
  · rintro ⟨h1, hb, hsum⟩
    have ha_le : p.1 ≤ B := by unfold gapSum at hsum; omega
    have hb_le : ∀ m : Fin (2 * T), p.2 m ≤ B := by
      intro m
      have hm_le : p.2 m ≤ partialSum (extB p.2) (2 * T) := by
        unfold partialSum
        have hsingle : extB p.2 m.val ≤ ∑ j ∈ Finset.range (2 * T), extB p.2 j :=
          Finset.single_le_sum (f := extB p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr m.isLt)
        have heq : extB p.2 m.val = p.2 m := by unfold extB; simp [m.isLt]
        omega
      unfold gapSum at hsum; omega
    exact ⟨⟨⟨h1, ha_le⟩, fun m => ⟨hb m, hb_le m⟩⟩, hsum⟩

private lemma partialSum_extB_strictMono {T : ℕ} {b : Fin (2 * T) → ℕ}
    (hb : ∀ m, 1 ≤ b m) {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (h2 : m₂ ≤ 2 * T) :
    partialSum (extB b) m₁ < partialSum (extB b) m₂ := by
  have hstep : ∀ k < 2 * T, partialSum (extB b) k < partialSum (extB b) (k + 1) := by
    intro k hk
    unfold partialSum; rw [Finset.sum_range_succ]
    have hbk : 1 ≤ extB b k := by unfold extB; simp only [hk, ↓reduceDIte]; exact hb ⟨k, hk⟩
    omega
  induction m₂ with
  | zero => omega
  | succ k ih =>
    by_cases heq : m₁ = k
    · rw [heq]; exact hstep k (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (hstep k (by omega))

private lemma partialSum_extB_mono {T : ℕ} {b : Fin (2 * T) → ℕ}
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) :
    partialSum (extB b) m₁ ≤ partialSum (extB b) m₂ := by
  unfold partialSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h12)

/-- Right-to-left `true` position `posOf p m = S_pre - (a_last + S_m(b))` for `m ∈ [0, 2T]`. -/
def posOf {T : ℕ} (p : GapTuple T) (m : ℕ) : ℕ :=
  gapSum p - (p.1 + partialSum (extB p.2) m)

/-- Bitstring of length `S_pre` constructed from a gap tuple `p` with `gapSum p = S_pre`. -/
noncomputable def rightOfGaps {T S_pre : ℕ} (p : GapTuple T) : Fin S_pre → Bool :=
  fun i => decide (∃ m ∈ Finset.range (2 * T + 1), i.val = posOf p m)

private lemma rightOfGaps_eq_true_iff {T S_pre : ℕ} (p : GapTuple T) (i : Fin S_pre) :
    rightOfGaps (S_pre := S_pre) p i = true ↔ ∃ m ∈ Finset.range (2 * T + 1), i.val = posOf p m := by
  unfold rightOfGaps; simp

private lemma rightOfGaps_eq_false_iff {T S_pre : ℕ} (p : GapTuple T) (i : Fin S_pre) :
    rightOfGaps (S_pre := S_pre) p i = false ↔ ¬ ∃ m ∈ Finset.range (2 * T + 1), i.val = posOf p m := by
  unfold rightOfGaps; simp

private lemma posOf_strictAnti {T : ℕ} {p : GapTuple T}
    (hb : ∀ m, 1 ≤ p.2 m) {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (h2 : m₂ ≤ 2 * T) :
    posOf p m₂ < posOf p m₁ := by
  have hlt := partialSum_extB_strictMono hb h12 h2
  have hle : partialSum (extB p.2) m₂ ≤ partialSum (extB p.2) (2 * T) :=
    partialSum_extB_mono h2
  unfold posOf gapSum; omega

private lemma posOf_lt_gapSum {T : ℕ} {p : GapTuple T} (ha : 1 ≤ p.1) (m : ℕ) :
    posOf p m < gapSum p := by
  unfold posOf gapSum; omega

private lemma posOf_top_eq_zero {T : ℕ} (p : GapTuple T) : posOf p (2 * T) = 0 := by
  unfold posOf gapSum; omega

private lemma rightOfGaps_mem {T S_pre : ℕ} {p : GapTuple T} (hp : p ∈ ValidGapPrefix T S_pre) :
    rightOfGaps (S_pre := S_pre) p ∈ RightBitstrings (2 * T + 1) S_pre := by
  have ⟨ha, hb, hsum⟩ := mem_ValidGapPrefix_iff.mp hp
  have hSpos : 0 < S_pre := by unfold gapSum at hsum; omega
  unfold RightBitstrings; simp only [hSpos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rw [rightOfGaps_eq_true_iff]
    exact ⟨2 * T, Finset.mem_range.mpr (by omega), (posOf_top_eq_zero p).symm⟩
  · unfold countTrue
    have hcard : (Finset.univ.filter (fun i : Fin S_pre => rightOfGaps (S_pre := S_pre) p i = true)).card =
        (Finset.range (2 * T + 1)).card := by
      refine Finset.card_bij
        (fun i hi => Classical.choose ((rightOfGaps_eq_true_iff p i).mp (Finset.mem_filter.mp hi).2))
        ?_ ?_ ?_
      · intro i hi
        exact (Classical.choose_spec ((rightOfGaps_eq_true_iff p i).mp (Finset.mem_filter.mp hi).2)).1
      · intro a ha b hb heq
        have ha_spec := Classical.choose_spec ((rightOfGaps_eq_true_iff p a).mp (Finset.mem_filter.mp ha).2)
        have hb_spec := Classical.choose_spec ((rightOfGaps_eq_true_iff p b).mp (Finset.mem_filter.mp hb).2)
        apply Fin.ext; rw [ha_spec.2, hb_spec.2, heq]
      · intro m hm
        have hm_lt := Finset.mem_range.mp hm
        have hpos_lt : posOf p m < S_pre := by rw [← hsum]; exact posOf_lt_gapSum ha m
        have hmem_m : (⟨posOf p m, hpos_lt⟩ : Fin S_pre) ∈
            Finset.univ.filter (fun i : Fin S_pre => rightOfGaps (S_pre := S_pre) p i = true) := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [rightOfGaps_eq_true_iff]; exact ⟨m, hm, rfl⟩
        refine ⟨⟨posOf p m, hpos_lt⟩, hmem_m, ?_⟩
        set m' := Classical.choose ((rightOfGaps_eq_true_iff p ⟨posOf p m, hpos_lt⟩).mp (Finset.mem_filter.mp hmem_m).2)
        have hm'_spec := Classical.choose_spec ((rightOfGaps_eq_true_iff p ⟨posOf p m, hpos_lt⟩).mp (Finset.mem_filter.mp hmem_m).2)
        have hm'_lt : m' < 2 * T + 1 := Finset.mem_range.mp hm'_spec.1
        have heq_pos : posOf p m = posOf p m' := hm'_spec.2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := posOf_strictAnti hb hlt (by omega); omega
        · have := posOf_strictAnti hb hgt (by omega); omega
    rw [hcard, Finset.card_range]

private lemma countTruePrefix_rightOfGaps_at_pos {T S_pre : ℕ} {p : GapTuple T}
    (hp : p ∈ ValidGapPrefix T S_pre) (m : ℕ) (hm : m ≤ 2 * T) :
    countTruePrefix (rightOfGaps (S_pre := S_pre) p) (posOf p m) = 2 * T - m := by
  have ⟨ha, hb, hsum⟩ := mem_ValidGapPrefix_iff.mp hp
  unfold countTruePrefix
  have hcard : (Finset.univ.filter (fun i : Fin S_pre => i.val < posOf p m ∧ rightOfGaps (S_pre := S_pre) p i = true)).card =
      (Finset.Ioc m (2 * T)).card := by
    refine Finset.card_bij
      (fun i hi => Classical.choose ((rightOfGaps_eq_true_iff p i).mp (Finset.mem_filter.mp hi).2.2))
      ?_ ?_ ?_
    · intro i hi
      have ⟨hlt, hZ⟩ := (Finset.mem_filter.mp hi).2
      have hspec := Classical.choose_spec ((rightOfGaps_eq_true_iff p i).mp hZ)
      set m' := Classical.choose ((rightOfGaps_eq_true_iff p i).mp hZ)
      have hm'_le : m' ≤ 2 * T := by have := Finset.mem_range.mp hspec.1; omega
      have hm_lt_m' : m < m' := by
        by_contra hle
        have hle' : m' ≤ m := not_lt.mp hle
        rcases eq_or_lt_of_le hle' with rfl | hlt'
        · rw [hspec.2] at hlt; omega
        · have := posOf_strictAnti hb hlt' hm; rw [hspec.2] at hlt; omega
      exact Finset.mem_Ioc.mpr ⟨hm_lt_m', hm'_le⟩
    · intro a ha b hb heq
      have ha_spec := Classical.choose_spec ((rightOfGaps_eq_true_iff p a).mp (Finset.mem_filter.mp ha).2.2)
      have hb_spec := Classical.choose_spec ((rightOfGaps_eq_true_iff p b).mp (Finset.mem_filter.mp hb).2.2)
      apply Fin.ext; rw [ha_spec.2, hb_spec.2, heq]
    · intro k hk
      have ⟨hmk, hk2T⟩ := Finset.mem_Ioc.mp hk
      have hpos_lt : posOf p k < posOf p m := posOf_strictAnti hb hmk hk2T
      have hpos_S : posOf p k < S_pre := by rw [← hsum]; exact posOf_lt_gapSum ha k
      have hmem : (⟨posOf p k, hpos_S⟩ : Fin S_pre) ∈
          Finset.univ.filter (fun i : Fin S_pre => i.val < posOf p m ∧ rightOfGaps (S_pre := S_pre) p i = true) := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hpos_lt, ?_⟩
        rw [rightOfGaps_eq_true_iff]; exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      refine ⟨⟨posOf p k, hpos_S⟩, hmem, ?_⟩
      have hspec := Classical.choose_spec ((rightOfGaps_eq_true_iff p ⟨posOf p k, hpos_S⟩).mp (Finset.mem_filter.mp hmem).2.2)
      set k' := Classical.choose ((rightOfGaps_eq_true_iff p ⟨posOf p k, hpos_S⟩).mp (Finset.mem_filter.mp hmem).2.2)
      have hk'_le : k' ≤ 2 * T := by have := Finset.mem_range.mp hspec.1; omega
      have heq_pos : posOf p k = posOf p k' := hspec.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := posOf_strictAnti hb hlt (by omega); omega
      · have := posOf_strictAnti hb hgt (by omega); omega
  rw [hcard, Nat.card_Ioc]

private lemma rightOfGaps_bij_RightBitstrings (T S_pre : ℕ) :
    (∀ p ∈ ValidGapPrefix T S_pre, rightOfGaps (S_pre := S_pre) p ∈ RightBitstrings (2 * T + 1) S_pre) ∧
    Set.InjOn (rightOfGaps (T := T) (S_pre := S_pre)) (ValidGapPrefix T S_pre : Set (GapTuple T)) ∧
    (∀ Z ∈ RightBitstrings (2 * T + 1) S_pre, ∃ p ∈ ValidGapPrefix T S_pre, rightOfGaps (S_pre := S_pre) p = Z) := by
  refine ⟨fun p hp => rightOfGaps_mem hp, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have ⟨ha₁, hb₁, hsum₁⟩ := mem_ValidGapPrefix_iff.mp hp₁
    have ⟨ha₂, hb₂, hsum₂⟩ := mem_ValidGapPrefix_iff.mp hp₂
    -- Show `posOf p₁ m = posOf p₂ m` for all `m ≤ 2 * T` by comparing `countTruePrefix`
    have hpos_eq : ∀ m ≤ 2 * T, posOf p₁ m = posOf p₂ m := by
      intro m hm
      have hlt₁ : posOf p₁ m < S_pre := by rw [← hsum₁]; exact posOf_lt_gapSum ha₁ m
      have htrue₁ : rightOfGaps (S_pre := S_pre) p₁ ⟨posOf p₁ m, hlt₁⟩ = true := by
        rw [rightOfGaps_eq_true_iff]; exact ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
      rw [heq] at htrue₁
      have hspec := (rightOfGaps_eq_true_iff p₂ ⟨posOf p₁ m, hlt₁⟩).mp htrue₁
      rcases hspec with ⟨m', hm', hpm'⟩
      have hm'_le : m' ≤ 2 * T := by have := Finset.mem_range.mp hm'; omega
      dsimp only at hpm'
      have hcnt₁ := countTruePrefix_rightOfGaps_at_pos hp₁ m hm
      have hcnt₂ := countTruePrefix_rightOfGaps_at_pos hp₂ m' hm'_le
      rw [heq, hpm'] at hcnt₁
      have hmm' : m = m' := by omega
      rw [hpm', hmm']
    have ha_eq : p₁.1 = p₂.1 := by
      have h0 := hpos_eq 0 (Nat.zero_le _)
      unfold posOf partialSum at h0; simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0
      rw [hsum₁, hsum₂] at h0
      unfold gapSum at hsum₁ hsum₂
      omega
    have hb_eq : p₁.2 = p₂.2 := by
      funext m
      have hm1 := hpos_eq m.val (by omega)
      have hm2 := hpos_eq (m.val + 1) (by omega)
      have hs1 : partialSum (extB p₁.2) (m.val + 1) = partialSum (extB p₁.2) m.val + p₁.2 m := by
        unfold partialSum; rw [Finset.sum_range_succ]; unfold extB; simp [m.isLt]
      have hs2 : partialSum (extB p₂.2) (m.val + 1) = partialSum (extB p₂.2) m.val + p₂.2 m := by
        unfold partialSum; rw [Finset.sum_range_succ]; unfold extB; simp [m.isLt]
      have hle1 : partialSum (extB p₁.2) (m.val + 1) ≤ partialSum (extB p₁.2) (2 * T) :=
        partialSum_extB_mono (by omega)
      have hle2 : partialSum (extB p₂.2) (m.val + 1) ≤ partialSum (extB p₂.2) (2 * T) :=
        partialSum_extB_mono (by omega)
      unfold posOf gapSum at hm1 hm2
      omega
    exact Prod.ext ha_eq hb_eq
  · intro Z hZ
    have hSpos : 0 < S_pre := by
      by_contra h0; unfold RightBitstrings at hZ; simp [h0] at hZ
    unfold RightBitstrings at hZ; simp only [hSpos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
    have ⟨hZ0, hZcnt⟩ := hZ
    set trueSet : Finset (Fin S_pre) := Finset.univ.filter (fun i : Fin S_pre => Z i = true)
    have hcard : trueSet.card = 2 * T + 1 := hZcnt
    let emb : Fin (2 * T + 1) ↪o Fin S_pre := trueSet.orderEmbOfFin hcard
    have hemb_mem : ∀ r : Fin (2 * T + 1), emb r ∈ trueSet := fun r => Finset.orderEmbOfFin_mem trueSet hcard r
    have hemb_range : Set.range emb = (trueSet : Set (Fin S_pre)) := Finset.range_orderEmbOfFin trueSet hcard
    have hemb0 : (emb ⟨0, by omega⟩).val = 0 := by
      have h0mem : (⟨0, hSpos⟩ : Fin S_pre) ∈ trueSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ0⟩
      have h0rng : (⟨0, hSpos⟩ : Fin S_pre) ∈ Set.range emb := by rw [hemb_range]; exact h0mem
      rcases h0rng with ⟨r, hr⟩
      have hle : emb ⟨0, by omega⟩ ≤ emb r := emb.monotone (Fin.zero_le r)
      rw [hr] at hle
      exact Nat.eq_zero_of_le_zero hle
    let a_last : ℕ := S_pre - (emb ⟨2 * T, by omega⟩).val
    let b : Fin (2 * T) → ℕ := fun m =>
      (emb ⟨2 * T - m.val, by omega⟩).val - (emb ⟨2 * T - 1 - m.val, by omega⟩).val
    let p : GapTuple T := (a_last, b)
    have ha1 : 1 ≤ a_last := by have := (emb ⟨2 * T, by omega⟩).isLt; dsimp [a_last]; omega
    have hb1 : ∀ m : Fin (2 * T), 1 ≤ b m := by
      intro m
      have hlt : (⟨2 * T - 1 - m.val, by omega⟩ : Fin (2 * T + 1)) < ⟨2 * T - m.val, by omega⟩ := by
        simp [Fin.lt_def]; omega
      have hemb_lt : emb ⟨2 * T - 1 - m.val, by omega⟩ < emb ⟨2 * T - m.val, by omega⟩ := emb.strictMono hlt
      dsimp [b]; exact Nat.sub_pos_of_lt hemb_lt
    have htele : ∀ m ≤ 2 * T, a_last + partialSum (extB b) m = S_pre - (emb ⟨2 * T - m, by omega⟩).val := by
      intro m hm
      induction m with
      | zero => unfold partialSum; simp [a_last]
      | succ k ih =>
        have hih := ih (by omega)
        have hstep : partialSum (extB b) (k + 1) = partialSum (extB b) k + b ⟨k, by omega⟩ := by
          unfold partialSum; rw [Finset.sum_range_succ]; unfold extB; simp [show k < 2 * T by omega]
        have hlt : (⟨2 * T - 1 - k, by omega⟩ : Fin (2 * T + 1)) < ⟨2 * T - k, by omega⟩ := by
          simp [Fin.lt_def]; omega
        have hemb_lt : (emb ⟨2 * T - 1 - k, by omega⟩).val < (emb ⟨2 * T - k, by omega⟩).val :=
          emb.strictMono hlt
        have htop := (emb ⟨2 * T - k, by omega⟩).isLt
        have hidx : 2 * T - 1 - k = 2 * T - (k + 1) := by omega
        have hsub_eq : (emb ⟨2 * T - 1 - k, by omega⟩).val = (emb ⟨2 * T - (k + 1), by omega⟩).val := by
          congr 2; exact Fin.ext hidx
        have hbk : b ⟨k, by omega⟩ = (emb ⟨2 * T - k, by omega⟩).val - (emb ⟨2 * T - 1 - k, by omega⟩).val := rfl
        rw [hstep, hbk, ← add_assoc, hih]; omega
    have hsum_eq : gapSum p = S_pre := by
      unfold gapSum; dsimp [p]
      have htop := htele (2 * T) le_rfl
      have h0idx : (⟨2 * T - 2 * T, by omega⟩ : Fin (2 * T + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [h0idx, hemb0, Nat.sub_zero] at htop; exact htop
    have hp_mem : p ∈ ValidGapPrefix T S_pre := mem_ValidGapPrefix_iff.mpr ⟨ha1, hb1, hsum_eq⟩
    refine ⟨p, hp_mem, ?_⟩
    have hpos_emb : ∀ m ≤ 2 * T, posOf p m = (emb ⟨2 * T - m, by omega⟩).val := by
      intro m hm
      unfold posOf; rw [hsum_eq]; dsimp [p]; rw [htele m hm]
      have := (emb ⟨2 * T - m, by omega⟩).isLt; omega
    funext i
    cases hZi : Z i with
    | true =>
      rw [rightOfGaps_eq_true_iff]
      have himem : i ∈ Set.range emb := by
        rw [hemb_range]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZi⟩
      rcases himem with ⟨r, hr⟩
      refine ⟨2 * T - r.val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hpos_emb (2 * T - r.val) (by omega)]
      have hr_eq : (⟨2 * T - (2 * T - r.val), by omega⟩ : Fin (2 * T + 1)) = r := Fin.ext (by dsimp; omega)
      rw [hr_eq, hr]
    | false =>
      rw [rightOfGaps_eq_false_iff]
      rintro ⟨m, hm, hval⟩
      have hm_le : m ≤ 2 * T := by have := Finset.mem_range.mp hm; omega
      rw [hpos_emb m hm_le] at hval
      have hi_eq : i = emb ⟨2 * T - m, by omega⟩ := Fin.ext hval
      have htrue := (Finset.mem_filter.mp (hemb_mem ⟨2 * T - m, by omega⟩)).2
      rw [← hi_eq, hZi] at htrue; exact Bool.false_ne_true htrue

private lemma carryTerras_rightOfGaps_zmod {T S_pre K : ℕ} {p : GapTuple T}
    (hp : p ∈ ValidGapPrefix T S_pre) :
    (carryTerras (rightOfGaps (S_pre := S_pre) p) : ZMod (3 ^ K)) *
      (((2 : ZMod (3 ^ K))⁻¹) ^ S_pre) =
    ∑ m ∈ Finset.range (2 * T + 1),
      (3 : ZMod (3 ^ K)) ^ m * (((2 : ZMod (3 ^ K))⁻¹) ^ (p.1 + partialSum (extB p.2) m)) := by
  have ⟨ha, hb, hsum⟩ := mem_ValidGapPrefix_iff.mp hp
  have hmem := rightOfGaps_mem hp
  have hSpos : 0 < S_pre := by unfold gapSum at hsum; omega
  have hcnt : countTrue (rightOfGaps (S_pre := S_pre) p) = 2 * T + 1 := by
    unfold RightBitstrings at hmem; simp only [hSpos, ↓reduceDIte] at hmem
    exact (Finset.mem_filter.mp hmem).2.2
  -- First express `carryTerras (rightOfGaps p)` as a sum over `m ∈ Finset.range (2 * T + 1)`
  have hcarry_nat : carryTerras (rightOfGaps (S_pre := S_pre) p) =
      ∑ m ∈ Finset.range (2 * T + 1), 3 ^ m * 2 ^ (posOf p m) := by
    unfold carryTerras
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun i hi => Classical.choose ((rightOfGaps_eq_true_iff p i).mp (Finset.mem_filter.mp hi).2))
      ?_ ?_ ?_ ?_
    · intro i hi
      exact (Classical.choose_spec ((rightOfGaps_eq_true_iff p i).mp (Finset.mem_filter.mp hi).2)).1
    · intro a ha b hb heq
      have ha_spec := Classical.choose_spec ((rightOfGaps_eq_true_iff p a).mp (Finset.mem_filter.mp ha).2)
      have hb_spec := Classical.choose_spec ((rightOfGaps_eq_true_iff p b).mp (Finset.mem_filter.mp hb).2)
      apply Fin.ext; rw [ha_spec.2, hb_spec.2, heq]
    · intro m hm
      have hpos_lt : posOf p m < S_pre := by rw [← hsum]; exact posOf_lt_gapSum ha m
      have hmem_i : (⟨posOf p m, hpos_lt⟩ : Fin S_pre) ∈
          Finset.univ.filter (fun i : Fin S_pre => rightOfGaps (S_pre := S_pre) p i = true) := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [rightOfGaps_eq_true_iff]; exact ⟨m, hm, rfl⟩
      refine ⟨⟨posOf p m, hpos_lt⟩, hmem_i, ?_⟩
      have hspec := Classical.choose_spec ((rightOfGaps_eq_true_iff p ⟨posOf p m, hpos_lt⟩).mp (Finset.mem_filter.mp hmem_i).2)
      set m' := Classical.choose ((rightOfGaps_eq_true_iff p ⟨posOf p m, hpos_lt⟩).mp (Finset.mem_filter.mp hmem_i).2)
      have hm_le : m ≤ 2 * T := by have := Finset.mem_range.mp hm; omega
      have hm'_le : m' ≤ 2 * T := by have := Finset.mem_range.mp hspec.1; omega
      have heq_pos : posOf p m = posOf p m' := hspec.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := posOf_strictAnti hb hlt hm_le; omega
      · have := posOf_strictAnti hb hgt hm'_le; omega
    · intro i hi
      have hspec := Classical.choose_spec ((rightOfGaps_eq_true_iff p i).mp (Finset.mem_filter.mp hi).2)
      set m := Classical.choose ((rightOfGaps_eq_true_iff p i).mp (Finset.mem_filter.mp hi).2)
      have hm_le : m ≤ 2 * T := by have := Finset.mem_range.mp hspec.1; omega
      rw [hspec.2, hcnt, countTruePrefix_rightOfGaps_at_pos hp m hm_le,
        show 2 * T + 1 - 1 - (2 * T - m) = m by omega]
  rw [hcarry_nat, Nat.cast_sum, Finset.sum_mul]
  have h2unit : IsUnit (2 : ZMod (3 ^ K)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr (Nat.Coprime.pow_right K (by decide))
  have h2inv : (2 : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 h2unit
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ 2 * T := by have := Finset.mem_range.mp hm; omega
  have hle_sum : p.1 + partialSum (extB p.2) m ≤ S_pre := by
    have := partialSum_extB_mono (b := p.2) hm_le
    unfold gapSum at hsum; omega
  have hS_split : S_pre = posOf p m + (p.1 + partialSum (extB p.2) m) := by
    unfold posOf; omega
  push_cast
  rw [hS_split, pow_add, mul_assoc, ← mul_assoc ((2 : ZMod (3 ^ K)) ^ posOf p m),
    ← mul_pow, h2inv, one_pow, one_mul]

/-- Exact ballot equivalence on the right piece: for `Z_L ∈ EKL_set (L - S_pre) (K - (2*T + 1))`
and `p ∈ ValidGapPrefix T S_pre` with `K * θ_c > L`, `concatBits Z_L (rightOfGaps p) ∈ EKL_set L K`
iff `∀ m < 2 * T, 0 < H_rev K L p.1 (extB p.2) m`. -/
private lemma concat_rightOfGaps_mem_EKL_iff {L K T S_pre : ℕ} (hS : S_pre < L)
    (hNK : 2 * T + 1 < K) (hd0 : 0 < (K : ℝ) * θ_c - (L : ℝ))
    {Z_L : Fin (L - S_pre) → Bool} (hZL : Z_L ∈ EKL_set (L - S_pre) (K - (2 * T + 1)))
    {p : GapTuple T} (hp : p ∈ ValidGapPrefix T S_pre) :
    let hL : (L - S_pre) + S_pre = L := Nat.sub_add_cancel (le_of_lt hS)
    concatBits hL Z_L (rightOfGaps (S_pre := S_pre) p) ∈ EKL_set L K ↔
      ∀ m < 2 * T, 0 < H_rev K L p.1 (extB p.2) m := by
  intro hL
  have ⟨ha, hb, hsum⟩ := mem_ValidGapPrefix_iff.mp hp
  have hSpos : 0 < S_pre := by unfold gapSum at hsum; omega
  have hZR_mem := rightOfGaps_mem hp
  have hZR_cnt : countTrue (rightOfGaps (S_pre := S_pre) p) = 2 * T + 1 := by
    unfold RightBitstrings at hZR_mem; simp only [hSpos, ↓reduceDIte] at hZR_mem
    exact (Finset.mem_filter.mp hZR_mem).2.2
  have hZL_cnt : countTrue Z_L = K - (2 * T + 1) := by
    unfold EKL_set at hZL; exact (Finset.mem_filter.mp hZL).2.1
  have hZL_surv : ∀ t : Fin (L - S_pre), (countTruePrefix Z_L (t.val + 1) : ℝ) > p_c * ((t.val : ℝ) + 1) := by
    unfold EKL_set at hZL; exact (Finset.mem_filter.mp hZL).2.2
  have hcat_cnt : countTrue (concatBits hL Z_L (rightOfGaps (S_pre := S_pre) p)) = K := by
    rw [countTrue_concat, hZL_cnt, hZR_cnt]; omega
  have hth_pos : 0 < θ_c := by linarith [p_c_tight.2.2.2.2.1]
  have hp_pos : 0 < p_c := by linarith [p_c_tight.1]
  have hth_mul_p : θ_c * p_c = 1 := by
    unfold θ_c p_c; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  -- Key relation: `(K - (m + 1)) > p_c * ((L - S_pre) + posOf p m) ↔ 0 < H_rev K L p.1 (extB p.2) m`
  have hH_equiv : ∀ m < 2 * T,
      ((K - (m + 1) : ℕ) : ℝ) > p_c * (((L - S_pre) + posOf p m : ℕ) : ℝ) ↔
        0 < H_rev K L p.1 (extB p.2) m := by
    intro m hm
    have hle_S : p.1 + partialSum (extB p.2) m ≤ S_pre := by
      have := partialSum_extB_mono (b := p.2) (le_of_lt hm)
      unfold gapSum at hsum; omega
    have hidx : (L - S_pre) + posOf p m = L - (p.1 + partialSum (extB p.2) m) := by
      unfold posOf; omega
    rw [hidx]
    have hKsub : ((K - (m + 1) : ℕ) : ℝ) = (K : ℝ) - ((m + 1 : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    have hLsub : ((L - (p.1 + partialSum (extB p.2) m) : ℕ) : ℝ) =
        (L : ℝ) - ((p.1 : ℝ) + (partialSum (extB p.2) m : ℝ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hKsub, hLsub]
    unfold H_rev
    change (K : ℝ) - ((m + 1 : ℕ) : ℝ) > p_c * ((L : ℝ) - ((p.1 : ℝ) + (partialSum (extB p.2) m : ℝ))) ↔
      0 < (K : ℝ) * θ_c - (L : ℝ) + (p.1 : ℝ) + (partialSum (extB p.2) m : ℝ) - ((m + 1 : ℕ) : ℝ) * θ_c
    constructor
    · intro h
      have hmul := mul_lt_mul_of_pos_left h hth_pos
      have h1 : θ_c * (p_c * ((L : ℝ) - ((p.1 : ℝ) + (partialSum (extB p.2) m : ℝ)))) =
          (L : ℝ) - ((p.1 : ℝ) + (partialSum (extB p.2) m : ℝ)) := by
        rw [← mul_assoc, hth_mul_p, one_mul]
      linarith
    · intro h
      have hmul := mul_lt_mul_of_pos_left h hp_pos
      have h1 : p_c * θ_c = 1 := by rw [mul_comm, hth_mul_p]
      have h2 : p_c * ((K : ℝ) * θ_c - (L : ℝ) + (p.1 : ℝ) + (partialSum (extB p.2) m : ℝ) -
            ((m + 1 : ℕ) : ℝ) * θ_c) =
          ((K : ℝ) - ((m + 1 : ℕ) : ℝ)) - p_c * ((L : ℝ) - ((p.1 : ℝ) + (partialSum (extB p.2) m : ℝ))) := by
        linear_combination ((K : ℝ) - ((m + 1 : ℕ) : ℝ)) * h1
      linarith
  unfold EKL_set
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hcat_cnt]
  constructor
  · intro hsurv m hm
    rw [← hH_equiv m hm]
    have hpos_pos : 1 ≤ posOf p m := by
      have hlt := posOf_strictAnti hb (show m < 2 * T by omega) le_rfl
      rw [posOf_top_eq_zero] at hlt; omega
    have hpos_lt : posOf p m < S_pre := by rw [← hsum]; exact posOf_lt_gapSum ha m
    have ht_lt : (L - S_pre) + posOf p m - 1 < L := by omega
    have hst := hsurv ⟨(L - S_pre) + posOf p m - 1, ht_lt⟩
    have hstep : (L - S_pre) + posOf p m - 1 + 1 = (L - S_pre) + posOf p m := by omega
    have hcast_r : (((L - S_pre) + posOf p m - 1 : ℕ) : ℝ) + 1 = (((L - S_pre) + posOf p m : ℕ) : ℝ) := by
      exact_mod_cast hstep
    rw [hstep, hcast_r, countTruePrefix_concat_right hL Z_L (rightOfGaps (S_pre := S_pre) p) (posOf p m) (le_of_lt hpos_lt),
      hZL_cnt, countTruePrefix_rightOfGaps_at_pos hp m (le_of_lt hm),
      show K - (2 * T + 1) + (2 * T - m) = K - (m + 1) by omega] at hst
    exact hst
  · intro hH t
    by_cases htL : t.val < L - S_pre
    · have h1 := countTruePrefix_concat_left hL Z_L (rightOfGaps (S_pre := S_pre) p) (t.val + 1) (by omega)
      rw [h1]; exact hZL_surv ⟨t.val, htL⟩
    · -- `t.val ≥ L - S_pre`: let `r = t.val + 1 - (L - S_pre) ∈ [1, S_pre]`.
      set r := t.val + 1 - (L - S_pre)
      have hr1 : 1 ≤ r := by omega
      have hrS : r ≤ S_pre := by have := t.isLt; omega
      have ht_eq : t.val + 1 = (L - S_pre) + r := by omega
      have ht_cast : (t.val : ℝ) + 1 = (((L - S_pre) + r : ℕ) : ℝ) := by exact_mod_cast ht_eq
      rw [ht_eq, ht_cast, countTruePrefix_concat_right hL Z_L (rightOfGaps (S_pre := S_pre) p) r hrS, hZL_cnt]
      by_cases hr_top : posOf p 0 < r
      · -- `r > posOf p 0`: ALL `2*T + 1` `true`s of `rightOfGaps p` lie in `[0, r)`!
        have hcnt_full : countTruePrefix (rightOfGaps (S_pre := S_pre) p) r = 2 * T + 1 := by
          rw [← hZR_cnt, ← countTruePrefix_eq_countTrue]
          unfold countTruePrefix
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨_, hZ⟩; exact ⟨i.isLt, hZ⟩
          · intro ⟨_, hZ⟩
            refine ⟨?_, hZ⟩
            rcases (rightOfGaps_eq_true_iff p i).mp hZ with ⟨m, hm, hi_val⟩
            have hm_le : m ≤ 2 * T := by have := Finset.mem_range.mp hm; omega
            have hle_p0 : posOf p m ≤ posOf p 0 := by
              rcases Nat.eq_zero_or_pos m with rfl | hmpos
              · exact le_rfl
              · exact le_of_lt (posOf_strictAnti hb hmpos hm_le)
            omega
        rw [hcnt_full, show K - (2 * T + 1) + (2 * T + 1) = K by omega]
        have hleL : (((L - S_pre) + r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show (L - S_pre) + r ≤ L by omega)
        have hKgt : p_c * (L : ℝ) < (K : ℝ) := by
          have h1 := mul_lt_mul_of_pos_left hd0 hp_pos
          have h2 : p_c * ((K : ℝ) * θ_c - (L : ℝ)) = (K : ℝ) - p_c * (L : ℝ) := by
            have : p_c * θ_c = 1 := by rw [mul_comm, hth_mul_p]
            linear_combination (K : ℝ) * this
          linarith
        nlinarith
      · -- `1 ≤ r ≤ posOf p 0`: find the smallest `m < 2*T` with `r ≤ posOf p m` (actually largest `m` with `r ≤ posOf p m`, so `posOf p (m + 1) < r ≤ posOf p m`)!
        have hr_le0 : r ≤ posOf p 0 := not_lt.mp hr_top
        have hex_m : ∃ m < 2 * T, posOf p (m + 1) < r ∧ r ≤ posOf p m := by
          by_contra hall
          have hind : ∀ k ≤ 2 * T, r ≤ posOf p k := by
            intro k hk
            induction k with
            | zero => exact hr_le0
            | succ j ih =>
              have hj := ih (by omega)
              by_contra hlt
              exact hall ⟨j, by omega, not_le.mp hlt, hj⟩
          have h2T := hind (2 * T) le_rfl
          rw [posOf_top_eq_zero] at h2T; omega
        rcases hex_m with ⟨m, hm, hlo_r, hhi_r⟩
        -- Since no `posOf p k` lies in `[r, posOf p m)`, `countTruePrefix (rightOfGaps p) r = countTruePrefix (rightOfGaps p) (posOf p m) = 2*T - m`!
        have hcnt_r : countTruePrefix (rightOfGaps (S_pre := S_pre) p) r = 2 * T - m := by
          rw [← countTruePrefix_rightOfGaps_at_pos hp m (le_of_lt hm)]
          unfold countTruePrefix
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hlt, hZ⟩; exact ⟨lt_of_lt_of_le hlt hhi_r, hZ⟩
          · intro ⟨hlt, hZ⟩
            refine ⟨?_, hZ⟩
            rcases (rightOfGaps_eq_true_iff p i).mp hZ with ⟨k, hk, hi_val⟩
            have hk_le : k ≤ 2 * T := by have := Finset.mem_range.mp hk; omega
            have hm_lt_k : m < k := by
              by_contra hle
              have hle' : k ≤ m := not_lt.mp hle
              rcases eq_or_lt_of_le hle' with rfl | hlt'
              · omega
              · have := posOf_strictAnti hb hlt' (le_of_lt hm); omega
            have hk_le_pos : posOf p k ≤ posOf p (m + 1) := by
              rcases eq_or_lt_of_le (show m + 1 ≤ k by omega) with rfl | hlt'
              · exact le_rfl
              · exact le_of_lt (posOf_strictAnti hb hlt' hk_le)
            omega
        rw [hcnt_r, show K - (2 * T + 1) + (2 * T - m) = K - (m + 1) by omega]
        have hHm := (hH_equiv m hm).mpr (hH m hm)
        have hle_pos : (((L - S_pre) + r : ℕ) : ℝ) ≤ (((L - S_pre) + posOf p m : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_le_add_left hhi_r (L - S_pre))
        nlinarith

/-- Active ballot-safe pair indices `j ∈ [t₀, T)` for gap tuple `p` at offset `u`. -/
noncomputable def activePairs (T u t₀ : ℕ) (p : GapTuple T) : Finset (Fin T) :=
  (Finset.univ : Finset (Fin T)).filter fun j =>
    t₀ ≤ j.val ∧
    p.2 ⟨2 * j.val, by omega⟩ + p.2 ⟨2 * j.val + 1, by omega⟩ = 3 ∧
    thetaLog - 1 ≤ W_walk u p.1 (extB p.2) j.val

/-- Canonical orbit representative: sets `(b_{2j}, b_{2j+1}) = (2, 1)` on every active pair `j`. -/
noncomputable def canonicalRep (T u t₀ : ℕ) (p : GapTuple T) : GapTuple T :=
  (p.1, fun m =>
    if (⟨m.val / 2, by omega⟩ : Fin T) ∈ activePairs T u t₀ p then
      if m.val % 2 = 0 then 2 else 1
    else p.2 m)

/-- Apply a flip subset `S : Finset (Fin T)` to a canonical representative `p₀`:
sets `(b_{2j}, b_{2j+1}) = (1, 2)` for `j ∈ S` and keeps `p₀` elsewhere. -/
def flipSubset {T : ℕ} (p₀ : GapTuple T) (S : Finset (Fin T)) : GapTuple T :=
  (p₀.1, fun m =>
    if (⟨m.val / 2, by omega⟩ : Fin T) ∈ S then
      if m.val % 2 = 0 then 1 else 2
    else p₀.2 m)

private lemma partialSum_even_of_pairSum_eq {T : ℕ} {b₁ b₂ : Fin (2 * T) → ℕ}
    (hpair : ∀ j : Fin T,
      b₁ ⟨2 * j.val, by omega⟩ + b₁ ⟨2 * j.val + 1, by omega⟩ =
      b₂ ⟨2 * j.val, by omega⟩ + b₂ ⟨2 * j.val + 1, by omega⟩)
    (i : ℕ) (hi : i ≤ T) :
    partialSum (extB b₁) (2 * i) = partialSum (extB b₂) (2 * i) := by
  induction i with
  | zero => simp [partialSum]
  | succ k ih =>
    have hih := ih (by omega)
    have h1 : partialSum (extB b₁) (2 * (k + 1)) =
        partialSum (extB b₁) (2 * k) + (b₁ ⟨2 * k, by omega⟩ + b₁ ⟨2 * k + 1, by omega⟩) := by
      unfold partialSum
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      unfold extB; simp [show 2 * k < 2 * T by omega, show 2 * k + 1 < 2 * T by omega]; ring
    have h2 : partialSum (extB b₂) (2 * (k + 1)) =
        partialSum (extB b₂) (2 * k) + (b₂ ⟨2 * k, by omega⟩ + b₂ ⟨2 * k + 1, by omega⟩) := by
      unfold partialSum
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      unfold extB; simp [show 2 * k < 2 * T by omega, show 2 * k + 1 < 2 * T by omega]; ring
    rw [h1, h2, hih, hpair ⟨k, by omega⟩]

/-- Finite-horizon ballot survival sum with pair-sum bound `M_b` (dominates `PrefLeB` sums and is
dominated by `ballotSurvAMGM`). -/
noncomputable def finBallotSum (M_b : ℕ) : ℕ → ℝ → ℝ
  | 0, w => if -thetaLog < w then 1 else 0
  | k + 1, w =>
    if -thetaLog < w then
      ∑ b₁ ∈ Finset.Icc 1 M_b, ∑ b₂ ∈ Finset.Icc 1 M_b,
        (p_c * q_c ^ (b₁ - 1)) * (p_c * q_c ^ (b₂ - 1)) *
        (if b₁ + b₂ = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
        finBallotSum M_b k (w + ((b₁ + b₂ : ℕ) : ℝ) - 2 * thetaLog)
    else 0

private lemma finBallotSum_nonneg (M_b k : ℕ) (w : ℝ) : 0 ≤ finBallotSum M_b k w := by
  have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
  have hp0 : 0 ≤ p_c := by linarith
  have hq0 : 0 ≤ q_c := by linarith
  induction k generalizing w with
  | zero => unfold finBallotSum; split_ifs <;> norm_num
  | succ m ih =>
    unfold finBallotSum; split_ifs
    · refine Finset.sum_nonneg fun b₁ _ => Finset.sum_nonneg fun b₂ _ => ?_
      have h1 : 0 ≤ (if b₁ + b₂ = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) := by
        split_ifs <;> positivity
      exact mul_nonneg (mul_nonneg (by positivity) h1) (ih _)
    · exact le_rfl

private lemma finBallotSum_le_ballotSurvAMGM (M_b k : ℕ) (w : ℝ) :
    finBallotSum M_b k w ≤ ballotSurvAMGM k w := by
  have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
  have hp0 : 0 ≤ p_c := by linarith
  have hq0 : 0 ≤ q_c := by linarith
  induction k generalizing w with
  | zero => unfold finBallotSum ballotSurvAMGM; exact le_rfl
  | succ m ih =>
    unfold finBallotSum ballotSurvAMGM
    split_ifs with hw
    · -- Group `(b₁, b₂) ∈ Icc 1 M_b ×ˢ Icc 1 M_b` by `s = b₁ + b₂ ∈ Icc 2 (2 * M_b)`
      have hmaps : ∀ p ∈ (Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b),
          p.1 + p.2 ∈ Finset.Icc 2 (2 * M_b) := by
        intro p hp; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]; omega
      have hfib := Finset.sum_fiberwise_of_maps_to hmaps
        (fun p : ℕ × ℕ => (p_c * q_c ^ (p.1 - 1)) * (p_c * q_c ^ (p.2 - 1)) *
          (if p.1 + p.2 = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
          finBallotSum M_b m (w + ((p.1 + p.2 : ℕ) : ℝ) - 2 * thetaLog))
      -- Convert double sum to product sum and fiberwise sum
      have hdbl : ∑ b₁ ∈ Finset.Icc 1 M_b, ∑ b₂ ∈ Finset.Icc 1 M_b,
            (p_c * q_c ^ (b₁ - 1)) * (p_c * q_c ^ (b₂ - 1)) *
            (if b₁ + b₂ = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
            finBallotSum M_b m (w + ((b₁ + b₂ : ℕ) : ℝ) - 2 * thetaLog) =
          ∑ s ∈ Finset.Icc 2 (2 * M_b),
            ∑ p ∈ ((Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b)).filter (fun p => p.1 + p.2 = s),
              (p_c * q_c ^ (p.1 - 1)) * (p_c * q_c ^ (p.2 - 1)) *
              (if p.1 + p.2 = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
              finBallotSum M_b m (w + ((p.1 + p.2 : ℕ) : ℝ) - 2 * thetaLog) := by
        rw [← Finset.sum_product']
        exact hfib.symm
      rw [hdbl]
      have hterm_le : ∀ s ∈ Finset.Icc 2 (2 * M_b),
          ∑ p ∈ ((Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b)).filter (fun p => p.1 + p.2 = s),
            (p_c * q_c ^ (p.1 - 1)) * (p_c * q_c ^ (p.2 - 1)) *
            (if p.1 + p.2 = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
            finBallotSum M_b m (w + ((p.1 + p.2 : ℕ) : ℝ) - 2 * thetaLog) ≤
          pmfNegBin2 pCrit s *
            (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
            ballotSurvAMGM m (w + (s : ℝ) - 2 * thetaLog) := by
        intro s hs
        have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
        have hconst : ∀ p ∈ ((Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b)).filter (fun p => p.1 + p.2 = s),
            (p_c * q_c ^ (p.1 - 1)) * (p_c * q_c ^ (p.2 - 1)) *
            (if p.1 + p.2 = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
            finBallotSum M_b m (w + ((p.1 + p.2 : ℕ) : ℝ) - 2 * thetaLog) =
            (p_c ^ 2 * q_c ^ (s - 2)) *
            (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
            finBallotSum M_b m (w + (s : ℝ) - 2 * thetaLog) := by
          intro p hp
          have ⟨hprod, hsum⟩ := Finset.mem_filter.mp hp
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hprod
          rw [hsum]
          have hpow : (p_c * q_c ^ (p.1 - 1)) * (p_c * q_c ^ (p.2 - 1)) = p_c ^ 2 * q_c ^ (s - 2) := by
            rw [show s - 2 = (p.1 - 1) + (p.2 - 1) by omega, pow_add]; ring
          rw [hpow]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (((Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b)).filter (fun p => p.1 + p.2 = s)).card ≤ s - 1 := by
          have hinj : (((Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b)).filter (fun p => p.1 + p.2 = s)).card ≤
              (Finset.Icc 1 (s - 1)).card := by
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro p hp
              have ⟨hprod, hsum⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
              rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hprod
              simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
              exact Prod.ext heq (by omega)
          simpa [Nat.card_Icc] using hinj
        have hcard_r : ((((Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b)).filter (fun p => p.1 + p.2 = s)).card : ℝ) ≤
            ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        have hpmf_eq : pmfNegBin2 pCrit s = ((s - 1 : ℕ) : ℝ) * p_c ^ 2 * q_c ^ (s - 2) := by
          unfold pmfNegBin2
          simp only [show ¬ (s < 2) by omega, ↓reduceIte]; rfl
        rw [hpmf_eq]
        have hfac_nn : 0 ≤ (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) := by
          split_ifs <;> positivity
        have hstep1 : (((Finset.Icc 1 M_b) ×ˢ (Finset.Icc 1 M_b)).filter (fun p => p.1 + p.2 = s)).card *
              ((p_c ^ 2 * q_c ^ (s - 2)) *
                (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
                finBallotSum M_b m (w + (s : ℝ) - 2 * thetaLog)) ≤
            ((s - 1 : ℕ) : ℝ) * ((p_c ^ 2 * q_c ^ (s - 2)) *
                (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
                finBallotSum M_b m (w + (s : ℝ) - 2 * thetaLog)) :=
          mul_le_mul_of_nonneg_right hcard_r (mul_nonneg (mul_nonneg (by positivity) hfac_nn) (finBallotSum_nonneg _ _ _))
        calc _ ≤ ((s - 1 : ℕ) : ℝ) * p_c ^ 2 * q_c ^ (s - 2) *
                (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
                finBallotSum M_b m (w + (s : ℝ) - 2 * thetaLog) := by linarith
          _ ≤ ((s - 1 : ℕ) : ℝ) * p_c ^ 2 * q_c ^ (s - 2) *
                (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
                ballotSurvAMGM m (w + (s : ℝ) - 2 * thetaLog) :=
              mul_le_mul_of_nonneg_left (ih _) (mul_nonneg (by positivity) hfac_nn)
      have hsum_rhs : Summable (fun b : ℕ => pmfNegBin2 pCrit b *
          (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
          ballotSurvAMGM m (w + (b : ℝ) - 2 * thetaLog)) := by
        refine Summable.of_nonneg_of_le (fun b => mul_nonneg (mul_nonneg (pmfNegBin2_nonneg b)
            (by split_ifs <;> positivity)) (ballotSurvAMGM_nonneg _ _)) (fun b => ?_) pmfNegBin2_sum_one.1
        have hfac_le : (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) ≤ 1 := by
          split_ifs
          · rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
            exact Real.one_le_sqrt.mpr (by norm_num)
          · exact le_rfl
        calc _ ≤ pmfNegBin2 pCrit b * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfac_le (pmfNegBin2_nonneg b))
                (ballotSurvAMGM_le_one _ _) (ballotSurvAMGM_nonneg _ _)
                (mul_nonneg (pmfNegBin2_nonneg b) zero_le_one)
          _ = pmfNegBin2 pCrit b := by ring
      calc ∑ s ∈ Finset.Icc 2 (2 * M_b), _
          ≤ ∑ s ∈ Finset.Icc 2 (2 * M_b), pmfNegBin2 pCrit s *
              (if s = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
              ballotSurvAMGM m (w + (s : ℝ) - 2 * thetaLog) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑' b : ℕ, pmfNegBin2 pCrit b *
              (if b = 3 ∧ thetaLog - 1 ≤ w then (1 / Real.sqrt 2 : ℝ) else 1) *
              ballotSurvAMGM m (w + (b : ℝ) - 2 * thetaLog) :=
            hsum_rhs.sum_le_tsum _ fun b _ =>
              mul_nonneg (mul_nonneg (pmfNegBin2_nonneg b) (by split_ifs <;> positivity))
                (ballotSurvAMGM_nonneg _ _)
    · exact le_rfl

/-- Odd-residue coset partition identity: the average over odd residues mod `2^E` equals the
average over the `2^(R - 1)` odd cosets `oddCoset E R s` (`s ∈ oddResidues R`). -/
private lemma oddResidues_coset_avg (E R : ℕ) (hR : 1 ≤ R) (hRE : R < E) (F : ZMod (2 ^ E) → ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z) / (2 ^ (E - 1) : ℝ) =
    (1 / (2 ^ (R - 1) : ℝ)) *
      ∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1),
        ((1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s.val, F z) := by
  have hne2E : NeZero (2 ^ E) := ⟨by positivity⟩
  have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
  have h2dvd : 2 ∣ 2 ^ R := by
    rw [show R = (R - 1) + 1 by omega, pow_succ]; exact dvd_mul_left 2 _
  have hpart : Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1) =
      (Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1)).biUnion
        (fun s => oddCoset E R s.val) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, oddCoset]
    constructor
    · intro hz
      refine ⟨((z.val % 2 ^ R : ℕ) : ZMod (2 ^ R)), ?_, ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_mod_of_dvd _ h2dvd]; exact hz
      · rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_mod_of_dvd _ (dvd_refl _)]
    · rintro ⟨s, hs, hmod⟩
      rw [Nat.mod_eq_of_lt (ZMod.val_lt s)] at hmod
      rw [← Nat.mod_mod_of_dvd z.val h2dvd, hmod, hs]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1)) : Set (ZMod (2 ^ R)))
      (fun s => oddCoset E R s.val) := by
    intro s₁ _ s₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro z h1 h2
    unfold oddCoset at h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    rw [Nat.mod_eq_of_lt (ZMod.val_lt s₁)] at hm1
    rw [Nat.mod_eq_of_lt (ZMod.val_lt s₂)] at hm2
    exact hne (ZMod.val_injective (2 ^ R) (hm1.symm.trans hm2))
  rw [hpart, Finset.sum_biUnion hdisj, ← Finset.mul_sum, ← mul_assoc]
  have hpow : (2 ^ (R - 1) : ℝ) * (2 ^ (E - R) : ℝ) = (2 ^ (E - 1) : ℝ) := by
    rw [← pow_add]; congr 1; omega
  rw [one_div_mul_one_div, hpow, div_eq_mul_inv, one_div, mul_comm]

/-- Fiber-`≤ 2` re-indexing of `L ∈ [M, M + H)` by `K = K_star L + u`. -/
private lemma K_star_fiber_le_two (M H u : ℕ) (hH : 8 ≤ H)
    (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) :
    ∑ L ∈ Finset.Ico M (M + H), G (K_star L + u) ≤
      2 * ∑ k ∈ Finset.range H, G (K_star M + u + k) := by
  have ⟨_, _, _, _, hth1, hth2⟩ := p_c_tight
  have hth_pos : 0 < θ_c := by linarith
  -- Map `L ↦ K_star L - K_star M ∈ Finset.range H`
  have hmaps : ∀ L ∈ Finset.Ico M (M + H), K_star L - K_star M ∈ Finset.range H := by
    intro L hL
    have ⟨hML, hLMH⟩ := Finset.mem_Ico.mp hL
    rw [Finset.mem_range]
    have hK_lo : (M : ℝ) / θ_c ≤ (K_star M : ℝ) := Nat.le_ceil _
    have hK_hi : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiff_r : ((K_star L : ℝ) - (K_star M : ℝ)) < (H : ℝ) := by
      have hL_le : (L : ℝ) ≤ (M : ℝ) + (H : ℝ) - 1 := by
        have : L + 1 ≤ M + H := hLMH
        have hcast : (L : ℝ) + 1 ≤ (M : ℝ) + (H : ℝ) := by exact_mod_cast this
        linarith
      have hdiv : ((L : ℝ) - (M : ℝ)) / θ_c ≤ ((H : ℝ) - 1) / (84 / 53 : ℝ) := by
        have h1 : (L : ℝ) - (M : ℝ) ≤ (H : ℝ) - 1 := by linarith
        have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
        calc ((L : ℝ) - (M : ℝ)) / θ_c ≤ ((H : ℝ) - 1) / θ_c := div_le_div_of_nonneg_right h1 hth_pos.le
          _ ≤ ((H : ℝ) - 1) / (84 / 53 : ℝ) :=
              div_le_div_of_nonneg_left (by linarith) (by norm_num) hth1.le
      have hH8 : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      have hsub : (L : ℝ) / θ_c - (M : ℝ) / θ_c = ((L : ℝ) - (M : ℝ)) / θ_c := by ring
      linarith
    have hKmono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) hth_pos.le)
    have hcast_sub : ((K_star L - K_star M : ℕ) : ℝ) = (K_star L : ℝ) - (K_star M : ℝ) :=
      Nat.cast_sub hKmono
    rw [← hcast_sub] at hdiff_r
    exact_mod_cast hdiff_r
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun L => G (K_star L + u))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hconst : ∀ L ∈ (Finset.Ico M (M + H)).filter (fun L => K_star L - K_star M = k),
      G (K_star L + u) = G (K_star M + u + k) := by
    intro L hL
    have ⟨hIco, hk⟩ := Finset.mem_filter.mp hL
    have hML := (Finset.mem_Ico.mp hIco).1
    have hKmono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) hth_pos.le)
    congr 1; omega
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Every fiber has cardinality `≤ 2` because `K_star L = c` forces `(c - 1) * θ_c < L ≤ c * θ_c` (length `θ_c < 2`)!
  have hcard_le2 : ((Finset.Ico M (M + H)).filter (fun L => K_star L - K_star M = k)).card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ ((Finset.Ico M (M + H)).filter (fun L => K_star L - K_star M = k)).card := by omega
    set Fset := (Finset.Ico M (M + H)).filter (fun L => K_star L - K_star M = k)
    have hne : Fset.Nonempty := Finset.card_pos.mp (by omega)
    set Lmin := Fset.min' hne
    set Lmax := Fset.max' hne
    have hLmin_mem := Finset.min'_mem Fset hne
    have hLmax_mem := Finset.max'_mem Fset hne
    have hsub_Icc : Fset ⊆ Finset.Icc Lmin Lmax := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le Fset x hx, Finset.le_max' Fset x hx⟩
    have hcard_Icc := Finset.card_le_card hsub_Icc
    rw [Nat.card_Icc] at hcard_Icc
    have hgap : Lmin + 2 ≤ Lmax := by omega
    have hK_eq : K_star Lmin = K_star Lmax := by
      have h1 : K_star Lmin - K_star M = k := (Finset.mem_filter.mp hLmin_mem).2
      have h2 : K_star Lmax - K_star M = k := (Finset.mem_filter.mp hLmax_mem).2
      have hM1 : M ≤ Lmin := (Finset.mem_Ico.mp (Finset.mem_filter.mp hLmin_mem).1).1
      have hM2 : M ≤ Lmax := (Finset.mem_Ico.mp (Finset.mem_filter.mp hLmax_mem).1).1
      have hm1 : K_star M ≤ K_star Lmin := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hM1) hth_pos.le)
      have hm2 : K_star M ≤ K_star Lmax := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hM2) hth_pos.le)
      omega
    have hlo : (Lmax : ℝ) / θ_c ≤ (K_star Lmax : ℝ) := Nat.le_ceil _
    have hhi : (K_star Lmin : ℝ) < (Lmin : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hK_eq] at hhi
    have hgap_r : (Lmin : ℝ) + 2 ≤ (Lmax : ℝ) := by exact_mod_cast hgap
    have hdiv_lt : ((Lmax : ℝ) - (Lmin : ℝ)) / θ_c < 1 := by
      have hsub : (Lmax : ℝ) / θ_c - (Lmin : ℝ) / θ_c = ((Lmax : ℝ) - (Lmin : ℝ)) / θ_c := by ring
      linarith
    rw [div_lt_one hth_pos] at hdiv_lt
    linarith
  have hcard_r : (((Finset.Ico M (M + H)).filter (fun L => K_star L - K_star M = k)).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard_le2
  exact mul_le_mul_of_nonneg_right hcard_r (hG _)

/-! ### Product Perturbation, Free-Bit Swap Orbits, `pref_amgm_sum_le_rhoEff` & Coset Haar Bound -/

private lemma prod_le_prod_add_card_mul {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1)
    (hxy : ∀ i ∈ s, x i ≤ y i + δ) :
    ∏ i ∈ s, x i ≤ (∏ i ∈ s, y i) + (s.card : ℝ) * δ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons]
    have hxa := hx a (Finset.mem_cons_self a t)
    have hya := hy a (Finset.mem_cons_self a t)
    have hxya := hxy a (Finset.mem_cons_self a t)
    have hxt : ∀ i ∈ t, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_cons_of_mem hi)
    have hyt : ∀ i ∈ t, 0 ≤ y i ∧ y i ≤ 1 := fun i hi => hy i (Finset.mem_cons_of_mem hi)
    have hxyt : ∀ i ∈ t, x i ≤ y i + δ := fun i hi => hxy i (Finset.mem_cons_of_mem hi)
    have hih := ih hxt hyt hxyt
    have hprod_x_le1 : ∏ i ∈ t, x i ≤ 1 := by
      simpa using finset_prod_le_prod_real t x (fun _ => 1) (fun i hi => (hxt i hi).1) (fun i hi => (hxt i hi).2)
    have hprod_x_nn : 0 ≤ ∏ i ∈ t, x i := Finset.prod_nonneg fun i hi => (hxt i hi).1
    have h1 : x a * ∏ i ∈ t, x i ≤ (y a + δ) * ∏ i ∈ t, x i :=
      mul_le_mul_of_nonneg_right hxya hprod_x_nn
    have h2 : y a * ∏ i ∈ t, x i ≤ y a * ((∏ i ∈ t, y i) + (t.card : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hih hya.1
    have h3 : y a * ((t.card : ℝ) * δ) ≤ (t.card : ℝ) * δ :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hδ) hya.2
    have h4 : δ * ∏ i ∈ t, x i ≤ δ := mul_le_of_le_one_right hδ hprod_x_le1
    push_cast; linarith

/-- Cosine product over active ballot-safe swap pairs for prefix `p` at `z ∈ ZMod (2^E)`. -/
noncomputable def cosProdF (E T u t₀ R₀ v : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)) (p : GapTuple T) : ℝ :=
  ∏ j ∈ activePairs T u t₀ p,
    |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ (2 * j.val + 1) : ℤ) : ℝ) * (z.val : ℝ) /
      (2 ^ (p.1 + partialSum (extB p.2) (2 * j.val) + 2 + R₀ - v) : ℝ))|

private lemma canonicalRep_props {T u t₀ : ℕ} {p : GapTuple T}
    (_ha : 1 ≤ p.1) (hb : ∀ m : Fin (2 * T), 1 ≤ p.2 m) :
    let p₀ := canonicalRep T u t₀ p
    let A := activePairs T u t₀ p
    p₀.1 = p.1 ∧
    (∀ m : Fin (2 * T), 1 ≤ p₀.2 m) ∧
    (∀ i ≤ T, partialSum (extB p₀.2) (2 * i) = partialSum (extB p.2) (2 * i)) ∧
    gapSum p₀ = gapSum p ∧
    activePairs T u t₀ p₀ = A ∧
    canonicalRep T u t₀ p₀ = p₀ ∧
    (∃ S ⊆ A, flipSubset p₀ S = p) := by
  intro p₀ A
  have hpair_eq : ∀ j : Fin T,
      p₀.2 ⟨2 * j.val, by omega⟩ + p₀.2 ⟨2 * j.val + 1, by omega⟩ =
      p.2 ⟨2 * j.val, by omega⟩ + p.2 ⟨2 * j.val + 1, by omega⟩ := by
    intro j
    dsimp [p₀, canonicalRep]
    have hdiv0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
    have hdiv1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
    rw [hdiv0, hdiv1]
    simp only [show (2 * j.val) % 2 = 0 by omega, show ¬ ((2 * j.val + 1) % 2 = 0) by omega, ↓reduceIte]
    split_ifs with hj
    · have h3 := (Finset.mem_filter.mp hj).2.2.1; omega
    · rfl
  have hb₀ : ∀ m : Fin (2 * T), 1 ≤ p₀.2 m := by
    intro m; dsimp [p₀, canonicalRep]; split_ifs <;> [omega; omega; exact hb m]
  have hps : ∀ i ≤ T, partialSum (extB p₀.2) (2 * i) = partialSum (extB p.2) (2 * i) :=
    fun i hi => partialSum_even_of_pairSum_eq hpair_eq i hi
  have hgs : gapSum p₀ = gapSum p := by unfold gapSum; rw [hps T le_rfl]; rfl
  have hW : ∀ j : Fin T, W_walk u p₀.1 (extB p₀.2) j.val = W_walk u p.1 (extB p.2) j.val := by
    intro j; unfold W_walk; rw [hps j.val (le_of_lt j.isLt)]; rfl
  have hA_eq : activePairs T u t₀ p₀ = A := by
    ext j; dsimp [A]; unfold activePairs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpair_eq j, hW j]
  have hcanon_idem : canonicalRep T u t₀ p₀ = p₀ := by
    refine Prod.ext rfl ?_
    funext m; dsimp [canonicalRep]; rw [hA_eq]
    dsimp [p₀, canonicalRep]
    split_ifs <;> rfl
  refine ⟨rfl, hb₀, hps, hgs, hA_eq, hcanon_idem, ?_⟩
  let S : Finset (Fin T) := A.filter fun j => p.2 ⟨2 * j.val, by omega⟩ = 1
  refine ⟨S, Finset.filter_subset _ _, ?_⟩
  refine Prod.ext rfl ?_
  funext m
  dsimp [flipSubset, p₀, canonicalRep, S]
  set j : Fin T := ⟨m.val / 2, by omega⟩
  by_cases hjA : j ∈ A
  · have hsum3 := (Finset.mem_filter.mp hjA).2.2.1
    have hb0 := hb ⟨2 * j.val, by omega⟩
    have hb1 := hb ⟨2 * j.val + 1, by omega⟩
    have hm_even_or_odd : (m.val % 2 = 0 ∧ m = ⟨2 * j.val, by omega⟩) ∨
        (m.val % 2 = 1 ∧ m = ⟨2 * j.val + 1, by omega⟩) := by
      rcases Nat.mod_two_eq_zero_or_one m.val with h0 | h1
      · left; exact ⟨h0, Fin.ext (by dsimp [j]; omega)⟩
      · right; exact ⟨h1, Fin.ext (by dsimp [j]; omega)⟩
    by_cases h1 : p.2 ⟨2 * j.val, by omega⟩ = 1
    · have hjS : j ∈ A.filter (fun j => p.2 ⟨2 * j.val, by omega⟩ = 1) :=
        Finset.mem_filter.mpr ⟨hjA, h1⟩
      simp only [hjS, ↓reduceIte]
      rcases hm_even_or_odd with ⟨he, hm_eq⟩ | ⟨ho, hm_eq⟩
      · simp only [he, ↓reduceIte]; rw [hm_eq]; omega
      · simp only [show ¬ (m.val % 2 = 0) by omega, ↓reduceIte]; rw [hm_eq]; omega
    · have hjS : j ∉ A.filter (fun j => p.2 ⟨2 * j.val, by omega⟩ = 1) := by
        simp [hjA, h1]
      simp only [hjS, ↓reduceIte]
      have hjA' : j ∈ activePairs T u t₀ p := hjA
      simp only [hjA', ↓reduceIte]
      rcases hm_even_or_odd with ⟨he, hm_eq⟩ | ⟨ho, hm_eq⟩
      · simp only [he, ↓reduceIte]; rw [hm_eq]; omega
      · simp only [show ¬ (m.val % 2 = 0) by omega, ↓reduceIte]; rw [hm_eq]; omega
  · have hjS : j ∉ A.filter (fun j => p.2 ⟨2 * j.val, by omega⟩ = 1) := by simp [hjA]
    have hjA' : j ∉ activePairs T u t₀ p := hjA
    simp only [hjS, hjA', ↓reduceIte]

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (T : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.range (2 * T + 1), f m =
      (∑ j ∈ Finset.range (T + 1), f (2 * j)) + ∑ j : Fin T, f (2 * j.val + 1) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (n := t + 1), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [show 2 * (t + 1) = 2 * t + 2 by omega]
    abel

private lemma prod_eTorus_eq_eTorus_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ S, eTorus (g i) = eTorus (∑ i ∈ S, g i) := by
  induction S using Finset.cons_induction with
  | empty => simp [eTorus_zero]
  | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eTorus_add]

private lemma flipSubset_props {T u t₀ K L S_pre : ℕ}
    {p₀ : GapTuple T} (hp₀ : p₀ ∈ ValidGapPrefix T S_pre)
    (hcanon : canonicalRep T u t₀ p₀ = p₀)
    (hdL : 0 < ((K : ℝ) * thetaLog - (L : ℝ)) - (u : ℝ) * thetaLog)
    (hH₀ : ∀ m < 2 * T, 0 < H_rev K L p₀.1 (extB p₀.2) m)
    {S : Finset (Fin T)} (hS : S ⊆ activePairs T u t₀ p₀) :
    let p := flipSubset p₀ S
    p ∈ ValidGapPrefix T S_pre ∧
    (∀ i ≤ T, partialSum (extB p.2) (2 * i) = partialSum (extB p₀.2) (2 * i)) ∧
    activePairs T u t₀ p = activePairs T u t₀ p₀ ∧
    canonicalRep T u t₀ p = p₀ ∧
    (∀ m < 2 * T, 0 < H_rev K L p.1 (extB p.2) m) ∧
    (carryTerras (rightOfGaps (S_pre := S_pre) p) : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ S_pre) =
      (carryTerras (rightOfGaps (S_pre := S_pre) p₀) : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ S_pre) +
      ∑ j ∈ S, (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) *
        (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2)) := by
  intro p
  have ⟨ha₀, hb₀, hsum₀⟩ := mem_ValidGapPrefix_iff.mp hp₀
  have hp₀_val : ∀ j ∈ activePairs T u t₀ p₀,
      p₀.2 ⟨2 * j.val, by omega⟩ = 2 ∧ p₀.2 ⟨2 * j.val + 1, by omega⟩ = 1 := by
    intro j hj
    have h1 := congrFun (congrArg Prod.snd hcanon) ⟨2 * j.val, by omega⟩
    have h2 := congrFun (congrArg Prod.snd hcanon) ⟨2 * j.val + 1, by omega⟩
    dsimp [canonicalRep] at h1 h2
    have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
    rw [hd0] at h1; rw [hd1] at h2
    simp only [hj, show (2 * j.val) % 2 = 0 by omega,
      show ¬ ((2 * j.val + 1) % 2 = 0) by omega, ↓reduceIte] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hpair_eq : ∀ j : Fin T,
      p.2 ⟨2 * j.val, by omega⟩ + p.2 ⟨2 * j.val + 1, by omega⟩ =
      p₀.2 ⟨2 * j.val, by omega⟩ + p₀.2 ⟨2 * j.val + 1, by omega⟩ := by
    intro j; dsimp [p, flipSubset]
    have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
    rw [hd0, hd1]
    simp only [show (2 * j.val) % 2 = 0 by omega, show ¬ ((2 * j.val + 1) % 2 = 0) by omega, ↓reduceIte]
    split_ifs with hj
    · have h3 := (Finset.mem_filter.mp (hS hj)).2.2.1; omega
    · rfl
  have hps : ∀ i ≤ T, partialSum (extB p.2) (2 * i) = partialSum (extB p₀.2) (2 * i) :=
    fun i hi => partialSum_even_of_pairSum_eq hpair_eq i hi
  have hb_p : ∀ m : Fin (2 * T), 1 ≤ p.2 m := by
    intro m; dsimp [p, flipSubset]; split_ifs <;> [omega; omega; exact hb₀ m]
  have hp_mem : p ∈ ValidGapPrefix T S_pre := by
    rw [mem_ValidGapPrefix_iff]
    refine ⟨ha₀, hb_p, ?_⟩
    unfold gapSum; rw [hps T le_rfl]; exact hsum₀
  have hW : ∀ j : Fin T, W_walk u p.1 (extB p.2) j.val = W_walk u p₀.1 (extB p₀.2) j.val := by
    intro j; unfold W_walk; rw [hps j.val (le_of_lt j.isLt)]; rfl
  have hA_eq : activePairs T u t₀ p = activePairs T u t₀ p₀ := by
    ext j; unfold activePairs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpair_eq j, hW j]
  have hcanon_p : canonicalRep T u t₀ p = p₀ := by
    rw [← hcanon]; refine Prod.ext rfl ?_; funext m
    dsimp [canonicalRep]; rw [hA_eq]
    by_cases hjA : (⟨m.val / 2, by omega⟩ : Fin T) ∈ activePairs T u t₀ p₀
    · simp only [hjA, ↓reduceIte]
    · simp only [hjA, ↓reduceIte]
      dsimp [p, flipSubset]
      have hjS : (⟨m.val / 2, by omega⟩ : Fin T) ∉ S := fun h => hjA (hS h)
      simp only [hjS, ↓reduceIte]
  have hH_p : ∀ m < 2 * T, 0 < H_rev K L p.1 (extB p.2) m := by
    intro m hm
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · set j := m / 2
      have hm_eq : m = 2 * j := by omega
      rw [hm_eq]; unfold H_rev; rw [hps j (by omega)]
      have h0 := hH₀ m hm; rw [hm_eq] at h0; exact h0
    · set j : Fin T := ⟨m / 2, by omega⟩
      have hm_eq : m = 2 * j.val + 1 := by dsimp [j]; omega
      by_cases hjS : j ∈ S
      · have hsafe := (Finset.mem_filter.mp (hS hjS)).2.2.2
        have hstep : partialSum (extB p.2) (2 * j.val + 1) =
            partialSum (extB p₀.2) (2 * j.val) + 1 := by
          unfold partialSum; rw [Finset.sum_range_succ]
          have h1 := hps j.val (le_of_lt j.isLt)
          unfold partialSum at h1; rw [h1]
          unfold extB; simp only [show 2 * j.val < 2 * T by omega, ↓reduceDIte]
          dsimp [p, flipSubset]
          have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
          rw [hd0]; simp only [hjS, ↓reduceIte, show (2 * j.val) % 2 = 0 by omega]
        rw [hm_eq]; unfold H_rev; rw [hstep]
        unfold W_walk at hsafe
        have hp1_eq : p.1 = p₀.1 := rfl
        rw [hp1_eq]
        have hcast2 : (((2 * j.val + 1 + 1 : ℕ) : ℝ)) = ((2 * j.val + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast2]; push_cast at hsafe ⊢; linarith
      · have hstep : partialSum (extB p.2) (2 * j.val + 1) =
            partialSum (extB p₀.2) (2 * j.val + 1) := by
          unfold partialSum; rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have h1 := hps j.val (le_of_lt j.isLt)
          unfold partialSum at h1; rw [h1]
          unfold extB; simp only [show 2 * j.val < 2 * T by omega, ↓reduceDIte]
          dsimp [p, flipSubset]
          have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
          rw [hd0]; simp only [hjS, ↓reduceIte]
        rw [hm_eq]; unfold H_rev; rw [hstep]
        have h0 := hH₀ m hm; rw [hm_eq] at h0; exact h0
  -- Exact carry shift identity in `ZMod (3^K)`!
  have hcarry_shift :
      (carryTerras (rightOfGaps (S_pre := S_pre) p) : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ S_pre) =
        (carryTerras (rightOfGaps (S_pre := S_pre) p₀) : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ S_pre) +
        ∑ j ∈ S, (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) *
          (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2)) := by
    rw [carryTerras_rightOfGaps_zmod hp_mem, carryTerras_rightOfGaps_zmod hp₀,
      sum_range_two_mul_add_one T, sum_range_two_mul_add_one T]
    have heven : ∑ j ∈ Finset.range (T + 1),
          (3 : ZMod (3 ^ K)) ^ (2 * j) * (((2 : ZMod (3 ^ K))⁻¹) ^ (p.1 + partialSum (extB p.2) (2 * j))) =
        ∑ j ∈ Finset.range (T + 1),
          (3 : ZMod (3 ^ K)) ^ (2 * j) * (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ T := by have := Finset.mem_range.mp hj; omega
      rw [hps j hjle]; rfl
    have h2unit : IsUnit (2 : ZMod (3 ^ K)) := by
      simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr (Nat.Coprime.pow_right K (by decide))
    have h2inv : (2 : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 h2unit
    have hodd : ∑ j : Fin T,
          (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) * (((2 : ZMod (3 ^ K))⁻¹) ^ (p.1 + partialSum (extB p.2) (2 * j.val + 1))) =
        (∑ j : Fin T,
          (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) * (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j.val + 1)))) +
        ∑ j ∈ S, (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) *
          (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2)) := by
      have hS_eq : ∑ j ∈ S, (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) *
            (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2)) =
          ∑ j : Fin T, if j ∈ S then (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) *
            (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2)) else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hS_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjS : j ∈ S
      · simp only [hjS, ↓reduceIte]
        have hp₀2 := (hp₀_val j (hS hjS)).1
        have hps_p : p.1 + partialSum (extB p.2) (2 * j.val + 1) =
            p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 1 := by
          unfold partialSum; rw [Finset.sum_range_succ]
          have h1 := hps j.val (le_of_lt j.isLt); unfold partialSum at h1; rw [h1]
          unfold extB; simp only [show 2 * j.val < 2 * T by omega, ↓reduceDIte]
          dsimp [p, flipSubset]
          have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
          rw [hd0]; simp only [hjS, ↓reduceIte, show (2 * j.val) % 2 = 0 by omega]; ring
        have hps_p0 : p₀.1 + partialSum (extB p₀.2) (2 * j.val + 1) =
            p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2 := by
          unfold partialSum; rw [Finset.sum_range_succ]
          unfold extB; simp only [show 2 * j.val < 2 * T by omega, ↓reduceDIte, hp₀2]; ring
        rw [hps_p, hps_p0]
        set e := p₀.1 + partialSum (extB p₀.2) (2 * j.val)
        have hpow_step : ((2 : ZMod (3 ^ K))⁻¹) ^ (e + 1) =
            ((2 : ZMod (3 ^ K))⁻¹) ^ (e + 2) + ((2 : ZMod (3 ^ K))⁻¹) ^ (e + 2) := by
          calc ((2 : ZMod (3 ^ K))⁻¹) ^ (e + 1)
              = ((2 : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K))⁻¹) * ((2 : ZMod (3 ^ K))⁻¹) ^ (e + 1) := by
                rw [h2inv, one_mul]
            _ = (2 : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ (e + 2)) := by
                rw [show e + 2 = (e + 1) + 1 by omega, pow_succ]; ring
            _ = ((2 : ZMod (3 ^ K))⁻¹) ^ (e + 2) + ((2 : ZMod (3 ^ K))⁻¹) ^ (e + 2) := two_mul _
        rw [hpow_step, mul_add]
      · simp only [hjS, ↓reduceIte, add_zero]
        have hstep : partialSum (extB p.2) (2 * j.val + 1) = partialSum (extB p₀.2) (2 * j.val + 1) := by
          unfold partialSum; rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have h1 := hps j.val (le_of_lt j.isLt); unfold partialSum at h1; rw [h1]
          unfold extB; simp only [show 2 * j.val < 2 * T by omega, ↓reduceDIte]
          dsimp [p, flipSubset]
          have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
          rw [hd0]; simp only [hjS, ↓reduceIte]
        rw [hstep]; rfl
    rw [heven, hodd]; ring
  exact ⟨hp_mem, hps, hA_eq, hcanon_p, hH_p, hcarry_shift⟩

private lemma flipSubset_inj {T : ℕ} (p₀ : GapTuple T) {A : Finset (Fin T)}
    (hp₀_val : ∀ j ∈ A, p₀.2 ⟨2 * j.val, by omega⟩ = 2) :
    Set.InjOn (flipSubset p₀) (A.powerset : Set (Finset (Fin T))) := by
  intro S₁ hS₁ S₂ hS₂ heq
  have h1 := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁)
  have h2 := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂)
  ext j
  by_cases hjA : j ∈ A
  · have hval := congrFun (congrArg Prod.snd heq) ⟨2 * j.val, by omega⟩
    dsimp [flipSubset] at hval
    have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
    rw [hd0] at hval
    simp only [show (2 * j.val) % 2 = 0 by omega, ↓reduceIte, hp₀_val j hjA] at hval
    by_cases h1j : j ∈ S₁ <;> by_cases h2j : j ∈ S₂ <;> simp_all
  · exact ⟨fun h => absurd (h1 h) hjA, fun h => absurd (h2 h) hjA⟩

set_option maxHeartbeats 1200000 in
/-- **Term (II) Swap-Orbit & Reciprocity Bound (`S_pre ≤ B`):**
Averages over the free-bit swap orbits on `activePairs T u t₀ p` and applies `reciprocity_swap_cos_bound`,
producing an `L`-independent prefix sum weighted by `cosProdF` plus a tiny `3^{-(K - N)}` error! -/
private lemma EKL_main_swap_reciprocity_bound (L H E u R₀ t₀ : ℕ) (ξ ℓ : ℤ)
    (hE : 1200 ≤ E) (hHlo : 2 ^ (E - 2) ≤ H) (hHL : H ≤ L) (hu : u ≤ E / 2)
    (ht0 : t₀ ≤ 63 * E / 250) (hBR : 238 * E / 250 + R₀ ≤ E)
    (hcong : ((2 ^ R₀ : ℤ) * ξ : ZMod (3 ^ (K_star L + u))) = (ℓ : ZMod (3 ^ (K_star L + u))))
    (hℓ0 : ℓ ≠ 0) (hv_le : (Int.natAbs ℓ).factorization 2 ≤ 2 * t₀ + 3 + R₀) :
    let K := K_star L + u
    let T := 63 * E / 250
    let N := 2 * T + 1
    let B := 238 * E / 250
    let v := (Int.natAbs ℓ).factorization 2
    let c_odd : ℤ := ℓ / (2 ^ v : ℤ)
    let z₀ : ZMod (2 ^ E) := -(((3 : ZMod (2 ^ E))⁻¹) ^ K)
    ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ (EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B),
          eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) *
        ∑ p ∈ PrefLeB T B,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (gapSum p - N) *
              (cosProdF E T u t₀ R₀ v c_odd z₀ p +
                (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) := by
  intro K T N B v c_odd z₀
  have ⟨hp1, hp2, hq1, hq2, hth1, hth2⟩ := p_c_tight
  have hp_pos : 0 < p_c := by linarith
  have hq_pos : 0 < q_c := by linarith
  have hth_pos : 0 < θ_c := by linarith
  have hE_pow_dom : E ^ 4 < 2 ^ (E - 2) := by
    have h1 : ∀ k : ℕ, 44 ≤ k → (k + 2) ^ 4 < 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : (m + 1 + 2) ^ 4 ≤ 2 * (m + 2) ^ 4 := by
          have : (m + 1 + 2) ^ 4 = (m + 2) ^ 4 + 4 * (m + 2) ^ 3 + 6 * (m + 2) ^ 2 + 4 * (m + 2) + 1 := by ring
          have hm1 : 4 * (m + 2) ^ 3 + 6 * (m + 2) ^ 2 + 4 * (m + 2) + 1 ≤ (m + 2) ^ 4 := by
            have h12 : 12 ≤ m + 2 := by omega
            have hsq : (m + 2) ^ 2 ≤ (m + 2) ^ 3 := by nlinarith
            have hcu : 10 * (m + 2) ^ 3 ≤ (m + 2) ^ 4 := by nlinarith
            nlinarith
          omega
        have h2pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
    have hres := h1 (E - 2) (by omega)
    rwa [show E - 2 + 2 = E by omega] at hres
  have hEL : 1000 * E < L := by
    have h1 : 1000 * E ≤ E ^ 4 := by
      have : 1000 ≤ E ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hE 3)
      calc 1000 * E ≤ E ^ 3 * E := Nat.mul_le_mul_right E this
        _ = E ^ 4 := by ring
    omega
  have hL36 : 36 ≤ L := by omega
  have hN1 : 1 ≤ N := by omega
  have hKstar_lo : (L : ℝ) / θ_c < (K_star L : ℝ) := by
    have hle : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have hne : (L : ℝ) / θ_c ≠ (K_star L : ℝ) := by
      intro heq
      have h1 : (L : ℝ) * Real.log 2 = (K_star L : ℝ) * Real.log 3 := by
        unfold θ_c at heq
        have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        rw [div_div_eq_mul_div, div_eq_iff h3] at heq; exact heq
      have hpow : (2 : ℝ) ^ L = (3 : ℝ) ^ (K_star L) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L),
          ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (K_star L)),
          Real.log_pow, Real.log_pow, h1]
      have hnat : 2 ^ L = 3 ^ (K_star L) := by exact_mod_cast hpow
      have h2dvd : 2 ∣ 3 ^ (K_star L) := by rw [← hnat]; exact dvd_pow_self 2 (by omega)
      have h2dvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      omega
    exact lt_of_le_of_ne hle hne
  have hKstar_hi : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdL_pos : 0 < ((K : ℝ) * thetaLog - (L : ℝ)) - (u : ℝ) * thetaLog := by
    change 0 < ((K : ℝ) * θ_c - (L : ℝ)) - (u : ℝ) * θ_c
    have hKcast : (K : ℝ) = (K_star L : ℝ) + (u : ℝ) := Nat.cast_add _ _
    rw [hKcast]
    have h1 : (L : ℝ) < (K_star L : ℝ) * θ_c := (div_lt_iff₀ hth_pos).mp hKstar_lo
    linarith
  have hdL_lt : ((K : ℝ) * θ_c - (L : ℝ)) - (u : ℝ) * θ_c < θ_c := by
    have hKcast : (K : ℝ) = (K_star L : ℝ) + (u : ℝ) := Nat.cast_add _ _
    rw [hKcast]
    have h1 := mul_lt_mul_of_pos_right hKstar_hi hth_pos
    rw [add_mul, div_mul_cancel₀ _ hth_pos.ne', one_mul] at h1
    linarith
  set d₀ : ℝ := (K : ℝ) * θ_c - (L : ℝ)
  have hd0_pos : 0 < d₀ := by
    have : 0 ≤ (u : ℝ) * θ_c := by positivity
    have h1 : 0 < d₀ - (u : ℝ) * θ_c := hdL_pos
    linarith
  have hKL : K < L := by
    have hKcast : (K : ℝ) = (K_star L : ℝ) + (u : ℝ) := Nat.cast_add _ _
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h1 : (K : ℝ) < (L : ℝ) / θ_c + 1 + (u : ℝ) := by linarith
    have h2 : (L : ℝ) / θ_c < (53 / 84 : ℝ) * (L : ℝ) := by rw [div_lt_iff₀ hth_pos]; nlinarith
    have h3 : (u : ℝ) ≤ (E : ℝ) := by exact_mod_cast (show u ≤ E by omega)
    have h4 : 1000 * (E : ℝ) < (L : ℝ) := by exact_mod_cast hEL
    have hE1200 : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
    have h5 : (K : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast h5
  have hNK : N < K := by
    have hK_ge : (K_star L : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h2 : (94 / 149 : ℝ) * (L : ℝ) < (L : ℝ) / θ_c := by rw [lt_div_iff₀ hth_pos]; nlinarith
    have h3 : (N : ℝ) ≤ (E : ℝ) := by exact_mod_cast (show N ≤ E by omega)
    have h4 : 1000 * (E : ℝ) < (L : ℝ) := by exact_mod_cast hEL
    have h5 : (N : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast h5
  have hlo := (theorem_skip_free_cycle_lemma_EKL_lower L K (by omega) hKL hd0_pos).2
  have hEKL_prob_pos : 0 < EKL_prob L K := lt_of_lt_of_le (by positivity) hlo
  have hEKL_card_pos : (0 : ℝ) < ((EKL_set L K).card : ℝ) := by
    rw [EKL_prob_eq_card_mul] at hEKL_prob_pos
    by_contra hle; push Not at hle
    have h0 : ((EKL_set L K).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0] at hEKL_prob_pos; simp at hEKL_prob_pos
  have hexp_d0 : Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 101 / 100 := by
    have hd_arg : p_c * d₀ ^ 2 / (q_c * (L : ℝ)) ≤ 1 / 200 := by
      have hd_ub : d₀ ≤ 2 * (E : ℝ) := by
        have huE : (u : ℝ) ≤ (E : ℝ) := by exact_mod_cast (show u ≤ E by omega)
        have hE1200 : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
        nlinarith
      have hd_sq : d₀ ^ 2 ≤ 4 * (E : ℝ) ^ 2 := by nlinarith
      have hE4_L : (E : ℝ) ^ 4 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le hE_pow_dom (le_trans hHlo hHL))
      have hE1200 : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
      have hE2_le : 1440000 * (E : ℝ) ^ 2 ≤ (E : ℝ) ^ 4 := by
        have h1 : (1440000 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (E : ℝ)]
      have hE2_nn : 0 ≤ (E : ℝ) ^ 2 := sq_nonneg _
      rw [div_le_iff₀ (by positivity)]
      calc p_c * d₀ ^ 2 ≤ (53 / 84 : ℝ) * (4 * (E : ℝ) ^ 2) :=
            mul_le_mul hp2.le hd_sq (sq_nonneg _) (by norm_num)
        _ ≤ (1 / 200 : ℝ) * ((31 / 84 : ℝ) * (E : ℝ) ^ 4) := by linarith
        _ ≤ (1 / 200 : ℝ) * (q_c * (L : ℝ)) := by
            have hqL : (31 / 84 : ℝ) * (E : ℝ) ^ 4 ≤ q_c * (L : ℝ) :=
              mul_le_mul hq1.le hE4_L.le (by positivity) hq_pos.le
            linarith
    have hu4 := exp_upper_deg4 (x := 1 / 200) (by norm_num) (by norm_num)
    have hmono := Real.exp_le_exp.mpr hd_arg
    norm_num at hu4; linarith
  -- Group `(EKL_set L K).filter (S_pre ≤ B)` by `s_pre ∈ Finset.Icc N B`
  have hmaps_s : ∀ Z ∈ (EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B),
      S_pre_of Z N ∈ Finset.Icc N B := by
    intro Z hZ
    have ⟨hmem, hleB⟩ := Finset.mem_filter.mp hZ
    have ⟨_, hNS, _, _, _⟩ := EKL_split_pieces Z hmem hN1 hNK
    rw [Finset.mem_Icc]; exact ⟨hNS, hleB⟩
  have hfib_s := Finset.sum_fiberwise_of_maps_to hmaps_s
    (fun Z => eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)))
  rw [← hfib_s, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  -- Bound each `s_pre ∈ Finset.Icc N B` slice!
  have hslice_bound : ∀ s_pre ∈ Finset.Icc N B,
      (1 / ((EKL_set L K).card : ℝ)) *
        ‖∑ Z ∈ ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre),
            eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) *
        ∑ p ∈ ValidGapPrefix T s_pre,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (s_pre - N) *
              (cosProdF E T u t₀ R₀ v c_odd z₀ p +
                (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) := by
    intro s_pre hs_pre
    have ⟨hNs, hsB⟩ := Finset.mem_Icc.mp hs_pre
    have hsL : s_pre < L := by omega
    have hL_eq : (L - s_pre) + s_pre = L := Nat.sub_add_cancel (le_of_lt hsL)
    set AdmGaps : Finset (GapTuple T) :=
      (ValidGapPrefix T s_pre).filter (fun p => ∀ m < 2 * T, 0 < H_rev K L p.1 (extB p.2) m)
    -- If `EKL_set (L - s_pre) (K - N)` is empty, the fiber is empty!
    by_cases hZL_empty : (EKL_set (L - s_pre) (K - N)).card = 0
    · have hfib_empty : ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Z hZ
        have ⟨hZ1, hseq⟩ := Finset.mem_filter.mp hZ
        have hZmem := (Finset.mem_filter.mp hZ1).1
        have hZcnt : countTrue Z = K := by unfold EKL_set at hZmem; exact (Finset.mem_filter.mp hZmem).2.1
        have hZsurv := by unfold EKL_set at hZmem; exact (Finset.mem_filter.mp hZmem).2.2
        have ⟨_, _, hpref_s⟩ := splitPos_spec Z N hN1 (by omega)
        have hsp_eq : splitPos Z N = L - s_pre := by unfold S_pre_of at hseq; omega
        let Z_L : Fin (L - s_pre) → Bool := fun i => Z ⟨i.val, by have := i.isLt; omega⟩
        have hZL_mem : Z_L ∈ EKL_set (L - s_pre) (K - N) := by
          unfold EKL_set; rw [Finset.mem_filter]
          have hcat : concatBits hL_eq Z_L (fun j => Z ⟨(L - s_pre) + j.val, by have := j.isLt; omega⟩) = Z := by
            funext i; unfold concatBits; split_ifs with hi
            · rfl
            · dsimp only; congr 1; apply Fin.ext; dsimp; omega
          refine ⟨Finset.mem_univ _, ?_, fun t => ?_⟩
          · have h1 := countTruePrefix_concat_left hL_eq Z_L (fun j => Z ⟨(L - s_pre) + j.val, by have := j.isLt; omega⟩) (L - s_pre) le_rfl
            rw [hcat, countTruePrefix_eq_countTrue] at h1
            calc countTrue Z_L = countTruePrefix Z (L - s_pre) := h1.symm
              _ = countTruePrefix Z (splitPos Z N) := by rw [hsp_eq]
              _ = K - N := by rw [hpref_s, hZcnt]
          · have h1 := countTruePrefix_concat_left hL_eq Z_L (fun j => Z ⟨(L - s_pre) + j.val, by have := j.isLt; omega⟩) (t.val + 1) (by omega)
            rw [hcat] at h1; rw [← h1]; exact hZsurv ⟨t.val, by have := t.isLt; omega⟩
        have hpos := Finset.card_pos.mpr ⟨Z_L, hZL_mem⟩
        omega
      rw [hfib_empty, Finset.sum_empty, norm_zero, mul_zero]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
      split_ifs
      · refine mul_nonneg (by positivity) (add_nonneg ?_ (by positivity))
        unfold cosProdF; exact Finset.prod_nonneg fun _ _ => abs_nonneg _
      · exact le_rfl
    · -- Nonempty `EKL_set (L - s_pre) (K - N)`!
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hZL_empty) with ⟨Z₀, hZ₀⟩
      have hSsuf12 : 12 ≤ L - s_pre := by omega
      have hm1 : 1 ≤ K - N := by omega
      have hmS : K - N ≤ L - s_pre := by
        have hcnt : countTrue Z₀ = K - N := by unfold EKL_set at hZ₀; exact (Finset.mem_filter.mp hZ₀).2.1
        rw [← hcnt]; unfold countTrue; exact le_trans (Finset.card_filter_le _ _) (by simp)
      have hh_pos : 0 < ((K - N : ℕ) : ℝ) * θ_c - ((L - s_pre : ℕ) : ℝ) := by
        unfold EKL_set at hZ₀
        have ⟨hcnt, hsurv⟩ := (Finset.mem_filter.mp hZ₀).2
        have hlast := hsurv ⟨L - s_pre - 1, by omega⟩
        have hidx : L - s_pre - 1 + 1 = L - s_pre := by omega
        rw [hidx, countTruePrefix_eq_countTrue, hcnt] at hlast
        have hmul : θ_c * p_c = 1 := by
          unfold θ_c p_c; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
            (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
        have h1 := mul_lt_mul_of_pos_left hlast hth_pos
        have hcast : ((L - s_pre - 1 : ℕ) : ℝ) + 1 = ((L - s_pre : ℕ) : ℝ) := by exact_mod_cast hidx
        rw [hcast] at h1
        have h2 : θ_c * (p_c * ((L - s_pre : ℕ) : ℝ)) = ((L - s_pre : ℕ) : ℝ) := by
          rw [← mul_assoc, hmul, one_mul]
        linarith
      -- Bijection between fiber and `EKL_set (L - s_pre) (K - N) ×ˢ AdmGaps`!
      have hbij_sum : ∑ Z ∈ ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre),
            eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) =
          ∑ qp ∈ EKL_set (L - s_pre) (K - N) ×ˢ AdmGaps,
            eTorus ((ξ : ℝ) * (y0Terras (concatBits hL_eq qp.1 (rightOfGaps (S_pre := s_pre) qp.2)) : ℝ) / (3 ^ K : ℝ)) := by
        symm
        refine Finset.sum_bij (fun qp _ => concatBits hL_eq qp.1 (rightOfGaps (S_pre := s_pre) qp.2)) ?_ ?_ ?_ ?_
        · intro qp hqp
          have ⟨hZL, hp_adm⟩ := Finset.mem_product.mp hqp
          have ⟨hp_val, hp_H⟩ := Finset.mem_filter.mp hp_adm
          have hmem_EKL := (concat_rightOfGaps_mem_EKL_iff hsL hNK hd0_pos hZL hp_val).mpr hp_H
          have hZL_cnt : countTrue qp.1 = K - N := by unfold EKL_set at hZL; exact (Finset.mem_filter.mp hZL).2.1
          have hsp := splitPos_concat hL_eq qp.1 (rightOfGaps (S_pre := s_pre) qp.2) hN1 (by omega) (rightOfGaps_mem hp_val)
          have hSpre : S_pre_of (concatBits hL_eq qp.1 (rightOfGaps (S_pre := s_pre) qp.2)) N = s_pre := by
            unfold S_pre_of; rw [hsp]; omega
          simp only [Finset.mem_filter]
          exact ⟨⟨hmem_EKL, by omega⟩, hSpre⟩
        · intro qp₁ hqp₁ qp₂ hqp₂ heq
          have ⟨_, hp₁_adm⟩ := Finset.mem_product.mp hqp₁
          have ⟨_, hp₂_adm⟩ := Finset.mem_product.mp hqp₂
          have hp₁ := (Finset.mem_filter.mp hp₁_adm).1
          have hp₂ := (Finset.mem_filter.mp hp₂_adm).1
          have hL_eq' : qp₁.1 = qp₂.1 := by
            funext i
            have hi := congrFun heq ⟨i.val, by have := i.isLt; omega⟩
            unfold concatBits at hi; simp only [i.isLt, ↓reduceDIte] at hi; exact hi
          have hR_eq' : rightOfGaps (S_pre := s_pre) qp₁.2 = rightOfGaps (S_pre := s_pre) qp₂.2 := by
            funext j
            have hj := congrFun heq ⟨(L - s_pre) + j.val, by have := j.isLt; omega⟩
            unfold concatBits at hj
            simp only [show ¬ ((L - s_pre) + j.val < L - s_pre) by omega, ↓reduceDIte, Nat.add_sub_cancel_left] at hj
            exact hj
          have hp_eq := (rightOfGaps_bij_RightBitstrings T s_pre).2.1 hp₁ hp₂ hR_eq'
          exact Prod.ext hL_eq' hp_eq
        · intro Z hZ
          have ⟨hZ1, hseq⟩ := Finset.mem_filter.mp hZ
          have hZmem := (Finset.mem_filter.mp hZ1).1
          have hZcnt : countTrue Z = K := by unfold EKL_set at hZmem; exact (Finset.mem_filter.mp hZmem).2.1
          have hZsurv := by unfold EKL_set at hZmem; exact (Finset.mem_filter.mp hZmem).2.2
          have ⟨hs_lt, hZs, hpref_s⟩ := splitPos_spec Z N hN1 (by omega)
          have hsp_eq : splitPos Z N = L - s_pre := by unfold S_pre_of at hseq; omega
          let Z_L : Fin (L - s_pre) → Bool := fun i => Z ⟨i.val, by have := i.isLt; omega⟩
          let Z_R : Fin s_pre → Bool := fun j => Z ⟨(L - s_pre) + j.val, by have := j.isLt; omega⟩
          have hcat : concatBits hL_eq Z_L Z_R = Z := by
            funext i; unfold concatBits; split_ifs with hi
            · rfl
            · dsimp [Z_R]; congr 1; apply Fin.ext; dsimp; omega
          have hZL_cnt : countTrue Z_L = K - N := by
            have h1 := countTruePrefix_concat_left hL_eq Z_L Z_R (L - s_pre) le_rfl
            rw [hcat, countTruePrefix_eq_countTrue] at h1
            calc countTrue Z_L = countTruePrefix Z (L - s_pre) := h1.symm
              _ = countTruePrefix Z (splitPos Z N) := by rw [hsp_eq]
              _ = K - N := by rw [hpref_s, hZcnt]
          have hZR_cnt : countTrue Z_R = N := by
            have h1 := countTrue_concat hL_eq Z_L Z_R; rw [hcat, hZcnt, hZL_cnt] at h1; omega
          have hZL_mem : Z_L ∈ EKL_set (L - s_pre) (K - N) := by
            unfold EKL_set; rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, hZL_cnt, fun t => ?_⟩
            have h1 := countTruePrefix_concat_left hL_eq Z_L Z_R (t.val + 1) (by omega)
            rw [hcat] at h1; rw [← h1]; exact hZsurv ⟨t.val, by have := t.isLt; omega⟩
          have hZR_mem : Z_R ∈ RightBitstrings N s_pre := by
            have hSpos : 0 < s_pre := by omega
            unfold RightBitstrings; simp only [hSpos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, hZR_cnt⟩
            dsimp [Z_R]; convert hZs using 2; apply Fin.ext; dsimp; omega
          rcases (rightOfGaps_bij_RightBitstrings T s_pre).2.2 Z_R hZR_mem with ⟨p, hp_val, hp_eq⟩
          have hp_H : ∀ m < 2 * T, 0 < H_rev K L p.1 (extB p.2) m :=
            (concat_rightOfGaps_mem_EKL_iff hsL hNK hd0_pos hZL_mem hp_val).mp (by rwa [hp_eq, hcat])
          refine ⟨(Z_L, p), Finset.mem_product.mpr ⟨hZL_mem, Finset.mem_filter.mpr ⟨hp_val, hp_H⟩⟩, ?_⟩
          dsimp; rw [hp_eq, hcat]
        · intro _ _; rfl
      -- Factor `eTorus (ξ * y0Terras (concat Z_L (rightOfGaps p)) / 3^K)` into `Z_L`-part * `p`-part!
      have hphase_factor : ∀ Z_L ∈ EKL_set (L - s_pre) (K - N), ∀ p ∈ AdmGaps,
          eTorus ((ξ : ℝ) * (y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ℝ) / (3 ^ K : ℝ)) =
          eTorus ((ξ : ℝ) * (((((3 : ZMod (3 ^ K)) ^ N * (carryTerras Z_L : ZMod (3 ^ K))) *
              (((2 : ZMod (3 ^ K))⁻¹) ^ L)).val : ℕ) : ℝ) / (3 ^ K : ℝ)) *
          eTorus ((ξ : ℝ) * ((((carryTerras (rightOfGaps (S_pre := s_pre) p) : ZMod (3 ^ K)) *
              (((2 : ZMod (3 ^ K))⁻¹) ^ s_pre)).val : ℕ) : ℝ) / (3 ^ K : ℝ)) := by
        intro Z_L hZL p hp_adm
        have hp_val := (Finset.mem_filter.mp hp_adm).1
        have hSpos : 0 < s_pre := by omega
        have hZR_cnt : countTrue (rightOfGaps (S_pre := s_pre) p) = N := by
          have hm := rightOfGaps_mem hp_val
          unfold RightBitstrings at hm; simp only [hSpos, ↓reduceDIte] at hm
          exact (Finset.mem_filter.mp hm).2.2
        have hZL_cnt : countTrue Z_L = K - N := by unfold EKL_set at hZL; exact (Finset.mem_filter.mp hZL).2.1
        have hcat_cnt : countTrue (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) = K := by
          rw [countTrue_concat, hZL_cnt, hZR_cnt]; omega
        have hne3K : NeZero (3 ^ K) := ⟨by positivity⟩
        have h2unit : IsUnit (2 : ZMod (3 ^ K)) := by
          simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr (Nat.Coprime.pow_right K (by decide))
        have h2inv : (2 : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 h2unit
        set xL : ZMod (3 ^ K) := ((3 : ZMod (3 ^ K)) ^ N * (carryTerras Z_L : ZMod (3 ^ K))) * (((2 : ZMod (3 ^ K))⁻¹) ^ L)
        set xR : ZMod (3 ^ K) := (carryTerras (rightOfGaps (S_pre := s_pre) p) : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ s_pre)
        have hy0_eq : (y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ZMod (3 ^ K)) = xL + xR := by
          have hy0_def : y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) =
              ((carryTerras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ZMod (3 ^ K)) *
                (((2 : ZMod (3 ^ K))⁻¹) ^ L)).val := by
            unfold y0Terras; rw [hcat_cnt]
          rw [hy0_def, ZMod.natCast_zmod_val, carryTerras_concat, hZR_cnt]
          push_cast
          dsimp [xL, xR]
          rw [add_mul]
          congr 1
          have h2L : (((2 : ZMod (3 ^ K))⁻¹) ^ L) =
              (((2 : ZMod (3 ^ K))⁻¹) ^ (L - s_pre)) * (((2 : ZMod (3 ^ K))⁻¹) ^ s_pre) := by
            rw [← pow_add, hL_eq]
          rw [h2L, mul_assoc ((2 : ZMod (3 ^ K)) ^ (L - s_pre)), mul_left_comm (carryTerras _ : ZMod (3 ^ K)),
            ← mul_assoc ((2 : ZMod (3 ^ K)) ^ (L - s_pre)), ← mul_pow, h2inv, one_pow, one_mul]
        -- `y0Terras ≡ xL.val + xR.val (mod 3^K)` so `eTorus` matches!
        have hdvd : ((3 ^ K : ℕ) : ℤ) ∣
            (y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ℤ) - ((xL.val : ℤ) + (xR.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [hy0_eq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        rcases hdvd with ⟨q, hq⟩
        rw [← eTorus_add]
        have harg : (ξ : ℝ) * (y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ℝ) / (3 ^ K : ℝ) =
            ((ξ : ℝ) * (xL.val : ℝ) / (3 ^ K : ℝ) + (ξ : ℝ) * (xR.val : ℝ) / (3 ^ K : ℝ)) + ((ξ * q : ℤ) : ℝ) := by
          have hq_r : (y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ℝ) =
              (xL.val : ℝ) + (xR.val : ℝ) + (3 ^ K : ℝ) * (q : ℝ) := by
            have h1 : (y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ℝ) -
                ((xL.val : ℝ) + (xR.val : ℝ)) = (3 ^ K : ℝ) * (q : ℝ) := by exact_mod_cast hq
            linarith
          have h3K_ne : (3 ^ K : ℝ) ≠ 0 := by positivity
          rw [hq_r]; push_cast; field_simp [h3K_ne]
        rw [harg, eTorus_add_int]
      -- Norm of the factored double sum
      set phaseR : GapTuple T → ℂ := fun p =>
        eTorus ((ξ : ℝ) * ((((carryTerras (rightOfGaps (S_pre := s_pre) p) : ZMod (3 ^ K)) *
          (((2 : ZMod (3 ^ K))⁻¹) ^ s_pre)).val : ℕ) : ℝ) / (3 ^ K : ℝ))
      have hnorm_fac :
          ‖∑ Z ∈ ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre),
              eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
            ((EKL_set (L - s_pre) (K - N)).card : ℝ) * ‖∑ p ∈ AdmGaps, phaseR p‖ := by
        rw [hbij_sum, Finset.sum_product]
        have hrew : ∑ Z_L ∈ EKL_set (L - s_pre) (K - N), ∑ p ∈ AdmGaps,
              eTorus ((ξ : ℝ) * (y0Terras (concatBits hL_eq Z_L (rightOfGaps (S_pre := s_pre) p)) : ℝ) / (3 ^ K : ℝ)) =
            (∑ Z_L ∈ EKL_set (L - s_pre) (K - N),
              eTorus ((ξ : ℝ) * (((((3 : ZMod (3 ^ K)) ^ N * (carryTerras Z_L : ZMod (3 ^ K))) *
                (((2 : ZMod (3 ^ K))⁻¹) ^ L)).val : ℕ) : ℝ) / (3 ^ K : ℝ))) *
            (∑ p ∈ AdmGaps, phaseR p) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Z_L hZL => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => hphase_factor Z_L hZL p hp
        rw [hrew, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖∑ Z_L ∈ EKL_set (L - s_pre) (K - N), _‖
            ≤ ∑ Z_L ∈ EKL_set (L - s_pre) (K - N), ‖_‖ := norm_sum_le _ _
          _ = ∑ _Z_L ∈ EKL_set (L - s_pre) (K - N), (1 : ℝ) := Finset.sum_congr rfl fun _ _ => eTorus_norm _
          _ = ((EKL_set (L - s_pre) (K - N)).card : ℝ) := by simp
      -- Bound `‖∑ p ∈ AdmGaps, phaseR p‖` via `canonicalRep` fiberwise swap-orbit factorization!
      have horbit_bound : ‖∑ p ∈ AdmGaps, phaseR p‖ ≤
          ∑ p ∈ AdmGaps, (cosProdF E T u t₀ R₀ v c_odd z₀ p +
            (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) := by
        have hmaps_c : ∀ p ∈ AdmGaps, canonicalRep T u t₀ p ∈ AdmGaps.image (canonicalRep T u t₀) :=
          fun p hp => Finset.mem_image_of_mem _ hp
        have hfib_c := Finset.sum_fiberwise_of_maps_to hmaps_c phaseR
        rw [← hfib_c]
        have hfib_rhs := Finset.sum_fiberwise_of_maps_to hmaps_c
          (fun p => cosProdF E T u t₀ R₀ v c_odd z₀ p + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
        rw [← hfib_rhs]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p₀ hp₀_img => ?_)
        rcases Finset.mem_image.mp hp₀_img with ⟨p_src, hp_src, rfl⟩
        set p₀ := canonicalRep T u t₀ p_src
        have ⟨hp_src_val, hp_src_H⟩ := Finset.mem_filter.mp hp_src
        have ⟨ha_src, hb_src, hsum_src⟩ := mem_ValidGapPrefix_iff.mp hp_src_val
        have ⟨ha₀, hb₀, hps₀, hgs₀, hA₀, hcanon₀, ⟨S_src, hS_src, hflip_src⟩⟩ :=
          canonicalRep_props (u := u) (t₀ := t₀) ha_src hb_src
        have hp₀_val : p₀ ∈ ValidGapPrefix T s_pre :=
          mem_ValidGapPrefix_iff.mpr ⟨by rw [ha₀]; exact ha_src, hb₀, by rw [hgs₀]; exact hsum_src⟩
        have hp₀_H : ∀ m < 2 * T, 0 < H_rev K L p₀.1 (extB p₀.2) m := by
          intro m hm
          rcases Nat.mod_two_eq_zero_or_one m with he | ho
          · set j := m / 2
            have hm_eq : m = 2 * j := by omega
            rw [hm_eq]; unfold H_rev; rw [hps₀ j (by omega), ha₀]
            have h0 := hp_src_H m hm; rw [hm_eq] at h0; exact h0
          · set j : Fin T := ⟨m / 2, by omega⟩
            have hm_eq : m = 2 * j.val + 1 := by dsimp [j]; omega
            by_cases hjA : j ∈ activePairs T u t₀ p_src
            · have hsafe := (Finset.mem_filter.mp hjA).2.2.2
              have hstep : partialSum (extB p₀.2) (2 * j.val + 1) =
                  partialSum (extB p_src.2) (2 * j.val) + 2 := by
                unfold partialSum; rw [Finset.sum_range_succ]
                have h1 := hps₀ j.val (le_of_lt j.isLt); unfold partialSum at h1; rw [h1]
                unfold extB; simp only [show 2 * j.val < 2 * T by omega, ↓reduceDIte]
                dsimp [p₀, canonicalRep]
                have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
                rw [hd0]; simp only [hjA, show (2 * j.val) % 2 = 0 by omega, ↓reduceIte]
              rw [hm_eq]; unfold H_rev; rw [hstep, ha₀]
              unfold W_walk at hsafe
              have hcast2 : (((2 * j.val + 1 + 1 : ℕ) : ℝ)) = ((2 * j.val + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
              rw [hcast2]; push_cast at hsafe ⊢; linarith
            · have hstep : partialSum (extB p₀.2) (2 * j.val + 1) =
                  partialSum (extB p_src.2) (2 * j.val + 1) := by
                unfold partialSum; rw [Finset.sum_range_succ, Finset.sum_range_succ]
                have h1 := hps₀ j.val (le_of_lt j.isLt); unfold partialSum at h1; rw [h1]
                unfold extB; simp only [show 2 * j.val < 2 * T by omega, ↓reduceDIte]
                dsimp [p₀, canonicalRep]
                have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
                rw [hd0]; simp only [hjA, ↓reduceIte]
              rw [hm_eq]; unfold H_rev; rw [hstep, ha₀]
              have h0 := hp_src_H m hm; rw [hm_eq] at h0; exact h0
        set A := activePairs T u t₀ p₀
        have hp₀_two : ∀ j ∈ A, p₀.2 ⟨2 * j.val, by omega⟩ = 2 := by
          intro j hj
          have hj_src : j ∈ activePairs T u t₀ p_src := by rwa [← hA₀]
          change (canonicalRep T u t₀ p_src).2 ⟨2 * j.val, by omega⟩ = 2
          dsimp [canonicalRep]
          have hd0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
          rw [hd0]
          simp only [hj_src, show (2 * j.val) % 2 = 0 by omega, ↓reduceIte]
        -- Exact bijection: `A.powerset ≃ AdmGaps.filter (canonicalRep = p₀)` via `flipSubset p₀`!
        have hfib_bij : ∑ p ∈ AdmGaps.filter (fun p => canonicalRep T u t₀ p = p₀), phaseR p =
            ∑ S ∈ A.powerset, phaseR (flipSubset p₀ S) := by
          symm
          refine Finset.sum_bij (fun S _ => flipSubset p₀ S) ?_ ?_ ?_ ?_
          · intro S hS
            have hSsub := Finset.mem_powerset.mp hS
            have ⟨hp_v, _, _, hcan, hp_H, _⟩ := flipSubset_props hp₀_val hcanon₀ hdL_pos hp₀_H hSsub
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_v, hp_H⟩, hcan⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            exact flipSubset_inj p₀ hp₀_two hS₁ hS₂ heq
          · intro p hp
            have ⟨hp_adm, hcan⟩ := Finset.mem_filter.mp hp
            have ⟨hap, hbp, _⟩ := mem_ValidGapPrefix_iff.mp (Finset.mem_filter.mp hp_adm).1
            have ⟨_, _, _, _, hAp, _, ⟨S, hSA, hfl⟩⟩ := canonicalRep_props (u := u) (t₀ := t₀) hap hbp
            rw [hcan] at hAp hfl
            exact ⟨S, Finset.mem_powerset.mpr (by rwa [← hAp] at hSA), hfl⟩
          · intro _ _; rfl
        -- Factor `phaseR (flipSubset p₀ S)` into `phaseR p₀ * ∏ j ∈ S, eTorus(ξ * Δ_j / 3^K)`!
        let Δ_fn : Fin T → ZMod (3 ^ K) := fun j =>
          (3 : ZMod (3 ^ K)) ^ (2 * j.val + 1) *
            (((2 : ZMod (3 ^ K))⁻¹) ^ (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2))
        have hphase_S : ∀ S ∈ A.powerset,
            phaseR (flipSubset p₀ S) =
              phaseR p₀ * ∏ j ∈ S, eTorus ((ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ)) := by
          intro S hS
          have hSsub := Finset.mem_powerset.mp hS
          have ⟨_, _, _, _, _, hshift⟩ := flipSubset_props hp₀_val hcanon₀ hdL_pos hp₀_H hSsub
          have hprod_e : ∏ j ∈ S, eTorus ((ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ)) =
              eTorus (∑ j ∈ S, (ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ)) :=
            prod_eTorus_eq_eTorus_sum S _
          rw [hprod_e]; dsimp [phaseR]; rw [← eTorus_add]
          set xP : ZMod (3 ^ K) := (carryTerras (rightOfGaps (S_pre := s_pre) (flipSubset p₀ S)) : ZMod (3 ^ K)) *
            (((2 : ZMod (3 ^ K))⁻¹) ^ s_pre)
          set x0 : ZMod (3 ^ K) := (carryTerras (rightOfGaps (S_pre := s_pre) p₀) : ZMod (3 ^ K)) *
            (((2 : ZMod (3 ^ K))⁻¹) ^ s_pre)
          have hdvd : ((3 ^ K : ℕ) : ℤ) ∣ (xP.val : ℤ) - ((x0.val : ℤ) + ∑ j ∈ S, ((Δ_fn j).val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            rw [hshift]; ring
          rcases hdvd with ⟨q, hq⟩
          have harg : (ξ : ℝ) * (xP.val : ℝ) / (3 ^ K : ℝ) =
              ((ξ : ℝ) * (x0.val : ℝ) / (3 ^ K : ℝ) + ∑ j ∈ S, (ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ)) +
              ((ξ * q : ℤ) : ℝ) := by
            have hq_r : (xP.val : ℝ) = (x0.val : ℝ) + (∑ j ∈ S, ((Δ_fn j).val : ℝ)) + (3 ^ K : ℝ) * (q : ℝ) := by
              have h1 : (xP.val : ℝ) - ((x0.val : ℝ) + ∑ j ∈ S, ((Δ_fn j).val : ℝ)) = (3 ^ K : ℝ) * (q : ℝ) := by
                exact_mod_cast hq
              linarith
            have h3K_ne : (3 ^ K : ℝ) ≠ 0 := by positivity
            rw [hq_r, ← Finset.sum_div, ← Finset.mul_sum]; push_cast; field_simp [h3K_ne]
          rw [harg, eTorus_add_int]
        rw [hfib_bij, Finset.sum_congr rfl hphase_S, ← Finset.mul_sum, ← Finset.prod_one_add,
          norm_mul, eTorus_norm, one_mul, norm_prod]
        -- Pull out `2 ^ A.card` and apply `reciprocity_swap_cos_bound` + `prod_le_prod_add_card_mul`!
        have hpull2 : ∏ j ∈ A, ‖1 + eTorus ((ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ))‖ =
            (2 : ℝ) ^ A.card * ∏ j ∈ A, ‖(1 + eTorus ((ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ))) / 2‖ := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [norm_div, Complex.norm_ofNat]; ring
        rw [hpull2]
        have hprod_le : ∏ j ∈ A, ‖(1 + eTorus ((ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ))) / 2‖ ≤
            cosProdF E T u t₀ R₀ v c_odd z₀ p₀ + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ) := by
          have hstep1 : ∏ j ∈ A, ‖(1 + eTorus ((ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ))) / 2‖ ≤
              cosProdF E T u t₀ R₀ v c_odd z₀ p₀ +
                (A.card : ℝ) * (Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) := by
            unfold cosProdF
            refine prod_le_prod_add_card_mul A _ _ (Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) (by positivity)
              (fun j _ => ⟨norm_nonneg _, by
                rw [norm_div, Complex.norm_ofNat]
                have htri : ‖1 + eTorus ((ξ : ℝ) * ((Δ_fn j).val : ℝ) / (3 ^ K : ℝ))‖ ≤ 2 := by
                  calc _ ≤ ‖(1 : ℂ)‖ + ‖eTorus _‖ := norm_add_le _ _
                    _ = 2 := by rw [norm_one, eTorus_norm]; norm_num
                linarith⟩)
              (fun j _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩)
              (fun j hj => ?_)
            have hj_mem := Finset.mem_filter.mp hj
            have hjt0 : t₀ ≤ j.val := hj_mem.2.1
            have h2j1_lt : 2 * j.val + 1 < K := by omega
            have hnj_le : p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2 ≤ s_pre := by
              have h2j2 : 2 * j.val + 2 ≤ 2 * T := by omega
              have hps_le := partialSum_extB_mono (b := p₀.2) h2j2
              have hstep2 : partialSum (extB p₀.2) (2 * j.val + 2) =
                  partialSum (extB p₀.2) (2 * j.val) +
                    (p₀.2 ⟨2 * j.val, by omega⟩ + p₀.2 ⟨2 * j.val + 1, by omega⟩) := by
                unfold partialSum
                rw [show 2 * j.val + 2 = (2 * j.val + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
                unfold extB; simp [show 2 * j.val < 2 * T by omega, show 2 * j.val + 1 < 2 * T by omega]; ring
              have h3 := hj_mem.2.2.1
              have hgs_s : p₀.1 + partialSum (extB p₀.2) (2 * T) = s_pre := by
                change gapSum p₀ = s_pre; rw [hgs₀, hsum_src]
              omega
            have hmj_E : (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2) + R₀ ≤ E := by omega
            have hps_ge : 2 * t₀ ≤ partialSum (extB p₀.2) (2 * j.val) := by
              have h1 : ∀ k ≤ 2 * T, k ≤ partialSum (extB p₀.2) k := by
                intro k hk
                induction k with
                | zero => simp [partialSum]
                | succ m ihm =>
                  unfold partialSum; rw [Finset.sum_range_succ]
                  have hbm : 1 ≤ extB p₀.2 m := by
                    unfold extB; simp only [show m < 2 * T by omega, ↓reduceDIte]; exact hb₀ ⟨m, by omega⟩
                  have := ihm (by omega); unfold partialSum at this; omega
              have := h1 (2 * j.val) (by omega); omega
            have ha0_1 : 1 ≤ p₀.1 := by rw [ha₀]; exact ha_src
            have hv_le_mj : (Int.natAbs ℓ).factorization 2 ≤
                (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2) + R₀ := by omega
            have hrec := reciprocity_swap_cos_bound K R₀ (p₀.1 + partialSum (extB p₀.2) (2 * j.val) + 2)
              j.val E ξ ℓ h2j1_lt hmj_E hcong hℓ0 hv_le_mj
            have h3pow : (3 : ℝ) ^ (K - N) ≤ (3 : ℝ) ^ (K - (2 * j.val + 1)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv_le : Real.pi * |(ℓ : ℝ)| / (3 ^ (K - (2 * j.val + 1)) : ℝ) ≤
                Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h3pow
            linarith
          have hAcard_le : (A.card : ℝ) ≤ (T : ℝ) := by
            have : A.card ≤ T := le_trans (Finset.card_le_univ A) (by simp)
            exact_mod_cast this
          have hmul_le : (A.card : ℝ) * (Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) ≤
              (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hAcard_le (by positivity : 0 ≤ Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
            linarith [show (T : ℝ) * (Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) =
                (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ) by ring]
          linarith
        -- Match `(2 : ℝ) ^ A.card` with the fiber cardinality and constancy of `cosProdF` on the fiber!
        have hfib_card : (AdmGaps.filter (fun p => canonicalRep T u t₀ p = p₀)).card = 2 ^ A.card := by
          rw [← Finset.card_powerset]
          symm
          refine Finset.card_bij (fun S _ => flipSubset p₀ S) ?_ ?_ ?_
          · intro S hS
            have hSsub := Finset.mem_powerset.mp hS
            have ⟨hp_v, _, _, hcan, hp_H, _⟩ := flipSubset_props hp₀_val hcanon₀ hdL_pos hp₀_H hSsub
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_v, hp_H⟩, hcan⟩
          · intro S₁ hS₁ S₂ hS₂ heq; exact flipSubset_inj p₀ hp₀_two hS₁ hS₂ heq
          · intro p hp
            have ⟨hp_adm, hcan⟩ := Finset.mem_filter.mp hp
            have ⟨hap, hbp, _⟩ := mem_ValidGapPrefix_iff.mp (Finset.mem_filter.mp hp_adm).1
            have ⟨_, _, _, _, hAp, _, ⟨S, hSA, hfl⟩⟩ := canonicalRep_props (u := u) (t₀ := t₀) hap hbp
            rw [hcan] at hAp hfl
            exact ⟨S, Finset.mem_powerset.mpr (by rwa [← hAp] at hSA), hfl⟩
        have hconst_cos : ∀ p ∈ AdmGaps.filter (fun p => canonicalRep T u t₀ p = p₀),
            cosProdF E T u t₀ R₀ v c_odd z₀ p = cosProdF E T u t₀ R₀ v c_odd z₀ p₀ := by
          intro p hp
          have ⟨hp_adm, hcan⟩ := Finset.mem_filter.mp hp
          have ⟨hap, hbp, _⟩ := mem_ValidGapPrefix_iff.mp (Finset.mem_filter.mp hp_adm).1
          have ⟨ha_p, _, hps_p, _, hA_p, _, _⟩ := canonicalRep_props (u := u) (t₀ := t₀) hap hbp
          rw [hcan] at ha_p hps_p hA_p
          unfold cosProdF; rw [← hA_p]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [ha_p, hps_p j.val (le_of_lt j.isLt)]
        have hsum_eq : ∑ p ∈ AdmGaps.filter (fun p => canonicalRep T u t₀ p = p₀),
              (cosProdF E T u t₀ R₀ v c_odd z₀ p + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) =
            (2 : ℝ) ^ A.card * (cosProdF E T u t₀ R₀ v c_odd z₀ p₀ + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) := by
          rw [Finset.sum_congr rfl (fun p hp => by rw [hconst_cos p hp]), Finset.sum_const, hfib_card, nsmul_eq_mul]
          push_cast; rfl
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      -- Bound RN = `EKL_prob (L - s_pre) (K - N) / EKL_prob L K ≤ 140 * (1 + (17 / 100) * E)`!
      have hRN_le : EKL_prob (L - s_pre) (K - N) / EKL_prob L K ≤ 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) := by
        have hRN := theorem_explicit_ballot_RN_and_geom_K_tail.1 L K (L - s_pre) (K - N)
          hL36 hKL hd0_pos hSsuf12 hm1 hmS hh_pos
        have hratio_le : (L : ℝ) / ((L - s_pre : ℕ) : ℝ) ≤ 4 / 3 := by
          have hden_pos : (0 : ℝ) < ((L - s_pre : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_iff₀ hden_pos]
          have hnat : 3 * L ≤ 4 * (L - s_pre) := by omega
          have hcast : (3 : ℝ) * (L : ℝ) ≤ 4 * ((L - s_pre : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hrpow_le : ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ 154 / 100 := by
          have h1 : ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ (4 / 3 : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hratio_le (by norm_num)
          have h2 : (4 / 3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 154 / 100 := by
            have hsq : ((4 / 3 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = 64 / 27 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) ((3 : ℝ) / 2)]
          linarith
        have hh_le : (((K - N : ℕ) : ℝ) * θ_c - ((L - s_pre : ℕ) : ℝ) + 1) / (d₀ + 1) ≤
            1 + (17 / 100 : ℝ) * (E : ℝ) := by
          have hKsub : ((K - N : ℕ) : ℝ) = (K : ℝ) - (N : ℝ) := Nat.cast_sub (le_of_lt hNK)
          have hLsub : ((L - s_pre : ℕ) : ℝ) = (L : ℝ) - (s_pre : ℝ) := Nat.cast_sub (le_of_lt hsL)
          rw [hKsub, hLsub, div_le_iff₀ (by linarith)]
          have hs_le : (s_pre : ℝ) ≤ (238 / 250 : ℝ) * (E : ℝ) := by
            have h1 : 250 * s_pre ≤ 238 * E := by omega
            have h2 : (250 : ℝ) * (s_pre : ℝ) ≤ 238 * (E : ℝ) := by exact_mod_cast h1
            linarith
          have hN_ge : (126 / 250 : ℝ) * (E : ℝ) - 1 ≤ (N : ℝ) := by
            have h1 : 126 * E ≤ 250 * N + 250 := by omega
            have h2 : (126 : ℝ) * (E : ℝ) ≤ 250 * (N : ℝ) + 250 := by exact_mod_cast h1
            linarith
          have hE1200 : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
          nlinarith
        have hfac1 : (41 / (47 / 100 : ℝ)) * ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) *
            Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 140 := by
          have h1 : (41 / (47 / 100 : ℝ)) * ((L : ℝ) / ((L - s_pre : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤
              (41 / (47 / 100 : ℝ)) * (154 / 100 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
          calc _ ≤ ((41 / (47 / 100 : ℝ)) * (154 / 100 : ℝ)) * (101 / 100 : ℝ) :=
                mul_le_mul h1 hexp_d0 (Real.exp_pos _).le (by norm_num)
            _ ≤ 140 := by norm_num
        have h3 : (0 : ℝ) ≤ (((K - N : ℕ) : ℝ) * θ_c - ((L - s_pre : ℕ) : ℝ) + 1) / (d₀ + 1) := by positivity
        exact le_trans hRN (mul_le_mul hfac1 hh_le h3 (by norm_num))
      -- Convert card ratio `|EKL_set (L - s_pre) (K - N)| / |EKL_set L K|` to `p_c^N * q_c^(s_pre - N) * RN`
      have hcard_ratio : ((EKL_set (L - s_pre) (K - N)).card : ℝ) / ((EKL_set L K).card : ℝ) =
          p_c ^ N * q_c ^ (s_pre - N) * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K) := by
        rw [EKL_prob_eq_card_mul (L - s_pre) (K - N), EKL_prob_eq_card_mul L K]
        have hK_split : p_c ^ K = p_c ^ N * p_c ^ (K - N) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hNK)]
        have hL_split : q_c ^ (L - K) = q_c ^ (s_pre - N) * q_c ^ ((L - s_pre) - (K - N)) := by
          rw [← pow_add]; congr 1; omega
        have hp_ne : p_c ^ (K - N) ≠ 0 := by positivity
        have hq_ne : q_c ^ ((L - s_pre) - (K - N)) ≠ 0 := by positivity
        have hpN_ne : p_c ^ N ≠ 0 := by positivity
        have hqN_ne : q_c ^ (s_pre - N) ≠ 0 := by positivity
        rw [hK_split, hL_split]
        field_simp [hEKL_card_pos.ne', hp_ne, hq_ne, hpN_ne, hqN_ne]
      -- Show `p ∈ AdmGaps ⟹ ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j`!
      have hadm_surv : ∀ p ∈ AdmGaps, ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j := by
        intro p hp j hj
        have ⟨hp_val, hp_H⟩ := Finset.mem_filter.mp hp
        have ⟨_, _, hsum_p⟩ := mem_ValidGapPrefix_iff.mp hp_val
        rcases lt_or_eq_of_le hj with hjlt | rfl
        · have hH := hp_H (2 * j) (by omega)
          unfold H_rev at hH; unfold W_walk
          change 0 < d₀ + (p.1 : ℝ) + (partialSum (extB p.2) (2 * j) : ℝ) - ((2 * j + 1 : ℕ) : ℝ) * θ_c at hH
          change -θ_c < (u : ℝ) * θ_c + (p.1 : ℝ) + (partialSum (extB p.2) (2 * j) : ℝ) - ((2 * j + 1 : ℕ) : ℝ) * θ_c
          linarith
        · -- `j = T`: comes from `hh_pos : 0 < (K - N) * θ_c - (L - s_pre)`!
          have hKsub : ((K - N : ℕ) : ℝ) = (K : ℝ) - ((2 * T + 1 : ℕ) : ℝ) := Nat.cast_sub (le_of_lt hNK)
          have hLsub : ((L - s_pre : ℕ) : ℝ) = (L : ℝ) - (s_pre : ℝ) := Nat.cast_sub (le_of_lt hsL)
          have hs_eq : (s_pre : ℝ) = (p.1 : ℝ) + (partialSum (extB p.2) (2 * T) : ℝ) := by
            unfold gapSum at hsum_p; exact_mod_cast hsum_p.symm
          rw [hKsub, hLsub, hs_eq] at hh_pos
          unfold W_walk
          change -θ_c < (u : ℝ) * θ_c + (p.1 : ℝ) + (partialSum (extB p.2) (2 * T) : ℝ) - ((2 * T + 1 : ℕ) : ℝ) * θ_c
          linarith
      -- Assemble the slice bound!
      calc (1 / ((EKL_set L K).card : ℝ)) *
              ‖∑ Z ∈ ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre),
                  eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖
          ≤ (1 / ((EKL_set L K).card : ℝ)) *
              (((EKL_set (L - s_pre) (K - N)).card : ℝ) * ‖∑ p ∈ AdmGaps, phaseR p‖) :=
            mul_le_mul_of_nonneg_left hnorm_fac (by positivity)
        _ = (((EKL_set (L - s_pre) (K - N)).card : ℝ) / ((EKL_set L K).card : ℝ)) *
              ‖∑ p ∈ AdmGaps, phaseR p‖ := by ring
        _ = (p_c ^ N * q_c ^ (s_pre - N) * (EKL_prob (L - s_pre) (K - N) / EKL_prob L K)) *
              ‖∑ p ∈ AdmGaps, phaseR p‖ := by rw [hcard_ratio]
        _ ≤ (p_c ^ N * q_c ^ (s_pre - N) * (140 * (1 + (17 / 100 : ℝ) * (E : ℝ)))) *
              ∑ p ∈ AdmGaps, (cosProdF E T u t₀ R₀ v c_odd z₀ p +
                (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRN_le (by positivity)) horbit_bound (norm_nonneg _) (by positivity)
        _ = 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) *
              ∑ p ∈ AdmGaps, p_c ^ N * q_c ^ (s_pre - N) *
                (cosProdF E T u t₀ R₀ v c_odd z₀ p + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) := by
            rw [mul_comm (p_c ^ N * q_c ^ (s_pre - N)), mul_assoc, Finset.mul_sum]
        _ ≤ 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) *
              ∑ p ∈ ValidGapPrefix T s_pre,
                (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
                  p_c ^ N * q_c ^ (s_pre - N) *
                    (cosProdF E T u t₀ R₀ v c_odd z₀ p +
                      (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
                 else 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub : AdmGaps ⊆ ValidGapPrefix T s_pre := Finset.filter_subset _ _
            have hrew : ∑ p ∈ AdmGaps, p_c ^ N * q_c ^ (s_pre - N) *
                  (cosProdF E T u t₀ R₀ v c_odd z₀ p + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) =
                ∑ p ∈ AdmGaps, (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
                  p_c ^ N * q_c ^ (s_pre - N) *
                    (cosProdF E T u t₀ R₀ v c_odd z₀ p + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
                 else 0) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              symm; rw [ite_eq_left_iff]
              intro h; exact absurd (hadm_surv p hp) h
            rw [hrew]
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
            split_ifs
            · refine mul_nonneg (by positivity) (add_nonneg ?_ (by positivity))
              unfold cosProdF; exact Finset.prod_nonneg fun _ _ => abs_nonneg _
            · exact le_rfl
  -- Sum the slice bounds over `s_pre ∈ Finset.Icc N B` and reassemble into `PrefLeB T B`!
  have hpart_PrefLeB : ∑ s_pre ∈ Finset.Icc N B, ∑ p ∈ ValidGapPrefix T s_pre,
        (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
          p_c ^ N * q_c ^ (s_pre - N) *
            (cosProdF E T u t₀ R₀ v c_odd z₀ p + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
         else 0) =
      ∑ p ∈ PrefLeB T B,
        (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
          p_c ^ N * q_c ^ (gapSum p - N) *
            (cosProdF E T u t₀ R₀ v c_odd z₀ p + (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
         else 0) := by
    have hmaps_p : ∀ p ∈ PrefLeB T B, gapSum p ∈ Finset.Icc N B := by
      intro p hp
      have ⟨ha, hb, hleB⟩ := mem_PrefLeB_iff.mp hp
      have hge : 2 * T ≤ partialSum (extB p.2) (2 * T) := by
        have h1 : ∀ k ≤ 2 * T, k ≤ partialSum (extB p.2) k := by
          intro k hk; induction k with
          | zero => simp [partialSum]
          | succ m ihm =>
            unfold partialSum; rw [Finset.sum_range_succ]
            have hbm : 1 ≤ extB p.2 m := by unfold extB; simp only [show m < 2 * T by omega, ↓reduceDIte]; exact hb ⟨m, by omega⟩
            have := ihm (by omega); unfold partialSum at this; omega
        exact h1 (2 * T) le_rfl
      rw [Finset.mem_Icc]; unfold gapSum at hleB ⊢; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_p]
    refine Finset.sum_congr rfl fun s_pre hs_pre => ?_
    have hset_eq : (PrefLeB T B).filter (fun p => gapSum p = s_pre) = ValidGapPrefix T s_pre := by
      ext p; simp only [Finset.mem_filter, mem_PrefLeB_iff, mem_ValidGapPrefix_iff]
      have hsB := (Finset.mem_Icc.mp hs_pre).2
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
    rw [hset_eq]
    refine Finset.sum_congr rfl fun p hp => by
      have hgs := (mem_ValidGapPrefix_iff.mp hp).2.2
      rw [hgs]
  calc (1 / ((EKL_set L K).card : ℝ)) *
          ‖∑ s_pre ∈ Finset.Icc N B,
              ∑ Z ∈ ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre),
                eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖
      ≤ (1 / ((EKL_set L K).card : ℝ)) *
          ∑ s_pre ∈ Finset.Icc N B,
            ‖∑ Z ∈ ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre),
                eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ s_pre ∈ Finset.Icc N B,
          (1 / ((EKL_set L K).card : ℝ)) *
            ‖∑ Z ∈ ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)).filter (fun Z => S_pre_of Z N = s_pre),
                eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ s_pre ∈ Finset.Icc N B, 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) * _ :=
        Finset.sum_le_sum hslice_bound
    _ = 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) * _ := by rw [← Finset.mul_sum, hpart_PrefLeB]

/-! ### Geometric Prefix Sum, `finBallotSum` Collapse, Coset Haar Average & Master Theorem -/

private lemma geom_Icc_sum_le_one (B : ℕ) :
    ∑ x ∈ Finset.Icc 1 B, p_c * q_c ^ (x - 1) ≤ 1 := by
  have ⟨hp1, _, hq1, hq2, _, _⟩ := p_c_tight
  have hq0 : 0 ≤ q_c := by linarith
  have hq_lt1 : q_c < 1 := by linarith
  have hsum : ∑ x ∈ Finset.Icc 1 B, p_c * q_c ^ (x - 1) = ∑ k ∈ Finset.range B, p_c * q_c ^ k := by
    refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hx; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have := Finset.mem_Icc.mp hx₁; have := Finset.mem_Icc.mp hx₂; omega
    · intro k hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hsum, ← Finset.mul_sum]
  have hgeom : (1 - q_c) * ∑ k ∈ Finset.range B, q_c ^ k = 1 - q_c ^ B := by
    have h := geom_sum_mul q_c B
    linarith [show (∑ k ∈ Finset.range B, q_c ^ k) * (q_c - 1) = -((1 - q_c) * ∑ k ∈ Finset.range B, q_c ^ k) by ring]
  have hp_eq : p_c = 1 - q_c := by unfold q_c; ring
  rw [hp_eq, hgeom]
  have : 0 ≤ q_c ^ B := by positivity
  linarith

private lemma geom_weight_prod_eq {T : ℕ} {p : GapTuple T}
    (ha : 1 ≤ p.1) (hb : ∀ m : Fin (2 * T), 1 ≤ p.2 m) :
    p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) =
      (p_c * q_c ^ (p.1 - 1)) * ∏ m : Fin (2 * T), (p_c * q_c ^ (p.2 m - 1)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  have hsum_sub : (p.1 - 1) + ∑ m : Fin (2 * T), (p.2 m - 1) = gapSum p - (2 * T + 1) := by
    have hsum_b : ∑ m : Fin (2 * T), p.2 m = partialSum (extB p.2) (2 * T) := by
      unfold partialSum
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => by unfold extB; simp [m.isLt]
    have h1 : (∑ m : Fin (2 * T), (p.2 m - 1)) + 2 * T = ∑ m : Fin (2 * T), p.2 m := by
      calc (∑ m : Fin (2 * T), (p.2 m - 1)) + 2 * T
          = (∑ m : Fin (2 * T), (p.2 m - 1)) + ∑ _m : Fin (2 * T), (1 : ℕ) := by simp
        _ = ∑ m : Fin (2 * T), ((p.2 m - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ m : Fin (2 * T), p.2 m := Finset.sum_congr rfl fun m _ => Nat.sub_add_cancel (hb m)
    unfold gapSum; omega
  rw [show p_c ^ (2 * T + 1) = p_c * p_c ^ (2 * T) by rw [pow_succ]; ring,
    ← hsum_sub, pow_add]
  ring

private lemma sum_PrefLeB_geom_le_one (T B : ℕ) :
    ∑ p ∈ PrefLeB T B, p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) ≤ 1 := by
  have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
  have hp0 : 0 ≤ p_c := by linarith
  have hq0 : 0 ≤ q_c := by linarith
  set Box : Finset (GapTuple T) :=
    (Finset.Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin (2 * T) => Finset.Icc 1 B)
  have hsub : PrefLeB T B ⊆ Box := Finset.filter_subset _ _
  have hrew : ∀ p ∈ Box, p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) =
      (p_c * q_c ^ (p.1 - 1)) * ∏ m : Fin (2 * T), (p_c * q_c ^ (p.2 m - 1)) := by
    intro p hp
    have ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact geom_weight_prod_eq (Finset.mem_Icc.mp ha).1
      (fun m => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb m)).1)
  calc ∑ p ∈ PrefLeB T B, p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1))
      ≤ ∑ p ∈ Box, p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ p ∈ Box, (p_c * q_c ^ (p.1 - 1)) * ∏ m : Fin (2 * T), (p_c * q_c ^ (p.2 m - 1)) :=
        Finset.sum_congr rfl hrew
    _ = (∑ a ∈ Finset.Icc 1 B, p_c * q_c ^ (a - 1)) *
          (∑ b ∈ Fintype.piFinset (fun _ : Fin (2 * T) => Finset.Icc 1 B),
            ∏ m : Fin (2 * T), (p_c * q_c ^ (b m - 1))) := by
        dsimp [Box]; rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    _ = (∑ a ∈ Finset.Icc 1 B, p_c * q_c ^ (a - 1)) *
          ∏ _m : Fin (2 * T), (∑ x ∈ Finset.Icc 1 B, p_c * q_c ^ (x - 1)) := by
        congr 1
        exact (Finset.prod_univ_sum (t := fun _ : Fin (2 * T) => Finset.Icc 1 B)
          (f := fun _ x => p_c * q_c ^ (x - 1))).symm
    _ ≤ 1 * ∏ _m : Fin (2 * T), (1 : ℝ) := by
        refine mul_le_mul (geom_Icc_sum_le_one B) ?_
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
        exact finset_prod_le_prod_real _ _ _
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun _ _ => geom_Icc_sum_le_one B)
    _ = 1 := by simp

private lemma box_tail_eq_finBallotSum (B k : ℕ) :
    ∀ w : ℝ,
      ∑ b ∈ Fintype.piFinset (fun _ : Fin (2 * k) => Finset.Icc 1 B),
        (if ∀ j ≤ k, -thetaLog < w + (partialSum (extB b) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog then
          (∏ m : Fin (2 * k), p_c * q_c ^ (b m - 1)) *
            (1 / Real.sqrt 2) ^ ((Finset.univ : Finset (Fin k)).filter fun j =>
              b ⟨2 * j.val, by omega⟩ + b ⟨2 * j.val + 1, by omega⟩ = 3 ∧
              thetaLog - 1 ≤ w + (partialSum (extB b) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog).card
         else 0) =
      finBallotSum B k w := by
  induction k with
  | zero =>
    intro w
    let b0 : Fin (2 * 0) → ℕ := fun i => Fin.elim0 i
    have hpi : Fintype.piFinset (fun _ : Fin (2 * 0) => Finset.Icc 1 B) = {b0} := by
      ext b; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
    rw [hpi, Finset.sum_singleton]
    unfold finBallotSum
    have hcond : (∀ j ≤ 0, -thetaLog < w + (partialSum (extB b0) (2 * j) : ℝ) -
        ((2 * j : ℕ) : ℝ) * thetaLog) ↔ -thetaLog < w := by
      constructor
      · intro h; simpa [partialSum] using h 0 le_rfl
      · intro hw j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa [partialSum] using hw
    by_cases hw : -thetaLog < w
    · have h1 := hcond.mpr hw
      rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd hw h)]
      simp
    · have h1 : ¬ ∀ j ≤ 0, -thetaLog < w + (partialSum (extB b0) (2 * j) : ℝ) -
          ((2 * j : ℕ) : ℝ) * thetaLog := fun h => hw (hcond.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h hw)]
  | succ m ih =>
    intro w
    -- Split `Fin (2 * (m + 1)) → ℕ` into `((b₀, b₁), b_tail)`!
    let splitFn : (Fin (2 * (m + 1)) → ℕ) → (ℕ × ℕ) × (Fin (2 * m) → ℕ) :=
      fun b => ((b ⟨0, by omega⟩, b ⟨1, by omega⟩), fun i => b ⟨i.val + 2, by omega⟩)
    let joinFn : (ℕ × ℕ) × (Fin (2 * m) → ℕ) → (Fin (2 * (m + 1)) → ℕ) :=
      fun x i => if h0 : i.val = 0 then x.1.1 else if h1 : i.val = 1 then x.1.2 else x.2 ⟨i.val - 2, by omega⟩
    have hbij : ∑ b ∈ Fintype.piFinset (fun _ : Fin (2 * (m + 1)) => Finset.Icc 1 B),
          (if ∀ j ≤ m + 1, -thetaLog < w + (partialSum (extB b) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog then
            (∏ i : Fin (2 * (m + 1)), p_c * q_c ^ (b i - 1)) *
              (1 / Real.sqrt 2) ^ ((Finset.univ : Finset (Fin (m + 1))).filter fun j =>
                b ⟨2 * j.val, by omega⟩ + b ⟨2 * j.val + 1, by omega⟩ = 3 ∧
                thetaLog - 1 ≤ w + (partialSum (extB b) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog).card
           else 0) =
        ∑ x ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)) ×ˢ (Fintype.piFinset fun _ : Fin (2 * m) => Finset.Icc 1 B),
          (if ∀ j ≤ m + 1, -thetaLog < w + (partialSum (extB (joinFn x)) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog then
            (∏ i : Fin (2 * (m + 1)), p_c * q_c ^ (joinFn x i - 1)) *
              (1 / Real.sqrt 2) ^ ((Finset.univ : Finset (Fin (m + 1))).filter fun j =>
                joinFn x ⟨2 * j.val, by omega⟩ + joinFn x ⟨2 * j.val + 1, by omega⟩ = 3 ∧
                thetaLog - 1 ≤ w + (partialSum (extB (joinFn x)) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog).card
           else 0) := by
      refine Finset.sum_bij (fun b _ => splitFn b) ?_ ?_ ?_ ?_
      · intro b hb
        have hb' := Fintype.mem_piFinset.mp hb
        rw [Finset.mem_product, Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨⟨hb' _, hb' _⟩, fun i => hb' _⟩
      · intro b₁ _ b₂ _ heq
        have h0 := congrArg (fun x => x.1.1) heq
        have h1 := congrArg (fun x => x.1.2) heq
        have ht := congrArg Prod.snd heq
        funext i
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; exact h0
        · by_cases hi1 : i.val = 1
          · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; exact h1
          · have h2 := congrFun ht ⟨i.val - 2, by have := i.isLt; omega⟩
            dsimp [splitFn] at h2
            have : (⟨i.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = i := Fin.ext (by dsimp; omega)
            rwa [this] at h2
      · intro x hx
        rw [Finset.mem_product, Finset.mem_product, Fintype.mem_piFinset] at hx
        refine ⟨joinFn x, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · dsimp [joinFn]; split_ifs
          · exact hx.1.1
          · exact hx.1.2
          · exact hx.2 _
        · refine Prod.ext (Prod.ext ?_ ?_) ?_
          · dsimp only [splitFn, joinFn]; rfl
          · dsimp only [splitFn, joinFn]; rfl
          · funext i; dsimp only [splitFn, joinFn]
            simp only [show ¬ (i.val + 2 = 0) by omega, show ¬ (i.val + 2 = 1) by omega, ↓reduceDIte]
            congr 1
      · intro b _
        have hjoin : joinFn (splitFn b) = b := by
          funext i; dsimp [joinFn, splitFn]
          split_ifs with hi0 hi1
          · congr 1; exact Fin.ext hi0.symm
          · congr 1; exact Fin.ext hi1.symm
          · congr 1; apply Fin.ext; dsimp; omega
        rw [hjoin]
    rw [hbij, Finset.sum_product, Finset.sum_product]
    unfold finBallotSum
    split_ifs with hw
    · refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      set w' : ℝ := w + ((b₀ + b₁ : ℕ) : ℝ) - 2 * thetaLog
      rw [← ih w', Finset.mul_sum]
      refine Finset.sum_congr rfl fun bt _ => ?_
      set b := joinFn ((b₀, b₁), bt)
      have hps_shift : ∀ j ≤ m, partialSum (extB b) (2 * (j + 1)) = b₀ + b₁ + partialSum (extB bt) (2 * j) := by
        intro j hj
        unfold partialSum
        have hsplit : ∑ i ∈ Finset.range (2 * (j + 1)), extB b i =
            extB b 0 + extB b 1 + ∑ i ∈ Finset.range (2 * j), extB b (i + 2) := by
          have h1 := Finset.sum_range_add (extB b) 2 (2 * j)
          rw [show 2 + 2 * j = 2 * (j + 1) by omega] at h1
          rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
          congr 1; refine Finset.sum_congr rfl fun i _ => by congr 1; omega
        rw [hsplit]
        have hb0 : extB b 0 = b₀ := by
          unfold extB; simp only [show 0 < 2 * (m + 1) by omega, ↓reduceDIte]
          dsimp only [b, joinFn]; rfl
        have hb1 : extB b 1 = b₁ := by
          unfold extB; simp only [show 1 < 2 * (m + 1) by omega, ↓reduceDIte]
          dsimp only [b, joinFn]; rfl
        have hbt : ∀ i ∈ Finset.range (2 * j), extB b (i + 2) = extB bt i := by
          intro i hi; have hilt : i < 2 * m := by have := Finset.mem_range.mp hi; omega
          unfold extB; simp only [show i + 2 < 2 * (m + 1) by omega, hilt, ↓reduceDIte]
          dsimp only [b, joinFn]
          simp only [show ¬ (i + 2 = 0) by omega, show ¬ (i + 2 = 1) by omega, ↓reduceDIte]
          congr 1
        rw [hb0, hb1, Finset.sum_congr rfl hbt]
      have hcond_iff :
          (∀ j ≤ m + 1, -thetaLog < w + (partialSum (extB b) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog) ↔
          (∀ j ≤ m, -thetaLog < w' + (partialSum (extB bt) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog) := by
        constructor
        · intro h j hj
          have h1 := h (j + 1) (by omega)
          rw [hps_shift j hj] at h1
          dsimp [w']; push_cast at h1 ⊢; linarith
        · intro h j hj
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simpa [partialSum] using hw
          · have h1 := h (j - 1) (by omega)
            have hj_eq : j = (j - 1) + 1 := by omega
            rw [hj_eq, hps_shift (j - 1) (by omega)]
            dsimp [w'] at h1; push_cast at h1 ⊢; linarith
      have hprod_split : (∏ i : Fin (2 * (m + 1)), p_c * q_c ^ (b i - 1)) =
          (p_c * q_c ^ (b₀ - 1)) * (p_c * q_c ^ (b₁ - 1)) * ∏ i : Fin (2 * m), p_c * q_c ^ (bt i - 1) := by
        have h1 : ∏ i : Fin (2 * (m + 1)), p_c * q_c ^ (b i - 1) =
            ∏ i ∈ Finset.range (2 * (m + 1)), p_c * q_c ^ (extB b i - 1) := by
          rw [← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl fun i _ => by unfold extB; simp [i.isLt]
        have h2 : ∏ i : Fin (2 * m), p_c * q_c ^ (bt i - 1) =
            ∏ i ∈ Finset.range (2 * m), p_c * q_c ^ (extB bt i - 1) := by
          rw [← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl fun i _ => by unfold extB; simp [i.isLt]
        rw [h1, h2]
        have hadd := Finset.prod_range_add (fun i => p_c * q_c ^ (extB b i - 1)) 2 (2 * m)
        rw [show 2 + 2 * m = 2 * (m + 1) by omega] at hadd
        rw [hadd, Finset.prod_range_succ, Finset.prod_range_one]
        have hb0 : extB b 0 = b₀ := by
          unfold extB; simp only [show 0 < 2 * (m + 1) by omega, ↓reduceDIte]
          dsimp only [b, joinFn]; rfl
        have hb1 : extB b 1 = b₁ := by
          unfold extB; simp only [show 1 < 2 * (m + 1) by omega, ↓reduceDIte]
          dsimp only [b, joinFn]; rfl
        rw [hb0, hb1]
        congr 1; refine Finset.prod_congr rfl fun i hi => ?_
        have hilt : i < 2 * m := Finset.mem_range.mp hi
        have hbt : extB b (2 + i) = extB bt i := by
          unfold extB; simp only [show 2 + i < 2 * (m + 1) by omega, hilt, ↓reduceDIte]
          dsimp only [b, joinFn]
          simp only [show ¬ (2 + i = 0) by omega, show ¬ (2 + i = 1) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hbt]
      have hcard_split :
          ((Finset.univ : Finset (Fin (m + 1))).filter fun j =>
            b ⟨2 * j.val, by omega⟩ + b ⟨2 * j.val + 1, by omega⟩ = 3 ∧
            thetaLog - 1 ≤ w + (partialSum (extB b) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog).card =
          (if b₀ + b₁ = 3 ∧ thetaLog - 1 ≤ w then 1 else 0) +
          ((Finset.univ : Finset (Fin m)).filter fun j =>
            bt ⟨2 * j.val, by omega⟩ + bt ⟨2 * j.val + 1, by omega⟩ = 3 ∧
            thetaLog - 1 ≤ w' + (partialSum (extB bt) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog).card := by
        set Sfull := (Finset.univ : Finset (Fin (m + 1))).filter fun j =>
          b ⟨2 * j.val, by omega⟩ + b ⟨2 * j.val + 1, by omega⟩ = 3 ∧
          thetaLog - 1 ≤ w + (partialSum (extB b) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog
        set Stail := (Finset.univ : Finset (Fin m)).filter fun j =>
          bt ⟨2 * j.val, by omega⟩ + bt ⟨2 * j.val + 1, by omega⟩ = 3 ∧
          thetaLog - 1 ≤ w' + (partialSum (extB bt) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog
        have hsplitS : Sfull = (if b₀ + b₁ = 3 ∧ thetaLog - 1 ≤ w then {(0 : Fin (m + 1))} else ∅) ∪
            Stail.image Fin.succ := by
          ext j
          simp only [Sfull, Stail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          refine Fin.cases ?_ ?_ j
          · simp only [Fin.val_zero, mul_zero, partialSum, Finset.range_zero, Finset.sum_empty,
              Nat.cast_zero, add_zero, zero_mul, sub_zero]
            have h0eq : b ⟨0, by omega⟩ = b₀ := by dsimp only [b, joinFn]; rfl
            have h1eq : b ⟨1, by omega⟩ = b₁ := by dsimp only [b, joinFn]; rfl
            rw [h0eq, h1eq]
            split_ifs with h0
            · simp [h0]
            · simp [Fin.succ_ne_zero]
              intro h3
              have hnot : ¬ (thetaLog - 1 ≤ w) := fun h => h0 ⟨h3, h⟩
              linarith
          · intro k
            have hne0 : k.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero k
            have hnot_left : k.succ ∉ (if b₀ + b₁ = 3 ∧ thetaLog - 1 ≤ w then ({(0 : Fin (m + 1))} : Finset (Fin (m + 1))) else ∅) := by
              split_ifs <;> simp [hne0]
            simp only [hnot_left, false_or]
            have hiff_ex : (∃ a : Fin m, (bt ⟨2 * a.val, by omega⟩ + bt ⟨2 * a.val + 1, by omega⟩ = 3 ∧
                  thetaLog - 1 ≤ w' + (partialSum (extB bt) (2 * a.val) : ℝ) - ((2 * a.val : ℕ) : ℝ) * thetaLog) ∧
                  a.succ = k.succ) ↔
                (bt ⟨2 * k.val, by omega⟩ + bt ⟨2 * k.val + 1, by omega⟩ = 3 ∧
                  thetaLog - 1 ≤ w' + (partialSum (extB bt) (2 * k.val) : ℝ) - ((2 * k.val : ℕ) : ℝ) * thetaLog) := by
              constructor
              · rintro ⟨a, ha, heq⟩; have := Fin.succ_injective _ heq; subst this; exact ha
              · intro hk; exact ⟨k, hk, rfl⟩
            rw [hiff_ex]
            have hb_e0 : b ⟨2 * k.succ.val, by omega⟩ = bt ⟨2 * k.val, by omega⟩ := by
              dsimp only [b, joinFn]; simp only [Fin.val_succ, show ¬ (2 * (k.val + 1) = 0) by omega,
                show ¬ (2 * (k.val + 1) = 1) by omega, ↓reduceDIte]
              congr 1
            have hb_e1 : b ⟨2 * k.succ.val + 1, by omega⟩ = bt ⟨2 * k.val + 1, by omega⟩ := by
              dsimp only [b, joinFn]; simp only [Fin.val_succ, show ¬ (2 * (k.val + 1) + 1 = 0) by omega,
                show ¬ (2 * (k.val + 1) + 1 = 1) by omega, ↓reduceDIte]
              congr 1
            have hps_k := hps_shift k.val (le_of_lt k.isLt)
            rw [hb_e0, hb_e1, Fin.val_succ, hps_k]
            have hW_eq : w + ((b₀ + b₁ + partialSum (extB bt) (2 * k.val) : ℕ) : ℝ) - ((2 * (k.val + 1) : ℕ) : ℝ) * thetaLog =
                w' + (partialSum (extB bt) (2 * k.val) : ℝ) - ((2 * k.val : ℕ) : ℝ) * thetaLog := by
              dsimp [w']; push_cast; ring
            rw [hW_eq]
        have hdisj : Disjoint (if b₀ + b₁ = 3 ∧ thetaLog - 1 ≤ w then {(0 : Fin (m + 1))} else ∅) (Stail.image Fin.succ) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx2 with ⟨a, _, rfl⟩
          split_ifs at hx1
          · exact Fin.succ_ne_zero a (Finset.mem_singleton.mp hx1)
          · exact Finset.notMem_empty _ hx1
        rw [hsplitS, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Fin.succ_injective _)]
        split_ifs <;> simp
      by_cases h1 : ∀ j ≤ m + 1, -thetaLog < w + (partialSum (extB b) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog
      · have h2 := hcond_iff.mp h1
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h),
          hprod_split, hcard_split, pow_add]
        split_ifs <;> simp <;> ring
      · have h2 : ¬ ∀ j ≤ m, -thetaLog < w' + (partialSum (extB bt) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog :=
          fun h => h1 (hcond_iff.mpr h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · refine Finset.sum_eq_zero fun b₀ _ => Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun bt _ => ?_
      split_ifs with hcond
      · exfalso; apply hw; simpa [partialSum] using hcond 0 (Nat.zero_le _)
      · rfl

/-- Collapse of the AM-GM-weighted prefix sum over `PrefLeB T B` to `rhoEff ^ ((T - t₀ : ℤ) - 1)`! -/
private lemma pref_amgm_sum_le_rhoEff (T B u t₀ : ℕ) (ht0 : t₀ ≤ T) :
    ∑ p ∈ PrefLeB T B,
      (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
        p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) *
          (1 / Real.sqrt 2) ^ (activePairs T u t₀ p).card
       else 0) ≤
    rhoEff ^ (((T - t₀ : ℕ) : ℤ) - 1) := by
  have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
  have hp0 : 0 ≤ p_c := by linarith
  have hq0 : 0 ≤ q_c := by linarith
  set Box : Finset (GapTuple T) :=
    (Finset.Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin (2 * T) => Finset.Icc 1 B)
  have hsub : PrefLeB T B ⊆ Box := Finset.filter_subset _ _
  have hnn_term : ∀ p ∈ Box, 0 ≤
      (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
        p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) *
          (1 / Real.sqrt 2) ^ (activePairs T u t₀ p).card
       else 0) := fun p _ => by split_ifs <;> positivity
  have hle_box : ∑ p ∈ PrefLeB T B,
      (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
        p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) *
          (1 / Real.sqrt 2) ^ (activePairs T u t₀ p).card
       else 0) ≤ ∑ p ∈ Box,
      (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
        (p_c * q_c ^ (p.1 - 1)) * (∏ m : Fin (2 * T), p_c * q_c ^ (p.2 m - 1)) *
          (1 / Real.sqrt 2) ^ (activePairs T u t₀ p).card
       else 0) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn_term p hp) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun p hp => ?_
    have ⟨ha, hb⟩ := Finset.mem_product.mp hp
    rw [geom_weight_prod_eq (Finset.mem_Icc.mp ha).1
      (fun m => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb m)).1)]
  -- Split `b : Fin (2*T) → ℕ` into `b_head : Fin (2*t₀) → ℕ` and `b_tail : Fin (2*(T - t₀)) → ℕ`!
  set k := T - t₀
  let splitB : (Fin (2 * T) → ℕ) → (Fin (2 * t₀) → ℕ) × (Fin (2 * k) → ℕ) :=
    fun b => (fun i => b ⟨i.val, by have := i.isLt; omega⟩, fun j => b ⟨2 * t₀ + j.val, by have := j.isLt; omega⟩)
  let joinB : (Fin (2 * t₀) → ℕ) × (Fin (2 * k) → ℕ) → (Fin (2 * T) → ℕ) :=
    fun bhbt i => if h : i.val < 2 * t₀ then bhbt.1 ⟨i.val, h⟩ else bhbt.2 ⟨i.val - 2 * t₀, by have := i.isLt; omega⟩
  have hBox_split : ∑ p ∈ Box,
        (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
          (p_c * q_c ^ (p.1 - 1)) * (∏ m : Fin (2 * T), p_c * q_c ^ (p.2 m - 1)) *
            (1 / Real.sqrt 2) ^ (activePairs T u t₀ p).card
         else 0) ≤
      ∑ a ∈ Finset.Icc 1 B, (p_c * q_c ^ (a - 1)) *
        ∑ bh ∈ Fintype.piFinset (fun _ : Fin (2 * t₀) => Finset.Icc 1 B),
          (∏ m : Fin (2 * t₀), p_c * q_c ^ (bh m - 1)) *
          finBallotSum B k (W_walk u a (extB (joinB (bh, fun _ => 1))) t₀) := by
    dsimp [Box]; rw [Finset.sum_product]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    have hbij_b : ∑ b ∈ Fintype.piFinset (fun _ : Fin (2 * T) => Finset.Icc 1 B),
          (if ∀ j ≤ T, -thetaLog < W_walk u a (extB b) j then
            (p_c * q_c ^ (a - 1)) * (∏ m : Fin (2 * T), p_c * q_c ^ (b m - 1)) *
              (1 / Real.sqrt 2) ^ (activePairs T u t₀ (a, b)).card
           else 0) =
        ∑ bh ∈ Fintype.piFinset (fun _ : Fin (2 * t₀) => Finset.Icc 1 B),
          ∑ bt ∈ Fintype.piFinset (fun _ : Fin (2 * k) => Finset.Icc 1 B),
            (if ∀ j ≤ T, -thetaLog < W_walk u a (extB (joinB (bh, bt))) j then
              (p_c * q_c ^ (a - 1)) * (∏ m : Fin (2 * T), p_c * q_c ^ (joinB (bh, bt) m - 1)) *
                (1 / Real.sqrt 2) ^ (activePairs T u t₀ (a, joinB (bh, bt))).card
             else 0) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun b _ => splitB b) ?_ ?_ ?_ ?_
      · intro b hb
        have hb' := Fintype.mem_piFinset.mp hb
        rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
        exact ⟨fun i => hb' _, fun j => hb' _⟩
      · intro b₁ _ b₂ _ heq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        funext i
        by_cases hi : i.val < 2 * t₀
        · exact congrFun h1 ⟨i.val, hi⟩
        · have hj := congrFun h2 ⟨i.val - 2 * t₀, by have := i.isLt; omega⟩
          dsimp [splitB] at hj
          have hi_eq : (⟨2 * t₀ + (i.val - 2 * t₀), by omega⟩ : Fin (2 * T)) = i := Fin.ext (by dsimp; omega)
          rwa [hi_eq] at hj
      · intro x hx
        rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hx
        refine ⟨joinB x, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · dsimp [joinB]; split_ifs
          · exact hx.1 _
          · exact hx.2 _
        · refine Prod.ext (by funext i; dsimp [splitB, joinB]; simp [i.isLt]) ?_
          funext j; dsimp [splitB, joinB]
          simp only [show ¬ (2 * t₀ + j.val < 2 * t₀) by omega, ↓reduceDIte]
          have hfin : (⟨2 * t₀ + j.val - 2 * t₀, by have := j.isLt; omega⟩ : Fin (2 * k)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
      · intro b _
        have hj : joinB (splitB b) = b := by
          funext i; dsimp [joinB, splitB]; split_ifs with hi
          · rfl
          · congr 1; apply Fin.ext; dsimp; omega
        rw [hj]
    rw [hbij_b]
    refine Finset.sum_le_sum fun bh _ => ?_
    set w₀ : ℝ := W_walk u a (extB (joinB (bh, fun _ => 1))) t₀
    rw [← box_tail_eq_finBallotSum B k w₀, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun bt _ => ?_
    set b := joinB (bh, bt)
    -- `partialSum (extB b) (2 * t₀) = partialSum (extB (joinB (bh, fun _ => 1))) (2 * t₀)`
    have hps_head : partialSum (extB b) (2 * t₀) = partialSum (extB (joinB (bh, fun _ => 1))) (2 * t₀) := by
      unfold partialSum; refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < 2 * t₀ := Finset.mem_range.mp hi
      unfold extB; simp only [show i < 2 * T by omega, ↓reduceDIte]
      dsimp [b, joinB]; simp only [hilt, ↓reduceDIte]
    have hps_shift : ∀ j ≤ k, partialSum (extB b) (2 * (t₀ + j)) =
        partialSum (extB b) (2 * t₀) + partialSum (extB bt) (2 * j) := by
      intro j hj
      unfold partialSum
      have h1 := Finset.sum_range_add (extB b) (2 * t₀) (2 * j)
      rw [show 2 * t₀ + 2 * j = 2 * (t₀ + j) by omega] at h1
      rw [h1]; congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < 2 * k := by have := Finset.mem_range.mp hi; omega
      unfold extB; simp only [show 2 * t₀ + i < 2 * T by omega, hilt, ↓reduceDIte]
      dsimp [b, joinB]; simp only [show ¬ (2 * t₀ + i < 2 * t₀) by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; simp
    have hW_shift : ∀ j ≤ k, W_walk u a (extB b) (t₀ + j) =
        w₀ + (partialSum (extB bt) (2 * j) : ℝ) - ((2 * j : ℕ) : ℝ) * thetaLog := by
      intro j hj
      unfold W_walk; dsimp [w₀]; unfold W_walk
      rw [hps_shift j hj, hps_head]
      push_cast; ring
    have hprod_b : (∏ m : Fin (2 * T), p_c * q_c ^ (b m - 1)) =
        (∏ m : Fin (2 * t₀), p_c * q_c ^ (bh m - 1)) * (∏ m : Fin (2 * k), p_c * q_c ^ (bt m - 1)) := by
      have h1 : ∏ m : Fin (2 * T), p_c * q_c ^ (b m - 1) =
          ∏ m ∈ Finset.range (2 * T), p_c * q_c ^ (extB b m - 1) := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ => by unfold extB; simp [i.isLt]
      have h2 : ∏ m : Fin (2 * t₀), p_c * q_c ^ (bh m - 1) =
          ∏ m ∈ Finset.range (2 * t₀), p_c * q_c ^ (extB bh m - 1) := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ => by unfold extB; simp [i.isLt]
      have h3 : ∏ m : Fin (2 * k), p_c * q_c ^ (bt m - 1) =
          ∏ m ∈ Finset.range (2 * k), p_c * q_c ^ (extB bt m - 1) := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ => by unfold extB; simp [i.isLt]
      rw [h1, h2, h3, show 2 * T = 2 * t₀ + 2 * k by omega, Finset.prod_range_add]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hilt : i < 2 * t₀ := Finset.mem_range.mp hi
        unfold extB; simp only [show i < 2 * T by omega, hilt, ↓reduceDIte]
        dsimp [b, joinB]; simp only [hilt, ↓reduceDIte]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hilt : i < 2 * k := Finset.mem_range.mp hi
        unfold extB; simp only [show 2 * t₀ + i < 2 * T by omega, hilt, ↓reduceDIte]
        dsimp [b, joinB]; simp only [show ¬ (2 * t₀ + i < 2 * t₀) by omega, ↓reduceDIte]
        have hfin : (⟨2 * t₀ + i - 2 * t₀, by omega⟩ : Fin (2 * k)) = ⟨i, hilt⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
    have hcard_eq : (activePairs T u t₀ (a, b)).card =
        ((Finset.univ : Finset (Fin k)).filter fun j =>
          bt ⟨2 * j.val, by omega⟩ + bt ⟨2 * j.val + 1, by omega⟩ = 3 ∧
          thetaLog - 1 ≤ w₀ + (partialSum (extB bt) (2 * j.val) : ℝ) - ((2 * j.val : ℕ) : ℝ) * thetaLog).card := by
      unfold activePairs
      refine Finset.card_bij (fun j hj => ⟨j.val - t₀, by have := (Finset.mem_filter.mp hj).2.1; have := j.isLt; omega⟩)
        ?_ ?_ ?_
      · intro j hj
        have ⟨hjt0, hsum3, hsafe⟩ := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · have he0 : b ⟨2 * j.val, by omega⟩ = bt ⟨2 * (j.val - t₀), by omega⟩ := by
            dsimp [b, joinB]; simp only [show ¬ (2 * j.val < 2 * t₀) by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          have he1 : b ⟨2 * j.val + 1, by omega⟩ = bt ⟨2 * (j.val - t₀) + 1, by omega⟩ := by
            dsimp [b, joinB]; simp only [show ¬ (2 * j.val + 1 < 2 * t₀) by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          dsimp at hsum3 ⊢; rwa [he0, he1] at hsum3
        · have hW := hW_shift (j.val - t₀) (by have := j.isLt; omega)
          rw [show t₀ + (j.val - t₀) = j.val by omega] at hW
          dsimp at hsafe ⊢; rwa [← hW]
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2.1; have h2 := (Finset.mem_filter.mp hj₂).2.1
        have hval : j₁.val - t₀ = j₂.val - t₀ := Fin.mk.inj heq
        exact Fin.ext (by omega)
      · intro j hj
        have ⟨hsum3, hsafe⟩ := (Finset.mem_filter.mp hj).2
        refine ⟨⟨t₀ + j.val, by have := j.isLt; omega⟩, ?_, by apply Fin.ext; simp⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp; omega, ?_, ?_⟩
        · have he0 : b ⟨2 * (t₀ + j.val), by omega⟩ = bt ⟨2 * j.val, by omega⟩ := by
            dsimp [b, joinB]; simp only [show ¬ (2 * (t₀ + j.val) < 2 * t₀) by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          have he1 : b ⟨2 * (t₀ + j.val) + 1, by omega⟩ = bt ⟨2 * j.val + 1, by omega⟩ := by
            dsimp [b, joinB]; simp only [show ¬ (2 * (t₀ + j.val) + 1 < 2 * t₀) by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          dsimp; rwa [he0, he1]
        · dsimp; rw [hW_shift j.val (le_of_lt j.isLt)]; exact hsafe
    split_ifs with h1 h2
    · rw [hprod_b, hcard_eq]; ring_nf; exact le_rfl
    · exfalso; apply h2; intro j hj; rw [← hW_shift j hj]; exact h1 (t₀ + j) (by omega)
    · positivity
    · rw [mul_zero]
  -- Bound `finBallotSum B k w₀ ≤ ballotSurvAMGM k w₀ ≤ rhoEff ^ ((k : ℤ) - 1)` and collapse head sum `≤ 1`!
  have hrho_nn : 0 ≤ rhoEff ^ ((k : ℤ) - 1) := by
    have hpos : 0 < rhoEff := by linarith [rhoAMGM_lt_rhoEff.2.1]
    exact zpow_nonneg hpos.le _
  have hhead_le :
      ∑ a ∈ Finset.Icc 1 B, (p_c * q_c ^ (a - 1)) *
        ∑ bh ∈ Fintype.piFinset (fun _ : Fin (2 * t₀) => Finset.Icc 1 B),
          (∏ m : Fin (2 * t₀), p_c * q_c ^ (bh m - 1)) *
          finBallotSum B k (W_walk u a (extB (joinB (bh, fun _ => 1))) t₀) ≤
      rhoEff ^ ((k : ℤ) - 1) := by
    calc _ ≤ ∑ a ∈ Finset.Icc 1 B, (p_c * q_c ^ (a - 1)) *
            ∑ bh ∈ Fintype.piFinset (fun _ : Fin (2 * t₀) => Finset.Icc 1 B),
              (∏ m : Fin (2 * t₀), p_c * q_c ^ (bh m - 1)) * rhoEff ^ ((k : ℤ) - 1) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun bh _ => mul_le_mul_of_nonneg_left
              (le_trans (finBallotSum_le_ballotSurvAMGM B k _) (ballotSurvAMGM_le_rhoEff_zpow k _))
              (Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
      _ = ((∑ a ∈ Finset.Icc 1 B, p_c * q_c ^ (a - 1)) *
            ∏ _m : Fin (2 * t₀), (∑ x ∈ Finset.Icc 1 B, p_c * q_c ^ (x - 1))) *
            rhoEff ^ ((k : ℤ) - 1) := by
          have hpi : ∑ bh ∈ Fintype.piFinset (fun _ : Fin (2 * t₀) => Finset.Icc 1 B),
                ∏ m : Fin (2 * t₀), p_c * q_c ^ (bh m - 1) =
              ∏ _m : Fin (2 * t₀), (∑ x ∈ Finset.Icc 1 B, p_c * q_c ^ (x - 1)) :=
            (Finset.prod_univ_sum (t := fun _ : Fin (2 * t₀) => Finset.Icc 1 B)
              (f := fun _ x => p_c * q_c ^ (x - 1))).symm
          simp_rw [← Finset.sum_mul, hpi]
          rw [← mul_assoc]
      _ ≤ (1 * ∏ _m : Fin (2 * t₀), (1 : ℝ)) * rhoEff ^ ((k : ℤ) - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hrho_nn
          refine mul_le_mul (geom_Icc_sum_le_one B) ?_
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
          exact finset_prod_le_prod_real _ _ _
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (fun _ _ => geom_Icc_sum_le_one B)
      _ = rhoEff ^ ((k : ℤ) - 1) := by rw [Finset.prod_const_one, mul_one, one_mul]
  exact le_trans hle_box (le_trans hBox_split hhead_le)

/-- **Coset Haar Average of `cosProdF` via Bridge Lemma 3.2:**
For any fixed coset `oddCoset E R_c s`, averaging the `PrefLeB` `cosProdF` sum over `z ∈ oddCoset E R_c s`
gives `≤ rhoEff ^ ((T - t₀ : ℤ) - 1)`! -/
private lemma coset_haar_avg_cosProdF (E R_c s T B u t₀ R₀ v : ℕ) (c_odd : ℤ)
    (hRc1 : 1 ≤ R_c) (hRcE : R_c < E) (ht0 : t₀ ≤ T) (hBRE : B + R₀ ≤ E)
    (hc_odd : Odd c_odd) (hv_lo : R_c + 1 + v ≤ 2 * t₀ + 3 + R₀) :
    (1 / (2 ^ (E - R_c) : ℝ)) * ∑ z ∈ oddCoset E R_c s,
      ∑ p ∈ PrefLeB T B,
        (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
          p_c ^ (2 * T + 1) * q_c ^ (gapSum p - (2 * T + 1)) *
            cosProdF E T u t₀ R₀ v c_odd z p
         else 0) ≤
    rhoEff ^ (((T - t₀ : ℕ) : ℤ) - 1) := by
  have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
  have hp0 : 0 ≤ p_c := by linarith
  have hq0 : 0 ≤ q_c := by linarith
  rw [Finset.sum_comm, Finset.mul_sum]
  refine le_trans ?_ (pref_amgm_sum_le_rhoEff T B u t₀ ht0)
  refine Finset.sum_le_sum fun p hp => ?_
  have ⟨hap, hbp, hgsB⟩ := mem_PrefLeB_iff.mp hp
  split_ifs with hsurv
  · rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (2 ^ (E - R_c) : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set A := activePairs T u t₀ p
    by_cases hA0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
      have hcos1 : ∀ z ∈ oddCoset E R_c s, cosProdF E T u t₀ R₀ v c_odd z p = 1 := by
        intro z _; unfold cosProdF; change ∏ j ∈ A, _ = 1; rw [hAe, Finset.prod_empty]
      rw [Finset.sum_congr rfl hcos1, Finset.sum_const, oddCoset_card E R_c s (le_of_lt hRcE),
        nsmul_eq_mul, mul_one, hA0, pow_zero]
      have hne : (2 ^ (E - R_c) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hne]; exact le_rfl
    · have hm : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
      let emb : Fin A.card ↪o Fin T := A.orderEmbOfFin rfl
      let nFn : Fin A.card → ℕ := fun i =>
        p.1 + partialSum (extB p.2) (2 * (emb i).val) + 2 + R₀ - v
      let cFn : Fin A.card → ℤ := fun i => c_odd * (3 : ℤ) ^ (2 * (emb i).val + 1)
      have hn_lo : ∀ h0 : 0 < A.card, R_c + 1 ≤ nFn ⟨0, h0⟩ := by
        intro h0
        have hmem := Finset.orderEmbOfFin_mem A rfl ⟨0, h0⟩
        have hjt0 : t₀ ≤ (emb ⟨0, h0⟩).val := (Finset.mem_filter.mp hmem).2.1
        have hps_ge : 2 * (emb ⟨0, h0⟩).val ≤ partialSum (extB p.2) (2 * (emb ⟨0, h0⟩).val) := by
          have h1 : ∀ k ≤ 2 * T, k ≤ partialSum (extB p.2) k := by
            intro k hk; induction k with
            | zero => simp [partialSum]
            | succ d ihd =>
              unfold partialSum; rw [Finset.sum_range_succ]
              have hbd : 1 ≤ extB p.2 d := by
                unfold extB; simp only [show d < 2 * T by omega, ↓reduceDIte]; exact hbp ⟨d, by omega⟩
              have := ihd (by omega); unfold partialSum at this; omega
          exact h1 (2 * (emb ⟨0, h0⟩).val) (by omega)
        dsimp [nFn]; omega
      have hn_mono : StrictMono nFn := by
        intro i₁ i₂ h12
        have hemb_lt : (emb i₁).val < (emb i₂).val := emb.strictMono h12
        have hps_lt : partialSum (extB p.2) (2 * (emb i₁).val) < partialSum (extB p.2) (2 * (emb i₂).val) :=
          partialSum_extB_strictMono hbp (by omega) (by omega)
        have hge_v : v ≤ p.1 + partialSum (extB p.2) (2 * (emb i₁).val) + 2 + R₀ := by
          have hmem := Finset.orderEmbOfFin_mem A rfl i₁
          have hjt0 : t₀ ≤ (emb i₁).val := (Finset.mem_filter.mp hmem).2.1
          have h1 : ∀ k ≤ 2 * T, k ≤ partialSum (extB p.2) k := by
            intro k hk; induction k with
            | zero => simp [partialSum]
            | succ d ihd =>
              unfold partialSum; rw [Finset.sum_range_succ]
              have hbd : 1 ≤ extB p.2 d := by
                unfold extB; simp only [show d < 2 * T by omega, ↓reduceDIte]; exact hbp ⟨d, by omega⟩
              have := ihd (by omega); unfold partialSum at this; omega
          have := h1 (2 * (emb i₁).val) (by omega); omega
        dsimp [nFn]; omega
      have hn_hi : ∀ i : Fin A.card, nFn i ≤ E := by
        intro i
        have hmem := Finset.orderEmbOfFin_mem A rfl i
        have h3 : p.2 ⟨2 * (emb i).val, by omega⟩ + p.2 ⟨2 * (emb i).val + 1, by omega⟩ = 3 :=
          (Finset.mem_filter.mp hmem).2.2.1
        have hstep2 : partialSum (extB p.2) (2 * (emb i).val + 2) =
            partialSum (extB p.2) (2 * (emb i).val) +
              (p.2 ⟨2 * (emb i).val, by omega⟩ + p.2 ⟨2 * (emb i).val + 1, by omega⟩) := by
          unfold partialSum
          rw [show 2 * (emb i).val + 2 = (2 * (emb i).val + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
          unfold extB; simp [show 2 * (emb i).val < 2 * T by omega, show 2 * (emb i).val + 1 < 2 * T by omega]; ring
        have hle := partialSum_extB_mono (b := p.2) (show 2 * (emb i).val + 2 ≤ 2 * T by omega)
        unfold gapSum at hgsB; dsimp [nFn]; omega
      have hc_odd_fn : ∀ i : Fin A.card, Odd (cFn i) := by
        intro i; dsimp [cFn]
        exact hc_odd.mul (Odd.pow (by decide : Odd (3 : ℤ)))
      have hbridge := (theorem_zero_collision_odd_haar_amgm_product.1
        E R_c s A.card hRc1 hRcE hm nFn hn_lo hn_mono hn_hi cFn hc_odd_fn)
      have hprod_eq : ∀ z ∈ oddCoset E R_c s,
          cosProdF E T u t₀ R₀ v c_odd z p =
          ∏ i : Fin A.card, |Real.cos (Real.pi * (cFn i : ℝ) * (z.val : ℝ) / (2 ^ nFn i : ℝ))| := by
        intro z _; unfold cosProdF; change ∏ j ∈ A, _ = _
        symm
        refine Finset.prod_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.orderEmbOfFin_mem A rfl i
        · intro i₁ _ i₂ _ heq; exact emb.injective heq
        · intro j hj
          have hmem : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hj
          rcases hmem with ⟨i, hi⟩; exact ⟨i, Finset.mem_univ _, hi⟩
        · intro i _; rfl
      rw [Finset.sum_congr rfl hprod_eq]
      exact le_trans hbridge.1 (le_of_eq hbridge.2)
  · simp

private lemma odd_div_two_pow_factorization (x : ℤ) (hx : x ≠ 0) :
    Odd (x / (2 ^ ((Int.natAbs x).factorization 2) : ℤ)) := by
  set v : ℕ := (Int.natAbs x).factorization 2
  have hdvd : (2 ^ v : ℤ) ∣ x := by
    have h1 : ((2 ^ v : ℕ) : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.ordProj_dvd (Int.natAbs x) 2)
    simpa [Nat.cast_pow] using h1
  set q : ℤ := x / (2 ^ v : ℤ)
  have hxq : x = (2 ^ v : ℤ) * q := (Int.mul_ediv_cancel' hdvd).symm
  rcases Int.even_or_odd q with ⟨k, hk⟩ | hodd
  · exfalso
    have hq2 : q = 2 * k := by omega
    have h2v1 : (2 ^ (v + 1) : ℤ) ∣ x := by
      refine ⟨k, ?_⟩
      rw [hxq, hq2, pow_succ]; ring
    have hnat : 2 ^ (v + 1) ∣ Int.natAbs x := by
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr h2v1
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (Int.natAbs_ne_zero.mpr hx)).mp hnat
    omega
  · exact hodd

private lemma oddResidues_card (R : ℕ) (hR : 1 ≤ R) :
    (Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1)).card = 2 ^ (R - 1) := by
  have heq : Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1) = oddCoset R 1 1 := by
    unfold oddCoset; simp
  rw [heq, oddCoset_card R 1 1 hR]

private lemma E_pow4_lt_two_pow (E : ℕ) (hE : 1200 ≤ E) : E ^ 4 < 2 ^ (E - 2) := by
  have h1 : ∀ k : ℕ, 44 ≤ k → (k + 2) ^ 4 < 2 ^ k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (m + 1 + 2) ^ 4 ≤ 2 * (m + 2) ^ 4 := by
        have : (m + 1 + 2) ^ 4 = (m + 2) ^ 4 + 4 * (m + 2) ^ 3 + 6 * (m + 2) ^ 2 + 4 * (m + 2) + 1 := by ring
        have hm1 : 4 * (m + 2) ^ 3 + 6 * (m + 2) ^ 2 + 4 * (m + 2) + 1 ≤ (m + 2) ^ 4 := by
          have h12 : 12 ≤ m + 2 := by omega
          have hsq : (m + 2) ^ 2 ≤ (m + 2) ^ 3 := by nlinarith
          have hcu : 10 * (m + 2) ^ 3 ≤ (m + 2) ^ 4 := by nlinarith
          nlinarith
        omega
      have h2pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      omega
  have hres := h1 (E - 2) (by omega)
  rwa [show E - 2 + 2 = E by omega] at hres

private lemma E1L_recip_err_le (H R E L u : ℕ) (ℓ : ℤ)
    (hE1200 : 1200 ≤ E) (h37R : 37 * R < E)
    (hH_pow_lo_E : 2 ^ (E - 2) ≤ H) (hH_pow_hi_E : H < 2 ^ (E - 1))
    (hHL : H ≤ L)
    (hTsm_le : ((⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℕ) : ℝ) ≤ 2 * (H : ℝ) ^ ((2 : ℝ) / 37))
    (hℓ : |(ℓ : ℝ)| ≤ (2 : ℝ) ^ R * (((⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℕ) : ℝ) + 1)) :
    let T := 63 * E / 250
    let N := 2 * T + 1
    140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) * ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K_star L + u - N) : ℝ)) ≤
      (H : ℝ) ^ (-(1 : ℝ) / 37) := by
  intro T N
  set η : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 37)
  set T_sm : ℕ := ⌈η⁻¹ ^ 2⌉₊
  have hE_pow : E ^ 4 < 2 ^ (E - 2) := E_pow4_lt_two_pow E hE1200
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have : 0 < H := lt_of_lt_of_le (by positivity) hH_pow_lo_E
    exact_mod_cast this
  have hK_ge_2E : 2 * E ≤ K_star L + u - N := by
    have hth_pos : 0 < θ_c := by linarith [p_c_tight.2.2.2.2.1]
    have hK_lo : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have h100E : 100 * E < L := by
      have : 100 * E ≤ E ^ 4 := by
        have h100 : 100 ≤ E ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hE1200 3)
        calc 100 * E ≤ E ^ 3 * E := Nat.mul_le_mul_right E h100
          _ = E ^ 4 := by ring
      omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL_div : (94 / 149 : ℝ) * (L : ℝ) < (L : ℝ) / θ_c := by
      rw [lt_div_iff₀ hth_pos]; nlinarith [p_c_tight.2.2.2.2.2, hLpos]
    have hK_r : (10 : ℝ) * (E : ℝ) < (K_star L : ℝ) := by
      have : (100 : ℝ) * (E : ℝ) < (L : ℝ) := by exact_mod_cast h100E
      linarith
    have hK_nat : 10 * E < K_star L := by exact_mod_cast hK_r
    omega
  have h3pow_ge : (2 : ℝ) ^ (3 * E) ≤ (3 : ℝ) ^ (K_star L + u - N) := by
    have h1 : (2 : ℝ) ^ (3 * E) = (8 : ℝ) ^ E := by rw [pow_mul]; norm_num
    have h2 : (8 : ℝ) ^ E ≤ (9 : ℝ) ^ E := pow_le_pow_left₀ (by norm_num) (by norm_num) E
    have h3 : (9 : ℝ) ^ E = (3 : ℝ) ^ (2 * E) := by rw [pow_mul]; norm_num
    have h4 : (3 : ℝ) ^ (2 * E) ≤ (3 : ℝ) ^ (K_star L + u - N) := pow_le_pow_right₀ (by norm_num) hK_ge_2E
    linarith
  have hℓ_le2E : |(ℓ : ℝ)| ≤ (2 : ℝ) ^ E := by
    have h2R_le : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ (E / 37) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hH237_le : (H : ℝ) ^ ((2 : ℝ) / 37) ≤ (2 : ℝ) ^ (E / 10) := by
      have h1 : (H : ℝ) ≤ (2 : ℝ) ^ E := by
        have : H < 2 ^ E := lt_of_lt_of_le hH_pow_hi_E (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast le_of_lt this
      calc (H : ℝ) ^ ((2 : ℝ) / 37) ≤ ((2 : ℝ) ^ E) ^ ((2 : ℝ) / 37) := Real.rpow_le_rpow hHpos.le h1 (by norm_num)
        _ = (2 : ℝ) ^ ((E : ℝ) * ((2 : ℝ) / 37)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ ((E / 10 : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : 2 * E ≤ 37 * (E / 10) := by omega
            have hcast : (2 : ℝ) * (E : ℝ) ≤ 37 * ((E / 10 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
        _ = (2 : ℝ) ^ (E / 10) := Real.rpow_natCast 2 _
    have hT1_le : (T_sm : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ (E / 10) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (E / 10) := by exact_mod_cast Nat.one_le_pow (E / 10) 2 (by norm_num)
      linarith
    calc |(ℓ : ℝ)| ≤ (2 : ℝ) ^ (E / 37) * (3 * (2 : ℝ) ^ (E / 10)) :=
          le_trans hℓ (mul_le_mul h2R_le hT1_le (by positivity) (by positivity))
      _ ≤ (2 : ℝ) ^ (E / 37) * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (E / 10)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (E / 10) := by positivity
          linarith [show (3 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
      _ = (2 : ℝ) ^ (E / 37 + 2 + E / 10) := by rw [← pow_add, ← pow_add]; ring
      _ ≤ (2 : ℝ) ^ E := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpoly_le : 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) * ((T : ℝ) * Real.pi) ≤ (2 : ℝ) ^ E := by
    have hE1200_r : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE1200
    have hT_le : (T : ℝ) ≤ (E : ℝ) := by exact_mod_cast (show T ≤ E by omega)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h1 : 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) * ((T : ℝ) * Real.pi) ≤ (E : ℝ) ^ 4 := by
      have hEsq : (100 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith
      have h4 : 100 * (E : ℝ) ^ 2 ≤ (E : ℝ) ^ 4 := by
        calc 100 * (E : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 * (E : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hEsq (sq_nonneg _)
          _ = (E : ℝ) ^ 4 := by ring
      have hfac1 : 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) ≤ 25 * (E : ℝ) := by linarith
      have hfac2 : (T : ℝ) * Real.pi ≤ 4 * (E : ℝ) := by
        calc (T : ℝ) * Real.pi ≤ (E : ℝ) * 4 := mul_le_mul hT_le hpi4.le Real.pi_pos.le (by linarith)
          _ = 4 * (E : ℝ) := by ring
      calc _ ≤ (25 * (E : ℝ)) * (4 * (E : ℝ)) :=
            mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
        _ = 100 * (E : ℝ) ^ 2 := by ring
        _ ≤ (E : ℝ) ^ 4 := h4
    have hE4_2E : E ^ 4 ≤ 2 ^ E := le_trans (le_of_lt hE_pow) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact le_trans h1 (by exact_mod_cast hE4_2E)
  have h2negE_le_η : ((2 : ℝ) ^ E)⁻¹ ≤ η := by
    have h1 : (H : ℝ) ^ ((1 : ℝ) / 37) ≤ (2 : ℝ) ^ E := by
      have hHE : (H : ℝ) ≤ (2 : ℝ) ^ E := by
        have : H < 2 ^ E := lt_of_lt_of_le hH_pow_hi_E (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast le_of_lt this
      have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow (E - 2) 2 (by norm_num)) hH_pow_lo_E
      calc (H : ℝ) ^ ((1 : ℝ) / 37) ≤ (H : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH1) (by norm_num)
        _ = (H : ℝ) := Real.rpow_one _
        _ ≤ (2 : ℝ) ^ E := hHE
    dsimp [η]; rw [show -(1 : ℝ) / 37 = -((1 : ℝ) / 37) by ring, Real.rpow_neg hHpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hHpos _) h1
  calc 140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) * ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K_star L + u - N) : ℝ))
      = (140 * (1 + (17 / 100 : ℝ) * (E : ℝ)) * ((T : ℝ) * Real.pi)) * |(ℓ : ℝ)| / (3 ^ (K_star L + u - N) : ℝ) := by ring
    _ ≤ ((2 : ℝ) ^ E * (2 : ℝ) ^ E) / (2 : ℝ) ^ (3 * E) := by
        refine div_le_div₀ (by positivity) (mul_le_mul hpoly_le hℓ_le2E (abs_nonneg _) (by positivity))
          (by positivity) h3pow_ge
    _ = ((2 : ℝ) ^ E)⁻¹ := by
        rw [show 3 * E = E + E + E by omega, pow_add, pow_add]
        have hne : (2 : ℝ) ^ E ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ η := h2negE_le_η

private noncomputable def aPrimeOf_E1L (R a s : ℕ) : ℕ :=
  ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val

private noncomputable def cOddMain_E1L (R a s : ℕ) (t : ℤ) : ℤ :=
  ((aPrimeOf_E1L R a s : ℤ) + (2 ^ R : ℤ) * t) / (2 ^ (a.factorization 2) : ℤ)

private noncomputable def F_main_E1L (E R a u : ℕ) (t : ℤ) (z : ZMod (2 ^ E)) : ℝ :=
  let T := 63 * E / 250
  let N := 2 * T + 1
  let B := 238 * E / 250
  let v_a := a.factorization 2
  ∑ p ∈ PrefLeB T B,
    (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
      p_c ^ N * q_c ^ (gapSum p - N) *
        cosProdF E T u (v_a / 2) R v_a (cOddMain_E1L R a (z.val % 2 ^ R) t) z p
     else 0)

private noncomputable def F_edge_E1L (E u : ℕ) (t : ℤ) (z : ZMod (2 ^ E)) : ℝ :=
  let T := 63 * E / 250
  let N := 2 * T + 1
  let B := 238 * E / 250
  let v_e := (Int.natAbs t).factorization 2
  ∑ p ∈ PrefLeB T B,
    (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
      p_c ^ N * q_c ^ (gapSum p - N) *
        cosProdF E T u (v_e / 2) 0 v_e (t / (2 ^ v_e : ℤ)) z p
     else 0)

private noncomputable def χhat_E1L (η : ℝ) (t : ℤ) : ℝ :=
  Real.sin (2 * Real.pi * (t : ℝ) * η) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)

private lemma F_main_E1L_nonneg (E R a u : ℕ) (t : ℤ) (z : ZMod (2 ^ E)) :
    0 ≤ F_main_E1L E R a u t z :=
  Finset.sum_nonneg fun p _ => by
    split_ifs
    · have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
      have hp0 : 0 ≤ p_c := by linarith
      have hq0 : 0 ≤ q_c := by linarith
      have hcos_nn : 0 ≤ cosProdF E (63 * E / 250) u (a.factorization 2 / 2) R (a.factorization 2)
          (cOddMain_E1L R a (z.val % 2 ^ R) t) z p := Finset.prod_nonneg fun _ _ => abs_nonneg _
      positivity
    · exact le_rfl

private lemma F_edge_E1L_nonneg (E u : ℕ) (t : ℤ) (z : ZMod (2 ^ E)) :
    0 ≤ F_edge_E1L E u t z :=
  Finset.sum_nonneg fun p _ => by
    split_ifs
    · have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
      have hp0 : 0 ≤ p_c := by linarith
      have hq0 : 0 ≤ q_c := by linarith
      have hcos_nn : 0 ≤ cosProdF E (63 * E / 250) u ((Int.natAbs t).factorization 2 / 2) 0
          ((Int.natAbs t).factorization 2) (t / (2 ^ ((Int.natAbs t).factorization 2) : ℤ)) z p :=
        Finset.prod_nonneg fun _ _ => abs_nonneg _
      positivity
    · exact le_rfl

private lemma E1L_slice_bound
    (H R E L a u : ℕ) (hHlo : 8 ≤ H) (hR : 1 ≤ R) (hE1200 : 1200 ≤ E) (h37R : 37 * R < E)
    (hH_pow_lo_E : 2 ^ (E - 2) ≤ H) (hH_pow_hi_E : H < 2 ^ (E - 1))
    (hHL : H ≤ L) (hL100 : 100 ≤ L) (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R)
    (hu_le : u ≤ E / 2) (hKL : K_star L + u < L)
    (hη_le4 : (H : ℝ) ^ (-(1 : ℝ) / 37) ≤ 1 / 4)
    (hTsm_le : ((⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℕ) : ℝ) ≤ 2 * (H : ℝ) ^ ((2 : ℝ) / 37))
    (hramp_sum_le : ∑ t ∈ Finset.Icc (-(⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℤ))
      (⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℤ),
        rampMaj ((H : ℝ) ^ (-(1 : ℝ) / 37)) t ≤ (16 / 100 : ℝ) * Real.log (H : ℝ))
    (hNB_exp_le_η : Real.exp (-((2 * (63 * E / 250) + 1 : ℕ) : ℝ) * (38 / 1000 : ℝ)) ≤
      (H : ℝ) ^ (-(1 : ℝ) / 37)) :
    let K := K_star L + u
    let η : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 37)
    let T_sm : ℕ := ⌈η⁻¹ ^ 2⌉₊
    let B : ℕ := 238 * E / 250
    let C_RN_main : ℝ := 140 * (1 + (17 / 100 : ℝ) * (E : ℝ))
    let C_tail : ℝ := 270 * (1 + (B : ℝ)) * η + (H : ℝ)⁻¹
    let S_idx : Finset ℤ := Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)
    ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      (10 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
      (C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ K)) +
       4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ K))) := by
  intro K η T_sm B C_RN_main C_tail S_idx
  set T : ℕ := 63 * E / 250
  set N : ℕ := 2 * T + 1
  set v_a : ℕ := a.factorization 2
  have hRE : R < E := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hHpos _
  have hTsm_le' : (T_sm : ℝ) ≤ 2 * (H : ℝ) ^ ((2 : ℝ) / 37) := hTsm_le
  have hva_lt : v_a < R := by
    have hdvd : 2 ^ v_a ∣ a := Nat.ordProj_dvd a 2
    have hle : 2 ^ v_a ≤ a := Nat.le_of_dvd (by omega) hdvd
    have hlt : 2 ^ v_a < 2 ^ R := lt_of_le_of_lt hle ha2
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  have hK_ne : (EKL_set L K).Nonempty := by
    have hth_pos : 0 < θ_c := by linarith [p_c_tight.2.2.2.2.1]
    have hK_lo : (L : ℝ) / θ_c < (K_star L : ℝ) := by
      have hle : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
      have hne : (L : ℝ) / θ_c ≠ (K_star L : ℝ) := by
        intro heq
        have h1 : (L : ℝ) * Real.log 2 = (K_star L : ℝ) * Real.log 3 := by
          unfold θ_c at heq
          have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          rw [div_div_eq_mul_div, div_eq_iff h3] at heq; exact heq
        have hpow : (2 : ℝ) ^ L = (3 : ℝ) ^ (K_star L) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L),
            ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (K_star L)),
            Real.log_pow, Real.log_pow, h1]
        have hnat : 2 ^ L = 3 ^ (K_star L) := by exact_mod_cast hpow
        have h2dvd : 2 ∣ 3 ^ (K_star L) := by rw [← hnat]; exact dvd_pow_self 2 (by omega)
        have h2dvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
        omega
      exact lt_of_le_of_ne hle hne
    have hd0 : 0 < (K : ℝ) * θ_c - (L : ℝ) := by
      have hK_ge : (K_star L : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_add_right _ _
      have h1 : (L : ℝ) < (K_star L : ℝ) * θ_c := (div_lt_iff₀ hth_pos).mp hK_lo
      nlinarith
    have hlo := (theorem_skip_free_cycle_lemma_EKL_lower L K (by omega) hKL hd0).2
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hpos : 0 < EKL_prob L K := lt_of_lt_of_le (by positivity) hlo
    rw [EKL_prob_eq_card_mul] at hpos
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem] at hpos; simp at hpos
  have hy0_lt : ∀ Z ∈ EKL_set L K, y0Terras Z < 3 ^ K := by
    intro Z hZ
    have hcnt : countTrue Z = K := by unfold EKL_set at hZ; exact (Finset.mem_filter.mp hZ).2.1
    simpa [hcnt] using y0Terras_lt Z
  have hbridge1 := theorem_bezout_smoothing_explicit_l1 (EKL_set L K) hK_ne y0Terras K R a
    hR ha1 ha2 hy0_lt η hη_pos hη_le4
  set a' := bezoutAPrime K R a
  set ξ_R := bezoutXi K R
  set z₀ : ZMod (2 ^ E) := -(((3 : ZMod (2 ^ E))⁻¹) ^ K)
  have hz0_mod : z₀.val % 2 ^ R = bezoutS K R := by
    have hdvd : 2 ^ R ∣ 2 ^ E := Nat.pow_dvd_pow 2 (le_of_lt hRE)
    have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
    have hne2E : NeZero (2 ^ E) := ⟨by positivity⟩
    have h3unitE : IsUnit (3 : ZMod (2 ^ E)) := by
      simpa using (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr (Nat.Coprime.pow_right E (by decide))
    have h3unitR : IsUnit (3 : ZMod (2 ^ R)) := by
      simpa using (ZMod.isUnit_iff_coprime 3 (2 ^ R)).mpr (Nat.Coprime.pow_right R (by decide))
    have h3K_z0 : (3 : ZMod (2 ^ E)) ^ K * z₀ = -1 := by
      dsimp [z₀]; rw [mul_neg, ← mul_pow, ZMod.mul_inv_of_unit 3 h3unitE, one_pow]
    have hmap := congrArg (ZMod.castHom hdvd (ZMod (2 ^ R))) h3K_z0
    simp only [map_mul, map_pow, map_ofNat, map_neg, map_one] at hmap
    have hcast_z0 : (z₀.val : ZMod (2 ^ R)) = ZMod.castHom hdvd (ZMod (2 ^ R)) z₀ := by
      have h1 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ R))) (ZMod.natCast_zmod_val z₀)
      simpa only [map_natCast] using h1
    rw [← hcast_z0] at hmap
    have hz_eq : ((z₀.val % 2 ^ R : ℕ) : ZMod (2 ^ R)) = -(((3 : ZMod (2 ^ R)) ^ K)⁻¹) := by
      rw [ZMod.natCast_mod]
      have hinvR : ((3 : ZMod (2 ^ R)) ^ K) * (((3 : ZMod (2 ^ R)) ^ K)⁻¹) = 1 :=
        ZMod.mul_inv_of_unit _ (h3unitR.pow K)
      calc (z₀.val : ZMod (2 ^ R))
          = (((3 : ZMod (2 ^ R)) ^ K) * (((3 : ZMod (2 ^ R)) ^ K)⁻¹)) * (z₀.val : ZMod (2 ^ R)) := by
            rw [hinvR, one_mul]
        _ = (((3 : ZMod (2 ^ R)) ^ K)⁻¹) * ((3 : ZMod (2 ^ R)) ^ K * (z₀.val : ZMod (2 ^ R))) := by ring
        _ = (((3 : ZMod (2 ^ R)) ^ K)⁻¹) * (-1) := by rw [hmap]
        _ = -(((3 : ZMod (2 ^ R)) ^ K)⁻¹) := by ring
    have hval := congrArg ZMod.val hz_eq
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity))] at hval
    exact hval
  have hPhi_split : ∀ ξ : ℤ,
      ‖(1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      C_tail +
      ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ (EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B),
          eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ := by
    intro ξ
    have hpart : EKL_set L K =
        (EKL_set L K).filter (fun Z => B < S_pre_of Z N) ∪
        (EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B) := by
      ext Z; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hZ; rcases lt_or_ge B (S_pre_of Z N) with h | h <;> [left; right] <;> exact ⟨hZ, h⟩
      · rintro (⟨hZ, _⟩ | ⟨hZ, _⟩) <;> exact hZ
    have hdisj : Disjoint ((EKL_set L K).filter (fun Z => B < S_pre_of Z N))
        ((EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B)) := by
      rw [Finset.disjoint_left]; intro Z h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hsum_split : ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) =
        (∑ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N), eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))) +
        ∑ Z ∈ (EKL_set L K).filter (fun Z => S_pre_of Z N ≤ B), eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) := by
      conv_lhs => rw [hpart]
      exact Finset.sum_union hdisj
    rw [hsum_split, mul_add]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have htail_norm : (1 / ((EKL_set L K).card : ℝ)) *
          ‖∑ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N),
            eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
        (((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).card : ℝ) / ((EKL_set L K).card : ℝ) := by
      rw [one_div, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      calc _ ≤ ∑ Z ∈ (EKL_set L K).filter (fun Z => B < S_pre_of Z N), ‖eTorus _‖ := norm_sum_le _ _
        _ = (((EKL_set L K).filter (fun Z => B < S_pre_of Z N)).card : ℝ) := by simp [eTorus_norm]
    have htail := EKL_tail_prob_bound L H E u hE1200 hH_pow_lo_E hHL (by omega)
    have hstep : 270 * (1 + (B : ℝ)) * Real.exp (-(N : ℝ) * (38 / 1000 : ℝ)) + (H : ℝ)⁻¹ ≤ C_tail := by
      have hNB' : Real.exp (-(N : ℝ) * (38 / 1000 : ℝ)) ≤ η := hNB_exp_le_η
      dsimp [C_tail]; linarith [mul_le_mul_of_nonneg_left hNB' (by positivity : (0 : ℝ) ≤ 270 * (1 + (B : ℝ)))]
    exact le_trans htail_norm (le_trans htail hstep)
  have hmain_t : ∀ t ∈ S_idx,
      ‖(1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K,
        eTorus (((((a' * ξ_R : ℕ) : ℤ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      (C_tail + η) + C_RN_main * F_main_E1L E R a u t z₀ := by
    intro t ht
    have ht_le : |t| ≤ (T_sm : ℤ) := by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      rw [abs_le]; exact ⟨h1, h2⟩
    set ℓ : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
    have hbez := bezout_ring_props K R a hR ha1 ha2
    have hℓ_ne0 : ℓ ≠ 0 := by
      intro h0; exact (hbez.2.2.2.2.2 t).1 (by rw [show (bezoutAPrime K R a : ℤ) + 2 ^ R * t = 0 from h0]; exact dvd_zero _)
    have hcong : ((2 ^ R : ℤ) * ((((a' * ξ_R : ℕ) : ℤ) + t)) : ZMod (3 ^ K)) = (ℓ : ZMod (3 ^ K)) := by
      have hxi := hbez.2.2.2.1
      have hcast : ((2 ^ R * bezoutXi K R : ℕ) : ZMod (3 ^ K)) = 1 := by
        rw [hxi, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_one]
      dsimp [ℓ, a', ξ_R]
      push_cast at hcast ⊢
      calc (2 : ZMod (3 ^ K)) ^ R * ((bezoutAPrime K R a : ZMod (3 ^ K)) * (bezoutXi K R : ZMod (3 ^ K)) + (t : ZMod (3 ^ K)))
          = (bezoutAPrime K R a : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ R * (bezoutXi K R : ZMod (3 ^ K))) +
              (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by ring
        _ = (bezoutAPrime K R a : ZMod (3 ^ K)) + (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by rw [hcast, mul_one]
    have hv_eq : (Int.natAbs ℓ).factorization 2 = v_a := by
      have ha'_v : a'.factorization 2 = v_a := by
        have hs_odd : Odd (bezoutS K R) := hbez.1
        have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
        have hunit_s : IsUnit (bezoutS K R : ZMod (2 ^ R)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact Nat.Coprime.pow_right R (Nat.coprime_two_right.mpr hs_odd)
        have hmul_zmod : (a' : ZMod (2 ^ R)) * (bezoutS K R : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) := by
          dsimp [a', bezoutAPrime]; rw [ZMod.natCast_zmod_val, mul_assoc,
            ZMod.inv_mul_of_unit _ hunit_s, mul_one]
        have hdvd_iff : ∀ k ≤ R, 2 ^ k ∣ a' ↔ 2 ^ k ∣ a := by
          intro k hk
          have h2k_dvd : 2 ^ k ∣ 2 ^ R := Nat.pow_dvd_pow 2 hk
          have hdiff : 2 ^ R ∣ Int.natAbs ((a' : ℤ) * (bezoutS K R : ℤ) - (a : ℤ)) := by
            have h1 : ((2 ^ R : ℕ) : ℤ) ∣ (a' : ℤ) * (bezoutS K R : ℤ) - (a : ℤ) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmul_zmod, sub_self]
            exact_mod_cast Int.natAbs_dvd_natAbs.mpr h1
          have h2k_int : ((2 ^ k : ℕ) : ℤ) ∣ (a' : ℤ) * (bezoutS K R : ℤ) - (a : ℤ) :=
            Int.natCast_dvd.mpr (dvd_trans h2k_dvd hdiff)
          have hcop : Nat.Coprime (2 ^ k) (bezoutS K R) :=
            Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hs_odd)
          constructor
          · intro h
            have h1 : ((2 ^ k : ℕ) : ℤ) ∣ (a' : ℤ) * (bezoutS K R : ℤ) :=
              dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) _
            have h2 : ((2 ^ k : ℕ) : ℤ) ∣ (a : ℤ) := by
              have := dvd_sub h1 h2k_int; rwa [sub_sub_cancel] at this
            exact Int.natCast_dvd_natCast.mp h2
          · intro h
            have h1 : ((2 ^ k : ℕ) : ℤ) ∣ (a' : ℤ) * (bezoutS K R : ℤ) := by
              have := dvd_add h2k_int (Int.natCast_dvd_natCast.mpr h); rwa [sub_add_cancel] at this
            have h2 : 2 ^ k ∣ a' * bezoutS K R := Int.natCast_dvd_natCast.mp (by exact_mod_cast h1)
            exact hcop.dvd_of_dvd_mul_right h2
        have ha'_ne0 : a' ≠ 0 := by have := hbez.2.1; omega
        have ha_ne0 : a ≠ 0 := by omega
        have h1 : v_a ≤ a'.factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha'_ne0).mp
            ((hdvd_iff v_a (le_of_lt hva_lt)).mpr (Nat.ordProj_dvd a 2))
        have h2 : a'.factorization 2 < R := by
          have hle : 2 ^ a'.factorization 2 ≤ a' := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a' 2)
          have hlt : 2 ^ a'.factorization 2 < 2 ^ R := lt_of_le_of_lt hle hbez.2.2.1
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
        have h3 : a'.factorization 2 ≤ v_a :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha_ne0).mp
            ((hdvd_iff (a'.factorization 2) (le_of_lt h2)).mp (Nat.ordProj_dvd a' 2))
        omega
      have hℓ_ne0_nat : Int.natAbs ℓ ≠ 0 := Int.natAbs_ne_zero.mpr hℓ_ne0
      have ha'_ne0 : a' ≠ 0 := by have := hbez.2.1; omega
      have h1 : v_a ≤ (Int.natAbs ℓ).factorization 2 := by
        rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hℓ_ne0_nat]
        have hdiv_a' : (2 ^ v_a : ℤ) ∣ (a' : ℤ) := by
          have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha'_ne0).mpr (le_of_eq ha'_v.symm)
          exact_mod_cast this
        have hdiv_ℓ := ((hbez.2.2.2.2.2 t).2 v_a (le_of_lt hva_lt)).mpr hdiv_a'
        exact Int.natAbs_dvd_natAbs.mpr (by exact_mod_cast hdiv_ℓ)
      have h2 : (Int.natAbs ℓ).factorization 2 < R := by
        by_contra hge
        have hRle : R ≤ (Int.natAbs ℓ).factorization 2 := not_lt.mp hge
        have h2R_dvd : 2 ^ R ∣ Int.natAbs ℓ :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hℓ_ne0_nat).mpr hRle
        have h2R_int : (2 ^ R : ℤ) ∣ ℓ := by
          simpa [Nat.cast_pow] using Int.natCast_dvd.mpr h2R_dvd
        exact (hbez.2.2.2.2.2 t).1 h2R_int
      have h3 : (Int.natAbs ℓ).factorization 2 ≤ v_a := by
        rw [← ha'_v, ← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha'_ne0]
        have hdiv_ℓ : (2 ^ ((Int.natAbs ℓ).factorization 2) : ℤ) ∣ ℓ := by
          simpa [Nat.cast_pow] using Int.natCast_dvd.mpr (Nat.ordProj_dvd (Int.natAbs ℓ) 2)
        have hdiv_a' := ((hbez.2.2.2.2.2 t).2 _ (le_of_lt h2)).mp hdiv_ℓ
        exact_mod_cast Int.natCast_dvd_natCast.mp (by exact_mod_cast hdiv_a')
      omega
    have hmain_swap := EKL_main_swap_reciprocity_bound L H E u R (v_a / 2)
      (((a' * ξ_R : ℕ) : ℤ) + t) ℓ hE1200 hH_pow_lo_E hHL hu_le (by omega) (by omega)
      (by simpa [Int.cast_add, Int.cast_natCast] using hcong) hℓ_ne0 (by rw [hv_eq]; omega)
    have hℓ_abs : |(ℓ : ℝ)| ≤ (2 : ℝ) ^ R * ((T_sm : ℝ) + 1) := by
      have ha'_lt_r : (a' : ℝ) < (2 : ℝ) ^ R := by exact_mod_cast hbez.2.2.1
      have ht_abs_r : |(t : ℝ)| ≤ (T_sm : ℝ) := by exact_mod_cast ht_le
      calc |(ℓ : ℝ)| = |(a' : ℝ) + (2 : ℝ) ^ R * (t : ℝ)| := by dsimp [ℓ]; push_cast; rfl
        _ ≤ |(a' : ℝ)| + |(2 : ℝ) ^ R * (t : ℝ)| := abs_add_le _ _
        _ = (a' : ℝ) + (2 : ℝ) ^ R * |(t : ℝ)| := by
            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos (by positivity)]
        _ ≤ (2 : ℝ) ^ R + (2 : ℝ) ^ R * (T_sm : ℝ) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) R]
        _ = (2 : ℝ) ^ R * ((T_sm : ℝ) + 1) := by ring
    have hc_eq : cOddMain_E1L R a (z₀.val % 2 ^ R) t = ℓ / (2 ^ ((Int.natAbs ℓ).factorization 2) : ℤ) := by
      rw [hv_eq, hz0_mod]; rfl
    have hsplit_main :
        C_RN_main * ∑ p ∈ PrefLeB T B,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (gapSum p - N) *
              (cosProdF E T u (v_a / 2) R ((Int.natAbs ℓ).factorization 2)
                (ℓ / (2 ^ ((Int.natAbs ℓ).factorization 2) : ℤ)) z₀ p +
                (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) ≤
        C_RN_main * F_main_E1L E R a u t z₀ + η := by
      have hadd_sum : ∑ p ∈ PrefLeB T B,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (gapSum p - N) *
              (cosProdF E T u (v_a / 2) R ((Int.natAbs ℓ).factorization 2)
                (ℓ / (2 ^ ((Int.natAbs ℓ).factorization 2) : ℤ)) z₀ p +
                (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) =
          F_main_E1L E R a u t z₀ +
          ∑ p ∈ PrefLeB T B,
            (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
              p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
             else 0) := by
        unfold F_main_E1L
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs
        · rw [← hc_eq, hv_eq]; ring
        · simp
      rw [hadd_sum, mul_add]
      refine add_le_add le_rfl ?_
      have herr_le : ∑ p ∈ PrefLeB T B,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) ≤ (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ) := by
        have hpt : ∀ p ∈ PrefLeB T B,
            (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
              p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ))
             else 0) ≤
            p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) := by
          intro p _; split_ifs
          · exact le_rfl
          · have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
            have hp0 : 0 ≤ p_c := by linarith
            have hq0 : 0 ≤ q_c := by linarith
            positivity
        calc _ ≤ ∑ p ∈ PrefLeB T B, p_c ^ N * q_c ^ (gapSum p - N) *
                ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) := Finset.sum_le_sum hpt
          _ = (∑ p ∈ PrefLeB T B, p_c ^ N * q_c ^ (gapSum p - N)) *
                ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ)) :=
              mul_le_mul_of_nonneg_right (sum_PrefLeB_geom_le_one T B) (by positivity)
          _ = (T : ℝ) * Real.pi * |(ℓ : ℝ)| / (3 ^ (K - N) : ℝ) := one_mul _
      exact le_trans (mul_le_mul_of_nonneg_left herr_le (by positivity))
        (E1L_recip_err_le H R E L u ℓ hE1200 h37R hH_pow_lo_E hH_pow_hi_E hHL hTsm_le hℓ_abs)
    have hstep := le_trans (hPhi_split _) (add_le_add le_rfl (le_trans hmain_swap hsplit_main))
    linarith
  have hedge_t : ∀ t ∈ S_idx.erase 0,
      ‖(1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K,
        eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      (C_tail + η) + C_RN_main * F_edge_E1L E u t z₀ := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have ht_le : |t| ≤ (T_sm : ℤ) := by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp ht).2
      rw [abs_le]; exact ⟨h1, h2⟩
    have hnatAbs_le : Int.natAbs t ≤ T_sm :=
      Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using ht_le)
    set v_e := (Int.natAbs t).factorization 2
    have hv_edge_le : v_e ≤ 2 * (E / 37) + 2 := by
      have hdvd : 2 ^ v_e ∣ Int.natAbs t := Nat.ordProj_dvd (Int.natAbs t) 2
      have hle_Tsm : 2 ^ v_e ≤ T_sm := le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) hdvd) hnatAbs_le
      have hTsm_lt : (T_sm : ℝ) < (2 : ℝ) ^ (2 * (E / 37) + 3) := by
        have hH_lt_r : (H : ℝ) < (2 : ℝ) ^ (E - 1) := by exact_mod_cast hH_pow_hi_E
        have h1 : (H : ℝ) ^ ((2 : ℝ) / 37) < ((2 : ℝ) ^ (E - 1)) ^ ((2 : ℝ) / 37) :=
          Real.rpow_lt_rpow hHpos.le hH_lt_r (by norm_num)
        have h2 : ((2 : ℝ) ^ (E - 1)) ^ ((2 : ℝ) / 37) ≤ (2 : ℝ) ^ ((2 * (E / 37) + 2 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hE_nat : 2 * (E - 1) ≤ 37 * (2 * (E / 37) + 2) := by omega
          have hE_r : (2 : ℝ) * ((E - 1 : ℕ) : ℝ) ≤ 37 * ((2 * (E / 37) + 2 : ℕ) : ℝ) := by exact_mod_cast hE_nat
          linarith
        rw [Real.rpow_natCast] at h2
        have hpow_succ : (2 : ℝ) * (2 : ℝ) ^ (2 * (E / 37) + 2) = (2 : ℝ) ^ (2 * (E / 37) + 3) := by
          rw [show 2 * (E / 37) + 3 = (2 * (E / 37) + 2) + 1 by omega, pow_succ]; ring
        linarith
      have hle_r : (2 : ℝ) ^ v_e ≤ (T_sm : ℝ) := by exact_mod_cast hle_Tsm
      have hnat_lt : 2 ^ v_e < 2 ^ (2 * (E / 37) + 3) := by exact_mod_cast lt_of_le_of_lt hle_r hTsm_lt
      have hv_lt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat_lt
      omega
    have hcong_edge : ((2 ^ 0 : ℤ) * t : ZMod (3 ^ K)) = (t : ZMod (3 ^ K)) := by simp
    have hedge_swap := EKL_main_swap_reciprocity_bound L H E u 0 (v_e / 2) t t
      hE1200 hH_pow_lo_E hHL hu_le (by omega) (by omega) hcong_edge ht0 (by dsimp [v_e]; omega)
    have ht_abs_le : |(t : ℝ)| ≤ (2 : ℝ) ^ R * ((T_sm : ℝ) + 1) := by
      have ht_r : |(t : ℝ)| ≤ (T_sm : ℝ) := by exact_mod_cast ht_le
      have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast Nat.one_le_pow R 2 (by norm_num)
      have hTsm_nn : (0 : ℝ) ≤ (T_sm : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsplit_edge :
        C_RN_main * ∑ p ∈ PrefLeB T B,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (gapSum p - N) *
              (cosProdF E T u (v_e / 2) 0 v_e (t / (2 ^ v_e : ℤ)) z₀ p +
                (T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) ≤
        C_RN_main * F_edge_E1L E u t z₀ + η := by
      have hadd_sum : ∑ p ∈ PrefLeB T B,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (gapSum p - N) *
              (cosProdF E T u (v_e / 2) 0 v_e (t / (2 ^ v_e : ℤ)) z₀ p +
                (T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) =
          F_edge_E1L E u t z₀ +
          ∑ p ∈ PrefLeB T B,
            (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
              p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ))
             else 0) := by
        unfold F_edge_E1L
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> [ring; simp]
      rw [hadd_sum, mul_add]
      refine add_le_add le_rfl ?_
      have herr_le : ∑ p ∈ PrefLeB T B,
          (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
            p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ))
           else 0) ≤ (T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ) := by
        have hpt : ∀ p ∈ PrefLeB T B,
            (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
              p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ))
             else 0) ≤
            p_c ^ N * q_c ^ (gapSum p - N) * ((T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ)) := by
          intro p _; split_ifs
          · exact le_rfl
          · have ⟨hp1, _, hq1, _, _, _⟩ := p_c_tight
            have hp0 : 0 ≤ p_c := by linarith
            have hq0 : 0 ≤ q_c := by linarith
            positivity
        calc _ ≤ ∑ p ∈ PrefLeB T B, p_c ^ N * q_c ^ (gapSum p - N) *
                ((T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ)) := Finset.sum_le_sum hpt
          _ = (∑ p ∈ PrefLeB T B, p_c ^ N * q_c ^ (gapSum p - N)) *
                ((T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ)) :=
              mul_le_mul_of_nonneg_right (sum_PrefLeB_geom_le_one T B) (by positivity)
          _ = (T : ℝ) * Real.pi * |(t : ℝ)| / (3 ^ (K - N) : ℝ) := one_mul _
      exact le_trans (mul_le_mul_of_nonneg_left herr_le (by positivity))
        (E1L_recip_err_le H R E L u t hE1200 h37R hH_pow_lo_E hH_pow_hi_E hHL hTsm_le ht_abs_le)
    have hstep := le_trans (hPhi_split t) (add_le_add le_rfl (le_trans hedge_swap hsplit_edge))
    linarith
  have hramp_nn : ∀ t : ℤ, 0 ≤ rampMaj η t := fun t => by
    unfold rampMaj; split_ifs
    · exact zero_le_one
    · exact le_min (by positivity) (by positivity)
  have hchi_nn : ∀ t : ℤ, 0 ≤ χhat_E1L η t := fun t => by unfold χhat_E1L; positivity
  have hsum_main_le : ∑ t ∈ S_idx, rampMaj η t *
        ‖(1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K,
          eTorus (((((a' * ξ_R : ℕ) : ℤ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      (16 / 100 : ℝ) * Real.log (H : ℝ) * (C_tail + η) +
        C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t z₀ := by
    calc _ ≤ ∑ t ∈ S_idx, rampMaj η t * ((C_tail + η) + C_RN_main * F_main_E1L E R a u t z₀) :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmain_t t ht) (hramp_nn t)
      _ = (∑ t ∈ S_idx, rampMaj η t) * (C_tail + η) +
            C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t z₀ := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ (16 / 100 : ℝ) * Real.log (H : ℝ) * (C_tail + η) +
            C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t z₀ :=
          add_le_add (mul_le_mul_of_nonneg_right hramp_sum_le (by positivity)) le_rfl
  have hsum_edge_le : ∑ t ∈ S_idx.erase 0, χhat_E1L η t *
        ‖(1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K,
          eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      (C_tail + η) + C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t z₀ := by
    calc _ ≤ ∑ t ∈ S_idx.erase 0, χhat_E1L η t * ((C_tail + η) + C_RN_main * F_edge_E1L E u t z₀) :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hedge_t t ht) (hchi_nn t)
      _ = (∑ t ∈ S_idx.erase 0, χhat_E1L η t) * (C_tail + η) +
            C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t z₀ := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ 1 * (C_tail + η) + C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t z₀ :=
          add_le_add (mul_le_mul_of_nonneg_right hbridge1.2.2.1 (by positivity)) le_rfl
      _ = (C_tail + η) + C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t z₀ := by rw [one_mul]
  have hb4 := hbridge1.2.2.2
  dsimp only [S_idx, χhat_E1L, T_sm] at hsum_main_le hsum_edge_le ⊢
  dsimp only at hb4
  linarith

private lemma E1L_pointwise_bound
    (H R E L a : ℕ) (hHlo : 8 ≤ H) (hR : 1 ≤ R) (hE1200 : 1200 ≤ E) (h37R : 37 * R < E)
    (hH_pow_lo_E : 2 ^ (E - 2) ≤ H) (hH_pow_hi_E : H < 2 ^ (E - 1))
    (hHL : H ≤ L) (hL100 : 100 ≤ L) (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R)
    (hη_le4 : (H : ℝ) ^ (-(1 : ℝ) / 37) ≤ 1 / 4)
    (hTsm_le : ((⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℕ) : ℝ) ≤ 2 * (H : ℝ) ^ ((2 : ℝ) / 37))
    (hramp_sum_le : ∑ t ∈ Finset.Icc (-(⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℤ))
      (⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℤ),
        rampMaj ((H : ℝ) ^ (-(1 : ℝ) / 37)) t ≤ (16 / 100 : ℝ) * Real.log (H : ℝ))
    (hu_tail_le_η : 140 * ((E / 2 : ℕ) + (2 : ℝ)) * (θ_c - 1) ^ (E / 2 + 1) ≤ (H : ℝ) ^ (-(1 : ℝ) / 37))
    (hNB_exp_le_η : Real.exp (-((2 * (63 * E / 250) + 1 : ℕ) : ℝ) * (38 / 1000 : ℝ)) ≤
      (H : ℝ) ^ (-(1 : ℝ) / 37)) :
    let η : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 37)
    let T_sm : ℕ := ⌈η⁻¹ ^ 2⌉₊
    let B : ℕ := 238 * E / 250
    let C₀ : ℕ := E / 2
    let C_RN_main : ℝ := 140 * (1 + (17 / 100 : ℝ) * (E : ℝ))
    let C_tail : ℝ := 270 * (1 + (B : ℝ)) * η + (H : ℝ)⁻¹
    let S_idx : Finset ℤ := Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)
    ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
      eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
    (11 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
    ∑ u ∈ Finset.range (C₀ + 1), (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
      (C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) +
       4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))) := by
  intro η T_sm B C₀ C_RN_main C_tail S_idx
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hHpos _
  have hE1_pos : (0 : ℝ) < ((E1_set L).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos (E1_set_nonempty L))
  have hE1_ne : ((E1_set L).card : ℂ) ≠ 0 := by exact_mod_cast hE1_pos.ne'
  have hdecomp : (1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) =
      ∑ u ∈ Finset.range (L - K_star L + 1),
        (((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) : ℂ) *
          ((1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
            ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
    rw [E1_set_sum_eq, Finset.mul_sum]
    have hKL_le : K_star L ≤ L := K_star_le_self L
    refine Finset.sum_bij (fun K _ => K - K_star L) ?_ ?_ ?_ ?_
    · intro K hK; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hK; omega
    · intro K₁ hK₁ K₂ hK₂ heq
      have := Finset.mem_Icc.mp hK₁; have := Finset.mem_Icc.mp hK₂; omega
    · intro u hu; have := Finset.mem_range.mp hu
      exact ⟨K_star L + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro K hK
      have h1 := (Finset.mem_Icc.mp hK).1
      rw [Nat.add_sub_cancel' h1]
      by_cases hc : (EKL_set L K).card = 0
      · have hem : EKL_set L K = ∅ := Finset.card_eq_zero.mp hc
        rw [hem]; simp
      · have hc_ne : ((EKL_set L K).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        push_cast; field_simp [hc_ne, hE1_ne]
  have hC0_lt : C₀ + K_star L < L := by
    have hth_pos : 0 < θ_c := by linarith [p_c_tight.2.2.2.2.1]
    have hK_hi : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL_div : (L : ℝ) / θ_c < (53 / 84 : ℝ) * (L : ℝ) := by
      rw [div_lt_iff₀ hth_pos]; nlinarith [p_c_tight.2.2.2.2.1, hLpos]
    have hE_pow := E_pow4_lt_two_pow E hE1200
    have h100E : 100 * E < L := by
      have : 100 * E ≤ E ^ 4 := by
        have h100 : 100 ≤ E ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hE1200 3)
        calc 100 * E ≤ E ^ 3 * E := Nat.mul_le_mul_right E h100
          _ = E ^ 4 := by ring
      omega
    have hL_r : (100 : ℝ) * (E : ℝ) < (L : ℝ) := by exact_mod_cast h100E
    have hC0_r : (C₀ : ℝ) + (K_star L : ℝ) < (L : ℝ) := by
      have : (C₀ : ℝ) ≤ (E : ℝ) := by exact_mod_cast (show C₀ ≤ E by omega)
      have hE1200_r : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE1200
      linarith
    exact_mod_cast hC0_r
  have hrange_split : Finset.range (L - K_star L + 1) =
      Finset.range (C₀ + 1) ∪ Finset.Ioc C₀ (L - K_star L) := by
    ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hrange_disj : Disjoint (Finset.range (C₀ + 1)) (Finset.Ioc C₀ (L - K_star L)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have := Finset.mem_range.mp h1; have := (Finset.mem_Ioc.mp h2).1; omega
  rw [hdecomp, hrange_split, Finset.sum_union hrange_disj]
  have hu_tail_norm : ‖∑ u ∈ Finset.Ioc C₀ (L - K_star L),
        (((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) : ℂ) *
          ((1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
            ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)))‖ ≤ η := by
    calc _ ≤ ∑ u ∈ Finset.Ioc C₀ (L - K_star L),
            ‖(((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) : ℂ) *
              ((1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
                ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ Finset.Ioc C₀ (L - K_star L),
            ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_of_le_one_right (by positivity) ?_
          by_cases hc : (EKL_set L (K_star L + u)).card = 0
          · have hem : EKL_set L (K_star L + u) = ∅ := Finset.card_eq_zero.mp hc
            rw [hem]; simp
          · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
            have hsum_le : ‖∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
                ((EKL_set L (K_star L + u)).card : ℝ) := by
              calc _ ≤ ∑ Z ∈ EKL_set L (K_star L + u), ‖eTorus _‖ := norm_sum_le _ _
                _ = ((EKL_set L (K_star L + u)).card : ℝ) := by simp [eTorus_norm]
            have hc_pos : (0 : ℝ) < ((EKL_set L (K_star L + u)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
            rw [one_div, inv_mul_le_iff₀ hc_pos, mul_one]; exact hsum_le
      _ ≤ 140 * ((C₀ : ℝ) + 2) * (θ_c - 1) ^ (C₀ + 1) := (geom_K_tail_sum_bounds L C₀ hL100).2
      _ ≤ η := hu_tail_le_η
  have hmain_slices_norm :
      ‖∑ u ∈ Finset.range (C₀ + 1),
          (((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) : ℂ) *
            ((1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
              ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)))‖ ≤
      (10 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
      ∑ u ∈ Finset.range (C₀ + 1), (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
        (C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) +
         4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))) := by
    have hramp_nn : ∀ t : ℤ, 0 ≤ rampMaj η t := fun t => by
      unfold rampMaj; split_ifs
      · exact zero_le_one
      · exact le_min (by positivity) (by positivity)
    have hchi_nn : ∀ t : ℤ, 0 ≤ χhat_E1L η t := fun t => by unfold χhat_E1L; positivity
    have hE1_card_eq : ((E1_set L).card : ℝ) = ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
      exact_mod_cast E1_set_card_eq L
    have hweights_sum_le1 : ∑ u ∈ Finset.range (C₀ + 1),
        ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hE1_pos, hE1_card_eq]
      have hinj : ∑ u ∈ Finset.range (C₀ + 1), ((EKL_set L (K_star L + u)).card : ℝ) =
          ∑ K ∈ Finset.Icc (K_star L) (K_star L + C₀), ((EKL_set L K).card : ℝ) := by
        refine Finset.sum_bij (fun u _ => K_star L + u) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hu; omega
        · intro u₁ _ u₂ _ heq; omega
        · intro K hK; have := Finset.mem_Icc.mp hK; exact ⟨K - K_star L, Finset.mem_range.mpr (by omega), by omega⟩
        · intro u _; rfl
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) (fun _ _ _ => Nat.cast_nonneg _)
      have := Finset.mem_Icc.mp hK; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    calc _ ≤ ∑ u ∈ Finset.range (C₀ + 1),
            ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) *
              ‖(1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
                ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => ?_)
          rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ u ∈ Finset.range (C₀ + 1),
            (((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) *
              (10 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
             (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
              (C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) +
               4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))))) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu_le : u ≤ C₀ := by have := Finset.mem_range.mp hu; omega
          have hsl := E1L_slice_bound H R E L a u hHlo hR hE1200 h37R hH_pow_lo_E hH_pow_hi_E
            hHL hL100 ha1 ha2 hu_le (by omega) hη_le4 hTsm_le hramp_sum_le hNB_exp_le_η
          have hw_le : ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) ≤
              24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u := by
            rw [hE1_card_eq]
            exact theorem_explicit_ballot_RN_and_geom_K_tail.2 L u hL100 (by omega)
          have hFsum_nn : 0 ≤ C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) +
              4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) :=
            add_nonneg
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => mul_nonneg (hramp_nn t) (F_main_E1L_nonneg E R a u t _)))
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => mul_nonneg (hchi_nn t) (F_edge_E1L_nonneg E u t _)))
          have h1 := mul_le_mul_of_nonneg_left hsl (by positivity : 0 ≤ ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ))
          rw [mul_add] at h1
          exact le_trans h1 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw_le hFsum_nn))
      _ = (∑ u ∈ Finset.range (C₀ + 1), ((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ)) *
            (10 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
          ∑ u ∈ Finset.range (C₀ + 1), (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
            (C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) +
             4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 1 * (10 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
          ∑ u ∈ Finset.range (C₀ + 1), (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
            (C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) +
             4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hweights_sum_le1 ?_) le_rfl
          have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
          positivity
      _ = _ := by rw [one_mul]
  have htri := norm_add_le
    (∑ u ∈ Finset.range (C₀ + 1),
      (((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) : ℂ) *
        ((1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
          ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))))
    (∑ u ∈ Finset.Ioc C₀ (L - K_star L),
      (((EKL_set L (K_star L + u)).card : ℝ) / ((E1_set L).card : ℝ) : ℂ) *
        ((1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
          ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))))
  linarith

private lemma E1L_freq_avg_bound
    (M H R E a : ℕ) (hM : 100 ≤ M) (hHlo : 8 ≤ H) (hHhi : H ≤ M) (hR : 1 ≤ R)
    (hE1200 : 1200 ≤ E) (h37R : 37 * R < E)
    (hH_pow_lo_E : 2 ^ (E - 2) ≤ H) (hH_pow_hi_E : H < 2 ^ (E - 1))
    (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R)
    (hlogH_ge830 : (830 : ℝ) ≤ Real.log (H : ℝ))
    (hE_le_logH : (E : ℝ) ≤ (1446 / 1000 : ℝ) * Real.log (H : ℝ))
    (hη_le4 : (H : ℝ) ^ (-(1 : ℝ) / 37) ≤ 1 / 4)
    (hTsm_le : ((⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℕ) : ℝ) ≤ 2 * (H : ℝ) ^ ((2 : ℝ) / 37))
    (hramp_sum_le : ∑ t ∈ Finset.Icc (-(⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℤ))
      (⌈(((H : ℝ) ^ (-(1 : ℝ) / 37))⁻¹ ^ 2)⌉₊ : ℤ),
        rampMaj ((H : ℝ) ^ (-(1 : ℝ) / 37)) t ≤ (16 / 100 : ℝ) * Real.log (H : ℝ))
    (hu_tail_le_η : 140 * ((E / 2 : ℕ) + (2 : ℝ)) * (θ_c - 1) ^ (E / 2 + 1) ≤ (H : ℝ) ^ (-(1 : ℝ) / 37))
    (hNB_exp_le_η : Real.exp (-((2 * (63 * E / 250) + 1 : ℕ) : ℝ) * (38 / 1000 : ℝ)) ≤
      (H : ℝ) ^ (-(1 : ℝ) / 37))
    (hAMGM_exp_le_η : ∀ t₀ ≤ E / 37 + 1, rhoEff ^ (((63 * E / 250 - t₀ : ℕ) : ℤ) - 1) ≤
      (H : ℝ) ^ (-(1 : ℝ) / 37)) :
    (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
      ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
        eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
    10000 * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 37) := by
  set T : ℕ := 63 * E / 250
  set N : ℕ := 2 * T + 1
  set B : ℕ := 238 * E / 250
  set C₀ : ℕ := E / 2
  set η : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 37)
  set T_sm : ℕ := ⌈η⁻¹ ^ 2⌉₊
  set C_RN_main : ℝ := 140 * (1 + (17 / 100 : ℝ) * (E : ℝ))
  set C_tail : ℝ := 270 * (1 + (B : ℝ)) * η + (H : ℝ)⁻¹
  let S_idx : Finset ℤ := Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)
  set v_a : ℕ := a.factorization 2
  have hRE : R < E := by omega
  have hE3 : 3 ≤ E := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hHpos _
  have hva_lt : v_a < R := by
    have hdvd : 2 ^ v_a ∣ a := Nat.ordProj_dvd a 2
    have hle : 2 ^ v_a ≤ a := Nat.le_of_dvd (by omega) hdvd
    have hlt : 2 ^ v_a < 2 ^ R := lt_of_le_of_lt hle ha2
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  have hramp_nn : ∀ t : ℤ, 0 ≤ rampMaj η t := fun t => by
    unfold rampMaj; split_ifs
    · exact zero_le_one
    · exact le_min (by positivity) (by positivity)
  have hchi_nn : ∀ t : ℤ, 0 ≤ χhat_E1L η t := fun t => by unfold χhat_E1L; positivity
  have hodd_cOddMain : ∀ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1),
      ∀ t : ℤ, Odd (cOddMain_E1L R a s.val t) := by
    intro s hs t
    have hs_odd : Odd s.val := Nat.odd_iff.mpr (Finset.mem_filter.mp hs).2
    have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
    have hunit_s : IsUnit (s.val : ZMod (2 ^ R)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right R (Nat.coprime_two_right.mpr hs_odd)
    set a'_s := aPrimeOf_E1L R a s.val
    have hmul_zmod : (a'_s : ZMod (2 ^ R)) * (s.val : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) := by
      dsimp [a'_s, aPrimeOf_E1L]; rw [ZMod.natCast_zmod_val, mul_assoc,
        ZMod.inv_mul_of_unit _ hunit_s, mul_one]
    have ha'_s_lt : a'_s < 2 ^ R := ZMod.val_lt _
    have ha'_s_ne0 : a'_s ≠ 0 := by
      intro h0
      have hza : (a : ZMod (2 ^ R)) = 0 := by rw [← hmul_zmod, h0, Nat.cast_zero, zero_mul]
      have hval := congrArg ZMod.val hza
      rw [ZMod.val_natCast_of_lt ha2, ZMod.val_zero] at hval; omega
    have ha'_s_v : a'_s.factorization 2 = v_a := by
      have hdvd_iff : ∀ k ≤ R, 2 ^ k ∣ a'_s ↔ 2 ^ k ∣ a := by
        intro k hk
        have h2k_dvd : 2 ^ k ∣ 2 ^ R := Nat.pow_dvd_pow 2 hk
        have hdiff : 2 ^ R ∣ Int.natAbs ((a'_s : ℤ) * (s.val : ℤ) - (a : ℤ)) := by
          have h1 : ((2 ^ R : ℕ) : ℤ) ∣ (a'_s : ℤ) * (s.val : ℤ) - (a : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmul_zmod, sub_self]
          exact_mod_cast Int.natAbs_dvd_natAbs.mpr h1
        have h2k_int : ((2 ^ k : ℕ) : ℤ) ∣ (a'_s : ℤ) * (s.val : ℤ) - (a : ℤ) :=
          Int.natCast_dvd.mpr (dvd_trans h2k_dvd hdiff)
        have hcop : Nat.Coprime (2 ^ k) s.val :=
          Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hs_odd)
        constructor
        · intro h
          have h1 : ((2 ^ k : ℕ) : ℤ) ∣ (a'_s : ℤ) * (s.val : ℤ) :=
            dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) _
          have h2 : ((2 ^ k : ℕ) : ℤ) ∣ (a : ℤ) := by
            have := dvd_sub h1 h2k_int; rwa [sub_sub_cancel] at this
          exact Int.natCast_dvd_natCast.mp h2
        · intro h
          have h1 : ((2 ^ k : ℕ) : ℤ) ∣ (a'_s : ℤ) * (s.val : ℤ) := by
            have := dvd_add h2k_int (Int.natCast_dvd_natCast.mpr h); rwa [sub_add_cancel] at this
          have h2 : 2 ^ k ∣ a'_s * s.val := Int.natCast_dvd_natCast.mp (by exact_mod_cast h1)
          exact hcop.dvd_of_dvd_mul_right h2
      have ha_ne0 : a ≠ 0 := by omega
      have h1 : v_a ≤ a'_s.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha'_s_ne0).mp
          ((hdvd_iff v_a (le_of_lt hva_lt)).mpr (Nat.ordProj_dvd a 2))
      have h2 : a'_s.factorization 2 < R := by
        have hle : 2 ^ a'_s.factorization 2 ≤ a'_s := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a'_s 2)
        have hlt : 2 ^ a'_s.factorization 2 < 2 ^ R := lt_of_le_of_lt hle ha'_s_lt
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
      have h3 : a'_s.factorization 2 ≤ v_a :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha_ne0).mp
          ((hdvd_iff (a'_s.factorization 2) (le_of_lt h2)).mp (Nat.ordProj_dvd a'_s 2))
      omega
    set ℓ_s : ℤ := (a'_s : ℤ) + (2 ^ R : ℤ) * t
    have hndvd_R : ¬ ((2 ^ R : ℤ) ∣ ℓ_s) := by
      intro hdiv
      have hdiv_a' : (2 ^ R : ℤ) ∣ (a'_s : ℤ) := by
        have h1 : (2 ^ R : ℤ) ∣ (2 ^ R : ℤ) * t := dvd_mul_right _ _
        have := dvd_sub hdiv h1; rwa [add_sub_cancel_right] at this
      have hnat : 2 ^ R ∣ a'_s := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdiv_a')
      have hle := Nat.le_of_dvd (by omega) hnat
      omega
    have hℓs_ne0 : ℓ_s ≠ 0 := fun h0 => hndvd_R (by rw [h0]; exact dvd_zero _)
    have hv_ℓs : (Int.natAbs ℓ_s).factorization 2 = v_a := by
      have hdvd_shift : ∀ v ≤ R, (2 ^ v : ℤ) ∣ ℓ_s ↔ (2 ^ v : ℤ) ∣ (a'_s : ℤ) := by
        intro v hv
        have h2v_dvd : (2 ^ v : ℤ) ∣ (2 ^ R : ℤ) * t :=
          dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hv) t
        constructor
        · intro h; have := dvd_sub h h2v_dvd; rwa [add_sub_cancel_right] at this
        · intro h; exact dvd_add h h2v_dvd
      have hℓ_ne0_nat : Int.natAbs ℓ_s ≠ 0 := Int.natAbs_ne_zero.mpr hℓs_ne0
      have h1 : v_a ≤ (Int.natAbs ℓ_s).factorization 2 := by
        rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hℓ_ne0_nat]
        have hdiv_a' : (2 ^ v_a : ℤ) ∣ (a'_s : ℤ) := by
          have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha'_s_ne0).mpr (le_of_eq ha'_s_v.symm)
          exact_mod_cast this
        have hdiv_ℓ := (hdvd_shift v_a (le_of_lt hva_lt)).mpr hdiv_a'
        exact Int.natAbs_dvd_natAbs.mpr (by exact_mod_cast hdiv_ℓ)
      have h2 : (Int.natAbs ℓ_s).factorization 2 < R := by
        by_contra hge
        have hRle : R ≤ (Int.natAbs ℓ_s).factorization 2 := not_lt.mp hge
        have h2R_dvd : 2 ^ R ∣ Int.natAbs ℓ_s :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hℓ_ne0_nat).mpr hRle
        have h2R_int : (2 ^ R : ℤ) ∣ ℓ_s := by simpa [Nat.cast_pow] using Int.natCast_dvd.mpr h2R_dvd
        exact hndvd_R h2R_int
      have h3 : (Int.natAbs ℓ_s).factorization 2 ≤ v_a := by
        rw [← ha'_s_v, ← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha'_s_ne0]
        have hdiv_ℓ : (2 ^ ((Int.natAbs ℓ_s).factorization 2) : ℤ) ∣ ℓ_s := by
          simpa [Nat.cast_pow] using Int.natCast_dvd.mpr (Nat.ordProj_dvd (Int.natAbs ℓ_s) 2)
        have hdiv_a' := (hdvd_shift _ (le_of_lt h2)).mp hdiv_ℓ
        exact_mod_cast Int.natCast_dvd_natCast.mp (by exact_mod_cast hdiv_a')
      omega
    change Odd (ℓ_s / (2 ^ v_a : ℤ))
    rw [← hv_ℓs]
    exact odd_div_two_pow_factorization ℓ_s hℓs_ne0
  have hAvgMain : ∀ u ∈ Finset.range (C₀ + 1), ∀ t ∈ S_idx,
      (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
        F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) ≤ 8 * η := by
    intro u _ t _
    have hfib := K_star_fiber_le_two M H u hHlo
      (fun k => F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ k))) (fun _ => F_main_E1L_nonneg E R a u t _)
    have hhaar := theorem_period_2pow_haar_reduction.2 E H (K_star M + u) H hE3
      hH_pow_lo_E hH_pow_hi_E le_rfl (F_main_E1L E R a u t) (fun z => F_main_E1L_nonneg E R a u t z)
    have hcoset_bound : (∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1),
          F_main_E1L E R a u t z) / (2 ^ (E - 1) : ℝ) ≤ η := by
      rw [oddResidues_coset_avg E R hR hRE (F_main_E1L E R a u t)]
      have hne2R : NeZero (2 ^ R) := ⟨by positivity⟩
      have hper_coset : ∀ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1),
          (1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s.val, F_main_E1L E R a u t z ≤ η := by
        intro s hs
        have hconst_mod : ∀ z ∈ oddCoset E R s.val,
            F_main_E1L E R a u t z = ∑ p ∈ PrefLeB T B,
              (if ∀ j ≤ T, -thetaLog < W_walk u p.1 (extB p.2) j then
                p_c ^ N * q_c ^ (gapSum p - N) *
                  cosProdF E T u (v_a / 2) R v_a (cOddMain_E1L R a s.val t) z p
               else 0) := by
          intro z hz
          have hmod : z.val % 2 ^ R = s.val := by
            have h1 := (Finset.mem_filter.mp hz).2
            rwa [Nat.mod_eq_of_lt (ZMod.val_lt s)] at h1
          unfold F_main_E1L; rw [hmod]
        rw [Finset.sum_congr rfl hconst_mod]
        exact le_trans (coset_haar_avg_cosProdF E R s.val T B u (v_a / 2) R v_a (cOddMain_E1L R a s.val t)
          hR hRE (by omega) (by omega) (hodd_cOddMain s hs t) (by omega))
          (hAMGM_exp_le_η (v_a / 2) (by omega))
      calc _ ≤ (1 / (2 ^ (R - 1) : ℝ)) * ∑ _s ∈ Finset.univ.filter (fun s : ZMod (2 ^ R) => s.val % 2 = 1), η :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_coset) (by positivity)
        _ = η := by
            rw [Finset.sum_const, oddResidues_card R hR, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hne : (2 : ℝ) ^ (R - 1) ≠ 0 := by positivity
            field_simp [hne]
    calc (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
            F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))
        ≤ (1 / (H : ℝ)) * (2 * ∑ k ∈ Finset.range H,
            F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star M + u + k)))) :=
          mul_le_mul_of_nonneg_left hfib (by positivity)
      _ ≤ (1 / (H : ℝ)) * (2 * (4 * (H : ℝ) *
            ((∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F_main_E1L E R a u t z) /
              (2 ^ (E - 1) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhaar (by norm_num)) (by positivity)
      _ = 8 * ((∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F_main_E1L E R a u t z) /
            (2 ^ (E - 1) : ℝ)) := by field_simp [hHpos.ne']; ring
      _ ≤ 8 * η := mul_le_mul_of_nonneg_left hcoset_bound (by norm_num)
  have hAvgEdge : ∀ u ∈ Finset.range (C₀ + 1), ∀ t ∈ S_idx.erase 0,
      (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
        F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) ≤ 8 * η := by
    intro u _ t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have ht_le : |t| ≤ (T_sm : ℤ) := by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp ht).2
      rw [abs_le]; exact ⟨h1, h2⟩
    have hnatAbs_le : Int.natAbs t ≤ T_sm :=
      Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using ht_le)
    set v_e := (Int.natAbs t).factorization 2
    have ht0_edge_le : v_e / 2 ≤ E / 37 + 1 := by
      have hdvd : 2 ^ v_e ∣ Int.natAbs t := Nat.ordProj_dvd (Int.natAbs t) 2
      have hle_Tsm : 2 ^ v_e ≤ T_sm := le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) hdvd) hnatAbs_le
      have hTsm_le' : (T_sm : ℝ) ≤ 2 * (H : ℝ) ^ ((2 : ℝ) / 37) := hTsm_le
      have hTsm_lt : (T_sm : ℝ) < (2 : ℝ) ^ (2 * (E / 37) + 3) := by
        have hH_lt_r : (H : ℝ) < (2 : ℝ) ^ (E - 1) := by exact_mod_cast hH_pow_hi_E
        have h1 : (H : ℝ) ^ ((2 : ℝ) / 37) < ((2 : ℝ) ^ (E - 1)) ^ ((2 : ℝ) / 37) :=
          Real.rpow_lt_rpow hHpos.le hH_lt_r (by norm_num)
        have h2 : ((2 : ℝ) ^ (E - 1)) ^ ((2 : ℝ) / 37) ≤ (2 : ℝ) ^ ((2 * (E / 37) + 2 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hE_nat : 2 * (E - 1) ≤ 37 * (2 * (E / 37) + 2) := by omega
          have hE_r : (2 : ℝ) * ((E - 1 : ℕ) : ℝ) ≤ 37 * ((2 * (E / 37) + 2 : ℕ) : ℝ) := by exact_mod_cast hE_nat
          linarith
        rw [Real.rpow_natCast] at h2
        have hpow_succ : (2 : ℝ) * (2 : ℝ) ^ (2 * (E / 37) + 2) = (2 : ℝ) ^ (2 * (E / 37) + 3) := by
          rw [show 2 * (E / 37) + 3 = (2 * (E / 37) + 2) + 1 by omega, pow_succ]; ring
        linarith
      have hle_r : (2 : ℝ) ^ v_e ≤ (T_sm : ℝ) := by exact_mod_cast hle_Tsm
      have hnat_lt : 2 ^ v_e < 2 ^ (2 * (E / 37) + 3) := by exact_mod_cast lt_of_le_of_lt hle_r hTsm_lt
      have hv_lt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat_lt
      omega
    have hfib := K_star_fiber_le_two M H u hHlo
      (fun k => F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ k))) (fun _ => F_edge_E1L_nonneg E u t _)
    have hhaar := theorem_period_2pow_haar_reduction.2 E H (K_star M + u) H hE3
      hH_pow_lo_E hH_pow_hi_E le_rfl (F_edge_E1L E u t) (fun z => F_edge_E1L_nonneg E u t z)
    have hodd_set : Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1) = oddCoset E 1 1 := by
      unfold oddCoset; simp
    have hcoset_bound : (∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1),
          F_edge_E1L E u t z) / (2 ^ (E - 1) : ℝ) ≤ η := by
      rw [hodd_set, div_eq_mul_inv, mul_comm, ← one_div]
      exact le_trans (coset_haar_avg_cosProdF E 1 1 T B u (v_e / 2) 0 v_e (t / (2 ^ v_e : ℤ))
        le_rfl (by omega) (by omega) (by omega)
        (odd_div_two_pow_factorization t ht0) (by omega))
        (hAMGM_exp_le_η (v_e / 2) ht0_edge_le)
    calc (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
            F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))
        ≤ (1 / (H : ℝ)) * (2 * ∑ k ∈ Finset.range H,
            F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star M + u + k)))) :=
          mul_le_mul_of_nonneg_left hfib (by positivity)
      _ ≤ (1 / (H : ℝ)) * (2 * (4 * (H : ℝ) *
            ((∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F_edge_E1L E u t z) /
              (2 ^ (E - 1) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhaar (by norm_num)) (by positivity)
      _ = 8 * ((∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F_edge_E1L E u t z) /
            (2 ^ (E - 1) : ℝ)) := by field_simp [hHpos.ne']; ring
      _ ≤ 8 * η := mul_le_mul_of_nonneg_left hcoset_bound (by norm_num)
  have hchi_sum_le1 : ∑ t ∈ S_idx.erase 0, χhat_E1L η t ≤ 1 := by
    have hb := theorem_bezout_smoothing_explicit_l1 ({0} : Finset ℕ) (Finset.singleton_nonempty 0)
      (fun _ => 0) 1 R a hR ha1 ha2 (fun _ _ => by norm_num) η hη_pos hη_le4
    exact hb.2.2.1
  have hL_pt_all : ∀ L ∈ Finset.Ico M (M + H),
      ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
        eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      (11 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
      ∑ u ∈ Finset.range (C₀ + 1), (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
        (C_RN_main * ∑ t ∈ S_idx, rampMaj η t * F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u))) +
         4 * C_RN_main * ∑ t ∈ S_idx.erase 0, χhat_E1L η t * F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))) := by
    intro L hL
    have hML := (Finset.mem_Ico.mp hL).1
    exact E1L_pointwise_bound H R E L a hHlo hR hE1200 h37R hH_pow_lo_E hH_pow_hi_E
      (le_trans hHhi hML) (le_trans hM hML) ha1 ha2 hη_le4 hTsm_le hramp_sum_le hu_tail_le_η hNB_exp_le_η
  have havg_step1 : (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
        ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
          eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      (11 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η)) +
      ∑ u ∈ Finset.range (C₀ + 1), (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
        (C_RN_main * ((16 / 100 : ℝ) * Real.log (H : ℝ) * (8 * η)) +
         4 * C_RN_main * (1 * (8 * η))) := by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hL_pt_all) (by positivity : (0 : ℝ) ≤ 1 / (H : ℝ))
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
      nsmul_eq_mul, mul_add] at h1
    have hconst_simp : (1 / (H : ℝ)) * ((H : ℝ) * (11 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η))) =
        11 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η) := by
      field_simp [hHpos.ne']
    rw [hconst_simp] at h1
    refine le_trans h1 (add_le_add le_rfl ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (H : ℝ)), mul_assoc]
    have hth_m1_nn : 0 ≤ θ_c - 1 := by linarith [p_c_tight.2.2.2.2.1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    apply add_le_add
    · rw [← mul_assoc, mul_comm (1 / (H : ℝ)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm, Finset.mul_sum]
      calc _ = ∑ t ∈ S_idx, rampMaj η t * ((1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
              F_main_E1L E R a u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))) := by
            refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]; ring
        _ ≤ ∑ t ∈ S_idx, rampMaj η t * (8 * η) :=
            Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hAvgMain u hu t ht) (hramp_nn t)
        _ = (∑ t ∈ S_idx, rampMaj η t) * (8 * η) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((16 / 100 : ℝ) * Real.log (H : ℝ)) * (8 * η) :=
            mul_le_mul_of_nonneg_right hramp_sum_le (by positivity)
    · rw [← mul_assoc, mul_comm (1 / (H : ℝ)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm, Finset.mul_sum]
      calc _ = ∑ t ∈ S_idx.erase 0, χhat_E1L η t * ((1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
              F_edge_E1L E u t (-(((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)))) := by
            refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]; ring
        _ ≤ ∑ t ∈ S_idx.erase 0, χhat_E1L η t * (8 * η) :=
            Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hAvgEdge u hu t ht) (hchi_nn t)
        _ = (∑ t ∈ S_idx.erase 0, χhat_E1L η t) * (8 * η) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (8 * η) := mul_le_mul_of_nonneg_right hchi_sum_le1 (by positivity)
  have hHinv_le_η : (H : ℝ)⁻¹ ≤ η := by
    dsimp [η]
    rw [show -(1 : ℝ) / 37 = -((1 : ℝ) / 37) by ring, Real.rpow_neg hHpos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hHpos _) ?_
    calc (H : ℝ) ^ ((1 : ℝ) / 37) ≤ (H : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
      _ = (H : ℝ) := Real.rpow_one _
  have hB_le_logH : (B : ℝ) ≤ (1446 / 1000 : ℝ) * Real.log (H : ℝ) := by
    have hBE : (B : ℝ) ≤ (E : ℝ) := by exact_mod_cast (show B ≤ E by omega)
    linarith
  have hCtail_le : C_tail + η ≤ 392 * Real.log (H : ℝ) * η := by
    dsimp [C_tail]
    have h1 : 270 * (1 + (B : ℝ)) ≤ 391 * Real.log (H : ℝ) + 270 := by linarith
    have h2 : 270 * (1 + (B : ℝ)) * η ≤ (391 * Real.log (H : ℝ) + 270) * η :=
      mul_le_mul_of_nonneg_right h1 hη_pos.le
    have h3 : 272 * η ≤ Real.log (H : ℝ) * η := by
      have : (272 : ℝ) ≤ Real.log (H : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right this hη_pos.le
    linarith
  have hconst_part : 11 * η + ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η) ≤
      68 * (Real.log (H : ℝ)) ^ 2 * η := by
    have hfac : (16 / 100 : ℝ) * Real.log (H : ℝ) + 4 ≤ (17 / 100 : ℝ) * Real.log (H : ℝ) := by linarith
    have hprod : ((16 / 100 : ℝ) * Real.log (H : ℝ) + 4) * (C_tail + η) ≤
        (17 / 100 : ℝ) * Real.log (H : ℝ) * (392 * Real.log (H : ℝ) * η) :=
      mul_le_mul hfac hCtail_le (by positivity) (by linarith)
    have h11 : 11 * η ≤ (Real.log (H : ℝ)) ^ 2 * η := by
      have hsq : (11 : ℝ) ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith [hlogH_ge830]
      exact mul_le_mul_of_nonneg_right hsq hη_pos.le
    have h67 : (17 / 100 : ℝ) * Real.log (H : ℝ) * (392 * Real.log (H : ℝ) * η) =
        (6664 / 100 : ℝ) * (Real.log (H : ℝ)) ^ 2 * η := by ring
    have hnn : 0 ≤ (Real.log (H : ℝ)) ^ 2 * η := by positivity
    linarith
  have hCRN_le : C_RN_main ≤ 35 * Real.log (H : ℝ) := by
    dsimp [C_RN_main]; linarith
  have hu_inner_le : C_RN_main * ((16 / 100 : ℝ) * Real.log (H : ℝ) * (8 * η)) +
      4 * C_RN_main * (1 * (8 * η)) ≤ 47 * (Real.log (H : ℝ)) ^ 2 * η := by
    have h1 : C_RN_main * ((16 / 100 : ℝ) * Real.log (H : ℝ) * (8 * η)) ≤
        35 * Real.log (H : ℝ) * ((16 / 100 : ℝ) * Real.log (H : ℝ) * (8 * η)) :=
      mul_le_mul_of_nonneg_right hCRN_le (by positivity)
    have h2 : 4 * C_RN_main * (1 * (8 * η)) ≤ 4 * (35 * Real.log (H : ℝ)) * (8 * η) := by
      have h := mul_le_mul_of_nonneg_right hCRN_le (by positivity : 0 ≤ 32 * η)
      linarith
    have h3 : 4 * (35 * Real.log (H : ℝ)) * (8 * η) ≤ 2 * (Real.log (H : ℝ)) ^ 2 * η := by
      have : (1120 : ℝ) ≤ 2 * Real.log (H : ℝ) := by linarith
      have h := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Real.log (H : ℝ) * η)
      linarith
    have h4 : 35 * Real.log (H : ℝ) * ((16 / 100 : ℝ) * Real.log (H : ℝ) * (8 * η)) =
        (448 / 10 : ℝ) * (Real.log (H : ℝ)) ^ 2 * η := by ring
    have hnn : 0 ≤ (Real.log (H : ℝ)) ^ 2 * η := by positivity
    linarith
  have hu_sum_part : ∑ u ∈ Finset.range (C₀ + 1), (24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) *
        (C_RN_main * ((16 / 100 : ℝ) * Real.log (H : ℝ) * (8 * η)) +
         4 * C_RN_main * (1 * (8 * η))) ≤
      6580 * (Real.log (H : ℝ)) ^ 2 * η := by
    rw [← Finset.sum_mul]
    calc _ ≤ 140 * (47 * (Real.log (H : ℝ)) ^ 2 * η) :=
          mul_le_mul (geom_K_tail_sum_bounds M C₀ hM).1 hu_inner_le
            (by positivity) (by norm_num)
      _ = 6580 * (Real.log (H : ℝ)) ^ 2 * η := by ring
  have hlog2η_nn : 0 ≤ (Real.log (H : ℝ)) ^ 2 * η := by positivity
  linarith

/-- **CROWN JEWEL PILLAR 1 — END-TO-END ZERO-BLACK-BOX UNCONDITIONAL SHORT-INTERVAL MIXING ON `E_1(L)`:**
For ALL `M ≥ 100`, `8 ≤ H ≤ M`, and `R ≥ 1`, the short-interval average total variation distance
of `y_0(Z) mod 2^R` on the exact post-horizon Terras exceedance set `E_1(L)` satisfies
`(1 / H) ∑_{L ∈ [M, M + H)} TV_R_E1L R L ≤ 5000 * 2^R * (Real.log H)^2 * H^(-1/37)`,
wired end-to-end with zero black boxes from Wave 266A + Wave 267A + Wave 268A + Bridge Lemmas 3.1–3.3. -/
theorem theorem_unconditional_short_interval_E1L_mixing
    (M H R : ℕ) (hM : 100 ≤ M) (hHlo : 8 ≤ H) (hHhi : H ≤ M) (hR : 1 ≤ R) :
    (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H), TV_R_E1L R L ≤
      5000 * (2 : ℝ) ^ R * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 37) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases htriv : 1 ≤ 5000 * (2 : ℝ) ^ R * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 37)
  · calc (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H), TV_R_E1L R L
        ≤ (1 / (H : ℝ)) * ∑ _L ∈ Finset.Ico M (M + H), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ => TV_R_E1L_le_one R L) (by positivity)
      _ = 1 := by rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]; field_simp [hHpos.ne']
      _ ≤ 5000 * (2 : ℝ) ^ R * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 37) := htriv
  have hnontriv : 5000 * (2 : ℝ) ^ R * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 37) < 1 :=
    not_le.mp htriv
  have ⟨hE1200, hH_pow_lo, hH_pow_hi, h37R⟩ := trivial_regime_cutoff H R hHlo hR hnontriv
  set E : ℕ := Nat.log 2 H + 2
  have hH_pow_lo_E : 2 ^ (E - 2) ≤ H := by simpa [E] using hH_pow_lo
  have hH_pow_hi_E : H < 2 ^ (E - 1) := by simpa [E] using hH_pow_hi
  set T : ℕ := 63 * E / 250
  set N : ℕ := 2 * T + 1
  set C₀ : ℕ := E / 2
  set η : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 37)
  set T_sm : ℕ := ⌈η⁻¹ ^ 2⌉₊
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hHpos _
  have hlog2_lo : (6931 / 10000 : ℝ) < Real.log 2 := log_two_brackets.1
  have hlog2_hi : Real.log 2 < 6932 / 10000 := log_two_brackets.2
  have hlogH_lo : ((E - 2 : ℕ) : ℝ) * (6931 / 10000 : ℝ) ≤ Real.log (H : ℝ) := by
    have h1 : ((2 ^ (E - 2) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pow_lo_E
    have h2 := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    have hE2_nn : (0 : ℝ) ≤ ((E - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlogH_hi : Real.log (H : ℝ) ≤ ((E - 1 : ℕ) : ℝ) * (6932 / 10000 : ℝ) := by
    have h1 : (H : ℝ) ≤ ((2 ^ (E - 1) : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hH_pow_hi_E)
    have h2 := Real.log_le_log hHpos h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    have hE1_nn : (0 : ℝ) ≤ ((E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hE1200_r : (1200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE1200
  have hlogH_ge830 : (830 : ℝ) ≤ Real.log (H : ℝ) := by
    have hEsub : ((E - 2 : ℕ) : ℝ) = (E : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hEsub] at hlogH_lo; linarith
  have hE_le_logH : (E : ℝ) ≤ (1446 / 1000 : ℝ) * Real.log (H : ℝ) := by
    have hEsub : ((E - 2 : ℕ) : ℝ) = (E : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hEsub] at hlogH_lo; linarith
  have hη_eq_exp : η = Real.exp (-(Real.log (H : ℝ)) / 37) := by
    dsimp [η]; rw [Real.rpow_def_of_pos hHpos]; congr 1; ring
  have hη_le4 : η ≤ 1 / 4 := by
    rw [hη_eq_exp, show -(Real.log (H : ℝ)) / 37 = -(Real.log (H : ℝ) / 37) by ring, Real.exp_neg,
      show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (4 : ℝ) ≤ 1 + Real.log (H : ℝ) / 37 := by linarith
    linarith [Real.add_one_le_exp (Real.log (H : ℝ) / 37)]
  have hη_ge_expE : Real.exp (-((E : ℝ) - 1) * (6932 / 370000 : ℝ)) ≤ η := by
    rw [hη_eq_exp]
    apply Real.exp_le_exp.mpr
    have hEsub : ((E - 1 : ℕ) : ℝ) = (E : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hEsub] at hlogH_hi; linarith
  have hηinv_sq : η⁻¹ ^ 2 = (H : ℝ) ^ ((2 : ℝ) / 37) := by
    dsimp [η]
    rw [← Real.rpow_neg hHpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]
    congr 1; norm_num
  have hTsm_ge1 : 1 ≤ T_sm := Nat.ceil_pos.mpr (by positivity)
  have hTsm_le : (T_sm : ℝ) ≤ 2 * (H : ℝ) ^ ((2 : ℝ) / 37) := by
    have hlt : (T_sm : ℝ) < η⁻¹ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (H : ℝ) ^ ((2 : ℝ) / 37) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
    rw [hηinv_sq] at hlt; linarith
  have hlogTsm_le : Real.log (T_sm : ℝ) ≤ Real.log 2 + (2 / 37 : ℝ) * Real.log (H : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hTsm_le
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hHpos _).ne', Real.log_rpow hHpos] at h1
    exact h1
  have hramp_sum_le : ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t ≤ (16 / 100 : ℝ) * Real.log (H : ℝ) := by
    have hsplit : Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ) =
        insert 0 ((Finset.Icc (1 : ℕ) T_sm).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.Icc (1 : ℕ) T_sm).image (fun k : ℕ => -(k : ℤ))) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · right; right; refine ⟨Int.natAbs t, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; refine ⟨Int.natAbs t, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    have h0not : (0 : ℤ) ∉ ((Finset.Icc (1 : ℕ) T_sm).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc (1 : ℕ) T_sm).image (fun k : ℕ => -(k : ℤ))) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; push Not
      exact ⟨fun k hk => by omega, fun k hk => by omega⟩
    have hdisj : Disjoint ((Finset.Icc (1 : ℕ) T_sm).image (fun k : ℕ => (k : ℤ)))
        ((Finset.Icc (1 : ℕ) T_sm).image (fun k : ℕ => -(k : ℤ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨k₂, hk₂, heq⟩
      have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega
    rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by omega)]
    have h0val : rampMaj η 0 = 1 := by unfold rampMaj; simp
    have hpos_val : ∀ k ∈ Finset.Icc (1 : ℕ) T_sm, rampMaj η (k : ℤ) ≤ (4 / 3 : ℝ) * (1 / (k : ℝ)) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkne : (k : ℤ) ≠ 0 := by omega
      unfold rampMaj; simp only [hkne, ↓reduceIte]
      have habs : |((k : ℤ) : ℝ)| = (k : ℝ) := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      rw [habs]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1pi : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi3
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      calc min ((1 + 1 / Real.pi) / (k : ℝ)) (39 / (100 * η * ((k : ℤ) : ℝ) ^ 2))
          ≤ (1 + 1 / Real.pi) / (k : ℝ) := min_le_left _ _
        _ ≤ (4 / 3 : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by linarith) hkpos.le
        _ = (4 / 3 : ℝ) * (1 / (k : ℝ)) := by ring
    have hneg_val : ∀ k ∈ Finset.Icc (1 : ℕ) T_sm, rampMaj η (-(k : ℤ)) ≤ (4 / 3 : ℝ) * (1 / (k : ℝ)) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkne : -(k : ℤ) ≠ 0 := by omega
      unfold rampMaj; simp only [hkne, ↓reduceIte]
      have habs : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      rw [habs]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1pi : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi3
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      calc min ((1 + 1 / Real.pi) / (k : ℝ)) (39 / (100 * η * ((-(k : ℤ) : ℤ) : ℝ) ^ 2))
          ≤ (1 + 1 / Real.pi) / (k : ℝ) := min_le_left _ _
        _ ≤ (4 / 3 : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by linarith) hkpos.le
        _ = (4 / 3 : ℝ) * (1 / (k : ℝ)) := by ring
    have hharm := harmonic_le_one_add_log T_sm hTsm_ge1
    have hsum1 : ∑ k ∈ Finset.Icc 1 T_sm, rampMaj η (k : ℤ) ≤ (4 / 3 : ℝ) * (1 + Real.log (T_sm : ℝ)) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 T_sm, (4 / 3 : ℝ) * (1 / (k : ℝ)) := Finset.sum_le_sum hpos_val
        _ = (4 / 3 : ℝ) * ∑ k ∈ Finset.Icc 1 T_sm, (1 / (k : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (4 / 3 : ℝ) * (1 + Real.log (T_sm : ℝ)) := mul_le_mul_of_nonneg_left hharm (by norm_num)
    have hsum2 : ∑ k ∈ Finset.Icc 1 T_sm, rampMaj η (-(k : ℤ)) ≤ (4 / 3 : ℝ) * (1 + Real.log (T_sm : ℝ)) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 T_sm, (4 / 3 : ℝ) * (1 / (k : ℝ)) := Finset.sum_le_sum hneg_val
        _ = (4 / 3 : ℝ) * ∑ k ∈ Finset.Icc 1 T_sm, (1 / (k : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (4 / 3 : ℝ) * (1 + Real.log (T_sm : ℝ)) := mul_le_mul_of_nonneg_left hharm (by norm_num)
    rw [h0val]; linarith
  have hu_tail_le_η : 140 * ((C₀ : ℝ) + 2) * (θ_c - 1) ^ (C₀ + 1) ≤ η := by
    have hθm1 : θ_c - 1 ≤ 59 / 100 := by linarith [p_c_tight.2.2.2.2.2]
    have hθm1_nn : 0 ≤ θ_c - 1 := by linarith [p_c_tight.2.2.2.2.1]
    have h59_exp : (59 / 100 : ℝ) ≤ Real.exp (-(52 / 100 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have hu := exp_upper_deg4 (x := 52 / 100) (by norm_num) (by norm_num)
      norm_num at hu ⊢; linarith
    have hpow_le : (θ_c - 1) ^ (C₀ + 1) ≤ Real.exp (-((C₀ + 1 : ℕ) : ℝ) * (52 / 100 : ℝ)) := by
      calc (θ_c - 1) ^ (C₀ + 1) ≤ (Real.exp (-(52 / 100 : ℝ))) ^ (C₀ + 1) :=
            pow_le_pow_left₀ hθm1_nn (le_trans hθm1 h59_exp) (C₀ + 1)
        _ = Real.exp (-((C₀ + 1 : ℕ) : ℝ) * (52 / 100 : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hpoly_le3 : 140 * ((C₀ : ℝ) + 2) ≤ Real.exp ((E : ℝ) * (1 / 10 : ℝ)) := by
      have hC : (C₀ : ℝ) ≤ (E : ℝ) / 2 := by
        have : 2 * C₀ ≤ E := by omega
        have h2 : (2 : ℝ) * (C₀ : ℝ) ≤ (E : ℝ) := by exact_mod_cast this
        linarith
      have h3 : ((E : ℝ) * (1 / 10 : ℝ)) ^ 3 / 6 ≤ Real.exp ((E : ℝ) * (1 / 10 : ℝ)) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (E : ℝ) * (1 / 10 : ℝ)) 4
        have hterm : ((E : ℝ) * (1 / 10 : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤
            ∑ m ∈ Finset.range 4, ((E : ℝ) * (1 / 10 : ℝ)) ^ m / (Nat.factorial m : ℝ) :=
          Finset.single_le_sum (f := fun m => ((E : ℝ) * (1 / 10 : ℝ)) ^ m / (Nat.factorial m : ℝ))
            (fun m _ => by positivity) (by simp)
        norm_num [Nat.factorial] at hterm; linarith
      have hge : 140 * ((C₀ : ℝ) + 2) ≤ ((E : ℝ) * (1 / 10 : ℝ)) ^ 3 / 6 := by
        have hEsq : (1440000 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith
        have hEcu : (1440000 : ℝ) * (E : ℝ) ≤ (E : ℝ) ^ 3 := by
          calc (1440000 : ℝ) * (E : ℝ) ≤ (E : ℝ) ^ 2 * (E : ℝ) := mul_le_mul_of_nonneg_right hEsq (by linarith)
            _ = (E : ℝ) ^ 3 := by ring
        have hcub : ((E : ℝ) * (1 / 10 : ℝ)) ^ 3 / 6 = (E : ℝ) ^ 3 / 6000 := by ring
        rw [hcub]; linarith
      linarith
    have hC1_ge : (E : ℝ) / 2 ≤ ((C₀ + 1 : ℕ) : ℝ) := by
      have : E ≤ 2 * (C₀ + 1) := by omega
      have h2 : (E : ℝ) ≤ 2 * ((C₀ + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc 140 * ((C₀ : ℝ) + 2) * (θ_c - 1) ^ (C₀ + 1)
        ≤ Real.exp ((E : ℝ) * (1 / 10 : ℝ)) * Real.exp (-((C₀ + 1 : ℕ) : ℝ) * (52 / 100 : ℝ)) :=
          mul_le_mul hpoly_le3 hpow_le (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((E : ℝ) * (1 / 10 : ℝ) - ((C₀ + 1 : ℕ) : ℝ) * (52 / 100 : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((E : ℝ) - 1) * (6932 / 370000 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ η := hη_ge_expE
  have hNB_exp_le_η : Real.exp (-(N : ℝ) * (38 / 1000 : ℝ)) ≤ η := by
    have hN_ge : (126 / 250 : ℝ) * (E : ℝ) - 1 ≤ (N : ℝ) := by
      have h1 : 126 * E ≤ 250 * N + 250 := by omega
      have h2 : (126 : ℝ) * (E : ℝ) ≤ 250 * (N : ℝ) + 250 := by exact_mod_cast h1
      linarith
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hη_ge_expE
  have hAMGM_exp_le_η : ∀ t₀ ≤ E / 37 + 1, rhoEff ^ (((T - t₀ : ℕ) : ℤ) - 1) ≤ η := by
    intro t₀ ht0
    have hT_ge : (63 / 250 : ℝ) * (E : ℝ) - 1 ≤ (T : ℝ) := by
      have h1 : 63 * E ≤ 250 * T + 250 := by omega
      have h2 : (63 : ℝ) * (E : ℝ) ≤ 250 * (T : ℝ) + 250 := by exact_mod_cast h1
      linarith
    have ht0_le : (t₀ : ℝ) ≤ (E : ℝ) / 37 + 1 := by
      have h1 : 37 * t₀ ≤ E + 37 := by omega
      have h2 : (37 : ℝ) * (t₀ : ℝ) ≤ (E : ℝ) + 37 := by exact_mod_cast h1
      linarith
    have hTt0_ge1 : 1 ≤ T - t₀ := by omega
    have hzpow_eq : rhoEff ^ (((T - t₀ : ℕ) : ℤ) - 1) = rhoEff ^ (T - t₀ - 1) := by
      have h1 : (((T - t₀ : ℕ) : ℤ) - 1) = ((T - t₀ - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_natCast]
    rw [hzpow_eq]
    have hrho_nn : 0 ≤ rhoEff := by linarith [rhoAMGM_lt_rhoEff.2.1]
    have hexp_ge : ((T - t₀ - 1 : ℕ) : ℝ) ≥ (63 / 250 : ℝ) * (E : ℝ) - (E : ℝ) / 37 - 3 := by
      have hsub : ((T - t₀ - 1 : ℕ) : ℝ) = (T : ℝ) - (t₀ : ℝ) - 1 := by
        rw [Nat.cast_sub hTt0_ge1, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    calc rhoEff ^ (T - t₀ - 1)
        ≤ (Real.exp (-(8615 / 100000 : ℝ))) ^ (T - t₀ - 1) :=
          pow_le_pow_left₀ hrho_nn rhoEff_le_exp (T - t₀ - 1)
      _ = Real.exp (-((T - t₀ - 1 : ℕ) : ℝ) * (8615 / 100000 : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((E : ℝ) - 1) * (6932 / 370000 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ η := hη_ge_expE
  have hfreq_avg_bound : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
      (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
        ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
          eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      10000 * (Real.log (H : ℝ)) ^ 2 * η := by
    intro a ha
    have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
    exact E1L_freq_avg_bound M H R E a hM hHlo hHhi hR hE1200 h37R hH_pow_lo_E hH_pow_hi_E
      ha1 ha2 hlogH_ge830 hE_le_logH hη_le4 hTsm_le hramp_sum_le hu_tail_le_η hNB_exp_le_η hAMGM_exp_le_η
  calc (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H), TV_R_E1L R L
      ≤ (1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
          ((1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
            ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
              eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ => TV_R_E1L_le_fourier_sum R L hR) (by positivity)
    _ = (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          ((1 / (H : ℝ)) * ∑ L ∈ Finset.Ico M (M + H),
            ‖(1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ E1_set L,
              eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖) := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / (H : ℝ)), mul_assoc]
        congr 1; rw [Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * ∑ _a ∈ Finset.Ico (1 : ℕ) (2 ^ R), (10000 * (Real.log (H : ℝ)) ^ 2 * η) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfreq_avg_bound) (by norm_num)
    _ = (1 / 2 : ℝ) * (((2 ^ R - 1 : ℕ) : ℝ) * (10000 * (Real.log (H : ℝ)) ^ 2 * η)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ R * (10000 * (Real.log (H : ℝ)) ^ 2 * η)) := by
        have hle : ((2 ^ R - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ R := by
          have : 2 ^ R - 1 ≤ 2 ^ R := Nat.sub_le _ _
          exact_mod_cast this
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by norm_num)
    _ = 5000 * (2 : ℝ) ^ R * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 37) := by
        dsimp [η]; ring

end Pillar1ShortIntervalE1L

section Pillar2R1SturmianAndDeltaAffine

/-! ============================================================================================
## PILLAR 2 — UNCONDITIONAL ALL-`K` `r = 1` NEAR-STURMIAN KILL & ZERO-BAKER `δ`-AFFINE-STURMIAN GCD
============================================================================================ -/

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Theory.RhinWuTwoLogAndHermitePade

/-! ### Definitions: `r = 1` Near-Sturmian Perturbations & `δ`-Affine-Sturmian Words -/

/-- Positive word `w₁ : Fin K → ℕ` obtained from `sturmWord K S` by perturbing a single interior
prefix sum `A_m` (`1 ≤ m < K`) by `σ ∈ {+1, -1}` (cyclic prefix-sum `L¹`-distance `r = 1`). -/
def IsR1SturmPerturb (K S : ℕ) (w₁ : Fin K → ℕ) (m : ℕ) (σ : ℤ) : Prop :=
  1 ≤ m ∧ m < K ∧ (σ = 1 ∨ σ = -1) ∧
  (∀ j : Fin K, 1 ≤ w₁ j) ∧
  prefSum w₁ K = S ∧
  (∀ j : ℕ, j ≤ K → j ≠ m → prefSum w₁ j = prefSum (sturmWord K S) j) ∧
  (prefSum w₁ m : ℤ) = (prefSum (sturmWord K S) m : ℤ) + σ

/-- `δ`-affine-Sturmian word `w_j = δ * sturmWord K S' j + c₀` (`δ ≥ 1, gcd(K, S') = 1`). -/
def deltaAffineSturmWord (δ K S' c₀ : ℕ) (j : Fin K) : ℕ :=
  δ * sturmWord K S' j + c₀

/-! ### Helper Lemmas on `prefSum`, `sturmWord`, and `Q_carry` -/

private lemma prefSum_succ_eq {K : ℕ} (w : Fin K → ℕ) (i : ℕ) (hi : i < K) :
    prefSum w (i + 1) = prefSum w i + w ⟨i, hi⟩ := by
  unfold prefSum
  have hfilter :
      (Finset.univ.filter (fun j : Fin K => j.val < i + 1)) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin K => j.val < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  · ring
  · simp

private lemma prefSum_zero_eq {K : ℕ} (w : Fin K → ℕ) : prefSum w 0 = 0 := by
  unfold prefSum; simp

private lemma prefSum_sturmWord_eq (K S : ℕ) (_hK : 0 < K) (i : ℕ) (hi : i ≤ K) :
    prefSum (sturmWord K S) i = (i * S) / K := by
  induction i with
  | zero => simp [prefSum_zero_eq]
  | succ j ih =>
    rw [prefSum_succ_eq _ j (by omega), ih (by omega)]
    unfold sturmWord sturmPrefix
    dsimp only
    have hle : (j * S) / K ≤ ((j + 1) * S) / K :=
      Nat.div_le_div_right (by nlinarith)
    omega

private lemma Q_carry_r1_diff (q K S m : ℕ) (σ : ℤ) (w₁ : Fin K → ℕ)
    (hpert : IsR1SturmPerturb K S w₁ m σ) :
    let Astar := min (prefSum w₁ m) (prefSum (sturmWord K S) m)
    (Q_carry q K w₁ : ℤ) - (Q_carry q K (sturmWord K S) : ℤ) =
      σ * (q : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by
  rcases hpert with ⟨hm1, hmK, hσ, _, _, hne, hmeq⟩
  intro Astar
  unfold Q_carry
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin K,
      ((q : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum w₁ j.val -
        (q : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum (sturmWord K S) j.val) =
      if j = ⟨m, hmK⟩ then σ * (q : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar else 0 := by
    intro j
    by_cases hj : j = ⟨m, hmK⟩
    · subst hj
      simp only [↓reduceIte]
      rcases hσ with rfl | rfl
      · have h1 : prefSum w₁ m = prefSum (sturmWord K S) m + 1 := by omega
        have hA : Astar = prefSum (sturmWord K S) m := by dsimp [Astar]; omega
        rw [h1, hA, pow_succ]; ring
      · have h1 : prefSum (sturmWord K S) m = prefSum w₁ m + 1 := by omega
        have hA : Astar = prefSum w₁ m := by dsimp [Astar]; omega
        rw [h1, hA, pow_succ]; ring
    · have hval : j.val ≠ m := fun h => hj (Fin.ext h)
      simp only [hj, ↓reduceIte]
      rw [hne j.val (le_of_lt j.isLt) hval, sub_self]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
  simp

private lemma coprime_diff_two_pow_odd_pow_local (q K S : ℕ) (hq : Odd q) (hK : 1 ≤ K) (hS : 1 ≤ S) :
    Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) 2 ∧
    Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) q := by
  constructor
  · rw [Nat.coprime_two_right]
    have hodd_z : Odd ((2 : ℤ) ^ S - (q : ℤ) ^ K) := by
      have h2even : Even ((2 : ℤ) ^ S) := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
        rw [pow_succ]; exact ⟨(2 : ℤ) ^ s, by ring⟩
      have hqodd : Odd ((q : ℤ) ^ K) := by
        rcases hq with ⟨t, rfl⟩
        exact Odd.pow ⟨(t : ℤ), by push_cast; ring⟩
      rcases h2even with ⟨a, ha⟩
      rcases hqodd with ⟨b, hb⟩
      exact ⟨a - b - 1, by linarith⟩
    rcases Int.natAbs_eq ((2 : ℤ) ^ S - (q : ℤ) ^ K) with h | h
    · rcases hodd_z with ⟨t, ht⟩
      have hmod : ((Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) : ℤ) % 2) = 1 := by omega
      have hmod_nat : Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) % 2 = 1 := by exact_mod_cast hmod
      exact Nat.odd_iff.mpr hmod_nat
    · rcases hodd_z with ⟨t, ht⟩
      have hmod : ((Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) : ℤ) % 2) = 1 := by omega
      have hmod_nat : Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) % 2 = 1 := by exact_mod_cast hmod
      exact Nat.odd_iff.mpr hmod_nat
  · rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) q
    have hd1 : (d : ℤ) ∣ (2 : ℤ) ^ S - (q : ℤ) ^ K := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdq : d ∣ q := Nat.gcd_dvd_right _ _
    have hdqK : (d : ℤ) ∣ (q : ℤ) ^ K := by
      have : d ∣ q ^ K := dvd_pow hdq (by omega)
      exact_mod_cast this
    have hd2S : (d : ℤ) ∣ (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ S = ((2 : ℤ) ^ S - (q : ℤ) ^ K) + (q : ℤ) ^ K := by ring
      rw [this]; exact dvd_add hd1 hdqK
    have hd2Sn : d ∣ 2 ^ S := by exact_mod_cast hd2S
    have hcop_2q : Nat.Coprime (2 ^ S) q := (Nat.coprime_two_left.mpr hq).pow_left S
    exact Nat.dvd_one.mp (hcop_2q.gcd_eq_one ▸ Nat.dvd_gcd hd2Sn hdq)

/-- Transfer any divisor `d ∣ |2^S - q^K|` between `Q_carry q K w` and `Q_carry q K (rotWord r w)`. -/
private lemma dvd_Q_carry_rotWord_iff (q K r d : ℕ) (w : Fin K → ℕ) (hK : 1 ≤ K)
    (hq : Odd q) (hS : 1 ≤ prefSum w K)
    (hdD : d ∣ Int.natAbs ((2 : ℤ) ^ prefSum w K - (q : ℤ) ^ K)) :
    d ∣ Q_carry q K (rotWord r w) ↔ d ∣ Q_carry q K w := by
  set S := prefSum w K
  set r' := r % K
  have hr'_lt : r' < K := Nat.mod_lt r (by omega)
  have hrot_eq : rotWord r w = rotWord r' w := by
    ext j; unfold rotWord; congr 1; ext; simp [r', Nat.add_mod]
  rw [hrot_eq]
  have hshift := theorem_universal_shift_difference_and_5x_r1_counterexamples.1 K r' q hr'_lt w
  dsimp only at hshift
  have hcop := coprime_diff_two_pow_odd_pow_local q K S hq hK hS
  have hd_cop2 : Nat.Coprime d 2 := Nat.Coprime.coprime_dvd_left hdD hcop.1
  have hd_copq : Nat.Coprime d q := Nat.Coprime.coprime_dvd_left hdD hcop.2
  have hdDz : (d : ℤ) ∣ (2 : ℤ) ^ S - (q : ℤ) ^ K := Int.natCast_dvd.mpr hdD
  have hrel : (2 : ℤ) ^ prefSum w r' * (Q_carry q K (rotWord r' w) : ℤ) -
      (q : ℤ) ^ r' * (Q_carry q K w : ℤ) =
      ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q r' (prefixWord r' (le_of_lt hr'_lt) w) : ℤ) := by
    linarith
  constructor
  · intro hdQr
    have hdQrz : (d : ℤ) ∣ (Q_carry q K (rotWord r' w) : ℤ) := Int.natCast_dvd_natCast.mpr hdQr
    have hd_qQ : (d : ℤ) ∣ (q : ℤ) ^ r' * (Q_carry q K w : ℤ) := by
      have : (q : ℤ) ^ r' * (Q_carry q K w : ℤ) =
          (2 : ℤ) ^ prefSum w r' * (Q_carry q K (rotWord r' w) : ℤ) -
          ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q r' (prefixWord r' (le_of_lt hr'_lt) w) : ℤ) := by
        linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hdQrz _) (dvd_mul_of_dvd_left hdDz _)
    have hd_qQn : d ∣ q ^ r' * Q_carry q K w := by exact_mod_cast hd_qQ
    exact (hd_copq.pow_right r').dvd_of_dvd_mul_left hd_qQn
  · intro hdQ
    have hdQz : (d : ℤ) ∣ (Q_carry q K w : ℤ) := Int.natCast_dvd_natCast.mpr hdQ
    have hd_2Qr : (d : ℤ) ∣ (2 : ℤ) ^ prefSum w r' * (Q_carry q K (rotWord r' w) : ℤ) := by
      have : (2 : ℤ) ^ prefSum w r' * (Q_carry q K (rotWord r' w) : ℤ) =
          (q : ℤ) ^ r' * (Q_carry q K w : ℤ) +
          ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q r' (prefixWord r' (le_of_lt hr'_lt) w) : ℤ) := by
        linarith
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hdQz _) (dvd_mul_of_dvd_left hdDz _)
    have hd_2Qrn : d ∣ 2 ^ prefSum w r' * Q_carry q K (rotWord r' w) := by exact_mod_cast hd_2Qr
    exact (hd_cop2.pow_right _).dvd_of_dvd_mul_left hd_2Qrn

/-! ### Pillar 2, Theorem 1: Non-Coprime 2-Line Zero-Baker `r = 1` Kill -/

/-- **Pillar 2, Theorem 1 (2-Line Zero-Baker Non-Coprime `r = 1` Kill for ALL Odd `q ≥ 3`).**
For EVERY odd `q ≥ 3`, EVERY `K ≥ 2`, `S ≥ K + 1` with `Nat.gcd K S ≥ 2`,
EVERY `r = 1` near-Sturmian perturbation `w₁`, and EVERY rotation `r`,
`¬ (Int.natAbs ((2 : ℤ)^S - (q : ℤ)^K) ∣ Q_carry q K (rotWord r w₁))`. -/
theorem no_r1_sturmian_cycle_noncoprime
    (q K S m r : ℕ) (σ : ℤ) (w₁ : Fin K → ℕ)
    (hq_odd : Odd q) (_hq3 : 3 ≤ q) (hK : 2 ≤ K) (hS : K + 1 ≤ S)
    (hg : 2 ≤ Nat.gcd K S) (hpert : IsR1SturmPerturb K S w₁ m σ) :
    ¬ (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) ∣ Q_carry q K (rotWord r w₁)) := by
  intro hdvd_rot
  have hS_eq : prefSum w₁ K = S := hpert.2.2.2.2.1
  have hdvd : Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) ∣ Q_carry q K w₁ :=
    (dvd_Q_carry_rotWord_iff q K r _ w₁ (by omega) hq_odd (by omega) (by rw [hS_eq])).mp hdvd_rot
  set g := Nat.gcd K S
  set K₀ := K / g
  set S₀ := S / g
  have hg_pos : 0 < g := by omega
  have hK_eq : K = g * K₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left K S)).symm
  have hS_eq' : S = g * S₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right K S)).symm
  have hK₀_pos : 1 ≤ K₀ := by
    by_contra h0
    have hK0 : K₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, mul_zero] at hK_eq; omega
  have hS₀_pos : 1 ≤ S₀ := by
    by_contra h0
    have hS0 : S₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hS0, mul_zero] at hS_eq'; omega
  set Φ : ℕ := ∑ a ∈ Finset.range g, (2 ^ S₀) ^ a * (q ^ K₀) ^ (g - 1 - a)
  have hΦ_gt1 : 1 < Φ := by
    have hsub : {0, 1} ⊆ Finset.range g := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; omega
    have hge := Finset.sum_le_sum_of_subset
      (f := fun a => (2 ^ S₀) ^ a * (q ^ K₀) ^ (g - 1 - a)) hsub
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hge
    have h0 : 1 ≤ (2 ^ S₀) ^ 0 * (q ^ K₀) ^ (g - 1 - 0) := by
      rw [pow_zero, one_mul]
      exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have h1 : 2 ≤ (2 ^ S₀) ^ 1 * (q ^ K₀) ^ (g - 1 - 1) := by
      have : 2 ≤ 2 ^ S₀ := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hS₀_pos
      have : 1 ≤ (q ^ K₀) ^ (g - 1 - 1) := Nat.pow_pos (Nat.pow_pos (by omega))
      nlinarith
    omega
  have hΦ_mul : ((2 : ℤ) ^ S₀ - (q : ℤ) ^ K₀) * (Φ : ℤ) = (2 : ℤ) ^ S - (q : ℤ) ^ K := by
    have hgeom : ∀ (n : ℕ) (x y : ℤ),
        (x - y) * ∑ a ∈ Finset.range n, x ^ a * y ^ (n - 1 - a) = x ^ n - y ^ n := by
      intro n x y
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : ∑ a ∈ Finset.range k, x ^ a * y ^ (k + 1 - 1 - a) =
            y * ∑ a ∈ Finset.range k, x ^ a * y ^ (k - 1 - a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_lt : a < k := Finset.mem_range.mp ha
          have hsub : k + 1 - 1 - a = (k - 1 - a) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hstep, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one, mul_add]
        have : (x - y) * (y * ∑ a ∈ Finset.range k, x ^ a * y ^ (k - 1 - a)) =
            y * ((x - y) * ∑ a ∈ Finset.range k, x ^ a * y ^ (k - 1 - a)) := by ring
        rw [this, ih, pow_succ, pow_succ]; ring
    have h1 := hgeom g ((2 : ℤ) ^ S₀) ((q : ℤ) ^ K₀)
    have hcast : (Φ : ℤ) = ∑ a ∈ Finset.range g, ((2 : ℤ) ^ S₀) ^ a * ((q : ℤ) ^ K₀) ^ (g - 1 - a) := by
      dsimp [Φ]; push_cast; rfl
    rw [hcast, h1, ← pow_mul, ← pow_mul, mul_comm S₀ g, mul_comm K₀ g, ← hS_eq', ← hK_eq]
  have hΦ_dvd_D : Φ ∣ Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) := by
    have hd : (Φ : ℤ) ∣ (2 : ℤ) ^ S - (q : ℤ) ^ K := ⟨(2 : ℤ) ^ S₀ - (q : ℤ) ^ K₀, by linarith⟩
    exact Int.natCast_dvd.mp hd
  have hQ0_eq : Q_carry q K (sturmWord K S) = Q_carry q K₀ (sturmWord K₀ S₀) * Φ := by
    unfold Q_carry
    have hblk : ∀ (n : ℕ) (f : ℕ → ℕ),
        ∑ j ∈ Finset.range (n * K₀), f j =
          ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range K₀, f (a * K₀ + b) := by
      intro n f
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    have hL : ∑ j : Fin K, q ^ (K - 1 - j.val) * 2 ^ prefSum (sturmWord K S) j.val =
        ∑ a ∈ Finset.range g, ∑ b ∈ Finset.range K₀,
          q ^ (K - 1 - (a * K₀ + b)) * 2 ^ prefSum (sturmWord K S) (a * K₀ + b) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => q ^ (K - 1 - j) * 2 ^ prefSum (sturmWord K S) j) K,
        hK_eq, hblk g]
    have hR : ∑ j : Fin K₀, q ^ (K₀ - 1 - j.val) * 2 ^ prefSum (sturmWord K₀ S₀) j.val =
        ∑ b ∈ Finset.range K₀, q ^ (K₀ - 1 - b) * 2 ^ prefSum (sturmWord K₀ S₀) b :=
      Fin.sum_univ_eq_sum_range (fun b => q ^ (K₀ - 1 - b) * 2 ^ prefSum (sturmWord K₀ S₀) b) K₀
    rw [hL, hR, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_lt : b < K₀ := Finset.mem_range.mp hb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_lt : a < g := Finset.mem_range.mp ha
    have hab_lt : a * K₀ + b < K := by
      rw [hK_eq]
      calc a * K₀ + b < a * K₀ + K₀ := by omega
        _ = (a + 1) * K₀ := by ring
        _ ≤ g * K₀ := Nat.mul_le_mul_right K₀ ha_lt
    rw [prefSum_sturmWord_eq K S (by omega) (a * K₀ + b) (le_of_lt hab_lt),
      prefSum_sturmWord_eq K₀ S₀ (by omega) b (le_of_lt hb_lt)]
    have hdiv_eq : ((a * K₀ + b) * S) / K = a * S₀ + (b * S₀) / K₀ := by
      rw [hK_eq, hS_eq']
      have hnum : (a * K₀ + b) * (g * S₀) = g * (a * K₀ * S₀ + b * S₀) := by ring
      rw [hnum, Nat.mul_div_mul_left _ _ hg_pos]
      have hnum2 : a * K₀ * S₀ + b * S₀ = (b * S₀) + K₀ * (a * S₀) := by ring
      rw [hnum2, Nat.add_mul_div_left _ _ (by omega)]; omega
    have hexp_q : K - 1 - (a * K₀ + b) = (K₀ - 1 - b) + K₀ * (g - 1 - a) := by
      have hb_eq : b + (K₀ - 1 - b) + 1 = K₀ := by omega
      have ha_eq : a * K₀ + K₀ * (g - 1 - a) + K₀ = g * K₀ := by
        have h1 : (g - 1 - a) + a + 1 = g := by omega
        calc a * K₀ + K₀ * (g - 1 - a) + K₀ = ((g - 1 - a) + a + 1) * K₀ := by ring
          _ = g * K₀ := by rw [h1]
      omega
    rw [hdiv_eq, hexp_q, pow_add, pow_add, pow_mul, pow_mul]
    ring
  have hΦ_dvd_Q0 : Φ ∣ Q_carry q K (sturmWord K S) := by rw [hQ0_eq]; exact dvd_mul_left _ _
  have hΦ_dvd_Q1 : Φ ∣ Q_carry q K w₁ := dvd_trans hΦ_dvd_D hdvd
  have hdiff := Q_carry_r1_diff q K S m σ w₁ hpert
  dsimp only at hdiff
  set Astar := min (prefSum w₁ m) (prefSum (sturmWord K S) m)
  have hΦ_dvd_diff : (Φ : ℤ) ∣ σ * (q : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by
    rw [← hdiff]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hΦ_dvd_Q1) (Int.natCast_dvd_natCast.mpr hΦ_dvd_Q0)
  have hΦ_dvd_mon : Φ ∣ q ^ (K - 1 - m) * 2 ^ Astar := by
    rcases hpert.2.2.1 with rfl | rfl
    · simp only [one_mul] at hΦ_dvd_diff; exact_mod_cast hΦ_dvd_diff
    · have : (Φ : ℤ) ∣ (q : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by
        have hneg := dvd_neg.mpr hΦ_dvd_diff
        convert hneg using 1; ring
      exact_mod_cast this
  have hcop := coprime_diff_two_pow_odd_pow_local q K S hq_odd (by omega) (by omega)
  have hΦ_cop2 : Nat.Coprime Φ 2 := Nat.Coprime.coprime_dvd_left hΦ_dvd_D hcop.1
  have hΦ_copq : Nat.Coprime Φ q := Nat.Coprime.coprime_dvd_left hΦ_dvd_D hcop.2
  have hΦ_cop_mon : Nat.Coprime Φ (q ^ (K - 1 - m) * 2 ^ Astar) :=
    (hΦ_copq.pow_right _).mul_right (hΦ_cop2.pow_right _)
  have hΦ1 : Φ = 1 := Nat.dvd_one.mp (hΦ_cop_mon.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hΦ_dvd_mon)
  omega

/-! ### Pillar 2, Theorem 2: Dual Bézout Valuation-Divisibility Bounds for `r = 1` -/

private lemma sturmWord_rot_Kv_is_plus1 (K S K_u S_u : ℕ)
    (hK : 2 ≤ K) (hS : K + 1 ≤ S) (hcop : Nat.Coprime K S)
    (hKu_pos : 1 ≤ K_u) (hKu_lt : K_u < K) (hBez : K_u * S = K * S_u + 1) :
    let K_v := K - K_u
    ∀ j : ℕ, j ≤ K →
      prefSum (rotWord K_u (sturmWord K S)) j =
        if j = K_v then prefSum (sturmWord K S) j + 1 else prefSum (sturmWord K S) j := by
  intro K_v j hj
  have hKu_inv : (K_u * S) % K = 1 := by
    rw [hBez, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hthm1 := (theorem_sturmian_prefix_rotation_and_monomial_gap K S K_u 3 hK hS hcop hKu_inv).1
  have hrot1 := hthm1 1 (by omega) j hj
  have hmod1 : (1 * K_u) % K = K_u := by rw [one_mul]; exact Nat.mod_eq_of_lt hKu_lt
  rw [hmod1] at hrot1
  rw [hrot1, prefSum_sturmWord_eq K S (by omega) j hj]
  have hSu_le : S_u ≤ S := by
    have : K * S_u < K * S := by nlinarith
    exact le_of_lt ((Nat.mul_lt_mul_left (by omega)).mp this)
  have hKv_bez : K_v * S + 1 = K * (S - S_u) := by
    have h1 : (K_v + K_u) * S = K * S := by rw [show K_v + K_u = K by omega]
    have h2 : K * (S - S_u) + K * S_u = K * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hSu_le]
    nlinarith
  split_ifs with hjeq
  · subst hjeq
    rw [hKv_bez, Nat.mul_div_cancel_left _ (by omega)]
    have hSv_pos : 1 ≤ S - S_u := by nlinarith
    have hdiv : (K_v * S) / K = S - S_u - 1 := by
      have hrew : K_v * S = K * (S - S_u - 1) + (K - 1) := by
        have : K * (S - S_u - 1) + K = K * (S - S_u) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hSv_pos]
        omega
      rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    omega
  · have hmod_ne : (j * S) % K ≠ K - 1 := by
      intro hmod
      have hdiv := Nat.div_add_mod (j * S) K
      have hmul1 : (j * S + 1) % K = 0 := by
        rw [show j * S + 1 = K * (j * S / K + 1) by
          rw [Nat.mul_add_one]; omega, Nat.mul_mod_right]
      by_cases hjK : j = K
      · subst hjK; rw [Nat.mul_mod_right] at hmod; omega
      · have hKv_mod : (K_v * S + 1) % K = 0 := by rw [hKv_bez, Nat.mul_mod_right]
        have hdvd_diff : K ∣ Int.natAbs (((j : ℤ) - (K_v : ℤ)) * (S : ℤ)) := by
          have h1 : (K : ℤ) ∣ (j : ℤ) * (S : ℤ) + 1 := by
            have : K ∣ j * S + 1 := Nat.dvd_of_mod_eq_zero hmul1
            exact_mod_cast this
          have h2 : (K : ℤ) ∣ (K_v : ℤ) * (S : ℤ) + 1 := by
            have : K ∣ K_v * S + 1 := Nat.dvd_of_mod_eq_zero hKv_mod
            exact_mod_cast this
          have hsub : (K : ℤ) ∣ ((j : ℤ) - (K_v : ℤ)) * (S : ℤ) := by
            have : ((j : ℤ) - (K_v : ℤ)) * (S : ℤ) = ((j : ℤ) * (S : ℤ) + 1) - ((K_v : ℤ) * (S : ℤ) + 1) := by ring
            rw [this]; exact dvd_sub h1 h2
          exact Int.natCast_dvd.mp hsub
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_diff
        have hK_dvd : K ∣ Int.natAbs ((j : ℤ) - (K_v : ℤ)) := hcop.dvd_of_dvd_mul_right hdvd_diff
        have hlt : Int.natAbs ((j : ℤ) - (K_v : ℤ)) < K := by omega
        have h0 : Int.natAbs ((j : ℤ) - (K_v : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hK_dvd hlt
        omega
    have hlt_mod : (j * S) % K + 1 < K := by
      have := Nat.mod_lt (j * S) (by omega : 0 < K); omega
    have hrew : j * S + 1 = K * (j * S / K) + ((j * S) % K + 1) := by
      have := Nat.div_add_mod (j * S) K; omega
    rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_mod, add_zero]

private lemma r1_perturb_m_ne_Kv (K S K_u S_u m : ℕ) (σ : ℤ) (w₁ : Fin K → ℕ)
    (hK : 2 ≤ K) (hS_lo : K + 1 ≤ S) (hS_hi : S ≤ 2 * K - 1) (hcop : Nat.Coprime K S)
    (hKu_pos : 1 ≤ K_u) (hKu_lt : K_u < K) (hBez : K_u * S = K * S_u + 1)
    (hpert : IsR1SturmPerturb K S w₁ m σ)
    (hne_rot : w₁ ≠ rotWord K_u (sturmWord K S)) :
    m ≠ K - K_u := by
  intro hm_eq
  set K_v := K - K_u
  have hKv_pos : 1 ≤ K_v := by omega
  have hKv_lt : K_v < K := by omega
  rcases hpert with ⟨hm1, hmK, hσ, hw1_pos, _, hne, hmeq⟩
  rcases hσ with rfl | rfl
  · apply hne_rot
    ext j
    have hps_all : ∀ t ≤ K, prefSum w₁ t = prefSum (rotWord K_u (sturmWord K S)) t := by
      intro t ht
      rw [sturmWord_rot_Kv_is_plus1 K S K_u S_u hK hS_lo hcop hKu_pos hKu_lt hBez t ht]
      split_ifs with hteq
      · have htm : t = m := by dsimp [K_v] at hm_eq; omega
        rw [htm]; omega
      · exact hne t ht (by dsimp [K_v] at hm_eq; omega)
    have h1 := prefSum_succ_eq w₁ j.val j.isLt
    have h2 := prefSum_succ_eq (rotWord K_u (sturmWord K S)) j.val j.isLt
    have ha := hps_all j.val (le_of_lt j.isLt)
    have hb := hps_all (j.val + 1) j.isLt
    have heq_j : (⟨j.val, j.isLt⟩ : Fin K) = j := Fin.eta j j.isLt
    rw [heq_j] at h1 h2
    omega
  · have hSu_le : S_u ≤ S := by
      have : K * S_u < K * S := by nlinarith
      exact le_of_lt ((Nat.mul_lt_mul_left (by omega)).mp this)
    set S_v := S - S_u
    have hKv_bez : K_v * S + 1 = K * S_v := by
      have h1 : (K_v + K_u) * S = K * S := by rw [show K_v + K_u = K by omega]
      have h2 : K * S_v + K * S_u = K * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hSu_le]
      nlinarith
    have hSv_ge2 : 2 ≤ S_v := by nlinarith
    have hA_Kv : prefSum (sturmWord K S) K_v = S_v - 1 := by
      rw [prefSum_sturmWord_eq K S (by omega) K_v (by omega)]
      have hrew : K_v * S = K * (S_v - 1) + (K - 1) := by
        have : K * (S_v - 1) + K = K * S_v := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        omega
      rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hA_Kv_m1 : prefSum (sturmWord K S) (K_v - 1) = S_v - 2 := by
      rw [prefSum_sturmWord_eq K S (by omega) (K_v - 1) (by omega)]
      have hrew : (K_v - 1) * S = K * (S_v - 2) + (2 * K - 1 - S) := by
        have h1 : (K_v - 1) * S + S = K_v * S := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hKv_pos]
        have h2 : K * (S_v - 2) + 2 * K = K * S_v := by
          rw [show K * (S_v - 2) + 2 * K = K * ((S_v - 2) + 2) by ring, Nat.sub_add_cancel hSv_ge2]
        omega
      rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hsucc := prefSum_succ_eq w₁ (K_v - 1) (by omega)
    rw [Nat.sub_add_cancel hKv_pos] at hsucc
    have hpre_eq := hne (K_v - 1) (by omega) (by omega)
    have hw_ge1 := hw1_pos ⟨K_v - 1, by omega⟩
    have hm_val : prefSum w₁ K_v = S_v - 2 := by
      rw [← hm_eq] at hA_Kv ⊢; omega
    omega

/-- **Pillar 2, Theorem 2 (Dual Bézout Valuation-Divisibility Bounds for `r = 1` Near-Sturmian Words).**
For `K ≥ 3`, `K + 1 ≤ S ≤ 2K - 1`, `3^K < 2^S`, `Nat.Coprime K S`, `K_u * S = K * S_u + 1`,
`K_v = K - K_u`, `S_v = S - S_u`, and ANY `r = 1` non-Sturmian perturbation `w₁` with
`(2^S - 3^K) ∣ Q_carry 3 K w₁`:
- Automatically `m ≠ K_v`;
- If `m < K_v`: `2^S - 3^K < 3 * 2^S_v` AND `(2:ℝ)^S_u < 3 / (1 - exp(-(S log 2 - K log 3)))`;
- If `K_v < m`: `2^S - 3^K < 4 * 2^S_u` AND `(2:ℝ)^S_v < 4 / (1 - exp(-(S log 2 - K log 3)))`. -/
theorem r1_bezout_valuation_bound
    (K S K_u S_u m : ℕ) (σ : ℤ) (w₁ : Fin K → ℕ)
    (hK : 3 ≤ K) (hS_lo : K + 1 ≤ S) (hS_hi : S ≤ 2 * K - 1) (hpos : 3 ^ K < 2 ^ S)
    (hcop : Nat.Coprime K S) (hKu_pos : 1 ≤ K_u) (hKu_lt : K_u < K)
    (hBez : K_u * S = K * S_u + 1)
    (hpert : IsR1SturmPerturb K S w₁ m σ)
    (hne_rot : w₁ ≠ rotWord K_u (sturmWord K S))
    (hdvd : (2 ^ S - 3 ^ K) ∣ Q_carry 3 K w₁) :
    let K_v := K - K_u
    let S_v := S - S_u
    let Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
    m ≠ K_v ∧
    (m < K_v → 2 ^ S - 3 ^ K < 3 * 2 ^ S_v ∧ (2 : ℝ) ^ S_u < 3 / (1 - Real.exp (-Λ))) ∧
    (K_v < m → 2 ^ S - 3 ^ K < 4 * 2 ^ S_u ∧ (2 : ℝ) ^ S_v < 4 / (1 - Real.exp (-Λ))) := by
  intro K_v S_v Λ
  have hm_ne : m ≠ K_v := r1_perturb_m_ne_Kv K S K_u S_u m σ w₁ (by omega) hS_lo hS_hi hcop
    hKu_pos hKu_lt hBez hpert hne_rot
  have hSu_pos : 1 ≤ S_u := by nlinarith
  have hSu_lt : S_u + 1 < S := by
    have : K * (S_u + 1) < K * S := by nlinarith
    exact (Nat.mul_lt_mul_left (by omega)).mp this
  have hSv_ge2 : 2 ≤ S_v := by omega
  have hKv_pos : 1 ≤ K_v := by omega
  have hKv_bez : K_v * S + 1 = K * S_v := by
    have h1 : (K_v + K_u) * S = K * S := by rw [show K_v + K_u = K by omega]
    have h2 : K * S_v + K * S_u = K * S := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith
  have hD_pos : 0 < 2 ^ S - 3 ^ K := by omega
  set D : ℕ := 2 ^ S - 3 ^ K
  have hDz : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    dsimp [D]; rw [Nat.cast_sub (le_of_lt hpos)]; push_cast; rfl
  rcases hdvd with ⟨x₀, hx₀⟩
  have hdiff := Q_carry_r1_diff 3 K S m σ w₁ hpert
  dsimp only at hdiff
  push_cast at hdiff
  set Astar := min (prefSum w₁ m) (prefSum (sturmWord K S) m)
  have hQ0_sub : (Q_carry 3 K (sturmWord K S) : ℤ) =
      (D : ℤ) * (x₀ : ℤ) - σ * (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by
    have hQ1z : (Q_carry 3 K w₁ : ℤ) = (D : ℤ) * (x₀ : ℤ) := by exact_mod_cast hx₀
    linarith [hdiff, hQ1z]
  have hthm2 := theorem_sturmian_exact_max_span_and_dual_bezout K S K_u S_u 3
    (by omega) hS_lo hcop hKu_pos hKu_lt hBez (by norm_num)
  have hbez_u := hthm2.2.1
  have hbez_v := hthm2.2.2
  push_cast at hbez_u hbez_v
  have hcop6 := coprime_diff_two_pow_odd_pow_local 3 K S ⟨1, by norm_num⟩ (by omega) (by omega)
  push_cast at hcop6
  have hD_abs : Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = D := by
    rw [← hDz, Int.natAbs_natCast]
  rw [hD_abs] at hcop6
  have h1mexp : 1 - Real.exp (-Λ) = (D : ℝ) / (2 : ℝ) ^ S := by
    dsimp [Λ]
    have hneg : -((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) =
        Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
    rw [hneg, Real.exp_log (by positivity), Nat.cast_sub (le_of_lt hpos)]
    push_cast; field_simp
  have hAstar_lo : m * S ≤ K * Astar + 2 * K - 1 := by
    have hps0 := prefSum_sturmWord_eq K S (by omega) m (le_of_lt hpert.2.1)
    have hdiv := Nat.div_add_mod (m * S) K
    have hmod := Nat.mod_lt (m * S) (by omega : 0 < K)
    have hA_ge : prefSum (sturmWord K S) m ≤ Astar + 1 := by
      dsimp [Astar]; rcases hpert.2.2.1 with h1 | h1 <;> have := hpert.2.2.2.2.2.2 <;> omega
    have hmul : K * (m * S / K) ≤ K * (Astar + 1) := by
      rw [← hps0]; exact Nat.mul_le_mul_left K hA_ge
    have hadd : K * (Astar + 1) + (K - 1) = K * Astar + 2 * K - 1 := by
      rw [Nat.mul_add_one]; omega
    omega
  refine ⟨hm_ne, ?_, ?_⟩
  · intro hm_lt
    set D_v : ℤ := (2 : ℤ) ^ S_v - (3 : ℤ) ^ K_v
    set N_v : ℤ := D_v * (x₀ : ℤ) - (Q_carry 3 K_v (prefixWord K_v (Nat.sub_le K K_u) (sturmWord K S)) : ℤ)
    have hNv_eq : (D : ℤ) * N_v =
        σ * D_v * (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar + (2 : ℤ) ^ (S_v - 1) * (3 : ℤ) ^ (K - 1) := by
      have h1 : (D : ℤ) * N_v =
          D_v * ((D : ℤ) * (x₀ : ℤ)) -
            ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (Q_carry 3 K_v (prefixWord K_v (Nat.sub_le K K_u) (sturmWord K S)) : ℤ) := by
        rw [← hDz]; dsimp [N_v]; ring
      have h2 : D_v * (Q_carry 3 K (sturmWord K S) : ℤ) -
          ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (Q_carry 3 K_v (prefixWord K_v (Nat.sub_le K K_u) (sturmWord K S)) : ℤ) =
          (2 : ℤ) ^ (S_v - 1) * (3 : ℤ) ^ (K - 1) := hbez_v
      linear_combination h1 + h2 - D_v * hQ0_sub
    have hAstar_le : Astar ≤ S_v - 2 := by
      have h1 : Astar ≤ prefSum (sturmWord K S) m := Nat.min_le_right _ _
      have h2 : prefSum (sturmWord K S) m ≤ prefSum (sturmWord K S) (K_v - 1) := by
        rw [prefSum_sturmWord_eq K S (by omega) m (by omega),
          prefSum_sturmWord_eq K S (by omega) (K_v - 1) (by omega)]
        exact Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      have h3 : prefSum (sturmWord K S) (K_v - 1) = S_v - 2 := by
        rw [prefSum_sturmWord_eq K S (by omega) (K_v - 1) (by omega)]
        have hrew : (K_v - 1) * S = K * (S_v - 2) + (2 * K - 1 - S) := by
          have ha : (K_v - 1) * S + S = K_v * S := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hKv_pos]
          have hb : K * (S_v - 2) + 2 * K = K * S_v := by
            rw [show K * (S_v - 2) + 2 * K = K * ((S_v - 2) + 2) by ring, Nat.sub_add_cancel hSv_ge2]
          omega
        rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      omega
    have hm1 : 1 ≤ m := hpert.1
    have hfac_eq : (D : ℤ) * N_v =
        (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar *
          (σ * D_v + (2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m) := by
      have h2split : (2 : ℤ) ^ Astar * (2 : ℤ) ^ (S_v - 1 - Astar) = (2 : ℤ) ^ (S_v - 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h3split : (3 : ℤ) ^ (K - 1 - m) * (3 : ℤ) ^ m = (3 : ℤ) ^ (K - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hNv_eq, ← h2split, ← h3split]; ring
    have hfactor_ne0 : σ * D_v + (2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m ≠ 0 := by
      intro h0
      have h3_dvd : (3 : ℤ) ∣ σ * D_v := by
        have : σ * D_v = -((2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m) := by linarith
        rw [this]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
      have h3_dvd_Dv : (3 : ℤ) ∣ D_v := by
        rcases hpert.2.2.1 with rfl | rfl
        · simpa using h3_dvd
        · have hneg : -1 * D_v = -D_v := by ring
          rw [hneg] at h3_dvd; exact dvd_neg.mp h3_dvd
      have h3_dvd_2Sv : (3 : ℤ) ∣ (2 : ℤ) ^ S_v := by
        have : (2 : ℤ) ^ S_v = D_v + (3 : ℤ) ^ K_v := by dsimp [D_v]; ring
        rw [this]; exact dvd_add h3_dvd_Dv (dvd_pow_self _ (by omega))
      have hnat : 3 ∣ 2 ^ S_v := by exact_mod_cast h3_dvd_2Sv
      have hcop32 : Nat.Coprime 3 (2 ^ S_v) := (by decide : Nat.Coprime 3 2).pow_right S_v
      have := Nat.dvd_one.mp (hcop32.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hnat)
      omega
    have hNv_ne0 : N_v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfac_eq
      have hpos_f : (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar ≠ 0 := by positivity
      exact hfactor_ne0 ((mul_eq_zero.mp hfac_eq.symm).resolve_left hpos_f)
    have hdvd_Nv : (3 ^ (K - 1 - m) * 2 ^ Astar) ∣ Int.natAbs N_v := by
      have h1 : ((3 ^ (K - 1 - m) * 2 ^ Astar : ℕ) : ℤ) ∣ (D : ℤ) * N_v := by
        rw [hfac_eq]; push_cast; exact dvd_mul_right _ _
      have hnat : (3 ^ (K - 1 - m) * 2 ^ Astar) ∣ D * Int.natAbs N_v := by
        have h2 := Int.natCast_dvd.mp h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
      have hcop_m : Nat.Coprime (3 ^ (K - 1 - m) * 2 ^ Astar) D :=
        ((hcop6.2.symm.pow_left _).mul_left (hcop6.1.symm.pow_left _))
      exact hcop_m.dvd_of_dvd_mul_left hnat
    have hNv_ge : 3 ^ (K - 1 - m) * 2 ^ Astar ≤ Int.natAbs N_v :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hNv_ne0) hdvd_Nv
    have hD_le_sum : D ≤ Int.natAbs D_v + 2 ^ (S_v - 1 - Astar) * 3 ^ m := by
      have hmul_le : D * (3 ^ (K - 1 - m) * 2 ^ Astar) ≤
          (3 ^ (K - 1 - m) * 2 ^ Astar) * Int.natAbs (σ * D_v + (2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m) := by
        have h1 : D * (3 ^ (K - 1 - m) * 2 ^ Astar) ≤ D * Int.natAbs N_v :=
          Nat.mul_le_mul_left D hNv_ge
        have h2 : D * Int.natAbs N_v =
            (3 ^ (K - 1 - m) * 2 ^ Astar) * Int.natAbs (σ * D_v + (2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m) := by
          have := congrArg Int.natAbs hfac_eq
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul] at this
          simpa [Int.natAbs_pow] using this
        omega
      have hpos_m : 0 < 3 ^ (K - 1 - m) * 2 ^ Astar := by positivity
      have hD_le_abs : D ≤ Int.natAbs (σ * D_v + (2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m) :=
        Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact hmul_le) hpos_m
      have htri := Int.natAbs_add_le (σ * D_v) ((2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m)
      have hsig : Int.natAbs (σ * D_v) = Int.natAbs D_v := by
        rw [Int.natAbs_mul]; rcases hpert.2.2.1 with rfl | rfl <;> simp
      have hmon : Int.natAbs ((2 : ℤ) ^ (S_v - 1 - Astar) * (3 : ℤ) ^ m) = 2 ^ (S_v - 1 - Astar) * 3 ^ m := by
        rw [Int.natAbs_mul]; simp
      omega
    have hDv_pos : 3 ^ K_v < 2 ^ S_v := by
      have hpowK : (3 ^ K_v) ^ K < (2 ^ S_v) ^ K := by
        rw [← pow_mul, ← pow_mul, mul_comm K_v K, mul_comm S_v K, ← hKv_bez]
        calc 3 ^ (K * K_v) = (3 ^ K) ^ K_v := by rw [pow_mul]
          _ < (2 ^ S) ^ K_v := Nat.pow_lt_pow_left hpos (by omega)
          _ = 2 ^ (K_v * S) := by rw [← pow_mul, mul_comm]
          _ < 2 ^ (K_v * S + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      exact (Nat.pow_lt_pow_iff_left (by omega : K ≠ 0)).mp hpowK
    have hDv_lt : Int.natAbs D_v < 2 ^ S_v := by
      have : D_v = ((2 ^ S_v - 3 ^ K_v : ℕ) : ℤ) := by
        dsimp [D_v]; rw [Nat.cast_sub (le_of_lt hDv_pos)]; push_cast; rfl
      rw [this, Int.natAbs_natCast]
      have : 0 < 3 ^ K_v := by positivity
      omega
    have hterm2_lt : 2 ^ (S_v - 1 - Astar) * 3 ^ m < 2 * 2 ^ S_v := by
      have hpowK : (2 ^ (S_v - 1 - Astar) * 3 ^ m) ^ K < (2 * 2 ^ S_v) ^ K := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m K]
        have h3lt : (3 ^ K) ^ m < (2 ^ S) ^ m := Nat.pow_lt_pow_left hpos (by omega)
        rw [← pow_mul, ← pow_mul, mul_comm S m] at h3lt
        calc 2 ^ ((S_v - 1 - Astar) * K) * 3 ^ (K * m)
            < 2 ^ ((S_v - 1 - Astar) * K) * 2 ^ (m * S) :=
              Nat.mul_lt_mul_of_pos_left h3lt (by positivity)
          _ = 2 ^ ((S_v - 1 - Astar) * K + m * S) := by rw [← pow_add]
          _ ≤ 2 ^ ((S_v + 1) * K) := by
              apply Nat.pow_le_pow_right (by norm_num)
              have hsub_mul : (S_v - 1 - Astar) * K + (Astar + 1) * K = S_v * K := by
                rw [← Nat.add_mul, show S_v - 1 - Astar + (Astar + 1) = S_v by omega]
              have hA2 : m * S ≤ (Astar + 1) * K + K := by
                rw [Nat.add_one_mul, mul_comm Astar K]; omega
              have hS1 : (S_v + 1) * K = S_v * K + K := Nat.add_one_mul S_v K
              omega
          _ = (2 * 2 ^ S_v) ^ K := by rw [pow_mul, mul_comm 2, ← pow_succ]
      exact (Nat.pow_lt_pow_iff_left (by omega : K ≠ 0)).mp hpowK
    have hD_lt : D < 3 * 2 ^ S_v := by omega
    refine ⟨hD_lt, ?_⟩
    rw [h1mexp, div_div_eq_mul_div, lt_div_iff₀ (by exact_mod_cast hD_pos)]
    have hS_add : S_u + S_v = S := by omega
    have hD_ltR : (D : ℝ) < 3 * (2 : ℝ) ^ S_v := by exact_mod_cast hD_lt
    calc (2 : ℝ) ^ S_u * (D : ℝ) < (2 : ℝ) ^ S_u * (3 * (2 : ℝ) ^ S_v) :=
          mul_lt_mul_of_pos_left hD_ltR (by positivity)
      _ = 3 * ((2 : ℝ) ^ S_u * (2 : ℝ) ^ S_v) := by ring
      _ = 3 * (2 : ℝ) ^ S := by rw [← pow_add, hS_add]
  · intro hm_gt
    set D_u : ℤ := (2 : ℤ) ^ S_u - (3 : ℤ) ^ K_u
    set N_u : ℤ := (Q_carry 3 K_u (prefixWord K_u (le_of_lt hKu_lt) (sturmWord K S)) : ℤ) - D_u * (x₀ : ℤ)
    have hNu_eq : (D : ℤ) * N_u =
        (2 : ℤ) ^ (S - 1) * (3 : ℤ) ^ (K_u - 1) - σ * D_u * (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by
      have h1 : (D : ℤ) * N_u =
          ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (Q_carry 3 K_u (prefixWord K_u (le_of_lt hKu_lt) (sturmWord K S)) : ℤ) -
            D_u * ((D : ℤ) * (x₀ : ℤ)) := by
        rw [← hDz]; dsimp [N_u]; ring
      have h2 : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (Q_carry 3 K_u (prefixWord K_u (le_of_lt hKu_lt) (sturmWord K S)) : ℤ) -
          D_u * (Q_carry 3 K (sturmWord K S) : ℤ) =
          (2 : ℤ) ^ (S - 1) * (3 : ℤ) ^ (K_u - 1) := hbez_u
      linear_combination h1 + h2 + D_u * hQ0_sub
    have hm_lt_K : m < K := hpert.2.1
    have hAstar_le : Astar ≤ S - 2 := by
      have h1 : Astar ≤ prefSum (sturmWord K S) m := Nat.min_le_right _ _
      have h2 : prefSum (sturmWord K S) m ≤ prefSum (sturmWord K S) (K - 1) := by
        rw [prefSum_sturmWord_eq K S (by omega) m (by omega),
          prefSum_sturmWord_eq K S (by omega) (K - 1) (by omega)]
        exact Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      have h3 : prefSum (sturmWord K S) (K - 1) = S - 2 := by
        rw [prefSum_sturmWord_eq K S (by omega) (K - 1) (by omega)]
        have hrew : (K - 1) * S = K * (S - 2) + (2 * K - S) := by
          have ha : (K - 1) * S + S = K * S := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          have hb : K * (S - 2) + 2 * K = K * S := by
            rw [show K * (S - 2) + 2 * K = K * ((S - 2) + 2) by ring, Nat.sub_add_cancel (by omega)]
          omega
        rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      omega
    have hmK_lt : K - 1 - m < K_u - 1 := by omega
    have hfac_eq : (D : ℤ) * N_u =
        (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar *
          ((2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v) - σ * D_u) := by
      have h2split : (2 : ℤ) ^ Astar * (2 : ℤ) ^ (S - 1 - Astar) = (2 : ℤ) ^ (S - 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h3split : (3 : ℤ) ^ (K - 1 - m) * (3 : ℤ) ^ (m - K_v) = (3 : ℤ) ^ (K_u - 1) := by
        rw [← pow_add, show K - 1 - m + (m - K_v) = K_u - 1 by omega]
      rw [hNu_eq, ← h2split, ← h3split]; ring
    have hfactor_ne0 : (2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v) - σ * D_u ≠ 0 := by
      intro h0
      have h2_dvd : (2 : ℤ) ∣ σ * D_u := by
        have : σ * D_u = (2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v) := by linarith
        rw [this]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have h2_dvd_Du : (2 : ℤ) ∣ D_u := by
        rcases hpert.2.2.1 with rfl | rfl
        · simpa using h2_dvd
        · have hneg : -1 * D_u = -D_u := by ring
          rw [hneg] at h2_dvd; exact dvd_neg.mp h2_dvd
      have h2_dvd_3Ku : (2 : ℤ) ∣ (3 : ℤ) ^ K_u := by
        have : (3 : ℤ) ^ K_u = (2 : ℤ) ^ S_u - D_u := by dsimp [D_u]; ring
        rw [this]; exact dvd_sub (dvd_pow_self _ (by omega)) h2_dvd_Du
      have hnat : 2 ∣ 3 ^ K_u := by exact_mod_cast h2_dvd_3Ku
      have hcop23 : Nat.Coprime 2 (3 ^ K_u) := (by decide : Nat.Coprime 2 3).pow_right K_u
      have := Nat.dvd_one.mp (hcop23.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hnat)
      omega
    have hNu_ne0 : N_u ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfac_eq
      have hpos_f : (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar ≠ 0 := by positivity
      exact hfactor_ne0 ((mul_eq_zero.mp hfac_eq.symm).resolve_left hpos_f)
    have hdvd_Nu : (3 ^ (K - 1 - m) * 2 ^ Astar) ∣ Int.natAbs N_u := by
      have h1 : ((3 ^ (K - 1 - m) * 2 ^ Astar : ℕ) : ℤ) ∣ (D : ℤ) * N_u := by
        rw [hfac_eq]; push_cast; exact dvd_mul_right _ _
      have hnat : (3 ^ (K - 1 - m) * 2 ^ Astar) ∣ D * Int.natAbs N_u := by
        have h2 := Int.natCast_dvd.mp h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
      have hcop_m : Nat.Coprime (3 ^ (K - 1 - m) * 2 ^ Astar) D :=
        ((hcop6.2.symm.pow_left _).mul_left (hcop6.1.symm.pow_left _))
      exact hcop_m.dvd_of_dvd_mul_left hnat
    have hNu_ge : 3 ^ (K - 1 - m) * 2 ^ Astar ≤ Int.natAbs N_u :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hNu_ne0) hdvd_Nu
    have hD_le_sum : D ≤ 2 ^ (S - 1 - Astar) * 3 ^ (m - K_v) + Int.natAbs D_u := by
      have hmul_le : D * (3 ^ (K - 1 - m) * 2 ^ Astar) ≤
          (3 ^ (K - 1 - m) * 2 ^ Astar) * Int.natAbs ((2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v) - σ * D_u) := by
        have h1 : D * (3 ^ (K - 1 - m) * 2 ^ Astar) ≤ D * Int.natAbs N_u :=
          Nat.mul_le_mul_left D hNu_ge
        have h2 : D * Int.natAbs N_u =
            (3 ^ (K - 1 - m) * 2 ^ Astar) * Int.natAbs ((2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v) - σ * D_u) := by
          have := congrArg Int.natAbs hfac_eq
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul] at this
          simpa [Int.natAbs_pow] using this
        omega
      have hpos_m : 0 < 3 ^ (K - 1 - m) * 2 ^ Astar := by positivity
      have hD_le_abs : D ≤ Int.natAbs ((2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v) - σ * D_u) :=
        Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact hmul_le) hpos_m
      have htri := Int.natAbs_sub_le ((2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v)) (σ * D_u)
      have hsig : Int.natAbs (σ * D_u) = Int.natAbs D_u := by
        rw [Int.natAbs_mul]; rcases hpert.2.2.1 with rfl | rfl <;> simp
      have hmon : Int.natAbs ((2 : ℤ) ^ (S - 1 - Astar) * (3 : ℤ) ^ (m - K_v)) =
          2 ^ (S - 1 - Astar) * 3 ^ (m - K_v) := by
        rw [Int.natAbs_mul]; simp
      omega
    have hDu_lt : Int.natAbs D_u < 2 ^ S_u := by
      have h3lt : 3 ^ K_u < 2 * 2 ^ S_u := by
        have hpowK : (3 ^ K_u) ^ K < (2 * 2 ^ S_u) ^ K := by
          rw [← pow_mul, mul_comm K_u K, pow_mul]
          calc (3 ^ K) ^ K_u < (2 ^ S) ^ K_u := Nat.pow_lt_pow_left hpos (by omega)
            _ = 2 ^ (K_u * S) := by rw [← pow_mul, mul_comm]
            _ = 2 ^ (K * S_u + 1) := by rw [hBez]
            _ < 2 ^ (K * (S_u + 1)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
            _ = (2 * 2 ^ S_u) ^ K := by rw [mul_comm K, pow_mul, mul_comm 2, ← pow_succ]
        exact (Nat.pow_lt_pow_iff_left (by omega : K ≠ 0)).mp hpowK
      by_cases hcmp : 3 ^ K_u ≤ 2 ^ S_u
      · have : D_u = ((2 ^ S_u - 3 ^ K_u : ℕ) : ℤ) := by
          dsimp [D_u]; rw [Nat.cast_sub hcmp]; push_cast; rfl
        rw [this, Int.natAbs_natCast]
        have : 0 < 3 ^ K_u := by positivity
        omega
      · have : -D_u = ((3 ^ K_u - 2 ^ S_u : ℕ) : ℤ) := by
          dsimp [D_u]; rw [Nat.cast_sub (by omega : 2 ^ S_u ≤ 3 ^ K_u)]; push_cast; ring
        rw [← Int.natAbs_neg, this, Int.natAbs_natCast]
        omega
    have hterm1_lt : 2 ^ (S - 1 - Astar) * 3 ^ (m - K_v) < 2 * 2 ^ S_u := by
      have hpowK : (2 ^ (S - 1 - Astar) * 3 ^ (m - K_v)) ^ K < (2 * 2 ^ S_u) ^ K := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m - K_v) K]
        have h3lt : (3 ^ K) ^ (m - K_v) < (2 ^ S) ^ (m - K_v) :=
          Nat.pow_lt_pow_left hpos (by omega)
        rw [← pow_mul, ← pow_mul, mul_comm S (m - K_v)] at h3lt
        calc 2 ^ ((S - 1 - Astar) * K) * 3 ^ (K * (m - K_v))
            < 2 ^ ((S - 1 - Astar) * K) * 2 ^ ((m - K_v) * S) :=
              Nat.mul_lt_mul_of_pos_left h3lt (by positivity)
          _ = 2 ^ ((S - 1 - Astar) * K + (m - K_v) * S) := by rw [← pow_add]
          _ ≤ 2 ^ ((S_u + 1) * K) := by
              apply Nat.pow_le_pow_right (by norm_num)
              have hsub_mul : (S - 1 - Astar) * K + (Astar + 1) * K = S * K := by
                rw [← Nat.add_mul, show S - 1 - Astar + (Astar + 1) = S by omega]
              have hmv_mul : (m - K_v) * S + K_v * S = m * S := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have hS_mul : S * K = S_u * K + S_v * K := by
                rw [← Nat.add_mul, show S_u + S_v = S by omega]
              have hKv_mul : K_v * S + 1 = S_v * K := by rw [mul_comm S_v K]; exact hKv_bez
              have hA2 : m * S ≤ (Astar + 1) * K + K - 1 := by
                rw [Nat.add_one_mul, mul_comm Astar K]; omega
              have hSu1 : (S_u + 1) * K = S_u * K + K := Nat.add_one_mul S_u K
              omega
          _ = (2 * 2 ^ S_u) ^ K := by rw [pow_mul, mul_comm 2, ← pow_succ]
      exact (Nat.pow_lt_pow_iff_left (by omega : K ≠ 0)).mp hpowK
    have hD_lt : D < 4 * 2 ^ S_u := by omega
    refine ⟨hD_lt, ?_⟩
    rw [h1mexp, div_div_eq_mul_div, lt_div_iff₀ (by exact_mod_cast hD_pos)]
    have hS_add : S_u + S_v = S := by omega
    have hD_ltR : (D : ℝ) < 4 * (2 : ℝ) ^ S_u := by exact_mod_cast hD_lt
    calc (2 : ℝ) ^ S_v * (D : ℝ) < (2 : ℝ) ^ S_v * (4 * (2 : ℝ) ^ S_u) :=
          mul_lt_mul_of_pos_left hD_ltR (by positivity)
      _ = 4 * ((2 : ℝ) ^ S_u * (2 : ℝ) ^ S_v) := by ring
      _ = 4 * (2 : ℝ) ^ S := by rw [← pow_add, hS_add]

/-! ### High-Precision `log 2` & `log 3` Brackets + Determinant Bootstrap for Pillar 2 Theorem 3 -/

private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) < Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) <
      (∑ k ∈ Finset.range N, 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) := by
  let S : ℝ → ℝ := fun u => ∑ k ∈ Finset.range N, 2 * u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - S u
  have hS_deriv : ∀ u : ℝ, HasDerivAt S (∑ k ∈ Finset.range N, 2 * u ^ (2 * k)) u := by
    intro u
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt (fun s : ℝ => 2 * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (2 * u ^ (2 * k)) u := by
      intro k _
      have h1 : HasDerivAt (fun s : ℝ => s ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) u := by
        simpa using hasDerivAt_pow (2 * k + 1) u
      have h2 := (h1.const_mul 2).div_const (2 * (k : ℝ) + 1)
      convert h2 using 1
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    simpa [S] using HasDerivAt.fun_sum hterm
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * u ^ (2 * N) / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hu2 : 0 < 1 + u := by linarith [hu.1]
    have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - u ^ 2)) u := by
      have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 u := (hasDerivAt_id u).const_add 1
      have hb : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) u := by
        have h' : HasDerivAt (fun s : ℝ => (1 : ℝ) + (-1 : ℝ) * s) (-1) u := by
          simpa [mul_one] using ((hasDerivAt_id u).const_mul (-1 : ℝ)).const_add 1
        convert h' using 1; ext s; ring
      have hdiv := ha.div hb hu1.ne'
      have hq : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)))
          ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2 / ((1 + u) / (1 - u))) u :=
        hdiv.log (div_pos hu2 hu1).ne'
      convert hq using 1
      have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [hu1.ne', hu2.ne', hne]; ring
    have hsub := hlog.sub (hS_deriv u)
    convert hsub using 1
    have hgeom : (∑ k ∈ Finset.range N, (u ^ 2) ^ k) * (1 - u ^ 2) = 1 - (u ^ 2) ^ N := by
      have := geom_sum_mul_neg (u ^ 2) N
      linarith
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hsum_eq : ∑ k ∈ Finset.range N, 2 * u ^ (2 * k) = 2 * ∑ k ∈ Finset.range N, (u ^ 2) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    rw [hsum_eq, div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne, mul_assoc, hgeom, ← pow_mul]
    ring
  have hf0 : f 0 = 0 := by dsimp [f, S]; simp
  have hlo : 0 < f t := by
    have hmono : StrictMonoOn f (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) t := ⟨hu.1.le, hu.2.le⟩
        rw [(hf_deriv u hu_mem).deriv]
        have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hup : 0 < u ^ (2 * N) := pow_pos hu.1 _
        positivity
    rw [← hf0]
    exact hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  have hhi : f t < 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) := by
    let g : ℝ → ℝ := fun u => 2 * u ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) - f u
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hf0]; simp
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (2 * u ^ (2 * N) / (1 - t ^ 2) - 2 * u ^ (2 * N) / (1 - u ^ 2)) u := by
      intro u hu
      have h1 : HasDerivAt (fun s : ℝ => s ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * u ^ (2 * N)) u := by
        simpa using hasDerivAt_pow (2 * N + 1) u
      have h2 := (h1.const_mul 2).div_const ((2 * (N : ℝ) + 1) * (1 - t ^ 2))
      have h2' : HasDerivAt (fun s : ℝ => 2 * s ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)))
          (2 * u ^ (2 * N) / (1 - t ^ 2)) u := by
        convert h2 using 1
        have hne1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        have hne2 : 1 - t ^ 2 ≠ 0 := by nlinarith
        push_cast; field_simp [hne1, hne2]
      exact h2'.sub (hf_deriv u hu)
    have hmono : StrictMonoOn g (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) t := ⟨hu.1.le, hu.2.le⟩
        rw [(hg_deriv u hu_mem).deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hlt : 1 - t ^ 2 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hup : 0 < 2 * u ^ (2 * N) := by have := pow_pos hu.1 (2 * N); positivity
        exact sub_pos.mpr (div_lt_div_of_pos_left hup h1t hlt)
    have hgt : g 0 < g t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
    rw [hg0] at hgt
    dsimp [g] at hgt; linarith
  dsimp [f, S] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private def logSeriesQ (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => logSeriesQ t k + 2 * t ^ (2 * k + 1) / (2 * (k : ℚ) + 1)

private lemma logSeriesQ_cast (t : ℚ) (N : ℕ) :
    (logSeriesQ t N : ℝ) = ∑ k ∈ Finset.range N, 2 * (t : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
  induction N with
  | zero => simp [logSeriesQ]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [logSeriesQ]
    push_cast
    rfl

private theorem check_log_series_Q :
    (69314718055994 / 100000000000000 : ℚ) ≤ logSeriesQ (1 / 3) 15 ∧
    logSeriesQ (1 / 3) 15 + 2 * (1 / 3 : ℚ) ^ 31 / (31 * (1 - (1 / 3 : ℚ) ^ 2)) ≤
      (69314718055995 / 100000000000000 : ℚ) ∧
    (40546510810816 / 100000000000000 : ℚ) ≤ logSeriesQ (1 / 5) 11 ∧
    logSeriesQ (1 / 5) 11 + 2 * (1 / 5 : ℚ) ^ 23 / (23 * (1 - (1 / 5 : ℚ) ^ 2)) ≤
      (40546510810817 / 100000000000000 : ℚ) := by
  norm_num [logSeriesQ]

private lemma log2_hi_prec :
    (69314718055994 / 100000000000000 : ℝ) < Real.log 2 ∧
    Real.log 2 < (69314718055995 / 100000000000000 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (t := ((1 / 3 : ℚ) : ℝ)) (by norm_num) (by norm_num) 15
  have harg : ((1 + ((1 / 3 : ℚ) : ℝ)) / (1 - ((1 / 3 : ℚ) : ℝ))) = 2 := by norm_num
  rw [harg, ← logSeriesQ_cast] at h
  have hlo : (69314718055994 / 100000000000000 : ℝ) ≤ (logSeriesQ (1 / 3) 15 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q.1
    push_cast at hq; exact hq
  have hhi : (logSeriesQ (1 / 3) 15 : ℝ) +
      2 * ((1 / 3 : ℚ) : ℝ) ^ (2 * 15 + 1) / ((2 * (15 : ℝ) + 1) * (1 - ((1 / 3 : ℚ) : ℝ) ^ 2)) ≤
      (69314718055995 / 100000000000000 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q.2.1
    push_cast at hq
    simpa [show (2 * 15 + 1 : ℕ) = 31 by norm_num, show 2 * (15 : ℝ) + 1 = 31 by norm_num] using hq
  exact ⟨lt_of_le_of_lt hlo h.1, lt_of_lt_of_le h.2 hhi⟩

private lemma log3_hi_prec :
    (109861228866810 / 100000000000000 : ℝ) < Real.log 3 ∧
    Real.log 3 < (109861228866812 / 100000000000000 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (t := ((1 / 5 : ℚ) : ℝ)) (by norm_num) (by norm_num) 11
  have harg : ((1 + ((1 / 5 : ℚ) : ℝ)) / (1 - ((1 / 5 : ℚ) : ℝ))) = 3 / 2 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num), ← logSeriesQ_cast] at h
  have hlo : (40546510810816 / 100000000000000 : ℝ) ≤ (logSeriesQ (1 / 5) 11 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q.2.2.1
    push_cast at hq; exact hq
  have hhi : (logSeriesQ (1 / 5) 11 : ℝ) +
      2 * ((1 / 5 : ℚ) : ℝ) ^ (2 * 11 + 1) / ((2 * (11 : ℝ) + 1) * (1 - ((1 / 5 : ℚ) : ℝ) ^ 2)) ≤
      (40546510810817 / 100000000000000 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q.2.2.2
    push_cast at hq
    simpa [show (2 * 11 + 1 : ℕ) = 23 by norm_num, show 2 * (11 : ℝ) + 1 = 23 by norm_num] using hq
  have ⟨hl2_lo, hl2_hi⟩ := log2_hi_prec
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma linear_form_lower_of_convergent (q p K S : ℕ) {eps : ℝ}
    (hne : K * p ≠ S * q)
    (heps : |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| ≤ eps) :
    Real.log 2 - (K : ℝ) * eps ≤ (q : ℝ) * |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  have hint_ne : (K : ℤ) * (p : ℤ) - (S : ℤ) * (q : ℤ) ≠ 0 := by
    intro h0; apply hne; omega
  have hge1 : (1 : ℝ) ≤ |(K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)| := by
    have h1 : (1 : ℕ) ≤ Int.natAbs ((K : ℤ) * (p : ℤ) - (S : ℤ) * (q : ℤ)) :=
      Int.natAbs_pos.mpr hint_ne
    have hcast : ((Int.natAbs ((K : ℤ) * (p : ℤ) - (S : ℤ) * (q : ℤ)) : ℕ) : ℝ) =
        |(K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [← hcast]; exact_mod_cast h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hid : ((K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)) * Real.log 2 =
      (K : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) -
        (q : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by ring
  have htri : Real.log 2 ≤
      (K : ℝ) * |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| +
        (q : ℝ) * |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
    calc Real.log 2 ≤ |(K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)| * Real.log 2 := by nlinarith
      _ = |((K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)) * Real.log 2| := by
          rw [abs_mul, abs_of_pos hlog2]
      _ = |(K : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) -
            (q : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)| := by rw [hid]
      _ ≤ |(K : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3)| +
            |(q : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)| := abs_sub _ _
      _ = (K : ℝ) * |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| +
            (q : ℝ) * |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
          simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
  have hKeps : (K : ℝ) * |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| ≤ (K : ℝ) * eps :=
    mul_le_mul_of_nonneg_left heps (Nat.cast_nonneg K)
  linarith

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have h1 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith)
  have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

private lemma one_sub_exp_neg_ge_half_of_ge1 {x : ℝ} (hx1 : 1 ≤ x) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-x) := by
  have h1 := one_sub_exp_neg_ge_half (x := 1) (by norm_num) le_rfl
  have h2 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Master Rhin/Baker exponent bound in log-space (zero large-power arithmetic!):
if `(3:ℝ)^k < 12 * 10^176 * K^(46/5)` and `K ≤ 2 * 10^176 * k^(51/5)`, then `k < 4700`! -/
private lemma rhin_cutoff_lt_4700 {k K : ℕ} (hk1 : 1 ≤ k) (hK1 : 1 ≤ K)
    (h1 : (3 : ℝ) ^ k < 12 * (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ))
    (h2 : (K : ℝ) ≤ 2 * (10 : ℝ) ^ 176 * (k : ℝ) ^ (51 / 5 : ℝ)) :
    k < 4700 := by
  by_contra hge
  have hk_ge : 4700 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (176 : ℕ) := pow_pos (by norm_num) 176
  have hlog2_hi : Real.log 2 < 7 / 10 := by linarith [log2_hi_prec.2]
  have hlog3_lo : (1098 / 1000 : ℝ) < Real.log 3 := by linarith [log3_hi_prec.1]
  have hlog3_hi : Real.log 3 < 11 / 10 := by linarith [log3_hi_prec.2]
  have hlog10_hi : Real.log 10 < 231 / 100 := by
    have hpow : (10 : ℝ) ^ 10 < (3 : ℝ) ^ 21 := by norm_num
    have h := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith [log3_hi_prec.2]
  have hlog12_hi : Real.log 12 < 5 / 2 := by
    have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; linarith
  have hlogK : Real.log (K : ℝ) ≤ Real.log 2 + 176 * Real.log 10 + (51 / 5 : ℝ) * Real.log (k : ℝ) := by
    have h := Real.log_le_log hK_pos h2
    rw [Real.log_mul (mul_pos (by norm_num) h10_pos).ne' (Real.rpow_pos_of_pos hk_pos _).ne',
      Real.log_mul (by norm_num) h10_pos.ne', Real.log_pow, Real.log_rpow hk_pos] at h
    push_cast at h; exact h
  have hlog3k : (k : ℝ) * Real.log 3 <
      Real.log 12 + 176 * Real.log 10 + (46 / 5 : ℝ) * Real.log (K : ℝ) := by
    have h := Real.log_lt_log (pow_pos (by norm_num) k) h1
    rw [Real.log_pow, Real.log_mul (mul_pos (by norm_num) h10_pos).ne' (Real.rpow_pos_of_pos hK_pos _).ne',
      Real.log_mul (by norm_num) h10_pos.ne', Real.log_pow, Real.log_rpow hK_pos] at h
    push_cast at h; exact h
  have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) / 4700 + 85 / 10 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 4700 by positivity)
    rw [Real.log_div hk_pos.ne' (by norm_num)] at h
    have h4700 : Real.log 4700 < 9 := by
      have hpow : (4700 : ℝ) < (3 : ℝ) ^ 8 := by norm_num
      have hl := Real.log_lt_log (by norm_num) hpow
      rw [Real.log_pow] at hl; push_cast at hl; linarith
    linarith
  have hkR : (4700 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  nlinarith

/-- Pure-`Nat` closed-form check for ALL coprime `(K, S)` with `3 ≤ K ≤ 18`, `K + 1 ≤ S ≤ 2K - 1`,
`3^K < 2^S`: ZERO `r = 1` non-Sturmian perturbations have `(2^S - 3^K) ∣ Q_carry 3 K w₁`! -/
private def checkSmallR1Case (K S : ℕ) : Bool :=
  if Nat.gcd K S ≠ 1 ∨ 2 ^ S ≤ 3 ^ K then true
  else
    let D := 2 ^ S - 3 ^ K
    let Q0 := (List.range K).foldl (fun acc j => acc + 3 ^ (K - 1 - j) * 2 ^ ((j * S) / K)) 0
    (List.range (K - 1)).all (fun idx =>
      let m := idx + 1
      let a_prev := (m * S) / K - ((m - 1) * S) / K
      let a_curr := ((m + 1) * S) / K - (m * S) / K
      let Am := (m * S) / K
      let ok_plus :=
        if a_curr ≥ 2 ∧ (m * S + 1) % K ≠ 0 then
          (Q0 + 3 ^ (K - 1 - m) * 2 ^ Am) % D ≠ 0
        else true
      let ok_minus :=
        if a_prev ≥ 2 then
          let delta := 3 ^ (K - 1 - m) * 2 ^ (Am - 1)
          if delta ≤ Q0 then (Q0 - delta) % D ≠ 0 else true
        else true
      ok_plus && ok_minus)

private theorem check_all_small_r1_cases :
    ∀ K : Fin 19, ∀ S : Fin 37,
      (3 ≤ K.val → K.val + 1 ≤ S.val → S.val ≤ 2 * K.val - 1 → checkSmallR1Case K.val S.val = true) := by
  decide

/-- 3-Line algebraic exclusion of `S = 2 K - 1` for ALL `K ≥ 6` (`K_v = 1, S_v = 2`). -/
private lemma no_r1_at_S_eq_2K_sub_1 (K m : ℕ) (σ : ℤ) (w₁ : Fin K → ℕ)
    (hK : 6 ≤ K) (hpert : IsR1SturmPerturb K (2 * K - 1) w₁ m σ)
    (hne_rot : w₁ ≠ rotWord (K - 1) (sturmWord K (2 * K - 1))) :
    ¬ ((2 ^ (2 * K - 1) - 3 ^ K) ∣ Q_carry 3 K w₁) := by
  intro hdvd
  set S := 2 * K - 1
  have hcop : Nat.Coprime K S := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 := Nat.gcd_dvd_left K S
    have hd2 := Nat.gcd_dvd_right K S
    have hd3 : Nat.gcd K S ∣ 1 := by
      have hsub : 2 * K - S = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 2) hd2
    exact Nat.dvd_one.mp hd3
  have hBez : (K - 1) * S = K * (2 * K - 3) + 1 := by
    have h1 : (K - 1) * S + S = K * S := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have h2 : K * (2 * K - 3) + 2 * K = K * S := by
      rw [show K * (2 * K - 3) + 2 * K = K * ((2 * K - 3) + 2) by ring,
        show (2 * K - 3) + 2 = S by omega]
    omega
  have hm_ne1 : m ≠ 1 := by
    have := r1_perturb_m_ne_Kv K S (K - 1) (2 * K - 3) m σ w₁ (by omega) (by omega) (by omega)
      hcop (by omega) (by omega) hBez hpert hne_rot
    omega
  have hm_ge2 : 2 ≤ m := by have := hpert.1; omega
  have hm_lt : m < K := hpert.2.1
  have hps0 : ∀ j : ℕ, 1 ≤ j → j ≤ K → prefSum (sturmWord K S) j = 2 * j - 1 := by
    intro j hj1 hjK
    rw [prefSum_sturmWord_eq K S (by omega) j hjK]
    have hrew : j * S = K * (2 * j - 1) + (K - j) := by
      have ha : j * S + j = 2 * j * K := by
        rw [show j * S + j = j * (S + 1) by ring, show S + 1 = 2 * K by omega]; ring
      have hb : K * (2 * j - 1) + K = 2 * j * K := by
        rw [show K * (2 * j - 1) + K = K * ((2 * j - 1) + 1) by ring, Nat.sub_add_cancel (by omega)]; ring
      omega
    rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hQ0_exact : Q_carry 3 K (sturmWord K S) = 2 ^ S - 3 ^ (K - 1) := by
    have hsum : ∀ n : ℕ, 1 ≤ n →
        3 ^ (n - 1) + ∑ j ∈ Finset.Ico 1 n, 3 ^ (n - 1 - j) * 2 ^ (2 * j - 1) =
          2 ^ (2 * n - 1) - 3 ^ (n - 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk]
        have hstep : ∑ j ∈ Finset.Ico 1 k, 3 ^ (k + 1 - 1 - j) * 2 ^ (2 * j - 1) =
            3 * ∑ j ∈ Finset.Ico 1 k, 3 ^ (k - 1 - j) * 2 ^ (2 * j - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
          rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ]; ring
        rw [hstep, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul]
        have h3k : 3 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := by
          have h1 : 3 ^ (k - 1) ≤ 4 ^ (k - 1) := Nat.pow_le_pow_left (by norm_num) _
          have h2 : 4 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have h2pow : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
          rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]; ring
        have h3pow : 3 ^ (k + 1 - 1) = 3 * 3 ^ (k - 1) := by
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; ring
        rw [h2pow, h3pow]
        omega
    unfold Q_carry
    rw [Fin.sum_univ_eq_sum_range (fun j => 3 ^ (K - 1 - j) * 2 ^ prefSum (sturmWord K S) j) K]
    have hsplit : ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ prefSum (sturmWord K S) j =
        3 ^ (K - 1) + ∑ j ∈ Finset.Ico 1 K, 3 ^ (K - 1 - j) * 2 ^ (2 * j - 1) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ K), Finset.sum_range_one,
        prefSum_zero_eq, pow_zero, mul_one, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hps0 j (Finset.mem_Ico.mp hj).1 (le_of_lt (Finset.mem_Ico.mp hj).2)]
    rw [hsplit]
    exact hsum K (by omega)
  have h43_all : ∀ n : ℕ, 6 ≤ n → 5 * 3 ^ (n - 2) < 2 ^ (2 * n - 3) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : 3 ^ (k + 1 - 2) = 3 * 3 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; ring
      have h2 : 2 ^ (2 * (k + 1) - 3) = 4 * 2 ^ (2 * k - 3) := by
        rw [show 2 * (k + 1) - 3 = (2 * k - 3) + 2 by omega, pow_add]; ring
      rw [h1, h2]
      calc 5 * (3 * 3 ^ (k - 2)) = 3 * (5 * 3 ^ (k - 2)) := by ring
        _ < 3 * 2 ^ (2 * k - 3) := by omega
        _ < 4 * 2 ^ (2 * k - 3) := by omega
  have h43 : 5 * 3 ^ (K - 2) < 2 ^ (2 * K - 3) := h43_all K hK
  have h3K_eq : 3 ^ K = 9 * 3 ^ (K - 2) := by
    conv_lhs => rw [show K = (K - 2) + 2 by omega]
    rw [pow_add]; ring
  have h3Km1_eq : 3 ^ (K - 1) = 3 * 3 ^ (K - 2) := by
    conv_lhs => rw [show K - 1 = (K - 2) + 1 by omega]
    rw [pow_succ]; ring
  have h2S_eq : 2 ^ S = 4 * 2 ^ (2 * K - 3) := by
    conv_lhs => rw [show S = (2 * K - 3) + 2 by omega]
    rw [pow_add]; ring
  have hpos3K : 3 ^ K < 2 ^ S := by omega
  set D := 2 ^ S - 3 ^ K
  have hdiff := Q_carry_r1_diff 3 K S m σ w₁ hpert
  dsimp only at hdiff
  set Astar := min (prefSum w₁ m) (prefSum (sturmWord K S) m)
  have hdiff' : (Q_carry 3 K w₁ : ℤ) - (Q_carry 3 K (sturmWord K S) : ℤ) =
      σ * ((3 ^ (K - 1 - m) * 2 ^ Astar : ℕ) : ℤ) := by
    rw [hdiff]; push_cast; ring
  have hQ1_pos : 0 < Q_carry 3 K w₁ := by
    unfold Q_carry
    have hle := Finset.single_le_sum (f := fun j : Fin K => 3 ^ (K - 1 - j.val) * 2 ^ prefSum w₁ j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin K))
    exact lt_of_lt_of_le (by positivity) hle
  have hQ1_lt_2D : Q_carry 3 K w₁ < 2 * D := by
    have hmon_le : 3 ^ (K - 1 - m) * 2 ^ Astar ≤ 2 ^ (2 * K - 3) := by
      have hA_m : Astar ≤ 2 * m - 1 :=
        le_trans (Nat.min_le_right _ _) (by rw [hps0 m (by omega) (by omega)])
      calc 3 ^ (K - 1 - m) * 2 ^ Astar
          ≤ 3 ^ (K - 1 - m) * 2 ^ (2 * m - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hA_m)
        _ ≤ 4 ^ (K - 1 - m) * 2 ^ (2 * m - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
        _ = 2 ^ (2 * K - 3) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
            congr 1; omega
    have hQ1_ub : Q_carry 3 K w₁ ≤ Q_carry 3 K (sturmWord K S) + 2 ^ (2 * K - 3) := by
      rcases hpert.2.2.1 with h1 | h1
      · rw [h1, one_mul] at hdiff'
        have hq : Q_carry 3 K w₁ = Q_carry 3 K (sturmWord K S) + 3 ^ (K - 1 - m) * 2 ^ Astar := by omega
        omega
      · rw [h1] at hdiff'
        have hq : Q_carry 3 K w₁ ≤ Q_carry 3 K (sturmWord K S) := by omega
        omega
    rw [hQ0_exact] at hQ1_ub
    have hD_eq : D = 4 * 2 ^ (2 * K - 3) - 9 * 3 ^ (K - 2) := by
      dsimp [D]; rw [h2S_eq, h3K_eq]
    have hQ0_ub : 2 ^ S - 3 ^ (K - 1) + 2 ^ (2 * K - 3) =
        5 * 2 ^ (2 * K - 3) - 3 * 3 ^ (K - 2) := by rw [h2S_eq, h3Km1_eq]; omega
    omega
  rcases hdvd with ⟨x₀, hx₀⟩
  have hx₀_eq1 : x₀ = 1 := by
    have hpos_x : 1 ≤ x₀ := by
      by_contra h0
      have hx0 : x₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hx0, mul_zero] at hx₀; omega
    have hlt2 : x₀ < 2 := by nlinarith
    omega
  rw [hx₀_eq1, mul_one] at hx₀
  have hQ0_z : (Q_carry 3 K (sturmWord K S) : ℤ) = (D : ℤ) + 2 * (3 : ℤ) ^ (K - 1) := by
    rw [hQ0_exact]
    have h3K_3 : 3 ^ K = 3 * 3 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
      rw [pow_succ]; ring
    have : 2 ^ S - 3 ^ (K - 1) = D + 2 * 3 ^ (K - 1) := by omega
    exact_mod_cast this
  have hQ1_z : (Q_carry 3 K w₁ : ℤ) = (D : ℤ) := by exact_mod_cast hx₀
  have hpow_eq : -(2 * (3 : ℤ) ^ (K - 1)) = σ * (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by
    push_cast at hdiff
    linarith [hdiff, hQ0_z, hQ1_z]
  rcases hpert.2.2.1 with hσ1 | hσm1
  · rw [hσ1, one_mul] at hpow_eq
    have hpos1 : (0 : ℤ) < 2 * (3 : ℤ) ^ (K - 1) := by positivity
    have hpos2 : (0 : ℤ) < (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by positivity
    linarith
  · rw [hσm1] at hpow_eq
    have heq : 2 * (3 : ℤ) ^ (K - 1) = (3 : ℤ) ^ (K - 1 - m) * (2 : ℤ) ^ Astar := by linarith
    have hnat : 2 * 3 ^ (K - 1) = 3 ^ (K - 1 - m) * 2 ^ Astar := by exact_mod_cast heq
    have hsplit : 3 ^ (K - 1) = 3 ^ (K - 1 - m) * 3 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hnat
    have hcancel : 2 * 3 ^ m = 2 ^ Astar := by
      have hpos3 : 0 < 3 ^ (K - 1 - m) := by positivity
      exact Nat.eq_of_mul_eq_mul_left hpos3 (by linarith)
    have h3dvd : 3 ∣ 2 ^ Astar := by
      rw [← hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 2
    have hcop32 : Nat.Coprime 3 (2 ^ Astar) := (by decide : Nat.Coprime 3 2).pow_right Astar
    have := Nat.dvd_one.mp (hcop32.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3dvd)
    omega

private lemma exists_bezout_Ku_Su (K S : ℕ) (hK : 2 ≤ K) (hcop : Nat.Coprime K S) :
    ∃ K_u S_u : ℕ, 1 ≤ K_u ∧ K_u < K ∧ K_u * S = K * S_u + 1 := by
  have hg : (Nat.gcd S K : ℤ) = 1 := by exact_mod_cast hcop.symm.gcd_eq_one
  have hbez := Nat.gcd_eq_gcd_ab S K
  set a := Nat.gcdA S K
  set K_u_int := a % (K : ℤ)
  have hKu_nn : 0 ≤ K_u_int := Int.emod_nonneg a (by omega)
  have hKu_lt_int : K_u_int < (K : ℤ) := Int.emod_lt_of_pos a (by omega)
  set K_u := Int.toNat K_u_int
  have hKu_cast : (K_u : ℤ) = K_u_int := Int.toNat_of_nonneg hKu_nn
  have hKu_lt : K_u < K := by omega
  have hmod1 : ((K_u : ℤ) * (S : ℤ)) % (K : ℤ) = 1 := by
    have h1 : (K : ℤ) ∣ (S : ℤ) * a - 1 := ⟨-(Nat.gcdB S K), by linarith [hg, hbez]⟩
    have h2 : (K : ℤ) ∣ (K_u : ℤ) * (S : ℤ) - (S : ℤ) * a := by
      have hsub : (K_u : ℤ) - a = -((K : ℤ) * (a / (K : ℤ))) := by
        have := Int.mul_ediv_add_emod a (K : ℤ); linarith [hKu_cast]
      refine ⟨-((a / (K : ℤ)) * (S : ℤ)), ?_⟩
      calc (K_u : ℤ) * (S : ℤ) - (S : ℤ) * a = ((K_u : ℤ) - a) * (S : ℤ) := by ring
        _ = -((K : ℤ) * (a / (K : ℤ))) * (S : ℤ) := by rw [hsub]
        _ = (K : ℤ) * -((a / (K : ℤ)) * (S : ℤ)) := by ring
    have h3 : (K : ℤ) ∣ (K_u : ℤ) * (S : ℤ) - 1 := by
      have : (K_u : ℤ) * (S : ℤ) - 1 = ((K_u : ℤ) * (S : ℤ) - (S : ℤ) * a) + ((S : ℤ) * a - 1) := by ring
      rw [this]; exact dvd_add h2 h1
    rcases h3 with ⟨t, ht⟩
    have : (K_u : ℤ) * (S : ℤ) = 1 + (K : ℤ) * t := by linarith
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by norm_num) (by omega)]
  have hmod1_nat : (K_u * S) % K = 1 := by exact_mod_cast hmod1
  have hKu_pos : 1 ≤ K_u := by
    by_contra h0; have : K_u = 0 := by omega
    rw [this, zero_mul, Nat.zero_mod] at hmod1_nat; omega
  refine ⟨K_u, (K_u * S) / K, hKu_pos, hKu_lt, ?_⟩
  have := Nat.div_add_mod (K_u * S) K; omega

private lemma collatz_cycle_S_le_2K (K : ℕ) (w : Fin K → ℕ) (hK : 1 ≤ K)
    (hpos : 3 ^ K < 2 ^ prefSum w K)
    (hcyc : ∀ r : Fin K, (2 ^ prefSum w K - 3 ^ K) ∣ Q_carry 3 K (rotWord r.val w)) :
    prefSum w K ≤ 2 * K := by
  set S := prefSum w K
  set D := 2 ^ S - 3 ^ K
  have hD_pos : 0 < D := by omega
  let x : Fin K → ℕ := fun r => Q_carry 3 K (rotWord r.val w) / D
  have hx_mul : ∀ r : Fin K, D * x r = Q_carry 3 K (rotWord r.val w) :=
    fun r => Nat.mul_div_cancel' (hcyc r)
  have hx_pos : ∀ r : Fin K, 1 ≤ x r := by
    intro r
    have hQpos : 0 < Q_carry 3 K (rotWord r.val w) := by
      unfold Q_carry
      have hle := Finset.single_le_sum
        (f := fun j : Fin K => 3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord r.val w) j.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hK⟩ : Fin K))
      exact lt_of_lt_of_le (by positivity) hle
    have hmul := hx_mul r
    by_contra h0
    have hxr0 : x r = 0 := Nat.eq_zero_of_not_pos h0
    rw [hxr0, mul_zero] at hmul; omega
  have hstep : ∀ r : Fin K, 2 ^ w r * x ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩ = 3 * x r + 1 := by
    intro r
    by_cases hK1 : K = 1
    · subst hK1
      have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hr0
      have hQ1 : Q_carry 3 1 (rotWord 0 w) = 1 := by unfold Q_carry; simp [prefSum_zero_eq]
      have hDx : D * x ⟨0, by omega⟩ = 1 := by rw [hx_mul, hQ1]
      have hD1 : D = 1 := (mul_eq_one.mp hDx).1
      have hx1 : x ⟨0, by omega⟩ = 1 := (mul_eq_one.mp hDx).2
      have hSw : S = w ⟨0, by omega⟩ := by
        have h1 := prefSum_succ_eq w 0 (by omega)
        rw [prefSum_zero_eq, zero_add] at h1
        simpa [S] using h1
      have h2S : 2 ^ w ⟨0, by omega⟩ = 4 := by
        have : 2 ^ S - 3 = 1 := by simpa [D] using hD1
        rw [← hSw]; omega
      have hmod0 : (⟨(0 + 1) % 1, Nat.mod_lt _ hK⟩ : Fin 1) = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hmod0, hx1, h2S]
    · have h1lt : 1 < K := by omega
      have hshift := theorem_universal_shift_difference_and_5x_r1_counterexamples.1 K 1 3 h1lt (rotWord r.val w)
      dsimp only at hshift
      have hps_rot : prefSum (rotWord r.val w) K = S := by
        dsimp [S]; unfold prefSum
        simp only [Fin.is_lt, Finset.filter_true]
        let er : Fin K ≃ Fin K :=
          { toFun := fun j => ⟨(j.val + r.val) % K, Nat.mod_lt _ hK⟩
            invFun := fun j => ⟨(j.val + (K - r.val)) % K, Nat.mod_lt _ hK⟩
            left_inv := fun j => by
              ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show j.val + r.val + (K - r.val) = j.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            right_inv := fun j => by
              ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show j.val + (K - r.val) + r.val = j.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
        exact Fintype.sum_equiv er (fun j => rotWord r.val w j) w (fun j => rfl)
      have hps1 : prefSum (rotWord r.val w) 1 = w r := by
        have h1 := prefSum_succ_eq (rotWord r.val w) 0 (by omega)
        rw [prefSum_zero_eq, zero_add] at h1
        rw [h1]; unfold rotWord; dsimp only; rw [Nat.zero_add]; congr 1; apply Fin.ext
        simp [Nat.mod_eq_of_lt r.isLt]
      have hQpre1 : Q_carry 3 1 (prefixWord 1 (le_of_lt h1lt) (rotWord r.val w)) = 1 := by
        unfold Q_carry; simp [prefSum_zero_eq]
      have hrot_succ : rotWord 1 (rotWord r.val w) = rotWord ((r.val + 1) % K) w := by
        ext j; unfold rotWord; congr 1; apply Fin.ext; dsimp only
        rw [Nat.mod_add_mod, Nat.add_mod_mod, show j.val + 1 + r.val = j.val + (r.val + 1) by omega]
      rw [hps_rot, hps1, hQpre1, hrot_succ] at hshift
      push_cast at hshift
      have hDz : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
        dsimp [D]; rw [Nat.cast_sub (le_of_lt hpos)]; push_cast; rfl
      have hQ1 : (Q_carry 3 K (rotWord r.val w) : ℤ) = (D : ℤ) * (x r : ℤ) := by exact_mod_cast (hx_mul r).symm
      have hQ2 : (Q_carry 3 K (rotWord ((r.val + 1) % K) w) : ℤ) =
          (D : ℤ) * (x ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩ : ℤ) := by
        exact_mod_cast (hx_mul ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩).symm
      have hmul_eq : (D : ℤ) * ((2 : ℤ) ^ w r * (x ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩ : ℤ)) =
          (D : ℤ) * (3 * (x r : ℤ) + 1) := by
        rw [← hDz, hQ1, hQ2] at hshift; linarith
      have hcancel := mul_left_cancel₀ (by exact_mod_cast hD_pos.ne' : (D : ℤ) ≠ 0) hmul_eq
      exact_mod_cast hcancel
  have hprod_le : (∏ r : Fin K, 2 ^ w r * x ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩) ≤
      ∏ r : Fin K, 4 * x r := by
    refine Finset.prod_le_prod fun r _ => ?_
    rw [hstep r]; have := hx_pos r; omega
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod_le
  have hprod_x : (∏ r : Fin K, x ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩) = ∏ r : Fin K, x r := by
    let e : Fin K ≃ Fin K :=
      { toFun := fun r => ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩
        invFun := fun r => ⟨(r.val + (K - 1)) % K, Nat.mod_lt _ hK⟩
        left_inv := fun r => by
          ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show r.val + 1 + (K - 1) = r.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        right_inv := fun r => by
          ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show r.val + (K - 1) + 1 = r.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt] }
    exact Fintype.prod_equiv e (fun r => x (e r)) x (fun _ => rfl)
  have hprod_2 : (∏ r : Fin K, 2 ^ w r) = 2 ^ S := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    dsimp [S]; unfold prefSum; simp [Fin.is_lt]
  rw [hprod_x, hprod_2] at hprod_le
  have hprod_pos : 0 < ∏ r : Fin K, x r := Finset.prod_pos fun r _ => hx_pos r
  have h2S_le : 2 ^ S ≤ 4 ^ K := Nat.le_of_mul_le_mul_right hprod_le hprod_pos
  have h4K : 4 ^ K = 2 ^ (2 * K) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4K] at h2S_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2S_le

/-! ### Pillar 2, Theorem 3: Unconditional ALL-K Exclusion of `r = 1` Near-Sturmian `3x + 1` Cycles -/

private lemma coprime_190537_301994 : Nat.Coprime 190537 301994 := by decide
private lemma coprime_665_1054 : Nat.Coprime 665 1054 := by decide
private lemma coprime_12_19 : Nat.Coprime 12 19 := by decide

private lemma conv4_bound : |(19 : ℝ) * Real.log 2 - (12 : ℝ) * Real.log 3| ≤ 14 / 1000 := by
  have ⟨hl2a, hl2b⟩ := log2_hi_prec
  have ⟨hl3a, hl3b⟩ := log3_hi_prec
  rw [abs_le]; constructor <;> linarith

private lemma conv8_bound : |(1054 : ℝ) * Real.log 2 - (665 : ℝ) * Real.log 3| ≤ 44 / 1000000 := by
  have ⟨hl2a, hl2b⟩ := log2_hi_prec
  have ⟨hl3a, hl3b⟩ := log3_hi_prec
  rw [abs_le]; constructor <;> linarith

private lemma conv13_bound : |(301994 : ℝ) * Real.log 2 - (190537 : ℝ) * Real.log 3| ≤ 1 / 10000000 := by
  have ⟨hl2a, hl2b⟩ := log2_hi_prec
  have ⟨hl3a, hl3b⟩ := log3_hi_prec
  rw [abs_le]; constructor <;> linarith

private lemma lam_ge_of_le_6500000 {K S : ℕ} (_hK : 1 ≤ K) (hpos : 3 ^ K < 2 ^ S)
    (hcop : Nat.Coprime K S) (hKbig : K ≤ 6500000) :
    (1 / 100000000 : ℝ) ≤ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have ⟨hl2a, hl2b⟩ := log2_hi_prec
  have ⟨hl3a, hl3b⟩ := log3_hi_prec
  have hΛ_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hpos : (3 : ℝ) ^ K < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  by_cases hmult : K * 301994 = S * 190537
  · have hKeq : K = 190537 := by
      have hd1 : K ∣ 190537 := hcop.dvd_of_dvd_mul_left ⟨301994, by linarith⟩
      have hd2 : 190537 ∣ K := coprime_190537_301994.dvd_of_dvd_mul_right ⟨S, by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hSeq : S = 301994 := by nlinarith
    rw [hKeq, hSeq]; push_cast; linarith
  · have hdet := linear_form_lower_of_convergent 190537 301994 K S hmult conv13_bound
    rw [abs_of_pos hΛ_pos] at hdet
    have hKR : (K : ℝ) ≤ 6500000 := by exact_mod_cast hKbig
    nlinarith

private lemma lam_ge_of_lt_665 {K S : ℕ} (hK : 1 ≤ K) (hpos : 3 ^ K < 2 ^ S)
    (hK665 : K < 665) :
    (99 / 100000 : ℝ) ≤ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have ⟨hl2a, hl2b⟩ := log2_hi_prec
  have hΛ_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hpos : (3 : ℝ) ^ K < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hmult : K * 1054 ≠ S * 665 := by
    intro heq
    have hd : 665 ∣ K := coprime_665_1054.dvd_of_dvd_mul_right ⟨S, by linarith⟩
    have hle : 665 ≤ K := Nat.le_of_dvd (by omega) hd
    omega
  have hdet := linear_form_lower_of_convergent 665 1054 K S hmult conv8_bound
  rw [abs_of_pos hΛ_pos] at hdet
  have hKR : (K : ℝ) ≤ 665 := by exact_mod_cast hK665.le
  nlinarith

private lemma kill_small_r1_le_18
    (K S K_u S_u m : ℕ) (σ : ℤ) (w₁ : Fin K → ℕ)
    (hK3 : 3 ≤ K) (hK18 : K ≤ 18) (hS_gt_K : K + 1 ≤ S) (hS_le_2Km1 : S ≤ 2 * K - 1)
    (hpos : 3 ^ K < 2 ^ S) (hcop : Nat.Coprime K S)
    (hKv_bez : (K - K_u) * S + 1 = K * (S - S_u)) (hm_ne : m ≠ K - K_u)
    (hpert : IsR1SturmPerturb K S w₁ m σ)
    (hdvd0 : (2 ^ S - 3 ^ K) ∣ Q_carry 3 K w₁) : False := by
  have hchk := check_all_small_r1_cases ⟨K, by omega⟩ ⟨S, by omega⟩ hK3 hS_gt_K hS_le_2Km1
  unfold checkSmallR1Case at hchk
  have hnot : ¬ (Nat.gcd K S ≠ 1 ∨ 2 ^ S ≤ 3 ^ K) := by
    intro hor; rcases hor with h1 | h2
    · exact h1 hcop.gcd_eq_one
    · omega
  simp only [hnot, ↓reduceIte, List.all_eq_true] at hchk
  have hm_mem : m - 1 ∈ List.range (K - 1) := by
    rw [List.mem_range]; have := hpert.1; have := hpert.2.1; omega
  have hcm := hchk (m - 1) hm_mem
  rw [Nat.sub_add_cancel hpert.1] at hcm
  have hQ0_eq : (List.range K).foldl (fun acc j => acc + 3 ^ (K - 1 - j) * 2 ^ ((j * S) / K)) 0 =
      Q_carry 3 K (sturmWord K S) := by
    have hfold : ∀ (n : ℕ) (f : ℕ → ℕ),
        (List.range n).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ Finset.range n, f j := by
      intro n f
      have hgen : ∀ (l : List ℕ) (init : ℕ),
          l.foldl (fun acc t => acc + f t) init = init + (l.map f).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons a t ih =>
          intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih (init + f a)]; omega
      rw [hgen, zero_add]
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hfold]
    unfold Q_carry
    rw [Fin.sum_univ_eq_sum_range (fun j => 3 ^ (K - 1 - j) * 2 ^ prefSum (sturmWord K S) j) K]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [prefSum_sturmWord_eq K S (by omega) j (le_of_lt (Finset.mem_range.mp hj))]
  rw [hQ0_eq] at hcm
  simp only [Bool.and_eq_true] at hcm
  have hdiff := Q_carry_r1_diff 3 K S m σ w₁ hpert
  dsimp only at hdiff
  have hAm_eq : prefSum (sturmWord K S) m = (m * S) / K :=
    prefSum_sturmWord_eq K S (by omega) m (le_of_lt hpert.2.1)
  rcases hpert.2.2.1 with hσ1 | hσm1
  · have hsucc := prefSum_succ_eq w₁ m hpert.2.1
    have hps_m1 := hpert.2.2.2.2.2.1 (m + 1) hpert.2.1 (by omega)
    have hps_m := hpert.2.2.2.2.2.2
    have hw_pos := hpert.2.2.2.1 ⟨m, hpert.2.1⟩
    have hAm1 : prefSum (sturmWord K S) (m + 1) = ((m + 1) * S) / K :=
      prefSum_sturmWord_eq K S (by omega) (m + 1) hpert.2.1
    have hacurr : ((m + 1) * S) / K - (m * S) / K ≥ 2 := by omega
    have hmod_ne : (m * S + 1) % K ≠ 0 := by
      intro h0
      have hKv_mod : ((K - K_u) * S + 1) % K = 0 := by rw [hKv_bez, Nat.mul_mod_right]
      have h1 : (K : ℤ) ∣ (m : ℤ) * (S : ℤ) + 1 := by
        have := Nat.dvd_of_mod_eq_zero h0; exact_mod_cast this
      have h2 : (K : ℤ) ∣ ((K - K_u : ℕ) : ℤ) * (S : ℤ) + 1 := by
        have := Nat.dvd_of_mod_eq_zero hKv_mod; exact_mod_cast this
      have hsub : (K : ℤ) ∣ ((m : ℤ) - ((K - K_u : ℕ) : ℤ)) * (S : ℤ) := by
        have : ((m : ℤ) - ((K - K_u : ℕ) : ℤ)) * (S : ℤ) =
            ((m : ℤ) * (S : ℤ) + 1) - (((K - K_u : ℕ) : ℤ) * (S : ℤ) + 1) := by ring
        rw [this]; exact dvd_sub h1 h2
      have hd : K ∣ Int.natAbs ((m : ℤ) - ((K - K_u : ℕ) : ℤ)) * S := by
        have := Int.natCast_dvd.mp hsub; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hd' := hcop.dvd_of_dvd_mul_right hd
      have hKv_pos : 1 ≤ K - K_u := by
        by_contra h0
        have heq0 : K - K_u = 0 := by omega
        rw [heq0, zero_mul, zero_add] at hKv_bez
        have hmul_le : K * (S - S_u) ≠ 1 := by
          rcases Nat.eq_zero_or_pos (S - S_u) with h | h
          · rw [h, mul_zero]; omega
          · have : 3 ≤ K * (S - S_u) := by nlinarith
            omega
        exact hmul_le hKv_bez.symm
      have hKv_le : K - K_u ≤ K := Nat.sub_le K K_u
      have hlt : Int.natAbs ((m : ℤ) - ((K - K_u : ℕ) : ℤ)) < K := by
        have := hpert.1; have := hpert.2.1; omega
      have hzero := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd' hlt)
      exact hm_ne (by omega)
    have hcm1 := hcm.1
    simp only [decide_eq_true_eq] at hcm1
    split_ifs at hcm1 with hcond
    · have hmin : min (prefSum w₁ m) (prefSum (sturmWord K S) m) = (m * S) / K := by omega
      rw [hσ1, hmin, one_mul] at hdiff
      have hdiff_nat : (Q_carry 3 K w₁ : ℤ) - (Q_carry 3 K (sturmWord K S) : ℤ) =
          ((3 ^ (K - 1 - m) * 2 ^ ((m * S) / K) : ℕ) : ℤ) := by rw [hdiff]; push_cast; ring
      have hQ1_eq : Q_carry 3 K w₁ = Q_carry 3 K (sturmWord K S) + 3 ^ (K - 1 - m) * 2 ^ ((m * S) / K) := by
        omega
      rw [← hQ1_eq] at hcm1
      exact hcm1 (Nat.mod_eq_zero_of_dvd hdvd0)
    · exact hcond ⟨hacurr, hmod_ne⟩
  · have hsucc := prefSum_succ_eq w₁ (m - 1) (by have := hpert.1; have := hpert.2.1; omega)
    rw [Nat.sub_add_cancel hpert.1] at hsucc
    have hps_prev := hpert.2.2.2.2.2.1 (m - 1) (by have := hpert.2.1; omega) (by have := hpert.1; omega)
    have hps_m := hpert.2.2.2.2.2.2
    have hw_pos := hpert.2.2.2.1 ⟨m - 1, by have := hpert.1; have := hpert.2.1; omega⟩
    have hAm_prev : prefSum (sturmWord K S) (m - 1) = ((m - 1) * S) / K :=
      prefSum_sturmWord_eq K S (by omega) (m - 1) (by have := hpert.2.1; omega)
    have haprev : (m * S) / K - ((m - 1) * S) / K ≥ 2 := by omega
    have hcm2 := hcm.2
    have hmin : min (prefSum w₁ m) (prefSum (sturmWord K S) m) = (m * S) / K - 1 := by omega
    rw [hσm1, hmin] at hdiff
    have hdiff_nat : (Q_carry 3 K w₁ : ℤ) - (Q_carry 3 K (sturmWord K S) : ℤ) =
        -((3 ^ (K - 1 - m) * 2 ^ ((m * S) / K - 1) : ℕ) : ℤ) := by rw [hdiff]; push_cast; ring
    have hQ1_eq : Q_carry 3 K w₁ + 3 ^ (K - 1 - m) * 2 ^ ((m * S) / K - 1) =
        Q_carry 3 K (sturmWord K S) := by omega
    have hdel_le : 3 ^ (K - 1 - m) * 2 ^ ((m * S) / K - 1) ≤ Q_carry 3 K (sturmWord K S) := by omega
    simp only [decide_eq_true_eq, haprev, hdel_le, ↓reduceIte] at hcm2
    have hsub_eq : Q_carry 3 K (sturmWord K S) - 3 ^ (K - 1 - m) * 2 ^ ((m * S) / K - 1) = Q_carry 3 K w₁ := by
      omega
    rw [hsub_eq] at hcm2
    exact hcm2 (Nat.mod_eq_zero_of_dvd hdvd0)

private lemma no_r1_case_A
    (K S K_u S_u : ℕ)
    (hK3 : 3 ≤ K) (hS_gt_K : K + 1 ≤ S) (hS_le_2Km1 : S ≤ 2 * K - 1) (hpos : 3 ^ K < 2 ^ S) (hcop : Nat.Coprime K S)
    (hKu_pos : 1 ≤ K_u) (hKu_lt : K_u < K) (hSu_pos : 1 ≤ S_u) (hBez : K_u * S = K * S_u + 1)
    (h2Su_lt : (2 : ℝ) ^ S_u < 3 / (1 - Real.exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)))) :
    K ≤ 18 := by
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  have hΛ_pos : 0 < Λ := by
    dsimp [Λ]
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hpos : (3 : ℝ) ^ K < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have ⟨hl2a, hl2b⟩ := log2_hi_prec
  have ⟨hl3a, hl3b⟩ := log3_hi_prec
  by_cases hLam1 : 1 ≤ Λ
  · exfalso
    have h1m := one_sub_exp_neg_ge_half_of_ge1 hLam1
    have h2Su_le6 : (2 : ℝ) ^ S_u < 6 := by
      calc (2 : ℝ) ^ S_u < 3 / (1 - Real.exp (-Λ)) := h2Su_lt
        _ ≤ 3 / (1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1m
        _ = 6 := by norm_num
    have hSu_le2 : S_u ≤ 2 := by
      by_contra h3
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ S_u := by
        have : 8 ≤ 2 ^ S_u := calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ S_u := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      linarith
    interval_cases S_u
    · have hKu1 : K_u = 1 := by nlinarith
      have hS1 : S = K + 1 := by nlinarith
      rw [hS1] at hpos
      have hpow_lt : ∀ n : ℕ, 3 ≤ n → 2 ^ (n + 1) < 3 ^ n := by
        intro n hn; induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [pow_succ, pow_succ]; omega
      exact absurd hpos (not_lt.mpr (le_of_lt (hpow_lt K hK3)))
    · have h2S_gt3K : 3 * K < 2 * S := by
        by_contra hle
        have hle2 : 2 * S ≤ 3 * K := by omega
        have h1 : 2 ^ (2 * S) ≤ 2 ^ (3 * K) := Nat.pow_le_pow_right (by norm_num) hle2
        have h2 : 2 ^ (3 * K) < 3 ^ (2 * K) := by
          rw [show 2 ^ (3 * K) = 8 ^ K by rw [pow_mul]; norm_num,
            show 3 ^ (2 * K) = 9 ^ K by rw [pow_mul]; norm_num]
          exact Nat.pow_lt_pow_left (by norm_num) (by omega)
        have h3 : 3 ^ (2 * K) < 2 ^ (2 * S) := by
          rw [mul_comm 2 K, mul_comm 2 S, pow_mul, pow_mul]
          exact Nat.pow_lt_pow_left hpos (by norm_num)
        omega
      by_cases hKu1 : K_u = 1
      · rw [hKu1, one_mul] at hBez; omega
      · have hKu2 : 2 ≤ K_u := by omega
        have : 2 * S ≤ K_u * S := Nat.mul_le_mul_right S hKu2
        omega
  · have hΛ_lt1 : Λ < 1 := not_le.mp hLam1
    have h2Su_lt_6Λ : (2 : ℝ) ^ S_u < 6 / Λ := by
      have h1m := one_sub_exp_neg_ge_half hΛ_pos.le hΛ_lt1.le
      calc (2 : ℝ) ^ S_u < 3 / (1 - Real.exp (-Λ)) := h2Su_lt
        _ ≤ 3 / (Λ / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1m
        _ = 6 / Λ := by ring
    by_cases hA1 : 3 ^ K_u < 2 ^ S_u
    · exfalso
      have hrel : (K_u : ℝ) * Λ = (K : ℝ) * ((S_u : ℝ) * Real.log 2 - (K_u : ℝ) * Real.log 3) + Real.log 2 := by
        dsimp [Λ]
        have hBezR : (K_u : ℝ) * (S : ℝ) = (K : ℝ) * (S_u : ℝ) + 1 := by exact_mod_cast hBez
        linear_combination Real.log 2 * hBezR
      have hΛu_pos : 0 < (S_u : ℝ) * Real.log 2 - (K_u : ℝ) * Real.log 3 := by
        have h := Real.log_lt_log (by positivity) (by exact_mod_cast hA1 : (3 : ℝ) ^ K_u < (2 : ℝ) ^ S_u)
        rw [Real.log_pow, Real.log_pow] at h; linarith
      have hΛ_gt_Λu : (S_u : ℝ) * Real.log 2 - (K_u : ℝ) * Real.log 3 < Λ := by
        have hKgt : (K_u : ℝ) < (K : ℝ) := by exact_mod_cast hKu_lt
        nlinarith
      have hexp_lt : 1 - Real.exp (-((S_u : ℝ) * Real.log 2 - (K_u : ℝ) * Real.log 3)) < 1 - Real.exp (-Λ) := by
        linarith [Real.exp_lt_exp.mpr (neg_lt_neg hΛ_gt_Λu)]
      have h1m_u : 1 - Real.exp (-((S_u : ℝ) * Real.log 2 - (K_u : ℝ) * Real.log 3)) =
          ((2 ^ S_u - 3 ^ K_u : ℕ) : ℝ) / (2 : ℝ) ^ S_u := by
        have hneg : -((S_u : ℝ) * Real.log 2 - (K_u : ℝ) * Real.log 3) =
            Real.log ((3 : ℝ) ^ K_u / (2 : ℝ) ^ S_u) := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
        rw [hneg, Real.exp_log (by positivity), Nat.cast_sub (le_of_lt hA1)]
        push_cast; field_simp
      have hDu_pos_R : (0 : ℝ) < ((2 ^ S_u - 3 ^ K_u : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 ^ S_u - 3 ^ K_u by omega)
      have hlt3 : (2 : ℝ) ^ S_u < 3 * (2 : ℝ) ^ S_u / ((2 ^ S_u - 3 ^ K_u : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ S_u < 3 / (1 - Real.exp (-Λ)) := h2Su_lt
          _ < 3 / (1 - Real.exp (-((S_u : ℝ) * Real.log 2 - (K_u : ℝ) * Real.log 3))) :=
            div_lt_div_of_pos_left (by norm_num) (by rw [h1m_u]; positivity) hexp_lt
          _ = 3 * (2 : ℝ) ^ S_u / ((2 ^ S_u - 3 ^ K_u : ℕ) : ℝ) := by rw [h1m_u]; field_simp
      have hDu_lt3 : 2 ^ S_u - 3 ^ K_u < 3 := by
        have h1 := (lt_div_iff₀ hDu_pos_R).mp hlt3
        have hR : ((2 ^ S_u - 3 ^ K_u : ℕ) : ℝ) < 3 := by
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ S_u by positivity]
        exact_mod_cast hR
      have hodd_Du : Odd (2 ^ S_u - 3 ^ K_u) := by
        have h := (coprime_diff_two_pow_odd_pow_local 3 K_u S_u ⟨1, by norm_num⟩ hKu_pos hSu_pos).1
        push_cast at h
        have habs : Int.natAbs ((2 : ℤ) ^ S_u - (3 : ℤ) ^ K_u) = 2 ^ S_u - 3 ^ K_u := by
          have : ((2 ^ S_u - 3 ^ K_u : ℕ) : ℤ) = (2 : ℤ) ^ S_u - (3 : ℤ) ^ K_u := by
            rw [Nat.cast_sub (le_of_lt hA1)]; push_cast; rfl
          rw [← this, Int.natAbs_natCast]
        rw [habs, Nat.coprime_two_right] at h; exact h
      have hDu1 : 2 ^ S_u - 3 ^ K_u = 1 := by rcases hodd_Du with ⟨t, ht⟩; omega
      have hlg := (theorem_sturmian_universal_gcd_one_and_no_nontrivial_cycle.2.1 K_u S_u hKu_pos hSu_pos).mp (by
        have : ((2 ^ S_u - 3 ^ K_u : ℕ) : ℤ) = (2 : ℤ) ^ S_u - (3 : ℤ) ^ K_u := by
          rw [Nat.cast_sub (le_of_lt hA1)]; push_cast; rfl
        rw [← this, Int.natAbs_natCast, hDu1])
      rcases hlg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num at hA1
      · omega
      · norm_num at hA1
    · have h2Su_lt_3Ku : 2 ^ S_u < 3 ^ K_u := by
        have hne : 2 ^ S_u ≠ 3 ^ K_u := by
          intro h; have h2 : 2 ∣ 3 ^ K_u := by rw [← h]; exact dvd_pow_self 2 (by omega)
          have hcop23 : Nat.Coprime 2 (3 ^ K_u) := (by decide : Nat.Coprime 2 3).pow_right K_u
          have := Nat.dvd_one.mp (hcop23.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2); omega
        omega
      set δ_u : ℝ := (K_u : ℝ) * Real.log 3 - (S_u : ℝ) * Real.log 2
      have hδu_pos : 0 < δ_u := by
        dsimp [δ_u]
        have h := Real.log_lt_log (by positivity) (by exact_mod_cast h2Su_lt_3Ku : (2 : ℝ) ^ S_u < (3 : ℝ) ^ K_u)
        rw [Real.log_pow, Real.log_pow] at h; linarith
      have hrel : (K_u : ℝ) * Λ = Real.log 2 - (K : ℝ) * δ_u := by
        dsimp [Λ, δ_u]
        have hBezR : (K_u : ℝ) * (S : ℝ) = (K : ℝ) * (S_u : ℝ) + 1 := by exact_mod_cast hBez
        linear_combination Real.log 2 * hBezR
      have hKδ_lt : (K : ℝ) * δ_u < Real.log 2 := by
        have : (0 : ℝ) < (K_u : ℝ) * Λ := by positivity
        linarith
      have h3Ku_lt_2Su1 : (3 : ℝ) ^ K_u < 2 * (2 : ℝ) ^ S_u := by
        have hδ_lt_log2 : δ_u < Real.log 2 := by
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
          nlinarith
        have hlt : Real.log ((3 : ℝ) ^ K_u) < Real.log (2 * (2 : ℝ) ^ S_u) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
          dsimp [δ_u] at hδ_lt_log2; linarith
        exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlt
      have hKu_lt_4700 : K_u < 4700 := by
        have hrhin_u := two_log_power_bound_fortysix_fifths S_u K_u hKu_pos
        rw [abs_sub_comm, abs_of_pos hδu_pos] at hrhin_u
        have hrhin_K := two_log_power_bound_fortysix_fifths S K (by omega)
        rw [abs_of_pos hΛ_pos] at hrhin_K
        have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (176 : ℕ) := pow_pos (by norm_num) 176
        have hK_ub : (K : ℝ) ≤ 2 * (10 : ℝ) ^ 176 * (K_u : ℝ) ^ (51 / 5 : ℝ) := by
          have hinv : 1 / δ_u ≤ (10 : ℝ) ^ 176 * (K_u : ℝ) ^ (46 / 5 : ℝ) := by
            rw [div_le_iff₀ hδu_pos, mul_comm]
            exact (div_le_iff₀ (mul_pos h10_pos (Real.rpow_pos_of_pos (by exact_mod_cast hKu_pos) _))).mp hrhin_u
          have hK_lt : (K : ℝ) < 1 / δ_u := (lt_div_iff₀ hδu_pos).mpr (by linarith)
          have hpow_le : (K_u : ℝ) ^ (46 / 5 : ℝ) ≤ (K_u : ℝ) ^ (51 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hKu_pos) (by norm_num)
          calc (K : ℝ) ≤ 1 / δ_u := hK_lt.le
            _ ≤ (10 : ℝ) ^ 176 * (K_u : ℝ) ^ (46 / 5 : ℝ) := hinv
            _ ≤ (10 : ℝ) ^ 176 * (K_u : ℝ) ^ (51 / 5 : ℝ) :=
                mul_le_mul_of_nonneg_left hpow_le h10_pos.le
            _ ≤ 2 * ((10 : ℝ) ^ 176 * (K_u : ℝ) ^ (51 / 5 : ℝ)) :=
                le_mul_of_one_le_left (mul_nonneg h10_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by norm_num)
            _ = 2 * (10 : ℝ) ^ 176 * (K_u : ℝ) ^ (51 / 5 : ℝ) := by ring
        have h3_ub : (3 : ℝ) ^ K_u < 12 * (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := by
          have hinvK : 1 / Λ ≤ (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := by
            rw [div_le_iff₀ hΛ_pos, mul_comm]
            exact (div_le_iff₀ (mul_pos h10_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < K)) _))).mp hrhin_K
          calc (3 : ℝ) ^ K_u < 2 * (2 : ℝ) ^ S_u := h3Ku_lt_2Su1
            _ < 2 * (6 / Λ) := mul_lt_mul_of_pos_left h2Su_lt_6Λ (by norm_num)
            _ = 12 * (1 / Λ) := by ring
            _ ≤ 12 * ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ)) :=
                mul_le_mul_of_nonneg_left hinvK (by norm_num)
            _ = 12 * (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := by ring
        exact rhin_cutoff_lt_4700 hKu_pos (by omega) h3_ub hK_ub
      have hK_le_6500k : K ≤ 6500000 := by
        by_cases hmult8 : K_u * 1054 = S_u * 665
        · have hd : 665 ∣ K_u := coprime_665_1054.dvd_of_dvd_mul_right ⟨S_u, by linarith⟩
          rcases hd with ⟨t, ht⟩
          have ht1 : 1 ≤ t := by
            by_contra h0; have : t = 0 := by omega
            rw [this, mul_zero] at ht; omega
          have hSu_eq : S_u = 1054 * t := by nlinarith
          have hδ_lo : (4 / 100000 : ℝ) ≤ δ_u := by
            dsimp [δ_u]; rw [ht, hSu_eq]; push_cast
            have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            have h1 : (4 / 100000 : ℝ) ≤ (665 : ℝ) * Real.log 3 - (1054 : ℝ) * Real.log 2 := by linarith
            nlinarith
          have hKR : (K : ℝ) < 25000 := by nlinarith
          exact_mod_cast (by linarith : (K : ℝ) ≤ 6500000)
        · have hdet := linear_form_lower_of_convergent 665 1054 K_u S_u hmult8 conv8_bound
          rw [abs_sub_comm, abs_of_pos hδu_pos] at hdet
          have hKuR : (K_u : ℝ) ≤ 4700 := by exact_mod_cast hKu_lt_4700.le
          have hδ_lo : (7 / 10000 : ℝ) ≤ δ_u := by nlinarith
          have hKR : (K : ℝ) < 1000 := by nlinarith
          exact_mod_cast (by linarith : (K : ℝ) ≤ 6500000)
      have hΛ_ge := lam_ge_of_le_6500000 (by omega) hpos hcop hK_le_6500k
      have hSu_le29 : S_u ≤ 29 := by
        by_contra h30
        have h2_30 : (2 ^ 30 : ℝ) ≤ (2 : ℝ) ^ S_u := by
          have : 2 ^ 30 ≤ 2 ^ S_u := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have h6ub : (6 : ℝ) / Λ ≤ 600000000 := by rw [div_le_iff₀ hΛ_pos]; nlinarith
        have hnum : (600000000 : ℝ) < (2 ^ 30 : ℝ) := by norm_num
        linarith
      have hKu_le18 : K_u ≤ 18 := by
        by_contra h19
        have h3_19 : (3 ^ 19 : ℝ) ≤ (3 : ℝ) ^ K_u := by
          have : 3 ^ 19 ≤ 3 ^ K_u := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have h2_29 : (2 : ℝ) ^ S_u ≤ (2 ^ 29 : ℝ) := by
          have : 2 ^ S_u ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) hSu_le29
          exact_mod_cast this
        have hnum : 2 * (2 ^ 29 : ℝ) < (3 ^ 19 : ℝ) := by norm_num
        linarith
      by_cases hmult4 : K_u * 19 = S_u * 12
      · exfalso
        have h12 : 12 ∣ K_u := coprime_12_19.dvd_of_dvd_mul_right ⟨S_u, by linarith⟩
        have hKu12 : K_u = 12 := by
          have hge12 : 12 ≤ K_u := Nat.le_of_dvd hKu_pos h12
          rcases h12 with ⟨t, ht⟩; have : t = 1 := by omega
          omega
        have hSu19 : S_u = 19 := by nlinarith
        have hδ12 : (13 / 1000 : ℝ) ≤ δ_u := by dsimp [δ_u]; rw [hKu12, hSu19]; push_cast; linarith
        have hK54 : K < 665 := by
          have hKR : (K : ℝ) < 60 := by nlinarith
          exact_mod_cast (by linarith : (K : ℝ) < 665)
        have hΛ_hi := lam_ge_of_lt_665 (by omega) hpos hK54
        have h2_19 : (2 : ℝ) ^ S_u = 524288 := by rw [hSu19]; norm_num
        have h6ub : (6 : ℝ) / Λ ≤ 6100 := by rw [div_le_iff₀ hΛ_pos]; nlinarith
        linarith
      · have hdet4 := linear_form_lower_of_convergent 12 19 K_u S_u hmult4 conv4_bound
        rw [abs_sub_comm, abs_of_pos hδu_pos] at hdet4
        have hKuR : (K_u : ℝ) ≤ 18 := by exact_mod_cast hKu_le18
        have hδ_lo : (367 / 10000 : ℝ) ≤ δ_u := by nlinarith
        have hKR : (K : ℝ) < 19 := by nlinarith
        have hnat : K < 19 := by exact_mod_cast hKR
        omega

private lemma no_r1_case_B_ge2
    (K S K_v S_v : ℕ)
    (hK3 : 3 ≤ K) (hpos : 3 ^ K < 2 ^ S) (hcop : Nat.Coprime K S)
    (hKv_ge2 : 2 ≤ K_v) (hKv_bez : K_v * S + 1 = K * S_v)
    (h2Sv_lt : (2 : ℝ) ^ S_v < 4 / (1 - Real.exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)))) :
    K ≤ 18 := by
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  have hΛ_pos : 0 < Λ := by
    dsimp [Λ]
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hpos : (3 : ℝ) ^ K < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have ⟨hl2a, hl2b⟩ := log2_hi_prec
  have ⟨hl3a, hl3b⟩ := log3_hi_prec
  have hKv_pos : 1 ≤ K_v := by omega
  have hDv_pos : 3 ^ K_v < 2 ^ S_v := by
    have hpowK : (3 ^ K_v) ^ K < (2 ^ S_v) ^ K := by
      rw [← pow_mul, ← pow_mul, mul_comm K_v K, mul_comm S_v K, ← hKv_bez]
      calc 3 ^ (K * K_v) = (3 ^ K) ^ K_v := by rw [pow_mul]
        _ < (2 ^ S) ^ K_v := Nat.pow_lt_pow_left hpos (by omega)
        _ = 2 ^ (K_v * S) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (K_v * S + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact (Nat.pow_lt_pow_iff_left (by omega : K ≠ 0)).mp hpowK
  have hSv_ge4 : 4 ≤ S_v := by
    by_contra hle
    have h3 : 9 ≤ 3 ^ K_v := calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ K_v := Nat.pow_le_pow_right (by norm_num) hKv_ge2
    have h2 : 2 ^ S_v ≤ 8 := calc 2 ^ S_v ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 := by norm_num
    omega
  have hΛ_lt1 : Λ < 1 := by
    by_contra hge
    have h1m := one_sub_exp_neg_ge_half_of_ge1 (not_lt.mp hge)
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ S_v := by
      have : 16 ≤ 2 ^ S_v := calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) hSv_ge4
      exact_mod_cast this
    have : (2 : ℝ) ^ S_v < 8 := by
      calc (2 : ℝ) ^ S_v < 4 / (1 - Real.exp (-Λ)) := h2Sv_lt
        _ ≤ 4 / (1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1m
        _ = 8 := by norm_num
    linarith
  have h2Sv_lt_8Λ : (2 : ℝ) ^ S_v < 8 / Λ := by
    have h1m := one_sub_exp_neg_ge_half hΛ_pos.le hΛ_lt1.le
    calc (2 : ℝ) ^ S_v < 4 / (1 - Real.exp (-Λ)) := h2Sv_lt
      _ ≤ 4 / (Λ / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1m
      _ = 8 / Λ := by ring
  set Λ_v : ℝ := (S_v : ℝ) * Real.log 2 - (K_v : ℝ) * Real.log 3
  have hΛv_pos : 0 < Λ_v := by
    dsimp [Λ_v]
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hDv_pos : (3 : ℝ) ^ K_v < (2 : ℝ) ^ S_v)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hrel : (K_v : ℝ) * Λ = (K : ℝ) * Λ_v - Real.log 2 := by
    dsimp [Λ, Λ_v]
    have hBezR : (K_v : ℝ) * (S : ℝ) + 1 = (K : ℝ) * (S_v : ℝ) := by exact_mod_cast hKv_bez
    linear_combination Real.log 2 * hBezR
  have hKΛv_lt : (K : ℝ) * Λ_v < (K_v : ℝ) + 1 := by nlinarith
  have hKv_lt_4700 : K_v < 4700 := by
    have hrhin_v := two_log_power_bound_fortysix_fifths S_v K_v hKv_pos
    rw [abs_of_pos hΛv_pos] at hrhin_v
    have hrhin_K := two_log_power_bound_fortysix_fifths S K (by omega)
    rw [abs_of_pos hΛ_pos] at hrhin_K
    have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (176 : ℕ) := pow_pos (by norm_num) 176
    have hK_ub : (K : ℝ) ≤ 2 * (10 : ℝ) ^ 176 * (K_v : ℝ) ^ (51 / 5 : ℝ) := by
      have hinv : 1 / Λ_v ≤ (10 : ℝ) ^ 176 * (K_v : ℝ) ^ (46 / 5 : ℝ) := by
        rw [div_le_iff₀ hΛv_pos, mul_comm]
        exact (div_le_iff₀ (mul_pos h10_pos (Real.rpow_pos_of_pos (by exact_mod_cast hKv_pos) _))).mp hrhin_v
      have hK_lt : (K : ℝ) < ((K_v : ℝ) + 1) * (1 / Λ_v) := by
        rw [mul_one_div, lt_div_iff₀ hΛv_pos]; exact hKΛv_lt
      have hKv1 : (K_v : ℝ) + 1 ≤ 2 * (K_v : ℝ) := by
        have : (1 : ℝ) ≤ (K_v : ℝ) := by exact_mod_cast hKv_pos
        linarith
      have hpow_mul : (K_v : ℝ) * (K_v : ℝ) ^ (46 / 5 : ℝ) = (K_v : ℝ) ^ (51 / 5 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (K_v : ℝ)]
        rw [← Real.rpow_add (by exact_mod_cast hKv_pos)]; norm_num
      calc (K : ℝ) ≤ ((K_v : ℝ) + 1) * (1 / Λ_v) := hK_lt.le
        _ ≤ (2 * (K_v : ℝ)) * ((10 : ℝ) ^ 176 * (K_v : ℝ) ^ (46 / 5 : ℝ)) :=
            mul_le_mul hKv1 hinv (div_nonneg zero_le_one hΛv_pos.le) (by positivity)
        _ = 2 * (10 : ℝ) ^ 176 * ((K_v : ℝ) * (K_v : ℝ) ^ (46 / 5 : ℝ)) := by ring
        _ = 2 * (10 : ℝ) ^ 176 * (K_v : ℝ) ^ (51 / 5 : ℝ) := by rw [hpow_mul]
    have h3_ub : (3 : ℝ) ^ K_v < 12 * (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := by
      have hinvK : 1 / Λ ≤ (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := by
        rw [div_le_iff₀ hΛ_pos, mul_comm]
        exact (div_le_iff₀ (mul_pos h10_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < K)) _))).mp hrhin_K
      have h3lt2 : (3 : ℝ) ^ K_v < (2 : ℝ) ^ S_v := by exact_mod_cast hDv_pos
      calc (3 : ℝ) ^ K_v < (2 : ℝ) ^ S_v := h3lt2
        _ < 8 / Λ := h2Sv_lt_8Λ
        _ = 8 * (1 / Λ) := by ring
        _ ≤ 12 * (1 / Λ) := by
            have : (0 : ℝ) ≤ 1 / Λ := div_nonneg zero_le_one hΛ_pos.le; linarith
        _ ≤ 12 * ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvK (by norm_num)
        _ = 12 * (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := by ring
    exact rhin_cutoff_lt_4700 hKv_pos (by omega) h3_ub hK_ub
  have hK_le_6500k : K ≤ 6500000 := by
    have hmult8 : K_v * 1054 ≠ S_v * 665 := by
      intro heq
      have h1054 : (1054 : ℝ) * Real.log 2 < (665 : ℝ) * Real.log 3 := by linarith
      have hR : (K_v : ℝ) * 1054 = (S_v : ℝ) * 665 := by exact_mod_cast heq
      have : (K_v : ℝ) * ((1054 : ℝ) * Real.log 2 - (665 : ℝ) * Real.log 3) = 665 * Λ_v := by
        dsimp [Λ_v]; linear_combination Real.log 2 * hR
      nlinarith
    have hdet := linear_form_lower_of_convergent 665 1054 K_v S_v hmult8 conv8_bound
    rw [abs_of_pos hΛv_pos] at hdet
    have hKvR : (K_v : ℝ) ≤ 4700 := by exact_mod_cast hKv_lt_4700.le
    have hΛv_lo : (73 / 100000 : ℝ) ≤ Λ_v := by nlinarith
    have hKR : (K : ℝ) < 6450000 := by nlinarith
    exact_mod_cast (by linarith : (K : ℝ) ≤ 6500000)
  have hΛ_ge := lam_ge_of_le_6500000 (by omega) hpos hcop hK_le_6500k
  have hSv_le29 : S_v ≤ 29 := by
    by_contra h30
    have h2_30 : (2 ^ 30 : ℝ) ≤ (2 : ℝ) ^ S_v := by
      have : 2 ^ 30 ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h8ub : (8 : ℝ) / Λ ≤ 800000000 := by rw [div_le_iff₀ hΛ_pos]; nlinarith
    have hnum : (800000000 : ℝ) < (2 ^ 30 : ℝ) := by norm_num
    linarith
  have hKv_le18 : K_v ≤ 18 := by
    by_contra h19
    have h3_19 : (3 ^ 19 : ℝ) ≤ (3 : ℝ) ^ K_v := by
      have : 3 ^ 19 ≤ 3 ^ K_v := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h2_29 : (2 : ℝ) ^ S_v ≤ (2 ^ 29 : ℝ) := by
      have : 2 ^ S_v ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) hSv_le29
      exact_mod_cast this
    have h3lt2 : (3 : ℝ) ^ K_v < (2 : ℝ) ^ S_v := by exact_mod_cast hDv_pos
    have hnum : (2 ^ 29 : ℝ) < (3 ^ 19 : ℝ) := by norm_num
    linarith
  have hmult4 : K_v * 19 ≠ S_v * 12 := by
    intro heq
    have h19 : (19 : ℝ) * Real.log 2 < (12 : ℝ) * Real.log 3 := by linarith
    have hR : (K_v : ℝ) * 19 = (S_v : ℝ) * 12 := by exact_mod_cast heq
    have : (K_v : ℝ) * ((19 : ℝ) * Real.log 2 - (12 : ℝ) * Real.log 3) = 12 * Λ_v := by
      dsimp [Λ_v]; linear_combination Real.log 2 * hR
    nlinarith
  have hdet4 := linear_form_lower_of_convergent 12 19 K_v S_v hmult4 conv4_bound
  rw [abs_of_pos hΛv_pos] at hdet4
  have hKvR18 : (K_v : ℝ) ≤ 18 := by exact_mod_cast hKv_le18
  have hΛv_lo4 : (36 / 1000 : ℝ) ≤ Λ_v := by nlinarith
  have hK_lt665 : K < 665 := by
    have hKR : (K : ℝ) < 530 := by nlinarith
    exact_mod_cast (by linarith : (K : ℝ) < 665)
  have hΛ_ge665 := lam_ge_of_lt_665 (by omega) hpos hK_lt665
  have hSv_le12 : S_v ≤ 12 := by
    by_contra h13
    have h2_13 : (2 ^ 13 : ℝ) ≤ (2 : ℝ) ^ S_v := by
      have : 2 ^ 13 ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h8ub : (8 : ℝ) / Λ ≤ 8090 := by rw [div_le_iff₀ hΛ_pos]; nlinarith
    have hnum : (8090 : ℝ) < (2 ^ 13 : ℝ) := by norm_num
    linarith
  have hKv_le7 : K_v ≤ 7 := by
    by_contra h8
    have h3_8 : (3 ^ 8 : ℝ) ≤ (3 : ℝ) ^ K_v := by
      have : 3 ^ 8 ≤ 3 ^ K_v := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h2_12 : (2 : ℝ) ^ S_v ≤ (2 ^ 12 : ℝ) := by
      have : 2 ^ S_v ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hSv_le12
      exact_mod_cast this
    have h3lt2 : (3 : ℝ) ^ K_v < (2 : ℝ) ^ S_v := by exact_mod_cast hDv_pos
    have hnum : (2 ^ 12 : ℝ) < (3 ^ 8 : ℝ) := by norm_num
    linarith
  have hΛ_ub : Λ < 8 / (2 : ℝ) ^ S_v := (lt_div_iff₀ (by positivity)).mpr (by
    have := (lt_div_iff₀ hΛ_pos).mp h2Sv_lt_8Λ; linarith)
  have hrel' : (K : ℝ) * ((S_v : ℝ) * Real.log 2 - (K_v : ℝ) * Real.log 3) = (K_v : ℝ) * Λ + Real.log 2 := by
    dsimp [Λ_v] at hrel; linarith
  have hstep_K : ∀ (smin : ℕ) (lv_lo lam_hi : ℝ),
      smin ≤ S_v →
      lv_lo ≤ (S_v : ℝ) * Real.log 2 - (K_v : ℝ) * Real.log 3 →
      Λ < lam_hi →
      0 < lv_lo →
      (K_v : ℝ) * lam_hi + Real.log 2 ≤ 18 * lv_lo →
      K ≤ 18 := by
    intro _ lv_lo lam_hi _ hlv hlam hlvp h18
    have hKR : (K : ℝ) ≤ 18 := by nlinarith
    exact_mod_cast hKR
  interval_cases K_v
  · have hSv4 : 4 ≤ S_v := hSv_ge4
    have hSvR : (4 : ℝ) ≤ (S_v : ℝ) := by exact_mod_cast hSv4
    have hΛ_half : Λ < 1 / 2 := by
      have : (16 : ℝ) ≤ (2 : ℝ) ^ S_v := by
        exact_mod_cast (show 16 ≤ 2 ^ S_v from calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) hSv4)
      calc Λ < 8 / (2 : ℝ) ^ S_v := hΛ_ub
        _ ≤ 8 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        _ = 1 / 2 := by norm_num
    exact hstep_K 4 (57 / 100) (1 / 2) hSv4 (by push_cast; nlinarith) hΛ_half (by norm_num) (by push_cast; linarith)
  · have hSv5 : 5 ≤ S_v := by
      by_contra h; have : 2 ^ S_v ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hSvR : (5 : ℝ) ≤ (S_v : ℝ) := by exact_mod_cast hSv5
    have hΛ_q : Λ < 1 / 4 := by
      have : (32 : ℝ) ≤ (2 : ℝ) ^ S_v := by
        exact_mod_cast (show 32 ≤ 2 ^ S_v from calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) hSv5)
      calc Λ < 8 / (2 : ℝ) ^ S_v := hΛ_ub
        _ ≤ 8 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        _ = 1 / 4 := by norm_num
    exact hstep_K 5 (169 / 1000) (1 / 4) hSv5 (by push_cast; nlinarith) hΛ_q (by norm_num) (by push_cast; linarith)
  · have hSv7 : 7 ≤ S_v := by
      by_contra h; have : 2 ^ S_v ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hSvR : (7 : ℝ) ≤ (S_v : ℝ) := by exact_mod_cast hSv7
    have hΛ_16 : Λ < 1 / 16 := by
      have : (128 : ℝ) ≤ (2 : ℝ) ^ S_v := by
        exact_mod_cast (show 128 ≤ 2 ^ S_v from calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) hSv7)
      calc Λ < 8 / (2 : ℝ) ^ S_v := hΛ_ub
        _ ≤ 8 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        _ = 1 / 16 := by norm_num
    exact hstep_K 7 (45 / 100) (1 / 16) hSv7 (by push_cast; nlinarith) hΛ_16 (by norm_num) (by push_cast; linarith)
  · have hSv8 : 8 ≤ S_v := by
      by_contra h; have : 2 ^ S_v ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hSvR : (8 : ℝ) ≤ (S_v : ℝ) := by exact_mod_cast hSv8
    have hΛ_32 : Λ < 1 / 32 := by
      have : (256 : ℝ) ≤ (2 : ℝ) ^ S_v := by
        exact_mod_cast (show 256 ≤ 2 ^ S_v from calc 256 = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) hSv8)
      calc Λ < 8 / (2 : ℝ) ^ S_v := hΛ_ub
        _ ≤ 8 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        _ = 1 / 32 := by norm_num
    exact hstep_K 8 (52 / 1000) (1 / 32) hSv8 (by push_cast; nlinarith) hΛ_32 (by norm_num) (by push_cast; linarith)
  · have hSv10 : 10 ≤ S_v := by
      by_contra h; have : 2 ^ S_v ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hSvR : (10 : ℝ) ≤ (S_v : ℝ) := by exact_mod_cast hSv10
    have hΛ_128 : Λ < 1 / 128 := by
      have : (1024 : ℝ) ≤ (2 : ℝ) ^ S_v := by
        exact_mod_cast (show 1024 ≤ 2 ^ S_v from calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) hSv10)
      calc Λ < 8 / (2 : ℝ) ^ S_v := hΛ_ub
        _ ≤ 8 / 1024 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        _ = 1 / 128 := by norm_num
    exact hstep_K 10 (33 / 100) (1 / 128) hSv10 (by push_cast; nlinarith) hΛ_128 (by norm_num) (by push_cast; linarith)
  · have hSv12 : 12 ≤ S_v := by
      by_contra h; have : 2 ^ S_v ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hSvR : (12 : ℝ) ≤ (S_v : ℝ) := by exact_mod_cast hSv12
    have hΛ_512 : Λ < 1 / 512 := by
      have : (4096 : ℝ) ≤ (2 : ℝ) ^ S_v := by
        exact_mod_cast (show 4096 ≤ 2 ^ S_v from calc 4096 = 2 ^ 12 := by norm_num
          _ ≤ 2 ^ S_v := Nat.pow_le_pow_right (by norm_num) hSv12)
      calc Λ < 8 / (2 : ℝ) ^ S_v := hΛ_ub
        _ ≤ 8 / 4096 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        _ = 1 / 512 := by norm_num
    exact hstep_K 12 (62 / 100) (1 / 512) hSv12 (by push_cast; nlinarith) hΛ_512 (by norm_num) (by push_cast; linarith)

/-- **Pillar 2, Theorem 3 (Unconditional ALL-`K` Exclusion of Nontrivial `r = 1` Near-Sturmian `3x + 1` Cycles — ZERO `2^{71}` Floor!).**
For EVERY `K ≥ 2`, EVERY `S ≥ K` with `3^K < 2^S`, and EVERY `r = 1` near-Sturmian perturbation
`w₁` of `sturmWord K S` (`IsR1SturmPerturb K S w₁ m σ`), `w₁` CANNOT generate a positive integer
cycle of `3x + 1`: `¬ (∀ r : Fin K, (2^S - 3^K) ∣ Q_carry 3 K (rotWord r.val w₁))`. -/
theorem no_nontrivial_r1_sturmian_collatz_cycle
    (K S m : ℕ) (σ : ℤ) (w₁ : Fin K → ℕ)
    (hK : 2 ≤ K) (hS : K ≤ S) (hpos : 3 ^ K < 2 ^ S)
    (hpert : IsR1SturmPerturb K S w₁ m σ) :
    ¬ (∀ r : Fin K, (2 ^ S - 3 ^ K) ∣ Q_carry 3 K (rotWord r.val w₁)) := by
  intro hcyc
  have hS_eq : prefSum w₁ K = S := hpert.2.2.2.2.1
  have hS_le_2K : S ≤ 2 * K := by
    have := collatz_cycle_S_le_2K K w₁ (by omega) (by rwa [hS_eq]) (by rwa [hS_eq])
    rwa [hS_eq] at this
  have hS_gt_K : K + 1 ≤ S := by
    by_contra hle
    have hSK : S = K := by omega
    rw [hSK] at hpos
    have : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  by_cases hcop : Nat.Coprime K S
  · have hS_le_2Km1 : S ≤ 2 * K - 1 := by
      by_contra hge
      have hS2K : S = 2 * K := by omega
      rw [hS2K] at hcop
      have : Nat.gcd K (2 * K) = K := Nat.gcd_eq_left (dvd_mul_left K 2)
      rw [Nat.coprime_iff_gcd_eq_one, this] at hcop; omega
    have hK3 : 3 ≤ K := by
      by_contra hlt
      have hK2 : K = 2 := by omega
      have hS3 : S = 3 := by omega
      rw [hK2, hS3] at hpos; norm_num at hpos
    rcases exists_bezout_Ku_Su K S (by omega) hcop with ⟨K_u, S_u, hKu_pos, hKu_lt, hBez⟩
    have hdvd0 : (2 ^ S - 3 ^ K) ∣ Q_carry 3 K w₁ := by
      have h0 := hcyc ⟨0, by omega⟩
      have hrot0 : rotWord 0 w₁ = w₁ := by
        ext j; unfold rotWord; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
      rwa [hrot0] at h0
    by_cases heq_rot : w₁ = rotWord K_u (sturmWord K S)
    · rw [heq_rot] at hdvd0
      exact theorem_sturmian_universal_gcd_one_and_no_nontrivial_cycle.2.2.1 K S K_u
        (by omega) hS hcop hpos hdvd0
    have hval := r1_bezout_valuation_bound K S K_u S_u m σ w₁ hK3 hS_gt_K hS_le_2Km1 hpos hcop
      hKu_pos hKu_lt hBez hpert heq_rot hdvd0
    have hSu_pos : 1 ≤ S_u := by nlinarith
    have hSu_lt : S_u + 1 < S := by
      have : K * (S_u + 1) < K * S := by nlinarith
      exact (Nat.mul_lt_mul_left (by omega)).mp this
    have hKv_bez : (K - K_u) * S + 1 = K * (S - S_u) := by
      have h1 : ((K - K_u) + K_u) * S = K * S := by rw [Nat.sub_add_cancel (le_of_lt hKu_lt)]
      have h2 : K * (S - S_u) + K * S_u = K * S := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      nlinarith
    rcases lt_or_gt_of_ne hval.1 with hm_lt | hm_gt
    · have hK18 := no_r1_case_A K S K_u S_u hK3 hS_gt_K hS_le_2Km1 hpos hcop hKu_pos hKu_lt hSu_pos hBez
        (hval.2.1 hm_lt).2
      exact kill_small_r1_le_18 K S K_u S_u m σ w₁ hK3 hK18 hS_gt_K hS_le_2Km1 hpos hcop
        hKv_bez hval.1 hpert hdvd0
    · by_cases hKv1 : K - K_u = 1
      · have hSv2 : S - S_u = 2 := by
          have : S + 1 = K * (S - S_u) := by rw [hKv1, one_mul] at hKv_bez; exact hKv_bez
          have : K * (S - S_u) ≤ 2 * K := by omega
          have : S - S_u ≤ 2 := by nlinarith
          omega
        have hS2K1 : S = 2 * K - 1 := by rw [hKv1, one_mul, hSv2] at hKv_bez; omega
        by_cases hK6 : 6 ≤ K
        · have hKu_eq : K_u = K - 1 := by omega
          rw [hS2K1] at hpert hdvd0
          rw [hKu_eq, hS2K1] at heq_rot
          exact no_r1_at_S_eq_2K_sub_1 K m σ w₁ hK6 hpert heq_rot hdvd0
        · exact kill_small_r1_le_18 K S K_u S_u m σ w₁ hK3 (by omega) hS_gt_K hS_le_2Km1 hpos hcop
            hKv_bez hval.1 hpert hdvd0
      · have hK18 := no_r1_case_B_ge2 K S (K - K_u) (S - S_u) hK3 hpos hcop (by omega) hKv_bez
          (hval.2.2 hm_gt).2
        exact kill_small_r1_le_18 K S K_u S_u m σ w₁ hK3 hK18 hS_gt_K hS_le_2Km1 hpos hcop
          hKv_bez hval.1 hpert hdvd0
  · have hg : 2 ≤ Nat.gcd K S := by
      rw [Nat.coprime_iff_gcd_eq_one] at hcop
      have hpos_g : 0 < Nat.gcd K S := Nat.gcd_pos_of_pos_left S (by omega)
      omega
    have hkill := no_r1_sturmian_cycle_noncoprime 3 K S m 0 σ w₁ ⟨1, by norm_num⟩ (by norm_num)
      hK hS_gt_K hg hpert
    push_cast at hkill
    have habs : Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 2 ^ S - 3 ^ K := by
      have : ((2 ^ S - 3 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
        rw [Nat.cast_sub (le_of_lt hpos)]; push_cast; rfl
      rw [← this, Int.natAbs_natCast]
    rw [habs] at hkill
    exact hkill (hcyc ⟨0, by omega⟩)

/-! ### Pillar 2, Theorem 4: Universal Zero-Baker `δ`-Affine-Sturmian GCD Theorem -/

/-- **Pillar 2, Theorem 4 (Universal Zero-Baker `δ`-Affine-Sturmian Bézout Theorem).**
For EVERY odd `q ≥ 3`, EVERY `δ ≥ 1`, EVERY `K ≥ 1`, `S' ≥ 1` with `Nat.Coprime K S'`,
EVERY `c₀ : ℕ`, and EVERY rotation `r`,
`Nat.gcd (Int.natAbs ((2:ℤ)^S - (q:ℤ)^K)) (Q_carry q K (rotWord r (deltaAffineSturmWord δ K S' c₀))) ∣ (2^δ - 1)`! -/
theorem delta_affine_sturmian_gcd_dvd
    (q δ K S' c₀ r : ℕ)
    (hq_odd : Odd q) (_hq3 : 3 ≤ q) (_hδ : 1 ≤ δ) (hK : 1 ≤ K) (hS' : 1 ≤ S')
    (hcop : Nat.Coprime K S') (_hposS : 1 ≤ δ * S' + c₀ * K) :
    let w := deltaAffineSturmWord δ K S' c₀
    let S := prefSum w K
    Nat.gcd (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) (Q_carry q K (rotWord r w)) ∣ (2 ^ δ - 1) := by
  intro w S
  have hps_aff : ∀ j : ℕ, j ≤ K → prefSum w j = δ * prefSum (sturmWord K S') j + c₀ * j := by
    intro j hj
    induction j with
    | zero => simp [prefSum_zero_eq]
    | succ t ih =>
      rw [prefSum_succ_eq w t (by omega), prefSum_succ_eq (sturmWord K S') t (by omega), ih (by omega)]
      dsimp [w, deltaAffineSturmWord]; ring
  have hS_val : S = δ * S' + c₀ * K := by
    dsimp [S]; rw [hps_aff K le_rfl, prefSum_sturmWord_eq K S' (by omega) K le_rfl,
      Nat.mul_div_cancel_left S' (by omega)]
  have hS_pos : 1 ≤ S := by omega
  by_cases hK1 : K = 1
  · subst hK1
    have hQ1 : Q_carry q 1 (rotWord r w) = 1 := by unfold Q_carry; simp [prefSum_zero_eq]
    rw [hQ1, Nat.gcd_one_right]; exact one_dvd _
  · have hK2 : 2 ≤ K := by omega
    set D := Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)
    set d := Nat.gcd D (Q_carry q K (rotWord r w))
    have hdD : d ∣ D := Nat.gcd_dvd_left _ _
    have hdQr : d ∣ Q_carry q K (rotWord r w) := Nat.gcd_dvd_right _ _
    have hdQ : d ∣ Q_carry q K w :=
      (dvd_Q_carry_rotWord_iff q K r d w hK hq_odd hS_pos hdD).mp hdQr
    rcases exists_bezout_Ku_Su K S' hK2 hcop with ⟨K_u, S'_u, hKu_pos, hKu_lt, hBez⟩
    set K_v := K - K_u
    have hrot_sturm : ∀ j : ℕ, j ≤ K →
        prefSum (rotWord K_u (sturmWord K S')) j =
          if j = K_v then prefSum (sturmWord K S') j + 1 else prefSum (sturmWord K S') j := by
      intro j hj
      have hcop' : Nat.Coprime K (S' + K) := by simpa [Nat.coprime_add_self_right] using hcop
      have hBez' : K_u * (S' + K) = K * (S'_u + K_u) + 1 := by nlinarith
      have hplus := sturmWord_rot_Kv_is_plus1 K (S' + K) K_u (S'_u + K_u) hK2 (by omega) hcop'
        hKu_pos hKu_lt hBez' j hj
      have hshift_w : ∀ t : Fin K, sturmWord K (S' + K) t = sturmWord K S' t + 1 := by
        intro t; unfold sturmWord sturmPrefix
        have h1 : (t.val + 1) * (S' + K) = (t.val + 1) * S' + K * (t.val + 1) := by ring
        have h2 : t.val * (S' + K) = t.val * S' + K * t.val := by ring
        rw [h1, h2, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega)]
        have hle : (t.val * S') / K ≤ ((t.val + 1) * S') / K :=
          Nat.div_le_div_right (by nlinarith)
        omega
      have hps_add : ∀ (v : Fin K → ℕ) (t : ℕ), t ≤ K →
          prefSum (fun x => v x + 1) t = prefSum v t + t := by
        intro v t ht
        induction t with
        | zero => simp [prefSum_zero_eq]
        | succ u ih =>
          rw [prefSum_succ_eq _ u (by omega), prefSum_succ_eq _ u (by omega), ih (by omega)]; ring
      have hrot_eq1 : rotWord K_u (sturmWord K (S' + K)) = fun x => rotWord K_u (sturmWord K S') x + 1 := by
        ext x; unfold rotWord; exact hshift_w _
      have hst_eq1 : sturmWord K (S' + K) = fun x => sturmWord K S' x + 1 := funext hshift_w
      rw [hrot_eq1, hst_eq1, hps_add _ j hj, hps_add _ j hj] at hplus
      split_ifs at hplus ⊢ <;> omega
    have hps_rot_aff : ∀ j : ℕ, j ≤ K →
        prefSum (rotWord K_u w) j = δ * prefSum (rotWord K_u (sturmWord K S')) j + c₀ * j := by
      intro j hj
      induction j with
      | zero => simp [prefSum_zero_eq]
      | succ t ih =>
        rw [prefSum_succ_eq _ t (by omega), prefSum_succ_eq _ t (by omega), ih (by omega)]
        dsimp [w, rotWord, deltaAffineSturmWord]; ring
    have hQ_diff : (Q_carry q K (rotWord K_u w) : ℤ) - (Q_carry q K w : ℤ) =
        ((2 ^ δ - 1 : ℕ) : ℤ) * (q : ℤ) ^ (K - 1 - K_v) * (2 : ℤ) ^ prefSum w K_v := by
      unfold Q_carry; push_cast; rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin K,
          ((q : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum (rotWord K_u w) j.val -
            (q : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum w j.val) =
          if j = ⟨K_v, by omega⟩ then
            ((2 ^ δ - 1 : ℕ) : ℤ) * (q : ℤ) ^ (K - 1 - K_v) * (2 : ℤ) ^ prefSum w K_v
          else 0 := by
        intro j
        rw [hps_rot_aff j.val (le_of_lt j.isLt), hrot_sturm j.val (le_of_lt j.isLt)]
        by_cases hj : j = ⟨K_v, by omega⟩
        · subst hj
          simp only [↓reduceIte]
          have hpsKv := hps_aff K_v (by omega)
          have hexp : δ * (prefSum (sturmWord K S') K_v + 1) + c₀ * K_v = prefSum w K_v + δ := by
            rw [hpsKv]; ring
          rw [hexp, pow_add, Nat.cast_sub (Nat.one_le_two_pow)]
          push_cast; ring
        · have hne : j.val ≠ K_v := fun h => hj (Fin.ext h)
          simp only [hj, hne, ↓reduceIte, ← hps_aff j.val (le_of_lt j.isLt), sub_self]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
      simp
    have hshift := theorem_universal_shift_difference_and_5x_r1_counterexamples.1 K K_u q hKu_lt w
    dsimp only at hshift
    rw [hQ_diff] at hshift
    have hdDz : (d : ℤ) ∣ (2 : ℤ) ^ S - (q : ℤ) ^ K := Int.natCast_dvd.mpr hdD
    have hdQz : (d : ℤ) ∣ (Q_carry q K w : ℤ) := Int.natCast_dvd_natCast.mpr hdQ
    have hdRHS : (d : ℤ) ∣
        (2 : ℤ) ^ prefSum w K_u * (((2 ^ δ - 1 : ℕ) : ℤ) * (q : ℤ) ^ (K - 1 - K_v) * (2 : ℤ) ^ prefSum w K_v) := by
      rw [← hshift]
      exact dvd_sub (dvd_mul_of_dvd_left hdDz _) (dvd_mul_of_dvd_right hdQz _)
    have hdRHSn : d ∣ (2 ^ (prefSum w K_u + prefSum w K_v) * q ^ (K - 1 - K_v)) * (2 ^ δ - 1) := by
      have hrew : (2 : ℤ) ^ prefSum w K_u *
          (((2 ^ δ - 1 : ℕ) : ℤ) * (q : ℤ) ^ (K - 1 - K_v) * (2 : ℤ) ^ prefSum w K_v) =
          (((2 ^ (prefSum w K_u + prefSum w K_v) * q ^ (K - 1 - K_v)) * (2 ^ δ - 1) : ℕ) : ℤ) := by
        push_cast; rw [pow_add]; ring
      rw [hrew] at hdRHS; exact_mod_cast hdRHS
    have hcop_2q := coprime_diff_two_pow_odd_pow_local q K S hq_odd hK hS_pos
    have hd_cop_mon : Nat.Coprime d (2 ^ (prefSum w K_u + prefSum w K_v) * q ^ (K - 1 - K_v)) :=
      ((Nat.Coprime.coprime_dvd_left hdD hcop_2q.1).pow_right _).mul_right
        ((Nat.Coprime.coprime_dvd_left hdD hcop_2q.2).pow_right _)
    exact hd_cop_mon.dvd_of_dvd_mul_left hdRHSn

/-! ### Pillar 2, Theorem 5: Zero-Baker Exclusion of ALL `δ = 2` & `δ = 3` Affine-Sturmian `3x + 1` Cycles -/

private lemma two_pow_sub_three_pow_eq_seven (K S : ℕ) (hK : 1 ≤ K) (hS : 1 ≤ S)
    (hpos : 3 ^ K < 2 ^ S) (heq : 2 ^ S - 3 ^ K = 7) :
    K = 2 ∧ S = 4 := by
  have hS3 : 3 ≤ S := by
    by_contra hlt
    have h2le : 2 ^ S ≤ 4 := calc 2 ^ S ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 := by norm_num
    have h3ge : 3 ≤ 3 ^ K := calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    omega
  have h8 : 2 ^ S % 8 = 0 := by
    rw [show S = (S - 3) + 3 by omega, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]; simp
  have h3mod8 : 3 ^ K % 8 = 1 := by omega
  have hKeven : Even K := by
    rcases Nat.even_or_odd K with he | ⟨k, rfl⟩
    · exact he
    · exfalso
      have hpow : 3 ^ (2 * k + 1) % 8 = 3 := by
        rw [pow_succ, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num, Nat.mul_mod, Nat.pow_mod]
        norm_num
      rw [hpow] at h3mod8; omega
  have h3 : 3 ^ K % 3 = 0 := by
    rw [show K = (K - 1) + 1 by omega, pow_succ]; simp
  have h2mod3 : 2 ^ S % 3 = 1 := by omega
  have hSeven : Even S := by
    rcases Nat.even_or_odd S with he | ⟨s, rfl⟩
    · exact he
    · exfalso
      have hpow : 2 ^ (2 * s + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_mod, Nat.pow_mod]
        norm_num
      omega
  rcases hKeven with ⟨n, rfl⟩
  rcases hSeven with ⟨m, rfl⟩
  have hlt : 3 ^ n < 2 ^ m := by
    have : (3 ^ n) ^ 2 < (2 ^ m) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm n 2, mul_comm m 2]
      simpa [two_mul] using hpos
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp this
  have hfac : (2 ^ m - 3 ^ n) * (2 ^ m + 3 ^ n) = 7 := by
    have hsq : 2 ^ (m + m) - 3 ^ (n + n) = (2 ^ m - 3 ^ n) * (2 ^ m + 3 ^ n) := by
      have hz : ((2 ^ (m + m) - 3 ^ (n + n) : ℕ) : ℤ) =
          (((2 ^ m - 3 ^ n) * (2 ^ m + 3 ^ n) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hpos.le, Nat.cast_mul, Nat.cast_sub hlt.le]
        push_cast; rw [pow_add, pow_add]; ring
      exact_mod_cast hz
    linarith
  have hsum_dvd : (2 ^ m + 3 ^ n) ∣ 7 := ⟨2 ^ m - 3 ^ n, by linarith⟩
  have hsum_ge2 : 2 ≤ 2 ^ m + 3 ^ n := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    omega
  have hsum7 : 2 ^ m + 3 ^ n = 7 := by
    have : (2 ^ m + 3 ^ n) = 1 ∨ (2 ^ m + 3 ^ n) = 7 :=
      (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hsum_dvd
    omega
  have hdiff1 : 2 ^ m - 3 ^ n = 1 := by nlinarith
  have h2m4 : 2 ^ m = 4 := by omega
  have h3n3 : 3 ^ n = 3 := by omega
  have hm2 : m = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    · have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have hn1 : n = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n = 0 := by omega
      subst this; norm_num at h3n3
    · have : 3 ^ 2 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  omega

/-- **Pillar 2, Theorem 5 (Zero-Baker Exclusion of ALL Nontrivial `δ = 2` and `δ = 3` Affine-Sturmian `3x + 1` Cycles).**
For EVERY `δ ∈ {2, 3}`, EVERY `K ≥ 2`, `S' ≥ 1` with `Nat.Coprime K S'`, EVERY `c₀ : ℕ`,
and EVERY rotation `r`, letting `w := deltaAffineSturmWord δ K S' c₀` and `S := prefSum w K`:
if `3^K < 2^S`, then `¬ ((2^S - 3^K) ∣ Q_carry 3 K (rotWord r w))` — 100% ZERO BAKER! -/
theorem no_nontrivial_delta2_or_delta3_affine_sturmian_collatz_cycle
    (δ K S' c₀ r : ℕ) (hδ : δ = 2 ∨ δ = 3) (hK : 2 ≤ K) (hS' : 1 ≤ S')
    (hcop : Nat.Coprime K S')
    (hpos : 3 ^ K < 2 ^ prefSum (deltaAffineSturmWord δ K S' c₀) K) :
    ¬ ((2 ^ prefSum (deltaAffineSturmWord δ K S' c₀) K - 3 ^ K) ∣
      Q_carry 3 K (rotWord r (deltaAffineSturmWord δ K S' c₀))) := by
  intro hdvd
  set w := deltaAffineSturmWord δ K S' c₀
  set S := prefSum w K
  have hS_val : S = δ * S' + c₀ * K := by
    have hps : ∀ j ≤ K, prefSum w j = δ * prefSum (sturmWord K S') j + c₀ * j := by
      intro j hj; induction j with
      | zero => simp [prefSum_zero_eq]
      | succ t ih =>
        rw [prefSum_succ_eq _ t (by omega), prefSum_succ_eq _ t (by omega), ih (by omega)]
        dsimp [w, deltaAffineSturmWord]; ring
    dsimp [S]; rw [hps K le_rfl, prefSum_sturmWord_eq K S' (by omega) K le_rfl,
      Nat.mul_div_cancel_left S' (by omega)]
  have hS_pos : 1 ≤ S := by rcases hδ with rfl | rfl <;> nlinarith
  have hgcd : Nat.gcd (Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K)) (Q_carry 3 K (rotWord r w)) ∣ (2 ^ δ - 1) :=
    delta_affine_sturmian_gcd_dvd 3 δ K S' c₀ r ⟨1, by norm_num⟩ (by norm_num)
      (by rcases hδ with rfl | rfl <;> omega) (by omega) hS' hcop (by omega)
  have habs : Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 2 ^ S - 3 ^ K := by
    have : ((2 ^ S - 3 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
      rw [Nat.cast_sub (le_of_lt hpos)]; push_cast; rfl
    rw [← this, Int.natAbs_natCast]
  rw [habs] at hgcd
  have hD_dvd : (2 ^ S - 3 ^ K) ∣ (2 ^ δ - 1) := by
    have heq : Nat.gcd (2 ^ S - 3 ^ K) (Q_carry 3 K (rotWord r w)) = 2 ^ S - 3 ^ K :=
      Nat.gcd_eq_left hdvd
    rwa [heq] at hgcd
  have hnot1 : 2 ^ S - 3 ^ K ≠ 1 := by
    intro h1
    have hlg := (theorem_sturmian_universal_gcd_one_and_no_nontrivial_cycle.2.1 K S (by omega) hS_pos).mp
      (by rw [habs, h1])
    rcases hlg with ⟨hK1, _⟩ | ⟨hK1, _⟩ | ⟨hK2, hS3⟩
    · omega
    · omega
    · rw [hK2, hS3] at hpos; norm_num at hpos
  rcases hδ with rfl | rfl
  · have hcop3 := (coprime_diff_two_pow_odd_pow_local 3 K S ⟨1, by norm_num⟩ (by omega) hS_pos).2
    push_cast at hcop3
    rw [habs] at hcop3
    have h1 : 2 ^ S - 3 ^ K = 1 := Nat.dvd_one.mp (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hD_dvd)
    exact hnot1 h1
  · have hcases : (2 ^ S - 3 ^ K) = 1 ∨ (2 ^ S - 3 ^ K) = 7 :=
      (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hD_dvd
    have hD7 : 2 ^ S - 3 ^ K = 7 := hcases.resolve_left hnot1
    have ⟨hK2, hS4⟩ := two_pow_sub_three_pow_eq_seven K S (by omega) hS_pos hpos hD7
    subst hK2
    have hS'_odd : Odd S' := Nat.coprime_two_left.mp hcop
    rcases hS'_odd with ⟨t, rfl⟩
    omega

end Pillar2R1SturmianAndDeltaAffine

section Pillar3QSD68ZeroGap

/-! ============================================================================================
## PILLAR 3 — ZERO-GAP 68-BIN LOG-FREE RATIONAL QSD BARRIER ON `Ω_1`
============================================================================================ -/

open Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound

/-- Rational Cramér-adjacent exponent `β = 7 / 16` (zero-log exact rational QSD proof). -/
noncomputable def betaQSD : ℝ := 7 / 16

/-- Exact Cramér spectral radius at `β = 7 / 16`: `ρ(7/16) = 3^(7/16) / (2^(23/16) - 1)`. -/
noncomputable def rhoQSD : ℝ :=
  (3 : ℝ) ^ (7 / 16 : ℝ) / ((2 : ℝ) ^ (23 / 16 : ℝ) - 1)

/-- Exact Cramér saddlepoint exponent `β_* = -log_2(1 - log_3 2) - 1`. -/
noncomputable def betaStar : ℝ :=
  -Real.log (1 - Real.log 2 / Real.log 3) / Real.log 2 - 1

/-- Tail coefficient `A = 21 / 50`. -/
def aTail68 : ℚ := 21 / 50

private def uNum68 (i : ℕ) : ℕ := match i with
  | 0 => 1
  | 1 => 202
  | 2 => 6
  | 3 => 54
  | 4 => 255
  | 5 => 275
  | 6 => 241
  | 7 => 330
  | 8 => 204
  | 9 => 284
  | 10 => 7
  | 11 => 296
  | 12 => 485
  | 13 => 519
  | 14 => 194
  | 15 => 631
  | 16 => 503
  | 17 => 573
  | 18 => 521
  | 19 => 51
  | 20 => 776
  | 21 => 895
  | 22 => 5
  | 23 => 165
  | 24 => 1124
  | 25 => 668
  | 26 => 959
  | 27 => 926
  | 28 => 1308
  | 29 => 532
  | 30 => 683
  | 31 => 777
  | 32 => 1415
  | 33 => 1132
  | 34 => 1648
  | 35 => 1240
  | 36 => 31
  | 37 => 481
  | 38 => 1768
  | 39 => 1398
  | 40 => 1141
  | 41 => 1995
  | 42 => 1185
  | 43 => 3012
  | 44 => 3203
  | 45 => 1535
  | 46 => 3073
  | 47 => 21
  | 48 => 421
  | 49 => 4199
  | 50 => 1675
  | 51 => 2087
  | 52 => 823
  | 53 => 1293
  | 54 => 127
  | 55 => 8057
  | 56 => 8157
  | 57 => 11816
  | 58 => 8465
  | 59 => 85
  | 60 => 15048
  | 61 => 15392
  | 62 => 18469
  | 63 => 23727
  | 64 => 511
  | 65 => 36121
  | 66 => 33265
  | 67 => 48482
  | 68 => 341
  | _ => 341

private def uDen68 (i : ℕ) : ℕ := match i with
  | 0 => 1
  | 1 => 193
  | 2 => 5
  | 3 => 43
  | 4 => 194
  | 5 => 191
  | 6 => 146
  | 7 => 191
  | 8 => 103
  | 9 => 137
  | 10 => 3
  | 11 => 119
  | 12 => 178
  | 13 => 182
  | 14 => 65
  | 15 => 193
  | 16 => 147
  | 17 => 160
  | 18 => 139
  | 19 => 13
  | 20 => 189
  | 21 => 199
  | 22 => 1
  | 23 => 32
  | 24 => 199
  | 25 => 113
  | 26 => 155
  | 27 => 143
  | 28 => 193
  | 29 => 75
  | 30 => 92
  | 31 => 100
  | 32 => 174
  | 33 => 133
  | 34 => 185
  | 35 => 133
  | 36 => 3
  | 37 => 45
  | 38 => 151
  | 39 => 109
  | 40 => 85
  | 41 => 142
  | 42 => 77
  | 43 => 187
  | 44 => 190
  | 45 => 87
  | 46 => 159
  | 47 => 1
  | 48 => 19
  | 49 => 173
  | 50 => 63
  | 51 => 75
  | 52 => 27
  | 53 => 37
  | 54 => 3
  | 55 => 153
  | 56 => 148
  | 57 => 187
  | 58 => 128
  | 59 => 1
  | 60 => 151
  | 61 => 141
  | 62 => 141
  | 63 => 158
  | 64 => 3
  | 65 => 183
  | 66 => 147
  | 67 => 163
  | 68 => 1
  | _ => 1

private def dNum68 (i : ℕ) : ℕ := match i with
  | 0 => 1597
  | 1 => 1511
  | 2 => 3333
  | 3 => 762
  | 4 => 2327
  | 5 => 2705
  | 6 => 1840
  | 7 => 2239
  | 8 => 3473
  | 9 => 2292
  | 10 => 1364
  | 11 => 1795
  | 12 => 1344
  | 13 => 751
  | 14 => 1041
  | 15 => 811
  | 16 => 712
  | 17 => 1143
  | 18 => 552
  | 19 => 669
  | 20 => 1268
  | 21 => 1482
  | 22 => 185
  | 23 => 924
  | 24 => 1049
  | 25 => 620
  | 26 => 1057
  | 27 => 882
  | 28 => 96
  | 29 => 873
  | 30 => 366
  | 31 => 785
  | 32 => 898
  | 33 => 266
  | 34 => 593
  | 35 => 490
  | 36 => 416
  | 37 => 535
  | 38 => 401
  | 39 => 391
  | 40 => 512
  | 41 => 433
  | 42 => 301
  | 43 => 353
  | 44 => 358
  | 45 => 314
  | 46 => 13
  | 47 => 389
  | 48 => 55
  | 49 => 341
  | 50 => 145
  | 51 => 172
  | 52 => 108
  | 53 => 89
  | 54 => 91
  | 55 => 42
  | 56 => 131
  | 57 => 129
  | 58 => 34
  | 59 => 55
  | 60 => 14
  | 61 => 29
  | 62 => 53
  | 63 => 9
  | 64 => 7
  | 65 => 51
  | 66 => 20
  | 67 => 23
  | _ => 0

private def dDen68 (i : ℕ) : ℕ := match i with
  | 0 => 8128
  | 1 => 7570
  | 2 => 19999
  | 3 => 4711
  | 4 => 14181
  | 5 => 16452
  | 6 => 11167
  | 7 => 13384
  | 8 => 19845
  | 9 => 13085
  | 10 => 12417
  | 11 => 15866
  | 12 => 13145
  | 13 => 7421
  | 14 => 11891
  | 15 => 9136
  | 16 => 8097
  | 17 => 13246
  | 18 => 6505
  | 19 => 8002
  | 20 => 15123
  | 21 => 17411
  | 22 => 2986
  | 23 => 15077
  | 24 => 18130
  | 25 => 10671
  | 26 => 19787
  | 27 => 17917
  | 28 => 1999
  | 29 => 18190
  | 30 => 7811
  | 31 => 16846
  | 32 => 19627
  | 33 => 6079
  | 34 => 13616
  | 35 => 11271
  | 36 => 11783
  | 37 => 16023
  | 38 => 12471
  | 39 => 12538
  | 40 => 18753
  | 41 => 16660
  | 42 => 11691
  | 43 => 13824
  | 44 => 14871
  | 45 => 13855
  | 46 => 569
  | 47 => 19886
  | 48 => 3009
  | 49 => 19828
  | 50 => 8898
  | 51 => 12097
  | 52 => 7835
  | 53 => 7415
  | 54 => 9610
  | 55 => 4363
  | 56 => 16545
  | 57 => 16192
  | 58 => 5229
  | 59 => 10091
  | 60 => 2635
  | 61 => 6661
  | 62 => 14003
  | 63 => 2686
  | 64 => 2385
  | 65 => 19402
  | 66 => 11363
  | 67 => 14194
  | _ => 1

private def amax68 (i : ℕ) : ℕ := match i with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 4
  | 30 => 4
  | 31 => 4
  | 32 => 4
  | 33 => 4
  | 34 => 4
  | 35 => 4
  | 36 => 5
  | 37 => 5
  | 38 => 5
  | 39 => 5
  | 40 => 5
  | 41 => 5
  | 42 => 5
  | 43 => 5
  | 44 => 5
  | 45 => 5
  | 46 => 5
  | 47 => 6
  | 48 => 6
  | 49 => 6
  | 50 => 6
  | 51 => 6
  | 52 => 6
  | 53 => 6
  | 54 => 7
  | 55 => 7
  | 56 => 7
  | 57 => 7
  | 58 => 7
  | 59 => 8
  | 60 => 8
  | 61 => 8
  | 62 => 8
  | 63 => 8
  | 64 => 9
  | 65 => 9
  | 66 => 9
  | 67 => 9
  | _ => 2

private def qNeg9Num68 (i : ℕ) : ℕ := match i with
  | 0 => 1001
  | 1 => 975
  | 2 => 903
  | 3 => 880
  | 4 => 858
  | 5 => 815
  | 6 => 755
  | 7 => 736
  | 8 => 681
  | 9 => 664
  | 10 => 621
  | 11 => 599
  | 12 => 570
  | 13 => 555
  | 14 => 541
  | 15 => 514
  | 16 => 501
  | 17 => 488
  | 18 => 476
  | 19 => 464
  | 20 => 452
  | 21 => 430
  | 22 => 405
  | 23 => 398
  | 24 => 378
  | 25 => 369
  | 26 => 359
  | 27 => 350
  | 28 => 341
  | 29 => 333
  | 30 => 324
  | 31 => 316
  | 32 => 308
  | 33 => 300
  | 34 => 293
  | 35 => 285
  | 36 => 269
  | 37 => 264
  | 38 => 251
  | 39 => 239
  | 40 => 233
  | 41 => 227
  | 42 => 215
  | 43 => 210
  | 44 => 205
  | 45 => 199
  | 46 => 190
  | 47 => 181
  | 48 => 176
  | 49 => 167
  | 50 => 158
  | 51 => 154
  | 52 => 147
  | 53 => 136
  | 54 => 122
  | 55 => 108
  | 56 => 105
  | 57 => 98
  | 58 => 95
  | 59 => 83
  | 60 => 76
  | 61 => 72
  | 62 => 65
  | 63 => 60
  | 64 => 56
  | 65 => 52
  | 66 => 48
  | 67 => 41
  | _ => 1000

private def mSufScaled68 (i : ℕ) : ℕ := match i with
  | 0 => 22374222
  | 1 => 20581115
  | 2 => 19866904
  | 3 => 19084844
  | 4 => 17529885
  | 5 => 14936746
  | 6 => 11175107
  | 7 => 10164822
  | 8 => 10164822
  | 9 => 10164822
  | 10 => 10164822
  | 11 => 8586279
  | 12 => 8586279
  | 13 => 8586279
  | 14 => 8586279
  | 15 => 6670367
  | 16 => 5967455
  | 17 => 5415494
  | 18 => 4852148
  | 19 => 4463952
  | 20 => 4463952
  | 21 => 4463952
  | 22 => 4463952
  | 23 => 4139087
  | 24 => 3543030
  | 25 => 3543030
  | 26 => 3543030
  | 27 => 3543030
  | 28 => 3223527
  | 29 => 2649575
  | 30 => 2337263
  | 31 => 1830553
  | 32 => 1665928
  | 33 => 1665928
  | 34 => 1665928
  | 35 => 1665928
  | 36 => 1665928
  | 37 => 1665928
  | 38 => 1246709
  | 39 => 1246709
  | 40 => 1246709
  | 41 => 1245169
  | 42 => 511152
  | 43 => 400708
  | 44 => 400708
  | 45 => 400708
  | 46 => 374980
  | 47 => 374980
  | 48 => 374980
  | 49 => 374980
  | 50 => 374980
  | 51 => 374980
  | 52 => 233421
  | 53 => 233421
  | 54 => 233421
  | 55 => 104174
  | 56 => 104174
  | 57 => 104174
  | 58 => 104174
  | 59 => 104174
  | 60 => 104174
  | 61 => 104174
  | 62 => 104174
  | 63 => 104174
  | 64 => 104174
  | 65 => 104174
  | 66 => 104174
  | 67 => 0
  | _ => 0

private noncomputable def uReal68 (i : ℕ) : ℝ := (uNum68 i : ℝ) / (uDen68 i : ℝ)
private noncomputable def dReal68 (i : ℕ) : ℝ := (dNum68 i : ℝ) / (dDen68 i : ℝ)

private def scale68 : ℕ := 268435456

private def wLo68 (k : ℕ) : ℕ := match k with
  | 1 => 99108124
  | 2 => 36591367
  | 3 => 13509772
  | 4 => 4987896
  | 5 => 1841563
  | 6 => 679917
  | 7 => 251029
  | 8 => 92681
  | 9 => 34218
  | _ => 0

private def wHi68 (k : ℕ) : ℕ := match k with
  | 1 => 99108125
  | 2 => 36591368
  | 3 => 13509773
  | 4 => 4987897
  | 5 => 1841564
  | 6 => 679918
  | 7 => 251030
  | 8 => 92682
  | 9 => 34219
  | _ => 0

private def inv2m1Lo68 : ℕ := 157116601

/-- Pure-`Nat` ceiling of `pade32Hi(p / q) * scale68`. -/
private def pade32HiCeilNat (p q : ℕ) : ℕ :=
  let num := 81920 * q ^ 3 + 119808 * p * q ^ 2 + 43056 * p ^ 2 * q + 2093 * p ^ 3
  let den := 81920 * q ^ 3 + 83968 * p * q ^ 2 + 16400 * p ^ 2 * q
  (num * scale68 + den - 1) / den

/-- Pure-`Nat` floor of `pade22Lo(p / q) * (dn / dd) * scale68`. -/
private def pade22LoMulFloorNat (p q dn dd : ℕ) : ℕ :=
  let num := (1024 * q ^ 2 + 1248 * p * q + 299 * p ^ 2) * dn
  let den := (1024 * q ^ 2 + 800 * p * q + 75 * p ^ 2) * dd
  (num * scale68) / den

/-- Pure-`Nat` evaluation of the lower bound on branch `k` (`1 ≤ k ≤ amax68 i`) of bin `i`. -/
private def branchWorstNat (i k : ℕ) : ℕ :=
  let p2 := 2 ^ k
  let yloN := 3 * uNum68 i + uDen68 i
  let yloD := p2 * uDen68 i
  let yhiN := 3 * uNum68 (i + 1) + uDen68 (i + 1)
  let yhiD := p2 * uDen68 (i + 1)
  let tailVal :=
    if 341 * yhiD < yhiN then
      pade22LoMulFloorNat (uDen68 (i + 1)) (3 * uNum68 (i + 1)) (21 * yhiD) (50 * yhiN)
    else
      scale68 * 10
  (List.range 68).foldl (fun acc j =>
    if yloN * uDen68 (j + 1) < uNum68 (j + 1) * yloD ∧
       uNum68 j * yhiD < yhiN * uDen68 j then
      let x1N := uNum68 (i + 1)
      let x1D := uDen68 (i + 1)
      let x2N := p2 * uNum68 (j + 1) - uDen68 (j + 1)
      let x2D := 3 * uDen68 (j + 1)
      let (xeN, xeD) := if x1N * x2D ≤ x2N * x1D then (x1N, x1D) else (x2N, x2D)
      let v := pade22LoMulFloorNat xeD (3 * xeN) (dNum68 j) (dDen68 j)
      min acc v
    else acc) tailVal

private def checkBin68Nat (i : ℕ) : Bool :=
  let a1 := amax68 i
  let rhi := pade32HiCeilNat (uDen68 i) (3 * uNum68 i)
  let sGeom := (List.range a1).foldl (fun acc t => acc + wHi68 (t + 1)) 0
  let lhs := rhi * sGeom
  let oneMinusD := ((dDen68 i - dNum68 i) * scale68) / dDen68 i
  let rhsBase := oneMinusD * inv2m1Lo68
  let rhsSum := (List.range a1).foldl (fun acc t =>
    acc + branchWorstNat i (t + 1) * wLo68 (t + 1)) 0
  decide (lhs ≤ rhsBase + rhsSum)

/-- Pure-`Nat` tail `bmax` scaled by `10^8` (upper bound). -/
private def bmaxScaled68 (i : ℕ) : ℕ :=
  let lhs := 21 * dDen68 i * uDen68 i
  let rhs := 50 * dNum68 i * uNum68 i
  if rhs < lhs then
    let num := (lhs - rhs) * qNeg9Num68 i
    let den := 50 * dDen68 i * uDen68 i * 1000
    (num * 100000000 + den - 1) / den
  else 0

private def cExScaled68 : ℕ :=
  (List.range 68).foldl (fun acc i =>
    let diff := mSufScaled68 i - mSufScaled68 (i + 1)
    let term := (2 * diff * uNum68 (i + 1) + 3 * uDen68 (i + 1) - 1) / (3 * uDen68 (i + 1))
    acc + term) 0

private theorem check_all_68_bins_nat :
    ∀ i : Fin 68, checkBin68Nat i.val = true := by decide

private theorem check_knots_and_deficits_nat :
    (∀ i : Fin 68,
      0 < uNum68 i.val ∧ 0 < uDen68 i.val ∧
      0 < uNum68 (i.val + 1) ∧ 0 < uDen68 (i.val + 1) ∧
      uNum68 i.val * uDen68 (i.val + 1) < uNum68 (i.val + 1) * uDen68 i.val ∧
      0 < dNum68 i.val ∧ 0 < dDen68 i.val ∧
      5 * dNum68 i.val ≤ dDen68 i.val ∧
      2 ≤ amax68 i.val ∧ amax68 i.val ≤ 9 ∧
      2 ^ (amax68 i.val) * uDen68 i.val ≤ 3 * uNum68 i.val + uDen68 i.val ∧
      3 * uNum68 (i.val + 1) + uDen68 (i.val + 1) ≤ 2 ^ (amax68 i.val + 1) * uDen68 (i.val + 1)) ∧
    (∀ i : Fin 68, (uDen68 i.val) ^ 9 * 1000 ^ 16 ≤ (uNum68 i.val) ^ 9 * (qNeg9Num68 i.val) ^ 16) ∧
    (cExScaled68 ≤ 77000000) := by decide

private theorem check_mSuf_properties :
    (∀ i : Fin 68, bmaxScaled68 i.val ≤ mSufScaled68 i.val) ∧
    (∀ i : Fin 68, mSufScaled68 (i.val + 1) ≤ mSufScaled68 i.val) ∧
    (mSufScaled68 68 = 0) := by decide

/-! ### Padé `[2/2]` Lower & `[3/2]` Upper Rational Bounds for `(1 + z)^(7/16)` -/

private noncomputable def pade22Lo (z : ℝ) : ℝ :=
  (1024 + 1248 * z + 299 * z ^ 2) / (1024 + 800 * z + 75 * z ^ 2)

private noncomputable def pade32Hi (z : ℝ) : ℝ :=
  (81920 + 119808 * z + 43056 * z ^ 2 + 2093 * z ^ 3) /
    (81920 + 83968 * z + 16400 * z ^ 2)

private lemma hasDerivAt_poly2 (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h1 : HasDerivAt (fun s : ℝ => a + b * s) b t := by
    have := ((hasDerivAt_id t).const_mul b).const_add a
    simpa [mul_one] using this
  have h2 : HasDerivAt (fun s : ℝ => c * s ^ 2) (c * (2 * t)) t := by
    have := (hasDerivAt_pow 2 t).const_mul c
    simpa using this
  have h3 := h1.add h2
  convert h3 using 1; ring

private lemma hasDerivAt_poly3 (a b c d t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2 + d * s ^ 3)
      (b + 2 * c * t + 3 * d * t ^ 2) t := by
  have h1 := hasDerivAt_poly2 a b c t
  have h2 : HasDerivAt (fun s : ℝ => d * s ^ 3) (d * (3 * t ^ 2)) t := by
    have := (hasDerivAt_pow 3 t).const_mul d
    simpa using this
  have h3 := h1.add h2
  convert h3 using 1; ring

private lemma frac3_sub_eq {a b P Q R : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) :
    a / P - b / Q - (7 / 16 : ℝ) * (1 / R) =
      (16 * R * (a * Q - b * P) - 7 * P * Q) / (16 * R * P * Q) := by
  field_simp [hP, hQ, hR]

private lemma pade22Lo_le_rpow (z : ℝ) (hz : 0 ≤ z) :
    pade22Lo z ≤ (1 + z) ^ (7 / 16 : ℝ) := by
  let P : ℝ → ℝ := fun t => 1024 + 1248 * t + 299 * t ^ 2
  let Q : ℝ → ℝ := fun t => 1024 + 800 * t + 75 * t ^ 2
  let g : ℝ → ℝ := fun t => Real.log (P t) - Real.log (Q t) - (7 / 16 : ℝ) * Real.log (1 + t)
  have hPpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < P t := fun t ht => by
    have ht0 : 0 ≤ t := ht; dsimp [P]; positivity
  have hQpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < Q t := fun t ht => by
    have ht0 : 0 ≤ t := ht; dsimp [Q]; positivity
  have h1pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < 1 + t := fun t ht => by
    have ht0 : 0 ≤ t := ht; linarith
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (((1248 + 2 * 299 * t) / P t - (800 + 2 * 75 * t) / Q t) -
        (7 / 16 : ℝ) * (1 / (1 + t))) t := by
    intro t ht
    have hP : HasDerivAt P (1248 + 2 * 299 * t) t := hasDerivAt_poly2 1024 1248 299 t
    have hQ : HasDerivAt Q (800 + 2 * 75 * t) t := hasDerivAt_poly2 1024 800 75 t
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
    exact ((hP.log (hPpos t ht).ne').sub (hQ.log (hQpos t ht).ne')).sub
      ((h1.log (h1pos t ht).ne').const_mul (7 / 16 : ℝ))
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      rw [(hderiv t ht0).deriv]
      have hp := hPpos t ht0
      have hq := hQpos t ht0
      have h1 := h1pos t ht0
      have hid : ((1248 + 2 * 299 * t) / P t - (800 + 2 * 75 * t) / Q t) -
          (7 / 16 : ℝ) * (1 / (1 + t)) =
          -(156975 * t ^ 4) / (16 * (1 + t) * P t * Q t) := by
        rw [frac3_sub_eq hp.ne' hq.ne' h1.ne']
        congr 1; dsimp only [P, Q]; ring
      rw [hid]
      have hnum : 0 ≤ 156975 * t ^ 4 := by positivity
      have hden : 0 < 16 * (1 + t) * P t * Q t := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
  have hgz : g z ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) hz hz
  have hg0 : g 0 = 0 := by dsimp [g, P, Q]; norm_num
  rw [hg0] at hgz
  have hlog_le : Real.log (pade22Lo z) ≤ Real.log ((1 + z) ^ (7 / 16 : ℝ)) := by
    have hP0 := hPpos z hz
    have hQ0 := hQpos z hz
    have h10 := h1pos z hz
    rw [Real.log_rpow h10]
    unfold pade22Lo
    rw [Real.log_div hP0.ne' hQ0.ne']
    dsimp [g, P, Q] at hgz
    linarith
  have hpos_lo : 0 < pade22Lo z := div_pos (hPpos z hz) (hQpos z hz)
  have hpos_hi : 0 < (1 + z) ^ (7 / 16 : ℝ) := Real.rpow_pos_of_pos (h1pos z hz) _
  exact (Real.log_le_log_iff hpos_lo hpos_hi).mp hlog_le

private lemma rpow_le_pade32Hi (z : ℝ) (hz : 0 ≤ z) :
    (1 + z) ^ (7 / 16 : ℝ) ≤ pade32Hi z := by
  let P : ℝ → ℝ := fun t => 81920 + 119808 * t + 43056 * t ^ 2 + 2093 * t ^ 3
  let Q : ℝ → ℝ := fun t => 81920 + 83968 * t + 16400 * t ^ 2
  let g : ℝ → ℝ := fun t => Real.log (P t) - Real.log (Q t) - (7 / 16 : ℝ) * Real.log (1 + t)
  have hPpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < P t := fun t ht => by
    have ht0 : 0 ≤ t := ht; dsimp [P]; positivity
  have hQpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < Q t := fun t ht => by
    have ht0 : 0 ≤ t := ht; dsimp [Q]; positivity
  have h1pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < 1 + t := fun t ht => by
    have ht0 : 0 ≤ t := ht; linarith
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (((119808 + 2 * 43056 * t + 3 * 2093 * t ^ 2) / P t -
        (83968 + 2 * 16400 * t) / Q t) - (7 / 16 : ℝ) * (1 / (1 + t))) t := by
    intro t ht
    have hP : HasDerivAt P (119808 + 2 * 43056 * t + 3 * 2093 * t ^ 2) t :=
      hasDerivAt_poly3 81920 119808 43056 2093 t
    have hQ : HasDerivAt Q (83968 + 2 * 16400 * t) t := hasDerivAt_poly2 81920 83968 16400 t
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
    exact ((hP.log (hPpos t ht).ne').sub (hQ.log (hQpos t ht).ne')).sub
      ((h1.log (h1pos t ht).ne').const_mul (7 / 16 : ℝ))
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      rw [(hderiv t ht0).deriv]
      have hp := hPpos t ht0
      have hq := hQpos t ht0
      have h1 := h1pos t ht0
      have hid : ((119808 + 2 * 43056 * t + 3 * 2093 * t ^ 2) / P t -
          (83968 + 2 * 16400 * t) / Q t) - (7 / 16 : ℝ) * (1 / (1 + t)) =
          (308926800 * t ^ 5) / (16 * (1 + t) * P t * Q t) := by
        rw [frac3_sub_eq hp.ne' hq.ne' h1.ne']
        congr 1; dsimp only [P, Q]; ring
      rw [hid]
      have hnum : 0 ≤ 308926800 * t ^ 5 := by
        have ht' : 0 ≤ t := ht0; positivity
      have hden : 0 < 16 * (1 + t) * P t * Q t := by positivity
      exact div_nonneg hnum hden.le
  have hgz : g 0 ≤ g z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  have hg0 : g 0 = 0 := by dsimp [g, P, Q]; norm_num
  rw [hg0] at hgz
  have hlog_le : Real.log ((1 + z) ^ (7 / 16 : ℝ)) ≤ Real.log (pade32Hi z) := by
    have hP0 := hPpos z hz
    have hQ0 := hQpos z hz
    have h10 := h1pos z hz
    rw [Real.log_rpow h10]
    unfold pade32Hi
    rw [Real.log_div hP0.ne' hQ0.ne']
    dsimp [g, P, Q] at hgz
    linarith
  have hpos_lo : 0 < (1 + z) ^ (7 / 16 : ℝ) := Real.rpow_pos_of_pos (h1pos z hz) _
  have hpos_hi : 0 < pade32Hi z := div_pos (hPpos z hz) (hQpos z hz)
  exact (Real.log_le_log_iff hpos_lo hpos_hi).mp hlog_le

private lemma rpow_7_16_le_linear (z : ℝ) (hz : 0 ≤ z) :
    (1 + z) ^ (7 / 16 : ℝ) ≤ 1 + (7 / 16 : ℝ) * z := by
  let g : ℝ → ℝ := fun t => (1 + t) ^ (7 / 16 : ℝ) - (1 + (7 / 16 : ℝ) * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((7 / 16 : ℝ) * (1 + t) ^ (-(9 / 16 : ℝ)) - 7 / 16) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
    have hr := h1.rpow_const (p := (7 / 16 : ℝ)) (Or.inl (by linarith))
    have hlin : HasDerivAt (fun s : ℝ => (1 : ℝ) + (7 / 16 : ℝ) * s) (7 / 16) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (7 / 16 : ℝ)).const_add 1
    convert hr.sub hlin using 1; norm_num
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      have hle : (1 + t) ^ (-(9 / 16 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
      linarith
  have := hanti (Set.mem_Ici.mpr le_rfl) hz hz
  dsimp [g] at this; norm_num at this; linarith

private lemma linear_le_rpow_neg_9_16 (z : ℝ) (hz : 0 ≤ z) :
    1 - (9 / 16 : ℝ) * z ≤ (1 + z) ^ (-(9 / 16 : ℝ)) := by
  let g : ℝ → ℝ := fun t => (1 + t) ^ (-(9 / 16 : ℝ)) - (1 - (9 / 16 : ℝ) * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (-(9 / 16 : ℝ) * (1 + t) ^ (-(25 / 16 : ℝ)) + 9 / 16) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
    have hr := h1.rpow_const (p := -(9 / 16 : ℝ)) (Or.inl (by linarith))
    have hlin : HasDerivAt (fun s : ℝ => (1 : ℝ) - (9 / 16 : ℝ) * s) (-(9 / 16)) t := by
      have h' : HasDerivAt (fun s : ℝ => (1 : ℝ) + (-(9 / 16 : ℝ)) * s) (-(9 / 16)) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul (-(9 / 16 : ℝ))).const_add 1
      convert h' using 1; ext s; ring
    convert hr.sub hlin using 1; norm_num
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      have hle : (1 + t) ^ (-(25 / 16 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  dsimp [g] at this; norm_num at this; linarith

/-! ### Exact Rational Power Brackets via Pure Integer Powers (Zero Logarithms!) -/

private lemma rpow_div16_le {x y : ℝ} {m : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ m ≤ y ^ 16) : x ^ ((m : ℝ) / 16) ≤ y := by
  have h16 : (x ^ ((m : ℝ) / 16)) ^ (16 : ℕ) = x ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have : ((m : ℝ) / 16) * (16 : ℕ) = (m : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hpow : (x ^ ((m : ℝ) / 16)) ^ (16 : ℕ) ≤ y ^ (16 : ℕ) := by rw [h16]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) hy hpow

private lemma le_rpow_div16 {x y : ℝ} {m : ℕ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (h : y ^ 16 ≤ x ^ m) : y ≤ x ^ ((m : ℝ) / 16) := by
  have h16 : (x ^ ((m : ℝ) / 16)) ^ (16 : ℕ) = x ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have : ((m : ℝ) / 16) * (16 : ℕ) = (m : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hpow : y ^ (16 : ℕ) ≤ (x ^ ((m : ℝ) / 16)) ^ (16 : ℕ) := by rw [h16]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hx _) hpow

private lemma pow2_23_16_bounds :
    (270851109 / 100000000 : ℝ) ≤ (2 : ℝ) ^ (23 / 16 : ℝ) ∧
    (2 : ℝ) ^ (23 / 16 : ℝ) ≤ (67712777347 / 25000000000 : ℝ) := by
  constructor
  · exact le_rpow_div16 (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_div16_le (m := 23) (by norm_num) (by norm_num) (by norm_num)

private lemma pow3_7_16_bounds :
    (161711367 / 100000000 : ℝ) ≤ (3 : ℝ) ^ (7 / 16 : ℝ) ∧
    (3 : ℝ) ^ (7 / 16 : ℝ) ≤ (20213921 / 12500000 : ℝ) := by
  constructor
  · exact le_rpow_div16 (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_div16_le (m := 7) (by norm_num) (by norm_num) (by norm_num)

private lemma rhoQSD_pos_and_lt : 0 < rhoQSD ∧ rhoQSD < 946505 / 1000000 := by
  unfold rhoQSD
  have ⟨h2lo, _⟩ := pow2_23_16_bounds
  have ⟨_, h3hi⟩ := pow3_7_16_bounds
  have hden : 0 < (2 : ℝ) ^ (23 / 16 : ℝ) - 1 := by linarith
  constructor
  · exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hden
  · rw [div_lt_iff₀ hden]
    linarith

private lemma betaQSD_lt_betaStar : (7 / 16 : ℝ) < betaStar := by
  unfold betaStar
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpc_gt : (94 / 149 : ℝ) < Real.log 2 / Real.log 3 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog3]
    have hpow : Real.log ((3 : ℝ) ^ 94) < Real.log ((2 : ℝ) ^ 149) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow; linarith
  have h1mpc_pos : 0 < 1 - Real.log 2 / Real.log 3 := by
    have : Real.log 2 / Real.log 3 < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
    linarith
  have h1mpc_lt : 1 - Real.log 2 / Real.log 3 < 55 / 149 := by linarith
  have h2_23 : (2 : ℝ) ^ (23 / 16 : ℝ) < 149 / 55 := by
    have ⟨_, hhi⟩ := pow2_23_16_bounds
    linarith
  have hlog_cmp : Real.log ((2 : ℝ) ^ (23 / 16 : ℝ)) < Real.log ((1 - Real.log 2 / Real.log 3)⁻¹) := by
    apply Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _)
    calc (2 : ℝ) ^ (23 / 16 : ℝ) < 149 / 55 := h2_23
      _ = (55 / 149 : ℝ)⁻¹ := by norm_num
      _ < (1 - Real.log 2 / Real.log 3)⁻¹ :=
        inv_strictAnti₀ h1mpc_pos h1mpc_lt
  rw [Real.log_rpow (by norm_num), Real.log_inv] at hlog_cmp
  have hdiv := (lt_div_iff₀ hlog2).mpr (by linarith : (23 / 16 : ℝ) * Real.log 2 < -Real.log (1 - Real.log 2 / Real.log 3))
  linarith

private lemma inv2m1Lo_le :
    (inv2m1Lo68 : ℝ) / (scale68 : ℝ) ≤ 1 / ((2 : ℝ) ^ (23 / 16 : ℝ) - 1) := by
  have ⟨h2lo, h2hi⟩ := pow2_23_16_bounds
  have hden : 0 < (2 : ℝ) ^ (23 / 16 : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ (by unfold scale68; positivity) hden]
  unfold inv2m1Lo68 scale68
  push_cast
  linarith

private lemma w68_bounds (k : ℕ) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    (wLo68 k : ℝ) / (scale68 : ℝ) ≤ (2 : ℝ) ^ (-(23 * (k : ℝ) / 16)) ∧
    (2 : ℝ) ^ (-(23 * (k : ℝ) / 16)) ≤ (wHi68 k : ℝ) / (scale68 : ℝ) := by
  have hrew : (2 : ℝ) ^ (-(23 * (k : ℝ) / 16)) = ((2 : ℝ) ^ ((23 * k : ℕ) / 16 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num)]; congr 1; push_cast; ring
  rw [hrew]
  have hpos : 0 < (2 : ℝ) ^ (((23 * k : ℕ) : ℝ) / 16) := Real.rpow_pos_of_pos (by norm_num) _
  have hscale : (0 : ℝ) < (scale68 : ℝ) := by unfold scale68; positivity
  have hcheck : (wLo68 k : ℝ) ^ 16 * (2 : ℝ) ^ (23 * k) ≤ (scale68 : ℝ) ^ 16 ∧
      (scale68 : ℝ) ^ 16 ≤ (wHi68 k : ℝ) ^ 16 * (2 : ℝ) ^ (23 * k) := by
    interval_cases k <;> unfold wLo68 wHi68 scale68 <;> norm_num
  have hlo : (wLo68 k : ℝ) / (scale68 : ℝ) ≤ ((2 : ℝ) ^ (((23 * k : ℕ) : ℝ) / 16))⁻¹ := by
    have hwpos : (0 : ℝ) < (wLo68 k : ℝ) := by interval_cases k <;> unfold wLo68 <;> norm_num
    rw [le_inv_comm₀ (div_pos hwpos hscale) hpos, inv_div]
    exact rpow_div16_le (m := 23 * k) (by norm_num) (by positivity) (by
      rw [div_pow, le_div_iff₀ (by positivity)]
      linarith [hcheck.1])
  have hhi : ((2 : ℝ) ^ (((23 * k : ℕ) : ℝ) / 16))⁻¹ ≤ (wHi68 k : ℝ) / (scale68 : ℝ) := by
    have hwpos : (0 : ℝ) < (wHi68 k : ℝ) := by interval_cases k <;> unfold wHi68 <;> norm_num
    rw [inv_le_comm₀ hpos (div_pos hwpos hscale), inv_div]
    exact le_rpow_div16 (m := 23 * k) (by norm_num) (by positivity) (by
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith [hcheck.2])
  exact ⟨hlo, hhi⟩

/-! ### Exact 68-Bin Piecewise Superharmonic Function `hCert68` -/

/-- Piecewise deficit function `ψ_68(x)` on `[1, ∞)`: `1 - d_i` on `[u_i, u_{i+1})`,
`1 - 21 / (50 x)` on `[341, ∞)`. -/
noncomputable def psi68 (x : ℝ) : ℝ :=
  if 341 ≤ x then 1 - (21 / 50 : ℝ) / x
  else if h : ∃ i : Fin 68, uReal68 i.val ≤ x ∧ x < uReal68 (i.val + 1) then
    1 - dReal68 (Classical.choose h).val
  else 1

/-- Explicit zero-log superharmonic Lyapunov certificate `h_68(x) = x^(7/16) * ψ_68(x)`. -/
noncomputable def hCert68 (x : ℝ) : ℝ :=
  x ^ (7 / 16 : ℝ) * psi68 x

private lemma uReal68_zero : uReal68 0 = 1 := by
  unfold uReal68 uNum68 uDen68; norm_num

private lemma uReal68_68 : uReal68 68 = 341 := by
  unfold uReal68 uNum68 uDen68; norm_num

private lemma uReal68_strictMono {i j : ℕ} (hi : i < j) (hj : j ≤ 68) :
    uReal68 i < uReal68 j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : uReal68 k < uReal68 (k + 1) := by
      have hk : k < 68 := by omega
      have h := check_knots_and_deficits_nat.1 ⟨k, hk⟩
      unfold uReal68
      rw [div_lt_div_iff₀ (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.2.1)]
      exact_mod_cast h.2.2.2.2.1
    by_cases heq : i = k
    · subst heq; exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

private lemma uReal68_mono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ 68) :
    uReal68 i ≤ uReal68 j := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact le_rfl
  · exact (uReal68_strictMono hlt hj).le

private lemma exists_bin68 {x : ℝ} (hx1 : 1 ≤ x) (hx341 : x < 341) :
    ∃ i : Fin 68, uReal68 i.val ≤ x ∧ x < uReal68 (i.val + 1) := by
  have haux : ∀ n ≤ 68, uReal68 0 ≤ x → x < uReal68 n →
      ∃ i : Fin 68, i.val < n ∧ uReal68 i.val ≤ x ∧ x < uReal68 (i.val + 1) := by
    intro n
    induction n with
    | zero => intro _ h1 h2; linarith
    | succ k ih =>
      intro hk h1 h2
      by_cases hkx : uReal68 k ≤ x
      · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, hkx, h2⟩
      · rcases ih (by omega) h1 (not_le.mp hkx) with ⟨i, hilt, hi1, hi2⟩
        exact ⟨i, by omega, hi1, hi2⟩
  rcases haux 68 le_rfl (by rwa [uReal68_zero]) (by rwa [uReal68_68]) with ⟨i, _, hi1, hi2⟩
  exact ⟨i, hi1, hi2⟩

private lemma psi68_eq_on_bin {i : Fin 68} {x : ℝ}
    (hlo : uReal68 i.val ≤ x) (hhi : x < uReal68 (i.val + 1)) :
    psi68 x = 1 - dReal68 i.val := by
  have hx341 : ¬ (341 ≤ x) := by
    have hle : uReal68 (i.val + 1) ≤ 341 := by
      rw [← uReal68_68]; exact uReal68_mono (by omega) le_rfl
    linarith
  have hex : ∃ j : Fin 68, uReal68 j.val ≤ x ∧ x < uReal68 (j.val + 1) := ⟨i, hlo, hhi⟩
  unfold psi68
  simp only [hx341, ↓reduceIte, hex, ↓reduceDIte]
  set j := Classical.choose hex
  have hj := Classical.choose_spec hex
  have hjeq : j = i := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : uReal68 (j.val + 1) ≤ uReal68 i.val := uReal68_mono (by omega) (by omega)
      linarith [hj.2, hlo]
    · have : uReal68 (i.val + 1) ≤ uReal68 j.val := uReal68_mono (by omega) (by omega)
      linarith [hj.1, hhi]
  rw [hjeq]

private lemma psi68_eq_tail {x : ℝ} (hx : 341 ≤ x) :
    psi68 x = 1 - (21 / 50 : ℝ) / x := by
  unfold psi68; simp only [hx, ↓reduceIte]

private lemma psi68_bounds {x : ℝ} (hx : 1 ≤ x) :
    (4 / 5 : ℝ) ≤ psi68 x ∧ psi68 x ≤ 1 := by
  by_cases h341 : 341 ≤ x
  · rw [psi68_eq_tail h341]
    have hpos : 0 < x := by linarith
    have hle : (21 / 50 : ℝ) / x ≤ 1 / 5 := by
      rw [div_le_iff₀ hpos]; linarith
    have hnn : 0 ≤ (21 / 50 : ℝ) / x := by positivity
    constructor <;> linarith
  · rcases exists_bin68 hx (not_le.mp h341) with ⟨i, hlo, hhi⟩
    rw [psi68_eq_on_bin hlo hhi]
    have h := check_knots_and_deficits_nat.1 i
    have hdpos : (0 : ℝ) < (dDen68 i.val : ℝ) := by exact_mod_cast h.2.2.2.2.2.2.1
    have hdle : dReal68 i.val ≤ 1 / 5 := by
      unfold dReal68
      rw [div_le_div_iff₀ hdpos (by norm_num)]
      have : (5 * dNum68 i.val : ℝ) ≤ (dDen68 i.val : ℝ) := by exact_mod_cast h.2.2.2.2.2.2.2.1
      linarith
    have hdnn : 0 ≤ dReal68 i.val := by
      unfold dReal68; positivity
    constructor <;> linarith

private lemma hCert68_bounds {x : ℝ} (hx : 1 ≤ x) :
    (4 / 5 : ℝ) * x ^ (7 / 16 : ℝ) ≤ hCert68 x ∧ hCert68 x ≤ x ^ (7 / 16 : ℝ) := by
  have ⟨h1, h2⟩ := psi68_bounds hx
  have hxpow : 0 ≤ x ^ (7 / 16 : ℝ) := Real.rpow_nonneg (by linarith) _
  unfold hCert68
  constructor <;> nlinarith

/-! ### Helper Lemmas Relating Pure-`Nat` Functions to Real Inequalities -/

private lemma nat_ceil_div_mul_ge (a b : ℕ) (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

private lemma pade32Hi_le_ceilNat (p q : ℕ) (hq : 0 < q) :
    pade32Hi ((p : ℝ) / (q : ℝ)) ≤ (pade32HiCeilNat p q : ℝ) / (scale68 : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden_pos : 0 < 81920 * q ^ 3 + 83968 * p * q ^ 2 + 16400 * p ^ 2 * q := by positivity
  have hdenR : (0 : ℝ) < ((81920 * q ^ 3 + 83968 * p * q ^ 2 + 16400 * p ^ 2 * q : ℕ) : ℝ) := by
    exact_mod_cast hden_pos
  have heq : pade32Hi ((p : ℝ) / (q : ℝ)) =
      ((81920 * q ^ 3 + 119808 * p * q ^ 2 + 43056 * p ^ 2 * q + 2093 * p ^ 3 : ℕ) : ℝ) /
      ((81920 * q ^ 3 + 83968 * p * q ^ 2 + 16400 * p ^ 2 * q : ℕ) : ℝ) := by
    unfold pade32Hi
    push_cast
    field_simp [hqR.ne']
  rw [heq, div_le_div_iff₀ hdenR (by unfold scale68; positivity)]
  set num := 81920 * q ^ 3 + 119808 * p * q ^ 2 + 43056 * p ^ 2 * q + 2093 * p ^ 3
  set den := 81920 * q ^ 3 + 83968 * p * q ^ 2 + 16400 * p ^ 2 * q
  have hnat : num * scale68 ≤ ((num * scale68 + den - 1) / den) * den :=
    nat_ceil_div_mul_ge (num * scale68) den hden_pos
  change (num : ℝ) * (scale68 : ℝ) ≤ (((num * scale68 + den - 1) / den : ℕ) : ℝ) * (den : ℝ)
  exact_mod_cast hnat

private lemma pade22LoMulFloorNat_le (p q dn dd : ℕ) (hq : 0 < q) (hdd : 0 < dd) :
    (pade22LoMulFloorNat p q dn dd : ℝ) / (scale68 : ℝ) ≤
      pade22Lo ((p : ℝ) / (q : ℝ)) * ((dn : ℝ) / (dd : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hddR : (0 : ℝ) < (dd : ℝ) := by exact_mod_cast hdd
  have hden_pos : 0 < (1024 * q ^ 2 + 800 * p * q + 75 * p ^ 2) * dd := by positivity
  have hdenR : (0 : ℝ) < (((1024 * q ^ 2 + 800 * p * q + 75 * p ^ 2) * dd : ℕ) : ℝ) := by
    exact_mod_cast hden_pos
  have heq : pade22Lo ((p : ℝ) / (q : ℝ)) * ((dn : ℝ) / (dd : ℝ)) =
      (((1024 * q ^ 2 + 1248 * p * q + 299 * p ^ 2) * dn : ℕ) : ℝ) /
      (((1024 * q ^ 2 + 800 * p * q + 75 * p ^ 2) * dd : ℕ) : ℝ) := by
    unfold pade22Lo
    push_cast
    field_simp [hqR.ne', hddR.ne']
  rw [heq, div_le_div_iff₀ (by unfold scale68; positivity) hdenR]
  set num := (1024 * q ^ 2 + 1248 * p * q + 299 * p ^ 2) * dn
  set den := (1024 * q ^ 2 + 800 * p * q + 75 * p ^ 2) * dd
  have hnat : ((num * scale68) / den) * den ≤ num * scale68 := Nat.div_mul_le_self _ _
  change (((num * scale68) / den : ℕ) : ℝ) * (den : ℝ) ≤ (num : ℝ) * (scale68 : ℝ)
  exact_mod_cast hnat

private lemma foldl_min_le_init (l : List ℕ) (f : ℕ → Option ℕ) (init : ℕ) :
    l.foldl (fun acc j => match f j with | some v => min acc v | none => acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases h : f a with
    | none => exact ih init
    | some v => exact le_trans (ih (min init v)) (min_le_left init v)

private lemma foldl_min_le_mem (l : List ℕ) (f : ℕ → Option ℕ) (init j v : ℕ)
    (hj : j ∈ l) (hf : f j = some v) :
    l.foldl (fun acc x => match f x with | some w => min acc w | none => acc) init ≤ v := by
  induction l generalizing init with
  | nil => simp at hj
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hj with rfl | hmem
    · rw [hf]
      exact le_trans (foldl_min_le_init t f (min init v)) (min_le_right init v)
    · cases h : f a with
      | none => exact ih init hmem
      | some w => exact ih (min init w) hmem

private lemma foldl_add_eq_sum_range (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc t => acc + f t) 0 = ∑ t ∈ Finset.range n, f t := by
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc t => acc + f t) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + f a)]; omega
  rw [hgen, zero_add]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma branchWorstNat_le_real (i : Fin 68) (k : ℕ) (hk1 : 1 ≤ k) (hk_le : k ≤ amax68 i.val)
    {x : ℝ} (hlo : uReal68 i.val ≤ x) (hhi : x < uReal68 (i.val + 1)) :
    (branchWorstNat i.val k : ℝ) / (scale68 : ℝ) ≤
      (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) * (1 - psi68 ((3 * x + 1) / (2 : ℝ) ^ k)) := by
  have hki := check_knots_and_deficits_nat.1 i
  have hu1_pos : (0 : ℝ) < uReal68 i.val := by
    unfold uReal68; exact div_pos (by exact_mod_cast hki.1) (by exact_mod_cast hki.2.1)
  have hu2_pos : (0 : ℝ) < uReal68 (i.val + 1) := by
    unfold uReal68; exact div_pos (by exact_mod_cast hki.2.2.1) (by exact_mod_cast hki.2.2.2.1)
  have hx_pos : 0 < x := lt_of_lt_of_le hu1_pos hlo
  set y : ℝ := (3 * x + 1) / (2 : ℝ) ^ k
  have hy_ge1 : 1 ≤ y := by
    have hp2_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ amax68 i.val :=
      pow_le_pow_right₀ (by norm_num) hk_le
    have h3u : (2 : ℝ) ^ amax68 i.val ≤ 3 * uReal68 i.val + 1 := by
      unfold uReal68
      have hden : (0 : ℝ) < (uDen68 i.val : ℝ) := by exact_mod_cast hki.2.1
      have hnat : (2 : ℝ) ^ amax68 i.val * (uDen68 i.val : ℝ) ≤
          3 * (uNum68 i.val : ℝ) + (uDen68 i.val : ℝ) := by
        exact_mod_cast hki.2.2.2.2.2.2.2.2.2.2.1
      rw [show 3 * ((uNum68 i.val : ℝ) / (uDen68 i.val : ℝ)) + 1 =
          (3 * (uNum68 i.val : ℝ) + (uDen68 i.val : ℝ)) / (uDen68 i.val : ℝ) by
        field_simp [hden.ne']]
      exact (le_div_iff₀ hden).mpr hnat
    dsimp [y]
    rw [one_le_div (by positivity)]
    linarith
  set ylo : ℝ := (3 * uReal68 i.val + 1) / (2 : ℝ) ^ k
  set yhi : ℝ := (3 * uReal68 (i.val + 1) + 1) / (2 : ℝ) ^ k
  have hylo_le : ylo ≤ y := by
    dsimp [ylo, y]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hy_lt_yhi : y < yhi := by
    dsimp [y, yhi]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
  let p2 := 2 ^ k
  let yloN := 3 * uNum68 i.val + uDen68 i.val
  let yloD := p2 * uDen68 i.val
  let yhiN := 3 * uNum68 (i.val + 1) + uDen68 (i.val + 1)
  let yhiD := p2 * uDen68 (i.val + 1)
  let tailVal :=
    if 341 * yhiD < yhiN then
      pade22LoMulFloorNat (uDen68 (i.val + 1)) (3 * uNum68 (i.val + 1)) (21 * yhiD) (50 * yhiN)
    else
      scale68 * 10
  let stepFn : ℕ → Option ℕ := fun j =>
    if yloN * uDen68 (j + 1) < uNum68 (j + 1) * yloD ∧
       uNum68 j * yhiD < yhiN * uDen68 j then
      let x1N := uNum68 (i.val + 1)
      let x1D := uDen68 (i.val + 1)
      let x2N := p2 * uNum68 (j + 1) - uDen68 (j + 1)
      let x2D := 3 * uDen68 (j + 1)
      let (xeN, xeD) := if x1N * x2D ≤ x2N * x1D then (x1N, x1D) else (x2N, x2D)
      some (pade22LoMulFloorNat xeD (3 * xeN) (dNum68 j) (dDen68 j))
    else none
  have hfold_eq : branchWorstNat i.val k =
      (List.range 68).foldl (fun acc j =>
        match stepFn j with | some v => min acc v | none => acc) tailVal := by
    unfold branchWorstNat
    dsimp only [p2, yloN, yloD, yhiN, yhiD, tailVal, stepFn]
    congr 1
    funext acc j
    split_ifs <;> rfl
  have hylo_eq : ylo = (yloN : ℝ) / (yloD : ℝ) := by
    dsimp [ylo, yloN, yloD, p2]; unfold uReal68
    have hden : (0 : ℝ) < (uDen68 i.val : ℝ) := by exact_mod_cast hki.2.1
    push_cast; field_simp [hden.ne']
  have hyhi_eq : yhi = (yhiN : ℝ) / (yhiD : ℝ) := by
    dsimp [yhi, yhiN, yhiD, p2]; unfold uReal68
    have hden : (0 : ℝ) < (uDen68 (i.val + 1) : ℝ) := by exact_mod_cast hki.2.2.2.1
    push_cast; field_simp [hden.ne']
  by_cases hy341 : 341 ≤ y
  · rw [psi68_eq_tail hy341]
    have h1m : 1 - (1 - (21 / 50 : ℝ) / y) = (21 / 50 : ℝ) / y := by ring
    rw [h1m]
    have h341_lt : 341 * yhiD < yhiN := by
      have hlt : (341 : ℝ) < (yhiN : ℝ) / (yhiD : ℝ) := by rw [← hyhi_eq]; linarith
      have hdpos : (0 : ℝ) < (yhiD : ℝ) := by
        dsimp [yhiD, p2]; have := hki.2.2.2.1; positivity
      have hR : (341 : ℝ) * (yhiD : ℝ) < (yhiN : ℝ) := (lt_div_iff₀ hdpos).mp hlt
      exact_mod_cast hR
    have hbw_le : branchWorstNat i.val k ≤ tailVal := by
      rw [hfold_eq]; exact foldl_min_le_init _ _ _
    have htail_eq : tailVal =
        pade22LoMulFloorNat (uDen68 (i.val + 1)) (3 * uNum68 (i.val + 1)) (21 * yhiD) (50 * yhiN) := by
      dsimp [tailVal]; simp only [h341_lt, ↓reduceIte]
    have h1 : (branchWorstNat i.val k : ℝ) / (scale68 : ℝ) ≤
        pade22Lo ((uDen68 (i.val + 1) : ℝ) / ((3 * uNum68 (i.val + 1) : ℕ) : ℝ)) *
          (((21 * yhiD : ℕ) : ℝ) / ((50 * yhiN : ℕ) : ℝ)) := by
      calc (branchWorstNat i.val k : ℝ) / (scale68 : ℝ)
          ≤ (tailVal : ℝ) / (scale68 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hbw_le) (by unfold scale68; positivity)
        _ ≤ _ := by
            rw [htail_eq]
            apply pade22LoMulFloorNat_le
            · have := hki.2.2.1; omega
            · have : 0 < yhiN := by omega
              omega
    have hz_eq : (uDen68 (i.val + 1) : ℝ) / ((3 * uNum68 (i.val + 1) : ℕ) : ℝ) =
        1 / (3 * uReal68 (i.val + 1)) := by
      unfold uReal68; push_cast
      have h1' : (uNum68 (i.val + 1) : ℝ) ≠ 0 := by exact_mod_cast hki.2.2.1.ne'
      have h2' : (uDen68 (i.val + 1) : ℝ) ≠ 0 := by exact_mod_cast hki.2.2.2.1.ne'
      field_simp [h1', h2']
    have hAy_eq : (((21 * yhiD : ℕ) : ℝ) / ((50 * yhiN : ℕ) : ℝ)) = (21 / 50 : ℝ) / yhi := by
      rw [hyhi_eq]; push_cast
      have h1' : (yhiN : ℝ) ≠ 0 := by exact_mod_cast (show 0 < yhiN by omega).ne'
      have h2' : (yhiD : ℝ) ≠ 0 := by
        dsimp [yhiD, p2]; exact_mod_cast (show 0 < p2 * uDen68 (i.val + 1) by
          have := hki.2.2.2.1; positivity).ne'
      field_simp [h1', h2']
    calc (branchWorstNat i.val k : ℝ) / (scale68 : ℝ)
        ≤ pade22Lo (1 / (3 * uReal68 (i.val + 1))) * ((21 / 50 : ℝ) / yhi) := by
          rw [← hz_eq, ← hAy_eq]; exact h1
      _ ≤ (1 + 1 / (3 * uReal68 (i.val + 1))) ^ (7 / 16 : ℝ) * ((21 / 50 : ℝ) / yhi) := by
          apply mul_le_mul_of_nonneg_right (pade22Lo_le_rpow _ (by positivity))
          have : 0 < yhi := by linarith
          positivity
      _ ≤ (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) * ((21 / 50 : ℝ) / y) := by
          apply mul_le_mul
          · apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            have : 1 / (3 * uReal68 (i.val + 1)) ≤ 1 / (3 * x) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            linarith
          · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hy_lt_yhi.le
          · have : 0 < yhi := by linarith
            positivity
          · positivity
  · rcases exists_bin68 hy_ge1 (not_le.mp hy341) with ⟨j, hjlo, hjhi⟩
    rw [psi68_eq_on_bin hjlo hjhi]
    have h1m : 1 - (1 - dReal68 j.val) = dReal68 j.val := by ring
    rw [h1m]
    have hkj := check_knots_and_deficits_nat.1 j
    have hcond1 : yloN * uDen68 (j.val + 1) < uNum68 (j.val + 1) * yloD := by
      have hlt : (yloN : ℝ) / (yloD : ℝ) < (uNum68 (j.val + 1) : ℝ) / (uDen68 (j.val + 1) : ℝ) := by
        rw [← hylo_eq]; exact lt_of_le_of_lt hylo_le hjhi
      have hd1 : (0 : ℝ) < (yloD : ℝ) := by dsimp [yloD, p2]; have := hki.2.1; positivity
      have hd2 : (0 : ℝ) < (uDen68 (j.val + 1) : ℝ) := by exact_mod_cast hkj.2.2.2.1
      have hR := (div_lt_div_iff₀ hd1 hd2).mp hlt
      exact_mod_cast hR
    have hcond2 : uNum68 j.val * yhiD < yhiN * uDen68 j.val := by
      have hlt : (uNum68 j.val : ℝ) / (uDen68 j.val : ℝ) < (yhiN : ℝ) / (yhiD : ℝ) := by
        rw [← hyhi_eq]; exact lt_of_le_of_lt hjlo hy_lt_yhi
      have hd1 : (0 : ℝ) < (uDen68 j.val : ℝ) := by exact_mod_cast hkj.2.1
      have hd2 : (0 : ℝ) < (yhiD : ℝ) := by dsimp [yhiD, p2]; have := hki.2.2.2.1; positivity
      have hR := (div_lt_div_iff₀ hd1 hd2).mp hlt
      exact_mod_cast hR
    let x1N := uNum68 (i.val + 1)
    let x1D := uDen68 (i.val + 1)
    let x2N := p2 * uNum68 (j.val + 1) - uDen68 (j.val + 1)
    let x2D := 3 * uDen68 (j.val + 1)
    let xe := if x1N * x2D ≤ x2N * x1D then (x1N, x1D) else (x2N, x2D)
    have hstep_eq : stepFn j.val =
        some (pade22LoMulFloorNat xe.2 (3 * xe.1) (dNum68 j.val) (dDen68 j.val)) := by
      dsimp [stepFn, xe, x1N, x1D, x2N, x2D]
      simp only [hcond1, hcond2, and_self, ↓reduceIte]
    have hbw_le : branchWorstNat i.val k ≤
        pade22LoMulFloorNat xe.2 (3 * xe.1) (dNum68 j.val) (dDen68 j.val) := by
      rw [hfold_eq]
      exact foldl_min_le_mem (List.range 68) stepFn tailVal j.val _
        (List.mem_range.mpr j.isLt) hstep_eq
    have hp2_ge2 : 2 ≤ p2 := by
      dsimp [p2]; calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hu_ge1 : uDen68 (j.val + 1) < uNum68 (j.val + 1) := by
      have hlt : (1 : ℝ) < uReal68 (j.val + 1) := by
        rw [← uReal68_zero]; exact uReal68_strictMono (by omega) (by omega)
      unfold uReal68 at hlt
      have hden : (0 : ℝ) < (uDen68 (j.val + 1) : ℝ) := by exact_mod_cast hkj.2.2.2.1
      have hR := (lt_div_iff₀ hden).mp hlt
      have hR' : (uDen68 (j.val + 1) : ℝ) < (uNum68 (j.val + 1) : ℝ) := by linarith
      exact_mod_cast hR'
    have hge_sub : uDen68 (j.val + 1) < p2 * uNum68 (j.val + 1) := by nlinarith
    have hx2_pos : 0 < x2N := by dsimp [x2N]; omega
    have hxe1_pos : 0 < xe.1 := by
      dsimp [xe]; split_ifs
      · exact hki.2.2.1
      · exact hx2_pos
    have hxe2_pos : 0 < xe.2 := by
      dsimp [xe]; split_ifs
      · exact hki.2.2.2.1
      · have := hkj.2.2.2.1; omega
    have h1 : (branchWorstNat i.val k : ℝ) / (scale68 : ℝ) ≤
        pade22Lo ((xe.2 : ℝ) / ((3 * xe.1 : ℕ) : ℝ)) * dReal68 j.val := by
      calc (branchWorstNat i.val k : ℝ) / (scale68 : ℝ)
          ≤ (pade22LoMulFloorNat xe.2 (3 * xe.1) (dNum68 j.val) (dDen68 j.val) : ℝ) / (scale68 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hbw_le) (by unfold scale68; positivity)
        _ ≤ pade22Lo ((xe.2 : ℝ) / ((3 * xe.1 : ℕ) : ℝ)) * ((dNum68 j.val : ℝ) / (dDen68 j.val : ℝ)) :=
            pade22LoMulFloorNat_le _ _ _ _ (by omega) hkj.2.2.2.2.2.2.1
    have hx_le_xe : x ≤ (xe.1 : ℝ) / (xe.2 : ℝ) := by
      have hx_le_x2 : x ≤ (x2N : ℝ) / (x2D : ℝ) := by
        have hy_lt' : (3 * x + 1) / (2 : ℝ) ^ k < (uNum68 (j.val + 1) : ℝ) / (uDen68 (j.val + 1) : ℝ) := hjhi
        have hdenj : (0 : ℝ) < (uDen68 (j.val + 1) : ℝ) := by exact_mod_cast hkj.2.2.2.1
        have h3x : 3 * x + 1 < ((uNum68 (j.val + 1) : ℝ) / (uDen68 (j.val + 1) : ℝ)) * (2 : ℝ) ^ k :=
          (div_lt_iff₀ (by positivity)).mp hy_lt'
        have hsub_cast : (x2N : ℝ) = (2 : ℝ) ^ k * (uNum68 (j.val + 1) : ℝ) - (uDen68 (j.val + 1) : ℝ) := by
          have hp2R : (p2 : ℝ) = (2 : ℝ) ^ k := by dsimp [p2]; push_cast; rfl
          dsimp [x2N]
          rw [Nat.cast_sub hge_sub.le, Nat.cast_mul, hp2R]
        rw [hsub_cast]; dsimp [x2D]; push_cast
        rw [le_div_iff₀ (by positivity)]
        have h3x' : 3 * x + 1 < ((2 : ℝ) ^ k * (uNum68 (j.val + 1) : ℝ)) / (uDen68 (j.val + 1) : ℝ) := by
          have : ((uNum68 (j.val + 1) : ℝ) / (uDen68 (j.val + 1) : ℝ)) * (2 : ℝ) ^ k =
              ((2 : ℝ) ^ k * (uNum68 (j.val + 1) : ℝ)) / (uDen68 (j.val + 1) : ℝ) := by ring
          linarith
        have hmul := (lt_div_iff₀ hdenj).mp h3x'
        linarith
      dsimp [xe]; split_ifs
      · exact hhi.le
      · exact hx_le_x2
    have hxe_pos : 0 < (xe.1 : ℝ) / (xe.2 : ℝ) :=
      div_pos (by exact_mod_cast hxe1_pos) (by exact_mod_cast hxe2_pos)
    have hz_eq : (xe.2 : ℝ) / ((3 * xe.1 : ℕ) : ℝ) = 1 / (3 * ((xe.1 : ℝ) / (xe.2 : ℝ))) := by
      push_cast
      have h1' : (xe.1 : ℝ) ≠ 0 := by exact_mod_cast hxe1_pos.ne'
      have h2' : (xe.2 : ℝ) ≠ 0 := by exact_mod_cast hxe2_pos.ne'
      field_simp [h1', h2']
    have hd_nn : 0 ≤ dReal68 j.val := by unfold dReal68; positivity
    calc (branchWorstNat i.val k : ℝ) / (scale68 : ℝ)
        ≤ pade22Lo (1 / (3 * ((xe.1 : ℝ) / (xe.2 : ℝ)))) * dReal68 j.val := by
          rw [← hz_eq]; exact h1
      _ ≤ (1 + 1 / (3 * ((xe.1 : ℝ) / (xe.2 : ℝ)))) ^ (7 / 16 : ℝ) * dReal68 j.val :=
          mul_le_mul_of_nonneg_right (pade22Lo_le_rpow _ (by positivity)) hd_nn
      _ ≤ (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) * dReal68 j.val := by
          apply mul_le_mul_of_nonneg_right _ hd_nn
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          have : 1 / (3 * ((xe.1 : ℝ) / (xe.2 : ℝ))) ≤ 1 / (3 * x) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith

/-! ### Case 1: Interior `[1, 341)` Superharmonic Proof via Pure-`Nat` 68-Bin Certificate -/

private lemma half_pow_div_rpow (a : ℕ) (α : ℝ) :
    (1 / 2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ (a + 1)) ^ α =
      (2 : ℝ) ^ (-((1 + α) * ((a + 1 : ℕ) : ℝ))) := by
  have h1 : (1 / 2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (a + 1), ← Real.rpow_neg (by norm_num)]
  have h2 : (((2 : ℝ) ^ (a + 1)) ^ α)⁻¹ = (2 : ℝ) ^ (-(α * ((a + 1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_natCast (2 : ℝ) (a + 1), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num), mul_comm]
  rw [div_eq_mul_inv, h1, h2, ← Real.rpow_add (by norm_num)]
  congr 1; ring

private lemma P_killed_hCert68_le_interior {x : ℝ} (hx1 : 1 ≤ x) (hx341 : x < 341) :
    P_killed 1 1 hCert68 x ≤ rhoQSD * hCert68 x := by
  rcases exists_bin68 hx1 hx341 with ⟨i, hlo, hhi⟩
  have hki := check_knots_and_deficits_nat.1 i
  have ha1_ge2 : 2 ≤ amax68 i.val := hki.2.2.2.2.2.2.2.2.1
  have ha1_le9 : amax68 i.val ≤ 9 := hki.2.2.2.2.2.2.2.2.2.1
  have hx_pos : 0 < x := by linarith
  have hu1_pos : (0 : ℝ) < uReal68 i.val := by
    unfold uReal68; exact div_pos (by exact_mod_cast hki.1) (by exact_mod_cast hki.2.1)
  have htsum_eq : P_killed 1 1 hCert68 x =
      ∑ a ∈ Finset.range (amax68 i.val),
        (1 / 2 : ℝ) ^ (a + 1) * hCert68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) := by
    unfold P_killed
    rw [tsum_eq_sum (s := Finset.range (amax68 i.val))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha_lt : a < amax68 i.val := Finset.mem_range.mp ha
      have hge1 : (1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1) := by
        rw [one_le_div (by positivity)]
        have hp2 : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ amax68 i.val :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3u : (2 : ℝ) ^ amax68 i.val ≤ 3 * uReal68 i.val + 1 := by
          unfold uReal68
          have hden : (0 : ℝ) < (uDen68 i.val : ℝ) := by exact_mod_cast hki.2.1
          have hnat : (2 : ℝ) ^ amax68 i.val * (uDen68 i.val : ℝ) ≤
              3 * (uNum68 i.val : ℝ) + (uDen68 i.val : ℝ) := by
            exact_mod_cast hki.2.2.2.2.2.2.2.2.2.2.1
          rw [show 3 * ((uNum68 i.val : ℝ) / (uDen68 i.val : ℝ)) + 1 =
              (3 * (uNum68 i.val : ℝ) + (uDen68 i.val : ℝ)) / (uDen68 i.val : ℝ) by
            field_simp [hden.ne']]
          exact (le_div_iff₀ hden).mpr hnat
        linarith
      simp only [hge1, ↓reduceIte]
    · intro a ha
      have ha_ge : amax68 i.val ≤ a := by simpa [Finset.mem_range] using ha
      have hlt1 : ¬ ((1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1)) := by
        rw [not_le, div_lt_one (by positivity)]
        have hp2 : (2 : ℝ) ^ (amax68 i.val + 1) ≤ (2 : ℝ) ^ (a + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3u : 3 * uReal68 (i.val + 1) + 1 ≤ (2 : ℝ) ^ (amax68 i.val + 1) := by
          unfold uReal68
          have hden : (0 : ℝ) < (uDen68 (i.val + 1) : ℝ) := by exact_mod_cast hki.2.2.2.1
          have hnat : 3 * (uNum68 (i.val + 1) : ℝ) + (uDen68 (i.val + 1) : ℝ) ≤
              (2 : ℝ) ^ (amax68 i.val + 1) * (uDen68 (i.val + 1) : ℝ) := by
            exact_mod_cast hki.2.2.2.2.2.2.2.2.2.2.2
          rw [show 3 * ((uNum68 (i.val + 1) : ℝ) / (uDen68 (i.val + 1) : ℝ)) + 1 =
              (3 * (uNum68 (i.val + 1) : ℝ) + (uDen68 (i.val + 1) : ℝ)) / (uDen68 (i.val + 1) : ℝ) by
            field_simp [hden.ne']]
          exact (div_le_iff₀ hden).mpr hnat
        linarith
      simp only [hlt1, ↓reduceIte, mul_zero]
  rw [htsum_eq]
  have hterm_id : ∀ a ∈ Finset.range (amax68 i.val),
      (1 / 2 : ℝ) ^ (a + 1) * hCert68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) =
        x ^ (7 / 16 : ℝ) * (3 : ℝ) ^ (7 / 16 : ℝ) *
          ((2 : ℝ) ^ (-(23 * ((a + 1 : ℕ) : ℝ) / 16)) *
            ((1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) -
              (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) * (1 - psi68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1))))) := by
    intro a _
    unfold hCert68
    have hsplit : (3 * x + 1) / (2 : ℝ) ^ (a + 1) =
        x * (3 * (1 + 1 / (3 * x))) / (2 : ℝ) ^ (a + 1) := by
      field_simp [hx_pos.ne']
    have hrpow : ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ) =
        x ^ (7 / 16 : ℝ) * (3 : ℝ) ^ (7 / 16 : ℝ) * (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) /
          ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ) := by
      rw [hsplit, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hx_pos.le (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
      ring
    have h2pow : (1 / 2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ) =
        (2 : ℝ) ^ (-(23 * ((a + 1 : ℕ) : ℝ) / 16)) := by
      rw [half_pow_div_rpow a (7 / 16 : ℝ)]
      congr 1; ring
    rw [hrpow]
    calc (1 / 2 : ℝ) ^ (a + 1) *
          (x ^ (7 / 16 : ℝ) * (3 : ℝ) ^ (7 / 16 : ℝ) * (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) /
            ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ) * psi68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)))
        = x ^ (7 / 16 : ℝ) * (3 : ℝ) ^ (7 / 16 : ℝ) *
            (((1 / 2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ)) *
              ((1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) * psi68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)))) := by ring
      _ = _ := by rw [h2pow]; ring
  rw [Finset.sum_congr rfl hterm_id, ← Finset.mul_sum]
  have hrhs_id : rhoQSD * hCert68 x =
      x ^ (7 / 16 : ℝ) * (3 : ℝ) ^ (7 / 16 : ℝ) *
        ((1 - dReal68 i.val) * (1 / ((2 : ℝ) ^ (23 / 16 : ℝ) - 1))) := by
    unfold rhoQSD hCert68
    rw [psi68_eq_on_bin hlo hhi]; ring
  rw [hrhs_id]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hrhi_bound : (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) ≤
      (pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) / (scale68 : ℝ) := by
    have hz_eq : (uDen68 i.val : ℝ) / ((3 * uNum68 i.val : ℕ) : ℝ) = 1 / (3 * uReal68 i.val) := by
      unfold uReal68; push_cast
      have h1' : (uNum68 i.val : ℝ) ≠ 0 := by exact_mod_cast hki.1.ne'
      have h2' : (uDen68 i.val : ℝ) ≠ 0 := by exact_mod_cast hki.2.1.ne'
      field_simp [h1', h2']
    calc (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ)
        ≤ (1 + 1 / (3 * uReal68 i.val)) ^ (7 / 16 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          have := one_div_le_one_div_of_le (by positivity) (by linarith : 3 * uReal68 i.val ≤ 3 * x)
          linarith
      _ ≤ pade32Hi (1 / (3 * uReal68 i.val)) := rpow_le_pade32Hi _ (by positivity)
      _ = pade32Hi ((uDen68 i.val : ℝ) / ((3 * uNum68 i.val : ℕ) : ℝ)) := by rw [hz_eq]
      _ ≤ _ := pade32Hi_le_ceilNat _ _ (by have := hki.1; omega)
  have hsum_ub :
      ∑ a ∈ Finset.range (amax68 i.val),
        (2 : ℝ) ^ (-(23 * ((a + 1 : ℕ) : ℝ) / 16)) *
          ((1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) -
            (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) * (1 - psi68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)))) ≤
      ∑ a ∈ Finset.range (amax68 i.val),
        (((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) / (scale68 : ℝ)) *
          ((wHi68 (a + 1) : ℝ) / (scale68 : ℝ)) -
        ((branchWorstNat i.val (a + 1) : ℝ) / (scale68 : ℝ)) *
          ((wLo68 (a + 1) : ℝ) / (scale68 : ℝ))) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_lt : a < amax68 i.val := Finset.mem_range.mp ha
    have ⟨hwlo, hwhi⟩ := w68_bounds (a + 1) (by omega) (by omega)
    have hbw := branchWorstNat_le_real i (a + 1) (by omega) (by omega) hlo hhi
    have h1 : (2 : ℝ) ^ (-(23 * ((a + 1 : ℕ) : ℝ) / 16)) * (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) ≤
        ((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) / (scale68 : ℝ)) *
          ((wHi68 (a + 1) : ℝ) / (scale68 : ℝ)) := by
      rw [mul_comm]
      exact mul_le_mul hrhi_bound hwhi (Real.rpow_nonneg (by norm_num) _) (by unfold scale68; positivity)
    have h2 : ((branchWorstNat i.val (a + 1) : ℝ) / (scale68 : ℝ)) *
          ((wLo68 (a + 1) : ℝ) / (scale68 : ℝ)) ≤
        (2 : ℝ) ^ (-(23 * ((a + 1 : ℕ) : ℝ) / 16)) *
          ((1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) * (1 - psi68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)))) := by
      rw [mul_comm ((2 : ℝ) ^ _)]
      exact mul_le_mul hbw hwlo (by unfold scale68; positivity) (by
        have hpsi1 : psi68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) ≤ 1 :=
          (psi68_bounds (x := (3 * x + 1) / (2 : ℝ) ^ (a + 1)) (by
            have hp2 : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ amax68 i.val :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h3u : (2 : ℝ) ^ amax68 i.val ≤ 3 * uReal68 i.val + 1 := by
              unfold uReal68
              have hden : (0 : ℝ) < (uDen68 i.val : ℝ) := by exact_mod_cast hki.2.1
              have hnat : (2 : ℝ) ^ amax68 i.val * (uDen68 i.val : ℝ) ≤
                  3 * (uNum68 i.val : ℝ) + (uDen68 i.val : ℝ) := by
                exact_mod_cast hki.2.2.2.2.2.2.2.2.2.2.1
              rw [show 3 * ((uNum68 i.val : ℝ) / (uDen68 i.val : ℝ)) + 1 =
                  (3 * (uNum68 i.val : ℝ) + (uDen68 i.val : ℝ)) / (uDen68 i.val : ℝ) by
                field_simp [hden.ne']]
              exact (le_div_iff₀ hden).mpr hnat
            rw [one_le_div (by positivity)]; linarith)).2
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))
    linarith
  refine le_trans hsum_ub ?_
  have hchk := check_all_68_bins_nat i
  unfold checkBin68Nat at hchk
  simp only [decide_eq_true_eq, foldl_add_eq_sum_range] at hchk
  have h1md_le : ((((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val : ℕ) : ℝ) /
      (scale68 : ℝ) ≤ 1 - dReal68 i.val := by
    have hdpos : (0 : ℝ) < (dDen68 i.val : ℝ) := by exact_mod_cast hki.2.2.2.2.2.2.1
    have hdle : dNum68 i.val ≤ dDen68 i.val := by have := hki.2.2.2.2.2.2.2.1; omega
    have hsub : 1 - dReal68 i.val = ((dDen68 i.val - dNum68 i.val : ℕ) : ℝ) / (dDen68 i.val : ℝ) := by
      unfold dReal68; rw [Nat.cast_sub hdle]; field_simp [hdpos.ne']
    rw [hsub, div_le_div_iff₀ (by unfold scale68; positivity) hdpos]
    have hnat : (((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val) * dDen68 i.val ≤
        (dDen68 i.val - dNum68 i.val) * scale68 := Nat.div_mul_le_self _ _
    exact_mod_cast hnat
  have hbase_le : ((((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val : ℕ) : ℝ) *
      (inv2m1Lo68 : ℝ) / ((scale68 : ℝ) ^ 2) ≤
      (1 - dReal68 i.val) * (1 / ((2 : ℝ) ^ (23 / 16 : ℝ) - 1)) := by
    have hrew : ((((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val : ℕ) : ℝ) *
        (inv2m1Lo68 : ℝ) / ((scale68 : ℝ) ^ 2) =
        (((((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val : ℕ) : ℝ) / (scale68 : ℝ)) *
        ((inv2m1Lo68 : ℝ) / (scale68 : ℝ)) := by ring
    rw [hrew]
    exact mul_le_mul h1md_le inv2m1Lo_le (by unfold inv2m1Lo68 scale68; positivity) (by
      linarith [show (0 : ℝ) ≤ ((((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val : ℕ) : ℝ) / (scale68 : ℝ) by unfold scale68; positivity])
  have hchkR :
      ((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) *
        ∑ a ∈ Finset.range (amax68 i.val), (wHi68 (a + 1) : ℝ)) ≤
      ((((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val : ℕ) : ℝ) * (inv2m1Lo68 : ℝ) +
        ∑ a ∈ Finset.range (amax68 i.val), (branchWorstNat i.val (a + 1) : ℝ) * (wLo68 (a + 1) : ℝ) := by
    exact_mod_cast hchk
  have hdiv :
      ∑ a ∈ Finset.range (amax68 i.val),
        (((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) / (scale68 : ℝ)) *
          ((wHi68 (a + 1) : ℝ) / (scale68 : ℝ)) -
        ((branchWorstNat i.val (a + 1) : ℝ) / (scale68 : ℝ)) *
          ((wLo68 (a + 1) : ℝ) / (scale68 : ℝ))) =
      (((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) *
          ∑ a ∈ Finset.range (amax68 i.val), (wHi68 (a + 1) : ℝ)) -
        ∑ a ∈ Finset.range (amax68 i.val), (branchWorstNat i.val (a + 1) : ℝ) * (wLo68 (a + 1) : ℝ)) /
        ((scale68 : ℝ) ^ 2) := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∀ a ∈ Finset.range (amax68 i.val),
        ((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) / (scale68 : ℝ)) *
          ((wHi68 (a + 1) : ℝ) / (scale68 : ℝ)) =
        ((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) * (wHi68 (a + 1) : ℝ)) /
          ((scale68 : ℝ) ^ 2) := fun _ _ => by ring
    have h2 : ∀ a ∈ Finset.range (amax68 i.val),
        ((branchWorstNat i.val (a + 1) : ℝ) / (scale68 : ℝ)) *
          ((wLo68 (a + 1) : ℝ) / (scale68 : ℝ)) =
        ((branchWorstNat i.val (a + 1) : ℝ) * (wLo68 (a + 1) : ℝ)) / ((scale68 : ℝ) ^ 2) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.mul_sum, sub_div]
  rw [hdiv]
  have hsc2 : (0 : ℝ) < (scale68 : ℝ) ^ 2 := by unfold scale68; positivity
  have hstep : (((pade32HiCeilNat (uDen68 i.val) (3 * uNum68 i.val) : ℝ) *
        ∑ a ∈ Finset.range (amax68 i.val), (wHi68 (a + 1) : ℝ)) -
      ∑ a ∈ Finset.range (amax68 i.val), (branchWorstNat i.val (a + 1) : ℝ) * (wLo68 (a + 1) : ℝ)) /
      ((scale68 : ℝ) ^ 2) ≤
      ((((dDen68 i.val - dNum68 i.val) * scale68) / dDen68 i.val : ℕ) : ℝ) *
        (inv2m1Lo68 : ℝ) / ((scale68 : ℝ) ^ 2) := by
    exact div_le_div_of_nonneg_right (by linarith) hsc2.le
  exact le_trans hstep hbase_le

/-! ### Case 2: Infinite Tail `[341, ∞)` Analytic Zero-Gap Superharmonic Proof -/

private noncomputable def rhoM1QSD : ℝ :=
  (3 : ℝ) ^ (-(9 / 16 : ℝ)) / ((2 : ℝ) ^ (7 / 16 : ℝ) - 1)

private lemma pow2_7_16_bounds :
    (13542 / 10000 : ℝ) ≤ (2 : ℝ) ^ (7 / 16 : ℝ) ∧
    (2 : ℝ) ^ (7 / 16 : ℝ) ≤ (13543 / 10000 : ℝ) := by
  constructor
  · exact le_rpow_div16 (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_div16_le (m := 7) (by norm_num) (by norm_num) (by norm_num)

private lemma pow3_9_16_le : (3 : ℝ) ^ (9 / 16 : ℝ) ≤ 18552 / 10000 :=
  rpow_div16_le (m := 9) (by norm_num) (by norm_num) (by norm_num)

private lemma pow341_neg7_16_le : (341 : ℝ) ^ (-(7 / 16 : ℝ)) ≤ 78 / 1000 := by
  rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
  exact le_rpow_div16 (m := 7) (by norm_num) (by norm_num) (by norm_num)

private lemma rhoM1QSD_ge : (152138 / 100000 : ℝ) ≤ rhoM1QSD := by
  unfold rhoM1QSD
  have ⟨h2lo, h2hi⟩ := pow2_7_16_bounds
  have h3hi := pow3_9_16_le
  have hden : 0 < (2 : ℝ) ^ (7 / 16 : ℝ) - 1 := by linarith
  have h3neg : (10000 / 18552 : ℝ) ≤ (3 : ℝ) ^ (-(9 / 16 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
    calc (3 : ℝ) ^ (9 / 16 : ℝ) ≤ 18552 / 10000 := h3hi
      _ = (10000 / 18552 : ℝ)⁻¹ := by norm_num
  rw [le_div_iff₀ hden]
  nlinarith

private lemma tsum_dyadic_below_le {c U α : ℝ} (hc : 0 < c) (hU : 0 < U) (hα : 0 < α) :
    (∑' a : ℕ, if c / (2 : ℝ) ^ (a + 1) < U then (c / (2 : ℝ) ^ (a + 1)) ^ α else 0) ≤
      U ^ α / (1 - (2 : ℝ) ^ (-α)) := by
  have h2a_lt1 : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow (by norm_num) hα
  have h2a_nn : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
  have hex : ∃ a : ℕ, c / (2 : ℝ) ^ (a + 1) < U := by
    obtain ⟨n, hn⟩ := exists_nat_gt (c / U)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
      have : n < 2 ^ (n + 1) := lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
      exact_mod_cast this
    have hcU : c < (n : ℝ) * U := (div_lt_iff₀ hU).mp hn
    nlinarith
  classical
  set a₀ := Nat.find hex
  have ha₀ : c / (2 : ℝ) ^ (a₀ + 1) < U := Nat.find_spec hex
  have hmin : ∀ a < a₀, ¬ (c / (2 : ℝ) ^ (a + 1) < U) := fun a ha => Nat.find_min hex ha
  have hterm_le : ∀ k : ℕ,
      (if c / (2 : ℝ) ^ (a₀ + k + 1) < U then (c / (2 : ℝ) ^ (a₀ + k + 1)) ^ α else 0) ≤
        U ^ α * ((2 : ℝ) ^ (-α)) ^ k := by
    intro k
    split_ifs
    · have hdiv : c / (2 : ℝ) ^ (a₀ + k + 1) = (c / (2 : ℝ) ^ (a₀ + 1)) / (2 : ℝ) ^ k := by
        rw [show a₀ + k + 1 = (a₀ + 1) + k by omega, pow_add, div_div]
      rw [hdiv, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
      have hpow2 : (((2 : ℝ) ^ k) ^ α)⁻¹ = ((2 : ℝ) ^ (-α)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k,
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hpow2]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ha₀.le hα.le) (by positivity)
    · positivity
  have hsum_geom : Summable (fun k : ℕ => U ^ α * ((2 : ℝ) ^ (-α)) ^ k) :=
    (summable_geometric_of_lt_one h2a_nn h2a_lt1).mul_left _
  have hsum_shift : Summable (fun k : ℕ =>
      if c / (2 : ℝ) ^ (a₀ + k + 1) < U then (c / (2 : ℝ) ^ (a₀ + k + 1)) ^ α else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) hterm_le hsum_geom
  have hsum_orig : Summable (fun a : ℕ =>
      if c / (2 : ℝ) ^ (a + 1) < U then (c / (2 : ℝ) ^ (a + 1)) ^ α else 0) :=
    (summable_nat_add_iff a₀).mp (by
      convert hsum_shift using 1; ext k; simp [Nat.add_comm a₀ k, Nat.add_assoc])
  have hshift_eq :
      (∑' a : ℕ, if c / (2 : ℝ) ^ (a + 1) < U then (c / (2 : ℝ) ^ (a + 1)) ^ α else 0) =
        ∑' k : ℕ, if c / (2 : ℝ) ^ (a₀ + k + 1) < U then (c / (2 : ℝ) ^ (a₀ + k + 1)) ^ α else 0 := by
    rw [← hsum_orig.sum_add_tsum_nat_add a₀]
    have hzero : ∑ a ∈ Finset.range a₀,
        (if c / (2 : ℝ) ^ (a + 1) < U then (c / (2 : ℝ) ^ (a + 1)) ^ α else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne := hmin a (Finset.mem_range.mp ha)
      simp only [hne, ↓reduceIte]
    rw [hzero, zero_add]
    refine tsum_congr fun k => ?_
    simp [Nat.add_comm k a₀, Nat.add_assoc]
  rw [hshift_eq]
  calc (∑' k : ℕ, if c / (2 : ℝ) ^ (a₀ + k + 1) < U then (c / (2 : ℝ) ^ (a₀ + k + 1)) ^ α else 0)
      ≤ ∑' k : ℕ, U ^ α * ((2 : ℝ) ^ (-α)) ^ k := hsum_shift.tsum_le_tsum hterm_le hsum_geom
    _ = U ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one h2a_nn h2a_lt1]
    _ = U ^ α / (1 - (2 : ℝ) ^ (-α)) := by rw [div_eq_mul_inv]

private lemma hCert68_tail_decomposition {y : ℝ} (hy : 1 ≤ y) :
    hCert68 y ≤ y ^ (7 / 16 : ℝ) - (21 / 50 : ℝ) * y ^ (-(9 / 16 : ℝ)) +
      ∑ i ∈ Finset.range 68,
        (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
          (if y < uReal68 (i + 1) then 1 else 0) := by
  have hy_pos : 0 < y := by linarith
  by_cases hy341 : 341 ≤ y
  · unfold hCert68
    rw [psi68_eq_tail hy341]
    have hpow : y ^ (7 / 16 : ℝ) * ((21 / 50 : ℝ) / y) = (21 / 50 : ℝ) * y ^ (-(9 / 16 : ℝ)) := by
      rw [mul_div_assoc', mul_comm (y ^ _), mul_div_assoc, ← Real.rpow_sub_one hy_pos.ne']
      norm_num
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range 68,
        (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
          (if y < uReal68 (i + 1) then 1 else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    linarith [show y ^ (7 / 16 : ℝ) * (1 - (21 / 50 : ℝ) / y) =
        y ^ (7 / 16 : ℝ) - (21 / 50 : ℝ) * y ^ (-(9 / 16 : ℝ)) by rw [mul_sub, mul_one, hpow]]
  · rcases exists_bin68 hy (not_le.mp hy341) with ⟨j, hjlo, hjhi⟩
    unfold hCert68
    rw [psi68_eq_on_bin hjlo hjhi]
    have htel : ∑ i ∈ Finset.range 68,
        (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
          (if y < uReal68 (i + 1) then 1 else 0) =
        (mSufScaled68 j.val : ℝ) / 100000000 := by
      have hsplit : ∑ i ∈ Finset.range 68,
          (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
            (if y < uReal68 (i + 1) then 1 else 0) =
          ∑ i ∈ Finset.Ico j.val 68,
            (((mSufScaled68 i : ℝ) - (mSufScaled68 (i + 1) : ℝ)) / 100000000) := by
        rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt j.isLt)]
        have hleft : ∑ i ∈ Finset.range j.val,
            (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
              (if y < uReal68 (i + 1) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hilt : i < j.val := Finset.mem_range.mp hi
          have hle : uReal68 (i + 1) ≤ y := le_trans (uReal68_mono (by omega) (by omega)) hjlo
          have hnl : ¬ (y < uReal68 (i + 1)) := not_lt.mpr hle
          simp only [hnl, ↓reduceIte, mul_zero]
        rw [hleft, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hige : j.val ≤ i := (Finset.mem_Ico.mp hi).1
        have hilt : i < 68 := (Finset.mem_Ico.mp hi).2
        have hlt : y < uReal68 (i + 1) := lt_of_lt_of_le hjhi (uReal68_mono (by omega) (by omega))
        simp only [hlt, ↓reduceIte, mul_one]
        have hmono := check_mSuf_properties.2.1 ⟨i, hilt⟩
        rw [Nat.cast_sub hmono]
      rw [hsplit, ← Finset.sum_div]
      have htel_aux : ∀ (a b : ℕ) (f : ℕ → ℝ), a ≤ b →
          ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
        intro a b f hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]; ring
      rw [htel_aux j.val 68 (fun i => (mSufScaled68 i : ℝ)) (le_of_lt j.isLt),
        check_mSuf_properties.2.2]
      simp
    rw [htel]
    have hkj := check_knots_and_deficits_nat.1 j
    have hu_pos : (0 : ℝ) < uReal68 j.val := by
      unfold uReal68; exact div_pos (by exact_mod_cast hkj.1) (by exact_mod_cast hkj.2.1)
    have hdiff_le : (21 / 50 : ℝ) * y ^ (-(9 / 16 : ℝ)) - dReal68 j.val * y ^ (7 / 16 : ℝ) ≤
        (21 / 50 : ℝ) * (uReal68 j.val) ^ (-(9 / 16 : ℝ)) - dReal68 j.val * (uReal68 j.val) ^ (7 / 16 : ℝ) := by
      have h1 : y ^ (-(9 / 16 : ℝ)) ≤ (uReal68 j.val) ^ (-(9 / 16 : ℝ)) := by
        rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hu_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_le_rpow hu_pos.le hjlo (by norm_num))
      have h2 : (uReal68 j.val) ^ (7 / 16 : ℝ) ≤ y ^ (7 / 16 : ℝ) :=
        Real.rpow_le_rpow hu_pos.le hjlo (by norm_num)
      have hd_nn : 0 ≤ dReal68 j.val := by unfold dReal68; positivity
      nlinarith
    have hfac : (21 / 50 : ℝ) * (uReal68 j.val) ^ (-(9 / 16 : ℝ)) -
        dReal68 j.val * (uReal68 j.val) ^ (7 / 16 : ℝ) =
        ((21 / 50 : ℝ) - dReal68 j.val * uReal68 j.val) * (uReal68 j.val) ^ (-(9 / 16 : ℝ)) := by
      have hu1 : uReal68 j.val * (uReal68 j.val) ^ (-(9 / 16 : ℝ)) = (uReal68 j.val) ^ (7 / 16 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (uReal68 j.val)]
        rw [← Real.rpow_add hu_pos]; norm_num
      rw [sub_mul, mul_assoc, hu1]
    have hbmax_le : ((21 / 50 : ℝ) - dReal68 j.val * uReal68 j.val) * (uReal68 j.val) ^ (-(9 / 16 : ℝ)) ≤
        (bmaxScaled68 j.val : ℝ) / 100000000 := by
      by_cases hpos : 50 * dNum68 j.val * uNum68 j.val < 21 * dDen68 j.val * uDen68 j.val
      · have hq := check_knots_and_deficits_nat.2.1 j
        have hpos_q : 0 < qNeg9Num68 j.val := by
          by_contra h0
          have hq0 : qNeg9Num68 j.val = 0 := by omega
          rw [hq0, zero_pow (by norm_num), mul_zero] at hq
          have : 0 < (uDen68 j.val) ^ 9 * 1000 ^ 16 := by
            have := hkj.2.1; positivity
          omega
        have hq9 : (uReal68 j.val) ^ (-(9 / 16 : ℝ)) ≤ (qNeg9Num68 j.val : ℝ) / 1000 := by
          rw [Real.rpow_neg hu_pos.le,
            inv_le_comm₀ (Real.rpow_pos_of_pos hu_pos _) (by positivity)]
          apply le_rpow_div16 (m := 9) hu_pos.le (by positivity)
          unfold uReal68
          rw [inv_div, div_pow, div_pow, div_le_div_iff₀ (by positivity)
            (by exact_mod_cast (show 0 < (uDen68 j.val) ^ 9 by have := hkj.2.1; positivity))]
          have hqR : ((uDen68 j.val : ℝ) ^ 9 * (1000 : ℝ) ^ 16) ≤
              (uNum68 j.val : ℝ) ^ 9 * (qNeg9Num68 j.val : ℝ) ^ 16 := by exact_mod_cast hq
          linarith
        have hdiff_nn : 0 ≤ (21 / 50 : ℝ) - dReal68 j.val * uReal68 j.val := by
          unfold dReal68 uReal68
          have hd1 : (0 : ℝ) < (dDen68 j.val : ℝ) := by exact_mod_cast hkj.2.2.2.2.2.2.1
          have hd2 : (0 : ℝ) < (uDen68 j.val : ℝ) := by exact_mod_cast hkj.2.1
          have hR : (50 : ℝ) * (dNum68 j.val : ℝ) * (uNum68 j.val : ℝ) ≤
              21 * (dDen68 j.val : ℝ) * (uDen68 j.val : ℝ) := by exact_mod_cast hpos.le
          rw [sub_nonneg, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        refine le_trans (mul_le_mul_of_nonneg_left hq9 hdiff_nn) ?_
        unfold bmaxScaled68
        simp only [hpos, ↓reduceIte]
        set lhs := 21 * dDen68 j.val * uDen68 j.val
        set rhs := 50 * dNum68 j.val * uNum68 j.val
        set num := (lhs - rhs) * qNeg9Num68 j.val
        set den := 50 * dDen68 j.val * uDen68 j.val * 1000
        have hden_pos : 0 < den := by
          dsimp [den]; have := hkj.2.2.2.2.2.2.1; have := hkj.2.1; positivity
        have heq_rat : ((21 / 50 : ℝ) - dReal68 j.val * uReal68 j.val) *
            ((qNeg9Num68 j.val : ℝ) / 1000) = (num : ℝ) / (den : ℝ) := by
          unfold dReal68 uReal68
          dsimp [num, den, lhs, rhs]
          rw [Nat.cast_mul, Nat.cast_sub hpos.le]; push_cast
          have h1' : (dDen68 j.val : ℝ) ≠ 0 := by exact_mod_cast hkj.2.2.2.2.2.2.1.ne'
          have h2' : (uDen68 j.val : ℝ) ≠ 0 := by exact_mod_cast hkj.2.1.ne'
          field_simp [h1', h2']
          dsimp [lhs, rhs]; push_cast; ring
        rw [heq_rat, div_le_div_iff₀ (by exact_mod_cast hden_pos) (by norm_num)]
        have hnat : num * 100000000 ≤ ((num * 100000000 + den - 1) / den) * den :=
          nat_ceil_div_mul_ge (num * 100000000) den hden_pos
        exact_mod_cast hnat
      · have hle0 : (21 / 50 : ℝ) - dReal68 j.val * uReal68 j.val ≤ 0 := by
          unfold dReal68 uReal68
          have hd1 : (0 : ℝ) < (dDen68 j.val : ℝ) := by exact_mod_cast hkj.2.2.2.2.2.2.1
          have hd2 : (0 : ℝ) < (uDen68 j.val : ℝ) := by exact_mod_cast hkj.2.1
          have hR : 21 * (dDen68 j.val : ℝ) * (uDen68 j.val : ℝ) ≤
              50 * (dNum68 j.val : ℝ) * (uNum68 j.val : ℝ) := by
            exact_mod_cast (not_lt.mp hpos)
          rw [sub_nonpos, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        exact le_trans (mul_nonpos_of_nonpos_of_nonneg hle0 (Real.rpow_nonneg hu_pos.le _)) (by positivity)
    have hmsuf : (bmaxScaled68 j.val : ℝ) / 100000000 ≤ (mSufScaled68 j.val : ℝ) / 100000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast check_mSuf_properties.1 j) (by norm_num)
    linarith [show y ^ (7 / 16 : ℝ) * (1 - dReal68 j.val) =
        y ^ (7 / 16 : ℝ) - dReal68 j.val * y ^ (7 / 16 : ℝ) by ring]

private lemma P_killed_hCert68_le_tail {x : ℝ} (hx : 341 ≤ x) :
    P_killed 1 1 hCert68 x ≤ rhoQSD * hCert68 x := by
  have hx_pos : 0 < x := by linarith
  have h3x1_pos : 0 < 3 * x + 1 := by linarith
  have h2_23_lt1 : (2 : ℝ) ^ (-(23 / 16 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have h2_7_lt1 : (2 : ℝ) ^ (-(7 / 16 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hgeom_shift : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Summable (fun a : ℕ => r ^ (a + 1)) ∧ (∑' a : ℕ, r ^ (a + 1)) = r / (1 - r) := by
    intro r hr0 hr1
    have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left r
    have heq : (fun a : ℕ => r ^ (a + 1)) = (fun a : ℕ => r * r ^ a) := by
      ext a; rw [pow_succ, mul_comm]
    rw [heq]
    refine ⟨hs, ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  let y : ℕ → ℝ := fun a => (3 * x + 1) / (2 : ℝ) ^ (a + 1)
  let f1 : ℕ → ℝ := fun a => (1 / 2 : ℝ) ^ (a + 1) * (y a) ^ (7 / 16 : ℝ)
  let f2 : ℕ → ℝ := fun a => (1 / 2 : ℝ) ^ (a + 1) * (y a) ^ (-(9 / 16 : ℝ))
  let f2drop : ℕ → ℝ := fun a => if y a < 1 then f2 a else 0
  let f3 : ℕ → ℝ := fun a =>
    (1 / 2 : ℝ) ^ (a + 1) * ∑ i ∈ Finset.range 68,
      (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
        (if y a < uReal68 (i + 1) then 1 else 0)
  have hf1_eq : ∀ a : ℕ, f1 a = (3 * x + 1) ^ (7 / 16 : ℝ) * ((2 : ℝ) ^ (-(23 / 16 : ℝ))) ^ (a + 1) := by
    intro a; dsimp [f1, y]
    rw [Real.div_rpow h3x1_pos.le (by positivity),
      show (1 / 2 : ℝ) ^ (a + 1) * ((3 * x + 1) ^ (7 / 16 : ℝ) / ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ)) =
        (3 * x + 1) ^ (7 / 16 : ℝ) * ((1 / 2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ)) by ring,
      half_pow_div_rpow a (7 / 16 : ℝ)]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(23 / 16 : ℝ))) (a + 1), ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hf2_eq : ∀ a : ℕ, f2 a = (3 * x + 1) ^ (-(9 / 16 : ℝ)) * ((2 : ℝ) ^ (-(7 / 16 : ℝ))) ^ (a + 1) := by
    intro a; dsimp [f2, y]
    rw [Real.div_rpow h3x1_pos.le (by positivity),
      show (1 / 2 : ℝ) ^ (a + 1) * ((3 * x + 1) ^ (-(9 / 16 : ℝ)) / ((2 : ℝ) ^ (a + 1)) ^ (-(9 / 16 : ℝ))) =
        (3 * x + 1) ^ (-(9 / 16 : ℝ)) * ((1 / 2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ (a + 1)) ^ (-(9 / 16 : ℝ))) by ring,
      half_pow_div_rpow a (-(9 / 16 : ℝ))]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(7 / 16 : ℝ))) (a + 1), ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have ⟨hs1_geom, hsum1_geom⟩ := hgeom_shift (Real.rpow_nonneg (by norm_num) _) h2_23_lt1
  have ⟨hs2_geom, hsum2_geom⟩ := hgeom_shift (Real.rpow_nonneg (by norm_num) _) h2_7_lt1
  have hs1 : Summable f1 := (hs1_geom.mul_left ((3 * x + 1) ^ (7 / 16 : ℝ))).congr (fun a => (hf1_eq a).symm)
  have hs2 : Summable f2 := (hs2_geom.mul_left ((3 * x + 1) ^ (-(9 / 16 : ℝ)))).congr (fun a => (hf2_eq a).symm)
  have hs2drop : Summable f2drop :=
    Summable.of_nonneg_of_le (fun a => by dsimp [f2drop, f2]; split_ifs <;> positivity)
      (fun a => by dsimp [f2drop]; split_ifs; exact le_rfl; dsimp [f2]; positivity) hs2
  have hs3 : Summable f3 := by
    refine Summable.of_nonneg_of_le (fun a => by
      dsimp [f3]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity))
      (fun a => ?_) ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        ((1 / 2 : ℝ) * ∑ i ∈ Finset.range 68, (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000)))
    dsimp [f3]
    have hsum_le : ∑ i ∈ Finset.range 68,
        (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
          (if y a < uReal68 (i + 1) then 1 else 0) ≤
        ∑ i ∈ Finset.range 68, (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> [exact le_of_eq (mul_one _); exact le_trans (by rw [mul_zero]) (by positivity)]
    calc (1 / 2 : ℝ) ^ (a + 1) * ∑ i ∈ Finset.range 68,
          (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
            (if y a < uReal68 (i + 1) then 1 else 0)
        ≤ (1 / 2 : ℝ) ^ (a + 1) * ∑ i ∈ Finset.range 68,
            (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((1 / 2 : ℝ) * ∑ i ∈ Finset.range 68,
            (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000)) * (1 / 2 : ℝ) ^ a := by
          rw [pow_succ]; ring
  have hpt : ∀ a : ℕ,
      (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ y a then hCert68 (y a) else 0) ≤
        f1 a - (21 / 50 : ℝ) * f2 a + (21 / 50 : ℝ) * f2drop a + f3 a := by
    intro a
    by_cases hya : 1 ≤ y a
    · simp only [hya, ↓reduceIte]
      have hdec := hCert68_tail_decomposition hya
      have hdrop0 : f2drop a = 0 := by dsimp [f2drop]; simp only [not_lt.mpr hya, ↓reduceIte]
      rw [hdrop0, mul_zero, add_zero]
      have hmul := mul_le_mul_of_nonneg_left hdec (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1))
      dsimp [f1, f2, f3]
      linarith
    · simp only [hya, ↓reduceIte, mul_zero]
      have hdrop : f2drop a = f2 a := by dsimp [f2drop]; simp only [not_le.mp hya, ↓reduceIte]
      rw [hdrop]
      have hf1nn : 0 ≤ f1 a := by dsimp [f1]; positivity
      have hf3nn : 0 ≤ f3 a := by
        dsimp [f3]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
      linarith
  have hs_rhs : Summable (fun a => f1 a - (21 / 50 : ℝ) * f2 a + (21 / 50 : ℝ) * f2drop a + f3 a) :=
    ((hs1.sub (hs2.mul_left _)).add (hs2drop.mul_left _)).add hs3
  have hs_lhs : Summable (fun a => (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ y a then hCert68 (y a) else 0)) :=
    Summable.of_nonneg_of_le (fun a => by
      split_ifs with h
      · have ⟨hlo, _⟩ := hCert68_bounds h
        exact mul_nonneg (by positivity) (le_trans (by positivity) hlo)
      · rw [mul_zero]) hpt hs_rhs
  have hP_le : P_killed 1 1 hCert68 x ≤
      (∑' a, f1 a) - (21 / 50 : ℝ) * (∑' a, f2 a) + (21 / 50 : ℝ) * (∑' a, f2drop a) + ∑' a, f3 a := by
    unfold P_killed
    calc ∑' a, (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ y a then hCert68 (y a) else 0)
        ≤ ∑' a, (f1 a - (21 / 50 : ℝ) * f2 a + (21 / 50 : ℝ) * f2drop a + f3 a) :=
          hs_lhs.tsum_le_tsum hpt hs_rhs
      _ = _ := by
          rw [((hs1.sub (hs2.mul_left _)).add (hs2drop.mul_left _)).tsum_add hs3,
            (hs1.sub (hs2.mul_left _)).tsum_add (hs2drop.mul_left _),
            hs1.tsum_sub (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
  have hsum1 : ∑' a, f1 a ≤ rhoQSD * x ^ (7 / 16 : ℝ) + (7 / 48 : ℝ) * rhoQSD * x ^ (-(9 / 16 : ℝ)) := by
    have heq1 : ∑' a, f1 a = (3 * x + 1) ^ (7 / 16 : ℝ) * ((2 : ℝ) ^ (-(23 / 16 : ℝ)) / (1 - (2 : ℝ) ^ (-(23 / 16 : ℝ)))) := by
      rw [tsum_congr hf1_eq, tsum_mul_left, hsum1_geom]
    have hgeo : (2 : ℝ) ^ (-(23 / 16 : ℝ)) / (1 - (2 : ℝ) ^ (-(23 / 16 : ℝ))) =
        1 / ((2 : ℝ) ^ (23 / 16 : ℝ) - 1) := by
      rw [Real.rpow_neg (by norm_num)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (23 / 16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (23 / 16 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      field_simp [h2pos.ne', (show (2 : ℝ) ^ (23 / 16 : ℝ) - 1 ≠ 0 by linarith)]
    have hsplit : (3 * x + 1) ^ (7 / 16 : ℝ) =
        (3 : ℝ) ^ (7 / 16 : ℝ) * x ^ (7 / 16 : ℝ) * (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) := by
      rw [show 3 * x + 1 = 3 * x * (1 + 1 / (3 * x)) by field_simp [hx_pos.ne'],
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hx_pos.le]
    rw [heq1, hgeo, hsplit]
    have hlin := rpow_7_16_le_linear (1 / (3 * x)) (by positivity)
    have hr := mul_le_mul_of_nonneg_left hlin (by
      have := rhoQSD_pos_and_lt.1; positivity : (0 : ℝ) ≤ rhoQSD * x ^ (7 / 16 : ℝ))
    have hpow : x ^ (7 / 16 : ℝ) * (1 / (3 * x)) = (1 / 3 : ℝ) * x ^ (-(9 / 16 : ℝ)) := by
      rw [mul_one_div, mul_comm (3 : ℝ), ← div_div, ← Real.rpow_sub_one hx_pos.ne']
      norm_num; ring
    have hrew : (3 : ℝ) ^ (7 / 16 : ℝ) * x ^ (7 / 16 : ℝ) * (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) *
        (1 / ((2 : ℝ) ^ (23 / 16 : ℝ) - 1)) =
        rhoQSD * x ^ (7 / 16 : ℝ) * (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ) := by
      unfold rhoQSD; ring
    rw [hrew]
    calc rhoQSD * x ^ (7 / 16 : ℝ) * (1 + 1 / (3 * x)) ^ (7 / 16 : ℝ)
        ≤ rhoQSD * x ^ (7 / 16 : ℝ) * (1 + (7 / 16 : ℝ) * (1 / (3 * x))) := hr
      _ = rhoQSD * x ^ (7 / 16 : ℝ) + (7 / 16 : ℝ) * rhoQSD * (x ^ (7 / 16 : ℝ) * (1 / (3 * x))) := by ring
      _ = rhoQSD * x ^ (7 / 16 : ℝ) + (7 / 48 : ℝ) * rhoQSD * x ^ (-(9 / 16 : ℝ)) := by rw [hpow]; ring
  have hsum2 : rhoM1QSD * (1 - (9 / 16 : ℝ) * (1 / (3 * 341))) * x ^ (-(9 / 16 : ℝ)) ≤ ∑' a, f2 a := by
    have heq2 : ∑' a, f2 a = (3 * x + 1) ^ (-(9 / 16 : ℝ)) * ((2 : ℝ) ^ (-(7 / 16 : ℝ)) / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ)))) := by
      rw [tsum_congr hf2_eq, tsum_mul_left, hsum2_geom]
    have hgeo : (2 : ℝ) ^ (-(7 / 16 : ℝ)) / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ))) =
        1 / ((2 : ℝ) ^ (7 / 16 : ℝ) - 1) := by
      rw [Real.rpow_neg (by norm_num)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (7 / 16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (7 / 16 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      field_simp [h2pos.ne', (show (2 : ℝ) ^ (7 / 16 : ℝ) - 1 ≠ 0 by linarith)]
    have hsplit : (3 * x + 1) ^ (-(9 / 16 : ℝ)) =
        (3 : ℝ) ^ (-(9 / 16 : ℝ)) * x ^ (-(9 / 16 : ℝ)) * (1 + 1 / (3 * x)) ^ (-(9 / 16 : ℝ)) := by
      rw [show 3 * x + 1 = 3 * x * (1 + 1 / (3 * x)) by field_simp [hx_pos.ne'],
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hx_pos.le]
    rw [heq2, hgeo, hsplit]
    have hrew : (3 : ℝ) ^ (-(9 / 16 : ℝ)) * x ^ (-(9 / 16 : ℝ)) * (1 + 1 / (3 * x)) ^ (-(9 / 16 : ℝ)) *
        (1 / ((2 : ℝ) ^ (7 / 16 : ℝ) - 1)) =
        rhoM1QSD * (1 + 1 / (3 * x)) ^ (-(9 / 16 : ℝ)) * x ^ (-(9 / 16 : ℝ)) := by
      unfold rhoM1QSD; ring
    rw [hrew]
    have hlin := linear_le_rpow_neg_9_16 (1 / (3 * x)) (by positivity)
    have hmono : 1 - (9 / 16 : ℝ) * (1 / (3 * 341)) ≤ 1 - (9 / 16 : ℝ) * (1 / (3 * x)) := by
      have : 1 / (3 * x) ≤ 1 / (3 * 341) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hrm1_nn : 0 ≤ rhoM1QSD := le_trans (by norm_num) rhoM1QSD_ge
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hmono hlin) hrm1_nn)
      (Real.rpow_nonneg hx_pos.le _)
  have hsum2drop : ∑' a, f2drop a ≤ (1 / (3 * x)) * (1 / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ)))) := by
    have hpt_drop : ∀ a : ℕ, f2drop a ≤
        (1 / (3 * x)) * (if y a < 1 then (y a) ^ (7 / 16 : ℝ) else 0) := by
      intro a; dsimp [f2drop, f2]
      split_ifs with hlt
      · have hhalf : (1 / 2 : ℝ) ^ (a + 1) = y a / (3 * x + 1) := by
          dsimp [y]
          rw [div_div, eq_div_iff (by positivity), ← mul_assoc,
            ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]
        rw [hhalf]
        have hya_pos : 0 < y a := by dsimp [y]; positivity
        have hmul : y a * (y a) ^ (-(9 / 16 : ℝ)) = (y a) ^ (7 / 16 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (y a)]
          rw [← Real.rpow_add hya_pos]; norm_num
        rw [div_mul_eq_mul_div, hmul, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hya_pos.le _) (by positivity) (by linarith)
      · rw [mul_zero]
    have hdom := tsum_dyadic_below_le (c := 3 * x + 1) (U := 1) (α := 7 / 16) h3x1_pos (by norm_num) (by norm_num)
    have hdom_sum : Summable (fun a : ℕ => (1 / (3 * x)) * (if y a < 1 then (y a) ^ (7 / 16 : ℝ) else 0)) := by
      refine (Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => ?_)
        (hs2_geom.mul_left ((3 * x + 1) ^ (7 / 16 : ℝ)))).mul_left (1 / (3 * x))
      split_ifs
      · dsimp [y]
        rw [Real.div_rpow h3x1_pos.le (by positivity), div_eq_mul_inv]
        apply le_of_eq; congr 1
        rw [← Real.rpow_natCast (2 : ℝ) (a + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(7 / 16 : ℝ))) (a + 1),
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      · positivity
    calc ∑' a, f2drop a
        ≤ ∑' a, (1 / (3 * x)) * (if y a < 1 then (y a) ^ (7 / 16 : ℝ) else 0) :=
          hs2drop.tsum_le_tsum hpt_drop hdom_sum
      _ = (1 / (3 * x)) * ∑' a, (if y a < 1 then (y a) ^ (7 / 16 : ℝ) else 0) := tsum_mul_left
      _ ≤ (1 / (3 * x)) * (1 / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ)))) := by
          rw [Real.one_rpow] at hdom
          exact mul_le_mul_of_nonneg_left hdom (by positivity)
  have hsum3 : ∑' a, f3 a ≤ (77 / 100 : ℝ) / x := by
    have hswap : ∑' a, f3 a =
        ∑ i ∈ Finset.range 68,
          (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
            (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if y a < uReal68 (i + 1) then 1 else 0)) := by
      have hrew : ∀ a : ℕ, f3 a = ∑ i ∈ Finset.range 68,
          (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
            ((1 / 2 : ℝ) ^ (a + 1) * (if y a < uReal68 (i + 1) then 1 else 0)) := by
        intro a; dsimp [f3]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [tsum_congr hrew, Summable.tsum_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => tsum_mul_left
      · intro i _
        refine (Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => ?_)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ))).mul_left _
        rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ a)]
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; positivity
    rw [hswap]
    have hterm_i : ∀ i ∈ Finset.range 68,
        (((mSufScaled68 i - mSufScaled68 (i + 1) : ℕ) : ℝ) / 100000000) *
          (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if y a < uReal68 (i + 1) then 1 else 0)) ≤
        (((2 * (mSufScaled68 i - mSufScaled68 (i + 1)) * uNum68 (i + 1) + 3 * uDen68 (i + 1) - 1) /
          (3 * uDen68 (i + 1)) : ℕ) : ℝ) / (100000000 * x) := by
      intro i hi
      have hilt : i < 68 := Finset.mem_range.mp hi
      have hki := check_knots_and_deficits_nat.1 ⟨i, hilt⟩
      have hu_pos : 0 < uReal68 (i + 1) := by
        unfold uReal68; exact div_pos (by exact_mod_cast hki.2.2.1) (by exact_mod_cast hki.2.2.2.1)
      have htsum_i : (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if y a < uReal68 (i + 1) then 1 else 0)) ≤
          2 * uReal68 (i + 1) / (3 * x) := by
        have hdom := tsum_dyadic_below_le (c := 3 * x + 1) (U := uReal68 (i + 1)) (α := 1)
          h3x1_pos hu_pos (by norm_num)
        have hpt_i : ∀ a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if y a < uReal68 (i + 1) then 1 else 0) ≤
            (1 / (3 * x)) * (if y a < uReal68 (i + 1) then (y a) ^ (1 : ℝ) else 0) := by
          intro a; split_ifs with hlt
          · rw [mul_one, Real.rpow_one]
            have hhalf : (1 / 2 : ℝ) ^ (a + 1) = y a / (3 * x + 1) := by
              dsimp [y]
              rw [div_div, eq_div_iff (by positivity), ← mul_assoc,
                ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]
            rw [hhalf, one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (by dsimp [y]; positivity) (by positivity) (by linarith)
          · simp
        have hsum_L : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (if y a < uReal68 (i + 1) then 1 else 0)) :=
          Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => by
            rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ a)]
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ))
        have hsum_R : Summable (fun a : ℕ => (1 / (3 * x)) * (if y a < uReal68 (i + 1) then (y a) ^ (1 : ℝ) else 0)) :=
          (Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => by
            split_ifs
            · rw [Real.rpow_one]; dsimp [y]
              apply le_of_eq
              rw [div_eq_mul_inv, ← inv_pow, ← one_div, pow_succ]; ring
            · positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
              ((3 * x + 1) * (1 / 2 : ℝ)))).mul_left _
        calc ∑' a, (1 / 2 : ℝ) ^ (a + 1) * (if y a < uReal68 (i + 1) then 1 else 0)
            ≤ ∑' a, (1 / (3 * x)) * (if y a < uReal68 (i + 1) then (y a) ^ (1 : ℝ) else 0) :=
              hsum_L.tsum_le_tsum hpt_i hsum_R
          _ = (1 / (3 * x)) * ∑' a, (if y a < uReal68 (i + 1) then (y a) ^ (1 : ℝ) else 0) := tsum_mul_left
          _ ≤ (1 / (3 * x)) * ((uReal68 (i + 1)) ^ (1 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hdom (by positivity)
          _ = 2 * uReal68 (i + 1) / (3 * x) := by
              rw [Real.rpow_one, Real.rpow_neg_one]; ring
      refine le_trans (mul_le_mul_of_nonneg_left htsum_i (by positivity)) ?_
      set diff := mSufScaled68 i - mSufScaled68 (i + 1)
      set den := 3 * uDen68 (i + 1)
      have hden_pos : 0 < den := by
        dsimp [den]; have h1 : 0 < uDen68 (i + 1) := hki.2.2.2.1; omega
      have hnat : 2 * diff * uNum68 (i + 1) ≤ ((2 * diff * uNum68 (i + 1) + den - 1) / den) * den :=
        nat_ceil_div_mul_ge (2 * diff * uNum68 (i + 1)) den hden_pos
      have hR : (2 : ℝ) * (diff : ℝ) * (uNum68 (i + 1) : ℝ) / (den : ℝ) ≤
          (((2 * diff * uNum68 (i + 1) + den - 1) / den : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hden_pos)]; exact_mod_cast hnat
      have heqL : ((diff : ℝ) / 100000000) * (2 * uReal68 (i + 1) / (3 * x)) =
          ((2 : ℝ) * (diff : ℝ) * (uNum68 (i + 1) : ℝ) / (den : ℝ)) / (100000000 * x) := by
        unfold uReal68; dsimp [den]; push_cast
        have hd : (uDen68 (i + 1) : ℝ) ≠ 0 := by exact_mod_cast hki.2.2.2.1.ne'
        field_simp [hd, hx_pos.ne']
      rw [heqL]
      exact div_le_div_of_nonneg_right hR (by positivity)
    refine le_trans (Finset.sum_le_sum hterm_i) ?_
    rw [← Finset.sum_div]
    have hcex_eq : ∑ i ∈ Finset.range 68,
        (((2 * (mSufScaled68 i - mSufScaled68 (i + 1)) * uNum68 (i + 1) + 3 * uDen68 (i + 1) - 1) /
          (3 * uDen68 (i + 1)) : ℕ) : ℝ) = (cExScaled68 : ℝ) := by
      unfold cExScaled68
      rw [foldl_add_eq_sum_range]
      push_cast; rfl
    rw [hcex_eq]
    have hcex_le : (cExScaled68 : ℝ) ≤ 77000000 := by exact_mod_cast check_knots_and_deficits_nat.2.2
    calc (cExScaled68 : ℝ) / (100000000 * x)
        ≤ 77000000 / (100000000 * x) := div_le_div_of_nonneg_right hcex_le (by positivity)
      _ = (77 / 100 : ℝ) / x := by ring
  have h1x : 1 / x ≤ (78 / 1000 : ℝ) * x ^ (-(9 / 16 : ℝ)) := by
    have h1 : 1 / x = x ^ (-(7 / 16 : ℝ)) * x ^ (-(9 / 16 : ℝ)) := by
      rw [← Real.rpow_add hx_pos, show -(7 / 16 : ℝ) + -(9 / 16 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, one_div]
    rw [h1]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx_pos.le _)
    have hmono : x ^ (-(7 / 16 : ℝ)) ≤ (341 : ℝ) ^ (-(7 / 16 : ℝ)) := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
    exact le_trans hmono pow341_neg7_16_le
  have hcdrop_le : (21 / 50 : ℝ) * (1 / 3) * (1 / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ)))) ≤ 5353 / 10000 := by
    have ⟨h2lo, h2hi⟩ := pow2_7_16_bounds
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (7 / 16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hrew : 1 / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ))) = (2 : ℝ) ^ (7 / 16 : ℝ) / ((2 : ℝ) ^ (7 / 16 : ℝ) - 1) := by
      rw [Real.rpow_neg (by norm_num)]
      field_simp [h2pos.ne', (show (2 : ℝ) ^ (7 / 16 : ℝ) - 1 ≠ 0 by linarith)]
    rw [hrew]
    have hfrac : (2 : ℝ) ^ (7 / 16 : ℝ) / ((2 : ℝ) ^ (7 / 16 : ℝ) - 1) ≤ (13543 / 10000) / (3542 / 10000) := by
      exact div_le_div₀ (by norm_num) h2hi (by norm_num) (by linarith)
    nlinarith
  have hdrop_final : (21 / 50 : ℝ) * (∑' a, f2drop a) ≤ (5353 / 10000 : ℝ) * (78 / 1000 : ℝ) * x ^ (-(9 / 16 : ℝ)) := by
    calc (21 / 50 : ℝ) * (∑' a, f2drop a)
        ≤ (21 / 50 : ℝ) * ((1 / (3 * x)) * (1 / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ))))) :=
          mul_le_mul_of_nonneg_left hsum2drop (by norm_num)
      _ = ((21 / 50 : ℝ) * (1 / 3) * (1 / (1 - (2 : ℝ) ^ (-(7 / 16 : ℝ))))) * (1 / x) := by ring
      _ ≤ (5353 / 10000 : ℝ) * ((78 / 1000 : ℝ) * x ^ (-(9 / 16 : ℝ))) :=
          mul_le_mul hcdrop_le h1x (by positivity) (by norm_num)
      _ = _ := by ring
  have hsum3_final : ∑' a, f3 a ≤ (77 / 100 : ℝ) * (78 / 1000 : ℝ) * x ^ (-(9 / 16 : ℝ)) := by
    calc ∑' a, f3 a ≤ (77 / 100 : ℝ) / x := hsum3
      _ = (77 / 100 : ℝ) * (1 / x) := by ring
      _ ≤ (77 / 100 : ℝ) * ((78 / 1000 : ℝ) * x ^ (-(9 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1x (by norm_num)
      _ = _ := by ring
  have hrhs_eq : rhoQSD * hCert68 x =
      rhoQSD * x ^ (7 / 16 : ℝ) - rhoQSD * (21 / 50 : ℝ) * x ^ (-(9 / 16 : ℝ)) := by
    unfold hCert68
    rw [psi68_eq_tail hx]
    have hpow : x ^ (7 / 16 : ℝ) * ((21 / 50 : ℝ) / x) = (21 / 50 : ℝ) * x ^ (-(9 / 16 : ℝ)) := by
      rw [mul_div_assoc', mul_comm (x ^ _), mul_div_assoc, ← Real.rpow_sub_one hx_pos.ne']; norm_num
    rw [mul_sub, mul_one, hpow]; ring
  rw [hrhs_eq]
  have hcoeff_neg :
      (7 / 48 : ℝ) * rhoQSD + rhoQSD * (21 / 50 : ℝ) -
        (21 / 50 : ℝ) * (rhoM1QSD * (1 - (9 / 16 : ℝ) * (1 / (3 * 341)))) +
        (5353 / 10000 : ℝ) * (78 / 1000 : ℝ) + (77 / 100 : ℝ) * (78 / 1000 : ℝ) ≤ 0 := by
    have ⟨_, hrho_lt⟩ := rhoQSD_pos_and_lt
    have hrm1 := rhoM1QSD_ge
    nlinarith
  have hxpow_nn : 0 ≤ x ^ (-(9 / 16 : ℝ)) := Real.rpow_nonneg hx_pos.le _
  have hfinal_mul :
      ((7 / 48 : ℝ) * rhoQSD + rhoQSD * (21 / 50 : ℝ) -
        (21 / 50 : ℝ) * (rhoM1QSD * (1 - (9 / 16 : ℝ) * (1 / (3 * 341)))) +
        (5353 / 10000 : ℝ) * (78 / 1000 : ℝ) + (77 / 100 : ℝ) * (78 / 1000 : ℝ)) *
        x ^ (-(9 / 16 : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_neg hxpow_nn
  linarith

/-! ### Public Pillar 3 Crown-Jewel Theorems -/

/-- **Pillar 3, Theorem A (Zero-Gap 68-Bin Log-Free Rational Superharmonic Certificate on `Ω_1`).**
Using the exact small-denominator 68-bin rational table (`A = 21/50`, `max_den ≤ 19999`, zero logs):
1. `0 < rhoQSD ∧ rhoQSD < 946505 / 1000000` (`ρ(7/16) < 0.946505`) and `7 / 16 < betaStar`;
2. `(4 / 5) * x^(7/16) ≤ hCert68 x ≤ x^(7/16)` for ALL `x ≥ 1`;
3. `(P_killed 1 1 hCert68) x ≤ rhoQSD * hCert68 x` for ALL `x ≥ 1`. -/
theorem theorem_qsd68_superharmonic_all_x :
    (0 < rhoQSD ∧ rhoQSD < 946505 / 1000000) ∧
    (7 / 16 : ℝ) < betaStar ∧
    (∀ x : ℝ, 1 ≤ x → (4 / 5 : ℝ) * x ^ (7 / 16 : ℝ) ≤ hCert68 x ∧ hCert68 x ≤ x ^ (7 / 16 : ℝ)) ∧
    (∀ x : ℝ, 1 ≤ x → P_killed 1 1 hCert68 x ≤ rhoQSD * hCert68 x) := by
  refine ⟨rhoQSD_pos_and_lt, betaQSD_lt_betaStar, fun x hx => hCert68_bounds hx, fun x hx => ?_⟩
  by_cases h341 : 341 ≤ x
  · exact P_killed_hCert68_le_tail h341
  · exact P_killed_hCert68_le_interior hx (not_le.mp h341)

private lemma P_killed_mono_on {f g : ℝ → ℝ} {x : ℝ}
    (hf_nn : ∀ y, 1 ≤ y → 0 ≤ f y)
    (hfg : ∀ y, 1 ≤ y → f y ≤ g y)
    (hg_sum : Summable (fun a : ℕ =>
      (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1) then g ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) else 0))) :
    P_killed 1 1 f x ≤ P_killed 1 1 g x := by
  unfold P_killed
  have hpt : ∀ a : ℕ,
      (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1) then f ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) else 0) ≤
      (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1) then g ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) else 0) := by
    intro a; apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs with h
    · exact hfg _ h
    · exact le_rfl
  have hf_sum : Summable (fun a : ℕ =>
      (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1) then f ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) else 0)) :=
    Summable.of_nonneg_of_le (fun a => by
      apply mul_nonneg (by positivity); split_ifs with h; exact hf_nn _ h; exact le_rfl) hpt hg_sum
  exact hf_sum.tsum_le_tsum hpt hg_sum

private lemma P_killed_hCert68_summable (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun a : ℕ =>
      (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1) then hCert68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) else 0)) := by
  have hx_pos : 0 < x := by linarith
  have h3x1_pos : 0 < 3 * x + 1 := by linarith
  have h2_23_lt1 : (2 : ℝ) ^ (-(23 / 16 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hdom : Summable (fun a : ℕ => (3 * x + 1) ^ (7 / 16 : ℝ) * ((2 : ℝ) ^ (-(23 / 16 : ℝ))) ^ (a + 1)) := by
    have hs := (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) h2_23_lt1).mul_left
      ((3 * x + 1) ^ (7 / 16 : ℝ) * (2 : ℝ) ^ (-(23 / 16 : ℝ)))
    refine hs.congr fun a => by rw [pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hdom
  · apply mul_nonneg (by positivity)
    split_ifs with h
    · exact le_trans (by positivity) (hCert68_bounds h).1
    · exact le_rfl
  · split_ifs with h
    · have hle := (hCert68_bounds h).2
      refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) (le_of_eq ?_)
      rw [Real.div_rpow h3x1_pos.le (by positivity),
        show (1 / 2 : ℝ) ^ (a + 1) * ((3 * x + 1) ^ (7 / 16 : ℝ) / ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ)) =
          (3 * x + 1) ^ (7 / 16 : ℝ) * ((1 / 2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ (a + 1)) ^ (7 / 16 : ℝ)) by ring,
        half_pow_div_rpow a (7 / 16 : ℝ)]
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(23 / 16 : ℝ))) (a + 1), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    · rw [mul_zero]; positivity

private lemma P_killed_const_mul {c : ℝ} {f : ℝ → ℝ} {x : ℝ} :
    P_killed 1 1 (fun y => c * f y) x = c * P_killed 1 1 f x := by
  unfold P_killed
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  split_ifs <;> ring

private lemma P_killed_iter_le_hCert68 (n : ℕ) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_nn : ∀ y, 1 ≤ y → 0 ≤ f y) (hf_le : ∀ y, 1 ≤ y → f y ≤ C * hCert68 y) :
    (∀ x, 1 ≤ x → 0 ≤ ((P_killed 1 1)^[n] f) x) ∧
    (∀ x, 1 ≤ x → ((P_killed 1 1)^[n] f) x ≤ C * rhoQSD ^ n * hCert68 x) := by
  induction n with
  | zero =>
    simpa using ⟨hf_nn, hf_le⟩
  | succ k ih =>
    have ⟨hnn_k, hle_k⟩ := ih
    have hrho_nn : 0 ≤ rhoQSD := rhoQSD_pos_and_lt.1.le
    constructor
    · intro x hx
      rw [Function.iterate_succ_apply']
      unfold P_killed
      refine tsum_nonneg fun a => mul_nonneg (by positivity) ?_
      split_ifs with h
      · exact hnn_k _ h
      · exact le_rfl
    · intro x hx
      rw [Function.iterate_succ_apply']
      have hsum_g : Summable (fun a : ℕ =>
          (1 / 2 : ℝ) ^ (a + 1) * (if (1 : ℝ) ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1)
            then (C * rhoQSD ^ k) * hCert68 ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) else 0)) := by
        convert (P_killed_hCert68_summable x hx).mul_left (C * rhoQSD ^ k) using 1
        ext a; split_ifs <;> ring
      have hmono := P_killed_mono_on hnn_k hle_k hsum_g
      rw [P_killed_const_mul] at hmono
      have hsup := theorem_qsd68_superharmonic_all_x.2.2.2 x hx
      calc P_killed 1 1 ((P_killed 1 1)^[k] f) x
          ≤ (C * rhoQSD ^ k) * P_killed 1 1 hCert68 x := hmono
        _ ≤ (C * rhoQSD ^ k) * (rhoQSD * hCert68 x) :=
            mul_le_mul_of_nonneg_left hsup (by positivity)
        _ = C * rhoQSD ^ (k + 1) * hCert68 x := by rw [pow_succ]; ring

/-- **Pillar 3, Theorem B (Zero-Gap Log-Free Survival Bound & Zero Discrete QSD Above `0.946505` on `Ω_1`).**
1. Exact `n`-step survival bound at `β = 7/16`: for ALL `n : ℕ` and ALL `x ≥ 1`,
   `((P_killed 1 1)^[n] (fun _ => 1)) x ≤ (5 / 4) * x^(7/16) * rhoQSD^n`;
2. Cramér-exponent survival bound: for ALL `n : ℕ` and ALL `x ≥ 1`,
   `((P_killed 1 1)^[n] (fun _ => 1)) x ≤ (5 / 4) * x^betaStar * (946505 / 1000000)^n`;
3. Zero discrete QSD eigenfunction above `rhoQSD` (hence above `0.946505`): any nonnegative
   eigenfunction `f` with `0 ≤ f x ≤ C * x^(7/16)` and `P_killed 1 1 f x = lam * f x` for
   `lam > rhoQSD` vanishes identically on `[1, ∞)`. -/
theorem theorem_qsd68_survival_bound_and_no_discrete_qsd :
    (∀ (n : ℕ) (x : ℝ), 1 ≤ x →
      ((P_killed 1 1)^[n] (fun _ => (1 : ℝ))) x ≤ (5 / 4 : ℝ) * x ^ (7 / 16 : ℝ) * rhoQSD ^ n) ∧
    (∀ (n : ℕ) (x : ℝ), 1 ≤ x →
      ((P_killed 1 1)^[n] (fun _ => (1 : ℝ))) x ≤
        (5 / 4 : ℝ) * x ^ betaStar * (946505 / 1000000 : ℝ) ^ n) ∧
    (∀ (f : ℝ → ℝ) (lam C : ℝ), rhoQSD < lam → 0 ≤ C →
      (∀ x, 1 ≤ x → 0 ≤ f x ∧ f x ≤ C * x ^ (7 / 16 : ℝ)) →
      (∀ x, 1 ≤ x → P_killed 1 1 f x = lam * f x) →
      ∀ x, 1 ≤ x → f x = 0) := by
  have h1 : ∀ (n : ℕ) (x : ℝ), 1 ≤ x →
      ((P_killed 1 1)^[n] (fun _ => (1 : ℝ))) x ≤ (5 / 4 : ℝ) * x ^ (7 / 16 : ℝ) * rhoQSD ^ n := by
    intro n x hx
    have hbase : ∀ y, 1 ≤ y → (1 : ℝ) ≤ (5 / 4 : ℝ) * hCert68 y := by
      intro y hy
      have hlo := (hCert68_bounds hy).1
      have h1y : (1 : ℝ) ≤ y ^ (7 / 16 : ℝ) := Real.one_le_rpow hy (by norm_num)
      nlinarith
    have hiter := (P_killed_iter_le_hCert68 n (C := 5 / 4) (by norm_num) (fun _ _ => by norm_num) hbase).2 x hx
    have hhi := (hCert68_bounds hx).2
    have hrho_nn : 0 ≤ rhoQSD := rhoQSD_pos_and_lt.1.le
    calc ((P_killed 1 1)^[n] (fun _ => (1 : ℝ))) x
        ≤ (5 / 4 : ℝ) * rhoQSD ^ n * hCert68 x := hiter
      _ ≤ (5 / 4 : ℝ) * rhoQSD ^ n * x ^ (7 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (5 / 4 : ℝ) * x ^ (7 / 16 : ℝ) * rhoQSD ^ n := by ring
  refine ⟨h1, ?_, ?_⟩
  · intro n x hx
    refine le_trans (h1 n x hx) ?_
    have hpowx : x ^ (7 / 16 : ℝ) ≤ x ^ betaStar :=
      Real.rpow_le_rpow_of_exponent_le hx betaQSD_lt_betaStar.le
    have hpowr : rhoQSD ^ n ≤ (946505 / 1000000 : ℝ) ^ n :=
      pow_le_pow_left₀ rhoQSD_pos_and_lt.1.le rhoQSD_pos_and_lt.2.le n
    have h1' : (5 / 4 : ℝ) * x ^ (7 / 16 : ℝ) ≤ (5 / 4 : ℝ) * x ^ betaStar := by nlinarith
    exact mul_le_mul h1' hpowr (pow_nonneg rhoQSD_pos_and_lt.1.le n) (by
      have : 0 ≤ x ^ betaStar := Real.rpow_nonneg (by linarith) _
      positivity)
  · intro f lam C hlam hC hf_bnd hf_eig x hx
    have hlam_pos : 0 < lam := lt_trans rhoQSD_pos_and_lt.1 hlam
    have hbase : ∀ y, 1 ≤ y → f y ≤ ((5 / 4 : ℝ) * C) * hCert68 y := by
      intro y hy
      have hlo := (hCert68_bounds hy).1
      have hf := (hf_bnd y hy).2
      nlinarith
    have heig_iter : ∀ n : ℕ, ∀ y, 1 ≤ y → ((P_killed 1 1)^[n] f) y = lam ^ n * f y := by
      intro n
      induction n with
      | zero => intro y _; simp
      | succ k ih =>
        intro y hy
        rw [Function.iterate_succ_apply']
        have hcongr : P_killed 1 1 ((P_killed 1 1)^[k] f) y =
            P_killed 1 1 (fun z => lam ^ k * f z) y := by
          change (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) *
              (if (1 : ℝ) ≤ (3 * y + 1) / (2 : ℝ) ^ (a + 1) then
                ((P_killed 1 1)^[k] f) ((3 * y + 1) / (2 : ℝ) ^ (a + 1)) else 0)) =
            ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) *
              (if (1 : ℝ) ≤ (3 * y + 1) / (2 : ℝ) ^ (a + 1) then
                lam ^ k * f ((3 * y + 1) / (2 : ℝ) ^ (a + 1)) else 0)
          refine tsum_congr fun a => ?_
          split_ifs with h
          · rw [ih _ h]
          · rfl
        rw [hcongr, P_killed_const_mul, hf_eig y hy, pow_succ]; ring
    have hle_all : ∀ n : ℕ, f x ≤ ((5 / 4 : ℝ) * C * hCert68 x) * (rhoQSD / lam) ^ n := by
      intro n
      have hiter := (P_killed_iter_le_hCert68 n (C := (5 / 4 : ℝ) * C) (by positivity)
        (fun y hy => (hf_bnd y hy).1) hbase).2 x hx
      rw [heig_iter n x hx] at hiter
      rw [div_pow]
      have hlamp : 0 < lam ^ n := pow_pos hlam_pos n
      have hmul : f x * lam ^ n ≤ ((5 / 4 : ℝ) * C * hCert68 x) * rhoQSD ^ n := by linarith
      calc f x = (f x * lam ^ n) / lam ^ n := by field_simp [hlamp.ne']
        _ ≤ (((5 / 4 : ℝ) * C * hCert68 x) * rhoQSD ^ n) / lam ^ n :=
            div_le_div_of_nonneg_right hmul hlamp.le
        _ = ((5 / 4 : ℝ) * C * hCert68 x) * (rhoQSD ^ n / lam ^ n) := by ring
    have hq_nn : 0 ≤ rhoQSD / lam := div_nonneg rhoQSD_pos_and_lt.1.le hlam_pos.le
    have hq_lt1 : rhoQSD / lam < 1 := (div_lt_one hlam_pos).mpr hlam
    have hlim : Filter.Tendsto (fun n : ℕ => ((5 / 4 : ℝ) * C * hCert68 x) * (rhoQSD / lam) ^ n)
        Filter.atTop (nhds (((5 / 4 : ℝ) * C * hCert68 x) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul _
    rw [mul_zero] at hlim
    have hfx_le0 : f x ≤ 0 := ge_of_tendsto' hlim hle_all
    exact le_antisymm hfx_le0 (hf_bnd x hx).1

end Pillar3QSD68ZeroGap

end Collatz.Wave269

/-! ============================================================================================
## EOF AXIOM VERIFICATION (ALL 11 TOP-LEVEL PUBLIC THEOREMS)
============================================================================================ -/

#print axioms Collatz.Wave269.theorem_bezout_smoothing_explicit_l1
#print axioms Collatz.Wave269.theorem_zero_collision_odd_haar_amgm_product
#print axioms Collatz.Wave269.theorem_negbin_linear_chernoff_tail
#print axioms Collatz.Wave269.theorem_unconditional_short_interval_E1L_mixing
#print axioms Collatz.Wave269.no_r1_sturmian_cycle_noncoprime
#print axioms Collatz.Wave269.r1_bezout_valuation_bound
#print axioms Collatz.Wave269.no_nontrivial_r1_sturmian_collatz_cycle
#print axioms Collatz.Wave269.delta_affine_sturmian_gcd_dvd
#print axioms Collatz.Wave269.no_nontrivial_delta2_or_delta3_affine_sturmian_collatz_cycle
#print axioms Collatz.Wave269.theorem_qsd68_superharmonic_all_x
#print axioms Collatz.Wave269.theorem_qsd68_survival_bound_and_no_discrete_qsd
