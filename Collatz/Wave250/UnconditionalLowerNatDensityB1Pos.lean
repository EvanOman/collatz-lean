import Collatz.Wave242.LowerNatDensityB1Pos
import Collatz.Wave243.ElementaryL2MomentBound
import Collatz.Wave243.SpitzerNonDippingFloor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Unconditional 3-Adic Fourier Decay & Discharge of `TaoProp114` / `TaoProp114All`

Self-contained elementary formalization of:
1. Quasi-polynomial 3-adic Fourier decay for the 3-adic Syracuse measure `h_m`:
   `∃ C c > 0, ∀ m ≥ 2, ∀ ξ : ZMod (3^m), ¬ 3 ∣ ξ.val → ‖syrHat3 m ξ‖ ≤ C * exp(-c * (log m)^2)`.
2. Per-sum Plancherel bridge discharging `Syracuse3Adic.TaoProp114All` and
   `Syracuse3Adic.TaoProp114` unconditionally.
3. Unconditional discharge of the natural-density, `L^q`-regularity, and disjoint-basin
   reciprocal-sum theorems without external hypotheses.

All results are kernel-verified using standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Collatz.Wave250.UnconditionalLowerNatDensityB1Pos

open scoped BigOperators
open Classical
open Syracuse3Adic

/-! ## Section 1: Exact 3-Adic Fourier Transform `syrHat3` & 2-Step Feynman–Kac Inequality -/

/-- Additive complex character `e(x) = exp(2πi x)`. -/
noncomputable def eReal (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Level-`m` 3-adic additive character on `ZMod (3^m)`. -/
noncomputable def e3 (m : ℕ) (x : ZMod (3 ^ m)) : ℂ :=
  eReal ((x.val : ℝ) / (3 : ℝ) ^ m)

/-- Level-`m` 3-adic Fourier transform of `h_m` at frequency `ξ : ZMod (3^m)`. -/
noncomputable def syrHat3 (m : ℕ) (ξ : ZMod (3 ^ m)) : ℂ :=
  (((3 : ℝ) ^ m)⁻¹ : ℂ) *
    ∑ a : ZMod (3 ^ m),
      (h_m m a : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * a.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ m : ℂ))

theorem eReal_zero : eReal 0 = 1 := by
  simp [eReal]

theorem eReal_add (x y : ℝ) : eReal (x + y) = eReal x * eReal y := by
  unfold eReal
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem eReal_neg (x : ℝ) : eReal (-x) = (eReal x)⁻¹ := by
  unfold eReal
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

theorem eReal_int (k : ℤ) : eReal (k : ℝ) = 1 := by
  unfold eReal
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem eReal_add_int (x : ℝ) (k : ℤ) : eReal (x + k) = eReal x := by
  rw [eReal_add, eReal_int, mul_one]

theorem norm_eReal (x : ℝ) : ‖eReal x‖ = 1 := by
  unfold eReal
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_e3 (m : ℕ) (x : ZMod (3 ^ m)) : ‖e3 m x‖ = 1 :=
  norm_eReal _

theorem star_eReal (x : ℝ) : starRingEnd ℂ (eReal x) = eReal (-x) := by
  unfold eReal
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem e3_natCast (m n : ℕ) : e3 m (n : ZMod (3 ^ m)) = eReal ((n : ℝ) / (3 : ℝ) ^ m) := by
  unfold e3
  rw [ZMod.val_natCast]
  set q : ℕ := n / 3 ^ m
  set r : ℕ := n % 3 ^ m
  have hnat : n = r + 3 ^ m * q := (Nat.mod_add_div n (3 ^ m)).symm
  have hreal : (n : ℝ) = (r : ℝ) + (3 : ℝ) ^ m * (q : ℝ) := by exact_mod_cast hnat
  have hdiv : (n : ℝ) / (3 : ℝ) ^ m = (r : ℝ) / (3 : ℝ) ^ m + ((q : ℤ) : ℝ) := by
    have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
    rw [hreal, Int.cast_natCast]; field_simp
  rw [hdiv, eReal_add_int]

theorem e3_add (m : ℕ) (x y : ZMod (3 ^ m)) : e3 m (x + y) = e3 m x * e3 m y := by
  have hx : ((x.val + y.val : ℕ) : ZMod (3 ^ m)) = x + y := by push_cast; simp
  rw [← hx, e3_natCast]
  unfold e3
  rw [← eReal_add]
  congr 1
  push_cast; ring

theorem e3_mul_eq (m : ℕ) (ξ a : ZMod (3 ^ m)) :
    Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * a.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ m : ℂ)) =
      e3 m (ξ * a) := by
  have h1 : ((ξ.val * a.val : ℕ) : ZMod (3 ^ m)) = ξ * a := by push_cast; simp
  rw [← h1, e3_natCast]
  unfold eReal
  congr 1
  push_cast; ring

theorem e3_zero (m : ℕ) : e3 m 0 = 1 := by
  unfold e3; simp [eReal_zero]

theorem e3_three_mul (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    e3 (m + 1) (3 * x) = e3 m (ZMod.cast x) := by
  set v : ℕ := x.val
  have h1 : ((3 * v : ℕ) : ZMod (3 ^ (m + 1))) = 3 * x := by
    dsimp only [v]; push_cast; simp
  have h2 : (v : ZMod (3 ^ m)) = ZMod.cast x := by
    dsimp only [v]
    rw [← proj3_eq_cast (Nat.le_succ m)]
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [← h1, e3_natCast, ← h2, e3_natCast]
  congr 1
  rw [pow_succ']
  push_cast
  have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

theorem eReal_one_add_norm (x : ℝ) :
    ‖(1 : ℂ) + eReal x‖ = 2 * |Real.cos (Real.pi * x)| := by
  have h : (1 : ℂ) + eReal x =
      Complex.exp ((Real.pi * x : ℝ) * Complex.I) * ((2 * Real.cos (Real.pi * x) : ℝ) : ℂ) := by
    unfold eReal
    push_cast
    rw [Complex.cos, neg_mul]
    have hmul : Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I) *
        (2 * ((Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I) +
          Complex.exp (-((Real.pi : ℂ) * (x : ℂ) * Complex.I))) / 2)) =
        Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I + (Real.pi : ℂ) * (x : ℂ) * Complex.I) +
        Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I + (-((Real.pi : ℂ) * (x : ℂ) * Complex.I))) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [hmul, add_neg_cancel, Complex.exp_zero, add_comm]
    congr 2; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- `syrHat3 m ξ` equals the expectation `∑' u, 2^{-S(u)} e3 m (ξ * wordY m u)`. -/
theorem syrHat3_eq_tsum (m : ℕ) (ξ : ZMod (3 ^ m)) :
    syrHat3 m ξ = ∑' u : Fin m → ℕ, (wordWeight u : ℂ) * e3 m (ξ * wordY m u) := by
  unfold syrHat3
  have hrew : ∑ a : ZMod (3 ^ m),
      (h_m m a : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * a.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ m : ℂ)) =
      ∑ a : ZMod (3 ^ m), (h_m m a : ℂ) * e3 m (ξ * a) :=
    Finset.sum_congr rfl (fun a _ => by rw [e3_mul_eq])
  rw [hrew]
  have hsumm_a : ∀ a : ZMod (3 ^ m),
      Summable (fun u : Fin m → ℕ =>
        ((if wordY m u = a then wordWeight u else 0 : ℝ) : ℂ) * e3 m (ξ * a)) := by
    intro a
    exact (Complex.ofRealCLM.summable (summable_wordWeight_ite m (fun u => wordY m u = a))).mul_right _
  have hsum_eq : ∀ a : ZMod (3 ^ m),
      (h_m m a : ℂ) * e3 m (ξ * a) =
        ((3 : ℝ) ^ m : ℂ) *
          ∑' u : Fin m → ℕ, ((if wordY m u = a then wordWeight u else 0 : ℝ) : ℂ) * e3 m (ξ * a) := by
    intro a
    unfold h_m
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_assoc]
    congr 1
    rw [tsum_mul_right, ← Complex.ofReal_tsum]
  simp_rw [hsum_eq]
  rw [← Finset.mul_sum, ← mul_assoc]
  have h3c : (((3 : ℝ) ^ m)⁻¹ : ℂ) * ((3 : ℝ) ^ m : ℂ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (show (3 : ℝ) ^ m ≠ 0 by positivity))
  rw [h3c, one_mul, ← Summable.tsum_finsetSum (fun a _ => hsumm_a a)]
  refine tsum_congr (fun u => ?_)
  rw [Finset.sum_eq_single (wordY m u)]
  · simp
  · intro a _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem summable_wordWeight_complex (d : ℕ) (f : (Fin d → ℕ) → ℂ)
    (hf : ∀ u, ‖f u‖ ≤ 1) :
    Summable (fun u : Fin d → ℕ => (wordWeight u : ℂ) * f u) := by
  refine Summable.of_norm_bounded (summable_wordWeight d) (fun u => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wordWeight_nonneg u)]
  exact mul_le_of_le_one_right (wordWeight_nonneg u) (hf u)

theorem norm_syrHat3_le_one (m : ℕ) (ξ : ZMod (3 ^ m)) :
    ‖syrHat3 m ξ‖ ≤ 1 := by
  rw [syrHat3_eq_tsum]
  have hnorm : ∀ u : Fin m → ℕ, ‖(wordWeight u : ℂ) * e3 m (ξ * wordY m u)‖ = wordWeight u := by
    intro u
    rw [norm_mul, norm_e3, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (wordWeight_nonneg u)]
  calc ‖∑' u : Fin m → ℕ, (wordWeight u : ℂ) * e3 m (ξ * wordY m u)‖
      ≤ ∑' u : Fin m → ℕ, ‖(wordWeight u : ℂ) * e3 m (ξ * wordY m u)‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact summable_wordWeight m)
    _ = ∑' u : Fin m → ℕ, wordWeight u := tsum_congr hnorm
    _ = 1 := tsum_wordWeight m

/-- Shifted frequency at lower level `k ≤ m`: `proj3 h ξ * 2^{-e}` in `ZMod (3^k)`. -/
def shiftFreq {m : ℕ} (k : ℕ) (h : k ≤ m) (ξ : ZMod (3 ^ m)) (e : ℕ) : ZMod (3 ^ k) :=
  proj3 h ξ * (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) ^ e

theorem proj3_syrInvTwo {k m : ℕ} (h : k ≤ m) :
    proj3 h (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) =
      (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) := by
  have h1 : (2 : ZMod (3 ^ k)) * proj3 h (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) = 1 := by
    have := congrArg (proj3 h) (two_mul_syrInvTwo_zmod m)
    simpa [map_mul, map_ofNat, map_one] using this
  have h2 := congrArg (fun z => (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * z) h1
  have hc : (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k)) = 1 := by
    rw [mul_comm, two_mul_syrInvTwo_zmod]
  calc proj3 h (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m))
      = 1 * proj3 h (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) := (one_mul _).symm
    _ = ((Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * 2) *
          proj3 h (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) := by rw [hc]
    _ = (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) *
          (2 * proj3 h (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m))) := by ring
    _ = (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * 1 := h2
    _ = (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) := mul_one _

theorem proj3_comp {k₁ k₂ m : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ m) (x : ZMod (3 ^ m)) :
    proj3 h₁ (proj3 h₂ x) = proj3 (h₁.trans h₂) x := by
  rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]

theorem shiftFreq_zero {m : ℕ} (ξ : ZMod (3 ^ m)) :
    shiftFreq m le_rfl ξ 0 = ξ := by
  unfold shiftFreq
  rw [pow_zero, mul_one, proj3_eq_cast, ZMod.cast_id]

theorem shiftFreq_comp {k₁ k₂ m : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ m)
    (ξ : ZMod (3 ^ m)) (e₂ e₁ : ℕ) :
    shiftFreq k₁ h₁ (shiftFreq k₂ h₂ ξ e₂) e₁ = shiftFreq k₁ (h₁.trans h₂) ξ (e₂ + e₁) := by
  unfold shiftFreq
  rw [map_mul, map_pow, proj3_comp, proj3_syrInvTwo, pow_add, mul_assoc]

theorem shiftFreq_not_dvd_three {k m : ℕ} (hk : 1 ≤ k) (h : k ≤ m)
    {ξ : ZMod (3 ^ m)} (hξ : ¬ 3 ∣ ξ.val) (e : ℕ) :
    ¬ 3 ∣ (shiftFreq k h ξ e).val := by
  intro hdvd
  have hdvd3k : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  let f : ZMod (3 ^ k) →+* ZMod 3 := ZMod.castHom hdvd3k (ZMod 3)
  have hf0 : f (shiftFreq k h ξ e) = 0 := by
    rw [← ZMod.natCast_zmod_val (shiftFreq k h ξ e), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hmul : (2 : ZMod (3 ^ k)) ^ e * shiftFreq k h ξ e = proj3 h ξ := by
    unfold shiftFreq
    calc (2 : ZMod (3 ^ k)) ^ e * (proj3 h ξ * (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) ^ e)
        = ((2 : ZMod (3 ^ k)) ^ e * (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) ^ e) * proj3 h ξ := by ring
      _ = 1 * proj3 h ξ := by rw [pow_two_mul_pow_syrInvTwo_zmod]
      _ = proj3 h ξ := one_mul _
  have hproj0 : f (proj3 h ξ) = 0 := by
    rw [← hmul, map_mul, hf0, mul_zero]
  have hxi0 : (ξ.val : ZMod 3) = 0 := by
    have : f (proj3 h ξ) = (ξ.val : ZMod 3) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      simp only [map_natCast]
    rwa [this] at hproj0
  exact hξ ((ZMod.natCast_eq_zero_iff ξ.val 3).mp hxi0)

/-- Exact 1-step self-similar functional equation for `syrHat3`. -/
theorem syrHat3_succ (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    syrHat3 (m + 1) ξ =
      ∑' a : ℕ, (geomWeight a : ℂ) *
        e3 (m + 1) (shiftFreq (m + 1) le_rfl ξ (a + 1)) *
        syrHat3 m (shiftFreq m (Nat.le_succ m) ξ (a + 1)) := by
  rw [syrHat3_eq_tsum]
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
  rw [← e.tsum_eq]
  have hterm : ∀ p : ℕ × (Fin m → ℕ),
      (wordWeight (e p) : ℂ) * e3 (m + 1) (ξ * wordY (m + 1) (e p)) =
        ((geomWeight p.1 : ℂ) * e3 (m + 1) (shiftFreq (m + 1) le_rfl ξ (p.1 + 1))) *
        ((wordWeight p.2 : ℂ) * e3 m (shiftFreq m (Nat.le_succ m) ξ (p.1 + 1) * wordY m p.2)) := by
    rintro ⟨a, u⟩
    change (wordWeight (Fin.cons a u) : ℂ) * e3 (m + 1) (ξ * wordY (m + 1) (Fin.cons a u)) = _
    rw [wordWeight_cons, Complex.ofReal_mul]
    have hY : wordY (m + 1) (Fin.cons a u) =
        (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) +
        3 * ((Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
          ((wordY m u).val : ZMod (3 ^ (m + 1)))) := by
      have hc : (2 : ZMod (3 ^ (m + 1))) ^ wordSum u *
          (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u = 1 :=
        pow_two_mul_pow_syrInvTwo_zmod (m + 1) (wordSum u)
      have h3eq : (3 : ZMod (3 ^ (m + 1))) *
          ((wordC u : ZMod (3 ^ (m + 1))) *
            (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u) =
          (3 : ZMod (3 ^ (m + 1))) * ((wordY m u).val : ZMod (3 ^ (m + 1))) := by
        have hproj : proj3 (Nat.le_succ m)
            ((wordC u : ZMod (3 ^ (m + 1))) *
              (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u) = wordY m u := by
          rw [map_mul, map_pow, map_natCast, proj3_syrInvTwo]
          rfl
        have hdiff : proj3 (Nat.le_succ m)
            ((wordC u : ZMod (3 ^ (m + 1))) *
              (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u -
              ((wordY m u).val : ZMod (3 ^ (m + 1)))) = 0 := by
          rw [map_sub, hproj, map_natCast, ZMod.natCast_zmod_val, sub_self]
        set d := (wordC u : ZMod (3 ^ (m + 1))) *
            (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u -
            ((wordY m u).val : ZMod (3 ^ (m + 1)))
        have hd0 : (d.val : ZMod (3 ^ m)) = 0 := by
          rwa [← ZMod.natCast_zmod_val d, map_natCast] at hdiff
        have hdvd : 3 ^ m ∣ d.val := (ZMod.natCast_eq_zero_iff d.val (3 ^ m)).mp hd0
        have h3d : (3 : ZMod (3 ^ (m + 1))) * d = 0 := by
          rw [← ZMod.natCast_zmod_val d]
          obtain ⟨q, hq⟩ := hdvd
          rw [hq]; push_cast
          have : (3 : ZMod (3 ^ (m + 1))) * (3 ^ m * (q : ZMod (3 ^ (m + 1)))) =
              ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) * (q : ZMod (3 ^ (m + 1))) := by
            rw [pow_succ']; push_cast; ring
          rw [this, ZMod.natCast_self, zero_mul]
        exact sub_eq_zero.mp (by rw [← mul_sub]; exact h3d)
      show (wordC (Fin.cons a u) : ZMod (3 ^ (m + 1))) *
          (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum (Fin.cons a u) = _
      rw [wordC_cons, wordSum_cons]
      push_cast
      rw [pow_add (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) (a + 1) (wordSum u)]
      calc ((2 : ZMod (3 ^ (m + 1))) ^ wordSum u + 3 * (wordC u : ZMod (3 ^ (m + 1)))) *
            ((Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
             (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u)
          = ((2 : ZMod (3 ^ (m + 1))) ^ wordSum u *
              (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u) *
              (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) +
            (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
              (3 * ((wordC u : ZMod (3 ^ (m + 1))) *
                (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u)) := by ring
        _ = (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) +
            (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
              (3 * ((wordY m u).val : ZMod (3 ^ (m + 1)))) := by rw [hc, one_mul, h3eq]
        _ = _ := by ring
    have he : e3 (m + 1) (ξ * wordY (m + 1) (Fin.cons a u)) =
        e3 (m + 1) (shiftFreq (m + 1) le_rfl ξ (a + 1)) *
        e3 m (shiftFreq m (Nat.le_succ m) ξ (a + 1) * wordY m u) := by
      rw [hY, mul_add, e3_add]
      congr 1
      · unfold shiftFreq; rw [proj3_eq_cast, ZMod.cast_id]
      · have harg : ξ * (3 * ((Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
            ((wordY m u).val : ZMod (3 ^ (m + 1))))) =
          3 * (shiftFreq (m + 1) le_rfl ξ (a + 1) * ((wordY m u).val : ZMod (3 ^ (m + 1)))) := by
          unfold shiftFreq; rw [proj3_eq_cast, ZMod.cast_id]; ring
        rw [harg, e3_three_mul]
        congr 1
        rw [← proj3_eq_cast (Nat.le_succ m), map_mul, map_natCast, ZMod.natCast_zmod_val]
        congr 1
        unfold shiftFreq
        rw [map_mul, map_pow, proj3_comp, proj3_syrInvTwo]
    rw [he]; ring
  have hsum_prod : Summable (fun p : ℕ × (Fin m → ℕ) =>
      (wordWeight (e p) : ℂ) * e3 (m + 1) (ξ * wordY (m + 1) (e p))) :=
    (e.summable_iff (f := fun w => (wordWeight w : ℂ) * e3 (m + 1) (ξ * wordY (m + 1) w))).mpr
      (summable_wordWeight_complex (m + 1) _ (fun w => by rw [norm_e3]))
  rw [hsum_prod.tsum_prod]
  refine tsum_congr (fun a => ?_)
  simp_rw [hterm]
  rw [tsum_mul_left, syrHat3_eq_tsum]

/-- Amplitude `F m ξ = ‖syrHat3 m ξ‖`. -/
noncomputable def F (m : ℕ) (ξ : ZMod (3 ^ m)) : ℝ :=
  ‖syrHat3 m ξ‖

theorem F_nonneg (m : ℕ) (ξ : ZMod (3 ^ m)) : 0 ≤ F m ξ := norm_nonneg _

theorem F_le_one (m : ℕ) (ξ : ZMod (3 ^ m)) : F m ξ ≤ 1 := norm_syrHat3_le_one m ξ

/-- Exact 1-step triangle inequality for `F`. -/
theorem F_one_step_le (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    F (m + 1) ξ ≤
      ∑' a : ℕ, geomWeight a * F m (shiftFreq m (Nat.le_succ m) ξ (a + 1)) := by
  unfold F
  rw [syrHat3_succ]
  have hnorm : ∀ a : ℕ,
      ‖(geomWeight a : ℂ) * e3 (m + 1) (shiftFreq (m + 1) le_rfl ξ (a + 1)) *
        syrHat3 m (shiftFreq m (Nat.le_succ m) ξ (a + 1))‖ =
      geomWeight a * F m (shiftFreq m (Nat.le_succ m) ξ (a + 1)) := by
    intro a
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (geomWeight_nonneg a), norm_e3, mul_one]; rfl
  have hsumm : Summable (fun a : ℕ => geomWeight a * F m (shiftFreq m (Nat.le_succ m) ξ (a + 1))) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (geomWeight_nonneg a) (F_nonneg _ _))
      (fun a => mul_le_of_le_one_right (geomWeight_nonneg a) (F_le_one _ _))
      summable_geomWeight
  calc ‖∑' a : ℕ, (geomWeight a : ℂ) *
          e3 (m + 1) (shiftFreq (m + 1) le_rfl ξ (a + 1)) *
          syrHat3 m (shiftFreq m (Nat.le_succ m) ξ (a + 1))‖
      ≤ ∑' a : ℕ, ‖(geomWeight a : ℂ) *
          e3 (m + 1) (shiftFreq (m + 1) le_rfl ξ (a + 1)) *
          syrHat3 m (shiftFreq m (Nat.le_succ m) ξ (a + 1))‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hsumm)
    _ = _ := tsum_congr hnorm

private theorem one_not_dvd_three_zmod {m : ℕ} (hm : 1 ≤ m) :
    ¬ 3 ∣ (1 : ZMod (3 ^ m)).val := by
  have h1lt : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hval : (1 : ZMod (3 ^ m)).val = 1 := by
    have := ZMod.val_natCast (n := 3 ^ m) 1
    simpa [Nat.mod_eq_of_lt h1lt] using this
  rw [hval]; decide

private theorem primFilter_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ 3 ∣ ξ.val)).Nonempty :=
  ⟨(1 : ZMod (3 ^ m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_not_dvd_three_zmod hm⟩⟩

/-- Primitive supremum `M₃ m = sup_{3 ∤ ξ} ‖syrHat3 m ξ‖` (and `1` for `m = 0`). -/
noncomputable def M₃ (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ 3 ∣ ξ.val)).sup'
      (primFilter_nonempty hm) (fun ξ => F m ξ)
  else 1

theorem F_le_M₃ {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (3 ^ m)} (hξ : ¬ 3 ∣ ξ.val) :
    F m ξ ≤ M₃ m := by
  unfold M₃
  rw [dite_eq_left hm]
  exact Finset.le_sup' (f := fun ξ => F m ξ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩)

theorem M₃_nonneg (m : ℕ) : 0 ≤ M₃ m := by
  by_cases hm : 1 ≤ m
  · exact (F_nonneg m 1).trans (F_le_M₃ hm (one_not_dvd_three_zmod hm))
  · unfold M₃; rw [dite_eq_right hm]; norm_num

theorem M₃_le_one (m : ℕ) : M₃ m ≤ 1 := by
  unfold M₃
  split_ifs with hm
  · exact Finset.sup'_le _ _ (fun ξ _ => F_le_one m ξ)
  · exact le_rfl

theorem M₃_le_of_forall {m : ℕ} (hm : 1 ≤ m) {B : ℝ}
    (hB : ∀ ξ : ZMod (3 ^ m), ¬ 3 ∣ ξ.val → F m ξ ≤ B) : M₃ m ≤ B := by
  unfold M₃
  rw [dite_eq_left hm]
  exact Finset.sup'_le _ _ (fun ξ hξ => hB ξ (Finset.mem_filter.mp hξ).2)

theorem M₃_succ_le (m : ℕ) : M₃ (m + 1) ≤ M₃ m := by
  by_cases hm : 1 ≤ m
  · refine M₃_le_of_forall (by omega) (fun ξ hξ => ?_)
    have hstep := F_one_step_le m ξ
    have hbound : ∑' a : ℕ, geomWeight a * F m (shiftFreq m (Nat.le_succ m) ξ (a + 1)) ≤
        ∑' a : ℕ, geomWeight a * M₃ m := by
      refine Summable.tsum_le_tsum (fun a => ?_)
        (Summable.of_nonneg_of_le
          (fun a => mul_nonneg (geomWeight_nonneg a) (F_nonneg _ _))
          (fun a => mul_le_of_le_one_right (geomWeight_nonneg a) (F_le_one _ _))
          summable_geomWeight)
        (summable_geomWeight.mul_right _)
      exact mul_le_mul_of_nonneg_left
        (F_le_M₃ hm (shiftFreq_not_dvd_three hm (Nat.le_succ m) hξ (a + 1)))
        (geomWeight_nonneg a)
    have hM : ∑' a : ℕ, geomWeight a * M₃ m = M₃ m := by
      rw [tsum_mul_right, tsum_geomWeight, one_mul]
    linarith
  · have hm0 : m = 0 := by omega
    subst hm0
    have hM0 : M₃ 0 = 1 := by unfold M₃; simp
    rw [hM0]; exact M₃_le_one 1

theorem M₃_antitone {k m : ℕ} (h : k ≤ m) : M₃ m ≤ M₃ k := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (M₃_succ_le m).trans ih

/-- Explicit Feynman–Kac 2-step cancellation constant `δ₃ = (1 - cos(π/12)) / 4 > 0`. -/
noncomputable def δ₃ : ℝ := (1 - Real.cos (Real.pi / 12)) / 4

theorem cos_pi_div_twelve_pos : 0 < Real.cos (Real.pi / 12) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

theorem cos_pi_div_twelve_lt_one : Real.cos (Real.pi / 12) < 1 := by
  have h1 : Real.cos (Real.pi / 12) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
  simpa using h1

theorem δ₃_pos : 0 < δ₃ := by
  unfold δ₃; linarith [cos_pi_div_twelve_lt_one]

theorem four_mul_δ₃_lt_one : 4 * δ₃ < 1 := by
  unfold δ₃; linarith [cos_pi_div_twelve_pos]

theorem one_sub_four_δ₃_eq : 1 - 4 * δ₃ = Real.cos (Real.pi / 12) := by
  unfold δ₃; ring

theorem δ₃_lt_quarter : δ₃ < 1 / 4 := by
  linarith [four_mul_δ₃_lt_one]

/-- Auxiliary frequency `yFreq m ξ = 2^{-2} ξ` in `ZMod (3^m)`. -/
def yFreq (m : ℕ) (ξ : ZMod (3 ^ m)) : ZMod (3 ^ m) :=
  shiftFreq m le_rfl ξ 2

/-- Separation predicate `‖yFreq m ξ / 3^m‖_{ℝ/ℤ} ≥ 1/12`. -/
def isFar (m : ℕ) (ξ : ZMod (3 ^ m)) : Prop :=
  3 ^ m ≤ 12 * (yFreq m ξ).val ∧ 12 * (yFreq m ξ).val ≤ 11 * 3 ^ m

/-- 2-step Feynman–Kac multiplicative weight. -/
noncomputable def twoStepWeight (m : ℕ) (ξ : ZMod (3 ^ m)) (a b : ℕ) : ℝ :=
  if isFar m ξ ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then 1 - 4 * δ₃ else 1

theorem twoStepWeight_nonneg (m : ℕ) (ξ : ZMod (3 ^ m)) (a b : ℕ) :
    0 ≤ twoStepWeight m ξ a b := by
  unfold twoStepWeight
  split_ifs
  · linarith [four_mul_δ₃_lt_one]
  · norm_num

theorem twoStepWeight_le_one (m : ℕ) (ξ : ZMod (3 ^ m)) (a b : ℕ) :
    twoStepWeight m ξ a b ≤ 1 := by
  unfold twoStepWeight
  split_ifs
  · linarith [δ₃_pos]
  · exact le_rfl

/-- **Lemma 1.1 (Exact 2-Step Feynman–Kac Inequality):**
Grouping the equal-sum pairs `(0, 1)` and `(1, 0)` (valuations `(1, 2)` and `(2, 1)`)
yields an exact `(1 - 4 δ₃)` contraction whenever `isFar (m + 2) ξ`. -/
theorem lemma_feynman_kac_two_step (m : ℕ) (ξ : ZMod (3 ^ (m + 2))) :
    F (m + 2) ξ ≤
      ∑' p : ℕ × ℕ, geomWeight p.1 * geomWeight p.2 *
        twoStepWeight (m + 2) ξ p.1 p.2 *
        F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) := by
  have hsumm_prod : ∀ g : ℕ × ℕ → ℝ, (∀ p, 0 ≤ g p) → (∀ p, g p ≤ 1) →
      Summable (fun p : ℕ × ℕ => geomWeight p.1 * geomWeight p.2 * g p) := by
    intro g hg0 hg1
    exact Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (geomWeight_nonneg p.1) (geomWeight_nonneg p.2)) (hg0 p))
      (fun p => mul_le_of_le_one_right (mul_nonneg (geomWeight_nonneg p.1) (geomWeight_nonneg p.2)) (hg1 p))
      (Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg)
  have hsumm_rhs : Summable (fun p : ℕ × ℕ => geomWeight p.1 * geomWeight p.2 *
      twoStepWeight (m + 2) ξ p.1 p.2 *
      F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))) := by
    have := hsumm_prod (fun p => twoStepWeight (m + 2) ξ p.1 p.2 *
      F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)))
      (fun p => mul_nonneg (twoStepWeight_nonneg _ _ _ _) (F_nonneg _ _))
      (fun p => (mul_le_of_le_one_left (F_nonneg _ _) (twoStepWeight_le_one _ _ _ _)).trans (F_le_one _ _))
    simpa [mul_assoc] using this
  have h2step : syrHat3 (m + 2) ξ =
      ∑' p : ℕ × ℕ,
        (geomWeight p.1 : ℂ) * (geomWeight p.2 : ℂ) *
        (e3 (m + 2) (shiftFreq (m + 2) le_rfl ξ (p.1 + 1)) *
         e3 (m + 1) (shiftFreq (m + 1) (Nat.le_succ _) ξ (p.1 + p.2 + 2))) *
        syrHat3 m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) := by
    rw [syrHat3_succ (m + 1) ξ]
    have hinner : ∀ a : ℕ,
        (geomWeight a : ℂ) * e3 (m + 2) (shiftFreq (m + 2) le_rfl ξ (a + 1)) *
          syrHat3 (m + 1) (shiftFreq (m + 1) (Nat.le_succ _) ξ (a + 1)) =
        ∑' b : ℕ, (geomWeight a : ℂ) * (geomWeight b : ℂ) *
          (e3 (m + 2) (shiftFreq (m + 2) le_rfl ξ (a + 1)) *
           e3 (m + 1) (shiftFreq (m + 1) (Nat.le_succ _) ξ (a + b + 2))) *
          syrHat3 m (shiftFreq m (by omega : m ≤ m + 2) ξ (a + b + 2)) := by
      intro a
      rw [syrHat3_succ m (shiftFreq (m + 1) (Nat.le_succ _) ξ (a + 1)), ← tsum_mul_left]
      refine tsum_congr (fun b => ?_)
      rw [shiftFreq_comp, shiftFreq_comp]
      have hab : a + 1 + (b + 1) = a + b + 2 := by omega
      rw [hab]; ring
    simp_rw [hinner]
    symm
    refine Summable.tsum_prod ?_
    refine Summable.of_norm_bounded
      (Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg)
      (fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (geomWeight_nonneg p.1),
      abs_of_nonneg (geomWeight_nonneg p.2), norm_e3, norm_e3, mul_one, mul_one]
    exact mul_le_of_le_one_right (mul_nonneg (geomWeight_nonneg p.1) (geomWeight_nonneg p.2))
      (norm_syrHat3_le_one _ _)
  let term : ℕ × ℕ → ℂ := fun p =>
    (geomWeight p.1 : ℂ) * (geomWeight p.2 : ℂ) *
    (e3 (m + 2) (shiftFreq (m + 2) le_rfl ξ (p.1 + 1)) *
     e3 (m + 1) (shiftFreq (m + 1) (Nat.le_succ _) ξ (p.1 + p.2 + 2))) *
    syrHat3 m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))
  have hterm_norm : ∀ p : ℕ × ℕ, ‖term p‖ =
      geomWeight p.1 * geomWeight p.2 *
      F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) := by
    intro p
    dsimp only [term, F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (geomWeight_nonneg p.1),
      abs_of_nonneg (geomWeight_nonneg p.2), norm_e3, norm_e3, mul_one, mul_one]
  have hsumm_term_norm : Summable (fun p : ℕ × ℕ => ‖term p‖) := by
    simp_rw [hterm_norm]
    exact hsumm_prod _ (fun _ => F_nonneg _ _) (fun _ => F_le_one _ _)
  by_cases hfar : isFar (m + 2) ξ
  · let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
    have hsplit : ∑' p : ℕ × ℕ, term p =
        (term (0, 1) + term (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then term p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2 : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else term p) :=
        Summable.of_norm_bounded hsumm_term_norm (fun p => by
          by_cases hp : p ∈ pair
          · rw [ite_eq_left hp, norm_zero]; exact norm_nonneg _
          · rw [ite_eq_right hp])
      have hadd : (fun p : ℕ × ℕ => term p) =
          fun p => (if p ∈ pair then term p else 0) + (if p ∈ pair then 0 else term p) := by
        ext p; split_ifs <;> simp
      rw [hadd, hs1.tsum_add hs2]
      congr 1
      rw [tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp [pair, hne]
    have hphase : e3 (m + 2) (shiftFreq (m + 2) le_rfl ξ 1) =
        e3 (m + 2) (shiftFreq (m + 2) le_rfl ξ 2) * e3 (m + 2) (yFreq (m + 2) ξ) := by
      rw [← e3_add]
      congr 1
      unfold yFreq shiftFreq
      rw [proj3_eq_cast, ZMod.cast_id]
      have h2 : (2 : ZMod (3 ^ (m + 2))) *
          (Collatz.Theory.syrInvTwo (m + 2) : ZMod (3 ^ (m + 2))) = 1 :=
        two_mul_syrInvTwo_zmod (m + 2)
      calc ξ * (Collatz.Theory.syrInvTwo (m + 2) : ZMod (3 ^ (m + 2))) ^ 1
          = ξ * ((2 * (Collatz.Theory.syrInvTwo (m + 2) : ZMod (3 ^ (m + 2)))) *
              (Collatz.Theory.syrInvTwo (m + 2) : ZMod (3 ^ (m + 2)))) := by rw [h2, one_mul, pow_one]
        _ = ξ * (Collatz.Theory.syrInvTwo (m + 2) : ZMod (3 ^ (m + 2))) ^ 2 +
            ξ * (Collatz.Theory.syrInvTwo (m + 2) : ZMod (3 ^ (m + 2))) ^ 2 := by ring
    have hpair_eq : term (0, 1) + term (1, 0) =
        ((1 / 8 : ℝ) : ℂ) * ((1 : ℂ) + e3 (m + 2) (yFreq (m + 2) ξ)) *
        (e3 (m + 2) (shiftFreq (m + 2) le_rfl ξ 2) *
         e3 (m + 1) (shiftFreq (m + 1) (Nat.le_succ _) ξ 3)) *
        syrHat3 m (shiftFreq m (by omega : m ≤ m + 2) ξ 3) := by
      dsimp only [term]
      have hg01 : geomWeight 0 * geomWeight 1 = (1 / 8 : ℝ) := by unfold geomWeight; norm_num
      have hg10 : geomWeight 1 * geomWeight 0 = (1 / 8 : ℝ) := by unfold geomWeight; norm_num
      have h1 : ((geomWeight 0 : ℂ) * (geomWeight 1 : ℂ)) = ((1 / 8 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hg01]
      have h2 : ((geomWeight 1 : ℂ) * (geomWeight 0 : ℂ)) = ((1 / 8 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hg10]
      rw [h1, h2, hphase]
      ring
    have hcos_le : |Real.cos (Real.pi * ((yFreq (m + 2) ξ).val : ℝ) / (3 : ℝ) ^ (m + 2))| ≤
        Real.cos (Real.pi / 12) := by
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (m + 2) := by positivity
      have hlo : Real.pi / 12 ≤ Real.pi * ((yFreq (m + 2) ξ).val : ℝ) / (3 : ℝ) ^ (m + 2) := by
        have h1 : ((3 ^ (m + 2) : ℕ) : ℝ) ≤ ((12 * (yFreq (m + 2) ξ).val : ℕ) : ℝ) := by
          exact_mod_cast hfar.1
        push_cast at h1
        rw [div_le_div_iff₀ (by norm_num) h3pos]
        nlinarith [Real.pi_pos]
      have hhi : Real.pi * ((yFreq (m + 2) ξ).val : ℝ) / (3 : ℝ) ^ (m + 2) ≤ 11 * Real.pi / 12 := by
        have h2 : ((12 * (yFreq (m + 2) ξ).val : ℕ) : ℝ) ≤ ((11 * 3 ^ (m + 2) : ℕ) : ℝ) := by
          exact_mod_cast hfar.2
        push_cast at h2
        rw [div_le_div_iff₀ h3pos (by norm_num)]
        nlinarith [Real.pi_pos]
      set θ := Real.pi * ((yFreq (m + 2) ξ).val : ℝ) / (3 : ℝ) ^ (m + 2)
      rw [abs_le]
      constructor
      · have h1 : Real.cos (11 * Real.pi / 12) ≤ Real.cos θ :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hhi
        have h2 : Real.cos (11 * Real.pi / 12) = -Real.cos (Real.pi / 12) := by
          rw [show (11 * Real.pi / 12 : ℝ) = Real.pi - Real.pi / 12 by ring, Real.cos_pi_sub]
        linarith
      · exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlo
    have hpair_norm : ‖term (0, 1) + term (1, 0)‖ ≤
        geomWeight 0 * geomWeight 1 * twoStepWeight (m + 2) ξ 0 1 *
          F m (shiftFreq m (by omega : m ≤ m + 2) ξ 3) +
        geomWeight 1 * geomWeight 0 * twoStepWeight (m + 2) ξ 1 0 *
          F m (shiftFreq m (by omega : m ≤ m + 2) ξ 3) := by
      rw [hpair_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), norm_e3, norm_e3, mul_one, mul_one]
      have he1 : ‖(1 : ℂ) + e3 (m + 2) (yFreq (m + 2) ξ)‖ =
          2 * |Real.cos (Real.pi * ((yFreq (m + 2) ξ).val : ℝ) / (3 : ℝ) ^ (m + 2))| := by
        unfold e3
        rw [eReal_one_add_norm, mul_div_assoc]
      rw [he1]
      have hw01 : twoStepWeight (m + 2) ξ 0 1 = 1 - 4 * δ₃ := by
        unfold twoStepWeight; exact ite_eq_left ⟨hfar, Or.inl ⟨rfl, rfl⟩⟩
      have hw10 : twoStepWeight (m + 2) ξ 1 0 = 1 - 4 * δ₃ := by
        unfold twoStepWeight; exact ite_eq_left ⟨hfar, Or.inr ⟨rfl, rfl⟩⟩
      rw [hw01, hw10, one_sub_four_δ₃_eq]
      have hg01 : geomWeight 0 * geomWeight 1 = 1 / 8 := by unfold geomWeight; norm_num
      have hg10 : geomWeight 1 * geomWeight 0 = 1 / 8 := by unfold geomWeight; norm_num
      rw [hg01, hg10]
      change (1 / 8 : ℝ) * (2 * |Real.cos (Real.pi * ((yFreq (m + 2) ξ).val : ℝ) / (3 : ℝ) ^ (m + 2))|) *
          F m (shiftFreq m (by omega : m ≤ m + 2) ξ 3) ≤ _
      nlinarith [F_nonneg m (shiftFreq m (by omega : m ≤ m + 2) ξ 3)]
    let rhs : ℕ × ℕ → ℝ := fun p => geomWeight p.1 * geomWeight p.2 *
      twoStepWeight (m + 2) ξ p.1 p.2 *
      F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))
    have hrhs_split : ∑' p : ℕ × ℕ, rhs p =
        (rhs (0, 1) + rhs (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then rhs p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2 : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else rhs p) :=
        Summable.of_nonneg_of_le (fun p => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _))
          (fun p => by
            split_ifs
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _)
            · exact le_rfl)
          hsumm_rhs
      have hadd : rhs = fun p => (if p ∈ pair then rhs p else 0) + (if p ∈ pair then 0 else rhs p) := by
        ext p; split_ifs <;> simp
      conv_lhs => rw [hadd]
      rw [hs1.tsum_add hs2]
      congr 1
      rw [tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp [pair, hne]
    have hrest_le : ‖∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p‖ ≤
        ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hnorm_eq : ∀ p : ℕ × ℕ,
          ‖if p ∈ pair then (0 : ℂ) else term p‖ = if p ∈ pair then 0 else rhs p := by
        intro p
        by_cases hp : p ∈ pair
        · simp [hp]
        · rw [ite_eq_right hp, ite_eq_right hp, hterm_norm]
          dsimp only [rhs]
          have hnot : ¬ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)) := by
            intro h; apply hp
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
          have hw1 : twoStepWeight (m + 2) ξ p.1 p.2 = 1 := by
            unfold twoStepWeight; exact ite_eq_right (fun h => hnot h.2)
          rw [hw1, mul_one]
      have hsumm_rest : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else rhs p) :=
        Summable.of_nonneg_of_le (fun p => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _))
          (fun p => by
            split_ifs
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _)
            · exact le_rfl)
          hsumm_rhs
      calc ‖∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p‖
          ≤ ∑' p : ℕ × ℕ, ‖if p ∈ pair then (0 : ℂ) else term p‖ :=
            norm_tsum_le_tsum_norm (by simp_rw [hnorm_eq]; exact hsumm_rest)
        _ = ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := tsum_congr hnorm_eq
    change ‖syrHat3 (m + 2) ξ‖ ≤ ∑' p : ℕ × ℕ, rhs p
    rw [h2step]
    change ‖∑' p : ℕ × ℕ, term p‖ ≤ _
    rw [hsplit, hrhs_split]
    exact (norm_add_le _ _).trans (add_le_add hpair_norm hrest_le)
  · have hw1 : ∀ p : ℕ × ℕ, twoStepWeight (m + 2) ξ p.1 p.2 = 1 := by
      intro p; unfold twoStepWeight; exact ite_eq_right (fun h => hfar h.1)
    change ‖syrHat3 (m + 2) ξ‖ ≤ _
    rw [h2step]
    change ‖∑' p : ℕ × ℕ, term p‖ ≤ _
    calc ‖∑' p : ℕ × ℕ, term p‖
        ≤ ∑' p : ℕ × ℕ, ‖term p‖ := norm_tsum_le_tsum_norm hsumm_term_norm
      _ = _ := tsum_congr (fun p => by rw [hterm_norm, hw1, mul_one])

/-- Convenience corollary of `lemma_feynman_kac_two_step`: if `isFar (m + 2) ξ` and `F m ≤ B`
on all primitive frequencies, then `F (m + 2) ξ ≤ (1 - δ₃) * B`. -/
theorem F_two_step_far_le {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (3 ^ (m + 2))} (hξ : ¬ 3 ∣ ξ.val)
    (hfar : isFar (m + 2) ξ) {B : ℝ}
    (hB : ∀ η : ZMod (3 ^ m), ¬ 3 ∣ η.val → F m η ≤ B) :
    F (m + 2) ξ ≤ (1 - δ₃) * B := by
  have h2 := lemma_feynman_kac_two_step m ξ
  have hle : ∑' p : ℕ × ℕ, geomWeight p.1 * geomWeight p.2 *
      twoStepWeight (m + 2) ξ p.1 p.2 *
      F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) ≤
      ∑' p : ℕ × ℕ, geomWeight p.1 * geomWeight p.2 * twoStepWeight (m + 2) ξ p.1 p.2 * B := by
    refine Summable.tsum_le_tsum (fun p => ?_) ?_ ?_
    · refine mul_le_mul_of_nonneg_left
        (hB _ (shiftFreq_not_dvd_three hm (by omega) hξ _))
        (mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _))
    · refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _))
        (fun p => by
          have h1 : twoStepWeight (m + 2) ξ p.1 p.2 * F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) ≤ 1 :=
            (mul_le_of_le_one_left (F_nonneg _ _) (twoStepWeight_le_one _ _ _ _)).trans (F_le_one _ _)
          calc _ = geomWeight p.1 * geomWeight p.2 *
                (twoStepWeight (m + 2) ξ p.1 p.2 * F m (shiftFreq m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))) := by ring
            _ ≤ geomWeight p.1 * geomWeight p.2 := mul_le_of_le_one_right (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) h1)
        (Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg)
    · refine Summable.mul_right B ?_
      exact Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _))
        (fun p => mul_le_of_le_one_right (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_le_one _ _ _ _))
        (Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg)
  have hsum_w : ∑' p : ℕ × ℕ, geomWeight p.1 * geomWeight p.2 * twoStepWeight (m + 2) ξ p.1 p.2 = 1 - δ₃ := by
    let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
    have hrew : (fun p : ℕ × ℕ => geomWeight p.1 * geomWeight p.2 * twoStepWeight (m + 2) ξ p.1 p.2) =
        fun p => geomWeight p.1 * geomWeight p.2 -
          (if p ∈ pair then geomWeight p.1 * geomWeight p.2 * (4 * δ₃) else 0) := by
      ext p
      by_cases hp : p ∈ pair
      · have hor : (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp
        rw [ite_eq_left hp]; unfold twoStepWeight; rw [ite_eq_left ⟨hfar, hor⟩]; ring
      · have hnot : ¬ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)) := by
          intro h; apply hp
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
        rw [ite_eq_right hp]; unfold twoStepWeight; rw [ite_eq_right (fun h => hnot h.2)]; ring
    rw [hrew]
    have hs1 : Summable (fun p : ℕ × ℕ => geomWeight p.1 * geomWeight p.2) :=
      Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg
    have hs2 : Summable (fun p : ℕ × ℕ => if p ∈ pair then geomWeight p.1 * geomWeight p.2 * (4 * δ₃) else 0) :=
      summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
    rw [hs1.tsum_sub hs2, ← summable_geomWeight.tsum_mul_tsum summable_geomWeight hs1, tsum_geomWeight, mul_one,
      tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
    have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
    simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    unfold geomWeight; norm_num; ring
  calc F (m + 2) ξ ≤ _ := h2
    _ ≤ ∑' p : ℕ × ℕ, geomWeight p.1 * geomWeight p.2 * twoStepWeight (m + 2) ξ p.1 p.2 * B := hle
    _ = (∑' p : ℕ × ℕ, geomWeight p.1 * geomWeight p.2 * twoStepWeight (m + 2) ξ p.1 p.2) * B := tsum_mul_right
    _ = (1 - δ₃) * B := by rw [hsum_w]

/-! ## Section 2: Exact Coin-Flip Coupling (`Lemma 1.2`) & Subcase 1 Contraction -/

/-- Stopped crossing-step average at depth `m' - j` with floor `m_bot` and accumulated shift `d`. -/
noncomputable def F_stop (m' m_bot j d : ℕ) (ξ : ZMod (3 ^ m')) : ℝ :=
  if h : m_bot + 1 ≤ m' - j then
    ∑' a : ℕ, geomWeight a * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + a + 1))
  else
    M₃ m_bot

theorem F_stop_nonneg (m' m_bot j d : ℕ) (ξ : ZMod (3 ^ m')) :
    0 ≤ F_stop m' m_bot j d ξ := by
  unfold F_stop
  split_ifs
  · exact tsum_nonneg (fun a => mul_nonneg (geomWeight_nonneg a) (F_nonneg _ _))
  · exact M₃_nonneg m_bot

theorem F_stop_le_M₃ {m' m_bot : ℕ} (hbot : 1 ≤ m_bot) (j d : ℕ)
    {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) :
    F_stop m' m_bot j d ξ ≤ M₃ m_bot := by
  unfold F_stop
  split_ifs with h
  · have hsumm : Summable (fun a : ℕ => geomWeight a *
        F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomWeight_nonneg a) (F_nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomWeight_nonneg a) (F_le_one _ _))
        summable_geomWeight
    calc ∑' a : ℕ, geomWeight a * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + a + 1))
        ≤ ∑' a : ℕ, geomWeight a * M₃ m_bot :=
          Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left
            ((F_le_M₃ (by omega) (shiftFreq_not_dvd_three (by omega) (by omega) hξ _)).trans
              (M₃_antitone (by omega))) (geomWeight_nonneg a))
            hsumm (summable_geomWeight.mul_right _)
      _ = M₃ m_bot := by rw [tsum_mul_right, tsum_geomWeight, one_mul]
  · exact le_rfl

private theorem F_shiftFreq_congr {m k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ ≤ m) (h₂ : k₂ ≤ m) (ξ : ZMod (3 ^ m)) (e₁ e₂ : ℕ) (he : e₁ = e₂) :
    F k₁ (shiftFreq k₁ h₁ ξ e₁) = F k₂ (shiftFreq k₂ h₂ ξ e₂) := by
  subst hk; subst he; rfl

theorem F_le_F_stop_zero {m' m_bot : ℕ} (h : m_bot + 1 ≤ m') (ξ : ZMod (3 ^ m')) :
    F m' ξ ≤ F_stop m' m_bot 0 0 ξ := by
  unfold F_stop
  have h0 : m_bot + 1 ≤ m' - 0 := by omega
  rw [dite_eq_left h0]
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
  subst hm₁
  simpa [Nat.add_sub_cancel] using F_one_step_le m₁ ξ

theorem F_stop_coin_step {m' m_bot : ℕ} (hbot : 1 ≤ m_bot) (j d : ℕ)
    {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) :
    F_stop m' m_bot j d ξ ≤
      (1 / 2 : ℝ) * F_stop m' m_bot (j + 1) (d + 1) ξ +
      (1 / 2 : ℝ) * F_stop m' m_bot j (d + 1) ξ := by
  by_cases h1 : m_bot + 1 ≤ m' - j
  · have hsumm : Summable (fun a : ℕ => geomWeight a *
        F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomWeight_nonneg a) (F_nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomWeight_nonneg a) (F_le_one _ _))
        summable_geomWeight
    have hsplit : F_stop m' m_bot j d ξ =
        (1 / 2 : ℝ) * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + 1)) +
        (1 / 2 : ℝ) * F_stop m' m_bot j (d + 1) ξ := by
      unfold F_stop
      rw [dite_eq_left h1, dite_eq_left h1, hsumm.tsum_eq_zero_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold geomWeight; norm_num
      · have hstep : ∀ a : ℕ,
            geomWeight (a + 1) * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + (a + 1) + 1)) =
            (1 / 2 : ℝ) * (geomWeight a * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + 1 + a + 1))) := by
          intro a
          have hg : geomWeight (a + 1) = (1 / 2 : ℝ) * geomWeight a := by
            unfold geomWeight; rw [pow_succ']; ring
          have hda : d + (a + 1) + 1 = d + 1 + a + 1 := by omega
          rw [hg, hda, mul_assoc]
        simp_rw [hstep, tsum_mul_left]
    rw [hsplit]
    gcongr
    by_cases h2 : m_bot + 1 ≤ m' - (j + 1)
    · unfold F_stop
      rw [dite_eq_left h2]
      set n₂ : ℕ := m' - (j + 1) - 1
      have hn : m' - j - 1 = n₂ + 1 := by omega
      have hstep := F_one_step_le n₂ (shiftFreq (n₂ + 1) (by omega) ξ (d + 1))
      have hcast : F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (d + 1)) =
          F (n₂ + 1) (shiftFreq (n₂ + 1) (by omega) ξ (d + 1)) :=
        F_shiftFreq_congr hn (by omega) (by omega) ξ (d + 1) (d + 1) rfl
      rw [hcast]
      refine hstep.trans (le_of_eq ?_)
      refine tsum_congr (fun a => ?_)
      rw [shiftFreq_comp]
      exact congrArg (geomWeight a * ·) (F_shiftFreq_congr rfl (by omega) (by omega) ξ _ _ (by omega))
    · unfold F_stop
      rw [dite_eq_right h2]
      exact (F_le_M₃ (by omega) (shiftFreq_not_dvd_three (by omega) (by omega) hξ _)).trans
        (M₃_antitone (by omega))
  · have h2 : ¬ m_bot + 1 ≤ m' - (j + 1) := by omega
    unfold F_stop
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1]
    ring_nf; exact le_rfl

/-- **Lemma 1.2 (Exact Coin-Flip Coupling):**
Iterating the fair-coin splitting `K` times yields the exact Binomial(K, 1/2) law for `τ_cross - 1`,
completely independent of the post-crossing waiting time `r ~ Geom(1/2)` and future steps. -/
theorem lemma_coin_flip_crossing_binomial {m' m_bot : ℕ} (hbot : 1 ≤ m_bot)
    (hm' : m_bot + 1 ≤ m') {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) (K : ℕ) :
    F m' ξ ≤
      ∑ j ∈ Finset.range (K + 1),
        (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ := by
  have hind : ∀ k : ℕ, ∀ j d : ℕ,
      F_stop m' m_bot j d ξ ≤
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (2 : ℝ)⁻¹ ^ k * F_stop m' m_bot (j + i) (d + k) ξ := by
    intro k
    induction k with
    | zero =>
      intro j d; simp
    | succ k ih =>
      intro j d
      have hstep := F_stop_coin_step hbot j d hξ
      have hih1 := ih (j + 1) (d + 1)
      have hih2 := ih j (d + 1)
      have hsum1 : (1 / 2 : ℝ) *
          (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (2 : ℝ)⁻¹ ^ k * F_stop m' m_bot (j + 1 + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) * (2 : ℝ)⁻¹ ^ (k + 1) *
              F_stop m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h1 : j + 1 + i = j + (i + 1) := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        rw [h1, h2, pow_succ']; ring
      have hsum2 : (1 / 2 : ℝ) *
          (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (2 : ℝ)⁻¹ ^ k * F_stop m' m_bot (j + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ)) * (2 : ℝ)⁻¹ ^ (k + 1) *
              F_stop m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [↓reduceIte, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : i ≠ k + 1 := by have := Finset.mem_range.mp hi; omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        rw [ite_eq_right hne, h2, pow_succ']; ring
      calc F_stop m' m_bot j d ξ
          ≤ (1 / 2 : ℝ) * F_stop m' m_bot (j + 1) (d + 1) ξ +
            (1 / 2 : ℝ) * F_stop m' m_bot j (d + 1) ξ := hstep
        _ ≤ (1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (2 : ℝ)⁻¹ ^ k * F_stop m' m_bot (j + 1 + i) (d + 1 + k) ξ) +
            (1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (2 : ℝ)⁻¹ ^ k * F_stop m' m_bot (j + i) (d + 1 + k) ξ) := by
              gcongr
        _ = ∑ i ∈ Finset.range (k + 2),
              ((if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) +
               (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ))) *
              (2 : ℝ)⁻¹ ^ (k + 1) * F_stop m' m_bot (j + i) (d + (k + 1)) ξ := by
              rw [hsum1, hsum2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i ∈ Finset.range (k + 2),
              (Nat.choose (k + 1) i : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) *
              F_stop m' m_bot (j + i) (d + (k + 1)) ξ := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have hi_le : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
              congr 2
              cases i with
              | zero => simp
              | succ i' =>
                by_cases heq : i' + 1 = k + 1
                · have hk : i' = k := by omega
                  subst hk; simp
                · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, ite_eq_right heq, Nat.choose_succ_succ, Nat.cast_add]
  have h0 := (F_le_F_stop_zero hm' ξ).trans (hind K 0 0)
  simpa using h0

/-- Exact signed representative of `yFreq m ξ` when `¬ isFar m ξ`. -/
theorem signed_rep_of_not_isFar {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (3 ^ m)}
    (hξ : ¬ 3 ∣ ξ.val) (hnear : ¬ isFar m ξ) :
    ∃ u : ℤ, u ≠ 0 ∧ 12 * u.natAbs < 3 ^ m ∧ (u : ZMod (3 ^ m)) = yFreq m ξ := by
  have hy_not3 : ¬ 3 ∣ (yFreq m ξ).val := shiftFreq_not_dvd_three hm le_rfl hξ 2
  have hy_ne0 : (yFreq m ξ).val ≠ 0 := fun h0 => hy_not3 (h0 ▸ dvd_zero 3)
  have hlt : (yFreq m ξ).val < 3 ^ m := ZMod.val_lt _
  unfold isFar at hnear
  push Not at hnear
  by_cases h1 : 12 * (yFreq m ξ).val < 3 ^ m
  · refine ⟨((yFreq m ξ).val : ℤ), by omega, by rwa [Int.natAbs_natCast], ?_⟩
    exact_mod_cast ZMod.natCast_zmod_val (yFreq m ξ)
  · have h2 : 11 * 3 ^ m < 12 * (yFreq m ξ).val := hnear (by omega)
    set v : ℕ := 3 ^ m - (yFreq m ξ).val
    have hv_pos : 0 < v := by omega
    have hv_small : 12 * v < 3 ^ m := by omega
    refine ⟨-(v : ℤ), by omega, by simpa using hv_small, ?_⟩
    have hadd : ((v : ℤ) : ZMod (3 ^ m)) + yFreq m ξ = 0 := by
      have : ((v + (yFreq m ξ).val : ℕ) : ZMod (3 ^ m)) = 0 := by
        rw [show v + (yFreq m ξ).val = 3 ^ m by omega, ZMod.natCast_self]
      push_cast at this
      simpa [ZMod.natCast_zmod_val] using this
    rw [Int.cast_neg]
    exact eq_of_sub_eq_zero (by linear_combination -hadd)

private theorem F_two_step_far_le_sub {n : ℕ} (hn : 3 ≤ n) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hfar : isFar n ξ) {B : ℝ}
    (hB : ∀ η : ZMod (3 ^ (n - 2)), ¬ 3 ∣ η.val → F (n - 2) η ≤ B) :
    F n ξ ≤ (1 - δ₃) * B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact F_two_step_far_le (by omega) hξ hfar hB

/-- **Subcase 1 Contraction (Elementary Strong Induction on `K = v₂(u)`):**
If `¬ isFar m' ξ` with signed representative `u` having `v₂(u) = K` and `m' ≥ K + 4`,
then `F m' ξ ≤ (1 - δ₃ / 2) * B` for any uniform bound `B` on depths `n ∈ [m' - (K + 3), m')`. -/
theorem lemma_subcase1 :
    ∀ K : ℕ, ∀ m' : ℕ, K + 4 ≤ m' → ∀ ξ : ZMod (3 ^ m'), ¬ 3 ∣ ξ.val →
      ∀ u : ℤ, u ≠ 0 → 12 * u.natAbs < 3 ^ m' → (u : ZMod (3 ^ m')) = yFreq m' ξ →
      u.natAbs.factorization 2 = K →
      ∀ B : ℝ, 0 ≤ B →
        (∀ n : ℕ, m' - (K + 3) ≤ n → n < m' → ∀ η : ZMod (3 ^ n), ¬ 3 ∣ η.val → F n η ≤ B) →
      F m' ξ ≤ (1 - δ₃ / 2) * B := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro m' hm' ξ hξ u hu0 hu12 huy huK B hB0 hB
    have hpow2_dvd : 2 ^ K ∣ u.natAbs := by
      rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
    have hpow2_dvd_int : ((2 ^ K : ℕ) : ℤ) ∣ u := Int.natCast_dvd.mpr hpow2_dvd
    obtain ⟨w, hw⟩ := hpow2_dvd_int
    have hw_odd : w.natAbs % 2 = 1 := by
      have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
      have hmul : u.natAbs = 2 ^ K * w.natAbs := by
        have := congrArg Int.natAbs hw
        simpa [Int.natAbs_mul] using this
      have hnot2 : ¬ 2 ∣ w.natAbs := by
        intro h2w
        have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
          obtain ⟨q, hq⟩ := h2w
          refine ⟨q, ?_⟩
          rw [hmul, hq, pow_succ]; ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1
        omega
      omega
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
    have hstep1 : F m' ξ ≤ ∑' a : ℕ, geomWeight a * F (m' - 1) (shiftFreq (m' - 1) (by omega) ξ (a + 1)) := by
      subst hm₁
      simpa [Nat.add_sub_cancel] using F_one_step_le m₁ ξ
    let g : ℕ → ℝ := fun a =>
      if a < K then (1 - δ₃ / 2) * B
      else if a = K then (1 - δ₃) * B
      else B
    have hbranch : ∀ a : ℕ,
        F (m' - 1) (shiftFreq (m' - 1) (by omega) ξ (a + 1)) ≤ g a := by
      intro a
      set ξ₁ := shiftFreq (m' - 1) (by omega) ξ (a + 1)
      have hξ₁ : ¬ 3 ∣ ξ₁.val := shiftFreq_not_dvd_three (by omega) (by omega) hξ (a + 1)
      have hy₁ : (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreq (m' - 1) ξ₁ = (u : ZMod (3 ^ (m' - 1))) := by
        have hcast_u : (u : ZMod (3 ^ (m' - 1))) = proj3 (by omega : m' - 1 ≤ m') (yFreq m' ξ) := by
          rw [← huy, map_intCast]
        rw [hcast_u]
        unfold yFreq ξ₁
        rw [shiftFreq_comp]
        unfold shiftFreq
        have hc := pow_two_mul_pow_syrInvTwo_zmod (m' - 1) (a + 1)
        calc (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) *
              (proj3 (by omega) ξ * (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ (a + 1 + 2))
            = ((2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) *
                (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ (a + 1)) *
              (proj3 (by omega) ξ * (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ 2) := by
                rw [pow_add]; ring
          _ = proj3 (by omega) ξ * (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ 2 := by
                rw [hc, one_mul]
          _ = proj3 (by omega) (proj3 le_rfl ξ * (Collatz.Theory.syrInvTwo m' : ZMod (3 ^ m')) ^ 2) := by
                rw [map_mul, map_pow, proj3_comp, proj3_syrInvTwo]
      by_cases hlt : a < K
      · dsimp only [g]; rw [ite_eq_left hlt]
        set K' : ℕ := K - (a + 1)
        set u' : ℤ := ((2 ^ K' : ℕ) : ℤ) * w
        have hu'_eq : ((2 ^ (a + 1) : ℕ) : ℤ) * u' = u := by
          dsimp only [u']; rw [hw, ← mul_assoc]; congr 1
          norm_cast; rw [← pow_add, show a + 1 + K' = K by omega]
        have hy₁_u' : (u' : ZMod (3 ^ (m' - 1))) = yFreq (m' - 1) ξ₁ := by
          have h1 : (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * (u' : ZMod (3 ^ (m' - 1))) =
              (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreq (m' - 1) ξ₁ := by
            rw [hy₁, ← hu'_eq]; push_cast; rfl
          have h2 := congrArg (fun z => (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ (a + 1) * z) h1
          have hc : (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ (a + 1) *
              (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) = 1 := by
            rw [mul_comm, pow_two_mul_pow_syrInvTwo_zmod]
          simpa [← mul_assoc, hc] using h2
        by_cases hfar₁ : isFar (m' - 1) ξ₁
        · have hfar' : F (m' - 1) ξ₁ ≤ (1 - δ₃) * B :=
            F_two_step_far_le_sub (by omega) hξ₁ hfar₁ (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)
          have hle : (1 - δ₃) * B ≤ (1 - δ₃ / 2) * B := by nlinarith [δ₃_pos]
          exact hfar'.trans hle
        · have hu'_abs : 2 ^ (a + 1) * u'.natAbs = u.natAbs := by
            have := congrArg Int.natAbs hu'_eq
            simpa [Int.natAbs_mul] using this
          have h2ge : 2 ≤ 2 ^ (a + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2u' : 2 * u'.natAbs ≤ u.natAbs := by
            calc 2 * u'.natAbs ≤ 2 ^ (a + 1) * u'.natAbs := Nat.mul_le_mul_right _ h2ge
              _ = u.natAbs := hu'_abs
          have h3pow : 3 ^ m' = 3 * 3 ^ (m' - 1) := by
            have : m' = (m' - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hu'_lt_eighth : 8 * u'.natAbs < 3 ^ (m' - 1) := by omega
          have hu'_small : 12 * u'.natAbs < 3 ^ (m' - 1) := by
            by_contra hbig; push Not at hbig
            apply hfar₁
            unfold isFar
            set v : ℕ := u'.natAbs
            have hv_lt3 : v < 3 ^ (m' - 1) := by omega
            rcases le_or_gt 0 u' with hpos | hneg
            · have hpos_eq : u' = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              have hval : (yFreq (m' - 1) ξ₁).val = v := by
                rw [← hy₁_u', hpos_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt3]
              rw [hval]; omega
            · have hneg_eq : u' = -(v : ℤ) := by dsimp only [v]; omega
              have hval : (yFreq (m' - 1) ξ₁).val = 3 ^ (m' - 1) - v := by
                have hzeq : (yFreq (m' - 1) ξ₁) + (v : ZMod (3 ^ (m' - 1))) = 0 := by
                  rw [← hy₁_u', hneg_eq, Int.cast_neg, Int.cast_natCast, neg_add_cancel]
                have hdvd : 3 ^ (m' - 1) ∣ (yFreq (m' - 1) ξ₁).val + v := by
                  have h1 : (((yFreq (m' - 1) ξ₁).val + v : ℕ) : ZMod (3 ^ (m' - 1))) = 0 := by
                    push_cast; rwa [ZMod.natCast_zmod_val]
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h1
                have hy_lt : (yFreq (m' - 1) ξ₁).val < 3 ^ (m' - 1) := ZMod.val_lt _
                have hv_pos : 0 < v := by dsimp only [v]; omega
                obtain ⟨q, hq⟩ := hdvd
                have hq1 : q = 1 := by nlinarith
                rw [hq1, mul_one] at hq
                omega
              rw [hval]; omega
          have hu'_ne0 : u' ≠ 0 := fun h0 => hu0 (by rw [← hu'_eq, h0, mul_zero])
          have hu'_val2 : u'.natAbs.factorization 2 = K' := by
            have hmul : u'.natAbs = 2 ^ K' * w.natAbs := by
              dsimp only [u']; simp [Int.natAbs_mul]
            have hw_ne0 : w.natAbs ≠ 0 := by omega
            rw [hmul, Nat.factorization_mul (by positivity) hw_ne0, Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
            have hw0 : w.natAbs.factorization 2 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (by omega)
            omega
          exact ih K' (by omega) (m' - 1) (by omega) ξ₁ hξ₁ u' hu'_ne0 hu'_small hy₁_u' hu'_val2 B hB0
            (fun n hn1 hn2 η hη => hB n (by omega) (by omega) η hη)
      · by_cases heq : a = K
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_left heq]
          have hy₁_w : (2 : ZMod (3 ^ (m' - 1))) * yFreq (m' - 1) ξ₁ = (w : ZMod (3 ^ (m' - 1))) := by
            have h1 : (2 : ZMod (3 ^ (m' - 1))) ^ K * ((2 : ZMod (3 ^ (m' - 1))) * yFreq (m' - 1) ξ₁) =
                (2 : ZMod (3 ^ (m' - 1))) ^ K * (w : ZMod (3 ^ (m' - 1))) := by
              have hlhs : (2 : ZMod (3 ^ (m' - 1))) ^ K * ((2 : ZMod (3 ^ (m' - 1))) * yFreq (m' - 1) ξ₁) =
                  (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreq (m' - 1) ξ₁ := by
                rw [heq, pow_succ']; ring
              rw [hlhs, hy₁, hw]; push_cast; rfl
            have h2 := congrArg (fun z => (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ K * z) h1
            have hc : (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) ^ K *
                (2 : ZMod (3 ^ (m' - 1))) ^ K = 1 := by
              rw [mul_comm, pow_two_mul_pow_syrInvTwo_zmod]
            simpa [← mul_assoc, hc] using h2
          have hw_small : 4 * w.natAbs < 3 ^ (m' - 1) := by
            have hmul : u.natAbs = 2 ^ K * w.natAbs := by
              have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
            have h2ge1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
            have hwle : w.natAbs ≤ u.natAbs := by
              calc w.natAbs = 1 * w.natAbs := (one_mul _).symm
                _ ≤ 2 ^ K * w.natAbs := Nat.mul_le_mul_right _ h2ge1
                _ = u.natAbs := hmul.symm
            have h3pow : 3 ^ m' = 3 * 3 ^ (m' - 1) := by
              have : m' = (m' - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ']
            omega
          have hfar₁ : isFar (m' - 1) ξ₁ := by
            unfold isFar
            have h3odd : 3 ^ (m' - 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
            set v : ℕ := w.natAbs
            rcases le_or_gt 0 w with hpos | hneg
            · have hpos_eq : w = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              set t : ℕ := (3 ^ (m' - 1) + v) / 2
              have ht_lt : t < 3 ^ (m' - 1) := by omega
              have h2t : 2 * t = 3 ^ (m' - 1) + v := by omega
              have hval : (yFreq (m' - 1) ξ₁).val = t := by
                have heq_z : (yFreq (m' - 1) ξ₁) = (t : ZMod (3 ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (3 ^ (m' - 1))) * (t : ZMod (3 ^ (m' - 1))) = (w : ZMod (3 ^ (m' - 1))) := by
                    have : ((2 * t : ℕ) : ZMod (3 ^ (m' - 1))) = (v : ZMod (3 ^ (m' - 1))) := by
                      rw [h2t]; push_cast; rw [three_pow_eq_zero_zmod, zero_add]
                    push_cast at this
                    rwa [hpos_eq, Int.cast_natCast]
                  have h2 := congrArg (fun z => (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) * z)
                    (hy₁_w.trans h1.symm)
                  have hc : (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) * 2 = 1 := by
                    rw [mul_comm, two_mul_syrInvTwo_zmod]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]; omega
            · have hneg_eq : w = -(v : ℤ) := by dsimp only [v]; omega
              set t : ℕ := (3 ^ (m' - 1) - v) / 2
              have ht_lt : t < 3 ^ (m' - 1) := by omega
              have h2t : 2 * t + v = 3 ^ (m' - 1) := by omega
              have hval : (yFreq (m' - 1) ξ₁).val = t := by
                have heq_z : (yFreq (m' - 1) ξ₁) = (t : ZMod (3 ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (3 ^ (m' - 1))) * (t : ZMod (3 ^ (m' - 1))) = (w : ZMod (3 ^ (m' - 1))) := by
                    have : ((2 * t + v : ℕ) : ZMod (3 ^ (m' - 1))) = 0 := by
                      rw [h2t, ZMod.natCast_self]
                    push_cast at this
                    rw [hneg_eq, Int.cast_neg, Int.cast_natCast]
                    exact eq_of_sub_eq_zero (by linear_combination this)
                  have h2 := congrArg (fun z => (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) * z)
                    (hy₁_w.trans h1.symm)
                  have hc : (Collatz.Theory.syrInvTwo (m' - 1) : ZMod (3 ^ (m' - 1))) * 2 = 1 := by
                    rw [mul_comm, two_mul_syrInvTwo_zmod]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]; omega
          exact F_two_step_far_le_sub (by omega) hξ₁ hfar₁
            (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_right heq]
          exact hB (m' - 1) (by omega) (by omega) ξ₁ hξ₁
    -- Evaluate `∑' a, geomWeight a * g a = (1 - δ₃ / 2) * B`
    have hg_le : ∀ a : ℕ, 0 ≤ g a ∧ g a ≤ B := by
      intro a; dsimp only [g]
      split_ifs
      · exact ⟨by nlinarith [δ₃_lt_quarter], by nlinarith [δ₃_pos]⟩
      · exact ⟨by nlinarith [δ₃_lt_quarter], by nlinarith [δ₃_pos]⟩
      · exact ⟨hB0, le_rfl⟩
    have hsumm_lhs : Summable (fun a : ℕ => geomWeight a *
        F (m' - 1) (shiftFreq (m' - 1) (by omega) ξ (a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomWeight_nonneg a) (F_nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomWeight_nonneg a) (F_le_one _ _))
        summable_geomWeight
    have hsumm_g : Summable (fun a : ℕ => geomWeight a * g a) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomWeight_nonneg a) (hg_le a).1)
        (fun a => mul_le_mul_of_nonneg_left (hg_le a).2 (geomWeight_nonneg a))
        (summable_geomWeight.mul_right B)
    have hsum_g : ∑' a : ℕ, geomWeight a * g a = (1 - δ₃ / 2) * B := by
      have hrew : (fun a : ℕ => geomWeight a * g a) =
          fun a => geomWeight a * B -
            ((if a < K then geomWeight a * (δ₃ / 2 * B) else 0) +
             (if a = K then geomWeight a * (δ₃ * B) else 0)) := by
        ext a; dsimp only [g]
        by_cases h1 : a < K
        · have hne : a ≠ K := by omega
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right hne]; ring
        · by_cases h2 : a = K
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
      have hs1 : Summable (fun a : ℕ => if a < K then geomWeight a * (δ₃ / 2 * B) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range K)
          (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha))
      have hs2 : Summable (fun a : ℕ => if a = K then geomWeight a * (δ₃ * B) else 0) :=
        summable_of_ne_finset_zero (s := {K})
          (fun a ha => ite_eq_right (by simpa using ha))
      rw [hrew, (summable_geomWeight.mul_right B).tsum_sub (hs1.add hs2), hs1.tsum_add hs2,
        tsum_mul_right, tsum_geomWeight, one_mul,
        tsum_eq_sum (s := Finset.range K) (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha)),
        tsum_eq_sum (s := {K}) (fun a ha => ite_eq_right (by simpa using ha))]
      have hrange : ∑ a ∈ Finset.range K, (if a < K then geomWeight a * (δ₃ / 2 * B) else 0) =
          (1 - (2 : ℝ)⁻¹ ^ K) * (δ₃ / 2 * B) := by
        have hcongr : ∑ a ∈ Finset.range K, (if a < K then geomWeight a * (δ₃ / 2 * B) else 0) =
            (∑ a ∈ Finset.range K, geomWeight a) * (δ₃ / 2 * B) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a ha => by rw [ite_eq_left (Finset.mem_range.mp ha)])
        rw [hcongr]
        have hgeom : ∑ a ∈ Finset.range K, geomWeight a = 1 - (2 : ℝ)⁻¹ ^ K := by
          have hpull : ∑ a ∈ Finset.range K, geomWeight a =
              (2 : ℝ)⁻¹ * ∑ a ∈ Finset.range K, (2 : ℝ)⁻¹ ^ a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by unfold geomWeight; rw [pow_succ'])
          rw [hpull, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]; ring
        rw [hgeom]
      rw [hrange]
      simp only [Finset.sum_singleton, ↓reduceIte]
      unfold geomWeight; rw [pow_succ']; ring
    calc F m' ξ ≤ ∑' a : ℕ, geomWeight a * F (m' - 1) (shiftFreq (m' - 1) (by omega) ξ (a + 1)) := hstep1
      _ ≤ ∑' a : ℕ, geomWeight a * g a :=
          Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hbranch a) (geomWeight_nonneg a))
            hsumm_lhs hsumm_g
      _ = (1 - δ₃ / 2) * B := hsum_g

/-! ## Section 3: Exact Adelic Partial-Fraction Identity & Fresh 3-Bit Equidistribution (`Lemma 1.3`) -/

/-- Inverse of `3` modulo `2^E` via `ZMod.unitOfCoprime`. -/
def inv3 (E : ℕ) : ZMod (2 ^ E) :=
  ((ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right E))⁻¹ : (ZMod (2 ^ E))ˣ)

theorem three_mul_inv3 (E : ℕ) : (3 : ZMod (2 ^ E)) * inv3 E = 1 := by
  unfold inv3
  exact Units.mul_inv (ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right E))

theorem pow_three_mul_pow_inv3 (E k : ℕ) : (3 : ZMod (2 ^ E)) ^ k * inv3 E ^ k = 1 := by
  rw [← mul_pow, three_mul_inv3, one_pow]

/-- Exact adelic partial-fraction identity (`Lemma 1.3`, Part 1):
`q₃ / 3^N + q₂ / 2^E ≡ w / (2^E * 3^N) (mod 1)`. -/
theorem adelic_partial_fraction (N E : ℕ) (w : ℤ) :
    let q3 : ZMod (3 ^ N) := (w : ZMod (3 ^ N)) * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E
    let q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * inv3 E ^ N
    ∃ z : ℤ, (q3.val : ℝ) / (3 : ℝ) ^ N + (q2.val : ℝ) / (2 : ℝ) ^ E =
      (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) + (z : ℝ) := by
  intro q3 q2
  have hcop : Nat.Coprime (2 ^ E) (3 ^ N) :=
    ((by decide : Nat.Coprime 2 3).pow_left E).pow_right N
  have hdvd3 : ((3 ^ N : ℕ) : ℤ) ∣ ((2 ^ E : ℕ) : ℤ) * (q3.val : ℤ) + ((3 ^ N : ℕ) : ℤ) * (q2.val : ℤ) - w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [three_pow_eq_zero_zmod, zero_mul, add_zero, ZMod.natCast_zmod_val]
    dsimp only [q3]
    calc (2 : ZMod (3 ^ N)) ^ E * ((w : ZMod (3 ^ N)) * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E) -
          (w : ZMod (3 ^ N))
        = ((2 : ZMod (3 ^ N)) ^ E * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E) * (w : ZMod (3 ^ N)) -
          (w : ZMod (3 ^ N)) := by ring
      _ = 1 * (w : ZMod (3 ^ N)) - (w : ZMod (3 ^ N)) := by rw [pow_two_mul_pow_syrInvTwo_zmod]
      _ = 0 := by ring
  have hdvd2 : ((2 ^ E : ℕ) : ℤ) ∣ ((2 ^ E : ℕ) : ℤ) * (q3.val : ℤ) + ((3 ^ N : ℕ) : ℤ) * (q2.val : ℤ) - w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h2zero : (2 : ZMod (2 ^ E)) ^ E = 0 := by
      calc (2 : ZMod (2 ^ E)) ^ E = ((2 ^ E : ℕ) : ZMod (2 ^ E)) := by push_cast; rfl
        _ = 0 := ZMod.natCast_self (2 ^ E)
    rw [h2zero, zero_mul, zero_add, ZMod.natCast_zmod_val]
    dsimp only [q2]
    calc (3 : ZMod (2 ^ E)) ^ N * ((w : ZMod (2 ^ E)) * inv3 E ^ N) - (w : ZMod (2 ^ E))
        = ((3 : ZMod (2 ^ E)) ^ N * inv3 E ^ N) * (w : ZMod (2 ^ E)) - (w : ZMod (2 ^ E)) := by ring
      _ = 1 * (w : ZMod (2 ^ E)) - (w : ZMod (2 ^ E)) := by rw [pow_three_mul_pow_inv3]
      _ = 0 := by ring
  have hdvd : ((2 ^ E * 3 ^ N : ℕ) : ℤ) ∣
      ((2 ^ E : ℕ) : ℤ) * (q3.val : ℤ) + ((3 ^ N : ℕ) : ℤ) * (q2.val : ℤ) - w := by
    rw [Nat.cast_mul]
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop) hdvd2 hdvd3
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨z, ?_⟩
  have hreal : (2 : ℝ) ^ E * (q3.val : ℝ) + (3 : ℝ) ^ N * (q2.val : ℝ) - (w : ℝ) =
      ((2 : ℝ) ^ E * (3 : ℝ) ^ N) * (z : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hz
    push_cast at this
    exact this
  have h2ne : (2 : ℝ) ^ E ≠ 0 := by positivity
  have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
  field_simp
  linarith

/-- Lifting-the-exponent for `3` modulo `2^E`: for all `k ≥ 1`, `3^(2^k) = 1 + c * 2^(k + 2)` with `c` odd. -/
theorem three_pow_two_pow_lte : ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, c % 2 = 1 ∧ 3 ^ (2 ^ k) = 1 + c * 2 ^ (k + 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, by decide, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨c, hc, hpow⟩ := ih
    refine ⟨c + c ^ 2 * 2 ^ (k + 1), ?_, ?_⟩
    · have h2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
      rw [Nat.add_mod, Nat.mul_mod, h2, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, hc]
    · have hsq : 3 ^ (2 ^ (k + 1)) = (3 ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hsq, hpow]
      have hexp : (2 ^ (k + 2)) ^ 2 = 2 ^ (k + 1) * 2 ^ (k + 1 + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h2mul : 2 * 2 ^ (k + 2) = 2 ^ (k + 1 + 2) := by
        rw [← pow_succ']
      calc (1 + c * 2 ^ (k + 2)) ^ 2
          = 1 + c * (2 * 2 ^ (k + 2)) + c ^ 2 * (2 ^ (k + 2)) ^ 2 := by ring
        _ = 1 + c * 2 ^ (k + 1 + 2) + c ^ 2 * (2 ^ (k + 1) * 2 ^ (k + 1 + 2)) := by rw [h2mul, hexp]
        _ = 1 + (c + c ^ 2 * 2 ^ (k + 1)) * 2 ^ (k + 1 + 2) := by ring

theorem pow3_mod_two_pow_period {E : ℕ} (hE : 3 ≤ E) :
    (3 : ZMod (2 ^ E)) ^ (2 ^ (E - 2)) = 1 := by
  obtain ⟨c, _, hpow⟩ := three_pow_two_pow_lte (E - 2) (by omega)
  have heq : E - 2 + 2 = E := by omega
  rw [heq] at hpow
  have hcast := congrArg (fun n : ℕ => (n : ZMod (2 ^ E))) hpow
  push_cast at hcast
  have h20 : (2 : ZMod (2 ^ E)) ^ E = 0 := by
    calc (2 : ZMod (2 ^ E)) ^ E = ((2 ^ E : ℕ) : ZMod (2 ^ E)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self (2 ^ E)
  rw [h20, mul_zero, add_zero] at hcast
  exact hcast

theorem pow3_mod_two_pow_half_ne_one {E : ℕ} (hE : 3 ≤ E) :
    (3 : ZMod (2 ^ E)) ^ (2 ^ (E - 3)) ≠ 1 := by
  by_cases hE3 : E = 3
  · subst hE3; decide
  · obtain ⟨c, hc, hpow⟩ := three_pow_two_pow_lte (E - 3) (by omega)
    have heq : E - 3 + 2 = E - 1 := by omega
    rw [heq] at hpow
    intro h1
    have hmod : 3 ^ (2 ^ (E - 3)) % 2 ^ E = 1 % 2 ^ E := by
      have hcast1 : ((3 ^ (2 ^ (E - 3)) : ℕ) : ZMod (2 ^ E)) = ((1 : ℕ) : ZMod (2 ^ E)) := by
        simpa using h1
      have := congrArg ZMod.val hcast1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    rw [hpow] at hmod
    have h2lt : 1 < 2 ^ E := one_lt_pow₀ (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt h2lt] at hmod
    have hdvd : 2 ^ E ∣ c * 2 ^ (E - 1) := by
      have hmod0 : (c * 2 ^ (E - 1)) % 2 ^ E = 0 := by
        set r := (c * 2 ^ (E - 1)) % 2 ^ E
        have hr_lt : r < 2 ^ E := Nat.mod_lt _ (by positivity)
        have hadd := Nat.add_mod 1 (c * 2 ^ (E - 1)) (2 ^ E)
        rw [hmod, Nat.mod_eq_of_lt h2lt] at hadd
        change 1 = (1 + r) % 2 ^ E at hadd
        by_cases hfull : 1 + r = 2 ^ E
        · rw [hfull, Nat.mod_self] at hadd; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hadd; omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    have h2E : 2 ^ E = 2 * 2 ^ (E - 1) := by
      have : E = (E - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [h2E] at hdvd
    have h2c : 2 ∣ c := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hpos : 0 < 2 ^ (E - 1) := by positivity
      have : c * 2 ^ (E - 1) = (2 * q) * 2 ^ (E - 1) := by linarith
      exact Nat.eq_of_mul_eq_mul_right hpos this
    omega

theorem pow3_mod_two_pow_inj {E : ℕ} (hE : 3 ≤ E) :
    Set.InjOn (fun j : ℕ => (3 : ZMod (2 ^ E)) ^ j) (Finset.range (2 ^ (E - 2)) : Set ℕ) := by
  let u3 : (ZMod (2 ^ E))ˣ := ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right E)
  have hu3_val : (u3 : ZMod (2 ^ E)) = 3 := rfl
  have hord_dvd : orderOf u3 ∣ 2 ^ (E - 2) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext
    simpa [Units.val_pow_eq_pow_val, hu3_val] using pow3_mod_two_pow_period hE
  have hord_not_dvd : ¬ orderOf u3 ∣ 2 ^ (E - 3) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    intro h
    apply pow3_mod_two_pow_half_ne_one hE
    have := congrArg Units.val h
    simpa [Units.val_pow_eq_pow_val, hu3_val] using this
  obtain ⟨k, hk_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq : k = E - 2 := by
    by_contra hne
    have : k ≤ E - 3 := by omega
    exact hord_not_dvd (hord_eq ▸ Nat.pow_dvd_pow 2 this)
  have hord : orderOf u3 = 2 ^ (E - 2) := by rw [hord_eq, hk_eq]
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have hu_eq : u3 ^ j₁ = u3 ^ j₂ := by
    ext; simpa [Units.val_pow_eq_pow_val, hu3_val] using heq
  rcases le_total j₁ j₂ with h12 | h21
  · have hdiff : u3 ^ (j₂ - j₁) = 1 := by
      have : u3 ^ j₁ * u3 ^ (j₂ - j₁) = u3 ^ j₁ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le h12, mul_one]; exact hu_eq.symm
      exact mul_left_cancel this
    have hdvd := orderOf_dvd_of_pow_eq_one hdiff
    rw [hord] at hdvd
    by_contra hne
    have hpos : 0 < j₂ - j₁ := by omega
    have := Nat.le_of_dvd hpos hdvd
    omega
  · have hdiff : u3 ^ (j₁ - j₂) = 1 := by
      have : u3 ^ j₂ * u3 ^ (j₁ - j₂) = u3 ^ j₂ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le h21, mul_one]; exact hu_eq
      exact mul_left_cancel this
    have hdvd := orderOf_dvd_of_pow_eq_one hdiff
    rw [hord] at hdvd
    by_contra hne
    have hpos : 0 < j₁ - j₂ := by omega
    have := Nat.le_of_dvd hpos hdvd
    omega

/-- Exact 2-adic coset bijection: as `j` ranges over `range (2^(E-2))`, `3^j * w₀` visits every
element of `{r₁ + 8q, r₃ + 8q}` (`q < 2^(E-3)`) once each. -/
theorem pow3_mul_odd_sum {E : ℕ} (hE : 3 ≤ E) (w₀ : ZMod (2 ^ E)) (hw₀ : w₀.val % 2 = 1)
    (f : ZMod (2 ^ E) → ℝ) :
    ∑ j ∈ Finset.range (2 ^ (E - 2)), f ((3 : ZMod (2 ^ E)) ^ j * w₀) =
      ∑ q ∈ Finset.range (2 ^ (E - 3)),
        (f (((w₀.val % 8 + 8 * q : ℕ) : ZMod (2 ^ E))) +
         f ((((3 * w₀.val) % 8 + 8 * q : ℕ) : ZMod (2 ^ E)))) := by
  have h8dvd : 8 ∣ 2 ^ E := by
    have : 2 ^ 3 ∣ 2 ^ E := Nat.pow_dvd_pow 2 hE
    simpa using this
  have h8pow : 8 * 2 ^ (E - 3) = 2 ^ E := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (E - 3) = E by omega]
  have h2pow : 2 * 2 ^ (E - 3) = 2 ^ (E - 2) := by
    rw [← pow_succ', show E - 3 + 1 = E - 2 by omega]
  set r₁ : ℕ := w₀.val % 8
  set r₃ : ℕ := (3 * w₀.val) % 8
  have hr_ne : r₁ ≠ r₃ := by
    dsimp only [r₁, r₃]; omega
  let S : Finset (ZMod (2 ^ E)) :=
    Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 8 = r₁ ∨ z.val % 8 = r₃)
  -- `j ↦ 3^j * w₀` is an injection from `range (2^(E-2))` into `S`
  let g : ℕ → ZMod (2 ^ E) := fun j => (3 : ZMod (2 ^ E)) ^ j * w₀
  have huw : IsUnit w₀ := by
    rw [← ZMod.natCast_zmod_val w₀, ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hw₀)).pow_right E
  have hg_inj : Set.InjOn g (Finset.range (2 ^ (E - 2)) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only [g] at heq
    exact pow3_mod_two_pow_inj hE hj₁ hj₂ (huw.mul_right_cancel heq)
  have h3pow8 : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
    intro n
    induction n with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  have hg_maps : ∀ j ∈ Finset.range (2 ^ (E - 2)), g j ∈ S := by
    intro j _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hval8 : (g j).val % 8 = (3 ^ j * w₀.val) % 8 := by
      have h1 : g j = ((3 ^ j * w₀.val : ℕ) : ZMod (2 ^ E)) := by
        dsimp only [g]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8dvd]
    rw [hval8]
    rcases h3pow8 j with h | h
    · left; rw [Nat.mul_mod, h, one_mul, Nat.mod_mod]
    · right
      dsimp only [r₃]
      rw [Nat.mul_mod, h, show (3 : ℕ) = 3 % 8 by rfl, ← Nat.mul_mod]
  -- Partition `S` into `S₁ ∪ S₃` parameterized by `q ∈ range (2^(E-3))`
  let φ₁ : ℕ → ZMod (2 ^ E) := fun q => ((r₁ + 8 * q : ℕ) : ZMod (2 ^ E))
  let φ₃ : ℕ → ZMod (2 ^ E) := fun q => ((r₃ + 8 * q : ℕ) : ZMod (2 ^ E))
  have hφ_lt : ∀ r < 8, ∀ q < 2 ^ (E - 3), r + 8 * q < 2 ^ E := by
    intro r hr q hq; nlinarith
  have hφ₁_inj : Set.InjOn φ₁ (Finset.range (2 ^ (E - 3)) : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hq₁ hq₂
    have := congrArg ZMod.val heq
    dsimp only [φ₁] at this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₁ (by omega) q₁ hq₁),
      Nat.mod_eq_of_lt (hφ_lt r₁ (by omega) q₂ hq₂)] at this
    omega
  have hφ₃_inj : Set.InjOn φ₃ (Finset.range (2 ^ (E - 3)) : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hq₁ hq₂
    have := congrArg ZMod.val heq
    dsimp only [φ₃] at this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₃ (by omega) q₁ hq₁),
      Nat.mod_eq_of_lt (hφ_lt r₃ (by omega) q₂ hq₂)] at this
    omega
  have hdisj : Disjoint ((Finset.range (2 ^ (E - 3))).image φ₁) ((Finset.range (2 ^ (E - 3))).image φ₃) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₃
    rw [Finset.mem_image] at hz₁ hz₃
    obtain ⟨q₁, hq₁, rfl⟩ := hz₁
    obtain ⟨q₃, hq₃, hEq⟩ := hz₃
    have := congrArg ZMod.val hEq
    dsimp only [φ₁, φ₃] at this
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hφ_lt r₁ (by omega) q₁ (Finset.mem_range.mp hq₁)),
      Nat.mod_eq_of_lt (hφ_lt r₃ (by omega) q₃ (Finset.mem_range.mp hq₃))] at this
    omega
  have hS_eq_union : S = (Finset.range (2 ^ (E - 3))).image φ₁ ∪ (Finset.range (2 ^ (E - 3))).image φ₃ := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro hz
      have hq_lt : z.val / 8 < 2 ^ (E - 3) := by have := ZMod.val_lt z; omega
      rcases hz with h1 | h3
      · left; refine ⟨z.val / 8, hq_lt, ?_⟩
        dsimp only [φ₁]; rw [← h1, Nat.mod_add_div, ZMod.natCast_zmod_val]
      · right; refine ⟨z.val / 8, hq_lt, ?_⟩
        dsimp only [φ₃]; rw [← h3, Nat.mod_add_div, ZMod.natCast_zmod_val]
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · left; dsimp only [φ₁]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₁ (by omega) q hq)]; omega
      · right; dsimp only [φ₃]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₃ (by omega) q hq)]; omega
  have hS_card : S.card = 2 ^ (E - 2) := by
    rw [hS_eq_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hφ₁_inj, Finset.card_image_of_injOn hφ₃_inj, Finset.card_range]
    omega
  have himg_eq : (Finset.range (2 ^ (E - 2))).image g = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rw [Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz; exact hg_maps j hj
    · rw [Finset.card_image_of_injOn hg_inj, Finset.card_range, hS_card]
  calc ∑ j ∈ Finset.range (2 ^ (E - 2)), f (g j)
      = ∑ z ∈ (Finset.range (2 ^ (E - 2))).image g, f z :=
        (Finset.sum_image (fun a ha b hb h => hg_inj ha hb h)).symm
    _ = ∑ z ∈ S, f z := by rw [himg_eq]
    _ = ∑ z ∈ (Finset.range (2 ^ (E - 3))).image φ₁, f z +
        ∑ z ∈ (Finset.range (2 ^ (E - 3))).image φ₃, f z := by
        rw [hS_eq_union, Finset.sum_union hdisj]
    _ = ∑ q ∈ Finset.range (2 ^ (E - 3)), f (φ₁ q) +
        ∑ q ∈ Finset.range (2 ^ (E - 3)), f (φ₃ q) := by
        rw [Finset.sum_image (fun a ha b hb h => hφ₁_inj ha hb h),
            Finset.sum_image (fun a ha b hb h => hφ₃_inj ha hb h)]
    _ = ∑ q ∈ Finset.range (2 ^ (E - 3)), (f (φ₁ q) + f (φ₃ q)) :=
        (Finset.sum_add_distrib).symm

/-- Top-3-bit non-extremality predicate on `(c * (r + 8 * q)) mod 2^E`. -/
def goodTop3 (E c r q : ℕ) : Prop :=
  let d := ((c * (r + 8 * q)) % 2 ^ E) / 2 ^ (E - 3)
  1 ≤ d ∧ d ≤ 6

/-- **Exact Fresh-3-Bit Product Average (`Lemma 1.3`, Part 2):**
For any `s` blocks with strictly spaced exponents `9 ≤ E 0, E t + 4 ≤ E (t+1), E t ≤ E_max`
and multipliers `c t ≡ 1 (mod 8)`, the average of `∏_{t < s} (if goodTop3 then 1 - 4δ₃ else 1)`
over `q < 2^(E_max - 3)` equals `(1 - 3 δ₃)^s` identically! -/
theorem fresh_3bit_prod_avg :
    ∀ s : ℕ, ∀ (E c : Fin s → ℕ) (E_max r : ℕ),
      (3 ≤ E_max) →
      (∀ t : Fin s, 9 ≤ E t ∧ E t ≤ E_max) →
      (∀ t₁ t₂ : Fin s, t₁ < t₂ → E t₁ + 4 ≤ E t₂) →
      (∀ t : Fin s, c t % 8 = 1) →
      ∑ q ∈ Finset.range (2 ^ (E_max - 3)),
        ∏ t : Fin s, (if goodTop3 (E t) (c t) r q then 1 - 4 * δ₃ else 1) =
        (2 : ℝ) ^ (E_max - 3) * (1 - 3 * δ₃) ^ s := by
  intro s
  induction s with
  | zero =>
    intro E c E_max r _ _ _ _
    simp
  | succ s ih =>
    intro E c E_max r _ hEbnd hEgap hc
    set El : ℕ := E (Fin.last s)
    set cl : ℕ := c (Fin.last s)
    have hEl9 : 9 ≤ El := (hEbnd (Fin.last s)).1
    have hEl_le : El ≤ E_max := (hEbnd (Fin.last s)).2
    have hcl : cl % 8 = 1 := hc (Fin.last s)
    -- Decompose `range (2^(E_max - 3))` into `range (2^(El - 6)) ×ˢ range 8 ×ˢ range (2^(E_max - El))`
    let idx := ((Finset.range (2 ^ (El - 6))) ×ˢ (Finset.range 8)) ×ˢ (Finset.range (2 ^ (E_max - El)))
    let pack : (ℕ × ℕ) × ℕ → ℕ := fun p => p.1.1 + 2 ^ (El - 6) * p.1.2 + 2 ^ (El - 3) * p.2
    have hpow_split : 2 ^ (El - 6) * 8 = 2 ^ (El - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show El - 6 + 3 = El - 3 by omega]
    have hpow_tot : 2 ^ (El - 3) * 2 ^ (E_max - El) = 2 ^ (E_max - 3) := by
      rw [← pow_add, show El - 3 + (E_max - El) = E_max - 3 by omega]
    have hpack_bij : Finset.sum (Finset.range (2 ^ (E_max - 3)))
        (fun q => ∏ t : Fin (s + 1), (if goodTop3 (E t) (c t) r q then 1 - 4 * δ₃ else 1)) =
        Finset.sum idx (fun p => ∏ t : Fin (s + 1), (if goodTop3 (E t) (c t) r (pack p) then 1 - 4 * δ₃ else 1)) := by
      symm
      refine Finset.sum_bij (fun p _ => pack p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨⟨ql, d⟩, qh⟩ hp
        simp only [idx, Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range]
        dsimp only [pack]
        have h1 : ql + 2 ^ (El - 6) * d < 2 ^ (El - 3) := by nlinarith
        nlinarith
      · intro ⟨⟨ql₁, d₁⟩, qh₁⟩ hp₁ ⟨⟨ql₂, d₂⟩, qh₂⟩ hp₂ heq
        simp only [idx, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        dsimp only [pack] at heq
        have h1 : ql₁ + 2 ^ (El - 6) * d₁ < 2 ^ (El - 3) := by nlinarith
        have h2 : ql₂ + 2 ^ (El - 6) * d₂ < 2 ^ (El - 3) := by nlinarith
        have hqh : qh₁ = qh₂ := by
          have := congrArg (· / 2 ^ (El - 3)) heq
          have hd1 : (ql₁ + 2 ^ (El - 6) * d₁ + 2 ^ (El - 3) * qh₁) / 2 ^ (El - 3) = qh₁ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add]
          have hd2 : (ql₂ + 2 ^ (El - 6) * d₂ + 2 ^ (El - 3) * qh₂) / 2 ^ (El - 3) = qh₂ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h2, zero_add]
          omega
        have hrem : ql₁ + 2 ^ (El - 6) * d₁ = ql₂ + 2 ^ (El - 6) * d₂ := by nlinarith
        have hd : d₁ = d₂ := by
          have := congrArg (· / 2 ^ (El - 6)) hrem
          have hd1 : (ql₁ + 2 ^ (El - 6) * d₁) / 2 ^ (El - 6) = d₁ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp₁.1.1, zero_add]
          have hd2 : (ql₂ + 2 ^ (El - 6) * d₂) / 2 ^ (El - 6) = d₂ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp₂.1.1, zero_add]
          omega
        have hql : ql₁ = ql₂ := by nlinarith
        subst hqh; subst hd; subst hql; rfl
      · intro q hq
        rw [Finset.mem_range] at hq
        set qh := q / 2 ^ (El - 3)
        set rem := q % 2 ^ (El - 3)
        set d := rem / 2 ^ (El - 6)
        set ql := rem % 2 ^ (El - 6)
        refine ⟨((ql, d), qh), ?_, ?_⟩
        · simp only [idx, Finset.mem_product, Finset.mem_range]
          refine ⟨⟨Nat.mod_lt _ (by positivity), ?_⟩, ?_⟩
          · have hrem_lt : rem < 2 ^ (El - 6) * 8 := by
              rw [hpow_split]; exact Nat.mod_lt _ (by positivity)
            exact Nat.div_lt_of_lt_mul (by linarith)
          · have : q < 2 ^ (El - 3) * 2 ^ (E_max - El) := by rwa [hpow_tot]
            exact Nat.div_lt_of_lt_mul (by linarith)
        · dsimp only [pack]
          have h1 : ql + 2 ^ (El - 6) * d = rem := Nat.mod_add_div rem (2 ^ (El - 6))
          have h2 : rem + 2 ^ (El - 3) * qh = q := Nat.mod_add_div q (2 ^ (El - 3))
          linarith
    rw [hpack_bij]
    -- Show earlier factors depend only on `ql`, and the last factor shifts by `d mod 8`
    have hearly : ∀ i : Fin s, ∀ ql d qh : ℕ,
        goodTop3 (E i.castSucc) (c i.castSucc) r (pack ((ql, d), qh)) ↔
        goodTop3 (E i.castSucc) (c i.castSucc) r ql := by
      intro i ql d qh
      have hEi_le : E i.castSucc ≤ El - 3 := by
        have hgap := hEgap i.castSucc (Fin.last s) (Fin.castSucc_lt_last i)
        omega
      have hdvd : 2 ^ (E i.castSucc) ∣ 2 ^ (El - 3) := Nat.pow_dvd_pow 2 hEi_le
      have hmod : (c i.castSucc * (r + 8 * pack ((ql, d), qh))) % 2 ^ (E i.castSucc) =
          (c i.castSucc * (r + 8 * ql)) % 2 ^ (E i.castSucc) := by
        dsimp only [pack]
        have hmul : 8 * (ql + 2 ^ (El - 6) * d + 2 ^ (El - 3) * qh) =
            8 * ql + 2 ^ (El - 3) * (d + 8 * qh) := by
          have : 8 * 2 ^ (El - 6) = 2 ^ (El - 3) := by linarith
          calc 8 * (ql + 2 ^ (El - 6) * d + 2 ^ (El - 3) * qh)
              = 8 * ql + (8 * 2 ^ (El - 6)) * d + 2 ^ (El - 3) * (8 * qh) := by ring
            _ = 8 * ql + 2 ^ (El - 3) * d + 2 ^ (El - 3) * (8 * qh) := by rw [this]
            _ = 8 * ql + 2 ^ (El - 3) * (d + 8 * qh) := by ring
        rw [hmul, ← add_assoc, mul_add]
        obtain ⟨k, hk⟩ := hdvd
        rw [show c i.castSucc * (2 ^ (El - 3) * (d + 8 * qh)) =
            2 ^ (E i.castSucc) * (k * c i.castSucc * (d + 8 * qh)) by rw [hk]; ring]
        exact Nat.add_mul_mod_self_left _ _ _
      unfold goodTop3; rw [hmod]
    have hlast : ∀ ql d qh : ℕ, d < 8 →
        (((cl * (r + 8 * pack ((ql, d), qh))) % 2 ^ El) / 2 ^ (El - 3)) =
        (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 := by
      intro ql d qh _
      have h2El : 2 ^ El = 2 ^ (El - 3) * 8 := by
        rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show El - 3 + 3 = El by omega]
      obtain ⟨k, hk⟩ : ∃ k, cl = 1 + 8 * k := ⟨cl / 8, by omega⟩
      have hmod : (cl * (r + 8 * pack ((ql, d), qh))) % 2 ^ El =
          (cl * (r + 8 * ql) + 2 ^ (El - 3) * d) % 2 ^ El := by
        dsimp only [pack]
        have h8 : 8 * 2 ^ (El - 6) = 2 ^ (El - 3) := by linarith
        have hexp : cl * (r + 8 * (ql + 2 ^ (El - 6) * d + 2 ^ (El - 3) * qh)) =
            (cl * (r + 8 * ql) + 2 ^ (El - 3) * d) +
            2 ^ El * (k * d + cl * qh) := by
          have hcl_d : cl * (2 ^ (El - 3) * d) = 2 ^ (El - 3) * d + 2 ^ El * (k * d) := by
            calc cl * (2 ^ (El - 3) * d)
                = (1 + 8 * k) * (2 ^ (El - 3) * d) := by rw [hk]
              _ = 2 ^ (El - 3) * d + (2 ^ (El - 3) * 8) * (k * d) := by ring
              _ = 2 ^ (El - 3) * d + 2 ^ El * (k * d) := by rw [← h2El]
          calc cl * (r + 8 * (ql + 2 ^ (El - 6) * d + 2 ^ (El - 3) * qh))
              = cl * (r + 8 * ql) + cl * ((8 * 2 ^ (El - 6)) * d) +
                cl * ((2 ^ (El - 3) * 8) * qh) := by ring
            _ = cl * (r + 8 * ql) + cl * (2 ^ (El - 3) * d) + cl * (2 ^ El * qh) := by rw [h8, ← h2El]
            _ = cl * (r + 8 * ql) + (2 ^ (El - 3) * d + 2 ^ El * (k * d)) + cl * (2 ^ El * qh) := by rw [hcl_d]
            _ = (cl * (r + 8 * ql) + 2 ^ (El - 3) * d) + 2 ^ El * (k * d + cl * qh) := by ring
        rw [hexp, Nat.add_mul_mod_self_left]
      rw [hmod]
      set base := cl * (r + 8 * ql) % 2 ^ El
      have hmod2 : (cl * (r + 8 * ql) + 2 ^ (El - 3) * d) % 2 ^ El =
          (base + 2 ^ (El - 3) * d) % 2 ^ El := by
        rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod]
        dsimp only [base]
        rw [Nat.mod_mod]
      rw [hmod2]
      set q0 := base / 2 ^ (El - 3)
      set r0 := base % 2 ^ (El - 3)
      have hbase : base = r0 + 2 ^ (El - 3) * q0 := (Nat.mod_add_div base (2 ^ (El - 3))).symm
      have hr0_lt : r0 < 2 ^ (El - 3) := Nat.mod_lt _ (by positivity)
      have hsum_eq : base + 2 ^ (El - 3) * d =
          r0 + 2 ^ (El - 3) * ((q0 + d) % 8) + 2 ^ El * ((q0 + d) / 8) := by
        have hqd := (Nat.mod_add_div (q0 + d) 8).symm
        calc base + 2 ^ (El - 3) * d
            = r0 + 2 ^ (El - 3) * (q0 + d) := by rw [hbase]; ring
          _ = r0 + 2 ^ (El - 3) * ((q0 + d) % 8 + 8 * ((q0 + d) / 8)) := by rw [← hqd]
          _ = r0 + 2 ^ (El - 3) * ((q0 + d) % 8) + (2 ^ (El - 3) * 8) * ((q0 + d) / 8) := by ring
          _ = r0 + 2 ^ (El - 3) * ((q0 + d) % 8) + 2 ^ El * ((q0 + d) / 8) := by rw [← h2El]
      have hsmall : r0 + 2 ^ (El - 3) * ((q0 + d) % 8) < 2 ^ El := by
        have hlt8 : (q0 + d) % 8 < 8 := Nat.mod_lt _ (by decide)
        nlinarith
      rw [hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr0_lt, zero_add]
    -- Sum over `qh`, then `d ∈ range 8`, then apply IH on `ql ∈ range (2^(El - 6))`
    have hsum_d : ∀ a : ℕ,
        ∑ d ∈ Finset.range 8, (if 1 ≤ (a + d) % 8 ∧ (a + d) % 8 ≤ 6 then 1 - 4 * δ₃ else 1) =
        8 * (1 - 3 * δ₃) := by
      intro a
      have hbij : ∑ d ∈ Finset.range 8, (if 1 ≤ (a + d) % 8 ∧ (a + d) % 8 ≤ 6 then 1 - 4 * δ₃ else 1) =
          ∑ x ∈ Finset.range 8, (if 1 ≤ x ∧ x ≤ 6 then 1 - 4 * δ₃ else 1) := by
        refine Finset.sum_bij (fun d _ => (a + d) % 8) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_range] at hd₁ hd₂
          have h1 : (a + d₁) % 8 = (a + d₂) % 8 := heq
          omega
        · intro x hx
          rw [Finset.mem_range] at hx
          refine ⟨(8 + x - a % 8) % 8, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
          omega
      rw [hbij]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num; ring
    have hidx_sum : ∑ p ∈ idx, ∏ t : Fin (s + 1),
        (if goodTop3 (E t) (c t) r (pack p) then 1 - 4 * δ₃ else 1) =
        (2 : ℝ) ^ (E_max - El) * (8 * (1 - 3 * δ₃)) *
        ∑ ql ∈ Finset.range (2 ^ (El - 6)),
          ∏ i : Fin s, (if goodTop3 (E i.castSucc) (c i.castSucc) r ql then 1 - 4 * δ₃ else 1) := by
      dsimp only [idx]
      rw [Finset.sum_product, Finset.sum_product]
      have hinner : ∀ ql ∈ Finset.range (2 ^ (El - 6)),
          ∑ d ∈ Finset.range 8, ∑ qh ∈ Finset.range (2 ^ (E_max - El)),
            ∏ t : Fin (s + 1), (if goodTop3 (E t) (c t) r (pack ((ql, d), qh)) then 1 - 4 * δ₃ else 1) =
          (2 : ℝ) ^ (E_max - El) * (8 * (1 - 3 * δ₃)) *
            ∏ i : Fin s, (if goodTop3 (E i.castSucc) (c i.castSucc) r ql then 1 - 4 * δ₃ else 1) := by
        intro ql _
        have hstep1 : ∀ d ∈ Finset.range 8,
            ∑ qh ∈ Finset.range (2 ^ (E_max - El)),
              ∏ t : Fin (s + 1), (if goodTop3 (E t) (c t) r (pack ((ql, d), qh)) then 1 - 4 * δ₃ else 1) =
            (2 : ℝ) ^ (E_max - El) *
              ((∏ i : Fin s, (if goodTop3 (E i.castSucc) (c i.castSucc) r ql then 1 - 4 * δ₃ else 1)) *
               (if 1 ≤ (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                       (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6
                then 1 - 4 * δ₃ else 1)) := by
          intro d hd
          have hconst : ∀ qh ∈ Finset.range (2 ^ (E_max - El)),
              ∏ t : Fin (s + 1), (if goodTop3 (E t) (c t) r (pack ((ql, d), qh)) then 1 - 4 * δ₃ else 1) =
              (∏ i : Fin s, (if goodTop3 (E i.castSucc) (c i.castSucc) r ql then 1 - 4 * δ₃ else 1)) *
              (if 1 ≤ (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                      (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6
               then 1 - 4 * δ₃ else 1) := by
            intro qh _
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl (fun i _ => ?_)
              by_cases h : goodTop3 (E i.castSucc) (c i.castSucc) r ql
              · rw [ite_eq_left ((hearly i ql d qh).mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun h' => h ((hearly i ql d qh).mp h')), ite_eq_right h]
            · have hiff : goodTop3 (E (Fin.last s)) (c (Fin.last s)) r (pack ((ql, d), qh)) ↔
                  (1 ≤ (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                   (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6) := by
                unfold goodTop3
                dsimp only
                rw [show E (Fin.last s) = El from rfl, show c (Fin.last s) = cl from rfl,
                  hlast ql d qh (Finset.mem_range.mp hd)]
              by_cases h : 1 ≤ (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                  (((cl * (r + 8 * ql)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6
              · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
        rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum, ← Finset.mul_sum, hsum_d]
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [hidx_sum]
    have hih := ih (fun i => E i.castSucc) (fun i => c i.castSucc) (El - 3) r (by omega)
      (fun i => ⟨(hEbnd i.castSucc).1, by have := hEgap i.castSucc (Fin.last s) (Fin.castSucc_lt_last i); omega⟩)
      (fun i₁ i₂ hlt => hEgap i₁.castSucc i₂.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt))
      (fun i => hc i.castSucc)
    have hsub6 : El - 3 - 3 = El - 6 := by omega
    rw [hsub6] at hih
    rw [hih]
    have hpow_r : (2 : ℝ) ^ (E_max - El) * 8 * (2 : ℝ) ^ (El - 6) = (2 : ℝ) ^ (E_max - 3) := by
      have : 2 ^ (E_max - El) * 8 * 2 ^ (El - 6) = 2 ^ (E_max - 3) := by
        calc 2 ^ (E_max - El) * 8 * 2 ^ (El - 6)
            = (2 ^ (El - 6) * 8) * 2 ^ (E_max - El) := by ring
          _ = 2 ^ (El - 3) * 2 ^ (E_max - El) := by rw [hpow_split]
          _ = 2 ^ (E_max - 3) := hpow_tot
      exact_mod_cast this
    calc (2 : ℝ) ^ (E_max - El) * (8 * (1 - 3 * δ₃)) * ((2 : ℝ) ^ (El - 6) * (1 - 3 * δ₃) ^ s)
        = ((2 : ℝ) ^ (E_max - El) * 8 * (2 : ℝ) ^ (El - 6)) * ((1 - 3 * δ₃) ^ s * (1 - 3 * δ₃)) := by ring
      _ = (2 : ℝ) ^ (E_max - 3) * (1 - 3 * δ₃) ^ (s + 1) := by rw [hpow_r, pow_succ]

/-- **Lemma 1.3 (Bundled Adelic Partial-Fraction & Fresh 3-Bit Equidistribution):**
Combines the partial-fraction identity with exact `(1 - 3 δ₃)^s` averaging over `j ∈ range (2^(E_max - 2))`. -/
theorem lemma_adelic_partial_fraction_and_fresh_bits
    {s E_max : ℕ} (hEmax : 3 ≤ E_max) (w₀ : ZMod (2 ^ E_max)) (hw₀ : w₀.val % 2 = 1)
    (E c : Fin s → ℕ)
    (hEbnd : ∀ t : Fin s, 9 ≤ E t ∧ E t ≤ E_max)
    (hEgap : ∀ t₁ t₂ : Fin s, t₁ < t₂ → E t₁ + 4 ≤ E t₂)
    (hc : ∀ t : Fin s, c t % 8 = 1) :
    ((2 : ℝ) ^ (E_max - 2))⁻¹ *
      ∑ j ∈ Finset.range (2 ^ (E_max - 2)),
        ∏ t : Fin s,
          (if 1 ≤ ((c t * ((3 : ZMod (2 ^ E_max)) ^ j * w₀).val) % 2 ^ (E t)) / 2 ^ (E t - 3) ∧
                  ((c t * ((3 : ZMod (2 ^ E_max)) ^ j * w₀).val) % 2 ^ (E t)) / 2 ^ (E t - 3) ≤ 6
           then 1 - 4 * δ₃ else 1) =
      (1 - 3 * δ₃) ^ s := by
  let f : ZMod (2 ^ E_max) → ℝ := fun z =>
    ∏ t : Fin s,
      (if 1 ≤ ((c t * z.val) % 2 ^ (E t)) / 2 ^ (E t - 3) ∧
              ((c t * z.val) % 2 ^ (E t)) / 2 ^ (E t - 3) ≤ 6
       then 1 - 4 * δ₃ else 1)
  change ((2 : ℝ) ^ (E_max - 2))⁻¹ * ∑ j ∈ Finset.range (2 ^ (E_max - 2)), f ((3 : ZMod (2 ^ E_max)) ^ j * w₀) = _
  rw [pow3_mul_odd_sum hEmax w₀ hw₀ f, Finset.sum_add_distrib]
  have hf_eq : ∀ r < 8, ∀ q ∈ Finset.range (2 ^ (E_max - 3)),
      f (((r + 8 * q : ℕ) : ZMod (2 ^ E_max))) =
      ∏ t : Fin s, (if goodTop3 (E t) (c t) r q then 1 - 4 * δ₃ else 1) := by
    intro r hr q hq
    have hlt : r + 8 * q < 2 ^ E_max := by
      have h8pow : 8 * 2 ^ (E_max - 3) = 2 ^ E_max := by
        rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (E_max - 3) = E_max by omega]
      have := Finset.mem_range.mp hq
      nlinarith
    dsimp only [f]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    have hiff : (1 ≤ ((c t * ((r + 8 * q : ℕ) : ZMod (2 ^ E_max)).val) % 2 ^ E t) / 2 ^ (E t - 3) ∧
        ((c t * ((r + 8 * q : ℕ) : ZMod (2 ^ E_max)).val) % 2 ^ E t) / 2 ^ (E t - 3) ≤ 6) ↔
        goodTop3 (E t) (c t) r q := by
      unfold goodTop3; dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    by_cases h : goodTop3 (E t) (c t) r q
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  have hs1 : ∑ q ∈ Finset.range (2 ^ (E_max - 3)), f (((w₀.val % 8 + 8 * q : ℕ) : ZMod (2 ^ E_max))) =
      (2 : ℝ) ^ (E_max - 3) * (1 - 3 * δ₃) ^ s := by
    rw [Finset.sum_congr rfl (fun q hq => hf_eq (w₀.val % 8) (by omega) q hq)]
    exact fresh_3bit_prod_avg s E c E_max (w₀.val % 8) hEmax hEbnd hEgap hc
  have hs3 : ∑ q ∈ Finset.range (2 ^ (E_max - 3)), f ((((3 * w₀.val) % 8 + 8 * q : ℕ) : ZMod (2 ^ E_max))) =
      (2 : ℝ) ^ (E_max - 3) * (1 - 3 * δ₃) ^ s := by
    rw [Finset.sum_congr rfl (fun q hq => hf_eq ((3 * w₀.val) % 8) (by omega) q hq)]
    exact fresh_3bit_prod_avg s E c E_max ((3 * w₀.val) % 8) hEmax hEbnd hEgap hc
  rw [hs1, hs3]
  have h2pow : (2 : ℝ) ^ (E_max - 2) = 2 * (2 : ℝ) ^ (E_max - 3) := by
    have : E_max - 2 = (E_max - 3) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [h2pow]
  have hne : (2 : ℝ) ^ (E_max - 3) ≠ 0 := by positivity
  field_simp; ring

/-! ## Section 4: Exact Fourier TV Bound for `Bin(K, 1/2) mod M` (`Lemma 1.4`) -/

/-- Elementary analytic inequality: `cos x ≤ exp(-x^2 / 2)` on `[0, π/2]`. -/
theorem cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  have haux : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let h : ℝ → ℝ := fun u => Real.sin u - u * Real.cos u
      have hderiv : ∀ u : ℝ, HasDerivAt h (u * Real.sin u) u := by
        intro u
        have h1 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
        have h2 : HasDerivAt (fun v : ℝ => v * Real.cos v) (1 * Real.cos u + u * -Real.sin u) u :=
          (hasDerivAt_id u).mul (Real.hasDerivAt_cos u)
        convert h1.sub h2 using 1
        ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun u => u * Real.sin u) ht_pos
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => hderiv u)
      have hderiv_nonneg : 0 ≤ c * Real.sin c :=
        mul_nonneg hc.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hc.1.le (by linarith [hc.2, ht.2, Real.pi_pos]))
      have hdiff : 0 ≤ h t - h 0 := by
        have := (div_nonneg_iff.mp (hslope ▸ hderiv_nonneg))
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      dsimp only [h] at hdiff
      simp only [Real.sin_zero, zero_mul, sub_zero] at hdiff
      linarith
  let g : ℝ → ℝ := fun u => Real.cos u * Real.exp (u ^ 2 / 2)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g ((u * Real.cos u - Real.sin u) * Real.exp (u ^ 2 / 2)) u := by
    intro u
    have h1 := Real.hasDerivAt_cos u
    have h2 : HasDerivAt (fun v => Real.exp (v ^ 2 / 2)) (Real.exp (u ^ 2 / 2) * u) u := by
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        convert ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
      exact hsq.exp
    convert h1.mul h2 using 1; ring
  have hle : g x ≤ g 0 := by
    by_cases hx0' : x = 0
    · subst hx0'; exact le_rfl
    · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun u => (u * Real.cos u - Real.sin u) * Real.exp (u ^ 2 / 2)) hx_pos
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => hg_deriv u)
      have hderiv_nonpos : (c * Real.cos c - Real.sin c) * Real.exp (c ^ 2 / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (by linarith [haux c ⟨hc.1.le, hc.2.le.trans hxpi⟩]) (Real.exp_pos _).le
      have hquot_nonpos : (g x - g 0) / (x - 0) ≤ 0 := hslope ▸ hderiv_nonpos
      rw [sub_zero, div_le_iff₀ hx_pos, zero_mul] at hquot_nonpos
      linarith
  dsimp only [g] at hle
  simp only [Real.cos_zero, sq, zero_mul, zero_div, Real.exp_zero, mul_one] at hle
  have hpos := Real.exp_pos (-(x ^ 2 / 2))
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [mul_assoc, ← Real.exp_add, show x * x / 2 + -(x ^ 2 / 2) = 0 by ring, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Exact orthogonality of additive characters on `ZMod M` (`M ≥ 1`). -/
theorem zmod_char_sum {M : ℕ} [NeZero M] (hM : 1 ≤ M) (b : ZMod M) :
    ∑ a : ZMod M, eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
      if b = 0 then (M : ℂ) else 0 := by
  by_cases hb : b = 0
  · subst hb
    rw [ite_eq_left rfl]
    simp [eReal_zero]
  · rw [ite_eq_right hb]
    let ω : ℂ := eReal ((b.val : ℝ) / (M : ℝ))
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      dsimp only [ω, eReal] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hreal : (b.val : ℝ) / (M : ℝ) = (k : ℝ) := by
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((b.val : ℝ) / (M : ℝ) : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
          push_cast at hk ⊢; linear_combination hk
        have hceq := mul_left_cancel₀ h2piI hmul
        exact_mod_cast hceq
      have hb_pos : 0 < b.val := by
        by_contra h0
        have hb0 : b.val = 0 := by omega
        apply hb
        rw [← ZMod.natCast_zmod_val b, hb0, Nat.cast_zero]
      have hb_lt : b.val < M := ZMod.val_lt b
      have hpos : 0 < (b.val : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast hb_pos) (by exact_mod_cast hM)
      have hlt1 : (b.val : ℝ) / (M : ℝ) < 1 := (div_lt_one (by exact_mod_cast hM)).mpr (by exact_mod_cast hb_lt)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk_lt1 : (k : ℝ) < 1 := by linarith
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast hk_pos)
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hpow : ω ^ M = 1 := by
      dsimp only [ω, eReal]
      rw [← Complex.exp_nat_mul]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * ((b.val : ℝ) / (M : ℝ) : ℝ)) =
          ((b.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (b.val : ℤ)
    have hsum_eq : ∑ a : ZMod M, eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
        ∑ k ∈ Finset.range M, ω ^ k := by
      refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
      · intro a₁ _ a₂ _ h; exact ZMod.val_injective M h
      · intro k hk
        refine ⟨(k : ZMod M), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      · intro a _
        dsimp only [ω, eReal]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
    rw [hsum_eq, geom_sum_eq hω_ne1, hpow, sub_self, zero_div]

/-- Exact discrete Parseval identity on `ZMod M` (`M ≥ 1`) for real-valued functions. -/
theorem zmod_fourier_parseval {M : ℕ} [NeZero M] (hM : 1 ≤ M) (f : ZMod M → ℝ) :
    ∑ b : ZMod M, ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ ^ 2 =
      (M : ℝ) * ∑ a : ZMod M, (f a) ^ 2 := by
  have hcomplex : ((∑ b : ZMod M,
      ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * ∑ a : ZMod M, (f a) ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      intro z; rw [Complex.mul_conj']; push_cast; rfl
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [hnorm_sq]
    have hexpand : ∀ b : ZMod M,
        (∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))) *
        starRingEnd ℂ (∑ a' : ZMod M, (f a' : ℂ) * eReal (((b.val * a'.val : ℕ) : ℝ) / (M : ℝ))) =
        ∑ a : ZMod M, ∑ a' : ZMod M,
          ((f a : ℂ) * (f a' : ℂ)) * eReal (((b.val * (a - a').val : ℕ) : ℝ) / (M : ℝ)) := by
      intro b
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      rw [map_mul, Complex.conj_ofReal, star_eReal]
      have he_eq : eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) *
          eReal (-(((b.val * a'.val : ℕ) : ℝ) / (M : ℝ))) =
          eReal (((b.val * (a - a').val : ℕ) : ℝ) / (M : ℝ)) := by
        rw [← eReal_add]
        have hdiff : ((a - a').val : ℤ) + (a'.val : ℤ) - (a.val : ℤ) ≡ 0 [ZMOD M] := by
          rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp
        obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp hdiff
        have harg : ((b.val * a.val : ℕ) : ℝ) / (M : ℝ) + -(((b.val * a'.val : ℕ) : ℝ) / (M : ℝ)) =
            ((b.val * (a - a').val : ℕ) : ℝ) / (M : ℝ) + ((-(b.val * k) : ℤ) : ℝ) := by
          have hk_r : ((a - a').val : ℝ) + (a'.val : ℝ) - (a.val : ℝ) = (M : ℝ) * (k : ℝ) := by
            exact_mod_cast hk
          have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          push_cast; field_simp; nlinarith
        rw [harg, eReal_add_int]
      calc (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) *
            ((f a' : ℂ) * eReal (-(((b.val * a'.val : ℕ) : ℝ) / (M : ℝ))))
          = ((f a : ℂ) * (f a' : ℂ)) *
              (eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) *
               eReal (-(((b.val * a'.val : ℕ) : ℝ) / (M : ℝ)))) := by ring
        _ = _ := by rw [he_eq]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ a : ZMod M,
        ∑ b : ZMod M, ∑ a' : ZMod M,
          ((f a : ℂ) * (f a' : ℂ)) * eReal (((b.val * (a - a').val : ℕ) : ℝ) / (M : ℝ)) =
        (M : ℂ) * (f a : ℂ) ^ 2 := by
      intro a
      rw [Finset.sum_comm]
      have hterm : ∀ a' : ZMod M,
          ∑ b : ZMod M, ((f a : ℂ) * (f a' : ℂ)) * eReal (((b.val * (a - a').val : ℕ) : ℝ) / (M : ℝ)) =
          if a - a' = 0 then (M : ℂ) * ((f a : ℂ) * (f a' : ℂ)) else 0 := by
        intro a'
        rw [← Finset.mul_sum]
        have hcomm : ∑ b : ZMod M, eReal (((b.val * (a - a').val : ℕ) : ℝ) / (M : ℝ)) =
            ∑ b : ZMod M, eReal ((((a - a').val * b.val : ℕ) : ℝ) / (M : ℝ)) :=
          Finset.sum_congr rfl (fun b _ => by rw [Nat.mul_comm])
        rw [hcomm, zmod_char_sum hM (a - a')]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · simp [sq]
      · intro a' _ hne; exact ite_eq_right (fun h => hne (sub_eq_zero.mp h).symm)
      · intro hnot; exact absurd (Finset.mem_univ a) hnot
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    push_cast; rfl
  exact Complex.ofReal_injective hcomplex

/-- Distribution of `Bin(K, 1/2) mod M` on `ZMod M`. -/
noncomputable def binomModDist (K M : ℕ) (a : ZMod M) : ℝ :=
  ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => (j : ZMod M) = a),
    (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K

/-- **Lemma 1.4 (Exact Fourier TV Bound for `Bin(K, 1/2) mod M`):**
`TV(Bin(K, 1/2) mod M, U_M) ≤ (1/2) * √(M - 1) * exp(-π^2 K / (2 M^2))`. -/
theorem lemma_binomial_mod_M_fourier_tv {K M : ℕ} [NeZero M] (hK : 1 ≤ K) (hM : 4 ≤ M) :
    (1 / 2 : ℝ) * ∑ a : ZMod M, |binomModDist K M a - (M : ℝ)⁻¹| ≤
      (1 / 2 : ℝ) * Real.sqrt ((M : ℝ) - 1) *
        Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let f : ZMod M → ℝ := fun a => binomModDist K M a - (M : ℝ)⁻¹
  have hsum_P : ∑ a : ZMod M, binomModDist K M a = 1 := by
    unfold binomModDist
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
      (g := fun j : ℕ => (j : ZMod M)) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.sum_mul]
    have hbin : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) = (2 : ℝ) ^ K := by
      have := add_pow (1 : ℝ) 1 K
      simpa [one_add_one_eq_two] using this.symm
    rw [hbin, ← mul_pow]; norm_num
  have hhat0 : ∑ a : ZMod M, (f a : ℂ) * eReal (((((0 : ZMod M).val * a.val : ℕ)) : ℝ) / (M : ℝ)) = 0 := by
    simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, zero_div, eReal_zero, mul_one, f]
    push_cast
    rw [Finset.sum_sub_distrib, ← Complex.ofReal_sum, hsum_P, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast (by omega : M ≠ 0))]
    simp
  have hhat_nz : ∀ b : ZMod M, b ≠ 0 →
      ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ =
        |Real.cos (Real.pi * (b.val : ℝ) / (M : ℝ))| ^ K := by
    intro b hb
    have hsub : ∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
        ∑ a : ZMod M, (binomModDist K M a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) := by
      dsimp only [f]
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [zmod_char_sum hM1 b, ite_eq_right hb, mul_zero, sub_zero]
    rw [hsub]
    have hbin_hat : ∑ a : ZMod M, (binomModDist K M a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
        (((1 : ℂ) + eReal ((b.val : ℝ) / (M : ℝ))) / 2) ^ K := by
      unfold binomModDist
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
        (g := fun j : ℕ => (j : ZMod M))
        (f := fun j : ℕ => ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K : ℂ) *
          eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)))
        (fun _ _ => Finset.mem_univ _)
      have heq_f : ∑ a : ZMod M, ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => (j : ZMod M) = a),
            (((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K : ℝ) : ℂ) *
            eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
          ∑ a : ZMod M, ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => (j : ZMod M) = a),
            ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K : ℂ) *
            eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j hj => ?_))
        rw [(Finset.mem_filter.mp hj).2]; push_cast; rfl
      rw [heq_f, hfib]
      have hterm : ∀ j ∈ Finset.range (K + 1),
          ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K : ℂ) *
            eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) =
          (eReal ((b.val : ℝ) / (M : ℝ)) / 2) ^ j * ((1 / 2 : ℂ)) ^ (K - j) * (Nat.choose K j : ℂ) := by
        intro j hj
        have hj_le : j ≤ K := by have := Finset.mem_range.mp hj; omega
        have hej : eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) =
            eReal ((b.val : ℝ) / (M : ℝ)) ^ j := by
          have hdiv : ((b.val * j : ℕ) : ℝ) / (M : ℝ) =
              ((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ) + ((b.val * (j / M) : ℕ) : ℤ) := by
            set q : ℕ := j / M
            have hnat : j = (j : ZMod M).val + M * q := by
              rw [ZMod.val_natCast]; exact (Nat.mod_add_div j M).symm
            have hreal : (j : ℝ) = ((j : ZMod M).val : ℝ) + (M : ℝ) * (q : ℝ) := by
              exact_mod_cast hnat
            rw [Int.cast_natCast]
            push_cast; rw [hreal]; field_simp
          have he1 : eReal (((b.val * j : ℕ) : ℝ) / (M : ℝ)) =
              eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) := by
            rw [hdiv, eReal_add_int]
          rw [← he1]; unfold eReal; rw [← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rw [hej, div_pow, div_pow, one_pow]
        push_cast
        rw [inv_pow]
        have h2pow : (2 : ℂ) ^ j * (2 : ℂ) ^ (K - j) = (2 : ℂ) ^ K := by
          rw [← pow_add, Nat.add_sub_of_le hj_le]
        have h2ne : (2 : ℂ) ^ K ≠ 0 := pow_ne_zero _ two_ne_zero
        have h2jne : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
        have h2kjne : (2 : ℂ) ^ (K - j) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp
        rw [← h2pow]; ring
      rw [Finset.sum_congr rfl hterm, ← add_pow]
      congr 1; ring
    rw [hbin_hat, norm_pow, norm_div, Complex.norm_ofNat, eReal_one_add_norm, mul_div_assoc]
    congr 1; ring
  have hcoeff_le : ∀ b : ZMod M, b ≠ 0 →
      |Real.cos (Real.pi * (b.val : ℝ) / (M : ℝ))| ^ K ≤
        Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) := by
    intro b hb
    set d : ℕ := min b.val (M - b.val)
    have hb_pos : 0 < b.val := by
      by_contra h0
      have hb0 : b.val = 0 := by omega
      apply hb
      rw [← ZMod.natCast_zmod_val b, hb0, Nat.cast_zero]
    have hb_lt : b.val < M := ZMod.val_lt b
    have hd_ge1 : 1 ≤ d := by dsimp only [d]; omega
    have hd_le : 2 * d ≤ M := by dsimp only [d]; omega
    have hcos_eq : |Real.cos (Real.pi * (b.val : ℝ) / (M : ℝ))| =
        Real.cos (Real.pi * (d : ℝ) / (M : ℝ)) := by
      have hd_pi : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hMpos (by norm_num)]
        have : (2 : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd_le
        nlinarith [Real.pi_pos]
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi * (d : ℝ) / (M : ℝ)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg d)) hMpos.le], hd_pi⟩
      by_cases hle : b.val ≤ M - b.val
      · have hd_eq : d = b.val := min_eq_left hle
        rw [hd_eq, abs_of_nonneg (by rwa [hd_eq] at hcos_nonneg)]
      · have hd_eq : d = M - b.val := min_eq_right (by omega)
        have hangle : Real.pi * (b.val : ℝ) / (M : ℝ) = Real.pi - Real.pi * (d : ℝ) / (M : ℝ) := by
          have : (b.val : ℝ) + (d : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : b.val + d = M)
          field_simp; nlinarith
        rw [hangle, Real.cos_pi_sub, abs_neg, abs_of_nonneg hcos_nonneg]
    rw [hcos_eq]
    have hx0 : 0 ≤ Real.pi * (d : ℝ) / (M : ℝ) := by positivity
    have hxpi : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]
      have : (2 : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd_le
      nlinarith [Real.pi_pos]
    have hcos1 := cos_le_exp_neg_sq_div_two hx0 hxpi
    have hcos_ge0 : 0 ≤ Real.cos (Real.pi * (d : ℝ) / (M : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi⟩
    have hpow := pow_le_pow_left₀ hcos_ge0 hcos1 K
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
    have hsq : (Real.pi / (M : ℝ)) ^ 2 ≤ (Real.pi * (d : ℝ) / (M : ℝ)) ^ 2 := by
      have : Real.pi / (M : ℝ) ≤ Real.pi * (d : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hMpos.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have h1 : (K : ℝ) * -((Real.pi * (d : ℝ) / (M : ℝ)) ^ 2 / 2) ≤
        (K : ℝ) * -((Real.pi / (M : ℝ)) ^ 2 / 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have h2 : (K : ℝ) * -((Real.pi / (M : ℝ)) ^ 2 / 2) =
        -(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2) := by ring
    linarith
  have hcs : (∑ a : ZMod M, |f a|) ^ 2 ≤ (M : ℝ) * ∑ a : ZMod M, (f a) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod M)) (fun _ => (1 : ℝ)) (fun a => |f a|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, sq_abs] at h
    exact h
  have hpars := zmod_fourier_parseval hM1 f
  have hsum_sq : ∑ b : ZMod M,
      ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ ^ 2 ≤
      ((M : ℝ) - 1) * (Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M)), hhat0, norm_zero, zero_pow (by decide), zero_add]
    calc ∑ b ∈ Finset.univ.erase (0 : ZMod M),
            ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ ^ 2
        ≤ ∑ _b ∈ Finset.univ.erase (0 : ZMod M),
            (Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) ^ 2 := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          have hne : b ≠ 0 := Finset.ne_of_mem_erase hb
          rw [hhat_nz b hne]
          exact pow_le_pow_left₀ (by positivity) (hcoeff_le b hne) 2
      _ = ((Finset.univ.erase (0 : ZMod M)).card : ℝ) *
            (Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M : ℝ) - 1) * (Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) ^ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
            Nat.cast_sub (by omega), Nat.cast_one]
  have hL1_sq : (∑ a : ZMod M, |f a|) ^ 2 ≤
      (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [show (4 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM])]
    linarith [hcs, hpars, hsum_sq]
  have hL1_le : ∑ a : ZMod M, |f a| ≤
      Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) := by
    have hrhs_nonneg : 0 ≤ Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (ZMod M))) (fun a _ => abs_nonneg (f a))]
  have _ := hK
  linarith

/-! ## Section 5: Subcase 2, Adaptive Stage Induction, & Quasi-Polynomial Fourier Decay (`Theorem 1A`) -/

/-- Elementary Chernoff upper tail for `Bin(K, 1/2)`: `P(20 * j > 11 * K) ≤ 7 * (91/100)^(K / 20)`. -/
theorem binom_upper_tail (K : ℕ) :
    ∑ j ∈ (Finset.range (K + 1)).filter (fun j => 11 * K < 20 * j),
        (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K ≤
      7 * (91 / 100 : ℝ) ^ (K / 20) := by
  set q : ℕ := K / 20
  set r : ℕ := K % 20
  have hKeq : K = 20 * q + r := by dsimp only [q, r]; omega
  have hr20 : r < 20 := Nat.mod_lt K (by decide)
  have hmark : ∀ j ∈ (Finset.range (K + 1)).filter (fun j => 11 * K < 20 * j),
      (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K ≤
        (5 / 6 : ℝ) ^ (11 * q) * ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * (6 / 5 : ℝ) ^ j) := by
    intro j hj
    have hj_gt : 11 * q ≤ j := by
      have h := (Finset.mem_filter.mp hj).2
      omega
    have hpow : (6 / 5 : ℝ) ^ (11 * q) ≤ (6 / 5 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) hj_gt
    have hc : (5 / 6 : ℝ) ^ (11 * q) * (6 / 5 : ℝ) ^ (11 * q) = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : 1 ≤ (5 / 6 : ℝ) ^ (11 * q) * (6 / 5 : ℝ) ^ j := by
      calc (1 : ℝ) = (5 / 6 : ℝ) ^ (11 * q) * (6 / 5 : ℝ) ^ (11 * q) := hc.symm
        _ ≤ (5 / 6 : ℝ) ^ (11 * q) * (6 / 5 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hw0 : 0 ≤ (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K := by positivity
    calc (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K
        = 1 * ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K) := (one_mul _).symm
      _ ≤ ((5 / 6 : ℝ) ^ (11 * q) * (6 / 5 : ℝ) ^ j) * ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K) :=
          mul_le_mul_of_nonneg_right h1 hw0
      _ = _ := by ring
  have hmgf : ∑ j ∈ Finset.range (K + 1),
      (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * (6 / 5 : ℝ) ^ j = (11 / 10 : ℝ) ^ K := by
    have hbin := add_pow ((6 / 5 : ℝ) / 2) ((1 / 2 : ℝ)) K
    have hbase : (6 / 5 : ℝ) / 2 + 1 / 2 = 11 / 10 := by norm_num
    rw [hbase] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_le : j ≤ K := by have := Finset.mem_range.mp hj; omega
    have h2 : (2 : ℝ)⁻¹ ^ K = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ (K - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [h2]
    simp only [one_div, inv_pow, div_pow]
    ring
  have h11_19 : (11 / 10 : ℝ) ^ r ≤ 7 := by
    have h1 : (11 / 10 : ℝ) ^ r ≤ (11 / 10 : ℝ) ^ 19 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (11 / 10 : ℝ) ^ 19 ≤ 7 := by norm_num
    linarith
  have hratio : (5 / 6 : ℝ) ^ 11 * (11 / 10 : ℝ) ^ 20 ≤ 91 / 100 := by norm_num
  calc ∑ j ∈ (Finset.range (K + 1)).filter (fun j => 11 * K < 20 * j),
          (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K
      ≤ ∑ j ∈ (Finset.range (K + 1)).filter (fun j => 11 * K < 20 * j),
          (5 / 6 : ℝ) ^ (11 * q) * ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * (6 / 5 : ℝ) ^ j) :=
        Finset.sum_le_sum hmark
    _ = (5 / 6 : ℝ) ^ (11 * q) *
        ∑ j ∈ (Finset.range (K + 1)).filter (fun j => 11 * K < 20 * j),
          (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * (6 / 5 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (5 / 6 : ℝ) ^ (11 * q) *
        ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * (6 / 5 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
          (by positivity)
    _ = (5 / 6 : ℝ) ^ (11 * q) * (11 / 10 : ℝ) ^ K := by rw [hmgf]
    _ = (11 / 10 : ℝ) ^ r * ((5 / 6 : ℝ) ^ 11 * (11 / 10 : ℝ) ^ 20) ^ q := by
        rw [hKeq, pow_add, pow_mul, pow_mul, mul_pow]; ring
    _ ≤ 7 * (91 / 100 : ℝ) ^ q :=
        mul_le_mul h11_19 (pow_le_pow_left₀ (by positivity) hratio q) (by positivity) (by norm_num)

/-- Multi-step triangle inequality for `F`: `F n ξ ≤ ∑' u : Fin k → ℕ, wordWeight u * F (n - k) (...)`. -/
theorem F_k_step_le :
    ∀ k : ℕ, ∀ n : ℕ, k ≤ n → ∀ ξ : ZMod (3 ^ n),
      F n ξ ≤ ∑' u : Fin k → ℕ, wordWeight u * F (n - k) (shiftFreq (n - k) (by omega) ξ (wordSum u)) := by
  intro k
  induction k with
  | zero =>
    intro n _ ξ
    rw [tsum_fintype]
    simp only [Finset.univ_unique, Finset.sum_singleton, wordWeight, wordSum_zero, pow_zero, one_mul,
      Nat.sub_zero, shiftFreq_zero]
    exact le_rfl
  | succ k ih =>
    intro n hkn ξ
    obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    have h1 := F_one_step_le n₁ ξ
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    rw [← e.tsum_eq]
    have hsumm_prod : Summable (fun p : ℕ × (Fin k → ℕ) =>
        wordWeight (e p) * F (n₁ + 1 - (k + 1)) (shiftFreq (n₁ + 1 - (k + 1)) (by omega) ξ (wordSum (e p)))) := by
      refine (e.summable_iff (f := fun u : Fin (k + 1) → ℕ =>
        wordWeight u * F (n₁ + 1 - (k + 1)) (shiftFreq (n₁ + 1 - (k + 1)) (by omega) ξ (wordSum u)))).mpr ?_
      exact Summable.of_nonneg_of_le
        (fun u => mul_nonneg (wordWeight_nonneg u) (F_nonneg _ _))
        (fun u => mul_le_of_le_one_right (wordWeight_nonneg u) (F_le_one _ _))
        (summable_wordWeight (k + 1))
    rw [hsumm_prod.tsum_prod]
    have hstep_a : ∀ a : ℕ,
        geomWeight a * F n₁ (shiftFreq n₁ (Nat.le_succ n₁) ξ (a + 1)) ≤
        ∑' u : Fin k → ℕ, wordWeight (e (a, u)) *
          F (n₁ + 1 - (k + 1)) (shiftFreq (n₁ + 1 - (k + 1)) (by omega) ξ (wordSum (e (a, u)))) := by
      intro a
      have hih := ih n₁ (by omega) (shiftFreq n₁ (Nat.le_succ n₁) ξ (a + 1))
      calc geomWeight a * F n₁ (shiftFreq n₁ (Nat.le_succ n₁) ξ (a + 1))
          ≤ geomWeight a * ∑' u : Fin k → ℕ,
              wordWeight u * F (n₁ - k) (shiftFreq (n₁ - k) (by omega) (shiftFreq n₁ (Nat.le_succ n₁) ξ (a + 1)) (wordSum u)) :=
            mul_le_mul_of_nonneg_left hih (geomWeight_nonneg a)
        _ = ∑' u : Fin k → ℕ, geomWeight a *
              (wordWeight u * F (n₁ - k) (shiftFreq (n₁ - k) (by omega) (shiftFreq n₁ (Nat.le_succ n₁) ξ (a + 1)) (wordSum u))) :=
            tsum_mul_left.symm
        _ = ∑' u : Fin k → ℕ, wordWeight (e (a, u)) *
              F (n₁ + 1 - (k + 1)) (shiftFreq (n₁ + 1 - (k + 1)) (by omega) ξ (wordSum (e (a, u)))) := by
            refine tsum_congr (fun u => ?_)
            change geomWeight a * (wordWeight u * _) =
              wordWeight (Fin.cons a u) * F (n₁ + 1 - (k + 1)) (shiftFreq (n₁ + 1 - (k + 1)) (by omega) ξ (wordSum (Fin.cons a u)))
            rw [wordWeight_cons, wordSum_cons, shiftFreq_comp, mul_assoc]
            congr 2
            exact F_shiftFreq_congr (m := n₁ + 1) (k₁ := n₁ - k) (k₂ := n₁ + 1 - (k + 1))
              (by omega) (by omega) (by omega) ξ _ _ rfl
    have hsumm_lhs : Summable (fun a : ℕ => geomWeight a * F n₁ (shiftFreq n₁ (Nat.le_succ n₁) ξ (a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomWeight_nonneg a) (F_nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomWeight_nonneg a) (F_le_one _ _))
        summable_geomWeight
    have hsumm_rhs : Summable (fun a : ℕ => ∑' u : Fin k → ℕ,
        wordWeight (e (a, u)) * F (n₁ + 1 - (k + 1)) (shiftFreq (n₁ + 1 - (k + 1)) (by omega) ξ (wordSum (e (a, u))))) := by
      refine Summable.of_nonneg_of_le
        (fun a => tsum_nonneg (fun u => mul_nonneg (wordWeight_nonneg _) (F_nonneg _ _)))
        (fun a => ?_) summable_geomWeight
      calc ∑' u : Fin k → ℕ, wordWeight (e (a, u)) * F (n₁ + 1 - (k + 1)) (shiftFreq (n₁ + 1 - (k + 1)) (by omega) ξ (wordSum (e (a, u))))
          ≤ ∑' u : Fin k → ℕ, geomWeight a * wordWeight u :=
            Summable.tsum_le_tsum (fun u => by
              change wordWeight (Fin.cons a u) * _ ≤ _
              rw [wordWeight_cons]
              exact mul_le_of_le_one_right (mul_nonneg (geomWeight_nonneg a) (wordWeight_nonneg u)) (F_le_one _ _))
              (hsumm_prod.prod_factor a) ((summable_wordWeight k).mul_left _)
        _ = geomWeight a := by rw [tsum_mul_left, tsum_wordWeight, mul_one]
    exact h1.trans (Summable.tsum_le_tsum hstep_a hsumm_lhs hsumm_rhs)

/-- 4-step Feynman–Kac inequality: 2-step cancellation on `(u 0, u 1)` followed by 2 trivial steps `(u 2, u 3)`. -/
theorem F_four_step_le {n : ℕ} (hn : 4 ≤ n) (ξ : ZMod (3 ^ n)) :
    F n ξ ≤
      ∑' u : Fin 4 → ℕ, wordWeight u * twoStepWeight n ξ (u 0) (u 1) *
        F (n - 4) (shiftFreq (n - 4) (by omega) ξ (wordSum u)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h2 := lemma_feynman_kac_two_step m ξ
  let e1 : (ℕ × ℕ) × (Fin 2 → ℕ) ≃ (Fin 4 → ℕ) :=
    ((Equiv.refl ℕ).prodCongr (Fin.consEquiv (fun _ : Fin 3 => ℕ))).trans
      (Fin.consEquiv (fun _ : Fin 4 => ℕ)) |> fun _ =>
    { toFun := fun ⟨⟨a, b⟩, v⟩ => Fin.cons a (Fin.cons b v)
      invFun := fun u => ((u 0, u 1), fun i => u i.succ.succ)
      left_inv := fun ⟨⟨a, b⟩, v⟩ => by
        ext
        · rfl
        · rfl
        · simp [Fin.cons_succ]
      right_inv := fun u => by
        ext i
        fin_cases i <;> rfl }
  have hsumm_u : Summable (fun u : Fin 4 → ℕ =>
      wordWeight u * twoStepWeight (m + 2) ξ (u 0) (u 1) *
        F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum u))) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (mul_nonneg (wordWeight_nonneg u) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _))
      (fun u => by
        have h1 : twoStepWeight (m + 2) ξ (u 0) (u 1) *
            F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum u)) ≤ 1 :=
          (mul_le_of_le_one_left (F_nonneg _ _) (twoStepWeight_le_one _ _ _ _)).trans (F_le_one _ _)
        calc wordWeight u * twoStepWeight (m + 2) ξ (u 0) (u 1) * _
            = wordWeight u * (twoStepWeight (m + 2) ξ (u 0) (u 1) * _) := by ring
          _ ≤ wordWeight u := mul_le_of_le_one_right (wordWeight_nonneg u) h1)
      (summable_wordWeight 4)
  have hsumm_e1 : Summable (fun q : (ℕ × ℕ) × (Fin 2 → ℕ) =>
      wordWeight (e1 q) * twoStepWeight (m + 2) ξ (e1 q 0) (e1 q 1) *
        F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum (e1 q)))) :=
    (e1.summable_iff (f := fun u : Fin 4 → ℕ =>
      wordWeight u * twoStepWeight (m + 2) ξ (u 0) (u 1) *
        F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum u)))).mpr hsumm_u
  rw [← e1.tsum_eq, hsumm_e1.tsum_prod]
  have hstep_p : ∀ p : ℕ × ℕ,
      geomWeight p.1 * geomWeight p.2 * twoStepWeight (m + 2) ξ p.1 p.2 *
        F m (shiftFreq m (by omega) ξ (p.1 + p.2 + 2)) ≤
      ∑' v : Fin 2 → ℕ, wordWeight (e1 (p, v)) * twoStepWeight (m + 2) ξ (e1 (p, v) 0) (e1 (p, v) 1) *
        F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum (e1 (p, v)))) := by
    rintro ⟨a, b⟩
    have h2b := F_k_step_le 2 m (by omega) (shiftFreq m (by omega) ξ (a + b + 2))
    calc geomWeight a * geomWeight b * twoStepWeight (m + 2) ξ a b *
          F m (shiftFreq m (by omega) ξ (a + b + 2))
        ≤ geomWeight a * geomWeight b * twoStepWeight (m + 2) ξ a b *
          ∑' v : Fin 2 → ℕ, wordWeight v *
            F (m - 2) (shiftFreq (m - 2) (by omega) (shiftFreq m (by omega) ξ (a + b + 2)) (wordSum v)) :=
          mul_le_mul_of_nonneg_left h2b
            (mul_nonneg (mul_nonneg (geomWeight_nonneg a) (geomWeight_nonneg b)) (twoStepWeight_nonneg _ _ _ _))
      _ = ∑' v : Fin 2 → ℕ, (geomWeight a * geomWeight b * twoStepWeight (m + 2) ξ a b) *
            (wordWeight v * F (m - 2) (shiftFreq (m - 2) (by omega) (shiftFreq m (by omega) ξ (a + b + 2)) (wordSum v))) :=
          tsum_mul_left.symm
      _ = ∑' v : Fin 2 → ℕ, wordWeight (e1 ((a, b), v)) *
            twoStepWeight (m + 2) ξ (e1 ((a, b), v) 0) (e1 ((a, b), v) 1) *
            F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum (e1 ((a, b), v)))) := by
          refine tsum_congr (fun v => ?_)
          have hw : wordWeight (e1 ((a, b), v)) = geomWeight a * geomWeight b * wordWeight v := by
            change wordWeight (Fin.cons a (Fin.cons b v)) = _
            rw [wordWeight_cons, wordWeight_cons]; ring
          have hS : wordSum (e1 ((a, b), v)) = a + b + 2 + wordSum v := by
            change wordSum (Fin.cons a (Fin.cons b v)) = _
            rw [wordSum_cons, wordSum_cons]; omega
          have h0 : e1 ((a, b), v) 0 = a := rfl
          have h1 : e1 ((a, b), v) 1 = b := rfl
          rw [hw, h0, h1, shiftFreq_comp]
          have hF : F (m - 2) (shiftFreq (m - 2) (by omega) ξ (a + b + 2 + wordSum v)) =
              F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum (e1 ((a, b), v)))) :=
            F_shiftFreq_congr (by omega) (by omega) (by omega) ξ _ _ hS.symm
          rw [hF]; ring
  have hsumm_lhs : Summable (fun p : ℕ × ℕ => geomWeight p.1 * geomWeight p.2 *
      twoStepWeight (m + 2) ξ p.1 p.2 * F m (shiftFreq m (by omega) ξ (p.1 + p.2 + 2))) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _))
      (fun p => by
        have h1 : twoStepWeight (m + 2) ξ p.1 p.2 * F m (shiftFreq m (by omega) ξ (p.1 + p.2 + 2)) ≤ 1 :=
          (mul_le_of_le_one_left (F_nonneg _ _) (twoStepWeight_le_one _ _ _ _)).trans (F_le_one _ _)
        calc _ = geomWeight p.1 * geomWeight p.2 * (twoStepWeight (m + 2) ξ p.1 p.2 * _) := by ring
          _ ≤ geomWeight p.1 * geomWeight p.2 :=
            mul_le_of_le_one_right (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) h1)
      (Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg)
  have hsumm_rhs2 : Summable (fun p : ℕ × ℕ => ∑' v : Fin 2 → ℕ,
      wordWeight (e1 (p, v)) * twoStepWeight (m + 2) ξ (e1 (p, v) 0) (e1 (p, v) 1) *
        F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum (e1 (p, v))))) := by
    refine Summable.of_nonneg_of_le
      (fun p => tsum_nonneg (fun v => mul_nonneg (mul_nonneg (wordWeight_nonneg _) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _)))
      (fun ⟨a, b⟩ => ?_)
      (Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg)
    calc ∑' v : Fin 2 → ℕ, wordWeight (e1 ((a, b), v)) * twoStepWeight (m + 2) ξ (e1 ((a, b), v) 0) (e1 ((a, b), v) 1) *
            F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum (e1 ((a, b), v))))
        ≤ ∑' v : Fin 2 → ℕ, (geomWeight a * geomWeight b) * wordWeight v :=
          Summable.tsum_le_tsum (fun v => by
            have hw : wordWeight (e1 ((a, b), v)) = geomWeight a * geomWeight b * wordWeight v := by
              change wordWeight (Fin.cons a (Fin.cons b v)) = _
              rw [wordWeight_cons, wordWeight_cons]; ring
            have h1 : twoStepWeight (m + 2) ξ (e1 ((a, b), v) 0) (e1 ((a, b), v) 1) *
                F (m + 2 - 4) (shiftFreq (m + 2 - 4) (by omega) ξ (wordSum (e1 ((a, b), v)))) ≤ 1 :=
              (mul_le_of_le_one_left (F_nonneg _ _) (twoStepWeight_le_one _ _ _ _)).trans (F_le_one _ _)
            calc wordWeight (e1 ((a, b), v)) * _ * _
                = (geomWeight a * geomWeight b * wordWeight v) *
                  (twoStepWeight (m + 2) ξ (e1 ((a, b), v) 0) (e1 ((a, b), v) 1) * _) := by rw [hw]; ring
              _ ≤ geomWeight a * geomWeight b * wordWeight v :=
                  mul_le_of_le_one_right (mul_nonneg (mul_nonneg (geomWeight_nonneg a) (geomWeight_nonneg b)) (wordWeight_nonneg v)) h1)
            (hsumm_e1.prod_factor (a, b)) ((summable_wordWeight 2).mul_left _)
      _ = geomWeight a * geomWeight b := by rw [tsum_mul_left, tsum_wordWeight, mul_one]
  exact h2.trans (Summable.tsum_le_tsum hstep_p hsumm_lhs hsumm_rhs2)

/-- Product weight on `L` length-4 blocks. -/
noncomputable def blockWeight {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) : ℝ :=
  ∏ i : Fin L, wordWeight (v i)

/-- Total valuation sum across `L` length-4 blocks. -/
def blockSum {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) : ℕ :=
  ∑ i : Fin L, wordSum (v i)

/-- Valuation sum strictly before block `i : Fin L`. -/
def blockPrefixSum {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) (i : Fin L) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin L => t < i), wordSum (v t)

/-- Active `(1, 2)` or `(2, 1)` pair predicate on a length-4 block. -/
def isActiveBlock (u : Fin 4 → ℕ) : Prop :=
  (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 0)

theorem blockWeight_nonneg {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) : 0 ≤ blockWeight v :=
  Finset.prod_nonneg (fun i _ => wordWeight_nonneg (v i))

theorem blockWeight_cons {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) :
    blockWeight (Fin.cons u v) = wordWeight u * blockWeight v := by
  unfold blockWeight; rw [Fin.prod_univ_succ]; rfl

theorem blockSum_cons {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) :
    blockSum (Fin.cons u v) = wordSum u + blockSum v := by
  unfold blockSum; rw [Fin.sum_univ_succ]; rfl

theorem blockPrefixSum_cons_zero {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) :
    blockPrefixSum (Fin.cons u v) 0 = 0 := by
  unfold blockPrefixSum
  have : Finset.univ.filter (fun t : Fin (L + 1) => t < 0) = ∅ := by
    ext t; simp
  rw [this, Finset.sum_empty]

theorem blockPrefixSum_cons_succ {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) (i : Fin L) :
    blockPrefixSum (Fin.cons u v) i.succ = wordSum u + blockPrefixSum v i := by
  unfold blockPrefixSum
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.succ_pos, ↓reduceIte, Fin.cons_zero, Fin.succ_lt_succ_iff, Fin.cons_succ]

theorem blockPrefixSum_le_blockSum {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) (i : Fin L) :
    blockPrefixSum v i ≤ blockSum v :=
  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem blockPrefixSum_gap {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) {i₁ i₂ : Fin L} (h : i₁ < i₂) :
    blockPrefixSum v i₁ + 4 ≤ blockPrefixSum v i₂ := by
  unfold blockPrefixSum
  have hsub : insert i₁ (Finset.univ.filter (fun t : Fin L => t < i₁)) ⊆
      Finset.univ.filter (fun t : Fin L => t < i₂) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ht
    · exact h
    · exact ht.trans h
  have hnot : i₁ ∉ Finset.univ.filter (fun t : Fin L => t < i₁) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  have hsum_le : wordSum (v i₁) + ∑ t ∈ Finset.univ.filter (fun t : Fin L => t < i₁), wordSum (v t) ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin L => t < i₂), wordSum (v t) := by
    rw [← Finset.sum_insert (f := fun t : Fin L => wordSum (v t)) hnot]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have h4 : 4 ≤ wordSum (v i₁) := wordSum_ge_len (v i₁)
  omega

theorem blockPrefixSum_ge_four_mul {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) (i : Fin L) :
    4 * i.val ≤ blockPrefixSum v i := by
  unfold blockPrefixSum
  have hcard : (Finset.univ.filter (fun t : Fin L => t < i)).card = i.val := by
    have hbij : (Finset.univ.filter (fun t : Fin L => t < i)).card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
      · intro t₁ _ t₂ _ heq; exact Fin.ext heq
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, lt_trans hk i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  calc 4 * i.val = ∑ _t ∈ Finset.univ.filter (fun t : Fin L => t < i), 4 := by
        rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin L => t < i), wordSum (v t) :=
        Finset.sum_le_sum (fun t _ => wordSum_ge_len (v t))

private theorem summable_prod_mul {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

theorem summable_blockWeight_mul_pow :
    ∀ L : ℕ, ∀ {t : ℝ}, 0 ≤ t → t < 2 →
      Summable (fun v : Fin L → (Fin 4 → ℕ) => blockWeight v * t ^ blockSum v) ∧
      ∑' v : Fin L → (Fin 4 → ℕ), blockWeight v * t ^ blockSum v = (t / (2 - t)) ^ (4 * L) := by
  intro L
  induction L with
  | zero =>
    intro t _ _
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    simp [blockWeight, blockSum]
  | succ L ih =>
    intro t ht0 ht2
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    have h4s := summable_wordWeight_mul_pow (d := 4) ht0 ht2
    have h4v := wordWeight_mgf (d := 4) ht0 ht2
    obtain ⟨ihs, ihv⟩ := ih ht0 ht2
    have hfun : (fun p : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeight (e p) * t ^ blockSum (e p)) =
        fun p => (wordWeight p.1 * t ^ wordSum p.1) * (blockWeight p.2 * t ^ blockSum p.2) := by
      ext ⟨u, v⟩
      change blockWeight (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) *
        t ^ blockSum (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) = _
      rw [blockWeight_cons, blockSum_cons, pow_add]; ring
    have hprod : Summable (fun p : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        (wordWeight p.1 * t ^ wordSum p.1) * (blockWeight p.2 * t ^ blockSum p.2)) :=
      summable_prod_mul (fun u : Fin 4 → ℕ => wordWeight u * t ^ wordSum u)
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeight v * t ^ blockSum v) h4s ihs
        (fun u => mul_nonneg (wordWeight_nonneg u) (pow_nonneg ht0 _))
        (fun v => mul_nonneg (blockWeight_nonneg v) (pow_nonneg ht0 _))
    have hsum : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) => blockWeight v * t ^ blockSum v) := by
      rw [← e.summable_iff]
      change Summable (fun p => blockWeight (e p) * t ^ blockSum (e p))
      rw [hfun]; exact hprod
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq, hfun, ← h4s.tsum_mul_tsum ihs hprod, h4v, ihv, ← pow_add]
    congr 1; omega

theorem summable_blockWeight (L : ℕ) : Summable (blockWeight (L := L)) := by
  simpa using (summable_blockWeight_mul_pow L (t := 1) (by norm_num) (by norm_num)).1

theorem tsum_blockWeight (L : ℕ) : ∑' v : Fin L → (Fin 4 → ℕ), blockWeight v = 1 := by
  have h := (summable_blockWeight_mul_pow L (t := 1) (by norm_num) (by norm_num)).2
  norm_num at h; exact h

/-- Exact single-block expectation of `(if isActiveBlock u then α else 1)` is `α / 4 + 3 / 4`. -/
theorem tsum_wordWeight_active_four {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Summable (fun u : Fin 4 → ℕ => wordWeight u * (if isActiveBlock u then α else 1)) ∧
    ∑' u : Fin 4 → ℕ, wordWeight u * (if isActiveBlock u then α else 1) = (1 / 4 : ℝ) * α + 3 / 4 := by
  have hsumm : Summable (fun u : Fin 4 → ℕ => wordWeight u * (if isActiveBlock u then α else 1)) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (wordWeight_nonneg u) (by split_ifs <;> linarith))
      (fun u => mul_le_of_le_one_right (wordWeight_nonneg u) (by split_ifs <;> linarith))
      (summable_wordWeight 4)
  refine ⟨hsumm, ?_⟩
  -- Split `Fin 4 → ℕ` into `(u 0, u 1) × (Fin 2 → ℕ)`
  let e : (ℕ × ℕ) × (Fin 2 → ℕ) ≃ (Fin 4 → ℕ) :=
    { toFun := fun ⟨⟨a, b⟩, w⟩ => Fin.cons a (Fin.cons b w)
      invFun := fun u => ((u 0, u 1), fun i => u i.succ.succ)
      left_inv := fun ⟨⟨a, b⟩, w⟩ => by
        refine Prod.ext (Prod.ext rfl rfl) (funext fun i => ?_)
        fin_cases i <;> rfl
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hfun : (fun p : (ℕ × ℕ) × (Fin 2 → ℕ) =>
      wordWeight (e p) * (if isActiveBlock (e p) then α else 1)) =
      fun p => (geomWeight p.1.1 * geomWeight p.1.2 *
        (if (p.1.1 = 0 ∧ p.1.2 = 1) ∨ (p.1.1 = 1 ∧ p.1.2 = 0) then α else 1)) * wordWeight p.2 := by
    ext ⟨⟨a, b⟩, w⟩
    change wordWeight (Fin.cons a (Fin.cons b w)) * (if isActiveBlock (Fin.cons a (Fin.cons b w)) then α else 1) = _
    rw [wordWeight_cons, wordWeight_cons]
    have hact : isActiveBlock (Fin.cons a (Fin.cons b w)) ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := Iff.rfl
    by_cases h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
    · rw [ite_eq_left (hact.mpr h), ite_eq_left h]; ring
    · rw [ite_eq_right (fun h' => h (hact.mp h')), ite_eq_right h]; ring
  have hs1 : Summable (fun q : ℕ × ℕ => geomWeight q.1 * geomWeight q.2 *
      (if (q.1 = 0 ∧ q.2 = 1) ∨ (q.1 = 1 ∧ q.2 = 0) then α else 1)) :=
    Summable.of_nonneg_of_le
      (fun q => mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (by split_ifs <;> linarith))
      (fun q => mul_le_of_le_one_right (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (by split_ifs <;> linarith))
      (Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg)
  have hprod : Summable (fun p : (ℕ × ℕ) × (Fin 2 → ℕ) =>
      (geomWeight p.1.1 * geomWeight p.1.2 *
        (if (p.1.1 = 0 ∧ p.1.2 = 1) ∨ (p.1.1 = 1 ∧ p.1.2 = 0) then α else 1)) * wordWeight p.2) :=
    summable_prod_mul
      (fun q : ℕ × ℕ => geomWeight q.1 * geomWeight q.2 *
        (if (q.1 = 0 ∧ q.2 = 1) ∨ (q.1 = 1 ∧ q.2 = 0) then α else 1))
      (wordWeight (d := 2)) hs1 (summable_wordWeight 2)
      (fun q => mul_nonneg (mul_nonneg (geomWeight_nonneg _) (geomWeight_nonneg _)) (by split_ifs <;> linarith))
      wordWeight_nonneg
  rw [← e.tsum_eq, hfun, ← hs1.tsum_mul_tsum (summable_wordWeight 2) hprod, tsum_wordWeight 2, mul_one]
  let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
  have hrew : (fun q : ℕ × ℕ => geomWeight q.1 * geomWeight q.2 *
      (if (q.1 = 0 ∧ q.2 = 1) ∨ (q.1 = 1 ∧ q.2 = 0) then α else 1)) =
      fun q => geomWeight q.1 * geomWeight q.2 -
        (if q ∈ pair then geomWeight q.1 * geomWeight q.2 * (1 - α) else 0) := by
    ext q
    by_cases hq : q ∈ pair
    · have hor : (q.1 = 0 ∧ q.2 = 1) ∨ (q.1 = 1 ∧ q.2 = 0) := by
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp
      rw [ite_eq_left hor, ite_eq_left hq]; ring
    · have hnot : ¬ ((q.1 = 0 ∧ q.2 = 1) ∨ (q.1 = 1 ∧ q.2 = 0)) := by
        intro h; apply hq
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show q = (0, 1) by ext <;> assumption]
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show q = (1, 0) by ext <;> assumption]
      rw [ite_eq_right hnot, ite_eq_right hq]; ring
  rw [hrew]
  have hs_all := Summable.mul_of_nonneg summable_geomWeight summable_geomWeight geomWeight_nonneg geomWeight_nonneg
  have hs_pair : Summable (fun q : ℕ × ℕ => if q ∈ pair then geomWeight q.1 * geomWeight q.2 * (1 - α) else 0) :=
    summable_of_ne_finset_zero (s := pair) (fun q hq => ite_eq_right hq)
  rw [hs_all.tsum_sub hs_pair, ← summable_geomWeight.tsum_mul_tsum summable_geomWeight hs_all,
    tsum_geomWeight, mul_one, tsum_eq_sum (s := pair) (fun q hq => ite_eq_right hq)]
  have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
  simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
  unfold geomWeight; norm_num; ring

/-- Exact `L`-block active-count MGF: `E[α^{|act(v)|}] = (α / 4 + 3 / 4)^L`. -/
theorem tsum_blockWeight_active_prod :
    ∀ L : ℕ, ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
      Summable (fun v : Fin L → (Fin 4 → ℕ) =>
        blockWeight v * ∏ i : Fin L, (if isActiveBlock (v i) then α else 1)) ∧
      ∑' v : Fin L → (Fin 4 → ℕ),
        blockWeight v * ∏ i : Fin L, (if isActiveBlock (v i) then α else 1) =
        ((1 / 4 : ℝ) * α + 3 / 4) ^ L := by
  intro L
  induction L with
  | zero =>
    intro α _ _
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp [blockWeight]
  | succ L ih =>
    intro α hα0 hα1
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    obtain ⟨h4s, h4v⟩ := tsum_wordWeight_active_four hα0 hα1
    obtain ⟨ihs, ihv⟩ := ih hα0 hα1
    have hfun : (fun p : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeight (e p) * ∏ i : Fin (L + 1), (if isActiveBlock (e p i) then α else 1)) =
        fun p => (wordWeight p.1 * (if isActiveBlock p.1 then α else 1)) *
          (blockWeight p.2 * ∏ i : Fin L, (if isActiveBlock (p.2 i) then α else 1)) := by
      ext ⟨u, v⟩
      change blockWeight (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) *
        ∏ i : Fin (L + 1), (if isActiveBlock (Fin.cons (α := fun _ => Fin 4 → ℕ) u v i) then α else 1) = _
      rw [blockWeight_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]; ring
    have hprod := summable_prod_mul
      (fun u : Fin 4 → ℕ => wordWeight u * (if isActiveBlock u then α else 1))
      (fun v : Fin L → (Fin 4 → ℕ) => blockWeight v * ∏ i : Fin L, (if isActiveBlock (v i) then α else 1))
      h4s ihs
      (fun u => mul_nonneg (wordWeight_nonneg u) (by split_ifs <;> linarith))
      (fun v => mul_nonneg (blockWeight_nonneg v) (Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith)))
    have hsum : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeight v * ∏ i : Fin (L + 1), (if isActiveBlock (v i) then α else 1)) := by
      rw [← e.summable_iff]
      change Summable (fun p => blockWeight (e p) * ∏ i : Fin (L + 1), (if isActiveBlock (e p i) then α else 1))
      rw [hfun]; exact hprod
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq, hfun, ← h4s.tsum_mul_tsum ihs hprod, h4v, ihv, pow_succ']

private theorem prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_of_le_one_left hs0 ha1).trans hs1

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    have hsle := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsle hs0 (ha0.trans hag)

/-- Iterated `L`-block Feynman–Kac inequality (`4 * L` steps). -/
theorem F_blocks_le :
    ∀ L : ℕ, ∀ n m_bot : ℕ, 1 ≤ m_bot → m_bot + 4 * L ≤ n →
      ∀ ξ : ZMod (3 ^ n), ¬ 3 ∣ ξ.val →
      F n ξ ≤
        ∑' v : Fin L → (Fin 4 → ℕ),
          blockWeight v *
            (∏ i : Fin L, twoStepWeight (n - 4 * i.val)
              (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum v i)) (v i 0) (v i 1)) *
            M₃ m_bot := by
  intro L
  induction L with
  | zero =>
    intro n m_bot hbot hle ξ hξ
    rw [tsum_fintype]
    simp only [Finset.univ_unique, Finset.sum_singleton, blockWeight, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, one_mul]
    exact (F_le_M₃ (by omega) hξ).trans (M₃_antitone (by omega))
  | succ L ih =>
    intro n m_bot hbot hle ξ hξ
    have h4 := F_four_step_le (by omega : 4 ≤ n) ξ
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    have hsumm_v : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeight v *
          (∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
            (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum v i)) (v i 0) (v i 1)) *
          M₃ m_bot) := by
      refine Summable.of_nonneg_of_le
        (fun v => mul_nonneg (mul_nonneg (blockWeight_nonneg v)
          (Finset.prod_nonneg (fun i _ => twoStepWeight_nonneg _ _ _ _))) (M₃_nonneg m_bot))
        (fun v => by
          have hp : ∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
              (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum v i)) (v i 0) (v i 1) ≤ 1 :=
            prod_le_one_of_nonneg _ _ (fun i _ => twoStepWeight_nonneg _ _ _ _) (fun i _ => twoStepWeight_le_one _ _ _ _)
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (blockWeight_nonneg v) hp) (M₃_nonneg m_bot))
        ((summable_blockWeight (L + 1)).mul_right (M₃ m_bot))
    have hsumm_e : Summable (fun p : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeight (e p) *
          (∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
            (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum (e p) i)) (e p i 0) (e p i 1)) *
          M₃ m_bot) :=
      (e.summable_iff (f := fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeight v *
          (∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
            (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum v i)) (v i 0) (v i 1)) *
          M₃ m_bot)).mpr hsumm_v
    rw [← e.tsum_eq, hsumm_e.tsum_prod]
    have hstep_u : ∀ u : Fin 4 → ℕ,
        wordWeight u * twoStepWeight n ξ (u 0) (u 1) *
          F (n - 4) (shiftFreq (n - 4) (by omega) ξ (wordSum u)) ≤
        ∑' v : Fin L → (Fin 4 → ℕ),
          blockWeight (e (u, v)) *
            (∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
              (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum (e (u, v)) i))
              (e (u, v) i 0) (e (u, v) i 1)) *
            M₃ m_bot := by
      intro u
      have hih := ih (n - 4) m_bot hbot (by omega) (shiftFreq (n - 4) (by omega) ξ (wordSum u))
        (shiftFreq_not_dvd_three (by omega) (by omega) hξ _)
      calc wordWeight u * twoStepWeight n ξ (u 0) (u 1) *
            F (n - 4) (shiftFreq (n - 4) (by omega) ξ (wordSum u))
          ≤ wordWeight u * twoStepWeight n ξ (u 0) (u 1) *
            ∑' v : Fin L → (Fin 4 → ℕ),
              blockWeight v *
                (∏ i : Fin L, twoStepWeight (n - 4 - 4 * i.val)
                  (shiftFreq (n - 4 - 4 * i.val) (by omega)
                    (shiftFreq (n - 4) (by omega) ξ (wordSum u)) (blockPrefixSum v i))
                  (v i 0) (v i 1)) *
                M₃ m_bot :=
            mul_le_mul_of_nonneg_left hih (mul_nonneg (wordWeight_nonneg u) (twoStepWeight_nonneg _ _ _ _))
        _ = ∑' v : Fin L → (Fin 4 → ℕ),
              (wordWeight u * twoStepWeight n ξ (u 0) (u 1)) *
              (blockWeight v *
                (∏ i : Fin L, twoStepWeight (n - 4 - 4 * i.val)
                  (shiftFreq (n - 4 - 4 * i.val) (by omega)
                    (shiftFreq (n - 4) (by omega) ξ (wordSum u)) (blockPrefixSum v i))
                  (v i 0) (v i 1)) *
                M₃ m_bot) := tsum_mul_left.symm
        _ = ∑' v : Fin L → (Fin 4 → ℕ),
              blockWeight (e (u, v)) *
                (∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
                  (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum (e (u, v)) i))
                  (e (u, v) i 0) (e (u, v) i 1)) *
                M₃ m_bot := by
            refine tsum_congr (fun v => ?_)
            let wv : Fin (L + 1) → (Fin 4 → ℕ) := Fin.cons (α := fun _ => Fin 4 → ℕ) u v
            change (wordWeight u * twoStepWeight n ξ (u 0) (u 1)) * _ =
              blockWeight wv *
                (∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
                  (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum wv i))
                  (wv i 0) (wv i 1)) * M₃ m_bot
            rw [show blockWeight wv = wordWeight u * blockWeight v from blockWeight_cons u v,
              Fin.prod_univ_succ]
            simp only [wv, Fin.val_zero, blockPrefixSum_cons_zero,
              Fin.cons_zero, Fin.cons_succ]
            have h0 : twoStepWeight (n - 4 * 0) (shiftFreq (n - 4 * 0) (by omega) ξ 0) (u 0) (u 1) =
                twoStepWeight n ξ (u 0) (u 1) := by
              have hcongr0 : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n),
                  twoStepWeight k₁ (shiftFreq k₁ h₁ ξ 0) (u 0) (u 1) =
                  twoStepWeight k₂ (shiftFreq k₂ h₂ ξ 0) (u 0) (u 1) := by
                intro k₁ k₂ hk _ _; subst hk; rfl
              rw [hcongr0 (by omega : n - 4 * 0 = n) (by omega) le_rfl, shiftFreq_zero]
            have hprod_eq : ∏ i : Fin L, twoStepWeight (n - 4 - 4 * i.val)
                  (shiftFreq (n - 4 - 4 * i.val) (by omega)
                    (shiftFreq (n - 4) (by omega) ξ (wordSum u)) (blockPrefixSum v i))
                  (v i 0) (v i 1) =
                ∏ i : Fin L, twoStepWeight (n - 4 * i.succ.val)
                  (shiftFreq (n - 4 * i.succ.val) (by omega) ξ (blockPrefixSum (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) i.succ))
                  (v i 0) (v i 1) := by
              refine Finset.prod_congr rfl (fun i _ => ?_)
              rw [shiftFreq_comp, blockPrefixSum_cons_succ]
              have hsub : n - 4 - 4 * i.val = n - 4 * i.succ.val := by simp [Fin.val_succ]; omega
              have hcongr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (e : ℕ) (a b : ℕ),
                  twoStepWeight k₁ (shiftFreq k₁ h₁ ξ e) a b = twoStepWeight k₂ (shiftFreq k₂ h₂ ξ e) a b := by
                intro k₁ k₂ hk _ _ _ _ _; subst hk; rfl
              exact hcongr hsub (by omega) (by omega) _ _ _
            rw [h0, hprod_eq]; ring
    have hsumm_lhs : Summable (fun u : Fin 4 → ℕ =>
        wordWeight u * twoStepWeight n ξ (u 0) (u 1) *
          F (n - 4) (shiftFreq (n - 4) (by omega) ξ (wordSum u))) :=
      Summable.of_nonneg_of_le
        (fun u => mul_nonneg (mul_nonneg (wordWeight_nonneg u) (twoStepWeight_nonneg _ _ _ _)) (F_nonneg _ _))
        (fun u => by
          have h1 : twoStepWeight n ξ (u 0) (u 1) * F (n - 4) (shiftFreq (n - 4) (by omega) ξ (wordSum u)) ≤ 1 :=
            (mul_le_of_le_one_left (F_nonneg _ _) (twoStepWeight_le_one _ _ _ _)).trans (F_le_one _ _)
          calc _ = wordWeight u * (twoStepWeight n ξ (u 0) (u 1) * _) := by ring
            _ ≤ wordWeight u := mul_le_of_le_one_right (wordWeight_nonneg u) h1)
        (summable_wordWeight 4)
    have hsumm_rhs : Summable (fun u : Fin 4 → ℕ => ∑' v : Fin L → (Fin 4 → ℕ),
        blockWeight (e (u, v)) *
          (∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
            (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum (e (u, v)) i))
            (e (u, v) i 0) (e (u, v) i 1)) * M₃ m_bot) := by
      refine Summable.of_nonneg_of_le
        (fun u => tsum_nonneg (fun v => mul_nonneg (mul_nonneg (blockWeight_nonneg _)
          (Finset.prod_nonneg (fun i _ => twoStepWeight_nonneg _ _ _ _))) (M₃_nonneg m_bot)))
        (fun u => ?_) ((summable_wordWeight 4).mul_right (M₃ m_bot))
      calc ∑' v : Fin L → (Fin 4 → ℕ), blockWeight (e (u, v)) * _ * M₃ m_bot
          ≤ ∑' v : Fin L → (Fin 4 → ℕ), (wordWeight u * M₃ m_bot) * blockWeight v :=
            Summable.tsum_le_tsum (fun v => by
              have hw : blockWeight (e (u, v)) = wordWeight u * blockWeight v := blockWeight_cons u v
              have hp : ∏ i : Fin (L + 1), twoStepWeight (n - 4 * i.val)
                  (shiftFreq (n - 4 * i.val) (by omega) ξ (blockPrefixSum (e (u, v)) i))
                  (e (u, v) i 0) (e (u, v) i 1) ≤ 1 :=
                prod_le_one_of_nonneg _ _ (fun i _ => twoStepWeight_nonneg _ _ _ _) (fun i _ => twoStepWeight_le_one _ _ _ _)
              calc blockWeight (e (u, v)) * _ * M₃ m_bot
                  ≤ blockWeight (e (u, v)) * M₃ m_bot :=
                    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (blockWeight_nonneg _) hp) (M₃_nonneg m_bot)
                _ = (wordWeight u * M₃ m_bot) * blockWeight v := by rw [hw]; ring)
              (hsumm_e.prod_factor u) ((summable_blockWeight L).mul_left _)
        _ = wordWeight u * M₃ m_bot := by rw [tsum_mul_left, tsum_blockWeight, mul_one]
    exact h4.trans (Summable.tsum_le_tsum hstep_u hsumm_lhs hsumm_rhs)

/-- Projection `ZMod (2^E_max) →+* ZMod (2^E)` sends `inv3 E_max` to `inv3 E`. -/
private theorem cast_inv3_two {E E_max : ℕ} (h : E ≤ E_max) :
    ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ E)) (inv3 E_max) = inv3 E := by
  let π : ZMod (2 ^ E_max) →+* ZMod (2 ^ E) := ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ E))
  have h1 : (3 : ZMod (2 ^ E)) * π (inv3 E_max) = 1 := by
    have := congrArg π (three_mul_inv3 E_max)
    simpa [map_mul, map_ofNat, map_one] using this
  have h2 := congrArg (fun z => inv3 E * z) h1
  have hc : inv3 E * (3 : ZMod (2 ^ E)) = 1 := by rw [mul_comm, three_mul_inv3]
  calc π (inv3 E_max) = 1 * π (inv3 E_max) := (one_mul _).symm
    _ = (inv3 E * 3) * π (inv3 E_max) := by rw [hc]
    _ = inv3 E * (3 * π (inv3 E_max)) := by ring
    _ = inv3 E * 1 := h2
    _ = inv3 E := mul_one _

/-- Top-3-bit non-extremality + real error `< 1/100` forces `isFar N ξ`. -/
private theorem isFar_of_adelic_top3 {N E : ℕ} (_hN : 1 ≤ N) (hE : 9 ≤ E) (w : ℤ)
    (ξ : ZMod (3 ^ N))
    (hy : yFreq N ξ = (w : ZMod (3 ^ N)) * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E)
    (herr : |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) < 1 / 100)
    (htop : let q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * inv3 E ^ N
      1 ≤ q2.val / 2 ^ (E - 3) ∧ q2.val / 2 ^ (E - 3) ≤ 6) :
    isFar N ξ := by
  set q3 : ZMod (3 ^ N) := (w : ZMod (3 ^ N)) * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E
  set q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * inv3 E ^ N
  obtain ⟨z, hz⟩ := adelic_partial_fraction N E w
  change (q3.val : ℝ) / (3 : ℝ) ^ N + (q2.val : ℝ) / (2 : ℝ) ^ E =
    (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) + (z : ℝ) at hz
  have h2E : 2 ^ E = 8 * 2 ^ (E - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (E - 3) = E by omega]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  have hq2_lo : (1 / 8 : ℝ) ≤ (q2.val : ℝ) / (2 : ℝ) ^ E := by
    have h1 : 2 ^ (E - 3) ≤ q2.val := by
      have := htop.1
      have hdm := Nat.div_mul_le_self q2.val (2 ^ (E - 3))
      nlinarith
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
  have hq3_lo : (0 : ℝ) ≤ (q3.val : ℝ) / (3 : ℝ) ^ N := by positivity
  have hq3_hi : (q3.val : ℝ) / (3 : ℝ) ^ N < 1 :=
    (div_lt_one h3pos).mpr (by exact_mod_cast ZMod.val_lt q3)
  have herr_abs : |(w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N)| < 1 / 100 := by
    rw [abs_div, abs_of_pos (mul_pos h2pos h3pos)]; exact herr
  have herr_lo : -(1 / 100 : ℝ) < (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) := (abs_lt.mp herr_abs).1
  have herr_hi : (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) < 1 / 100 := (abs_lt.mp herr_abs).2
  have hz_eq1 : z = 1 := by
    have hzr_lo : (0 : ℝ) < (z : ℝ) := by linarith
    have hzr_hi : (z : ℝ) < 2 := by linarith
    have hz1 : (0 : ℤ) < z := by exact_mod_cast hzr_lo
    have hz2 : z < 2 := by exact_mod_cast hzr_hi
    omega
  rw [hz_eq1, Int.cast_one] at hz
  have hq3_ge : (1 / 12 : ℝ) ≤ (q3.val : ℝ) / (3 : ℝ) ^ N := by linarith
  have hq3_le : (q3.val : ℝ) / (3 : ℝ) ^ N ≤ 11 / 12 := by linarith
  unfold isFar
  rw [hy]
  change 3 ^ N ≤ 12 * q3.val ∧ 12 * q3.val ≤ 11 * 3 ^ N
  constructor
  · have : (3 : ℝ) ^ N ≤ 12 * (q3.val : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) h3pos] at hq3_ge; linarith
    exact_mod_cast this
  · have : 12 * (q3.val : ℝ) ≤ 11 * (3 : ℝ) ^ N := by
      rw [div_le_div_iff₀ h3pos (by norm_num)] at hq3_le; linarith
    exact_mod_cast this

/-- Auxiliary inequality: `n ≤ 2^(n / 2)` for all `n ≥ 10`. -/
private theorem nat_le_two_pow_half : ∀ n : ℕ, 10 ≤ n → n ≤ 2 ^ (n / 2) := by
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

set_option maxHeartbeats 800000 in
/-- **Subcase 2 Contraction (`Wave 249B` Theorem 1A Subcase 2):**
If `1000 ≤ Nat.log 2 m`, `m' ≥ 99 * m / 100`, `¬ isFar m' ξ` with `u = 2^K * w` (`w` odd) and
`K > Nat.sqrt (Nat.sqrt m)`, then `F m' ξ ≤ 4 * (1 - 3 * δ₃ / 4)^(Nat.log 2 K / 100) * M₃ (m / 10)`. -/
theorem lemma_subcase2 {m m' : ℕ} (hm : 1000 ≤ Nat.log 2 m) (hm'_lo : 99 * m / 100 ≤ m') (hm'_hi : m' ≤ m)
    {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val)
    {u : ℤ} (hu0 : u ≠ 0) (hu12 : 12 * u.natAbs < 3 ^ m') (huy : (u : ZMod (3 ^ m')) = yFreq m' ξ)
    {K : ℕ} (huK : u.natAbs.factorization 2 = K) (hK_big : Nat.sqrt (Nat.sqrt m) < K) :
    F m' ξ ≤ 4 * (1 - 3 * δ₃ / 4) ^ (Nat.log 2 K / 100) * M₃ (m / 10) := by
  have hm_ge20 : 2 ^ 20 ≤ m := by
    have hm_ne0 : m ≠ 0 := by
      intro h0; subst h0; simp at hm
    calc 2 ^ 20 ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ m := Nat.pow_log_le_self 2 hm_ne0
  set m_bot : ℕ := m / 10
  have hbot1 : 1 ≤ m_bot := by dsimp only [m_bot]; omega
  set L : ℕ := Nat.log 2 K / 100
  have hlogK_ge : 250 ≤ Nat.log 2 K := by
    have hm_lt_K4 : m < K ^ 4 := by
      have hs1 : m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
      have hs2 : Nat.sqrt m + 1 ≤ (Nat.sqrt (Nat.sqrt m) + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
      have hs3 : Nat.sqrt (Nat.sqrt m) + 1 ≤ K := by omega
      calc m < (Nat.sqrt m + 1) ^ 2 := hs1
        _ ≤ ((Nat.sqrt (Nat.sqrt m) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs2 2
        _ = (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 := by rw [← pow_mul]
        _ ≤ K ^ 4 := Nat.pow_le_pow_left hs3 4
    have hK_lt : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
    have hpow_lt : 2 ^ Nat.log 2 m < 2 ^ (4 * (Nat.log 2 K + 1)) := by
      calc 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
        _ < K ^ 4 := hm_lt_K4
        _ < (2 ^ (Nat.log 2 K + 1)) ^ 4 := Nat.pow_lt_pow_left hK_lt (by decide)
        _ = 2 ^ (4 * (Nat.log 2 K + 1)) := by rw [← pow_mul, mul_comm]
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; omega
  have hK_pos : 0 < K := by
    by_contra h0; have : K = 0 := by omega
    subst this; simp at hlogK_ge
  have h2powL_le_K : 2 ^ (100 * L) ≤ K := by
    have hle : 100 * L ≤ Nat.log 2 K := by dsimp only [L]; omega
    calc 2 ^ (100 * L) ≤ 2 ^ Nat.log 2 K := Nat.pow_le_pow_right (by decide) hle
      _ ≤ K := Nat.pow_log_le_self 2 (by omega)
  -- Factor `u = 2^K * w` with `w` odd, and bound `10 * K < 16 * m'`
  have hpow2_dvd : 2 ^ K ∣ u.natAbs := by rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
  obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr hpow2_dvd
  have hmul_abs : u.natAbs = 2 ^ K * w.natAbs := by
    have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
  have hw_odd : w.natAbs % 2 = 1 := by
    have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
    have hnot2 : ¬ 2 ∣ w.natAbs := by
      intro h2w
      have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
        obtain ⟨q, hq⟩ := h2w; refine ⟨q, ?_⟩; rw [hmul_abs, hq, pow_succ]; ring
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1
      omega
    omega
  have h2K_lt_3m' : 2 ^ K < 3 ^ m' := by
    have hw_pos : 1 ≤ w.natAbs := by omega
    have : 2 ^ K ≤ u.natAbs := by rw [hmul_abs]; exact Nat.le_mul_of_pos_right _ hw_pos
    omega
  have h10K_lt : 10 * K < 16 * m' := by
    have h310 : 3 ^ 10 < 2 ^ 16 := by norm_num
    have hpow : 2 ^ (10 * K) < 2 ^ (16 * m') := by
      calc 2 ^ (10 * K) = (2 ^ K) ^ 10 := by rw [mul_comm, pow_mul]
        _ < (3 ^ m') ^ 10 := Nat.pow_lt_pow_left h2K_lt_3m' (by decide)
        _ = (3 ^ 10) ^ m' := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (2 ^ 16) ^ m' := Nat.pow_lt_pow_left h310 (by omega)
        _ = 2 ^ (16 * m') := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hL_small : 9 + 4 * L ≤ m / 1000 := by
    set b : ℕ := Nat.log 2 m
    have hb_ge : 1000 ≤ b := hm
    have h2b_le : 2 ^ b ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hm_lt : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have hK_lt : K < 2 ^ (b + 2) := by
      have : 2 * m < 2 ^ (b + 2) := by rw [pow_succ']; omega
      omega
    have hlogK_le : Nat.log 2 K ≤ b + 2 := by
      calc Nat.log 2 K ≤ Nat.log 2 (2 ^ (b + 2)) := Nat.log_mono_right hK_lt.le
        _ = b + 2 := Nat.log_pow (by decide : 1 < 2) _
    have hb_le : b ≤ 2 ^ (b / 2) := nat_le_two_pow_half b (by omega)
    have h1000 : 1000 * (b + 10) + 1000 ≤ 2 ^ b := by
      have h1 : 1000 * (b + 10) + 1000 ≤ 2 ^ 11 * 2 ^ (b / 2) := by
        have : 2 ^ 11 = 2048 := by norm_num
        nlinarith
      exact h1.trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    dsimp only [L]; omega
  -- Apply Lemma 1.2 (coin-flip crossing)
  have hcoin := lemma_coin_flip_crossing_binomial hbot1 (by omega : m_bot + 1 ≤ m') hξ K
  -- Split `j ∈ range (K + 1)` into good (`20 * j ≤ 11 * K`) and bad (`11 * K < 20 * j`)
  let Sgood := (Finset.range (K + 1)).filter (fun j => 20 * j ≤ 11 * K)
  let Sbad := (Finset.range (K + 1)).filter (fun j => 11 * K < 20 * j)
  have hsplit_j : ∑ j ∈ Finset.range (K + 1),
        (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ =
      (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ) +
      (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ) := by
    have hdisj : Disjoint Sgood Sbad := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : Sgood ∪ Sbad = Finset.range (K + 1) := by
      ext j
      simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : 20 * j ≤ 11 * K
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hbad_j : ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ ≤
      7 * (91 / 100 : ℝ) ^ (K / 20) * M₃ m_bot := by
    calc ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ
        ≤ ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * M₃ m_bot :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (F_stop_le_M₃ hbot1 j K hξ) (by positivity))
      _ = (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K) * M₃ m_bot := (Finset.sum_mul _ _ _).symm
      _ ≤ 7 * (91 / 100 : ℝ) ^ (K / 20) * M₃ m_bot :=
          mul_le_mul_of_nonneg_right (binom_upper_tail K) (M₃_nonneg m_bot)
  -- Setup parameters for post-crossing words `(r, u0, v)`
  set E_cap : ℕ := 4 * (9 + 4 * L)
  set M : ℕ := 2 ^ (E_cap - 2)
  have : NeZero M := ⟨by dsimp only [M]; positivity⟩
  have hEcap_ge : 9 ≤ E_cap := by dsimp only [E_cap]; omega
  have hM_ge4 : 4 ≤ M := by
    dsimp only [M]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (E_cap - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  -- For every good `j ∈ Sgood`, remaining depth after crossing + `8 + 4*L` steps is `≥ m_bot`
  have hj_depth : ∀ j ∈ Sgood, m_bot + 1 + 8 + 4 * L ≤ m' - j := by
    intro j hj
    have hj20 : 20 * j ≤ 11 * K := (Finset.mem_filter.mp hj).2
    have h200j : 200 * j ≤ 176 * m' := by nlinarith
    have hj_le : j ≤ 88 * m' / 100 := by omega
    dsimp only [m_bot]
    omega
  -- Define the `2^E_cap`-adic seed `w₀ = w * inv3^{m' - 1}`
  set w₀ : ZMod (2 ^ E_cap) := (w : ZMod (2 ^ E_cap)) * inv3 E_cap ^ (m' - 1)
  have hw₀_odd : w₀.val % 2 = 1 := by
    have hinv3_odd : (inv3 E_cap).val % 2 = 1 := by
      have h1 := three_mul_inv3 E_cap
      have h2 : (3 * (inv3 E_cap).val) % 2 = 1 := by
        have hcast : ((3 * (inv3 E_cap).val : ℕ) : ZMod (2 ^ E_cap)) = ((1 : ℕ) : ZMod (2 ^ E_cap)) := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact h1
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        have h2dvd : 2 ∣ 2 ^ E_cap := dvd_pow_self 2 (by omega)
        have hmod2 : (3 * (inv3 E_cap).val) % 2 = (1 % 2 ^ E_cap) % 2 := by
          rw [← Nat.mod_mod_of_dvd _ h2dvd, hval]
        have h1lt : 1 < 2 ^ E_cap := one_lt_pow₀ (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt h1lt] at hmod2
        exact hmod2
      omega
    have h2dvd : 2 ∣ 2 ^ E_cap := dvd_pow_self 2 (by omega)
    let f2 : ZMod (2 ^ E_cap) →+* ZMod 2 := ZMod.castHom h2dvd (ZMod 2)
    have hf_w : f2 (w : ZMod (2 ^ E_cap)) = 1 := by
      rw [map_intCast]
      set v : ℕ := w.natAbs with hv_def
      have hv_odd : v % 2 = 1 := hw_odd
      have hv1 : (v : ZMod 2) = 1 := by
        rw [← Nat.mod_add_div v 2, hv_odd]; push_cast
        have : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [this, zero_mul, add_zero]
      have : (w : ZMod 2) = (v : ZMod 2) := by
        rcases le_or_gt 0 w with h | h
        · have hwv : w = (v : ℤ) := (Int.natAbs_of_nonneg h).symm
          rw [hwv, Int.cast_natCast]
        · have hwv : w = -(v : ℤ) := by dsimp only [v]; omega
          rw [hwv, Int.cast_neg, Int.cast_natCast, hv1]; decide
      rw [this, hv1]
    have hf_inv : f2 (inv3 E_cap) = 1 := by
      rw [← ZMod.natCast_zmod_val (inv3 E_cap), map_natCast, ← Nat.mod_add_div (inv3 E_cap).val 2, hinv3_odd]
      push_cast
      have : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [this, zero_mul, add_zero]
    have hf_w0 : f2 w₀ = 1 := by
      dsimp only [w₀]; rw [map_mul, map_pow, hf_w, hf_inv, one_pow, mul_one]
    have hval2 : (w₀.val : ZMod 2) = 1 := by
      rwa [← ZMod.natCast_zmod_val w₀, map_natCast] at hf_w0
    have := congrArg ZMod.val hval2
    rwa [ZMod.val_natCast] at this
  -- Define the `goodBox` of post-crossing triples `(r, u0, v)` with total sum `≤ E_cap`
  let PostType := ℕ × (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ))
  let postWeight : PostType → ℝ := fun p => geomWeight p.1 * wordWeight p.2.1 * blockWeight p.2.2
  let postSum : PostType → ℕ := fun p => (p.1 + 1) + wordSum p.2.1 + blockSum p.2.2
  let postBox : Finset PostType :=
    (Finset.range (E_cap + 1)) ×ˢ
    ((sumWordBox 8 E_cap) ×ˢ (Fintype.piFinset (fun _ : Fin L => sumWordBox 4 E_cap)))
  let goodBox : Finset PostType := postBox.filter (fun p => postSum p ≤ E_cap)
  have hmem_postBox : ∀ p : PostType, postSum p ≤ E_cap → p ∈ postBox := by
    rintro ⟨r, u0, v⟩ hp
    dsimp only [postBox, postSum] at hp ⊢
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
    dsimp only
    refine ⟨by omega, mem_sumWordBox_of_wordSum_le (by omega), fun i => mem_sumWordBox_of_wordSum_le ?_⟩
    have hle : wordSum (v i) ≤ blockSum v :=
      Finset.single_le_sum (f := fun t : Fin L => wordSum (v t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hpostWeight_nonneg : ∀ p : PostType, 0 ≤ postWeight p := fun p =>
    mul_nonneg (mul_nonneg (geomWeight_nonneg p.1) (wordWeight_nonneg p.2.1)) (blockWeight_nonneg p.2.2)
  have hsumm_post_mgf : ∀ {t : ℝ}, 0 ≤ t → t < 2 →
      Summable (fun p : PostType => postWeight p * t ^ postSum p) ∧
      ∑' p : PostType, postWeight p * t ^ postSum p = (t / (2 - t)) ^ (9 + 4 * L) := by
    intro t ht0 ht2
    have h1s := summable_geomWeight_mul_pow ht0 ht2
    have h1v := tsum_geomWeight_mul_pow ht0 ht2
    have h8s := summable_wordWeight_mul_pow (d := 8) ht0 ht2
    have h8v := wordWeight_mgf (d := 8) ht0 ht2
    obtain ⟨hLs, hLv⟩ := summable_blockWeight_mul_pow L ht0 ht2
    have h23s := summable_prod_mul (fun u0 : Fin 8 → ℕ => wordWeight u0 * t ^ wordSum u0)
      (fun v : Fin L → (Fin 4 → ℕ) => blockWeight v * t ^ blockSum v) h8s hLs
      (fun u0 => mul_nonneg (wordWeight_nonneg u0) (pow_nonneg ht0 _))
      (fun v => mul_nonneg (blockWeight_nonneg v) (pow_nonneg ht0 _))
    have h123s := summable_prod_mul (fun r : ℕ => geomWeight r * t ^ (r + 1))
      (fun q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        (wordWeight q.1 * t ^ wordSum q.1) * (blockWeight q.2 * t ^ blockSum q.2)) h1s h23s
      (fun r => mul_nonneg (geomWeight_nonneg r) (pow_nonneg ht0 _))
      (fun q => mul_nonneg (mul_nonneg (wordWeight_nonneg q.1) (pow_nonneg ht0 _))
        (mul_nonneg (blockWeight_nonneg q.2) (pow_nonneg ht0 _)))
    have hrew : (fun p : PostType => postWeight p * t ^ postSum p) =
        fun p => (geomWeight p.1 * t ^ (p.1 + 1)) *
          ((wordWeight p.2.1 * t ^ wordSum p.2.1) * (blockWeight p.2.2 * t ^ blockSum p.2.2)) := by
      ext ⟨r, u0, v⟩; dsimp only [postWeight, postSum]; rw [pow_add, pow_add]; ring
    rw [hrew]
    refine ⟨h123s, ?_⟩
    rw [← h1s.tsum_mul_tsum h23s h123s, ← h8s.tsum_mul_tsum hLs h23s, h1v, h8v, hLv]
    have hpow : (t / (2 - t)) * ((t / (2 - t)) ^ 8 * (t / (2 - t)) ^ (4 * L)) =
        (t / (2 - t)) ^ (9 + 4 * L) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    exact hpow
  have hsumm_post : Summable postWeight := by
    simpa using (hsumm_post_mgf (t := 1) (by norm_num) (by norm_num)).1
  have htsum_post : ∑' p : PostType, postWeight p = 1 := by
    have h := (hsumm_post_mgf (t := 1) (by norm_num) (by norm_num)).2
    norm_num at h; exact h
  -- Upper tail bound: `∑'_{p : E_cap < postSum p} postWeight p ≤ (2/3)^(9 + 4*L)`
  have hpost_tail : (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) ≤
      (2 / 3 : ℝ) ^ (9 + 4 * L) := by
    obtain ⟨h43s, h43v⟩ := hsumm_post_mgf (t := 4 / 3) (by norm_num) (by norm_num)
    have hbase : (4 / 3 : ℝ) / (2 - 4 / 3) = 2 := by norm_num
    rw [hbase] at h43v
    have hmark : ∀ p : PostType, (if E_cap < postSum p then postWeight p else 0) ≤
        (3 / 4 : ℝ) ^ E_cap * (postWeight p * (4 / 3 : ℝ) ^ postSum p) := by
      intro p
      by_cases h : E_cap < postSum p
      · rw [ite_eq_left h]
        have hpow : (4 / 3 : ℝ) ^ E_cap ≤ (4 / 3 : ℝ) ^ postSum p :=
          pow_le_pow_right₀ (by norm_num) h.le
        have hc : (3 / 4 : ℝ) ^ E_cap * (4 / 3 : ℝ) ^ E_cap = 1 := by rw [← mul_pow]; norm_num
        have h1 : 1 ≤ (3 / 4 : ℝ) ^ E_cap * (4 / 3 : ℝ) ^ postSum p := by
          calc (1 : ℝ) = (3 / 4 : ℝ) ^ E_cap * (4 / 3 : ℝ) ^ E_cap := hc.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
        calc postWeight p = 1 * postWeight p := (one_mul _).symm
          _ ≤ ((3 / 4 : ℝ) ^ E_cap * (4 / 3 : ℝ) ^ postSum p) * postWeight p :=
              mul_le_mul_of_nonneg_right h1 (hpostWeight_nonneg p)
          _ = _ := by ring
      · rw [ite_eq_right h]; exact mul_nonneg (by positivity) (mul_nonneg (hpostWeight_nonneg p) (by positivity))
    have hsumm_ite : Summable (fun p : PostType => if E_cap < postSum p then postWeight p else 0) :=
      Summable.of_nonneg_of_le
        (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
        (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p)
        hsumm_post
    calc (∑' p : PostType, if E_cap < postSum p then postWeight p else 0)
        ≤ ∑' p : PostType, (3 / 4 : ℝ) ^ E_cap * (postWeight p * (4 / 3 : ℝ) ^ postSum p) :=
          Summable.tsum_le_tsum hmark hsumm_ite (h43s.mul_left _)
      _ = (3 / 4 : ℝ) ^ E_cap * (2 : ℝ) ^ (9 + 4 * L) := by rw [tsum_mul_left, h43v]
      _ = ((3 / 4 : ℝ) ^ 4 * 2) ^ (9 + 4 * L) := by dsimp only [E_cap]; rw [pow_mul, ← mul_pow]
      _ ≤ (2 / 3 : ℝ) ^ (9 + 4 * L) := pow_le_pow_left₀ (by positivity) (by norm_num) _
  -- Define the `M`-periodic fresh-3-bit upper-bound weight `gPost p j`
  let blockExp : PostType → Fin L → ℕ := fun p i => (p.1 + 1) + wordSum p.2.1 + blockPrefixSum p.2.2 i
  let gPost : PostType → ℕ → ℝ := fun p j =>
    ∏ i : Fin L,
      if isActiveBlock (p.2.2 i) ∧
        (1 ≤ ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
              2 ^ (blockExp p i - 3) ∧
         ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
              2 ^ (blockExp p i - 3) ≤ 6)
      then 1 - 4 * δ₃ else 1
  have hgPost_nonneg : ∀ p j, 0 ≤ gPost p j := fun p j =>
    Finset.prod_nonneg (fun i _ => by split_ifs; linarith [four_mul_δ₃_lt_one]; norm_num)
  have hgPost_le_one : ∀ p j, gPost p j ≤ 1 := fun p j =>
    prod_le_one_of_nonneg _ _ (fun i _ => by split_ifs; linarith [four_mul_δ₃_lt_one]; norm_num)
      (fun i _ => by split_ifs; linarith [δ₃_pos]; exact le_rfl)
  -- Real error bound on `j ∈ Sgood`, `p ∈ goodBox`, `i : Fin L`
  have herr_small : ∀ j ∈ Sgood, ∀ p ∈ goodBox, ∀ i : Fin L,
      |(w : ℝ)| / ((2 : ℝ) ^ blockExp p i * (3 : ℝ) ^ (m' - j - 1 - 8 - 4 * i.val)) < 1 / 100 := by
    intro j hj p _ i
    have hj20 : 20 * j ≤ 11 * K := (Finset.mem_filter.mp hj).2
    have hj_d := hj_depth j hj
    set N := m' - j - 1 - 8 - 4 * i.val
    set E := blockExp p i
    have hE_ge : 9 + 4 * i.val ≤ E := by
      dsimp only [E, blockExp]
      have h8 := wordSum_ge_len p.2.1
      have h4 := blockPrefixSum_ge_four_mul p.2.2 i
      omega
    have hm'eq : m' = N + (j + 9 + 4 * i.val) := by dsimp only [N]; omega
    have hw_bound : 12 * (2 : ℝ) ^ K * |(w : ℝ)| < (3 : ℝ) ^ m' := by
      have hnat : 12 * 2 ^ K * w.natAbs < 3 ^ m' := by rw [mul_assoc, ← hmul_abs]; exact hu12
      have hr : ((12 * 2 ^ K * w.natAbs : ℕ) : ℝ) < ((3 ^ m' : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr
      have hwabs : ((w.natAbs : ℕ) : ℝ) = |(w : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rwa [hwabs] at hr
    -- Show `3^j / 2^K ≤ (1/5)^(K/20)` and `(3/2)^(9 + 4*L) * (1/5)^(K/20) < 12 / 100`
    have h3j_2K : (3 : ℝ) ^ j / (2 : ℝ) ^ K ≤ (1 / 5 : ℝ) ^ (K / 20) := by
      have h53 : (5 : ℝ) * (3 : ℝ) ^ 11 ≤ (2 : ℝ) ^ 20 := by norm_num
      have hpow20 : ((3 : ℝ) ^ j / (2 : ℝ) ^ K) ^ 20 ≤ ((1 / 5 : ℝ) ^ (K / 20)) ^ 20 := by
        rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h3le : (3 : ℝ) ^ (j * 20) ≤ (3 : ℝ) ^ (11 * K) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h5K : (5 : ℝ) ^ K * (3 : ℝ) ^ (11 * K) ≤ (2 : ℝ) ^ (K * 20) := by
          calc (5 : ℝ) ^ K * (3 : ℝ) ^ (11 * K)
              = (5 * (3 : ℝ) ^ 11) ^ K := by rw [pow_mul, ← mul_pow]
            _ ≤ ((2 : ℝ) ^ 20) ^ K := pow_le_pow_left₀ (by positivity) h53 K
            _ = (2 : ℝ) ^ (K * 20) := by rw [← pow_mul, mul_comm]
        have h15 : (1 / 5 : ℝ) ^ K ≤ (1 / 5 : ℝ) ^ (K / 20 * 20) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have hdiv : (3 : ℝ) ^ (11 * K) / (2 : ℝ) ^ (K * 20) ≤ (1 / 5 : ℝ) ^ K := by
          rw [div_le_iff₀ (by positivity)]
          calc (3 : ℝ) ^ (11 * K) = (1 / 5 : ℝ) ^ K * ((5 : ℝ) ^ K * (3 : ℝ) ^ (11 * K)) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
            _ ≤ (1 / 5 : ℝ) ^ K * (2 : ℝ) ^ (K * 20) := mul_le_mul_of_nonneg_left h5K (by positivity)
        exact (div_le_div_of_nonneg_right h3le (by positivity)).trans (hdiv.trans h15)
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 20 ≠ 0)
      linarith
    have hK20_big : 9 + 4 * L + 2 ≤ K / 20 := by
      have h2L : 2 ^ (100 * L) ≥ 20 * (9 + 4 * L + 2) + 20 := by
        have h100 : 10 ≤ 100 * L := by omega
        have h1 := nat_le_two_pow_half (100 * L) h100
        have h2 : 2 ^ 50 * 2 ^ (50 * L) ≤ 2 ^ (100 * L) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ 50 ≥ 1000 := by norm_num
        have h4 : 2 ^ (50 * L) ≥ 100 * L := by
          have : 100 * L / 2 = 50 * L := by omega
          rwa [this] at h1
        nlinarith
      omega
    have hdecay : (3 / 2 : ℝ) ^ (9 + 4 * i.val) * (1 / 5 : ℝ) ^ (K / 20) ≤ 1 / 25 := by
      have hiL : 9 + 4 * i.val ≤ 9 + 4 * L := by have := i.isLt; omega
      have h32 : (3 / 2 : ℝ) ^ (9 + 4 * i.val) ≤ (3 / 2 : ℝ) ^ (9 + 4 * L) :=
        pow_le_pow_right₀ (by norm_num) hiL
      have h15 : (1 / 5 : ℝ) ^ (K / 20) ≤ (1 / 5 : ℝ) ^ (9 + 4 * L + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hK20_big
      calc (3 / 2 : ℝ) ^ (9 + 4 * i.val) * (1 / 5 : ℝ) ^ (K / 20)
          ≤ (3 / 2 : ℝ) ^ (9 + 4 * L) * (1 / 5 : ℝ) ^ (9 + 4 * L + 2) :=
            mul_le_mul h32 h15 (by positivity) (by positivity)
        _ = (3 / 10 : ℝ) ^ (9 + 4 * L) * (1 / 25 : ℝ) := by
            rw [pow_add (1 / 5 : ℝ) (9 + 4 * L) 2, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ 1 * (1 / 25 : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
        _ = 1 / 25 := one_mul _
    have hE_pow : (2 : ℝ) ^ (9 + 4 * i.val) ≤ (2 : ℝ) ^ E := pow_le_pow_right₀ (by norm_num) hE_ge
    have hfrac : |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) <
        (1 / 12 : ℝ) * ((3 / 2 : ℝ) ^ (9 + 4 * i.val) * ((3 : ℝ) ^ j / (2 : ℝ) ^ K)) := by
      have h1 : |(w : ℝ)| < (3 : ℝ) ^ m' / (12 * (2 : ℝ) ^ K) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith)
      calc |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N)
          < ((3 : ℝ) ^ m' / (12 * (2 : ℝ) ^ K)) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) :=
            div_lt_div_of_pos_right h1 (by positivity)
        _ ≤ ((3 : ℝ) ^ m' / (12 * (2 : ℝ) ^ K)) / ((2 : ℝ) ^ (9 + 4 * i.val) * (3 : ℝ) ^ N) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hE_pow (by positivity))
        _ = (1 / 12 : ℝ) * ((3 / 2 : ℝ) ^ (9 + 4 * i.val) * ((3 : ℝ) ^ j / (2 : ℝ) ^ K)) := by
            have hm'eq' : m' = N + (j + (9 + 4 * i.val)) := by omega
            rw [hm'eq', pow_add, pow_add (3 : ℝ) j (9 + 4 * i.val), div_pow]
            have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
            have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
            have h2i : (2 : ℝ) ^ (9 + 4 * i.val) ≠ 0 := by positivity
            field_simp
    have hprod_le : (3 / 2 : ℝ) ^ (9 + 4 * i.val) * ((3 : ℝ) ^ j / (2 : ℝ) ^ K) ≤ 1 / 25 :=
      (mul_le_mul_of_nonneg_left h3j_2K (by positivity)).trans hdecay
    linarith
  -- Pointwise bound for every `j ∈ Sgood`: `F_stop m' m_bot j K ξ ≤ (tail + ∑_{p ∈ goodBox} postWeight p * gPost p j) * M₃ m_bot`
  have hgood_j : ∀ j ∈ Sgood,
      F_stop m' m_bot j K ξ ≤
        ((2 / 3 : ℝ) ^ (9 + 4 * L) + ∑ p ∈ goodBox, postWeight p * gPost p j) * M₃ m_bot := by
    intro j hj
    have hj_d := hj_depth j hj
    unfold F_stop
    rw [dite_eq_left (by omega : m_bot + 1 ≤ m' - j)]
    -- Unroll 8 steps then `L` blocks of 4 steps inside each `r : ℕ`
    let fFull : PostType → ℝ := fun p =>
      postWeight p *
        (∏ i : Fin L, twoStepWeight (m' - j - 1 - 8 - 4 * i.val)
          (shiftFreq (m' - j - 1 - 8 - 4 * i.val) (by omega) ξ (K + blockExp p i))
          (p.2.2 i 0) (p.2.2 i 1)) * M₃ m_bot
    have hfFull_le : ∀ p : PostType, fFull p ≤ postWeight p * M₃ m_bot := fun p => by
      dsimp only [fFull]
      have hp1 : ∏ i : Fin L, twoStepWeight (m' - j - 1 - 8 - 4 * i.val)
          (shiftFreq (m' - j - 1 - 8 - 4 * i.val) (by omega) ξ (K + blockExp p i))
          (p.2.2 i 0) (p.2.2 i 1) ≤ 1 :=
        prod_le_one_of_nonneg _ _ (fun i _ => twoStepWeight_nonneg _ _ _ _) (fun i _ => twoStepWeight_le_one _ _ _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hpostWeight_nonneg p) hp1) (M₃_nonneg m_bot)
    have hsumm_fFull : Summable fFull :=
      Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (hpostWeight_nonneg p)
          (Finset.prod_nonneg (fun i _ => twoStepWeight_nonneg _ _ _ _))) (M₃_nonneg m_bot))
        hfFull_le (hsumm_post.mul_right (M₃ m_bot))
    have hunroll : ∑' r : ℕ, geomWeight r *
          F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) ≤
        ∑' p : PostType, fFull p := by
      rw [hsumm_fFull.tsum_prod]
      have hstep_r : ∀ r : ℕ,
          geomWeight r * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) ≤
          ∑' q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, q) := by
        intro r
        have h8 := F_k_step_le 8 (m' - j - 1) (by omega) (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1))
        have hsumm_q : Summable (fun q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)) => fFull (r, q)) :=
          hsumm_fFull.comp_injective (fun q₁ q₂ h => by injection h)
        rw [hsumm_q.tsum_prod]
        calc geomWeight r * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1))
            ≤ geomWeight r * ∑' u0 : Fin 8 → ℕ, wordWeight u0 *
                F (m' - j - 1 - 8) (shiftFreq (m' - j - 1 - 8) (by omega)
                  (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSum u0)) :=
              mul_le_mul_of_nonneg_left h8 (geomWeight_nonneg r)
          _ = ∑' u0 : Fin 8 → ℕ, geomWeight r * (wordWeight u0 *
                F (m' - j - 1 - 8) (shiftFreq (m' - j - 1 - 8) (by omega)
                  (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSum u0))) := tsum_mul_left.symm
          _ ≤ ∑' u0 : Fin 8 → ℕ, ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
              have hsumm_u0_rhs : Summable (fun u0 : Fin 8 → ℕ => ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)) := by
                refine Summable.of_nonneg_of_le
                  (fun u0 => tsum_nonneg (fun v => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
                    (Finset.prod_nonneg (fun i _ => twoStepWeight_nonneg _ _ _ _))) (M₃_nonneg m_bot)))
                  (fun u0 => ?_) ((summable_wordWeight 8).mul_left (geomWeight r * M₃ m_bot))
                calc ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)
                    ≤ ∑' v : Fin L → (Fin 4 → ℕ), (geomWeight r * M₃ m_bot * wordWeight u0) * blockWeight v :=
                      Summable.tsum_le_tsum (fun v => (hfFull_le (r, u0, v)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                        (hsumm_q.prod_factor u0) ((summable_blockWeight L).mul_left _)
                  _ = geomWeight r * M₃ m_bot * wordWeight u0 := by rw [tsum_mul_left, tsum_blockWeight, mul_one]
              refine Summable.tsum_le_tsum (fun u0 => ?_) ?_ hsumm_u0_rhs
              · have hbl := F_blocks_le L (m' - j - 1 - 8) m_bot hbot1 (by omega)
                  (shiftFreq (m' - j - 1 - 8) (by omega)
                    (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSum u0))
                  (shiftFreq_not_dvd_three (by omega) (by omega)
                    (shiftFreq_not_dvd_three (by omega) (by omega) hξ _) _)
                calc geomWeight r * (wordWeight u0 *
                      F (m' - j - 1 - 8) (shiftFreq (m' - j - 1 - 8) (by omega)
                        (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSum u0)))
                    ≤ (geomWeight r * wordWeight u0) * ∑' v : Fin L → (Fin 4 → ℕ),
                        blockWeight v *
                          (∏ i : Fin L, twoStepWeight (m' - j - 1 - 8 - 4 * i.val)
                            (shiftFreq (m' - j - 1 - 8 - 4 * i.val) (by omega)
                              (shiftFreq (m' - j - 1 - 8) (by omega)
                                (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSum u0))
                              (blockPrefixSum v i)) (v i 0) (v i 1)) * M₃ m_bot := by
                        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hbl (mul_nonneg (geomWeight_nonneg r) (wordWeight_nonneg u0))
                  _ = ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
                        rw [← tsum_mul_left]
                        refine tsum_congr (fun v => ?_)
                        dsimp only [fFull, postWeight, blockExp]
                        have hprod_eq : ∏ i : Fin L, twoStepWeight (m' - j - 1 - 8 - 4 * i.val)
                              (shiftFreq (m' - j - 1 - 8 - 4 * i.val) (by omega)
                                (shiftFreq (m' - j - 1 - 8) (by omega)
                                  (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSum u0))
                                (blockPrefixSum v i)) (v i 0) (v i 1) =
                            ∏ i : Fin L, twoStepWeight (m' - j - 1 - 8 - 4 * i.val)
                              (shiftFreq (m' - j - 1 - 8 - 4 * i.val) (by omega) ξ
                                (K + (r + 1 + wordSum u0 + blockPrefixSum v i))) (v i 0) (v i 1) := by
                          refine Finset.prod_congr rfl (fun i _ => ?_)
                          rw [shiftFreq_comp, shiftFreq_comp]
                          have he : K + r + 1 + (wordSum u0 + blockPrefixSum v i) =
                              K + (r + 1 + wordSum u0 + blockPrefixSum v i) := by omega
                          rw [he]
                        rw [hprod_eq]; ring
              · exact (Summable.of_nonneg_of_le
                  (fun u0 => mul_nonneg (wordWeight_nonneg u0) (F_nonneg _ _))
                  (fun u0 => mul_le_of_le_one_right (wordWeight_nonneg u0) (F_le_one _ _))
                  (summable_wordWeight 8)).mul_left _
      have hsumm_r : Summable (fun r : ℕ => geomWeight r *
          F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1))) :=
        Summable.of_nonneg_of_le
          (fun r => mul_nonneg (geomWeight_nonneg r) (F_nonneg _ _))
          (fun r => mul_le_of_le_one_right (geomWeight_nonneg r) (F_le_one _ _))
          summable_geomWeight
      have hsumm_r_rhs : Summable (fun r : ℕ => ∑' q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, q)) := by
        refine Summable.of_nonneg_of_le
          (fun r => tsum_nonneg (fun q => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
            (Finset.prod_nonneg (fun i _ => twoStepWeight_nonneg _ _ _ _))) (M₃_nonneg m_bot)))
          (fun r => ?_) (summable_geomWeight.mul_right (M₃ m_bot))
        have h23s := summable_prod_mul (wordWeight (d := 8)) (blockWeight (L := L))
          (summable_wordWeight 8) (summable_blockWeight L)
          wordWeight_nonneg blockWeight_nonneg
        calc ∑' q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, q)
            ≤ ∑' q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)),
                (geomWeight r * M₃ m_bot) * (wordWeight q.1 * blockWeight q.2) :=
              Summable.tsum_le_tsum (fun q => (hfFull_le (r, q)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                (hsumm_fFull.prod_factor r) (h23s.mul_left _)
          _ = geomWeight r * M₃ m_bot := by
              rw [tsum_mul_left, ← (summable_wordWeight 8).tsum_mul_tsum (summable_blockWeight L) h23s,
                tsum_wordWeight 8, tsum_blockWeight, mul_one, mul_one]
      exact Summable.tsum_le_tsum hstep_r hsumm_r hsumm_r_rhs
    -- On `p ∈ goodBox`, show `fFull p ≤ postWeight p * gPost p j * M₃ m_bot`
    have hpt_good : ∀ p ∈ goodBox, fFull p ≤ postWeight p * gPost p j * M₃ m_bot := by
      intro p hp
      have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
      dsimp only [fFull, gPost]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hpostWeight_nonneg p)) (M₃_nonneg m_bot)
      refine prod_le_prod_of_nonneg _ _ _ (fun i _ => twoStepWeight_nonneg _ _ _ _) (fun i _ => ?_)
      set N := m' - j - 1 - 8 - 4 * i.val
      set E := blockExp p i
      have hE9 : 9 ≤ E := by
        dsimp only [E, blockExp]; have := wordSum_ge_len p.2.1; omega
      have hE_le : E ≤ E_cap := by
        have := blockPrefixSum_le_blockSum p.2.2 i
        dsimp only [E, blockExp, postSum] at *; omega
      by_cases hcond : isActiveBlock (p.2.2 i) ∧
          (1 ≤ ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ∧
           ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ≤ 6)
      · rw [ite_eq_left hcond]
        -- Show `isFar N (shiftFreq N _ ξ (K + E))` using `isFar_of_adelic_top3`!
        have hy_eq : yFreq N (shiftFreq N (by omega) ξ (K + E)) =
            (w : ZMod (3 ^ N)) * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E := by
          unfold yFreq
          rw [shiftFreq_comp]
          have h1 : shiftFreq N (by omega) ξ (K + E + 2) =
              proj3 (by omega : N ≤ m') (yFreq m' ξ) *
                (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ (K + E) := by
            unfold yFreq shiftFreq
            rw [map_mul, map_pow, proj3_comp, proj3_syrInvTwo, mul_assoc, ← pow_add,
              show 2 + (K + E) = K + E + 2 by omega]
          rw [h1, ← huy, hw, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast, map_intCast, pow_add]
          have hc := pow_two_mul_pow_syrInvTwo_zmod N K
          calc ((2 ^ K : ℕ) : ZMod (3 ^ N)) * (w : ZMod (3 ^ N)) *
                ((Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ K *
                 (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E)
              = ((2 : ZMod (3 ^ N)) ^ K * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ K) *
                ((w : ZMod (3 ^ N)) * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ E) := by
                push_cast; ring
            _ = _ := by rw [hc, one_mul]
        have hq2_val : ((w : ZMod (2 ^ E)) * inv3 E ^ N).val =
            (3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E := by
          let π : ZMod (2 ^ E_cap) →+* ZMod (2 ^ E) := ZMod.castHom (Nat.pow_dvd_pow 2 hE_le) (ZMod (2 ^ E))
          have hzeq : (w : ZMod (2 ^ E)) * inv3 E ^ N =
              ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) := by
            have hpi : π ((3 : ZMod (2 ^ E_cap)) ^ j * w₀) =
                (3 : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) * inv3 E ^ (m' - 1) := by
              dsimp only [w₀]
              rw [map_mul, map_pow, map_ofNat, map_mul, map_intCast, map_pow, cast_inv3_two hE_le]
              ring
            have hval_cast : ((((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) =
                π ((3 : ZMod (2 ^ E_cap)) ^ j * w₀) := by
              conv_rhs => rw [← ZMod.natCast_zmod_val ((3 : ZMod (2 ^ E_cap)) ^ j * w₀)]
              rw [map_natCast]
            push_cast
            rw [hval_cast, hpi]
            have hm'1 : m' - 1 = (8 + 4 * i.val + j) + N := by dsimp only [N]; omega
            rw [hm'1, pow_add (inv3 E) (8 + 4 * i.val + j) N]
            have hc := pow_three_mul_pow_inv3 E (8 + 4 * i.val + j)
            calc (w : ZMod (2 ^ E)) * inv3 E ^ N
                = ((3 : ZMod (2 ^ E)) ^ (8 + 4 * i.val + j) * inv3 E ^ (8 + 4 * i.val + j)) *
                  ((w : ZMod (2 ^ E)) * inv3 E ^ N) := by rw [hc, one_mul]
              _ = (3 : ZMod (2 ^ E)) ^ (8 + 4 * i.val) *
                  ((3 : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) *
                    (inv3 E ^ (8 + 4 * i.val + j) * inv3 E ^ N)) := by
                  rw [pow_add (3 : ZMod (2 ^ E)) (8 + 4 * i.val) j]; ring
          rw [hzeq, ZMod.val_natCast]
        have hfar_i : isFar N (shiftFreq N (by omega) ξ (K + E)) :=
          isFar_of_adelic_top3 (by omega) hE9 w _ hy_eq (herr_small j hj p hp i)
            (by dsimp only; rw [hq2_val]; exact hcond.2)
        unfold twoStepWeight
        rw [ite_eq_left ⟨hfar_i, hcond.1⟩]
      · rw [ite_eq_right hcond]
        exact twoStepWeight_le_one _ _ _ _
    -- Split `∑' p, fFull p` into `p ∈ goodBox` and `p ∉ goodBox` (`E_cap < postSum p`)
    have hsplit_p : ∑' p : PostType, fFull p ≤
        (∑ p ∈ goodBox, postWeight p * gPost p j) * M₃ m_bot +
        (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) * M₃ m_bot := by
      have hs1 : Summable (fun p : PostType => if p ∈ goodBox then fFull p else 0) :=
        summable_of_ne_finset_zero (s := goodBox) (fun p hp => ite_eq_right hp)
      have hs2 : Summable (fun p : PostType => if p ∈ goodBox then 0 else fFull p) :=
        Summable.of_nonneg_of_le
          (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (hpostWeight_nonneg p) (Finset.prod_nonneg (fun i _ => twoStepWeight_nonneg _ _ _ _))) (M₃_nonneg m_bot))
          (fun p => by split_ifs; exact mul_nonneg (hpostWeight_nonneg p) (M₃_nonneg m_bot); exact hfFull_le p)
          (hsumm_post.mul_right (M₃ m_bot))
      have hadd : fFull = fun p => (if p ∈ goodBox then fFull p else 0) + (if p ∈ goodBox then 0 else fFull p) := by
        ext p; split_ifs <;> simp
      have htsum_eq : ∑' p : PostType, fFull p =
          (∑ p ∈ goodBox, fFull p) + ∑' p : PostType, if p ∈ goodBox then 0 else fFull p := by
        conv_lhs => rw [hadd]
        rw [hs1.tsum_add hs2]
        congr 1
        rw [tsum_eq_sum (s := goodBox) (f := fun p => if p ∈ goodBox then fFull p else 0) (fun p hp => ite_eq_right hp)]
        exact Finset.sum_congr rfl (fun p hp => ite_eq_left hp)
      rw [htsum_eq]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt_good
      · rw [← tsum_mul_right]
        refine Summable.tsum_le_tsum (fun p => ?_) hs2 ?_
        · by_cases hpg : p ∈ goodBox
          · rw [ite_eq_left hpg]; split_ifs
            · exact mul_nonneg (hpostWeight_nonneg p) (M₃_nonneg m_bot)
            · simp
          · rw [ite_eq_right hpg]
            have hgt : E_cap < postSum p := by
              by_contra hle; push Not at hle
              exact hpg (Finset.mem_filter.mpr ⟨hmem_postBox p hle, hle⟩)
            rw [ite_eq_left hgt]; exact hfFull_le p
        · exact (Summable.of_nonneg_of_le
            (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
            (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p)
            hsumm_post).mul_right (M₃ m_bot)
    calc ∑' r : ℕ, geomWeight r * F (m' - j - 1) (shiftFreq (m' - j - 1) (by omega) ξ (K + r + 1))
        ≤ ∑' p : PostType, fFull p := hunroll
      _ ≤ (∑ p ∈ goodBox, postWeight p * gPost p j) * M₃ m_bot +
          (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) * M₃ m_bot := hsplit_p
      _ ≤ (∑ p ∈ goodBox, postWeight p * gPost p j) * M₃ m_bot +
          (2 / 3 : ℝ) ^ (9 + 4 * L) * M₃ m_bot :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hpost_tail (M₃_nonneg m_bot))
      _ = ((2 / 3 : ℝ) ^ (9 + 4 * L) + ∑ p ∈ goodBox, postWeight p * gPost p j) * M₃ m_bot := by ring
  -- Swap finite sums over `j ∈ Sgood` and `p ∈ goodBox`!
  have hsum_P_le1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K ≤ 1 := by
    have hall : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K = 1 := by
      rw [← Finset.sum_mul]
      have hbin : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) = (2 : ℝ) ^ K := by
        have := add_pow (1 : ℝ) 1 K; simpa [one_add_one_eq_two] using this.symm
      rw [hbin, ← mul_pow]; norm_num
    calc ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K
        ≤ ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 1 := hall
  -- For each fixed `p ∈ goodBox`, average `gPost p j` over `Bin(K, 1/2)` using TV + Lemma 1.3!
  have havg_p : ∀ p ∈ goodBox,
      ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * gPost p j ≤
        (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) +
        Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) := by
    intro p hp
    have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
    -- `gPost p j` depends only on `(j : ZMod M)` because `ord_{2^E_cap}(3) ∣ 2^(E_cap - 2) = M`!
    have hper : ∀ j : ℕ, gPost p j = gPost p ((j : ZMod M).val) := by
      intro j
      dsimp only [gPost]
      have h3pow : (3 : ZMod (2 ^ E_cap)) ^ j = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) := by
        have hnat : j = (j : ZMod M).val + M * (j / M) := by
          rw [ZMod.val_natCast]; exact (Nat.mod_add_div j M).symm
        have hM1 : (3 : ZMod (2 ^ E_cap)) ^ M = 1 := pow3_mod_two_pow_period (by omega)
        calc (3 : ZMod (2 ^ E_cap)) ^ j
            = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val + M * (j / M)) := by rw [← hnat]
          _ = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) * ((3 : ZMod (2 ^ E_cap)) ^ M) ^ (j / M) := by
              rw [pow_add, pow_mul (3 : ZMod (2 ^ E_cap)) M (j / M)]
          _ = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) := by rw [hM1, one_pow, mul_one]
      rw [h3pow]
    -- Extend `Sgood` to `range (K + 1)` and group by `(j : ZMod M)`
    have hgroup : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * gPost p j =
        ∑ a : ZMod M, binomModDist K M a * gPost p a.val := by
      unfold binomModDist
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
        (g := fun j : ℕ => (j : ZMod M)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j hj => ?_))
      rw [hper j, (Finset.mem_filter.mp hj).2]
    -- Evaluate uniform average `(M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val` via Lemma 1.3!
    let act : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => isActiveBlock (p.2.2 i))
    let s : ℕ := act.card
    let emb : Fin s ↪o Fin L := act.orderEmbOfFin rfl
    have hprod_act : ∀ j : ℕ, gPost p j =
        ∏ t : Fin s,
          (if 1 ≤ ((3 ^ (8 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ∧
               ((3 ^ (8 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ≤ 6
           then 1 - 4 * δ₃ else 1) := by
      intro j
      dsimp only [gPost]
      have hfilt : ∏ i : Fin L,
            (if isActiveBlock (p.2.2 i) ∧
              (1 ≤ ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                    2 ^ (blockExp p i - 3) ∧
               ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                    2 ^ (blockExp p i - 3) ≤ 6)
            then 1 - 4 * δ₃ else 1) =
          ∏ i ∈ act,
            (if 1 ≤ ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                  2 ^ (blockExp p i - 3) ∧
                ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                  2 ^ (blockExp p i - 3) ≤ 6
            then 1 - 4 * δ₃ else 1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlock (p.2.2 i))]
        have hnot1 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlock (p.2.2 i)),
            (if isActiveBlock (p.2.2 i) ∧
              (1 ≤ ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                    2 ^ (blockExp p i - 3) ∧
               ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                    2 ^ (blockExp p i - 3) ≤ 6)
            then 1 - 4 * δ₃ else 1) = 1 :=
          Finset.prod_eq_one (fun i hi => ite_eq_right (fun h => (Finset.mem_filter.mp hi).2 h.1))
        rw [hnot1, mul_one]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hact : isActiveBlock (p.2.2 i) := (Finset.mem_filter.mp hi).2
        by_cases h2 : 1 ≤ ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
            2 ^ (blockExp p i - 3) ∧
            ((3 ^ (8 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
            2 ^ (blockExp p i - 3) ≤ 6
        · rw [ite_eq_left ⟨hact, h2⟩, ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
      rw [hfilt]
      symm
      refine Finset.prod_bij (fun t _ => emb t)
        (fun t _ => Finset.orderEmbOfFin_mem act rfl t)
        (fun t₁ _ t₂ _ h => emb.injective h)
        (fun i hi => ?_)
        (fun _ _ => rfl)
      have hrng : i ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨t, rfl⟩ := hrng
      exact ⟨t, Finset.mem_univ t, rfl⟩
    have hunif_avg : (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val =
        ∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1 := by
      have hsum_range : ∑ a : ZMod M, gPost p a.val = ∑ j ∈ Finset.range M, gPost p j :=
        Finset.sum_bij (fun a _ => a.val)
          (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
          (fun a₁ _ a₂ _ h => ZMod.val_injective M h)
          (fun j hj => ⟨(j : ZMod M), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩)
          (fun _ _ => rfl)
      rw [hsum_range]
      simp_rw [hprod_act]
      have hL13 := lemma_adelic_partial_fraction_and_fresh_bits (s := s) (E_max := E_cap)
        (by omega) w₀ hw₀_odd
        (fun t => blockExp p (emb t))
        (fun t => 3 ^ (8 + 4 * (emb t).val))
        (fun t => ⟨by dsimp only [blockExp]; have := wordSum_ge_len p.2.1; omega,
          by dsimp only [blockExp, postSum] at *; have := blockPrefixSum_le_blockSum p.2.2 (emb t); omega⟩)
        (fun t₁ t₂ hlt => by
          dsimp only [blockExp]
          have := blockPrefixSum_gap p.2.2 (emb.strictMono hlt)
          omega)
        (fun t => by
          have h3sq : ∀ k : ℕ, 3 ^ (2 * k) % 8 = 1 := by
            intro k; rw [pow_mul, Nat.pow_mod]; norm_num
          simpa [show 2 * (4 + 2 * (emb t).val) = 8 + 4 * (emb t).val by omega] using h3sq (4 + 2 * (emb t).val))
      have hM_cast : (M : ℝ) = (2 : ℝ) ^ (E_cap - 2) := by dsimp only [M]; push_cast; rfl
      rw [hM_cast, hL13]
      have hact_prod : (1 - 3 * δ₃) ^ s = ∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1 := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlock (p.2.2 i))]
        have h1 : ∏ i ∈ act, (if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) = (1 - 3 * δ₃) ^ s := by
          rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2),
            Finset.prod_const]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlock (p.2.2 i)),
            (if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) = 1 :=
          Finset.prod_eq_one (fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2)
        change (1 - 3 * δ₃) ^ s = (∏ i ∈ act, _) * _
        rw [h1, h2, mul_one]
      exact hact_prod
    have htv := lemma_binomial_mod_M_fourier_tv (K := K) (M := M) (by omega) hM_ge4
    calc ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * gPost p j
        ≤ ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * gPost p j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => mul_nonneg (by positivity) (hgPost_nonneg p j))
      _ = ∑ a : ZMod M, binomModDist K M a * gPost p a.val := hgroup
      _ = (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val +
          ∑ a : ZMod M, (binomModDist K M a - (M : ℝ)⁻¹) * gPost p a.val := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun a _ => by ring)
      _ ≤ (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) +
          ∑ a : ZMod M, |binomModDist K M a - (M : ℝ)⁻¹| := by
          rw [hunif_avg]
          refine add_le_add le_rfl (Finset.sum_le_sum (fun a _ => ?_))
          calc (binomModDist K M a - (M : ℝ)⁻¹) * gPost p a.val
              ≤ |binomModDist K M a - (M : ℝ)⁻¹| * gPost p a.val :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (hgPost_nonneg p a.val)
            _ ≤ |binomModDist K M a - (M : ℝ)⁻¹| :=
                mul_le_of_le_one_right (abs_nonneg _) (hgPost_le_one p a.val)
      _ ≤ _ := by linarith
  -- Sum over `p ∈ goodBox`
  have hsum_goodBox_le1 : ∑ p ∈ goodBox, postWeight p ≤ 1 := by
    calc ∑ p ∈ goodBox, postWeight p ≤ ∑' p : PostType, postWeight p :=
          Summable.sum_le_tsum goodBox (fun p _ => hpostWeight_nonneg p) hsumm_post
      _ = 1 := htsum_post
  have hsum_active_le : ∑ p ∈ goodBox, postWeight p *
        (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) ≤
      (1 - 3 * δ₃ / 4) ^ L := by
    obtain ⟨hLs, hLv⟩ := tsum_blockWeight_active_prod L (α := 1 - 3 * δ₃)
      (by linarith [four_mul_δ₃_lt_one]) (by linarith [δ₃_pos])
    have hprod_s : Summable (fun p : PostType => postWeight p *
        (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1)) := by
      have h23 := summable_prod_mul (wordWeight (d := 8))
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeight v * ∏ i : Fin L, if isActiveBlock (v i) then 1 - 3 * δ₃ else 1)
        (summable_wordWeight 8) hLs wordWeight_nonneg
        (fun v => mul_nonneg (blockWeight_nonneg v) (Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith [four_mul_δ₃_lt_one])))
      have h123 := summable_prod_mul geomWeight
        (fun q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          wordWeight q.1 * (blockWeight q.2 * ∏ i : Fin L, if isActiveBlock (q.2 i) then 1 - 3 * δ₃ else 1))
        summable_geomWeight h23 geomWeight_nonneg
        (fun q => mul_nonneg (wordWeight_nonneg q.1) (mul_nonneg (blockWeight_nonneg q.2)
          (Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith [four_mul_δ₃_lt_one]))))
      have hrew : (fun p : PostType => postWeight p *
          (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1)) =
          fun p => geomWeight p.1 * (wordWeight p.2.1 * (blockWeight p.2.2 *
            ∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight]; ring
      rwa [hrew]
    have htsum_val : ∑' p : PostType, postWeight p *
        (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) = (1 - 3 * δ₃ / 4) ^ L := by
      have h23 := summable_prod_mul (wordWeight (d := 8))
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeight v * ∏ i : Fin L, if isActiveBlock (v i) then 1 - 3 * δ₃ else 1)
        (summable_wordWeight 8) hLs wordWeight_nonneg
        (fun v => mul_nonneg (blockWeight_nonneg v) (Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith [four_mul_δ₃_lt_one])))
      have h123 := summable_prod_mul geomWeight
        (fun q : (Fin 8 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          wordWeight q.1 * (blockWeight q.2 * ∏ i : Fin L, if isActiveBlock (q.2 i) then 1 - 3 * δ₃ else 1))
        summable_geomWeight h23 geomWeight_nonneg
        (fun q => mul_nonneg (wordWeight_nonneg q.1) (mul_nonneg (blockWeight_nonneg q.2)
          (Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith [four_mul_δ₃_lt_one]))))
      have hrew : (fun p : PostType => postWeight p *
          (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1)) =
          fun p => geomWeight p.1 * (wordWeight p.2.1 * (blockWeight p.2.2 *
            ∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight]; ring
      rw [hrew, ← summable_geomWeight.tsum_mul_tsum h23 h123,
        ← (summable_wordWeight 8).tsum_mul_tsum hLs h23, tsum_geomWeight, tsum_wordWeight 8,
        one_mul, one_mul, hLv]
      congr 1; ring
    calc ∑ p ∈ goodBox, postWeight p * (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1)
        ≤ ∑' p : PostType, postWeight p * (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) :=
          Summable.sum_le_tsum goodBox (fun p _ => mul_nonneg (hpostWeight_nonneg p)
            (Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith [four_mul_δ₃_lt_one]))) hprod_s
      _ = (1 - 3 * δ₃ / 4) ^ L := htsum_val
  -- Combine all 4 terms and dominate each by `(1 - 3 * δ₃ / 4)^L`!
  have hmain : F m' ξ ≤
      (7 * (91 / 100 : ℝ) ^ (K / 20) + (2 / 3 : ℝ) ^ (9 + 4 * L) +
       Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) +
       (1 - 3 * δ₃ / 4) ^ L) * M₃ m_bot := by
    have hgood_sum : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ ≤
        ((2 / 3 : ℝ) ^ (9 + 4 * L) +
         Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) +
         (1 - 3 * δ₃ / 4) ^ L) * M₃ m_bot := by
      have h1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * F_stop m' m_bot j K ξ ≤
          (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K *
            ((2 / 3 : ℝ) ^ (9 + 4 * L) + ∑ p ∈ goodBox, postWeight p * gPost p j)) * M₃ m_bot := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [mul_assoc ((Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K)]
        exact mul_le_mul_of_nonneg_left (hgood_j j hj) (by positivity)
      have h2 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K *
            ((2 / 3 : ℝ) ^ (9 + 4 * L) + ∑ p ∈ goodBox, postWeight p * gPost p j) =
          (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K) * (2 / 3 : ℝ) ^ (9 + 4 * L) +
          ∑ p ∈ goodBox, postWeight p *
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * gPost p j) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have h3 : ∑ p ∈ goodBox, postWeight p *
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * gPost p j) ≤
          (1 - 3 * δ₃ / 4) ^ L +
          Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) := by
        calc ∑ p ∈ goodBox, postWeight p *
                (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K * gPost p j)
            ≤ ∑ p ∈ goodBox, postWeight p *
                ((∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1) +
                 Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) :=
              Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (havg_p p hp) (hpostWeight_nonneg p))
          _ = (∑ p ∈ goodBox, postWeight p * (∏ i : Fin L, if isActiveBlock (p.2.2 i) then 1 - 3 * δ₃ else 1)) +
              (∑ p ∈ goodBox, postWeight p) *
                (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          _ ≤ (1 - 3 * δ₃ / 4) ^ L +
              1 * (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))) :=
              add_le_add hsum_active_le (mul_le_mul_of_nonneg_right hsum_goodBox_le1 (by positivity))
          _ = _ := by ring
      have h4 : (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (2 : ℝ)⁻¹ ^ K) * (2 / 3 : ℝ) ^ (9 + 4 * L) ≤
          (2 / 3 : ℝ) ^ (9 + 4 * L) := by
        simpa using mul_le_mul_of_nonneg_right hsum_P_le1 (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (9 + 4 * L))
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [h2, h3, h4]) (M₃_nonneg m_bot))
    calc F m' ξ ≤ _ := hcoin
      _ = _ := hsplit_j
      _ ≤ _ := add_le_add hgood_sum hbad_j
      _ = _ := by ring
  -- Now bound each of the 3 error terms by `(1 - 3 * δ₃ / 4)^L`!
  set qδ : ℝ := 1 - 3 * δ₃ / 4
  have hqδ_gt : (13 / 16 : ℝ) < qδ := by dsimp only [qδ]; linarith [δ₃_lt_quarter]
  have hqδ_lt1 : qδ < 1 := by dsimp only [qδ]; linarith [δ₃_pos]
  have herr1 : 7 * (91 / 100 : ℝ) ^ (K / 20) ≤ qδ ^ L := by
    have hK20 : 100 * L + 40 ≤ K / 20 := by
      have h100 : 10 ≤ 100 * L := by omega
      have h1 := nat_le_two_pow_half (100 * L) h100
      have h2 : 2 ^ 50 * 2 ^ (50 * L) ≤ 2 ^ (100 * L) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ 50 ≥ 1000 := by norm_num
      have h4 : 2 ^ (50 * L) ≥ 100 * L := by
        have : 100 * L / 2 = 50 * L := by omega
        rwa [this] at h1
      have h20 : 20 * (100 * L + 40) ≤ 2 ^ (100 * L) := by nlinarith
      omega
    have h1 : (91 / 100 : ℝ) ^ (K / 20) ≤ (91 / 100 : ℝ) ^ (100 * L + 40) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hK20
    have h40 : 7 * (91 / 100 : ℝ) ^ 40 ≤ 1 := by norm_num
    have h100 : (91 / 100 : ℝ) ^ 100 ≤ 13 / 16 := by norm_num
    calc 7 * (91 / 100 : ℝ) ^ (K / 20)
        ≤ 7 * (91 / 100 : ℝ) ^ (100 * L + 40) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (7 * (91 / 100 : ℝ) ^ 40) * ((91 / 100 : ℝ) ^ 100) ^ L := by rw [pow_add, pow_mul]; ring
      _ ≤ 1 * (13 / 16 : ℝ) ^ L := mul_le_mul h40 (pow_le_pow_left₀ (by positivity) h100 L) (by positivity) (by norm_num)
      _ = (13 / 16 : ℝ) ^ L := one_mul _
      _ ≤ qδ ^ L := pow_le_pow_left₀ (by positivity) hqδ_gt.le L
  have herr2 : (2 / 3 : ℝ) ^ (9 + 4 * L) ≤ qδ ^ L := by
    calc (2 / 3 : ℝ) ^ (9 + 4 * L) ≤ (2 / 3 : ℝ) ^ L :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ ≤ qδ ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
  have herr3 : Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2)) ≤ qδ ^ L := by
    have hM_le : M ≤ 2 ^ (33 * L) := by
      dsimp only [M, E_cap]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hM2_le : M ^ 2 * 2 ^ (34 * L) ≤ K := by
      calc M ^ 2 * 2 ^ (34 * L) ≤ (2 ^ (33 * L)) ^ 2 * 2 ^ (34 * L) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM_le 2)
        _ = 2 ^ (100 * L) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ K := h2powL_le_K
    have hKM2 : (2 : ℝ) ^ (34 * L) ≤ (K : ℝ) / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by exact_mod_cast (by positivity : 0 < M ^ 2))]
      exact_mod_cast (show 2 ^ (34 * L) * M ^ 2 ≤ K by linarith)
    have hpi2 : (2 : ℝ) ≤ Real.pi ^ 2 / 2 := by
      have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hexp_arg : -(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2) ≤ -(2 * (2 : ℝ) ^ (34 * L)) := by
      have h1 : Real.pi ^ 2 * (K : ℝ) / (2 * (M : ℝ) ^ 2) = (Real.pi ^ 2 / 2) * ((K : ℝ) / (M : ℝ) ^ 2) := by ring
      have h2 : 2 * (2 : ℝ) ^ (34 * L) ≤ (Real.pi ^ 2 / 2) * ((K : ℝ) / (M : ℝ) ^ 2) :=
        mul_le_mul hpi2 hKM2 (by positivity) (by positivity)
      rw [neg_div]; linarith
    have hsqrt_le : Real.sqrt ((M : ℝ) - 1) ≤ (2 : ℝ) ^ (33 * L) := by
      have h1 : Real.sqrt ((M : ℝ) - 1) ≤ (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, by nlinarith⟩
      exact h1.trans (by exact_mod_cast hM_le)
    -- Bound `exp(-(2 * 2^(34 L))) ≤ (2^(34 L))⁻¹` via `e^x ≥ x + 1 ≥ x`
    have hexp_inv : Real.exp (-(2 * (2 : ℝ) ^ (34 * L))) ≤ ((2 : ℝ) ^ (34 * L))⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have hadd := Real.add_one_le_exp (2 * (2 : ℝ) ^ (34 * L))
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (34 * L) by positivity]
    have h2inv : (2 : ℝ) ^ (33 * L) * ((2 : ℝ) ^ (34 * L))⁻¹ = (2 : ℝ)⁻¹ ^ L := by
      rw [inv_pow]
      have h34 : (2 : ℝ) ^ (34 * L) = (2 : ℝ) ^ (33 * L) * (2 : ℝ) ^ L := by
        rw [← pow_add]; congr 1; omega
      rw [h34]
      have h1 : (2 : ℝ) ^ (33 * L) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
      field_simp
    calc Real.sqrt ((M : ℝ) - 1) * Real.exp (-(Real.pi ^ 2 * (K : ℝ)) / (2 * (M : ℝ) ^ 2))
        ≤ (2 : ℝ) ^ (33 * L) * Real.exp (-(2 * (2 : ℝ) ^ (34 * L))) :=
          mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
      _ ≤ (2 : ℝ) ^ (33 * L) * ((2 : ℝ) ^ (34 * L))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (2 : ℝ)⁻¹ ^ L := h2inv
      _ ≤ qδ ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
  exact hmain.trans (mul_le_mul_of_nonneg_right (by linarith) (M₃_nonneg m_bot))

/-- **Single-Block Power Contraction (`Wave 249B` Eq. (1.5)):**
For all `m` with `1000 ≤ Nat.log 2 m`, `M₃ m ≤ C₁ * exp(-c_* * log m) * M₃ (m / 10)`. -/
theorem block_contraction :
    ∃ C₁ c_star : ℝ, 0 < C₁ ∧ 0 < c_star ∧
      ∀ m : ℕ, 1000 ≤ Nat.log 2 m → M₃ m ≤ C₁ * Real.exp (-c_star * Real.log (m : ℝ)) * M₃ (m / 10) := by
  set ρ : ℝ := 1 - δ₃ / 2
  set qδ : ℝ := 1 - 3 * δ₃ / 4
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [δ₃_lt_quarter]
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [δ₃_pos]
  have hqδ_pos : 0 < qδ := by dsimp only [qδ]; linarith [δ₃_lt_quarter]
  have hqδ_lt1 : qδ < 1 := by dsimp only [qδ]; linarith [δ₃_pos]
  have hqδ_le_ρ : qδ ≤ ρ := by dsimp only [qδ, ρ]; linarith [δ₃_pos]
  set c_star : ℝ := -Real.log ρ / (500 * Real.log 2)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c_star := div_pos (by linarith) (by positivity)
  set C₁ : ℝ := 5 * ρ⁻¹ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, c_star, hC₁_pos, hc_pos, fun m hm => ?_⟩
  have hm_ge20 : 2 ^ 20 ≤ m := by
    have hm_ne0 : m ≠ 0 := by intro h0; subst h0; simp at hm
    calc 2 ^ 20 ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ m := Nat.pow_log_le_self 2 hm_ne0
  set K_thr : ℕ := Nat.sqrt (Nat.sqrt m)
  set J : ℕ := Nat.log 2 m
  set ε₂ : ℝ := 4 * qδ ^ (Nat.log 2 K_thr / 100)
  have hε₂_nonneg : 0 ≤ ε₂ := by positivity
  have hstage : ∀ j : ℕ, ∀ t : ℕ, t + j * (K_thr + 4) ≤ m / 100 →
      ∀ ξ : ZMod (3 ^ (m - t)), ¬ 3 ∣ ξ.val →
        F (m - t) ξ ≤ (ρ ^ j + ε₂) * M₃ (m / 10) := by
    intro j
    induction j with
    | zero =>
      intro t ht ξ hξ
      have h1 : F (m - t) ξ ≤ M₃ (m / 10) :=
        (F_le_M₃ (by omega) hξ).trans (M₃_antitone (by omega))
      have h2 : M₃ (m / 10) ≤ (ρ ^ 0 + ε₂) * M₃ (m / 10) := by
        rw [pow_zero]; nlinarith [M₃_nonneg (m / 10), hε₂_nonneg]
      exact h1.trans h2
    | succ j ih =>
      intro t ht ξ hξ
      have hm'_lo : 99 * m / 100 ≤ m - t := by omega
      have hm'_hi : m - t ≤ m := Nat.sub_le m t
      by_cases hfar : isFar (m - t) ξ
      · have hsub0 : F (m - t) ξ ≤ (1 - δ₃) * ((ρ ^ j + ε₂) * M₃ (m / 10)) :=
          F_two_step_far_le_sub (by omega) hξ hfar (fun η hη => by
            have hsub : m - t - 2 = m - (t + 2) := by omega
            have ht2 : t + 2 + j * (K_thr + 4) ≤ m / 100 := by nlinarith
            have hih := ih (t + 2) ht2
            rw [← hsub] at hih
            exact hih η hη)
        have hle : (1 - δ₃) * ((ρ ^ j + ε₂) * M₃ (m / 10)) ≤ (ρ ^ (j + 1) + ε₂) * M₃ (m / 10) := by
          have h1 : 1 - δ₃ ≤ ρ := by dsimp only [ρ]; linarith [δ₃_pos]
          have h2 : ρ * (ρ ^ j + ε₂) ≤ ρ ^ (j + 1) + ε₂ := by
            rw [pow_succ']; nlinarith [hρ_lt1, hε₂_nonneg]
          have h3 : (1 - δ₃) * (ρ ^ j + ε₂) ≤ ρ * (ρ ^ j + ε₂) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h3.trans h2) (M₃_nonneg (m / 10))
        exact hsub0.trans hle
      · obtain ⟨u, hu0, hu12, huy⟩ := signed_rep_of_not_isFar (by omega) hξ hfar
        set K : ℕ := u.natAbs.factorization 2
        by_cases hK : K ≤ K_thr
        · have hm'_ge : K + 4 ≤ m - t := by
            have hK4 : K_thr + 4 ≤ m / 100 := by
              have : 1 * (K_thr + 4) ≤ (j + 1) * (K_thr + 4) := Nat.mul_le_mul_right _ (by omega)
              omega
            omega
          have hsub1 : F (m - t) ξ ≤ ρ * ((ρ ^ j + ε₂) * M₃ (m / 10)) :=
            lemma_subcase1 K (m - t) hm'_ge ξ hξ u hu0 hu12 huy rfl ((ρ ^ j + ε₂) * M₃ (m / 10))
              (mul_nonneg (by positivity) (M₃_nonneg (m / 10)))
              (fun n hn1 hn2 η hη => by
                set t' := m - n
                have ht'eq : m - t' = n := by dsimp only [t']; omega
                have hstep_le : t' ≤ t + (K_thr + 4) := by dsimp only [t'] at *; omega
                have hih := ih t' (by nlinarith)
                rw [ht'eq] at hih
                exact hih η hη)
          have hle : ρ * ((ρ ^ j + ε₂) * M₃ (m / 10)) ≤ (ρ ^ (j + 1) + ε₂) * M₃ (m / 10) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (M₃_nonneg (m / 10))
            rw [pow_succ']; nlinarith [hρ_lt1, hε₂_nonneg]
          exact hsub1.trans hle
        · push Not at hK
          have hsub2 := lemma_subcase2 hm hm'_lo hm'_hi hξ hu0 hu12 huy rfl hK
          have hlog_mono : Nat.log 2 K_thr / 100 ≤ Nat.log 2 K / 100 :=
            Nat.div_le_div_right (Nat.log_mono_right hK.le)
          have hpow_le : qδ ^ (Nat.log 2 K / 100) ≤ qδ ^ (Nat.log 2 K_thr / 100) :=
            pow_le_pow_of_le_one hqδ_pos.le hqδ_lt1.le hlog_mono
          have h1 : 4 * qδ ^ (Nat.log 2 K / 100) * M₃ (m / 10) ≤ ε₂ * M₃ (m / 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (M₃_nonneg (m / 10))
          have h2 : ε₂ * M₃ (m / 10) ≤ (ρ ^ (j + 1) + ε₂) * M₃ (m / 10) :=
            mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le (j + 1)]) (M₃_nonneg (m / 10))
          exact hsub2.trans (h1.trans h2)
  have hJ_depth : 0 + J * (K_thr + 4) ≤ m / 100 := by
    set b : ℕ := Nat.log 2 m
    have hb_ge : 1000 ≤ b := hm
    have h2b_le : 2 ^ b ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hm_lt : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have hKthr_le : K_thr ≤ 2 ^ (b / 4 + 2) := by
      have hs1 : Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := by
        refine (Nat.sqrt_lt'.mpr ?_).le
        calc m < 2 ^ (b + 1) := hm_lt
          _ ≤ 2 ^ (2 * (b / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ (b / 2 + 1)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega
      have hs2 : Nat.sqrt (Nat.sqrt m) ≤ 2 ^ (b / 4 + 2) := by
        refine (Nat.sqrt_lt'.mpr ?_).le
        calc Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := hs1
          _ < 2 ^ (b / 2 + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          _ ≤ 2 ^ (2 * (b / 4 + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ (b / 4 + 2)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega
      exact hs2
    have hb_le : b ≤ 2 ^ (b / 2) := nat_le_two_pow_half b (by omega)
    have h4_le : 4 ≤ 2 ^ (b / 4 + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (b / 4 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : b * (K_thr + 4) ≤ 2 ^ (b / 2 + b / 4 + 3) := by
      calc b * (K_thr + 4) ≤ 2 ^ (b / 2) * (2 ^ (b / 4 + 2) + 2 ^ (b / 4 + 2)) :=
            Nat.mul_le_mul hb_le (by omega)
        _ = 2 ^ (b / 2) * (2 * 2 ^ (b / 4 + 2)) := by ring
        _ = 2 ^ (b / 2 + b / 4 + 3) := by rw [← pow_succ', ← pow_add]; ring_nf
    have hgap : 2 ^ (b / 2 + b / 4 + 3) * 100 + 100 ≤ 2 ^ b := by
      have h1 : 2 ^ (b / 2 + b / 4 + 3) * 100 + 100 ≤ 2 ^ (b / 2 + b / 4 + 3) * 2 ^ 8 := by
        have hpos : 1 ≤ 2 ^ (b / 2 + b / 4 + 3) := Nat.one_le_pow _ 2 (by decide)
        nlinarith
      exact h1.trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hbJ : b = J := rfl
    rw [← hbJ]
    omega
  -- Apply `hstage J 0` to every primitive `ξ`
  refine M₃_le_of_forall (by omega) (fun ξ hξ => ?_)
  have hJ_bound : F m ξ ≤ (ρ ^ J + ε₂) * M₃ (m / 10) := by
    have := hstage J 0 hJ_depth (cast (by simp) ξ) (by simpa using hξ)
    simpa using this
  -- Compare `ρ ^ J + ε₂` against `C₁ * exp(-c_star * log m)`
  have hlogm_le : Real.log (m : ℝ) / Real.log 2 ≤ (J : ℝ) + 1 := by
    rw [div_le_iff₀ hlog2_pos]
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ (J + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < m)) hm_lt
    rw [Real.log_pow] at h1
    push_cast at h1; linarith
  have hlogKthr_ge : J ≤ 4 * Nat.log 2 K_thr + 4 := by
    have h1 : m < (K_thr + 1) ^ 4 := by
      have hs1 : m < (Nat.sqrt m + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt m
      have hs2 : Nat.sqrt m + 1 ≤ (K_thr + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
      calc m < (Nat.sqrt m + 1) ^ 2 := hs1
        _ ≤ ((K_thr + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs2 2
        _ = (K_thr + 1) ^ 4 := by rw [← pow_mul]
    have h2 : K_thr + 1 ≤ 2 ^ (Nat.log 2 K_thr + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) K_thr
    have h3 : 2 ^ J < 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by
      calc 2 ^ J ≤ m := Nat.pow_log_le_self 2 (by omega)
        _ < (K_thr + 1) ^ 4 := h1
        _ ≤ (2 ^ (Nat.log 2 K_thr + 1)) ^ 4 := Nat.pow_le_pow_left h2 4
        _ = 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by rw [← pow_mul, mul_comm]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    omega
  have hexp_ge : Real.log (m : ℝ) / (500 * Real.log 2) ≤ ((Nat.log 2 K_thr / 100 : ℕ) : ℝ) + 2 := by
    have hJ_real : (J : ℝ) ≤ 4 * (Nat.log 2 K_thr : ℝ) + 4 := by exact_mod_cast hlogKthr_ge
    have hdiv_real : (Nat.log 2 K_thr : ℝ) ≤ 100 * ((Nat.log 2 K_thr / 100 : ℕ) : ℝ) + 100 := by
      have : Nat.log 2 K_thr ≤ 100 * (Nat.log 2 K_thr / 100) + 100 := by omega
      exact_mod_cast this
    have h500 : Real.log (m : ℝ) / (500 * Real.log 2) = (Real.log (m : ℝ) / Real.log 2) / 500 := by ring
    linarith
  have hρ_exp : ρ ^ (Nat.log 2 K_thr / 100) ≤ ρ⁻¹ ^ 2 * Real.exp (-c_star * Real.log (m : ℝ)) := by
    have hrhs : Real.exp (-c_star * Real.log (m : ℝ)) =
        Real.exp ((Real.log (m : ℝ) / (500 * Real.log 2)) * Real.log ρ) := by
      congr 1; dsimp only [c_star]; ring
    rw [hrhs]
    have hlhs : ρ ^ (Nat.log 2 K_thr / 100) = Real.exp (((Nat.log 2 K_thr / 100 : ℕ) : ℝ) * Real.log ρ) := by
      rw [Real.exp_nat_mul, Real.exp_log hρ_pos]
    have hinv2 : ρ⁻¹ ^ 2 = Real.exp (-2 * Real.log ρ) := by
      rw [inv_pow, show (-2 : ℝ) * Real.log ρ = -((2 : ℕ) * Real.log ρ) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hρ_pos]
    rw [hlhs, hinv2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hρJ_le : ρ ^ J ≤ ρ ^ (Nat.log 2 K_thr / 100) := by
    have hle : Nat.log 2 K_thr / 100 ≤ J := by
      have hK_le : K_thr ≤ m := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
      have := Nat.log_mono_right (b := 2) hK_le
      omega
    exact pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hle
  have hε₂_le : ε₂ ≤ 4 * ρ ^ (Nat.log 2 K_thr / 100) := by
    dsimp only [ε₂]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqδ_pos.le hqδ_le_ρ _) (by norm_num)
  have htot : ρ ^ J + ε₂ ≤ C₁ * Real.exp (-c_star * Real.log (m : ℝ)) := by
    dsimp only [C₁]; linarith
  exact hJ_bound.trans (mul_le_mul_of_nonneg_right htot (M₃_nonneg (m / 10)))

/-- **Theorem 1A (Elementary Zero-Tao Quasi-Polynomial 3-Adic Fourier Decay):**
There exist explicit positive constants `C, c > 0` such that for every `m ≥ 2` and every
primitive frequency `ξ : ZMod (3^m)` (`¬ 3 ∣ ξ.val`),
`‖syrHat3 m ξ‖ ≤ C * exp(-c * (log m)^2)`. -/
theorem theorem_zero_tao_quasipoly_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ m : ℕ, 2 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ 3 ∣ ξ.val →
        ‖syrHat3 m ξ‖ ≤ C * Real.exp (-c * (Real.log (m : ℝ)) ^ 2) := by
  obtain ⟨C₁, c_star, hC₁, hc_star, hblock⟩ := block_contraction
  set c₁ : ℝ := c_star / 2
  have hc₁ : 0 < c₁ := half_pos hc_star
  -- Choose `M₀ ≥ max (2^1000) 20` using existential `N₁ > 2^1000` (avoiding literal numeral reduction)
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 1000 ≤ Nat.log 2 N₁ :=
    ⟨2 ^ 1000, by rw [Nat.log_pow (by decide : 1 < 2)]⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log (max C₁ 1) / c₁))
  set M₀ : ℕ := max (max N₁ 20) N₀
  have hM₀_log : 1000 ≤ Nat.log 2 M₀ := hN₁.trans (Nat.log_mono_right ((le_max_left _ _).trans (le_max_left _ _)))
  have hM₀_20 : 20 ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hM₀_N₀ : N₀ ≤ M₀ := le_max_right _ _
  have hpure : ∀ m : ℕ, M₀ ≤ m → M₃ m ≤ Real.exp (-c₁ * Real.log (m : ℝ)) * M₃ (m / 10) := by
    intro m hm
    have hb := hblock m (hM₀_log.trans (Nat.log_mono_right hm))
    have hC_kill : C₁ * Real.exp (-c₁ * Real.log (m : ℝ)) ≤ 1 := by
      have hm_gt : Real.exp (Real.log (max C₁ 1) / c₁) < (m : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast (hM₀_N₀.trans hm))
      have hlog_gt : Real.log (max C₁ 1) / c₁ < Real.log (m : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hm_gt
        rwa [Real.log_exp] at this
      have hmul : Real.log (max C₁ 1) < c₁ * Real.log (m : ℝ) := by
        have := (div_lt_iff₀ hc₁).mp hlog_gt; linarith
      have hexp : max C₁ 1 ≤ Real.exp (c₁ * Real.log (m : ℝ)) := by
        have h := Real.exp_le_exp.mpr hmul.le
        rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1))] at h
      have hC_le : C₁ ≤ Real.exp (c₁ * Real.log (m : ℝ)) := (le_max_left C₁ 1).trans hexp
      have h1 := mul_le_mul_of_nonneg_right hC_le (Real.exp_pos (-c₁ * Real.log (m : ℝ))).le
      rw [← Real.exp_add, show c₁ * Real.log (m : ℝ) + -c₁ * Real.log (m : ℝ) = 0 by ring,
        Real.exp_zero] at h1
      exact h1
    have hsplit_exp : C₁ * Real.exp (-c_star * Real.log (m : ℝ)) =
        (C₁ * Real.exp (-c₁ * Real.log (m : ℝ))) * Real.exp (-c₁ * Real.log (m : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [c₁]; ring
    rw [hsplit_exp] at hb
    calc M₃ m ≤ (C₁ * Real.exp (-c₁ * Real.log (m : ℝ))) * Real.exp (-c₁ * Real.log (m : ℝ)) * M₃ (m / 10) := hb
      _ ≤ 1 * Real.exp (-c₁ * Real.log (m : ℝ)) * M₃ (m / 10) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_kill (Real.exp_pos _).le) (M₃_nonneg _)
      _ = Real.exp (-c₁ * Real.log (m : ℝ)) * M₃ (m / 10) := by rw [one_mul]
  -- Strong induction on `m ≥ 2`!
  set a : ℝ := Real.log 20
  have ha_pos : 0 < a := Real.log_pos (by norm_num)
  set c_qp : ℝ := c₁ / (2 * a)
  have hc_qp : 0 < c_qp := div_pos hc₁ (by positivity)
  set C : ℝ := Real.exp (c_qp * (Real.log (M₀ : ℝ)) ^ 2)
  have hC_pos : 0 < C := Real.exp_pos _
  have hM₃_bound : ∀ m : ℕ, 2 ≤ m → M₃ m ≤ C * Real.exp (-c_qp * (Real.log (m : ℝ)) ^ 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm2
      by_cases hbig : M₀ ≤ m
      · have hm'_ge2 : 2 ≤ m / 10 := by omega
        have hm'_lt : m / 10 < m := Nat.div_lt_self (by omega) (by decide)
        have hih := ih (m / 10) hm'_lt hm'_ge2
        have hstep := hpure m hbig
        have hlog_ge : Real.log (m : ℝ) - a ≤ Real.log ((m / 10 : ℕ) : ℝ) := by
          have hm20 : (m : ℝ) / 20 ≤ ((m / 10 : ℕ) : ℝ) := by
            have : m ≤ 20 * (m / 10) := by omega
            have hr : (m : ℝ) ≤ 20 * ((m / 10 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have h1 := Real.log_le_log (by positivity) hm20
          rwa [Real.log_div hm_pos.ne' (by norm_num)] at h1
        have hdiff_nonneg : 0 ≤ Real.log (m : ℝ) - a := by
          have h20_le : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hM₀_20.trans hbig)
          have := Real.log_le_log (by norm_num) h20_le
          dsimp only [a]; linarith
        have hsq_le : (Real.log (m : ℝ) - a) ^ 2 ≤ (Real.log ((m / 10 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hdiff_nonneg hlog_ge 2
        have hexp_le : -c₁ * Real.log (m : ℝ) + -c_qp * (Real.log ((m / 10 : ℕ) : ℝ)) ^ 2 ≤
            -c_qp * (Real.log (m : ℝ)) ^ 2 := by
          have h2a : 2 * a * c_qp = c₁ := by dsimp only [c_qp]; field_simp
          nlinarith [sq_nonneg a]
        calc M₃ m ≤ Real.exp (-c₁ * Real.log (m : ℝ)) * M₃ (m / 10) := hstep
          _ ≤ Real.exp (-c₁ * Real.log (m : ℝ)) * (C * Real.exp (-c_qp * (Real.log ((m / 10 : ℕ) : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = C * Real.exp (-c₁ * Real.log (m : ℝ) + -c_qp * (Real.log ((m / 10 : ℕ) : ℝ)) ^ 2) := by
              rw [Real.exp_add]; ring
          _ ≤ C * Real.exp (-c_qp * (Real.log (m : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_pos.le
      · push Not at hbig
        have hlog_le : Real.log (m : ℝ) ≤ Real.log (M₀ : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hbig.le)
        have hlog_nonneg : 0 ≤ Real.log (m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have hsq : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (M₀ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nonneg hlog_le 2
        have hge1 : 1 ≤ C * Real.exp (-c_qp * (Real.log (m : ℝ)) ^ 2) := by
          dsimp only [C]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        exact (M₃_le_one m).trans hge1
  refine ⟨C, c_qp, hC_pos, hc_qp, fun m hm ξ hξ => (F_le_M₃ (by omega) hξ).trans (hM₃_bound m hm)⟩

/-- Immediate super-polynomial corollary of `theorem_zero_tao_quasipoly_fourier_decay`. -/
theorem theorem_zero_tao_superpoly_fourier_decay :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ 3 ∣ ξ.val →
        ‖syrHat3 m ξ‖ ≤ C / (m : ℝ) ^ A := by
  obtain ⟨C₀, c, hC₀, hc, hqp⟩ := theorem_zero_tao_quasipoly_fourier_decay
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((A : ℝ) / c))
  set M : ℕ := max N 2
  set C : ℝ := max C₀ ((M : ℝ) ^ A)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC_pos, fun m hm ξ hξ => ?_⟩
  by_cases hbig : M ≤ m
  · have hm2 : 2 ≤ m := (le_max_right N 2).trans hbig
    have h1 := hqp m hm2 ξ hξ
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_gt : (A : ℝ) / c < Real.log (m : ℝ) := by
      have hm_gt : Real.exp ((A : ℝ) / c) < (m : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast ((le_max_left N 2).trans hbig))
      have := Real.log_lt_log (Real.exp_pos _) hm_gt
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hexp_le : -c * (Real.log (m : ℝ)) ^ 2 ≤ -((A : ℝ) * Real.log (m : ℝ)) := by
      have hAc : (A : ℝ) < c * Real.log (m : ℝ) := by
        have := (div_lt_iff₀ hc).mp hlog_gt; linarith
      nlinarith
    have hpow_eq : Real.exp (-((A : ℝ) * Real.log (m : ℝ))) = ((m : ℝ) ^ A)⁻¹ := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
    calc ‖syrHat3 m ξ‖ ≤ C₀ * Real.exp (-c * (Real.log (m : ℝ)) ^ 2) := h1
      _ ≤ C * Real.exp (-((A : ℝ) * Real.log (m : ℝ))) :=
          mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hC_pos.le
      _ = C / (m : ℝ) ^ A := by rw [hpow_eq, div_eq_mul_inv]
  · push Not at hbig
    have hm_le : (m : ℝ) ^ A ≤ (M : ℝ) ^ A :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hbig.le) A
    have hge1 : 1 ≤ C / (m : ℝ) ^ A := by
      rw [one_le_div (by exact_mod_cast (by positivity : 0 < m ^ A))]
      exact hm_le.trans (le_max_right _ _)
    exact (norm_syrHat3_le_one m ξ).trans hge1

/-! ## Section 6: Per-Sum Plancherel Bridge Discharging `TaoProp114All` & `TaoProp114` -/

/-- Prefix residue `wordC u * 2^{-wordSum u}` embedded in `ZMod (3^N)` for a length-`r` word `u`. -/
def wordYAt (N r : ℕ) (u : Fin r → ℕ) : ZMod (3 ^ N) :=
  (wordC u : ZMod (3 ^ N)) * (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ wordSum u

private theorem proj3_wordYAt {N s : ℕ} (h : s ≤ N) (v : Fin s → ℕ) :
    proj3 h (wordYAt N s v) = wordY s v := by
  unfold wordYAt wordY
  rw [map_mul, map_natCast, map_pow, proj3_syrInvTwo]

private theorem wordY_append_decomp (r s : ℕ) (u : Fin r → ℕ) (v : Fin s → ℕ) :
    wordY (r + s) (Fin.append u v) =
      wordYAt (r + s) r u +
        (3 : ZMod (3 ^ (r + s))) ^ r *
          ((Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum u *
            wordYAt (r + s) s v) := by
  unfold wordY wordYAt
  rw [wordC_append, wordSum_append,
    pow_add (Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) (wordSum u) (wordSum v)]
  push_cast
  have hc := pow_two_mul_pow_syrInvTwo_zmod (r + s) (wordSum v)
  calc ((2 : ZMod (3 ^ (r + s))) ^ wordSum v * (wordC u : ZMod (3 ^ (r + s))) +
        (3 : ZMod (3 ^ (r + s))) ^ r * (wordC v : ZMod (3 ^ (r + s)))) *
        ((Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum u *
         (Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum v)
      = ((2 : ZMod (3 ^ (r + s))) ^ wordSum v *
          (Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum v) *
          ((wordC u : ZMod (3 ^ (r + s))) *
            (Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum u) +
        (3 : ZMod (3 ^ (r + s))) ^ r *
          ((Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum u *
            ((wordC v : ZMod (3 ^ (r + s))) *
              (Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum v)) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Exact character reduction `e3 (r + s) (3^r * z) = e3 s (proj3 z)`. -/
private theorem e3_three_pow_mul (r s : ℕ) (z : ZMod (3 ^ (r + s))) :
    e3 (r + s) ((3 : ZMod (3 ^ (r + s))) ^ r * z) = e3 s (proj3 (by omega : s ≤ r + s) z) := by
  unfold e3
  have hval : ((3 : ZMod (3 ^ (r + s))) ^ r * z).val = 3 ^ r * (proj3 (by omega : s ≤ r + s) z).val := by
    have hproj : (proj3 (by omega : s ≤ r + s) z).val = z.val % 3 ^ s := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast, ZMod.val_natCast]
    have hmul : ((3 : ZMod (3 ^ (r + s))) ^ r * z).val = (3 ^ r * z.val) % 3 ^ (r + s) := by
      have hz : (3 : ZMod (3 ^ (r + s))) ^ r * z = ((3 ^ r * z.val : ℕ) : ZMod (3 ^ (r + s))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        push_cast; rfl
      rw [hz, ZMod.val_natCast]
    rw [hmul, hproj]
    set a : ℕ := z.val
    rw [pow_add, Nat.mul_mod_mul_left]
  rw [hval]
  congr 1
  set v : ℕ := (proj3 (by omega : s ≤ r + s) z).val
  push_cast
  rw [pow_add (3 : ℝ) r s]
  have h3r : (3 : ℝ) ^ r ≠ 0 := by positivity
  field_simp

/-- Exact character factorization for concatenated words `(u, v)` with fixed prefix sum `wordSum u = A`. -/
private theorem e3_mul_wordY_append (r s : ℕ) (ξ : ZMod (3 ^ (r + s)))
    (u : Fin r → ℕ) (v : Fin s → ℕ) :
    e3 (r + s) (ξ * wordY (r + s) (Fin.append u v)) =
      e3 (r + s) (ξ * wordYAt (r + s) r u) *
        e3 s (shiftFreq s (by omega) ξ (wordSum u) * wordY s v) := by
  rw [wordY_append_decomp, mul_add, e3_add]
  congr 1
  have hre : ξ * ((3 : ZMod (3 ^ (r + s))) ^ r *
      ((Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum u * wordYAt (r + s) s v)) =
      (3 : ZMod (3 ^ (r + s))) ^ r *
      (ξ * (Collatz.Theory.syrInvTwo (r + s) : ZMod (3 ^ (r + s))) ^ wordSum u * wordYAt (r + s) s v) := by
    ring
  rw [hre, e3_three_pow_mul]
  congr 1
  rw [map_mul, map_mul, map_pow, proj3_syrInvTwo, proj3_wordYAt]
  rfl

/-- Exact equality `eReal ((ξ.val * a.val : ℕ) / 3^N) = e3 N (ξ * a)`. -/
private theorem eReal_mul_eq_e3 (N : ℕ) (ξ a : ZMod (3 ^ N)) :
    eReal (((ξ.val * a.val : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) = e3 N (ξ * a) := by
  have h1 : ((ξ.val * a.val : ℕ) : ZMod (3 ^ N)) = ξ * a := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 := e3_natCast N (ξ.val * a.val)
  rw [h1] at h2
  simpa [Nat.cast_pow] using h2.symm

/-- Exact fiber cardinality for `ZMod.cast : ZMod (3^n) → ZMod (3^m)` (`m ≤ n`). -/
private theorem card_cast_fiber_three {m n : ℕ} (hmn : m ≤ n) (y : ZMod (3 ^ m)) :
    (Finset.univ.filter (fun x : ZMod (3 ^ n) => (ZMod.cast x : ZMod (3 ^ m)) = y)).card =
      3 ^ (n - m) := by
  let f : ℕ → ZMod (3 ^ n) := fun q => ((y.val + q * 3 ^ m : ℕ) : ZMod (3 ^ n))
  have hpow : 3 ^ m * 3 ^ (n - m) = 3 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
  have hy_lt : y.val < 3 ^ m := ZMod.val_lt y
  have hproj_iff : ∀ x : ZMod (3 ^ n), (ZMod.cast x : ZMod (3 ^ m)) = y ↔ x.val % 3 ^ m = y.val := by
    intro x
    rw [← proj3_eq_cast hmn]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at hv
    · intro h
      apply ZMod.val_injective (3 ^ m)
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast, h]
  have hbij : (Finset.univ.filter (fun x : ZMod (3 ^ n) => (ZMod.cast x : ZMod (3 ^ m)) = y)).card =
      (Finset.range (3 ^ (n - m))).card := by
    symm
    refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
    · intro q hq
      have hq' : q < 3 ^ (n - m) := Finset.mem_range.mp hq
      have hlt : y.val + q * 3 ^ m < 3 ^ n := by nlinarith
      rw [Finset.mem_filter, hproj_iff]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' : q₁ < 3 ^ (n - m) := Finset.mem_range.mp hq₁
      have hq₂' : q₂ < 3 ^ (n - m) := Finset.mem_range.mp hq₂
      have hlt₁ : y.val + q₁ * 3 ^ m < 3 ^ n := by nlinarith
      have hlt₂ : y.val + q₂ * 3 ^ m < 3 ^ n := by nlinarith
      have hv := congrArg ZMod.val heq
      dsimp only [f] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hv
      have h3m_pos : 0 < 3 ^ m := by positivity
      exact Nat.eq_of_mul_eq_mul_right h3m_pos (by omega)
    · intro x hx
      have hmod : x.val % 3 ^ m = y.val := (hproj_iff x).mp (Finset.mem_filter.mp hx).2
      have hq_lt : x.val / 3 ^ m < 3 ^ (n - m) := by
        have hx_lt : x.val < 3 ^ m * 3 ^ (n - m) := by rw [hpow]; exact ZMod.val_lt x
        exact Nat.div_lt_of_lt_mul hx_lt
      refine ⟨x.val / 3 ^ m, Finset.mem_range.mpr hq_lt, ?_⟩
      dsimp only [f]
      apply ZMod.val_injective (3 ^ n)
      have hdiv : y.val + x.val / 3 ^ m * 3 ^ m = x.val := by
        rw [← hmod, mul_comm]; exact Nat.mod_add_div x.val (3 ^ m)
      rw [hdiv, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  rw [hbij, Finset.card_range]

/-- Pullback average invariance under `ZMod.cast : ZMod (3^n) → ZMod (3^m)` (`m ≤ n`). -/
private theorem avg_pullback_three {m n : ℕ} (hmn : m ≤ n) (f : ZMod (3 ^ m) → ℝ) :
    ((3 : ℝ) ^ n)⁻¹ * ∑ x : ZMod (3 ^ n), f (ZMod.cast x) =
      ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), f y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun x : ZMod (3 ^ n) => (ZMod.cast x : ZMod (3 ^ m))) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ y : ZMod (3 ^ m),
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ n) => (ZMod.cast x : ZMod (3 ^ m)) = y),
        f (ZMod.cast x) = (3 : ℝ) ^ (n - m) * f y := by
    intro y
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, card_cast_fiber_three hmn y, nsmul_eq_mul]
    push_cast; rfl
  simp_rw [hfib, ← Finset.mul_sum]
  have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ m * (3 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow]
  have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
  have h3nm : (3 : ℝ) ^ (n - m) ≠ 0 := by positivity
  field_simp

/-- Character orthogonality over a single 3-element fiber of `ZMod.cast : ZMod (3^(m+1)) → ZMod (3^m)`:
for any primitive `ξ : ZMod (3^(m+1))` (`¬ 3 ∣ ξ.val`), the fiber character sum vanishes identically. -/
private theorem fiber_char_sum_eq_zero (m : ℕ) {ξ : ZMod (3 ^ (m + 1))} (hξ : ¬ 3 ∣ ξ.val)
    (y : ZMod (3 ^ m)) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y),
      e3 (m + 1) (ξ * x) = 0 := by
  let f : ℕ → ZMod (3 ^ (m + 1)) := fun q => ((y.val + q * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  have hy_lt : y.val < 3 ^ m := ZMod.val_lt y
  have hproj_iff : ∀ x : ZMod (3 ^ (m + 1)),
      (ZMod.cast x : ZMod (3 ^ m)) = y ↔ x.val % 3 ^ m = y.val := by
    intro x
    rw [← proj3_eq_cast (Nat.le_succ m)]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at hv
    · intro h
      apply ZMod.val_injective (3 ^ m)
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast, h]
  have hsum_range : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y),
        e3 (m + 1) (ξ * x) =
      ∑ q ∈ Finset.range 3, e3 (m + 1) (ξ * f q) := by
    symm
    refine Finset.sum_bij (fun q _ => f q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      have hq' : q < 3 := Finset.mem_range.mp hq
      have hlt : y.val + q * 3 ^ m < 3 ^ (m + 1) := by rw [pow_succ]; nlinarith
      rw [Finset.mem_filter, hproj_iff]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' : q₁ < 3 := Finset.mem_range.mp hq₁
      have hq₂' : q₂ < 3 := Finset.mem_range.mp hq₂
      have hlt₁ : y.val + q₁ * 3 ^ m < 3 ^ (m + 1) := by rw [pow_succ]; nlinarith
      have hlt₂ : y.val + q₂ * 3 ^ m < 3 ^ (m + 1) := by rw [pow_succ]; nlinarith
      have hv := congrArg ZMod.val heq
      dsimp only [f] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hv
      have h3m_pos : 0 < 3 ^ m := by positivity
      exact Nat.eq_of_mul_eq_mul_right h3m_pos (by omega)
    · intro x hx
      have hmod : x.val % 3 ^ m = y.val := (hproj_iff x).mp (Finset.mem_filter.mp hx).2
      have hq_lt : x.val / 3 ^ m < 3 := by
        have hx_lt : x.val < 3 ^ m * 3 := by rw [← pow_succ]; exact ZMod.val_lt x
        exact Nat.div_lt_of_lt_mul hx_lt
      refine ⟨x.val / 3 ^ m, Finset.mem_range.mpr hq_lt, ?_⟩
      dsimp only [f]
      apply ZMod.val_injective (3 ^ (m + 1))
      have hdiv : y.val + x.val / 3 ^ m * 3 ^ m = x.val := by
        rw [← hmod, mul_comm]; exact Nat.mod_add_div x.val (3 ^ m)
      rw [hdiv, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  rw [hsum_range]
  set ω : ℂ := eReal ((ξ.val : ℝ) / 3)
  have hterm : ∀ q : ℕ, e3 (m + 1) (ξ * f q) = e3 (m + 1) (ξ * (y.val : ZMod (3 ^ (m + 1)))) * ω ^ q := by
    intro q
    dsimp only [f]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, e3_add]
    congr 1
    have hre : ξ * ((q : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m) =
        ((ξ.val * q * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hre, e3_natCast]
    dsimp only [ω, eReal]
    rw [← Complex.exp_nat_mul]
    congr 1
    set k : ℕ := ξ.val
    push_cast
    rw [pow_succ (3 : ℂ) m]
    have h3m : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp
  simp_rw [hterm, ← Finset.mul_sum]
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    dsimp only [ω, eReal] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hEqC : ((ξ.val : ℝ) / 3 : ℂ) = (k : ℂ) := by
      have hmul : 2 * (Real.pi : ℂ) * Complex.I * ((ξ.val : ℝ) / 3 : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
        calc 2 * (Real.pi : ℂ) * Complex.I * ((ξ.val : ℝ) / 3 : ℂ)
            = 2 * ↑Real.pi * Complex.I * ↑((ξ.val : ℝ) / 3) := by push_cast; ring
          _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hmul
    have hEqR : (ξ.val : ℝ) / 3 = (k : ℝ) := by
      have := congrArg Complex.re hEqC
      simpa using this
    have hEqZ : (ξ.val : ℤ) = 3 * k := by
      have hr : (ξ.val : ℝ) = 3 * (k : ℝ) := by linarith
      exact_mod_cast hr
    have hk0 : 0 ≤ k := by omega
    refine hξ ⟨k.toNat, ?_⟩
    omega
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω, eReal]
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (((ξ.val : ℝ) / 3 : ℝ) : ℂ)) =
        (ξ.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_eq_one_iff]
    exact ⟨(ξ.val : ℤ), by push_cast; ring⟩
  rw [geom_sum_eq hω_ne1, hω3, sub_self, zero_div, mul_zero]

/-- Prefix-sliced level-`(r + s)` density with prefix sum `wordSum u = A`. -/
private noncomputable def hPrefSlice (r s A : ℕ) (x : ZMod (3 ^ (r + s))) : ℝ :=
  (3 : ℝ) ^ (r + s) *
    ∑ u ∈ sumWords r A, wordWeight u *
      ∑' v : Fin s → ℕ, if wordY (r + s) (Fin.append u v) = x then wordWeight v else 0

/-- Tail density for prefix words `u : Fin r → ℕ` with `wordSum u < A₀ ∨ A₁ < wordSum u`. -/
private noncomputable def hPrefTail (r s A₀ A₁ : ℕ) (x : ZMod (3 ^ (r + s))) : ℝ :=
  (3 : ℝ) ^ (r + s) *
    ∑' p : (Fin r → ℕ) × (Fin s → ℕ),
      if (wordSum p.1 < A₀ ∨ A₁ < wordSum p.1) ∧ wordY (r + s) (Fin.append p.1 p.2) = x
      then wordWeight p.1 * wordWeight p.2 else 0

/-- Exact prefix-sum decomposition of `h_m (r + s) x` into slices `A ∈ [A₀, A₁]` plus tails. -/
private theorem h_m_eq_sum_hPrefSlice_add_tail (r s A₀ A₁ : ℕ) (x : ZMod (3 ^ (r + s))) :
    h_m (r + s) x =
      (∑ A ∈ Finset.Icc A₀ A₁, hPrefSlice r s A x) + hPrefTail r s A₀ A₁ x := by
  unfold h_m hPrefSlice hPrefTail
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  let e := wordAppendEquiv r s
  rw [← e.tsum_eq]
  have hsumm_all : Summable (fun p : (Fin r → ℕ) × (Fin s → ℕ) =>
      if wordY (r + s) (Fin.append p.1 p.2) = x then wordWeight p.1 * wordWeight p.2 else 0) := by
    have hprod := summable_prod_mul (wordWeight (d := r)) (wordWeight (d := s))
      (summable_wordWeight r) (summable_wordWeight s) wordWeight_nonneg wordWeight_nonneg
    refine Summable.of_nonneg_of_le
      (fun p => by split_ifs; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _); exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _))
      hprod
  have hrew_all : (fun w : Fin (r + s) → ℕ => if wordY (r + s) w = x then wordWeight w else 0) ∘ e =
      fun p : (Fin r → ℕ) × (Fin s → ℕ) =>
        if wordY (r + s) (Fin.append p.1 p.2) = x then wordWeight p.1 * wordWeight p.2 else 0 := by
    ext ⟨u, v⟩; change (if wordY (r + s) (Fin.append u v) = x then wordWeight (Fin.append u v) else 0) = _
    rw [wordWeight_append]
  change ∑' p, ((fun w => if wordY (r + s) w = x then wordWeight w else 0) ∘ e) p = _
  rw [hrew_all]
  let fGood : (Fin r → ℕ) × (Fin s → ℕ) → ℝ := fun p =>
    if (A₀ ≤ wordSum p.1 ∧ wordSum p.1 ≤ A₁) ∧ wordY (r + s) (Fin.append p.1 p.2) = x
    then wordWeight p.1 * wordWeight p.2 else 0
  let fTail : (Fin r → ℕ) × (Fin s → ℕ) → ℝ := fun p =>
    if (wordSum p.1 < A₀ ∨ A₁ < wordSum p.1) ∧ wordY (r + s) (Fin.append p.1 p.2) = x
    then wordWeight p.1 * wordWeight p.2 else 0
  have hsplit : (fun p : (Fin r → ℕ) × (Fin s → ℕ) =>
      if wordY (r + s) (Fin.append p.1 p.2) = x then wordWeight p.1 * wordWeight p.2 else 0) =
      fun p => fGood p + fTail p := by
    ext p; dsimp only [fGood, fTail]
    by_cases hy : wordY (r + s) (Fin.append p.1 p.2) = x
    · by_cases hA : A₀ ≤ wordSum p.1 ∧ wordSum p.1 ≤ A₁
      · rw [ite_eq_left hy, ite_eq_left ⟨hA, hy⟩, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_left hy, ite_eq_right (fun h => hA h.1), ite_eq_left ⟨by omega, hy⟩, zero_add]
    · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2), ite_eq_right (fun h => hy h.2), add_zero]
  have hsGood : Summable fGood := Summable.of_nonneg_of_le
    (fun p => by dsimp only [fGood]; split_ifs; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _); exact le_rfl)
    (fun p => by
      dsimp only [fGood]; by_cases hy : wordY (r + s) (Fin.append p.1 p.2) = x
      · rw [ite_eq_left hy]; split_ifs; exact le_rfl; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _)
      · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)])
    hsumm_all
  have hsTail : Summable fTail := Summable.of_nonneg_of_le
    (fun p => by dsimp only [fTail]; split_ifs; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _); exact le_rfl)
    (fun p => by
      dsimp only [fTail]; by_cases hy : wordY (r + s) (Fin.append p.1 p.2) = x
      · rw [ite_eq_left hy]; split_ifs; exact le_rfl; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _)
      · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)])
    hsumm_all
  rw [hsplit, hsGood.tsum_add hsTail]
  congr 1
  -- Evaluate `∑' p, fGood p` as `∑ A ∈ Icc A₀ A₁, ∑ u ∈ sumWords r A, ...`
  rw [hsGood.tsum_prod]
  let box : Finset (Fin r → ℕ) := sumWordBox r A₁
  have hzero_out : ∀ u : Fin r → ℕ, u ∉ box → ∑' v : Fin s → ℕ, fGood (u, v) = 0 := by
    intro u hu
    have hgt : A₁ < wordSum u := by
      by_contra hle; push Not at hle
      exact hu (mem_sumWordBox_of_wordSum_le hle)
    calc ∑' v : Fin s → ℕ, fGood (u, v) = ∑' _ : Fin s → ℕ, (0 : ℝ) :=
          tsum_congr (fun v => by dsimp only [fGood]; exact ite_eq_right (fun h => by omega))
      _ = 0 := tsum_zero
  rw [tsum_eq_sum hzero_out]
  let boxGood : Finset (Fin r → ℕ) := box.filter (fun u => A₀ ≤ wordSum u ∧ wordSum u ≤ A₁)
  have hfilt : ∑ u ∈ box, ∑' v : Fin s → ℕ, fGood (u, v) =
      ∑ u ∈ boxGood, wordWeight u * ∑' v : Fin s → ℕ, if wordY (r + s) (Fin.append u v) = x then wordWeight v else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not box (fun u => A₀ ≤ wordSum u ∧ wordSum u ≤ A₁)]
    have hnot : ∑ u ∈ box.filter (fun u => ¬ (A₀ ≤ wordSum u ∧ wordSum u ≤ A₁)),
        ∑' v : Fin s → ℕ, fGood (u, v) = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      have hnu := (Finset.mem_filter.mp hu).2
      calc ∑' v : Fin s → ℕ, fGood (u, v) = ∑' _ : Fin s → ℕ, (0 : ℝ) :=
            tsum_congr (fun v => by dsimp only [fGood]; exact ite_eq_right (fun h => hnu h.1))
        _ = 0 := tsum_zero
    rw [hnot, add_zero]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hAu := (Finset.mem_filter.mp hu).2
    rw [← tsum_mul_left]
    refine tsum_congr (fun v => ?_)
    dsimp only [fGood]
    by_cases hy : wordY (r + s) (Fin.append u v) = x
    · rw [ite_eq_left ⟨hAu, hy⟩, ite_eq_left hy]
    · rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, mul_zero]
  rw [hfilt]
  rw [← Finset.sum_fiberwise_of_maps_to (s := boxGood) (t := Finset.Icc A₀ A₁) (g := wordSum)
    (fun u hu => Finset.mem_Icc.mpr (Finset.mem_filter.mp hu).2)]
  refine Finset.sum_congr rfl (fun A hA => Finset.sum_congr ?_ (fun _ _ => rfl))
  have hA1 : A ≤ A₁ := (Finset.mem_Icc.mp hA).2
  have hA0 : A₀ ≤ A := (Finset.mem_Icc.mp hA).1
  ext u
  simp only [boxGood, box, sumWords, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, _⟩, hS⟩; exact ⟨mem_sumWordBox_of_wordSum_le (by omega), hS⟩
  · rintro ⟨_, hS⟩; exact ⟨⟨mem_sumWordBox_of_wordSum_le (by omega), by omega, by omega⟩, hS⟩

/-- Exact `L¹` mass of `hPrefTail r s A₀ A₁` equals the prefix tail probability `P(S_r < A₀ ∨ A₁ < S_r)`. -/
private theorem l1_hPrefTail (r s A₀ A₁ : ℕ) :
    ((3 : ℝ) ^ (r + s))⁻¹ * ∑ x : ZMod (3 ^ (r + s)), hPrefTail r s A₀ A₁ x =
      ∑' u : Fin r → ℕ, if wordSum u < A₀ ∨ A₁ < wordSum u then wordWeight u else 0 := by
  unfold hPrefTail
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hprod := summable_prod_mul (wordWeight (d := r)) (wordWeight (d := s))
    (summable_wordWeight r) (summable_wordWeight s) wordWeight_nonneg wordWeight_nonneg
  have hsx : ∀ x : ZMod (3 ^ (r + s)), Summable (fun p : (Fin r → ℕ) × (Fin s → ℕ) =>
      if (wordSum p.1 < A₀ ∨ A₁ < wordSum p.1) ∧ wordY (r + s) (Fin.append p.1 p.2) = x
      then wordWeight p.1 * wordWeight p.2 else 0) := fun x =>
    Summable.of_nonneg_of_le
      (fun p => by split_ifs; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _); exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _))
      hprod
  rw [← Summable.tsum_finsetSum (fun x _ => hsx x)]
  have hinner : ∀ p : (Fin r → ℕ) × (Fin s → ℕ),
      (∑ x : ZMod (3 ^ (r + s)),
        if (wordSum p.1 < A₀ ∨ A₁ < wordSum p.1) ∧ wordY (r + s) (Fin.append p.1 p.2) = x
        then wordWeight p.1 * wordWeight p.2 else 0) =
      (if wordSum p.1 < A₀ ∨ A₁ < wordSum p.1 then wordWeight p.1 else 0) * wordWeight p.2 := by
    intro p
    rw [Finset.sum_eq_single (wordY (r + s) (Fin.append p.1 p.2))]
    · by_cases h : wordSum p.1 < A₀ ∨ A₁ < wordSum p.1
      · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hp => h hp.1), ite_eq_right h, zero_mul]
    · intro x _ hne; exact ite_eq_right (fun hp => hne hp.2.symm)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hinner]
  have hsu : Summable (fun u : Fin r → ℕ => if wordSum u < A₀ ∨ A₁ < wordSum u then wordWeight u else 0) :=
    Summable.of_nonneg_of_le
      (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
      (fun u => by split_ifs; exact le_rfl; exact wordWeight_nonneg u)
      (summable_wordWeight r)
  have hps := summable_prod_mul
    (fun u : Fin r → ℕ => if wordSum u < A₀ ∨ A₁ < wordSum u then wordWeight u else 0)
    (wordWeight (d := s)) hsu (summable_wordWeight s)
    (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl) wordWeight_nonneg
  rw [← hsu.tsum_mul_tsum (summable_wordWeight s) hps, tsum_wordWeight s, mul_one]

private theorem hPrefTail_nonneg (r s A₀ A₁ : ℕ) (x : ZMod (3 ^ (r + s))) :
    0 ≤ hPrefTail r s A₀ A₁ x :=
  mul_nonneg (by positivity) (tsum_nonneg (fun p => by
    split_ifs; exact mul_nonneg (wordWeight_nonneg _) (wordWeight_nonneg _); exact le_rfl))

/-- Exact 3-adic martingale fiber law for prefix-sliced densities `hPrefSlice r (s + 1) A`. -/
private theorem hPrefSlice_martingale_fiber (r s A : ℕ) (y : ZMod (3 ^ (r + s))) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (r + (s + 1))) =>
      (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
      hPrefSlice r (s + 1) A x = 3 * hPrefSlice r s A y := by
  unfold hPrefSlice
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hpow : (3 : ℝ) ^ (r + (s + 1)) = 3 * (3 : ℝ) ^ (r + s) := by
    rw [show r + (s + 1) = (r + s) + 1 by omega, pow_succ']
  rw [hpow, mul_assoc]
  congr 1; congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  have hsumm_x : ∀ x : ZMod (3 ^ (r + (s + 1))),
      Summable (fun v : Fin (s + 1) → ℕ =>
        if wordY (r + (s + 1)) (Fin.append u v) = x then wordWeight v else 0) := fun x =>
    Summable.of_nonneg_of_le
      (fun v => by split_ifs; exact wordWeight_nonneg v; exact le_rfl)
      (fun v => by split_ifs; exact le_rfl; exact wordWeight_nonneg v)
      (summable_wordWeight (s + 1))
  rw [← Summable.tsum_finsetSum (fun x _ => hsumm_x x)]
  have hcast_append : ∀ v : Fin (s + 1) → ℕ,
      (ZMod.cast (wordY (r + (s + 1)) (Fin.append u v)) : ZMod (3 ^ (r + s))) =
      wordY (r + s) (Fin.append u (fun i : Fin s => v (Fin.castSucc i))) := by
    intro v
    have hsnoc : Fin.append u v =
        Fin.snoc (Fin.append u (fun i : Fin s => v (Fin.castSucc i))) (v (Fin.last s)) := by
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]
        have hlt : (Fin.castAdd (s + 1) i).val < r + s := by simp; omega
        have hcast : Fin.castAdd (s + 1) i = Fin.castSucc (Fin.castAdd s i) := by ext; simp
        rw [hcast, Fin.snoc_castSucc, Fin.append_left]
      · rw [Fin.append_right]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hlast : Fin.natAdd r (Fin.last s) = Fin.last (r + s) := by ext; simp
          rw [hlast]; simp [Fin.snoc]
        · have hcs : Fin.natAdd r (Fin.castSucc j') = Fin.castSucc (Fin.natAdd r j') := by ext; simp
          rw [hcs, Fin.snoc_castSucc, Fin.append_right]
    have hcast_snoc := cast_wordY_snoc (r + s) (Fin.append u (fun i : Fin s => v (Fin.castSucc i))) (v (Fin.last s))
    have heq_n : r + (s + 1) = (r + s) + 1 := by omega
    -- Align `ZMod (3^(r+(s+1)))` with `ZMod (3^((r+s)+1))` via `wordY_eq_iff` / `proj3`
    have h1 : (ZMod.cast (wordY (r + (s + 1)) (Fin.append u v)) : ZMod (3 ^ (r + s))) =
        proj3 (by omega : r + s ≤ r + (s + 1)) (wordY (r + (s + 1)) (Fin.append u v)) :=
      (proj3_eq_cast (by omega) _).symm
    rw [h1]
    have hcongr : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h₁ : r + s ≤ n₁) (h₂ : r + s ≤ n₂)
        (w₁ : Fin n₁ → ℕ) (w₂ : Fin n₂ → ℕ),
        (∀ k : Fin n₁, w₁ k = w₂ (Fin.cast hn k)) →
        proj3 h₁ (wordY n₁ w₁) = proj3 h₂ (wordY n₂ w₂) := by
      intro n₁ n₂ hn h₁ h₂ w₁ w₂ hw; subst hn
      have : w₁ = w₂ := funext (fun k => hw k)
      subst this; rfl
    rw [hcongr heq_n (by omega) (Nat.le_succ (r + s)) (Fin.append u v)
      (Fin.snoc (Fin.append u (fun i : Fin s => v (Fin.castSucc i))) (v (Fin.last s)))
      (fun k => by
        have h' := congrFun hsnoc k
        simpa using h')]
    rw [proj3_eq_cast (Nat.le_succ (r + s))]
    exact hcast_snoc
  have hinner : ∀ v : Fin (s + 1) → ℕ,
      (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (r + (s + 1))) =>
          (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
        if wordY (r + (s + 1)) (Fin.append u v) = x then wordWeight v else 0) =
      if wordY (r + s) (Fin.append u (fun i : Fin s => v (Fin.castSucc i))) = y
      then wordWeight v else 0 := by
    intro v
    by_cases hhit : wordY (r + s) (Fin.append u (fun i : Fin s => v (Fin.castSucc i))) = y
    · rw [ite_eq_left hhit]
      rw [Finset.sum_eq_single (wordY (r + (s + 1)) (Fin.append u v))]
      · simp
      · intro x _ hne; exact ite_eq_right (fun h => hne h.symm)
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hcast_append, hhit]⟩
    · rw [ite_eq_right hhit]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      refine ite_eq_right (fun heq => hhit ?_)
      rw [← hcast_append v, heq, (Finset.mem_filter.mp hx).2]
  simp_rw [hinner]
  let e := wordSnocEquiv s
  rw [← e.tsum_eq]
  have hfun : (fun p : (Fin s → ℕ) × ℕ =>
      if wordY (r + s) (Fin.append u (fun i : Fin s => e p (Fin.castSucc i))) = y
      then wordWeight (e p) else 0) =
      fun p => (if wordY (r + s) (Fin.append u p.1) = y then wordWeight p.1 else 0) * geomWeight p.2 := by
    ext ⟨v', a⟩
    have hcs : (fun i : Fin s => e (v', a) (Fin.castSucc i)) = v' := by
      ext i; simp [e, wordSnocEquiv, Fin.snoc_castSucc]
    have hw : wordWeight (e (v', a)) = wordWeight v' * geomWeight a := wordWeight_snoc v' a
    rw [hcs, hw]
    split_ifs <;> ring
  change ∑' p, (if wordY (r + s) (Fin.append u (fun i : Fin s => e p (Fin.castSucc i))) = y
      then wordWeight (e p) else 0) = _
  rw [hfun]
  have hs1 : Summable (fun v' : Fin s → ℕ => if wordY (r + s) (Fin.append u v') = y then wordWeight v' else 0) :=
    Summable.of_nonneg_of_le
      (fun v' => by split_ifs; exact wordWeight_nonneg v'; exact le_rfl)
      (fun v' => by split_ifs; exact le_rfl; exact wordWeight_nonneg v')
      (summable_wordWeight s)
  have hprod := summable_prod_mul
    (fun v' : Fin s → ℕ => if wordY (r + s) (Fin.append u v') = y then wordWeight v' else 0)
    geomWeight hs1 summable_geomWeight
    (fun v' => by split_ifs; exact wordWeight_nonneg v'; exact le_rfl) geomWeight_nonneg
  rw [← hs1.tsum_mul_tsum summable_geomWeight hprod, tsum_geomWeight, mul_one]

/-- Exact discrete Fourier transform of `g(x) = hPrefSlice r (s + 1) A x - hPrefSlice r s A (ZMod.cast x)`
on `ZMod (3^(r + (s + 1)))`: vanishes if `3 ∣ ξ.val`, and factors as
`nuHat(ξ) * syrHat3 (s + 1) (shiftFreq (s + 1) _ ξ A)` if `¬ 3 ∣ ξ.val`. -/
private theorem fourier_hPrefSlice_diff (r s A : ℕ) (ξ : ZMod (3 ^ (r + (s + 1)))) :
    let N := r + (s + 1)
    let g : ZMod (3 ^ N) → ℝ := fun x => hPrefSlice r (s + 1) A x - hPrefSlice r s A (ZMod.cast x)
    let nuHat : ℂ := ∑ u ∈ sumWords r A, (wordWeight u : ℂ) * e3 N (ξ * wordYAt N r u)
    ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (g x : ℂ) * e3 N (ξ * x) =
      if 3 ∣ ξ.val then 0 else nuHat * syrHat3 (s + 1) (shiftFreq (s + 1) (by omega) ξ A) := by
  intro N g nuHat
  by_cases h3 : 3 ∣ ξ.val
  · rw [ite_eq_left h3]
    obtain ⟨q, hq⟩ := h3
    -- `e3 N (ξ * x)` depends only on `(ZMod.cast x : ZMod (3^(r + s)))`
    have he_fiber : ∀ x : ZMod (3 ^ N),
        e3 N (ξ * x) = e3 (r + s) ((q : ZMod (3 ^ (r + s))) * (ZMod.cast x : ZMod (3 ^ (r + s)))) := by
      intro x
      have hξ_eq : ξ = ((3 * q : ℕ) : ZMod (3 ^ N)) := by
        rw [← hq, ZMod.natCast_zmod_val]
      have hmul : ξ * x = ((3 * (q * x.val) : ℕ) : ZMod (3 ^ N)) := by
        conv_lhs => rw [hξ_eq, ← ZMod.natCast_zmod_val x]
        push_cast; ring
      rw [hmul, e3_natCast]
      have hmul2 : (q : ZMod (3 ^ (r + s))) * (ZMod.cast x : ZMod (3 ^ (r + s))) =
          ((q * x.val : ℕ) : ZMod (3 ^ (r + s))) := by
        conv_lhs => rw [← proj3_eq_cast (by omega : r + s ≤ N), ← ZMod.natCast_zmod_val x]
        rw [map_natCast, Nat.cast_mul]
      rw [hmul2, e3_natCast]
      congr 1
      set v : ℕ := x.val
      have h3N : (3 : ℝ) ^ N = 3 * (3 : ℝ) ^ (r + s) := by
        rw [show N = (r + s) + 1 by omega, pow_succ']
      rw [h3N]
      push_cast
      have h3rs : (3 : ℝ) ^ (r + s) ≠ 0 := by positivity
      field_simp
    have hsum_zero : ∑ x : ZMod (3 ^ N), (g x : ℂ) * e3 N (ξ * x) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s)))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
          (g x : ℂ) * e3 N (ξ * x) =
            (g x : ℂ) * e3 (r + s) ((q : ZMod (3 ^ (r + s))) * y) := by
        intro x hx
        rw [he_fiber x, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
      have hg_sum : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
          g x = 0 := by
        dsimp only [g]
        rw [Finset.sum_sub_distrib, hPrefSlice_martingale_fiber r s A y]
        have hc : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
            hPrefSlice r s A (ZMod.cast x) = 3 * hPrefSlice r s A y := by
          rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
            Finset.sum_const, card_cast_fiber_three (by omega : r + s ≤ N) y]
          have : N - (r + s) = 1 := by omega
          rw [this, pow_one, nsmul_eq_mul]; norm_num
        rw [hc, sub_self]
      have hg_sumC : (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
          (g x : ℂ)) = 0 := by
        rw [← Complex.ofReal_sum, hg_sum, Complex.ofReal_zero]
      rw [hg_sumC, zero_mul]
    rw [hsum_zero, mul_zero]
  · rw [ite_eq_right h3]
    -- Coarse term vanishes by fiber character orthogonality!
    have hcoarse_zero : ∑ x : ZMod (3 ^ N), (hPrefSlice r s A (ZMod.cast x) : ℂ) * e3 N (ξ * x) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s)))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
          (hPrefSlice r s A (ZMod.cast x) : ℂ) * e3 N (ξ * x) =
            (hPrefSlice r s A y : ℂ) * e3 N (ξ * x) := by
        intro x hx; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
      have hfib0 : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
          e3 N (ξ * x) = 0 := by
        -- Transport `N = r + (s + 1)` to `(r + s) + 1`
        have hN_eq : N = (r + s) + 1 := by omega
        have hgen : ∀ (n₁ : ℕ) (hn : n₁ = (r + s) + 1) (ξ₁ : ZMod (3 ^ n₁)),
            ¬ 3 ∣ ξ₁.val →
            (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ n₁) => (ZMod.cast x : ZMod (3 ^ (r + s))) = y),
              e3 n₁ (ξ₁ * x)) = 0 := by
          intro n₁ hn ξ₁ hξ₁
          subst hn
          exact fiber_char_sum_eq_zero (r + s) hξ₁ y
        exact hgen N hN_eq ξ h3
      rw [hfib0, mul_zero]
    -- Fine term factors as `nuHat * syrHat3 (s + 1) (shiftFreq (s + 1) _ ξ A)`
    have hsplit : ∑ x : ZMod (3 ^ N), (g x : ℂ) * e3 N (ξ * x) =
        ∑ x : ZMod (3 ^ N), (hPrefSlice r (s + 1) A x : ℂ) * e3 N (ξ * x) := by
      have h1 : ∀ x : ZMod (3 ^ N), (g x : ℂ) * e3 N (ξ * x) =
          (hPrefSlice r (s + 1) A x : ℂ) * e3 N (ξ * x) -
          (hPrefSlice r s A (ZMod.cast x) : ℂ) * e3 N (ξ * x) := by
        intro x; dsimp only [g]; push_cast; ring
      simp_rw [h1, Finset.sum_sub_distrib, hcoarse_zero, sub_zero]
    rw [hsplit]
    unfold hPrefSlice
    have hcast_fine : ∀ x : ZMod (3 ^ N),
        (((3 : ℝ) ^ N * ∑ u ∈ sumWords r A, wordWeight u *
            ∑' v : Fin (s + 1) → ℕ, if wordY N (Fin.append u v) = x then wordWeight v else 0 : ℝ) : ℂ) *
            e3 N (ξ * x) =
        ((3 : ℝ) ^ N : ℂ) * ∑ u ∈ sumWords r A, (wordWeight u : ℂ) *
          (∑' v : Fin (s + 1) → ℕ,
            if wordY N (Fin.append u v) = x then (wordWeight v : ℂ) * e3 N (ξ * x) else 0) := by
      intro x
      push_cast
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [mul_assoc]
      congr 1
      rw [← tsum_mul_right]
      refine tsum_congr (fun v => ?_)
      split_ifs
      · rfl
      · simp
    rw [Finset.sum_congr rfl (fun x _ => hcast_fine x), ← Finset.mul_sum]
    have hcancel : ((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) * ((3 : ℝ) ^ N : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
    rw [← mul_assoc, hcancel, one_mul, Finset.sum_comm]
    have hterm_u : ∀ u ∈ sumWords r A,
        ∑ x : ZMod (3 ^ N), (wordWeight u : ℂ) *
          (∑' v : Fin (s + 1) → ℕ,
            if wordY N (Fin.append u v) = x then (wordWeight v : ℂ) * e3 N (ξ * x) else 0) =
        (wordWeight u : ℂ) * e3 N (ξ * wordYAt N r u) *
          syrHat3 (s + 1) (shiftFreq (s + 1) (by omega) ξ A) := by
      intro u hu
      have huA : wordSum u = A := (Finset.mem_filter.mp hu).2
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      have hsumm_x : ∀ x : ZMod (3 ^ N),
          Summable (fun v : Fin (s + 1) → ℕ =>
            if wordY N (Fin.append u v) = x then (wordWeight v : ℂ) * e3 N (ξ * x) else 0) := fun x =>
        Summable.of_norm_bounded (summable_wordWeight (s + 1)) (fun v => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wordWeight_nonneg v), norm_e3, mul_one]
          · simp [wordWeight_nonneg v])
      rw [← Summable.tsum_finsetSum (fun x _ => hsumm_x x)]
      have hcollapse : ∀ v : Fin (s + 1) → ℕ,
          (∑ x : ZMod (3 ^ N),
            if wordY N (Fin.append u v) = x then (wordWeight v : ℂ) * e3 N (ξ * x) else 0) =
          e3 N (ξ * wordYAt N r u) *
            ((wordWeight v : ℂ) * e3 (s + 1) (shiftFreq (s + 1) (by omega) ξ A * wordY (s + 1) v)) := by
        intro v
        rw [Finset.sum_eq_single (wordY N (Fin.append u v))]
        · simp only [↓reduceIte]
          rw [e3_mul_wordY_append r (s + 1) ξ u v, huA]; ring
        · intro x _ hne; exact ite_eq_right (fun h => hne h.symm)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp_rw [hcollapse, tsum_mul_left, syrHat3_eq_tsum]
    rw [Finset.sum_congr rfl hterm_u, ← Finset.sum_mul]

/-- Exact per-sum ordering `L²` bound on `nu_{r, A}` embedded in `ZMod (3^N)`:
`3^{-N} ∑_x nu_f(x)^2 ≤ 2 ∑_{u ∈ sumWords r A} wordWeight u * wordRbo u + 3^N * 2^{-A} * ∑_{u ∈ sumWords r A} wordWeight u`. -/
private theorem per_sum_ordering_L2_at_mod (N r A : ℕ) :
    let nu_f : ZMod (3 ^ N) → ℝ := fun x =>
      (3 : ℝ) ^ N * ∑ u ∈ sumWords r A, if wordYAt N r u = x then wordWeight u else 0
    ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (nu_f x) ^ 2 ≤
      2 * (∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
      (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * (∑ u ∈ sumWords r A, wordWeight u) := by
  intro nu_f
  let fiber : ZMod (3 ^ N) → Finset (Fin r → ℕ) := fun x =>
    (sumWords r A).filter (fun u => wordYAt N r u = x)
  have hnu_eq : ∀ x : ZMod (3 ^ N), nu_f x = (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * ((fiber x).card : ℝ) := by
    intro x
    dsimp only [nu_f, fiber]
    rw [← Finset.sum_filter]
    have hconst : ∀ u ∈ (sumWords r A).filter (fun u => wordYAt N r u = x),
        wordWeight u = (2 : ℝ)⁻¹ ^ A := by
      intro u hu
      have hA : wordSum u = A := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      rw [wordWeight, hA]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
  have hcard_sq : ∀ x : ZMod (3 ^ N),
      ((fiber x).card : ℝ) ^ 2 ≤
        2 * (∑ u ∈ fiber x, (wordC u : ℝ)) / (3 : ℝ) ^ N + ((fiber x).card : ℝ) := by
    intro x
    -- `u ↦ wordC u / 3^N` is injective on `fiber x`!
    have hinj : Set.InjOn (fun u : Fin r → ℕ => wordC u / 3 ^ N) (fiber x : Set (Fin r → ℕ)) := by
      intro u₁ hu₁ u₂ hu₂ hdiv
      have hS₁ : wordSum u₁ = A := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
      have hS₂ : wordSum u₂ = A := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
      have hY₁ : wordYAt N r u₁ = x := (Finset.mem_filter.mp hu₁).2
      have hY₂ : wordYAt N r u₂ = x := (Finset.mem_filter.mp hu₂).2
      have hmod_eq : (wordC u₁ : ZMod (3 ^ N)) = (wordC u₂ : ZMod (3 ^ N)) := by
        have h1 : wordYAt N r u₁ = wordYAt N r u₂ := hY₁.trans hY₂.symm
        unfold wordYAt at h1
        rw [hS₁, hS₂] at h1
        have h2 := congrArg (fun z => (2 : ZMod (3 ^ N)) ^ A * z) h1
        have hc := pow_two_mul_pow_syrInvTwo_zmod N A
        calc (wordC u₁ : ZMod (3 ^ N))
            = (wordC u₁ : ZMod (3 ^ N)) * ((2 : ZMod (3 ^ N)) ^ A *
                (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ A) := by rw [hc, mul_one]
          _ = (2 : ZMod (3 ^ N)) ^ A * ((wordC u₁ : ZMod (3 ^ N)) *
                (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ A) := by ring
          _ = (2 : ZMod (3 ^ N)) ^ A * ((wordC u₂ : ZMod (3 ^ N)) *
                (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ A) := h2
          _ = (wordC u₂ : ZMod (3 ^ N)) * ((2 : ZMod (3 ^ N)) ^ A *
                (Collatz.Theory.syrInvTwo N : ZMod (3 ^ N)) ^ A) := by ring
          _ = (wordC u₂ : ZMod (3 ^ N)) := by rw [hc, mul_one]
      have hrem : wordC u₁ % 3 ^ N = wordC u₂ % 3 ^ N := by
        have := congrArg ZMod.val hmod_eq
        rwa [ZMod.val_natCast, ZMod.val_natCast] at this
      have hCeq : wordC u₁ = wordC u₂ := by
        dsimp only at hdiv
        have h1 := Nat.div_add_mod (wordC u₁) (3 ^ N)
        have h2 := Nat.div_add_mod (wordC u₂) (3 ^ N)
        rw [← h1, ← h2, hdiv, hrem]
      exact wordC_injective (hS₁.trans hS₂.symm) hCeq
    let K : Finset ℕ := (fiber x).image (fun u => wordC u / 3 ^ N)
    have hKcard : K.card = (fiber x).card := Finset.card_image_of_injOn hinj
    have hKsum : ∑ k ∈ K, k = ∑ u ∈ fiber x, wordC u / 3 ^ N := Finset.sum_image hinj
    have hnat : (fiber x).card * (fiber x).card ≤ 2 * (∑ u ∈ fiber x, wordC u / 3 ^ N) + (fiber x).card := by
      have hord := card_mul_pred_le_two_sum K
      rw [hKcard, hKsum] at hord
      cases h : (fiber x).card with
      | zero => simp
      | succ n => rw [h] at hord; simp only [Nat.add_sub_cancel] at hord; nlinarith
    have hr : ((fiber x).card : ℝ) ^ 2 ≤
        2 * (∑ u ∈ fiber x, ((wordC u / 3 ^ N : ℕ) : ℝ)) + ((fiber x).card : ℝ) := by
      have hcast : (((fiber x).card * (fiber x).card : ℕ) : ℝ) ≤
          ((2 * (∑ u ∈ fiber x, wordC u / 3 ^ N) + (fiber x).card : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      rwa [sq]
    have hdiv_le : ∑ u ∈ fiber x, ((wordC u / 3 ^ N : ℕ) : ℝ) ≤
        (∑ u ∈ fiber x, (wordC u : ℝ)) / (3 : ℝ) ^ N := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun u _ => ?_)
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (wordC u) (3 ^ N)
    rw [mul_div_assoc]; linarith
  have hpt : ∀ x : ZMod (3 ^ N),
      ((3 : ℝ) ^ N)⁻¹ * (nu_f x) ^ 2 ≤
        2 * (∑ u ∈ fiber x, wordWeight u * wordRbo u) +
        (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * (∑ u ∈ fiber x, wordWeight u) := by
    intro x
    rw [hnu_eq x]
    have h1 : ((3 : ℝ) ^ N)⁻¹ * ((3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * ((fiber x).card : ℝ)) ^ 2 =
        (3 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ A) ^ 2 * ((fiber x).card : ℝ) ^ 2 := by
      have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (hcard_sq x)
      (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ A) ^ 2)
    have hrhs : (3 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ A) ^ 2 *
          (2 * (∑ u ∈ fiber x, (wordC u : ℝ)) / (3 : ℝ) ^ N + ((fiber x).card : ℝ)) =
        2 * (∑ u ∈ fiber x, wordWeight u * wordRbo u) +
        (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * (∑ u ∈ fiber x, wordWeight u) := by
      have hsum1 : ∑ u ∈ fiber x, wordWeight u * wordRbo u =
          ((2 : ℝ)⁻¹ ^ A) ^ 2 * ∑ u ∈ fiber x, (wordC u : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hA : wordSum u = A := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        unfold wordWeight wordRbo; rw [hA]; ring
      have hsum2 : ∑ u ∈ fiber x, wordWeight u = (2 : ℝ)⁻¹ ^ A * ((fiber x).card : ℝ) := by
        have hconst : ∀ u ∈ fiber x, wordWeight u = (2 : ℝ)⁻¹ ^ A := fun u hu => by
          rw [wordWeight, (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum1, hsum2]
      have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp
    exact h2.trans (le_of_eq hrhs)
  rw [Finset.mul_sum]
  calc ∑ x : ZMod (3 ^ N), ((3 : ℝ) ^ N)⁻¹ * (nu_f x) ^ 2
      ≤ ∑ x : ZMod (3 ^ N),
          (2 * (∑ u ∈ fiber x, wordWeight u * wordRbo u) +
           (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * (∑ u ∈ fiber x, wordWeight u)) := Finset.sum_le_sum (fun x _ => hpt x)
    _ = 2 * (∑ x : ZMod (3 ^ N), ∑ u ∈ fiber x, wordWeight u * wordRbo u) +
        (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * (∑ x : ZMod (3 ^ N), ∑ u ∈ fiber x, wordWeight u) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
        (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * (∑ u ∈ sumWords r A, wordWeight u) := by
        congr 2
        · exact Finset.sum_fiberwise_of_maps_to (s := sumWords r A) (t := Finset.univ)
            (g := wordYAt N r) (fun _ _ => Finset.mem_univ _) (fun u => wordWeight u * wordRbo u)
        · exact Finset.sum_fiberwise_of_maps_to (s := sumWords r A) (t := Finset.univ)
            (g := wordYAt N r) (fun _ _ => Finset.mem_univ _) wordWeight

/-- Per-sum Plancherel bound on each single-slice step oscillation `L²` norm squared. -/
private theorem slice_diff_L2_le (r s A : ℕ) :
    let N := r + (s + 1)
    let g : ZMod (3 ^ N) → ℝ := fun x => hPrefSlice r (s + 1) A x - hPrefSlice r s A (ZMod.cast x)
    ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (g x) ^ 2 ≤
      (M₃ (s + 1)) ^ 2 *
        (2 * (∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
         (3 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ A * (∑ u ∈ sumWords r A, wordWeight u)) := by
  intro N g
  let nu_f : ZMod (3 ^ N) → ℝ := fun x =>
    (3 : ℝ) ^ N * ∑ u ∈ sumWords r A, if wordYAt N r u = x then wordWeight u else 0
  have hnuHat : ∀ ξ : ZMod (3 ^ N),
      ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (nu_f x : ℂ) * e3 N (ξ * x) =
        ∑ u ∈ sumWords r A, (wordWeight u : ℂ) * e3 N (ξ * wordYAt N r u) := by
    intro ξ
    dsimp only [nu_f]
    have h1 : ∀ x : ZMod (3 ^ N),
        (((3 : ℝ) ^ N * ∑ u ∈ sumWords r A, if wordYAt N r u = x then wordWeight u else 0 : ℝ) : ℂ) *
          e3 N (ξ * x) =
        ((3 : ℝ) ^ N : ℂ) * ∑ u ∈ sumWords r A,
          if wordYAt N r u = x then (wordWeight u : ℂ) * e3 N (ξ * x) else 0 := by
      intro x; push_cast; rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
    simp_rw [h1, ← Finset.mul_sum]
    have hcancel : ((((3 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) * ((3 : ℝ) ^ N : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
    rw [← mul_assoc, hcancel, one_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_eq_single (wordYAt N r u)]
    · simp
    · intro x _ hne; exact ite_eq_right (fun h => hne h.symm)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hparseval : ∀ f : ZMod (3 ^ N) → ℝ,
      ((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (f x) ^ 2 =
        ∑ ξ : ZMod (3 ^ N), ‖(((3 : ℝ) ^ N)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (f x : ℂ) * e3 N (ξ * x)‖ ^ 2 := by
    intro f
    have hp := zmod_fourier_parseval (M := 3 ^ N) (Nat.one_le_pow N 3 (by decide)) f
    have hsum_eq : ∑ ξ : ZMod (3 ^ N),
          ‖(((3 : ℝ) ^ N)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (f x : ℂ) * e3 N (ξ * x)‖ ^ 2 =
        (((3 : ℝ) ^ N)⁻¹) ^ 2 *
          ∑ ξ : ZMod (3 ^ N), ‖∑ x : ZMod (3 ^ N), (f x : ℂ) * eReal (((ξ.val * x.val : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      simp_rw [eReal_mul_eq_e3 N ξ]
      rw [norm_mul, mul_pow]
      congr 1
      simp
    rw [hsum_eq, hp]
    push_cast
    have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
  rw [hparseval g]
  have hterm_le : ∀ ξ : ZMod (3 ^ N),
      ‖(((3 : ℝ) ^ N)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (g x : ℂ) * e3 N (ξ * x)‖ ^ 2 ≤
        (M₃ (s + 1)) ^ 2 *
          ‖(((3 : ℝ) ^ N)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (nu_f x : ℂ) * e3 N (ξ * x)‖ ^ 2 := by
    intro ξ
    have hf := fourier_hPrefSlice_diff r s A ξ
    have hnu := hnuHat ξ
    dsimp only [g] at hf hnu ⊢
    push_cast at hf hnu ⊢
    rw [hf, hnu]
    by_cases h3 : 3 ∣ ξ.val
    · rw [ite_eq_left h3, norm_zero, zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [ite_eq_right h3, norm_mul, mul_pow]
      have hM : ‖syrHat3 (s + 1) (shiftFreq (s + 1) (by omega) ξ A)‖ ≤ M₃ (s + 1) :=
        F_le_M₃ (by omega) (shiftFreq_not_dvd_three (by omega) (by omega) h3 A)
      have hsq : ‖syrHat3 (s + 1) (shiftFreq (s + 1) (by omega) ξ A)‖ ^ 2 ≤ (M₃ (s + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hM 2
      calc _ = ‖syrHat3 (s + 1) (shiftFreq (s + 1) (by omega) ξ A)‖ ^ 2 *
              ‖∑ u ∈ sumWords r A, (wordWeight u : ℂ) * e3 N (ξ * wordYAt N r u)‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc ∑ ξ : ZMod (3 ^ N), ‖(((3 : ℝ) ^ N)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (g x : ℂ) * e3 N (ξ * x)‖ ^ 2
      ≤ ∑ ξ : ZMod (3 ^ N), (M₃ (s + 1)) ^ 2 *
          ‖(((3 : ℝ) ^ N)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (nu_f x : ℂ) * e3 N (ξ * x)‖ ^ 2 :=
        Finset.sum_le_sum (fun ξ _ => hterm_le ξ)
    _ = (M₃ (s + 1)) ^ 2 *
          ∑ ξ : ZMod (3 ^ N), ‖(((3 : ℝ) ^ N)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (nu_f x : ℂ) * e3 N (ξ * x)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (M₃ (s + 1)) ^ 2 * (((3 : ℝ) ^ N)⁻¹ * ∑ x : ZMod (3 ^ N), (nu_f x) ^ 2) := by rw [← hparseval nu_f]
    _ ≤ (M₃ (s + 1)) ^ 2 * _ := mul_le_mul_of_nonneg_left (per_sum_ordering_L2_at_mod N r A) (sq_nonneg _)

/-- Elementary Chernoff bound for the prefix sum `S_{11k} < 20k ∨ 4m < S_{11k}` (`k = m / 12`). -/
private theorem prefix_tail_bound {m : ℕ} (hm : 24 ≤ m) :
    let k := m / 12
    let r := 11 * k
    (∑' u : Fin r → ℕ, if wordSum u < 20 * k ∨ 4 * m < wordSum u then wordWeight u else 0) ≤
      2 * (10 / 11 : ℝ) ^ k := by
  intro k r
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hr_le : r ≤ m := by dsimp only [r, k]; omega
  have hlow : (∑' u : Fin r → ℕ, if wordSum u < 20 * k then wordWeight u else 0) ≤ (10 / 11 : ℝ) ^ k := by
    have hs := summable_wordWeight_mul_pow (d := r) (t := 9 / 10) (by norm_num) (by norm_num)
    have hv := wordWeight_mgf (d := r) (t := 9 / 10) (by norm_num) (by norm_num)
    have hbase : (9 / 10 : ℝ) / (2 - 9 / 10) = 9 / 11 := by norm_num
    rw [hbase] at hv
    have hmark : ∀ u : Fin r → ℕ, (if wordSum u < 20 * k then wordWeight u else 0) ≤
        (10 / 9 : ℝ) ^ (20 * k) * (wordWeight u * (9 / 10 : ℝ) ^ wordSum u) := by
      intro u
      by_cases h : wordSum u < 20 * k
      · rw [ite_eq_left h]
        have hpow : (9 / 10 : ℝ) ^ (20 * k) ≤ (9 / 10 : ℝ) ^ wordSum u :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) h.le
        have hc : (10 / 9 : ℝ) ^ (20 * k) * (9 / 10 : ℝ) ^ (20 * k) = 1 := by rw [← mul_pow]; norm_num
        have h1 : 1 ≤ (10 / 9 : ℝ) ^ (20 * k) * (9 / 10 : ℝ) ^ wordSum u := by
          calc (1 : ℝ) = (10 / 9 : ℝ) ^ (20 * k) * (9 / 10 : ℝ) ^ (20 * k) := hc.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
        calc wordWeight u = 1 * wordWeight u := (one_mul _).symm
          _ ≤ ((10 / 9 : ℝ) ^ (20 * k) * (9 / 10 : ℝ) ^ wordSum u) * wordWeight u :=
              mul_le_mul_of_nonneg_right h1 (wordWeight_nonneg u)
          _ = _ := by ring
      · rw [ite_eq_right h]; exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg u) (by positivity))
    have hsi : Summable (fun u : Fin r → ℕ => if wordSum u < 20 * k then wordWeight u else 0) :=
      Summable.of_nonneg_of_le (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
        (fun u => by split_ifs; exact le_rfl; exact wordWeight_nonneg u) (summable_wordWeight r)
    have hratio : (10 / 9 : ℝ) ^ 20 * (9 / 11 : ℝ) ^ 11 ≤ 10 / 11 := by norm_num
    calc (∑' u : Fin r → ℕ, if wordSum u < 20 * k then wordWeight u else 0)
        ≤ ∑' u : Fin r → ℕ, (10 / 9 : ℝ) ^ (20 * k) * (wordWeight u * (9 / 10 : ℝ) ^ wordSum u) :=
          Summable.tsum_le_tsum hmark hsi (hs.mul_left _)
      _ = (10 / 9 : ℝ) ^ (20 * k) * (9 / 11 : ℝ) ^ r := by rw [tsum_mul_left, hv]
      _ = ((10 / 9 : ℝ) ^ 20 * (9 / 11 : ℝ) ^ 11) ^ k := by dsimp only [r]; rw [pow_mul, pow_mul, ← mul_pow]
      _ ≤ (10 / 11 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hratio k
  have hhigh : (∑' u : Fin r → ℕ, if 4 * m < wordSum u then wordWeight u else 0) ≤ (10 / 11 : ℝ) ^ k := by
    have hs := summable_wordWeight_mul_pow (d := r) (t := 4 / 3) (by norm_num) (by norm_num)
    have hv := wordWeight_mgf (d := r) (t := 4 / 3) (by norm_num) (by norm_num)
    have hbase : (4 / 3 : ℝ) / (2 - 4 / 3) = 2 := by norm_num
    rw [hbase] at hv
    have hmark : ∀ u : Fin r → ℕ, (if 4 * m < wordSum u then wordWeight u else 0) ≤
        (3 / 4 : ℝ) ^ (4 * r) * (wordWeight u * (4 / 3 : ℝ) ^ wordSum u) := by
      intro u
      by_cases h : 4 * m < wordSum u
      · rw [ite_eq_left h]
        have hpow : (4 / 3 : ℝ) ^ (4 * r) ≤ (4 / 3 : ℝ) ^ wordSum u :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hc : (3 / 4 : ℝ) ^ (4 * r) * (4 / 3 : ℝ) ^ (4 * r) = 1 := by rw [← mul_pow]; norm_num
        have h1 : 1 ≤ (3 / 4 : ℝ) ^ (4 * r) * (4 / 3 : ℝ) ^ wordSum u := by
          calc (1 : ℝ) = (3 / 4 : ℝ) ^ (4 * r) * (4 / 3 : ℝ) ^ (4 * r) := hc.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
        calc wordWeight u = 1 * wordWeight u := (one_mul _).symm
          _ ≤ ((3 / 4 : ℝ) ^ (4 * r) * (4 / 3 : ℝ) ^ wordSum u) * wordWeight u :=
              mul_le_mul_of_nonneg_right h1 (wordWeight_nonneg u)
          _ = _ := by ring
      · rw [ite_eq_right h]; exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg u) (by positivity))
    have hsi : Summable (fun u : Fin r → ℕ => if 4 * m < wordSum u then wordWeight u else 0) :=
      Summable.of_nonneg_of_le (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
        (fun u => by split_ifs; exact le_rfl; exact wordWeight_nonneg u) (summable_wordWeight r)
    calc (∑' u : Fin r → ℕ, if 4 * m < wordSum u then wordWeight u else 0)
        ≤ ∑' u : Fin r → ℕ, (3 / 4 : ℝ) ^ (4 * r) * (wordWeight u * (4 / 3 : ℝ) ^ wordSum u) :=
          Summable.tsum_le_tsum hmark hsi (hs.mul_left _)
      _ = (3 / 4 : ℝ) ^ (4 * r) * (2 : ℝ) ^ r := by rw [tsum_mul_left, hv]
      _ = ((3 / 4 : ℝ) ^ 4 * 2) ^ r := by rw [pow_mul, ← mul_pow]
      _ ≤ (10 / 11 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) (by norm_num) r
      _ ≤ (10 / 11 : ℝ) ^ k := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hs1 : Summable (fun u : Fin r → ℕ => if wordSum u < 20 * k then wordWeight u else 0) :=
    Summable.of_nonneg_of_le (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
      (fun u => by split_ifs; exact le_rfl; exact wordWeight_nonneg u) (summable_wordWeight r)
  have hs2 : Summable (fun u : Fin r → ℕ => if 4 * m < wordSum u then wordWeight u else 0) :=
    Summable.of_nonneg_of_le (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
      (fun u => by split_ifs; exact le_rfl; exact wordWeight_nonneg u) (summable_wordWeight r)
  have hs12 : Summable (fun u : Fin r → ℕ => if wordSum u < 20 * k ∨ 4 * m < wordSum u then wordWeight u else 0) :=
    Summable.of_nonneg_of_le (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
      (fun u => by split_ifs; exact le_rfl; exact wordWeight_nonneg u) (summable_wordWeight r)
  have hpt : ∀ u : Fin r → ℕ,
      (if wordSum u < 20 * k ∨ 4 * m < wordSum u then wordWeight u else 0) ≤
        (if wordSum u < 20 * k then wordWeight u else 0) +
        (if 4 * m < wordSum u then wordWeight u else 0) := by
    intro u
    by_cases h1 : wordSum u < 20 * k <;> by_cases h2 : 4 * m < wordSum u
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_left h2]; linarith [wordWeight_nonneg u]
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2, add_zero]
  calc (∑' u : Fin r → ℕ, if wordSum u < 20 * k ∨ 4 * m < wordSum u then wordWeight u else 0)
      ≤ ∑' u : Fin r → ℕ, ((if wordSum u < 20 * k then wordWeight u else 0) +
          (if 4 * m < wordSum u then wordWeight u else 0)) :=
        Summable.tsum_le_tsum hpt hs12 (hs1.add hs2)
    _ = (∑' u : Fin r → ℕ, if wordSum u < 20 * k then wordWeight u else 0) +
        (∑' u : Fin r → ℕ, if 4 * m < wordSum u then wordWeight u else 0) := hs1.tsum_add hs2
    _ ≤ (10 / 11 : ℝ) ^ k + (10 / 11 : ℝ) ^ k := add_le_add hlow hhigh
    _ = 2 * (10 / 11 : ℝ) ^ k := by ring

/-- One-step `L¹` oscillation bound from Fourier decay `M₃` via the Per-Sum Plancherel Bridge. -/
private theorem oscL1_step_le_M3 {m : ℕ} (hm : 24 ≤ m) :
    oscL1 m (m + 1) ≤ (3 : ℝ) ^ 13 * (m : ℝ) * M₃ (m / 12) + 4 * (10 / 11 : ℝ) ^ (m / 12) := by
  set k : ℕ := m / 12
  set r : ℕ := 11 * k
  set s : ℕ := m - r
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hrs : r + s = m := by dsimp only [r, s, k]; omega
  have hrs1 : r + (s + 1) = m + 1 := by omega
  have hs_ge : k ≤ s := by dsimp only [r, s, k]; omega
  set A₀ : ℕ := 20 * k
  set A₁ : ℕ := 4 * m
  -- Rewrite `oscL1 m (m + 1)` at modulus `3^(r + (s + 1))`
  have hosc_eq : oscL1 m (m + 1) =
      ((3 : ℝ) ^ (r + (s + 1)))⁻¹ *
        ∑ x : ZMod (3 ^ (r + (s + 1))), |h_m (r + (s + 1)) x - h_m (r + s) (ZMod.cast x)| := by
    unfold oscL1
    have hgen : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂),
        ((3 : ℝ) ^ b₁)⁻¹ * ∑ x : ZMod (3 ^ b₁), |h_m b₁ x - h_m a₁ (ZMod.cast x)| =
        ((3 : ℝ) ^ b₂)⁻¹ * ∑ x : ZMod (3 ^ b₂), |h_m b₂ x - h_m a₂ (ZMod.cast x)| := by
      intro a₁ a₂ b₁ b₂ ha hb; subst ha; subst hb; rfl
    exact hgen hrs.symm hrs1.symm
  rw [hosc_eq]
  -- Pointwise triangle inequality splitting good slices `A ∈ [A₀, A₁]` and tails
  let gA : ℕ → ZMod (3 ^ (r + (s + 1))) → ℝ := fun A x =>
    hPrefSlice r (s + 1) A x - hPrefSlice r s A (ZMod.cast x)
  have hpt : ∀ x : ZMod (3 ^ (r + (s + 1))),
      |h_m (r + (s + 1)) x - h_m (r + s) (ZMod.cast x)| ≤
        (∑ A ∈ Finset.Icc A₀ A₁, |gA A x|) +
        hPrefTail r (s + 1) A₀ A₁ x + hPrefTail r s A₀ A₁ (ZMod.cast x) := by
    intro x
    rw [h_m_eq_sum_hPrefSlice_add_tail r (s + 1) A₀ A₁ x,
      h_m_eq_sum_hPrefSlice_add_tail r s A₀ A₁ (ZMod.cast x)]
    have hrew : ((∑ A ∈ Finset.Icc A₀ A₁, hPrefSlice r (s + 1) A x) + hPrefTail r (s + 1) A₀ A₁ x) -
        ((∑ A ∈ Finset.Icc A₀ A₁, hPrefSlice r s A (ZMod.cast x)) + hPrefTail r s A₀ A₁ (ZMod.cast x)) =
        (∑ A ∈ Finset.Icc A₀ A₁, gA A x) +
          (hPrefTail r (s + 1) A₀ A₁ x - hPrefTail r s A₀ A₁ (ZMod.cast x)) := by
      dsimp only [gA]; rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have h1 := abs_add_le (∑ A ∈ Finset.Icc A₀ A₁, gA A x)
      (hPrefTail r (s + 1) A₀ A₁ x - hPrefTail r s A₀ A₁ (ZMod.cast x))
    have h2 : |∑ A ∈ Finset.Icc A₀ A₁, gA A x| ≤ ∑ A ∈ Finset.Icc A₀ A₁, |gA A x| :=
      Finset.abs_sum_le_sum_abs _ _
    have h3 : |hPrefTail r (s + 1) A₀ A₁ x - hPrefTail r s A₀ A₁ (ZMod.cast x)| ≤
        hPrefTail r (s + 1) A₀ A₁ x + hPrefTail r s A₀ A₁ (ZMod.cast x) := by
      have ha := hPrefTail_nonneg r (s + 1) A₀ A₁ x
      have hb := hPrefTail_nonneg r s A₀ A₁ (ZMod.cast x)
      rw [abs_le]; constructor <;> linarith
    linarith
  have hsum_split : ((3 : ℝ) ^ (r + (s + 1)))⁻¹ *
        ∑ x : ZMod (3 ^ (r + (s + 1))), |h_m (r + (s + 1)) x - h_m (r + s) (ZMod.cast x)| ≤
      (∑ A ∈ Finset.Icc A₀ A₁, ((3 : ℝ) ^ (r + (s + 1)))⁻¹ * ∑ x : ZMod (3 ^ (r + (s + 1))), |gA A x|) +
      2 * (∑' u : Fin r → ℕ, if wordSum u < A₀ ∨ A₁ < wordSum u then wordWeight u else 0) := by
    have h1 : ∑ x : ZMod (3 ^ (r + (s + 1))), |h_m (r + (s + 1)) x - h_m (r + s) (ZMod.cast x)| ≤
        (∑ A ∈ Finset.Icc A₀ A₁, ∑ x : ZMod (3 ^ (r + (s + 1))), |gA A x|) +
        (∑ x : ZMod (3 ^ (r + (s + 1))), hPrefTail r (s + 1) A₀ A₁ x) +
        (∑ x : ZMod (3 ^ (r + (s + 1))), hPrefTail r s A₀ A₁ (ZMod.cast x)) := by
      calc _ ≤ ∑ x : ZMod (3 ^ (r + (s + 1))),
              ((∑ A ∈ Finset.Icc A₀ A₁, |gA A x|) + hPrefTail r (s + 1) A₀ A₁ x +
                hPrefTail r s A₀ A₁ (ZMod.cast x)) := Finset.sum_le_sum (fun x _ => hpt x)
        _ = (∑ x : ZMod (3 ^ (r + (s + 1))), ∑ A ∈ Finset.Icc A₀ A₁, |gA A x|) +
            (∑ x : ZMod (3 ^ (r + (s + 1))), hPrefTail r (s + 1) A₀ A₁ x) +
            (∑ x : ZMod (3 ^ (r + (s + 1))), hPrefTail r s A₀ A₁ (ZMod.cast x)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = _ := by rw [Finset.sum_comm]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ (r + (s + 1)))⁻¹)
    have hA_mul : ((3 : ℝ) ^ (r + (s + 1)))⁻¹ *
          ∑ A ∈ Finset.Icc A₀ A₁, ∑ x : ZMod (3 ^ (r + (s + 1))), |gA A x| =
        ∑ A ∈ Finset.Icc A₀ A₁, ((3 : ℝ) ^ (r + (s + 1)))⁻¹ *
          ∑ x : ZMod (3 ^ (r + (s + 1))), |gA A x| := Finset.mul_sum _ _ _
    rw [mul_add, mul_add, hA_mul, l1_hPrefTail r (s + 1) A₀ A₁,
      avg_pullback_three (by omega : r + s ≤ r + (s + 1)) (hPrefTail r s A₀ A₁),
      l1_hPrefTail r s A₀ A₁] at h2
    linarith
  -- Bound the good-slice sum via `L¹ ≤ L²` + Cauchy–Schwarz + `slice_diff_L2_le`!
  let L1A : ℕ → ℝ := fun A => ((3 : ℝ) ^ (r + (s + 1)))⁻¹ * ∑ x : ZMod (3 ^ (r + (s + 1))), |gA A x|
  have hL1A_sq : ∀ A ∈ Finset.Icc A₀ A₁,
      (L1A A) ^ 2 ≤ (M₃ (s + 1)) ^ 2 *
        (2 * (∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
         (3 : ℝ) ^ 12 * (∑ u ∈ sumWords r A, wordWeight u)) := by
    intro A hA
    have hA_lo : 20 * k ≤ A := (Finset.mem_Icc.mp hA).1
    -- `L¹ ≤ L²` on `ZMod (3^(r+(s+1)))` via Cauchy–Schwarz
    have hcs : (L1A A) ^ 2 ≤ ((3 : ℝ) ^ (r + (s + 1)))⁻¹ * ∑ x : ZMod (3 ^ (r + (s + 1))), (gA A x) ^ 2 := by
      dsimp only [L1A]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ (r + (s + 1)))))
        (fun _ => (1 : ℝ)) (fun x => |gA A x|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, sq_abs] at hsq
      push_cast at hsq
      rw [mul_pow]
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (r + (s + 1)) := by positivity
      calc (((3 : ℝ) ^ (r + (s + 1)))⁻¹) ^ 2 * (∑ x : ZMod (3 ^ (r + (s + 1))), |gA A x|) ^ 2
          ≤ (((3 : ℝ) ^ (r + (s + 1)))⁻¹) ^ 2 * ((3 : ℝ) ^ (r + (s + 1)) * ∑ x : ZMod (3 ^ (r + (s + 1))), (gA A x) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((3 : ℝ) ^ (r + (s + 1)))⁻¹ * ∑ x : ZMod (3 ^ (r + (s + 1))), (gA A x) ^ 2 := by
            have h3ne : (3 : ℝ) ^ (r + (s + 1)) ≠ 0 := h3pos.ne'
            field_simp
    have hcoeff : (3 : ℝ) ^ (r + (s + 1)) * (2 : ℝ)⁻¹ ^ A ≤ (3 : ℝ) ^ 12 := by
      have h3le : (3 : ℝ) ^ (r + (s + 1)) ≤ (3 : ℝ) ^ (12 * k + 12) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2le : (2 : ℝ)⁻¹ ^ A ≤ (2 : ℝ)⁻¹ ^ (20 * k) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hA_lo
      have hratio : (3 : ℝ) ^ 12 * (2 : ℝ)⁻¹ ^ 20 ≤ 1 := by norm_num
      calc (3 : ℝ) ^ (r + (s + 1)) * (2 : ℝ)⁻¹ ^ A
          ≤ (3 : ℝ) ^ (12 * k + 12) * (2 : ℝ)⁻¹ ^ (20 * k) := mul_le_mul h3le h2le (by positivity) (by positivity)
        _ = (3 : ℝ) ^ 12 * ((3 : ℝ) ^ 12 * (2 : ℝ)⁻¹ ^ 20) ^ k := by
            rw [pow_add, pow_mul, pow_mul, mul_pow]; ring
        _ ≤ (3 : ℝ) ^ 12 * 1 ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio k) (by positivity)
        _ = (3 : ℝ) ^ 12 := by rw [one_pow, mul_one]
    have hl2 := slice_diff_L2_le r s A
    dsimp only at hl2
    have hstep : 2 * (∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
        (3 : ℝ) ^ (r + (s + 1)) * (2 : ℝ)⁻¹ ^ A * (∑ u ∈ sumWords r A, wordWeight u) ≤
        2 * (∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
        (3 : ℝ) ^ 12 * (∑ u ∈ sumWords r A, wordWeight u) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff
        (Finset.sum_nonneg (fun u _ => wordWeight_nonneg u)))
    exact (hcs.trans hl2).trans (mul_le_mul_of_nonneg_left hstep (sq_nonneg _))
  -- Sum over `A ∈ Icc A₀ A₁` via Cauchy–Schwarz and `exact_expected_rbo r`!
  have hsum_rbo_le : ∑ A ∈ Finset.Icc A₀ A₁, ∑ u ∈ sumWords r A, wordWeight u * wordRbo u ≤ (r : ℝ) / 3 := by
    let S := (sumWordBox r A₁).filter (fun u => A₀ ≤ wordSum u ∧ wordSum u ≤ A₁)
    have heq : ∑ A ∈ Finset.Icc A₀ A₁, ∑ u ∈ sumWords r A, wordWeight u * wordRbo u =
        ∑ u ∈ S, wordWeight u * wordRbo u := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc A₀ A₁) (g := wordSum)
        (fun u hu => Finset.mem_Icc.mpr (Finset.mem_filter.mp hu).2)]
      refine Finset.sum_congr rfl (fun A hA => Finset.sum_congr ?_ (fun _ _ => rfl))
      have hA0 := (Finset.mem_Icc.mp hA).1
      have hA1 := (Finset.mem_Icc.mp hA).2
      ext u; simp only [S, sumWords, Finset.mem_filter]
      constructor
      · rintro ⟨_, hS⟩; exact ⟨⟨mem_sumWordBox_of_wordSum_le (by omega), by omega, by omega⟩, hS⟩
      · rintro ⟨⟨_, _⟩, hS⟩; exact ⟨mem_sumWordBox_of_wordSum_le (by omega), hS⟩
    rw [heq]
    obtain ⟨hsr, hvr⟩ := exact_expected_rbo r
    calc ∑ u ∈ S, wordWeight u * wordRbo u
        ≤ ∑' u : Fin r → ℕ, wordWeight u * wordRbo u :=
          Summable.sum_le_tsum S (fun u _ => mul_nonneg (wordWeight_nonneg u) (by unfold wordRbo; positivity)) hsr
      _ = (r : ℝ) / 3 := hvr
  have hsum_w_le : ∑ A ∈ Finset.Icc A₀ A₁, ∑ u ∈ sumWords r A, wordWeight u ≤ 1 := by
    let S := (sumWordBox r A₁).filter (fun u => A₀ ≤ wordSum u ∧ wordSum u ≤ A₁)
    have heq : ∑ A ∈ Finset.Icc A₀ A₁, ∑ u ∈ sumWords r A, wordWeight u = ∑ u ∈ S, wordWeight u := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc A₀ A₁) (g := wordSum)
        (fun u hu => Finset.mem_Icc.mpr (Finset.mem_filter.mp hu).2)]
      refine Finset.sum_congr rfl (fun A hA => Finset.sum_congr ?_ (fun _ _ => rfl))
      have hA0 := (Finset.mem_Icc.mp hA).1
      have hA1 := (Finset.mem_Icc.mp hA).2
      ext u; simp only [S, sumWords, Finset.mem_filter]
      constructor
      · rintro ⟨_, hS⟩; exact ⟨⟨mem_sumWordBox_of_wordSum_le (by omega), by omega, by omega⟩, hS⟩
      · rintro ⟨⟨_, _⟩, hS⟩; exact ⟨mem_sumWordBox_of_wordSum_le (by omega), hS⟩
    rw [heq]
    calc ∑ u ∈ S, wordWeight u ≤ ∑' u : Fin r → ℕ, wordWeight u :=
          Summable.sum_le_tsum S (fun u _ => wordWeight_nonneg u) (summable_wordWeight r)
      _ = 1 := tsum_wordWeight r
  have hgood_bound : ∑ A ∈ Finset.Icc A₀ A₁, L1A A ≤ (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k := by
    have hcard_le : ((Finset.Icc A₀ A₁).card : ℝ) ≤ 5 * (m : ℝ) := by
      have hnat : (Finset.Icc A₀ A₁).card ≤ 5 * m := by
        rw [Nat.card_Icc]; dsimp only [A₁]; omega
      exact_mod_cast hnat
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc A₀ A₁) (fun _ => (1 : ℝ)) L1A
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_sq : ∑ A ∈ Finset.Icc A₀ A₁, (L1A A) ^ 2 ≤
        (M₃ (s + 1)) ^ 2 * (2 * ((r : ℝ) / 3) + (3 : ℝ) ^ 12) := by
      calc ∑ A ∈ Finset.Icc A₀ A₁, (L1A A) ^ 2
          ≤ ∑ A ∈ Finset.Icc A₀ A₁, (M₃ (s + 1)) ^ 2 *
              (2 * (∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
               (3 : ℝ) ^ 12 * (∑ u ∈ sumWords r A, wordWeight u)) := Finset.sum_le_sum hL1A_sq
        _ = (M₃ (s + 1)) ^ 2 *
              (2 * (∑ A ∈ Finset.Icc A₀ A₁, ∑ u ∈ sumWords r A, wordWeight u * wordRbo u) +
               (3 : ℝ) ^ 12 * (∑ A ∈ Finset.Icc A₀ A₁, ∑ u ∈ sumWords r A, wordWeight u)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (M₃ (s + 1)) ^ 2 * (2 * ((r : ℝ) / 3) + (3 : ℝ) ^ 12 * 1) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hsum_rbo_le (by norm_num))
                (mul_le_mul_of_nonneg_left hsum_w_le (by positivity)))
              (sq_nonneg _)
        _ = (M₃ (s + 1)) ^ 2 * (2 * ((r : ℝ) / 3) + (3 : ℝ) ^ 12) := by ring
    have hM_mono : M₃ (s + 1) ≤ M₃ k := M₃_antitone (by omega)
    have hM_sq : (M₃ (s + 1)) ^ 2 ≤ (M₃ k) ^ 2 := pow_le_pow_left₀ (M₃_nonneg _) hM_mono 2
    have hnum : 5 * (m : ℝ) * (2 * ((r : ℝ) / 3) + (3 : ℝ) ^ 12) ≤ ((3 : ℝ) ^ 13 * (m : ℝ)) ^ 2 := by
      have hm24 : (24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hrm : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show r ≤ m by dsimp only [r, k]; omega)
      nlinarith
    have hsq_le : (∑ A ∈ Finset.Icc A₀ A₁, L1A A) ^ 2 ≤ ((3 : ℝ) ^ 13 * (m : ℝ) * M₃ k) ^ 2 := by
      calc (∑ A ∈ Finset.Icc A₀ A₁, L1A A) ^ 2
          ≤ ((Finset.Icc A₀ A₁).card : ℝ) * ∑ A ∈ Finset.Icc A₀ A₁, (L1A A) ^ 2 := hcs
        _ ≤ (5 * (m : ℝ)) * ((M₃ (s + 1)) ^ 2 * (2 * ((r : ℝ) / 3) + (3 : ℝ) ^ 12)) :=
            mul_le_mul hcard_le hsum_sq (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
        _ = (5 * (m : ℝ) * (2 * ((r : ℝ) / 3) + (3 : ℝ) ^ 12)) * (M₃ (s + 1)) ^ 2 := by ring
        _ ≤ ((3 : ℝ) ^ 13 * (m : ℝ)) ^ 2 * (M₃ k) ^ 2 :=
            mul_le_mul hnum hM_sq (sq_nonneg _) (by positivity)
        _ = ((3 : ℝ) ^ 13 * (m : ℝ) * M₃ k) ^ 2 := by ring
    have hnonneg_rhs : 0 ≤ (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k := by
      exact mul_nonneg (by positivity) (M₃_nonneg k)
    nlinarith [sq_nonneg ((∑ A ∈ Finset.Icc A₀ A₁, L1A A) - (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k)]
  have htail := prefix_tail_bound hm
  calc ((3 : ℝ) ^ (r + (s + 1)))⁻¹ *
          ∑ x : ZMod (3 ^ (r + (s + 1))), |h_m (r + (s + 1)) x - h_m (r + s) (ZMod.cast x)|
      ≤ (∑ A ∈ Finset.Icc A₀ A₁, L1A A) +
        2 * (∑' u : Fin r → ℕ, if wordSum u < A₀ ∨ A₁ < wordSum u then wordWeight u else 0) := hsum_split
    _ ≤ (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k + 2 * (2 * (10 / 11 : ℝ) ^ k) :=
        add_le_add hgood_bound (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ = (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k + 4 * (10 / 11 : ℝ) ^ k := by ring

/-- Elementary exponential-beats-polynomial bound: `(10/11)^k ≤ C_p / (k + 1)^p` for any `p : ℕ`. -/
private theorem ten_elevenths_pow_le_inv_pow (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (10 / 11 : ℝ) ^ k ≤ C / ((k + 1 : ℕ) : ℝ) ^ p := by
  -- Since `11/10 = 1 + 1/10` and `(1 + x)^k ≥ (k.choose p) * x^p`, use `exp(k * log(11/10)) ≥ (k * log(11/10))^p / p!`
  have hlog : 0 < Real.log (11 / 10 : ℝ) := Real.log_pos (by norm_num)
  set c : ℝ := Real.log (11 / 10 : ℝ)
  set C : ℝ := max 1 (2 ^ p * (Nat.factorial p : ℝ) / c ^ p)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun k => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp only [pow_zero, zero_add, Nat.cast_one, one_pow, div_one]; exact le_max_left _ _
  · have hpow_exp : (11 / 10 : ℝ) ^ k = Real.exp ((k : ℝ) * c) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hfac : ((k : ℝ) * c) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp ((k : ℝ) * c) :=
      Real.pow_div_factorial_le_exp ((k : ℝ) * c) (by positivity) p
    have hk_ge : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : k + 1 ≤ 2 * k := by omega
      exact_mod_cast this
    have hk_pow : ((k + 1 : ℕ) : ℝ) ^ p ≤ 2 ^ p * (k : ℝ) ^ p := by
      calc ((k + 1 : ℕ) : ℝ) ^ p ≤ (2 * (k : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) hk_ge p
        _ = 2 ^ p * (k : ℝ) ^ p := mul_pow _ _ _
    have h1 : (10 / 11 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ^ p ≤ C := by
      have hinv : (10 / 11 : ℝ) ^ k = ((11 / 10 : ℝ) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
      rw [hinv, hpow_exp]
      have hpos_e : 0 < Real.exp ((k : ℝ) * c) := Real.exp_pos _
      have hpos_kp : 0 < ((k : ℝ) * c) ^ p / (Nat.factorial p : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hfp : (0 : ℝ) < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
        positivity
      have hinv_le : (Real.exp ((k : ℝ) * c))⁻¹ ≤ (Nat.factorial p : ℝ) / ((k : ℝ) * c) ^ p := by
        have h := inv_anti₀ hpos_kp hfac
        rwa [inv_div] at h
      calc (Real.exp ((k : ℝ) * c))⁻¹ * ((k + 1 : ℕ) : ℝ) ^ p
          ≤ ((Nat.factorial p : ℝ) / ((k : ℝ) * c) ^ p) * (2 ^ p * (k : ℝ) ^ p) :=
            mul_le_mul hinv_le hk_pow (by positivity) (by positivity)
        _ = 2 ^ p * (Nat.factorial p : ℝ) / c ^ p := by
            rw [mul_pow]
            have hkp : (k : ℝ) ^ p ≠ 0 := by
              have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
              positivity
            have hcp : c ^ p ≠ 0 := by positivity
            field_simp
        _ ≤ C := le_max_right _ _
    exact (le_div_iff₀ (by positivity)).mpr h1

/-- Super-polynomial one-step oscillation decay `oscL1 m (m + 1) ≤ C / m^(A + 2)` for every `A : ℕ`. -/
private theorem oscL1_step_superpoly (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → oscL1 m (m + 1) ≤ C / (m : ℝ) ^ (A + 2) := by
  obtain ⟨Cf, hCf, hf⟩ := theorem_zero_tao_superpoly_fourier_decay (A + 3)
  obtain ⟨Ct, hCt, ht⟩ := ten_elevenths_pow_le_inv_pow (A + 2)
  have hM3_le : ∀ n : ℕ, 1 ≤ n → M₃ n ≤ Cf / (n : ℝ) ^ (A + 3) := fun n hn =>
    M₃_le_of_forall hn (fun ξ hξ => hf n hn ξ hξ)
  set C_big : ℝ := (3 : ℝ) ^ 13 * Cf * (24 : ℝ) ^ (A + 3) + 4 * Ct * (12 : ℝ) ^ (A + 2)
  set C : ℝ := max C_big (2 * (24 : ℝ) ^ (A + 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun m hm => ?_⟩
  by_cases hm24 : 24 ≤ m
  · have hstep := oscL1_step_le_M3 hm24
    set k : ℕ := m / 12
    have hk2 : 2 ≤ k := by dsimp only [k]; omega
    have hm_le_24k : (m : ℝ) ≤ 24 * (k : ℝ) := by
      have : m ≤ 24 * k := by dsimp only [k]; omega
      exact_mod_cast this
    have hm_le_12k1 : (m : ℝ) ≤ 12 * ((k + 1 : ℕ) : ℝ) := by
      have : m ≤ 12 * (k + 1) := by dsimp only [k]; omega
      exact_mod_cast this
    have hterm1 : (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k ≤
        ((3 : ℝ) ^ 13 * Cf * (24 : ℝ) ^ (A + 3)) / (m : ℝ) ^ (A + 2) := by
      have h1 := hM3_le k (by omega)
      have h2 : ((k : ℝ) ^ (A + 3))⁻¹ ≤ (24 : ℝ) ^ (A + 3) / (m : ℝ) ^ (A + 3) := by
        rw [le_div_iff₀ (by positivity)]
        have hp : (m : ℝ) ^ (A + 3) ≤ (24 : ℝ) ^ (A + 3) * (k : ℝ) ^ (A + 3) := by
          calc (m : ℝ) ^ (A + 3) ≤ (24 * (k : ℝ)) ^ (A + 3) := pow_le_pow_left₀ (by positivity) hm_le_24k _
            _ = (24 : ℝ) ^ (A + 3) * (k : ℝ) ^ (A + 3) := mul_pow _ _ _
        have hkp : (0 : ℝ) < (k : ℝ) ^ (A + 3) := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          positivity
        calc ((k : ℝ) ^ (A + 3))⁻¹ * (m : ℝ) ^ (A + 3)
            ≤ ((k : ℝ) ^ (A + 3))⁻¹ * ((24 : ℝ) ^ (A + 3) * (k : ℝ) ^ (A + 3)) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = (24 : ℝ) ^ (A + 3) := by field_simp [hkp.ne']
      calc (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k
          ≤ (3 : ℝ) ^ 13 * (m : ℝ) * (Cf * ((k : ℝ) ^ (A + 3))⁻¹) := by
            rw [← div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (3 : ℝ) ^ 13 * (m : ℝ) * (Cf * ((24 : ℝ) ^ (A + 3) / (m : ℝ) ^ (A + 3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCf.le) (by positivity)
        _ = ((3 : ℝ) ^ 13 * Cf * (24 : ℝ) ^ (A + 3)) / (m : ℝ) ^ (A + 2) := by
            rw [show A + 3 = (A + 2) + 1 by omega, pow_succ]
            have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            field_simp; ring
    have hterm2 : 4 * (10 / 11 : ℝ) ^ k ≤ (4 * Ct * (12 : ℝ) ^ (A + 2)) / (m : ℝ) ^ (A + 2) := by
      have h1 := ht k
      have h2 : (((k + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ ≤ (12 : ℝ) ^ (A + 2) / (m : ℝ) ^ (A + 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hp : (m : ℝ) ^ (A + 2) ≤ (12 : ℝ) ^ (A + 2) * ((k + 1 : ℕ) : ℝ) ^ (A + 2) := by
          calc (m : ℝ) ^ (A + 2) ≤ (12 * ((k + 1 : ℕ) : ℝ)) ^ (A + 2) := pow_le_pow_left₀ (by positivity) hm_le_12k1 _
            _ = (12 : ℝ) ^ (A + 2) * ((k + 1 : ℕ) : ℝ) ^ (A + 2) := mul_pow _ _ _
        have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (A + 2) := by positivity
        calc (((k + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ * (m : ℝ) ^ (A + 2)
            ≤ (((k + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ * ((12 : ℝ) ^ (A + 2) * ((k + 1 : ℕ) : ℝ) ^ (A + 2)) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = (12 : ℝ) ^ (A + 2) := by field_simp [hkp.ne']
      calc 4 * (10 / 11 : ℝ) ^ k
          ≤ 4 * (Ct * (((k + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹) := by
            rw [← div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 4 * (Ct * ((12 : ℝ) ^ (A + 2) / (m : ℝ) ^ (A + 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCt.le) (by norm_num)
        _ = (4 * Ct * (12 : ℝ) ^ (A + 2)) / (m : ℝ) ^ (A + 2) := by ring
    calc oscL1 m (m + 1) ≤ (3 : ℝ) ^ 13 * (m : ℝ) * M₃ k + 4 * (10 / 11 : ℝ) ^ k := hstep
      _ ≤ ((3 : ℝ) ^ 13 * Cf * (24 : ℝ) ^ (A + 3)) / (m : ℝ) ^ (A + 2) +
          (4 * Ct * (12 : ℝ) ^ (A + 2)) / (m : ℝ) ^ (A + 2) := add_le_add hterm1 hterm2
      _ = C_big / (m : ℝ) ^ (A + 2) := by dsimp only [C_big]; rw [add_div]
      _ ≤ C / (m : ℝ) ^ (A + 2) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hm24
    -- Trivial `L¹` bound `oscL1 m (m + 1) ≤ 2` since `h_m` is a probability density!
    have hosc_le2 : oscL1 m (m + 1) ≤ 2 := by
      unfold oscL1
      have htri : ∑ x : ZMod (3 ^ (m + 1)), |h_m (m + 1) x - h_m m (ZMod.cast x)| ≤
          (∑ x : ZMod (3 ^ (m + 1)), h_m (m + 1) x) +
          (∑ x : ZMod (3 ^ (m + 1)), h_m m (ZMod.cast x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun x _ => ?_)
        have h1 := h_m_nonneg (m + 1) x
        have h2 := h_m_nonneg m (ZMod.cast x)
        rw [abs_le]; constructor <;> linarith
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ (m + 1))⁻¹)
      rw [mul_add, avg_pullback_three (Nat.le_succ m) (h_m m)] at hmul
      have havg : ∀ n : ℕ, ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), h_m n a = 1 := fun n => by
        rw [h_m_sum_eq n, inv_mul_cancel₀ (by positivity)]
      rw [havg (m + 1), havg m] at hmul
      linarith
    have h2_le : 2 ≤ C / (m : ℝ) ^ (A + 2) := by
      rw [le_div_iff₀ (by exact_mod_cast (by positivity : 0 < m ^ (A + 2)))]
      have hm_le : (m : ℝ) ^ (A + 2) ≤ (24 : ℝ) ^ (A + 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm24.le) _
      calc 2 * (m : ℝ) ^ (A + 2) ≤ 2 * (24 : ℝ) ^ (A + 2) := mul_le_mul_of_nonneg_left hm_le (by norm_num)
        _ ≤ C := le_max_right _ _
    exact hosc_le2.trans h2_le

/-- Triangle inequality for `oscL1`: `oscL1 m n ≤ oscL1 m k + oscL1 k n` for `m ≤ k ≤ n`. -/
private theorem oscL1_triangle {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    oscL1 m n ≤ oscL1 m k + oscL1 k n := by
  unfold oscL1
  have hcast : ∀ a : ZMod (3 ^ n),
      (ZMod.cast (ZMod.cast a : ZMod (3 ^ k)) : ZMod (3 ^ m)) = (ZMod.cast a : ZMod (3 ^ m)) := by
    intro a
    rw [← proj3_eq_cast hmk, ← proj3_eq_cast hkn, ← proj3_eq_cast (hmk.trans hkn), proj3_comp]
  have hsum : ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ≤
      (∑ a : ZMod (3 ^ n), |h_m k (ZMod.cast a) - h_m m (ZMod.cast (ZMod.cast a : ZMod (3 ^ k)))|) +
      (∑ a : ZMod (3 ^ n), |h_m n a - h_m k (ZMod.cast a)|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [hcast a]
    have htri := abs_add_le (h_m n a - h_m k (ZMod.cast a)) (h_m k (ZMod.cast a) - h_m m (ZMod.cast a))
    have hsub : h_m n a - h_m k (ZMod.cast a) + (h_m k (ZMod.cast a) - h_m m (ZMod.cast a)) =
        h_m n a - h_m m (ZMod.cast a) := by ring
    rw [hsub] at htri
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ n)⁻¹)
  rw [mul_add, avg_pullback_three hkn (fun b : ZMod (3 ^ k) => |h_m k b - h_m m (ZMod.cast b)|)] at hmul
  exact hmul

/-- Telescoping sum bound for `oscL1 m n` via unit steps. -/
private theorem oscL1_le_sum_steps {m n : ℕ} (hmn : m ≤ n) :
    oscL1 m n ≤ ∑ j ∈ Finset.Ico m n, oscL1 j (j + 1) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    unfold oscL1
    simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk]
    exact (oscL1_triangle hmk (Nat.le_succ k)).trans (add_le_add ih le_rfl)

/-- **Unconditional Discharge of `TaoProp114All` (Zero External Hypotheses):**
For every `A : ℕ`, there exists `C ≥ 0` such that `oscL1 m n ≤ C / m^A` for all `1 ≤ m ≤ n`. -/
theorem theorem_unconditional_taoProp114All : Syracuse3Adic.TaoProp114All := by
  intro A
  obtain ⟨C, hC, hstep⟩ := oscL1_step_superpoly A
  refine ⟨2 * C, by positivity, fun m n hm hmn => ?_⟩
  have htri := oscL1_le_sum_steps hmn
  have hsum_inv : ∑ j ∈ Finset.Ico m n, 1 / (j : ℝ) ^ (A + 2) ≤ 2 / (m : ℝ) ^ A := by
    have hterm : ∀ j ∈ Finset.Ico m n,
        1 / (j : ℝ) ^ (A + 2) ≤ (2 / (m : ℝ) ^ A) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
      intro j hj
      have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
      have hj1 : 1 ≤ j := hm.trans hmj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hmA_le : (m : ℝ) ^ A ≤ (j : ℝ) ^ A := pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmj) A
      have h1 : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      have h2 : 1 / (j : ℝ) ^ 2 ≤ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        push_cast; nlinarith
      rw [h1]
      calc 1 / (j : ℝ) ^ (A + 2) = (1 / (j : ℝ) ^ A) * (1 / (j : ℝ) ^ 2) := by
            rw [pow_add]; ring
        _ ≤ (1 / (m : ℝ) ^ A) * (2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) :=
            mul_le_mul (one_div_le_one_div_of_le (by exact_mod_cast (by positivity : 0 < m ^ A)) hmA_le)
              h2 (by positivity) (by positivity)
        _ = (2 / (m : ℝ) ^ A) * (1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) := by ring
    have htele : ∀ k : ℕ, m ≤ k →
        ∑ j ∈ Finset.Ico m k, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) = 1 / (m : ℝ) - 1 / (k : ℝ) := by
      intro k hmk
      induction k, hmk using Nat.le_induction with
      | base => simp
      | succ k hmk ihk =>
        rw [Finset.sum_Ico_succ_top hmk, ihk]; ring
    have h1m : 1 / (m : ℝ) - 1 / (n : ℝ) ≤ 1 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hdiv1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm1
      have hdivn : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    calc ∑ j ∈ Finset.Ico m n, 1 / (j : ℝ) ^ (A + 2)
        ≤ ∑ j ∈ Finset.Ico m n, (2 / (m : ℝ) ^ A) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (2 / (m : ℝ) ^ A) * ∑ j ∈ Finset.Ico m n, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 / (m : ℝ) ^ A) * (1 / (m : ℝ) - 1 / (n : ℝ)) := by rw [htele n hmn]
      _ ≤ (2 / (m : ℝ) ^ A) * 1 := mul_le_mul_of_nonneg_left h1m (by positivity)
      _ = 2 / (m : ℝ) ^ A := mul_one _
  calc oscL1 m n ≤ ∑ j ∈ Finset.Ico m n, oscL1 j (j + 1) := htri
    _ ≤ ∑ j ∈ Finset.Ico m n, C * (1 / (j : ℝ) ^ (A + 2)) :=
        Finset.sum_le_sum (fun j hj => by
          rw [mul_one_div]
          exact hstep j (hm.trans (Finset.mem_Ico.mp hj).1))
    _ = C * ∑ j ∈ Finset.Ico m n, 1 / (j : ℝ) ^ (A + 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 / (m : ℝ) ^ A) := mul_le_mul_of_nonneg_left hsum_inv hC.le
    _ = (2 * C) / (m : ℝ) ^ A := by ring

/-- **Unconditional Discharge of `TaoProp114` (Zero External Hypotheses):**
`∃ C ≥ 0, ∀ 1 ≤ m ≤ n, oscL1 m n ≤ C / m^3`. -/
theorem theorem_unconditional_taoProp114 : Syracuse3Adic.TaoProp114 :=
  Syracuse3Adic.taoProp114_of_all theorem_unconditional_taoProp114All

/-! ## Section 7: 100% Unconditional Crown-Jewel Discharges (Zero External Hypotheses!) -/

/-- **Unconditional Positive Lower Natural Density of the Collatz Basin `ℬ₁` on Frozen `Collatz.Statement`:**
There exists `c₀ > 0` such that for all `X ≥ 1`, `c₀ * X ≤ #{n ∈ [1, X] | ReachesOne n}`
with ZERO external hypotheses. -/
theorem theorem_unconditional_lower_nat_density_B1_pos :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 1 ≤ X →
      c₀ * (X : ℝ) ≤ (((Finset.Icc 1 X).filter Syracuse3Adic.ReachesOne).card : ℝ) :=
  Syracuse3Adic.theorem_lower_nat_density_B1_pos theorem_unconditional_taoProp114

/-- **Unconditional Equivalence: `Collatz.Conjecture` iff Upper Natural Density 1 of `ℬ₁`:**
ZERO external hypotheses. -/
theorem theorem_unconditional_collatz_iff_upper_nat_density_one :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        (1 - ε) * (X : ℝ) ≤ (((Finset.Icc 1 X).filter Syracuse3Adic.ReachesOne).card : ℝ) :=
  Syracuse3Adic.theorem_collatz_iff_upper_nat_density_one theorem_unconditional_taoProp114

/-- **Unconditional Equivalence: `NoDivergentOrbits` iff Lower Natural Density 0 of Odd Divergent Orbits:**
ZERO external hypotheses. -/
theorem theorem_unconditional_no_divergence_iff_lower_nat_density_zero :
    Syracuse3Adic.NoDivergentOrbits ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        (((Finset.Icc 1 X).filter (fun n => Odd n ∧ Syracuse3Adic.Divergent n)).card : ℝ) ≤
          ε * (X : ℝ) :=
  Syracuse3Adic.theorem_no_divergence_iff_lower_nat_density_zero theorem_unconditional_taoProp114

/-- **Unconditional Complete `L^q` Regularity (`1 ≤ q < 2`, all `A : ℕ`) of Syracuse 3-Adic Densities:**
ZERO external hypotheses. -/
theorem theorem_unconditional_complete_Lq_regularity
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n → Syracuse3Adic.oscLq q m n ≤ K / (m : ℝ) ^ A :=
  Syracuse3Adic.theorem_complete_Lq_regularity theorem_unconditional_taoProp114All hq1 hq2 A

/-- **Unconditional Disjoint Collatz Basins Reciprocal-Sum Bound:**
ZERO external hypotheses. -/
theorem theorem_unconditional_disjoint_collatz_basins_reciprocal_sum_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ S : Finset ℕ, (∀ a ∈ S, Odd a) →
        Set.Pairwise (S : Set ℕ)
          (fun a b => Disjoint (Syracuse3Adic.CollatzGrandOrbit a) (Syracuse3Adic.CollatzGrandOrbit b)) →
        ∑ a ∈ S, c₀ / (a : ℝ) ≤ 1 ∧ ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ 1 / c₀ :=
  Syracuse3Adic.theorem_disjoint_collatz_basins_reciprocal_sum_bound theorem_unconditional_taoProp114

end Collatz.Wave250.UnconditionalLowerNatDensityB1Pos

/-! ## Axiom Verification (All Strictly Standard `[propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.lemma_feynman_kac_two_step
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.lemma_coin_flip_crossing_binomial
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.lemma_adelic_partial_fraction_and_fresh_bits
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.lemma_binomial_mod_M_fourier_tv
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_zero_tao_quasipoly_fourier_decay
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_zero_tao_superpoly_fourier_decay
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_taoProp114All
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_taoProp114
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_lower_nat_density_B1_pos
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_collatz_iff_upper_nat_density_one
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_no_divergence_iff_lower_nat_density_zero
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_complete_Lq_regularity
#print axioms Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_disjoint_collatz_basins_reciprocal_sum_bound
