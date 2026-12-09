import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Collatz.Theory.ValuationsAndOrders
import Collatz.Theory.SyracuseAndCircuits

/-!
# Finite Fourier analysis and Syracuse renewal laws

The positive-exponent Fourier transform uses counting measure. Geometric waits take values
in the positive integers. `fourier_syrLaw_step` computes the transform from the preceding
level. `fourier_syrLaw_pair_product` expresses it at every even level as an expectation over
pair totals, and `conditioned_pair_fourier_decay` bounds each conditional contribution.
-/

namespace Collatz.Theory
noncomputable section
open scoped BigOperators

section FiniteFourier

open Finset
open scoped BigOperators ComplexConjugate

/-- The positive-exponent standard additive character on the cyclic group of order `N`. -/
noncomputable def eMod (N : ℕ) [NeZero N] (x : ZMod N) : ℂ := ZMod.stdAddChar x

theorem eMod_eq_exp (N : ℕ) [NeZero N] (x : ZMod N) :
    eMod N x = Complex.exp (2 * Real.pi * Complex.I * x.val / N) :=
  ZMod.toCircle_apply x

@[simp] theorem eMod_zero (N : ℕ) [NeZero N] : eMod N 0 = 1 :=
  AddChar.map_zero_eq_one _

theorem eMod_add (N : ℕ) [NeZero N] (x y : ZMod N) :
    eMod N (x + y) = eMod N x * eMod N y := AddChar.map_add_eq_mul _ _ _

@[simp] theorem norm_eMod (N : ℕ) [NeZero N] (x : ZMod N) : ‖eMod N x‖ = 1 :=
  Circle.norm_coe _

theorem eMod_neg (N : ℕ) [NeZero N] (x : ZMod N) : eMod N (-x) = conj (eMod N x) := by
  change ((ZMod.toCircle (-x) : Circle) : ℂ) = conj ((ZMod.toCircle x : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem eMod_orthogonality (N : ℕ) [NeZero N] (ξ : ZMod N) :
    ∑ x : ZMod N, eMod N (ξ * x) = if ξ = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

/-- Positive-exponent Fourier coefficient with counting measure (no normalizing factor). -/
noncomputable def fourierCoeff (N : ℕ) [NeZero N] (μ : ZMod N → ℂ) (ξ : ZMod N) : ℂ :=
  ∑ x, μ x * eMod N (ξ * x)

@[simp] theorem fourierCoeff_zero (N : ℕ) [NeZero N] (μ : ZMod N → ℂ) :
    fourierCoeff N μ 0 = ∑ x, μ x := by simp [fourierCoeff]

private theorem fourier_backward_sum (N : ℕ) [NeZero N] (μ : ZMod N → ℂ) (x : ZMod N) :
    ∑ ξ, fourierCoeff N μ ξ * eMod N (-(ξ * x)) = (N : ℂ) * μ x := by
  simp_rw [fourierCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← eMod_add, ← sub_eq_add_neg, ← mul_sub, mul_comm _ (_ - x),
    ← Finset.mul_sum, eMod_orthogonality, sub_eq_zero, mul_ite, mul_zero]
  simp [mul_comm]

theorem fourier_inversion (N : ℕ) [NeZero N] (μ : ZMod N → ℂ) (x : ZMod N) :
    μ x = (N : ℂ)⁻¹ * ∑ ξ, fourierCoeff N μ ξ * eMod N (-(ξ * x)) := by
  rw [fourier_backward_sum, ← mul_assoc, inv_mul_cancel₀ (NeZero.ne _), one_mul]

private theorem fourier_pairing (N : ℕ) [NeZero N] (f g : ZMod N → ℂ) :
    ∑ ξ, fourierCoeff N f ξ * g ξ = ∑ x, f x * fourierCoeff N g x := by
  simp_rw [fourierCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦ by
    rw [mul_comm x ξ]
    ring

/-- Parseval with counting measure for our unnormalised Fourier transform. -/
theorem plancherel_zmod (N : ℕ) [NeZero N] (μ : ZMod N → ℂ) :
    ∑ ξ, ‖fourierCoeff N μ ξ‖ ^ 2 = (N : ℝ) * ∑ x, ‖μ x‖ ^ 2 := by
  have hconj (x : ZMod N) :
      fourierCoeff N (fun ξ ↦ conj (fourierCoeff N μ ξ)) x = (N : ℂ) * conj (μ x) := by
    have he := congrArg (conj : ℂ → ℂ) (fourier_backward_sum N μ x)
    simpa only [fourierCoeff, map_sum, map_mul, eMod_neg, RingHomCompTriple.comp_apply,
      RingHom.id_apply, map_natCast, mul_comm x] using he
  have he := fourier_pairing N μ (fun ξ ↦ conj (fourierCoeff N μ ξ))
  simp_rw [hconj, mul_left_comm _ (N : ℂ), Complex.mul_conj', ← Finset.mul_sum] at he
  exact_mod_cast he

/-- Circular convolution with counting measure. -/
noncomputable def zmodConv (N : ℕ) [NeZero N] (μ ν : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y, μ y * ν (x - y)

theorem fourier_conv (N : ℕ) [NeZero N] (μ ν : ZMod N → ℂ) (ξ : ZMod N) :
    fourierCoeff N (zmodConv N μ ν) ξ = fourierCoeff N μ ξ * fourierCoeff N ν ξ := by
  calc
    _ = ∑ y, ∑ x, (μ y * ν (x - y)) * eMod N (ξ * x) := by
      unfold fourierCoeff zmodConv
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ y, ∑ z, (μ y * eMod N (ξ * y)) * (ν z * eMod N (ξ * z)) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight y)
        (fun x ↦ (μ y * ν (x - y)) * eMod N (ξ * x))
        (fun z ↦ (μ y * eMod N (ξ * y)) * (ν z * eMod N (ξ * z))) ?_
      intro x
      change μ y * ν (x - y) * eMod N (ξ * x) =
        μ y * eMod N (ξ * y) * (ν (x - y) * eMod N (ξ * (x - y)))
      have hx : eMod N (ξ * x) = eMod N (ξ * y) * eMod N (ξ * (x - y)) := by
        rw [← eMod_add, ← mul_add]
        congr 2
        abel
      rw [hx]
      ring
    _ = _ := by
      simp only [fourierCoeff, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Uniform probability mass on the additive subgroup generated by `d`. -/
noncomputable def cyclicUniform (N : ℕ) [NeZero N] (d x : ZMod N) : ℂ := by
  classical
  exact if x ∈ AddSubgroup.zmultiples d then (Nat.card (AddSubgroup.zmultiples d) : ℂ)⁻¹ else 0

/-- The Fourier transform of subgroup averaging is the indicator of its annihilator. -/
theorem fourier_cyclicUniform (N : ℕ) [NeZero N] (d ξ : ZMod N) :
    fourierCoeff N (cyclicUniform N d) ξ = if ξ * d = 0 then 1 else 0 := by
  classical
  let H := AddSubgroup.zmultiples d
  let _ : Fintype H := Fintype.ofFinite H
  let ψ : AddChar H ℂ := (ZMod.stdAddChar.mulShift ξ).compAddMonoidHom H.subtype
  have hψ (a : H) : ψ a = eMod N (ξ * a.1) := rfl
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : fourierCoeff N (cyclicUniform N d) ξ = (Fintype.card H : ℂ)⁻¹ * ∑ a : H, ψ a := by
    unfold fourierCoeff cyclicUniform
    change (∑ x : ZMod N, (if x ∈ H then (Nat.card H : ℂ)⁻¹ else 0) * eMod N (ξ * x)) = _
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter, Nat.card_eq_fintype_card]
    rw [Finset.sum_subtype _ (show ∀ x : ZMod N, x ∈ univ.filter (· ∈ H) ↔ x ∈ H by simp)
      (fun x ↦ (Fintype.card H : ℂ)⁻¹ * eMod N (ξ * x)), Finset.mul_sum]
    rfl
  rw [hsum]
  split_ifs with h
  · have htriv : ψ = 1 := by
      ext a
      rcases AddSubgroup.mem_zmultiples_iff.mp a.property with ⟨n, hn⟩
      simp only [hψ, ← hn, zsmul_eq_mul, mul_left_comm ξ (n : ZMod N), h, mul_zero,
        eMod_zero, one_apply]
    rw [AddChar.sum_eq_card_of_eq_one htriv, inv_mul_cancel₀ hcard]
  · have hnontriv : ψ ≠ 1 := by
      intro he
      have hd := congrArg (fun χ : AddChar H ℂ ↦ χ ⟨d, AddSubgroup.mem_zmultiples d⟩) he
      apply h
      apply ZMod.injective_stdAddChar
      exact hd.trans (eMod_zero N).symm
    rw [AddChar.sum_eq_zero_of_ne_one hnontriv, mul_zero]

@[simp] theorem cyclicUniform_sum_one (N : ℕ) [NeZero N] (d : ZMod N) :
    ∑ x, cyclicUniform N d x = 1 := by
  simpa only [fourierCoeff_zero, zero_mul, ite_true] using fourier_cyclicUniform N d 0

theorem fourier_cyclicUniform_three (k h : ℕ) (hh : h ≤ k) (ξ : ZMod (3 ^ k)) :
    fourierCoeff (3 ^ k) (cyclicUniform (3 ^ k) (3 ^ h)) ξ =
      if 3 ^ (k - h) ∣ ξ.val then 1 else 0 := by
  rw [fourier_cyclicUniform]
  have hz : (ξ * 3 ^ h = 0) ↔ 3 ^ (k - h) ∣ ξ.val := by
    calc
      _ ↔ (((3 ^ h * ξ.val : ℕ) : ZMod (3 ^ k)) = 0) := by
        simp [mul_comm]
      _ ↔ 3 ^ k ∣ 3 ^ h * ξ.val := ZMod.natCast_eq_zero_iff _ _
      _ ↔ _ := by
        conv_lhs => lhs; rw [← Nat.add_sub_of_le hh, pow_add]
        exact Nat.mul_dvd_mul_iff_left (by positivity)
  simp only [hz]

/-- The full ℓ¹ distance to the average on each residue fiber is at most the square
root of the Fourier energy off the annihilator; probabilistic TV is half this value. -/
theorem tv_fiber_smoothing_of_fourier (k h : ℕ) (hh : h ≤ k) (μ : ZMod (3 ^ k) → ℂ) :
    (∑ x, ‖μ x - zmodConv (3 ^ k) μ (cyclicUniform (3 ^ k) (3 ^ h)) x‖) ≤
      Real.sqrt (∑ ξ : ZMod (3 ^ k) with ¬3 ^ (k - h) ∣ ξ.val,
        ‖fourierCoeff (3 ^ k) μ ξ‖ ^ 2) := by
  let δ (x : ZMod (3 ^ k)) := μ x - zmodConv (3 ^ k) μ (cyclicUniform (3 ^ k) (3 ^ h)) x
  have hδ (ξ : ZMod (3 ^ k)) : fourierCoeff (3 ^ k) δ ξ =
      if 3 ^ (k - h) ∣ ξ.val then 0 else fourierCoeff (3 ^ k) μ ξ := by
    have hd : fourierCoeff (3 ^ k) δ ξ =
        fourierCoeff (3 ^ k) μ ξ -
          fourierCoeff (3 ^ k) (zmodConv (3 ^ k) μ (cyclicUniform (3 ^ k) (3 ^ h))) ξ := by
      simp only [fourierCoeff, δ, sub_mul, sum_sub_distrib]
    rw [hd, fourier_conv, fourier_cyclicUniform_three k h hh]
    split_ifs <;> simp
  apply Real.le_sqrt_of_sq_le
  calc
    (∑ x, ‖δ x‖) ^ 2 ≤ ((3 ^ k : ℕ) : ℝ) * ∑ x, ‖δ x‖ ^ 2 := by
      simpa only [card_univ, ZMod.card] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x ↦ ‖δ x‖))
    _ = ∑ ξ, ‖fourierCoeff (3 ^ k) δ ξ‖ ^ 2 := (plancherel_zmod _ _).symm
    _ = _ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ξ _ ↦ by rw [hδ]; split_ifs <;> simp_all

end FiniteFourier

/-! ## Exact Syracuse laws at finite precision -/

/-- The exponent period used to fold a positive geometric wait, with a redundant
period of two at the trivial modulus. -/
def syrPeriod (k : ℕ) : ℕ := 2 * 3 ^ (k - 1)

/-- Identification with the exact multiplicative order at a nontrivial modulus. -/
theorem syrPeriod_eq_order {k : ℕ} (hk : 0 < k) :
    syrPeriod k = multiplicativeOrder 2 (3 ^ k) := (ord_two_mod_pow_three hk).symm

/-- For a period of length `L`, `j` records the wait class `r = L - j`. -/
def syrWeight (L j : ℕ) : ℚ := 2 ^ j / (2 ^ L - 1)

theorem syrPeriod_pos (k : ℕ) : 0 < syrPeriod k := by
  unfold syrPeriod
  positivity

theorem syrWeight_nonneg (L j : ℕ) : 0 ≤ syrWeight L j := by
  exact div_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

theorem syrWeight_sum_one {L : ℕ} (hL : 0 < L) :
    ∑ j ∈ Finset.range L, syrWeight L j = 1 := by
  have hd : 1 < (2 : ℚ) ^ L := one_lt_pow₀ (by norm_num) (by omega)
  have hs := geom_sum_mul (2 : ℚ) L
  norm_num at hs
  simp only [syrWeight, ← Finset.sum_div, hs, div_self (sub_ne_zero.mpr hd.ne')]

/-- Fixed-modulus transition kernel. Multiplication by `2^j` represents the
inverse of `2^(L-j)` modulo `3^k`. -/
def syrKernel (k : ℕ) (x y : ZMod (3 ^ k)) : ℚ :=
  ∑ j ∈ Finset.range (syrPeriod k),
    if (2 : ZMod (3 ^ k)) ^ j * (3 * x + 1) = y then syrWeight (syrPeriod k) j else 0

theorem syrKernel_nonneg (k : ℕ) (x y : ZMod (3 ^ k)) : 0 ≤ syrKernel k x y := by
  unfold syrKernel
  apply Finset.sum_nonneg
  intro j _
  split
  · exact syrWeight_nonneg _ _
  · rfl

theorem syrKernel_apply_test (k : ℕ) (x : ZMod (3 ^ k)) (f : ZMod (3 ^ k) → ℚ) :
    ∑ y, syrKernel k x y * f y =
      ∑ j ∈ Finset.range (syrPeriod k),
        syrWeight (syrPeriod k) j * f (2 ^ j * (3 * x + 1)) := by
  simp only [syrKernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, Finset.sum_ite_eq]

theorem syrKernel_sum_one (k : ℕ) (x : ZMod (3 ^ k)) : ∑ y, syrKernel k x y = 1 := by
  simpa using (syrKernel_apply_test k x (fun _ => 1)).trans
    (by simpa using syrWeight_sum_one (syrPeriod_pos k))

/-- Exact rational law, including the unique residue class modulo one. -/
def syrLawQ : (k : ℕ) → ZMod (3 ^ k) → ℚ
  | 0, _ => 1
  | k + 1, y => ∑ x : ZMod (3 ^ k),
      syrLawQ k x * syrKernel (k + 1) (x.val : ZMod (3 ^ (k + 1))) y

/-- Real-valued version for Fourier analysis. -/
def syrLaw (k : ℕ) (x : ZMod (3 ^ k)) : ℝ := (syrLawQ k x : ℝ)

theorem syrLawQ_nonneg (k : ℕ) (x : ZMod (3 ^ k)) : 0 ≤ syrLawQ k x := by
  induction k with
  | zero => norm_num [syrLawQ]
  | succ k ih =>
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (ih y) (syrKernel_nonneg _ _ _))

theorem syrLawQ_apply_test (k : ℕ) (f : ZMod (3 ^ (k + 1)) → ℚ) :
    ∑ y, syrLawQ (k + 1) y * f y =
      ∑ x : ZMod (3 ^ k), syrLawQ k x *
        ∑ j ∈ Finset.range (syrPeriod (k + 1)), syrWeight (syrPeriod (k + 1)) j *
          f (2 ^ j * (3 * (x.val : ZMod (3 ^ (k + 1))) + 1)) := by
  simp only [syrLawQ, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, syrKernel_apply_test]

theorem syrLawQ_sum_one (k : ℕ) : ∑ x, syrLawQ k x = 1 := by
  induction k with
  | zero => simp [syrLawQ]
  | succ k ih =>
    simpa [syrWeight_sum_one (syrPeriod_pos _)] using syrLawQ_apply_test k (fun _ => 1) |>.trans
      (by simpa [syrWeight_sum_one (syrPeriod_pos _)] using ih)

theorem syrLaw_nonneg (k : ℕ) (x : ZMod (3 ^ k)) : 0 ≤ syrLaw k x := by
  unfold syrLaw
  exact_mod_cast syrLawQ_nonneg k x

theorem syrLaw_sum_one (k : ℕ) : ∑ x, syrLaw k x = 1 := by
  unfold syrLaw
  exact_mod_cast syrLawQ_sum_one k

/-- The exponent-period identity, including the trivial ring modulo one. -/
theorem syrPeriod_pow (k : ℕ) : (2 : ZMod (3 ^ k)) ^ syrPeriod k = 1 := by
  cases k with
  | zero => change (_ : ZMod 1) = _; exact Subsingleton.elim _ _
  | succ k =>
    have h := (two_pow_mod_pow_three_eq_one_iff (k := k + 1) (n := syrPeriod (k + 1))
      (Nat.succ_pos _)).2 (dvd_refl _)
    let _ : Fact (1 < 3 ^ (k + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
    apply ZMod.val_injective
    rw [← Nat.cast_ofNat (R := ZMod (3 ^ (k + 1))) (n := 2), ← Nat.cast_pow,
      ZMod.val_natCast, h, ZMod.val_one]

/-- Canonical reduction by one power of three. -/
def syrProj (k : ℕ) : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) _

private theorem syrWeight_triple {L : ℕ} (hL : 0 < L) (j : ℕ) :
    syrWeight (L + L + L) j + syrWeight (L + L + L) (L + j) +
      syrWeight (L + L + L) (L + L + j) = syrWeight L j := by
  have h₁ : (2 : ℚ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne'
  have h₃ : (2 : ℚ) ^ (L + L + L) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne'
  unfold syrWeight
  field_simp
  simp only [pow_add]
  ring

private theorem syrWeight_sum_triple {L : ℕ} (hL : 0 < L) (f : ℕ → ℚ)
    (h : ∀ j, f (L + j) = f j) :
    ∑ j ∈ Finset.range (L + L + L), syrWeight (L + L + L) j * f j =
      ∑ j ∈ Finset.range L, syrWeight L j * f j := by
  rw [Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show L + L + j = L + (L + j) by omega, h, h]
  rw [h, ← Nat.add_assoc, ← add_mul, ← add_mul, syrWeight_triple hL]

private theorem syrProj_val (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    syrProj k x = (x.val : ZMod (3 ^ k)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast _ _

/-- The factor of three makes the affine step insensitive to the chosen lift. -/
private theorem syr_affine_lift (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    3 * (((syrProj k x).val : ℕ) : ZMod (3 ^ (k + 1))) + 1 = 3 * x + 1 := by
  rw [syrProj_val, ZMod.val_natCast]
  have hd := congrArg (fun t : ℕ => (t : ZMod (3 ^ (k + 1))))
    (Nat.mod_add_div x.val (3 ^ k))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hd
  have hm : (3 : ZMod (3 ^ (k + 1))) * 3 ^ k = 0 := by
    rw [← pow_succ', ← Nat.cast_ofNat (R := ZMod (3 ^ (k + 1))) (n := 3),
      ← Nat.cast_pow, ZMod.natCast_self]
  linear_combination 3 * hd - ((x.val / 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) * hm

private theorem syr_test_reduce_step (k : ℕ) (x : ZMod (3 ^ (k + 1)))
    (f : ZMod (3 ^ (k + 1)) → ℚ) :
    ∑ j ∈ Finset.range (syrPeriod (k + 2)), syrWeight (syrPeriod (k + 2)) j *
        f (syrProj (k + 1) (2 ^ j * (3 * (x.val : ZMod (3 ^ (k + 2))) + 1))) =
      ∑ j ∈ Finset.range (syrPeriod (k + 1)), syrWeight (syrPeriod (k + 1)) j *
        f (2 ^ j * (3 * ((syrProj k x).val : ZMod (3 ^ (k + 1))) + 1)) := by
  simp only [map_mul, map_pow, map_ofNat, map_add, map_natCast, ZMod.natCast_zmod_val,
    map_one, syr_affine_lift]
  have hP : syrPeriod (k + 2) =
      syrPeriod (k + 1) + syrPeriod (k + 1) + syrPeriod (k + 1) := by
    simp only [syrPeriod, Nat.add_one_sub_one]
    rw [pow_succ]
    ring
  rw [hP]
  apply syrWeight_sum_triple (syrPeriod_pos _)
  intro j
  simp [pow_add, syrPeriod_pow]

/-- Adjacent laws have the same expectations after reduction of their arguments. -/
theorem syrLawQ_proj_test (k : ℕ) (f : ZMod (3 ^ k) → ℚ) :
    ∑ y, syrLawQ (k + 1) y * f (syrProj k y) = ∑ x, syrLawQ k x * f x := by
  induction k with
  | zero =>
    have hf (z : ZMod (3 ^ 0)) : f z = f 0 := by
      congr 1
      change (_ : ZMod 1) = _
      exact Subsingleton.elim _ _
    simp_rw [hf, ← Finset.sum_mul, syrLawQ_sum_one]
  | succ k ih =>
    rw [syrLawQ_apply_test (k + 1) (fun y => f (syrProj (k + 1) y)), syrLawQ_apply_test k f]
    simp_rw [syr_test_reduce_step]
    exact ih (fun z => ∑ j ∈ Finset.range (syrPeriod (k + 1)),
      syrWeight (syrPeriod (k + 1)) j *
        f (2 ^ j * (3 * (z.val : ZMod (3 ^ (k + 1))) + 1)))

/-- Exact pushforward of the rational law under adjacent reduction. -/
theorem syrLawQ_proj (k : ℕ) (x : ZMod (3 ^ k)) :
    (∑ y, if syrProj k y = x then syrLawQ (k + 1) y else 0) = syrLawQ k x := by
  simpa [mul_ite] using syrLawQ_proj_test k (fun t => if t = x then 1 else 0)

/-- Exact pushforward of the real law under adjacent reduction. -/
theorem syrLaw_proj (k : ℕ) (x : ZMod (3 ^ k)) :
    (∑ y, if syrProj k y = x then syrLaw (k + 1) y else 0) = syrLaw k x := by
  have h := congrArg (fun t : ℚ => (t : ℝ)) (syrLawQ_proj k x)
  simpa [syrLaw, Rat.cast_sum, apply_ite] using h

/-- Mass table on the three residues in increasing order. -/
theorem syrLaw_mod_three (x : ZMod 3) :
    syrLaw 1 x = ((![0, 1, 2] x / 3 : ℚ) : ℝ) := by
  have h : ∀ t : ZMod 3, syrLawQ 1 t = ![0, 1, 2] t / 3 := by decide +kernel
  exact congrArg (fun q : ℚ => (q : ℝ)) (h x)

/-- Mass table on the nine residues in increasing order. -/
theorem syrLaw_mod_nine (x : ZMod 9) :
    syrLaw 2 x = ((![0, 8, 16, 0, 11, 4, 0, 2, 22] x / 63 : ℚ) : ℝ) := by
  have h : ∀ t : ZMod 9, syrLawQ 2 t = ![0, 8, 16, 0, 11, 4, 0, 2, 22] t / 63 := by
    decide +kernel
  exact congrArg (fun q : ℚ => (q : ℝ)) (h x)

/-! ## Folding the infinite geometric law and lowering the Fourier conductor -/

/-- Mass of one positive waiting-time residue class. The reversed index is `L - r`. -/
theorem syrWeight_hasSum {L r : ℕ} (hL : 0 < L) (hr : r ≤ L) :
    HasSum (fun t : ℕ => (1 / 2 : ℝ) ^ (r + t * L)) (syrWeight L (L-r) : ℝ) := by
  have hp : 1 < (2 : ℝ)^L := one_lt_pow₀ (by norm_num) (by omega)
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)^L)
    (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))).mul_left
      ((1 / 2 : ℝ)^r)
  convert h using 1
  · funext t
    rw [pow_add, Nat.mul_comm, pow_mul]
  · simp only [syrWeight, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub,
      Rat.cast_one, one_div, inv_pow]
    have hpow : (2 : ℝ)^(L-r) * 2^r = 2^L := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    field_simp
    nlinarith

/-- The positive waiting time `r + tL` and the nonnegative exponent `L-r`
represent inverse powers of two at the same modulus. -/
theorem syr_inverse_exponent {k r : ℕ} (hr : r ≤ syrPeriod k) (t : ℕ) :
    (2 : ZMod (3^k))^(r+t*syrPeriod k) * 2^(syrPeriod k-r) = 1 := by
  rw [← pow_add, show r + t * syrPeriod k + (syrPeriod k-r) =
      syrPeriod k*(t+1) by rw [Nat.mul_succ, Nat.mul_comm _ t]; omega,
      pow_mul, syrPeriod_pow, one_pow]

private theorem eMod_natCast_exp (N a : ℕ) [NeZero N] :
    eMod N (a : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * a / N) := by
  simpa [eMod] using (ZMod.stdAddChar_coe (N := N) (a : ℤ))

/-- Cancelling a factor of three in the additive character lowers the conductor. -/
theorem eMod_three_lift (k : ℕ) (u : ZMod (3^(k+1))) (x : ZMod (3^k)) :
    eMod (3^(k+1)) (3 * u * (x.val : ZMod (3^(k+1)))) =
      eMod (3^k) ((u.val : ZMod (3^k)) * x) := by
  conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val u]
  conv_rhs => arg 2; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_ofNat (R := ZMod (3^(k+1))) (n := 3), ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_mul, eMod_natCast_exp, eMod_natCast_exp]
  congr 1
  push_cast
  simp only [pow_succ (3 : ℂ)]
  field_simp
/-- The finite rational kernel is exactly the pushforward of the positive
geometric law under one Syracuse step. The series index `n` represents wait `n+1`. -/
theorem syrKernel_hasSum (k : ℕ) (x y : ZMod (3^k)) :
    HasSum (fun n : ℕ => if ((2 : ZMod (3^k))⁻¹)^(n+1) * (3*x+1) = y
      then (1 / 2 : ℝ)^(n+1) else 0) (syrKernel k x y : ℝ) := by
  classical
  let L := syrPeriod k
  have hL : 0 < L := syrPeriod_pos k
  let : NeZero L := ⟨by omega⟩
  let p (n : ℕ) : ℝ := if ((2 : ZMod (3^k))⁻¹)^(n+1) * (3*x+1) = y
      then (1 / 2 : ℝ)^(n+1) else 0
  have hs : Summable p := by
    apply ((summable_nat_add_iff 1).mpr summable_geometric_two).summable_of_eq_zero_or_self
    intro n
    simp only [p]
    split <;> simp
  change HasSum p _
  apply hs.hasSum_iff.mpr
  let e := (Equiv.prodComm (Fin L) ℕ).trans (Nat.divModEquiv L).symm
  have hs' : Summable (fun z => p (e z)) := e.summable_iff.mpr hs
  rw [← e.tsum_eq p, hs'.tsum_prod, tsum_fintype]
  let w (j : ℕ) : ℝ := if (2 : ZMod (3^k))^j*(3*x+1)=y then (syrWeight L j : ℝ) else 0
  have fiber (i : Fin L) : (∑' t : ℕ, p (e (i,t))) = w (L-1-i.val) := by
    have hi := i.isLt
    have hu : (2 : ZMod (3^k)) * (2 : ZMod (3^k))⁻¹ = 1 := by
      exact ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right k)
    have h (t : ℕ) : ((2 : ZMod (3^k))⁻¹)^(t*L+i.val+1) =
        2^(L-1-i.val) := by
      apply left_inv_eq_right_inv (a := (2 : ZMod (3^k))^(t*L+i.val+1))
      · rw [← mul_pow, mul_comm _ (2 : ZMod (3^k)), hu, one_pow]
      · have h' := syr_inverse_exponent (k := k) (r := i.val+1) (by omega : i.val+1 ≤ L) t
        change (2 : ZMod (3^k))^(i.val+1+t*L) * 2^(L-(i.val+1)) = 1 at h'
        simpa only [show i.val+1+t*L = t*L+i.val+1 by omega,
          show L-(i.val+1)=L-1-i.val by omega] using h'
    change (∑' t : ℕ, if ((2 : ZMod (3^k))⁻¹)^(t*L+i.val+1)*(3*x+1)=y then
      (1 / 2 : ℝ)^(t*L+i.val+1) else 0) = _
    simp only [h, w]
    split_ifs with hc
    · simpa only [show ∀ t, t * L + i.val + 1 = i.val+1+t*L by intro; omega,
        show L-1-i.val=L-(i.val+1) by omega] using
          (syrWeight_hasSum (r := i.val+1) hL (by omega)).tsum_eq
    · simp
  change (∑ i : Fin L, ∑' t : ℕ, p (e (i,t))) = _
  simp_rw [fiber]
  rw [Fin.sum_univ_eq_sum_range (fun n => w (L-1-n)), Finset.sum_range_reflect]
  simp [w, syrKernel, L, apply_ite]
private theorem syrKernel_character (k : ℕ) (x ξ : ZMod (3^k)) :
    ∑ y : ZMod (3^k), (syrKernel k x y : ℂ) * eMod (3^k) (ξ*y) =
      ∑ j ∈ Finset.range (syrPeriod k), (syrWeight (syrPeriod k) j : ℂ) *
        eMod (3^k) (ξ * (2^j*(3*x+1))) := by
  classical
  simp only [syrKernel, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_mul, apply_ite]

/-- Characteristic function at level `k+1` as a finite geometric average of
level-`k` characteristic functions, at the projected frequencies. -/
theorem fourier_syrLaw_step (k : ℕ) (ξ : ZMod (3^(k+1))) :
    fourierCoeff (3^(k+1)) (fun y => (syrLaw (k+1) y : ℂ)) ξ =
      ∑ j ∈ Finset.range (syrPeriod (k+1)),
        (syrWeight (syrPeriod (k+1)) j : ℂ) *
        eMod (3^(k+1)) (ξ * 2^j) *
        fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ((ξ * 2^j).val : ZMod (3^k)) := by
  classical
  simp only [fourierCoeff, syrLaw, syrLawQ, Rat.cast_sum, Complex.ofReal_sum,
    Rat.cast_mul, Complex.ofReal_mul, Complex.ofReal_ratCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : ZMod (3^k), (syrLawQ k x : ℂ) *
          ∑ j ∈ Finset.range (syrPeriod (k+1)), (syrWeight (syrPeriod (k+1)) j : ℂ) *
            eMod (3^(k+1)) (ξ * (2^j*(3*(x.val : ZMod (3^(k+1)))+1))) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [mul_assoc, ← Finset.mul_sum, syrKernel_character]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      rw [show ξ * (2^j*(3*(x.val : ZMod (3^(k+1)))+1)) =
        ξ*2^j + 3*(ξ*2^j)*x.val by ring,
        eMod_add, eMod_three_lift]
      ring

/-- One rational atom of the law of `2⁻ᴳ`. Equivalently, this is a kernel
step started at zero. -/
def syrWaitLaw (k : ℕ) (y : ZMod (3^k)) : ℚ := syrKernel k 0 y

theorem syrWaitLaw_hasSum (k : ℕ) (y : ZMod (3^k)) :
    HasSum (fun n : ℕ => if ((2 : ZMod (3^k))⁻¹)^(n+1) = y
      then (1 / 2 : ℝ)^(n+1) else 0) (syrWaitLaw k y : ℝ) := by
  simpa [syrWaitLaw] using syrKernel_hasSum k 0 y

@[simp] theorem syrWaitLaw_sum_one (k : ℕ) : ∑ y, syrWaitLaw k y = 1 :=
  syrKernel_sum_one k 0

theorem syrWaitLaw_nonneg (k : ℕ) (y : ZMod (3^k)) : 0 ≤ syrWaitLaw k y :=
  syrKernel_nonneg k 0 y

/-- The period in the geometric formula is also Mathlib's monoid order in `ZMod`. -/
theorem orderOf_two_zmod_three_pow {k : ℕ} (hk : 0 < k) :
    orderOf (2 : ZMod (3^k)) = syrPeriod k := by
  refine (orderOf_eq_iff (syrPeriod_pos k)).2 ⟨syrPeriod_pow k, ?_⟩
  intro m hm hm' he
  have hmod : 2^m % 3^k = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (2^m) 1 (3^k)).mp (by simpa using he)
    change 2^m % 3^k = 1 % 3^k at h
    rwa [Nat.mod_eq_of_lt (a := 1) (Nat.one_lt_pow hk.ne' (by decide : 1 < 3))] at h
  have hd : syrPeriod k ∣ m := (two_pow_mod_pow_three_eq_one_iff hk).mp hmod
  exact (Nat.not_le_of_lt hm) (Nat.le_of_dvd hm' hd)

/-- Exact rational atom for every inverse-wait class at a nontrivial modulus. -/
theorem syrWaitLaw_pow_two {k j : ℕ} (hk : 0 < k) (hj : j < syrPeriod k) :
    syrWaitLaw k ((2 : ZMod (3^k)) ^ j) = syrWeight (syrPeriod k) j := by
  simp only [syrWaitLaw, syrKernel, mul_zero, zero_add, mul_one]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  · intro i hi hij
    apply ite_eq_right
    intro he
    apply hij
    apply pow_injOn_Iio_orderOf (x := (2 : ZMod (3^k))) _ _ he
    · simpa [orderOf_two_zmod_three_pow hk] using Finset.mem_range.mp hi
    · simpa [orderOf_two_zmod_three_pow hk] using hj

/-- The inverse of a power of two never contributes to a nonunit atom. -/
theorem syrWaitLaw_eq_zero_of_not_isUnit (k : ℕ) (y : ZMod (3^k)) (hy : ¬ IsUnit y) :
    syrWaitLaw k y = 0 := by
  have hu : IsUnit (2 : ZMod (3^k)) :=
    (ZMod.isUnit_iff_coprime 2 (3^k)).mpr ((by decide : Nat.Coprime 2 3).pow_right k)
  simp only [syrWaitLaw, syrKernel, mul_zero, zero_add, mul_one]
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  intro he
  exact hy (he ▸ hu.pow i)

/-- At positive precision the geometric multiplier has full support on the units. -/
theorem syrWaitLaw_pos_iff_isUnit {k : ℕ} (hk : 0 < k) (y : ZMod (3^k)) :
    0 < syrWaitLaw k y ↔ IsUnit y := by
  constructor
  · intro hy
    by_contra hn
    simp [syrWaitLaw_eq_zero_of_not_isUnit k y hn] at hy
  · intro hy
    have hc : y.val.Coprime (3^k) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simpa only [ZMod.natCast_zmod_val] using hy)
    obtain ⟨j, hj, hpow⟩ := two_generates_mod_pow_three hk
      ((Nat.coprime_pow_right_iff hk _ _).mp hc)
    have he : (2 : ZMod (3^k)) ^ j = y := by
      calc
        (2 : ZMod (3^k))^j = ((2^j : ℕ) : ZMod (3^k)) := by simp
        _ = (y.val : ZMod (3^k)) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
        _ = y := ZMod.natCast_zmod_val _
    rw [← he, syrWaitLaw_pow_two hk hj]
    unfold syrWeight
    exact div_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (syrPeriod_pos k).ne'))

/-- The previous pillar's explicit representative agrees with modular inversion. -/
theorem syrInvTwo_cast (k : ℕ) : (syrInvTwo k : ZMod (3^k)) = (2 : ZMod (3^k))⁻¹ := by
  apply left_inv_eq_right_inv (a := (2 : ZMod (3^k)))
  · have h := (ZMod.natCast_eq_natCast_iff (syrInvTwo k * 2) 1 (3^k)).mpr (syrInvTwo_spec k)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  · exact ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right k)

/-- Iterating the modular affine updates gives the positive suffix sum used by
`syrResidue`. Waits are listed in chronological order. -/
theorem syrFold_eq_residueSum (k : ℕ) (as : List ℕ) (x : ZMod (3^k)) :
    as.foldl (fun y a => ((2 : ZMod (3^k))⁻¹)^a * (3*y+1)) x =
      3^as.length * ((2 : ZMod (3^k))⁻¹)^as.sum * x +
      (syrResidueSum (syrInvTwo k) as : ZMod (3^k)) := by
  induction as generalizing x with
  | nil => simp [syrResidueSum]
  | cons a as ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.sum_cons, syrResidueSum,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, syrInvTwo_cast,
      pow_add, pow_one]
    ring

/-- On a genuine Syracuse orbit the sampled waits reproduce the deterministic
residue at every precision covered by the path length. -/
theorem syrFold_path {k n : ℕ} (hk : k ≤ n) (x : ℕ) :
    (syrPath n x).foldl (fun y a => ((2 : ZMod (3^k))⁻¹)^a * (3*y+1)) 0 =
      (syrIter n x : ZMod (3^k)) := by
  rw [syrFold_eq_residueSum, mul_zero, zero_add, ZMod.natCast_eq_natCast_iff]
  exact (syrResidue hk x).symm

/-! ## Pair-splitting cancellation -/

/-- Positive Fourier phase, in turns. -/
noncomputable def pairPhase (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- The two splits of a total waiting time of three have numerators five and seven. -/
theorem pair_split_phase (θ : ℝ) :
    (pairPhase (5 * θ) + pairPhase (7 * θ)) / 2 =
      pairPhase (6 * θ) * (Real.cos (2 * Real.pi * θ) : ℂ) := by
  let t : ℂ := (2 * Real.pi * θ : ℝ)
  rw [Complex.ofReal_cos, Complex.cos]
  rw [add_comm (Complex.exp _) (Complex.exp _)]
  change (pairPhase (5 * θ) + pairPhase (7 * θ)) / 2 =
    pairPhase (6 * θ) * ((Complex.exp (-t * Complex.I) + Complex.exp (t * Complex.I)) / 2)
  unfold pairPhase
  push_cast
  dsimp [t]
  push_cast
  rw [mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> ring_nf

theorem norm_pair_split_phase (θ : ℝ) :
    ‖(pairPhase (5 * θ) + pairPhase (7 * θ)) / 2‖ = |Real.cos (2 * Real.pi * θ)| := by
  rw [pair_split_phase, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [show ‖pairPhase (6 * θ)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]

/-- Distance to the nearest integer, with the tie convention of Mathlib's `round`. -/
noncomputable def integerDistance (u : ℝ) : ℝ := |u - round u|

theorem integerDistance_le (u : ℝ) (z : ℤ) : integerDistance u ≤ |u - z| :=
  round_le u z

theorem abs_cos_pi_le_quadratic (u : ℝ) :
    |Real.cos (Real.pi * u)| ≤ 1 - 2 * integerDistance u ^ 2 := by
  let v : ℝ := u - round u
  have hv : |v| ≤ 1/2 := abs_sub_round u
  have ht : |Real.pi * v| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]
  have hp : |Real.pi * v| ≤ Real.pi := ht.trans (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (Real.pi * v) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩
  calc
    |Real.cos (Real.pi * u)| = |Real.cos (Real.pi * v + (round u : ℝ) * Real.pi)| := by
      congr 3
      dsimp [v]
      ring
    _ = Real.cos (Real.pi * v) := by
      rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
        one_mul, abs_of_nonneg hc]
    _ ≤ 1 - 2 / Real.pi ^ 2 * (Real.pi * v) ^ 2 := Real.cos_le_one_sub_mul_cos_sq hp
    _ = 1 - 2 * integerDistance u ^ 2 := by
      unfold integerDistance
      rw [sq_abs]
      dsimp [v]
      field_simp [Real.pi_ne_zero]

theorem abs_cos_pi_le_exp (u : ℝ) :
    |Real.cos (Real.pi * u)| ≤ Real.exp (-2 * integerDistance u ^ 2) := by
  refine (abs_cos_pi_le_quadratic u).trans ?_
  linarith [Real.add_one_le_exp (-2 * integerDistance u ^ 2)]

/-- Reindex two independent waits (minus one each) by total excess and first split. -/
def pairTotalEquiv : (ℕ × ℕ) ≃ Σ s : ℕ, Fin (s+1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun p := (p.2.val, p.1 - p.2.val)
  left_inv := by rintro ⟨u,v⟩; simp
  right_inv := by
    rintro ⟨s, ⟨u,hu⟩⟩
    have he : u + (s-u) = s := by omega
    exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (· + 1) he)).mpr rfl)

/-! ### Conditioning independent geometric waits on their pair totals

The list is ordered latest pair first. Its entry `s` encodes the total `s+2`.
A choice `i : Fin (s+1)` gives the chronological waits `i+1, s+1-i`. -/

/-- The sample space of ordered splits of prescribed positive pair sums. -/
def PairSplits : List ℕ → Type
  | [] => PUnit
  | s :: ss => Fin (s + 1) × PairSplits ss

instance pairSplitsFintype (ss : List ℕ) : Fintype (PairSplits ss) := by
  induction ss with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons s ss ih => exact inferInstanceAs (Fintype (Fin (s + 1) × PairSplits ss))

theorem card_pairSplits (ss : List ℕ) :
    Fintype.card (PairSplits ss) = (ss.map (· + 1)).prod := by
  induction ss with
  | nil => exact Fintype.card_punit
  | cons s ss ih =>
    change Fintype.card (Fin (s + 1) × PairSplits ss) = _
    simp [ih]

/-- Joint mass of the actual independent geometric waits along a split path. -/
def pairPathMass : (ss : List ℕ) → PairSplits ss → ℚ
  | [], _ => 1
  | s :: ss, c =>
    (1 / 2 : ℚ) ^ (c.1.val + 1) * (1 / 2 : ℚ) ^ (s + 1 - c.1.val) *
      pairPathMass ss c.2

theorem pairPathMass_eq (ss : List ℕ) (c : PairSplits ss) :
    pairPathMass ss c = (1 / 2 : ℚ) ^ (ss.map (· + 2)).sum := by
  induction ss with
  | nil => simp [pairPathMass]
  | cons s ss ih =>
    change (1/2 : ℚ) ^ (c.1.val + 1) * _ * _ = _
    rw [← pow_add, show c.1.val + 1 + (s + 1 - c.1.val) = s + 2 by have := c.1.isLt; omega,
      ih c.2, ← pow_add]
    rfl

/-- Dividing joint geometric mass by the probability of the prescribed totals gives
the uniform law on all split paths. -/
theorem conditioned_pair_mass (ss : List ℕ) (c : PairSplits ss) :
    pairPathMass ss c / (∑ d : PairSplits ss, pairPathMass ss d) =
      (Fintype.card (PairSplits ss) : ℚ)⁻¹ := by
  simp only [pairPathMass_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_mul_eq_div_div_swap, div_self (by positivity), one_div]

/-- Apply both individual Syracuse steps for each pair, starting at offset zero. -/
def splitSyracuseOffset {N : ℕ} (q : ZMod N) : (ss : List ℕ) → PairSplits ss → ZMod N
  | [], _ => 0
  | s :: ss, c =>
    q ^ (s + 1 - c.1.val) *
      (3 * (q ^ (c.1.val + 1) * (3 * splitSyracuseOffset q ss c.2 + 1)) + 1)

/-- Conditional characteristic factor at effective frequency `z`, after extracting
the common denominator of the two waits. -/
noncomputable def pairSplitFactor {N : ℕ} [NeZero N] (s : ℕ) (z : ZMod N) : ℂ :=
  (s + 1 : ℂ)⁻¹ * ∑ i : Fin (s+1),
    ZMod.stdAddChar (z * (3 + (2 : ZMod N) ^ (i.val + 1)))

/-- Frequency transport is determined entirely by the successive pair totals. -/
noncomputable def pairSplitFactors {N : ℕ} [NeZero N] (q : ZMod N) :
    List ℕ → ZMod N → List ℂ
  | [], _ => []
  | s :: ss, ξ =>
    let z := ξ * q ^ (s+2)
    pairSplitFactor s z :: pairSplitFactors q ss (z * 9)

private theorem split_two_steps {N : ℕ} (q x : ZMod N) (hq : q * 2 = 1)
    (s : ℕ) (i : Fin (s+1)) :
    q ^ (s+1-i.val) * (3 * (q ^ (i.val+1) * (3*x+1)) + 1) =
      q ^ (s+2) * (9*x + (3+2^(i.val+1))) := by
  have he : s + 2 = (s+1-i.val) + (i.val+1) := by have := i.isLt; omega
  have hu : q ^ (i.val+1) * 2 ^ (i.val+1) = 1 := by rw [← mul_pow, hq, one_pow]
  rw [he, pow_add]
  linear_combination -(q ^ (s+1-i.val)) * hu

private theorem split_two_steps_char {N : ℕ} [NeZero N] (q x ξ : ZMod N) (hq : q * 2 = 1)
    (s : ℕ) (i : Fin (s+1)) :
    ZMod.stdAddChar (ξ * (q ^ (s+1-i.val) * (3 * (q ^ (i.val+1) * (3*x+1)) + 1))) =
      ZMod.stdAddChar (ξ * q ^ (s+2) * (3+2^(i.val+1))) *
      ZMod.stdAddChar (ξ * q ^ (s+2) * 9 * x) := by
  rw [split_two_steps q x hq s i, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Given all pair totals, the exact Fourier transform of the `2m`-step Syracuse
offset is a product of one-pair averages. `q` is the inverse of two modulo `N`. -/
theorem conditioned_pair_product {N : ℕ} [NeZero N] (q : ZMod N) (hq : q * 2 = 1)
    (ss : List ℕ) (ξ : ZMod N) :
    (Fintype.card (PairSplits ss) : ℂ)⁻¹ *
        (∑ c : PairSplits ss, ZMod.stdAddChar (ξ * splitSyracuseOffset q ss c)) =
      (pairSplitFactors q ss ξ).prod := by
  classical
  induction ss generalizing ξ with
  | nil =>
    change (Fintype.card PUnit : ℂ)⁻¹ * (∑ _ : PUnit, ZMod.stdAddChar (ξ * 0)) = 1
    simp
  | cons s ss ih =>
    change (Fintype.card (Fin (s+1) × PairSplits ss) : ℂ)⁻¹ *
      (∑ c : Fin (s+1) × PairSplits ss, ZMod.stdAddChar
        (ξ * (q ^ (s+1-c.1.val) * (3 * (q ^ (c.1.val+1) *
          (3 * splitSyracuseOffset q ss c.2 + 1)) + 1)))) = _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_inv_rev, Fintype.sum_prod_type, pairSplitFactors, List.prod_cons, pairSplitFactor]
    rw [← ih]
    simp_rw [split_two_steps_char q _ ξ hq s, ← Finset.mul_sum, ← Finset.sum_mul]
    ring

/-- Recover the chronological waiting times for a split path. -/
def splitWaits : (ss : List ℕ) → PairSplits ss → List ℕ
  | [], _ => []
  | s :: ss, c => splitWaits ss c.2 ++ [c.1.val + 1, s + 1 - c.1.val]

theorem splitWaits_length (ss : List ℕ) (c : PairSplits ss) :
    (splitWaits ss c).length = 2 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [splitWaits, ih, Nat.mul_add]

theorem splitSyracuseOffset_eq_foldl {N : ℕ} (q : ZMod N)
    (ss : List ℕ) (c : PairSplits ss) :
    splitSyracuseOffset q ss c =
      (splitWaits ss c).foldl (fun x a ↦ q ^ a * (3*x+1)) 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [splitSyracuseOffset, splitWaits, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih]

private theorem stdAddChar_nat_mul_phase {N : ℕ} [NeZero N] (z : ZMod N) (c : ℕ) :
    ZMod.stdAddChar (z * (c : ZMod N)) = pairPhase ((c : ℝ) * (z.val / N)) := by
  have hx : ((z.val * (c : ℤ) : ℤ) : ZMod N) = z * c := by
    simp
  rw [← hx, ZMod.stdAddChar_coe]
  unfold pairPhase
  congr 1
  push_cast
  ring

/-- At total three the two factors have exactly the elementary cosine modulus. -/
theorem norm_pairSplitFactor_three {N : ℕ} [NeZero N] (z : ZMod N) :
    ‖pairSplitFactor 1 z‖ = |Real.cos (2 * Real.pi * (z.val / N))| := by
  unfold pairSplitFactor
  rw [Fin.sum_univ_two]
  norm_num only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two,
    pow_one, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, OfNat.ofNat_ne_zero,
    Nat.reducePow, Nat.reduceMul]
  rw [show (5 : ZMod N) = ((5 : ℕ) : ZMod N) by norm_num,
      show (7 : ZMod N) = ((7 : ℕ) : ZMod N) by norm_num,
      stdAddChar_nat_mul_phase, stdAddChar_nat_mul_phase]
  push_cast
  rw [one_div, mul_comm (2 : ℂ)⁻¹, ← div_eq_mul_inv]
  exact norm_pair_split_phase _

theorem norm_pairSplitFactor_le_one {N : ℕ} [NeZero N] (s : ℕ) (z : ZMod N) :
    ‖pairSplitFactor s z‖ ≤ 1 := by
  have hc (y : ZMod N) : ‖ZMod.stdAddChar y‖ = 1 := Circle.norm_coe _
  unfold pairSplitFactor
  rw [norm_mul, norm_inv]
  have hs : ‖(s : ℂ) + 1‖ = (s : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hs]
  calc
    _ ≤ ((s : ℝ) + 1)⁻¹ * (∑ _ : Fin (s+1), (1 : ℝ)) := by
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (hc _).le
    _ = 1 := by simp [show (s : ℝ) + 1 ≠ 0 by positivity]

/-- Sum of squared distances contributed by the conditioned pairs of total three. -/
noncomputable def pairDistanceSum {N : ℕ} [NeZero N] (q : ZMod N) :
    List ℕ → ZMod N → ℝ
  | [], _ => 0
  | s :: ss, ξ =>
    let z := ξ * q ^ (s+2)
    (if s = 1 then integerDistance (2 * (z.val / N)) ^ 2 else 0) +
      pairDistanceSum q ss (z * 9)

theorem norm_pairSplitFactors_le_exp {N : ℕ} [NeZero N] (q : ZMod N)
    (ss : List ℕ) (ξ : ZMod N) :
    ‖(pairSplitFactors q ss ξ).prod‖ ≤ Real.exp (-2 * pairDistanceSum q ss ξ) := by
  induction ss generalizing ξ with
  | nil => simp [pairSplitFactors, pairDistanceSum]
  | cons s ss ih =>
    simp only [pairSplitFactors, List.prod_cons, norm_mul, pairDistanceSum, mul_add,
      Real.exp_add]
    gcongr
    · split_ifs with h
      · subst s
        rw [norm_pairSplitFactor_three]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          abs_cos_pi_le_exp (2 * (((ξ * q ^ (1+2)).val : ℝ) / N))
      · simpa using norm_pairSplitFactor_le_one s (ξ * q ^ (s+2))
    · exact ih _

/-- The accumulated cancellation bound for the conditional Fourier coefficient itself. -/
theorem conditioned_pair_fourier_decay {N : ℕ} [NeZero N] (q : ZMod N) (hq : q * 2 = 1)
    (ss : List ℕ) (ξ : ZMod N) :
    ‖(Fintype.card (PairSplits ss) : ℂ)⁻¹ *
      (∑ c : PairSplits ss, ZMod.stdAddChar (ξ * splitSyracuseOffset q ss c))‖ ≤
      Real.exp (-2 * pairDistanceSum q ss ξ) := by
  rw [conditioned_pair_product q hq]
  exact norm_pairSplitFactors_le_exp q ss ξ

/-! ## Averaging the conditional product over independent pair totals -/

section PairDisintegration

open Finset

/-- Expectation from offset zero after independent positive geometric waits.
The recursion conditions on the latest wait, whose value is `a+1`. -/
noncomputable def geometricOrbitMean {N : ℕ} (q : ZMod N) :
    ℕ → (ZMod N → ℂ) → ℂ
  | 0, f => f 0
  | n+1, f => ∑' a : ℕ, (1/2 : ℂ)^(a+1) *
      geometricOrbitMean q n (fun y ↦ f (q^(a+1) * (3*y+1)))

private theorem geomWait_hasSum : HasSum (fun a : ℕ ↦ (1/2 : ℝ)^(a+1)) 1 := by
  convert hasSum_geometric_two.mul_right (1/2 : ℝ) using 1 <;> norm_num [pow_succ]

private theorem geom_weight_norm (a : ℕ) : ‖(1/2 : ℂ)^(a+1)‖ = (1/2 : ℝ)^(a+1) := by
  rw [norm_pow]
  norm_num

private theorem geom_summable {g : ℕ → ℂ} {B : ℝ} (hg : ∀ a, ‖g a‖ ≤ B) :
    Summable (fun a ↦ (1/2 : ℂ)^(a+1) * g a) := by
  apply (geomWait_hasSum.summable.mul_right B).of_norm_bounded
  intro a
  rw [norm_mul, geom_weight_norm]
  exact mul_le_mul_of_nonneg_left (hg a) (by positivity)

theorem norm_geometricOrbitMean_le {N : ℕ} (q : ZMod N) (n : ℕ) (f : ZMod N → ℂ)
    {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) : ‖geometricOrbitMean q n f‖ ≤ B := by
  induction n generalizing f with
  | zero => exact hB 0
  | succ n ih =>
    let g (a : ℕ) := geometricOrbitMean q n (fun y ↦ f (q^(a+1) * (3*y+1)))
    have hg (a : ℕ) : ‖g a‖ ≤ B := ih _ (fun _ ↦ hB _)
    have hsum := geom_summable hg
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
    calc
      _ ≤ ∑' a : ℕ, (1/2 : ℝ)^(a+1) * B := by
        refine hsum.norm.tsum_le_tsum (fun a ↦ ?_) (geomWait_hasSum.summable.mul_right _)
        simpa only [norm_mul, geom_weight_norm] using mul_le_mul_of_nonneg_left (hg a)
          (by positivity : 0 ≤ (1/2 : ℝ)^(a+1))
      _ = B := by rw [tsum_mul_right, geomWait_hasSum.tsum_eq, one_mul]

private theorem geometricOrbitMean_mul {N : ℕ} (q : ZMod N) (n : ℕ) (z : ℂ)
    (f : ZMod N → ℂ) :
    geometricOrbitMean q n (fun x ↦ z * f x) = z * geometricOrbitMean q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [geometricOrbitMean]
    simp_rw [ih _]
    simp_rw [mul_left_comm _ z, tsum_mul_left]

private theorem geometricOrbitMean_sum {N : ℕ} [NeZero N] (q : ZMod N) (n : ℕ)
    {α : Type*} [Fintype α] (f : α → ZMod N → ℂ) :
    geometricOrbitMean q n (fun x ↦ ∑ i, f i x) = ∑ i, geometricOrbitMean q n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [geometricOrbitMean]
    simp_rw [ih _, Finset.mul_sum]
    apply Summable.tsum_finsetSum
    intro i _
    apply geom_summable (B := ‖f i‖)
    exact fun a ↦ norm_geometricOrbitMean_le _ _ _ (fun x ↦ norm_le_pi_norm (f i) _)

/-- Outer product expectation of independent pair totals. The list entries are the
totals minus two, latest pair first. Each total `s+2` has probability `(s+1)/2^(s+2)`. -/
noncomputable def pairTotalsMean : ℕ → (List ℕ → ℂ) → ℂ
  | 0, g => g []
  | m+1, g => ∑' s : ℕ, ((s+1 : ℂ) * (1/2 : ℂ)^(s+2)) *
      pairTotalsMean m (fun ss ↦ g (s :: ss))

private theorem geom_pair_fibers (F : ℕ → ℕ → ℂ) {B : ℝ} (hB : ∀ u v, ‖F u v‖ ≤ B) :
    (∑' v : ℕ, (1/2 : ℂ)^(v+1) * ∑' u : ℕ, (1/2 : ℂ)^(u+1) * F u v) =
      ∑' s : ℕ, (1/2 : ℂ)^(s+2) * ∑ a : Fin (s+1), F a.val (s - a.val) := by
  let w (p : ℕ × ℕ) := (1/2 : ℂ)^(p.1+1) * ((1/2 : ℂ)^(p.2+1) * F p.2 p.1)
  have hpos : 0 ≤ (fun a : ℕ ↦ (1/2 : ℝ)^(a+1)) := fun _ ↦ by positivity
  have hs : Summable w := by
    apply ((geomWait_hasSum.summable.mul_of_nonneg geomWait_hasSum.summable hpos hpos).mul_right B).of_norm_bounded
    intro p
    simp only [w, norm_mul, geom_weight_norm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB _ _) (by positivity)
  let e := pairTotalEquiv.symm.trans (Equiv.prodComm ℕ ℕ)
  calc
    _ = ∑' p, w p := by rw [hs.tsum_prod]; simp only [w, tsum_mul_left]
    _ = ∑' z, w (e z) := (e.tsum_eq w).symm
    _ = ∑' s : ℕ, ∑ a : Fin (s+1), w (e ⟨s,a⟩) := by
      simpa only [Function.comp_apply, tsum_fintype] using (e.summable_iff.mpr hs).tsum_sigma
    _ = _ := by
      apply tsum_congr
      intro s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change (1/2 : ℂ)^(s-a.val+1) * ((1/2 : ℂ)^(a.val+1) * _) = _
      rw [← mul_assoc, ← pow_add, show s-a.val+1+(a.val+1) = s+2 by have := a.isLt; omega]
      rfl

private def splitPairTest {N : ℕ} (q : ZMod N) (s : ℕ) (f : ZMod N → ℂ)
    (a : Fin (s+1)) (y : ZMod N) : ℂ :=
  f (q^(s+1-a.val) * (3*(q^(a.val+1) * (3*y+1))+1))

private theorem geom_pair_step {N : ℕ} [NeZero N] (q : ZMod N)
    (n : ℕ) (f : ZMod N → ℂ) :
    geometricOrbitMean q (n+2) f =
      ∑' s : ℕ, ((s+1 : ℂ) * (1/2 : ℂ)^(s+2)) *
        geometricOrbitMean q n (fun y ↦ (s+1 : ℂ)⁻¹ * ∑ a, splitPairTest q s f a y) := by
  let F (u v : ℕ) := geometricOrbitMean q n (fun y ↦
    f (q^(v+1) * (3 * (q^(u+1) * (3*y+1)) + 1)))
  have hF (u v : ℕ) : ‖F u v‖ ≤ ‖f‖ := norm_geometricOrbitMean_le _ _ _ (fun _ ↦ norm_le_pi_norm _ _)
  change (∑' v : ℕ, (1/2 : ℂ)^(v+1) * ∑' u : ℕ, (1/2 : ℂ)^(u+1) * F u v) = _
  rw [geom_pair_fibers F hF]
  apply tsum_congr
  intro s
  rw [geometricOrbitMean_mul, geometricOrbitMean_sum]
  have he (a : Fin (s+1)) : F a.val (s-a.val) = geometricOrbitMean q n (splitPairTest q s f a) := by
    unfold F splitPairTest
    rw [show s-a.val+1 = s+1-a.val by have := a.isLt; omega]
  simp_rw [he]
  have hn : (s+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  field_simp

/-- Uniform conditional mean over the split paths of a specified vector of pair totals. -/
noncomputable def pairConditionalMean {N : ℕ} (q : ZMod N) (ss : List ℕ) (f : ZMod N → ℂ) : ℂ :=
  (Fintype.card (PairSplits ss) : ℂ)⁻¹ * ∑ c, f (splitSyracuseOffset q ss c)

private theorem pairConditionalMean_cons {N : ℕ} (q : ZMod N)
    (s : ℕ) (ss : List ℕ) (f : ZMod N → ℂ) :
    pairConditionalMean q (s::ss) f =
      pairConditionalMean q ss (fun y ↦ (s+1 : ℂ)⁻¹ * ∑ a, splitPairTest q s f a y) := by
  change (Fintype.card (Fin (s+1) × PairSplits ss) : ℂ)⁻¹ *
      (∑ c : Fin (s+1) × PairSplits ss, splitPairTest q s f c.1 (splitSyracuseOffset q ss c.2)) =
    (Fintype.card (PairSplits ss) : ℂ)⁻¹ *
      ∑ d : PairSplits ss, (s+1 : ℂ)⁻¹ * ∑ a, splitPairTest q s f a (splitSyracuseOffset q ss d)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add_one,
    mul_inv_rev, Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]
  congr 2
  rw [Finset.sum_comm]

/-- Disintegration of the true independent geometric waiting process for every finite observable. -/
theorem geometricOrbitMean_eq_pairTotalsMean {N : ℕ} [NeZero N] (q : ZMod N)
    (m : ℕ) (f : ZMod N → ℂ) :
    geometricOrbitMean q (2*m) f = pairTotalsMean m (fun ss ↦ pairConditionalMean q ss f) := by
  induction m generalizing f with
  | zero =>
    change f 0 = (Fintype.card PUnit : ℂ)⁻¹ * ∑ _ : PUnit, f 0
    simp
  | succ m ih =>
    rw [Nat.mul_succ, geom_pair_step]
    simp only [pairTotalsMean]
    apply tsum_congr
    intro s
    rw [ih]
    simp only [pairConditionalMean_cons]

/-- The unconditional characteristic function after `2*m` independent geometric waits is
the expectation of the product of the conditional single-pair Fourier factors. -/
theorem geometricOrbitMean_pair_product {N : ℕ} [NeZero N] (q : ZMod N) (hq : q * 2 = 1)
    (m : ℕ) (ξ : ZMod N) :
    geometricOrbitMean q (2*m) (fun x ↦ ZMod.stdAddChar (ξ*x)) =
      pairTotalsMean m (fun ss ↦ (pairSplitFactors q ss ξ).prod) := by
  rw [geometricOrbitMean_eq_pairTotalsMean]
  congr 1
  funext ss
  exact conditioned_pair_product q hq ss ξ

theorem pairTotalsMean_one (m : ℕ) : pairTotalsMean m (fun _ ↦ 1) = 1 := by
  have hg : (∑' a : ℕ, (1/2 : ℂ)^(a+1)) = 1 := by
    have hs := (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℂ)‖ < 1)).mul_right (1/2 : ℂ)
    convert hs.tsum_eq using 1 <;> norm_num [pow_succ]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pairTotalsMean, ih, mul_one]
    have he := geom_pair_fibers (fun _ _ ↦ 1) (B := 1) (fun _ _ ↦ by simp)
    simpa only [mul_one, hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add_one, mul_comm ((1/2 : ℂ)^(_+2))] using he.symm

end PairDisintegration

/-! ## Identifying the independent-wait expectation with the finite law -/

/-- Expectations of geometric-wait paths commute with reduction of the residue ring. -/
theorem geometricOrbitMean_map {N M : ℕ} (ρ : ZMod N →+* ZMod M) (q : ZMod N)
    (n : ℕ) (f : ZMod M → ℂ) :
    geometricOrbitMean q n (fun x => f (ρ x)) = geometricOrbitMean (ρ q) n f := by
  induction n generalizing f with
  | zero => simp [geometricOrbitMean]
  | succ n ih =>
    simp only [geometricOrbitMean]
    apply tsum_congr
    intro a
    simp only [map_mul, map_pow, map_add, map_ofNat, map_one]
    rw [ih (fun x => f (ρ q ^ (a + 1) * (3 * x + 1)))]

private theorem syrProj_inv_two (k : ℕ) :
    syrProj k ((2 : ZMod (3^(k+1)))⁻¹) = (2 : ZMod (3^k))⁻¹ := by
  have hu (m : ℕ) : (2 : ZMod (3^m)) * (2 : ZMod (3^m))⁻¹ = 1 := by
    exact ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right m)
  apply left_inv_eq_right_inv (a := (2 : ZMod (3^k)))
  · have h := congrArg (syrProj k) (hu (k+1))
    simp only [map_mul, map_one, map_ofNat] at h
    simpa only [mul_comm] using h
  · exact hu _

/-- Test-function version of the exact one-wait kernel identity. -/
theorem syrKernel_hasSum_test (k : ℕ) (x : ZMod (3^k)) (f : ZMod (3^k) → ℂ) :
    HasSum (fun a : ℕ => (1 / 2 : ℂ)^(a+1) *
      f (((2 : ZMod (3^k))⁻¹)^(a+1) * (3*x+1)))
      (∑ y, (syrKernel k x y : ℂ) * f y) := by
  have h := hasSum_sum (s := Finset.univ) (fun y (_ : y ∈ Finset.univ) =>
    (Complex.hasSum_ofReal.mpr (syrKernel_hasSum k x y)).mul_right (f y))
  simp only [Complex.ofReal_ratCast] at h
  apply h.congr_fun
  intro a
  simp [apply_ite, ite_mul, Finset.sum_ite_eq]

/-- Running independent positive geometric waits at the terminal modulus for
`k` steps gives the exact level-`k` law against every complex test function. -/
theorem geometricOrbitMean_syrLaw (k : ℕ) (f : ZMod (3^k) → ℂ) :
    geometricOrbitMean (2 : ZMod (3^k))⁻¹ k f = ∑ x, (syrLaw k x : ℂ) * f x := by
  induction k with
  | zero =>
    simp [geometricOrbitMean, syrLaw, syrLawQ]
    congr 1
  | succ k ih =>
    rw [geometricOrbitMean]
    let q : ZMod (3^(k+1)) := (2 : ZMod (3^(k+1)))⁻¹
    have he (a : ℕ) :
        geometricOrbitMean q k (fun y => f (q^(a+1)*(3*y+1))) =
          ∑ x : ZMod (3^k), (syrLaw k x : ℂ) *
            f (q^(a+1)*(3*(x.val : ZMod (3^(k+1)))+1)) := by
      have h := geometricOrbitMean_map (syrProj k) q k
        (fun z => f (q^(a+1) * (3*(z.val : ZMod (3^(k+1)))+1)))
      simp only [syr_affine_lift] at h
      rw [h]
      unfold q at *
      rw [syrProj_inv_two, ih]
    change (∑' a : ℕ, (1 / 2 : ℂ)^(a+1) *
      geometricOrbitMean q k (fun y => f (q^(a+1)*(3*y+1)))) = _
    simp_rw [he]
    have h := hasSum_sum (s := Finset.univ) (fun (x : ZMod (3^k)) (_ : x ∈ Finset.univ) =>
      (syrKernel_hasSum_test (k+1) x.val f).mul_left (syrLaw k x : ℂ))
    calc
      _ = ∑ x : ZMod (3^k), (syrLaw k x : ℂ) *
          ∑ y, (syrKernel (k+1) x.val y : ℂ) * f y := by
        apply HasSum.tsum_eq (h.congr_fun ?_)
        intro a
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        dsimp [q]
        ring
      _ = _ := by
        simp only [syrLaw, syrLawQ, Complex.ofReal_ratCast, Rat.cast_sum, Rat.cast_mul,
          Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]

/-- The finite characteristic function is the independent-wait expectation. -/
theorem fourier_syrLaw_eq_geometricOrbitMean (k : ℕ) (ξ : ZMod (3^k)) :
    fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ =
      geometricOrbitMean (2 : ZMod (3^k))⁻¹ k (fun x => eMod (3^k) (ξ*x)) :=
  (geometricOrbitMean_syrLaw k _).symm

/-- Disintegration of the even-level Syracuse Fourier coefficient over independent
pair totals. The integrand is the product of the conditional split factors. -/
theorem fourier_syrLaw_pair_product (m : ℕ) (ξ : ZMod (3 ^ (2 * m))) :
    fourierCoeff (3 ^ (2 * m)) (fun x => (syrLaw (2 * m) x : ℂ)) ξ =
      pairTotalsMean m (fun ss =>
        (pairSplitFactors ((2 : ZMod (3 ^ (2 * m)))⁻¹) ss ξ).prod) := by
  rw [fourier_syrLaw_eq_geometricOrbitMean]
  apply geometricOrbitMean_pair_product
  exact ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime 2 _).mpr
    ((show Nat.Coprime 2 3 by decide).pow_right _))

/-! ## Axiom audit -/

#print axioms eMod_eq_exp
#print axioms eMod_zero
#print axioms eMod_add
#print axioms norm_eMod
#print axioms eMod_neg
#print axioms eMod_orthogonality
#print axioms fourierCoeff_zero
#print axioms fourier_inversion
#print axioms plancherel_zmod
#print axioms fourier_conv
#print axioms fourier_cyclicUniform
#print axioms cyclicUniform_sum_one
#print axioms fourier_cyclicUniform_three
#print axioms tv_fiber_smoothing_of_fourier
#print axioms syrPeriod_eq_order
#print axioms syrPeriod_pos
#print axioms syrWeight_nonneg
#print axioms syrWeight_sum_one
#print axioms syrKernel_nonneg
#print axioms syrKernel_apply_test
#print axioms syrKernel_sum_one
#print axioms syrLawQ_nonneg
#print axioms syrLawQ_apply_test
#print axioms syrLawQ_sum_one
#print axioms syrLaw_nonneg
#print axioms syrLaw_sum_one
#print axioms syrPeriod_pow
#print axioms syrLawQ_proj_test
#print axioms syrLawQ_proj
#print axioms syrLaw_proj
#print axioms syrLaw_mod_three
#print axioms syrLaw_mod_nine
#print axioms syrWeight_hasSum
#print axioms syr_inverse_exponent
#print axioms eMod_three_lift
#print axioms syrKernel_hasSum
#print axioms fourier_syrLaw_step
#print axioms syrWaitLaw_hasSum
#print axioms syrWaitLaw_sum_one
#print axioms syrWaitLaw_nonneg
#print axioms orderOf_two_zmod_three_pow
#print axioms syrWaitLaw_pow_two
#print axioms syrWaitLaw_eq_zero_of_not_isUnit
#print axioms syrWaitLaw_pos_iff_isUnit
#print axioms syrInvTwo_cast
#print axioms syrFold_eq_residueSum
#print axioms syrFold_path
#print axioms pair_split_phase
#print axioms norm_pair_split_phase
#print axioms integerDistance_le
#print axioms abs_cos_pi_le_quadratic
#print axioms abs_cos_pi_le_exp
#print axioms card_pairSplits
#print axioms pairPathMass_eq
#print axioms conditioned_pair_mass
#print axioms conditioned_pair_product
#print axioms splitWaits_length
#print axioms splitSyracuseOffset_eq_foldl
#print axioms norm_pairSplitFactor_three
#print axioms norm_pairSplitFactor_le_one
#print axioms norm_pairSplitFactors_le_exp
#print axioms conditioned_pair_fourier_decay
#print axioms norm_geometricOrbitMean_le
#print axioms geometricOrbitMean_eq_pairTotalsMean
#print axioms geometricOrbitMean_pair_product
#print axioms pairTotalsMean_one
#print axioms geometricOrbitMean_map
#print axioms syrKernel_hasSum_test
#print axioms geometricOrbitMean_syrLaw
#print axioms fourier_syrLaw_eq_geometricOrbitMean
#print axioms fourier_syrLaw_pair_product

end
end Collatz.Theory
