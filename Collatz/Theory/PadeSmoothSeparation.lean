import Collatz.Wave5.UnconditionalCircuits

/-!
# Padé separation for powers of three and powers of two

At the seed `9 - 8 = 1`, two adjacent diagonal approximants to the same
integer power give small independent integer rows. Their determinant proves
`moving_shift_cofactor_lower_bound` for arbitrary positive shifts.
The two-circuit slope is `5/2` and the per-circuit base is its square root.

The polynomial construction follows Bennett, Filaseta and Trifonov,
*On the factorization of consecutive integers*, §3. The archimedean
estimates and the block of 29 use elementary inequalities.
-/

namespace Collatz.Theory.PadeSmoothSeparation

open MeasureTheory Set Finset
open scoped Interval

noncomputable section

/-- The factorial normalization common to the three Padé integrals. -/
def padeScale (n b : ℕ) : ℝ :=
  ((2 * n + b + 1).factorial : ℝ) / (n.factorial * b.factorial * n.factorial)

/-- The degree-`n` Padé numerator at `z`. -/
def padeP (n b : ℕ) (z : ℝ) : ℝ :=
  padeScale n b * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ b * (z - u) ^ n

/-- Unsigned Padé denominator. The sign of the actual denominator is `(-1)^n`. -/
def padeQAbs (n b : ℕ) (z : ℝ) : ℝ :=
  padeScale n b * ∫ u in (0 : ℝ)..1, u ^ b * (1 - u) ^ n * (1 - u + z * u) ^ n

/-- The signed Padé denominator at `z`. -/
def padeQ (n b : ℕ) (z : ℝ) : ℝ := (-1) ^ n * padeQAbs n b z

/-- The factor left after removing the order-`2*n+1` zero of the error. -/
def padeE (n b : ℕ) (z : ℝ) : ℝ :=
  padeScale n b * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ n * (1 - z * u) ^ b

theorem padeScale_pos (n b : ℕ) : 0 < padeScale n b := by
  unfold padeScale
  positivity

/-- The diagonal Padé identity before specialization of the argument or exponent. -/
theorem pade_remainder (n b : ℕ) (z : ℝ) :
    padeP n b z - (1 - z) ^ (b + n + 1) * padeQ n b z = z ^ (2*n + 1) * padeE n b z := by
  let f := fun u : ℝ => u ^ n * (1 - u) ^ b * (z - u) ^ n
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h₁ : (∫ u in (0 : ℝ)..z, f u) = z ^ (2*n+1) *
      ∫ u in (0 : ℝ)..1, u ^ n * (1-u) ^ n * (1-z*u) ^ b := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f z
    simp only [smul_eq_mul, mul_zero, mul_one] at h
    rw [← h, show 2*n+1 = 1 + (n+n) by omega, pow_add, pow_one]
    rw [mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [f]
    rw [show z-z*u = z*(1-u) by ring, mul_pow, mul_pow, pow_add]
    ring
  have h₂ : (∫ u in z..1, f u) = (1-z) ^ (b+n+1) * (-1) ^ n *
      ∫ u in (0 : ℝ)..1, u ^ b * (1-u) ^ n * (1-u+z*u) ^ n := by
    have h := intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1) f (1-z) 1
    simp only [smul_eq_mul, mul_zero, mul_one, sub_zero, sub_sub_cancel] at h
    rw [← h, show b+n+1 = 1 + (b+n) by omega, pow_add, pow_one, mul_assoc, mul_assoc]
    congr 1
    simp_rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [f]
    rw [show z-(1-(1-z)*u) = (-1)*(1-z)*(1-u) by ring,
      show 1-(1-(1-z)*u) = (1-z)*u by ring,
      show 1-(1-z)*u = 1-u+z*u by ring]
    simp only [mul_pow, pow_add]
    ring
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 0 z)
    (hc.intervalIntegrable z 1)
  rw [h₁, h₂] at h
  unfold padeP padeQ padeQAbs padeE
  change padeScale n b * (∫ u in (0 : ℝ)..1, f u) - _ = _
  rw [← h]
  ring

private theorem pade_pos_integral {f : ℝ → ℝ} (hc : Continuous f)
    (hp : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f u) : 0 < ∫ u in (0 : ℝ)..1, f u := by
  apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
  · have hsub : Ioo (0:ℝ) 1 ⊆ {u | 0 ≤ f u} := fun u hu => (hp u hu).le
    have hcl := closure_minimal hsub (isClosed_le continuous_const hc)
    rw [closure_Ioo zero_ne_one] at hcl
    exact fun u hu => hcl ⟨hu.1.le, hu.2⟩
  · exact ⟨1/2, ⟨by norm_num, by norm_num⟩, hp _ ⟨by norm_num, by norm_num⟩⟩

theorem padeE_pos (n b : ℕ) {z : ℝ} (hz' : z ≤ 1) : 0 < padeE n b z := by
  apply mul_pos (padeScale_pos ..) (pade_pos_integral (by fun_prop) ?_)
  intro u hu
  have hu₀ := hu.1
  have hu₁ : 0 < 1-u := sub_pos.mpr hu.2
  have : 0 < 1-z*u := by nlinarith [mul_nonneg (sub_nonneg.mpr hz') hu₀.le]
  positivity

theorem padeQAbs_pos (n b : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < padeQAbs n b z := by
  apply mul_pos (padeScale_pos ..) (pade_pos_integral (by fun_prop) ?_)
  intro u hu
  have hu₀ := hu.1
  have hu₁ : 0 < 1-u := sub_pos.mpr hu.2
  positivity

/-- Adjacent degrees at the same target exponent give independent rows at every
interior point. Their signed errors agree in sign and their denominators alternate. -/
private theorem pade_det_ne_zero_on_unit (n b : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    padeP n (b+1) z * padeQ (n+1) b z - padeP (n+1) b z * padeQ n (b+1) z ≠ 0 := by
  have h₀ := pade_remainder n (b+1) z
  have h₁ := pade_remainder (n+1) b z
  rw [show b+1+n+1 = b+(n+1)+1 by omega] at h₀
  have h : padeP n (b+1) z * padeQ (n+1) b z - padeP (n+1) b z * padeQ n (b+1) z =
      -((-1 : ℝ)^n) * (z^(2*n+1)*padeE n (b+1) z*padeQAbs (n+1) b z +
        z^(2*(n+1)+1)*padeE (n+1) b z*padeQAbs n (b+1) z) := by
    unfold padeQ at *
    rw [pow_succ (-1 : ℝ) n] at *
    linear_combination (-((-1 : ℝ)^n)*padeQAbs (n+1) b z)*h₀ -
      (((-1 : ℝ)^n)*padeQAbs n (b+1) z)*h₁
  rw [h]
  have e₀ := padeE_pos n (b+1) hz'
  have e₁ := padeE_pos (n+1) b hz'
  have q₀ := padeQAbs_pos n (b+1) hz.le
  have q₁ := padeQAbs_pos (n+1) b hz.le
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) (by positivity)

/-- The beta integral at two nonnegative integral exponents. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ a * (1-u) ^ b) =
      (a.factorial : ℝ) * b.factorial / (a+b+1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.add_zero,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  | succ b ih =>
    have hfun (u : ℝ) : u ^ a * (1-u) ^ (b+1) =
        u ^ a * (1-u) ^ b - u ^ (a+1) * (1-u) ^ b := by rw [pow_succ, pow_succ]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ih, ih]
    have he : a+1+b+1 = (a+b+1)+1 := by omega
    have he' : a+(b+1)+1 = (a+b+1)+1 := by omega
    rw [he, he', Nat.factorial_succ (a+b+1), Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp
    ring

private theorem choose_cast (N r : ℕ) (hr : r ≤ N) :
    (N.choose r : ℝ) = (N.factorial : ℝ) / (r.factorial * (N-r).factorial) := by
  apply (eq_div_iff (by positivity)).2
  have h := Nat.choose_mul_factorial_mul_factorial hr
  rw [← mul_assoc]
  exact_mod_cast h

private theorem padeP_moment (n b r : ℕ) (h : r ≤ n) :
    padeScale n b * (n.choose r : ℝ) *
      (∫ u in (0 : ℝ)..1, u ^ (n+(n-r)) * (1-u) ^ b) =
      ((2*n+b+1).choose r : ℝ) * ((2*n-r).choose n : ℝ) := by
  rw [integral_pow_mul_one_sub_pow, padeScale, choose_cast _ _ h,
    choose_cast _ _ (by omega : r ≤ 2*n+b+1), choose_cast _ _ (by omega : n ≤ 2*n-r)]
  rw [show 2*n-r-n = n-r by omega, show 2*n+b+1-r = n+(n-r)+b+1 by omega,
    show 2*n-r = n+(n-r) by omega]
  field_simp

private theorem padeQ_moment (n b r : ℕ) (h : r ≤ n) :
    padeScale n b * (n.choose r : ℝ) *
      (∫ u in (0 : ℝ)..1, u ^ (b+r) * (1-u) ^ (n+(n-r))) =
      ((b+r).choose r : ℝ) * ((2*n-r).choose n : ℝ) := by
  rw [integral_pow_mul_one_sub_pow, padeScale, choose_cast _ _ h,
    choose_cast _ _ (by omega : r ≤ b+r), choose_cast _ _ (by omega : n ≤ 2*n-r)]
  rw [show 2*n-r-n = n-r by omega, show 2*n-r = n+(n-r) by omega,
    show b+r+(n+(n-r))+1 = 2*n+b+1 by omega, Nat.add_sub_cancel]
  field_simp

/-- The integral numerator has explicit integer coefficients, in ascending order. -/
theorem padeP_eq_sum (n b : ℕ) (z : ℝ) :
    padeP n b z = ∑ r ∈ range (n+1), (-1 : ℝ)^(n-r) * (2*n+b+1).choose r *
      (2*n-r).choose n * z^r := by
  have hexp (u : ℝ) : u ^ n * (1-u) ^ b * (z-u) ^ n =
      ∑ r ∈ range (n+1), ((-1 : ℝ)^(n-r)*z^r*n.choose r) *
        (u ^ (n+(n-r)) * (1-u) ^ b) := by
    rw [sub_eq_add_neg z, add_pow, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [show -u = (-1)*u by ring, mul_pow, pow_add]
    ring
  unfold padeP
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by fun_prop) _ _), Finset.mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [intervalIntegral.integral_const_mul]
  linear_combination ((-1 : ℝ)^(n-r)*z^r) * padeP_moment n b r (by simpa using hr)

theorem padeQAbs_eq_sum (n b : ℕ) (z : ℝ) :
    padeQAbs n b z = ∑ r ∈ range (n+1), ((b+r).choose r : ℝ) *
      (2*n-r).choose n * z^r := by
  have hexp (u : ℝ) : u ^ b * (1-u) ^ n * (1-u+z*u) ^ n =
      ∑ r ∈ range (n+1), (z^r*n.choose r) *
        (u ^ (b+r) * (1-u) ^ (n+(n-r))) := by
    rw [add_comm (1-u) (z*u), add_pow, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [mul_pow, pow_add, pow_add]
    ring
  unfold padeQAbs
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by fun_prop) _ _), Finset.mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [intervalIntegral.integral_const_mul]
  linear_combination z^r * padeQ_moment n b r (by simpa using hr)

/-- At the seed `9-8=1`, the common denominator of the two evaluations divides
`9^n` for every degree and target exponent. -/
theorem pade_cleared (n b : ℕ) :
    ∃ P Q : ℤ, (P : ℝ) = 9^n*padeP n b (1/9) ∧ (Q : ℝ) = 9^n*padeQ n b (1/9) := by
  refine ⟨∑ r ∈ range (n+1), (-1 : ℤ)^(n-r)*(2*n+b+1).choose r*(2*n-r).choose n*9^(n-r),
    (-1)^n * ∑ r ∈ range (n+1), ((b+r).choose r : ℤ)*(2*n-r).choose n*9^(n-r), ?_, ?_⟩
  · push_cast
    rw [padeP_eq_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro r hr
    have h : n-r+r = n := by have := mem_range.mp hr; omega
    rw [← h, pow_add (9:ℝ) (n-r) r]
    simp only [h, div_pow, one_pow]
    field_simp
  · push_cast
    rw [padeQ, padeQAbs_eq_sum, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro r hr
    have h : n-r+r = n := by have := mem_range.mp hr; omega
    rw [← h, pow_add (9:ℝ) (n-r) r]
    simp only [h, div_pow, one_pow]
    field_simp

private theorem padeE_moment (n b r : ℕ) (h : r ≤ b) :
    padeScale n b * (b.choose r : ℝ) *
      (∫ u in (0 : ℝ)..1, u ^ (n+r) * (1-u) ^ n) =
      ((n+r).choose r : ℝ) * ((2*n+b+1).choose (b-r) : ℝ) := by
  rw [integral_pow_mul_one_sub_pow, padeScale, choose_cast _ _ h,
    choose_cast _ _ (by omega : r ≤ n+r), choose_cast _ _ (by omega : b-r ≤ 2*n+b+1)]
  rw [show 2*n+b+1-(b-r) = n+r+n+1 by omega, Nat.add_sub_cancel]
  field_simp

theorem padeE_eq_sum (n b : ℕ) (z : ℝ) :
    padeE n b z = ∑ r ∈ range (b+1), ((n+r).choose r : ℝ) *
      (2*n+b+1).choose (b-r) * (-z)^r := by
  have hexp (u : ℝ) : u ^ n * (1-u) ^ n * (1-z*u) ^ b =
      ∑ r ∈ range (b+1), ((-z)^r*b.choose r) *
        (u ^ (n+r) * (1-u) ^ n) := by
    rw [show 1-z*u = (-z)*u + 1 by ring, add_pow, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [mul_pow, one_pow, pow_add]
    ring
  unfold padeE
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by fun_prop) _ _), Finset.mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [intervalIntegral.integral_const_mul]
  linear_combination (-z)^r * padeE_moment n b r (by simpa using hr)

open Polynomial

private def coeffPoly (N : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
  ∑ r ∈ range (N+1), monomial r (c r)

private theorem eval_coeffPoly (N : ℕ) (c : ℕ → ℤ) (z : ℝ) :
    (coeffPoly N c).eval₂ (Int.castRingHom ℝ) z = ∑ r ∈ range (N+1), (c r : ℝ)*z^r := by
  simp [coeffPoly, eval₂_finsetSum, eval₂_monomial]

private theorem degree_coeffPoly (N : ℕ) (c : ℕ → ℤ) : (coeffPoly N c).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun r hr => (natDegree_monomial_le _).trans (by simpa using hr)

/-- Numerator of the signed diagonal approximant, as an integer polynomial. -/
def padePolyP (n b : ℕ) : ℤ[X] :=
  coeffPoly n fun r => (-1 : ℤ)^(n-r)*(2*n+b+1).choose r*(2*n-r).choose n

/-- Denominator of the signed diagonal approximant, as an integer polynomial. -/
def padePolyQ (n b : ℕ) : ℤ[X] :=
  coeffPoly n fun r => (-1 : ℤ)^n*(b+r).choose r*(2*n-r).choose n

/-- Residual polynomial after division by the exact power of the variable. -/
def padePolyE (n b : ℕ) : ℤ[X] :=
  coeffPoly b fun r => (-1 : ℤ)^r*(n+r).choose r*(2*n+b+1).choose (b-r)

private theorem degree_coeffPoly_eq (N : ℕ) (c : ℕ → ℤ) (hc : c N ≠ 0) :
    (coeffPoly N c).natDegree = N := by
  apply (degree_coeffPoly N c).antisymm (le_natDegree_of_ne_zero ?_)
  simp only [coeffPoly, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq']
  rwa [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self N))]

theorem padePolyP_natDegree (n b : ℕ) : (padePolyP n b).natDegree = n := by
  apply degree_coeffPoly_eq
  have h := (Nat.choose_pos (show n ≤ 2*n+b+1 by omega)).ne'
  simp [show 2*n-n = n by omega, h]

theorem padePolyQ_natDegree (n b : ℕ) : (padePolyQ n b).natDegree = n := by
  apply degree_coeffPoly_eq
  have h := (Nat.choose_pos (show n ≤ b+n by omega)).ne'
  simp [show 2*n-n = n by omega, h]

theorem padePolyP_eval (n b : ℕ) (z : ℝ) :
    (padePolyP n b).eval₂ (Int.castRingHom ℝ) z = padeP n b z := by
  rw [padePolyP, eval_coeffPoly, padeP_eq_sum]
  push_cast
  rfl

theorem padePolyQ_eval (n b : ℕ) (z : ℝ) :
    (padePolyQ n b).eval₂ (Int.castRingHom ℝ) z = padeQ n b z := by
  rw [padePolyQ, eval_coeffPoly, padeQ, padeQAbs_eq_sum, Finset.mul_sum]
  push_cast
  apply sum_congr rfl
  intro r _
  ring

theorem padePolyE_eval (n b : ℕ) (z : ℝ) :
    (padePolyE n b).eval₂ (Int.castRingHom ℝ) z = padeE n b z := by
  rw [padePolyE, eval_coeffPoly, padeE_eq_sum]
  push_cast
  apply sum_congr rfl
  intro r _
  rw [show -z = (-1)*z by ring, mul_pow]
  ring

/-- The Padé remainder identity holds as an identity over the integers. -/
theorem pade_poly_remainder (n b : ℕ) :
    padePolyP n b - (1-X)^(b+n+1) * padePolyQ n b = X^(2*n+1)*padePolyE n b := by
  apply Polynomial.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
  apply Polynomial.funext
  intro z
  simp only [eval_map, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_one, eval₂_X, padePolyP_eval,
    padePolyQ_eval, padePolyE_eval, pade_remainder]

/-- The determinant at adjacent degrees is exactly a nonzero integer monomial. -/
theorem pade_det_monomial (n b : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧
      padePolyP n (b+1) * padePolyQ (n+1) b - padePolyP (n+1) b * padePolyQ n (b+1) =
        monomial (2*n+1) c := by
  let D := padePolyP n (b+1) * padePolyQ (n+1) b - padePolyP (n+1) b * padePolyQ n (b+1)
  let F := padePolyE n (b+1) * padePolyQ (n+1) b -
    X^2 * padePolyE (n+1) b * padePolyQ n (b+1)
  have hd : D = X^(2*n+1)*F := by
    have h₀ := pade_poly_remainder n (b+1)
    have h₁ := pade_poly_remainder (n+1) b
    rw [show b+1+n+1 = b+(n+1)+1 by omega] at h₀
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add] at h₁
    dsimp [D,F]
    linear_combination padePolyQ (n+1) b * h₀ - padePolyQ n (b+1) * h₁
  have hne : D ≠ 0 := by
    intro h
    have e := congrArg (fun p : ℤ[X] => p.eval₂ (Int.castRingHom ℝ) (1/9)) h
    simp only [D, eval₂_sub, eval₂_mul, eval₂_zero, padePolyP_eval, padePolyQ_eval] at e
    exact pade_det_ne_zero_on_unit n b (by norm_num : 0 < (1:ℝ)/9) (by norm_num) e
  have hf : F ≠ 0 := fun hz => hne (by rw [hd, hz, mul_zero])
  have hddeg : D.natDegree ≤ 2*n+1 := by
    apply (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add (degree_coeffPoly n _)
        (degree_coeffPoly (n+1) _)).trans_eq (by omega))
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add (degree_coeffPoly (n+1) _)
        (degree_coeffPoly n _)).trans_eq (by omega))
  rw [hd, natDegree_X_pow_mul _ hf] at hddeg
  have hc := eq_C_of_natDegree_le_zero (show F.natDegree ≤ 0 by omega)
  refine ⟨F.coeff 0, fun hz => hf (by simpa [hz] using hc), ?_⟩
  change D = _
  calc
    D = X^(2*n+1) * C (F.coeff 0) := hd.trans (congrArg _ hc)
    _ = _ := by rw [mul_comm, C_mul_X_pow_eq_monomial]

/-- The monomial formula extends independence to every nonzero real argument. -/
theorem pade_det_ne_zero (n b : ℕ) {z : ℝ} (hz : z ≠ 0) :
    padeP n (b+1) z * padeQ (n+1) b z - padeP (n+1) b z * padeQ n (b+1) z ≠ 0 := by
  obtain ⟨c, hc, hd⟩ := pade_det_monomial n b
  have h := congrArg (fun p : ℤ[X] => p.eval₂ (Int.castRingHom ℝ) z) hd
  simp only [eval₂_sub, eval₂_mul, padePolyP_eval, padePolyQ_eval, eval₂_monomial,
    Int.coe_castRingHom] at h
  rw [h]
  exact mul_ne_zero (by exact_mod_cast hc) (pow_ne_zero _ hz)

end
end Collatz.Theory.PadeSmoothSeparation

/-! ## Archimedean bounds at one ninth -/

namespace Collatz.Theory.PadeSmoothSeparation

open MeasureTheory Set
open scoped Interval

/-- A factorial bound with the linear saving needed to normalize both Padé rows. -/
theorem central_trinomial_bound (j : ℕ) :
    (j + 1) * (3 * j).factorial ≤ 27 ^ j * j.factorial ^ 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 3 * (j + 1) = 3*j+2+1 by omega, Nat.factorial_succ (3*j+2),
      Nat.factorial_succ (3*j+1), Nat.factorial_succ (3*j), Nat.factorial_succ j,
      pow_succ 27]
    have h : (j+2)*(3*j+3)*(3*j+2)*(3*j+1) ≤ 27*(j+1)^3*(j+1) := by
      nlinarith
    calc
      _ = ((j+2)*(3*j+3)*(3*j+2)*(3*j+1))*(3*j).factorial := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = (27*(j+1)^3)*((j+1)*(3*j).factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The factorial factors for both degrees in the row with exponent `2*(s+1)`. -/
theorem padeScale_row_le (s : ℕ) :
    padeScale s (s+1) ≤ 27^(s+1) ∧ padeScale (s+1) s ≤ 27^(s+1) := by
  have h : ((s+1 : ℕ) + 1 : ℝ) * ((3*(s+1)).factorial : ℝ) ≤
      (27:ℝ)^(s+1) * ((s+1).factorial : ℝ)^3 := by
    exact_mod_cast central_trinomial_bound (s+1)
  have hs : (0 : ℝ) < s.factorial := by positivity
  have hf : (0 : ℝ) < (3*s+2).factorial := by positivity
  rw [show 3*(s+1) = 3*s+2+1 by omega, Nat.factorial_succ (3*s+2),
    Nat.factorial_succ s] at h
  push_cast at h
  have hc : (0 : ℝ) < (s+1 : ℝ)^2 := by positivity
  have h' : (3:ℝ) * ((3*s+2).factorial : ℝ) ≤
      (27:ℝ)^(s+1)*((s:ℝ)+1)* (s.factorial : ℝ)^3 := by
    apply le_of_mul_le_mul_left (a := ((s:ℝ)+1)^2) _ hc
    nlinarith only [h, mul_nonneg (by positivity : 0 ≤ 3*((s:ℝ)+1)) hf.le]
  constructor
  · unfold padeScale
    rw [show 2*s+(s+1)+1=3*s+2 by omega, Nat.factorial_succ s]
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h', hf.le]
  · unfold padeScale
    rw [show 2*(s+1)+s+1=3*s+2+1 by omega, Nat.factorial_succ (3*s+2),
      Nat.factorial_succ s]
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ s+1)]

private theorem unit_interval_integral_le {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (h : ∀ u ∈ Icc (0:ℝ) 1, f u ≤ c) : (∫ u in (0:ℝ)..1, f u) ≤ c := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hf.intervalIntegrable ..)
    (g := fun _ => c) (continuous_const.intervalIntegrable ..) h

private theorem row_integrand_le {x y z M : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) (hM : x*y*z ≤ M)
    {a b c s : ℕ} (ha : s ≤ a) (hb : s ≤ b) (hc : s ≤ c) :
    x^a*y^b*z^c ≤ M^s := by
  calc
    _ ≤ x^s*y^s*z^s := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_of_le_one hx.1 hx.2 ha)
        (pow_le_pow_of_le_one hy.1 hy.2 hb) (pow_nonneg hy.1 _) (pow_nonneg hx.1 _))
        (pow_le_pow_of_le_one hz.1 hz.2 hc) (pow_nonneg hz.1 _)
        (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg hy.1 _))
    _ = (x*y*z)^s := by simp [mul_pow]
    _ ≤ M^s := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hx.1 hy.1) hz.1) hM _

/-- Geometric bounds at `1/9` after accounting for the evaluation denominators.
Both degrees `s` and `s+1` obey these estimates. -/
theorem pade_row_bounds {n b s : ℕ} (hn : s ≤ n) (hn' : n ≤ s+1)
    (hb : s ≤ b) (hb' : b ≤ s+1) (hscale : padeScale n b ≤ 27^(s+1)) :
    |(9:ℝ)^n*padeQ n b (1/9)| ≤ 243*40^s ∧
    |(9:ℝ)^b*padeE n b (1/9)| ≤ 243*(58:ℝ)^s := by
  have qpos := padeQAbs_pos n b (show (0:ℝ) ≤ 1/9 by norm_num)
  have epos := padeE_pos n b (show (1/9:ℝ) ≤ 1 by norm_num)
  have qint : (∫ u in (0:ℝ)..1, u^b*(1-u)^n*(1-u+1/9*u)^n) ≤ (40/243:ℝ)^s := by
    apply unit_interval_integral_le (by fun_prop)
    intro u hu
    obtain ⟨h₀,h₁⟩ := hu
    have h₁' : 0 ≤ 1-u := by linarith
    apply row_integrand_le ⟨h₀,h₁⟩ ⟨h₁',by linarith⟩
      ⟨by linarith,by linarith⟩ _ hb hn hn
    nlinarith [mul_nonneg (sq_nonneg (3*u-1)) (show 0≤4-3*u by linarith),
      mul_nonneg (sq_nonneg (3*u-2)) (show 0≤3*u+1 by linarith)]
  have eint : (∫ u in (0:ℝ)..1, u^n*(1-u)^n*(1-1/9*u)^b) ≤ (58/243:ℝ)^s := by
    apply unit_interval_integral_le (by fun_prop)
    intro u hu
    obtain ⟨h₀,h₁⟩ := hu
    have h₁' : 0 ≤ 1-u := by linarith
    apply row_integrand_le ⟨h₀,h₁⟩ ⟨h₁',by linarith⟩
      ⟨by linarith,by linarith⟩ _ hn hn hb
    nlinarith [mul_nonneg (sq_nonneg (2*u-1)) h₁', sq_nonneg (64*u-31)]
  have normbound {i : ℕ} (hi : i ≤ s+1) {x M : ℝ} (hx : 0 ≤ x) (hM : x ≤ M^s) :
      (9:ℝ)^i*(padeScale n b*x) ≤ 243*(243*M)^s := by
    calc
      _ ≤ 9^(s+1)*(27^(s+1)*(M^s)) := by
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9) hi)
          (mul_le_mul hscale hM hx (by positivity))
          (mul_nonneg (padeScale_pos ..).le hx) (by positivity)
      _ = _ := by
        rw [pow_succ, pow_succ (27:ℝ), show (243:ℝ)*M = 9*27*M by ring, mul_pow, mul_pow]
        ring
  constructor
  · simp only [padeQ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos qpos, abs_of_pos (by norm_num : (0:ℝ)<9)]
    unfold padeQAbs
    have := normbound hn' (le_of_lt ((mul_pos_iff_of_pos_left (padeScale_pos n b)).mp qpos)) qint
    norm_num at this ⊢
    exact this
  · rw [abs_of_pos (mul_pos (by positivity) epos)]
    unfold padeE
    have := normbound hb' (le_of_lt ((mul_pos_iff_of_pos_left (padeScale_pos n b)).mp epos)) eint
    norm_num at this ⊢
    exact this


/-- The Padé identity with all powers of nine cleared at the rational argument. -/
theorem pade_ninth_identity (n b : ℕ) :
    (9:ℝ)^(b+n+1)*(9^n*padeP n b (1/9)) -
    8^(b+n+1)*(9^n*padeQ n b (1/9)) = 9^b*padeE n b (1/9) := by
  have h := pade_remainder n b (1/9)
  rw [show 1-1/9=(8/9:ℝ) by norm_num, div_pow, div_pow, one_pow] at h
  have he : (9:ℝ)^(b+n+1)*9^n = 9^b*9^(2*n+1) := by
    rw [← pow_add, ← pow_add, show b+n+1+n=b+(2*n+1) by omega]
  calc
    _ = (9^(b+n+1)*9^n) * (padeP n b (1/9) -
          (8^(b+n+1)/9^(b+n+1))*padeQ n b (1/9)) := by
        field_simp
    _ = _ := by rw [h, he]; field_simp


/-- Explicit numerator and unscaled error bounds at the evaluation point. -/
theorem pade_ninth_numerator_and_error {n b s : ℕ} (hn : s ≤ n) (hn' : n ≤ s+1)
    (hb : s ≤ b) (hb' : b ≤ s+1) (hscale : padeScale n b ≤ 27^(s+1)) :
    |(9:ℝ)^n*padeP n b (1/9)| ≤ 243*40^s+243 ∧
    |padeP n b (1/9) - (8/9)^(b+n+1)*padeQ n b (1/9)| ≤
      243*58^s/9^(2*n+b+1) := by
  obtain ⟨hq,he⟩ := pade_row_bounds hn hn' hb hb' hscale
  have id := pade_ninth_identity n b
  have hR := pade_remainder n b (1/9)
  norm_num only [show (1-1/9:ℝ)=8/9 by norm_num] at hR
  constructor
  · have pbound := abs_add_le ((8:ℝ)^(b+n+1)*(9^n*padeQ n b (1/9)))
        (9^b*padeE n b (1/9))
    rw [← (show (9:ℝ)^(b+n+1)*(9^n*padeP n b (1/9)) =
        8^(b+n+1)*(9^n*padeQ n b (1/9)) + 9^b*padeE n b (1/9) by linarith only [id]),
      abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9^(b+n+1)), abs_mul (8^_),
      abs_of_pos (by positivity : (0:ℝ)<8^(b+n+1))] at pbound
    have ebase : (58:ℝ)^s ≤ 9^(b+n+1) := calc
      _ ≤ (9^2 : ℝ)^s := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 9^(2*s) := (pow_mul ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    apply le_of_mul_le_mul_left (a := (9:ℝ)^(b+n+1)) _ (by positivity)
    calc
      _ ≤ _ := pbound
      _ ≤ 9^(b+n+1)*(243*40^s) + 243*9^(b+n+1) :=
        add_le_add (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hq
          (abs_nonneg _) (by positivity)) (he.trans (by gcongr))
      _ = _ := by ring
  · rw [hR, abs_mul, abs_of_pos (by positivity : (0:ℝ)<(1/9)^(2*n+1)),
      div_pow, one_pow, le_div_iff₀ (by positivity)]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<9^b)] at he
    have expEq : (9:ℝ)^(2*n+b+1) = 9^(2*n+1)*9^b := by
      rw [← pow_add, show 2*n+1+b=2*n+b+1 by omega]
    rw [expEq]
    calc
      _ = 9^b*|padeE n b (1/9)| := by field_simp
      _ ≤ _ := he

end Collatz.Theory.PadeSmoothSeparation

/-! ## Cleared integer rows -/

namespace Collatz.Theory.PadeSmoothSeparation

/-- Comparison with any positive rational by an independent pair of cleared
Padé rows, with exponential bounds on the denominator and residual. -/
def RowSeparation : Prop :=
  ∀ (r a b : ℕ), 0 < r → 0 < a → 0 < b → ∃ P Q E : ℤ,
    (a : ℤ)*Q ≠ (b : ℤ)*P ∧ (81 : ℤ)^r*P - 64^r*Q = E ∧
    |Q| ≤ 8*40^r ∧ |E| ≤ 8*58^r

private theorem ninth_integer_row {s n b : ℕ} (hn : s ≤ n) (hn' : n ≤ s+1)
    (hb : s ≤ b) (hb' : b ≤ s+1) (hscale : padeScale n b ≤ 27^(s+1))
    (hsum : b+n+1 = 2*(s+1)) :
    ∃ P Q E : ℤ, (P:ℝ) = 9^n*padeP n b (1/9) ∧ (Q:ℝ) = 9^n*padeQ n b (1/9) ∧
      81^(s+1)*P-64^(s+1)*Q = E ∧ |Q| ≤ 8*40^(s+1) ∧ |E| ≤ 8*58^(s+1) := by
  obtain ⟨P,Q,hP,hQ⟩ := pade_cleared n b
  let E : ℤ := 81^(s+1)*P-64^(s+1)*Q
  have id := pade_ninth_identity n b
  rw [hsum, pow_mul, pow_mul, ← hP, ← hQ] at id
  have hE : (E:ℝ) = 9^b*padeE n b (1/9) := by
    dsimp [E]
    push_cast
    norm_num at id
    exact id
  have ⟨qb,eb⟩ := pade_row_bounds hn hn' hb hb' hscale
  rw [← hQ] at qb
  rw [← hE] at eb
  refine ⟨P,Q,E,hP,hQ,rfl,?_,?_⟩
  · exact_mod_cast qb.trans (show (243:ℝ)*40^s ≤ 8*40^(s+1) by
      rw [pow_succ (40:ℝ) s]; nlinarith only [show (0:ℝ) ≤ 40^s by positivity])
  · exact_mod_cast eb.trans (show (243:ℝ)*58^s ≤ 8*58^(s+1) by
      rw [pow_succ (58:ℝ) s]; nlinarith only [show (0:ℝ) ≤ 58^s by positivity])

/-- At every positive order one of the independent integer rows separates the
specified rational test vector. Its two geometric bounds are uniform in that vector. -/
theorem pade_row_separation : RowSeparation := by
  intro r a b hr _ha hb
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have scales := padeScale_row_le s
  obtain ⟨p,q,e,hp,hq,he,cq,ce⟩ := ninth_integer_row (s:=s) (n:=s) (b:=s+1)
    le_rfl (by omega) (by omega) le_rfl scales.1 (by omega)
  obtain ⟨p',q',e',hp',hq',he',cq',ce'⟩ := ninth_integer_row (s:=s) (n:=s+1) (b:=s)
    (by omega) le_rfl le_rfl (by omega) scales.2 (by omega)
  by_cases h : (a:ℤ)*q = b*p
  · refine ⟨p',q',e',?_,he',cq',ce'⟩
    intro h'
    have hdet : (p:ℤ)*q' - p'*q = 0 := by
      apply (mul_eq_zero.mp (show (b:ℤ)*(p*q'-p'*q) = 0 by
        linear_combination -q'*h+q*h')).resolve_left (by exact_mod_cast hb.ne')
    have hdet' : (p:ℝ)*q'-p'*q=0 := by exact_mod_cast hdet
    rw [hp,hq,hp',hq'] at hdet'
    apply pade_det_ne_zero s s (by norm_num : (1/9:ℝ) ≠ 0)
    apply (mul_eq_zero.mp (show ((9:ℝ)^s*9^(s+1))*_ = 0 by
      linear_combination hdet')).resolve_left (by positivity)
  · exact ⟨p,q,e,h,he,cq,ce⟩

/-! ## Comparison with an arbitrary positive shift -/

private theorem dyadic_block {a b : ℕ} (hab : a ≤ b) (h : 16*a^29 ≤ b^29) (r : ℕ) :
    16^(r/29)*a^r ≤ b^r := by
  have split : r = 29*(r/29)+r%29 := by omega
  calc
    16^(r/29)*a^r = (16*a^29)^(r/29)*a^(r%29) := by
      conv_lhs => arg 2; rw [split, pow_add, pow_mul]
      rw [mul_pow, mul_assoc]
    _ ≤ (b^29)^(r/29)*b^(r%29) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left hab _)
    _ = b^r := by rw [← pow_mul, ← pow_add, ← split]

private theorem row_gap {r a b D : ℕ} (rows : RowSeparation) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hz : 81^r*a + D = 64^r*b) :
    81^r ≤ 8*(D*40^r+b*58^r) := by
  obtain ⟨P,Q,E,hn,hE,hQ,he⟩ := rows r a b hr ha hb
  have hz' : (81:ℤ)^r*a + D = 64^r*b := by exact_mod_cast hz
  have eqn : (81:ℤ)^r*((b:ℤ)*P-a*Q) = E*b + D*Q := by
    linear_combination -(Q * hz') + (b:ℤ) * hE
  have lower : (1 : ℤ) ≤ |(b:ℤ)*P-a*Q| := by
    have hn' : (b:ℤ)*P-a*Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    have := abs_pos.mpr hn'
    omega
  have h := congrArg abs eqn
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (81:ℤ)^r by positivity)] at h
  have est : (81:ℤ)^r ≤ 8*(D*40^r+b*58^r) := calc
    (81:ℤ)^r = (81:ℤ)^r * 1 := (mul_one _).symm
    _ ≤ (81:ℤ)^r * |(b:ℤ)*P-a*Q| := mul_le_mul_of_nonneg_left lower (by positivity)
    _ = _ := h
    _ ≤ |E*b| + |(D:ℤ)*Q| := abs_add_le _ _
    _ = |E| * b + D * |Q| := by rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg b),
        abs_of_nonneg (Int.natCast_nonneg D)]
    _ ≤ (8*58^r)*b+D*(8*40^r) := by gcongr
    _ = _ := by ring
  exact_mod_cast est

set_option exponentiation.threshold 1024 in
/-- Moving-shift separation in integer powers. A block of twenty-nine saves a
factor of sixteen in both estimates for the cleared row. -/
theorem moving_shift_max_pow_of_rows (rows : RowSeparation) {t D k m d e : ℕ}
    (hD : 0 < D) (hd : 0 < d) (he : 0 < e) (ht : t = 3^k*d)
    (hV : t+D = 2^m*e) :
    t ≤ 2^644*(max D (max d e))^47 := by
  let r := min (k/4) (m/6)
  let W := max d e
  let M := max D W
  let a := 3^(k-4*r)*d
  let b := 2^(m-6*r)*e
  have ha : 0 < a := Nat.mul_pos (by positivity) hd
  have hb : 0 < b := Nat.mul_pos (by positivity) he
  have rk : r ≤ k/4 := min_le_left _ _
  have rm : r ≤ m/6 := min_le_right _ _
  have ht' : t = 81^r*a := by
    calc
      _ = 3^k*d := ht
      _ = (3^4)^r*(3^(k-4*r)*d) := by rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by rfl
  have hV' : t+D = 64^r*b := by
    calc
      _ = 2^m*e := hV
      _ = (2^6)^r*(2^(m-6*r)*e) := by rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by rfl
  have hsize : t ≤ 81^(r+1)*W := by
    rcases le_total (k/4) (m/6) with hk | hm
    · have r' : r = k/4 := min_eq_left hk
      rw [ht']
      have ha' : a ≤ 81*W := Nat.mul_le_mul
        ((Nat.pow_le_pow_right (n:=3) (by decide) (show k-4*r ≤ 4 by omega)).trans (by decide))
        (le_max_left _ _)
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ ha'
    · have r' : r = m/6 := min_eq_right hm
      have hb' : b ≤ 81*W := Nat.mul_le_mul
        ((Nat.pow_le_pow_right (n:=2) (by decide) (show m-6*r ≤ 6 by omega)).trans (by decide))
        (le_max_right _ _)
      calc
        _ ≤ t+D := Nat.le_add_right _ _
        _ = _ := hV'
        _ ≤ 81^r*(81*W) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hb'
        _ = _ := by rw [pow_succ, mul_assoc]
  have hDM : D ≤ M := le_max_left _ _
  have hWM : W ≤ M := le_max_right _ _
  have hM : 0 < M := lt_of_lt_of_le hD hDM
  have hU : 16^(r/29) ≤ 2^10*M := by
    by_cases hr : r=0
    · simp only [hr, Nat.zero_div, pow_zero]; omega
    have hz : 81^r*a+D = 64^r*b := ht' ▸ hV'
    have gap := row_gap rows (by omega : 0<r) ha hb hz
    let U := 16^(r/29)
    have c₁ : U*40^r ≤ 81^r := dyadic_block (by decide) (by decide) r
    have c₂ : U*58^r ≤ 64^r := dyadic_block (by decide) (by decide) r
    have one : 1 ≤ 81^r := Nat.succ_le_of_lt (by positivity : 0 < 81^r)
    have dBound : D ≤ M*81^r := by simpa using (Nat.mul_le_mul hDM one)
    have tBound : t ≤ 81*M*81^r := by
      calc
        _ ≤ 81^(r+1)*W := hsize
        _ ≤ 81^(r+1)*M := Nat.mul_le_mul_left _ hWM
        _ = _ := by rw [pow_succ]; ring
    have big : U*81^r ≤ (2^10*M)*81^r := calc
      _ ≤ U*(8*(D*40^r+b*58^r)) := Nat.mul_le_mul_left _ gap
      _ = 8*(D*(U*40^r)+b*(U*58^r)) := by ring
      _ ≤ 8*(D*81^r+b*64^r) := by gcongr
      _ = 8*(D*81^r+(t+D)) := by rw [mul_comm b, ← hV']
      _ ≤ 8*(M*81^r+(81*M*81^r+M*81^r)) := by gcongr
      _ ≤ _ := by ring_nf; omega
    exact Nat.le_of_mul_le_mul_right big (by positivity)
  have expon : r+1 ≤ 29*(r/29+1) := by omega
  have powers (q : ℕ) : ((2:ℕ)^184)^q = (16^q)^46 := by
    rw [show ((2:ℕ)^184) = 16^46 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm 46 q]
  have total : t ≤ 2^644*M^47 := calc
    _ ≤ 81^(r+1)*W := hsize
    _ ≤ 81^(29*(r/29+1))*M := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) expon) hWM
    _ ≤ (2^184)^(r/29+1)*M := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = ((16^(r/29))^46*2^184)*M := by rw [pow_succ ((2:ℕ)^184) (r/29), powers]
    _ ≤ ((2^10*M)^46*2^184)*M := by gcongr
    _ = 2^644*M^47 := by
      rw [mul_pow, ← pow_mul, pow_succ M 46, show 644 = 10*46+184 by decide, pow_add]
      exact (show ∀ x y z w : ℕ, x*y*z*w = x*z*(y*w) by intros; ring) _ _ _ _
  exact total

set_option exponentiation.threshold 11000 in
/-- Either the shift accounts for the size of the input or a cofactor grows
at least as a fixed power of it. -/
theorem moving_shift_pow_of_rows (rows : RowSeparation) {t D k m d e : ℕ}
    (hD : 0 < D) (hd : 0 < d) (he : 0 < e) (ht : t = 3^k*d)
    (hV : t+D = 2^m*e) :
    t ≤ 2^10749*D^47 ∨ t ≤ (max d e)^50 := by
  let W := max d e
  let M := max D W
  have total : t ≤ 2^644*M^47 := moving_shift_max_pow_of_rows rows hD hd he ht hV
  have h₁ : D ≤ 2^215*D := Nat.le_mul_of_pos_left _ (by positivity)
  have h₂ : 2^215 ≤ 2^215*D := Nat.le_mul_of_pos_right _ hD
  by_cases small : W ≤ 2^215*D
  · left
    have hM : M ≤ 2^215*D := max_le h₁ small
    calc
      _ ≤ 2^644*M^47 := total
      _ ≤ 2^644*(2^215*D)^47 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  · right
    have lo := (lt_of_not_ge small).le
    have hW : D ≤ W := h₁.trans lo
    have pBound : (2:ℕ)^644 ≤ (2^215)^3 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
    calc
      _ ≤ 2^644*W^47 := by simpa only [M, max_eq_right hW] using total
      _ ≤ W^3*W^47 := Nat.mul_le_mul_right _ (pBound.trans (Nat.pow_le_pow_left (h₂.trans lo) _))
      _ = W^50 := by rw [← pow_add]

/-- Uniform power bound for both cofactors and the shift, allowing zero exponents. -/
theorem moving_shift_max_pow {t D k m d e : ℕ} (hD : 0 < D) (hd : 0 < d) (he : 0 < e)
    (ht : t = 3^k*d) (hV : t+D = 2^m*e) :
    t ≤ 2^644 * (max D (max d e))^47 :=
  moving_shift_max_pow_of_rows pade_row_separation hD hd he ht hV

end Collatz.Theory.PadeSmoothSeparation


/-! ## Two-circuit and open-path estimates -/

namespace Collatz.Theory.PadeSmoothSeparation

open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth

private theorem logb_le_of_pow_product {A B t D : ℕ} (ht : 0 < t) (hD : 0 < D)
    (bound : t ≤ 2^A * D^B) : Real.logb 2 t ≤ A + B * Real.logb 2 D := by
  have base : (1:ℝ) < 2 := by norm_num
  have cap := Real.logb_le_logb_of_le base (by exact_mod_cast ht : 0 < (t:ℝ))
    (show (t:ℝ) ≤ (2:ℝ)^A * (D:ℝ)^B by exact_mod_cast bound)
  rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one base, mul_one] at cap

/-- Taking logarithms preserves both branches of the integer power estimate. -/
theorem logb_window_of_pow_window {A B C t D d e : ℕ} (ht : 0 < t) (hD : 0 < D)
    (window : t ≤ 2^A * D^B ∨ t ≤ (max d e)^C) :
    Real.logb 2 t ≤ A + B * Real.logb 2 D ∨
      Real.logb 2 t ≤ C * max (Real.logb 2 d) (Real.logb 2 e) := by
  have pos : 0 < (t:ℝ) := by exact_mod_cast ht
  have base : (1:ℝ) < 2 := by norm_num
  rcases window with h | h
  · exact Or.inl (logb_le_of_pow_product ht hD h)
  · right
    have cap := Real.logb_le_logb_of_le base pos
      (show (t:ℝ) ≤ ((max d e:ℕ):ℝ)^C by exact_mod_cast h)
    rw [Real.logb_pow] at cap
    rcases le_total d e with hde | hed
    · rw [max_eq_right hde] at cap
      exact cap.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _))
    · rw [max_eq_left hed] at cap
      exact cap.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _))

/-- Transport a separation estimate for positive integers to the shift
and cofactors of two consecutive maximal circuits. The first fall is arbitrary. -/
theorem circuitWindow_of_movingShift {A B C F : ℝ} (hB : 0 ≤ B)
    (separate : ∀ {t D k m d e : ℕ}, 0 < t → 0 < D → 0 < k → 0 < m → 0 < d → 0 < e →
      t = 3^k*d → t+D = 2^m*e →
      Real.logb 2 t ≤ A + B * Real.logb 2 D ∨
        Real.logb 2 t ≤ F + C * max (Real.logb 2 d) (Real.logb 2 e))
    {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight x ≤ A + B * a.fall ∨
      bitHeight x ≤ F + C * max (cofactorBits a x) (cofactorBits b y) := by
  obtain ⟨d, hk, hl, hx, hy, _⟩ := f
  obtain ⟨e, hh, _, hy', _, _⟩ := g
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  have he : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at hy')
  let D := 2 ^ a.fall - 1
  let t := 3 ^ a.rise * d
  have hf : 1 < (2 : ℕ) ^ a.fall := one_lt_pow₀ (by decide) hl.ne'
  have hD : 0 < D := by dsimp [D]; omega
  have ht : 0 < t := Nat.mul_pos (by positivity) hd
  have hs : t+D = 2^(a.fall+b.rise)*e := calc
    _ = 2^a.fall * (y+1) := by dsimp [t,D]; rw [← hy, Nat.mul_add_one]; omega
    _ = _ := by rw [hy', pow_add, Nat.mul_assoc]
  have base : (1:ℝ) < 2 := by norm_num
  have start : bitHeight x ≤ Real.logb 2 t := by
    apply Real.logb_le_logb_of_le base (by positivity : 0 < (x:ℝ)+1)
    exact_mod_cast hx.le.trans (Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
  rcases separate ht hD hk (by omega) hd he rfl hs with h | h
  · have hfall : Real.logb 2 D ≤ a.fall := calc
      _ ≤ Real.logb 2 ((2:ℝ)^a.fall) :=
        Real.logb_le_logb_of_le base (by exact_mod_cast hD)
          (by exact_mod_cast Nat.sub_le (2^a.fall) 1)
      _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one base, mul_one]
    exact Or.inl (start.trans (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfall hB))))
  · right
    simpa [cofactorBits, cofactor, hx, hy', Nat.mul_div_cancel_left _ (by positivity :
      0 < (2:ℕ)^a.rise), Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^b.rise),
      Real.logb] using start.trans h

private theorem edge_cost_bits {x y : ℕ} {c : Circuit} (h : c.Fits x y) :
    bitHeight y + (delta-1)*cofactorBits c x + (c.fall-1:ℝ) ≤ delta*bitHeight x := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lo := (step_loss_bounds h).1
  have id := step_loss_identity h
  unfold bitHeight cofactorBits
  field_simp [htwo]
  nlinarith only [id, lo]

private theorem cofactorBits_nonneg_of_fits {x y : ℕ} {a : Circuit} (f : a.Fits x y) :
    0 ≤ cofactorBits a x := by
  obtain ⟨d, _, _, hx, _, _⟩ := f
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  change 0 ≤ Real.logb 2 (cofactor a x)
  apply Real.logb_nonneg (by norm_num)
  simp only [cofactor, hx, Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^a.rise)]
  exact_mod_cast hd

/-- A common bound on the two window slopes saves `(δ - 1) / L` in
the pair exponent. The threshold's constant affects only the additive term. -/
theorem twoCircuit_of_separation_window {A L : ℝ} (hL : 0 < L)
    {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z)
    (window : bitHeight x ≤ A + L * a.fall ∨
      bitHeight x ≤ A + L * max (cofactorBits a x) (cofactorBits b y)) :
    bitHeight z ≤ (delta^2-(delta-1)/L)*bitHeight x + delta+(delta-1)*A/L := by
  have hδ : 1 ≤ delta := by
    rw [delta, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hu := cofactorBits_nonneg_of_fits f
  have hv := cofactorBits_nonneg_of_fits g
  have hf : 0 ≤ (a.fall:ℝ) := Nat.cast_nonneg _
  have hg : (1:ℝ) ≤ b.fall := by exact_mod_cast g.choose_spec.2.1
  have paid : bitHeight z ≤ delta^2*bitHeight x -
      (delta-1)*(a.fall+cofactorBits a x+cofactorBits b y) + delta := by
    have left := mul_le_mul_of_nonneg_left (edge_cost_bits f) (zero_le_one.trans hδ)
    have extra := mul_nonneg (sq_nonneg (delta-1)) hu
    nlinarith only [left, edge_cost_bits g, hg, hf, extra]
  have height : bitHeight x ≤ A + L*(a.fall+cofactorBits a x+cofactorBits b y) := by
    rcases window with h | h
    · exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hL.le))
    · have bound : max (cofactorBits a x) (cofactorBits b y) ≤
          a.fall+cofactorBits a x+cofactorBits b y := max_le (by linarith) (by linarith)
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound hL.le))
  have savings := mul_le_mul_of_nonneg_left height (sub_nonneg.mpr hδ)
  field_simp [hL]
  nlinarith only [mul_le_mul_of_nonneg_right paid hL.le, savings]

private theorem delta_enclosure : 158496/100000 < delta ∧ delta < 158497/100000 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold delta
  constructor
  · apply (lt_div_iff₀ htwo).mpr
    linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · apply (div_lt_iff₀ htwo).mpr
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The two-circuit slope and its square root both improve on the
classical exponents. -/
theorem sub_delta_constants : (5/2 : ℝ) < delta^2 ∧ Real.sqrt (5/2) < delta := by
  have lo := delta_enclosure.1
  have hs : (5/2:ℝ) < delta^2 := by
    nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 158496/100000) lo]
  exact ⟨hs, sqrt_pair_exponent_lt hs⟩

/-- Separation of the cofactors of two powers with an arbitrary positive
shift. Neither factorization needs to extract a maximal prime power. -/
theorem moving_shift_cofactor_lower_bound {t D k m d e : ℕ} (hD : 0 < D)
    (hd : 0 < d) (he : 0 < e) (ht : t = 3^k*d) (hV : t+D = 2^m*e) :
    Real.logb 2 t ≤ 10749 + 47 * Real.logb 2 D ∨
      Real.logb 2 t ≤ 50 * max (Real.logb 2 d) (Real.logb 2 e) := by
  have htpos : 0 < t := ht ▸ Nat.mul_pos (by positivity) hd
  exact_mod_cast logb_window_of_pow_window htpos hD
    (moving_shift_pow_of_rows pade_row_separation hD hd he ht hV)

/-- Any two consecutive maximal circuits satisfy the same affine height bound,
including pairs whose first fall is arbitrarily long. -/
theorem twoCircuit_sub_delta_sq_unconditional {x y z : ℕ} {a b : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight z ≤ (5/2 : ℝ) * bitHeight x + 10 := by
  have window := circuitWindow_of_movingShift (A := 644) (F := 644) (B := 47) (C := 47)
    (by norm_num) (by
      intro t D k m d e ht hD _ _ hd he hT hV
      have bound := moving_shift_max_pow hD hd he hT hV
      rcases le_total (max d e) D with h | h
      · rw [max_eq_left h] at bound
        exact Or.inl (by exact_mod_cast logb_le_of_pow_product ht hD bound)
      · rw [max_eq_right h] at bound
        right
        rcases le_total d e with hde | hed
        · rw [max_eq_right hde] at bound
          have cap : Real.logb 2 t ≤ 644 + 47 * Real.logb 2 e := by
            exact_mod_cast logb_le_of_pow_product ht he bound
          exact cap.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))
        · rw [max_eq_left hed] at bound
          have cap : Real.logb 2 t ≤ 644 + 47 * Real.logb 2 d := by
            exact_mod_cast logb_le_of_pow_product ht hd bound
          exact cap.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)))) f g
  have hp := twoCircuit_of_separation_window (by norm_num) f g window
  have ⟨lo, hi⟩ := delta_enclosure
  have hs : delta^2-(delta-1)/47 ≤ 5/2 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  have h₀ : 0 ≤ bitHeight x := Real.logb_nonneg (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) x] : 1 ≤ (x:ℝ)+1)
  linarith only [hp, mul_le_mul_of_nonneg_right hs h₀, hi]

/-- Total odd steps on an arbitrary positive open circuit path. The explicit
base satisfies the strict inequality in `sub_delta_constants`. -/
theorem multiCircuit_sub_delta_base_unconditional {x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (hx : 0 < x) :
    (circuitOdds cs : ℝ) ≤ 13 * cs.length * bitHeight x * (Real.sqrt (5/2))^cs.length := by
  have cap := affine_pair_odd_ceiling (by norm_num) (by norm_num)
    (@twoCircuit_sub_delta_sq_unconditional) p hx
  have coeff : delta*(1+10/(5/2-1)) ≤ 13 := by linarith only [delta_enclosure.2]
  have h₀ : 0 ≤ bitHeight x := Real.logb_nonneg (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) x] : 1 ≤ (x:ℝ)+1)
  exact cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg _)) h₀)
    (pow_nonneg (Real.sqrt_nonneg _) _))

end Collatz.Theory.PadeSmoothSeparation

#print axioms Collatz.Theory.PadeSmoothSeparation.padeScale_pos
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_remainder
#print axioms Collatz.Theory.PadeSmoothSeparation.padeE_pos
#print axioms Collatz.Theory.PadeSmoothSeparation.padeQAbs_pos
#print axioms Collatz.Theory.PadeSmoothSeparation.integral_pow_mul_one_sub_pow
#print axioms Collatz.Theory.PadeSmoothSeparation.padeP_eq_sum
#print axioms Collatz.Theory.PadeSmoothSeparation.padeQAbs_eq_sum
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_cleared
#print axioms Collatz.Theory.PadeSmoothSeparation.padeE_eq_sum
#print axioms Collatz.Theory.PadeSmoothSeparation.padePolyP_natDegree
#print axioms Collatz.Theory.PadeSmoothSeparation.padePolyQ_natDegree
#print axioms Collatz.Theory.PadeSmoothSeparation.padePolyP_eval
#print axioms Collatz.Theory.PadeSmoothSeparation.padePolyQ_eval
#print axioms Collatz.Theory.PadeSmoothSeparation.padePolyE_eval
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_poly_remainder
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_det_monomial
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_det_ne_zero
#print axioms Collatz.Theory.PadeSmoothSeparation.central_trinomial_bound
#print axioms Collatz.Theory.PadeSmoothSeparation.padeScale_row_le
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_row_bounds
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_ninth_identity
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_ninth_numerator_and_error
#print axioms Collatz.Theory.PadeSmoothSeparation.pade_row_separation
#print axioms Collatz.Theory.PadeSmoothSeparation.moving_shift_max_pow_of_rows
#print axioms Collatz.Theory.PadeSmoothSeparation.moving_shift_pow_of_rows
#print axioms Collatz.Theory.PadeSmoothSeparation.moving_shift_max_pow
#print axioms Collatz.Theory.PadeSmoothSeparation.logb_window_of_pow_window
#print axioms Collatz.Theory.PadeSmoothSeparation.circuitWindow_of_movingShift
#print axioms Collatz.Theory.PadeSmoothSeparation.twoCircuit_of_separation_window
#print axioms Collatz.Theory.PadeSmoothSeparation.sub_delta_constants
#print axioms Collatz.Theory.PadeSmoothSeparation.moving_shift_cofactor_lower_bound
#print axioms Collatz.Theory.PadeSmoothSeparation.twoCircuit_sub_delta_sq_unconditional
#print axioms Collatz.Theory.PadeSmoothSeparation.multiCircuit_sub_delta_base_unconditional
