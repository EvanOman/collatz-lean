import Collatz.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Wave 254 — Unitary Polar Factorization, Algebraic Kernel Theorem, Exact Girth-10 `G_∞` Algebra, and Parity-Free Syracuse Cycle Bridge

This standalone module (`Collatz.Wave254.TransferMatrixPolarAndGirth10Algebra`) establishes
four 100% unconditional, pure-algebraic theorem families (zero numerical grid bins, zero
external hypotheses, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Exact Unitary Polar Factorization, Gram Invariance, Closed-Form Singular Values,
   Determinant Law, Zero-Error Hermitian Trace Moments, and Strict Commutator Contraction**
   for the finite-field Syracuse transfer matrix `M_p(ξ; u)` on `ZMod p` (`p ≥ 5` prime).
2. **Exact Algebraic Kernel Theorem for `M_p(ξ; 1)`**: exact characterization of `ker`,
   invertibility, and `finrank ℂ (ker (M_p(ξ; 1))) = if 2 ∣ orderOf (3 : (ZMod p)ˣ) then (p - 1) / orderOf (3 : (ZMod p)ˣ) else 0`,
   together with `2 ∣ r_3 ↔ (-1 : (ZMod p)ˣ) ∈ ⟨3⟩` and exact `0`-coordinate vanishing.
3. **Exact Girth-10 Solvable Affine Group `G_∞` Algebra & Adelic-Trinity Injectivity**:
   metabelian group `G_∞ ≤ ℚ ⋊ (ℤ × ℤ)`, exact length-10 relator `[g₂⁻¹, g₁⁻¹] * [g₂, g₁⁻²] = 1`
   (both in `G_∞` and on `M_p(ξ; u)` for every prime `p ≥ 5`), pure-algebraic proof of exact
   Cayley girth `10` (zero non-trivial freely reduced relators of length `≤ 9`), and the
   `{2, 3, ∞}` Adelic-Trinity injectivity lemmas.
4. **Universal Parity-Free Syracuse Cycle Bridge directly on frozen `Collatz.Statement`**:
   exact affine orbit & cycle identity `x₀ * (2^S - 3^K) = Q(w)`, nontrivial odd cycle floor
   `5 ≤ x_i` (`5^K * 2^S ≤ 16^K`), and universal parity-free `L`-step multiplicative Karp
   cycle exclusion theorems in pure integer arithmetic.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace Collatz.Wave254.TransferMatrixPolarAndGirth10Algebra

open scoped BigOperators Matrix
open Classical

/-! ## Part 1: Unitary Polar Factorization, Gram Law, Determinant, & Strict Contraction on `ZMod p` -/

section TransferMatrix

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Helper: `2 ≠ 0` in `ZMod p` for prime `p ≥ 5`. -/
lemma two_ne_zero_zmod (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Helper: `3 ≠ 0` in `ZMod p` for prime `p ≥ 5`. -/
lemma three_ne_zero_zmod (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Helper: `2 * 3⁻¹ ≠ 0` in `ZMod p` for prime `p ≥ 5`. -/
lemma two_mul_three_inv_ne_zero (hp5 : 5 ≤ p) : (2 : ZMod p) * (3 : ZMod p)⁻¹ ≠ 0 :=
  mul_ne_zero (two_ne_zero_zmod p hp5) (inv_ne_zero (three_ne_zero_zmod p hp5))

/-- Unit `3` in `(ZMod p)ˣ` for prime `p ≥ 5`. -/
noncomputable def threeUnit (hp5 : 5 ≤ p) : (ZMod p)ˣ :=
  Units.mk0 (3 : ZMod p) (three_ne_zero_zmod p hp5)

/-- Multiplicative order `r_3(p) = orderOf (3 : (ZMod p)ˣ)`. -/
noncomputable def orderThree (hp5 : 5 ≤ p) : ℕ :=
  orderOf (threeUnit p hp5)

lemma orderThree_pos (hp5 : 5 ≤ p) : 0 < orderThree p hp5 :=
  orderOf_pos (threeUnit p hp5)

/-- Standard additive character `e_p(α) = exp(2πi · val(α) / p)` on `ZMod p`. -/
noncomputable def addChar (α : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ))

lemma addChar_zero : addChar p 0 = 1 := by
  unfold addChar
  simp

lemma addChar_add (α β : ZMod p) : addChar p (α + β) = addChar p α * addChar p β := by
  unfold addChar
  rw [← Complex.exp_add]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  set q : ℕ := (α.val + β.val) / p
  have hval : (α + β).val = (α.val + β.val) % p := ZMod.val_add α β
  have hdiv : (α.val + β.val) % p + p * q = α.val + β.val :=
    Nat.mod_add_div (α.val + β.val) p
  have hcast : ((α + β).val : ℂ) + (p : ℂ) * (q : ℂ) = (α.val : ℂ) + (β.val : ℂ) := by
    rw [hval]
    exact_mod_cast hdiv
  have hdiff :
      2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ) +
      2 * Real.pi * Complex.I * (β.val : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((α + β).val : ℂ) / (p : ℂ) +
      ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Int.cast_natCast]
    have h1 : 2 * Real.pi * Complex.I * ((α.val : ℂ) + (β.val : ℂ)) / (p : ℂ) =
        2 * Real.pi * Complex.I * (((α + β).val : ℂ) + (p : ℂ) * (q : ℂ)) / (p : ℂ) := by
      rw [hcast]
    calc
      2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * (β.val : ℂ) / (p : ℂ)
        = 2 * Real.pi * Complex.I * ((α.val : ℂ) + (β.val : ℂ)) / (p : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I * (((α + β).val : ℂ) + (p : ℂ) * (q : ℂ)) / (p : ℂ) := h1
      _ = 2 * Real.pi * Complex.I * ((α + β).val : ℂ) / (p : ℂ) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp0]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma addChar_neg (α : ZMod p) : addChar p (-α) = (addChar p α)⁻¹ := by
  have h : addChar p α * addChar p (-α) = 1 := by
    rw [← addChar_add, add_neg_cancel, addChar_zero]
  exact eq_inv_of_mul_eq_one_right h

lemma addChar_sub (α β : ZMod p) : addChar p (α - β) = addChar p α * addChar p (-β) := by
  rw [sub_eq_add_neg, addChar_add]

lemma star_addChar (α : ZMod p) : star (addChar p α) = addChar p (-α) := by
  have hmul :
      Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ))) *
        addChar p α = 1 := by
    unfold addChar
    rw [← Complex.exp_add]
    have hzero :
        starRingEnd ℂ (2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ)) +
          2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ) = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hzero, Complex.exp_zero]
  have hinv :
      Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ))) =
        (addChar p α)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [addChar_neg, ← hinv]
  unfold addChar
  change starRingEnd ℂ (Complex.exp _) = _
  rw [← Complex.exp_conj]

lemma addChar_mul_star (α : ZMod p) : addChar p α * star (addChar p α) = 1 := by
  rw [star_addChar, ← addChar_add, add_neg_cancel, addChar_zero]

omit [Fact (Nat.Prime p)] in
lemma norm_addChar (α : ZMod p) : ‖addChar p α‖ = 1 := by
  unfold addChar
  have h : 2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (α.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma addChar_ne_one_of_ne_zero {α : ZMod p} (hα : α ≠ 0) : addChar p α ≠ 1 := by
  unfold addChar
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have heq : (α.val : ℂ) = (n : ℂ) * (p : ℂ) := by
    have h1 : (2 * Real.pi * Complex.I) * ((α.val : ℂ) / (p : ℂ)) =
        (2 * Real.pi * Complex.I) * (n : ℂ) := by
      calc
        (2 * Real.pi * Complex.I) * ((α.val : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (α.val : ℂ) / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
    have h2 : (α.val : ℂ) / (p : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI h1
    exact (div_eq_iff hp_ne).mp h2
  have hint : (α.val : ℤ) = n * (p : ℤ) := by exact_mod_cast heq
  have hlt : α.val < p := ZMod.val_lt α
  have hpos : 0 < α.val := Nat.pos_of_ne_zero (fun h0 => hα ((ZMod.val_eq_zero α).mp h0))
  have hn_pos : 0 < n := by nlinarith
  have hn_ge : 1 ≤ n := by omega
  nlinarith

lemma addChar_sum (s : Finset (ZMod p)) (f : ZMod p → ZMod p) :
    (∏ h ∈ s, addChar p (f h)) = addChar p (∑ h ∈ s, f h) := by
  induction s using Finset.induction with
  | empty => simp [addChar_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, addChar_add]

/-- Diagonal phase matrix `D_α = diag(e_p(α · h))` on `ZMod p`. -/
noncomputable def phaseDiag (α : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal (fun h => addChar p (α * h))

/-- Multiplicative permutation matrix `(P_a)_{h, h'} = 1_{h' = a · h}` on `ZMod p`. -/
noncomputable def permMat (a : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of (fun h h' => if h' = a * h then 1 else 0)

/-- The Syracuse transfer matrix `M_p(ξ; u) = P_2 + u · D_ξ · P_{2 · 3⁻¹}` on `ZMod p`. -/
noncomputable def transferMat (ξ : ZMod p) (u : ℂ) : Matrix (ZMod p) (ZMod p) ℂ :=
  permMat p 2 + u • (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹))

/-- The unitary polar gauge `U_ξ = D_{-3 · 2⁻¹ · ξ}` on `ZMod p`. -/
noncomputable def polarGauge (ξ : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  phaseDiag p (-(3 * (2 : ZMod p)⁻¹ * ξ))

/-- The `ξ`-independent normal factor `A_u = 1 + u · P_{3⁻¹}` on `ZMod p`. -/
noncomputable def normalFactor (u : ℂ) : Matrix (ZMod p) (ZMod p) ℂ :=
  (1 : Matrix (ZMod p) (ZMod p) ℂ) + u • permMat p (3 : ZMod p)⁻¹

/-- The unitary twisted doubling shift `V_ξ = D_{3 · 2⁻¹ · ξ} · P_2` on `ZMod p`. -/
noncomputable def twistedDoubling (ξ : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  phaseDiag p (3 * (2 : ZMod p)⁻¹ * ξ) * permMat p 2

lemma phaseDiag_zero : phaseDiag p 0 = 1 := by
  ext h h'
  by_cases hh : h = h' <;> simp [phaseDiag, Matrix.one_apply, addChar_zero, hh]

lemma phaseDiag_mul (α β : ZMod p) :
    phaseDiag p α * phaseDiag p β = phaseDiag p (α + β) := by
  unfold phaseDiag
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext h
  rw [add_mul, addChar_add]

lemma phaseDiag_conjTranspose (α : ZMod p) :
    (phaseDiag p α)ᴴ = phaseDiag p (-α) := by
  ext h h'
  by_cases hh : h = h'
  · subst hh
    simp [phaseDiag, Matrix.conjTranspose_apply, star_addChar, neg_mul]
  · simp [phaseDiag, Matrix.conjTranspose_apply, hh, Ne.symm hh]

lemma phaseDiag_mul_conjTranspose (α : ZMod p) :
    phaseDiag p α * (phaseDiag p α)ᴴ = 1 := by
  rw [phaseDiag_conjTranspose, phaseDiag_mul, add_neg_cancel, phaseDiag_zero]

lemma phaseDiag_conjTranspose_mul (α : ZMod p) :
    (phaseDiag p α)ᴴ * phaseDiag p α = 1 := by
  rw [phaseDiag_conjTranspose, phaseDiag_mul, neg_add_cancel, phaseDiag_zero]

lemma permMat_one : permMat p 1 = 1 := by
  ext h h'
  by_cases hh : h = h' <;> simp [permMat, Matrix.one_apply, hh, eq_comm]

lemma permMat_mul (a b : ZMod p) : permMat p a * permMat p b = permMat p (a * b) := by
  ext h h'
  rw [Matrix.mul_apply]
  simp only [permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (a * h)]
  · simp [mul_left_comm, mul_comm]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

lemma permMat_conjTranspose {a : ZMod p} (ha : a ≠ 0) :
    (permMat p a)ᴴ = permMat p a⁻¹ := by
  ext h h'
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
  have hiff : h = a * h' ↔ h' = a⁻¹ * h := by
    constructor
    · intro h1
      rw [h1, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · intro h1
      rw [h1, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  by_cases h1 : h = a * h'
  · have h2 : h' = a⁻¹ * h := hiff.mp h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), star_one]
  · have h2 : h' ≠ a⁻¹ * h := fun hc => h1 (hiff.mpr hc)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        star_zero]

lemma permMat_mul_conjTranspose {a : ZMod p} (ha : a ≠ 0) :
    permMat p a * (permMat p a)ᴴ = 1 := by
  rw [permMat_conjTranspose p ha, permMat_mul, mul_inv_cancel₀ ha, permMat_one]

lemma permMat_conjTranspose_mul {a : ZMod p} (ha : a ≠ 0) :
    (permMat p a)ᴴ * permMat p a = 1 := by
  rw [permMat_conjTranspose p ha, permMat_mul, inv_mul_cancel₀ ha, permMat_one]

lemma permMat_mul_phaseDiag (a α : ZMod p) :
    permMat p a * phaseDiag p α = phaseDiag p (a * α) * permMat p a := by
  ext h h'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [permMat, phaseDiag, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (a * h)]
  · rw [Finset.sum_eq_single h]
    · by_cases hh : h' = a * h
      · subst hh; simp [mul_left_comm, mul_comm]
      · simp [hh, Ne.symm hh]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma phaseDiag_conj_permMat (α a : ZMod p) :
    phaseDiag p α * permMat p a * (phaseDiag p α)ᴴ =
      phaseDiag p (α * (1 - a)) * permMat p a := by
  rw [phaseDiag_conjTranspose, Matrix.mul_assoc, permMat_mul_phaseDiag,
      ← Matrix.mul_assoc, phaseDiag_mul]
  congr 2
  ring

lemma polarGauge_mul_conjTranspose (ξ : ZMod p) :
    polarGauge p ξ * (polarGauge p ξ)ᴴ = 1 :=
  phaseDiag_mul_conjTranspose p _

lemma polarGauge_conjTranspose_mul (ξ : ZMod p) :
    (polarGauge p ξ)ᴴ * polarGauge p ξ = 1 :=
  phaseDiag_conjTranspose_mul p _

lemma twistedDoubling_mul_conjTranspose (hp5 : 5 ≤ p) (ξ : ZMod p) :
    twistedDoubling p ξ * (twistedDoubling p ξ)ᴴ = 1 := by
  unfold twistedDoubling
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (permMat p 2),
      permMat_mul_conjTranspose p (two_ne_zero_zmod p hp5), Matrix.one_mul,
      phaseDiag_mul_conjTranspose]

lemma twistedDoubling_conjTranspose_mul (hp5 : 5 ≤ p) (ξ : ZMod p) :
    (twistedDoubling p ξ)ᴴ * twistedDoubling p ξ = 1 := by
  unfold twistedDoubling
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (phaseDiag p _)ᴴ,
      phaseDiag_conjTranspose_mul, Matrix.one_mul,
      permMat_conjTranspose_mul p (two_ne_zero_zmod p hp5)]

/-- **Theorem 1A(1) — Exact Unitary Polar Factorization of `M_p(ξ; u)`:**
For every prime `p ≥ 5`, `ξ : ZMod p`, and `u : ℂ`,
`U_ξ * M_p(ξ; u) * U_ξᴴ = (1 + u • P_{3⁻¹}) * (D_{3 · 2⁻¹ · ξ} * P_2)`. -/
theorem transferMat_polar_factorization (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) :
    polarGauge p ξ * transferMat p ξ u * (polarGauge p ξ)ᴴ =
      normalFactor p u * twistedDoubling p ξ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod p hp5
  unfold transferMat polarGauge normalFactor twistedDoubling
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  congr 1
  · rw [phaseDiag_conj_permMat]
    congr 2
    ring
  · congr 1
    rw [← Matrix.mul_assoc, phaseDiag_mul, Matrix.mul_assoc, phaseDiag_conjTranspose, neg_neg,
        permMat_mul_phaseDiag, ← Matrix.mul_assoc, phaseDiag_mul]
    rw [← Matrix.mul_assoc, permMat_mul_phaseDiag, Matrix.mul_assoc, permMat_mul]
    congr 1
    · congr 1
      have h22 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
      have h33 : (3 : ZMod p)⁻¹ * (3 : ZMod p) = 1 := inv_mul_cancel₀ h3
      calc
        -(3 * (2 : ZMod p)⁻¹ * ξ) + ξ + 2 * (3 : ZMod p)⁻¹ * (3 * (2 : ZMod p)⁻¹ * ξ)
          = -(3 * (2 : ZMod p)⁻¹ * ξ) + ξ + ((2 * (2 : ZMod p)⁻¹) * ((3 : ZMod p)⁻¹ * 3)) * ξ := by
            ring
        _ = -(3 * (2 : ZMod p)⁻¹ * ξ) + ξ + (1 * 1) * ξ := by rw [h22, h33]
        _ = (2 * (2 : ZMod p)⁻¹) * (2 * ξ) - 3 * (2 : ZMod p)⁻¹ * ξ := by
            rw [h22]; ring
        _ = (2 : ZMod p)⁻¹ * ξ := by ring
        _ = ((3 : ZMod p)⁻¹ * 3) * ((2 : ZMod p)⁻¹ * ξ) := by rw [h33, one_mul]
        _ = (3 : ZMod p)⁻¹ * (3 * (2 : ZMod p)⁻¹ * ξ) := by ring
    · rw [mul_comm]

lemma normalFactor_conjTranspose (hp5 : 5 ≤ p) (u : ℂ) :
    (normalFactor p u)ᴴ = (1 : Matrix (ZMod p) (ZMod p) ℂ) + star u • permMat p 3 := by
  unfold normalFactor
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      permMat_conjTranspose p (inv_ne_zero (three_ne_zero_zmod p hp5)), inv_inv]

/-- **Theorem 1A(2a) — Exact `ξ`-Independent Conjugated Left Gram Matrix Law:**
`U_ξ * (M_p(ξ; u) * M_p(ξ; u)ᴴ) * U_ξᴴ = (1 + u • P_{3⁻¹}) * (1 + star u • P_3)`. -/
theorem transferMat_gram_left_conjugate (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) :
    polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) * (polarGauge p ξ)ᴴ =
      ((1 : Matrix (ZMod p) (ZMod p) ℂ) + u • permMat p (3 : ZMod p)⁻¹) *
        ((1 : Matrix (ZMod p) (ZMod p) ℂ) + star u • permMat p 3) := by
  have hpol := transferMat_polar_factorization p hp5 ξ u
  have h1 :
      (polarGauge p ξ * transferMat p ξ u * (polarGauge p ξ)ᴴ) *
        (polarGauge p ξ * transferMat p ξ u * (polarGauge p ξ)ᴴ)ᴴ =
      polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) * (polarGauge p ξ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      polarGauge p ξ * transferMat p ξ u * (polarGauge p ξ)ᴴ *
          (polarGauge p ξ * ((transferMat p ξ u)ᴴ * (polarGauge p ξ)ᴴ))
        = polarGauge p ξ * transferMat p ξ u * ((polarGauge p ξ)ᴴ * polarGauge p ξ) *
            (transferMat p ξ u)ᴴ * (polarGauge p ξ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) * (polarGauge p ξ)ᴴ := by
          rw [polarGauge_conjTranspose_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [← h1, hpol, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (twistedDoubling p ξ), twistedDoubling_mul_conjTranspose p hp5 ξ,
      Matrix.one_mul, normalFactor_conjTranspose p hp5 u]
  rfl

lemma normalFactor_mul_conjTranspose_comm (hp5 : 5 ≤ p) (u : ℂ) :
    normalFactor p u * (normalFactor p u)ᴴ = (normalFactor p u)ᴴ * normalFactor p u := by
  rw [normalFactor_conjTranspose p hp5 u]
  unfold normalFactor
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, permMat_mul]
  rw [inv_mul_cancel₀ (three_ne_zero_zmod p hp5), mul_inv_cancel₀ (three_ne_zero_zmod p hp5),
      mul_comm u (star u)]
  abel

/-- **Theorem 1A(2b) — Exact `ξ`-Independent Conjugated Right Gram Matrix Law:**
`(V_ξ * U_ξ) * (M_p(ξ; u)ᴴ * M_p(ξ; u)) * (V_ξ * U_ξ)ᴴ = (1 + u • P_{3⁻¹}) * (1 + star u • P_3)`. -/
theorem transferMat_gram_right_conjugate (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) :
    (twistedDoubling p ξ * polarGauge p ξ) *
        ((transferMat p ξ u)ᴴ * transferMat p ξ u) *
        (twistedDoubling p ξ * polarGauge p ξ)ᴴ =
      normalFactor p u * (normalFactor p u)ᴴ := by
  have hpol := transferMat_polar_factorization p hp5 ξ u
  have hM : transferMat p ξ u =
      (polarGauge p ξ)ᴴ * normalFactor p u * twistedDoubling p ξ * polarGauge p ξ := by
    calc
      transferMat p ξ u
        = ((polarGauge p ξ)ᴴ * polarGauge p ξ) * transferMat p ξ u *
            ((polarGauge p ξ)ᴴ * polarGauge p ξ) := by
          rw [polarGauge_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (polarGauge p ξ)ᴴ * (polarGauge p ξ * transferMat p ξ u * (polarGauge p ξ)ᴴ) *
            polarGauge p ξ := by simp only [Matrix.mul_assoc]
      _ = (polarGauge p ξ)ᴴ * normalFactor p u * twistedDoubling p ξ * polarGauge p ξ := by
          rw [hpol]; simp only [Matrix.mul_assoc]
  rw [hM]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hU1 : polarGauge p ξ * (polarGauge p ξ)ᴴ = 1 := polarGauge_mul_conjTranspose p ξ
  have hV1 : twistedDoubling p ξ * (twistedDoubling p ξ)ᴴ = 1 :=
    twistedDoubling_mul_conjTranspose p hp5 ξ
  calc
    twistedDoubling p ξ * (polarGauge p ξ * ((polarGauge p ξ)ᴴ *
      ((twistedDoubling p ξ)ᴴ * ((normalFactor p u)ᴴ * (polarGauge p ξ *
      ((polarGauge p ξ)ᴴ * (normalFactor p u * (twistedDoubling p ξ *
      (polarGauge p ξ * ((polarGauge p ξ)ᴴ * (twistedDoubling p ξ)ᴴ))))))))))
      = twistedDoubling p ξ * ((polarGauge p ξ * (polarGauge p ξ)ᴴ) *
          ((twistedDoubling p ξ)ᴴ * ((normalFactor p u)ᴴ *
          ((polarGauge p ξ * (polarGauge p ξ)ᴴ) * (normalFactor p u *
          (twistedDoubling p ξ * ((polarGauge p ξ * (polarGauge p ξ)ᴴ) *
          (twistedDoubling p ξ)ᴴ))))))) := by simp only [Matrix.mul_assoc]
    _ = twistedDoubling p ξ * (twistedDoubling p ξ)ᴴ *
          ((normalFactor p u)ᴴ * normalFactor p u) *
          (twistedDoubling p ξ * (twistedDoubling p ξ)ᴴ) := by
        rw [hU1]
        simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = (normalFactor p u)ᴴ * normalFactor p u := by
        rw [hV1, Matrix.one_mul, Matrix.mul_one]
    _ = normalFactor p u * (normalFactor p u)ᴴ :=
        (normalFactor_mul_conjTranspose_comm p hp5 u).symm

/-- **Theorem 1A(2c) — Exact `ξ`-Independence of ALL Hermitian Trace Moments:**
For every `k : ℕ`, `Tr((M_p(ξ; u) * M_p(ξ; u)ᴴ)^k) = Tr((A_u * A_uᴴ)^k)` is 100% independent of `ξ`. -/
theorem trace_gram_pow_eq_normalFactor (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) (k : ℕ) :
    Matrix.trace ((transferMat p ξ u * (transferMat p ξ u)ᴴ) ^ k) =
      Matrix.trace ((normalFactor p u * (normalFactor p u)ᴴ) ^ k) := by
  have hconj : polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) * (polarGauge p ξ)ᴴ =
      normalFactor p u * (normalFactor p u)ᴴ := by
    rw [transferMat_gram_left_conjugate p hp5 ξ u, normalFactor_conjTranspose p hp5 u]
    rfl
  have hpow : ∀ n : ℕ,
      polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) ^ n * (polarGauge p ξ)ᴴ =
        (normalFactor p u * (normalFactor p u)ᴴ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp [polarGauge_mul_conjTranspose]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih, ← hconj]
      calc
        polarGauge p ξ * ((transferMat p ξ u * (transferMat p ξ u)ᴴ) ^ n *
            (transferMat p ξ u * (transferMat p ξ u)ᴴ)) * (polarGauge p ξ)ᴴ
          = polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) ^ n *
              ((polarGauge p ξ)ᴴ * polarGauge p ξ) *
              (transferMat p ξ u * (transferMat p ξ u)ᴴ) * (polarGauge p ξ)ᴴ := by
            rw [polarGauge_conjTranspose_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) ^ n * (polarGauge p ξ)ᴴ *
              (polarGauge p ξ * (transferMat p ξ u * (transferMat p ξ u)ᴴ) *
                (polarGauge p ξ)ᴴ) := by
            simp only [Matrix.mul_assoc]
  rw [← hpow k, Matrix.trace_mul_cycle, polarGauge_conjTranspose_mul, Matrix.one_mul]

/-- Exact commutator identity `[P_2, D_ξ · P_{2 · 3⁻¹}] = D_ξ` on `ZMod p`. -/
theorem commutator_perm2_twisted (hp5 : 5 ≤ p) (ξ : ZMod p) :
    permMat p 2 * (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) *
        (permMat p 2)ᴴ * (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹))ᴴ =
      phaseDiag p ξ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have h23 : (2 : ZMod p) * (3 : ZMod p)⁻¹ ≠ 0 := two_mul_three_inv_ne_zero p hp5
  rw [permMat_conjTranspose p h2, Matrix.conjTranspose_mul, permMat_conjTranspose p h23,
      phaseDiag_conjTranspose]
  calc
    permMat p 2 * (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) * permMat p 2⁻¹ *
        (permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ))
      = (permMat p 2 * phaseDiag p ξ) *
          (permMat p (2 * (3 : ZMod p)⁻¹) * permMat p 2⁻¹ * permMat p (2 * (3 : ZMod p)⁻¹)⁻¹) *
          phaseDiag p (-ξ) := by simp only [Matrix.mul_assoc]
    _ = (phaseDiag p (2 * ξ) * permMat p 2) *
          (permMat p (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹)) *
          phaseDiag p (-ξ) := by
        rw [permMat_mul_phaseDiag, permMat_mul, permMat_mul]
    _ = phaseDiag p (2 * ξ) * (permMat p 2 * permMat p 2⁻¹) * phaseDiag p (-ξ) := by
        have hmul : (2 : ZMod p) * (3 : ZMod p)⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹ = 2⁻¹ := by
          rw [mul_comm (2 * (3 : ZMod p)⁻¹) 2⁻¹, mul_assoc, mul_inv_cancel₀ h23, mul_one]
        rw [hmul]
        simp only [Matrix.mul_assoc]
    _ = phaseDiag p (2 * ξ) * phaseDiag p (-ξ) := by
        rw [permMat_mul, mul_inv_cancel₀ h2, permMat_one, Matrix.mul_one]
    _ = phaseDiag p ξ := by
        rw [phaseDiag_mul]
        congr 1
        ring

/-- **Wave 250C/251C Length-10 Arithmetic Relator Directly on Finite-Field Transfer Operators:**
For EVERY prime `p ≥ 5` and EVERY `ξ : ZMod p`, setting `g₁ = P_2` and `g₂ = D_ξ * P_{2 · 3⁻¹}`,
`[g₂⁻¹, g₁⁻¹] * [g₂, g₁⁻²] = 1` identically (arising from `3 = 2² - 1`). -/
theorem transferMat_girth10_relator_identity (hp5 : 5 ≤ p) (ξ : ZMod p) :
    let g1 := permMat p 2
    let g2 := phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)
    (g2ᴴ * g1ᴴ * g2 * g1) * (g2 * (g1ᴴ * g1ᴴ) * g2ᴴ * (g1 * g1)) = 1 := by
  intro g1 g2
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have h23 : (2 : ZMod p) * (3 : ZMod p)⁻¹ ≠ 0 := two_mul_three_inv_ne_zero p hp5
  have hg1h : g1ᴴ = permMat p 2⁻¹ := permMat_conjTranspose p h2
  have hg2h : g2ᴴ = permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ) := by
    change (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹))ᴴ = _
    rw [Matrix.conjTranspose_mul, permMat_conjTranspose p h23, phaseDiag_conjTranspose]
  have hpart1 : g2ᴴ * g1ᴴ * g2 * g1 = phaseDiag p (-(3 * (4 : ZMod p)⁻¹ * ξ)) := by
    rw [hg2h, hg1h]
    change permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ) * permMat p 2⁻¹ *
        (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) * permMat p 2 = _
    have hstep1 :
        permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ) * permMat p 2⁻¹ *
          (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) * permMat p 2 =
        phaseDiag p ((2 * (3 : ZMod p)⁻¹)⁻¹ * (-ξ) + (2 * (3 : ZMod p)⁻¹)⁻¹ * 2⁻¹ * ξ) *
          permMat p ((2 * (3 : ZMod p)⁻¹)⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹) * 2) := by
      calc
        permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ) * permMat p 2⁻¹ *
            (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) * permMat p 2
          = (permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ)) *
              (permMat p 2⁻¹ * phaseDiag p ξ) *
              (permMat p (2 * (3 : ZMod p)⁻¹) * permMat p 2) := by simp only [Matrix.mul_assoc]
        _ = phaseDiag p ((2 * (3 : ZMod p)⁻¹)⁻¹ * (-ξ)) *
              (permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (2⁻¹ * ξ)) *
              (permMat p 2⁻¹ * (permMat p (2 * (3 : ZMod p)⁻¹) * permMat p 2)) := by
            rw [permMat_mul_phaseDiag, permMat_mul_phaseDiag]
            simp only [Matrix.mul_assoc]
        _ = (phaseDiag p ((2 * (3 : ZMod p)⁻¹)⁻¹ * (-ξ)) *
              phaseDiag p ((2 * (3 : ZMod p)⁻¹)⁻¹ * (2⁻¹ * ξ))) *
              (permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * permMat p 2⁻¹ *
                permMat p (2 * (3 : ZMod p)⁻¹) * permMat p 2) := by
            rw [permMat_mul_phaseDiag]
            simp only [Matrix.mul_assoc]
        _ = phaseDiag p ((2 * (3 : ZMod p)⁻¹)⁻¹ * (-ξ) + (2 * (3 : ZMod p)⁻¹)⁻¹ * 2⁻¹ * ξ) *
              permMat p ((2 * (3 : ZMod p)⁻¹)⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹) * 2) := by
            rw [phaseDiag_mul, permMat_mul, permMat_mul, permMat_mul]
            congr 2; ring
    rw [hstep1]
    have hperm : (2 * (3 : ZMod p)⁻¹)⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹) * 2 = 1 := by
      calc
        (2 * (3 : ZMod p)⁻¹)⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹) * 2
          = ((2 * (3 : ZMod p)⁻¹)⁻¹ * (2 * (3 : ZMod p)⁻¹)) * (2⁻¹ * 2) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ h23, inv_mul_cancel₀ h2]
        _ = 1 := mul_one 1
    rw [hperm, permMat_one, Matrix.mul_one]
    congr 1
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    have h2inv2 : (2 : ZMod p)⁻¹ * 2⁻¹ = (4 : ZMod p)⁻¹ := by
      rw [h4, mul_inv]
    have hinv23 : (2 * (3 : ZMod p)⁻¹)⁻¹ = 3 * 2⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    rw [hinv23]
    calc
      3 * 2⁻¹ * (-ξ) + 3 * 2⁻¹ * 2⁻¹ * ξ
        = -(3 * (2⁻¹ * 2⁻¹) * (2 * ξ)) + 3 * (2⁻¹ * 2⁻¹) * ξ := by
          have : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
          calc
            3 * 2⁻¹ * (-ξ) + 3 * 2⁻¹ * 2⁻¹ * ξ
              = -(3 * 2⁻¹ * (2⁻¹ * 2) * ξ) + 3 * (2⁻¹ * 2⁻¹) * ξ := by rw [this]; ring
            _ = -(3 * (2⁻¹ * 2⁻¹) * (2 * ξ)) + 3 * (2⁻¹ * 2⁻¹) * ξ := by ring
      _ = -(3 * (4 : ZMod p)⁻¹ * ξ) := by rw [h2inv2]; ring
  have hpart2 : g2 * (g1ᴴ * g1ᴴ) * g2ᴴ * (g1 * g1) = phaseDiag p (3 * (4 : ZMod p)⁻¹ * ξ) := by
    rw [hg2h, hg1h]
    change (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) * (permMat p 2⁻¹ * permMat p 2⁻¹) *
        (permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ)) * (permMat p 2 * permMat p 2) = _
    have hstep2 :
        (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) * (permMat p 2⁻¹ * permMat p 2⁻¹) *
          (permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ)) * (permMat p 2 * permMat p 2) =
        phaseDiag p (ξ + (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹) * (-ξ)) *
          permMat p (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹ * 2 * 2) := by
      calc
        (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)) * (permMat p 2⁻¹ * permMat p 2⁻¹) *
            (permMat p (2 * (3 : ZMod p)⁻¹)⁻¹ * phaseDiag p (-ξ)) * (permMat p 2 * permMat p 2)
          = phaseDiag p ξ *
              ((permMat p (2 * (3 : ZMod p)⁻¹) * permMat p 2⁻¹ * permMat p 2⁻¹ *
                permMat p (2 * (3 : ZMod p)⁻¹)⁻¹) * phaseDiag p (-ξ)) *
              (permMat p 2 * permMat p 2) := by simp only [Matrix.mul_assoc]
        _ = phaseDiag p ξ *
              (permMat p (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹) *
                phaseDiag p (-ξ)) *
              (permMat p 2 * permMat p 2) := by rw [permMat_mul, permMat_mul, permMat_mul]
        _ = (phaseDiag p ξ *
              phaseDiag p (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹ * (-ξ))) *
              (permMat p (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹) *
                permMat p 2 * permMat p 2) := by
            rw [permMat_mul_phaseDiag]; simp only [Matrix.mul_assoc]
        _ = phaseDiag p (ξ + (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹) * (-ξ)) *
              permMat p (2 * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹ * 2 * 2) := by
            rw [phaseDiag_mul, permMat_mul, permMat_mul]
    rw [hstep2]
    have hmid : (2 : ZMod p) * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹ = (4 : ZMod p)⁻¹ := by
      have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
      calc
        (2 : ZMod p) * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹
          = (2 * (3 : ZMod p)⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹) * (2⁻¹ * 2⁻¹) := by ring
        _ = 1 * (2⁻¹ * 2⁻¹) := by rw [mul_inv_cancel₀ h23]
        _ = (2 * 2 : ZMod p)⁻¹ := by rw [one_mul, mul_inv]
        _ = (4 : ZMod p)⁻¹ := by rw [← h4]
    have hperm : (2 : ZMod p) * (3 : ZMod p)⁻¹ * 2⁻¹ * 2⁻¹ * (2 * (3 : ZMod p)⁻¹)⁻¹ * 2 * 2 = 1 := by
      rw [hmid]
      have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
      have h4ne : (4 : ZMod p) ≠ 0 := by rw [h4]; exact mul_ne_zero h2 h2
      calc
        (4 : ZMod p)⁻¹ * 2 * 2 = (4 : ZMod p)⁻¹ * 4 := by rw [h4]; ring
        _ = 1 := inv_mul_cancel₀ h4ne
    rw [hperm, permMat_one, Matrix.mul_one, hmid]
    congr 1
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    have h4ne : (4 : ZMod p) ≠ 0 := by rw [h4]; exact mul_ne_zero h2 h2
    calc
      ξ + (4 : ZMod p)⁻¹ * (-ξ)
        = (4 * (4 : ZMod p)⁻¹) * ξ - (4 : ZMod p)⁻¹ * ξ := by rw [mul_inv_cancel₀ h4ne]; ring
      _ = 3 * (4 : ZMod p)⁻¹ * ξ := by ring
  rw [hpart1, hpart2, phaseDiag_mul, neg_add_cancel, phaseDiag_zero]

/-! ### Exact `⟨3⟩`-Orbit Diagonalization, Closed-Form Singular Values, Determinant Law, & Zero-Error Moments -/

/-- The subgroup `⟨3⟩ ≤ (ZMod p)ˣ`. -/
noncomputable def subgroupThree (hp5 : 5 ≤ p) : Subgroup (ZMod p)ˣ :=
  Subgroup.zpowers (threeUnit p hp5)

/-- The quotient of `(ZMod p)ˣ` by `⟨3⟩`, indexing the `d_3 = (p - 1) / r_3` orbits. -/
abbrev OrbitIndex (hp5 : 5 ≤ p) := (ZMod p)ˣ ⧸ subgroupThree p hp5

/-- Primitive `r_3`-th root of unity `ζ = exp(2πi / r_3)`. -/
noncomputable def zetaThree (hp5 : 5 ≤ p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (orderThree p hp5 : ℂ))

lemma isPrimitiveRoot_zetaThree (hp5 : 5 ≤ p) :
    IsPrimitiveRoot (zetaThree p hp5) (orderThree p hp5) :=
  Complex.isPrimitiveRoot_exp (orderThree p hp5) (orderThree_pos p hp5).ne'

lemma norm_zetaThree_pow (hp5 : 5 ≤ p) (m : ℕ) : ‖(zetaThree p hp5) ^ m‖ = 1 := by
  rw [norm_pow]
  have h1 : ‖zetaThree p hp5‖ = 1 := by
    unfold zetaThree
    have h : 2 * Real.pi * Complex.I / (orderThree p hp5 : ℂ) =
        (((2 * Real.pi / (orderThree p hp5 : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_pow]

lemma star_zetaThree_pow (hp5 : 5 ≤ p) (m : ℕ) :
    star ((zetaThree p hp5) ^ m) = ((zetaThree p hp5) ^ m)⁻¹ := by
  have hnorm : ‖(zetaThree p hp5) ^ m‖ = 1 := norm_zetaThree_pow p hp5 m
  have hmul : (zetaThree p hp5) ^ m * star ((zetaThree p hp5) ^ m) = 1 := by
    change (zetaThree p hp5) ^ m * starRingEnd ℂ ((zetaThree p hp5) ^ m) = 1
    rw [Complex.mul_conj', hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma zetaThree_pow_mul_star (hp5 : 5 ≤ p) (m : ℕ) :
    (zetaThree p hp5) ^ m * star ((zetaThree p hp5) ^ m) = 1 := by
  change (zetaThree p hp5) ^ m * starRingEnd ℂ ((zetaThree p hp5) ^ m) = 1
  rw [Complex.mul_conj', norm_zetaThree_pow]
  norm_num

lemma card_subgroupThree (hp5 : 5 ≤ p) :
    Fintype.card (subgroupThree p hp5) = orderThree p hp5 := by
  unfold subgroupThree orderThree
  rw [Nat.card_eq_fintype_card.symm, Nat.card_zpowers]

lemma card_orbitIndex (hp5 : 5 ≤ p) :
    Fintype.card (OrbitIndex p hp5) = (p - 1) / orderThree p hp5 := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (subgroupThree p hp5)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
  rw [ZMod.card_units, card_subgroupThree p hp5] at hlag
  have hpos : 0 < orderThree p hp5 := orderThree_pos p hp5
  have : Fintype.card (OrbitIndex p hp5) * orderThree p hp5 / orderThree p hp5 =
      (p - 1) / orderThree p hp5 := congrArg (· / orderThree p hp5) hlag.symm
  rwa [Nat.mul_div_cancel _ hpos] at this

lemma orderThree_dvd_pred (hp5 : 5 ≤ p) : orderThree p hp5 ∣ p - 1 := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (subgroupThree p hp5)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card_units, card_subgroupThree p hp5] at hlag
  exact ⟨Fintype.card (OrbitIndex p hp5), by rw [mul_comm]; exact hlag⟩

/-- Forward map for the orbit decomposition `Option (OrbitIndex × Fin r_3) → ZMod p`. -/
noncomputable def orbitMap (hp5 : 5 ≤ p) :
    Option (OrbitIndex p hp5 × Fin (orderThree p hp5)) → ZMod p
  | none => 0
  | some (q, k) => ((((threeUnit p hp5)⁻¹ ^ k.val * Quotient.out q : (ZMod p)ˣ) : ZMod p))

lemma orbitMap_injective (hp5 : 5 ≤ p) : Function.Injective (orbitMap p hp5) := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some qk =>
      exfalso
      exact (Units.ne_zero _) hxy.symm
  | some qk1 =>
    cases y with
    | none =>
      exfalso
      exact (Units.ne_zero _) hxy
    | some qk2 =>
      rcases qk1 with ⟨q1, k1⟩
      rcases qk2 with ⟨q2, k2⟩
      have hu : (threeUnit p hp5)⁻¹ ^ k1.val * Quotient.out q1 =
          (threeUnit p hp5)⁻¹ ^ k2.val * Quotient.out q2 := Units.ext hxy
      have hq : q1 = q2 := by
        have hm1 : (threeUnit p hp5)⁻¹ ^ k1.val ∈ subgroupThree p hp5 :=
          Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
        have hm2 : (threeUnit p hp5)⁻¹ ^ k2.val ∈ subgroupThree p hp5 :=
          Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
        have hrel : (Quotient.out q1)⁻¹ * Quotient.out q2 ∈ subgroupThree p hp5 := by
          have h2 : (Quotient.out q1)⁻¹ * Quotient.out q2 =
              ((threeUnit p hp5)⁻¹ ^ k2.val)⁻¹ * (threeUnit p hp5)⁻¹ ^ k1.val := by
            calc
              (Quotient.out q1)⁻¹ * Quotient.out q2
                = (Quotient.out q1)⁻¹ * ((threeUnit p hp5)⁻¹ ^ k2.val)⁻¹ *
                    ((threeUnit p hp5)⁻¹ ^ k2.val * Quotient.out q2) := by group
              _ = (Quotient.out q1)⁻¹ * ((threeUnit p hp5)⁻¹ ^ k2.val)⁻¹ *
                    ((threeUnit p hp5)⁻¹ ^ k1.val * Quotient.out q1) := by rw [← hu]
              _ = ((threeUnit p hp5)⁻¹ ^ k2.val)⁻¹ * (threeUnit p hp5)⁻¹ ^ k1.val *
                    ((Quotient.out q1)⁻¹ * Quotient.out q1) := by
                  rw [mul_comm ((threeUnit p hp5)⁻¹ ^ k1.val) (Quotient.out q1)]
                  rw [mul_comm (Quotient.out q1)⁻¹ (((threeUnit p hp5)⁻¹ ^ k2.val)⁻¹)]
                  group
              _ = ((threeUnit p hp5)⁻¹ ^ k2.val)⁻¹ * (threeUnit p hp5)⁻¹ ^ k1.val := by
                  rw [inv_mul_cancel, mul_one]
          rw [h2]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hm2) hm1
        have hqeq : (QuotientGroup.mk (Quotient.out q1) : OrbitIndex p hp5) =
            QuotientGroup.mk (Quotient.out q2) :=
          (QuotientGroup.eq).mpr hrel
        simpa [QuotientGroup.out_eq'] using hqeq
      subst hq
      have hpow : (threeUnit p hp5)⁻¹ ^ k1.val = (threeUnit p hp5)⁻¹ ^ k2.val :=
        mul_right_cancel hu
      have hord : orderOf ((threeUnit p hp5)⁻¹) = orderThree p hp5 := by
        unfold orderThree
        exact orderOf_inv (threeUnit p hp5)
      have hk : k1.val = k2.val := by
        have hlt1 : k1.val < orderOf ((threeUnit p hp5)⁻¹) := by rw [hord]; exact k1.isLt
        have hlt2 : k2.val < orderOf ((threeUnit p hp5)⁻¹) := by rw [hord]; exact k2.isLt
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : (threeUnit p hp5)⁻¹ ^ (k2.val - k1.val) = 1 := by
            have h1 : (threeUnit p hp5)⁻¹ ^ k1.val * (threeUnit p hp5)⁻¹ ^ (k2.val - k1.val) =
                (threeUnit p hp5)⁻¹ ^ k1.val * 1 := by
              rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), ← hpow]
            exact mul_left_cancel h1
          have hdvd : orderOf ((threeUnit p hp5)⁻¹) ∣ k2.val - k1.val :=
            orderOf_dvd_of_pow_eq_one hsub
          have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
          omega
        · have hsub : (threeUnit p hp5)⁻¹ ^ (k1.val - k2.val) = 1 := by
            have h1 : (threeUnit p hp5)⁻¹ ^ k2.val * (threeUnit p hp5)⁻¹ ^ (k1.val - k2.val) =
                (threeUnit p hp5)⁻¹ ^ k2.val * 1 := by
              rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), hpow]
            exact mul_left_cancel h1
          have hdvd : orderOf ((threeUnit p hp5)⁻¹) ∣ k1.val - k2.val :=
            orderOf_dvd_of_pow_eq_one hsub
          have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
          omega
      exact congrArg some (Prod.ext rfl (Fin.ext hk))

/-- Explicit orbit-decomposition bijection `Option (OrbitIndex × Fin r_3) ≃ ZMod p`. -/
noncomputable def orbitEquiv (hp5 : 5 ≤ p) :
    Option (OrbitIndex p hp5 × Fin (orderThree p hp5)) ≃ ZMod p :=
  Equiv.ofBijective (orbitMap p hp5) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨orbitMap_injective p hp5, ?_⟩
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, card_orbitIndex p hp5,
        Nat.div_mul_cancel (orderThree_dvd_pred p hp5), ZMod.card]
    omega

/-- Cyclic successor on `Fin r_3`. -/
def finSuccMod {r : ℕ} (hr : 0 < r) (k : Fin r) : Fin r :=
  ⟨(k.val + 1) % r, Nat.mod_lt _ hr⟩

/-- Cyclic predecessor on `Fin r_3`. -/
def finPredMod {r : ℕ} (hr : 0 < r) (k : Fin r) : Fin r :=
  ⟨(k.val + r - 1) % r, Nat.mod_lt _ hr⟩

lemma finSuccMod_finPredMod {r : ℕ} (hr : 0 < r) (k : Fin r) :
    finSuccMod hr (finPredMod hr k) = k := by
  ext
  simp only [finSuccMod, finPredMod]
  by_cases hk : k.val = 0
  · rw [hk, zero_add, Nat.mod_eq_of_lt (show r - 1 < r by omega),
        Nat.sub_add_cancel (show 1 ≤ r by omega), Nat.mod_self]
  · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk
    have hlt : k.val < r := k.isLt
    have h1 : (k.val + r - 1) % r = k.val - 1 := by
      have hrew : k.val + r - 1 = (k.val - 1) + r := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel hk1, Nat.mod_eq_of_lt hlt]

lemma finPredMod_finSuccMod {r : ℕ} (hr : 0 < r) (k : Fin r) :
    finPredMod hr (finSuccMod hr k) = k := by
  ext
  simp only [finSuccMod, finPredMod]
  have hlt : k.val < r := k.isLt
  by_cases hlast : k.val + 1 = r
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show r - 1 < r by omega)]
    omega
  · have hlt1 : k.val + 1 < r := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have hrew : k.val + 1 + r - 1 = k.val + r := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

lemma finSuccMod_eq_iff {r : ℕ} (hr : 0 < r) (l k : Fin r) :
    finSuccMod hr l = k ↔ l = finPredMod hr k := by
  constructor
  · intro h; rw [← h, finPredMod_finSuccMod]
  · intro h; rw [h, finSuccMod_finPredMod]

lemma orbitEquiv_mul_three_inv (hp5 : 5 ≤ p) (q : OrbitIndex p hp5) (k : Fin (orderThree p hp5)) :
    (3 : ZMod p)⁻¹ * orbitEquiv p hp5 (some (q, k)) =
      orbitEquiv p hp5 (some (q, finSuccMod (orderThree_pos p hp5) k)) := by
  change (3 : ZMod p)⁻¹ * (((threeUnit p hp5)⁻¹ ^ k.val * Quotient.out q : (ZMod p)ˣ) : ZMod p) =
    (((threeUnit p hp5)⁻¹ ^ ((k.val + 1) % orderThree p hp5) * Quotient.out q : (ZMod p)ˣ) : ZMod p)
  have h3inv : (3 : ZMod p)⁻¹ = (((threeUnit p hp5)⁻¹ : (ZMod p)ˣ) : ZMod p) := by
    apply mul_left_cancel₀ (three_ne_zero_zmod p hp5)
    rw [mul_inv_cancel₀ (three_ne_zero_zmod p hp5)]
    have hmul : (threeUnit p hp5 : ZMod p) * ((threeUnit p hp5)⁻¹ : ZMod p) = 1 := by
      exact_mod_cast Units.mul_inv (threeUnit p hp5)
    simpa [threeUnit] using hmul.symm
  rw [h3inv]
  push_cast
  rw [← mul_assoc]
  congr 1
  have hpow : (threeUnit p hp5)⁻¹ * (threeUnit p hp5)⁻¹ ^ k.val =
      (threeUnit p hp5)⁻¹ ^ ((k.val + 1) % orderThree p hp5) := by
    rw [← pow_succ']
    have h := pow_mod_orderOf ((threeUnit p hp5)⁻¹) (k.val + 1)
    rw [orderOf_inv] at h
    exact h.symm
  exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow

/-- Orbit-block DFT matrix `W_dft` diagonalizing `normalFactor p u` in `Option (OrbitIndex × Fin r_3)`. -/
noncomputable def orbitDFT (hp5 : 5 ≤ p) :
    Matrix (Option (OrbitIndex p hp5 × Fin (orderThree p hp5)))
           (Option (OrbitIndex p hp5 × Fin (orderThree p hp5))) ℂ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some (q, j), some (q', k) =>
      if q = q' then star ((zetaThree p hp5) ^ (j.val * k.val)) else 0

/-- Inverse of `orbitDFT`. -/
noncomputable def orbitDFTInv (hp5 : 5 ≤ p) :
    Matrix (Option (OrbitIndex p hp5 × Fin (orderThree p hp5)))
           (Option (OrbitIndex p hp5 × Fin (orderThree p hp5))) ℂ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some (q, k), some (q', j) =>
      if q = q' then ((orderThree p hp5 : ℂ)⁻¹) * (zetaThree p hp5) ^ (j.val * k.val) else 0

/-- Closed-form eigenvalues of `normalFactor p u = 1 + u · P_{3⁻¹}` indexed by `Option (OrbitIndex × Fin r_3)`. -/
noncomputable def normalFactorEig (hp5 : 5 ≤ p) (u : ℂ) :
    Option (OrbitIndex p hp5 × Fin (orderThree p hp5)) → ℂ
  | none => 1 + u
  | some (_, j) => 1 + u * (zetaThree p hp5) ^ j.val

lemma sum_fin_zetaThree_orth (hp5 : 5 ≤ p) (j j' : Fin (orderThree p hp5)) :
    (∑ k : Fin (orderThree p hp5),
      star ((zetaThree p hp5) ^ (j.val * k.val)) * (zetaThree p hp5) ^ (j'.val * k.val)) =
    if j = j' then (orderThree p hp5 : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (zetaThree p hp5) (orderThree p hp5) :=
    isPrimitiveRoot_zetaThree p hp5
  have hterm : ∀ k : Fin (orderThree p hp5),
      star ((zetaThree p hp5) ^ (j.val * k.val)) * (zetaThree p hp5) ^ (j'.val * k.val) =
        (star ((zetaThree p hp5) ^ j.val) * (zetaThree p hp5) ^ j'.val) ^ k.val := by
    intro k
    rw [pow_mul, pow_mul, star_pow, mul_pow]
  simp_rw [hterm]
  by_cases hj : j = j'
  · subst hj
    have h1 : star ((zetaThree p hp5) ^ j.val) * (zetaThree p hp5) ^ j.val = 1 := by
      rw [mul_comm]; exact zetaThree_pow_mul_star p hp5 j.val
    simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    set w : ℂ := star ((zetaThree p hp5) ^ j.val) * (zetaThree p hp5) ^ j'.val
    have hwr : w ^ (orderThree p hp5) = 1 := by
      dsimp [w]
      rw [mul_pow]
      have h1 : (starRingEnd ℂ) ((zetaThree p hp5) ^ j.val) ^ orderThree p hp5 = 1 := by
        rw [← map_pow, ← pow_mul, mul_comm j.val (orderThree p hp5), pow_mul,
            hprim.pow_eq_one, one_pow, map_one]
      have h2 : ((zetaThree p hp5) ^ j'.val) ^ orderThree p hp5 = 1 := by
        rw [← pow_mul, mul_comm j'.val (orderThree p hp5), pow_mul,
            hprim.pow_eq_one, one_pow]
      change (starRingEnd ℂ) ((zetaThree p hp5) ^ j.val) ^ orderThree p hp5 *
        ((zetaThree p hp5) ^ j'.val) ^ orderThree p hp5 = 1
      rw [h1, h2, mul_one]
    have hwne : w ≠ 1 := by
      intro hw1
      have heq : (zetaThree p hp5) ^ j'.val = (zetaThree p hp5) ^ j.val := by
        have hmul : (zetaThree p hp5) ^ j.val *
            (star ((zetaThree p hp5) ^ j.val) * (zetaThree p hp5) ^ j'.val) =
            (zetaThree p hp5) ^ j.val * 1 :=
          congrArg ((zetaThree p hp5) ^ j.val * ·) hw1
        rw [← mul_assoc, zetaThree_pow_mul_star p hp5 j.val, one_mul, mul_one] at hmul
        exact hmul
      have hinj : j'.val = j.val :=
        hprim.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr j'.isLt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) heq
      exact hj (Fin.ext hinj.symm)
    have hsum : (∑ k : Fin (orderThree p hp5), w ^ k.val) * (w - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k), geom_sum_mul, hwr, sub_self]
    exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hwne)

lemma orbitDFT_mul_orbitDFTInv (hp5 : 5 ≤ p) :
    orbitDFT p hp5 * orbitDFTInv p hp5 = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  cases x with
  | none =>
    cases y with
    | none =>
      rw [Finset.sum_eq_single none]
      · simp [orbitDFT, orbitDFTInv]
      · intro z _ hz; cases z with | none => exact absurd rfl hz | some _ => simp [orbitDFT]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some qj =>
      simp only [reduceCtorEq, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z _
      cases z with
      | none => simp [orbitDFTInv]
      | some _ => simp [orbitDFT]
  | some qj =>
    rcases qj with ⟨q, j⟩
    cases y with
    | none =>
      simp only [reduceCtorEq, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z _
      cases z with
      | none => simp [orbitDFT]
      | some _ => simp [orbitDFTInv]
    | some qj' =>
      rcases qj' with ⟨q', j'⟩
      rw [Fintype.sum_option]
      simp only [orbitDFT, orbitDFTInv, mul_zero, zero_add]
      rw [Fintype.sum_prod_type]
      by_cases hqq : q = q'
      · subst hqq
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte]
          have hpull :
              (∑ x : Fin (orderThree p hp5),
                star ((zetaThree p hp5) ^ (j.val * x.val)) *
                  (((orderThree p hp5 : ℂ)⁻¹) * (zetaThree p hp5) ^ (j'.val * x.val))) =
              ((orderThree p hp5 : ℂ)⁻¹) *
                ∑ x : Fin (orderThree p hp5),
                  star ((zetaThree p hp5) ^ (j.val * x.val)) *
                    (zetaThree p hp5) ^ (j'.val * x.val) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
          rw [hpull, sum_fin_zetaThree_orth p hp5 j j']
          have hr0 : (orderThree p hp5 : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (orderThree_pos p hp5).ne'
          by_cases hjj : j = j'
          · subst hjj; simp [hr0]
          · simp [hjj]
        · intro q'' _ hne
          apply Finset.sum_eq_zero
          intro k _
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne : some (q, j) ≠ some (q', j') := fun h => hqq (Prod.mk.inj (Option.some.inj h)).1
        simp only [hne, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro q'' _
        apply Finset.sum_eq_zero
        intro k _
        by_cases h1 : q = q''
        · subst h1; simp [hqq]
        · simp [h1]

lemma orbitDFTInv_mul_orbitDFT (hp5 : 5 ≤ p) :
    orbitDFTInv p hp5 * orbitDFT p hp5 = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  cases x with
  | none =>
    cases y with
    | none =>
      rw [Finset.sum_eq_single none]
      · simp [orbitDFT, orbitDFTInv]
      · intro z _ hz; cases z with | none => exact absurd rfl hz | some _ => simp [orbitDFTInv]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some _ =>
      simp only [reduceCtorEq, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z _
      cases z with
      | none => simp [orbitDFT]
      | some _ => simp [orbitDFTInv]
  | some qk =>
    rcases qk with ⟨q, k⟩
    cases y with
    | none =>
      simp only [reduceCtorEq, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z _
      cases z with
      | none => simp [orbitDFTInv]
      | some _ => simp [orbitDFT]
    | some qk' =>
      rcases qk' with ⟨q', k'⟩
      rw [Fintype.sum_option]
      simp only [orbitDFT, orbitDFTInv, mul_zero, zero_add]
      rw [Fintype.sum_prod_type]
      by_cases hqq : q = q'
      · subst hqq
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte]
          have hpull :
              (∑ j : Fin (orderThree p hp5),
                (((orderThree p hp5 : ℂ)⁻¹) * (zetaThree p hp5) ^ (j.val * k.val)) *
                  star ((zetaThree p hp5) ^ (j.val * k'.val))) =
              ((orderThree p hp5 : ℂ)⁻¹) *
                ∑ j : Fin (orderThree p hp5),
                  star ((zetaThree p hp5) ^ (k'.val * j.val)) *
                    (zetaThree p hp5) ^ (k.val * j.val) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [mul_comm j.val k.val, mul_comm j.val k'.val]
            ring
          rw [hpull, sum_fin_zetaThree_orth p hp5 k' k]
          have hr0 : (orderThree p hp5 : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (orderThree_pos p hp5).ne'
          by_cases hkk : k = k'
          · subst hkk; simp [hr0]
          · simp [hkk, Ne.symm hkk]
        · intro q'' _ hne
          apply Finset.sum_eq_zero
          intro j _
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne : some (q, k) ≠ some (q', k') := fun h => hqq (Prod.mk.inj (Option.some.inj h)).1
        simp only [hne, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro q'' _
        apply Finset.sum_eq_zero
        intro j _
        by_cases h1 : q = q''
        · subst h1; simp [hqq]
        · simp [h1]

/-- **Theorem 1A(3) — Exact `⟨3⟩`-Orbit Fourier Diagonalization of `normalFactor p u`:**
`orbitDFT * (reindex orbitEquiv.symm orbitEquiv.symm (normalFactor p u)) * orbitDFTInv = diag(normalFactorEig p hp5 u)`. -/
theorem orbitDFT_conj_normalFactor (hp5 : 5 ≤ p) (u : ℂ) :
    orbitDFT p hp5 *
        Matrix.reindex (orbitEquiv p hp5).symm (orbitEquiv p hp5).symm (normalFactor p u) *
        orbitDFTInv p hp5 =
      Matrix.diagonal (normalFactorEig p hp5 u) := by
  have hcomm :
      orbitDFT p hp5 *
        Matrix.reindex (orbitEquiv p hp5).symm (orbitEquiv p hp5).symm (normalFactor p u) =
      Matrix.diagonal (normalFactorEig p hp5 u) * orbitDFT p hp5 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    cases x with
    | none =>
      rw [Finset.sum_eq_single none]
      · cases y with
        | none =>
          simp [orbitDFT, normalFactor, normalFactorEig, permMat, orbitEquiv, orbitMap]
        | some qk =>
          simp only [orbitDFT, normalFactor, normalFactorEig, Matrix.add_apply, Matrix.one_apply,
            Matrix.smul_apply, permMat, Matrix.of_apply, orbitEquiv, Equiv.ofBijective_apply,
            orbitMap, mul_zero, smul_eq_mul]
          have hne : (((threeUnit p hp5)⁻¹ ^ qk.2.val * Quotient.out qk.1 : (ZMod p)ˣ) : ZMod p) ≠ 0 :=
            Units.ne_zero _
          simp
      · intro z _ hz; cases z with | none => exact absurd rfl hz | some _ => simp [orbitDFT]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some qj =>
      rcases qj with ⟨q, j⟩
      cases y with
      | none =>
        simp only [orbitDFT, mul_zero]
        apply Finset.sum_eq_zero
        intro z _
        cases z with
        | none => simp
        | some qk =>
          simp only [normalFactor, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
            permMat, Matrix.of_apply, orbitEquiv, Equiv.ofBijective_apply, orbitMap, smul_eq_mul]
          have hne1 : (((threeUnit p hp5)⁻¹ ^ qk.2.val * Quotient.out qk.1 : (ZMod p)ˣ) : ZMod p) ≠ 0 :=
            Units.ne_zero _
          have hne2 : (3 : ZMod p)⁻¹ *
              (((threeUnit p hp5)⁻¹ ^ qk.2.val * Quotient.out qk.1 : (ZMod p)ˣ) : ZMod p) ≠ 0 :=
            mul_ne_zero (inv_ne_zero (three_ne_zero_zmod p hp5)) hne1
          simp only [hne1, Ne.symm hne2, ↓reduceIte, mul_zero, add_zero]
      | some qk =>
        rcases qk with ⟨q', k⟩
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        simp only [orbitDFT, zero_mul, zero_add]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte]
          have hterm : ∀ l : Fin (orderThree p hp5),
              normalFactor p u (orbitEquiv p hp5 (some (q, l)))
                (orbitEquiv p hp5 (some (q', k))) =
              (if q = q' ∧ l = k then 1 else 0) +
                u * (if q = q' ∧ finSuccMod (orderThree_pos p hp5) l = k then 1 else 0) := by
            intro l
            unfold normalFactor
            simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, permMat,
              Matrix.of_apply, smul_eq_mul]
            rw [orbitEquiv_mul_three_inv p hp5 q l]
            have h1 : (orbitEquiv p hp5 (some (q, l)) = orbitEquiv p hp5 (some (q', k))) ↔
                (q = q' ∧ l = k) := by
              rw [(orbitEquiv p hp5).apply_eq_iff_eq, Option.some.injEq, Prod.mk.injEq]
            have h2 : (orbitEquiv p hp5 (some (q', k)) =
                orbitEquiv p hp5 (some (q, finSuccMod (orderThree_pos p hp5) l))) ↔
                (q = q' ∧ finSuccMod (orderThree_pos p hp5) l = k) := by
              rw [(orbitEquiv p hp5).apply_eq_iff_eq, Option.some.injEq, Prod.mk.injEq,
                  eq_comm (a := q'), eq_comm (a := k)]
            simp [h1, h2]
          simp_rw [hterm, mul_add, Finset.sum_add_distrib]
          by_cases hqq : q = q'
          · subst hqq
            simp only [true_and, ↓reduceIte, normalFactorEig]
            have hsum1 :
                (∑ l : Fin (orderThree p hp5),
                  star ((zetaThree p hp5) ^ (j.val * l.val)) * (if l = k then 1 else 0)) =
                star ((zetaThree p hp5) ^ (j.val * k.val)) := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hlk; simp [hlk]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hsum2 :
                (∑ l : Fin (orderThree p hp5),
                  star ((zetaThree p hp5) ^ (j.val * l.val)) *
                    (u * if finSuccMod (orderThree_pos p hp5) l = k then 1 else 0)) =
                u * (zetaThree p hp5) ^ j.val * star ((zetaThree p hp5) ^ (j.val * k.val)) := by
              set l0 := finPredMod (orderThree_pos p hp5) k
              rw [Finset.sum_eq_single l0]
              · rw [finSuccMod_finPredMod]
                simp only [↓reduceIte, mul_one]
                have hmod : (l0.val + 1) % orderThree p hp5 = k.val := by
                  have := congrArg Fin.val (finSuccMod_finPredMod (orderThree_pos p hp5) k)
                  simpa [finSuccMod, l0] using this
                have hpow : (zetaThree p hp5) ^ (j.val * (l0.val + 1)) =
                    (zetaThree p hp5) ^ (j.val * k.val) := by
                  have hprim := isPrimitiveRoot_zetaThree p hp5
                  have hle : k.val ≤ l0.val + 1 := by
                    rw [← hmod]; exact Nat.mod_le _ _
                  have hdiv : orderThree p hp5 ∣ (l0.val + 1) - k.val := by
                    have hrem : (l0.val + 1) % orderThree p hp5 = k.val % orderThree p hp5 := by
                      rw [hmod, Nat.mod_eq_of_lt k.isLt]
                    exact (Nat.modEq_iff_dvd' hle).mp hrem.symm
                  rcases hdiv with ⟨t, ht⟩
                  have heq : l0.val + 1 = k.val + orderThree p hp5 * t := by omega
                  have htriv : (zetaThree p hp5) ^ (j.val * (orderThree p hp5 * t)) = 1 := by
                    rw [show j.val * (orderThree p hp5 * t) = orderThree p hp5 * (j.val * t) by ring,
                        pow_mul, hprim.pow_eq_one, one_pow]
                  rw [heq, mul_add, pow_add, htriv, mul_one]
                have hstar : star ((zetaThree p hp5) ^ (j.val * l0.val)) =
                    (zetaThree p hp5) ^ j.val * star ((zetaThree p hp5) ^ (j.val * k.val)) := by
                  rw [← hpow, mul_add, mul_one, pow_add, star_mul,
                      ← mul_assoc, zetaThree_pow_mul_star p hp5 j.val, one_mul]
                rw [hstar]; ring
              · intro l _ hne
                have hne' : finSuccMod (orderThree_pos p hp5) l ≠ k := by
                  intro h; exact hne ((finSuccMod_eq_iff (orderThree_pos p hp5) l k).mp h)
                simp [hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum1, hsum2]; ring
          · simp [hqq]
        · intro q'' _ hne
          apply Finset.sum_eq_zero
          intro l _
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomm, Matrix.mul_assoc, orbitDFT_mul_orbitDFTInv, Matrix.mul_one]

/-- Self-contained cyclotomic factorization `∏_{j < r} (X - ζ^j) = X^r - 1` for a primitive `r`-th root `ζ`. -/
private lemma prod_X_sub_pow_eq_X_pow_sub_one {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hprim : IsPrimitiveRoot ζ r) :
    (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (ζ ^ j))) = Polynomial.X ^ r - 1 := by
  set Q : Polynomial ℂ := ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (ζ ^ j))
  set P : Polynomial ℂ := Polynomial.X ^ r - 1
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hr.ne'
  have hQ_deg : Q.natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
  have hP_deg : P.natDegree = r := by
    have hP1 : P = Polynomial.X ^ r - Polynomial.C (1 : ℂ) := by simp [P]
    rw [hP1]
    exact Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := r) (a := (1 : ℂ))
  have hdvd : Q ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      have hne : ζ ^ i ≠ ζ ^ j := fun heq =>
        hij (hprim.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro j _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm, pow_mul,
          hprim.pow_eq_one, one_pow, sub_self]
  rcases hdvd with ⟨R, hR⟩
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR
    exact hP_monic.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hP_deg, hQ_deg] at h1
    omega
  have hR_lead : R.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hcoeff0 : R.coeff 0 = 1 := by
    have hlc : R.coeff R.natDegree = 1 := hR_lead
    rwa [hR_deg] at hlc
  have hR_eq1 : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, hcoeff0, map_one]
  rw [hR, hR_eq1, mul_one]

/-- Exact polynomial root product `∏_{j : Fin r} (1 + u * ζ^j) = 1 - (-u)^r`. -/
lemma prod_one_add_mul_zetaThree (hp5 : 5 ≤ p) (u : ℂ) :
    (∏ j : Fin (orderThree p hp5), (1 + u * (zetaThree p hp5) ^ j.val)) =
      1 - (-u) ^ (orderThree p hp5) := by
  set r := orderThree p hp5
  set ζ := zetaThree p hp5
  have hr_pos : 0 < r := orderThree_pos p hp5
  have hprim : IsPrimitiveRoot ζ r := isPrimitiveRoot_zetaThree p hp5
  by_cases hu : u = 0
  · subst hu
    simp [zero_pow hr_pos.ne']
  · have hpoly : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (ζ ^ j))) =
        Polynomial.X ^ r - 1 := prod_X_sub_pow_eq_X_pow_sub_one hr_pos hprim
    have heval := congrArg (Polynomial.eval (-u⁻¹)) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at heval
    have hlhs : (-u) ^ r * ∏ j ∈ Finset.range r, (-u⁻¹ - ζ ^ j) =
        ∏ j ∈ Finset.range r, (1 + u * ζ ^ j) := by
      have hconst : (-u) ^ r = ∏ _j ∈ Finset.range r, (-u) := by simp
      rw [hconst, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      have : (-u) * (-u⁻¹ - ζ ^ j) = u * u⁻¹ + u * ζ ^ j := by ring
      rw [this, mul_inv_cancel₀ hu]
    have hrhs : (-u) ^ r * ((-u⁻¹) ^ r - 1) = 1 - (-u) ^ r := by
      rw [mul_sub, mul_one, ← mul_pow]
      have : (-u) * (-u⁻¹) = 1 := by
        calc (-u) * (-u⁻¹) = u * u⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hu
      rw [this, one_pow]
    rw [Fin.prod_univ_eq_prod_range (fun j => 1 + u * ζ ^ j), ← hlhs, ← hrhs]
    exact congrArg ((-u) ^ r * ·) heval

/-- Helper: `∑ h : ZMod p, h = 0` for prime `p ≥ 5`. -/
lemma sum_zmod_eq_zero (hp5 : 5 ≤ p) : (∑ h : ZMod p, h) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have hsum : (2 : ZMod p) * (∑ h : ZMod p, h) = 0 := by
    have hneg : (∑ h : ZMod p, (-h)) = ∑ h : ZMod p, h :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) (fun h : ZMod p => h)
    calc
      (2 : ZMod p) * (∑ h : ZMod p, h)
        = (∑ h : ZMod p, h) + (∑ h : ZMod p, h) := two_mul _
      _ = (∑ h : ZMod p, h) + (∑ h : ZMod p, (-h)) := by rw [hneg]
      _ = ∑ h : ZMod p, (h + (-h)) := (Finset.sum_add_distrib).symm
      _ = 0 := by simp
  exact (mul_eq_zero.mp hsum).resolve_left h2

/-- Determinant of every diagonal phase matrix `D_α` is identically `1` for prime `p ≥ 5`. -/
lemma det_phaseDiag (hp5 : 5 ≤ p) (α : ZMod p) : (phaseDiag p α).det = 1 := by
  unfold phaseDiag
  rw [Matrix.det_diagonal, addChar_sum, ← Finset.mul_sum, sum_zmod_eq_zero p hp5, mul_zero,
      addChar_zero]

/-- Determinant of `normalFactor p u = 1 + u · P_{3⁻¹}` in exact closed form. -/
theorem det_normalFactor (hp5 : 5 ≤ p) (u : ℂ) :
    (normalFactor p u).det =
      (1 + u) * (1 - (-u) ^ (orderThree p hp5)) ^ ((p - 1) / orderThree p hp5) := by
  have hdiag := orbitDFT_conj_normalFactor p hp5 u
  have hdet_diag :
      (orbitDFT p hp5 *
        Matrix.reindex (orbitEquiv p hp5).symm (orbitEquiv p hp5).symm (normalFactor p u) *
        orbitDFTInv p hp5).det =
      (Matrix.diagonal (normalFactorEig p hp5 u)).det := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      orbitDFT_mul_orbitDFTInv, Matrix.det_one, one_mul, Matrix.det_reindex_self,
      Matrix.det_diagonal] at hdet_diag
  rw [hdet_diag, Fintype.prod_option, Fintype.prod_prod_type]
  simp only [normalFactorEig, prod_one_add_mul_zetaThree p hp5 u, Finset.prod_const,
      Finset.card_univ, card_orbitIndex p hp5]

/-- **Theorem 1A(4) — Exact Closed-Form Determinant Law for `M_p(ξ; u)` (100% `ξ`-Independent!):**
`det (M_p(ξ; u)) = det (P_2) * (1 + u) * (1 - (-u)^{r_3}) ^ ((p - 1) / r_3)`. -/
theorem det_transferMat (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) :
    (transferMat p ξ u).det =
      (permMat p 2).det * (1 + u) *
        (1 - (-u) ^ (orderThree p hp5)) ^ ((p - 1) / orderThree p hp5) := by
  have hpol := congrArg Matrix.det (transferMat_polar_factorization p hp5 ξ u)
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      polarGauge_mul_conjTranspose, Matrix.det_one, one_mul] at hpol
  unfold twistedDoubling at hpol
  rw [Matrix.det_mul, Matrix.det_mul, det_phaseDiag p hp5, one_mul,
      det_normalFactor p hp5 u] at hpol
  rw [hpol]
  ring

lemma norm_det_permMat_two (hp5 : 5 ≤ p) : ‖(permMat p 2).det‖ = 1 := by
  have h1 : (permMat p 2).det * ((permMat p 2)ᴴ).det = 1 := by
    rw [← Matrix.det_mul, permMat_mul_conjTranspose p (two_ne_zero_zmod p hp5), Matrix.det_one]
  rw [Matrix.det_conjTranspose] at h1
  have hsq : ‖(permMat p 2).det‖ ^ 2 = 1 := by
    have hmul : (permMat p 2).det * starRingEnd ℂ ((permMat p 2).det) = 1 := h1
    rw [Complex.mul_conj'] at hmul
    exact_mod_cast hmul
  nlinarith [norm_nonneg (permMat p 2).det]

/-- Exact `ξ`-independent modulus of `det (M_p(ξ; u))`. -/
theorem norm_det_transferMat (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) :
    ‖(transferMat p ξ u).det‖ =
      ‖1 + u‖ * ‖1 - (-u) ^ (orderThree p hp5)‖ ^ ((p - 1) / orderThree p hp5) := by
  rw [det_transferMat p hp5 ξ u, norm_mul, norm_mul, norm_pow, norm_det_permMat_two p hp5, one_mul]

/-- **Theorem 1A(5) — Exact Closed-Form Hermitian Trace Moments on `⟨3⟩`-Orbits (All `k ≥ 0`):**
`Tr((M_p(ξ; u) * M_p(ξ; u)ᴴ)^k) = (‖1 + u‖²)^k + d_3 * ∑_{j : Fin r_3} (‖1 + u · ζ^j‖²)^k`. -/
theorem trace_gram_pow_closed_form (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) (k : ℕ) :
    Matrix.trace ((transferMat p ξ u * (transferMat p ξ u)ᴴ) ^ k) =
      ((‖1 + u‖ ^ 2 : ℝ) : ℂ) ^ k +
        (((p - 1) / orderThree p hp5 : ℕ) : ℂ) *
          ∑ j : Fin (orderThree p hp5),
            ((‖1 + u * (zetaThree p hp5) ^ j.val‖ ^ 2 : ℝ) : ℂ) ^ k := by
  rw [trace_gram_pow_eq_normalFactor p hp5 ξ u k]
  set e := orbitEquiv p hp5
  set B := Matrix.reindex e.symm e.symm (normalFactor p u)
  set D := Matrix.diagonal (normalFactorEig p hp5 u)
  have hB : orbitDFT p hp5 * B * orbitDFTInv p hp5 = D :=
    orbitDFT_conj_normalFactor p hp5 u
  have hBstar : orbitDFT p hp5 * Bᴴ * orbitDFTInv p hp5 = Dᴴ := by
    have hD : Dᴴ = Matrix.diagonal (fun x => star (normalFactorEig p hp5 u x)) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [D, Matrix.conjTranspose_apply]
      · simp [D, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
    have hWW : orbitDFT p hp5 * (orbitDFT p hp5)ᴴ =
        Matrix.diagonal (Option.elim' (1 : ℂ) (fun _ => (orderThree p hp5 : ℂ))) := by
      ext x y
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      cases x with
      | none =>
        cases y with
        | none =>
          rw [Finset.sum_eq_single none]
          · simp [orbitDFT, Matrix.conjTranspose_apply]
          · intro z _ hz; cases z with | none => exact absurd rfl hz | some _ => simp [orbitDFT]
          · intro h; exact absurd (Finset.mem_univ _) h
        | some _ =>
          simp only [reduceCtorEq, ↓reduceIte]
          apply Finset.sum_eq_zero; intro z _
          cases z with
          | none => simp [Matrix.conjTranspose_apply, orbitDFT]
          | some _ => simp [orbitDFT]
      | some qj =>
        rcases qj with ⟨q, j⟩
        cases y with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte]
          apply Finset.sum_eq_zero; intro z _
          cases z with
          | none => simp [orbitDFT]
          | some _ => simp [Matrix.conjTranspose_apply, orbitDFT]
        | some qj' =>
          rcases qj' with ⟨q', j'⟩
          rw [Fintype.sum_option, Fintype.sum_prod_type]
          simp only [orbitDFT, Matrix.conjTranspose_apply, zero_mul, zero_add]
          by_cases hqq : q = q'
          · subst hqq
            rw [Finset.sum_eq_single q]
            · simp only [↓reduceIte, star_star]
              rw [sum_fin_zetaThree_orth p hp5 j j']
              by_cases hjj : j = j'
              · subst hjj; simp
              · simp [hjj]
            · intro q'' _ hne
              apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hne : some (q, j) ≠ some (q', j') :=
              fun h => hqq (Prod.mk.inj (Option.some.inj h)).1
            simp only [hne, ↓reduceIte]
            apply Finset.sum_eq_zero; intro q'' _
            apply Finset.sum_eq_zero; intro m _
            by_cases h1 : q = q''
            · subst h1; simp [Ne.symm hqq]
            · simp [h1]
    have hcommB : orbitDFT p hp5 * B = D * orbitDFT p hp5 := by
      calc
        orbitDFT p hp5 * B = (orbitDFT p hp5 * B * orbitDFTInv p hp5) * orbitDFT p hp5 := by
          rw [Matrix.mul_assoc, orbitDFTInv_mul_orbitDFT, Matrix.mul_one]
        _ = D * orbitDFT p hp5 := by rw [hB]
    have hct := congrArg Matrix.conjTranspose hcommB
    simp only [Matrix.conjTranspose_mul] at hct
    have hmul := congrArg (orbitDFT p hp5 * ·) hct
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW] at hmul
    have hdiag_comm :
        Matrix.diagonal (Option.elim' (1 : ℂ) (fun _ => (orderThree p hp5 : ℂ))) * Dᴴ =
        Dᴴ * Matrix.diagonal (Option.elim' (1 : ℂ) (fun _ => (orderThree p hp5 : ℂ))) := by
      rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext x; ring
    rw [hdiag_comm, ← hWW, Matrix.mul_assoc] at hmul
    have hW_ct_inv : (orbitDFT p hp5)ᴴ * (orbitDFTInv p hp5)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, orbitDFTInv_mul_orbitDFT, Matrix.conjTranspose_one]
    have hfin := congrArg (· * (orbitDFTInv p hp5)ᴴ) hmul
    simp only [Matrix.mul_assoc, hW_ct_inv, Matrix.mul_one] at hfin
    rw [hfin, Matrix.mul_assoc, orbitDFT_mul_orbitDFTInv, Matrix.mul_one]
  have hBBstar : orbitDFT p hp5 * (B * Bᴴ) * orbitDFTInv p hp5 = D * Dᴴ := by
    calc
      orbitDFT p hp5 * (B * Bᴴ) * orbitDFTInv p hp5
        = (orbitDFT p hp5 * B * orbitDFTInv p hp5) *
            (orbitDFT p hp5 * Bᴴ * orbitDFTInv p hp5) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (orbitDFTInv p hp5), orbitDFTInv_mul_orbitDFT, Matrix.one_mul]
      _ = D * Dᴴ := by rw [hB, hBstar]
  have hpow : ∀ n : ℕ, orbitDFT p hp5 * (B * Bᴴ) ^ n * orbitDFTInv p hp5 = (D * Dᴴ) ^ n := by
    intro n
    induction n with
    | zero => simp [orbitDFT_mul_orbitDFTInv]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih, ← hBBstar]
      calc
        orbitDFT p hp5 * ((B * Bᴴ) ^ n * (B * Bᴴ)) * orbitDFTInv p hp5
          = orbitDFT p hp5 * (B * Bᴴ) ^ n * (orbitDFTInv p hp5 * orbitDFT p hp5) *
              (B * Bᴴ) * orbitDFTInv p hp5 := by
            rw [orbitDFTInv_mul_orbitDFT, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = orbitDFT p hp5 * (B * Bᴴ) ^ n * orbitDFTInv p hp5 *
              (orbitDFT p hp5 * (B * Bᴴ) * orbitDFTInv p hp5) := by
            simp only [Matrix.mul_assoc]
  have hre_mul : ∀ M N : Matrix (ZMod p) (ZMod p) ℂ,
      Matrix.reindex e.symm e.symm (M * N) =
        Matrix.reindex e.symm e.symm M * Matrix.reindex e.symm e.symm N := by
    intro M N
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm]
    exact (Equiv.sum_comp e (fun h => M (e x) h * N h (e y))).symm
  have hre_ct : Matrix.reindex e.symm e.symm (normalFactor p u)ᴴ = Bᴴ := by
    ext x y
    simp [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hre1 : Matrix.reindex e.symm e.symm (normalFactor p u * (normalFactor p u)ᴴ) = B * Bᴴ := by
    rw [hre_mul, hre_ct]
  have hre_pow : ∀ n : ℕ,
      Matrix.reindex e.symm e.symm ((normalFactor p u * (normalFactor p u)ᴴ) ^ n) =
        (B * Bᴴ) ^ n := by
    intro n
    induction n with
    | zero =>
      ext x y
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, hre_mul, ih, hre1]
  have htr1 : Matrix.trace ((normalFactor p u * (normalFactor p u)ᴴ) ^ k) =
      Matrix.trace ((B * Bᴴ) ^ k) := by
    rw [← hre_pow k]
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
    exact (Equiv.sum_comp e (fun h => ((normalFactor p u * (normalFactor p u)ᴴ) ^ k) h h)).symm
  have htr2 : Matrix.trace ((B * Bᴴ) ^ k) = Matrix.trace ((D * Dᴴ) ^ k) := by
    rw [← hpow k, Matrix.trace_mul_cycle, orbitDFTInv_mul_orbitDFT, Matrix.one_mul]
  rw [htr1, htr2]
  have hDD : D * Dᴴ = Matrix.diagonal (fun x => ((‖normalFactorEig p hp5 u x‖ ^ 2 : ℝ) : ℂ)) := by
    have hDct : Dᴴ = Matrix.diagonal (fun x => star (normalFactorEig p hp5 u x)) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [D, Matrix.conjTranspose_apply]
      · simp [D, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
    rw [hDct, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    change normalFactorEig p hp5 u x * starRingEnd ℂ (normalFactorEig p hp5 u x) = _
    rw [Complex.mul_conj']
    norm_cast
  rw [hDD, Matrix.diagonal_pow, Matrix.trace_diagonal, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Pi.pow_apply, normalFactorEig, Finset.sum_const, Finset.card_univ,
      card_orbitIndex p hp5, nsmul_eq_mul]

/-- **Theorem 1A(6) — Exact Zero-Error Binomial Hermitian Trace Moments for ALL `k < r_3(p)`:**
For every `k < orderThree p hp5`,
`Tr((M_p(ξ; u) * M_p(ξ; u)ᴴ)^k) = (‖1 + u‖²)^k + (p - 1) * ∑_{a=0}^k C(k, a)² (‖u‖²)^a`
with **ZERO `1/p` error** and 100% independence of `ξ`. -/
theorem trace_gram_pow_binomial_exact (hp5 : 5 ≤ p) (ξ : ZMod p) (u : ℂ) {k : ℕ}
    (hk : k < orderThree p hp5) :
    Matrix.trace ((transferMat p ξ u * (transferMat p ξ u)ᴴ) ^ k) =
      ((‖1 + u‖ ^ 2 : ℝ) : ℂ) ^ k +
        ((p - 1 : ℕ) : ℂ) *
          ∑ a ∈ Finset.range (k + 1),
            ((Nat.choose k a : ℂ) ^ 2) * (((‖u‖ ^ 2 : ℝ) : ℂ) ^ a) := by
  rw [trace_gram_pow_closed_form p hp5 ξ u k]
  congr 1
  set r := orderThree p hp5
  set ζ := zetaThree p hp5
  have hsum_j :
      (∑ j : Fin r, ((‖1 + u * ζ ^ j.val‖ ^ 2 : ℝ) : ℂ) ^ k) =
        (r : ℂ) * ∑ a ∈ Finset.range (k + 1),
          ((Nat.choose k a : ℂ) ^ 2) * (((‖u‖ ^ 2 : ℝ) : ℂ) ^ a) := by
    have hterm : ∀ j : Fin r,
        ((‖1 + u * ζ ^ j.val‖ ^ 2 : ℝ) : ℂ) ^ k =
          (1 + u * ζ ^ j.val) ^ k * (1 + star u * star (ζ ^ j.val)) ^ k := by
      intro j
      rw [← mul_pow]
      congr 1
      have hconj : starRingEnd ℂ (1 + u * ζ ^ j.val) = 1 + star u * star (ζ ^ j.val) := by
        simp [map_add, map_mul]
      rw [← hconj, Complex.mul_conj']
      norm_cast
    simp_rw [hterm]
    have hexp : ∀ j : Fin r,
        (1 + u * ζ ^ j.val) ^ k * (1 + star u * star (ζ ^ j.val)) ^ k =
          ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
            (Nat.choose k a : ℂ) * (Nat.choose k b : ℂ) * u ^ a * (star u) ^ b *
              (ζ ^ (a * j.val) * star (ζ ^ (b * j.val))) := by
      intro j
      rw [add_comm 1 (u * ζ ^ j.val), add_comm 1 (star u * star (ζ ^ j.val)),
          add_pow, add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [one_pow, mul_one, mul_pow, ← star_pow, ← pow_mul]
      rw [mul_comm j.val a, mul_comm j.val b]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ Finset.range (k + 1),
        (∑ j : Fin r, ∑ b ∈ Finset.range (k + 1),
          (Nat.choose k a : ℂ) * (Nat.choose k b : ℂ) * u ^ a * (star u) ^ b *
            (ζ ^ (a * j.val) * star (ζ ^ (b * j.val)))) =
        (r : ℂ) * (((Nat.choose k a : ℂ) ^ 2) * (((‖u‖ ^ 2 : ℝ) : ℂ) ^ a)) := by
      intro a ha
      rw [Finset.sum_comm]
      have hlt_a : a < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hk
      rw [Finset.sum_eq_single a]
      · have hconst : ∀ j : Fin r,
            (Nat.choose k a : ℂ) * (Nat.choose k a : ℂ) * u ^ a * (star u) ^ a *
              (ζ ^ (a * j.val) * star (ζ ^ (a * j.val))) =
            ((Nat.choose k a : ℂ) ^ 2) * (((‖u‖ ^ 2 : ℝ) : ℂ) ^ a) := by
          intro j
          rw [zetaThree_pow_mul_star p hp5 (a * j.val), mul_one]
          have huu : u ^ a * (star u) ^ a = (((‖u‖ ^ 2 : ℝ) : ℂ) ^ a) := by
            rw [← mul_pow]
            congr 1
            change u * starRingEnd ℂ u = _
            rw [Complex.mul_conj']
            norm_cast
          calc
            (Nat.choose k a : ℂ) * (Nat.choose k a : ℂ) * u ^ a * (star u) ^ a
              = (Nat.choose k a : ℂ) ^ 2 * (u ^ a * (star u) ^ a) := by ring
            _ = (Nat.choose k a : ℂ) ^ 2 * (((‖u‖ ^ 2 : ℝ) : ℂ) ^ a) := by rw [huu]
        simp_rw [hconst]
        simp [Finset.sum_const, nsmul_eq_mul]
      · intro b hb hba
        have hlt_b : b < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hk
        rw [← Finset.mul_sum]
        have horth : (∑ j : Fin r, ζ ^ (a * j.val) * star (ζ ^ (b * j.val))) = 0 := by
          have hswap : ∀ j : Fin r,
              ζ ^ (a * j.val) * star (ζ ^ (b * j.val)) =
                star (ζ ^ (b * j.val)) * ζ ^ (a * j.val) := fun j => mul_comm _ _
          simp_rw [hswap]
          have h := sum_fin_zetaThree_orth p hp5 ⟨b, hlt_b⟩ ⟨a, hlt_a⟩
          have hne : (⟨b, hlt_b⟩ : Fin r) ≠ ⟨a, hlt_a⟩ := fun heq => hba (congrArg Fin.val heq)
          simp only [hne, ↓reduceIte] at h
          exact h
        rw [horth, mul_zero]
      · intro hnot; exact absurd ha hnot
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum_j, ← mul_assoc]
  congr 1
  norm_cast
  exact Nat.div_mul_cancel (orderThree_dvd_pred p hp5)

/-! ### Theorem 1B: Strict Commutator Contraction `‖λ‖ < 1 + ‖u‖` on `(ZMod p)ˣ` (Wave 251C Thm 1B(1)) -/

/-- Exact Euclidean energy identity for `‖a + u * b‖^2` used in Strict Commutator Contraction. -/
private lemma norm_sq_add_mul_identity (a b u : ℂ) (hu : u ≠ 0) :
    (1 + ‖u‖) * (‖a‖ ^ 2 + ‖u‖ * ‖b‖ ^ 2) - ‖a + u * b‖ ^ 2 =
      ‖u‖ * ‖a - (u / (‖u‖ : ℂ)) * b‖ ^ 2 := by
  set r : ℝ := ‖u‖
  have hr : 0 < r := norm_pos_iff.mpr hu
  set ω : ℂ := u / (r : ℂ)
  have hωnorm : ‖ω‖ = 1 := by
    dsimp [ω]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hu_eq : u = (r : ℂ) * ω := by
    dsimp [ω]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hω_sq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have := hnsq ω; rw [hωnorm, one_pow] at this; exact this.symm
  rw [hu_eq, hnsq (a + (r : ℂ) * ω * b), hnsq (a - ω * b), hnsq a, hnsq b]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination -(r + r ^ 2) * (b.re ^ 2 + b.im ^ 2) * hω_sq

private lemma mulVec_permMat (a : ZMod p) (v : ZMod p → ℂ) (h : ZMod p) :
    (permMat p a).mulVec v h = v (a * h) := by
  rw [Matrix.mulVec]
  change ∑ h' : ZMod p, (if h' = a * h then 1 else 0) * v h' = v (a * h)
  rw [Finset.sum_eq_single (a * h)]
  · simp
  · intro h' _ hh'; simp [hh']
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma mulVec_phaseDiag (α : ZMod p) (v : ZMod p → ℂ) (h : ZMod p) :
    (phaseDiag p α).mulVec v h = addChar p (α * h) * v h := by
  unfold phaseDiag
  simp [Matrix.mulVec_diagonal]

private lemma sum_norm_sq_mulVec_permMat {a : ZMod p} (ha : a ≠ 0) (v : ZMod p → ℂ) :
    (∑ h : ZMod p, ‖(permMat p a).mulVec v h‖ ^ 2) = ∑ h : ZMod p, ‖v h‖ ^ 2 := by
  simp_rw [mulVec_permMat]
  exact Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun h => ‖v h‖ ^ 2)

private lemma sum_norm_sq_mulVec_phaseDiag (α : ZMod p) (v : ZMod p → ℂ) :
    (∑ h : ZMod p, ‖(phaseDiag p α).mulVec v h‖ ^ 2) = ∑ h : ZMod p, ‖v h‖ ^ 2 := by
  simp_rw [mulVec_phaseDiag, norm_mul, norm_addChar, one_mul]

/-- **Theorem 1B — Strict Commutator Contraction on `(ZMod p)ˣ` (Wave 251C Thm 1B(1)):**
For EVERY prime `p ≥ 5`, `ξ ≠ 0`, `u ≠ 0`, and every nonzero eigenvector `v` of `M_p(ξ; u)`
supported on `(ZMod p)ˣ` (`v 0 = 0`), its eigenvalue `λ` satisfies **strictly** `‖λ‖ < 1 + ‖u‖`. -/
theorem transferMat_strict_contraction_on_units (hp5 : 5 ≤ p) {ξ : ZMod p} (hξ : ξ ≠ 0)
    {u : ℂ} (hu : u ≠ 0) {v : ZMod p → ℂ} (hv : v ≠ 0) (hv0 : v 0 = 0)
    {lam : ℂ} (heig : (transferMat p ξ u).mulVec v = lam • v) :
    ‖lam‖ < 1 + ‖u‖ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have h23 : (2 : ZMod p) * (3 : ZMod p)⁻¹ ≠ 0 := two_mul_three_inv_ne_zero p hp5
  set x : ZMod p → ℂ := (permMat p 2).mulVec v
  set y : ZMod p → ℂ := (phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)).mulVec v
  set S : ℝ := ∑ h : ZMod p, ‖v h‖ ^ 2
  have hS_pos : 0 < S := by
    have hex : ∃ h, v h ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨h0, hh0⟩
    exact Finset.sum_pos' (fun h _ => sq_nonneg _)
      ⟨h0, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hh0)⟩
  have hSx : (∑ h : ZMod p, ‖x h‖ ^ 2) = S := sum_norm_sq_mulVec_permMat p h2 v
  have hSy : (∑ h : ZMod p, ‖y h‖ ^ 2) = S := by
    dsimp [y]
    rw [← Matrix.mulVec_mulVec, sum_norm_sq_mulVec_phaseDiag, sum_norm_sq_mulVec_permMat p h23]
  have hMv : ∀ h : ZMod p, x h + u * y h = lam * v h := by
    intro h
    have h1 := congrFun heig h
    simpa [transferMat, Matrix.add_mulVec, Matrix.smul_mulVec, x, y] using h1
  have hsum_id :
      ((1 + ‖u‖) ^ 2 - ‖lam‖ ^ 2) * S =
        ‖u‖ * ∑ h : ZMod p, ‖x h - (u / (‖u‖ : ℂ)) * y h‖ ^ 2 := by
    have hsum :
        (∑ h : ZMod p, ((1 + ‖u‖) * (‖x h‖ ^ 2 + ‖u‖ * ‖y h‖ ^ 2) - ‖x h + u * y h‖ ^ 2)) =
        ∑ h : ZMod p, (‖u‖ * ‖x h - (u / (‖u‖ : ℂ)) * y h‖ ^ 2) :=
      Finset.sum_congr rfl (fun h _ => norm_sq_add_mul_identity (x h) (y h) u hu)
    simp only [hMv, norm_mul, mul_pow, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum
    rw [hSx, hSy] at hsum
    linarith
  have hrhs_nonneg : 0 ≤ ‖u‖ * ∑ h : ZMod p, ‖x h - (u / (‖u‖ : ℂ)) * y h‖ ^ 2 :=
    mul_nonneg (norm_nonneg u) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle_sq : ‖lam‖ ^ 2 ≤ (1 + ‖u‖) ^ 2 := by nlinarith
  have hle : ‖lam‖ ≤ 1 + ‖u‖ := by nlinarith [norm_nonneg lam, norm_nonneg u]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hzero : ‖u‖ * ∑ h : ZMod p, ‖x h - (u / (‖u‖ : ℂ)) * y h‖ ^ 2 = 0 := by
      rw [← hsum_id, heq, sub_self, zero_mul]
    have hsum0 : (∑ h : ZMod p, ‖x h - (u / (‖u‖ : ℂ)) * y h‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (norm_ne_zero_iff.mpr hu)
    have hxy : ∀ h : ZMod p, x h = (u / (‖u‖ : ℂ)) * y h := by
      intro h
      have hterm0 : ‖x h - (u / (‖u‖ : ℂ)) * y h‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 h (Finset.mem_univ h)
      have hn0 : ‖x h - (u / (‖u‖ : ℂ)) * y h‖ = 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    set ω : ℂ := u / (‖u‖ : ℂ)
    have h1r_ne : ((1 + ‖u‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [norm_pos_iff.mpr hu])
    have hω_ne : ω ≠ 0 := div_ne_zero hu (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
    have hlam_ne : lam ≠ 0 := by
      intro h0; rw [h0, norm_zero] at heq; linarith [norm_pos_iff.mpr hu]
    set α : ℂ := lam / ((1 + ‖u‖ : ℝ) : ℂ)
    set β : ℂ := α / ω
    have hα_ne : α ≠ 0 := div_ne_zero hlam_ne h1r_ne
    have hβ_ne : β ≠ 0 := div_ne_zero hα_ne hω_ne
    have hxv : x = α • v := by
      funext h
      have h2eq : ((1 + ‖u‖ : ℝ) : ℂ) * x h = lam * v h := by
        have hxy' : u * y h = (‖u‖ : ℂ) * x h := by
          rw [hxy h]
          dsimp [ω]
          have hr_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
          field_simp [hr_ne]
        have hadd := hMv h
        rw [hxy'] at hadd
        push_cast
        linear_combination hadd
      simp only [Pi.smul_apply, smul_eq_mul, α, div_mul_eq_mul_div]
      exact (eq_div_iff h1r_ne).mpr (by rw [mul_comm, h2eq])
    have hyv : y = β • v := by
      funext h
      have h1 := congrFun hxv h
      rw [hxy h] at h1
      simp only [Pi.smul_apply, smul_eq_mul, β, div_mul_eq_mul_div] at h1 ⊢
      exact (eq_div_iff hω_ne).mpr (by rw [mul_comm, h1])
    set g1 := permMat p 2
    set g2 := phaseDiag p ξ * permMat p (2 * (3 : ZMod p)⁻¹)
    have hg1v : g1.mulVec v = α • v := hxv
    have hg2v : g2.mulVec v = β • v := hyv
    have hg1hv : g1ᴴ.mulVec v = α⁻¹ • v := by
      have h1 := congrArg (g1ᴴ.mulVec ·) hg1v
      rw [Matrix.mulVec_mulVec, permMat_conjTranspose_mul p h2, Matrix.one_mulVec,
          Matrix.mulVec_smul] at h1
      have h2 := congrArg (α⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hα_ne, one_smul] at h2
      exact h2.symm
    have hg2hv : g2ᴴ.mulVec v = β⁻¹ • v := by
      have hunit : g2ᴴ * g2 = 1 := by
        dsimp [g2]
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (phaseDiag p ξ)ᴴ, phaseDiag_conjTranspose_mul, Matrix.one_mul,
            permMat_conjTranspose_mul p h23]
      have h1 := congrArg (g2ᴴ.mulVec ·) hg2v
      rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      have h2 := congrArg (β⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul] at h2
      exact h2.symm
    have hDv : (phaseDiag p ξ).mulVec v = v := by
      rw [← commutator_perm2_twisted p hp5 ξ]
      change (g1 * g2 * g1ᴴ * g2ᴴ).mulVec v = v
      rw [← Matrix.mulVec_mulVec, hg2hv, Matrix.mulVec_smul,
          ← Matrix.mulVec_mulVec, hg1hv, Matrix.mulVec_smul,
          ← Matrix.mulVec_mulVec, hg2v, Matrix.mulVec_smul,
          hg1v, smul_smul, smul_smul, smul_smul]
      have hsc : β⁻¹ * α⁻¹ * β * α = 1 := by field_simp [hα_ne, hβ_ne]
      rw [hsc, one_smul]
    have hvzero : v = 0 := by
      funext h
      by_cases hh : h = 0
      · subst hh; exact hv0
      · have h1 := congrFun hDv h
        rw [mulVec_phaseDiag] at h1
        have hsub : (addChar p (ξ * h) - 1) * v h = 0 := by linear_combination h1
        have hne1 : addChar p (ξ * h) - 1 ≠ 0 :=
          sub_ne_zero.mpr (addChar_ne_one_of_ne_zero p (mul_ne_zero hξ hh))
        exact (mul_eq_zero.mp hsub).resolve_left hne1
    exact hv hvzero

/-! ## Part 2: Exact Algebraic Kernel Theorem for `M_p(ξ; 1)` (Wave 252C Thm 1D) -/

/-- Group-theoretic equivalence: `2 ∣ orderOf (3 : (ZMod p)ˣ) ↔ (-1 : (ZMod p)ˣ) ∈ ⟨3⟩`. -/
theorem two_dvd_orderThree_iff_neg_one_mem (hp5 : 5 ≤ p) :
    2 ∣ orderThree p hp5 ↔ (-1 : (ZMod p)ˣ) ∈ subgroupThree p hp5 := by
  set u3 := threeUnit p hp5
  set r := orderThree p hp5
  have hr_pos : 0 < r := orderThree_pos p hp5
  have hneg_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have hval : (-1 : ZMod p) = (1 : ZMod p) := congrArg Units.val h
    have h20 : (2 : ZMod p) = 0 := by linear_combination -hval
    exact two_ne_zero_zmod p hp5 h20
  constructor
  · rintro ⟨m, hm⟩
    have hm_pos : 0 < m := by omega
    have hm_lt : m < r := by omega
    have hsq : (u3 ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hm]
      exact pow_orderOf_eq_one u3
    have hne1 : u3 ^ m ≠ 1 := by
      intro h1
      have hdvd : r ∣ m := orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd hm_pos hdvd
      omega
    have hval_sq : ((u3 ^ m : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq]; rfl
    have hfact : (((u3 ^ m : (ZMod p)ˣ) : ZMod p) - 1) *
        (((u3 ^ m : (ZMod p)ˣ) : ZMod p) + 1) = 0 := by
      linear_combination hval_sq
    rcases mul_eq_zero.mp hfact with h1 | h2
    · exfalso; exact hne1 (Units.ext (sub_eq_zero.mp h1))
    · have heq : u3 ^ m = -1 := Units.ext (eq_neg_of_add_eq_zero_left h2)
      rw [← heq]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers u3) m
  · intro hmem
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have h2k : u3 ^ (2 * k) = 1 := by
      rw [mul_comm, zpow_mul, hk]
      norm_num
    have hdvd2k : (r : ℤ) ∣ 2 * k := orderOf_dvd_iff_zpow_eq_one.mpr h2k
    have hndvd : ¬ ((r : ℤ) ∣ k) := by
      intro hd
      have hk1 : u3 ^ k = 1 := orderOf_dvd_iff_zpow_eq_one.mp hd
      rw [hk] at hk1
      exact hneg_ne hk1
    rcases hdvd2k with ⟨q, hq⟩
    by_contra hodd
    have hcop : Nat.Coprime r 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have hcopz : IsCoprime (r : ℤ) 2 := hcop.isCoprime
    have hr_dvd_k : (r : ℤ) ∣ k := hcopz.dvd_of_dvd_mul_left ⟨q, hq⟩
    exact hndvd hr_dvd_k

/-- Every vector in `ker (M_p(ξ; 1))` vanishes at the `0`-coordinate (`v 0 = 0`). -/
theorem ker_transferMat_one_zero_coord (_hp5 : 5 ≤ p) (ξ : ZMod p)
    {v : ZMod p → ℂ} (hv : v ∈ LinearMap.ker (Matrix.toLin' (transferMat p ξ 1))) :
    v 0 = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
  have h0 := congrFun hv 0
  simp only [transferMat, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      mulVec_phaseDiag, mulVec_permMat, mul_zero, addChar_zero, one_mul, Pi.add_apply,
      Pi.zero_apply] at h0
  have h2v : (2 : ℂ) * v 0 = 0 := by linear_combination h0
  exact (mul_eq_zero.mp h2v).resolve_left two_ne_zero

/-- Exact determinant vanishing criterion at `u = 1`: `det (M_p(ξ; 1)) = 0 ↔ 2 ∣ orderOf (3 : (ZMod p)ˣ)`. -/
theorem det_transferMat_one_eq_zero_iff (hp5 : 5 ≤ p) (ξ : ZMod p) :
    (transferMat p ξ 1).det = 0 ↔ 2 ∣ orderThree p hp5 := by
  rw [det_transferMat p hp5 ξ 1]
  have hp2_ne : (permMat p 2).det ≠ 0 := by
    intro h0
    have hn := norm_det_permMat_two p hp5
    rw [h0, norm_zero] at hn
    norm_num at hn
  have h2_ne : (1 + 1 : ℂ) ≠ 0 := by norm_num
  have hd3_pos : 0 < (p - 1) / orderThree p hp5 := by
    rw [← card_orbitIndex p hp5]
    exact Fintype.card_pos
  simp only [mul_eq_zero, hp2_ne, h2_ne, false_or, pow_eq_zero_iff hd3_pos.ne', sub_eq_zero]
  constructor
  · intro h
    by_contra hodd
    have hneg : (-1 : ℂ) ^ orderThree p hp5 = -1 :=
      Odd.neg_one_pow (Nat.not_even_iff_odd.mp (fun ⟨m, hm⟩ => hodd ⟨m, by omega⟩))
    rw [hneg] at h
    norm_num at h
  · rintro ⟨m, hm⟩
    rw [hm, pow_mul]
    norm_num

/-- Helper: `finrank ℂ (ker (Matrix.diagonal d).toLin') = Fintype.card { x | d x = 0 }`. -/
private lemma finrank_ker_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal d))) =
      Fintype.card { x : ι // d x = 0 } := by
  let e : LinearMap.ker (Matrix.toLin' (Matrix.diagonal d)) ≃ₗ[ℂ]
      ({ x : ι // d x = 0 } → ℂ) :=
    { toFun := fun v x => v.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i => if h : d i = 0 then f ⟨i, h⟩ else 0, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          funext i
          rw [Matrix.mulVec_diagonal]
          by_cases h : d i = 0
          · simp [h]
          · simp [h]⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        by_cases h : d i = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hv := congrFun (LinearMap.mem_ker.mp v.2) i
          rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal] at hv
          exact ((mul_eq_zero.mp hv).resolve_left h).symm
      right_inv := fun f => by
        funext x
        simp [x.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi]

/-- Fast generic helper: invertible matrix equivalence `L * A * R = B` preserves `finrank (ker)`. -/
private lemma finrank_ker_eq_of_mul_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B L Linv R Rinv : Matrix ι ι ℂ}
    (_hL : L * Linv = 1) (hL' : Linv * L = 1)
    (hR : R * Rinv = 1) (hR' : Rinv * R = 1)
    (hAB : L * A * R = B) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' B)) := by
  have hA : A = Linv * B * Rinv := by
    calc
      A = (Linv * L) * A * (R * Rinv) := by rw [hL', hR, Matrix.one_mul, Matrix.mul_one]
      _ = Linv * (L * A * R) * Rinv := by simp only [Matrix.mul_assoc]
      _ = Linv * B * Rinv := by rw [hAB]
  let e : LinearMap.ker (Matrix.toLin' A) ≃ₗ[ℂ] LinearMap.ker (Matrix.toLin' B) :=
    { toFun := fun v =>
        ⟨Rinv.mulVec v.1, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← hAB, Matrix.mulVec_mulVec,
              Matrix.mul_assoc (L * A), hR, Matrix.mul_one, ← Matrix.mulVec_mulVec]
          have hv : A.mulVec v.1 = 0 := LinearMap.mem_ker.mp v.2
          rw [hv, Matrix.mulVec_zero]⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact Matrix.mulVec_smul _ _ _
      invFun := fun w =>
        ⟨R.mulVec w.1, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply, hA, Matrix.mulVec_mulVec,
              Matrix.mul_assoc (Linv * B), hR', Matrix.mul_one, ← Matrix.mulVec_mulVec]
          have hw : B.mulVec w.1 = 0 := LinearMap.mem_ker.mp w.2
          rw [hw, Matrix.mulVec_zero]⟩
      left_inv := fun v => by
        apply Subtype.ext; simp [Matrix.mulVec_mulVec, hR]
      right_inv := fun w => by
        apply Subtype.ext; simp [Matrix.mulVec_mulVec, hR'] }
  exact LinearEquiv.finrank_eq e

/-- Fast generic helper: matrix reindexing preserves `finrank (ker)`. -/
private lemma finrank_ker_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (A : Matrix ι ι ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.reindex e.symm e.symm A))) := by
  have hmul : ∀ (v : ι → ℂ) (x : κ),
      (Matrix.reindex e.symm e.symm A).mulVec (v ∘ e) x = A.mulVec v (e x) := by
    intro v x
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
        Equiv.symm_symm, Function.comp_apply]
    exact Equiv.sum_comp e (fun h => A (e x) h * v h)
  have hmul' : ∀ (w : κ → ℂ) (h : ι),
      A.mulVec (w ∘ e.symm) h = (Matrix.reindex e.symm e.symm A).mulVec w (e.symm h) := by
    intro w h
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
        Equiv.symm_symm, Equiv.apply_symm_apply, Function.comp_apply]
    exact (Equiv.sum_comp e (fun y => A h y * w (e.symm y))).symm.trans
      (Finset.sum_congr rfl (fun x _ => by simp))
  let eqv : LinearMap.ker (Matrix.toLin' A) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' (Matrix.reindex e.symm e.symm A)) :=
    { toFun := fun v =>
        ⟨v.1 ∘ e, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          funext x
          rw [hmul]
          exact congrFun (LinearMap.mem_ker.mp v.2) (e x)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨w.1 ∘ e.symm, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          funext h
          rw [hmul']
          exact congrFun (LinearMap.mem_ker.mp w.2) (e.symm h)⟩
      left_inv := fun v => by apply Subtype.ext; funext h; simp
      right_inv := fun w => by apply Subtype.ext; funext x; simp }
  exact LinearEquiv.finrank_eq eqv

/-- Helper: `1 + ζ^j = 0` for `j : Fin r` iff `2 * j.val = r`. -/
private lemma one_add_zetaThree_pow_eq_zero_iff (hp5 : 5 ≤ p) (j : Fin (orderThree p hp5)) :
    1 + (zetaThree p hp5) ^ j.val = 0 ↔ 2 * j.val = orderThree p hp5 := by
  have hprim : IsPrimitiveRoot (zetaThree p hp5) (orderThree p hp5) :=
    isPrimitiveRoot_zetaThree p hp5
  have hr_pos : 0 < orderThree p hp5 := orderThree_pos p hp5
  constructor
  · intro h
    have hneg : (zetaThree p hp5) ^ j.val = -1 := eq_neg_of_add_eq_zero_right h
    have hsq : (zetaThree p hp5) ^ (2 * j.val) = 1 := by
      rw [mul_comm, pow_mul, hneg]; norm_num
    have hdvd : orderThree p hp5 ∣ 2 * j.val := hprim.dvd_of_pow_eq_one (2 * j.val) hsq
    have hne0 : j.val ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hneg; norm_num at hneg
    have hlt : 2 * j.val < 2 * orderThree p hp5 := by have := j.isLt; omega
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have hqeq : q = 0 := by omega
      rw [hqeq, mul_zero] at hq
      omega
    have hq_lt : q < 2 := by nlinarith
    have hq1 : q = 1 := by omega
    rw [hq, hq1, mul_one]
  · intro h2j
    have hsq : ((zetaThree p hp5) ^ j.val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2j, hprim.pow_eq_one]
    have hne1 : (zetaThree p hp5) ^ j.val ≠ 1 := by
      intro h1
      have hdvd : orderThree p hp5 ∣ j.val := hprim.dvd_of_pow_eq_one j.val h1
      have hpos : 0 < j.val := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      have := j.isLt
      omega
    have hfact : ((zetaThree p hp5) ^ j.val - 1) * ((zetaThree p hp5) ^ j.val + 1) = 0 := by
      linear_combination hsq
    have hadd0 : (zetaThree p hp5) ^ j.val + 1 = 0 :=
      (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hne1)
    linear_combination hadd0

/-- **Theorem 2 — Exact Algebraic Kernel Dimension Theorem for `M_p(ξ; 1)` (Wave 252C Thm 1D):**
For EVERY prime `p ≥ 5` and EVERY `ξ : ZMod p`,
`Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (transferMat p ξ 1))) =`
`if 2 ∣ orderOf (3 : (ZMod p)ˣ) then (p - 1) / orderOf (3 : (ZMod p)ˣ) else 0`. -/
theorem finrank_ker_transferMat_one (hp5 : 5 ≤ p) (ξ : ZMod p) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (transferMat p ξ 1))) =
      if 2 ∣ orderThree p hp5 then (p - 1) / orderThree p hp5 else 0 := by
  have hpol_eq : polarGauge p ξ * transferMat p ξ 1 *
      ((polarGauge p ξ)ᴴ * (twistedDoubling p ξ)ᴴ) = normalFactor p 1 := by
    rw [← Matrix.mul_assoc, transferMat_polar_factorization p hp5 ξ 1, Matrix.mul_assoc,
        twistedDoubling_mul_conjTranspose p hp5 ξ, Matrix.mul_one]
  have hR1 : ((polarGauge p ξ)ᴴ * (twistedDoubling p ξ)ᴴ) *
      (twistedDoubling p ξ * polarGauge p ξ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (twistedDoubling p ξ)ᴴ,
        twistedDoubling_conjTranspose_mul p hp5 ξ, Matrix.one_mul, polarGauge_conjTranspose_mul]
  have hR2 : (twistedDoubling p ξ * polarGauge p ξ) *
      ((polarGauge p ξ)ᴴ * (twistedDoubling p ξ)ᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (polarGauge p ξ),
        polarGauge_mul_conjTranspose, Matrix.one_mul, twistedDoubling_mul_conjTranspose p hp5 ξ]
  have hstep1 :
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (transferMat p ξ 1))) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (normalFactor p 1))) :=
    finrank_ker_eq_of_mul_equiv (polarGauge_mul_conjTranspose p ξ)
      (polarGauge_conjTranspose_mul p ξ) hR1 hR2 hpol_eq
  have hstep2 :
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (normalFactor p 1))) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
        (Matrix.reindex (orbitEquiv p hp5).symm (orbitEquiv p hp5).symm (normalFactor p 1)))) :=
    finrank_ker_reindex (orbitEquiv p hp5) (normalFactor p 1)
  have hstep3 :
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
        (Matrix.reindex (orbitEquiv p hp5).symm (orbitEquiv p hp5).symm (normalFactor p 1)))) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal (normalFactorEig p hp5 1)))) :=
    finrank_ker_eq_of_mul_equiv (orbitDFT_mul_orbitDFTInv p hp5) (orbitDFTInv_mul_orbitDFT p hp5)
      (orbitDFTInv_mul_orbitDFT p hp5) (orbitDFT_mul_orbitDFTInv p hp5)
      (orbitDFT_conj_normalFactor p hp5 1)
  rw [hstep1, hstep2, hstep3, finrank_ker_diagonal]
  by_cases heven : 2 ∣ orderThree p hp5
  · simp only [heven, ↓reduceIte]
    rw [← card_orbitIndex p hp5]
    rcases heven with ⟨m, hm⟩
    have hm_lt : m < orderThree p hp5 := by
      have := orderThree_pos p hp5; omega
    let j0 : Fin (orderThree p hp5) := ⟨m, hm_lt⟩
    let eCount : { x : Option (OrbitIndex p hp5 × Fin (orderThree p hp5)) //
        normalFactorEig p hp5 1 x = 0 } ≃ OrbitIndex p hp5 :=
      { toFun := fun x =>
          match hx : x.1 with
          | none =>
            False.elim (by
              have h0 := x.2
              rw [hx] at h0
              simp [normalFactorEig] at h0)
          | some (q, _) => q
        invFun := fun q => ⟨some (q, j0), by
          simp only [normalFactorEig, one_mul]
          exact (one_add_zetaThree_pow_eq_zero_iff p hp5 j0).mpr hm.symm⟩
        left_inv := fun x => by
          rcases x with ⟨xval, hx⟩
          cases xval with
          | none => simp [normalFactorEig] at hx
          | some qj =>
            rcases qj with ⟨q, j⟩
            apply Subtype.ext
            simp only [Option.some.injEq, Prod.mk.injEq, true_and]
            simp only [normalFactorEig, one_mul] at hx
            have h2j := (one_add_zetaThree_pow_eq_zero_iff p hp5 j).mp hx
            exact Fin.ext (show m = j.val by omega)
        right_inv := fun q => rfl }
    exact Fintype.card_congr eCount
  · simp only [heven, ↓reduceIte]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => ?_⟩
    rcases x with ⟨xval, hx⟩
    cases xval with
    | none => simp [normalFactorEig] at hx
    | some qj =>
      rcases qj with ⟨q, j⟩
      simp only [normalFactorEig, one_mul] at hx
      have h2j := (one_add_zetaThree_pow_eq_zero_iff p hp5 j).mp hx
      exact heven ⟨j.val, h2j.symm⟩

/-- Exact kernel nontriviality equivalence at `u = 1`. -/
theorem ker_transferMat_one_ne_bot_iff (hp5 : 5 ≤ p) (ξ : ZMod p) :
    LinearMap.ker (Matrix.toLin' (transferMat p ξ 1)) ≠ ⊥ ↔ 2 ∣ orderThree p hp5 := by
  have hiff : LinearMap.ker (Matrix.toLin' (transferMat p ξ 1)) ≠ ⊥ ↔
      0 < Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (transferMat p ξ 1))) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    constructor
    · intro hne
      have : ∃ x ∈ LinearMap.ker (Matrix.toLin' (transferMat p ξ 1)), x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨hall x, fun h => h ▸ Submodule.zero_mem _⟩
      rcases this with ⟨x, hx, hne0⟩
      exact ⟨⟨x, hx⟩, fun h => hne0 (congrArg Subtype.val h)⟩
    · rintro ⟨⟨x, hx⟩, hne⟩ hbot
      apply hne
      apply Subtype.ext
      rw [hbot] at hx
      exact hx
  rw [hiff, finrank_ker_transferMat_one p hp5 ξ]
  have hd3_pos : 0 < (p - 1) / orderThree p hp5 := by
    rw [← card_orbitIndex p hp5]; exact Fintype.card_pos
  by_cases h : 2 ∣ orderThree p hp5
  · simp [h, hd3_pos]
  · simp [h]

/-- Exact invertibility / trivial kernel when `2 ∤ orderOf (3 : (ZMod p)ˣ)`. -/
theorem ker_transferMat_one_eq_bot_and_isUnit_det (hp5 : 5 ≤ p) (ξ : ZMod p)
    (hodd : ¬ (2 ∣ orderThree p hp5)) :
    LinearMap.ker (Matrix.toLin' (transferMat p ξ 1)) = ⊥ ∧
      IsUnit (transferMat p ξ 1).det := by
  refine ⟨by_contra fun hne => hodd ((ker_transferMat_one_ne_bot_iff p hp5 ξ).mp hne), ?_⟩
  exact isUnit_iff_ne_zero.mpr (fun h0 => hodd ((det_transferMat_one_eq_zero_iff p hp5 ξ).mp h0))

end TransferMatrix

/-! ## Part 3: Exact Girth-10 Solvable Affine Group `G_∞` Algebra & Adelic-Trinity Injectivity -/

section AffineGroupGInf

/-- The ambient metabelian affine group `ℚ ⋊ (ℤ × ℤ)` hosting `G_∞ = ⟨g₁, g₂⟩ ≤ ℤ[1/6] ⋊ (ℤ × ℤ)`.
An element `(α; a, b)` acts on `ℚ` via `x ↦ α + 2^a · 3^b · x`. -/
@[ext]
structure GInf where
  α : ℚ
  a : ℤ
  b : ℤ
  deriving DecidableEq

/-- Affine action of `GInf` on `ℚ`. -/
def GInf.act (g : GInf) (x : ℚ) : ℚ :=
  g.α + (2 : ℚ) ^ g.a * (3 : ℚ) ^ g.b * x

instance : One GInf := ⟨⟨0, 0, 0⟩⟩

instance : Mul GInf :=
  ⟨fun g₁ g₂ => ⟨g₁.α + (2 : ℚ) ^ g₁.a * (3 : ℚ) ^ g₁.b * g₂.α, g₁.a + g₂.a, g₁.b + g₂.b⟩⟩

instance : Inv GInf :=
  ⟨fun g => ⟨-((2 : ℚ) ^ (-g.a) * (3 : ℚ) ^ (-g.b) * g.α), -g.a, -g.b⟩⟩

@[simp] lemma GInf.one_α : (1 : GInf).α = 0 := rfl
@[simp] lemma GInf.one_a : (1 : GInf).a = 0 := rfl
@[simp] lemma GInf.one_b : (1 : GInf).b = 0 := rfl
@[simp] lemma GInf.mul_α (g₁ g₂ : GInf) :
    (g₁ * g₂).α = g₁.α + (2 : ℚ) ^ g₁.a * (3 : ℚ) ^ g₁.b * g₂.α := rfl
@[simp] lemma GInf.mul_a (g₁ g₂ : GInf) : (g₁ * g₂).a = g₁.a + g₂.a := rfl
@[simp] lemma GInf.mul_b (g₁ g₂ : GInf) : (g₁ * g₂).b = g₁.b + g₂.b := rfl
@[simp] lemma GInf.inv_α (g : GInf) :
    g⁻¹.α = -((2 : ℚ) ^ (-g.a) * (3 : ℚ) ^ (-g.b) * g.α) := rfl
@[simp] lemma GInf.inv_a (g : GInf) : g⁻¹.a = -g.a := rfl
@[simp] lemma GInf.inv_b (g : GInf) : g⁻¹.b = -g.b := rfl

private lemma two_zpow_add (x y : ℤ) : (2 : ℚ) ^ (x + y) = (2 : ℚ) ^ x * (2 : ℚ) ^ y :=
  zpow_add₀ (by norm_num) x y

private lemma three_zpow_add (x y : ℤ) : (3 : ℚ) ^ (x + y) = (3 : ℚ) ^ x * (3 : ℚ) ^ y :=
  zpow_add₀ (by norm_num) x y

instance : Group GInf where
  mul_assoc g₁ g₂ g₃ := by
    ext
    · simp only [GInf.mul_α, GInf.mul_a, GInf.mul_b, two_zpow_add, three_zpow_add]
      ring
    · exact add_assoc g₁.a g₂.a g₃.a
    · exact add_assoc g₁.b g₂.b g₃.b
  one_mul g := by
    ext
    · simp
    · exact zero_add g.a
    · exact zero_add g.b
  mul_one g := by
    ext
    · simp
    · exact add_zero g.a
    · exact add_zero g.b
  inv_mul_cancel g := by
    ext
    · simp
    · exact neg_add_cancel g.a
    · exact neg_add_cancel g.b

lemma GInf.act_one (x : ℚ) : (1 : GInf).act x = x := by
  simp [GInf.act]

lemma GInf.act_mul (g₁ g₂ : GInf) (x : ℚ) : (g₁ * g₂).act x = g₁.act (g₂.act x) := by
  simp only [GInf.act, GInf.mul_α, GInf.mul_a, GInf.mul_b, two_zpow_add, three_zpow_add]
  ring

/-- Fundamental coprimality of `2` and `3` in `ℚ`: `2^a = 3^b → a = 0 ∧ b = 0`. -/
lemma two_zpow_eq_three_zpow_iff (a b : ℤ) :
    (2 : ℚ) ^ a = (3 : ℚ) ^ b ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hnat : ∀ m n : ℕ, (2 : ℕ) ^ m = (3 : ℕ) ^ n → m = 0 ∧ n = 0 := by
      intro m n hmn
      by_cases hm : m = 0
      · subst hm
        have hn : n = 0 := by
          by_contra hn0
          have hge : 3 ≤ 3 ^ n := by
            have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
            calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) h1
          omega
        exact ⟨rfl, hn⟩
      · exfalso
        have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 hm
        rw [hmn] at heven
        have hodd : ¬ (2 ∣ 3 ^ n) := by
          intro hd
          have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hd
          omega
        exact hodd heven
    have hprod : ∀ m n : ℕ, (2 : ℕ) ^ m * (3 : ℕ) ^ n = 1 → m = 0 ∧ n = 0 := by
      intro m n h1
      have h2eq1 : 2 ^ m = 1 := Nat.eq_one_of_mul_eq_one_right h1
      have h3eq1 : 3 ^ n = 1 := Nat.eq_one_of_mul_eq_one_left h1
      have hm : m = 0 := by
        by_contra hm0
        have : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hm0)
        omega
      have hn : n = 0 := by
        by_contra hn0
        have : 3 ≤ 3 ^ n := by
          calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hn0)
        omega
      exact ⟨hm, hn⟩
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        have hq : ((2 ^ m : ℕ) : ℚ) = ((3 ^ n : ℕ) : ℚ) := by simpa using h
        have ⟨hm, hn⟩ := hnat m n (by exact_mod_cast hq)
        exact ⟨congrArg Int.ofNat hm, congrArg Int.ofNat hn⟩
      | negSucc n =>
        have hmul : (2 : ℚ) ^ m * (3 : ℚ) ^ (n + 1) = 1 := by
          have h3 : (3 : ℚ) ^ Int.negSucc n = ((3 : ℚ) ^ (n + 1))⁻¹ := zpow_negSucc 3 n
          rw [h3] at h
          have hne : (3 : ℚ) ^ (n + 1) ≠ 0 := by positivity
          calc (2 : ℚ) ^ m * (3 : ℚ) ^ (n + 1) = ((3 : ℚ) ^ (n + 1))⁻¹ * (3 : ℚ) ^ (n + 1) := by
                simpa using congrArg (· * (3 : ℚ) ^ (n + 1)) h
            _ = 1 := inv_mul_cancel₀ hne
        have ⟨_, hn⟩ := hprod m (n + 1) (by exact_mod_cast hmul)
        omega
    | negSucc m =>
      cases b with
      | ofNat n =>
        have hmul : (2 : ℚ) ^ (m + 1) * (3 : ℚ) ^ n = 1 := by
          have h2 : (2 : ℚ) ^ Int.negSucc m = ((2 : ℚ) ^ (m + 1))⁻¹ := zpow_negSucc 2 m
          rw [h2] at h
          have hne : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
          calc (2 : ℚ) ^ (m + 1) * (3 : ℚ) ^ n = (2 : ℚ) ^ (m + 1) * ((2 : ℚ) ^ (m + 1))⁻¹ := by
                simpa using congrArg ((2 : ℚ) ^ (m + 1) * ·) h.symm
            _ = 1 := mul_inv_cancel₀ hne
        have ⟨hm, _⟩ := hprod (m + 1) n (by exact_mod_cast hmul)
        omega
      | negSucc n =>
        have h2 : (2 : ℚ) ^ Int.negSucc m = ((2 : ℚ) ^ (m + 1))⁻¹ := zpow_negSucc 2 m
        have h3 : (3 : ℚ) ^ Int.negSucc n = ((3 : ℚ) ^ (n + 1))⁻¹ := zpow_negSucc 3 n
        rw [h2, h3] at h
        have hq : ((2 ^ (m + 1) : ℕ) : ℚ) = ((3 ^ (n + 1) : ℕ) : ℚ) := by
          simpa using congrArg Inv.inv h
        have ⟨hm, _⟩ := hnat (m + 1) (n + 1) (by exact_mod_cast hq)
        omega
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Faithfulness of the affine action of `GInf` on `ℚ`. -/
theorem GInf.act_faithful {g₁ g₂ : GInf} (h : ∀ x : ℚ, g₁.act x = g₂.act x) : g₁ = g₂ := by
  have h0 : g₁.α = g₂.α := by
    have := h 0; simpa [GInf.act] using this
  have h1 : (2 : ℚ) ^ g₁.a * (3 : ℚ) ^ g₁.b = (2 : ℚ) ^ g₂.a * (3 : ℚ) ^ g₂.b := by
    have := h 1; simp only [GInf.act, mul_one, h0] at this; linarith
  have hdiv : (2 : ℚ) ^ (g₁.a - g₂.a) = (3 : ℚ) ^ (g₂.b - g₁.b) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, two_zpow_add, three_zpow_add]
    have h2ne : (2 : ℚ) ^ g₂.a ≠ 0 := by positivity
    have h3ne : (3 : ℚ) ^ g₁.b ≠ 0 := by positivity
    rw [zpow_neg, zpow_neg]
    field_simp [h2ne, h3ne]
    linarith
  have ⟨ha, hb⟩ := (two_zpow_eq_three_zpow_iff _ _).mp hdiv
  exact GInf.ext h0 (by omega) (by omega)

/-- Group commutator `[x, y] = x * y * x⁻¹ * y⁻¹` in `GInf`. -/
def gcomm (x y : GInf) : GInf := x * y * x⁻¹ * y⁻¹

lemma gcomm_ab (x y : GInf) : (gcomm x y).a = 0 ∧ (gcomm x y).b = 0 :=
  ⟨by simp [gcomm], by simp [gcomm]⟩

/-- **Metabelianity (Solvability of Derived Length 2) of `G_∞`:**
Every double commutator `[[x, y], [z, w]] = 1` in `GInf`. -/
theorem GInf_metabelian (x y z w : GInf) : gcomm (gcomm x y) (gcomm z w) = 1 := by
  have hxy := gcomm_ab x y
  have hzw := gcomm_ab z w
  set u := gcomm x y
  set v := gcomm z w
  ext
  · simp only [gcomm, GInf.mul_α, GInf.mul_a, GInf.mul_b, GInf.inv_α, GInf.inv_a, GInf.inv_b,
      GInf.one_α, hxy.1, hxy.2, hzw.1, hzw.2]
    norm_num
  · exact (gcomm_ab u v).1
  · exact (gcomm_ab u v).2

/-- First Syracuse transfer generator `g₁ = (0; 1, 0)` (doubling `x ↦ 2x`). -/
def gen1 : GInf := ⟨0, 1, 0⟩

/-- Second Syracuse transfer generator `g₂ = (1; 1, -1)` (affine step `x ↦ (2/3)x + 1`). -/
def gen2 : GInf := ⟨1, 1, -1⟩

/-- Exact evaluation of a signed generator letter `(b, s) : Bool × Bool` in `GInf`:
`(false, true) ↦ g₁`, `(false, false) ↦ g₁⁻¹`, `(true, true) ↦ g₂`, `(true, false) ↦ g₂⁻¹`. -/
def evalLetter : Bool × Bool → GInf
  | (false, true) => gen1
  | (false, false) => gen1⁻¹
  | (true, true) => gen2
  | (true, false) => gen2⁻¹

/-- Evaluation of a word `w : List (Bool × Bool)` in `GInf`. -/
def evalWord (w : List (Bool × Bool)) : GInf :=
  (w.map evalLetter).prod

/-- Group homomorphism `FreeGroup Bool →* GInf` sending `false ↦ g₁`, `true ↦ g₂`. -/
def evalFreeGroup : FreeGroup Bool →* GInf :=
  FreeGroup.lift (fun b => if b then gen2 else gen1)

lemma evalFreeGroup_mk (w : List (Bool × Bool)) :
    evalFreeGroup (FreeGroup.mk w) = evalWord w := by
  unfold evalFreeGroup evalWord
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  rintro ⟨b, s⟩ _
  cases b <;> cases s <;> rfl

/-- Two signed letters are formal inverses iff they have the same generator and opposite signs. -/
def isInvPair (x y : Bool × Bool) : Bool :=
  (x.1 == y.1) && (x.2 == !y.2)

/-- Formal inverse of a signed letter. -/
def invLetter (x : Bool × Bool) : Bool × Bool := (x.1, !x.2)

lemma evalLetter_invLetter (x : Bool × Bool) : evalLetter (invLetter x) = (evalLetter x)⁻¹ := by
  rcases x with ⟨b, s⟩
  cases b <;> cases s <;> simp [invLetter, evalLetter]

/-- Freely reduced word predicate (no adjacent inverse pair). -/
def IsReducedWord (w : List (Bool × Bool)) : Prop :=
  List.IsChain (fun x y => isInvPair x y = false) w

/-- Cyclically reduced word predicate (freely reduced, and first/last letters are not inverses). -/
def IsCyclicallyReducedWord (w : List (Bool × Bool)) : Prop :=
  IsReducedWord w ∧
    ∀ a b mid, w = a :: (mid ++ [b]) → isInvPair b a = false

/-- The canonical length-10 Syracuse relator `[g₂⁻¹, g₁⁻¹] * [g₂, g₁⁻²]` arising from `3 = 2² - 1`. -/
def relator10Word : List (Bool × Bool) :=
  [(true, false), (false, false), (true, true), (false, true),
   (true, true), (false, false), (false, false), (true, false), (false, true), (false, true)]

/-- **Theorem 3A — Exact Length-10 Commutator Relator in `G_∞` (Wave 250C Thm 1B(2)):**
`[g₂⁻¹, g₁⁻¹] * [g₂, g₁⁻²] = 1` in `G_∞`, arising from `3 = 2² - 1`. -/
theorem relator10_commutator_eq_one :
    gcomm gen2⁻¹ gen1⁻¹ * gcomm gen2 (gen1⁻¹ * gen1⁻¹) = 1 := by
  ext
  · simp [gcomm, gen1, gen2]; norm_num
  · simp [gcomm, gen1, gen2]
  · simp [gcomm, gen1, gen2]

/-- `relator10Word` has length `10`, is cyclically reduced, is nontrivial in `FreeGroup Bool`,
and evaluates to `1` in `G_∞`. -/
theorem relator10_properties :
    relator10Word.length = 10 ∧
    IsCyclicallyReducedWord relator10Word ∧
    FreeGroup.mk relator10Word ≠ 1 ∧
    evalWord relator10Word = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · unfold IsReducedWord relator10Word
      repeat (apply List.isChain_cons_cons.mpr; constructor; · rfl)
      exact List.IsChain.singleton _
    · intro a b mid h
      cases mid with
      | nil => simp [relator10Word] at h
      | cons x xs =>
        simp only [relator10Word, List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, _, htail⟩
        have hlast := congrArg List.getLast? htail
        simp at hlast
        rw [← hlast]
        rfl
  · intro h1
    have hred : FreeGroup.reduce relator10Word = relator10Word := by decide
    have hw := congrArg FreeGroup.toWord h1
    rw [FreeGroup.toWord_mk, FreeGroup.toWord_one, hred] at hw
    exact List.cons_ne_nil _ _ hw
  · ext
    · simp [relator10Word, evalWord, evalLetter, gen1, gen2]; norm_num
    · simp [relator10Word, evalWord, evalLetter, gen1, gen2]
    · simp [relator10Word, evalWord, evalLetter, gen1, gen2]

/-! ### Pure-Algebraic Proof of Exact Cayley Girth `10` of `G_∞` (Zero Brute Force!) -/

private lemma evalWord_append (u v : List (Bool × Bool)) :
    evalWord (u ++ v) = evalWord u * evalWord v := by
  simp [evalWord, List.map_append, List.prod_append]

private lemma evalWord_rotate_eq_one {w : List (Bool × Bool)} (n : ℕ) (h : evalWord w = 1) :
    evalWord (w.rotate n) = 1 := by
  have hrot : ∀ u v : List (Bool × Bool), evalWord (u ++ v) = 1 → evalWord (v ++ u) = 1 := by
    intro u v huv
    rw [evalWord_append] at huv ⊢
    have hinv : evalWord v = (evalWord u)⁻¹ := eq_inv_of_mul_eq_one_right huv
    rw [hinv, inv_mul_cancel]
  rw [List.rotate_eq_drop_append_take_mod]
  apply hrot (w.take (n % w.length)) (w.drop (n % w.length))
  rwa [List.take_append_drop]

private lemma isReducedWord_append_left {u v : List (Bool × Bool)}
    (h : IsReducedWord (u ++ v)) : IsReducedWord u := by
  induction u with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.IsChain.singleton a
    | cons b t' =>
      rw [List.cons_append, List.cons_append] at h
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩

private lemma isReducedWord_append_right {u v : List (Bool × Bool)}
    (h : IsReducedWord (u ++ v)) : IsReducedWord v := by
  induction u with
  | nil => simpa using h
  | cons a t ih =>
    rw [List.cons_append] at h
    exact ih (List.IsChain.tail h)

private lemma isCyclicallyReduced_rotate_one {a : Bool × Bool} {t : List (Bool × Bool)}
    (h : IsCyclicallyReducedWord (a :: t)) : IsCyclicallyReducedWord (t ++ [a]) := by
  rcases h with ⟨hred, hcyc⟩
  cases t with
  | nil =>
    refine ⟨List.IsChain.singleton a, ?_⟩
    intro x y mid hm
    have hlen := congrArg List.length hm
    simp at hlen
  | cons b ts =>
    have ⟨hab, hts⟩ := List.isChain_cons_cons.mp hred
    have hinv_symm : ∀ x y, isInvPair x y = false → isInvPair y x = false := by
      rintro ⟨b1, s1⟩ ⟨b2, s2⟩ hxy
      cases b1 <;> cases s1 <;> cases b2 <;> cases s2 <;> simp_all [isInvPair]
    have hred_rot : IsReducedWord (b :: (ts ++ [a])) := by
      have hlast_ok : ∀ l : List (Bool × Bool),
          IsReducedWord (a :: l) →
          (∀ x y mid, a :: l = x :: (mid ++ [y]) → isInvPair y x = false) →
          IsReducedWord (l ++ [a]) := by
        intro l hl hc
        cases l with
        | nil => exact List.IsChain.singleton a
        | cons c ls =>
          have hls := List.IsChain.tail hl
          have hchain : ∀ m : List (Bool × Bool), ∀ d : Bool × Bool,
              IsReducedWord (d :: m) →
              (∀ y, (d :: m).getLast (List.cons_ne_nil _ _) = y → isInvPair y a = false) →
              IsReducedWord ((d :: m) ++ [a]) := by
            intro m
            induction m with
            | nil =>
              intro d _ hgl
              exact List.isChain_cons_cons.mpr ⟨hgl d rfl, List.IsChain.singleton a⟩
            | cons e ms ihm =>
              intro d hdm hgl
              have ⟨hde, hem⟩ := List.isChain_cons_cons.mp hdm
              exact List.isChain_cons_cons.mpr ⟨hde, ihm e hem (fun y hy => hgl y hy)⟩
          apply hchain ls c hls
          intro y hy
          have hsplit : (c :: ls) = (c :: ls).dropLast ++ [y] := by
            rw [← hy, List.dropLast_append_getLast (List.cons_ne_nil _ _)]
          exact hc a y (c :: ls).dropLast (by rw [← hsplit])
      exact hlast_ok (b :: ts) hred hcyc
    refine ⟨hred_rot, ?_⟩
    intro x y mid hm
    have hx : x = b := (List.cons.inj hm).1.symm
    have hlast_eq : (b :: (ts ++ [a])).getLast? = (x :: (mid ++ [y])).getLast? :=
      congrArg List.getLast? hm
    have h1 : (b :: (ts ++ [a])).getLast? = some a := by
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have h2 : (x :: (mid ++ [y])).getLast? = some y := by
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    rw [h1, h2] at hlast_eq
    have hy : y = a := (Option.some.inj hlast_eq).symm
    rw [hx, hy]
    exact hab

private lemma isCyclicallyReduced_rotate {w : List (Bool × Bool)} (n : ℕ)
    (h : IsCyclicallyReducedWord w) : IsCyclicallyReducedWord (w.rotate n) := by
  induction n generalizing w with
  | zero => simpa using h
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, ← List.rotate_rotate]
    apply ih
    cases w with
    | nil => simpa using h
    | cons a t =>
      simpa [List.rotate_cons_succ] using isCyclicallyReduced_rotate_one h

/-- Reduction of any non-empty freely reduced relator to a non-empty cyclically reduced relator
of no greater length. -/
private lemma exists_cyclically_reduced_relator :
    ∀ n : ℕ, ∀ w : List (Bool × Bool), w.length ≤ n → w ≠ [] → IsReducedWord w →
      evalWord w = 1 →
      ∃ w' : List (Bool × Bool), w' ≠ [] ∧ IsCyclicallyReducedWord w' ∧
        w'.length ≤ w.length ∧ evalWord w' = 1 := by
  intro n
  induction n with
  | zero =>
    intro w hlen hne
    exfalso; exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
  | succ n ih =>
    intro w hlen hne hred heval
    by_cases hcyc : ∀ a b mid, w = a :: (mid ++ [b]) → isInvPair b a = false
    · exact ⟨w, hne, ⟨hred, hcyc⟩, le_rfl, heval⟩
    · push Not at hcyc
      rcases hcyc with ⟨a, b, mid, hweq, hinv⟩
      have hb : b = invLetter a := by
        rcases a with ⟨ba, sa⟩; rcases b with ⟨bb, sb⟩
        cases ba <;> cases sa <;> cases bb <;> cases sb <;> simp_all [isInvPair, invLetter]
      subst hb
      have hmid_ne : mid ≠ [] := by
        intro h0
        subst h0
        rw [hweq] at hred
        simp only [List.nil_append] at hred
        have hab := (List.isChain_cons_cons.mp hred).1
        rcases a with ⟨ba, sa⟩
        cases ba <;> cases sa <;> simp [isInvPair, invLetter] at hab
      have hmid_red : IsReducedWord mid := by
        rw [hweq] at hred
        exact isReducedWord_append_left (List.IsChain.tail hred)
      have hmid_len : mid.length + 2 = w.length := by
        rw [hweq]; simp
      have hmid_eval : evalWord mid = 1 := by
        rw [hweq] at heval
        have h1 : evalLetter a * evalWord mid * (evalLetter a)⁻¹ = 1 := by
          simpa [evalWord, List.map_append, List.prod_append, evalLetter_invLetter, mul_assoc]
            using heval
        have h2 := congrArg (fun g => (evalLetter a)⁻¹ * g * evalLetter a) h1
        simpa [mul_assoc] using h2
      rcases ih mid (by omega) hmid_ne hmid_red hmid_eval with ⟨w', hw'ne, hw'cyc, hw'len, hw'ev⟩
      exact ⟨w', hw'ne, hw'cyc, by omega, hw'ev⟩

/-- Helper: pure `g₁`-word (all letters have `.1 = false`) evaluates to `(0; k, 0)`. -/
private lemma evalWord_g1_only (u : List (Bool × Bool))
    (hu : ∀ x ∈ u, x.1 = false) :
    (evalWord u).α = 0 ∧ (evalWord u).b = 0 := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx : x.1 = false := hu x (by simp)
    have hxs := ih (fun y hy => hu y (by simp [hy]))
    have hstep : evalWord (x :: xs) = evalLetter x * evalWord xs := rfl
    rw [hstep]
    rcases x with ⟨b, s⟩
    simp only at hx; subst hx
    cases s <;> simp [evalLetter, gen1, hxs.1, hxs.2]

/-- Helper: a reduced pure-`g₁` word is constant, so its `a`-coordinate equals `±u.length`. -/
private lemma reduced_g1_only_a_abs (u : List (Bool × Bool))
    (hu : ∀ x ∈ u, x.1 = false) (hred : IsReducedWord u) :
    ((evalWord u).a = (u.length : ℤ) ∨ (evalWord u).a = -(u.length : ℤ)) := by
  cases u with
  | nil => left; rfl
  | cons x xs =>
    have hx : x.1 = false := hu x (by simp)
    rcases x with ⟨b, s⟩
    simp only at hx; subst hx
    have hall : ∀ y ∈ xs, y = (false, s) := by
      have hgen : ∀ (l : List (Bool × Bool)) (c : Bool × Bool),
          c.1 = false → (∀ y ∈ l, y.1 = false) → IsReducedWord (c :: l) →
          ∀ y ∈ l, y = c := by
        intro l
        induction l with
        | nil => intro _ _ _ _ y hy; simp at hy
        | cons d ds ih =>
          intro c hc hl hrc y hy
          have hd1 : d.1 = false := hl d (by simp)
          have hcd : isInvPair c d = false := (List.isChain_cons_cons.mp hrc).1
          have hceq : d = c := by
            rcases c with ⟨bc, sc⟩; rcases d with ⟨bd, sd⟩
            simp only at hc hd1; subst hc; subst hd1
            cases sc <;> cases sd <;> simp_all [isInvPair]
          subst hceq
          rcases List.mem_cons.mp hy with rfl | hmem
          · rfl
          · exact ih d hc (fun z hz => hl z (by simp [hz])) (List.IsChain.tail hrc) y hmem
      exact hgen xs (false, s) rfl (fun y hy => hu y (by simp [hy])) hred
    have hrep : ∀ l : List (Bool × Bool), (∀ y ∈ l, y = (false, s)) →
        (evalWord l).a = if s then (l.length : ℤ) else -(l.length : ℤ) := by
      intro l hl
      induction l with
      | nil => cases s <;> rfl
      | cons y ys ihl =>
        have hy : y = (false, s) := hl y (by simp)
        subst hy
        have hys := ihl (fun z hz => hl z (by simp [hz]))
        have hstep : (evalWord ((false, s) :: ys)).a = (evalLetter (false, s)).a + (evalWord ys).a := rfl
        rw [hstep, hys]
        cases s
        · simp [evalLetter, gen1]
        · simp [evalLetter, gen1]; omega
    have hfull := hrep ((false, s) :: xs) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hmem
      · rfl
      · exact hall y hmem)
    cases s
    · right; simpa using hfull
    · left; simpa using hfull

/-- Helper: `gen2 ^ m` has strictly positive `α`-coordinate for every `m ≥ 1`. -/
private lemma gen2_pow_alpha_pos :
    ∀ m : ℕ, 1 ≤ m → 0 < (gen2 ^ m).α ∧ (gen2 ^ m).a = (m : ℤ) ∧ (gen2 ^ m).b = -(m : ℤ) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨by norm_num [gen2], by norm_num [gen2], by norm_num [gen2]⟩
    | succ m =>
      have ⟨hα, ha, hb⟩ := ih (by omega)
      rw [pow_succ']
      refine ⟨?_, ?_, ?_⟩
      · change 1 + (2 : ℚ) ^ (1 : ℤ) * (3 : ℚ) ^ (-1 : ℤ) * (gen2 ^ (m + 1)).α > 0
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (1 : ℤ) * (3 : ℚ) ^ (-1 : ℤ) := by norm_num
        nlinarith
      · change 1 + (gen2 ^ (m + 1)).a = ((m + 2 : ℕ) : ℤ)
        rw [ha]; push_cast; omega
      · change -1 + (gen2 ^ (m + 1)).b = -((m + 2 : ℕ) : ℤ)
        rw [hb]; push_cast; omega

/-- Helper: a list of `(true, ±)` letters with `IsReducedWord` is all `(true, s)`. -/
private lemma reduced_g2_only_const (u : List (Bool × Bool)) (s : Bool)
    (hu : ∀ x ∈ u, x.1 = true) (hred : IsReducedWord ((true, s) :: u)) :
    ∀ x ∈ u, x = (true, s) := by
  induction u with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    have hy1 : y.1 = true := hu y (by simp)
    have hpair : isInvPair (true, s) y = false := (List.isChain_cons_cons.mp hred).1
    have hyeq : y = (true, s) := by
      rcases y with ⟨by1, sy⟩; simp only at hy1; subst hy1
      cases s <;> cases sy <;> simp_all [isInvPair]
    subst hyeq
    rcases List.mem_cons.mp hx with rfl | hmem
    · rfl
    · exact ih (fun z hz => hu z (by simp [hz])) (List.IsChain.tail hred) x hmem

/-- Count of occurrences of a letter in a word. -/
private def countL (w : List (Bool × Bool)) (c : Bool × Bool) : ℕ :=
  w.count c

private lemma word_counts_ab (w : List (Bool × Bool)) :
    (evalWord w).a = (countL w (false, true) : ℤ) - (countL w (false, false) : ℤ) +
      ((countL w (true, true) : ℤ) - (countL w (true, false) : ℤ)) ∧
    (evalWord w).b = (countL w (true, false) : ℤ) - (countL w (true, true) : ℤ) ∧
    w.length = countL w (false, true) + countL w (false, false) +
      countL w (true, true) + countL w (true, false) := by
  induction w with
  | nil => simp [evalWord, countL]
  | cons x xs ih =>
    rcases ih with ⟨iha, ihb, ihlen⟩
    have hstep_a : (evalWord (x :: xs)).a = (evalLetter x).a + (evalWord xs).a := rfl
    have hstep_b : (evalWord (x :: xs)).b = (evalLetter x).b + (evalWord xs).b := rfl
    rcases x with ⟨b, s⟩
    cases b <;> cases s <;>
    · simp only [countL, List.count_cons_self, List.count_cons_of_ne, ne_eq, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, not_false_eq_true,
        List.length_cons] at *
      rw [hstep_a, hstep_b, iha, ihb, ihlen]
      simp [evalLetter, gen1, gen2]
      omega

/-- Helper: any word containing `c` can be rotated so `c` is at the head. -/
private lemma exists_rotate_head {w : List (Bool × Bool)} {c : Bool × Bool} (hc : c ∈ w) :
    ∃ n : ℕ, ∃ rest : List (Bool × Bool), w.rotate n = c :: rest := by
  rcases List.append_of_mem hc with ⟨l₁, l₂, rfl⟩
  refine ⟨l₁.length, l₂ ++ l₁, ?_⟩
  rw [List.rotate_append_length_eq]
  rfl

/-- Helper: splitting a word at the first `g₂`-letter. -/
private lemma split_first_true (w : List (Bool × Bool)) (h : ∃ x ∈ w, x.1 = true) :
    ∃ u c v, w = u ++ c :: v ∧ (∀ x ∈ u, x.1 = false) ∧ c.1 = true := by
  induction w with
  | nil => rcases h with ⟨_, hm, _⟩; simp at hm
  | cons y ys ih =>
    by_cases hy : y.1 = true
    · exact ⟨[], y, ys, rfl, fun _ hm => by simp at hm, hy⟩
    · have hyf : y.1 = false := by cases h1 : y.1 <;> simp_all
      have hys : ∃ x ∈ ys, x.1 = true := by
        rcases h with ⟨x, hx, hxt⟩
        rcases List.mem_cons.mp hx with rfl | hm
        · exact absurd hxt hy
        · exact ⟨x, hm, hxt⟩
      rcases ih hys with ⟨u, c, v, heq, hu, hc⟩
      refine ⟨y :: u, c, v, by rw [heq]; rfl, fun z hz => ?_, hc⟩
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hyf
      · exact hu z hm

/-- Helper: count of `c` is invariant under `List.rotate`. -/
private lemma countL_rotate (w : List (Bool × Bool)) (n : ℕ) (c : Bool × Bool) :
    countL (w.rotate n) c = countL w c := by
  unfold countL
  rw [List.rotate_eq_drop_append_take_mod, List.count_append, add_comm,
      ← List.count_append, List.take_append_drop]

/-- Helper: evaluation of a single `g₂^{±1}` followed by a pure `g₁`-word. -/
private lemma g2_block_eval (s : Bool) (u : List (Bool × Bool)) (hu : ∀ x ∈ u, x.1 = false) :
    evalWord ((true, s) :: u) =
      if s then ⟨1, 1 + (evalWord u).a, -1⟩ else ⟨-(3 : ℚ) / 2, -1 + (evalWord u).a, 1⟩ := by
  have ⟨hα, hb⟩ := evalWord_g1_only u hu
  have hstep : evalWord ((true, s) :: u) = evalLetter (true, s) * evalWord u := rfl
  rw [hstep]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext
    · simp only [evalLetter, gen2, GInf.mul_α, GInf.inv_α, GInf.inv_a, GInf.inv_b, hα]
      norm_num
    · rfl
    · simp only [evalLetter, gen2, GInf.mul_b, GInf.inv_b, hb]; ring
  · simp only [↓reduceIte]
    ext
    · simp only [evalLetter, gen2, GInf.mul_α, hα]; norm_num
    · rfl
    · simp only [evalLetter, gen2, GInf.mul_b, hb]; ring

/-- **Pure-Algebraic No-Relator Lemma (Case `m = 1`, ANY length!):**
No cyclically reduced word with exactly one `g₂` and one `g₂⁻¹` can evaluate to `1` in `G_∞`. -/
lemma no_relator_of_single_g2 {w : List (Bool × Bool)}
    (hcyc : IsCyclicallyReducedWord w) (heval : evalWord w = 1)
    (hm1 : countL w (true, true) = 1) (hm2 : countL w (true, false) = 1) : False := by
  have hmem : (true, true) ∈ w := List.count_pos_iff.mp (by rw [← countL]; omega)
  rcases exists_rotate_head hmem with ⟨n, rest, hrot⟩
  have hcyc' : IsCyclicallyReducedWord ((true, true) :: rest) := by
    rw [← hrot]; exact isCyclicallyReduced_rotate n hcyc
  have hev' : evalWord ((true, true) :: rest) = 1 := by
    rw [← hrot]; exact evalWord_rotate_eq_one n heval
  have hc1 : countL ((true, true) :: rest) (true, true) = 1 := by
    rw [← hrot, countL_rotate]; exact hm1
  have hc2 : countL ((true, true) :: rest) (true, false) = 1 := by
    rw [← hrot, countL_rotate]; exact hm2
  have hrest_c1 : countL rest (true, true) = 0 := by
    unfold countL at hc1 ⊢; simp [List.count_cons_self] at hc1; omega
  have hrest_c2 : countL rest (true, false) = 1 := by
    unfold countL at hc2 ⊢; simp [List.count_cons_of_ne] at hc2; exact hc2
  have hmem2 : (true, false) ∈ rest := List.count_pos_iff.mp (by rw [← countL]; omega)
  rcases split_first_true rest ⟨(true, false), hmem2, rfl⟩ with ⟨u, c, v, hrest_eq, hu, hc⟩
  have hceq : c = (true, false) := by
    rcases c with ⟨bc, sc⟩; simp only at hc; subst hc
    cases sc
    · rfl
    · exfalso
      have hmem1 : (true, true) ∈ rest := by rw [hrest_eq]; simp
      have hpos : 0 < countL rest (true, true) := List.count_pos_iff.mpr hmem1
      omega
  subst hceq
  have hv : ∀ x ∈ v, x.1 = false := by
    intro x hx
    by_contra hne
    have hxt : x.1 = true := by cases h : x.1 <;> simp_all
    rcases x with ⟨bx, sx⟩; simp only at hxt; subst hxt
    cases sx
    · have h2 : 2 ≤ countL rest (true, false) := by
        rw [hrest_eq]; unfold countL
        rw [List.count_append, List.count_cons_self]
        have hvpos : 0 < v.count (true, false) := List.count_pos_iff.mpr hx
        omega
      omega
    · have h1 : 1 ≤ countL rest (true, true) := by
        have hm : (true, true) ∈ rest := by rw [hrest_eq]; simp [hx]
        exact List.count_pos_iff.mpr hm
      omega
  have hu_ne : u ≠ [] := by
    intro hu0
    subst hu0
    rw [hrest_eq] at hcyc'
    have hpair := (List.isChain_cons_cons.mp hcyc'.1).1
    simp [isInvPair] at hpair
  have hu_red : IsReducedWord u := by
    rw [hrest_eq] at hcyc'
    exact isReducedWord_append_left (List.IsChain.tail hcyc'.1)
  have hu_a_ne : (evalWord u).a ≠ 0 := by
    rcases reduced_g1_only_a_abs u hu hu_red with ha | ha <;>
    · have hpos : 0 < u.length := List.length_pos_iff.mpr hu_ne
      omega
  have hsplit : (true, true) :: rest = ((true, true) :: u) ++ ((true, false) :: v) := by
    rw [hrest_eq]; rfl
  rw [hsplit, evalWord_append, g2_block_eval true u hu, g2_block_eval false v hv] at hev'
  simp only [↓reduceIte, Bool.false_eq_true] at hev'
  have hα0 := congrArg GInf.α hev'
  simp only [GInf.mul_α, GInf.one_α] at hα0
  have hpow1 : (2 : ℚ) ^ (evalWord u).a = 1 := by
    rw [two_zpow_add] at hα0
    norm_num at hα0
    linarith
  have ha0 : (evalWord u).a = 0 := by
    have := (two_zpow_eq_three_zpow_iff (evalWord u).a 0).mp (by simpa using hpow1)
    exact this.1
  exact hu_a_ne ha0

/-- **Pure-Algebraic No-Relator Lemma (Case `n = 1`, ANY length!):**
No cyclically reduced word with exactly one `g₁` and one `g₁⁻¹` (and at least one `g₂`)
can evaluate to `1` in `G_∞`. -/
lemma no_relator_of_single_g1 {w : List (Bool × Bool)}
    (hcyc : IsCyclicallyReducedWord w) (heval : evalWord w = 1)
    (hn1 : countL w (false, true) = 1) (hn2 : countL w (false, false) = 1)
    (_hm_pos : 0 < countL w (true, true)) : False := by
  have hmem : (false, true) ∈ w := List.count_pos_iff.mp (by rw [← countL]; omega)
  rcases exists_rotate_head hmem with ⟨n, rest, hrot⟩
  have hcyc' : IsCyclicallyReducedWord ((false, true) :: rest) := by
    rw [← hrot]; exact isCyclicallyReduced_rotate n hcyc
  have hev' : evalWord ((false, true) :: rest) = 1 := by
    rw [← hrot]; exact evalWord_rotate_eq_one n heval
  have hc1 : countL ((false, true) :: rest) (false, true) = 1 := by
    rw [← hrot, countL_rotate]; exact hn1
  have hc2 : countL ((false, true) :: rest) (false, false) = 1 := by
    rw [← hrot, countL_rotate]; exact hn2
  have hrest_n1 : countL rest (false, true) = 0 := by
    unfold countL at hc1 ⊢; simp [List.count_cons_self] at hc1; omega
  have hrest_n2 : countL rest (false, false) = 1 := by
    unfold countL at hc2 ⊢; simp [List.count_cons_of_ne] at hc2; exact hc2
  have hmem2 : (false, false) ∈ rest := List.count_pos_iff.mp (by rw [← countL]; omega)
  rcases List.append_of_mem hmem2 with ⟨u, v, hrest_eq⟩
  have hu_true : ∀ x ∈ u, x.1 = true := by
    intro x hx
    by_contra hne
    have hxf : x.1 = false := by cases h : x.1 <;> simp_all
    rcases x with ⟨bx, sx⟩; simp only at hxf; subst hxf
    cases sx
    · have h2 : 2 ≤ countL rest (false, false) := by
        rw [hrest_eq]; unfold countL
        rw [List.count_append, List.count_cons_self]
        have hpos : 0 < u.count (false, false) := List.count_pos_iff.mpr hx
        omega
      omega
    · have h1 : 1 ≤ countL rest (false, true) :=
        List.count_pos_iff.mpr (by rw [hrest_eq]; simp [hx])
      omega
  have hv_true : ∀ x ∈ v, x.1 = true := by
    intro x hx
    by_contra hne
    have hxf : x.1 = false := by cases h : x.1 <;> simp_all
    rcases x with ⟨bx, sx⟩; simp only at hxf; subst hxf
    cases sx
    · have h2 : 2 ≤ countL rest (false, false) := by
        rw [hrest_eq]; unfold countL
        rw [List.count_append, List.count_cons_self]
        have hpos : 0 < v.count (false, false) := List.count_pos_iff.mpr hx
        omega
      omega
    · have h1 : 1 ≤ countL rest (false, true) :=
        List.count_pos_iff.mpr (by rw [hrest_eq]; simp [hx])
      omega
  have hu_ne : u ≠ [] := by
    intro hu0; subst hu0; rw [hrest_eq] at hcyc'
    have hpair := (List.isChain_cons_cons.mp hcyc'.1).1
    simp [isInvPair] at hpair
  have hv_ne : v ≠ [] := by
    intro hv0; subst hv0; rw [hrest_eq] at hcyc'
    have hinv := hcyc'.2 (false, true) (false, false) u (by simp)
    simp [isInvPair] at hinv
  have hu_red : IsReducedWord u := by
    rw [hrest_eq] at hcyc'; exact isReducedWord_append_left (List.IsChain.tail hcyc'.1)
  have hv_red : IsReducedWord v := by
    rw [hrest_eq] at hcyc'
    exact List.IsChain.tail (isReducedWord_append_right (List.IsChain.tail hcyc'.1))
  cases hu_cases : u with
  | nil => exact hu_ne hu_cases
  | cons u0 us =>
    cases hv_cases : v with
    | nil => exact hv_ne hv_cases
    | cons v0 vs =>
      have hu0t : u0.1 = true := hu_true u0 (by rw [hu_cases]; simp)
      have hv0t : v0.1 = true := hv_true v0 (by rw [hv_cases]; simp)
      rcases u0 with ⟨bu0, su⟩; rcases v0 with ⟨bv0, sv⟩
      simp only at hu0t hv0t; subst hu0t; subst hv0t
      have hall_u : ∀ x ∈ u, x = (true, su) := by
        rw [hu_cases] at hu_true hu_red ⊢
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · rfl
        · exact reduced_g2_only_const us su (fun z hz => hu_true z (by simp [hz])) hu_red x hm
      have hall_v : ∀ x ∈ v, x = (true, sv) := by
        rw [hv_cases] at hv_true hv_red ⊢
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · rfl
        · exact reduced_g2_only_const vs sv (fun z hz => hv_true z (by simp [hz])) hv_red x hm
      have heval_rep : ∀ (l : List (Bool × Bool)) (s : Bool), (∀ x ∈ l, x = (true, s)) →
          evalWord l = if s then gen2 ^ l.length else (gen2 ^ l.length)⁻¹ := by
        intro l s hl
        induction l with
        | nil => cases s <;> simp [evalWord]
        | cons x xs ih =>
          have hx : x = (true, s) := hl x (by simp)
          subst hx
          have hstep : evalWord ((true, s) :: xs) = evalLetter (true, s) * evalWord xs := rfl
          rw [hstep, ih (fun z hz => hl z (by simp [hz]))]
          cases s
          · simp [evalLetter, pow_succ]
          · simp [evalLetter, pow_succ']
      have hsplit : (false, true) :: rest =
          ((false, true) :: u) ++ ((false, false) :: v) := by
        rw [hrest_eq]; rfl
      rw [hsplit, evalWord_append] at hev'
      have hevu : evalWord ((false, true) :: u) = gen1 * evalWord u := rfl
      have hevv : evalWord ((false, false) :: v) = gen1⁻¹ * evalWord v := rfl
      rw [hevu, hevv, heval_rep u su hall_u, heval_rep v sv hall_v] at hev'
      have hmu_pos : 1 ≤ u.length := by rw [hu_cases]; simp
      have hmv_pos : 1 ≤ v.length := by rw [hv_cases]; simp
      have ⟨hαu, hau, hbu⟩ := gen2_pow_alpha_pos u.length hmu_pos
      have ⟨hαv, hav, hbv⟩ := gen2_pow_alpha_pos v.length hmv_pos
      cases su <;> cases sv
      · simp only [Bool.false_eq_true, ↓reduceIte] at hev'
        have hb0 := congrArg GInf.b hev'
        simp only [GInf.mul_b, GInf.inv_b, GInf.one_b, gen1, hbu, hbv] at hb0
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at hev'
        have hb0 := congrArg GInf.b hev'
        simp only [GInf.mul_b, GInf.inv_b, GInf.one_b, gen1, hbu, hbv] at hb0
        have hmeq : v.length = u.length := by omega
        rw [hmeq] at hev'
        have hconj : gen1 * (gen2 ^ u.length)⁻¹ * gen1⁻¹ =
            ⟨2 * (gen2 ^ u.length)⁻¹.α, (gen2 ^ u.length)⁻¹.a, (gen2 ^ u.length)⁻¹.b⟩ := by
          ext
          · simp [gen1]
          · simp [gen1]
          · simp [gen1]
        have hinv_α : (gen2 ^ u.length)⁻¹.α =
            -((2 : ℚ) ^ (-(u.length : ℤ)) * (3 : ℚ) ^ (u.length : ℤ) * (gen2 ^ u.length).α) := by
          simp [hau, hbu]
        have hαeq : (gen1 * (gen2 ^ u.length)⁻¹ * gen1⁻¹ * gen2 ^ u.length).α =
            (2 : ℚ) ^ (-(u.length : ℤ)) * (3 : ℚ) ^ (u.length : ℤ) * (gen2 ^ u.length).α * (-1) := by
          rw [hconj]
          simp only [GInf.mul_α, GInf.inv_a, GInf.inv_b, hinv_α, hau, hbu, neg_neg]
          ring
        have h0 := congrArg GInf.α hev'
        rw [← mul_assoc] at h0
        rw [hαeq, GInf.one_α] at h0
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(u.length : ℤ)) * (3 : ℚ) ^ (u.length : ℤ) * (gen2 ^ u.length).α := by
          positivity
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte] at hev'
        have hb0 := congrArg GInf.b hev'
        simp only [GInf.mul_b, GInf.inv_b, GInf.one_b, gen1, hbu, hbv] at hb0
        have hmeq : v.length = u.length := by omega
        rw [hmeq] at hev'
        have hconj : gen1 * gen2 ^ u.length * gen1⁻¹ =
            ⟨2 * (gen2 ^ u.length).α, (gen2 ^ u.length).a, (gen2 ^ u.length).b⟩ := by
          ext
          · simp [gen1]
          · simp [gen1]
          · simp [gen1]
        have hinv_α : (gen2 ^ u.length)⁻¹.α =
            -((2 : ℚ) ^ (-(u.length : ℤ)) * (3 : ℚ) ^ (u.length : ℤ) * (gen2 ^ u.length).α) := by
          simp [hau, hbu]
        have hαeq : (gen1 * gen2 ^ u.length * gen1⁻¹ * (gen2 ^ u.length)⁻¹).α = (gen2 ^ u.length).α := by
          rw [hconj]
          simp only [GInf.mul_α, hinv_α, hau, hbu]
          have h2c : (2 : ℚ) ^ (u.length : ℤ) * (2 : ℚ) ^ (-(u.length : ℤ)) = 1 := by
            rw [← two_zpow_add, add_neg_cancel, zpow_zero]
          have h3c : (3 : ℚ) ^ (-(u.length : ℤ)) * (3 : ℚ) ^ (u.length : ℤ) = 1 := by
            rw [← three_zpow_add, neg_add_cancel, zpow_zero]
          calc
            2 * (gen2 ^ u.length).α + (2 : ℚ) ^ (u.length : ℤ) * (3 : ℚ) ^ (-(u.length : ℤ)) *
                -((2 : ℚ) ^ (-(u.length : ℤ)) * (3 : ℚ) ^ (u.length : ℤ) * (gen2 ^ u.length).α)
              = 2 * (gen2 ^ u.length).α -
                  ((2 : ℚ) ^ (u.length : ℤ) * (2 : ℚ) ^ (-(u.length : ℤ))) *
                  ((3 : ℚ) ^ (-(u.length : ℤ)) * (3 : ℚ) ^ (u.length : ℤ)) * (gen2 ^ u.length).α := by ring
            _ = 2 * (gen2 ^ u.length).α - 1 * 1 * (gen2 ^ u.length).α := by rw [h2c, h3c]
            _ = (gen2 ^ u.length).α := by ring
        have h0 := congrArg GInf.α hev'
        rw [← mul_assoc] at h0
        rw [hαeq, GInf.one_α] at h0
        linarith
      · simp only [↓reduceIte] at hev'
        have hb0 := congrArg GInf.b hev'
        simp only [GInf.mul_b, GInf.inv_b, GInf.one_b, gen1, hbu, hbv] at hb0
        omega

/-- Helper for `(m, n) = (2, 2)`: the `(+, +, -, -)` block equation `3*(1 - 2^{-l}) + 2^{1+c}*(1 - 2^k) = 0`
cannot hold when `|c| + |k| + |d| + |l| ≤ 4`, `c + k + d + l = 0`, `k ≠ 0`, `l ≠ 0`. -/
private lemma no_ppm_m2_n2 {c k d l : ℤ}
    (hsum : c + k + d + l = 0) (hlen : |c| + |k| + |d| + |l| ≤ 4)
    (hk : k ≠ 0) (hl : l ≠ 0)
    (heq : 3 * (1 - (2 : ℚ) ^ (-l)) + (2 : ℚ) ^ (1 + c) * (1 - (2 : ℚ) ^ k) = 0) : False := by
  have h2pow_gt : ∀ x : ℤ, 0 < x → (1 : ℚ) < (2 : ℚ) ^ x := by
    intro x hx
    cases x with
    | ofNat m =>
      have hm : 1 ≤ m := by
        have h0 : 0 < m := Int.ofNat_lt.mp hx
        omega
      have hnat : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide) hm
      have hq : (2 : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast hnat
      have hzq : (2 : ℚ) ^ (Int.ofNat m) = (2 : ℚ) ^ m := zpow_natCast 2 m
      linarith
    | negSucc m => exact absurd hx (by omega)
  have h2pow_lt : ∀ x : ℤ, x < 0 → (2 : ℚ) ^ x < 1 := by
    intro x hx
    have hgt : (1 : ℚ) < (2 : ℚ) ^ (-x) := h2pow_gt (-x) (by omega)
    have hmul : (2 : ℚ) ^ x * (2 : ℚ) ^ (-x) = 1 := by
      rw [← two_zpow_add, add_neg_cancel, zpow_zero]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ x := by positivity
    nlinarith
  have hsame : (0 < k ∧ 0 < l) ∨ (k < 0 ∧ l < 0) := by
    rcases lt_or_gt_of_ne hk with hk_neg | hk_pos <;>
    rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
    · right; exact ⟨hk_neg, hl_neg⟩
    · exfalso
      have h1 : (2 : ℚ) ^ (-l) < 1 := h2pow_lt (-l) (by omega)
      have h2 : (2 : ℚ) ^ k < 1 := h2pow_lt k hk_neg
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (1 + c) := by positivity
      nlinarith
    · exfalso
      have h1 : (1 : ℚ) < (2 : ℚ) ^ (-l) := h2pow_gt (-l) (by omega)
      have h2 : (1 : ℚ) < (2 : ℚ) ^ k := h2pow_gt k hk_pos
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (1 + c) := by positivity
      nlinarith
    · left; exact ⟨hk_pos, hl_pos⟩
  rcases hsame with ⟨hk_pos, hl_pos⟩ | ⟨hk_neg, hl_neg⟩
  · have hkl : k = 1 ∧ l = 1 := by
      have habs : |c| + |d| ≥ k + l := by
        have h1 : c + d = -(k + l) := by omega
        have h2 : |c + d| ≤ |c| + |d| := abs_add_le c d
        rw [h1, abs_neg, abs_of_pos (by omega)] at h2
        exact h2
      rw [abs_of_pos hk_pos, abs_of_pos hl_pos] at hlen
      omega
    rcases hkl with ⟨rfl, rfl⟩
    have h3 : (2 : ℚ) ^ (2 + c) = (3 : ℚ) ^ (1 : ℤ) := by
      rw [show (2 + c : ℤ) = 1 + (1 + c) by omega, two_zpow_add]
      norm_num at heq ⊢
      linarith
    have ⟨_, h10⟩ := (two_zpow_eq_three_zpow_iff (2 + c) 1).mp h3
    omega
  · have hkl : k = -1 ∧ l = -1 := by
      have habs : |c| + |d| ≥ -(k + l) := by
        have h1 : c + d = -(k + l) := by omega
        have h2 : |c + d| ≤ |c| + |d| := abs_add_le c d
        rw [h1, abs_of_pos (by omega)] at h2
        exact h2
      rw [abs_of_neg hk_neg, abs_of_neg hl_neg] at hlen
      omega
    rcases hkl with ⟨rfl, rfl⟩
    have h3 : (2 : ℚ) ^ c = (3 : ℚ) ^ (1 : ℤ) := by
      rw [two_zpow_add] at heq
      norm_num at heq ⊢
      linarith
    have ⟨_, h10⟩ := (two_zpow_eq_three_zpow_iff c 1).mp h3
    omega

/-- Helper for `(m, n) = (2, 2)`: the alternating `(+, -, +, -)` block equation
`1 - 2^{e₁} + 2^{e₁+e₂} - 2^{e₁+e₂+e₃} = 0` cannot hold when `e_i ∈ {1, -1}` and `e₁+e₂+e₃+e₄ = 0`. -/
private lemma no_pmpm_m2_n2 {e1 e2 e3 e4 : ℤ}
    (hsum : e1 + e2 + e3 + e4 = 0)
    (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1)
    (h3 : e3 = 1 ∨ e3 = -1) (h4 : e4 = 1 ∨ e4 = -1)
    (heq : 1 - (2 : ℚ) ^ e1 + (2 : ℚ) ^ (e1 + e2) - (2 : ℚ) ^ (e1 + e2 + e3) = 0) : False := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
  first | omega | norm_num at heq

/-- Helper: splitting a word with `countL (true, true) = 2` and `countL (true, false) = 2`
starting at `(true, true)` into 4 `g₁`-blocks. -/
private lemma split_four_g2_blocks {w : List (Bool × Bool)}
    (hcyc : IsCyclicallyReducedWord w) (heval : evalWord w = 1)
    (hm1 : countL w (true, true) = 2) (hm2 : countL w (true, false) = 2)
    (hn1 : countL w (false, true) = 2) (hn2 : countL w (false, false) = 2) : False := by
  have hmem : (true, true) ∈ w := List.count_pos_iff.mp (by rw [← countL]; omega)
  rcases exists_rotate_head hmem with ⟨n0, rest0, hrot⟩
  have hcyc0 : IsCyclicallyReducedWord ((true, true) :: rest0) := by
    rw [← hrot]; exact isCyclicallyReduced_rotate n0 hcyc
  have hev0 : evalWord ((true, true) :: rest0) = 1 := by
    rw [← hrot]; exact evalWord_rotate_eq_one n0 heval
  have hcm1 : countL ((true, true) :: rest0) (true, true) = 2 := by rw [← hrot, countL_rotate]; exact hm1
  have hcm2 : countL ((true, true) :: rest0) (true, false) = 2 := by rw [← hrot, countL_rotate]; exact hm2
  have hcn1 : countL ((true, true) :: rest0) (false, true) = 2 := by rw [← hrot, countL_rotate]; exact hn1
  have hcn2 : countL ((true, true) :: rest0) (false, false) = 2 := by rw [← hrot, countL_rotate]; exact hn2
  have h0_pure : ∀ (u : List (Bool × Bool)) (s : Bool),
      (∀ x ∈ u, x.1 = false) → u.count (true, s) = 0 := by
    intro u s hu
    rw [List.count_eq_zero]
    intro hm
    have := hu (true, s) hm
    simp at this
  have hhas1 : ∃ x ∈ rest0, x.1 = true := by
    have hmem2 : (true, false) ∈ rest0 := by
      have : countL rest0 (true, false) = 2 := by
        unfold countL at hcm2 ⊢; simp [List.count_cons_of_ne] at hcm2; exact hcm2
      exact List.count_pos_iff.mp (by rw [← countL]; omega)
    exact ⟨(true, false), hmem2, rfl⟩
  rcases split_first_true rest0 hhas1 with ⟨u1, c2, r1, hr0, hu1, hc2⟩
  have hcnt_r1 : countL r1 (true, true) + countL r1 (true, false) = 2 := by
    have htot : countL ((true, true) :: rest0) (true, true) +
        countL ((true, true) :: rest0) (true, false) = 4 := by omega
    rw [hr0] at htot
    unfold countL at htot ⊢
    rcases c2 with ⟨bc2, sc2⟩; simp only at hc2; subst hc2
    cases sc2 <;> simp [List.count_append, List.count_cons_self, List.count_cons_of_ne,
      h0_pure u1 true hu1, h0_pure u1 false hu1] at htot ⊢ <;> omega
  have hhas2 : ∃ x ∈ r1, x.1 = true := by
    by_cases h1 : 0 < countL r1 (true, true)
    · exact ⟨(true, true), List.count_pos_iff.mp h1, rfl⟩
    · have h2 : 0 < countL r1 (true, false) := by omega
      exact ⟨(true, false), List.count_pos_iff.mp h2, rfl⟩
  rcases split_first_true r1 hhas2 with ⟨u2, c3, r2, hr1, hu2, hc3⟩
  have hcnt_r2 : countL r2 (true, true) + countL r2 (true, false) = 1 := by
    rw [hr1] at hcnt_r1
    unfold countL at hcnt_r1 ⊢
    rcases c3 with ⟨bc3, sc3⟩; simp only at hc3; subst hc3
    cases sc3 <;> simp [List.count_append, List.count_cons_self, List.count_cons_of_ne,
      h0_pure u2 true hu2, h0_pure u2 false hu2] at hcnt_r1 ⊢ <;> omega
  have hhas3 : ∃ x ∈ r2, x.1 = true := by
    by_cases h1 : 0 < countL r2 (true, true)
    · exact ⟨(true, true), List.count_pos_iff.mp h1, rfl⟩
    · have h2 : 0 < countL r2 (true, false) := by omega
      exact ⟨(true, false), List.count_pos_iff.mp h2, rfl⟩
  rcases split_first_true r2 hhas3 with ⟨u3, c4, u4, hr2, hu3, hc4⟩
  have hu4 : ∀ x ∈ u4, x.1 = false := by
    have hcnt_u4 : countL u4 (true, true) + countL u4 (true, false) = 0 := by
      rw [hr2] at hcnt_r2
      unfold countL at hcnt_r2 ⊢
      rcases c4 with ⟨bc4, sc4⟩; simp only at hc4; subst hc4
      cases sc4 <;> simp [List.count_append, List.count_cons_self, List.count_cons_of_ne,
        h0_pure u3 true hu3, h0_pure u3 false hu3] at hcnt_r2 ⊢ <;> omega
    intro x hx
    by_contra hne
    have hxt : x.1 = true := by cases h : x.1 <;> simp_all
    rcases x with ⟨bx, sx⟩; simp only at hxt; subst hxt
    cases sx
    · have : 0 < countL u4 (true, false) := List.count_pos_iff.mpr hx
      omega
    · have : 0 < countL u4 (true, true) := List.count_pos_iff.mpr hx
      omega
  rcases c2 with ⟨bc2, s2⟩; rcases c3 with ⟨bc3, s3⟩; rcases c4 with ⟨bc4, s4⟩
  simp only at hc2 hc3 hc4; subst hc2; subst hc3; subst hc4
  have hdecomp : (true, true) :: rest0 =
      ((true, true) :: u1) ++ ((true, s2) :: u2) ++ ((true, s3) :: u3) ++ ((true, s4) :: u4) := by
    rw [hr0, hr1, hr2]; simp [List.append_assoc]
  have hrest0_red : IsReducedWord rest0 := List.IsChain.tail hcyc0.1
  have hu1_red : IsReducedWord u1 := by
    rw [hr0] at hrest0_red; exact isReducedWord_append_left hrest0_red
  have hr1_red : IsReducedWord ((true, s2) :: r1) := by
    rw [hr0] at hrest0_red; exact isReducedWord_append_right hrest0_red
  have hu2_red : IsReducedWord u2 := by
    have h := List.IsChain.tail hr1_red; rw [hr1] at h; exact isReducedWord_append_left h
  have hr2_red : IsReducedWord ((true, s3) :: r2) := by
    have h := List.IsChain.tail hr1_red; rw [hr1] at h; exact isReducedWord_append_right h
  have hu3_red : IsReducedWord u3 := by
    have h := List.IsChain.tail hr2_red; rw [hr2] at h; exact isReducedWord_append_left h
  have hu4_red : IsReducedWord u4 := by
    have h := List.IsChain.tail hr2_red; rw [hr2] at h
    exact List.IsChain.tail (isReducedWord_append_right h)
  have habs1 : |(evalWord u1).a| = (u1.length : ℤ) := by
    rcases reduced_g1_only_a_abs u1 hu1 hu1_red with h | h <;> rw [h] <;> simp
  have habs2 : |(evalWord u2).a| = (u2.length : ℤ) := by
    rcases reduced_g1_only_a_abs u2 hu2 hu2_red with h | h <;> rw [h] <;> simp
  have habs3 : |(evalWord u3).a| = (u3.length : ℤ) := by
    rcases reduced_g1_only_a_abs u3 hu3 hu3_red with h | h <;> rw [h] <;> simp
  have habs4 : |(evalWord u4).a| = (u4.length : ℤ) := by
    rcases reduced_g1_only_a_abs u4 hu4 hu4_red with h | h <;> rw [h] <;> simp
  have hlen_tot : u1.length + u2.length + u3.length + u4.length = 4 := by
    have hlen8 : ((true, true) :: rest0).length = 8 := by
      have := (word_counts_ab ((true, true) :: rest0)).2.2
      omega
    rw [hdecomp] at hlen8
    simp at hlen8
    omega
  have habs_tot : |(evalWord u1).a| + |(evalWord u2).a| + |(evalWord u3).a| + |(evalWord u4).a| = 4 := by
    rw [habs1, habs2, habs3, habs4]; omega
  have hcount_s : (if s2 then 1 else 0) + (if s3 then 1 else 0) + (if s4 then 1 else 0) = 1 := by
    rw [hdecomp] at hcm1
    unfold countL at hcm1
    simp only [List.count_append, List.count_cons,
      h0_pure u1 true hu1, h0_pure u2 true hu2, h0_pure u3 true hu3, h0_pure u4 true hu4] at hcm1
    cases s2 <;> cases s3 <;> cases s4 <;> simp_all
  have hne_u1 : s2 = false → (evalWord u1).a ≠ 0 := by
    intro hs2 he0
    have hlen0 : u1.length = 0 := by rw [he0, abs_zero] at habs1; omega
    have hu1_nil : u1 = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hu1_nil; subst hs2
    rw [hdecomp] at hcyc0
    simp only [List.cons_append, List.nil_append] at hcyc0
    have hpair := (List.isChain_cons_cons.mp hcyc0.1).1
    simp [isInvPair] at hpair
  have hne_u2 : s2 ≠ s3 → (evalWord u2).a ≠ 0 := by
    intro hne he0
    have hlen0 : u2.length = 0 := by rw [he0, abs_zero] at habs2; omega
    have hu2_nil : u2 = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hu2_nil
    rw [hr1, List.nil_append] at hr1_red
    have hpair := (List.isChain_cons_cons.mp hr1_red).1
    cases s2 <;> cases s3 <;> simp_all [isInvPair]
  have hne_u3 : s3 ≠ s4 → (evalWord u3).a ≠ 0 := by
    intro hne he0
    have hlen0 : u3.length = 0 := by rw [he0, abs_zero] at habs3; omega
    have hu3_nil : u3 = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hu3_nil
    rw [hr2, List.nil_append] at hr2_red
    have hpair := (List.isChain_cons_cons.mp hr2_red).1
    cases s3 <;> cases s4 <;> simp_all [isInvPair]
  have hne_u4 : s4 = false → (evalWord u4).a ≠ 0 := by
    intro hs4 he0
    have hlen0 : u4.length = 0 := by rw [he0, abs_zero] at habs4; omega
    have hu4_nil : u4 = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hu4_nil; subst hs4
    rw [hdecomp] at hcyc0
    have hinv := hcyc0.2 (true, true) (true, false)
      (u1 ++ ((true, s2) :: u2) ++ ((true, s3) :: u3))
      (by simp [List.append_assoc])
    simp [isInvPair] at hinv
  cases s2 <;> cases s3 <;> cases s4
  · simp at hcount_s
  · -- Pattern (+, -, -, +): rotate by the first 3 blocks to get (+, +, -, -)!
    have hev_rot : evalWord (((true, true) :: u4) ++ ((true, true) :: u1) ++
        ((true, false) :: u2) ++ ((true, false) :: u3)) = 1 := by
      rw [hdecomp] at hev0
      have hrot1 := evalWord_rotate_eq_one
        (((true, true) :: u1) ++ ((true, false) :: u2) ++ ((true, false) :: u3)).length hev0
      rw [List.rotate_append_length_eq] at hrot1
      simpa [List.append_assoc] using hrot1
    rw [evalWord_append, evalWord_append, evalWord_append,
        g2_block_eval true u4 hu4, g2_block_eval true u1 hu1,
        g2_block_eval false u2 hu2, g2_block_eval false u3 hu3] at hev_rot
    simp only [↓reduceIte, Bool.false_eq_true] at hev_rot
    have ha0 := congrArg GInf.a hev_rot
    have hα0 := congrArg GInf.α hev_rot
    simp only [GInf.mul_a, GInf.one_a, GInf.mul_α, GInf.mul_b, GInf.one_α] at ha0 hα0
    have hsum : (evalWord u4).a + (evalWord u1).a + (evalWord u2).a + (evalWord u3).a = 0 := by omega
    have hα_simp :
        3 * (1 - (2 : ℚ) ^ (-(evalWord u3).a)) +
          (2 : ℚ) ^ (1 + (evalWord u4).a) * (1 - (2 : ℚ) ^ (evalWord u1).a) = 0 := by
      have hp1 : (2 : ℚ) ^ (1 + (evalWord u4).a + (1 + (evalWord u1).a)) =
          2 * (2 : ℚ) ^ (1 + (evalWord u4).a) * (2 : ℚ) ^ (evalWord u1).a := by
        rw [show (1 + (evalWord u4).a + (1 + (evalWord u1).a) : ℤ) =
            1 + (1 + (evalWord u4).a) + (evalWord u1).a by omega, two_zpow_add, two_zpow_add]
        norm_num
      have hp2 : (2 : ℚ) ^ (1 + (evalWord u4).a + (1 + (evalWord u1).a) + (-1 + (evalWord u2).a)) =
          2 * (2 : ℚ) ^ (-(evalWord u3).a) := by
        rw [show (1 + (evalWord u4).a + (1 + (evalWord u1).a) + (-1 + (evalWord u2).a) : ℤ) =
            1 + (-(evalWord u3).a) by omega, two_zpow_add]
        norm_num
      rw [hp1, hp2] at hα0
      norm_num at hα0
      rw [zpow_neg]
      linarith
    exact no_ppm_m2_n2 hsum (by omega) (hne_u1 rfl) (hne_u3 (by decide)) hα_simp
  · -- Pattern (+, -, +, -): e1, e2, e3, e4 all nonzero and |e1|+|e2|+|e3|+|e4| = 4 -> e_i ∈ {1, -1}!
    have he1_ne : (evalWord u1).a ≠ 0 := hne_u1 rfl
    have he2_ne : (evalWord u2).a ≠ 0 := hne_u2 (by decide)
    have he3_ne : (evalWord u3).a ≠ 0 := hne_u3 (by decide)
    have he4_ne : (evalWord u4).a ≠ 0 := hne_u4 rfl
    have h1ge : 1 ≤ |(evalWord u1).a| := Int.one_le_abs he1_ne
    have h2ge : 1 ≤ |(evalWord u2).a| := Int.one_le_abs he2_ne
    have h3ge : 1 ≤ |(evalWord u3).a| := Int.one_le_abs he3_ne
    have h4ge : 1 ≤ |(evalWord u4).a| := Int.one_le_abs he4_ne
    rw [hdecomp, evalWord_append, evalWord_append, evalWord_append,
        g2_block_eval true u1 hu1, g2_block_eval false u2 hu2,
        g2_block_eval true u3 hu3, g2_block_eval false u4 hu4] at hev0
    simp only [↓reduceIte, Bool.false_eq_true] at hev0
    have ha0 := congrArg GInf.a hev0
    have hα0 := congrArg GInf.α hev0
    simp only [GInf.mul_a, GInf.one_a, GInf.mul_α, GInf.mul_b, GInf.one_α] at ha0 hα0
    have hα_simp :
        1 - (2 : ℚ) ^ (evalWord u1).a + (2 : ℚ) ^ ((evalWord u1).a + (evalWord u2).a) -
          (2 : ℚ) ^ ((evalWord u1).a + (evalWord u2).a + (evalWord u3).a) = 0 := by
      have hp1 : (2 : ℚ) ^ (1 + (evalWord u1).a) = 2 * (2 : ℚ) ^ (evalWord u1).a := by
        rw [two_zpow_add]; norm_num
      have hp2 : (2 : ℚ) ^ (1 + (evalWord u1).a + (-1 + (evalWord u2).a)) =
          (2 : ℚ) ^ ((evalWord u1).a + (evalWord u2).a) := by
        congr 1; omega
      have hp3 : (2 : ℚ) ^ (1 + (evalWord u1).a + (-1 + (evalWord u2).a) + (1 + (evalWord u3).a)) =
          2 * (2 : ℚ) ^ ((evalWord u1).a + (evalWord u2).a + (evalWord u3).a) := by
        rw [show (1 + (evalWord u1).a + (-1 + (evalWord u2).a) + (1 + (evalWord u3).a) : ℤ) =
            1 + ((evalWord u1).a + (evalWord u2).a + (evalWord u3).a) by omega, two_zpow_add]
        norm_num
      rw [hp1, hp2, hp3] at hα0
      norm_num at hα0
      linarith
    have h1pm : (evalWord u1).a = 1 ∨ (evalWord u1).a = -1 :=
      eq_or_eq_neg_of_abs_eq (by omega)
    have h2pm : (evalWord u2).a = 1 ∨ (evalWord u2).a = -1 :=
      eq_or_eq_neg_of_abs_eq (by omega)
    have h3pm : (evalWord u3).a = 1 ∨ (evalWord u3).a = -1 :=
      eq_or_eq_neg_of_abs_eq (by omega)
    have h4pm : (evalWord u4).a = 1 ∨ (evalWord u4).a = -1 :=
      eq_or_eq_neg_of_abs_eq (by omega)
    exact no_pmpm_m2_n2 (by omega) h1pm h2pm h3pm h4pm hα_simp
  · simp at hcount_s
  · -- Pattern (+, +, -, -): directly apply `no_ppm_m2_n2`!
    rw [hdecomp, evalWord_append, evalWord_append, evalWord_append,
        g2_block_eval true u1 hu1, g2_block_eval true u2 hu2,
        g2_block_eval false u3 hu3, g2_block_eval false u4 hu4] at hev0
    simp only [↓reduceIte, Bool.false_eq_true] at hev0
    have ha0 := congrArg GInf.a hev0
    have hα0 := congrArg GInf.α hev0
    simp only [GInf.mul_a, GInf.one_a, GInf.mul_α, GInf.mul_b, GInf.one_α] at ha0 hα0
    have hsum : (evalWord u1).a + (evalWord u2).a + (evalWord u3).a + (evalWord u4).a = 0 := by omega
    have hα_simp :
        3 * (1 - (2 : ℚ) ^ (-(evalWord u4).a)) +
          (2 : ℚ) ^ (1 + (evalWord u1).a) * (1 - (2 : ℚ) ^ (evalWord u2).a) = 0 := by
      have hp1 : (2 : ℚ) ^ (1 + (evalWord u1).a + (1 + (evalWord u2).a)) =
          2 * (2 : ℚ) ^ (1 + (evalWord u1).a) * (2 : ℚ) ^ (evalWord u2).a := by
        rw [show (1 + (evalWord u1).a + (1 + (evalWord u2).a) : ℤ) =
            1 + (1 + (evalWord u1).a) + (evalWord u2).a by omega, two_zpow_add, two_zpow_add]
        norm_num
      have hp2 : (2 : ℚ) ^ (1 + (evalWord u1).a + (1 + (evalWord u2).a) + (-1 + (evalWord u3).a)) =
          2 * (2 : ℚ) ^ (-(evalWord u4).a) := by
        rw [show (1 + (evalWord u1).a + (1 + (evalWord u2).a) + (-1 + (evalWord u3).a) : ℤ) =
            1 + (-(evalWord u4).a) by omega, two_zpow_add]
        norm_num
      rw [hp1, hp2] at hα0
      norm_num at hα0
      rw [zpow_neg]
      linarith
    exact no_ppm_m2_n2 hsum (by omega) (hne_u2 (by decide)) (hne_u4 rfl) hα_simp
  · simp at hcount_s
  · simp at hcount_s
  · simp at hcount_s

/-- **Theorem 3B — Exact Cayley Girth `10` of `G_∞` (100% Pure Algebra, Zero Brute Force!):**
No non-empty freely reduced word of length `≤ 9` in `{g₁^{±1}, g₂^{±1}}` evaluates to `1` in `G_∞`,
whereas `relator10Word` is a cyclically reduced relator of length `10` evaluating to `1`. -/
theorem no_relator_of_length_le_nine {w : List (Bool × Bool)}
    (hne : w ≠ []) (hred : IsReducedWord w) (hlen : w.length ≤ 9) :
    evalWord w ≠ 1 := by
  intro heval
  rcases exists_cyclically_reduced_relator w.length w le_rfl hne hred heval with
    ⟨w', hw'ne, hw'cyc, hw'len, hw'ev⟩
  have hlen9 : w'.length ≤ 9 := le_trans hw'len hlen
  have ⟨ha, hb, hlen_sum⟩ := word_counts_ab w'
  rw [hw'ev, GInf.one_a] at ha
  rw [hw'ev, GInf.one_b] at hb
  set m1 := countL w' (true, true)
  set m2 := countL w' (true, false)
  set n1 := countL w' (false, true)
  set n2 := countL w' (false, false)
  have hm_eq : m1 = m2 := by omega
  have hn_eq : n1 = n2 := by omega
  have hmn : m1 + n1 ≤ 4 := by omega
  have hpos_sum : 1 ≤ m1 + n1 := by
    have hlen_pos : 0 < w'.length := List.length_pos_iff.mpr hw'ne
    omega
  by_cases hm0 : m1 = 0
  · have hpure : ∀ x ∈ w', x.1 = false := by
      intro x hx
      by_contra hne_f
      have hxt : x.1 = true := Bool.eq_true_of_not_eq_false hne_f
      rcases x with ⟨bx, sx⟩; simp only at hxt; subst hxt
      cases sx
      · have : 0 < m2 := List.count_pos_iff.mpr hx; omega
      · have : 0 < m1 := List.count_pos_iff.mpr hx; omega
    have ha_abs := reduced_g1_only_a_abs w' hpure hw'cyc.1
    rw [hw'ev, GInf.one_a] at ha_abs
    have hlen_pos : 0 < w'.length := List.length_pos_iff.mpr hw'ne
    omega
  · by_cases hn0 : n1 = 0
    · cases hw'c : w' with
      | nil => exact hw'ne hw'c
      | cons a rest =>
        have hpure : ∀ x ∈ w', x.1 = true := by
          intro x hx
          by_contra hne_t
          have hxf : x.1 = false := Bool.eq_false_of_not_eq_true hne_t
          rcases x with ⟨bx, sx⟩; simp only at hxf; subst hxf
          cases sx
          · have : 0 < n2 := List.count_pos_iff.mpr hx; omega
          · have : 0 < n1 := List.count_pos_iff.mpr hx; omega
        have hat : a.1 = true := hpure a (by rw [hw'c]; simp)
        rcases a with ⟨ba, sa⟩; simp only at hat; subst hat
        have hall : ∀ x ∈ rest, x = (true, sa) :=
          reduced_g2_only_const rest sa (fun x hx => hpure x (by rw [hw'c]; simp [hx]))
            (by rw [← hw'c]; exact hw'cyc.1)
        cases sa
        · have hmem1 : (true, true) ∈ w' := List.count_pos_iff.mp (show 0 < m1 by omega)
          rw [hw'c] at hmem1
          rcases List.mem_cons.mp hmem1 with h1 | h2
          · exact absurd h1 (by decide)
          · exact absurd (hall _ h2) (by decide)
        · have hmem2 : (true, false) ∈ w' := List.count_pos_iff.mp (show 0 < m2 by omega)
          rw [hw'c] at hmem2
          rcases List.mem_cons.mp hmem2 with h1 | h2
          · exact absurd h1 (by decide)
          · exact absurd (hall _ h2) (by decide)
    · by_cases hm1 : m1 = 1
      · exact no_relator_of_single_g2 hw'cyc hw'ev hm1 (by omega)
      · by_cases hn1 : n1 = 1
        · exact no_relator_of_single_g1 hw'cyc hw'ev hn1 (by omega) (by omega)
        · have hm2_eq : m1 = 2 := by omega
          have hn2_eq : n1 = 2 := by omega
          exact split_four_g2_blocks hw'cyc hw'ev hm2_eq (by omega) hn2_eq (by omega)

/-- Complete Exact Girth-10 summary theorem for `G_∞`. -/
theorem exact_girth_ten_GInf :
    (∀ w : List (Bool × Bool), w ≠ [] → IsReducedWord w → w.length ≤ 9 → evalWord w ≠ 1) ∧
    (relator10Word.length = 10 ∧ IsCyclicallyReducedWord relator10Word ∧
      FreeGroup.mk relator10Word ≠ 1 ∧ evalWord relator10Word = 1) :=
  ⟨fun _ hne hred hlen => no_relator_of_length_le_nine hne hred hlen, relator10_properties⟩

/-! ### Adelic-Trinity `{2, 3, ∞}` Injectivity Lemmas (Wave 250C Thm 1A(4) & Wave 251C Thm 1A(3)) -/

/-- Hamming weight (number of `true` bits) of a binary parity word `w : List Bool`. -/
def syrWeight : List Bool → ℕ
  | [] => 0
  | false :: r => syrWeight r
  | true :: r => syrWeight r + 1

/-- Syracuse affine numerator `Q(w) = ∑_{j=0}^{m-1} 3^{m-1-j} 2^{p_j}` of a binary word `w`. -/
def syrQ : List Bool → ℕ
  | [] => 0
  | false :: r => 2 * syrQ r
  | true :: r => 3 ^ syrWeight r + 2 * syrQ r

lemma syrWeight_le_length (w : List Bool) : syrWeight w ≤ w.length := by
  induction w with
  | nil => simp [syrWeight]
  | cons b r ih => cases b <;> simp [syrWeight] <;> omega

/-- Sharp upper bound `Q(w) < 3 ^ w.length` for every binary word `w` (Wave 250C Thm 1A(4)). -/
theorem syrQ_lt_three_pow (w : List Bool) : syrQ w < 3 ^ w.length := by
  induction w with
  | nil => simp [syrQ]
  | cons b r ih =>
    cases b
    · simp only [syrQ, List.length_cons, pow_succ]
      omega
    · simp only [syrQ, List.length_cons, pow_succ]
      have hpow : 3 ^ syrWeight r ≤ 3 ^ r.length :=
        Nat.pow_le_pow_right (by decide) (syrWeight_le_length r)
      omega

/-- **Adelic Trinity (1) — `2`-Adic Injectivity of `Q(w)` on Fixed Length & Weight (Wave 250C Thm 1A(4)):**
If `w₁, w₂` have the same length and weight and `Q(w₁) = Q(w₂)`, then `w₁ = w₂`. -/
theorem syrQ_injective_of_length_weight :
    ∀ {w₁ w₂ : List Bool},
      w₁.length = w₂.length → syrWeight w₁ = syrWeight w₂ → syrQ w₁ = syrQ w₂ → w₁ = w₂ := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ hlen _ _
    exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons b₁ r₁ ih =>
    intro w₂ hlen hw hQ
    cases w₂ with
    | nil => simp at hlen
    | cons b₂ r₂ =>
      have h3odd : ∀ m : ℕ, 3 ^ m % 2 = 1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          simp only [syrQ] at hQ
          have hmod := congrArg (· % 2) hQ
          rw [Nat.mul_mod_right, Nat.add_mod, h3odd, Nat.mul_mod_right] at hmod
          omega
        · exfalso
          simp only [syrQ] at hQ
          have hmod := congrArg (· % 2) hQ
          rw [Nat.mul_mod_right, Nat.add_mod, h3odd, Nat.mul_mod_right] at hmod
          omega
        · rfl
      subst hb
      cases b₁
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [syrWeight] at hw
        simp only [syrQ] at hQ
        have hr : r₁ = r₂ := ih hlen hw (by omega)
        rw [hr]
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [syrWeight, Nat.add_right_cancel_iff] at hw
        simp only [syrQ, hw] at hQ
        have hr : r₁ = r₂ := ih hlen hw (by omega)
        rw [hr]

/-- **Mod-`p` Injectivity of `Q(w)` for `p ≥ 3^k` (Wave 250C Thm 1A(4)):**
For any `p ≥ 3^k`, fixed length `k`, and fixed weight `m`, `Q(w₁) ≡ Q(w₂) [MOD p]` implies `w₁ = w₂`. -/
theorem syrQ_mod_injective {p k : ℕ} (hp : 3 ^ k ≤ p) {w₁ w₂ : List Bool}
    (hl₁ : w₁.length = k) (hl₂ : w₂.length = k)
    (hw : syrWeight w₁ = syrWeight w₂) (hmod : syrQ w₁ ≡ syrQ w₂ [MOD p]) :
    w₁ = w₂ := by
  have hlt₁ : syrQ w₁ < p := lt_of_lt_of_le (by rw [← hl₁]; exact syrQ_lt_three_pow w₁) hp
  have hlt₂ : syrQ w₂ < p := lt_of_lt_of_le (by rw [← hl₂]; exact syrQ_lt_three_pow w₂) hp
  have hQ : syrQ w₁ = syrQ w₂ := by
    change syrQ w₁ % p = syrQ w₂ % p at hmod
    rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  exact syrQ_injective_of_length_weight (hl₁.trans hl₂.symm) hw hQ

/-- Telescoped inverse-power sum `∑_{i=0}^{n-1} 2^{n-1-i} 3^{s_i}` from Wave 251C Thm 1A(3). -/
def threeAdicSum : List ℕ → ℕ
  | [] => 0
  | s :: rest => 2 ^ rest.length * 3 ^ s + threeAdicSum rest

private lemma three_pow_dvd_threeAdicSum {t : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, t ≤ x) :
    3 ^ t ∣ threeAdicSum l := by
  induction l with
  | nil => simp [threeAdicSum]
  | cons s rest ih =>
    simp only [threeAdicSum]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (hl s (by simp))) _
    · exact ih (fun x hx => hl x (by simp [hx]))

/-- **Adelic Trinity (2) — `3`-Adic Injectivity for `|u| > 1` (Wave 251C Thm 1A(3)):**
On strictly increasing exponent sequences `0 < S₁ < S₂ < ... < S_{k-1}` of fixed length,
`∑ 2^{k-1-i} 3^{S_i}` uniquely recovers `(S₁, ..., S_{k-1})`. -/
theorem threeAdicSum_injective_strictMono :
    ∀ {l₁ l₂ : List ℕ},
      l₁.length = l₂.length → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      threeAdicSum l₁ = threeAdicSum l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hlen _ _ _
    exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons s₁ r₁ ih =>
    intro l₂ hlen hp₁ hp₂ hsum
    cases l₂ with
    | nil => simp at hlen
    | cons s₂ r₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead₁ : ∀ x ∈ r₁, s₁ + 1 ≤ x := fun x hx =>
        Nat.succ_le_of_lt ((List.pairwise_cons.mp hp₁).1 x hx)
      have hhead₂ : ∀ x ∈ r₂, s₂ + 1 ≤ x := fun x hx =>
        Nat.succ_le_of_lt ((List.pairwise_cons.mp hp₂).1 x hx)
      have hndvd_self : ∀ (s m : ℕ) (r : List ℕ), (∀ x ∈ r, s + 1 ≤ x) →
          ¬ (3 ^ (s + 1) ∣ 2 ^ m * 3 ^ s + threeAdicSum r) := by
        intro s m r hr hdvd
        have hr_dvd : 3 ^ (s + 1) ∣ threeAdicSum r := three_pow_dvd_threeAdicSum hr
        have h1_dvd : 3 ^ (s + 1) ∣ 2 ^ m * 3 ^ s := (Nat.dvd_add_left hr_dvd).mp hdvd
        rw [pow_succ, mul_comm (2 ^ m) (3 ^ s)] at h1_dvd
        have h3_dvd : 3 ∣ 2 ^ m :=
          (mul_dvd_mul_iff_left (pow_ne_zero s (by decide))).mp h1_dvd
        have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_dvd
        omega
      have hs : s₁ = s₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd2 : 3 ^ (s₁ + 1) ∣ threeAdicSum (s₂ :: r₂) :=
            three_pow_dvd_threeAdicSum (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm
              · omega
              · have := hhead₂ x hm; omega)
          rw [← hsum] at hd2
          exact hndvd_self s₁ r₁.length r₁ hhead₁ hd2
        · have hd1 : 3 ^ (s₂ + 1) ∣ threeAdicSum (s₁ :: r₁) :=
            three_pow_dvd_threeAdicSum (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm
              · omega
              · have := hhead₁ x hm; omega)
          rw [hsum] at hd1
          exact hndvd_self s₂ r₂.length r₂ hhead₂ hd1
      subst hs
      simp only [threeAdicSum, hlen] at hsum
      have hr : r₁ = r₂ := ih hlen (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
        (by omega)
      rw [hr]

private lemma threeAdicSum_le_greedy {t : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x ≤ t) :
    threeAdicSum l ≤ (2 ^ l.length - 1) * 3 ^ t := by
  induction l with
  | nil => simp [threeAdicSum]
  | cons s rest ih =>
    simp only [threeAdicSum, List.length_cons]
    have h1 : 2 ^ rest.length * 3 ^ s ≤ 2 ^ rest.length * 3 ^ t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hl s (by simp)))
    have h2 : threeAdicSum rest ≤ (2 ^ rest.length - 1) * 3 ^ t :=
      ih (fun x hx => hl x (by simp [hx]))
    have hpow_ge : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ 2 (by decide)
    have hcomb : 2 ^ rest.length * 3 ^ t + (2 ^ rest.length - 1) * 3 ^ t =
        (2 ^ (rest.length + 1) - 1) * 3 ^ t := by
      rw [← Nat.add_mul, pow_succ]
      congr 1
      omega
    omega

/-- **Adelic Trinity (3) — `∞`-Adic Archimedean Greedy Injectivity for `|u| < 1` (Wave 251C Thm 1A(3)):**
On non-increasing exponent sequences `T₁ ≥ T₂ ≥ ... ≥ T_{k-1}` of fixed length,
`∑ 2^{k-1-i} 3^{T_i}` uniquely recovers `(T₁, ..., T_{k-1})`. -/
theorem threeAdicSum_injective_antitone :
    ∀ {l₁ l₂ : List ℕ},
      l₁.length = l₂.length → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) →
      threeAdicSum l₁ = threeAdicSum l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hlen _ _ _
    exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons s₁ r₁ ih =>
    intro l₂ hlen hp₁ hp₂ hsum
    cases l₂ with
    | nil => simp at hlen
    | cons s₂ r₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hle₁ : ∀ x ∈ s₁ :: r₁, x ≤ s₁ := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₁).1 x hm
      have hle₂ : ∀ x ∈ s₂ :: r₂, x ≤ s₂ := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₂).1 x hm
      have hs : s₁ = s₂ := by
        by_contra hne
        have h2pos : 1 ≤ 2 ^ r₁.length := Nat.one_le_pow _ 2 (by decide)
        have h3pos : ∀ t : ℕ, 0 < 3 ^ t := fun t => Nat.pow_pos (by decide)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hub := threeAdicSum_le_greedy hle₁
          have hlb : 3 * 2 ^ r₁.length * 3 ^ s₁ ≤ threeAdicSum (s₂ :: r₂) := by
            simp only [threeAdicSum, ← hlen]
            have h3s : 3 * 3 ^ s₁ ≤ 3 ^ s₂ := by
              calc 3 * 3 ^ s₁ = 3 ^ (s₁ + 1) := by rw [pow_succ']
              _ ≤ 3 ^ s₂ := Nat.pow_le_pow_right (by decide) hlt
            calc
              3 * 2 ^ r₁.length * 3 ^ s₁ = 2 ^ r₁.length * (3 * 3 ^ s₁) := by ring
              _ ≤ 2 ^ r₁.length * 3 ^ s₂ := Nat.mul_le_mul_left _ h3s
              _ ≤ 2 ^ r₁.length * 3 ^ s₂ + threeAdicSum r₂ := Nat.le_add_right _ _
          simp only [List.length_cons, pow_succ] at hub
          have hstrict : (2 ^ r₁.length * 2 - 1) * 3 ^ s₁ < 3 * 2 ^ r₁.length * 3 ^ s₁ :=
            Nat.mul_lt_mul_of_pos_right (by omega) (h3pos s₁)
          omega
        · have hub := threeAdicSum_le_greedy hle₂
          have hlb : 3 * 2 ^ r₂.length * 3 ^ s₂ ≤ threeAdicSum (s₁ :: r₁) := by
            simp only [threeAdicSum, hlen]
            have h3s : 3 * 3 ^ s₂ ≤ 3 ^ s₁ := by
              calc 3 * 3 ^ s₂ = 3 ^ (s₂ + 1) := by rw [pow_succ']
              _ ≤ 3 ^ s₁ := Nat.pow_le_pow_right (by decide) hgt
            calc
              3 * 2 ^ r₂.length * 3 ^ s₂ = 2 ^ r₂.length * (3 * 3 ^ s₂) := by ring
              _ ≤ 2 ^ r₂.length * 3 ^ s₁ := Nat.mul_le_mul_left _ h3s
              _ ≤ 2 ^ r₂.length * 3 ^ s₁ + threeAdicSum r₁ := Nat.le_add_right _ _
          simp only [List.length_cons, pow_succ] at hub
          have h2pos2 : 1 ≤ 2 ^ r₂.length := Nat.one_le_pow _ 2 (by decide)
          have hstrict : (2 ^ r₂.length * 2 - 1) * 3 ^ s₂ < 3 * 2 ^ r₂.length * 3 ^ s₂ :=
            Nat.mul_lt_mul_of_pos_right (by omega) (h3pos s₂)
          omega
      subst hs
      simp only [threeAdicSum, hlen] at hsum
      have hr : r₁ = r₂ := ih hlen (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
        (by omega)
      rw [hr]

end AffineGroupGInf

/-! ## Part 4: Universal Parity-Free Syracuse Cycle Bridge Directly on Frozen `Collatz.Statement` -/

section FrozenCollatzCycleBridge

/-- Additivity of frozen `Collatz.iter`. -/
lemma iter_add (a b n : ℕ) : Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add, Collatz.iter, Collatz.iter]
    exact ih (Collatz.step n)

/-- Dividing out `2^a` in `a` consecutive frozen `Collatz.iter` steps. -/
lemma iter_two_pow_mul (a y : ℕ) : Collatz.iter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Collatz.iter]
    have heven : (2 ^ (a + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; omega
    have hstep : Collatz.step (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold Collatz.step
      simp only [heven, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [hstep, ih]

/-- Direct single Syracuse step on frozen `Collatz.iter`:
if `x` is odd and `3 * x + 1 = 2 ^ a * y`, then `Collatz.iter (a + 1) x = y`. -/
lemma iter_syracuse_step {x y a : ℕ} (hx : x % 2 = 1) (hstep : 3 * x + 1 = 2 ^ a * y) :
    Collatz.iter (a + 1) x = y := by
  rw [Nat.add_comm, iter_add]
  have h1 : Collatz.iter 1 x = 3 * x + 1 := by
    simp [Collatz.iter, Collatz.step, hx]
  rw [h1, hstep, iter_two_pow_mul]

/-- Binary parity word `valWord as : List Bool` corresponding to a list of positive 2-adic valuations `as`. -/
def valWord : List ℕ → List Bool
  | [] => []
  | a :: rest => true :: (List.replicate (a - 1) false ++ valWord rest)

lemma syrWeight_replicate_false (m : ℕ) (w : List Bool) :
    syrWeight (List.replicate m false ++ w) = syrWeight w := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ, syrWeight] using ih

lemma syrQ_replicate_false (m : ℕ) (w : List Bool) :
    syrQ (List.replicate m false ++ w) = 2 ^ m * syrQ w := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, syrQ, ih, pow_succ']
    ring

lemma valWord_length {as : List ℕ} (hpos : ∀ a ∈ as, 1 ≤ a) :
    (valWord as).length = as.sum := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hrest := ih (fun x hx => hpos x (by simp [hx]))
    simp only [valWord, List.length_cons, List.length_append, List.length_replicate,
        List.sum_cons, hrest]
    omega

lemma valWord_weight (as : List ℕ) : syrWeight (valWord as) = as.length := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp [valWord, syrWeight, syrWeight_replicate_false, ih]

lemma syrQ_valWord_cons {a : ℕ} (ha : 1 ≤ a) (rest : List ℕ) :
    syrQ (valWord (a :: rest)) = 3 ^ rest.length + 2 ^ a * syrQ (valWord rest) := by
  simp only [valWord, syrQ, syrWeight_replicate_false, valWord_weight, syrQ_replicate_false]
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]

/-- Exact multi-step Syracuse orbit identity on frozen `Collatz.iter`:
for a finite chain of odd Syracuse steps with valuations `as`,
`Collatz.iter (as.length + as.sum) x₀ = x_end` AND
`2 ^ as.sum * x_end = 3 ^ as.length * x₀ + syrQ (valWord as)`. -/
theorem frozen_collatz_orbit_affine_identity :
    ∀ {xs : List ℕ} {as : List ℕ} {x_end : ℕ} (hlen : xs.length = as.length),
      (∀ i : Fin as.length,
        let x := xs.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
        let a := as.get i
        let x_next := if h : i.val + 1 < xs.length then xs.get ⟨i.val + 1, h⟩ else x_end
        x % 2 = 1 ∧ 1 ≤ a ∧ 3 * x + 1 = 2 ^ a * x_next) →
      ∀ (x₀ : ℕ), xs.headD x_end = x₀ →
        Collatz.iter (as.length + as.sum) x₀ = x_end ∧
        2 ^ as.sum * x_end = 3 ^ as.length * x₀ + syrQ (valWord as) := by
  intro xs
  induction xs with
  | nil =>
    intro as x_end hlen _ x₀ hx₀
    have has : as = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst has
    simp only [List.headD_nil] at hx₀
    subst hx₀
    simp [Collatz.iter, valWord, syrQ]
  | cons y ys ih =>
    intro as x_end hlen hsteps x₀ hx₀
    cases as with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.headD_cons] at hx₀
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := hsteps ⟨0, Nat.zero_lt_succ _⟩
      set y1 : ℕ := ys.headD x_end
      have hy1_eq : (if h : 0 + 1 < (y :: ys).length then (y :: ys).get ⟨0 + 1, h⟩ else x_end) = y1 := by
        cases ys <;> rfl
      rw [hy1_eq] at h0
      rcases h0 with ⟨hy_odd, ha_pos, hstep0⟩
      change y % 2 = 1 at hy_odd
      change 1 ≤ a at ha_pos
      change 3 * y + 1 = 2 ^ a * y1 at hstep0
      have hrest_steps : ∀ i : Fin rest.length,
          let x := ys.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
          let a' := rest.get i
          let x_next := if h : i.val + 1 < ys.length then ys.get ⟨i.val + 1, h⟩ else x_end
          x % 2 = 1 ∧ 1 ≤ a' ∧ 3 * x + 1 = 2 ^ a' * x_next := by
        intro i
        have hi := hsteps ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa [List.get] using hi
      have ⟨hiter_rest, haff_rest⟩ := ih hlen hrest_steps y1 rfl
      rw [← hx₀]
      constructor
      · have htot : (a :: rest).length + (a :: rest).sum =
            (a + 1) + (rest.length + rest.sum) := by
          simp only [List.length_cons, List.sum_cons]; omega
        rw [htot, iter_add, iter_syracuse_step hy_odd hstep0, hiter_rest]
      · simp only [List.length_cons, List.sum_cons, pow_add, pow_succ']
        rw [syrQ_valWord_cons ha_pos rest]
        calc
          2 ^ a * 2 ^ rest.sum * x_end
            = 2 ^ a * (2 ^ rest.sum * x_end) := by ring
          _ = 2 ^ a * (3 ^ rest.length * y1 + syrQ (valWord rest)) := by rw [haff_rest]
          _ = 3 ^ rest.length * (2 ^ a * y1) + 2 ^ a * syrQ (valWord rest) := by ring
          _ = 3 ^ rest.length * (3 * y + 1) + 2 ^ a * syrQ (valWord rest) := by rw [← hstep0]
          _ = 3 * 3 ^ rest.length * y + (3 ^ rest.length + 2 ^ a * syrQ (valWord rest)) := by ring

/-- An odd Collatz cycle of odd length `K ≥ 1` (`x : Fin K → ℕ`, `a : Fin K → ℕ`)
where every step satisfies `3 * x i + 1 = 2 ^ (a i) * x (i + 1 mod K)`. -/
structure OddCollatzCycle (K : ℕ) where
  hK : 0 < K
  x : Fin K → ℕ
  a : Fin K → ℕ
  odd : ∀ i : Fin K, x i % 2 = 1
  val_pos : ∀ i : Fin K, 1 ≤ a i
  step_eq : ∀ i : Fin K, 3 * x i + 1 = 2 ^ (a i) * x (finSuccMod hK i)

/-- Total 2-adic valuation sum `S = ∑ i, a i` of an odd Collatz cycle. -/
def OddCollatzCycle.S {K : ℕ} (C : OddCollatzCycle K) : ℕ :=
  ∑ i : Fin K, C.a i

/-- Binary parity word `w` of an odd Collatz cycle (`length = S`, `weight = K`). -/
def OddCollatzCycle.word {K : ℕ} (C : OddCollatzCycle K) : List Bool :=
  valWord (List.ofFn C.a)

/-- **Theorem 4A — Exact Algebraic Cycle Identity Directly on Frozen `Collatz.Statement`:**
For EVERY odd Collatz cycle `C` of odd-step length `K ≥ 1` and total halvings `S`:
1. `Collatz.iter (K + S) (C.x 0) = C.x 0` (exact frozen `Collatz.iter` periodicity),
2. `3 ^ K < 2 ^ S` (strict positive drift bound),
3. `C.x 0 * (2 ^ S - 3 ^ K) = syrQ C.word` in `ℕ` (and in `ℤ`). -/
theorem oddCollatzCycle_exact_identity {K : ℕ} (C : OddCollatzCycle K) :
    Collatz.iter (K + C.S) (C.x ⟨0, C.hK⟩) = C.x ⟨0, C.hK⟩ ∧
    3 ^ K < 2 ^ C.S ∧
    C.x ⟨0, C.hK⟩ * (2 ^ C.S - 3 ^ K) = syrQ C.word ∧
    (C.x ⟨0, C.hK⟩ : ℤ) * ((2 : ℤ) ^ C.S - (3 : ℤ) ^ K) = (syrQ C.word : ℤ) := by
  have hsum_eq : (List.ofFn C.a).sum = C.S := by
    simp [OddCollatzCycle.S, List.sum_ofFn]
  have hlen_x : (List.ofFn C.x).length = (List.ofFn C.a).length := by simp
  have hsteps : ∀ i : Fin (List.ofFn C.a).length,
      let x := (List.ofFn C.x).get ⟨i.val, by rw [hlen_x]; exact i.isLt⟩
      let a := (List.ofFn C.a).get i
      let x_next := if h : i.val + 1 < (List.ofFn C.x).length then
          (List.ofFn C.x).get ⟨i.val + 1, h⟩ else C.x ⟨0, C.hK⟩
      x % 2 = 1 ∧ 1 ≤ a ∧ 3 * x + 1 = 2 ^ a * x_next := by
    intro i
    have hiK : i.val < K := by simpa using i.isLt
    set idx : Fin K := ⟨i.val, hiK⟩
    have hx_get : (List.ofFn C.x).get ⟨i.val, by rw [hlen_x]; exact i.isLt⟩ = C.x idx := by simp [idx]
    have ha_get : (List.ofFn C.a).get i = C.a idx := by simp [idx]
    have hnext_get : (if h : i.val + 1 < (List.ofFn C.x).length then
        (List.ofFn C.x).get ⟨i.val + 1, h⟩ else C.x ⟨0, C.hK⟩) =
        C.x (finSuccMod C.hK idx) := by
      by_cases hlt : i.val + 1 < K
      · have hlt' : i.val + 1 < (List.ofFn C.x).length := by simpa using hlt
        simp only [hlt', ↓reduceDIte, List.get_ofFn]
        congr 1
        ext
        simp [finSuccMod, idx, Nat.mod_eq_of_lt hlt]
      · have hlt' : ¬ (i.val + 1 < (List.ofFn C.x).length) := by simpa using hlt
        simp only [hlt', ↓reduceDIte]
        congr 1
        ext
        have heqK : i.val + 1 = K := by omega
        simp [finSuccMod, idx, heqK]
    simp only [hx_get, ha_get, hnext_get]
    exact ⟨C.odd idx, C.val_pos idx, C.step_eq idx⟩
  have hmatch : (List.ofFn C.x).headD (C.x ⟨0, C.hK⟩) = C.x ⟨0, C.hK⟩ := by
    cases h : List.ofFn C.x with
    | nil => rfl
    | cons y ys =>
      simp only [List.headD_cons]
      have h0 : (List.ofFn C.x).get ⟨0, by rw [List.length_ofFn]; exact C.hK⟩ = C.x ⟨0, C.hK⟩ := by
        simp
      have h1 : (List.ofFn C.x).get ⟨0, by rw [List.length_ofFn]; exact C.hK⟩ = y := by
        simp [h]
      exact h1.symm.trans h0
  have ⟨hiter, haff⟩ := frozen_collatz_orbit_affine_identity hlen_x hsteps (C.x ⟨0, C.hK⟩) hmatch
  rw [List.length_ofFn, hsum_eq] at hiter haff
  have haff' : 2 ^ C.S * C.x ⟨0, C.hK⟩ = 3 ^ K * C.x ⟨0, C.hK⟩ + syrQ C.word := haff
  have hQ_pos : 0 < syrQ C.word := by
    unfold OddCollatzCycle.word
    cases h : List.ofFn C.a with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen; have := C.hK; omega
    | cons a0 rest =>
      have ha0 : 1 ≤ a0 := by
        have h0 : (List.ofFn C.a).get ⟨0, by rw [List.length_ofFn]; exact C.hK⟩ = C.a ⟨0, C.hK⟩ := by
          simp
        have h1 : (List.ofFn C.a).get ⟨0, by rw [List.length_ofFn]; exact C.hK⟩ = a0 := by
          simp [h]
        rw [← h1, h0]; exact C.val_pos _
      rw [syrQ_valWord_cons ha0 rest]
      have : 1 ≤ 3 ^ rest.length := Nat.one_le_pow _ 3 (by decide)
      omega
  have h3_lt_2 : 3 ^ K < 2 ^ C.S := by
    by_contra hle
    push Not at hle
    have : 2 ^ C.S * C.x ⟨0, C.hK⟩ ≤ 3 ^ K * C.x ⟨0, C.hK⟩ := Nat.mul_le_mul_right _ hle
    omega
  have hnat_id : C.x ⟨0, C.hK⟩ * (2 ^ C.S - 3 ^ K) = syrQ C.word := by
    rw [Nat.mul_sub_left_distrib, mul_comm (C.x ⟨0, C.hK⟩) (2 ^ C.S),
        mul_comm (C.x ⟨0, C.hK⟩) (3 ^ K)]
    omega
  have hint_id : (C.x ⟨0, C.hK⟩ : ℤ) * ((2 : ℤ) ^ C.S - (3 : ℤ) ^ K) = (syrQ C.word : ℤ) := by
    have hle : 3 ^ K ≤ 2 ^ C.S := le_of_lt h3_lt_2
    have hcast : ((2 ^ C.S - 3 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ C.S - (3 : ℤ) ^ K := by
      rw [Nat.cast_sub hle]; norm_cast
    rw [← hcast]
    exact_mod_cast hnat_id
  exact ⟨hiter, h3_lt_2, hnat_id, hint_id⟩

/-- **Exact Nontrivial Odd Cycle Floor:**
If an odd Collatz cycle has `1 < C.x 0`, then EVERY element on the cycle satisfies `5 ≤ C.x i`. -/
theorem oddCollatzCycle_ge_five {K : ℕ} (C : OddCollatzCycle K) (hnt : 1 < C.x ⟨0, C.hK⟩) :
    ∀ i : Fin K, 5 ≤ C.x i := by
  have hne3 : ∀ i : Fin K, C.x i ≠ 3 := by
    intro i hi3
    set j := finPredMod C.hK i
    have hstep := C.step_eq j
    rw [finSuccMod_finPredMod, hi3] at hstep
    have hmod := congrArg (· % 3) hstep
    omega
  have hne1 : ∀ i : Fin K, C.x i ≠ 1 := by
    intro i hi1
    have hprop : ∀ t : ℕ, C.x ⟨(i.val + t) % K, Nat.mod_lt _ C.hK⟩ = 1 := by
      intro t
      induction t with
      | zero =>
        simpa [Nat.mod_eq_of_lt i.isLt] using hi1
      | succ t ih =>
        set cur : Fin K := ⟨(i.val + t) % K, Nat.mod_lt _ C.hK⟩
        have hnext_idx : finSuccMod C.hK cur = ⟨(i.val + (t + 1)) % K, Nat.mod_lt _ C.hK⟩ := by
          ext
          simp only [finSuccMod, cur, Nat.mod_add_mod, Nat.add_assoc]
        have hstep := C.step_eq cur
        rw [ih, hnext_idx] at hstep
        set nxt : Fin K := ⟨(i.val + (t + 1)) % K, Nat.mod_lt _ C.hK⟩
        have hodd_n : C.x nxt % 2 = 1 := C.odd nxt
        have hne3_n : C.x nxt ≠ 3 := hne3 nxt
        have hdiv4 : C.x nxt ∣ 4 := ⟨2 ^ C.a cur, by linarith⟩
        have hle4 : C.x nxt ≤ 4 := Nat.le_of_dvd (by decide) hdiv4
        omega
    have h0 := hprop (K - i.val)
    have hmod0 : (i.val + (K - i.val)) % K = 0 := by
      rw [Nat.add_sub_cancel' (le_of_lt i.isLt), Nat.mod_self]
    have hx01 : C.x ⟨0, C.hK⟩ = 1 := by
      have heq : (⟨(i.val + (K - i.val)) % K, Nat.mod_lt _ C.hK⟩ : Fin K) = ⟨0, C.hK⟩ :=
        Fin.ext hmod0
      rwa [heq] at h0
    omega
  intro i
  have hodd := C.odd i
  have h1 := hne1 i
  have h3 := hne3 i
  omega

/-- **Exact Multiplicative Upper Bound on `2^S` for Any Odd Collatz Cycle with Floor `M ≥ 1`:**
If `∀ i, M ≤ C.x i`, then `M ^ K * 2 ^ C.S ≤ (3 * M + 1) ^ K`. -/
theorem oddCollatzCycle_upper_bound {K M : ℕ} (C : OddCollatzCycle K)
    (hM : 0 < M) (hfloor : ∀ i : Fin K, M ≤ C.x i) :
    M ^ K * 2 ^ C.S ≤ (3 * M + 1) ^ K := by
  have hprod_eq : (∏ i : Fin K, (3 * C.x i + 1)) = 2 ^ C.S * ∏ i : Fin K, C.x i := by
    unfold OddCollatzCycle.S
    have hstep_prod :
        (∏ i : Fin K, (3 * C.x i + 1)) =
        ∏ i : Fin K, (2 ^ C.a i * C.x (finSuccMod C.hK i)) :=
      Finset.prod_congr rfl (fun i _ => C.step_eq i)
    rw [hstep_prod, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    let eSucc : Fin K ≃ Fin K :=
      { toFun := finSuccMod C.hK
        invFun := finPredMod C.hK
        left_inv := finPredMod_finSuccMod C.hK
        right_inv := finSuccMod_finPredMod C.hK }
    exact Equiv.prod_comp eSucc C.x
  have hstep_le : ∀ i : Fin K, M * (3 * C.x i + 1) ≤ (3 * M + 1) * C.x i := by
    intro i
    have hi := hfloor i
    nlinarith
  have hprod_le : (∏ i : Fin K, (M * (3 * C.x i + 1))) ≤ ∏ i : Fin K, ((3 * M + 1) * C.x i) :=
    Finset.prod_le_prod (fun i _ => hstep_le i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hprod_eq] at hprod_le
  have hPx_pos : 0 < ∏ i : Fin K, C.x i :=
    Finset.prod_pos (fun i _ => lt_of_lt_of_le hM (hfloor i))
  have hmul : (M ^ K * 2 ^ C.S) * (∏ i : Fin K, C.x i) ≤
      (3 * M + 1) ^ K * (∏ i : Fin K, C.x i) := by
    simpa [mul_assoc] using hprod_le
  exact Nat.le_of_mul_le_mul_right hmul hPx_pos

/-- Corollary: every nontrivial odd Collatz cycle (`1 < C.x 0`) satisfies `5 ^ K * 2 ^ S ≤ 16 ^ K`. -/
theorem oddCollatzCycle_nontrivial_upper_bound {K : ℕ} (C : OddCollatzCycle K)
    (hnt : 1 < C.x ⟨0, C.hK⟩) :
    5 ^ K * 2 ^ C.S ≤ 16 ^ K :=
  oddCollatzCycle_upper_bound C (by decide) (oddCollatzCycle_ge_five C hnt)

/-! ### Universal Parity-Free `L`-Step Multiplicative Karp Cycle Exclusion Theorems -/

/-- `L`-step valuation sum starting at cycle index `i : Fin K`. -/
def lStepWeight {K : ℕ} (hK : 0 < K) (a : Fin K → ℕ) (L : ℕ) (i : Fin K) : ℕ :=
  ∑ j : Fin L, a ⟨(i.val + j.val) % K, Nat.mod_lt _ hK⟩

/-- Exact orbit decomposition map `Fin (gcd K L) × Fin (K / gcd K L) → Fin K`,
`(r, t) ↦ (r + t * L) % K`, slicing any `K`-cycle into `g = gcd(K, L)` disjoint
closed `L`-step walks of exact length `m = K / gcd(K, L)` (for EVERY parity of `K` and `L`!). -/
def karpOrbitMap {K L : ℕ} (hK : 0 < K) :
    Fin (Nat.gcd K L) × Fin (K / Nat.gcd K L) → Fin K :=
  fun rt => ⟨(rt.1.val + rt.2.val * L) % K, Nat.mod_lt _ hK⟩

lemma karpOrbitMap_bijective {K L : ℕ} (hK : 0 < K) :
    Function.Bijective (karpOrbitMap (K := K) (L := L) hK) := by
  set g := Nat.gcd K L
  set m := K / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L hK
  have hgK : g ∣ K := Nat.gcd_dvd_left K L
  have hgL : g ∣ L := Nat.gcd_dvd_right K L
  have hgm : g * m = K := Nat.mul_div_cancel' hgK
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hgm]⟩
  rintro ⟨r1, t1⟩ ⟨r2, t2⟩ heq
  have hmodK : (r1.val + t1.val * L) % K = (r2.val + t2.val * L) % K := congrArg Fin.val heq
  have hmodg : r1.val % g = r2.val % g := by
    have h1 : (r1.val + t1.val * L) % g = (r2.val + t2.val * L) % g := by
      have := congrArg (· % g) hmodK
      rwa [Nat.mod_mod_of_dvd _ hgK, Nat.mod_mod_of_dvd _ hgK] at this
    rcases hgL with ⟨qL, hqL⟩
    have hr1 : (r1.val + t1.val * L) % g = r1.val % g := by
      have hmul : t1.val * L = g * (t1.val * qL) := by
        calc t1.val * L = t1.val * (g * qL) := congrArg (t1.val * ·) hqL
          _ = g * (t1.val * qL) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    have hr2 : (r2.val + t2.val * L) % g = r2.val % g := by
      have hmul : t2.val * L = g * (t2.val * qL) := by
        calc t2.val * L = t2.val * (g * qL) := congrArg (t2.val * ·) hqL
          _ = g * (t2.val * qL) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    rwa [hr1, hr2] at h1
  have hr_eq : r1 = r2 := Fin.ext (by rwa [Nat.mod_eq_of_lt r1.isLt, Nat.mod_eq_of_lt r2.isLt] at hmodg)
  subst hr_eq
  have hcop : Nat.Coprime m (L / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have ht1_lt : t1.val < m := t1.isLt
  have ht2_lt : t2.val < m := t2.isLt
  have ht_eq : t1.val = t2.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvdK : K ∣ (t2.val - t1.val) * L := by
        have hmod' : r1.val + t1.val * L ≡ r1.val + t2.val * L [MOD K] := hmodK
        have hsub : K ∣ (r1.val + t2.val * L) - (r1.val + t1.val * L) :=
          (Nat.modEq_iff_dvd' (by gcongr)).mp hmod'
        have hrew : (r1.val + t2.val * L) - (r1.val + t1.val * L) = (t2.val - t1.val) * L := by
          rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        rwa [hrew] at hsub
      have hdvd_m : m ∣ (t2.val - t1.val) * (L / g) := by
        rcases hdvdK with ⟨c, hc⟩
        have hL : L = g * (L / g) := (Nat.mul_div_cancel' hgL).symm
        have hmul : g * ((t2.val - t1.val) * (L / g)) = g * (m * c) := by
          calc g * ((t2.val - t1.val) * (L / g)) = (t2.val - t1.val) * (g * (L / g)) := by ring
            _ = (t2.val - t1.val) * L := by rw [← hL]
            _ = K * c := hc
            _ = g * (m * c) := by rw [← hgm]; ring
        exact ⟨c, Nat.eq_of_mul_eq_mul_left hg_pos hmul⟩
      have hm_dvd : m ∣ t2.val - t1.val := hcop.dvd_of_dvd_mul_right hdvd_m
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm_dvd
      omega
    · have hdvdK : K ∣ (t1.val - t2.val) * L := by
        have hmod' : r1.val + t2.val * L ≡ r1.val + t1.val * L [MOD K] := hmodK.symm
        have hsub : K ∣ (r1.val + t1.val * L) - (r1.val + t2.val * L) :=
          (Nat.modEq_iff_dvd' (by gcongr)).mp hmod'
        have hrew : (r1.val + t1.val * L) - (r1.val + t2.val * L) = (t1.val - t2.val) * L := by
          rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        rwa [hrew] at hsub
      have hdvd_m : m ∣ (t1.val - t2.val) * (L / g) := by
        rcases hdvdK with ⟨c, hc⟩
        have hL : L = g * (L / g) := (Nat.mul_div_cancel' hgL).symm
        have hmul : g * ((t1.val - t2.val) * (L / g)) = g * (m * c) := by
          calc g * ((t1.val - t2.val) * (L / g)) = (t1.val - t2.val) * (g * (L / g)) := by ring
            _ = (t1.val - t2.val) * L := by rw [← hL]
            _ = K * c := hc
            _ = g * (m * c) := by rw [← hgm]; ring
        exact ⟨c, Nat.eq_of_mul_eq_mul_left hg_pos hmul⟩
      have hm_dvd : m ∣ t1.val - t2.val := hcop.dvd_of_dvd_mul_right hdvd_m
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm_dvd
      omega
  exact Prod.ext rfl (Fin.ext ht_eq)

/-- Each orbit `t ↦ karpOrbitMap hK (r, t)` wraps around to `r` after `m = K / gcd(K, L)` `L`-steps. -/
lemma karpOrbitMap_step {K L : ℕ} (hK : 0 < K) (r : Fin (Nat.gcd K L))
    (t : Fin (K / Nat.gcd K L)) :
    (⟨((karpOrbitMap (L := L) hK (r, t)).val + L) % K, Nat.mod_lt _ hK⟩ : Fin K) =
      karpOrbitMap (L := L) hK (r, finSuccMod (Nat.div_pos (Nat.le_of_dvd hK (Nat.gcd_dvd_left K L))
        (Nat.gcd_pos_of_pos_left L hK)) t) := by
  ext
  simp only [karpOrbitMap, finSuccMod, Nat.mod_add_mod]
  by_cases hlast : t.val + 1 = K / K.gcd L
  · rw [hlast, Nat.mod_self, zero_mul, add_zero]
    have hmL : (K / K.gcd L) * L = K * (L / K.gcd L) := by
      have h1 : K.gcd L * ((K / K.gcd L) * L) = K.gcd L * (K * (L / K.gcd L)) := by
        calc K.gcd L * ((K / K.gcd L) * L) = (K.gcd L * (K / K.gcd L)) * L := by ring
          _ = K * L := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left K L)]
          _ = K * (K.gcd L * (L / K.gcd L)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right K L)]
          _ = K.gcd L * (K * (L / K.gcd L)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left L hK) h1
    have hrew : r.val + t.val * L + L = r.val + K * (L / K.gcd L) := by
      calc r.val + t.val * L + L = r.val + (t.val + 1) * L := by ring
        _ = r.val + (K / K.gcd L) * L := by rw [hlast]
        _ = r.val + K * (L / K.gcd L) := by rw [hmL]
    rw [hrew, Nat.add_mul_mod_self_left]
  · have hlt : t.val + 1 < K / K.gcd L := by have := t.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    congr 1; ring

/-- Total `L`-step weight along orbit `r : Fin (gcd K L)`. -/
def karpOrbitWeight {K : ℕ} (C : OddCollatzCycle K) (L : ℕ) (r : Fin (Nat.gcd K L)) : ℕ :=
  ∑ t : Fin (K / Nat.gcd K L), lStepWeight C.hK C.a L (karpOrbitMap (L := L) C.hK (r, t))

/-- Exact sum of all `gcd(K, L)` closed `L`-step orbit weights equals `L * S`. -/
lemma sum_karpOrbitWeight {K : ℕ} (C : OddCollatzCycle K) (L : ℕ) :
    (∑ r : Fin (Nat.gcd K L), karpOrbitWeight C L r) = L * C.S := by
  unfold karpOrbitWeight
  rw [← Fintype.sum_prod_type']
  let e := Equiv.ofBijective (karpOrbitMap (K := K) (L := L) C.hK) (karpOrbitMap_bijective C.hK)
  have hcomp : (∑ rt : Fin (Nat.gcd K L) × Fin (K / Nat.gcd K L),
      lStepWeight C.hK C.a L (e rt)) = ∑ i : Fin K, lStepWeight C.hK C.a L i :=
    Equiv.sum_comp e (lStepWeight C.hK C.a L)
  change (∑ rt, lStepWeight C.hK C.a L (e rt)) = L * C.S
  rw [hcomp]
  unfold lStepWeight
  rw [Finset.sum_comm]
  have hshift : ∀ j : Fin L, (∑ i : Fin K, C.a ⟨(i.val + j.val) % K, Nat.mod_lt _ C.hK⟩) = C.S := by
    intro j
    let eShift : Fin K ≃ Fin K :=
      { toFun := fun i => ⟨(i.val + j.val) % K, Nat.mod_lt _ C.hK⟩
        invFun := fun i => ⟨(i.val + (K - j.val % K)) % K, Nat.mod_lt _ C.hK⟩
        left_inv := fun i => by
          ext
          simp only [Nat.mod_add_mod]
          have h1 : i.val + j.val + (K - j.val % K) = i.val + (j.val / K + 1) * K := by
            have hdiv : K * (j.val / K) + j.val % K = j.val := Nat.div_add_mod j.val K
            have hlt : j.val % K < K := Nat.mod_lt _ C.hK
            rw [show (j.val / K + 1) * K = K * (j.val / K) + K by ring]
            omega
          rw [h1, mul_comm (j.val / K + 1) K, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i => by
          ext
          simp only [Nat.mod_add_mod]
          have h1 : i.val + (K - j.val % K) + j.val = i.val + (j.val / K + 1) * K := by
            have hdiv : K * (j.val / K) + j.val % K = j.val := Nat.div_add_mod j.val K
            have hlt : j.val % K < K := Nat.mod_lt _ C.hK
            rw [show (j.val / K + 1) * K = K * (j.val / K) + K by ring]
            omega
          rw [h1, mul_comm (j.val / K + 1) K, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt] }
    exact Equiv.sum_comp eShift C.a
  simp_rw [hshift]
  simp [Finset.sum_const, smul_eq_mul]

/-- Helper: strict inequality of finite products of strictly positive natural numbers. -/
private lemma finset_prod_lt_prod_nat {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℕ)
    (hfg : ∀ x ∈ s, f x < g x) :
    (∏ x ∈ s, f x) < ∏ x ∈ s, g x := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hfg a (Finset.mem_insert_self a t)
    by_cases ht : t.Nonempty
    · have ht_lt : (∏ x ∈ t, f x) < ∏ x ∈ t, g x :=
        ih ht (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
      have hg_pos : 0 < ∏ x ∈ t, g x := Nat.zero_lt_of_lt ht_lt
      calc
        f a * ∏ x ∈ t, f x ≤ f a * ∏ x ∈ t, g x := Nat.mul_le_mul_left _ (le_of_lt ht_lt)
        _ < g a * ∏ x ∈ t, g x := Nat.mul_lt_mul_of_pos_right ha_lt hg_pos
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simpa using ha_lt

/-- **Theorem 4B — Universal Parity-Free `L`-Step Multiplicative Karp Upper-Mean Exclusion:**
If for some `L ≥ 1` every closed `L`-step orbit of an odd Collatz cycle `C` satisfies
`2 ^ (karpOrbitWeight C L r) ≤ 3 ^ (L * (K / gcd K L))` (no closed walk has geometric mean `> 3`),
then NO such odd Collatz cycle exists! (Works identically for EVEN and ODD `K`!) -/
theorem no_oddCollatzCycle_of_lStep_upper_bound {K L : ℕ} (hL : 0 < L)
    (C : OddCollatzCycle K)
    (hbound : ∀ r : Fin (Nat.gcd K L),
      2 ^ (karpOrbitWeight C L r) ≤ 3 ^ (L * (K / Nat.gcd K L))) :
    False := by
  have h3_lt_2 : 3 ^ K < 2 ^ C.S := (oddCollatzCycle_exact_identity C).2.1
  have hpow_lt : 3 ^ (L * K) < 2 ^ (L * C.S) := by
    rw [mul_comm L K, mul_comm L C.S, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h3_lt_2 hL.ne'
  have hprod_le : (∏ r : Fin (Nat.gcd K L), 2 ^ (karpOrbitWeight C L r)) ≤
      ∏ _r : Fin (Nat.gcd K L), 3 ^ (L * (K / Nat.gcd K L)) :=
    Finset.prod_le_prod (fun r _ => hbound r)
  rw [Finset.prod_pow_eq_pow_sum, sum_karpOrbitWeight C L, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul] at hprod_le
  have hexp : L * (K / Nat.gcd K L) * Nat.gcd K L = L * K := by
    rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left K L)]
  rw [hexp] at hprod_le
  omega

/-- **Theorem 4C — Universal Parity-Free `L`-Step Multiplicative Karp Lower-Mean Exclusion (Wave 250C Eq. 2.1):**
For ANY nontrivial odd Collatz cycle `C` (`1 < C.x 0`, hence `∀ i, 5 ≤ C.x i`, or general floor `M ≥ 1`),
if for some `L ≥ 1` every closed `L`-step orbit satisfies
`(3 * M + 1) ^ (L * m) < M ^ (L * m) * 2 ^ (karpOrbitWeight C L r)` (where `m = K / gcd K L`),
then NO such odd Collatz cycle exists! (Log-free pure integer arithmetic; works for BOTH even and odd `K`!) -/
theorem no_oddCollatzCycle_of_lStep_lower_bound {K L M : ℕ} (_hL : 0 < L) (hM : 0 < M)
    (C : OddCollatzCycle K) (hfloor : ∀ i : Fin K, M ≤ C.x i)
    (hbound : ∀ r : Fin (Nat.gcd K L),
      (3 * M + 1) ^ (L * (K / Nat.gcd K L)) <
        M ^ (L * (K / Nat.gcd K L)) * 2 ^ (karpOrbitWeight C L r)) :
    False := by
  have hub : M ^ K * 2 ^ C.S ≤ (3 * M + 1) ^ K := oddCollatzCycle_upper_bound C hM hfloor
  have hub_L : M ^ (L * K) * 2 ^ (L * C.S) ≤ (3 * M + 1) ^ (L * K) := by
    calc M ^ (L * K) * 2 ^ (L * C.S)
      = (M ^ K * 2 ^ C.S) ^ L := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K L, mul_comm C.S L]
      _ ≤ ((3 * M + 1) ^ K) ^ L := Nat.pow_le_pow_left hub L
      _ = (3 * M + 1) ^ (L * K) := by rw [← pow_mul, mul_comm K L]
  have hg_pos : 0 < Nat.gcd K L := Nat.gcd_pos_of_pos_left L C.hK
  have hprod_lt :
      (∏ _r : Fin (Nat.gcd K L), (3 * M + 1) ^ (L * (K / Nat.gcd K L))) <
      ∏ r : Fin (Nat.gcd K L), (M ^ (L * (K / Nat.gcd K L)) * 2 ^ (karpOrbitWeight C L r)) :=
    finset_prod_lt_prod_nat Finset.univ ⟨⟨0, hg_pos⟩, Finset.mem_univ _⟩ _ _ (fun r _ => hbound r)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_karpOrbitWeight C L,
      ← pow_mul, ← pow_mul] at hprod_lt
  have hexp : L * (K / Nat.gcd K L) * Nat.gcd K L = L * K := by
    rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left K L)]
  rw [hexp] at hprod_lt
  omega

/-- Direct corollary for any nontrivial odd Collatz cycle (`1 < C.x 0`, automatic floor `M = 5`):
if every closed `L`-step orbit satisfies `16 ^ (L * m) < 5 ^ (L * m) * 2 ^ W`, no nontrivial cycle exists. -/
theorem no_nontrivial_oddCollatzCycle_of_lStep_lower_bound {K L : ℕ} (hL : 0 < L)
    (C : OddCollatzCycle K) (hnt : 1 < C.x ⟨0, C.hK⟩)
    (hbound : ∀ r : Fin (Nat.gcd K L),
      16 ^ (L * (K / Nat.gcd K L)) <
        5 ^ (L * (K / Nat.gcd K L)) * 2 ^ (karpOrbitWeight C L r)) :
    False :=
  no_oddCollatzCycle_of_lStep_lower_bound hL (by decide) C (oddCollatzCycle_ge_five C hnt) hbound

end FrozenCollatzCycleBridge

/-! ## Axiom Verification Block (All Crown-Jewel Public Theorems) -/

#print axioms transferMat_polar_factorization
#print axioms transferMat_gram_left_conjugate
#print axioms transferMat_gram_right_conjugate
#print axioms trace_gram_pow_eq_normalFactor
#print axioms transferMat_girth10_relator_identity
#print axioms orbitDFT_conj_normalFactor
#print axioms det_transferMat
#print axioms norm_det_transferMat
#print axioms trace_gram_pow_closed_form
#print axioms trace_gram_pow_binomial_exact
#print axioms transferMat_strict_contraction_on_units
#print axioms two_dvd_orderThree_iff_neg_one_mem
#print axioms ker_transferMat_one_zero_coord
#print axioms det_transferMat_one_eq_zero_iff
#print axioms finrank_ker_transferMat_one
#print axioms ker_transferMat_one_ne_bot_iff
#print axioms ker_transferMat_one_eq_bot_and_isUnit_det
#print axioms GInf.act_faithful
#print axioms GInf_metabelian
#print axioms relator10_commutator_eq_one
#print axioms relator10_properties
#print axioms no_relator_of_length_le_nine
#print axioms exact_girth_ten_GInf
#print axioms syrQ_lt_three_pow
#print axioms syrQ_injective_of_length_weight
#print axioms syrQ_mod_injective
#print axioms threeAdicSum_injective_strictMono
#print axioms threeAdicSum_injective_antitone
#print axioms frozen_collatz_orbit_affine_identity
#print axioms oddCollatzCycle_exact_identity
#print axioms oddCollatzCycle_ge_five
#print axioms oddCollatzCycle_upper_bound
#print axioms oddCollatzCycle_nontrivial_upper_bound
#print axioms no_oddCollatzCycle_of_lStep_upper_bound
#print axioms no_oddCollatzCycle_of_lStep_lower_bound
#print axioms no_nontrivial_oddCollatzCycle_of_lStep_lower_bound

end Collatz.Wave254.TransferMatrixPolarAndGirth10Algebra
