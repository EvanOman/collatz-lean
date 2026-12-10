import Collatz.Theory.SharperThreeLogBaker
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Theory Track T18: Sharper 3D Zero Estimate (`n³ H → n² H`) and Feldman Binomial Normalization

For `Λ = m log 2 + log e - k log 3 - log d` with `m < 2^n`, `1 ≤ d, e ≤ 2^H`, `H ≥ 4`:
* T15/T16 proved `|Λ| ≥ 2^(-42000000 n⁸ H³)` (first admissible `n = 1740` / `295`).
* T17 proved `|Λ| ≥ 2^(-63600000 n³ H)` (first admissible `n = 128`).
* This module replaces both the planar eliminant zero estimate and the monomial row basis:
  1. **Feldman binomial basis** `Δ(z; k) = ∏_{j=1}^k (z + j) / k!`: exact integrality on `ℤ`,
     exact Chu–Vandermonde shift expansion, `lcm(1..k)^r` denominator clearing for all Hasse
     derivatives (connected to T8's `3^k` and T14's `2.85^k`), Cauchy/majorant bounds, and
     row-factorial cancellation in the fibered Schwarz lemma (eliminating T17's `p ≈ 2n/3`
     radius penalty).
  2. **Tri-homogeneous 3D Bézout zero estimate on `𝔾ₐ² × 𝔾ₘ`** (`ℙ¹ × ℙ¹ × ℙ¹`): working
     directly in `S = ℚ[X₀, X₁, Y₀, Y₁, Z₀, Z₁]` with three-sumset ideals `I₀ ⊆ I₁ ⊆ I₂` and
     exact finite-difference Hilbert-dimension telescoping (`qDim`), eliminating T15/T17's `L × L`
     eliminant degree blowup (`L² K² → 6 K₁ K₂ L`) and dropping a full power of `n`.
  3. **Upgraded unconditional 3-log Baker theorem:**
     `E₁₈(n, H) = 1,980,000 n² H`, level `A₁₈(n, H) = 7,728,400 n H²`,
     first admissible `n = 76` at `H = 4` (`E₁₈(76, 4) = 2^35.41`, `> 4100×` sharper than T17
     at `(128, 4)` and `> 9400×` sharper at `(295, 4)`), cap-free and all-`m` forms, plus the
     honest floor-gap walls (`t18_bit_loss_wall`, `t18_gap_to_floor`).
-/

namespace Collatz.Theory.SharperZeroEstimateAndFeldman

open Finset Polynomial
open Collatz.Theory.SharperThreeLogBaker
open Collatz.Theory.SymmetricPadeAndThreeVarDet
open Collatz.Theory.ThreeLogZeroEstimateAndBaker
open Collatz.Theory.ChebyshevAndSharpPade
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.PrimeCancellationPadeAndPairWall

/-! ## Section 1: Feldman binomial polynomials and `lcm(1..k)^r` clearing -/

section FeldmanAPI

/-- The shifted binomial (Feldman) polynomial `Δ(X; k) = ∏_{j=1}^k (X + j) / k!` in `ℚ[X]`. -/
noncomputable def feldmanPoly (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ j ∈ Icc 1 k, (X + C (j : ℚ))

/-- Real-valued Feldman polynomial `Δ(z; k) = (∏_{j=1}^k (z + j)) / k!`. -/
noncomputable def feldmanEval (k : ℕ) (z : ℝ) : ℝ :=
  (∏ j ∈ Icc 1 k, (z + (j : ℝ))) / (k.factorial : ℝ)

/-- Auxiliary rising-from-zero binomial polynomial `X (X + 1) ··· (X + j - 1) / j!` (`1` at `0`). -/
noncomputable def fallingRisingPoly : ℕ → ℚ[X]
  | 0 => 1
  | j + 1 => C (((j + 1).factorial : ℚ)⁻¹) * (X * ∏ i ∈ Icc 1 j, (X + C (i : ℚ)))

theorem feldmanPoly_zero : feldmanPoly 0 = 1 := by
  simp [feldmanPoly]

theorem feldmanPoly_succ (k : ℕ) :
    feldmanPoly (k + 1) = C (((k + 1 : ℕ) : ℚ)⁻¹) * (feldmanPoly k * (X + C ((k + 1 : ℕ) : ℚ))) := by
  simp only [feldmanPoly]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.factorial_succ, Nat.cast_mul,
    mul_inv, map_mul]
  ring

theorem feldmanEval_zero (z : ℝ) : feldmanEval 0 z = 1 := by
  simp [feldmanEval]

theorem feldmanEval_succ (k : ℕ) (z : ℝ) :
    feldmanEval (k + 1) z = feldmanEval k z * (z + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  simp only [feldmanEval]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.factorial_succ, Nat.cast_mul]
  ring

theorem feldmanPoly_eval_rat (k : ℕ) (z : ℚ) :
    (feldmanPoly k).eval z = (∏ j ∈ Icc 1 k, (z + (j : ℚ))) / (k.factorial : ℚ) := by
  simp only [feldmanPoly, eval_mul, eval_C, eval_prod, eval_add, eval_X, div_eq_inv_mul]

theorem feldmanPoly_eval_cast (k : ℕ) (z : ℚ) :
    (((feldmanPoly k).eval z : ℚ) : ℝ) = feldmanEval k (z : ℝ) := by
  rw [feldmanPoly_eval_rat, feldmanEval]
  push_cast
  rfl

theorem feldmanPoly_eval_real (k : ℕ) (z : ℝ) :
    ((feldmanPoly k).map (algebraMap ℚ ℝ)).eval z = feldmanEval k z := by
  simp only [feldmanPoly, feldmanEval, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.map_add, Polynomial.map_X, eval_mul, eval_C, eval_prod, eval_add, eval_X,
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]

/-- The degree of `feldmanPoly k` is exactly `k`. -/
theorem feldmanPoly_natDegree (k : ℕ) : (feldmanPoly k).natDegree = k := by
  induction k with
  | zero => simp [feldmanPoly_zero]
  | succ k ih =>
    rw [feldmanPoly_succ]
    have hc : ((k + 1 : ℕ) : ℚ)⁻¹ ≠ 0 := by positivity
    have hfk : feldmanPoly k ≠ 0 := by
      intro h0
      have h1 : (feldmanPoly k).eval 0 = 0 := by rw [h0, eval_zero]
      rw [feldmanPoly_eval_rat] at h1
      have hprod : ∏ j ∈ Icc 1 k, ((0 : ℚ) + (j : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => by
          have := (mem_Icc.mp hj).1
          positivity
      exact div_ne_zero hprod (by positivity) h1
    have hlin : (X + C ((k + 1 : ℕ) : ℚ) : ℚ[X]) ≠ 0 :=
      (monic_X_add_C ((k + 1 : ℕ) : ℚ)).ne_zero
    rw [natDegree_C_mul hc, natDegree_mul hfk hlin, ih, natDegree_X_add_C]

/-- The leading coefficient of `feldmanPoly k` is `1 / k!`. -/
theorem feldmanPoly_leadingCoeff (k : ℕ) :
    (feldmanPoly k).leadingCoeff = ((k.factorial : ℚ)⁻¹) := by
  induction k with
  | zero => simp [feldmanPoly_zero]
  | succ k ih =>
    rw [feldmanPoly_succ, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, ih,
      (monic_X_add_C ((k + 1 : ℕ) : ℚ)).leadingCoeff,
      mul_one, Nat.factorial_succ, Nat.cast_mul, mul_inv]

/-- Every coefficient of `feldmanPoly k` in the monomial basis is nonnegative. -/
theorem feldmanPoly_coeff_nonneg (k j : ℕ) : 0 ≤ (feldmanPoly k).coeff j := by
  induction k generalizing j with
  | zero =>
    rw [feldmanPoly_zero, coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [feldmanPoly_succ, coeff_C_mul]
    refine mul_nonneg (by positivity) ?_
    rw [mul_add, coeff_add, coeff_mul_C]
    refine add_nonneg ?_ (mul_nonneg (ih j) (by positivity))
    cases j with
    | zero => simp
    | succ j => rw [coeff_mul_X]; exact ih j

/-- At any natural number `n`, `Δ(n; k) = Nat.choose (n + k) k`. -/
theorem feldman_eval_nat_eq_choose (k n : ℕ) :
    (feldmanPoly k).eval (n : ℚ) = (((n + k).choose k : ℕ) : ℚ) := by
  rw [feldmanPoly_eval_rat]
  have hprod : ∏ j ∈ Icc 1 k, ((n : ℚ) + (j : ℚ)) = ((Nat.ascFactorial (n + 1) k : ℕ) : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.ascFactorial_succ, Nat.cast_mul]
      push_cast
      ring
  rw [hprod, div_eq_iff (by positivity : (k.factorial : ℚ) ≠ 0)]
  have hch : (n + k).choose k * k.factorial = (n + 1).ascFactorial k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
    rw [Nat.add_sub_cancel] at h1
    have h2 : ∀ k', n.factorial * (n + 1).ascFactorial k' = (n + k').factorial := by
      intro k'
      induction k' with
      | zero => simp
      | succ k' ih =>
        rw [Nat.ascFactorial_succ, ← mul_assoc, mul_comm n.factorial, mul_assoc, ih,
          show n + 1 + k' = n + k' + 1 by omega, show n + (k' + 1) = (n + k') + 1 by omega,
          Nat.factorial_succ]
    have h3 : n.factorial * ((n + k).choose k * k.factorial) =
        n.factorial * (n + 1).ascFactorial k := by
      rw [h2 k]; linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) h3
  exact_mod_cast hch.symm

/-- **Exact integrality of `Δ(z; k)` at every integer `z ∈ ℤ`.** -/
theorem feldman_eval_int_mem_int (k : ℕ) (z : ℤ) :
    ∃ m : ℤ, (feldmanPoly k).eval (z : ℚ) = (m : ℚ) := by
  by_cases h0 : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨((n + k).choose k : ℤ), by simpa using feldman_eval_nat_eq_choose k n⟩
  · push Not at h0
    by_cases h1 : -(k : ℤ) ≤ z
    · refine ⟨0, ?_⟩
      rw [feldmanPoly_eval_rat]
      have hmem : z.natAbs ∈ Icc 1 k := by
        rw [mem_Icc]
        omega
      have hz0 : (z : ℚ) + ((z.natAbs : ℕ) : ℚ) = 0 := by
        have hzi : z + (z.natAbs : ℤ) = 0 := by omega
        calc (z : ℚ) + ((z.natAbs : ℕ) : ℚ)
            = ((z + (z.natAbs : ℤ) : ℤ) : ℚ) := by rw [Int.cast_add, Int.cast_natCast]
          _ = 0 := by rw [hzi, Int.cast_zero]
      rw [Finset.prod_eq_zero hmem hz0, zero_div, Int.cast_zero]
    · push Not at h1
      set n : ℕ := (-z - (k : ℤ) - 1).toNat
      have hn : z = -((n + k + 1 : ℕ) : ℤ) := by omega
      have hprod : ∏ j ∈ Icc 1 k, ((z : ℚ) + (j : ℚ)) =
          ((-1 : ℚ) ^ k) * ∏ j ∈ Icc 1 k, ((n : ℚ) + (j : ℚ)) := by
        have hbij : ∏ j ∈ Icc 1 k, ((z : ℚ) + (j : ℚ)) =
            ∏ j ∈ Icc 1 k, -(((n : ℚ) + ((k + 1 - j : ℕ) : ℚ))) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjk : j ≤ k := (mem_Icc.mp hj).2
          rw [hn]
          push_cast
          have hsub : ((k + 1 - j : ℕ) : ℚ) = (k : ℚ) + 1 - (j : ℚ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hsub]
          ring
        rw [hbij, Finset.prod_neg, show (Icc 1 k).card = k by simp]
        congr 1
        refine Finset.prod_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
        · intro j hj; rw [mem_Icc] at hj; exact ⟨k + 1 - j, mem_Icc.mpr (by omega), by omega⟩
        · intro j _; rfl
      refine ⟨(-1 : ℤ) ^ k * ((n + k).choose k : ℤ), ?_⟩
      rw [feldmanPoly_eval_rat, hprod, mul_div_assoc, ← feldmanPoly_eval_rat,
        feldman_eval_nat_eq_choose]
      push_cast
      ring

/-- Tight archimedean size bound `|Δ(z; k)| ≤ (|z| + k)^k / k!`. -/
theorem feldman_eval_abs_le (k : ℕ) (z : ℝ) :
    |feldmanEval k z| ≤ (|z| + (k : ℝ)) ^ k / (k.factorial : ℝ) := by
  rw [feldmanEval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k.factorial)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.abs_prod]
  calc ∏ j ∈ Icc 1 k, |z + (j : ℝ)|
      ≤ ∏ _j ∈ Icc 1 k, (|z| + (k : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
        have hjk : (j : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hj).2
        calc |z + (j : ℝ)| ≤ |z| + |(j : ℝ)| := abs_add_le _ _
          _ = |z| + (j : ℝ) := by rw [abs_of_nonneg (show (0 : ℝ) ≤ j from Nat.cast_nonneg j)]
          _ ≤ |z| + (k : ℝ) := by linarith
    _ = (|z| + (k : ℝ)) ^ k := by rw [Finset.prod_const, show (Icc 1 k).card = k by simp]

/-- For integers `z ∈ ℤ`, `|Δ(z; k)| ≤ 2^(|z| + k)`. -/
theorem feldman_eval_int_abs_le_two_pow (k : ℕ) (z : ℤ) :
    |(((feldmanPoly k).eval (z : ℚ) : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (z.natAbs + k) := by
  by_cases h0 : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hev : (feldmanPoly k).eval ((n : ℤ) : ℚ) = (((n + k).choose k : ℕ) : ℚ) := by
      simpa using feldman_eval_nat_eq_choose k n
    rw [hev]
    have hch : (n + k).choose k ≤ 2 ^ (n + k) := Nat.choose_le_two_pow (n + k) k
    rw [Int.natAbs_natCast, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg ((n + k).choose k))]
    exact_mod_cast hch
  · push Not at h0
    by_cases h1 : -(k : ℤ) ≤ z
    · rw [feldmanPoly_eval_cast, feldmanEval]
      have hmem : z.natAbs ∈ Icc 1 k := by rw [mem_Icc]; omega
      have hz0 : ((z : ℚ) : ℝ) + ((z.natAbs : ℕ) : ℝ) = 0 := by
        have hzi : z + (z.natAbs : ℤ) = 0 := by omega
        calc ((z : ℚ) : ℝ) + ((z.natAbs : ℕ) : ℝ)
            = ((z + (z.natAbs : ℤ) : ℤ) : ℝ) := by rw [Int.cast_add, Int.cast_natCast, Rat.cast_intCast]
          _ = 0 := by rw [hzi, Int.cast_zero]
      rw [Finset.prod_eq_zero hmem hz0, zero_div, abs_zero]
      positivity
    · push Not at h1
      set n : ℕ := (-z - (k : ℤ) - 1).toNat
      have hnk : n + k ≤ z.natAbs + k := by omega
      have hprod : |feldmanEval k (z : ℝ)| = (((n + k).choose k : ℕ) : ℝ) := by
        have hn : z = -((n + k + 1 : ℕ) : ℤ) := by omega
        have hp : ∏ j ∈ Icc 1 k, ((z : ℝ) + (j : ℝ)) =
            ((-1 : ℝ) ^ k) * ∏ j ∈ Icc 1 k, ((n : ℝ) + (j : ℝ)) := by
          have hbij : ∏ j ∈ Icc 1 k, ((z : ℝ) + (j : ℝ)) =
              ∏ j ∈ Icc 1 k, -(((n : ℝ) + ((k + 1 - j : ℕ) : ℝ))) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hjk : j ≤ k := (mem_Icc.mp hj).2
            rw [hn]
            push_cast
            have hsub : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hsub]; ring
          rw [hbij, Finset.prod_neg, show (Icc 1 k).card = k by simp]
          congr 1
          refine Finset.prod_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_Icc] at hj ⊢; omega
          · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
          · intro j hj; rw [mem_Icc] at hj; exact ⟨k + 1 - j, mem_Icc.mpr (by omega), by omega⟩
          · intro j _; rfl
        rw [feldmanEval, hp, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hch := feldmanPoly_eval_cast k (n : ℚ)
        rw [feldman_eval_nat_eq_choose] at hch
        simp only [Rat.cast_natCast] at hch
        rw [← feldmanEval, ← hch, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [feldmanPoly_eval_cast, Rat.cast_intCast, hprod]
      have hch : (n + k).choose k ≤ 2 ^ (z.natAbs + k) :=
        (Nat.choose_le_two_pow (n + k) k).trans (Nat.pow_le_pow_right (by norm_num) hnk)
      exact_mod_cast hch

/-- **Feldman majorant bound via `x^a / a! ≤ exp x`:** for `a ≤ K`, `1 ≤ K`, `0 ≤ R`,
`Δ(R; a) ≤ (2 (R + K) / K)^a · exp(K / 2)`. Cancels `a!` completely in row products. -/
theorem feldman_majorant_bound {a K : ℕ} (ha : a ≤ K) (hK : 1 ≤ K) {R : ℝ} (hR : 0 ≤ R) :
    feldmanEval a R ≤ (2 * (R + (K : ℝ)) / (K : ℝ)) ^ a * Real.exp ((K : ℝ) / 2) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : feldmanEval a R ≤ (R + (K : ℝ)) ^ a / (a.factorial : ℝ) := by
    have hnonneg : 0 ≤ feldmanEval a R := by
      rw [feldmanEval]
      exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
    calc feldmanEval a R = |feldmanEval a R| := (abs_of_nonneg hnonneg).symm
      _ ≤ (|R| + (a : ℝ)) ^ a / (a.factorial : ℝ) := feldman_eval_abs_le a R
      _ ≤ (R + (K : ℝ)) ^ a / (a.factorial : ℝ) := by
        rw [abs_of_nonneg hR]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by gcongr) a
  have hexp : ((K : ℝ) / 2) ^ a / (a.factorial : ℝ) ≤ Real.exp ((K : ℝ) / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) / 2) (a + 1)
    exact le_trans (Finset.single_le_sum
      (f := fun i => ((K : ℝ) / 2) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self a))) hsum
  have hsplit : (R + (K : ℝ)) ^ a / (a.factorial : ℝ) =
      (2 * (R + (K : ℝ)) / (K : ℝ)) ^ a * (((K : ℝ) / 2) ^ a / (a.factorial : ℝ)) := by
    have hbase : R + (K : ℝ) = (2 * (R + (K : ℝ)) / (K : ℝ)) * ((K : ℝ) / 2) := by
      have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
      have h20 : (2 : ℝ) ≠ 0 := by norm_num
      field_simp [hK0, h20]
    calc (R + (K : ℝ)) ^ a / (a.factorial : ℝ)
        = ((2 * (R + (K : ℝ)) / (K : ℝ)) * ((K : ℝ) / 2)) ^ a / (a.factorial : ℝ) := by
            rw [← hbase]
      _ = (2 * (R + (K : ℝ)) / (K : ℝ)) ^ a * (((K : ℝ) / 2) ^ a / (a.factorial : ℝ)) := by
            rw [mul_pow, mul_div_assoc]
  rw [hsplit] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private theorem fallingRisingPoly_succ_eq (j : ℕ) :
    fallingRisingPoly (j + 1) =
      C (((j + 1 : ℕ) : ℚ)⁻¹) * (fallingRisingPoly j * (X + C (j : ℚ))) := by
  cases j with
  | zero =>
    simp [fallingRisingPoly]
  | succ j =>
    simp only [fallingRisingPoly]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1), Nat.factorial_succ, Nat.cast_mul,
      mul_inv, map_mul]
    ring

/-- **Chu–Vandermonde shift identity for Feldman polynomials:**
`Δ(X + z; k) = ∑_{j=0}^k Δ(z; k - j) · X(X + 1)···(X + j - 1) / j!`. -/
theorem feldman_chu_vandermonde (k : ℕ) (z : ℚ) :
    (feldmanPoly k).comp (X + C z) =
      ∑ j ∈ range (k + 1), C ((feldmanPoly (k - j)).eval z) * fallingRisingPoly j := by
  induction k with
  | zero =>
    simp [feldmanPoly_zero, fallingRisingPoly]
  | succ k ih =>
    rw [feldmanPoly_succ, mul_comp, mul_comp, C_comp, add_comp, X_comp, C_comp, ih]
    -- Multiply out `(X + z + k + 1) = (z + (k + 1 - j)) + (X + j)` inside each term!
    have hstep :
        (∑ j ∈ range (k + 1), C ((feldmanPoly (k - j)).eval z) * fallingRisingPoly j) *
            (X + C z + C ((k + 1 : ℕ) : ℚ)) =
          ∑ j ∈ range (k + 1),
            (C ((feldmanPoly (k - j)).eval z * (z + ((k + 1 - j : ℕ) : ℚ))) * fallingRisingPoly j +
              C ((feldmanPoly (k - j)).eval z) * (fallingRisingPoly j * (X + C (j : ℚ)))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdecomp : X + C z + C ((k + 1 : ℕ) : ℚ) =
          C (z + ((k + 1 - j : ℕ) : ℚ)) + (X + C (j : ℚ)) := by
        have hq : ((k + 1 : ℕ) : ℚ) = ((k + 1 - j : ℕ) : ℚ) + (j : ℚ) := by
          rw [Nat.cast_sub (by omega)]; ring
        rw [hq, map_add, map_add]
        ring
      rw [hdecomp, mul_add, map_mul]
      ring
    rw [hstep, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    -- Rewrite the first sum using `(k - j + 1) * Δ(z; k + 1 - j) = Δ(z; k - j) * (z + k + 1 - j)`
    have h1 : ∀ j ∈ range (k + 1),
        C ((feldmanPoly (k - j)).eval z * (z + ((k + 1 - j : ℕ) : ℚ))) =
          C (((k + 1 - j : ℕ) : ℚ) * (feldmanPoly (k + 1 - j)).eval z) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hkj : k + 1 - j = (k - j) + 1 := by omega
      rw [hkj, feldmanPoly_succ]
      simp only [eval_mul, eval_C, eval_add, eval_X]
      congr 1
      have hne : (((k - j + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      field_simp
    -- Rewrite the second sum using `(j + 1) * fallingRisingPoly (j + 1) = fallingRisingPoly j * (X + j)`
    have h2 : ∀ j ∈ range (k + 1),
        fallingRisingPoly j * (X + C (j : ℚ)) =
          C (((j + 1 : ℕ) : ℚ)) * fallingRisingPoly (j + 1) := by
      intro j _
      rw [fallingRisingPoly_succ_eq]
      have hne : (((j + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
    have hs1 : ∑ j ∈ range (k + 1),
          C (((k + 1 : ℕ) : ℚ)⁻¹) *
            (C ((feldmanPoly (k - j)).eval z * (z + ((k + 1 - j : ℕ) : ℚ))) *
              fallingRisingPoly j) =
        ∑ j ∈ range (k + 2),
          C (((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 - j : ℕ) : ℚ) * (feldmanPoly (k + 1 - j)).eval z) *
            fallingRisingPoly j := by
      symm
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, map_zero,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h1 j hj, map_mul, map_mul, map_mul]
      ring
    have hs2 : ∑ j ∈ range (k + 1),
          C (((k + 1 : ℕ) : ℚ)⁻¹) *
            (C ((feldmanPoly (k - j)).eval z) * (fallingRisingPoly j * (X + C (j : ℚ)))) =
        ∑ j ∈ range (k + 2),
          C (((k + 1 : ℕ) : ℚ)⁻¹ * (j : ℚ) * (feldmanPoly (k + 1 - j)).eval z) *
            fallingRisingPoly j := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, add_zero, Nat.succ_sub_succ_eq_sub]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h2 j hj, map_mul, map_mul]
      ring
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hne : (((k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    rw [← add_mul, ← map_add]
    congr 2
    have hsum : (((k + 1 - j : ℕ) : ℚ)) + (j : ℚ) = ((k + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hjk]; ring
    calc ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 - j : ℕ) : ℚ) * (feldmanPoly (k + 1 - j)).eval z +
          ((k + 1 : ℕ) : ℚ)⁻¹ * (j : ℚ) * (feldmanPoly (k + 1 - j)).eval z
        = ((k + 1 : ℕ) : ℚ)⁻¹ * (((k + 1 - j : ℕ) : ℚ) + (j : ℚ)) *
            (feldmanPoly (k + 1 - j)).eval z := by ring
      _ = ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ) * (feldmanPoly (k + 1 - j)).eval z := by
            rw [hsum]
      _ = (feldmanPoly (k + 1 - j)).eval z := by rw [inv_mul_cancel₀ hne, one_mul]

private theorem coeff_comp_C_mul_X (p : ℚ[X]) (c : ℚ) (r : ℕ) :
    (p.comp (C c * X)).coeff r = c ^ r * p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
      coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 <;> try omega
    · subst h1; ring
    · ring

private theorem dvd_lcmUpto_of_pos {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    d ∣ Nat.lcmUpto k :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hd, hdk⟩)

private theorem factorial_eq_prod_Icc (j : ℕ) : j.factorial = ∏ i ∈ Icc 1 j, i := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih, Nat.factorial_succ, mul_comm]

private theorem fallingRisingPoly_lcm_int {k j : ℕ} (hj : j ≤ k) (r : ℕ) :
    ∃ m : ℤ, ((Nat.lcmUpto k : ℚ) ^ r) * (fallingRisingPoly j).coeff r = (m : ℚ) := by
  cases j with
  | zero =>
    simp only [fallingRisingPoly, coeff_one]
    split_ifs with hr
    · subst hr; exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ j =>
    set L : ℕ := Nat.lcmUpto k
    have hj_dvd : j + 1 ∣ L := dvd_lcmUpto_of_pos (by omega) hj
    have hcomp : (fallingRisingPoly (j + 1)).comp (C (L : ℚ) * X) =
        (C ((L / (j + 1) : ℕ) : ℤ) * X *
          ∏ i ∈ Icc 1 j, (1 + C ((L / i : ℕ) : ℤ) * X)).map (Int.castRingHom ℚ) := by
      have hfactor : fallingRisingPoly (j + 1) =
          C (((j + 1 : ℕ) : ℚ)⁻¹) * X *
            ∏ i ∈ Icc 1 j, (1 + C ((i : ℚ)⁻¹) * X) := by
        simp only [fallingRisingPoly]
        have hfact : (((j + 1).factorial : ℚ)) = ((j + 1 : ℕ) : ℚ) * ∏ i ∈ Icc 1 j, (i : ℚ) := by
          rw [Nat.factorial_succ, factorial_eq_prod_Icc j]
          push_cast
          rfl
        rw [hfact, mul_inv, map_mul]
        have hprod_eq : ∏ i ∈ Icc 1 j, (X + C (i : ℚ)) =
            C (∏ i ∈ Icc 1 j, (i : ℚ)) * ∏ i ∈ Icc 1 j, (1 + C ((i : ℚ)⁻¹) * X) := by
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hi0 : (i : ℚ) ≠ 0 := by have := (mem_Icc.mp hi).1; positivity
          rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hi0, map_one, one_mul,
            add_comm]
        rw [hprod_eq]
        have hprod0 : (∏ i ∈ Icc 1 j, (i : ℚ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi => by have := (mem_Icc.mp hi).1; positivity
        have hinv : C ((∏ i ∈ Icc 1 j, (i : ℚ))⁻¹) * C (∏ i ∈ Icc 1 j, (i : ℚ)) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hprod0, map_one]
        calc C (((j + 1 : ℕ) : ℚ)⁻¹) * C ((∏ i ∈ Icc 1 j, (i : ℚ))⁻¹) *
              (X * (C (∏ i ∈ Icc 1 j, (i : ℚ)) * ∏ i ∈ Icc 1 j, (1 + C ((i : ℚ)⁻¹) * X)))
            = C (((j + 1 : ℕ) : ℚ)⁻¹) * X *
                (C ((∏ i ∈ Icc 1 j, (i : ℚ))⁻¹) * C (∏ i ∈ Icc 1 j, (i : ℚ))) *
                ∏ i ∈ Icc 1 j, (1 + C ((i : ℚ)⁻¹) * X) := by ring
          _ = C (((j + 1 : ℕ) : ℚ)⁻¹) * X * ∏ i ∈ Icc 1 j, (1 + C ((i : ℚ)⁻¹) * X) := by
                rw [hinv, mul_one]
      rw [hfactor]
      have hdiv (d : ℕ) (hd0 : d ≠ 0) (hd : d ∣ L) :
          ((d : ℚ)⁻¹) * (L : ℚ) = ((L / d : ℕ) : ℚ) := by
        have h1 : d * (L / d) = L := Nat.mul_div_cancel' hd
        have h2 : (d : ℚ) * ((L / d : ℕ) : ℚ) = (L : ℚ) := by exact_mod_cast h1
        have hdq : (d : ℚ) ≠ 0 := by positivity
        field_simp [hdq]
        linarith
      rw [mul_comp, mul_comp, C_comp, X_comp, Polynomial.prod_comp,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_prod, eq_intCast, Int.cast_natCast]
      have hc1 : C (((j + 1 : ℕ) : ℚ)⁻¹) * (C (L : ℚ) * X) = C (((L / (j + 1) : ℕ) : ℚ)) * X := by
        rw [← mul_assoc, ← map_mul, hdiv (j + 1) (by omega) hj_dvd]
      rw [hc1]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
      have hik : i ≤ k := by have := (mem_Icc.mp hi).2; omega
      have hidvd : i ∣ L := dvd_lcmUpto_of_pos hi1 hik
      rw [add_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul,
        hdiv i (by omega) hidvd, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, eq_intCast, Int.cast_natCast]
    let Q : ℤ[X] := C ((L / (j + 1) : ℕ) : ℤ) * X *
      ∏ i ∈ Icc 1 j, (1 + C ((L / i : ℕ) : ℤ) * X)
    refine ⟨Q.coeff r, ?_⟩
    rw [← coeff_comp_C_mul_X, hcomp, coeff_map, eq_intCast]

/-- **Exact `lcm(1..k)^r` denominator clearing for Hasse derivatives of Feldman polynomials:**
For all `k, r : ℕ` and all `z : ℤ`, `lcm(1..k)^r · ((1/r!) Δ^{(r)}(z; k)) ∈ ℤ`. -/
theorem feldman_lcm_clear_den (k r : ℕ) (z : ℤ) :
    ∃ m : ℤ, ((Nat.lcmUpto k : ℚ) ^ r) * (Polynomial.taylor (z : ℚ) (feldmanPoly k)).coeff r =
      (m : ℚ) := by
  have htay : Polynomial.taylor (z : ℚ) (feldmanPoly k) = (feldmanPoly k).comp (X + C (z : ℚ)) := by
    rw [Polynomial.taylor_apply]
  rw [htay, feldman_chu_vandermonde, finsetSum_coeff, Finset.mul_sum]
  have hterm : ∀ j ∈ range (k + 1), ∃ m : ℤ,
      ((Nat.lcmUpto k : ℚ) ^ r) *
        (C ((feldmanPoly (k - j)).eval (z : ℚ)) * fallingRisingPoly j).coeff r = (m : ℚ) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    obtain ⟨a, ha⟩ := feldman_eval_int_mem_int (k - j) z
    obtain ⟨b, hb⟩ := fallingRisingPoly_lcm_int hjk r
    refine ⟨a * b, ?_⟩
    rw [coeff_C_mul, ha, Int.cast_mul, ← hb]
    ring
  choose f hf using hterm
  refine ⟨∑ j ∈ (range (k + 1)).attach, f j.1 j.2, ?_⟩
  rw [← Finset.sum_attach (range (k + 1)), Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => hf j.1 j.2

/-- Clearing denominator upper bound via T8's `Nat.lcmUpto k ≤ 3^k`. -/
theorem feldman_lcm_clear_den_three_pow (k r : ℕ) :
    (Nat.lcmUpto k) ^ r ≤ 3 ^ (k * r) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (lcmUpto_le_three_pow k) r

/-- Sharper clearing denominator upper bound via T14's `Nat.lcmUpto k ≤ (57/20)^k = 2.85^k`. -/
theorem feldman_lcm_clear_den_285 (k r : ℕ) :
    ((Nat.lcmUpto k : ℝ) ^ r) ≤ (57 / 20 : ℝ) ^ (k * r) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (lcmUpto_le_unit_sharp k) r

/-- **Cauchy/majorant bound for all Hasse derivatives of `Δ(z; k)`:**
for any `z : ℚ`, `0 ≤ R`, `|(1/r!) Δ^{(r)}(z; k)| · R^r ≤ Δ(|z| + R; k)`. -/
theorem feldman_cauchy_derivative_bound (k r : ℕ) (z : ℚ) {R : ℝ} (hR : 0 ≤ R) :
    |(((Polynomial.taylor z (feldmanPoly k)).coeff r : ℚ) : ℝ)| * R ^ r ≤
      feldmanEval k (|(z : ℝ)| + R) := by
  have htay : Polynomial.taylor z (feldmanPoly k) = (feldmanPoly k).comp (X + C z) := by
    rw [Polynomial.taylor_apply]
  -- Expand `(feldmanPoly k).comp (X + C z) = ∑ m, coeff m * (X + C z)^m`
  have hcomp_coeff : (Polynomial.taylor z (feldmanPoly k)).coeff r =
      ∑ m ∈ range (k + 1), (feldmanPoly k).coeff m * ((m.choose r : ℚ) * z ^ (m - r)) := by
    rw [htay]
    conv_lhs => rw [(feldmanPoly k).as_sum_range_C_mul_X_pow]
    have hdeg : (feldmanPoly k).natDegree + 1 = k + 1 := by rw [feldmanPoly_natDegree]
    rw [hdeg, Polynomial.sum_comp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, add_pow, finsetSum_coeff]
    congr 1
    by_cases hrm : r ≤ m
    · rw [Finset.sum_eq_single r]
      · rw [mul_assoc, ← C_pow, mul_comm (X ^ r), ← C_eq_natCast, ← map_mul,
          coeff_C_mul_X_pow]
        simp only [↓reduceIte]
        ring
      · intro i hi hir
        rw [mul_assoc, ← C_pow, mul_comm (X ^ i), ← C_eq_natCast, ← map_mul,
          coeff_C_mul_X_pow]
        simp [Ne.symm hir]
      · intro hr'; exact absurd (mem_range.mpr (by omega)) hr'
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have him : i < r := by have := mem_range.mp hi; omega
      rw [mul_assoc, ← C_pow, mul_comm (X ^ i), ← C_eq_natCast, ← map_mul,
        coeff_C_mul_X_pow]
      simp [show r ≠ i by omega]
  have hbound : |(((Polynomial.taylor z (feldmanPoly k)).coeff r : ℚ) : ℝ)| * R ^ r ≤
      ∑ m ∈ range (k + 1), (((feldmanPoly k).coeff m : ℚ) : ℝ) * (|(z : ℝ)| + R) ^ m := by
    rw [hcomp_coeff]
    push_cast
    calc |∑ m ∈ range (k + 1), (((feldmanPoly k).coeff m : ℚ) : ℝ) *
            ((m.choose r : ℝ) * (z : ℝ) ^ (m - r))| * R ^ r
        ≤ (∑ m ∈ range (k + 1), |(((feldmanPoly k).coeff m : ℚ) : ℝ) *
            ((m.choose r : ℝ) * (z : ℝ) ^ (m - r))|) * R ^ r :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ m ∈ range (k + 1), |(((feldmanPoly k).coeff m : ℚ) : ℝ) *
            ((m.choose r : ℝ) * (z : ℝ) ^ (m - r))| * R ^ r := Finset.sum_mul _ _ _
      _ ≤ ∑ m ∈ range (k + 1), (((feldmanPoly k).coeff m : ℚ) : ℝ) * (|(z : ℝ)| + R) ^ m := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hcm : (0 : ℝ) ≤ (((feldmanPoly k).coeff m : ℚ) : ℝ) := by
          exact_mod_cast feldmanPoly_coeff_nonneg k m
        rw [abs_mul, abs_mul, abs_of_nonneg hcm, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
          mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hcm
        by_cases hrm : r ≤ m
        · rw [add_comm (|(z : ℝ)|) R, add_pow]
          have hterm := Finset.single_le_sum (f := fun i => R ^ i * |(z : ℝ)| ^ (m - i) * (m.choose i : ℝ))
            (fun i _ => by positivity) (mem_range.mpr (by omega : r < m + 1))
          linarith
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul]
          positivity
  refine hbound.trans_eq ?_
  rw [← feldmanPoly_eval_real]
  conv_rhs => rw [(feldmanPoly k).as_sum_range_C_mul_X_pow]
  have hdeg : (feldmanPoly k).natDegree + 1 = k + 1 := by rw [feldmanPoly_natDegree]
  rw [hdeg, Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [eq_ratCast]

end FeldmanAPI

/-! ## Section 2: Tri-homogeneous 3D Bézout on `ℙ¹ × ℙ¹ × ℙ¹` and sharp zero estimate -/

section TriHomogBezout

/-- The 6-variable polynomial ring `ℚ[X₀, X₁; Y₀, Y₁; Z₀, Z₁]` for `ℙ¹ × ℙ¹ × ℙ¹`. -/
abbrev TriS := MvPolynomial (Fin 6) ℚ

/-- Tridegree of a monomial exponent vector `e : Fin 6 →₀ ℕ`. -/
def trideg (e : Fin 6 →₀ ℕ) : ℕ × ℕ × ℕ :=
  (e 0 + e 1, e 2 + e 3, e 4 + e 5)

theorem trideg_zero : trideg 0 = (0, 0, 0) := by
  simp [trideg]

theorem trideg_add (e₁ e₂ : Fin 6 →₀ ℕ) :
    trideg (e₁ + e₂) =
      ((trideg e₁).1 + (trideg e₂).1, (trideg e₁).2.1 + (trideg e₂).2.1,
        (trideg e₁).2.2 + (trideg e₂).2.2) := by
  simp [trideg]; omega

/-- Extract the `(d₁, d₂, d₃)`-tri-homogeneous component of `f : TriS`. -/
noncomputable def triPart (d : ℕ × ℕ × ℕ) (f : TriS) : TriS :=
  ∑ e ∈ f.support.filter (fun e => trideg e = d), MvPolynomial.monomial e (f.coeff e)

theorem coeff_triPart (d : ℕ × ℕ × ℕ) (f : TriS) (e : Fin 6 →₀ ℕ) :
    (triPart d f).coeff e = if trideg e = d then f.coeff e else 0 := by
  classical
  rw [triPart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : trideg e = d
  · simp only [h, ↓reduceIte]
    by_cases hm : e ∈ f.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro hnot; exact absurd (mem_filter.mpr ⟨hm, h⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ e := fun heq => hm (heq ▸ (mem_filter.mp hb).1)
      simp [hne]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ e := fun heq => h (heq ▸ (mem_filter.mp hb).2)
    simp [hne]

theorem triPart_add (d : ℕ × ℕ × ℕ) (f g : TriS) :
    triPart d (f + g) = triPart d f + triPart d g := by
  ext e
  simp only [coeff_triPart, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> ring

theorem triPart_smul (d : ℕ × ℕ × ℕ) (c : ℚ) (f : TriS) :
    triPart d (c • f) = c • triPart d f := by
  ext e
  simp only [coeff_triPart, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs <;> ring

theorem triPart_zero (d : ℕ × ℕ × ℕ) : triPart d 0 = 0 := by
  ext e; simp [coeff_triPart]

/-- A polynomial `f : TriS` is tri-homogeneous of tridegree `d`. -/
def IsTriHomog (d : ℕ × ℕ × ℕ) (f : TriS) : Prop :=
  ∀ e ∈ f.support, trideg e = d

theorem isTriHomog_iff (d : ℕ × ℕ × ℕ) (f : TriS) :
    IsTriHomog d f ↔ triPart d f = f := by
  constructor
  · intro h
    ext e
    rw [coeff_triPart]
    split_ifs with he
    · rfl
    · by_contra hne
      exact he (h e (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))
  · intro h e he
    have hc : (triPart d f).coeff e = f.coeff e := by rw [h]
    rw [coeff_triPart] at hc
    by_contra hne
    simp only [hne, ↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp he hc.symm

theorem isTriHomog_triPart (d : ℕ × ℕ × ℕ) (f : TriS) : IsTriHomog d (triPart d f) := by
  intro e he
  rw [MvPolynomial.mem_support_iff, coeff_triPart] at he
  by_contra hne
  simp only [hne, ↓reduceIte] at he
  exact he rfl

theorem isTriHomog_mul {d₁ d₂ : ℕ × ℕ × ℕ} {f g : TriS} (hf : IsTriHomog d₁ f)
    (hg : IsTriHomog d₂ g) :
    IsTriHomog (d₁.1 + d₂.1, d₁.2.1 + d₂.2.1, d₁.2.2 + d₂.2.2) (f * g) := by
  intro e he
  have h1 := MvPolynomial.support_mul f g he
  rw [Finset.mem_add] at h1
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := h1
  rw [trideg_add, hf e₁ he₁, hg e₂ he₂]

theorem triPart_mul_of_isTriHomog {a d : ℕ × ℕ × ℕ} {F : TriS} (hF : IsTriHomog a F)
    (h1 : a.1 ≤ d.1) (h2 : a.2.1 ≤ d.2.1) (h3 : a.2.2 ≤ d.2.2) (v : TriS) :
    triPart d (v * F) = triPart (d.1 - a.1, d.2.1 - a.2.1, d.2.2 - a.2.2) v * F := by
  ext e
  rw [coeff_triPart, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hed
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_triPart]
    by_cases hFx : F.coeff x.2 = 0
    · simp [hFx]
    · have hx2 : trideg x.2 = a := hF x.2 (MvPolynomial.mem_support_iff.mpr hFx)
      have hadd : x.1 + x.2 = e := by simpa using hx
      have htd := trideg_add x.1 x.2
      rw [hadd, hed, hx2] at htd
      have hx1 : trideg x.1 = (d.1 - a.1, d.2.1 - a.2.1, d.2.2 - a.2.2) := by
        have htd1 := congrArg Prod.fst htd
        have htd2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) htd
        have htd3 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) htd
        dsimp at htd1 htd2 htd3
        ext <;> dsimp <;> omega
      simp only [hx1, ↓reduceIte]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_triPart]
    split_ifs with hx1
    · by_cases hFx : F.coeff x.2 = 0
      · simp [hFx]
      · exfalso
        have hx2 : trideg x.2 = a := hF x.2 (MvPolynomial.mem_support_iff.mpr hFx)
        have hadd : x.1 + x.2 = e := by simpa using hx
        have htd := trideg_add x.1 x.2
        rw [hadd, hx1, hx2] at htd
        apply hed
        rw [htd]
        ext <;> dsimp <;> omega
    · simp

theorem sum_triPart_eq (f : TriS) :
    ∑ d ∈ f.support.image trideg, triPart d f = f := by
  ext e
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_triPart]
  by_cases hm : e ∈ f.support
  · rw [Finset.sum_eq_single (trideg e)]
    · simp
    · intro d _ hd; simp [Ne.symm hd]
    · intro hnot; exact absurd (mem_image_of_mem trideg hm) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun d _ => by split_ifs <;> simp

/-- The finite-dimensional `ℚ`-subspace of tri-homogeneous polynomials of tridegree `d`. -/
noncomputable def triSub (d : ℕ × ℕ × ℕ) : Submodule ℚ TriS where
  carrier := {f : TriS | IsTriHomog d f}
  zero_mem' := by intro e he; simp at he
  add_mem' := fun ha hb e he => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ha e h
    · exact hb e h
  smul_mem' := fun c f hf e he => hf e (MvPolynomial.support_smul he)

/-- Monomial exponent vector corresponding to `(i, j, l) ∈ Fin (A+1) × Fin (B+1) × Fin (C+1)`. -/
noncomputable def triExp (d : ℕ × ℕ × ℕ) (idx : Fin (d.1 + 1) × Fin (d.2.1 + 1) × Fin (d.2.2 + 1)) :
    Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    match k with
    | ⟨0, _⟩ => d.1 - idx.1
    | ⟨1, _⟩ => idx.1
    | ⟨2, _⟩ => d.2.1 - idx.2.1
    | ⟨3, _⟩ => idx.2.1
    | ⟨4, _⟩ => d.2.2 - idx.2.2
    | ⟨5, _⟩ => idx.2.2

theorem triExp_apply (d : ℕ × ℕ × ℕ)
    (idx : Fin (d.1 + 1) × Fin (d.2.1 + 1) × Fin (d.2.2 + 1)) (k : Fin 6) :
    triExp d idx k =
      match k with
      | ⟨0, _⟩ => d.1 - idx.1
      | ⟨1, _⟩ => idx.1
      | ⟨2, _⟩ => d.2.1 - idx.2.1
      | ⟨3, _⟩ => idx.2.1
      | ⟨4, _⟩ => d.2.2 - idx.2.2
      | ⟨5, _⟩ => idx.2.2 := by
  simp [triExp]

theorem trideg_triExp (d : ℕ × ℕ × ℕ)
    (idx : Fin (d.1 + 1) × Fin (d.2.1 + 1) × Fin (d.2.2 + 1)) :
    trideg (triExp d idx) = d := by
  have h1 := idx.1.isLt
  have h2 := idx.2.1.isLt
  have h3 := idx.2.2.isLt
  simp only [trideg, triExp_apply]
  ext <;> dsimp <;> omega

theorem triExp_injective (d : ℕ × ℕ × ℕ) : Function.Injective (triExp d) := by
  intro a b h
  have h1 : (triExp d a) 1 = (triExp d b) 1 := congrArg (fun f : Fin 6 →₀ ℕ => f 1) h
  have h3 : (triExp d a) 3 = (triExp d b) 3 := congrArg (fun f : Fin 6 →₀ ℕ => f 3) h
  have h5 : (triExp d a) 5 = (triExp d b) 5 := congrArg (fun f : Fin 6 →₀ ℕ => f 5) h
  simp only [triExp_apply] at h1 h3 h5
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h3) (Fin.ext h5))

/-- `triSub (A, B, C)` is finite-dimensional of dimension `(A + 1)(B + 1)(C + 1)`. -/
noncomputable def triSubEquiv (d : ℕ × ℕ × ℕ) :
    triSub d ≃ₗ[ℚ] (Fin (d.1 + 1) × Fin (d.2.1 + 1) × Fin (d.2.2 + 1) → ℚ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f idx => f.1.coeff (triExp d idx)
      map_add' := fun f g => by ext idx; simp
      map_smul' := fun c f => by ext idx; simp }
    { toFun := fun c =>
        ⟨∑ idx, MvPolynomial.monomial (triExp d idx) (c idx),
          Submodule.sum_mem _ fun idx _ => by
            intro e he
            have := MvPolynomial.support_monomial_subset he
            rw [Finset.mem_singleton.mp this]
            exact trideg_triExp d idx⟩
      map_add' := fun c₁ c₂ => by
        ext e
        simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> ring
      map_smul' := fun r c => by
        ext e
        simp only [SetLike.val_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_monomial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> ring }
    (by
      ext c idx
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_coe, id_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro j _ hj; simp [show triExp d j ≠ triExp d idx from fun heq => hj (triExp_injective d heq)]
      · intro hnot; exact absurd (mem_univ idx) hnot)
    (by
      ext f e
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_coe, id_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases he : trideg e = d
      · have he1 : e 0 + e 1 = d.1 := congrArg Prod.fst he
        have he2 : e 2 + e 3 = d.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) he
        have he3 : e 4 + e 5 = d.2.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) he
        have h1 : e 1 < d.1 + 1 := by omega
        have h3 : e 3 < d.2.1 + 1 := by omega
        have h5 : e 5 < d.2.2 + 1 := by omega
        let idx : Fin (d.1 + 1) × Fin (d.2.1 + 1) × Fin (d.2.2 + 1) :=
          (⟨e 1, h1⟩, ⟨e 3, h3⟩, ⟨e 5, h5⟩)
        have hidx : triExp d idx = e := by
          ext k
          rw [triExp_apply]
          fin_cases k <;> dsimp [idx] <;> omega
        rw [Finset.sum_eq_single idx]
        · simp [hidx]
        · intro j _ hj
          simp [show triExp d j ≠ e from fun heq => hj (triExp_injective d (heq.trans hidx.symm))]
        · intro hnot; exact absurd (mem_univ idx) hnot
      · have hf0 : f.1.coeff e = 0 := by
          by_contra hne
          exact he (f.2 e (MvPolynomial.mem_support_iff.mpr hne))
        rw [hf0]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : triExp d j ≠ e := fun heq => he (heq ▸ trideg_triExp d j)
        simp [hne])

instance triSub_finite (d : ℕ × ℕ × ℕ) : Module.Finite ℚ (triSub d) :=
  Module.Finite.equiv (triSubEquiv d).symm

theorem finrank_triSub (d : ℕ × ℕ × ℕ) :
    Module.finrank ℚ (triSub d) = (d.1 + 1) * (d.2.1 + 1) * (d.2.2 + 1) := by
  rw [(triSubEquiv d).finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- An ideal of `TriS` is tri-homogeneous if it is closed under `triPart`. -/
def IsTriHomogIdeal (I : Ideal TriS) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ × ℕ × ℕ, triPart d f ∈ I

theorem isTriHomogIdeal_bot : IsTriHomogIdeal (⊥ : Ideal TriS) := by
  intro f hf d
  rw [Ideal.mem_bot] at hf ⊢
  rw [hf, triPart_zero]

theorem isTriHomogIdeal_span {S : Set TriS} (hS : ∀ f ∈ S, ∃ d, IsTriHomog d f) :
    IsTriHomogIdeal (Ideal.span S) := by
  intro f hf
  refine Submodule.span_induction (p := fun f _ => ∀ d, triPart d f ∈ Ideal.span S)
    ?_ ?_ ?_ ?_ hf
  · intro g hg d
    obtain ⟨dg, hdg⟩ := hS g hg
    by_cases h : d = dg
    · subst h; rw [(isTriHomog_iff d g).mp hdg]; exact Ideal.subset_span hg
    · have h0 : triPart d g = 0 := by
        ext e; rw [coeff_triPart]; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with hed
        · by_contra hne; exact h (hed.symm.trans (hdg e (MvPolynomial.mem_support_iff.mpr hne)))
        · rfl
      rw [h0]; exact Ideal.zero_mem _
  · intro d; rw [triPart_zero]; exact Ideal.zero_mem _
  · intro a b _ _ ha hb d; rw [triPart_add]; exact Ideal.add_mem _ (ha d) (hb d)
  · intro r g _ hg d
    rw [smul_eq_mul, ← sum_triPart_eq r, Finset.sum_mul]
    have hsum : triPart d (∑ dr ∈ r.support.image trideg, triPart dr r * g) =
        ∑ dr ∈ r.support.image trideg, triPart d (triPart dr r * g) := by
      induction (r.support.image trideg) using Finset.induction_on with
      | empty => simp [triPart_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, triPart_add, ih]
    rw [hsum]
    refine Ideal.sum_mem _ fun dr _ => ?_
    by_cases hle : dr.1 ≤ d.1 ∧ dr.2.1 ≤ d.2.1 ∧ dr.2.2 ≤ d.2.2
    · rw [mul_comm, triPart_mul_of_isTriHomog (isTriHomog_triPart dr r) hle.1 hle.2.1 hle.2.2,
        mul_comm]
      exact Ideal.mul_mem_left _ _ (hg _)
    · have h0 : triPart d (triPart dr r * g) = 0 := by
        ext e; rw [coeff_triPart]; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with hed
        · rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          · by_cases h1 : (triPart dr r).coeff x.1 = 0
            · simp [h1]
            · exfalso
              have hx1 : trideg x.1 = dr :=
                isTriHomog_triPart dr r x.1 (MvPolynomial.mem_support_iff.mpr h1)
              have hadd : x.1 + x.2 = e := by simpa using hx
              have htd := trideg_add x.1 x.2
              rw [hadd, hed, hx1] at htd
              have htd1 := congrArg Prod.fst htd
              have htd2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) htd
              have htd3 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) htd
              dsimp at htd1 htd2 htd3
              omega
        · rfl
      rw [h0]; exact Ideal.zero_mem _

theorem isTriHomogIdeal_sup {I J : Ideal TriS} (hI : IsTriHomogIdeal I) (hJ : IsTriHomogIdeal J) :
    IsTriHomogIdeal (I ⊔ J) := by
  intro f hf d
  rw [Submodule.mem_sup] at hf
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  rw [triPart_add]
  exact Submodule.add_mem_sup (hI a ha d) (hJ b hb d)

/-- The finite-dimensional quotient `(S / I)_{d₁, d₂, d₃}` as a `ℚ`-vector space, and its
dimension `qDim I d`. -/
noncomputable def qDim (I : Ideal TriS) (d : ℕ × ℕ × ℕ) : ℕ :=
  Module.finrank ℚ (triSub d ⧸ (I.restrictScalars ℚ).comap (triSub d).subtype)

theorem qDim_bot (d : ℕ × ℕ × ℕ) :
    qDim (⊥ : Ideal TriS) d = (d.1 + 1) * (d.2.1 + 1) * (d.2.2 + 1) := by
  unfold qDim
  have h0 : ((⊥ : Ideal TriS).restrictScalars ℚ).comap (triSub d).subtype = ⊥ := by
    ext x; simp
  rw [h0, LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl), finrank_triSub]

theorem qDim_anti {I J : Ideal TriS} (h : I ≤ J) (d : ℕ × ℕ × ℕ) : qDim J d ≤ qDim I d := by
  unfold qDim
  have hle : (I.restrictScalars ℚ).comap (triSub d).subtype ≤
      (J.restrictScalars ℚ).comap (triSub d).subtype :=
    Submodule.comap_mono h
  have hsurj := Submodule.factor_surjective hle
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- **Exact finite-difference formula for a prime tri-homogeneous ideal:**
If `I` is prime and tri-homogeneous and `F ∈ triSub a \ I`, then
`qDim (I ⊔ span {F}) d + qDim I (d - a) = qDim I d`. -/
theorem qDim_sup_singleton_prime {I : Ideal TriS} [I.IsPrime] (hI : IsTriHomogIdeal I)
    {a d : ℕ × ℕ × ℕ} {F : TriS} (hF : IsTriHomog a F) (hFnot : F ∉ I)
    (h1 : a.1 ≤ d.1) (h2 : a.2.1 ≤ d.2.1) (h3 : a.2.2 ≤ d.2.2) :
    qDim (I ⊔ Ideal.span {F}) d + qDim I (d.1 - a.1, d.2.1 - a.2.1, d.2.2 - a.2.2) = qDim I d := by
  set d' : ℕ × ℕ × ℕ := (d.1 - a.1, d.2.1 - a.2.1, d.2.2 - a.2.2)
  set I_d : Submodule ℚ (triSub d) := (I.restrictScalars ℚ).comap (triSub d).subtype
  set J_d : Submodule ℚ (triSub d) :=
    ((I ⊔ Ideal.span {F}).restrictScalars ℚ).comap (triSub d).subtype
  set I_d' : Submodule ℚ (triSub d') := (I.restrictScalars ℚ).comap (triSub d').subtype
  have hIJ : I_d ≤ J_d := Submodule.comap_mono (fun x hx => le_sup_left (a := I) (b := Ideal.span {F}) hx)
  -- Multiplication by F from `triSub d'` into `triSub d`
  have hd_eq : (d'.1 + a.1, d'.2.1 + a.2.1, d'.2.2 + a.2.2) = d := by
    ext <;> dsimp [d'] <;> omega
  let mulF : triSub d' →ₗ[ℚ] triSub d :=
    { toFun := fun g => ⟨g.1 * F, hd_eq ▸ isTriHomog_mul g.2 hF⟩
      map_add' := fun g₁ g₂ => by ext; simp [add_mul]
      map_smul' := fun c g => by ext; simp }
  -- Induced linear map `triSub d' ⧸ I_d' →ₗ[ℚ] triSub d ⧸ I_d`
  let φ : (triSub d' ⧸ I_d') →ₗ[ℚ] (triSub d ⧸ I_d) :=
    Submodule.mapQ I_d' I_d mulF (fun g hg => by
      change g.1 * F ∈ I
      exact Ideal.mul_mem_right F I hg)
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective I_d' x
    rw [LinearMap.mem_ker] at hx
    change Submodule.Quotient.mk (mulF g) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    change g.1 * F ∈ I at hx
    have hg : g.1 ∈ I := (Ideal.IsPrime.mem_or_mem ‹I.IsPrime› hx).resolve_right hFnot
    exact (Submodule.Quotient.mk_eq_zero I_d').mpr hg
  have hφ_range : LinearMap.range φ = J_d.map (Submodule.mkQ I_d) := by
    ext y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I_d y
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective I_d' z
      have hdiff : mulF g - x ∈ I_d := by
        rw [← Submodule.Quotient.eq]
        exact hz
      have hxJ : x ∈ J_d := by
        change x.1 ∈ I ⊔ Ideal.span {F}
        have hsub : g.1 * F - x.1 ∈ I := hdiff
        have hmem : g.1 * F ∈ Ideal.span {F} :=
          Ideal.mul_mem_left _ g.1 (Ideal.subset_span rfl)
        have hsum : x.1 = g.1 * F - (g.1 * F - x.1) := by ring
        rw [hsum]
        exact Submodule.sub_mem _ (le_sup_right (a := I) (b := Ideal.span {F}) hmem)
          (le_sup_left (a := I) (b := Ideal.span {F}) hsub)
      exact ⟨x, hxJ, rfl⟩
    · rintro ⟨w, hw, hwx⟩
      have hw' : w.1 ∈ I ⊔ Ideal.span {F} := hw
      rw [Submodule.mem_sup] at hw'
      obtain ⟨u, hu, z, hz, huv⟩ := hw'
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨v, rfl⟩ := hz
      have hpart : w.1 = triPart d u + triPart d' v * F := by
        have hp := congrArg (triPart d) huv.symm
        rw [(isTriHomog_iff d w.1).mp w.2, triPart_add, mul_comm F v,
          triPart_mul_of_isTriHomog hF h1 h2 h3 v] at hp
        exact hp
      let g : triSub d' := ⟨triPart d' v, isTriHomog_triPart d' v⟩
      refine ⟨Submodule.Quotient.mk g, ?_⟩
      change Submodule.Quotient.mk (mulF g) = I_d.mkQ x
      rw [← hwx]
      change Submodule.Quotient.mk (mulF g) = Submodule.Quotient.mk w
      rw [Submodule.Quotient.eq]
      change g.1 * F - w.1 ∈ I
      have heq : g.1 * F - w.1 = -(triPart d u) := by
        change triPart d' v * F - w.1 = -(triPart d u)
        rw [hpart]; ring
      rw [heq]
      exact I.neg_mem (hI u hu d)
  have h1_rank := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  have h2_rank : Module.finrank ℚ (LinearMap.range φ) = qDim I d' := by
    rw [LinearMap.finrank_range_of_inj hφ_inj]; rfl
  have h3_rank : Module.finrank ℚ ((triSub d ⧸ I_d) ⧸ LinearMap.range φ) =
      qDim (I ⊔ Ideal.span {F}) d := by
    rw [hφ_range]
    exact (Submodule.quotientQuotientEquivQuotient I_d J_d hIJ).finrank_eq
  rw [h2_rank, h3_rank] at h1_rank
  exact h1_rank

/-- Monotonicity of `qDim` for a prime ideal avoiding `X₀, Y₀, Z₀`. -/
theorem qDim_mono_of_notMem_vars {I : Ideal TriS} [I.IsPrime] (hI : IsTriHomogIdeal I)
    (hX₀ : MvPolynomial.X (0 : Fin 6) ∉ I)
    (hY₀ : MvPolynomial.X (2 : Fin 6) ∉ I)
    (hZ₀ : MvPolynomial.X (4 : Fin 6) ∉ I)
    {d₁ d₂ : ℕ × ℕ × ℕ} (h1 : d₁.1 ≤ d₂.1) (h2 : d₁.2.1 ≤ d₂.2.1) (h3 : d₁.2.2 ≤ d₂.2.2) :
    qDim I d₁ ≤ qDim I d₂ := by
  have hstep1 : ∀ a b c : ℕ, qDim I (a, b, c) ≤ qDim I (a + 1, b, c) := by
    intro a b c
    have hX : IsTriHomog (1, 0, 0) (MvPolynomial.X (0 : Fin 6) : TriS) := by
      intro e he
      rw [MvPolynomial.X, MvPolynomial.support_monomial] at he
      simp only [one_ne_zero, ↓reduceIte, mem_singleton] at he
      subst he; simp [trideg]
    have h := qDim_sup_singleton_prime hI hX hX₀ (d := (a + 1, b, c))
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at h
    omega
  have hstep2 : ∀ a b c : ℕ, qDim I (a, b, c) ≤ qDim I (a, b + 1, c) := by
    intro a b c
    have hY : IsTriHomog (0, 1, 0) (MvPolynomial.X (2 : Fin 6) : TriS) := by
      intro e he
      rw [MvPolynomial.X, MvPolynomial.support_monomial] at he
      simp only [one_ne_zero, ↓reduceIte, mem_singleton] at he
      subst he; simp [trideg]
    have h := qDim_sup_singleton_prime hI hY hY₀ (d := (a, b + 1, c))
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at h
    omega
  have hstep3 : ∀ a b c : ℕ, qDim I (a, b, c) ≤ qDim I (a, b, c + 1) := by
    intro a b c
    have hZ : IsTriHomog (0, 0, 1) (MvPolynomial.X (4 : Fin 6) : TriS) := by
      intro e he
      rw [MvPolynomial.X, MvPolynomial.support_monomial] at he
      simp only [one_ne_zero, ↓reduceIte, mem_singleton] at he
      subst he; simp [trideg]
    have h := qDim_sup_singleton_prime hI hZ hZ₀ (d := (a, b, c + 1))
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at h
    omega
  obtain ⟨k1, hk1⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨k2, hk2⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨k3, hk3⟩ := Nat.exists_eq_add_of_le h3
  have m1 : ∀ k, qDim I (d₁.1, d₁.2.1, d₁.2.2) ≤ qDim I (d₁.1 + k, d₁.2.1, d₁.2.2) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep1 _ _ _)
  have m2 : ∀ k, qDim I (d₂.1, d₁.2.1, d₁.2.2) ≤ qDim I (d₂.1, d₁.2.1 + k, d₁.2.2) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep2 _ _ _)
  have m3 : ∀ k, qDim I (d₂.1, d₂.2.1, d₁.2.2) ≤ qDim I (d₂.1, d₂.2.1, d₁.2.2 + k) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep3 _ _ _)
  calc qDim I d₁ = qDim I (d₁.1, d₁.2.1, d₁.2.2) := rfl
    _ ≤ qDim I (d₁.1 + k1, d₁.2.1, d₁.2.2) := m1 k1
    _ = qDim I (d₂.1, d₁.2.1, d₁.2.2) := by rw [← hk1]
    _ ≤ qDim I (d₂.1, d₁.2.1 + k2, d₁.2.2) := m2 k2
    _ = qDim I (d₂.1, d₂.2.1, d₁.2.2) := by rw [← hk2]
    _ ≤ qDim I (d₂.1, d₂.2.1, d₁.2.2 + k3) := m3 k3
    _ = qDim I d₂ := by rw [← hk3]

/-- Lexicographic order key on `ℕ × ℕ × ℕ` used to prove that minimal primes and irreducible
factors of tri-homogeneous ideals/polynomials are tri-homogeneous. -/
private def triLexLt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

private theorem triLexLt_irrefl (a : ℕ × ℕ × ℕ) : ¬ triLexLt a a := by
  simp [triLexLt]

private theorem triLexLt_trans {a b c : ℕ × ℕ × ℕ} (h1 : triLexLt a b) (h2 : triLexLt b c) :
    triLexLt a c := by
  unfold triLexLt at *; omega

private theorem triLexLt_trichotomy (a b : ℕ × ℕ × ℕ) :
    triLexLt a b ∨ a = b ∨ triLexLt b a := by
  unfold triLexLt
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
    · rcases lt_trichotomy a.2.2 b.2.2 with h3 | h3 | h3
      · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext h1 (Prod.ext h2 h3)))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

private theorem triLexLt_add_right {a b : ℕ × ℕ × ℕ} (c : ℕ × ℕ × ℕ) (h : triLexLt a b) :
    triLexLt (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2)
      (b.1 + c.1, b.2.1 + c.2.1, b.2.2 + c.2.2) := by
  unfold triLexLt at *; dsimp; omega

private theorem triLexLt_add_left (c : ℕ × ℕ × ℕ) {a b : ℕ × ℕ × ℕ} (h : triLexLt a b) :
    triLexLt (c.1 + a.1, c.2.1 + a.2.1, c.2.2 + a.2.2)
      (c.1 + b.1, c.2.1 + b.2.1, c.2.2 + b.2.2) := by
  unfold triLexLt at *; dsimp; omega

private theorem exists_triLex_max {s : Finset (ℕ × ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x = m ∨ triLexLt x m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, mem_singleton_self a, fun x hx => Or.inl (mem_singleton.mp hx)⟩
    · obtain ⟨m, hm, hmax⟩ := ih hne
      rcases triLexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨m, mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · exact Or.inr hlt
        · exact hmax x hxs
      · exact ⟨a, mem_insert_self a s, fun x hx => by
          rcases mem_insert.mp hx with rfl | hxs
          · exact Or.inl rfl
          · exact hmax x hxs⟩
      · refine ⟨a, mem_insert_self a s, fun x hx => ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmax x hxs with rfl | hxm
          · exact Or.inr hgt
          · exact Or.inr (triLexLt_trans hxm hgt)

private theorem exists_triLex_min {s : Finset (ℕ × ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x = m ∨ triLexLt m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, mem_singleton_self a, fun x hx => Or.inl (mem_singleton.mp hx)⟩
    · obtain ⟨m, hm, hmin⟩ := ih hne
      rcases triLexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨a, mem_insert_self a s, fun x hx => ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmin x hxs with rfl | hmx
          · exact Or.inr hlt
          · exact Or.inr (triLexLt_trans hlt hmx)
      · exact ⟨a, mem_insert_self a s, fun x hx => by
          rcases mem_insert.mp hx with rfl | hxs
          · exact Or.inl rfl
          · exact hmin x hxs⟩
      · refine ⟨m, mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · exact Or.inr hgt
        · exact hmin x hxs

private theorem triPart_mul_top {f g : TriS} {df dg : ℕ × ℕ × ℕ}
    (hf : ∀ d ∈ f.support.image trideg, d = df ∨ triLexLt d df)
    (hg : ∀ d ∈ g.support.image trideg, d = dg ∨ triLexLt d dg) :
    triPart (df.1 + dg.1, df.2.1 + dg.2.1, df.2.2 + dg.2.2) (f * g) =
      triPart df f * triPart dg g := by
  set D : ℕ × ℕ × ℕ := (df.1 + dg.1, df.2.1 + dg.2.1, df.2.2 + dg.2.2)
  ext e
  rw [coeff_triPart, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hed
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_triPart, coeff_triPart]
    by_cases hf0 : f.coeff x.1 = 0
    · simp [hf0]
    · by_cases hg0 : g.coeff x.2 = 0
      · simp [hg0]
      · have h1 := hf (trideg x.1) (mem_image_of_mem trideg (MvPolynomial.mem_support_iff.mpr hf0))
        have h2 := hg (trideg x.2) (mem_image_of_mem trideg (MvPolynomial.mem_support_iff.mpr hg0))
        have hadd : x.1 + x.2 = e := by simpa using hx
        have hsum := trideg_add x.1 x.2
        rw [hadd, hed] at hsum
        have heq1 : trideg x.1 = df := by
          rcases h1 with h1 | h1
          · exact h1
          · exfalso
            rcases h2 with h2 | h2
            · have hlt := triLexLt_add_right dg h1
              rw [← h2] at hlt
              rw [← hsum] at hlt
              rw [h2] at hlt
              exact triLexLt_irrefl D hlt
            · have hlt := triLexLt_trans (triLexLt_add_right (trideg x.2) h1)
                (triLexLt_add_left df h2)
              rw [← hsum] at hlt
              exact triLexLt_irrefl D hlt
        have heq2 : trideg x.2 = dg := by
          rw [heq1] at hsum
          simp only [D, Prod.mk.injEq] at hsum
          ext <;> omega
        simp [heq1, heq2]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_triPart, coeff_triPart]
    split_ifs with h1 h2
    · exfalso
      have hadd : x.1 + x.2 = e := by simpa using hx
      have hsum := trideg_add x.1 x.2
      rw [hadd, h1, h2] at hsum
      exact hed hsum
    · simp
    · simp
    · simp

private theorem triPart_mul_bot {f g : TriS} {df dg : ℕ × ℕ × ℕ}
    (hf : ∀ d ∈ f.support.image trideg, d = df ∨ triLexLt df d)
    (hg : ∀ d ∈ g.support.image trideg, d = dg ∨ triLexLt dg d) :
    triPart (df.1 + dg.1, df.2.1 + dg.2.1, df.2.2 + dg.2.2) (f * g) =
      triPart df f * triPart dg g := by
  set D : ℕ × ℕ × ℕ := (df.1 + dg.1, df.2.1 + dg.2.1, df.2.2 + dg.2.2)
  ext e
  rw [coeff_triPart, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hed
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_triPart, coeff_triPart]
    by_cases hf0 : f.coeff x.1 = 0
    · simp [hf0]
    · by_cases hg0 : g.coeff x.2 = 0
      · simp [hg0]
      · have h1 := hf (trideg x.1) (mem_image_of_mem trideg (MvPolynomial.mem_support_iff.mpr hf0))
        have h2 := hg (trideg x.2) (mem_image_of_mem trideg (MvPolynomial.mem_support_iff.mpr hg0))
        have hadd : x.1 + x.2 = e := by simpa using hx
        have hsum := trideg_add x.1 x.2
        rw [hadd, hed] at hsum
        have heq1 : trideg x.1 = df := by
          rcases h1 with h1 | h1
          · exact h1
          · exfalso
            rcases h2 with h2 | h2
            · have hlt := triLexLt_add_right dg h1
              rw [← h2] at hlt
              rw [← hsum] at hlt
              rw [h2] at hlt
              exact triLexLt_irrefl D hlt
            · have hlt := triLexLt_trans (triLexLt_add_right dg h1)
                (triLexLt_add_left (trideg x.1) h2)
              rw [← hsum] at hlt
              exact triLexLt_irrefl D hlt
        have heq2 : trideg x.2 = dg := by
          rw [heq1] at hsum
          simp only [D, Prod.mk.injEq] at hsum
          ext <;> omega
        simp [heq1, heq2]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_triPart, coeff_triPart]
    split_ifs with h1 h2
    · exfalso
      have hadd : x.1 + x.2 = e := by simpa using hx
      have hsum := trideg_add x.1 x.2
      rw [hadd, h1, h2] at hsum
      exact hed hsum
    · simp
    · simp
    · simp

/-- Every divisor of a nonzero tri-homogeneous polynomial in `TriS` is itself tri-homogeneous. -/
theorem isTriHomog_of_dvd {d : ℕ × ℕ × ℕ} {F G : TriS} (hF0 : F ≠ 0) (hF : IsTriHomog d F)
    (hdvd : G ∣ F) : ∃ dG, IsTriHomog dG G := by
  classical
  obtain ⟨H, hGH⟩ := hdvd
  have hG0 : G ≠ 0 := fun h0 => hF0 (by rw [hGH, h0, zero_mul])
  have hH0 : H ≠ 0 := fun h0 => hF0 (by rw [hGH, h0, mul_zero])
  have hGs : (G.support.image trideg).Nonempty := (MvPolynomial.support_nonempty.mpr hG0).image _
  have hHs : (H.support.image trideg).Nonempty := (MvPolynomial.support_nonempty.mpr hH0).image _
  obtain ⟨gMax, hgMax_mem, hgMax⟩ := exists_triLex_max hGs
  obtain ⟨gMin, hgMin_mem, hgMin⟩ := exists_triLex_min hGs
  obtain ⟨hMax, hhMax_mem, hhMax⟩ := exists_triLex_max hHs
  obtain ⟨hMin, hhMin_mem, hhMin⟩ := exists_triLex_min hHs
  have hpart_ne : ∀ (p : TriS) (dp : ℕ × ℕ × ℕ), dp ∈ p.support.image trideg → triPart dp p ≠ 0 := by
    intro p dp hmem h0
    obtain ⟨e, he, rfl⟩ := mem_image.mp hmem
    have := congrArg (fun q : TriS => q.coeff e) h0
    simp only [coeff_triPart, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    exact MvPolynomial.mem_support_iff.mp he this
  have htop_ne : triPart (gMax.1 + hMax.1, gMax.2.1 + hMax.2.1, gMax.2.2 + hMax.2.2) F ≠ 0 := by
    rw [hGH, triPart_mul_top hgMax hhMax]
    exact mul_ne_zero (hpart_ne G gMax hgMax_mem) (hpart_ne H hMax hhMax_mem)
  have hbot_ne : triPart (gMin.1 + hMin.1, gMin.2.1 + hMin.2.1, gMin.2.2 + hMin.2.2) F ≠ 0 := by
    rw [hGH, triPart_mul_bot hgMin hhMin]
    exact mul_ne_zero (hpart_ne G gMin hgMin_mem) (hpart_ne H hMin hhMin_mem)
  have htop_eq : (gMax.1 + hMax.1, gMax.2.1 + hMax.2.1, gMax.2.2 + hMax.2.2) = d := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr htop_ne
    have h1 := isTriHomog_triPart _ F e he
    rw [MvPolynomial.mem_support_iff, coeff_triPart] at he
    rw [h1] at he
    simp only [↓reduceIte] at he
    exact h1.symm.trans (hF e (MvPolynomial.mem_support_iff.mpr he))
  have hbot_eq : (gMin.1 + hMin.1, gMin.2.1 + hMin.2.1, gMin.2.2 + hMin.2.2) = d := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hbot_ne
    have h1 := isTriHomog_triPart _ F e he
    rw [MvPolynomial.mem_support_iff, coeff_triPart] at he
    rw [h1] at he
    simp only [↓reduceIte] at he
    exact h1.symm.trans (hF e (MvPolynomial.mem_support_iff.mpr he))
  have hGeq : gMin = gMax := by
    rcases hgMax gMin hgMin_mem with h | h
    · exact h
    · exfalso
      rcases hhMax hMin hhMin_mem with h2 | h2
      · have hlt := triLexLt_add_right hMax h
        rw [← h2] at htop_eq hlt
        rw [hbot_eq, htop_eq] at hlt
        exact triLexLt_irrefl d hlt
      · have hlt := triLexLt_trans (triLexLt_add_right hMin h) (triLexLt_add_left gMax h2)
        rw [htop_eq, hbot_eq] at hlt
        exact triLexLt_irrefl d hlt
  refine ⟨gMax, fun e he => ?_⟩
  have hm := mem_image_of_mem trideg he
  rcases hgMax (trideg e) hm with h1 | h1
  · exact h1
  · rcases hgMin (trideg e) hm with h2 | h2
    · exact h2.trans hGeq
    · exfalso
      rw [hGeq] at h2
      exact triLexLt_irrefl gMax (triLexLt_trans h2 h1)

/-- **Every minimal prime of a tri-homogeneous ideal is tri-homogeneous.** -/
theorem minimalPrime_isTriHomog {I 𝔮 : Ideal TriS} (hI : IsTriHomogIdeal I)
    (h𝔮 : 𝔮 ∈ I.minimalPrimes) : IsTriHomogIdeal 𝔮 := by
  classical
  have hprime : 𝔮.IsPrime := h𝔮.1.1
  let S_h : Set TriS := {f ∈ 𝔮 | ∃ d, IsTriHomog d f}
  let 𝔮' : Ideal TriS := Ideal.span S_h
  have h𝔮'_hom : IsTriHomogIdeal 𝔮' := isTriHomogIdeal_span fun f hf => hf.2
  have h𝔮'_le : 𝔮' ≤ 𝔮 := Ideal.span_le.mpr fun f hf => hf.1
  have hI_le : I ≤ 𝔮' := by
    intro f hf
    rw [← sum_triPart_eq f]
    refine Ideal.sum_mem _ fun d _ => Ideal.subset_span ⟨h𝔮.1.2 (hI f hf d), d, isTriHomog_triPart d f⟩
  have h𝔮'_prime : 𝔮'.IsPrime := by
    refine ⟨fun htop => hprime.ne_top (eq_top_iff.mpr (htop ▸ h𝔮'_le)), ?_⟩
    intro a b hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    -- Subtract all tri-homogeneous components already in 𝔮'
    let a' : TriS := ∑ d ∈ (a.support.image trideg).filter (fun d => triPart d a ∉ 𝔮'), triPart d a
    let b' : TriS := ∑ d ∈ (b.support.image trideg).filter (fun d => triPart d b ∉ 𝔮'), triPart d b
    have ha_diff : a - a' ∈ 𝔮' := by
      have hsplit : a' + ∑ d ∈ (a.support.image trideg).filter (fun d => ¬ triPart d a ∉ 𝔮'),
          triPart d a = a := by
        simpa [a'] using (Finset.sum_filter_add_sum_filter_not (a.support.image trideg)
          (fun d => triPart d a ∉ 𝔮') (fun d => triPart d a)).trans (sum_triPart_eq a)
      have : a - a' = ∑ d ∈ (a.support.image trideg).filter (fun d => ¬ triPart d a ∉ 𝔮'),
          triPart d a := by linear_combination -hsplit
      rw [this]
      exact Ideal.sum_mem _ fun d hd => by simpa using (mem_filter.mp hd).2
    have hb_diff : b - b' ∈ 𝔮' := by
      have hsplit : b' + ∑ d ∈ (b.support.image trideg).filter (fun d => ¬ triPart d b ∉ 𝔮'),
          triPart d b = b := by
        simpa [b'] using (Finset.sum_filter_add_sum_filter_not (b.support.image trideg)
          (fun d => triPart d b ∉ 𝔮') (fun d => triPart d b)).trans (sum_triPart_eq b)
      have : b - b' = ∑ d ∈ (b.support.image trideg).filter (fun d => ¬ triPart d b ∉ 𝔮'),
          triPart d b := by linear_combination -hsplit
      rw [this]
      exact Ideal.sum_mem _ fun d hd => by simpa using (mem_filter.mp hd).2
    have ha'0 : a' ≠ 0 := fun h0 => ha (by simpa [h0] using ha_diff)
    have hb'0 : b' ≠ 0 := fun h0 => hb (by simpa [h0] using hb_diff)
    have hab' : a' * b' ∈ 𝔮' := by
      have h1 : a' * b' = a * b - (a - a') * b - a' * (b - b') := by ring
      rw [h1]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ hab (Ideal.mul_mem_right _ _ ha_diff))
        (Ideal.mul_mem_left _ _ hb_diff)
    obtain ⟨da, hda_mem, hda⟩ := exists_triLex_max ((MvPolynomial.support_nonempty.mpr ha'0).image trideg)
    obtain ⟨db, hdb_mem, hdb⟩ := exists_triLex_max ((MvPolynomial.support_nonempty.mpr hb'0).image trideg)
    have hta_ne : triPart da a' ∉ 𝔮' := by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hda_mem
      have hcoeff : a'.coeff e = a.coeff e ∧ trideg e ∈ (a.support.image trideg).filter (fun d => triPart d a ∉ 𝔮') := by
        have h1 : a'.coeff e = ∑ d ∈ (a.support.image trideg).filter (fun d => triPart d a ∉ 𝔮'),
            (triPart d a).coeff e := MvPolynomial.coeff_sum _ _ _
        by_cases hm : trideg e ∈ (a.support.image trideg).filter (fun d => triPart d a ∉ 𝔮')
        · refine ⟨?_, hm⟩
          rw [h1, Finset.sum_eq_single (trideg e)]
          · simp [coeff_triPart]
          · intro d _ hd; simp [coeff_triPart, Ne.symm hd]
          · intro hnot; exact absurd hm hnot
        · exfalso
          apply MvPolynomial.mem_support_iff.mp he
          rw [h1]
          refine Finset.sum_eq_zero fun d hd => ?_
          have hne : trideg e ≠ d := fun heq => hm (heq ▸ hd)
          simp [coeff_triPart, hne]
      have hteq : triPart (trideg e) a' = triPart (trideg e) a := by
        ext e'
        rw [coeff_triPart, coeff_triPart]
        split_ifs with he'
        · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (trideg e)]
          · simp [coeff_triPart, he']
          · intro d _ hd; simp [coeff_triPart, show trideg e' ≠ d from fun heq => hd (heq.symm.trans he')]
          · intro hnot; exact absurd hcoeff.2 hnot
        · rfl
      rw [hteq]
      exact (mem_filter.mp hcoeff.2).2
    have htb_ne : triPart db b' ∉ 𝔮' := by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hdb_mem
      have hcoeff : b'.coeff e = b.coeff e ∧ trideg e ∈ (b.support.image trideg).filter (fun d => triPart d b ∉ 𝔮') := by
        have h1 : b'.coeff e = ∑ d ∈ (b.support.image trideg).filter (fun d => triPart d b ∉ 𝔮'),
            (triPart d b).coeff e := MvPolynomial.coeff_sum _ _ _
        by_cases hm : trideg e ∈ (b.support.image trideg).filter (fun d => triPart d b ∉ 𝔮')
        · refine ⟨?_, hm⟩
          rw [h1, Finset.sum_eq_single (trideg e)]
          · simp [coeff_triPart]
          · intro d _ hd; simp [coeff_triPart, Ne.symm hd]
          · intro hnot; exact absurd hm hnot
        · exfalso
          apply MvPolynomial.mem_support_iff.mp he
          rw [h1]
          refine Finset.sum_eq_zero fun d hd => ?_
          have hne : trideg e ≠ d := fun heq => hm (heq ▸ hd)
          simp [coeff_triPart, hne]
      have hteq : triPart (trideg e) b' = triPart (trideg e) b := by
        ext e'
        rw [coeff_triPart, coeff_triPart]
        split_ifs with he'
        · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (trideg e)]
          · simp [coeff_triPart, he']
          · intro d _ hd; simp [coeff_triPart, show trideg e' ≠ d from fun heq => hd (heq.symm.trans he')]
          · intro hnot; exact absurd hcoeff.2 hnot
        · rfl
      rw [hteq]
      exact (mem_filter.mp hcoeff.2).2
    have hta_not_q : triPart da a' ∉ 𝔮 := fun hm =>
      hta_ne (Ideal.subset_span ⟨hm, da, isTriHomog_triPart da a'⟩)
    have htb_not_q : triPart db b' ∉ 𝔮 := fun hm =>
      htb_ne (Ideal.subset_span ⟨hm, db, isTriHomog_triPart db b'⟩)
    have hprod_mem : triPart da a' * triPart db b' ∈ 𝔮 := by
      rw [← triPart_mul_top hda hdb]
      exact h𝔮'_le (h𝔮'_hom (a' * b') hab' _)
    rcases hprime.mem_or_mem hprod_mem with h | h
    · exact hta_not_q h
    · exact htb_not_q h
  have heq : 𝔮' = 𝔮 := le_antisymm h𝔮'_le (h𝔮.2 ⟨h𝔮'_prime, hI_le⟩ h𝔮'_le)
  exact heq ▸ h𝔮'_hom

/-- **Prime-avoidance sum-of-dimensions inequality (Step 3 of 3D Bézout):**
For any finite set `s` of pairwise incomparable tri-homogeneous prime ideals containing `I` and
avoiding `X₀, Y₀, Z₀`, there exists a fixed shift `e` such that for all `d`:
`∑_{𝔮 ∈ s} qDim 𝔮 d ≤ qDim I (d + e)`. -/
theorem sum_qDim_le_of_incomparable {I : Ideal TriS} (s : Finset (Ideal TriS))
    (hs_prime : ∀ 𝔮 ∈ s, 𝔮.IsPrime)
    (hs_hom : ∀ 𝔮 ∈ s, IsTriHomogIdeal 𝔮)
    (hs_ge : ∀ 𝔮 ∈ s, I ≤ 𝔮)
    (hs_incomp : ∀ 𝔮₁ ∈ s, ∀ 𝔮₂ ∈ s, 𝔮₁ ≤ 𝔮₂ → 𝔮₁ = 𝔮₂)
    (hs_rel : ∀ 𝔮 ∈ s,
      MvPolynomial.X (0 : Fin 6) ∉ 𝔮 ∧ MvPolynomial.X (2 : Fin 6) ∉ 𝔮 ∧
        MvPolynomial.X (4 : Fin 6) ∉ 𝔮) :
    ∃ e : ℕ × ℕ × ℕ, ∀ d : ℕ × ℕ × ℕ,
      ∑ 𝔮 ∈ s, qDim 𝔮 d ≤ qDim I (d.1 + e.1, d.2.1 + e.2.1, d.2.2 + e.2.2) := by
  classical
  -- For each 𝔮 ∈ s, build a tri-homogeneous element `u_𝔮 ∈ (⋂_{𝔭 ≠ 𝔮} 𝔭) \ 𝔮`
  have hex : ∀ 𝔮 ∈ s, ∃ (d_q : ℕ × ℕ × ℕ) (u : TriS),
      IsTriHomog d_q u ∧ u ∉ 𝔮 ∧ ∀ 𝔭 ∈ s, 𝔭 ≠ 𝔮 → u ∈ 𝔭 := by
    intro 𝔮 h𝔮
    have hpair : ∀ 𝔭 ∈ s.erase 𝔮, ∃ (d_p : ℕ × ℕ × ℕ) (v : TriS),
        IsTriHomog d_p v ∧ v ∈ 𝔭 ∧ v ∉ 𝔮 := by
      intro 𝔭 h𝔭
      have h𝔭s : 𝔭 ∈ s := (mem_erase.mp h𝔭).2
      have hne : 𝔭 ≠ 𝔮 := (mem_erase.mp h𝔭).1
      have hnotle : ¬ 𝔭 ≤ 𝔮 := fun hle => hne (hs_incomp 𝔭 h𝔭s 𝔮 h𝔮 hle)
      obtain ⟨f, hf𝔭, hf𝔮⟩ := Set.not_subset.mp hnotle
      have hex_d : ∃ dp ∈ f.support.image trideg, triPart dp f ∉ 𝔮 := by
        by_contra hall
        push Not at hall
        apply hf𝔮
        rw [← sum_triPart_eq f]
        exact Ideal.sum_mem _ hall
      obtain ⟨dp, _, hdp⟩ := hex_d
      exact ⟨dp, triPart dp f, isTriHomog_triPart dp f, hs_hom 𝔭 h𝔭s f hf𝔭 dp, hdp⟩
    choose dp vp hvp using hpair
    let S' := (s.erase 𝔮).attach
    refine ⟨(∑ x ∈ S', (dp x.1 x.2).1, ∑ x ∈ S', (dp x.1 x.2).2.1, ∑ x ∈ S', (dp x.1 x.2).2.2),
      ∏ x ∈ S', vp x.1 x.2, ?_, ?_, ?_⟩
    · -- Product of tri-homogeneous polynomials is tri-homogeneous
      induction S' using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty]
        intro e he
        rw [MvPolynomial.support_one, mem_singleton] at he
        subst he; exact trideg_zero
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
        exact isTriHomog_mul (hvp a.1 a.2).1 ih
    · -- Product of elements outside prime 𝔮 is outside 𝔮
      have hpr := hs_prime 𝔮 h𝔮
      induction S' using Finset.induction_on with
      | empty => simpa using hpr.one_notMem
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]
        intro hmem
        rcases hpr.mem_or_mem hmem with h1 | h2
        · exact (hvp a.1 a.2).2.2 h1
        · exact ih h2
    · intro 𝔭 h𝔭s hne
      have hmem : (⟨𝔭, mem_erase.mpr ⟨hne, h𝔭s⟩⟩ : {x // x ∈ s.erase 𝔮}) ∈ S' := mem_attach _ _
      rw [← Finset.mul_prod_erase S' _ hmem]
      exact Ideal.mul_mem_right _ _ (hvp 𝔭 (mem_erase.mpr ⟨hne, h𝔭s⟩)).2.1
  choose dq uq huq using hex
  -- Pad all `u_𝔮` to a uniform tridegree `e` using `X₀, Y₀, Z₀`
  let e1 : ℕ := s.attach.sup fun x => (dq x.1 x.2).1
  let e2 : ℕ := s.attach.sup fun x => (dq x.1 x.2).2.1
  let e3 : ℕ := s.attach.sup fun x => (dq x.1 x.2).2.2
  let e : ℕ × ℕ × ℕ := (e1, e2, e3)
  have hX0h : IsTriHomog (1, 0, 0) (MvPolynomial.X (0 : Fin 6) : TriS) := by
    intro a ha; rw [MvPolynomial.X, MvPolynomial.support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, mem_singleton] at ha; subst ha; simp [trideg]
  have hY0h : IsTriHomog (0, 1, 0) (MvPolynomial.X (2 : Fin 6) : TriS) := by
    intro a ha; rw [MvPolynomial.X, MvPolynomial.support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, mem_singleton] at ha; subst ha; simp [trideg]
  have hZ0h : IsTriHomog (0, 0, 1) (MvPolynomial.X (4 : Fin 6) : TriS) := by
    intro a ha; rw [MvPolynomial.X, MvPolynomial.support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, mem_singleton] at ha; subst ha; simp [trideg]
  have hpow_hom : ∀ (n : ℕ) (k : Fin 6) (dk : ℕ × ℕ × ℕ),
      IsTriHomog dk (MvPolynomial.X k : TriS) →
      IsTriHomog (n * dk.1, n * dk.2.1, n * dk.2.2) ((MvPolynomial.X k : TriS) ^ n) := by
    intro n k dk hdk
    induction n with
    | zero =>
      simp only [zero_mul, pow_zero]
      intro a ha; rw [MvPolynomial.support_one, mem_singleton] at ha; subst ha; exact trideg_zero
    | succ n ih =>
      rw [pow_succ]
      have h1 := isTriHomog_mul ih hdk
      convert h1 using 1
      ext <;> dsimp <;> ring
  let pad (x : {𝔮 // 𝔮 ∈ s}) : TriS :=
    uq x.1 x.2 * (MvPolynomial.X (0 : Fin 6) ^ (e1 - (dq x.1 x.2).1) *
      (MvPolynomial.X (2 : Fin 6) ^ (e2 - (dq x.1 x.2).2.1) *
        MvPolynomial.X (4 : Fin 6) ^ (e3 - (dq x.1 x.2).2.2)))
  have hpad_hom : ∀ x : {𝔮 // 𝔮 ∈ s}, IsTriHomog e (pad x) := by
    intro x
    have h1 : (dq x.1 x.2).1 ≤ e1 := Finset.le_sup (f := fun y : {𝔮 // 𝔮 ∈ s} => (dq y.1 y.2).1) (mem_attach _ x)
    have h2 : (dq x.1 x.2).2.1 ≤ e2 := Finset.le_sup (f := fun y : {𝔮 // 𝔮 ∈ s} => (dq y.1 y.2).2.1) (mem_attach _ x)
    have h3 : (dq x.1 x.2).2.2 ≤ e3 := Finset.le_sup (f := fun y : {𝔮 // 𝔮 ∈ s} => (dq y.1 y.2).2.2) (mem_attach _ x)
    have hm := isTriHomog_mul (huq x.1 x.2).1
      (isTriHomog_mul (hpow_hom (e1 - (dq x.1 x.2).1) 0 (1, 0, 0) hX0h)
        (isTriHomog_mul (hpow_hom (e2 - (dq x.1 x.2).2.1) 2 (0, 1, 0) hY0h)
          (hpow_hom (e3 - (dq x.1 x.2).2.2) 4 (0, 0, 1) hZ0h)))
    convert hm using 1
    ext <;> dsimp [e] <;> omega
  have hpad_notMem : ∀ x : {𝔮 // 𝔮 ∈ s}, pad x ∉ x.1 := by
    intro x hmem
    have hpr := hs_prime x.1 x.2
    have hrel := hs_rel x.1 x.2
    rcases hpr.mem_or_mem hmem with h1 | h2
    · exact (huq x.1 x.2).2.1 h1
    · rcases hpr.mem_or_mem h2 with h3 | h4
      · exact hrel.1 (hpr.mem_of_pow_mem _ h3)
      · rcases hpr.mem_or_mem h4 with h5 | h6
        · exact hrel.2.1 (hpr.mem_of_pow_mem _ h5)
        · exact hrel.2.2 (hpr.mem_of_pow_mem _ h6)
  have hpad_mem : ∀ x y : {𝔮 // 𝔮 ∈ s}, y ≠ x → pad x ∈ y.1 := by
    intro x y hne
    exact Ideal.mul_mem_right _ _ ((huq x.1 x.2).2.2 y.1 y.2 (fun h => hne (Subtype.ext h)))
  refine ⟨e, fun d => ?_⟩
  set de : ℕ × ℕ × ℕ := (d.1 + e.1, d.2.1 + e.2.1, d.2.2 + e.2.2)
  let Q (x : {𝔮 // 𝔮 ∈ s}) := triSub d ⧸ (x.1.restrictScalars ℚ).comap (triSub d).subtype
  let Qe (x : {𝔮 // 𝔮 ∈ s}) := triSub de ⧸ (x.1.restrictScalars ℚ).comap (triSub de).subtype
  let QI := triSub de ⧸ (I.restrictScalars ℚ).comap (triSub de).subtype
  let π : QI →ₗ[ℚ] (∀ x : {𝔮 // 𝔮 ∈ s}, Qe x) :=
    LinearMap.pi fun x =>
      Submodule.mapQ ((I.restrictScalars ℚ).comap (triSub de).subtype)
        ((x.1.restrictScalars ℚ).comap (triSub de).subtype) LinearMap.id
        (fun g hg => hs_ge x.1 x.2 hg)
  let mulPad (x : {𝔮 // 𝔮 ∈ s}) : triSub d →ₗ[ℚ] triSub de :=
    { toFun := fun g => ⟨g.1 * pad x, isTriHomog_mul g.2 (hpad_hom x)⟩
      map_add' := fun a b => by ext; simp [add_mul]
      map_smul' := fun c a => by ext; simp }
  let ι_x (x : {𝔮 // 𝔮 ∈ s}) : Q x →ₗ[ℚ] Qe x :=
    Submodule.mapQ ((x.1.restrictScalars ℚ).comap (triSub d).subtype)
      ((x.1.restrictScalars ℚ).comap (triSub de).subtype) (mulPad x)
      (fun g hg => Ideal.mul_mem_right (pad x) x.1 hg)
  let ι : (∀ x : {𝔮 // 𝔮 ∈ s}, Q x) →ₗ[ℚ] (∀ x : {𝔮 // 𝔮 ∈ s}, Qe x) :=
    LinearMap.pi fun x => (ι_x x).comp (LinearMap.proj x)
  have hι_inj : Function.Injective ι := by
    intro f₁ f₂ hf
    have hker : f₁ - f₂ ∈ LinearMap.ker ι := by
      rw [LinearMap.mem_ker, show ι (f₁ - f₂) = ι f₁ - ι f₂ from map_sub ι f₁ f₂, hf]
      exact sub_self (ι f₂)
    have h0 : f₁ - f₂ = 0 := by
      ext x
      have hfx : ι_x x ((f₁ - f₂) x) = 0 := congrFun hker x
      obtain ⟨g, hg⟩ := Submodule.mkQ_surjective ((x.1.restrictScalars ℚ).comap (triSub d).subtype) ((f₁ - f₂) x)
      rw [← hg] at hfx ⊢
      change Submodule.Quotient.mk (mulPad x g) = 0 at hfx
      rw [Submodule.Quotient.mk_eq_zero] at hfx
      change g.1 * pad x ∈ x.1 at hfx
      have hgx : g.1 ∈ x.1 := ((hs_prime x.1 x.2).mem_or_mem hfx).resolve_right (hpad_notMem x)
      exact (Submodule.Quotient.mk_eq_zero _).mpr hgx
    exact sub_eq_zero.mp h0
  have hrange : LinearMap.range ι ≤ LinearMap.range π := by
    rintro v ⟨f, rfl⟩
    choose g hg using fun x : {𝔮 // 𝔮 ∈ s} =>
      Submodule.mkQ_surjective ((x.1.restrictScalars ℚ).comap (triSub d).subtype) (f x)
    let G : triSub de := ∑ x : {𝔮 // 𝔮 ∈ s}, mulPad x (g x)
    refine ⟨Submodule.Quotient.mk G, ?_⟩
    ext y
    change Submodule.Quotient.mk G = ι_x y (f y)
    rw [← hg y]
    change Submodule.Quotient.mk G = Submodule.Quotient.mk (mulPad y (g y))
    rw [Submodule.Quotient.eq]
    have hGval : (G - mulPad y (g y)).1 =
        (∑ x : {𝔮 // 𝔮 ∈ s}, (g x).1 * pad x) - (g y).1 * pad y := by
      simp [G, mulPad]
    change (G - mulPad y (g y)).1 ∈ y.1
    rw [hGval, ← Finset.add_sum_erase Finset.univ (fun x : {𝔮 // 𝔮 ∈ s} => (g x).1 * pad x) (mem_univ y),
      add_sub_cancel_left]
    exact Ideal.sum_mem _ fun x hx =>
      Ideal.mul_mem_left y.1 _ (hpad_mem x y (Ne.symm (mem_erase.mp hx).1))
  have : ∀ x : {𝔮 // 𝔮 ∈ s}, Module.Free ℚ (Q x) := fun _ => Module.Free.of_divisionRing _ _
  have hfin1 : Module.finrank ℚ (∀ x : {𝔮 // 𝔮 ∈ s}, Q x) = ∑ 𝔮 ∈ s, qDim 𝔮 d := by
    rw [Module.finrank_pi_fintype, ← Finset.sum_coe_sort s (fun 𝔮 => qDim 𝔮 d)]
    rfl
  have hfin2 : Module.finrank ℚ (LinearMap.range ι) = Module.finrank ℚ (∀ x : {𝔮 // 𝔮 ∈ s}, Q x) :=
    LinearMap.finrank_range_of_inj hι_inj
  have hfin3 : Module.finrank ℚ (LinearMap.range ι) ≤ Module.finrank ℚ (LinearMap.range π) :=
    Submodule.finrank_mono hrange
  have hfin4 : Module.finrank ℚ (LinearMap.range π) ≤ qDim I de :=
    LinearMap.finrank_range_le π
  omega

/-! ### Point ideals, Lagrange interpolation, and exact 3D Bézout bounds -/

/-- Evaluation of a tri-homogeneous polynomial at an affine point `(x, y, Y) ∈ ℚ³`:
sets `(X₀, X₁; Y₀, Y₁; Z₀, Z₁) ↦ (1, x; 1, y; 1, Y)`. -/
noncomputable def evalTri (p : ℚ × ℚ × ℚ) : TriS →+* ℚ :=
  MvPolynomial.eval fun k : Fin 6 =>
    match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => p.1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => p.2.1
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => p.2.2

/-- The tri-homogeneous point ideal `𝔪_p = (X₁ - x X₀, Y₁ - y Y₀, Z₁ - Y Z₀)` of `p ∈ ℚ³`. -/
noncomputable def ptIdeal (p : ℚ × ℚ × ℚ) : Ideal TriS :=
  Ideal.span {MvPolynomial.X 1 - MvPolynomial.C p.1 * MvPolynomial.X 0,
    MvPolynomial.X 3 - MvPolynomial.C p.2.1 * MvPolynomial.X 2,
    MvPolynomial.X 5 - MvPolynomial.C p.2.2 * MvPolynomial.X 4}

private theorem isTriHomog_X (k : Fin 6) :
    IsTriHomog (match k with
      | ⟨0, _⟩ => (1, 0, 0) | ⟨1, _⟩ => (1, 0, 0)
      | ⟨2, _⟩ => (0, 1, 0) | ⟨3, _⟩ => (0, 1, 0)
      | ⟨4, _⟩ => (0, 0, 1) | ⟨5, _⟩ => (0, 0, 1)) (MvPolynomial.X k : TriS) := by
  intro e he
  rw [MvPolynomial.X, MvPolynomial.support_monomial] at he
  simp only [one_ne_zero, ↓reduceIte, mem_singleton] at he
  subst he
  fin_cases k <;> simp [trideg]

private theorem isTriHomog_sub_CX {d : ℕ × ℕ × ℕ} {f g : TriS} (c : ℚ)
    (hf : IsTriHomog d f) (hg : IsTriHomog d g) :
    IsTriHomog d (f - MvPolynomial.C c * g) := by
  have h1 : f - MvPolynomial.C c * g = f + (-c) • g := by
    rw [sub_eq_add_neg, neg_smul, MvPolynomial.C_mul']
  rw [h1]
  exact (triSub d).add_mem hf ((triSub d).smul_mem (-c) hg)

theorem ptIdeal_isTriHomog (p : ℚ × ℚ × ℚ) : IsTriHomogIdeal (ptIdeal p) := by
  refine isTriHomogIdeal_span fun f hf => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨(1, 0, 0), isTriHomog_sub_CX p.1 (isTriHomog_X 1) (isTriHomog_X 0)⟩
  · exact ⟨(0, 1, 0), isTriHomog_sub_CX p.2.1 (isTriHomog_X 3) (isTriHomog_X 2)⟩
  · exact ⟨(0, 0, 1), isTriHomog_sub_CX p.2.2 (isTriHomog_X 5) (isTriHomog_X 4)⟩

private noncomputable def ptHom (p : ℚ × ℚ × ℚ) : TriS →+* MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 6 =>
    match k with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => MvPolynomial.C p.1 * MvPolynomial.X 0
    | ⟨2, _⟩ => MvPolynomial.X 1
    | ⟨3, _⟩ => MvPolynomial.C p.2.1 * MvPolynomial.X 1
    | ⟨4, _⟩ => MvPolynomial.X 2
    | ⟨5, _⟩ => MvPolynomial.C p.2.2 * MvPolynomial.X 2

private noncomputable def ptSec : MvPolynomial (Fin 3) ℚ →+* TriS :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 3 =>
    match k with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => MvPolynomial.X 2
    | ⟨2, _⟩ => MvPolynomial.X 4

theorem ptIdeal_eq_ker (p : ℚ × ℚ × ℚ) : ptIdeal p = RingHom.ker (ptHom p) := by
  apply le_antisymm
  · rw [ptIdeal, Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl <;>
      simp [RingHom.mem_ker, ptHom]
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hmod : ∀ g : TriS, ptSec (ptHom p g) - g ∈ ptIdeal p := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        simp [ptHom, ptSec]
      | add g₁ g₂ ih₁ ih₂ =>
        have : ptSec (ptHom p (g₁ + g₂)) - (g₁ + g₂) =
            (ptSec (ptHom p g₁) - g₁) + (ptSec (ptHom p g₂) - g₂) := by
          simp only [map_add]; ring
        rw [this]
        exact Ideal.add_mem _ ih₁ ih₂
      | mul_X g k ih =>
        have hk : ptSec (ptHom p (MvPolynomial.X k)) - MvPolynomial.X k ∈ ptIdeal p := by
          fin_cases k
          · change ptSec (ptHom p (MvPolynomial.X 0)) - MvPolynomial.X 0 ∈ ptIdeal p
            simp [ptHom, ptSec]
          · change ptSec (ptHom p (MvPolynomial.X 1)) - MvPolynomial.X 1 ∈ ptIdeal p
            simp only [ptHom, ptSec, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C]
            rw [show MvPolynomial.C p.1 * MvPolynomial.X (0 : Fin 6) - MvPolynomial.X 1 =
              -(MvPolynomial.X 1 - MvPolynomial.C p.1 * MvPolynomial.X 0) by ring]
            exact (ptIdeal p).neg_mem (Ideal.subset_span (by simp))
          · change ptSec (ptHom p (MvPolynomial.X 2)) - MvPolynomial.X 2 ∈ ptIdeal p
            simp [ptHom, ptSec]
          · change ptSec (ptHom p (MvPolynomial.X 3)) - MvPolynomial.X 3 ∈ ptIdeal p
            simp only [ptHom, ptSec, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C]
            rw [show MvPolynomial.C p.2.1 * MvPolynomial.X (2 : Fin 6) - MvPolynomial.X 3 =
              -(MvPolynomial.X 3 - MvPolynomial.C p.2.1 * MvPolynomial.X 2) by ring]
            exact (ptIdeal p).neg_mem (Ideal.subset_span (by simp))
          · change ptSec (ptHom p (MvPolynomial.X 4)) - MvPolynomial.X 4 ∈ ptIdeal p
            simp [ptHom, ptSec]
          · change ptSec (ptHom p (MvPolynomial.X 5)) - MvPolynomial.X 5 ∈ ptIdeal p
            simp only [ptHom, ptSec, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C]
            rw [show MvPolynomial.C p.2.2 * MvPolynomial.X (4 : Fin 6) - MvPolynomial.X 5 =
              -(MvPolynomial.X 5 - MvPolynomial.C p.2.2 * MvPolynomial.X 4) by ring]
            exact (ptIdeal p).neg_mem (Ideal.subset_span (by simp))
        have hdecomp : ptSec (ptHom p (g * MvPolynomial.X k)) - g * MvPolynomial.X k =
            (ptSec (ptHom p g) - g) * ptSec (ptHom p (MvPolynomial.X k)) +
              g * (ptSec (ptHom p (MvPolynomial.X k)) - MvPolynomial.X k) := by
          simp only [map_mul]; ring
        rw [hdecomp]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ hk)
    have h1 := hmod f
    rw [hf, map_zero, zero_sub] at h1
    simpa using (ptIdeal p).neg_mem h1

instance ptIdeal_isPrime (p : ℚ × ℚ × ℚ) : (ptIdeal p).IsPrime := by
  rw [ptIdeal_eq_ker]
  exact RingHom.ker_isPrime (ptHom p)

theorem ptIdeal_notMem_vars (p : ℚ × ℚ × ℚ) :
    MvPolynomial.X (0 : Fin 6) ∉ ptIdeal p ∧ MvPolynomial.X (2 : Fin 6) ∉ ptIdeal p ∧
      MvPolynomial.X (4 : Fin 6) ∉ ptIdeal p := by
  rw [ptIdeal_eq_ker]
  refine ⟨?_, ?_, ?_⟩ <;> simp [RingHom.mem_ker, ptHom, MvPolynomial.X_ne_zero]

theorem ptHom_of_isTriHomog (p : ℚ × ℚ × ℚ) {d : ℕ × ℕ × ℕ} {F : TriS} (hF : IsTriHomog d F) :
    ptHom p F = MvPolynomial.C (evalTri p F) *
      (MvPolynomial.X (0 : Fin 3) ^ d.1 * MvPolynomial.X 1 ^ d.2.1 * MvPolynomial.X 2 ^ d.2.2) := by
  have hexp : ∀ e : Fin 6 →₀ ℕ, trideg e = d →
      ptHom p (MvPolynomial.monomial e (F.coeff e)) =
        MvPolynomial.C (evalTri p (MvPolynomial.monomial e (F.coeff e))) *
          (MvPolynomial.X (0 : Fin 3) ^ d.1 * MvPolynomial.X 1 ^ d.2.1 * MvPolynomial.X 2 ^ d.2.2) := by
    intro e he
    have he1 : e 0 + e 1 = d.1 := congrArg Prod.fst he
    have he2 : e 2 + e 3 = d.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) he
    have he3 : e 4 + e 5 = d.2.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) he
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_prod, map_prod, Fin.prod_univ_six, Fin.prod_univ_six]
    simp only [ptHom, evalTri, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval_C, MvPolynomial.eval_X, map_pow, map_one, one_pow, one_mul, mul_pow, map_mul]
    rw [← he1, ← he2, ← he3, pow_add, pow_add, pow_add]
    ring
  rw [F.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => hexp e (hF e he)

theorem mem_ptIdeal_iff_evalTri (p : ℚ × ℚ × ℚ) {d : ℕ × ℕ × ℕ} {F : TriS} (hF : IsTriHomog d F) :
    F ∈ ptIdeal p ↔ evalTri p F = 0 := by
  rw [ptIdeal_eq_ker, RingHom.mem_ker, ptHom_of_isTriHomog p hF, mul_eq_zero]
  have hX : (MvPolynomial.X (0 : Fin 3) ^ d.1 * MvPolynomial.X 1 ^ d.2.1 *
      MvPolynomial.X 2 ^ d.2.2 : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  simp [hX]

/-- Every point ideal `ptIdeal p` has height at least `3` in `TriS`. -/
theorem three_le_height_ptIdeal (p : ℚ × ℚ × ℚ) : (3 : ℕ∞) ≤ (ptIdeal p).height := by
  let φ₁ : TriS →+* MvPolynomial (Fin 5) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 6 =>
      match k with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.C p.1 * MvPolynomial.X 0
      | ⟨2, _⟩ => MvPolynomial.X 1
      | ⟨3, _⟩ => MvPolynomial.X 2
      | ⟨4, _⟩ => MvPolynomial.X 3
      | ⟨5, _⟩ => MvPolynomial.X 4
  let φ₂ : TriS →+* MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 6 =>
      match k with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.C p.1 * MvPolynomial.X 0
      | ⟨2, _⟩ => MvPolynomial.X 1
      | ⟨3, _⟩ => MvPolynomial.C p.2.1 * MvPolynomial.X 1
      | ⟨4, _⟩ => MvPolynomial.X 2
      | ⟨5, _⟩ => MvPolynomial.X 3
  let ψ₁₂ : MvPolynomial (Fin 5) ℚ →+* MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 5 =>
      match k with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 1
      | ⟨2, _⟩ => MvPolynomial.C p.2.1 * MvPolynomial.X 1
      | ⟨3, _⟩ => MvPolynomial.X 2
      | ⟨4, _⟩ => MvPolynomial.X 3
  let ψ₂₃ : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 4 =>
      match k with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 1
      | ⟨2, _⟩ => MvPolynomial.X 2
      | ⟨3, _⟩ => MvPolynomial.C p.2.2 * MvPolynomial.X 2
  have hcomp12 : ψ₁₂.comp φ₁ = φ₂ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [φ₁, φ₂, ψ₁₂]
    · intro k; fin_cases k <;> simp [φ₁, φ₂, ψ₁₂]
  have hcomp23 : ψ₂₃.comp φ₂ = ptHom p := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [φ₂, ptHom, ψ₂₃]
    · intro k; fin_cases k <;> simp [φ₂, ptHom, ψ₂₃]
  let P₀ : PrimeSpectrum TriS := ⟨⊥, Ideal.isPrime_bot⟩
  let P₁ : PrimeSpectrum TriS := ⟨RingHom.ker φ₁, RingHom.ker_isPrime φ₁⟩
  let P₂ : PrimeSpectrum TriS := ⟨RingHom.ker φ₂, RingHom.ker_isPrime φ₂⟩
  let P₃ : PrimeSpectrum TriS := ⟨ptIdeal p, ptIdeal_isPrime p⟩
  have h01 : P₀ < P₁ := by
    refine lt_of_le_of_ne bot_le fun heq => ?_
    have hm : MvPolynomial.X 1 - MvPolynomial.C p.1 * MvPolynomial.X 0 ∈ RingHom.ker φ₁ := by
      simp [RingHom.mem_ker, φ₁]
    have h0 : MvPolynomial.X 1 - MvPolynomial.C p.1 * MvPolynomial.X 0 = (0 : TriS) := by
      have : RingHom.ker φ₁ = ⊥ := congrArg PrimeSpectrum.asIdeal heq.symm
      rw [← Ideal.mem_bot, ← this]; exact hm
    have hc := congrArg (fun f : TriS => f.coeff (Finsupp.single (1 : Fin 6) 1)) h0
    simp [MvPolynomial.coeff_X, MvPolynomial.C_mul', Finsupp.single_eq_single_iff] at hc
  have h12 : P₁ < P₂ := by
    have hle : P₁ ≤ P₂ := by
      intro f hf
      change φ₂ f = 0
      rw [← hcomp12, RingHom.comp_apply, show φ₁ f = 0 from hf, map_zero]
    refine lt_of_le_of_ne hle fun heq => ?_
    have hm : MvPolynomial.X 3 - MvPolynomial.C p.2.1 * MvPolynomial.X 2 ∈ RingHom.ker φ₂ := by
      simp [RingHom.mem_ker, φ₂]
    have h1 : MvPolynomial.X 3 - MvPolynomial.C p.2.1 * MvPolynomial.X 2 ∈ RingHom.ker φ₁ := by
      have : RingHom.ker φ₂ = RingHom.ker φ₁ := congrArg PrimeSpectrum.asIdeal heq.symm
      rw [← this]; exact hm
    rw [RingHom.mem_ker] at h1
    have hc := congrArg (fun f : MvPolynomial (Fin 5) ℚ => f.coeff (Finsupp.single (2 : Fin 5) 1)) h1
    simp [φ₁, MvPolynomial.coeff_X, MvPolynomial.C_mul', Finsupp.single_eq_single_iff] at hc
  have h23 : P₂ < P₃ := by
    have hle : P₂ ≤ P₃ := by
      intro f hf
      change f ∈ ptIdeal p
      rw [ptIdeal_eq_ker, RingHom.mem_ker, ← hcomp23, RingHom.comp_apply, show φ₂ f = 0 from hf,
        map_zero]
    refine lt_of_le_of_ne hle fun heq => ?_
    have hm : MvPolynomial.X 5 - MvPolynomial.C p.2.2 * MvPolynomial.X 4 ∈ ptIdeal p :=
      Ideal.subset_span (by simp)
    have h2 : MvPolynomial.X 5 - MvPolynomial.C p.2.2 * MvPolynomial.X 4 ∈ RingHom.ker φ₂ := by
      have : ptIdeal p = RingHom.ker φ₂ := congrArg PrimeSpectrum.asIdeal heq.symm
      rw [← this]; exact hm
    rw [RingHom.mem_ker] at h2
    have hc := congrArg (fun f : MvPolynomial (Fin 4) ℚ => f.coeff (Finsupp.single (3 : Fin 4) 1)) h2
    simp [φ₂, MvPolynomial.coeff_X, MvPolynomial.C_mul', Finsupp.single_eq_single_iff] at hc
  let hchain : LTSeries (PrimeSpectrum TriS) :=
    { length := 3
      toFun := fun i => match i with | ⟨0, _⟩ => P₀ | ⟨1, _⟩ => P₁ | ⟨2, _⟩ => P₂ | ⟨3, _⟩ => P₃
      step := fun i => by fin_cases i <;> assumption }
  change (3 : ℕ∞) ≤ P₃.asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight]
  simpa [hchain, RelSeries.last] using Order.length_le_height_last (p := hchain)

/-- **Lagrange interpolation on `ℙ¹ × ℙ¹ × ℙ¹`:** for any finite set `Z ⊂ ℚ³` and any ideal
`I` contained in `ptIdeal p` for all `p ∈ Z`, `Z.card ≤ qDim I (d₁, d₂, d₃)` whenever
`Z.card ≤ d₁, d₂, d₃`. -/
theorem card_le_qDim {I : Ideal TriS} (Z : Finset (ℚ × ℚ × ℚ))
    (hZ : ∀ p ∈ Z, I ≤ ptIdeal p) {d : ℕ × ℕ × ℕ}
    (h1 : Z.card ≤ d.1) (h2 : Z.card ≤ d.2.1) (h3 : Z.card ≤ d.2.2) :
    Z.card ≤ qDim I d := by
  classical
  let ev : triSub d →ₗ[ℚ] (Z → ℚ) :=
    { toFun := fun f p => evalTri p.1 f.1
      map_add' := fun a b => by ext p; simp
      map_smul' := fun c a => by
        ext p
        change evalTri p.1 (c • a.1) = c * evalTri p.1 a.1
        rw [Algebra.smul_def, map_mul]
        simp [evalTri] }
  have hker : (I.restrictScalars ℚ).comap (triSub d).subtype ≤ LinearMap.ker ev := by
    intro f hf
    rw [LinearMap.mem_ker]
    ext p
    exact (mem_ptIdeal_iff_evalTri p.1 f.2).mp (hZ p.1 p.2 hf)
  let evQ : (triSub d ⧸ (I.restrictScalars ℚ).comap (triSub d).subtype) →ₗ[ℚ] (Z → ℚ) :=
    Submodule.liftQ _ ev hker
  have hsurj : Function.Surjective evQ := by
    -- Build indicator polynomial `δ_p ∈ triSub d` for each `p ∈ Z`
    have hind : ∀ p ∈ Z, ∃ f : triSub d, evalTri p f.1 = 1 ∧ ∀ q ∈ Z, q ≠ p → evalTri q f.1 = 0 := by
      intro p hp
      let fac (q : ℚ × ℚ × ℚ) : TriS :=
        if q.1 ≠ p.1 then
          MvPolynomial.C (p.1 - q.1)⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C q.1 * MvPolynomial.X 0) *
            (MvPolynomial.X 2 * MvPolynomial.X 4)
        else if q.2.1 ≠ p.2.1 then
          MvPolynomial.X 0 *
            (MvPolynomial.C (p.2.1 - q.2.1)⁻¹ * (MvPolynomial.X 3 - MvPolynomial.C q.2.1 * MvPolynomial.X 2)) *
            MvPolynomial.X 4
        else
          (MvPolynomial.X 0 * MvPolynomial.X 2) *
            (MvPolynomial.C (p.2.2 - q.2.2)⁻¹ * (MvPolynomial.X 5 - MvPolynomial.C q.2.2 * MvPolynomial.X 4))
      have hfac_hom : ∀ q, IsTriHomog (1, 1, 1) (fac q) := by
        intro q
        simp only [fac]
        split_ifs
        · have hA := (triSub (1, 0, 0)).smul_mem (p.1 - q.1)⁻¹
            (isTriHomog_sub_CX q.1 (isTriHomog_X 1) (isTriHomog_X 0))
          rw [← MvPolynomial.C_mul'] at hA
          exact isTriHomog_mul hA (isTriHomog_mul (isTriHomog_X 2) (isTriHomog_X 4))
        · have hB := (triSub (0, 1, 0)).smul_mem (p.2.1 - q.2.1)⁻¹
            (isTriHomog_sub_CX q.2.1 (isTriHomog_X 3) (isTriHomog_X 2))
          rw [← MvPolynomial.C_mul'] at hB
          exact isTriHomog_mul (isTriHomog_mul (isTriHomog_X 0) hB) (isTriHomog_X 4)
        · have hC := (triSub (0, 0, 1)).smul_mem (p.2.2 - q.2.2)⁻¹
            (isTriHomog_sub_CX q.2.2 (isTriHomog_X 5) (isTriHomog_X 4))
          rw [← MvPolynomial.C_mul'] at hC
          exact isTriHomog_mul (isTriHomog_mul (isTriHomog_X 0) (isTriHomog_X 2)) hC
      have hfac_p : ∀ q, q ≠ p → evalTri p (fac q) = 1 := by
        intro q hqp
        simp only [fac]
        split_ifs with h1 h2
        · have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
          simp [evalTri, inv_mul_cancel₀ hne]
        · have hne : p.2.1 - q.2.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
          simp [evalTri, inv_mul_cancel₀ hne]
        · push Not at h1 h2
          have h3 : q.2.2 ≠ p.2.2 := fun h3 => hqp (Prod.ext h1 (Prod.ext h2 h3))
          have hne : p.2.2 - q.2.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
          simp [evalTri, inv_mul_cancel₀ hne]
      have hfac_q : ∀ q, evalTri q (fac q) = 0 := by
        intro q; simp only [fac]; split_ifs <;> simp [evalTri]
      let m := (Z.erase p).card
      have hm1 : m ≤ d.1 := (Finset.card_erase_le).trans h1
      have hm2 : m ≤ d.2.1 := (Finset.card_erase_le).trans h2
      have hm3 : m ≤ d.2.2 := (Finset.card_erase_le).trans h3
      have hpow_hom : ∀ (n : ℕ) (k : Fin 6) (dk : ℕ × ℕ × ℕ),
          IsTriHomog dk (MvPolynomial.X k : TriS) →
          IsTriHomog (n * dk.1, n * dk.2.1, n * dk.2.2) ((MvPolynomial.X k : TriS) ^ n) := by
        intro n k dk hdk
        induction n with
        | zero =>
          simp only [zero_mul, pow_zero]
          intro a ha; rw [MvPolynomial.support_one, mem_singleton] at ha; subst ha; exact trideg_zero
        | succ n ih =>
          rw [pow_succ]; convert isTriHomog_mul ih hdk using 1; ext <;> dsimp <;> ring
      have hprod_hom : ∀ s : Finset (ℚ × ℚ × ℚ),
          IsTriHomog (s.card, s.card, s.card) (∏ q ∈ s, fac q) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [card_empty, prod_empty]
          intro a ha; rw [MvPolynomial.support_one, mem_singleton] at ha; subst ha; exact trideg_zero
        | insert a s ha ih =>
          rw [card_insert_of_notMem ha, prod_insert ha]
          convert isTriHomog_mul (hfac_hom a) ih using 1
          ext <;> dsimp <;> omega
      let F : TriS := (∏ q ∈ Z.erase p, fac q) *
        (MvPolynomial.X (0 : Fin 6) ^ (d.1 - m) *
          (MvPolynomial.X (2 : Fin 6) ^ (d.2.1 - m) *
            MvPolynomial.X (4 : Fin 6) ^ (d.2.2 - m)))
      have hFhom : IsTriHomog d F := by
        have h := isTriHomog_mul (hprod_hom (Z.erase p))
          (isTriHomog_mul (hpow_hom (d.1 - m) 0 (1, 0, 0) (isTriHomog_X 0))
            (isTriHomog_mul (hpow_hom (d.2.1 - m) 2 (0, 1, 0) (isTriHomog_X 2))
              (hpow_hom (d.2.2 - m) 4 (0, 0, 1) (isTriHomog_X 4))))
        convert h using 1
        ext <;> dsimp [m] <;> omega
      refine ⟨⟨F, hFhom⟩, ?_, ?_⟩
      · simp only [F, map_mul, map_prod, map_pow, evalTri, MvPolynomial.eval_X, one_pow, mul_one]
        exact Finset.prod_eq_one fun q hq => hfac_p q (mem_erase.mp hq).1
      · intro q hq hqp
        simp only [F, map_mul, map_prod, map_pow, evalTri, MvPolynomial.eval_X, one_pow, mul_one]
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨hqp, hq⟩) (hfac_q q)
    choose δ hδ using hind
    intro v
    let g : triSub d := ∑ p ∈ Z.attach, v p • δ p.1 p.2
    refine ⟨Submodule.Quotient.mk g, ?_⟩
    ext ⟨q, hq⟩
    change evalTri q g.1 = v ⟨q, hq⟩
    have hg1 : g.1 = ∑ p ∈ Z.attach, v p • (δ p.1 p.2).1 := by simp [g]
    rw [hg1, map_sum, Finset.sum_eq_single ⟨q, hq⟩]
    · rw [Algebra.smul_def, map_mul, (hδ q hq).1]
      simp [evalTri]
    · intro p _ hpq
      rw [Algebra.smul_def, map_mul, (hδ p.1 p.2).2 q hq (fun h => hpq (Subtype.ext h.symm)),
        mul_zero]
    · intro hnot; exact absurd (mem_attach Z ⟨q, hq⟩) hnot
  have hrank := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi, Fintype.card_coe] at hrank
  exact hrank

/-- Exact linear-growth upper bound for `qDim (span {P, Q})` along `(c₁ + M D₁, c₂ + M D₂, c₃ + M D₃)`. -/
theorem qDim_span_pair_le {P Q : TriS} {a b c D₁ D₂ D₃ : ℕ}
    (hPirr : Irreducible P) (hPhom : IsTriHomog (a, b, c) P)
    (hQhom : IsTriHomog (D₁, D₂, D₃) Q) (hQnot : Q ∉ Ideal.span {P})
    (ha : a ≤ D₁) (hb : b ≤ D₂) (hc : c ≤ D₃) (c₁ c₂ c₃ : ℕ) :
    ∃ C₀ : ℕ, ∀ M : ℕ, 2 ≤ M →
      qDim (Ideal.span {P, Q}) (c₁ + M * D₁, c₂ + M * D₂, c₃ + M * D₃) ≤
        2 * (a * D₂ * D₃ + b * D₁ * D₃ + c * D₁ * D₂) * M + C₀ := by
  have hP0 : P ≠ 0 := hPirr.ne_zero
  have hPprime : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime hP0).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr)
  have hPhomI : IsTriHomogIdeal (Ideal.span {P}) :=
    isTriHomogIdeal_span (by rintro f rfl; exact ⟨(a, b, c), hPhom⟩)
  have hPformula : ∀ A B C : ℕ, a ≤ A → b ≤ B → c ≤ C →
      qDim (Ideal.span {P}) (A, B, C) + (A - a + 1) * (B - b + 1) * (C - c + 1) =
        (A + 1) * (B + 1) * (C + 1) := by
    intro A B C hA hB hC
    have h := qDim_sup_singleton_prime (I := ⊥) isTriHomogIdeal_bot hPhom
      (by simp [hP0]) (d := (A, B, C)) hA hB hC
    rw [bot_sup_eq, qDim_bot, qDim_bot] at h
    exact h
  have hpair_eq : Ideal.span ({P, Q} : Set TriS) = Ideal.span {P} ⊔ Ideal.span {Q} := by
    rw [Set.insert_eq, Ideal.span_union]
  -- Algebraic identity over ℤ for the finite difference!
  let C₀ : ℕ :=
    a * (D₂ * (c₃ + 1) + D₃ * (c₂ + 1)) +
    b * (D₁ * (c₃ + 1) + D₃ * (c₁ + 1)) +
    c * (D₁ * (c₂ + 1) + D₂ * (c₁ + 1))
  refine ⟨C₀, fun M hM => ?_⟩
  set A := c₁ + M * D₁
  set B := c₂ + M * D₂
  set C := c₃ + M * D₃
  have hA1 : D₁ ≤ A := by
    calc D₁ = 1 * D₁ := (one_mul _).symm
      _ ≤ M * D₁ := Nat.mul_le_mul_right D₁ (by omega)
      _ ≤ c₁ + M * D₁ := Nat.le_add_left _ _
  have hB1 : D₂ ≤ B := by
    calc D₂ = 1 * D₂ := (one_mul _).symm
      _ ≤ M * D₂ := Nat.mul_le_mul_right D₂ (by omega)
      _ ≤ c₂ + M * D₂ := Nat.le_add_left _ _
  have hC1 : D₃ ≤ C := by
    calc D₃ = 1 * D₃ := (one_mul _).symm
      _ ≤ M * D₃ := Nat.mul_le_mul_right D₃ (by omega)
      _ ≤ c₃ + M * D₃ := Nat.le_add_left _ _
  have hA2 : a ≤ A - D₁ := by
    have : 2 * D₁ ≤ M * D₁ := Nat.mul_le_mul_right D₁ hM
    omega
  have hB2 : b ≤ B - D₂ := by
    have : 2 * D₂ ≤ M * D₂ := Nat.mul_le_mul_right D₂ hM
    omega
  have hC2 : c ≤ C - D₃ := by
    have : 2 * D₃ ≤ M * D₃ := Nat.mul_le_mul_right D₃ hM
    omega
  have hstep := qDim_sup_singleton_prime hPhomI hQhom hQnot (d := (A, B, C)) hA1 hB1 hC1
  rw [← hpair_eq] at hstep
  have hP1 := hPformula A B C (ha.trans hA1) (hb.trans hB1) (hc.trans hC1)
  have hP2 := hPformula (A - D₁) (B - D₂) (C - D₃) hA2 hB2 hC2
  -- Cast everything to ℤ and use `ring`!
  have hstepZ : (qDim (Ideal.span {P, Q}) (A, B, C) : ℤ) =
      ((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) -
        ((A : ℤ) - a + 1) * ((B : ℤ) - b + 1) * ((C : ℤ) - c + 1) -
        (((A : ℤ) - D₁ + 1) * ((B : ℤ) - D₂ + 1) * ((C : ℤ) - D₃ + 1) -
          ((A : ℤ) - D₁ - a + 1) * ((B : ℤ) - D₂ - b + 1) * ((C : ℤ) - D₃ - c + 1)) := by
    have hz1 : (qDim (Ideal.span {P, Q}) (A, B, C) : ℤ) + (qDim (Ideal.span {P}) (A - D₁, B - D₂, C - D₃) : ℤ) =
        (qDim (Ideal.span {P}) (A, B, C) : ℤ) := by exact_mod_cast hstep
    have hz2 : (qDim (Ideal.span {P}) (A, B, C) : ℤ) +
        ((A : ℤ) - a + 1) * ((B : ℤ) - b + 1) * ((C : ℤ) - c + 1) =
        ((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) := by
      have h' : ((qDim (Ideal.span {P}) (A, B, C) + (A - a + 1) * (B - b + 1) * (C - c + 1) : ℕ) : ℤ) =
          (((A + 1) * (B + 1) * (C + 1) : ℕ) : ℤ) := by exact_mod_cast hP1
      push_cast [Nat.cast_sub (ha.trans hA1), Nat.cast_sub (hb.trans hB1), Nat.cast_sub (hc.trans hC1)] at h'
      linarith
    have hz3 : (qDim (Ideal.span {P}) (A - D₁, B - D₂, C - D₃) : ℤ) +
        ((A : ℤ) - D₁ - a + 1) * ((B : ℤ) - D₂ - b + 1) * ((C : ℤ) - D₃ - c + 1) =
        ((A : ℤ) - D₁ + 1) * ((B : ℤ) - D₂ + 1) * ((C : ℤ) - D₃ + 1) := by
      have h' : ((qDim (Ideal.span {P}) (A - D₁, B - D₂, C - D₃) +
          (A - D₁ - a + 1) * (B - D₂ - b + 1) * (C - D₃ - c + 1) : ℕ) : ℤ) =
          (((A - D₁ + 1) * (B - D₂ + 1) * (C - D₃ + 1) : ℕ) : ℤ) := by exact_mod_cast hP2
      push_cast [Nat.cast_sub hA1, Nat.cast_sub hB1, Nat.cast_sub hC1,
        Nat.cast_sub hA2, Nat.cast_sub hB2, Nat.cast_sub hC2] at h'
      linarith
    linarith
  have hpoly : ((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) -
        ((A : ℤ) - a + 1) * ((B : ℤ) - b + 1) * ((C : ℤ) - c + 1) -
        (((A : ℤ) - D₁ + 1) * ((B : ℤ) - D₂ + 1) * ((C : ℤ) - D₃ + 1) -
          ((A : ℤ) - D₁ - a + 1) * ((B : ℤ) - D₂ - b + 1) * ((C : ℤ) - D₃ - c + 1)) =
      2 * ((a : ℤ) * D₂ * D₃ + b * D₁ * D₃ + c * D₁ * D₂) * M +
        ((a : ℤ) * (D₂ * (c₃ + 1) + D₃ * (c₂ + 1) - D₂ * D₃) +
         (b : ℤ) * (D₁ * (c₃ + 1) + D₃ * (c₁ + 1) - D₁ * D₃) +
         (c : ℤ) * (D₁ * (c₂ + 1) + D₂ * (c₁ + 1) - D₁ * D₂) -
         (a : ℤ) * b * D₃ - (a : ℤ) * c * D₂ - (b : ℤ) * c * D₁) := by
    simp only [A, B, C]
    push_cast
    ring
  have hrem : (a : ℤ) * (D₂ * (c₃ + 1) + D₃ * (c₂ + 1) - D₂ * D₃) +
        (b : ℤ) * (D₁ * (c₃ + 1) + D₃ * (c₁ + 1) - D₁ * D₃) +
        (c : ℤ) * (D₁ * (c₂ + 1) + D₂ * (c₁ + 1) - D₁ * D₂) -
        (a : ℤ) * b * D₃ - (a : ℤ) * c * D₂ - (b : ℤ) * c * D₁ ≤ (C₀ : ℤ) := by
    have hnonneg : (0 : ℤ) ≤
        (a : ℤ) * D₂ * D₃ + (b : ℤ) * D₁ * D₃ + (c : ℤ) * D₁ * D₂ +
        (a : ℤ) * b * D₃ + (a : ℤ) * c * D₂ + (b : ℤ) * c * D₁ := by positivity
    have hdiff : (C₀ : ℤ) -
        ((a : ℤ) * (D₂ * (c₃ + 1) + D₃ * (c₂ + 1) - D₂ * D₃) +
          (b : ℤ) * (D₁ * (c₃ + 1) + D₃ * (c₁ + 1) - D₁ * D₃) +
          (c : ℤ) * (D₁ * (c₂ + 1) + D₂ * (c₁ + 1) - D₁ * D₂) -
          (a : ℤ) * b * D₃ - (a : ℤ) * c * D₂ - (b : ℤ) * c * D₁) =
        (a : ℤ) * D₂ * D₃ + (b : ℤ) * D₁ * D₃ + (c : ℤ) * D₁ * D₂ +
        (a : ℤ) * b * D₃ + (a : ℤ) * c * D₂ + (b : ℤ) * c * D₁ := by
      simp only [C₀]; push_cast; ring
    linarith
  have hfinZ : (qDim (Ideal.span {P, Q}) (A, B, C) : ℤ) ≤
      (2 * (a * D₂ * D₃ + b * D₁ * D₃ + c * D₁ * D₂) * M + C₀ : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hfinZ

private theorem le_of_mul_le_mul_add_const {x y C₀ : ℕ} (h : ∀ M : ℕ, 2 ≤ M → M * x ≤ y * M + C₀) :
    x ≤ y := by
  by_contra hlt
  push Not at hlt
  have h1 := h (C₀ + 2) (by omega)
  have h2 : (C₀ + 2) * (y + 1) ≤ (C₀ + 2) * x := Nat.mul_le_mul_left _ hlt
  have h3 : (C₀ + 2) * (y + 1) = y * (C₀ + 2) + C₀ + 2 := by ring
  omega

/-- **7-step 3D Bézout bound (Good minimal primes):**
If `P ∈ triSub (a, b, c)` is irreducible, `Q ∈ triSub (D₁, D₂, D₃) \ (P)`, and `s` is a finite set
of minimal primes of `(P, Q)` such that each `𝔮 ∈ s` comes with a finite point set `Z_𝔮 ⊆ V(𝔮)`
and a third polynomial `R_𝔮 ∈ triSub (D₁, D₂, D₃) \ 𝔮` vanishing on `Z_𝔮`, then
`∑_{𝔮 ∈ s} |Z_𝔮| ≤ 2 (a D₂ D₃ + b D₁ D₃ + c D₁ D₂)`. -/
theorem bezout_tri_good {P Q : TriS} {a b c D₁ D₂ D₃ : ℕ}
    (hPirr : Irreducible P) (hPhom : IsTriHomog (a, b, c) P)
    (hQhom : IsTriHomog (D₁, D₂, D₃) Q) (hQnot : Q ∉ Ideal.span {P})
    (ha : a ≤ D₁) (hb : b ≤ D₂) (hc : c ≤ D₃)
    (s : Finset (Ideal TriS))
    (hs_min : ∀ 𝔮 ∈ s, 𝔮 ∈ (Ideal.span ({P, Q} : Set TriS)).minimalPrimes)
    (Z : Ideal TriS → Finset (ℚ × ℚ × ℚ))
    (hZ_mem : ∀ 𝔮 ∈ s, ∀ p ∈ Z 𝔮, 𝔮 ≤ ptIdeal p)
    (hZ_nonempty : ∀ 𝔮 ∈ s, (Z 𝔮).Nonempty)
    (hR : ∀ 𝔮 ∈ s, ∃ R : TriS, IsTriHomog (D₁, D₂, D₃) R ∧ R ∉ 𝔮 ∧
      ∀ p ∈ Z 𝔮, evalTri p R = 0) :
    ∑ 𝔮 ∈ s, (Z 𝔮).card ≤ 2 * (a * D₂ * D₃ + b * D₁ * D₃ + c * D₁ * D₂) := by
  classical
  have hPQ_hom : IsTriHomogIdeal (Ideal.span ({P, Q} : Set TriS)) :=
    isTriHomogIdeal_span fun f hf => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact ⟨(a, b, c), hPhom⟩
      · exact ⟨(D₁, D₂, D₃), hQhom⟩
  have hs_prime : ∀ 𝔮 ∈ s, 𝔮.IsPrime := fun 𝔮 h𝔮 => (hs_min 𝔮 h𝔮).1.1
  have hs_hom : ∀ 𝔮 ∈ s, IsTriHomogIdeal 𝔮 := fun 𝔮 h𝔮 => minimalPrime_isTriHomog hPQ_hom (hs_min 𝔮 h𝔮)
  have hs_ge : ∀ 𝔮 ∈ s, Ideal.span ({P, Q} : Set TriS) ≤ 𝔮 := fun 𝔮 h𝔮 => (hs_min 𝔮 h𝔮).1.2
  have hs_incomp : ∀ 𝔮₁ ∈ s, ∀ 𝔮₂ ∈ s, 𝔮₁ ≤ 𝔮₂ → 𝔮₁ = 𝔮₂ := fun 𝔮₁ h₁ 𝔮₂ h₂ hle =>
    le_antisymm hle ((hs_min 𝔮₂ h₂).2 (hs_min 𝔮₁ h₁).1 hle)
  have hs_rel : ∀ 𝔮 ∈ s, MvPolynomial.X (0 : Fin 6) ∉ 𝔮 ∧ MvPolynomial.X (2 : Fin 6) ∉ 𝔮 ∧
      MvPolynomial.X (4 : Fin 6) ∉ 𝔮 := by
    intro 𝔮 h𝔮
    obtain ⟨p, hp⟩ := hZ_nonempty 𝔮 h𝔮
    have hle := hZ_mem 𝔮 h𝔮 p hp
    have hnv := ptIdeal_notMem_vars p
    exact ⟨fun h => hnv.1 (hle h), fun h => hnv.2.1 (hle h), fun h => hnv.2.2 (hle h)⟩
  obtain ⟨e, he⟩ := sum_qDim_le_of_incomparable s hs_prime hs_hom hs_ge hs_incomp hs_rel
  let d₀ : ℕ := s.sup fun 𝔮 => (Z 𝔮).card
  -- For each 𝔮 ∈ s, telescope `M * (Z 𝔮).card ≤ qDim 𝔮 (d₀ + M D₁, d₀ + M D₂, d₀ + M D₃)`
  have htele : ∀ 𝔮 ∈ s, ∀ M : ℕ,
      M * (Z 𝔮).card ≤ qDim 𝔮 (d₀ + M * D₁, d₀ + M * D₂, d₀ + M * D₃) := by
    intro 𝔮 h𝔮 M
    have : 𝔮.IsPrime := hs_prime 𝔮 h𝔮
    obtain ⟨R, hRhom, hRnot, hRvan⟩ := hR 𝔮 h𝔮
    have hZd₀ : (Z 𝔮).card ≤ d₀ := Finset.le_sup (f := fun 𝔮 => (Z 𝔮).card) h𝔮
    induction M with
    | zero => simp
    | succ M ih =>
      have hdiff := qDim_sup_singleton_prime (hs_hom 𝔮 h𝔮) hRhom hRnot
        (d := (d₀ + (M + 1) * D₁, d₀ + (M + 1) * D₂, d₀ + (M + 1) * D₃))
        (by dsimp; nlinarith) (by dsimp; nlinarith) (by dsimp; nlinarith)
      have hsub1 : d₀ + (M + 1) * D₁ - D₁ = d₀ + M * D₁ := by
        rw [add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel]
      have hsub2 : d₀ + (M + 1) * D₂ - D₂ = d₀ + M * D₂ := by
        rw [add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel]
      have hsub3 : d₀ + (M + 1) * D₃ - D₃ = d₀ + M * D₃ := by
        rw [add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel]
      rw [hsub1, hsub2, hsub3] at hdiff
      have hZle : (Z 𝔮).card ≤
          qDim (𝔮 ⊔ Ideal.span {R}) (d₀ + (M + 1) * D₁, d₀ + (M + 1) * D₂, d₀ + (M + 1) * D₃) := by
        refine card_le_qDim (Z 𝔮) (fun p hp => ?_) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        refine sup_le (hZ_mem 𝔮 h𝔮 p hp) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        exact (mem_ptIdeal_iff_evalTri p hRhom).mpr (hRvan p hp)
      rw [add_mul, one_mul]
      omega
  obtain ⟨C₀, hC₀⟩ := qDim_span_pair_le hPirr hPhom hQhom hQnot ha hb hc
    (d₀ + e.1) (d₀ + e.2.1) (d₀ + e.2.2)
  refine le_of_mul_le_mul_add_const (C₀ := C₀) fun M hM => ?_
  calc M * ∑ 𝔮 ∈ s, (Z 𝔮).card
      = ∑ 𝔮 ∈ s, M * (Z 𝔮).card := Finset.mul_sum _ _ _
    _ ≤ ∑ 𝔮 ∈ s, qDim 𝔮 (d₀ + M * D₁, d₀ + M * D₂, d₀ + M * D₃) :=
        Finset.sum_le_sum fun 𝔮 h𝔮 => htele 𝔮 h𝔮 M
    _ ≤ qDim (Ideal.span ({P, Q} : Set TriS))
          (d₀ + M * D₁ + e.1, d₀ + M * D₂ + e.2.1, d₀ + M * D₃ + e.2.2) :=
        he (d₀ + M * D₁, d₀ + M * D₂, d₀ + M * D₃)
    _ = qDim (Ideal.span ({P, Q} : Set TriS))
          ((d₀ + e.1) + M * D₁, (d₀ + e.2.1) + M * D₂, (d₀ + e.2.2) + M * D₃) := by
        congr 1; ext <;> dsimp <;> ring
    _ ≤ 2 * (a * D₂ * D₃ + b * D₁ * D₃ + c * D₁ * D₂) * M + C₀ := hC₀ M hM

/-- **7-step 3D Bézout bound (Hit minimal primes of height 2):**
Every minimal prime `𝔮` of `(P, Q)` containing an affine point `p ∈ ℚ³` has `height 𝔮 ≤ 2 < 3 ≤ height (ptIdeal p)`,
so its Hilbert dimension grows at least at rate `min(D₁, D₂, D₃) · M`. Thus:
`min D₁ (min D₂ D₃) * s.card ≤ 2 (a D₂ D₃ + b D₁ D₃ + c D₁ D₂)`. -/
theorem bezout_tri_hit {P Q : TriS} {a b c D₁ D₂ D₃ : ℕ}
    (hPirr : Irreducible P) (hPhom : IsTriHomog (a, b, c) P)
    (hQhom : IsTriHomog (D₁, D₂, D₃) Q) (hQnot : Q ∉ Ideal.span {P})
    (ha : a ≤ D₁) (hb : b ≤ D₂) (hc : c ≤ D₃)
    (s : Finset (Ideal TriS))
    (hs_min : ∀ 𝔮 ∈ s, 𝔮 ∈ (Ideal.span ({P, Q} : Set TriS)).minimalPrimes)
    (hs_pt : ∀ 𝔮 ∈ s, ∃ p : ℚ × ℚ × ℚ, 𝔮 ≤ ptIdeal p) :
    min D₁ (min D₂ D₃) * s.card ≤ 2 * (a * D₂ * D₃ + b * D₁ * D₃ + c * D₁ * D₂) := by
  classical
  have hPQ_hom : IsTriHomogIdeal (Ideal.span ({P, Q} : Set TriS)) :=
    isTriHomogIdeal_span fun f hf => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact ⟨(a, b, c), hPhom⟩
      · exact ⟨(D₁, D₂, D₃), hQhom⟩
  have hs_prime : ∀ 𝔮 ∈ s, 𝔮.IsPrime := fun 𝔮 h𝔮 => (hs_min 𝔮 h𝔮).1.1
  have hs_hom : ∀ 𝔮 ∈ s, IsTriHomogIdeal 𝔮 := fun 𝔮 h𝔮 => minimalPrime_isTriHomog hPQ_hom (hs_min 𝔮 h𝔮)
  have hs_ge : ∀ 𝔮 ∈ s, Ideal.span ({P, Q} : Set TriS) ≤ 𝔮 := fun 𝔮 h𝔮 => (hs_min 𝔮 h𝔮).1.2
  have hs_incomp : ∀ 𝔮₁ ∈ s, ∀ 𝔮₂ ∈ s, 𝔮₁ ≤ 𝔮₂ → 𝔮₁ = 𝔮₂ := fun 𝔮₁ h₁ 𝔮₂ h₂ hle =>
    le_antisymm hle ((hs_min 𝔮₂ h₂).2 (hs_min 𝔮₁ h₁).1 hle)
  have hs_rel : ∀ 𝔮 ∈ s, MvPolynomial.X (0 : Fin 6) ∉ 𝔮 ∧ MvPolynomial.X (2 : Fin 6) ∉ 𝔮 ∧
      MvPolynomial.X (4 : Fin 6) ∉ 𝔮 := by
    intro 𝔮 h𝔮
    obtain ⟨p, hp⟩ := hs_pt 𝔮 h𝔮
    have hnv := ptIdeal_notMem_vars p
    exact ⟨fun h => hnv.1 (hp h), fun h => hnv.2.1 (hp h), fun h => hnv.2.2 (hp h)⟩
  obtain ⟨e, he⟩ := sum_qDim_le_of_incomparable s hs_prime hs_hom hs_ge hs_incomp hs_rel
  -- For each 𝔮 ∈ s, height(𝔮) ≤ 2 < 3 ≤ height(ptIdeal p), so one of the 3 linear generators avoids 𝔮
  have hlin_growth : ∀ 𝔮 ∈ s, ∀ M : ℕ,
      M * min D₁ (min D₂ D₃) ≤ qDim 𝔮 (1 + M * D₁, 1 + M * D₂, 1 + M * D₃) := by
    intro 𝔮 h𝔮 M
    have : 𝔮.IsPrime := hs_prime 𝔮 h𝔮
    obtain ⟨p, hp⟩ := hs_pt 𝔮 h𝔮
    have hht : 𝔮.height ≤ 2 := by
      have hfin : Ideal.span ({P, Q} : Set TriS) = Ideal.span (({P, Q} : Finset TriS) : Set TriS) := by
        simp
      have hm : 𝔮 ∈ (Ideal.span (({P, Q} : Finset TriS) : Set TriS)).minimalPrimes := by
        rw [← hfin]; exact hs_min 𝔮 h𝔮
      have hle := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
      have hcard : ({P, Q} : Finset TriS).card ≤ 2 := by
        exact (Finset.card_insert_le _ _).trans (by simp)
      exact hle.trans (by exact_mod_cast hcard)
    have hne_pt : ¬ ptIdeal p ≤ 𝔮 := by
      intro hle
      have heq : 𝔮 = ptIdeal p := le_antisymm hp hle
      have h3 := three_le_height_ptIdeal p
      rw [← heq] at h3
      have : (3 : ℕ∞) ≤ 2 := h3.trans hht
      norm_num at this
    have hnot : (MvPolynomial.X 1 - MvPolynomial.C p.1 * MvPolynomial.X 0 ∉ 𝔮) ∨
        (MvPolynomial.X 3 - MvPolynomial.C p.2.1 * MvPolynomial.X 2 ∉ 𝔮) ∨
        (MvPolynomial.X 5 - MvPolynomial.C p.2.2 * MvPolynomial.X 4 ∉ 𝔮) := by
      by_contra hall
      push Not at hall
      apply hne_pt
      rw [ptIdeal, Ideal.span_le]
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    have hrel := hs_rel 𝔮 h𝔮
    have hmono : ∀ {d₁ d₂ : ℕ × ℕ × ℕ}, d₁.1 ≤ d₂.1 → d₁.2.1 ≤ d₂.2.1 → d₁.2.2 ≤ d₂.2.2 →
        qDim 𝔮 d₁ ≤ qDim 𝔮 d₂ :=
      fun h1 h2 h3 => qDim_mono_of_notMem_vars (hs_hom 𝔮 h𝔮) hrel.1 hrel.2.1 hrel.2.2 h1 h2 h3
    have hpt1 : ∀ (L : TriS) (d : ℕ × ℕ × ℕ), L ∈ ptIdeal p → 1 ≤ d.1 → 1 ≤ d.2.1 → 1 ≤ d.2.2 →
        1 ≤ qDim (𝔮 ⊔ Ideal.span {L}) d := by
      intro L d hLp hd1 hd2 hd3
      have hcard := card_le_qDim (I := 𝔮 ⊔ Ideal.span {L}) {p} (fun q hq => by
        rw [mem_singleton.mp hq]
        exact sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr hLp))
        (by simpa using hd1) (by simpa using hd2) (by simpa using hd3)
      simpa using hcard
    rcases hnot with hL1 | hL2 | hL3
    · have hLh : IsTriHomog (1, 0, 0) (MvPolynomial.X 1 - MvPolynomial.C p.1 * MvPolynomial.X 0) :=
        isTriHomog_sub_CX p.1 (isTriHomog_X 1) (isTriHomog_X 0)
      have hLm : MvPolynomial.X 1 - MvPolynomial.C p.1 * MvPolynomial.X 0 ∈ ptIdeal p :=
        Ideal.subset_span (by simp)
      have hstep : ∀ k : ℕ, k ≤ qDim 𝔮 (1 + k, 1, 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hd := qDim_sup_singleton_prime (hs_hom 𝔮 h𝔮) hLh hL1
            (d := (1 + (k + 1), 1, 1)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have h1 := hpt1 _ (1 + (k + 1), 1, 1) hLm (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          dsimp at hd
          omega
      calc M * min D₁ (min D₂ D₃) ≤ M * D₁ := Nat.mul_le_mul_left M (min_le_left _ _)
        _ ≤ qDim 𝔮 (1 + M * D₁, 1, 1) := hstep (M * D₁)
        _ ≤ qDim 𝔮 (1 + M * D₁, 1 + M * D₂, 1 + M * D₃) :=
            hmono (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · have hLh : IsTriHomog (0, 1, 0) (MvPolynomial.X 3 - MvPolynomial.C p.2.1 * MvPolynomial.X 2) :=
        isTriHomog_sub_CX p.2.1 (isTriHomog_X 3) (isTriHomog_X 2)
      have hLm : MvPolynomial.X 3 - MvPolynomial.C p.2.1 * MvPolynomial.X 2 ∈ ptIdeal p :=
        Ideal.subset_span (by simp)
      have hstep : ∀ k : ℕ, k ≤ qDim 𝔮 (1, 1 + k, 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hd := qDim_sup_singleton_prime (hs_hom 𝔮 h𝔮) hLh hL2
            (d := (1, 1 + (k + 1), 1)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have h1 := hpt1 _ (1, 1 + (k + 1), 1) hLm (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          dsimp at hd
          omega
      calc M * min D₁ (min D₂ D₃) ≤ M * D₂ :=
            Nat.mul_le_mul_left M ((min_le_right _ _).trans (min_le_left _ _))
        _ ≤ qDim 𝔮 (1, 1 + M * D₂, 1) := hstep (M * D₂)
        _ ≤ qDim 𝔮 (1 + M * D₁, 1 + M * D₂, 1 + M * D₃) :=
            hmono (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · have hLh : IsTriHomog (0, 0, 1) (MvPolynomial.X 5 - MvPolynomial.C p.2.2 * MvPolynomial.X 4) :=
        isTriHomog_sub_CX p.2.2 (isTriHomog_X 5) (isTriHomog_X 4)
      have hLm : MvPolynomial.X 5 - MvPolynomial.C p.2.2 * MvPolynomial.X 4 ∈ ptIdeal p :=
        Ideal.subset_span (by simp)
      have hstep : ∀ k : ℕ, k ≤ qDim 𝔮 (1, 1, 1 + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hd := qDim_sup_singleton_prime (hs_hom 𝔮 h𝔮) hLh hL3
            (d := (1, 1, 1 + (k + 1))) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have h1 := hpt1 _ (1, 1, 1 + (k + 1)) hLm (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          dsimp at hd
          omega
      calc M * min D₁ (min D₂ D₃) ≤ M * D₃ :=
            Nat.mul_le_mul_left M ((min_le_right _ _).trans (min_le_right _ _))
        _ ≤ qDim 𝔮 (1, 1, 1 + M * D₃) := hstep (M * D₃)
        _ ≤ qDim 𝔮 (1 + M * D₁, 1 + M * D₂, 1 + M * D₃) :=
            hmono (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  obtain ⟨C₀, hC₀⟩ := qDim_span_pair_le hPirr hPhom hQhom hQnot ha hb hc
    (1 + e.1) (1 + e.2.1) (1 + e.2.2)
  refine le_of_mul_le_mul_add_const (C₀ := C₀) fun M hM => ?_
  calc M * (min D₁ (min D₂ D₃) * s.card)
      = ∑ _𝔮 ∈ s, M * min D₁ (min D₂ D₃) := by rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ ∑ 𝔮 ∈ s, qDim 𝔮 (1 + M * D₁, 1 + M * D₂, 1 + M * D₃) :=
        Finset.sum_le_sum fun 𝔮 h𝔮 => hlin_growth 𝔮 h𝔮 M
    _ ≤ qDim (Ideal.span ({P, Q} : Set TriS))
          (1 + M * D₁ + e.1, 1 + M * D₂ + e.2.1, 1 + M * D₃ + e.2.2) :=
        he (1 + M * D₁, 1 + M * D₂, 1 + M * D₃)
    _ = qDim (Ideal.span ({P, Q} : Set TriS))
          ((1 + e.1) + M * D₁, (1 + e.2.1) + M * D₂, (1 + e.2.2) + M * D₃) := by
        congr 1; ext <;> dsimp <;> ring
    _ ≤ 2 * (a * D₂ * D₃ + b * D₁ * D₃ + c * D₁ * D₂) * M + C₀ := hC₀ M hM

/-! ### Group translation automorphisms on `𝔾ₐ² × 𝔾ₘ` and stabilizer exclusion -/

private noncomputable def triShiftHom (σ₁ σ₂ lam : ℚ) : TriS →+* TriS :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 6 =>
    match k with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => MvPolynomial.X 1 + MvPolynomial.C σ₁ * MvPolynomial.X 0
    | ⟨2, _⟩ => MvPolynomial.X 2
    | ⟨3, _⟩ => MvPolynomial.X 3 + MvPolynomial.C σ₂ * MvPolynomial.X 2
    | ⟨4, _⟩ => MvPolynomial.X 4
    | ⟨5, _⟩ => MvPolynomial.C lam * MvPolynomial.X 5

theorem triShiftHom_comp (σ₁ σ₂ lam τ₁ τ₂ mu : ℚ) :
    (triShiftHom σ₁ σ₂ lam).comp (triShiftHom τ₁ τ₂ mu) =
      triShiftHom (σ₁ + τ₁) (σ₂ + τ₂) (lam * mu) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [triShiftHom]
  · intro k
    fin_cases k <;> simp only [RingHom.comp_apply, triShiftHom, MvPolynomial.eval₂Hom_X',
      map_add, map_mul, MvPolynomial.eval₂Hom_C] <;> ring

theorem triShiftHom_zero : triShiftHom 0 0 1 = RingHom.id TriS := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [triShiftHom]
  · intro k; fin_cases k <;> simp [triShiftHom]

/-- Group translation automorphism `T_{(σ₁, σ₂, λ)} : TriS ≃+* TriS` for `λ ≠ 0`. -/
noncomputable def triShift (σ₁ σ₂ lam : ℚ) (hlam : lam ≠ 0) : TriS ≃+* TriS :=
  { toFun := triShiftHom σ₁ σ₂ lam
    invFun := triShiftHom (-σ₁) (-σ₂) lam⁻¹
    left_inv := fun F => by
      have h := DFunLike.congr_fun
        (by rw [triShiftHom_comp, neg_add_cancel, neg_add_cancel, inv_mul_cancel₀ hlam, triShiftHom_zero] :
          (triShiftHom (-σ₁) (-σ₂) lam⁻¹).comp (triShiftHom σ₁ σ₂ lam) = RingHom.id TriS) F
      exact h
    right_inv := fun F => by
      have h := DFunLike.congr_fun
        (by rw [triShiftHom_comp, add_neg_cancel, add_neg_cancel, mul_inv_cancel₀ hlam, triShiftHom_zero] :
          (triShiftHom σ₁ σ₂ lam).comp (triShiftHom (-σ₁) (-σ₂) lam⁻¹) = RingHom.id TriS) F
      exact h
    map_mul' := (triShiftHom σ₁ σ₂ lam).map_mul
    map_add' := (triShiftHom σ₁ σ₂ lam).map_add }

theorem evalTri_triShiftHom (σ₁ σ₂ lam x y Y : ℚ) (F : TriS) :
    evalTri (x, y, Y) (triShiftHom σ₁ σ₂ lam F) = evalTri (x + σ₁, y + σ₂, lam * Y) F := by
  have h : (evalTri (x, y, Y)).comp (triShiftHom σ₁ σ₂ lam) = evalTri (x + σ₁, y + σ₂, lam * Y) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [evalTri, triShiftHom]
    · intro k; fin_cases k <;> simp [evalTri, triShiftHom]
  exact DFunLike.congr_fun h F

theorem triShiftHom_isTriHomog (σ₁ σ₂ lam : ℚ) {d : ℕ × ℕ × ℕ} {F : TriS} (hF : IsTriHomog d F) :
    IsTriHomog d (triShiftHom σ₁ σ₂ lam F) := by
  let degX : Fin 6 → ℕ × ℕ × ℕ := fun k =>
    match k with
    | ⟨0, _⟩ => (1, 0, 0) | ⟨1, _⟩ => (1, 0, 0)
    | ⟨2, _⟩ => (0, 1, 0) | ⟨3, _⟩ => (0, 1, 0)
    | ⟨4, _⟩ => (0, 0, 1) | ⟨5, _⟩ => (0, 0, 1)
  have hvar : ∀ k : Fin 6, IsTriHomog (degX k) (triShiftHom σ₁ σ₂ lam (MvPolynomial.X k)) := by
    intro k
    fin_cases k
    · simpa [degX, triShiftHom] using isTriHomog_X 0
    · have h0 : IsTriHomog (1, 0, 0) (MvPolynomial.C σ₁ * MvPolynomial.X 0) := by
        rw [MvPolynomial.C_mul']; exact (triSub (1, 0, 0)).smul_mem σ₁ (isTriHomog_X 0)
      change IsTriHomog (1, 0, 0) (triShiftHom σ₁ σ₂ lam (MvPolynomial.X 1))
      simp only [triShiftHom, MvPolynomial.eval₂Hom_X']
      exact (triSub (1, 0, 0)).add_mem (isTriHomog_X 1) h0
    · simpa [degX, triShiftHom] using isTriHomog_X 2
    · have h2 : IsTriHomog (0, 1, 0) (MvPolynomial.C σ₂ * MvPolynomial.X 2) := by
        rw [MvPolynomial.C_mul']; exact (triSub (0, 1, 0)).smul_mem σ₂ (isTriHomog_X 2)
      change IsTriHomog (0, 1, 0) (triShiftHom σ₁ σ₂ lam (MvPolynomial.X 3))
      simp only [triShiftHom, MvPolynomial.eval₂Hom_X']
      exact (triSub (0, 1, 0)).add_mem (isTriHomog_X 3) h2
    · simpa [degX, triShiftHom] using isTriHomog_X 4
    · have h5 : IsTriHomog (0, 0, 1) (MvPolynomial.C lam * MvPolynomial.X 5) := by
        rw [MvPolynomial.C_mul']; exact (triSub (0, 0, 1)).smul_mem lam (isTriHomog_X 5)
      simpa [degX, triShiftHom] using h5
  have hpow : ∀ (k : Fin 6) (n : ℕ),
      IsTriHomog (n * (degX k).1, n * (degX k).2.1, n * (degX k).2.2)
        ((triShiftHom σ₁ σ₂ lam (MvPolynomial.X k)) ^ n) := by
    intro k n
    induction n with
    | zero =>
      simp only [zero_mul, pow_zero]
      intro a ha; rw [MvPolynomial.support_one, mem_singleton] at ha; subst ha; exact trideg_zero
    | succ n ih =>
      rw [pow_succ]
      convert isTriHomog_mul ih (hvar k) using 1
      ext <;> dsimp <;> ring
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem (triSub d) fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, Fin.prod_univ_six]
  have hC : triShiftHom σ₁ σ₂ lam (MvPolynomial.C (F.coeff e)) = MvPolynomial.C (F.coeff e) := by
    simp [triShiftHom]
  rw [hC, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, MvPolynomial.C_mul']
  refine (triSub d).smul_mem (F.coeff e) ?_
  have hprod := isTriHomog_mul
    (isTriHomog_mul
      (isTriHomog_mul
        (isTriHomog_mul
          (isTriHomog_mul (hpow 0 (e 0)) (hpow 1 (e 1)))
          (hpow 2 (e 2)))
        (hpow 3 (e 3)))
      (hpow 4 (e 4)))
    (hpow 5 (e 5))
  have hde := hF e he
  have h1 : e 0 + e 1 = d.1 := congrArg Prod.fst hde
  have h2 : e 2 + e 3 = d.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hde
  have h3 : e 4 + e 5 = d.2.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hde
  change IsTriHomog d _
  have hdeq : ((((((e 0 * (degX 0).1, e 0 * (degX 0).2.1, e 0 * (degX 0).2.2).1 +
        (e 1 * (degX 1).1, e 1 * (degX 1).2.1, e 1 * (degX 1).2.2).1) +
        (e 2 * (degX 2).1, e 2 * (degX 2).2.1, e 2 * (degX 2).2.2).1) +
        (e 3 * (degX 3).1, e 3 * (degX 3).2.1, e 3 * (degX 3).2.2).1) +
        (e 4 * (degX 4).1, e 4 * (degX 4).2.1, e 4 * (degX 4).2.2).1) +
        (e 5 * (degX 5).1, e 5 * (degX 5).2.1, e 5 * (degX 5).2.2).1,
      (((((e 0 * (degX 0).1, e 0 * (degX 0).2.1, e 0 * (degX 0).2.2).2.1 +
        (e 1 * (degX 1).1, e 1 * (degX 1).2.1, e 1 * (degX 1).2.2).2.1) +
        (e 2 * (degX 2).1, e 2 * (degX 2).2.1, e 2 * (degX 2).2.2).2.1) +
        (e 3 * (degX 3).1, e 3 * (degX 3).2.1, e 3 * (degX 3).2.2).2.1) +
        (e 4 * (degX 4).1, e 4 * (degX 4).2.1, e 4 * (degX 4).2.2).2.1) +
        (e 5 * (degX 5).1, e 5 * (degX 5).2.1, e 5 * (degX 5).2.2).2.1,
      (((((e 0 * (degX 0).1, e 0 * (degX 0).2.1, e 0 * (degX 0).2.2).2.2 +
        (e 1 * (degX 1).1, e 1 * (degX 1).2.1, e 1 * (degX 1).2.2).2.2) +
        (e 2 * (degX 2).1, e 2 * (degX 2).2.1, e 2 * (degX 2).2.2).2.2) +
        (e 3 * (degX 3).1, e 3 * (degX 3).2.1, e 3 * (degX 3).2.2).2.2) +
        (e 4 * (degX 4).1, e 4 * (degX 4).2.1, e 4 * (degX 4).2.2).2.2) +
        (e 5 * (degX 5).1, e 5 * (degX 5).2.1, e 5 * (degX 5).2.2).2.2) = d := by
    ext <;> dsimp [degX] <;> omega
  dsimp only at hprod
  rw [hdeq] at hprod
  exact hprod

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (mem_insert_self x s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- **Linear independence of `(λ^l)^n` over `ℚ[n]`:** if `0 < lam`, `lam ≠ 1`, and
`∑_{l < N} p_l(n) * (lam^l)^n = 0` for all `n : ℕ`, then every polynomial `p_l = 0`. -/
theorem exp_poly_vanish_nat {N : ℕ} {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (p : Fin N → ℚ[X]) (h : ∀ n : ℕ, ∑ l : Fin N, (p l).eval (n : ℚ) * (lam ^ (l : ℕ)) ^ n = 0) :
    ∀ l : Fin N, p l = 0 := by
  classical
  -- Reduce to `lam > 1` by multiplying by `lam^(-N * n)` if `lam < 1`
  suffices hgt : ∀ {μ : ℚ}, 1 < μ → ∀ (q : Fin N → ℚ[X]),
      (∀ n : ℕ, ∑ l : Fin N, (q l).eval (n : ℚ) * (μ ^ (l : ℕ)) ^ n = 0) → ∀ l, q l = 0 by
    rcases lt_or_gt_of_ne hlam1 with hlt | hgt1
    · have hinv : 1 < lam⁻¹ := one_lt_inv_iff₀.mpr ⟨hlam0, hlt⟩
      let q (l : Fin N) : ℚ[X] := p ⟨N - 1 - l.1, by omega⟩
      have hq : ∀ n : ℕ, ∑ l : Fin N, (q l).eval (n : ℚ) * ((lam⁻¹) ^ (l : ℕ)) ^ n = 0 := by
        intro n
        have h1 := h n
        have h2 : (lam⁻¹ ^ (N - 1)) ^ n * ∑ l : Fin N, (p l).eval (n : ℚ) * (lam ^ (l : ℕ)) ^ n = 0 := by
          rw [h1, mul_zero]
        rw [Finset.mul_sum] at h2
        rw [← h2]
        refine Finset.sum_bij (fun l _ => (⟨N - 1 - l.1, by omega⟩ : Fin N)) (fun _ _ => mem_univ _)
          (fun a _ b _ hab => Fin.ext (by
            have ha := a.isLt; have hb := b.isLt
            have hval := congrArg Fin.val hab; dsimp at hval; omega))
          (fun b _ => ⟨⟨N - 1 - b.1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩) ?_
        intro l _
        simp only [q]
        have heq : (lam⁻¹ ^ (l : ℕ)) ^ n = (lam⁻¹ ^ (N - 1)) ^ n * (lam ^ (N - 1 - (l : ℕ))) ^ n := by
          rw [← mul_pow]
          congr 1
          rw [inv_pow, inv_pow]
          have hsub : N - 1 = (l : ℕ) + (N - 1 - (l : ℕ)) := by have := l.isLt; omega
          have hpow : lam ^ (N - 1) = lam ^ (l : ℕ) * lam ^ (N - 1 - (l : ℕ)) := by
            rw [← pow_add, ← hsub]
          rw [hpow]
          have hne : lam ≠ 0 := hlam0.ne'
          field_simp [hne]
        rw [heq]; ring
      intro l
      have h0 := hgt hinv q hq ⟨N - 1 - l.1, by omega⟩
      simpa [q, show N - 1 - (N - 1 - l.1) = l.1 by omega] using h0
    · exact hgt hgt1 p h
  intro μ hμ q hq
  by_contra hne
  push Not at hne
  let S : Finset (Fin N) := Finset.univ.filter fun l => q l ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨l, hl⟩ := hne
    exact ⟨l, mem_filter.mpr ⟨mem_univ l, hl⟩⟩
  let m : Fin N := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  have hqm : q m ≠ 0 := (mem_filter.mp hmS).2
  have hm_top : ∀ l : Fin N, q l ≠ 0 → (l : ℕ) ≤ (m : ℕ) := fun l hl =>
    Finset.le_max' S l (mem_filter.mpr ⟨mem_univ l, hl⟩)
  -- Move over to ℝ and divide by `(μ^m)^n * n^(deg (q m))` as `n → ∞`!
  let d := (q m).natDegree
  have hlc : ((q m).leadingCoeff : ℝ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hqm
  have hμR : (1 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
  -- For every `l < m`, `((q l).eval n : ℝ) * (μ^l / μ^m)^n → 0`
  have hlim_sub : ∀ l : Fin N, q l ≠ 0 → l ≠ m →
      Filter.Tendsto (fun n : ℕ =>
        (((q l).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) ^ d) * (((μ : ℝ) ^ (l : ℕ)) / ((μ : ℝ) ^ (m : ℕ))) ^ n)
        Filter.atTop (nhds 0) := by
    intro l hl hlm
    have hlt : (l : ℕ) < (m : ℕ) := lt_of_le_of_ne (hm_top l hl) (fun h => hlm (Fin.ext h))
    have hr : 0 < (μ : ℝ) ^ (l : ℕ) / (μ : ℝ) ^ (m : ℕ) ∧
        (μ : ℝ) ^ (l : ℕ) / (μ : ℝ) ^ (m : ℕ) < 1 := by
      refine ⟨by positivity, (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ hμR hlt)⟩
    set r : ℝ := (μ : ℝ) ^ (l : ℕ) / (μ : ℝ) ^ (m : ℕ)
    -- Bound `|(q l).eval n| ≤ C * n^(deg (q l))` for `n ≥ 1`, and `n^k * r^n → 0`
    let C : ℝ := ∑ i ∈ range ((q l).natDegree + 1), |(((q l).coeff i : ℚ) : ℝ)|
    have hbd : ∀ n : ℕ, 1 ≤ n →
        |(((q l).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) ^ d) * r ^ n| ≤
          C * ((n : ℝ) ^ (q l).natDegree * r ^ n) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnd : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hn1
      have hev : |(((q l).eval (n : ℚ) : ℚ) : ℝ)| ≤ C * (n : ℝ) ^ (q l).natDegree := by
        rw [Polynomial.eval_eq_sum_range]
        push_cast
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by have := mem_range.mp hi; omega))
          (abs_nonneg _)
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ d),
        abs_of_pos (pow_pos hr.1 n)]
      calc |(((q l).eval (n : ℚ) : ℚ) : ℝ)| / (n : ℝ) ^ d * r ^ n
          ≤ |(((q l).eval (n : ℚ) : ℚ) : ℝ)| * r ^ n :=
            mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hnd) (by positivity)
        _ ≤ C * (n : ℝ) ^ (q l).natDegree * r ^ n :=
            mul_le_mul_of_nonneg_right hev (by positivity)
        _ = C * ((n : ℝ) ^ (q l).natDegree * r ^ n) := by ring
    have hgeom : Filter.Tendsto (fun n : ℕ => C * ((n : ℝ) ^ (q l).natDegree * r ^ n))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (q l).natDegree * r ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_abs_lt_one (q l).natDegree (by rw [abs_of_pos hr.1]; exact hr.2)
      simpa using h0.const_mul C
    exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hbd⟩) hgeom
  -- For `l = m`, `((q m).eval n : ℝ) / n^d → leadingCoeff (q m)`
  have hlim_m : Filter.Tendsto (fun n : ℕ =>
      (((q m).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) ^ d) * (((μ : ℝ) ^ (m : ℕ)) / ((μ : ℝ) ^ (m : ℕ))) ^ n)
      Filter.atTop (nhds ((q m).leadingCoeff : ℝ)) := by
    have h1 : ∀ n : ℕ, 1 ≤ n →
        (((q m).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) ^ d) *
          (((μ : ℝ) ^ (m : ℕ)) / ((μ : ℝ) ^ (m : ℕ))) ^ n =
        ((q m).leadingCoeff : ℝ) +
          ∑ i ∈ range d, (((q m).coeff i : ℚ) : ℝ) * ((n : ℝ) ^ (d - i))⁻¹ := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [div_self (by positivity : (μ : ℝ) ^ (m : ℕ) ≠ 0), one_pow, mul_one,
        Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      push_cast
      rw [add_div, add_comm, Finset.sum_div]
      congr 1
      · change ((q m).coeff d : ℝ) * (n : ℝ) ^ d / (n : ℝ) ^ d = ((q m).coeff d : ℝ)
        rw [mul_div_cancel_right₀ _ (pow_ne_zero d hn0)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i < d := mem_range.mp hi
        rw [mul_div_assoc, show (n : ℝ) ^ d = (n : ℝ) ^ i * (n : ℝ) ^ (d - i) by
          rw [← pow_add, Nat.add_sub_cancel' hid.le]]
        field_simp [hn0]
    have hsum0 : Filter.Tendsto (fun n : ℕ =>
        ∑ i ∈ range d, (((q m).coeff i : ℚ) : ℝ) * ((n : ℝ) ^ (d - i))⁻¹)
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ _i ∈ range d, (0 : ℝ) by simp]
      refine tendsto_finset_sum_real _ fun i hi => ?_
      have hpos : 0 < d - i := by have := mem_range.mp hi; omega
      have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (d - i))⁻¹) Filter.atTop (nhds 0) := by
        refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity)
          (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hle : (n : ℝ) ≤ (n : ℝ) ^ (d - i) := by
          simpa using pow_le_pow_right₀ hn1 (show 1 ≤ d - i by omega)
        exact inv_anti₀ (by positivity) hle
      simpa using hinv.const_mul (((q m).coeff i : ℚ) : ℝ)
    have hadd := hsum0.const_add ((q m).leadingCoeff : ℝ)
    rw [add_zero] at hadd
    exact hadd.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => (h1 n hn).symm⟩)
  -- The full sum is identically `0` for `n ≥ 1`, yet tends to `leadingCoeff (q m) ≠ 0`!
  have hsum_tendsto : Filter.Tendsto (fun n : ℕ =>
      ∑ l : Fin N, (((q l).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) ^ d) *
        (((μ : ℝ) ^ (l : ℕ)) / ((μ : ℝ) ^ (m : ℕ))) ^ n)
      Filter.atTop (nhds ((q m).leadingCoeff : ℝ)) := by
    have hsum_eq : ((q m).leadingCoeff : ℝ) =
        ∑ l : Fin N, if l = m then ((q m).leadingCoeff : ℝ) else 0 := by simp
    rw [hsum_eq]
    refine tendsto_finset_sum_real _ fun l _ => ?_
    by_cases hlm : l = m
    · subst hlm; simpa using hlim_m
    · simp only [hlm, ↓reduceIte]
      by_cases hl0 : q l = 0
      · simp [hl0]
      · exact hlim_sub l hl0 hlm
  have hzero : Filter.Tendsto (fun n : ℕ =>
      ∑ l : Fin N, (((q l).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) ^ d) *
        (((μ : ℝ) ^ (l : ℕ)) / ((μ : ℝ) ^ (m : ℕ))) ^ n)
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩)
    have h0 : ∑ l : Fin N, (((q l).eval (n : ℚ) : ℚ) : ℝ) * ((μ : ℝ) ^ (l : ℕ)) ^ n = 0 := by
      have h0' : ((∑ l : Fin N, (q l).eval (n : ℚ) * (μ ^ (l : ℕ)) ^ n : ℚ) : ℝ) = 0 := by
        rw [hq n, Rat.cast_zero]
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] using h0'
    have hfac : ∑ l : Fin N, (((q l).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) ^ d) *
        (((μ : ℝ) ^ (l : ℕ)) / ((μ : ℝ) ^ (m : ℕ))) ^ n =
        (∑ l : Fin N, (((q l).eval (n : ℚ) : ℚ) : ℝ) * ((μ : ℝ) ^ (l : ℕ)) ^ n) /
          ((n : ℝ) ^ d * ((μ : ℝ) ^ (m : ℕ)) ^ n) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [div_pow]
      ring
    symm
    dsimp only
    rw [hfac, h0, zero_div]
  exact hlc (tendsto_nhds_unique hsum_tendsto hzero)

/-- De-homogenization `TriS →+* MvPolynomial (Fin 3) ℚ` setting `X₀ = Y₀ = Z₀ = 1`,
`X₁ = u, Y₁ = v, Z₁ = Y`. -/
private noncomputable def dehomog : TriS →+* MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 6 =>
    match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => MvPolynomial.X 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => MvPolynomial.X 1
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => MvPolynomial.X 2

private theorem eval_dehomog (x y Y : ℚ) (F : TriS) :
    MvPolynomial.eval (fun k : Fin 3 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => Y)
      (dehomog F) = evalTri (x, y, Y) F := by
  have h : (MvPolynomial.eval fun k : Fin 3 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => Y).comp
      dehomog = evalTri (x, y, Y) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [dehomog, evalTri]
    · intro k; fin_cases k <;> simp [dehomog, evalTri]
  exact DFunLike.congr_fun h F

/-- Homogenize an affine polynomial `g ∈ ℚ[u, v, Y]` to tridegree `(d₁, d₂, d₃)` (when its
degrees in `u, v, Y` are at most `d₁, d₂, d₃`). -/
private noncomputable def homog (d : ℕ × ℕ × ℕ) (g : MvPolynomial (Fin 3) ℚ) : TriS :=
  ∑ e ∈ g.support, MvPolynomial.C (g.coeff e) *
    (MvPolynomial.X 0 ^ (d.1 - e 0) * MvPolynomial.X 1 ^ (e 0) *
     MvPolynomial.X 2 ^ (d.2.1 - e 1) * MvPolynomial.X 3 ^ (e 1) *
     MvPolynomial.X 4 ^ (d.2.2 - e 2) * MvPolynomial.X 5 ^ (e 2))

private theorem dehomog_homog {d : ℕ × ℕ × ℕ} (g : MvPolynomial (Fin 3) ℚ) :
    dehomog (homog d g) = g := by
  rw [homog, map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [dehomog, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    one_pow, one_mul, mul_one]

private theorem dehomog_monomial (e : Fin 6 →₀ ℕ) (c : ℚ) :
    dehomog (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k : Fin 3 =>
        match k with | ⟨0, _⟩ => e 1 | ⟨1, _⟩ => e 3 | ⟨2, _⟩ => e 5) c := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_six, Fin.prod_univ_three]
  simp only [dehomog, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    one_pow, one_mul, mul_one]
  rfl

private theorem homog_dehomog_eq {d : ℕ × ℕ × ℕ} {F : TriS} (hF : IsTriHomog d F) :
    homog d (dehomog F) = F := by
  -- Both sides are in `triSub d` and have the same `dehomog` (hence same `evalTri` everywhere)!
  have h1 : IsTriHomog d (homog d (dehomog F)) := by
    rw [homog]
    refine Submodule.sum_mem (triSub d) fun e he => ?_
    have hbd : e 0 ≤ d.1 ∧ e 1 ≤ d.2.1 ∧ e 2 ≤ d.2.2 := by
      have hcoef : (dehomog F).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      rw [F.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoef
      obtain ⟨e', he', hne⟩ : ∃ e' ∈ F.support,
          (dehomog (MvPolynomial.monomial e' (F.coeff e'))).coeff e ≠ 0 := by
        by_contra hall; push Not at hall; exact hcoef (Finset.sum_eq_zero hall)
      have hde' := hF e' he'
      have h1' : e' 0 + e' 1 = d.1 := congrArg Prod.fst hde'
      have h2' : e' 2 + e' 3 = d.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hde'
      have h3' : e' 4 + e' 5 = d.2.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hde'
      rw [dehomog_monomial, MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · subst heq
        change e' 1 ≤ d.1 ∧ e' 3 ≤ d.2.1 ∧ e' 5 ≤ d.2.2
        omega
      · exact absurd rfl hne
    rw [MvPolynomial.C_mul']
    refine (triSub d).smul_mem _ ?_
    have hpow : ∀ (n : ℕ) (k : Fin 6) (dk : ℕ × ℕ × ℕ), IsTriHomog dk (MvPolynomial.X k : TriS) →
        IsTriHomog (n * dk.1, n * dk.2.1, n * dk.2.2) ((MvPolynomial.X k : TriS) ^ n) := by
      intro n k dk hdk
      induction n with
      | zero =>
        simp only [zero_mul, pow_zero]
        intro a ha; rw [MvPolynomial.support_one, mem_singleton] at ha; subst ha; exact trideg_zero
      | succ n ih =>
        rw [pow_succ]; convert isTriHomog_mul ih hdk using 1; ext <;> dsimp <;> ring
    have hm := isTriHomog_mul
      (isTriHomog_mul
        (isTriHomog_mul
          (isTriHomog_mul
            (isTriHomog_mul (hpow (d.1 - e 0) 0 (1, 0, 0) (isTriHomog_X 0))
              (hpow (e 0) 1 (1, 0, 0) (isTriHomog_X 1)))
            (hpow (d.2.1 - e 1) 2 (0, 1, 0) (isTriHomog_X 2)))
          (hpow (e 1) 3 (0, 1, 0) (isTriHomog_X 3)))
        (hpow (d.2.2 - e 2) 4 (0, 0, 1) (isTriHomog_X 4)))
      (hpow (e 2) 5 (0, 0, 1) (isTriHomog_X 5))
    change IsTriHomog d _
    convert hm using 1
    ext <;> dsimp <;> omega
  have hdiff : IsTriHomog d (homog d (dehomog F) - F) := (triSub d).sub_mem h1 hF
  have hde0 : dehomog (homog d (dehomog F) - F) = 0 := by
    rw [map_sub, dehomog_homog, sub_self]
  -- A tri-homogeneous polynomial whose de-homogenization is 0 must be 0!
  suffices h0 : ∀ G : TriS, IsTriHomog d G → dehomog G = 0 → G = 0 by
    exact sub_eq_zero.mp (h0 _ hdiff hde0)
  intro G hG hG0
  ext e
  by_cases hed : trideg e = d
  · let e3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k : Fin 3 =>
      match k with | ⟨0, _⟩ => e 1 | ⟨1, _⟩ => e 3 | ⟨2, _⟩ => e 5
    have hcoeff : (dehomog G).coeff e3 = G.coeff e := by
      conv_lhs => rw [G.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ e' ∈ G.support,
          (dehomog (MvPolynomial.monomial e' (G.coeff e'))).coeff e3 =
            if e' = e then G.coeff e' else 0 := by
        intro e' he'
        rw [dehomog_monomial, MvPolynomial.coeff_monomial]
        have hde' := hG e' he'
        have hiff : (Finsupp.equivFunOnFinite.symm fun k : Fin 3 =>
            match k with | ⟨0, _⟩ => e' 1 | ⟨1, _⟩ => e' 3 | ⟨2, _⟩ => e' 5) = e3 ↔ e' = e := by
          constructor
          · intro heq
            have k1 : e' 1 = e 1 := by
              have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simpa [e3] using this
            have k3 : e' 3 = e 3 := by
              have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq; simpa [e3] using this
            have k5 : e' 5 = e 5 := by
              have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq; simpa [e3] using this
            have hd1 : e' 0 + e' 1 = e 0 + e 1 := by
              have a : e' 0 + e' 1 = d.1 := congrArg Prod.fst hde'
              have b : e 0 + e 1 = d.1 := congrArg Prod.fst hed; omega
            have hd2 : e' 2 + e' 3 = e 2 + e 3 := by
              have a : e' 2 + e' 3 = d.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hde'
              have b : e 2 + e 3 = d.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hed; omega
            have hd3 : e' 4 + e' 5 = e 4 + e 5 := by
              have a : e' 4 + e' 5 = d.2.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hde'
              have b : e 4 + e 5 = d.2.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hed; omega
            ext k; fin_cases k <;> dsimp <;> omega
          · intro heq; subst heq; rfl
        simp [hiff]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm : e ∈ G.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [hbe]
        · intro hnot; exact absurd hm hnot
      · rw [show G.coeff e = 0 from MvPolynomial.notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun b hb => ?_
        simp [show b ≠ e from fun h => hm (h ▸ hb)]
    rw [hG0] at hcoeff
    simpa using hcoeff.symm
  · by_contra hne
    exact hed (hG e (MvPolynomial.mem_support_iff.mpr (by simpa using hne)))

/-- If `f ∈ ℚ[u, v, Y]` vanishes whenever `σ₁ (v - y) = σ₂ (u - x)` (with `σ₁ ≠ 0 ∨ σ₂ ≠ 0`),
then the linear polynomial `σ₁ (v - y) - σ₂ (u - x)` divides `f` in `ℚ[u, v, Y]`. -/
private theorem linear_dvd_of_vanish_plane {σ₁ σ₂ x y : ℚ} (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0)
    (f : MvPolynomial (Fin 3) ℚ)
    (hvan : ∀ t Y : ℚ,
      MvPolynomial.eval (fun k : Fin 3 => match k with | ⟨0, _⟩ => x + t * σ₁ | ⟨1, _⟩ => y + t * σ₂ | ⟨2, _⟩ => Y) f = 0) :
    (MvPolynomial.C σ₁ * (MvPolynomial.X 1 - MvPolynomial.C y) -
      MvPolynomial.C σ₂ * (MvPolynomial.X 0 - MvPolynomial.C x)) ∣ f := by
  -- Use polynomial division in the variable with nonzero coefficient!
  rcases hσ with hσ1 | hσ2
  · -- Substitute `v = y + (σ₂ / σ₁) * (u - x)` via `MvPolynomial.optionEquivLeft` at var 1
    let e : Fin 3 ≃ Option (Fin 2) :=
      { toFun := fun k => match k with | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => none | ⟨2, _⟩ => some 1
        invFun := fun o => match o with | none => 1 | some ⟨0, _⟩ => 0 | some ⟨1, _⟩ => 2
        left_inv := fun k => by fin_cases k <;> rfl
        right_inv := fun o => by rcases o with _ | j; rfl; fin_cases j <;> rfl }
    let φ : MvPolynomial (Fin 3) ℚ ≃+* Polynomial (MvPolynomial (Fin 2) ℚ) :=
      (MvPolynomial.renameEquiv ℚ e).toRingEquiv.trans (MvPolynomial.optionEquivLeft ℚ (Fin 2)).toRingEquiv
    let r : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C y + MvPolynomial.C (σ₂ / σ₁) * (MvPolynomial.X 0 - MvPolynomial.C x)
    have hroot : (φ f).eval r = 0 := by
      -- Two polynomials in `ℚ[u, Y]` agreeing at all `(u, Y) ∈ ℚ²` are equal!
      suffices hev : ∀ u Y : ℚ, MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => u | ⟨1, _⟩ => Y)
          ((φ f).eval r) = 0 by
        exact MvPolynomial.funext fun v => by
          have hv := hev (v 0) (v 1)
          have hveq : v = fun k : Fin 2 => match k with | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => v 1 := by
            ext k; fin_cases k <;> rfl
          rw [hveq]; exact hv
      intro u Y
      have ht := hvan ((u - x) / σ₁) Y
      have heq : MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => u | ⟨1, _⟩ => Y)
          ((φ f).eval r) =
          MvPolynomial.eval (fun k : Fin 3 => match k with
            | ⟨0, _⟩ => x + ((u - x) / σ₁) * σ₁
            | ⟨1, _⟩ => y + ((u - x) / σ₁) * σ₂
            | ⟨2, _⟩ => Y) f := by
        -- Both sides are ring homs from `MvPolynomial (Fin 3) ℚ` to `ℚ`!
        let lhs : MvPolynomial (Fin 3) ℚ →+* ℚ :=
          ((MvPolynomial.eval fun k : Fin 2 => match k with | ⟨0, _⟩ => u | ⟨1, _⟩ => Y).comp
            (Polynomial.evalRingHom r)).comp φ.toRingHom
        change lhs f = _
        have hhom : lhs = MvPolynomial.eval fun k : Fin 3 => match k with
            | ⟨0, _⟩ => x + ((u - x) / σ₁) * σ₁
            | ⟨1, _⟩ => y + ((u - x) / σ₁) * σ₂
            | ⟨2, _⟩ => Y := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [lhs, φ, MvPolynomial.optionEquivLeft]
          · intro k
            fin_cases k
            · simp [lhs, φ, e, r, MvPolynomial.optionEquivLeft]; field_simp [hσ1]; ring
            · simp [lhs, φ, e, r, MvPolynomial.optionEquivLeft]; ring
            · simp [lhs, φ, e, r, MvPolynomial.optionEquivLeft]
        exact DFunLike.congr_fun hhom f
      rw [heq, ht]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hlin : φ (MvPolynomial.C σ₁ * (MvPolynomial.X 1 - MvPolynomial.C y) -
        MvPolynomial.C σ₂ * (MvPolynomial.X 0 - MvPolynomial.C x)) =
        Polynomial.C (MvPolynomial.C σ₁) * (Polynomial.X - Polynomial.C r) := by
      have hX1 : φ (MvPolynomial.X 1) = Polynomial.X := by simp [φ, e]
      have hX0 : φ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by simp [φ, e]
      have hC : ∀ a : ℚ, φ (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := fun a => by
        simp [φ]
      simp only [map_sub, map_mul, map_add, hX1, hX0, hC, r]
      have hc : (Polynomial.C (MvPolynomial.C σ₁) * Polynomial.C (MvPolynomial.C (σ₂ / σ₁)) :
          Polynomial (MvPolynomial (Fin 2) ℚ)) = Polynomial.C (MvPolynomial.C σ₂) := by
        rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hσ1]
      linear_combination (Polynomial.C (MvPolynomial.X 0) - Polynomial.C (MvPolynomial.C x)) * hc
    refine ⟨φ.symm (Polynomial.C (MvPolynomial.C σ₁⁻¹) * q), ?_⟩
    apply φ.injective
    rw [map_mul, hlin, φ.apply_symm_apply]
    have hinv : (Polynomial.C (MvPolynomial.C σ₁) * Polynomial.C (MvPolynomial.C σ₁⁻¹) :
        Polynomial (MvPolynomial (Fin 2) ℚ)) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hσ1, map_one, map_one]
    calc φ f = (Polynomial.X - Polynomial.C r) * q := hq
      _ = (Polynomial.C (MvPolynomial.C σ₁) * Polynomial.C (MvPolynomial.C σ₁⁻¹)) *
            ((Polynomial.X - Polynomial.C r) * q) := by rw [hinv, one_mul]
      _ = Polynomial.C (MvPolynomial.C σ₁) * (Polynomial.X - Polynomial.C r) *
            (Polynomial.C (MvPolynomial.C σ₁⁻¹) * q) := by ring
  · -- Symmetric case `σ₂ ≠ 0`: eliminate `u = x + (σ₁ / σ₂) * (v - y)`
    let e : Fin 3 ≃ Option (Fin 2) :=
      { toFun := fun k => match k with | ⟨0, _⟩ => none | ⟨1, _⟩ => some 0 | ⟨2, _⟩ => some 1
        invFun := fun o => match o with | none => 0 | some ⟨0, _⟩ => 1 | some ⟨1, _⟩ => 2
        left_inv := fun k => by fin_cases k <;> rfl
        right_inv := fun o => by rcases o with _ | j; rfl; fin_cases j <;> rfl }
    let φ : MvPolynomial (Fin 3) ℚ ≃+* Polynomial (MvPolynomial (Fin 2) ℚ) :=
      (MvPolynomial.renameEquiv ℚ e).toRingEquiv.trans (MvPolynomial.optionEquivLeft ℚ (Fin 2)).toRingEquiv
    let r : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C x + MvPolynomial.C (σ₁ / σ₂) * (MvPolynomial.X 0 - MvPolynomial.C y)
    have hroot : (φ f).eval r = 0 := by
      suffices hev : ∀ v Y : ℚ, MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => v | ⟨1, _⟩ => Y)
          ((φ f).eval r) = 0 by
        exact MvPolynomial.funext fun w => by
          have hw := hev (w 0) (w 1)
          have hweq : w = fun k : Fin 2 => match k with | ⟨0, _⟩ => w 0 | ⟨1, _⟩ => w 1 := by
            ext k; fin_cases k <;> rfl
          rw [hweq]; exact hw
      intro v Y
      have ht := hvan ((v - y) / σ₂) Y
      have heq : MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => v | ⟨1, _⟩ => Y)
          ((φ f).eval r) =
          MvPolynomial.eval (fun k : Fin 3 => match k with
            | ⟨0, _⟩ => x + ((v - y) / σ₂) * σ₁
            | ⟨1, _⟩ => y + ((v - y) / σ₂) * σ₂
            | ⟨2, _⟩ => Y) f := by
        let lhs : MvPolynomial (Fin 3) ℚ →+* ℚ :=
          ((MvPolynomial.eval fun k : Fin 2 => match k with | ⟨0, _⟩ => v | ⟨1, _⟩ => Y).comp
            (Polynomial.evalRingHom r)).comp φ.toRingHom
        change lhs f = _
        have hhom : lhs = MvPolynomial.eval fun k : Fin 3 => match k with
            | ⟨0, _⟩ => x + ((v - y) / σ₂) * σ₁
            | ⟨1, _⟩ => y + ((v - y) / σ₂) * σ₂
            | ⟨2, _⟩ => Y := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [lhs, φ, MvPolynomial.optionEquivLeft]
          · intro k
            fin_cases k
            · simp [lhs, φ, e, r, MvPolynomial.optionEquivLeft]; ring
            · simp [lhs, φ, e, r, MvPolynomial.optionEquivLeft]; field_simp [hσ2]; ring
            · simp [lhs, φ, e, r, MvPolynomial.optionEquivLeft]
        exact DFunLike.congr_fun hhom f
      rw [heq, ht]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hlin : φ (MvPolynomial.C σ₁ * (MvPolynomial.X 1 - MvPolynomial.C y) -
        MvPolynomial.C σ₂ * (MvPolynomial.X 0 - MvPolynomial.C x)) =
        Polynomial.C (MvPolynomial.C (-σ₂)) * (Polynomial.X - Polynomial.C r) := by
      have hX0 : φ (MvPolynomial.X 0) = Polynomial.X := by simp [φ, e]
      have hX1 : φ (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by simp [φ, e]
      have hC : ∀ a : ℚ, φ (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := fun a => by
        simp [φ]
      simp only [map_sub, map_mul, map_add, map_neg, hX0, hX1, hC, r]
      have hc : (Polynomial.C (MvPolynomial.C σ₂) * Polynomial.C (MvPolynomial.C (σ₁ / σ₂)) :
          Polynomial (MvPolynomial (Fin 2) ℚ)) = Polynomial.C (MvPolynomial.C σ₁) := by
        rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hσ2]
      linear_combination -(Polynomial.C (MvPolynomial.X 0) - Polynomial.C (MvPolynomial.C y)) * hc
    refine ⟨φ.symm (Polynomial.C (MvPolynomial.C (-σ₂)⁻¹) * q), ?_⟩
    apply φ.injective
    rw [map_mul, hlin, φ.apply_symm_apply]
    have hinv : (Polynomial.C (MvPolynomial.C (-σ₂)) * Polynomial.C (MvPolynomial.C (-σ₂)⁻¹) :
        Polynomial (MvPolynomial (Fin 2) ℚ)) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr hσ2), map_one, map_one]
    calc φ f = (Polynomial.X - Polynomial.C r) * q := hq
      _ = (Polynomial.C (MvPolynomial.C (-σ₂)) * Polynomial.C (MvPolynomial.C (-σ₂)⁻¹)) *
            ((Polynomial.X - Polynomial.C r) * q) := by rw [hinv, one_mul]
      _ = Polynomial.C (MvPolynomial.C (-σ₂)) * (Polynomial.X - Polynomial.C r) *
            (Polynomial.C (MvPolynomial.C (-σ₂)⁻¹) * q) := by ring

/-- **No 1D shift-invariant curves when `λ ≠ 1` and `(σ₁, σ₂) ≠ (0, 0)`:**
If `P` is irreducible, `Q ∉ (P)`, `𝔮` is a prime ideal containing `(P, Q)` and contained in
`ptIdeal (x, y, Y)` (`Y ≠ 0`), then `𝔮` is NOT invariant under `triShift σ₁ σ₂ lam`. -/
theorem no_shift_invariant_curve {P Q : TriS} {a b c D₁ D₂ D₃ : ℕ}
    (hPirr : Irreducible P) (hPhom : IsTriHomog (a, b, c) P)
    (hQhom : IsTriHomog (D₁, D₂, D₃) Q) (hQnot : Q ∉ Ideal.span {P})
    {𝔮 : Ideal TriS} (hPQ : Ideal.span ({P, Q} : Set TriS) ≤ 𝔮)
    {x y Y σ₁ σ₂ lam : ℚ} (hY : Y ≠ 0) (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0)
    (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (hpt : 𝔮 ≤ ptIdeal (x, y, Y))
    (hstab : 𝔮.map (triShift σ₁ σ₂ lam hlam0.ne').toRingHom = 𝔮) : False := by
  -- Every tri-homogeneous `F ∈ 𝔮` vanishes at `(x + n σ₁, y + n σ₂, lam^n Y)` for all `n : ℕ`
  have horbit : ∀ F ∈ 𝔮, ∀ d : ℕ × ℕ × ℕ, IsTriHomog d F →
      ∀ n : ℕ, evalTri (x + n * σ₁, y + n * σ₂, lam ^ n * Y) F = 0 := by
    intro F hF d hFd n
    have hshift_mem : ∀ k : ℕ, triShiftHom (k * σ₁) (k * σ₂) (lam ^ k) F ∈ 𝔮 := by
      intro k
      induction k with
      | zero =>
        simpa [triShiftHom_zero] using hF
      | succ k ih =>
        have hstep : triShiftHom ((k + 1 : ℕ) * σ₁) ((k + 1 : ℕ) * σ₂) (lam ^ (k + 1)) F =
            triShift σ₁ σ₂ lam hlam0.ne' (triShiftHom (k * σ₁) (k * σ₂) (lam ^ k) F) := by
          change _ = (triShiftHom σ₁ σ₂ lam).comp (triShiftHom (k * σ₁) (k * σ₂) (lam ^ k)) F
          rw [triShiftHom_comp]
          congr 2 <;> push_cast <;> ring
        rw [hstep, ← hstab]
        exact Ideal.mem_map_of_mem _ ih
    have hmem_pt : triShiftHom (n * σ₁) (n * σ₂) (lam ^ n) F ∈ ptIdeal (x, y, Y) :=
      hpt (hshift_mem n)
    have hhom_n := triShiftHom_isTriHomog (n * σ₁) (n * σ₂) (lam ^ n) hFd
    have hev := (mem_ptIdeal_iff_evalTri (x, y, Y) hhom_n).mp hmem_pt
    rwa [evalTri_triShiftHom] at hev
  -- Hence every tri-homogeneous `F ∈ 𝔮` has `ℓ ∣ dehomog F`
  let ℓ : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.C σ₁ * (MvPolynomial.X 1 - MvPolynomial.C y) -
      MvPolynomial.C σ₂ * (MvPolynomial.X 0 - MvPolynomial.C x)
  have hdvd_dehomog : ∀ F ∈ 𝔮, ∀ d : ℕ × ℕ × ℕ, IsTriHomog d F → ℓ ∣ dehomog F := by
    intro F hF d hFd
    refine linear_dvd_of_vanish_plane hσ (dehomog F) fun t Y' => ?_
    -- Write `dehomog F` as a polynomial in `Z` (var 2) over `ℚ[u, v]`
    let e2 : Fin 3 ≃ Option (Fin 2) :=
      { toFun := fun k => match k with | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 1 | ⟨2, _⟩ => none
        invFun := fun o => match o with | none => 2 | some ⟨0, _⟩ => 0 | some ⟨1, _⟩ => 1
        left_inv := fun k => by fin_cases k <;> rfl
        right_inv := fun o => by rcases o with _ | j; rfl; fin_cases j <;> rfl }
    let ψ : MvPolynomial (Fin 3) ℚ ≃+* Polynomial (MvPolynomial (Fin 2) ℚ) :=
      (MvPolynomial.renameEquiv ℚ e2).toRingEquiv.trans (MvPolynomial.optionEquivLeft ℚ (Fin 2)).toRingEquiv
    let G := ψ (dehomog F)
    let N := G.natDegree + 1
    let subLine : MvPolynomial (Fin 2) ℚ →+* ℚ[X] :=
      MvPolynomial.eval₂Hom Polynomial.C fun k : Fin 2 =>
        match k with
        | ⟨0, _⟩ => Polynomial.C x + Polynomial.X * Polynomial.C σ₁
        | ⟨1, _⟩ => Polynomial.C y + Polynomial.X * Polynomial.C σ₂
    let p_l (l : Fin N) : ℚ[X] := Polynomial.C (Y ^ (l : ℕ)) * subLine (G.coeff (l : ℕ))
    have hvan_nat : ∀ n : ℕ, ∑ l : Fin N, (p_l l).eval (n : ℚ) * (lam ^ (l : ℕ)) ^ n = 0 := by
      intro n
      have ho := horbit F hF d hFd n
      rw [← eval_dehomog] at ho
      -- Evaluate `G = ψ (dehomog F)` at `u = x + n σ₁, v = y + n σ₂, Z = lam^n Y`
      have hGev : MvPolynomial.eval (fun k : Fin 3 =>
          match k with | ⟨0, _⟩ => x + n * σ₁ | ⟨1, _⟩ => y + n * σ₂ | ⟨2, _⟩ => lam ^ n * Y)
          (dehomog F) =
          ∑ l : Fin N, (p_l l).eval (n : ℚ) * (lam ^ (l : ℕ)) ^ n := by
        let evZ : Polynomial (MvPolynomial (Fin 2) ℚ) →+* ℚ :=
          Polynomial.eval₂RingHom
            (MvPolynomial.eval fun k : Fin 2 => match k with | ⟨0, _⟩ => x + n * σ₁ | ⟨1, _⟩ => y + n * σ₂)
            (lam ^ n * Y)
        have hcomp : evZ.comp ψ.toRingHom = MvPolynomial.eval (fun k : Fin 3 =>
            match k with | ⟨0, _⟩ => x + n * σ₁ | ⟨1, _⟩ => y + n * σ₂ | ⟨2, _⟩ => lam ^ n * Y) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [evZ, ψ, MvPolynomial.optionEquivLeft]
          · intro k; fin_cases k <;> simp [evZ, ψ, e2, MvPolynomial.optionEquivLeft]
        have h1 : evZ G = MvPolynomial.eval (fun k : Fin 3 =>
            match k with | ⟨0, _⟩ => x + n * σ₁ | ⟨1, _⟩ => y + n * σ₂ | ⟨2, _⟩ => lam ^ n * Y)
            (dehomog F) := DFunLike.congr_fun hcomp (dehomog F)
        rw [← h1]
        change Polynomial.eval₂ _ (lam ^ n * Y) G = _
        rw [Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hsub_ev : (subLine (G.coeff (l : ℕ))).eval (n : ℚ) =
            MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + n * σ₁ | ⟨1, _⟩ => y + n * σ₂)
              (G.coeff (l : ℕ)) := by
          have hc : (Polynomial.evalRingHom (n : ℚ)).comp subLine =
              MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + n * σ₁ | ⟨1, _⟩ => y + n * σ₂) := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [subLine]
            · intro k; fin_cases k <;> simp [subLine] <;> ring
          exact DFunLike.congr_fun hc (G.coeff (l : ℕ))
        simp only [p_l, Polynomial.eval_mul, Polynomial.eval_C, hsub_ev, mul_pow]
        rw [pow_right_comm]
        ring
      rw [← hGev, ho]
    have hp0 := exp_poly_vanish_nat hlam0 hlam1 p_l hvan_nat
    -- Every `subLine (G.coeff l) = 0` since `Y ≠ 0`, so `eval` at `(x + t σ₁, y + t σ₂, Y')` is 0!
    let evZ' : Polynomial (MvPolynomial (Fin 2) ℚ) →+* ℚ :=
      Polynomial.eval₂RingHom
        (MvPolynomial.eval fun k : Fin 2 => match k with | ⟨0, _⟩ => x + t * σ₁ | ⟨1, _⟩ => y + t * σ₂) Y'
    have hcomp' : evZ'.comp ψ.toRingHom = MvPolynomial.eval (fun k : Fin 3 =>
        match k with | ⟨0, _⟩ => x + t * σ₁ | ⟨1, _⟩ => y + t * σ₂ | ⟨2, _⟩ => Y') := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [evZ', ψ, MvPolynomial.optionEquivLeft]
      · intro k; fin_cases k <;> simp [evZ', ψ, e2, MvPolynomial.optionEquivLeft]
    rw [← DFunLike.congr_fun hcomp' (dehomog F)]
    change Polynomial.eval₂ _ Y' G = 0
    rw [Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hsub0 : subLine (G.coeff (l : ℕ)) = 0 := by
      have h1 := hp0 l
      simp only [p_l] at h1
      have hYpow : Polynomial.C (Y ^ (l : ℕ)) ≠ (0 : ℚ[X]) := by
        rw [Ne, Polynomial.C_eq_zero]; exact pow_ne_zero _ hY
      exact (mul_eq_zero.mp h1).resolve_left hYpow
    have hsub_ev' : MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + t * σ₁ | ⟨1, _⟩ => y + t * σ₂)
        (G.coeff (l : ℕ)) = (subLine (G.coeff (l : ℕ))).eval t := by
      have hc : (Polynomial.evalRingHom t).comp subLine =
          MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + t * σ₁ | ⟨1, _⟩ => y + t * σ₂) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [subLine]
        · intro k; fin_cases k <;> simp [subLine] <;> ring
      exact (DFunLike.congr_fun hc (G.coeff (l : ℕ))).symm
    rw [hsub_ev', hsub0, Polynomial.eval_zero, zero_mul]
  -- Lift `ℓ ∣ dehomog P` and `ℓ ∣ dehomog Q` back to `L ∣ P` and `L ∣ Q` in `TriS`!
  let L : TriS :=
    MvPolynomial.C σ₁ * MvPolynomial.X 0 * (MvPolynomial.X 3 - MvPolynomial.C y * MvPolynomial.X 2) -
      MvPolynomial.C σ₂ * MvPolynomial.X 2 * (MvPolynomial.X 1 - MvPolynomial.C x * MvPolynomial.X 0)
  have hLhom : IsTriHomog (1, 1, 0) L := by
    have h1a : IsTriHomog (1, 0, 0) (MvPolynomial.C σ₁ * MvPolynomial.X 0) := by
      rw [MvPolynomial.C_mul']; exact (triSub (1, 0, 0)).smul_mem σ₁ (isTriHomog_X 0)
    have h1 := isTriHomog_mul h1a (isTriHomog_sub_CX y (isTriHomog_X 3) (isTriHomog_X 2))
    have h2a : IsTriHomog (0, 1, 0) (MvPolynomial.C σ₂ * MvPolynomial.X 2) := by
      rw [MvPolynomial.C_mul']; exact (triSub (0, 1, 0)).smul_mem σ₂ (isTriHomog_X 2)
    have h2 := isTriHomog_mul h2a (isTriHomog_sub_CX x (isTriHomog_X 1) (isTriHomog_X 0))
    have h2' : IsTriHomog (1, 1, 0)
        (MvPolynomial.C σ₂ * MvPolynomial.X 2 * (MvPolynomial.X 1 - MvPolynomial.C x * MvPolynomial.X 0)) := by
      convert h2 using 1
    exact (triSub (1, 1, 0)).sub_mem h1 h2'
  have hLde : dehomog L = ℓ := by
    simp only [L, ℓ, map_sub, map_mul, dehomog, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    ring
  -- Show `L` is not a unit (actually `L` vanishes at `(x, y, 0)` and has nonzero coeff of `X₀ Y₁` or `X₁ Y₀`)
  -- Actually `L` might be divisible by `X₀` (if `σ₂ = 0`) or `Y₀` (if `σ₁ = 0`); strip `X₀`/`Y₀` cleanly!
  let L₀ : TriS :=
    if σ₁ ≠ 0 ∧ σ₂ ≠ 0 then L
    else if σ₁ ≠ 0 then MvPolynomial.C σ₁ * (MvPolynomial.X 3 - MvPolynomial.C y * MvPolynomial.X 2)
    else MvPolynomial.C (-σ₂) * (MvPolynomial.X 1 - MvPolynomial.C x * MvPolynomial.X 0)
  let dL : ℕ × ℕ × ℕ := if σ₁ ≠ 0 ∧ σ₂ ≠ 0 then (1, 1, 0) else if σ₁ ≠ 0 then (0, 1, 0) else (1, 0, 0)
  have hL₀_hom : IsTriHomog dL L₀ := by
    simp only [L₀, dL]
    split_ifs
    · exact hLhom
    · rw [MvPolynomial.C_mul']; exact (triSub (0, 1, 0)).smul_mem σ₁ (isTriHomog_sub_CX y (isTriHomog_X 3) (isTriHomog_X 2))
    · rw [MvPolynomial.C_mul']; exact (triSub (1, 0, 0)).smul_mem (-σ₂) (isTriHomog_sub_CX x (isTriHomog_X 1) (isTriHomog_X 0))
  have hL₀_de : dehomog L₀ = ℓ := by
    simp only [L₀]
    split_ifs with h12 h1
    · exact hLde
    · have hσ2 : σ₂ = 0 := by tauto
      simp [ℓ, hσ2, dehomog]
    · have hσ1 : σ₁ = 0 := not_not.mp h1
      simp [ℓ, hσ1, dehomog]
  have hL₀_notUnit : ¬ IsUnit L₀ := by
    intro hu
    have hdeu : IsUnit (dehomog L₀) := hu.map dehomog
    rw [hL₀_de] at hdeu
    -- A unit in `MvPolynomial (Fin 3) ℚ` is a nonzero constant, so its eval at `(x, y, 0)` is nonzero!
    have hev0 : MvPolynomial.eval (fun k : Fin 3 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => 0) ℓ = 0 := by
      simp [ℓ]
    have hne0 : MvPolynomial.eval (fun k : Fin 3 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => 0) ℓ ≠ 0 :=
      (hdeu.map _).ne_zero
    exact hne0 hev0
  -- Key lifting lemma: if `F ∈ triSub d` and `ℓ ∣ dehomog F`, then `L₀ ∣ F` in `TriS`!
  have hlift_dvd : ∀ {d : ℕ × ℕ × ℕ} {F : TriS}, IsTriHomog d F → ℓ ∣ dehomog F → L₀ ∣ F := by
    intro d F hFd ⟨g, hg⟩
    by_cases hF0 : F = 0
    · rw [hF0]; exact dvd_zero _
    have hg0 : g ≠ 0 := fun h0 => hF0 (homog_dehomog_eq hFd ▸ by rw [hg, h0, mul_zero, homog]; simp)
    -- Bound the degrees of `g` using `dehomog F = ℓ * g`
    have hdegF : ∀ e ∈ (dehomog F).support, e 0 ≤ d.1 ∧ e 1 ≤ d.2.1 ∧ e 2 ≤ d.2.2 := by
      intro e he
      have hcoef := MvPolynomial.mem_support_iff.mp he
      rw [F.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoef
      obtain ⟨e', he', hne⟩ : ∃ e' ∈ F.support,
          (dehomog (MvPolynomial.monomial e' (F.coeff e'))).coeff e ≠ 0 := by
        by_contra hall; push Not at hall; exact hcoef (Finset.sum_eq_zero hall)
      have hde' := hFd e' he'
      have h1' : e' 0 + e' 1 = d.1 := congrArg Prod.fst hde'
      have h2' : e' 2 + e' 3 = d.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hde'
      have h3' : e' 4 + e' 5 = d.2.2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hde'
      rw [dehomog_monomial, MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · subst heq; change e' 1 ≤ d.1 ∧ e' 3 ≤ d.2.1 ∧ e' 5 ≤ d.2.2; omega
      · exact absurd rfl hne
    -- Compute `deg_0 g`, `deg_1 g`, `deg_2 g` from `ℓ * g = dehomog F` via `MvPolynomial.degreeOf`
    have hcoeff_ℓ0 : ℓ.coeff (Finsupp.single (0 : Fin 3) 1) = -σ₂ := by
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single (0 : Fin 3) 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      simp [ℓ, mul_sub, MvPolynomial.coeff_X, MvPolynomial.C_mul', MvPolynomial.coeff_C,
        Finsupp.single_eq_single_iff, hne0]
    have hcoeff_ℓ1 : ℓ.coeff (Finsupp.single (1 : Fin 3) 1) = σ₁ := by
      have hne1 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single (1 : Fin 3) 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      simp [ℓ, mul_sub, MvPolynomial.coeff_X, MvPolynomial.C_mul', MvPolynomial.coeff_C,
        Finsupp.single_eq_single_iff, hne1]
    have hdeg_le : ∀ i : Fin 3, MvPolynomial.degreeOf i ℓ + MvPolynomial.degreeOf i g ≤
        (match i with | ⟨0, _⟩ => d.1 | ⟨1, _⟩ => d.2.1 | ⟨2, _⟩ => d.2.2) := by
      intro i
      have hmul : MvPolynomial.degreeOf i (ℓ * g) =
          MvPolynomial.degreeOf i ℓ + MvPolynomial.degreeOf i g := by
        have hℓ0 : ℓ ≠ 0 := by
          intro h0
          rcases hσ with hσ1 | hσ2
          · have hc := congrArg (fun p : MvPolynomial (Fin 3) ℚ => p.coeff (Finsupp.single (1 : Fin 3) 1)) h0
            rw [hcoeff_ℓ1] at hc
            exact hσ1 (by simpa using hc)
          · have hc := congrArg (fun p : MvPolynomial (Fin 3) ℚ => p.coeff (Finsupp.single (0 : Fin 3) 1)) h0
            rw [hcoeff_ℓ0] at hc
            exact hσ2 (neg_eq_zero.mp (by simpa using hc))
        exact MvPolynomial.degreeOf_mul_eq (n := i) hℓ0 hg0
      rw [← hmul, ← hg, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun e he => ?_
      have hb := hdegF e he
      fin_cases i <;> dsimp <;> omega
    have hdL_le : dL.1 + MvPolynomial.degreeOf 0 g ≤ d.1 ∧
        dL.2.1 + MvPolynomial.degreeOf 1 g ≤ d.2.1 ∧
        dL.2.2 + MvPolynomial.degreeOf 2 g ≤ d.2.2 := by
      have hℓ0 : dL.1 ≤ MvPolynomial.degreeOf 0 ℓ := by
        simp only [dL]
        split_ifs with h12 h1
        · have hmem : Finsupp.single (0 : Fin 3) 1 ∈ ℓ.support :=
            MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_ℓ0]; exact neg_ne_zero.mpr h12.2)
          rw [MvPolynomial.degreeOf_eq_sup]
          exact le_trans (by simp) (Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e 0) hmem)
        · simp
        · have hσ2 : σ₂ ≠ 0 := hσ.resolve_left h1
          have hmem : Finsupp.single (0 : Fin 3) 1 ∈ ℓ.support :=
            MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_ℓ0]; exact neg_ne_zero.mpr hσ2)
          rw [MvPolynomial.degreeOf_eq_sup]
          exact le_trans (by simp) (Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e 0) hmem)
      have hℓ1 : dL.2.1 ≤ MvPolynomial.degreeOf 1 ℓ := by
        simp only [dL]
        split_ifs with h12 h1
        · have hmem : Finsupp.single (1 : Fin 3) 1 ∈ ℓ.support :=
            MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_ℓ1]; exact h12.1)
          rw [MvPolynomial.degreeOf_eq_sup]
          exact le_trans (by simp) (Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e 1) hmem)
        · have hmem : Finsupp.single (1 : Fin 3) 1 ∈ ℓ.support :=
            MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_ℓ1]; exact h1)
          rw [MvPolynomial.degreeOf_eq_sup]
          exact le_trans (by simp) (Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e 1) hmem)
        · simp
      have hℓ2 : dL.2.2 = 0 := by simp only [dL]; split_ifs <;> rfl
      have h0 := hdeg_le 0; have h1 := hdeg_le 1; have h2 := hdeg_le 2
      dsimp at h0 h1 h2
      omega
    let dg : ℕ × ℕ × ℕ := (d.1 - dL.1, d.2.1 - dL.2.1, d.2.2 - dL.2.2)
    let G : TriS := homog dg g
    have hGhom : IsTriHomog dg G := by
      dsimp only [G]
      rw [homog]
      refine Submodule.sum_mem (triSub dg) fun e he => ?_
      have he0 : e 0 ≤ dg.1 := by
        have := Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e 0) he
        rw [← MvPolynomial.degreeOf_eq_sup] at this; dsimp [dg]; omega
      have he1 : e 1 ≤ dg.2.1 := by
        have := Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e 1) he
        rw [← MvPolynomial.degreeOf_eq_sup] at this; dsimp [dg]; omega
      have he2 : e 2 ≤ dg.2.2 := by
        have := Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e 2) he
        rw [← MvPolynomial.degreeOf_eq_sup] at this; dsimp [dg]; omega
      rw [MvPolynomial.C_mul']
      refine (triSub dg).smul_mem _ ?_
      have hpow : ∀ (n : ℕ) (k : Fin 6) (dk : ℕ × ℕ × ℕ), IsTriHomog dk (MvPolynomial.X k : TriS) →
          IsTriHomog (n * dk.1, n * dk.2.1, n * dk.2.2) ((MvPolynomial.X k : TriS) ^ n) := by
        intro n k dk hdk
        induction n with
        | zero =>
          simp only [zero_mul, pow_zero]
          intro a ha; rw [MvPolynomial.support_one, mem_singleton] at ha; subst ha; exact trideg_zero
        | succ n ih =>
          rw [pow_succ]; convert isTriHomog_mul ih hdk using 1; ext <;> dsimp <;> ring
      have hm := isTriHomog_mul
        (isTriHomog_mul
          (isTriHomog_mul
            (isTriHomog_mul
              (isTriHomog_mul (hpow (dg.1 - e 0) 0 (1, 0, 0) (isTriHomog_X 0))
                (hpow (e 0) 1 (1, 0, 0) (isTriHomog_X 1)))
              (hpow (dg.2.1 - e 1) 2 (0, 1, 0) (isTriHomog_X 2)))
            (hpow (e 1) 3 (0, 1, 0) (isTriHomog_X 3)))
          (hpow (dg.2.2 - e 2) 4 (0, 0, 1) (isTriHomog_X 4)))
        (hpow (e 2) 5 (0, 0, 1) (isTriHomog_X 5))
      change IsTriHomog dg _
      convert hm using 1
      ext <;> dsimp <;> omega
    have hLG_hom : IsTriHomog d (L₀ * G) := by
      have hm := isTriHomog_mul hL₀_hom hGhom
      convert hm using 1
      ext <;> dsimp [dg] <;> omega
    have hLG_eq : L₀ * G = F := by
      rw [← homog_dehomog_eq hLG_hom, ← homog_dehomog_eq hFd, map_mul, hL₀_de, dehomog_homog, hg]
    exact ⟨G, hLG_eq.symm⟩
  have hPmem : P ∈ 𝔮 := hPQ (Ideal.subset_span (by simp))
  have hQmem : Q ∈ 𝔮 := hPQ (Ideal.subset_span (by simp))
  have hLP : L₀ ∣ P := hlift_dvd hPhom (hdvd_dehomog P hPmem (a, b, c) hPhom)
  have hLQ : L₀ ∣ Q := hlift_dvd hQhom (hdvd_dehomog Q hQmem (D₁, D₂, D₃) hQhom)
  obtain ⟨u, hu⟩ := hLP
  have hu_unit : IsUnit u := (hPirr.isUnit_or_isUnit hu).resolve_left hL₀_notUnit
  have hPQ_dvd : P ∣ Q := by
    obtain ⟨v, hv⟩ := hLQ
    obtain ⟨uinv, huinv⟩ := hu_unit.exists_right_inv
    refine ⟨uinv * v, ?_⟩
    calc Q = L₀ * v := hv
      _ = L₀ * (u * uinv) * v := by rw [huinv, mul_one]
      _ = P * (uinv * v) := by rw [hu]; ring
  exact hQnot (Ideal.mem_span_singleton.mpr hPQ_dvd)

/-- **Case 0 (2D surface stabilizer):** if an irreducible tri-homogeneous polynomial `P` (not
divisible by `X₀, Y₀, Z₀, Z₁`) is stabilized up to association by `(σ₁, σ₂, lam)` and
`(σ₁', σ₂', lam')` with `0 < lam, lam' ≠ 1`, then `(σ₁, σ₂)` and `(σ₁', σ₂')` are collinear! -/
theorem surface_shift_invariant_collinear {P : TriS} {a b c : ℕ}
    (hPirr : Irreducible P) (hPhom : IsTriHomog (a, b, c) P)
    (hX0 : ¬ MvPolynomial.X (0 : Fin 6) ∣ P) (hY0 : ¬ MvPolynomial.X (2 : Fin 6) ∣ P)
    (hZ0 : ¬ MvPolynomial.X (4 : Fin 6) ∣ P) (hZ1 : ¬ MvPolynomial.X (5 : Fin 6) ∣ P)
    {σ₁ σ₂ lam σ₁' σ₂' lam' : ℚ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hlam0' : 0 < lam') (_hlam1' : lam' ≠ 1)
    (hstab1 : Associated (triShift σ₁ σ₂ lam hlam0.ne' P) P)
    (hstab2 : Associated (triShift σ₁' σ₂' lam' hlam0'.ne' P) P) :
    σ₁' * σ₂ = σ₂' * σ₁ := by
  -- Step 1: For any `Associated (triShift σ₁ σ₂ lam P) P`, `u` is a nonzero rational constant,
  -- and comparing the leading total-degree part in `(u, v)` of each `Y^l` coefficient forces `c = 0` and `u = 1`!
  have hunit_const : ∀ u : TriSˣ, ∃ q : ℚ, q ≠ 0 ∧ (u : TriS) = MvPolynomial.C q := by
    intro u
    have hmul : (u : TriS) * (u⁻¹ : TriSˣ) = 1 := by exact_mod_cast u.mul_inv
    have hu0 : (u : TriS) ≠ 0 := u.ne_zero
    have hinv0 : ((u⁻¹ : TriSˣ) : TriS) ≠ 0 := u⁻¹.ne_zero
    have hvar : ∀ k : Fin 6, MvPolynomial.degreeOf k (u : TriS) = 0 := by
      intro k
      have hdm := MvPolynomial.degreeOf_mul_eq (n := k) hu0 hinv0
      rw [hmul, MvPolynomial.degreeOf_one] at hdm
      omega
    have htd0 : (u : TriS).totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
      have hzero : ∀ k : Fin 6, e k = 0 := fun k => by
        have hk := Finset.le_sup (f := fun e : Fin 6 →₀ ℕ => e k) he
        rw [← MvPolynomial.degreeOf_eq_sup] at hk
        have := hvar k
        omega
      simp [Finsupp.sum_fintype, hzero]
    have heqC : (u : TriS) = MvPolynomial.C ((u : TriS).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    refine ⟨(u : TriS).coeff 0, ?_, heqC⟩
    intro h0; rw [h0, map_zero] at heqC; exact hu0 heqC
  obtain ⟨u1, hu1⟩ := hstab1
  obtain ⟨u2, hu2⟩ := hstab2
  obtain ⟨q1, hq1_ne, hq1⟩ := hunit_const u1
  obtain ⟨q2, hq2_ne, hq2⟩ := hunit_const u2
  -- Extract `evalTri (x + σ₁, y + σ₂, lam * Y) P = q1⁻¹ * evalTri (x, y, Y) P`
  have hev1 : ∀ x y Y : ℚ, evalTri (x + σ₁, y + σ₂, lam * Y) P = q1⁻¹ * evalTri (x, y, Y) P := by
    intro x y Y
    have h1 := congrArg (evalTri (x, y, Y)) hu1
    rw [map_mul, hq1] at h1
    change evalTri (x, y, Y) (triShiftHom σ₁ σ₂ lam P) * evalTri (x, y, Y) (MvPolynomial.C q1) =
      evalTri (x, y, Y) P at h1
    rw [evalTri_triShiftHom] at h1
    simp only [evalTri, MvPolynomial.eval_C] at h1 ⊢
    field_simp [hq1_ne]
    linarith
  have hev2 : ∀ x y Y : ℚ, evalTri (x + σ₁', y + σ₂', lam' * Y) P = q2⁻¹ * evalTri (x, y, Y) P := by
    intro x y Y
    have h2 := congrArg (evalTri (x, y, Y)) hu2
    rw [map_mul, hq2] at h2
    change evalTri (x, y, Y) (triShiftHom σ₁' σ₂' lam' P) * evalTri (x, y, Y) (MvPolynomial.C q2) =
      evalTri (x, y, Y) P at h2
    rw [evalTri_triShiftHom] at h2
    simp only [evalTri, MvPolynomial.eval_C] at h2 ⊢
    field_simp [hq2_ne]
    linarith
  -- Decompose `dehomog P` by powers of `Z` (`var 2`):
  -- For any fixed `(x, y)` and `n : ℕ`: `eval (x + n σ₁, y + n σ₂, lam^n Y) P = q1^(-n) * eval (x, y, Y) P`
  -- Wait: for a fixed `Y = 1`, let `f(x, y, Y) = dehomog P = ∑_l f_l(x, y) Y^l`.
  -- `f_l(x + σ₁, y + σ₂) * lam^l = q1⁻¹ * f_l(x, y)` for EVERY `l`!
  let e2 : Fin 3 ≃ Option (Fin 2) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 1 | ⟨2, _⟩ => none
      invFun := fun o => match o with | none => 2 | some ⟨0, _⟩ => 0 | some ⟨1, _⟩ => 1
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun o => by rcases o with _ | j; rfl; fin_cases j <;> rfl }
  let ψ : MvPolynomial (Fin 3) ℚ ≃+* Polynomial (MvPolynomial (Fin 2) ℚ) :=
    (MvPolynomial.renameEquiv ℚ e2).toRingEquiv.trans (MvPolynomial.optionEquivLeft ℚ (Fin 2)).toRingEquiv
  let G := ψ (dehomog P)
  have hG_coeff_shift : ∀ (τ₁ τ₂ mu r : ℚ),
      (∀ x y Y : ℚ, evalTri (x + τ₁, y + τ₂, mu * Y) P = r * evalTri (x, y, Y) P) →
      ∀ l : ℕ, ∀ x y : ℚ,
        MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + τ₁ | ⟨1, _⟩ => y + τ₂)
          (G.coeff l) * mu ^ l =
        r * MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y)
          (G.coeff l) := by
    intro τ₁ τ₂ mu r hev l x y
    -- Both sides are the `l`-th coefficient of the univariate polynomial `Y ↦ eval (x + τ₁, y + τ₂, mu * Y) P`!
    let evA : MvPolynomial (Fin 2) ℚ →+* ℚ :=
      MvPolynomial.eval fun k : Fin 2 => match k with | ⟨0, _⟩ => x + τ₁ | ⟨1, _⟩ => y + τ₂
    let evB : MvPolynomial (Fin 2) ℚ →+* ℚ :=
      MvPolynomial.eval fun k : Fin 2 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y
    let pA : ℚ[X] := (G.map evA).comp (Polynomial.C mu * Polynomial.X)
    let pB : ℚ[X] := Polynomial.C r * G.map evB
    have hp_eq : pA = pB := by
      apply Polynomial.funext
      intro Y
      have hA : pA.eval Y = evalTri (x + τ₁, y + τ₂, mu * Y) P := by
        rw [← eval_dehomog]
        let h1 : MvPolynomial (Fin 3) ℚ →+* ℚ :=
          ((Polynomial.evalRingHom (mu * Y)).comp (Polynomial.mapRingHom evA)).comp ψ.toRingHom
        have hh : h1 = MvPolynomial.eval (fun k : Fin 3 =>
            match k with | ⟨0, _⟩ => x + τ₁ | ⟨1, _⟩ => y + τ₂ | ⟨2, _⟩ => mu * Y) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [h1, evA, ψ, MvPolynomial.optionEquivLeft]
          · intro k; fin_cases k <;> simp [h1, evA, ψ, e2, MvPolynomial.optionEquivLeft]
        have h2 := DFunLike.congr_fun hh (dehomog P)
        simpa [pA, h1, G, Polynomial.eval_comp] using h2
      have hB : pB.eval Y = r * evalTri (x, y, Y) P := by
        rw [← eval_dehomog]
        let h1 : MvPolynomial (Fin 3) ℚ →+* ℚ :=
          ((Polynomial.evalRingHom Y).comp (Polynomial.mapRingHom evB)).comp ψ.toRingHom
        have hh : h1 = MvPolynomial.eval (fun k : Fin 3 =>
            match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => Y) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [h1, evB, ψ, MvPolynomial.optionEquivLeft]
          · intro k; fin_cases k <;> simp [h1, evB, ψ, e2, MvPolynomial.optionEquivLeft]
        have h2 := DFunLike.congr_fun hh (dehomog P)
        simpa [pB, h1, G] using congrArg (r * ·) h2
      rw [hA, hB, hev]
    have hc := congrArg (fun p : ℚ[X] => p.coeff l) hp_eq
    simp only [pA, pB, coeff_comp_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
    rw [mul_comm] at hc
    exact hc
  -- If `f ∈ ℚ[u, v]` is nonzero and `f(x + τ₁, y + τ₂) = s * f(x, y)` for all `x, y`, then `s = 1`!
  have hshift_scale_eq_one : ∀ (f : MvPolynomial (Fin 2) ℚ) (τ₁ τ₂ s : ℚ), f ≠ 0 →
      (∀ x y : ℚ, MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + τ₁ | ⟨1, _⟩ => y + τ₂) f =
        s * MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y) f) → s = 1 := by
    intro f τ₁ τ₂ s hf0 hfs
    -- Pick a point `(x₀, y₀)` where `f(x₀, y₀) ≠ 0`, and consider the univariate polynomial `p(t) = f(x₀ + t τ₁, y₀ + t τ₂)`
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 2 → ℚ, MvPolynomial.eval v₀ f ≠ 0 := by
      by_contra hall; push Not at hall; exact hf0 (MvPolynomial.funext fun v => by simpa using hall v)
    let x₀ := v₀ 0
    let y₀ := v₀ 1
    let pt : ℚ[X] := MvPolynomial.eval₂Hom Polynomial.C
      (fun k : Fin 2 => match k with
        | ⟨0, _⟩ => Polynomial.C x₀ + Polynomial.X * Polynomial.C τ₁
        | ⟨1, _⟩ => Polynomial.C y₀ + Polynomial.X * Polynomial.C τ₂) f
    have hpt0 : pt ≠ 0 := by
      intro h0
      have hev0 := congrArg (Polynomial.eval 0) h0
      have h1 : pt.eval 0 = MvPolynomial.eval v₀ f := by
        have hc : (Polynomial.evalRingHom (0 : ℚ)).comp
            (MvPolynomial.eval₂Hom Polynomial.C fun k : Fin 2 => match k with
              | ⟨0, _⟩ => Polynomial.C x₀ + Polynomial.X * Polynomial.C τ₁
              | ⟨1, _⟩ => Polynomial.C y₀ + Polynomial.X * Polynomial.C τ₂) = MvPolynomial.eval v₀ := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro k; fin_cases k <;> simp [x₀, y₀]
        exact DFunLike.congr_fun hc f
      rw [h1] at hev0
      exact hv₀ hev0
    have hpt_shift : pt.comp (Polynomial.X + 1) = Polynomial.C s * pt := by
      apply Polynomial.funext
      intro t
      have h1 : (pt.comp (Polynomial.X + 1)).eval t =
          MvPolynomial.eval (fun k : Fin 2 => match k with
            | ⟨0, _⟩ => (x₀ + t * τ₁) + τ₁ | ⟨1, _⟩ => (y₀ + t * τ₂) + τ₂) f := by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have hc : (Polynomial.evalRingHom (t + 1)).comp
            (MvPolynomial.eval₂Hom Polynomial.C fun k : Fin 2 => match k with
              | ⟨0, _⟩ => Polynomial.C x₀ + Polynomial.X * Polynomial.C τ₁
              | ⟨1, _⟩ => Polynomial.C y₀ + Polynomial.X * Polynomial.C τ₂) =
            MvPolynomial.eval (fun k : Fin 2 => match k with
              | ⟨0, _⟩ => (x₀ + t * τ₁) + τ₁ | ⟨1, _⟩ => (y₀ + t * τ₂) + τ₂) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro k; fin_cases k <;> simp <;> ring
        exact DFunLike.congr_fun hc f
      have h2 : pt.eval t = MvPolynomial.eval (fun k : Fin 2 => match k with
          | ⟨0, _⟩ => x₀ + t * τ₁ | ⟨1, _⟩ => y₀ + t * τ₂) f := by
        have hc : (Polynomial.evalRingHom t).comp
            (MvPolynomial.eval₂Hom Polynomial.C fun k : Fin 2 => match k with
              | ⟨0, _⟩ => Polynomial.C x₀ + Polynomial.X * Polynomial.C τ₁
              | ⟨1, _⟩ => Polynomial.C y₀ + Polynomial.X * Polynomial.C τ₂) =
            MvPolynomial.eval (fun k : Fin 2 => match k with
              | ⟨0, _⟩ => x₀ + t * τ₁ | ⟨1, _⟩ => y₀ + t * τ₂) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro k; fin_cases k <;> simp <;> ring
        exact DFunLike.congr_fun hc f
      rw [h1, Polynomial.eval_mul, Polynomial.eval_C, h2, hfs]
    have hlc_eq := congrArg Polynomial.leadingCoeff hpt_shift
    have hlc1 : (pt.comp (Polynomial.X + 1)).leadingCoeff = pt.leadingCoeff := by
      have ht := Polynomial.leadingCoeff_taylor (r := (1 : ℚ)) (f := pt)
      rwa [Polynomial.taylor_apply, show Polynomial.C (1 : ℚ) = 1 from map_one _] at ht
    rw [hlc1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc_eq
    have hne : pt.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpt0
    have : s * pt.leadingCoeff = 1 * pt.leadingCoeff := by rw [one_mul]; exact hlc_eq.symm
    exact mul_right_cancel₀ hne this
  -- Apply `hshift_scale_eq_one` to EVERY nonzero `G.coeff l`!
  have hl_eq : ∀ l : ℕ, G.coeff l ≠ 0 → lam ^ l = q1⁻¹ := by
    intro l hl0
    have h1 := hG_coeff_shift σ₁ σ₂ lam q1⁻¹ hev1 l
    have h2 : ∀ x y : ℚ, MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + σ₁ | ⟨1, _⟩ => y + σ₂)
        (G.coeff l) = (q1⁻¹ * (lam ^ l)⁻¹) * MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y)
        (G.coeff l) := by
      intro x y
      have hx := h1 x y
      have hlam_ne : lam ^ l ≠ 0 := pow_ne_zero l hlam0.ne'
      calc MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + σ₁ | ⟨1, _⟩ => y + σ₂) (G.coeff l)
          = (MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + σ₁ | ⟨1, _⟩ => y + σ₂)
              (G.coeff l) * lam ^ l) * (lam ^ l)⁻¹ := by rw [mul_inv_cancel_right₀ hlam_ne]
        _ = (q1⁻¹ * (lam ^ l)⁻¹) *
            MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y) (G.coeff l) := by
          rw [hx]; ring
    have hs1 := hshift_scale_eq_one (G.coeff l) σ₁ σ₂ (q1⁻¹ * (lam ^ l)⁻¹) hl0 h2
    have hlam_ne : lam ^ l ≠ 0 := pow_ne_zero l hlam0.ne'
    calc lam ^ l = 1 * lam ^ l := (one_mul _).symm
      _ = (q1⁻¹ * (lam ^ l)⁻¹) * lam ^ l := by rw [hs1]
      _ = q1⁻¹ := inv_mul_cancel_right₀ hlam_ne q1⁻¹
  -- Since `lam > 0, lam ≠ 1`, `l ↦ lam^l` is injective, so AT MOST ONE `l` has `G.coeff l ≠ 0`!
  have hG0_ne : G.coeff 0 ≠ 0 := by
    intro h0
    -- If `G.coeff 0 = 0`, then `Z` divides `dehomog P`, so `X 5 ∣ P`!
    have hXdvd : Polynomial.X ∣ G := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨H, hGH⟩ := hXdvd
    have hZ5 : MvPolynomial.X (5 : Fin 6) ∣ P := by
      have hdeP : dehomog P = MvPolynomial.X 2 * ψ.symm H := by
        have h1 := congrArg ψ.symm hGH
        rw [ψ.symm_apply_apply, map_mul] at h1
        have hX2 : ψ.symm Polynomial.X = MvPolynomial.X 2 := by
          apply ψ.injective; simp [ψ, e2, MvPolynomial.optionEquivLeft]
        rwa [hX2] at h1
      -- Since `P` is tri-homogeneous and `X 2 ∣ dehomog P`, every monomial of `P` has `e 5 ≥ 1`!
      have hc0 : ∀ e ∈ P.support, 1 ≤ e 5 := by
        intro e he
        by_contra hlt
        have he5 : e 5 = 0 := by omega
        -- Check coeff of `(e 1, e 3, 0)` in `dehomog P`
        let e3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k : Fin 3 =>
          match k with | ⟨0, _⟩ => e 1 | ⟨1, _⟩ => e 3 | ⟨2, _⟩ => 0
        have hcoef0 : (dehomog P).coeff e3 = 0 := by
          rw [hdeP, MvPolynomial.coeff_X_mul']
          simp [e3]
        -- But `(dehomog P).coeff e3 = P.coeff e ≠ 0`!
        have hcoef_eq : (dehomog P).coeff e3 = P.coeff e := by
          rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
          have hterm : ∀ e' ∈ P.support,
              (dehomog (MvPolynomial.monomial e' (P.coeff e'))).coeff e3 =
                if e' = e then P.coeff e' else 0 := by
            intro e' he'
            rw [dehomog_monomial, MvPolynomial.coeff_monomial]
            have hde' := hPhom e' he'
            have hde := hPhom e he
            have hiff : (Finsupp.equivFunOnFinite.symm fun k : Fin 3 =>
                match k with | ⟨0, _⟩ => e' 1 | ⟨1, _⟩ => e' 3 | ⟨2, _⟩ => e' 5) = e3 ↔ e' = e := by
              constructor
              · intro heq
                have k1 : e' 1 = e 1 := by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simpa [e3] using this
                have k3 : e' 3 = e 3 := by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq; simpa [e3] using this
                have k5 : e' 5 = 0 := by have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq; simpa [e3] using this
                have hd1 : e' 0 + e' 1 = e 0 + e 1 := by
                  have a1 : e' 0 + e' 1 = a := congrArg Prod.fst hde'
                  have b1 : e 0 + e 1 = a := congrArg Prod.fst hde; omega
                have hd2 : e' 2 + e' 3 = e 2 + e 3 := by
                  have a2 : e' 2 + e' 3 = b := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hde'
                  have b2 : e 2 + e 3 = b := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hde; omega
                have hd3 : e' 4 + e' 5 = e 4 + e 5 := by
                  have a3 : e' 4 + e' 5 = c := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hde'
                  have b3 : e 4 + e 5 = c := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hde; omega
                ext k; fin_cases k <;> dsimp <;> omega
              · intro heq; subst heq; ext k; fin_cases k <;> simp [e3, he5]
            simp [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single e]
          · simp
          · intro b _ hbe; simp [hbe]
          · intro hnot; exact absurd he hnot
        rw [hcoef_eq] at hcoef0
        exact MvPolynomial.mem_support_iff.mp he hcoef0
      refine ⟨∑ e ∈ P.support, MvPolynomial.monomial (e - Finsupp.single (5 : Fin 6) 1) (P.coeff e), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [P.as_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun d => MvPolynomial.monomial d (P.coeff e)) ?_
      ext k
      change e k = (Finsupp.single (5 : Fin 6) 1 k) + (e k - Finsupp.single (5 : Fin 6) 1 k)
      simp only [Finsupp.single_apply]
      have h1 := hc0 e he
      fin_cases k
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp; omega
    exact hZ1 hZ5
  -- Now `q1⁻¹ = lam^0 = 1`, and for all `l ≥ 1`, `G.coeff l = 0`!
  have hq1_eq : q1⁻¹ = 1 := by simpa using (hl_eq 0 hG0_ne).symm
  have hG_deg0 : ∀ l : ℕ, l ≠ 0 → G.coeff l = 0 := by
    intro l hl
    by_contra hne
    have h1 := hl_eq l hne
    rw [hq1_eq] at h1
    have hpow : lam ^ l = lam ^ 0 := by simpa using h1
    exact hl (pow_right_injective₀ hlam0 hlam1 hpow)
  -- And similarly for the second shift `(σ₁', σ₂', lam')`: `q2⁻¹ = 1`!
  have hq2_eq : q2⁻¹ = 1 := by
    have h1 := hG_coeff_shift σ₁' σ₂' lam' q2⁻¹ hev2 0
    simp only [pow_zero, mul_one] at h1
    exact hshift_scale_eq_one (G.coeff 0) σ₁' σ₂' q2⁻¹ hG0_ne h1
  -- So `f := G.coeff 0 ∈ ℚ[u, v]` is invariant under BOTH `(σ₁, σ₂)` and `(σ₁', σ₂')`!
  let f : MvPolynomial (Fin 2) ℚ := G.coeff 0
  have hf_inv1 : ∀ x y : ℚ, MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + σ₁ | ⟨1, _⟩ => y + σ₂) f =
      MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y) f := by
    intro x y; simpa [f, hq1_eq] using hG_coeff_shift σ₁ σ₂ lam q1⁻¹ hev1 0 x y
  have hf_inv2 : ∀ x y : ℚ, MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x + σ₁' | ⟨1, _⟩ => y + σ₂') f =
      MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y) f := by
    intro x y; simpa [f, hq2_eq] using hG_coeff_shift σ₁' σ₂' lam' q2⁻¹ hev2 0 x y
  -- If `σ₁' * σ₂ ≠ σ₂' * σ₁`, then `f` is constant on the full lattice `ℕ (σ₁, σ₂) + ℕ (σ₁', σ₂')`,
  -- so `f` is a constant polynomial `C c₀`, hence `P = C c₀ * X₀^a * Y₀^b * Z₀^c` — contradicting `P` irreducible!
  by_contra hdet
  have hlat : ∀ m n : ℕ,
      MvPolynomial.eval (fun k : Fin 2 => match k with
        | ⟨0, _⟩ => (m : ℚ) * σ₁ + (n : ℚ) * σ₁'
        | ⟨1, _⟩ => (m : ℚ) * σ₂ + (n : ℚ) * σ₂') f =
      MvPolynomial.eval 0 f := by
    intro m n
    induction m with
    | zero =>
      induction n with
      | zero =>
        have h0eq : (fun k : Fin 2 => match k with
            | ⟨0, _⟩ => ((0 : ℕ) : ℚ) * σ₁ + ((0 : ℕ) : ℚ) * σ₁'
            | ⟨1, _⟩ => ((0 : ℕ) : ℚ) * σ₂ + ((0 : ℕ) : ℚ) * σ₂') = 0 := by
          ext k; fin_cases k <;> simp
        rw [h0eq]
      | succ n ihn =>
        have h1 := hf_inv2 ((n : ℚ) * σ₁') ((n : ℚ) * σ₂')
        have heq0 : (fun k : Fin 2 => match k with
            | ⟨0, _⟩ => ((0 : ℕ) : ℚ) * σ₁ + ((n + 1 : ℕ) : ℚ) * σ₁'
            | ⟨1, _⟩ => ((0 : ℕ) : ℚ) * σ₂ + ((n + 1 : ℕ) : ℚ) * σ₂') =
            (fun k : Fin 2 => match k with
            | ⟨0, _⟩ => (n : ℚ) * σ₁' + σ₁'
            | ⟨1, _⟩ => (n : ℚ) * σ₂' + σ₂') := by
          ext k; fin_cases k <;> dsimp <;> push_cast <;> ring
        have heq1 : (fun k : Fin 2 => match k with
            | ⟨0, _⟩ => (n : ℚ) * σ₁'
            | ⟨1, _⟩ => (n : ℚ) * σ₂') =
            (fun k : Fin 2 => match k with
            | ⟨0, _⟩ => ((0 : ℕ) : ℚ) * σ₁ + (n : ℚ) * σ₁'
            | ⟨1, _⟩ => ((0 : ℕ) : ℚ) * σ₂ + (n : ℚ) * σ₂') := by
          ext k; fin_cases k <;> dsimp <;> ring
        rw [heq0, h1, heq1]
        exact ihn
    | succ m ihm =>
      have h1 := hf_inv1 ((m : ℚ) * σ₁ + (n : ℚ) * σ₁') ((m : ℚ) * σ₂ + (n : ℚ) * σ₂')
      have heq : (fun k : Fin 2 => match k with
          | ⟨0, _⟩ => ((m + 1 : ℕ) : ℚ) * σ₁ + (n : ℚ) * σ₁'
          | ⟨1, _⟩ => ((m + 1 : ℕ) : ℚ) * σ₂ + (n : ℚ) * σ₂') =
          (fun k : Fin 2 => match k with
          | ⟨0, _⟩ => (m : ℚ) * σ₁ + (n : ℚ) * σ₁' + σ₁
          | ⟨1, _⟩ => (m : ℚ) * σ₂ + (n : ℚ) * σ₂' + σ₂) := by
        ext k; fin_cases k <;> dsimp <;> push_cast <;> ring
      rw [heq]
      exact h1.trans ihm
  -- Pull back `f - C (eval 0 f)` by the invertible linear map `(t, s) ↦ (t σ₁ + s σ₁', t σ₂ + s σ₂')`
  let linMap : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 2 =>
      match k with
      | ⟨0, _⟩ => MvPolynomial.C σ₁ * MvPolynomial.X 0 + MvPolynomial.C σ₁' * MvPolynomial.X 1
      | ⟨1, _⟩ => MvPolynomial.C σ₂ * MvPolynomial.X 0 + MvPolynomial.C σ₂' * MvPolynomial.X 1
  have hlin_zero : linMap (f - MvPolynomial.C (MvPolynomial.eval 0 f)) = 0 := by
    -- A 2-variable polynomial vanishing on `ℕ × ℕ` is 0!
    let h := linMap (f - MvPolynomial.C (MvPolynomial.eval 0 f))
    let e1 : Fin 2 ≃ Option (Fin 1) :=
      { toFun := fun k => match k with | ⟨0, _⟩ => none | ⟨1, _⟩ => some 0
        invFun := fun o => match o with | none => 0 | some _ => 1
        left_inv := fun k => by fin_cases k <;> rfl
        right_inv := fun o => by rcases o with _ | j; rfl; fin_cases j; rfl }
    let iso : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (MvPolynomial (Fin 1) ℚ) :=
      (MvPolynomial.renameEquiv ℚ e1).toRingEquiv.trans (MvPolynomial.optionEquivLeft ℚ (Fin 1)).toRingEquiv
    let toPoly1 : MvPolynomial (Fin 1) ℚ →+* ℚ[X] :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    let fromPoly1 : ℚ[X] →+* MvPolynomial (Fin 1) ℚ :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have hfrom_to : fromPoly1.comp toPoly1 = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [toPoly1, fromPoly1]
      · intro k; fin_cases k; simp [toPoly1, fromPoly1]
    have hto_inj : Function.Injective toPoly1 := fun a b hab => by
      have := congrArg fromPoly1 hab
      simpa [RingHom.comp_apply] using
        (DFunLike.congr_fun hfrom_to a).symm.trans (this.trans (DFunLike.congr_fun hfrom_to b))
    have hiso0 : iso h = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
      change (iso h).coeff i = 0
      apply hto_inj
      rw [map_zero]
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective fun n => ?_
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
      -- Show `((iso h).map (eval (fun _ => n))) = 0` because it vanishes at every `m : ℕ`!
      have hpoly_m : (iso h).map (MvPolynomial.eval fun _ : Fin 1 => (n : ℚ)) = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ)) Nat.cast_injective fun m => ?_
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_map]
        have hev_mn : Polynomial.eval₂ (MvPolynomial.eval fun _ : Fin 1 => (n : ℚ)) (m : ℚ) (iso h) =
            MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => (m : ℚ) | ⟨1, _⟩ => (n : ℚ)) h := by
          let lhs : MvPolynomial (Fin 2) ℚ →+* ℚ :=
            (Polynomial.eval₂RingHom (MvPolynomial.eval fun _ : Fin 1 => (n : ℚ)) (m : ℚ)).comp iso.toRingHom
          have hh : lhs = MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => (m : ℚ) | ⟨1, _⟩ => (n : ℚ)) := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [lhs, iso, MvPolynomial.optionEquivLeft]
            · intro k; fin_cases k <;> simp [lhs, iso, e1, MvPolynomial.optionEquivLeft]
          exact DFunLike.congr_fun hh h
        rw [hev_mn]
        have hlin_ev : MvPolynomial.eval (fun k : Fin 2 => match k with | ⟨0, _⟩ => (m : ℚ) | ⟨1, _⟩ => (n : ℚ)) h =
            MvPolynomial.eval (fun k : Fin 2 => match k with
              | ⟨0, _⟩ => (m : ℚ) * σ₁ + (n : ℚ) * σ₁'
              | ⟨1, _⟩ => (m : ℚ) * σ₂ + (n : ℚ) * σ₂') (f - MvPolynomial.C (MvPolynomial.eval 0 f)) := by
          let lhs : MvPolynomial (Fin 2) ℚ →+* ℚ :=
            (MvPolynomial.eval fun k : Fin 2 => match k with | ⟨0, _⟩ => (m : ℚ) | ⟨1, _⟩ => (n : ℚ)).comp linMap
          have hh : lhs = MvPolynomial.eval (fun k : Fin 2 => match k with
              | ⟨0, _⟩ => (m : ℚ) * σ₁ + (n : ℚ) * σ₁'
              | ⟨1, _⟩ => (m : ℚ) * σ₂ + (n : ℚ) * σ₂') := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [lhs, linMap]
            · intro k; fin_cases k <;> simp [lhs, linMap] <;> ring
          exact DFunLike.congr_fun hh (f - MvPolynomial.C (MvPolynomial.eval 0 f))
        rw [hlin_ev, map_sub, MvPolynomial.eval_C, hlat m n, sub_self]
      have hci := congrArg (fun p : ℚ[X] => p.coeff i) hpoly_m
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hci
      have hto_ev : ∀ p : MvPolynomial (Fin 1) ℚ, (toPoly1 p).eval (n : ℚ) =
          MvPolynomial.eval (fun _ : Fin 1 => (n : ℚ)) p := by
        intro p
        have hh : (Polynomial.evalRingHom (n : ℚ)).comp toPoly1 =
            MvPolynomial.eval (fun _ : Fin 1 => (n : ℚ)) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [toPoly1]
          · intro k; fin_cases k; simp [toPoly1]
        exact DFunLike.congr_fun hh p
      rw [hto_ev, hci]
    exact iso.injective (by rwa [map_zero])
  -- Since `σ₁' * σ₂ ≠ σ₂' * σ₁`, `linMap` is invertible, so `f = C (eval 0 f)`!
  set det : ℚ := σ₁ * σ₂' - σ₁' * σ₂
  have hdet0 : det ≠ 0 := by intro h0; apply hdet; linarith
  let invMap : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun k : Fin 2 =>
      match k with
      | ⟨0, _⟩ => MvPolynomial.C (σ₂' / det) * MvPolynomial.X 0 - MvPolynomial.C (σ₁' / det) * MvPolynomial.X 1
      | ⟨1, _⟩ => MvPolynomial.C (-σ₂ / det) * MvPolynomial.X 0 + MvPolynomial.C (σ₁ / det) * MvPolynomial.X 1
  have hcomp_id : invMap.comp linMap = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [invMap, linMap]
    · intro k
      fin_cases k
      · change invMap (linMap (MvPolynomial.X 0)) = MvPolynomial.X 0
        simp only [invMap, linMap, MvPolynomial.eval₂Hom_X', map_add, map_mul,
          MvPolynomial.eval₂Hom_C]
        have h1 : MvPolynomial.C σ₁ * MvPolynomial.C (σ₂' / det) + MvPolynomial.C σ₁' * MvPolynomial.C (-σ₂ / det) =
            (1 : MvPolynomial (Fin 2) ℚ) := by
          rw [← map_mul, ← map_mul, ← map_add, ← map_one MvPolynomial.C]
          congr 1; field_simp [hdet0]; simp only [det]; ring
        have h2 : (MvPolynomial.C σ₁ * MvPolynomial.C (σ₁' / det) : MvPolynomial (Fin 2) ℚ) =
            MvPolynomial.C σ₁' * MvPolynomial.C (σ₁ / det) := by
          rw [← map_mul, ← map_mul]; congr 1; ring
        linear_combination MvPolynomial.X 0 * h1 - MvPolynomial.X 1 * h2
      · change invMap (linMap (MvPolynomial.X 1)) = MvPolynomial.X 1
        simp only [invMap, linMap, MvPolynomial.eval₂Hom_X', map_add, map_mul,
          MvPolynomial.eval₂Hom_C]
        have h1 : MvPolynomial.C σ₂ * MvPolynomial.C (σ₂' / det) + MvPolynomial.C σ₂' * MvPolynomial.C (-σ₂ / det) =
            (0 : MvPolynomial (Fin 2) ℚ) := by
          rw [← map_mul, ← map_mul, ← map_add, ← map_zero MvPolynomial.C]
          congr 1; field_simp [hdet0]; ring
        have h2 : MvPolynomial.C σ₂' * MvPolynomial.C (σ₁ / det) - MvPolynomial.C σ₂ * MvPolynomial.C (σ₁' / det) =
            (1 : MvPolynomial (Fin 2) ℚ) := by
          rw [← map_mul, ← map_mul, ← map_sub, ← map_one MvPolynomial.C]
          congr 1; field_simp [hdet0]; simp only [det]; ring
        linear_combination MvPolynomial.X 0 * h1 + MvPolynomial.X 1 * h2
  have hf_const : f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
    have h1 := congrArg invMap hlin_zero
    rw [map_zero] at h1
    have h2 : (invMap.comp linMap) (f - MvPolynomial.C (MvPolynomial.eval 0 f)) = 0 := h1
    rw [hcomp_id, RingHom.id_apply, sub_eq_zero] at h2
    exact h2
  -- Therefore `dehomog P = C (eval 0 f)`, so `P = C (eval 0 f) * X₀^a * Y₀^b * Z₀^c`!
  have hdeP_const : dehomog P = MvPolynomial.C (MvPolynomial.eval 0 f) := by
    have hGeq : G = Polynomial.C f := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_)
      rw [Polynomial.coeff_C]
      split_ifs with hl
      · subst hl; rfl
      · exact hG_deg0 l hl
    have h1 := congrArg ψ.symm hGeq
    rw [ψ.symm_apply_apply, hf_const] at h1
    have hC : ψ.symm (Polynomial.C (MvPolynomial.C (MvPolynomial.eval 0 f))) =
        MvPolynomial.C (MvPolynomial.eval 0 f) := by
      apply ψ.injective; simp [ψ, MvPolynomial.optionEquivLeft]
    rwa [hC] at h1
  have hP_mon : P = MvPolynomial.C (MvPolynomial.eval 0 f) *
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b * MvPolynomial.X 4 ^ c) := by
    have h1 := (homog_dehomog_eq hPhom).symm
    rw [hdeP_const, homog] at h1
    have hne : MvPolynomial.eval 0 f ≠ 0 := by
      intro h0; rw [h0, map_zero] at hf_const; exact hG0_ne hf_const
    rw [MvPolynomial.support_C, ite_eq_right_iff.mpr (fun h => absurd h hne), Finset.sum_singleton] at h1
    simpa [MvPolynomial.coeff_C] using h1
  have hne_c0 : MvPolynomial.eval 0 f ≠ 0 := by
    intro h0; rw [h0, map_zero] at hf_const; exact hG0_ne hf_const
  have ha0 : a = 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rfl
    · exfalso; apply hX0
      rw [hP_mon]
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      exact ⟨MvPolynomial.C (MvPolynomial.eval 0 f) * (MvPolynomial.X 0 ^ a' * MvPolynomial.X 2 ^ b * MvPolynomial.X 4 ^ c),
        by rw [pow_succ]; ring⟩
  have hb0 : b = 0 := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · rfl
    · exfalso; apply hY0
      rw [hP_mon]
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      exact ⟨MvPolynomial.C (MvPolynomial.eval 0 f) * (MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b' * MvPolynomial.X 4 ^ c),
        by rw [pow_succ]; ring⟩
  have hc0 : c = 0 := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · rfl
    · exfalso; apply hZ0
      rw [hP_mon]
      obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      exact ⟨MvPolynomial.C (MvPolynomial.eval 0 f) * (MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b * MvPolynomial.X 4 ^ c'),
        by rw [pow_succ]; ring⟩
  rw [ha0, hb0, hc0, pow_zero, pow_zero, pow_zero, mul_one, mul_one, mul_one] at hP_mon
  apply hPirr.not_isUnit
  rw [hP_mon]
  exact (Ne.isUnit hne_c0).map MvPolynomial.C

/-! ### The sharp 3D zero estimate on `𝔾ₐ² × 𝔾ₘ` (`L² K² → 6 K₁ K₂ L`) -/

/-- Rectangular lattice box `[0, ν₁) × [0, ν₂) × [0, ν₃)`. -/
def rbox (ν₁ ν₂ ν₃ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  range ν₁ ×ˢ range ν₂ ×ˢ range ν₃

/-- Rectangular difference box `[-ν₁, ν₁] × [-ν₂, ν₂] × [-ν₃, ν₃]`. -/
def rdbox (ν₁ ν₂ ν₃ : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc (-(ν₁ : ℤ)) ν₁ ×ˢ Icc (-(ν₂ : ℤ)) ν₂ ×ˢ Icc (-(ν₃ : ℤ)) ν₃

theorem mem_rbox {ν₁ ν₂ ν₃ : ℕ} {z : ℕ × ℕ × ℕ} :
    z ∈ rbox ν₁ ν₂ ν₃ ↔ z.1 < ν₁ ∧ z.2.1 < ν₂ ∧ z.2.2 < ν₃ := by
  simp [rbox]

theorem card_rbox (ν₁ ν₂ ν₃ : ℕ) : (rbox ν₁ ν₂ ν₃).card = ν₁ * ν₂ * ν₃ := by
  simp [rbox]; ring

/-- Non-degeneracy of the multiplicative coordinates on a difference box:
no nonzero `δ ∈ rdbox μ₁ μ₂ μ₃` satisfies `α₁^{δ₁} α₂^{δ₂} α₃^{δ₃} = 1`. -/
def NoMultRelation (α₁ α₂ α₃ : ℚ) (μ₁ μ₂ μ₃ : ℕ) : Prop :=
  ∀ δ : ℤ × ℤ × ℤ, δ ∈ rdbox μ₁ μ₂ μ₃ → δ ≠ 0 →
    α₁ ^ δ.1 * α₂ ^ δ.2.1 * α₃ ^ δ.2.2 ≠ 1

/-- Group coordinate map `(r, s, t) ↦ (r m + t k, s m - t, α₁^r α₂^s α₃^t) ∈ ℚ³`. -/
def grpPt (α₁ α₂ α₃ : ℚ) (k m : ℕ) (z : ℕ × ℕ × ℕ) : ℚ × ℚ × ℚ :=
  ((z.1 : ℚ) * m + (z.2.2 : ℚ) * k, (z.2.1 : ℚ) * m - (z.2.2 : ℚ),
    α₁ ^ z.1 * α₂ ^ z.2.1 * α₃ ^ z.2.2)

/-- Group difference map `δ = (δ₁, δ₂, δ₃) ↦ (δ₁ m + δ₃ k, δ₂ m - δ₃, α₁^{δ₁} α₂^{δ₂} α₃^{δ₃})`. -/
def grpDiff (α₁ α₂ α₃ : ℚ) (k m : ℕ) (δ : ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ :=
  ((δ.1 : ℚ) * m + (δ.2.2 : ℚ) * k, (δ.2.1 : ℚ) * m - (δ.2.2 : ℚ),
    α₁ ^ δ.1 * α₂ ^ δ.2.1 * α₃ ^ δ.2.2)

theorem grpPt_injOn {α₁ α₂ α₃ : ℚ} {k m ν₁ ν₂ ν₃ : ℕ} (hν₃ : ν₃ ≤ m) :
    Set.InjOn (grpPt α₁ α₂ α₃ k m) (rbox ν₁ ν₂ ν₃ : Set (ℕ × ℕ × ℕ)) := by
  intro z hz z' hz' heq
  rw [mem_coe, mem_rbox] at hz hz'
  have hm0 : 0 < m := by omega
  have h1 : (z.1 : ℚ) * m + (z.2.2 : ℚ) * k = (z'.1 : ℚ) * m + (z'.2.2 : ℚ) * k :=
    congrArg Prod.fst heq
  have h2 : (z.2.1 : ℚ) * m - (z.2.2 : ℚ) = (z'.2.1 : ℚ) * m - (z'.2.2 : ℚ) :=
    congrArg (fun p : ℚ × ℚ × ℚ => p.2.1) heq
  have h2Z : (z.2.1 : ℤ) * m - z.2.2 = (z'.2.1 : ℤ) * m - z'.2.2 := by exact_mod_cast h2
  have hs : z.2.1 = z'.2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℤ) ≤ (z'.2.1 : ℤ) * m - (z.2.1 : ℤ) * m := by nlinarith
      omega
    · have : (m : ℤ) ≤ (z.2.1 : ℤ) * m - (z'.2.1 : ℤ) * m := by nlinarith
      omega
  have ht : z.2.2 = z'.2.2 := by rw [hs] at h2Z; omega
  have h1Z : (z.1 : ℤ) * m + z.2.2 * k = (z'.1 : ℤ) * m + z'.2.2 * k := by exact_mod_cast h1
  rw [ht] at h1Z
  have hr : z.1 = z'.1 := by
    have : ((z.1 : ℤ) - z'.1) * m = 0 := by linarith
    have hmZ : (m : ℤ) ≠ 0 := by positivity
    have := (mul_eq_zero.mp this).resolve_right hmZ
    omega
  exact Prod.ext hr (Prod.ext hs ht)

theorem grpDiff_add_ne_zero {α₁ α₂ α₃ : ℚ} {k m μ₁ μ₂ μ₃ : ℕ} (hμ₃ : μ₃ < m)
    {δ : ℤ × ℤ × ℤ} (hδ : δ ∈ rdbox μ₁ μ₂ μ₃) (hδ0 : δ ≠ 0) :
    (grpDiff α₁ α₂ α₃ k m δ).1 ≠ 0 ∨ (grpDiff α₁ α₂ α₃ k m δ).2.1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [grpDiff] at h1 h2
  simp only [rdbox, mem_product, mem_Icc] at hδ
  have h1Z : δ.1 * m + δ.2.2 * k = 0 := by exact_mod_cast h1
  have h2Z : δ.2.1 * m - δ.2.2 = 0 := by exact_mod_cast h2
  have hd2 : δ.2.1 = 0 := by
    by_contra hne
    have hge : (m : ℤ) ≤ |δ.2.1 * m| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hne)
    have : |δ.2.2| ≤ μ₃ := abs_le.mpr hδ.2.2
    have : δ.2.1 * m = δ.2.2 := by linarith
    rw [this] at hge
    omega
  have hd3 : δ.2.2 = 0 := by rw [hd2] at h2Z; linarith
  have hd1 : δ.1 = 0 := by
    rw [hd3] at h1Z
    have hmZ : (m : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp (by linarith)).resolve_right hmZ
  exact hδ0 (Prod.ext hd1 (Prod.ext hd2 hd3))

/-- Collinearity of `(u, v) = (r m + t k, s m - t)` is identical to collinearity of `pt k m ν`. -/
theorem line_card_uv_le_of_level {k m la₁ la₂ la₃ ν A B : ℕ}
    (h1 : la₁ ≤ ν) (h2 : la₂ ≤ ν) (h3 : la₃ ≤ ν) (hνm : ν < m)
    (hND : NoSmallRelation k m A) (hB : 4 * ν ^ 2 < B * (A + 1))
    {z₀ : ℕ × ℕ × ℕ} (hz₀ : z₀ ∈ rbox la₁ la₂ la₃)
    {δ : ℤ × ℤ × ℤ} (hδ : δ ∈ rdbox la₁ la₂ la₃) (hδ0 : δ ≠ 0) :
    ((rbox la₁ la₂ la₃).filter fun z =>
      (((z.1 : ℚ) - z₀.1) * m + ((z.2.2 : ℚ) - z₀.2.2) * k) * ((δ.2.1 : ℚ) * m - δ.2.2) =
      (((z.2.1 : ℚ) - z₀.2.1) * m - ((z.2.2 : ℚ) - z₀.2.2)) * ((δ.1 : ℚ) * m + δ.2.2 * k)).card ≤
      B * ν := by
  have hsub_box : rbox la₁ la₂ la₃ ⊆ box ν := by
    intro z hz; rw [mem_rbox] at hz; rw [mem_box]; omega
  have hδ_dbox : δ ∈ dbox ν := by
    simp only [rdbox, mem_product, mem_Icc] at hδ
    simp only [dbox, mem_product, mem_Icc]; omega
  have hline := line_card_le_of_level hνm hND hB (hsub_box hz₀) hδ_dbox hδ0
  have hpt_inj : Set.InjOn (pt k m ν) (box ν : Set (ℕ × ℕ × ℕ)) := fun a ha b hb h =>
    pt_fst_injOn hνm.le ha hb (congrArg Prod.fst h)
  let F := (rbox la₁ la₂ la₃).filter fun z =>
    (((z.1 : ℚ) - z₀.1) * m + ((z.2.2 : ℚ) - z₀.2.2) * k) * ((δ.2.1 : ℚ) * m - δ.2.2) =
    (((z.2.1 : ℚ) - z₀.2.1) * m - ((z.2.2 : ℚ) - z₀.2.2)) * ((δ.1 : ℚ) * m + δ.2.2 * k)
  have himg : F.image (pt k m ν) ⊆ ((box ν).image (pt k m ν)).filter fun q =>
      (q.1 - (pt k m ν z₀).1) * (ptZ k m ν δ).2 = (q.2 - (pt k m ν z₀).2) * (ptZ k m ν δ).1 := by
    intro q hq
    obtain ⟨z, hzF, rfl⟩ := mem_image.mp hq
    obtain ⟨hzr, hcol⟩ := mem_filter.mp hzF
    refine mem_filter.mpr ⟨mem_image_of_mem _ (hsub_box hzr), ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    apply mul_left_cancel₀ hm0
    simp only [pt, ptZ]
    push_cast
    linear_combination hcol
  calc F.card = (F.image (pt k m ν)).card :=
        (card_image_of_injOn (hpt_inj.mono (by
          intro z hz; exact mem_coe.mpr (hsub_box (mem_filter.mp (mem_coe.mp hz)).1)))).symm
    _ ≤ _ := card_le_card himg
    _ ≤ B * ν := hline

/-- **Sharp 3D Zero Estimate on `𝔾ₐ² × 𝔾ₘ` (Tri-Homogeneous Bézout + 3-Sumset Ideal Chain):**
A polynomial `∑_{a < K₁, b < K₂, l < L} g(a, b, l) u^a v^b Y^l` vanishing on
`[0, R₁] × [0, R₂] × [0, R₃] ⊇ S₁ + S₂ + S₃` (with `S₁ = rbox la₁ la₂ la₃`,
`S₂ = rbox μ₁ μ₂ μ₃`, `S₃ = rbox ν₁ ν₂ ν₃`) is identically zero as soon as:
* `(Z1)`: `((K₁ - 1) + (K₂ - 1) + (L - 1)) * (B * λ_max) < la₁ * la₂ * la₃` (no 2D stabilizer),
* `(Z2)`: `6 * (K₁ - 1) * (K₂ - 1) * (L - 1) < min (K₁ - 1) (min (K₂ - 1) (L - 1)) * (μ₁ * μ₂ * μ₃)` (no 1D curve stabilizer),
* `(Z3)`: `6 * (K₁ - 1) * (K₂ - 1) * (L - 1) < ν₁ * ν₂ * ν₃` (0D Bézout bound),
under `NoSmallRelation k m A` (`4 λ_max² < B (A + 1)`) and `NoMultRelation` on `rdbox μ₁ μ₂ μ₃`. -/
theorem zero_estimate_3d_sharp {α₁ α₂ α₃ : ℚ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    {k m K₁ K₂ L R₁ R₂ R₃ ν₁ ν₂ ν₃ μ₁ μ₂ μ₃ la₁ la₂ la₃ lamMax A B : ℕ}
    (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂) (hL : 2 ≤ L)
    (_hν₁ : 1 ≤ ν₁) (_hν₂ : 1 ≤ ν₂) (_hν₃ : 1 ≤ ν₃)
    (hμ₁ : 1 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) (hμ₃ : 1 ≤ μ₃)
    (hla₁ : 1 ≤ la₁) (hla₂ : 1 ≤ la₂) (hla₃ : 1 ≤ la₃)
    (hlamMax1 : la₁ ≤ lamMax) (hlamMax2 : la₂ ≤ lamMax) (hlamMax3 : la₃ ≤ lamMax)
    (hlamMax_lt : lamMax < m) (hμ₃_lt : μ₃ < m) (hν₃_le : ν₃ ≤ m)
    (hla_le_μ : la₁ ≤ μ₁ ∧ la₂ ≤ μ₂ ∧ la₃ ≤ μ₃)
    (hR₁ : ν₁ + μ₁ + la₁ ≤ R₁ + 3) (hR₂ : ν₂ + μ₂ + la₂ ≤ R₂ + 3) (hR₃ : ν₃ + μ₃ + la₃ ≤ R₃ + 3)
    (hMult : NoMultRelation α₁ α₂ α₃ μ₁ μ₂ μ₃)
    (hND : NoSmallRelation k m A) (hB : 4 * lamMax ^ 2 < B * (A + 1))
    (hZ1 : ((K₁ - 1) + (K₂ - 1) + (L - 1)) * (B * lamMax) < la₁ * la₂ * la₃)
    (hZ2 : 6 * (K₁ - 1) * (K₂ - 1) * (L - 1) <
      min (K₁ - 1) (min (K₂ - 1) (L - 1)) * (μ₁ * μ₂ * μ₃))
    (hZ3 : 6 * (K₁ - 1) * (K₂ - 1) * (L - 1) < ν₁ * ν₂ * ν₃)
    (g : Fin K₁ × Fin K₂ × Fin L → ℚ)
    (hg : ∀ r s t : ℕ, r ≤ R₁ → s ≤ R₂ → t ≤ R₃ →
      ∑ i, g i * (((r : ℚ) * m + t * k) ^ (i.1 : ℕ) * ((s : ℚ) * m - t) ^ (i.2.1 : ℕ) *
        (α₁ ^ r * α₂ ^ s * α₃ ^ t) ^ (i.2.2 : ℕ)) = 0) : g = 0 := by
  classical
  by_contra hg0
  set D₁ := K₁ - 1
  set D₂ := K₂ - 1
  set D₃ := L - 1
  -- Build the tri-homogeneous polynomial `P₀ ∈ triSub (D₁, D₂, D₃)` directly from `g`
  let P₀ : TriS := ∑ i : Fin K₁ × Fin K₂ × Fin L,
    MvPolynomial.C (g i) *
      (MvPolynomial.X 0 ^ (D₁ - (i.1 : ℕ)) * MvPolynomial.X 1 ^ (i.1 : ℕ) *
       MvPolynomial.X 2 ^ (D₂ - (i.2.1 : ℕ)) * MvPolynomial.X 3 ^ (i.2.1 : ℕ) *
       MvPolynomial.X 4 ^ (D₃ - (i.2.2 : ℕ)) * MvPolynomial.X 5 ^ (i.2.2 : ℕ))
  have hP₀_hom : IsTriHomog (D₁, D₂, D₃) P₀ := by
    refine Submodule.sum_mem (triSub (D₁, D₂, D₃)) fun i _ => ?_
    have hi1 : (i.1 : ℕ) ≤ D₁ := by have := i.1.isLt; omega
    have hi2 : (i.2.1 : ℕ) ≤ D₂ := by have := i.2.1.isLt; omega
    have hi3 : (i.2.2 : ℕ) ≤ D₃ := by have := i.2.2.isLt; omega
    rw [MvPolynomial.C_mul']
    refine (triSub (D₁, D₂, D₃)).smul_mem _ ?_
    have hpow : ∀ (n : ℕ) (k : Fin 6) (dk : ℕ × ℕ × ℕ), IsTriHomog dk (MvPolynomial.X k : TriS) →
        IsTriHomog (n * dk.1, n * dk.2.1, n * dk.2.2) ((MvPolynomial.X k : TriS) ^ n) := by
      intro n k dk hdk
      induction n with
      | zero =>
        simp only [zero_mul, pow_zero]
        intro a ha; rw [MvPolynomial.support_one, mem_singleton] at ha; subst ha; exact trideg_zero
      | succ n ih =>
        rw [pow_succ]; convert isTriHomog_mul ih hdk using 1; ext <;> dsimp <;> ring
    have hm := isTriHomog_mul
      (isTriHomog_mul
        (isTriHomog_mul
          (isTriHomog_mul
            (isTriHomog_mul (hpow (D₁ - (i.1 : ℕ)) 0 (1, 0, 0) (isTriHomog_X 0))
              (hpow (i.1 : ℕ) 1 (1, 0, 0) (isTriHomog_X 1)))
            (hpow (D₂ - (i.2.1 : ℕ)) 2 (0, 1, 0) (isTriHomog_X 2)))
          (hpow (i.2.1 : ℕ) 3 (0, 1, 0) (isTriHomog_X 3)))
        (hpow (D₃ - (i.2.2 : ℕ)) 4 (0, 0, 1) (isTriHomog_X 4)))
      (hpow (i.2.2 : ℕ) 5 (0, 0, 1) (isTriHomog_X 5))
    change IsTriHomog (D₁, D₂, D₃) _
    convert hm using 1
    ext <;> dsimp <;> omega
  have hP₀_ev : ∀ u v Y : ℚ, evalTri (u, v, Y) P₀ =
      ∑ i : Fin K₁ × Fin K₂ × Fin L, g i * (u ^ (i.1 : ℕ) * v ^ (i.2.1 : ℕ) * Y ^ (i.2.2 : ℕ)) := by
    intro u v Y
    simp only [P₀, map_sum, map_mul, map_pow, evalTri, MvPolynomial.eval_C, MvPolynomial.eval_X,
      one_pow, one_mul, mul_one]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    apply hg0
    ext ⟨a₀, b₀, l₀⟩
    have hD1 : D₁ + 1 = K₁ := by omega
    have hD2 : D₂ + 1 = K₂ := by omega
    have hD3 : D₃ + 1 = L := by omega
    -- Evaluate coeff of `triExp (D₁, D₂, D₃) (a₀, b₀, l₀)` directly!
    have hcoeff_eq : P₀.coeff (triExp (D₁, D₂, D₃) (⟨a₀.1, by dsimp; have := a₀.isLt; omega⟩,
        ⟨b₀.1, by dsimp; have := b₀.isLt; omega⟩, ⟨l₀.1, by dsimp; have := l₀.isLt; omega⟩)) = g (a₀, b₀, l₀) := by
      let idx0 : Fin ((D₁, D₂, D₃).1 + 1) × Fin ((D₁, D₂, D₃).2.1 + 1) × Fin ((D₁, D₂, D₃).2.2 + 1) :=
        (⟨a₀.1, by dsimp; have := a₀.isLt; omega⟩, ⟨b₀.1, by dsimp; have := b₀.isLt; omega⟩,
         ⟨l₀.1, by dsimp; have := l₀.isLt; omega⟩)
      have hterm : ∀ i : Fin K₁ × Fin K₂ × Fin L,
          MvPolynomial.C (g i) *
            (MvPolynomial.X 0 ^ (D₁ - (i.1 : ℕ)) * MvPolynomial.X 1 ^ (i.1 : ℕ) *
             MvPolynomial.X 2 ^ (D₂ - (i.2.1 : ℕ)) * MvPolynomial.X 3 ^ (i.2.1 : ℕ) *
             MvPolynomial.X 4 ^ (D₃ - (i.2.2 : ℕ)) * MvPolynomial.X 5 ^ (i.2.2 : ℕ)) =
          MvPolynomial.monomial (triExp (D₁, D₂, D₃) (⟨i.1.1, by dsimp; have := i.1.isLt; omega⟩,
            ⟨i.2.1.1, by dsimp; have := i.2.1.isLt; omega⟩, ⟨i.2.2.1, by dsimp; have := i.2.2.isLt; omega⟩)) (g i) := by
        intro i
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]
        simp only [triExp_apply]
      have hP₀_sum : P₀ = ∑ i : Fin K₁ × Fin K₂ × Fin L,
          MvPolynomial.monomial (triExp (D₁, D₂, D₃) (⟨i.1.1, by dsimp; have := i.1.isLt; omega⟩,
            ⟨i.2.1.1, by dsimp; have := i.2.1.isLt; omega⟩, ⟨i.2.2.1, by dsimp; have := i.2.2.isLt; omega⟩)) (g i) :=
        Finset.sum_congr rfl fun i _ => hterm i
      rw [hP₀_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (a₀, b₀, l₀)]
      · rw [MvPolynomial.coeff_monomial]; simp
      · intro i _ hne
        rw [MvPolynomial.coeff_monomial]
        have hne_exp : triExp (D₁, D₂, D₃) (⟨i.1.1, by dsimp; have := i.1.isLt; omega⟩,
            ⟨i.2.1.1, by dsimp; have := i.2.1.isLt; omega⟩, ⟨i.2.2.1, by dsimp; have := i.2.2.isLt; omega⟩) ≠
            triExp (D₁, D₂, D₃) idx0 := by
          intro heq
          have hinj := triExp_injective (D₁, D₂, D₃) heq
          apply hne
          have h1 := congrArg (fun x => x.1.1) hinj
          have h2 := congrArg (fun x => x.2.1.1) hinj
          have h3 := congrArg (fun x => x.2.2.1) hinj
          exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
        simp only [idx0] at hne_exp
        simp only [hne_exp, ↓reduceIte]
      · intro hnot; exact absurd (mem_univ _) hnot
    rw [← hcoeff_eq, h0]; simp
  -- Vanishing of `P₀` on `[0, R₁] × [0, R₂] × [0, R₃]`
  have hP₀_van : ∀ r s t : ℕ, r ≤ R₁ → s ≤ R₂ → t ≤ R₃ →
      evalTri (grpPt α₁ α₂ α₃ k m (r, s, t)) P₀ = 0 := by
    intro r s t hr hs ht
    rw [grpPt, hP₀_ev]
    exact hg r s t hr hs ht
  -- Helper: group shift of `P₀` by `z : ℕ × ℕ × ℕ`
  let shiftZ (z : ℕ × ℕ × ℕ) (F : TriS) : TriS :=
    triShiftHom ((z.1 : ℚ) * m + (z.2.2 : ℚ) * k) ((z.2.1 : ℚ) * m - (z.2.2 : ℚ))
      (α₁ ^ z.1 * α₂ ^ z.2.1 * α₃ ^ z.2.2) F
  have hshiftZ_eval : ∀ z w : ℕ × ℕ × ℕ, ∀ F : TriS,
      evalTri (grpPt α₁ α₂ α₃ k m w) (shiftZ z F) =
        evalTri (grpPt α₁ α₂ α₃ k m (w.1 + z.1, w.2.1 + z.2.1, w.2.2 + z.2.2)) F := by
    intro z w F
    simp only [shiftZ, grpPt, evalTri_triShiftHom]
    have hpt : (((w.1 : ℚ) * m + (w.2.2 : ℚ) * k) + ((z.1 : ℚ) * m + (z.2.2 : ℚ) * k),
        ((w.2.1 : ℚ) * m - (w.2.2 : ℚ)) + ((z.2.1 : ℚ) * m - (z.2.2 : ℚ)),
        (α₁ ^ z.1 * α₂ ^ z.2.1 * α₃ ^ z.2.2) * (α₁ ^ w.1 * α₂ ^ w.2.1 * α₃ ^ w.2.2)) =
        (((w.1 + z.1 : ℕ) : ℚ) * m + ((w.2.2 + z.2.2 : ℕ) : ℚ) * k,
        ((w.2.1 + z.2.1 : ℕ) : ℚ) * m - ((w.2.2 + z.2.2 : ℕ) : ℚ),
        α₁ ^ (w.1 + z.1) * α₂ ^ (w.2.1 + z.2.1) * α₃ ^ (w.2.2 + z.2.2)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · push_cast; ring
      · push_cast; ring
      · rw [pow_add, pow_add, pow_add]; ring
    rw [hpt]
  -- Define the ideals `I₁ = (shiftZ γ P₀ : γ ∈ S₁)` and `I₂ = (shiftZ (γ + τ) P₀ : γ ∈ S₁, τ ∈ S₂)`
  let S₁ := rbox la₁ la₂ la₃
  let S₂ := rbox μ₁ μ₂ μ₃
  let S₃ := rbox ν₁ ν₂ ν₃
  let I₁ : Ideal TriS := Ideal.span ((fun γ => shiftZ γ P₀) '' (S₁ : Set (ℕ × ℕ × ℕ)))
  let I₂ : Ideal TriS := Ideal.span {F : TriS | ∃ γ ∈ S₁, ∃ τ ∈ S₂,
    F = shiftZ (γ.1 + τ.1, γ.2.1 + τ.2.1, γ.2.2 + τ.2.2) P₀}
  have hP₀_mem_I₁ : P₀ ∈ I₁ := by
    have h0 : (0, 0, 0) ∈ S₁ := by rw [mem_rbox]; dsimp; omega
    have hs0 : shiftZ (0, 0, 0) P₀ = P₀ := by
      simp [shiftZ, triShiftHom_zero]
    rw [← hs0]
    exact Ideal.subset_span ⟨(0, 0, 0), h0, rfl⟩
  have hI₁_van : ∀ F ∈ I₁, ∀ τ ∈ S₂, ∀ w ∈ S₃,
      F ∈ ptIdeal (grpPt α₁ α₂ α₃ k m (w.1 + τ.1, w.2.1 + τ.2.1, w.2.2 + τ.2.2)) := by
    intro F hF τ hτ w hw
    have hle : I₁ ≤ ptIdeal (grpPt α₁ α₂ α₃ k m (w.1 + τ.1, w.2.1 + τ.2.1, w.2.2 + τ.2.2)) := by
      rw [Ideal.span_le]
      rintro _ ⟨γ, hγ, rfl⟩
      change shiftZ γ P₀ ∈ ptIdeal _
      rw [mem_ptIdeal_iff_evalTri _ (triShiftHom_isTriHomog _ _ _ hP₀_hom), hshiftZ_eval]
      rw [mem_coe, mem_rbox] at hγ
      rw [mem_rbox] at hτ hw
      exact hP₀_van (w.1 + τ.1 + γ.1) (w.2.1 + τ.2.1 + γ.2.1) (w.2.2 + τ.2.2 + γ.2.2)
        (by omega) (by omega) (by omega)
    exact hle hF
  have hI₂_van : ∀ F ∈ I₂, ∀ w ∈ S₃, F ∈ ptIdeal (grpPt α₁ α₂ α₃ k m w) := by
    intro F hF w hw
    have hle : I₂ ≤ ptIdeal (grpPt α₁ α₂ α₃ k m w) := by
      rw [Ideal.span_le]
      rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
      change shiftZ _ P₀ ∈ ptIdeal _
      rw [mem_ptIdeal_iff_evalTri _ (triShiftHom_isTriHomog _ _ _ hP₀_hom), hshiftZ_eval]
      rw [mem_rbox] at hγ hτ hw
      exact hP₀_van (w.1 + (γ.1 + τ.1)) (w.2.1 + (γ.2.1 + τ.2.1)) (w.2.2 + (γ.2.2 + τ.2.2))
        (by omega) (by omega) (by omega)
    exact hle hF
  -- Factor `P₀` into irreducibles in the UFD `TriS`, keeping only the relevant ones (`X₀, Y₀, Z₀, Z₁ ∤ f`)
  let facs : Multiset TriS := UniqueFactorizationMonoid.factors P₀
  have hfacs_irr : ∀ f ∈ facs, Irreducible f := fun f hf =>
    UniqueFactorizationMonoid.irreducible_of_factor f hf
  have hfacs_prod : Associated facs.prod P₀ := UniqueFactorizationMonoid.factors_prod hP₀_ne
  -- Every factor `f ∈ facs` is tri-homogeneous with a unique tridegree `df f`!
  have hfacs_hom : ∀ f ∈ facs, ∃ df : ℕ × ℕ × ℕ, IsTriHomog df f := fun f hf =>
    isTriHomog_of_dvd hP₀_ne hP₀_hom ((Multiset.dvd_prod hf).trans hfacs_prod.dvd)
  let df (f : TriS) : ℕ × ℕ × ℕ :=
    if h : f ∈ facs then Classical.choose (hfacs_hom f h) else (0, 0, 0)
  have hdf_hom : ∀ f ∈ facs, IsTriHomog (df f) f := fun f hf => by
    simp only [df, hf, ↓reduceDIte]; exact Classical.choose_spec (hfacs_hom f hf)
  -- Sum of tridegrees of `facs` equals `(D₁, D₂, D₃)`!
  have hsum_deg : (facs.map fun f => (df f).1).sum = D₁ ∧
      (facs.map fun f => (df f).2.1).sum = D₂ ∧
      (facs.map fun f => (df f).2.2).sum = D₃ := by
    have hprod_hom : ∀ m : Multiset TriS, (∀ f ∈ m, f ∈ facs) →
        IsTriHomog ((m.map fun f => (df f).1).sum, (m.map fun f => (df f).2.1).sum,
          (m.map fun f => (df f).2.2).sum) m.prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        intro _
        simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero]
        intro e he; rw [MvPolynomial.support_one, mem_singleton] at he; subst he; exact trideg_zero
      | cons a m ih =>
        intro hm
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
        exact isTriHomog_mul (hdf_hom a (hm a (Multiset.mem_cons_self a m)))
          (ih fun f hf => hm f (Multiset.mem_cons_of_mem hf))
    have hph := hprod_hom facs (fun _ h => h)
    obtain ⟨u, hu⟩ := hfacs_prod
    have hu_const : ∃ q : ℚ, q ≠ 0 ∧ (u : TriS) = MvPolynomial.C q := by
      have hmul : (u : TriS) * (u⁻¹ : TriSˣ) = 1 := by exact_mod_cast u.mul_inv
      have hvar : ∀ k : Fin 6, MvPolynomial.degreeOf k (u : TriS) = 0 := by
        intro k; have hdm := MvPolynomial.degreeOf_mul_eq (n := k) u.ne_zero u⁻¹.ne_zero
        rw [hmul, MvPolynomial.degreeOf_one] at hdm; omega
      have htd0 : (u : TriS).totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
        have hzero : ∀ k : Fin 6, e k = 0 := fun k => by
          have hk := Finset.le_sup (f := fun e : Fin 6 →₀ ℕ => e k) he
          rw [← MvPolynomial.degreeOf_eq_sup] at hk; have := hvar k; omega
        simp [Finsupp.sum_fintype, hzero]
      have heqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      refine ⟨(u : TriS).coeff 0, ?_, heqC⟩
      intro h0; rw [h0, map_zero] at heqC; exact u.ne_zero heqC
    obtain ⟨q, hq0, hq⟩ := hu_const
    have hP₀_hom2 : IsTriHomog ((facs.map fun f => (df f).1).sum,
        (facs.map fun f => (df f).2.1).sum, (facs.map fun f => (df f).2.2).sum) P₀ := by
      rw [← hu, hq, mul_comm, MvPolynomial.C_mul']
      exact (triSub _).smul_mem q hph
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP₀_ne
    have heq := (hP₀_hom2 e he).symm.trans (hP₀_hom e he)
    exact ⟨congrArg Prod.fst heq, congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq,
      congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq⟩
  -- Deduplicated Finset of relevant irreducible factors (`X₀, Y₀, Z₀, Z₁ ∤ f`)
  let relFacs : Finset TriS := facs.toFinset.filter fun f =>
    ¬ MvPolynomial.X (0 : Fin 6) ∣ f ∧ ¬ MvPolynomial.X (2 : Fin 6) ∣ f ∧
    ¬ MvPolynomial.X (4 : Fin 6) ∣ f ∧ ¬ MvPolynomial.X (5 : Fin 6) ∣ f
  have hrel_deg_sum :
      (∑ f ∈ relFacs, (df f).1) ≤ D₁ ∧ (∑ f ∈ relFacs, (df f).2.1) ≤ D₂ ∧
      (∑ f ∈ relFacs, (df f).2.2) ≤ D₃ := by
    have hsub : relFacs.val ≤ facs :=
      (Multiset.le_iff_subset relFacs.nodup).mpr fun a ha =>
        Multiset.mem_toFinset.mp (mem_filter.mp ha).1
    have hsum_le : ∀ φ : TriS → ℕ, (relFacs.val.map φ).sum ≤ (facs.map φ).sum := by
      intro φ
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := φ) hsub)
      rw [ht, Multiset.sum_add]
      exact Nat.le_add_right _ _
    exact ⟨(hsum_le fun f => (df f).1).trans hsum_deg.1.le,
      (hsum_le fun f => (df f).2.1).trans hsum_deg.2.1.le,
      (hsum_le fun f => (df f).2.2).trans hsum_deg.2.2.le⟩
  have hrel_card : relFacs.card ≤ D₁ + D₂ + D₃ := by
    have hpos : ∀ f ∈ relFacs, 1 ≤ (df f).1 + (df f).2.1 + (df f).2.2 := by
      intro f hf
      have hfm : f ∈ facs := Multiset.mem_toFinset.mp (mem_filter.mp hf).1
      have hirr := hfacs_irr f hfm
      by_contra h0
      have hd0 : df f = (0, 0, 0) := by
        have h1 : (df f).1 = 0 := by omega
        have h2 : (df f).2.1 = 0 := by omega
        have h3 : (df f).2.2 = 0 := by omega
        exact Prod.ext h1 (Prod.ext h2 h3)
      have hfh := hdf_hom f hfm
      rw [hd0] at hfh
      have htd0 : f.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
        have hde := hfh e he
        have h1 : e 0 + e 1 = 0 := congrArg Prod.fst hde
        have h2 : e 2 + e 3 = 0 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hde
        have h3 : e 4 + e 5 = 0 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hde
        have hz : ∀ k : Fin 6, e k = 0 := fun k => by fin_cases k <;> dsimp <;> omega
        simp [Finsupp.sum_fintype, hz]
      have hfC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : f.coeff 0 ≠ 0 := by intro hc; rw [hc, map_zero] at hfC; exact hirr.ne_zero hfC
      exact hirr.not_isUnit (hfC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
    calc relFacs.card = ∑ _f ∈ relFacs, 1 := by simp
      _ ≤ ∑ f ∈ relFacs, ((df f).1 + (df f).2.1 + (df f).2.2) := Finset.sum_le_sum hpos
      _ = (∑ f ∈ relFacs, (df f).1) + (∑ f ∈ relFacs, (df f).2.1) + (∑ f ∈ relFacs, (df f).2.2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ D₁ + D₂ + D₃ := by omega
  -- Every prime `𝔭` with `P₀ ∈ 𝔭` and `X₀, Y₀, Z₀, Z₁ ∉ 𝔭` contains some `f ∈ relFacs`!
  have hexists_relFac : ∀ 𝔭 : Ideal TriS, 𝔭.IsPrime → P₀ ∈ 𝔭 →
      MvPolynomial.X (0 : Fin 6) ∉ 𝔭 → MvPolynomial.X (2 : Fin 6) ∉ 𝔭 →
      MvPolynomial.X (4 : Fin 6) ∉ 𝔭 → MvPolynomial.X (5 : Fin 6) ∉ 𝔭 →
      ∃ f ∈ relFacs, f ∈ 𝔭 := by
    intro 𝔭 hpr hP h0 h2 h4 h5
    have hprod_mem : facs.prod ∈ 𝔭 := by
      obtain ⟨u, hu⟩ := hfacs_prod.symm
      rw [← hu]
      exact Ideal.mul_mem_right _ _ hP
    have hmem_fac : ∃ f ∈ facs, f ∈ 𝔭 := by
      have hgen : ∀ m : Multiset TriS, m.prod ∈ 𝔭 → ∃ f ∈ m, f ∈ 𝔭 := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro h; exact absurd h hpr.one_notMem
        | cons a m ih =>
          intro h
          rw [Multiset.prod_cons] at h
          rcases hpr.mem_or_mem h with ha | hm
          · exact ⟨a, Multiset.mem_cons_self a m, ha⟩
          · obtain ⟨f, hf, hfm⟩ := ih hm
            exact ⟨f, Multiset.mem_cons_of_mem hf, hfm⟩
      exact hgen facs hprod_mem
    obtain ⟨f, hff, hf𝔭⟩ := hmem_fac
    refine ⟨f, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hff, ?_, ?_, ?_, ?_⟩, hf𝔭⟩
    · intro ⟨q, hq⟩
      have hu : IsUnit q := ((hfacs_irr f hff).isUnit_or_isUnit hq).resolve_left MvPolynomial.prime_X.not_isUnit
      obtain ⟨qi, hqi⟩ := hu.exists_right_inv
      exact h0 ((show MvPolynomial.X (0 : Fin 6) = f * qi by rw [hq, mul_assoc, hqi, mul_one]) ▸
        Ideal.mul_mem_right _ _ hf𝔭)
    · intro ⟨q, hq⟩
      have hu : IsUnit q := ((hfacs_irr f hff).isUnit_or_isUnit hq).resolve_left MvPolynomial.prime_X.not_isUnit
      obtain ⟨qi, hqi⟩ := hu.exists_right_inv
      exact h2 ((show MvPolynomial.X (2 : Fin 6) = f * qi by rw [hq, mul_assoc, hqi, mul_one]) ▸
        Ideal.mul_mem_right _ _ hf𝔭)
    · intro ⟨q, hq⟩
      have hu : IsUnit q := ((hfacs_irr f hff).isUnit_or_isUnit hq).resolve_left MvPolynomial.prime_X.not_isUnit
      obtain ⟨qi, hqi⟩ := hu.exists_right_inv
      exact h4 ((show MvPolynomial.X (4 : Fin 6) = f * qi by rw [hq, mul_assoc, hqi, mul_one]) ▸
        Ideal.mul_mem_right _ _ hf𝔭)
    · intro ⟨q, hq⟩
      have hu : IsUnit q := ((hfacs_irr f hff).isUnit_or_isUnit hq).resolve_left MvPolynomial.prime_X.not_isUnit
      obtain ⟨qi, hqi⟩ := hu.exists_right_inv
      exact h5 ((show MvPolynomial.X (5 : Fin 6) = f * qi by rw [hq, mul_assoc, hqi, mul_one]) ▸
        Ideal.mul_mem_right _ _ hf𝔭)
  -- STEP A (Case 0): For EVERY `f ∈ relFacs`, `I₁ ⊄ Ideal.span {f}`!
  have hQ_exists : ∀ f ∈ relFacs, ∃ γ ∈ S₁, shiftZ γ P₀ ∉ Ideal.span {f} := by
    intro f hf
    by_contra hall
    push Not at hall
    have hfm : f ∈ facs := Multiset.mem_toFinset.mp (mem_filter.mp hf).1
    have hfirr : Irreducible f := hfacs_irr f hfm
    have hfrel := (mem_filter.mp hf).2
    -- For every `γ ∈ S₁`, `f ∣ shiftZ γ P₀`, so `shiftZ(-γ) f ∣ P₀`, hence `shiftZ(-γ) f` is associated to some `f' ∈ relFacs`!
    have hmap_ex : ∀ γ ∈ S₁, ∃ f' ∈ facs,
        Associated (triShift (-((γ.1 : ℚ) * m + (γ.2.2 : ℚ) * k)) (-((γ.2.1 : ℚ) * m - (γ.2.2 : ℚ)))
          (α₁ ^ γ.1 * α₂ ^ γ.2.1 * α₃ ^ γ.2.2)⁻¹ (inv_ne_zero (by positivity)) f) f' := by
      intro γ hγ
      have hdvd : f ∣ shiftZ γ P₀ := Ideal.mem_span_singleton.mp (hall γ hγ)
      set eγ := triShift ((γ.1 : ℚ) * m + (γ.2.2 : ℚ) * k) ((γ.2.1 : ℚ) * m - (γ.2.2 : ℚ))
        (α₁ ^ γ.1 * α₂ ^ γ.2.1 * α₃ ^ γ.2.2) (by positivity)
      have hdvd_inv : eγ.symm f ∣ P₀ := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨eγ.symm q, ?_⟩
        have h1 := congrArg eγ.symm hq
        rw [map_mul] at h1
        have h2 : eγ.symm (shiftZ γ P₀) = P₀ := eγ.symm_apply_apply P₀
        rwa [h2] at h1
      have hirr_inv : Irreducible (eγ.symm f) := (MulEquiv.irreducible_iff eγ.symm).mpr hfirr
      have hpr_inv : Prime (eγ.symm f) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr_inv
      have hdvd_prod : eγ.symm f ∣ facs.prod := hdvd_inv.trans hfacs_prod.symm.dvd
      have hdvd_mem : ∀ m : Multiset TriS, eγ.symm f ∣ m.prod → ∃ f' ∈ m, eγ.symm f ∣ f' := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro h; exact absurd (isUnit_of_dvd_one h) hpr_inv.not_isUnit
        | cons a m ih =>
          intro h
          rw [Multiset.prod_cons] at h
          rcases hpr_inv.dvd_or_dvd h with ha | hm
          · exact ⟨a, Multiset.mem_cons_self a m, ha⟩
          · obtain ⟨f', hf', hd'⟩ := ih hm
            exact ⟨f', Multiset.mem_cons_of_mem hf', hd'⟩
      obtain ⟨f', hf', hdvd'⟩ := hdvd_mem facs hdvd_prod
      exact ⟨f', hf', hirr_inv.associated_of_dvd (hfacs_irr f' hf') hdvd'⟩
    -- Even better: `eγ.symm f` is ALSO relevant (`X₀, Y₀, Z₀, Z₁ ∤ eγ.symm f`), so `f' ∈ relFacs`!
    have hmap_rel : ∀ γ ∈ S₁, ∃ f' ∈ relFacs,
        Associated (triShift (-((γ.1 : ℚ) * m + (γ.2.2 : ℚ) * k)) (-((γ.2.1 : ℚ) * m - (γ.2.2 : ℚ)))
          (α₁ ^ γ.1 * α₂ ^ γ.2.1 * α₃ ^ γ.2.2)⁻¹ (inv_ne_zero (by positivity)) f) f' := by
      intro γ hγ
      obtain ⟨f', hf', hass⟩ := hmap_ex γ hγ
      set eγ := triShift ((γ.1 : ℚ) * m + (γ.2.2 : ℚ) * k) ((γ.2.1 : ℚ) * m - (γ.2.2 : ℚ))
        (α₁ ^ γ.1 * α₂ ^ γ.2.1 * α₃ ^ γ.2.2) (by positivity)
      refine ⟨f', mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hf', ?_, ?_, ?_, ?_⟩, hass⟩
      · intro hd; apply hfrel.1
        have h1 : MvPolynomial.X (0 : Fin 6) ∣ eγ.symm f := hd.trans hass.symm.dvd
        obtain ⟨q, hq⟩ := h1; refine ⟨eγ q, ?_⟩
        have h2 := congrArg eγ hq; rw [eγ.apply_symm_apply, map_mul] at h2
        simpa [eγ, triShift, triShiftHom] using h2
      · intro hd; apply hfrel.2.1
        have h1 : MvPolynomial.X (2 : Fin 6) ∣ eγ.symm f := hd.trans hass.symm.dvd
        obtain ⟨q, hq⟩ := h1; refine ⟨eγ q, ?_⟩
        have h2 := congrArg eγ hq; rw [eγ.apply_symm_apply, map_mul] at h2
        simpa [eγ, triShift, triShiftHom] using h2
      · intro hd; apply hfrel.2.2.1
        have h1 : MvPolynomial.X (4 : Fin 6) ∣ eγ.symm f := hd.trans hass.symm.dvd
        obtain ⟨q, hq⟩ := h1; refine ⟨eγ q, ?_⟩
        have h2 := congrArg eγ hq; rw [eγ.apply_symm_apply, map_mul] at h2
        simpa [eγ, triShift, triShiftHom] using h2
      · intro hd; apply hfrel.2.2.2
        have h1 : MvPolynomial.X (5 : Fin 6) ∣ eγ.symm f := hd.trans hass.symm.dvd
        obtain ⟨q, hq⟩ := h1
        have h2 := congrArg eγ hq; rw [eγ.apply_symm_apply, map_mul] at h2
        have hX5 : eγ (MvPolynomial.X 5) =
            MvPolynomial.C (α₁ ^ γ.1 * α₂ ^ γ.2.1 * α₃ ^ γ.2.2) * MvPolynomial.X 5 := by
          simp [eγ, triShift, triShiftHom]
        rw [hX5] at h2
        exact ⟨MvPolynomial.C (α₁ ^ γ.1 * α₂ ^ γ.2.1 * α₃ ^ γ.2.2) * eγ q, by rw [h2]; ring⟩
    -- Choose `φ : S₁ → relFacs` and apply pigeonhole!
    choose φ hφ_mem hφ_ass using hmap_rel
    -- Partition `S₁` by fibers of `φ`!
    have hcard_sum : S₁.card = ∑ f' ∈ relFacs, (S₁.filter fun γ => if h : γ ∈ S₁ then φ γ h = f' else False).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext γ; simp only [mem_biUnion, mem_filter]
        constructor
        · intro hγ; exact ⟨φ γ hγ, hφ_mem γ hγ, hγ, by simp [hγ]⟩
        · rintro ⟨_, _, hγ, _⟩; exact hγ
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro γ hγa hγb
        have ha := (mem_filter.mp hγa).2
        have hb := (mem_filter.mp hγb).2
        have hγ := (mem_filter.mp hγa).1
        simp only [hγ, ↓reduceDIte] at ha hb
        exact hab (ha.symm.trans hb)
    -- Every fiber has size ≤ B * lamMax!
    have hfiber_le : ∀ f' ∈ relFacs,
        (S₁.filter fun γ => if h : γ ∈ S₁ then φ γ h = f' else False).card ≤ B * lamMax := by
      intro f' _
      set Fib := S₁.filter fun γ => if h : γ ∈ S₁ then φ γ h = f' else False
      rcases le_or_gt Fib.card 1 with hle1 | hgt1
      · have hB1 : 1 ≤ B := by
          by_contra h0; push Not at h0
          have hB0 : B = 0 := by omega
          rw [hB0, zero_mul] at hB; omega
        have hlamMax_pos : 1 ≤ lamMax := by omega
        calc Fib.card ≤ 1 := hle1
          _ ≤ B * lamMax := Nat.mul_pos hB1 hlamMax_pos
      · obtain ⟨γ₀, hγ₀, γ₁, hγ₁, h01⟩ := Finset.one_lt_card.mp hgt1
        have hγ₀_mem : γ₀ ∈ S₁ := (mem_filter.mp hγ₀).1
        have hγ₁_mem : γ₁ ∈ S₁ := (mem_filter.mp hγ₁).1
        let δ₁ : ℤ × ℤ × ℤ := ((γ₁.1 : ℤ) - γ₀.1, (γ₁.2.1 : ℤ) - γ₀.2.1, (γ₁.2.2 : ℤ) - γ₀.2.2)
        have hδ₁_ne : δ₁ ≠ 0 := by
          intro h0; apply h01
          have c1 := congrArg Prod.fst h0
          have c2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h0
          have c3 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h0
          simp only [δ₁, Prod.fst_zero, Prod.snd_zero] at c1 c2 c3
          exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
        have hδ₁_box : δ₁ ∈ rdbox la₁ la₂ la₃ := by
          rw [mem_rbox] at hγ₀_mem hγ₁_mem
          simp only [δ₁, rdbox, mem_product, mem_Icc]; omega
        have hδ₁_μ : δ₁ ∈ rdbox μ₁ μ₂ μ₃ := by
          simp only [rdbox, mem_product, mem_Icc] at hδ₁_box ⊢; omega
        -- Helper: for any `γ ∈ Fib`, `δ = γ - γ₀` stabilizes `f` up to association!
        have hstab_fib : ∀ γ ∈ Fib,
            Associated (triShift (((γ.1 : ℚ) - γ₀.1) * m + ((γ.2.2 : ℚ) - γ₀.2.2) * k)
              (((γ.2.1 : ℚ) - γ₀.2.1) * m - ((γ.2.2 : ℚ) - γ₀.2.2))
              (α₁ ^ ((γ.1 : ℤ) - γ₀.1) * α₂ ^ ((γ.2.1 : ℤ) - γ₀.2.1) * α₃ ^ ((γ.2.2 : ℤ) - γ₀.2.2))
              (by positivity) f) f := by
          intro γ hγ
          have hγm := (mem_filter.mp hγ).1
          have hφγ : φ γ hγm = f' := by simpa [hγm] using (mem_filter.mp hγ).2
          have hφ0 : φ γ₀ hγ₀_mem = f' := by simpa [hγ₀_mem] using (mem_filter.mp hγ₀).2
          have ha1 := hφ_ass γ hγm
          have ha0 := hφ_ass γ₀ hγ₀_mem
          rw [hφγ] at ha1; rw [hφ0] at ha0
          have ha01 := ha0.trans ha1.symm
          set eγ := triShift ((γ.1 : ℚ) * m + (γ.2.2 : ℚ) * k) ((γ.2.1 : ℚ) * m - (γ.2.2 : ℚ))
            (α₁ ^ γ.1 * α₂ ^ γ.2.1 * α₃ ^ γ.2.2) (by positivity)
          have hmap := ha01.map eγ.toRingHom.toMonoidHom
          change Associated (eγ (triShift (-((γ₀.1 : ℚ) * m + (γ₀.2.2 : ℚ) * k))
              (-((γ₀.2.1 : ℚ) * m - (γ₀.2.2 : ℚ)))
              (α₁ ^ γ₀.1 * α₂ ^ γ₀.2.1 * α₃ ^ γ₀.2.2)⁻¹ _ f)) (eγ (eγ.symm f)) at hmap
          rw [eγ.apply_symm_apply] at hmap
          have hcomp : eγ (triShift (-((γ₀.1 : ℚ) * m + (γ₀.2.2 : ℚ) * k))
              (-((γ₀.2.1 : ℚ) * m - (γ₀.2.2 : ℚ)))
              (α₁ ^ γ₀.1 * α₂ ^ γ₀.2.1 * α₃ ^ γ₀.2.2)⁻¹ (inv_ne_zero (by positivity)) f) =
            triShift (((γ.1 : ℚ) - γ₀.1) * m + ((γ.2.2 : ℚ) - γ₀.2.2) * k)
              (((γ.2.1 : ℚ) - γ₀.2.1) * m - ((γ.2.2 : ℚ) - γ₀.2.2))
              (α₁ ^ ((γ.1 : ℤ) - γ₀.1) * α₂ ^ ((γ.2.1 : ℤ) - γ₀.2.1) * α₃ ^ ((γ.2.2 : ℤ) - γ₀.2.2))
              (by positivity) f := by
            change (triShiftHom _ _ _).comp (triShiftHom _ _ _) f = triShiftHom _ _ _ f
            rw [triShiftHom_comp]
            congr 2
            · ring
            · ring
            · rw [zpow_sub₀ hα₁.ne', zpow_sub₀ hα₂.ne', zpow_sub₀ hα₃.ne',
                zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
              field_simp [hα₁.ne', hα₂.ne', hα₃.ne']
          rwa [hcomp] at hmap
        -- Every `γ ∈ Fib` is collinear with `γ₀` in direction `δ₁`!
        have hsub_line : Fib ⊆ S₁.filter fun z =>
            (((z.1 : ℚ) - γ₀.1) * m + ((z.2.2 : ℚ) - γ₀.2.2) * k) * ((δ₁.2.1 : ℚ) * m - δ₁.2.2) =
            (((z.2.1 : ℚ) - γ₀.2.1) * m - ((z.2.2 : ℚ) - γ₀.2.2)) * ((δ₁.1 : ℚ) * m + δ₁.2.2 * k) := by
          intro γ hγ
          have hγm := (mem_filter.mp hγ).1
          refine mem_filter.mpr ⟨hγm, ?_⟩
          by_cases heq0 : γ = γ₀
          · subst heq0; simp
          · let δ : ℤ × ℤ × ℤ := ((γ.1 : ℤ) - γ₀.1, (γ.2.1 : ℤ) - γ₀.2.1, (γ.2.2 : ℤ) - γ₀.2.2)
            have hδ_ne : δ ≠ 0 := by
              intro h0; apply heq0
              have c1 := congrArg Prod.fst h0
              have c2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h0
              have c3 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h0
              simp only [δ, Prod.fst_zero, Prod.snd_zero] at c1 c2 c3
              exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
            have hδ_μ : δ ∈ rdbox μ₁ μ₂ μ₃ := by
              rw [mem_rbox] at hγm hγ₀_mem
              simp only [δ, rdbox, mem_product, mem_Icc]; omega
            have hlam1_ne := hMult δ₁ hδ₁_μ hδ₁_ne
            have hlam_ne := hMult δ hδ_μ hδ_ne
            have hcol := surface_shift_invariant_collinear hfirr (hdf_hom f hfm)
              hfrel.1 hfrel.2.1 hfrel.2.2.1 hfrel.2.2.2
              (by positivity) hlam1_ne (by positivity) hlam_ne
              (hstab_fib γ₁ hγ₁) (hstab_fib γ hγ)
            simpa [δ₁] using hcol
        exact (card_le_card hsub_line).trans
          (line_card_uv_le_of_level hlamMax1 hlamMax2 hlamMax3 hlamMax_lt hND hB hγ₀_mem hδ₁_box hδ₁_ne)
    have htot : S₁.card ≤ relFacs.card * (B * lamMax) := by
      rw [hcard_sum]
      calc ∑ f' ∈ relFacs, (S₁.filter fun γ => if h : γ ∈ S₁ then φ γ h = f' else False).card
          ≤ ∑ _f' ∈ relFacs, (B * lamMax) := Finset.sum_le_sum hfiber_le
        _ = relFacs.card * (B * lamMax) := by simp
    rw [card_rbox] at htot
    have hlt := Nat.mul_le_mul_right (B * lamMax) hrel_card
    omega
  choose γQ hγQ_mem hγQ_not using hQ_exists
  -- For each `f ∈ relFacs`, set `Q_f := shiftZ (γQ f) P₀ ∈ triSub (D₁, D₂, D₃) \ (f)`
  let Qf (f : TriS) (hf : f ∈ relFacs) : TriS := shiftZ (γQ f hf) P₀
  have hQf_hom : ∀ f (hf : f ∈ relFacs), IsTriHomog (D₁, D₂, D₃) (Qf f hf) := fun f hf =>
    triShiftHom_isTriHomog _ _ _ hP₀_hom
  have hQf_I₁ : ∀ f (hf : f ∈ relFacs), Qf f hf ∈ I₁ := fun f hf =>
    Ideal.subset_span ⟨γQ f hf, hγQ_mem f hf, rfl⟩
  -- For each `f ∈ relFacs`, let `M_f := (span {f, Q_f}).minimalPrimes.toFinset`
  have hMf_fin : ∀ f (hf : f ∈ relFacs), (Ideal.span ({f, Qf f hf} : Set TriS)).minimalPrimes.Finite :=
    fun _ _ => Ideal.finite_minimalPrimes_of_isNoetherianRing TriS _
  -- STEP B (Case 1): NO minimal prime `𝔮 ∈ (span {f, Q_f}).minimalPrimes` containing a point of `S₃` can contain `I₂`!
  have hBad_empty : ∀ f (hf : f ∈ relFacs), ∀ 𝔮 ∈ (Ideal.span ({f, Qf f hf} : Set TriS)).minimalPrimes,
      (∃ w ∈ S₃, 𝔮 ≤ ptIdeal (grpPt α₁ α₂ α₃ k m w)) → ¬ I₂ ≤ 𝔮 := by
    intro f hf 𝔮 h𝔮 ⟨w₀, hw₀, h𝔮_w₀⟩ hI₂_le
    -- For every `τ ∈ S₂`, `𝔮' := 𝔮.map (triShift (-τ))` is a prime of height ≤ 2 containing `I₁` and `ptIdeal (w₀ + τ)`!
    let eτ (τ : ℕ × ℕ × ℕ) : TriS ≃+* TriS :=
      triShift (-((τ.1 : ℚ) * m + (τ.2.2 : ℚ) * k)) (-((τ.2.1 : ℚ) * m - (τ.2.2 : ℚ)))
        (α₁ ^ τ.1 * α₂ ^ τ.2.1 * α₃ ^ τ.2.2)⁻¹ (inv_ne_zero (by positivity))
    have h𝔮_ht : 𝔮.height ≤ 2 := by
      have hfin : Ideal.span ({f, Qf f hf} : Set TriS) =
          Ideal.span (({f, Qf f hf} : Finset TriS) : Set TriS) := by simp
      have hm : 𝔮 ∈ (Ideal.span (({f, Qf f hf} : Finset TriS) : Set TriS)).minimalPrimes := by
        rw [← hfin]; exact h𝔮
      have hcard : ({f, Qf f hf} : Finset TriS).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm).trans (by exact_mod_cast hcard)
    -- Every `τ ∈ S₂` maps `𝔮` to some `𝔭 ∈ (span {f', Q_{f'}}).minimalPrimes` for some `f' ∈ relFacs`!
    have hhit : ∀ τ ∈ S₂, ∃ (f' : TriS) (hf' : f' ∈ relFacs),
        𝔮.map (eτ τ).toRingHom ∈ (Ideal.span ({f', Qf f' hf'} : Set TriS)).minimalPrimes ∧
        𝔮.map (eτ τ).toRingHom ≤ ptIdeal (grpPt α₁ α₂ α₃ k m (w₀.1 + τ.1, w₀.2.1 + τ.2.1, w₀.2.2 + τ.2.2)) := by
      intro τ hτ
      set 𝔭 := 𝔮.map (eτ τ).toRingHom
      have h𝔮_pr : 𝔮.IsPrime := h𝔮.1.1
      have h𝔭_pr : 𝔭.IsPrime := Ideal.map_isPrime_of_equiv (eτ τ)
      -- `𝔭 ≤ ptIdeal (w₀ + τ)`
      have h𝔭_pt : 𝔭 ≤ ptIdeal (grpPt α₁ α₂ α₃ k m (w₀.1 + τ.1, w₀.2.1 + τ.2.1, w₀.2.2 + τ.2.2)) := by
        rw [Ideal.map_le_iff_le_comap]
        intro F hF
        rw [Ideal.mem_comap]
        have hhom_𝔮 : IsTriHomogIdeal 𝔮 := minimalPrime_isTriHomog
          (isTriHomogIdeal_span fun x hx => by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with hx | hx
            · rw [hx]; exact ⟨df f, hdf_hom f (Multiset.mem_toFinset.mp (mem_filter.mp hf).1)⟩
            · rw [hx]; exact ⟨(D₁, D₂, D₃), hQf_hom f hf⟩) h𝔮
        rw [← sum_triPart_eq F, map_sum]
        refine Ideal.sum_mem _ fun d _ => ?_
        have hdF : triPart d F ∈ 𝔮 := hhom_𝔮 F hF d
        have hd_hom := triShiftHom_isTriHomog
          (-((τ.1 : ℚ) * m + (τ.2.2 : ℚ) * k)) (-((τ.2.1 : ℚ) * m - (τ.2.2 : ℚ)))
          (α₁ ^ τ.1 * α₂ ^ τ.2.1 * α₃ ^ τ.2.2)⁻¹ (isTriHomog_triPart d F)
        change triShiftHom (-((τ.1 : ℚ) * m + (τ.2.2 : ℚ) * k)) (-((τ.2.1 : ℚ) * m - (τ.2.2 : ℚ)))
          (α₁ ^ τ.1 * α₂ ^ τ.2.1 * α₃ ^ τ.2.2)⁻¹ (triPart d F) ∈ ptIdeal _
        rw [mem_ptIdeal_iff_evalTri _ hd_hom]
        rw [evalTri_triShiftHom]
        have hpt_eq : ((grpPt α₁ α₂ α₃ k m (w₀.1 + τ.1, w₀.2.1 + τ.2.1, w₀.2.2 + τ.2.2)).1 +
            -((τ.1 : ℚ) * m + (τ.2.2 : ℚ) * k),
            (grpPt α₁ α₂ α₃ k m (w₀.1 + τ.1, w₀.2.1 + τ.2.1, w₀.2.2 + τ.2.2)).2.1 +
            -((τ.2.1 : ℚ) * m - (τ.2.2 : ℚ)),
            (α₁ ^ τ.1 * α₂ ^ τ.2.1 * α₃ ^ τ.2.2)⁻¹ *
            (grpPt α₁ α₂ α₃ k m (w₀.1 + τ.1, w₀.2.1 + τ.2.1, w₀.2.2 + τ.2.2)).2.2) =
            grpPt α₁ α₂ α₃ k m w₀ := by
          simp only [grpPt]
          refine Prod.ext (by push_cast; ring) (Prod.ext (by push_cast; ring) ?_)
          rw [pow_add, pow_add, pow_add]
          field_simp [hα₁.ne', hα₂.ne', hα₃.ne']
        rw [hpt_eq]
        exact (mem_ptIdeal_iff_evalTri _ (isTriHomog_triPart d F)).mp (h𝔮_w₀ hdF)
      -- `I₁ ≤ 𝔭` (because `eτ.symm (shiftZ γ P₀) = shiftZ (γ + τ) P₀ ∈ I₂ ≤ 𝔮`!)
      have hI₁_le_𝔭 : I₁ ≤ 𝔭 := by
        rw [Ideal.span_le]
        rintro _ ⟨γ, hγ, rfl⟩
        have hmem2 : shiftZ (γ.1 + τ.1, γ.2.1 + τ.2.1, γ.2.2 + τ.2.2) P₀ ∈ 𝔮 :=
          hI₂_le (Ideal.subset_span ⟨γ, hγ, τ, hτ, rfl⟩)
        have heq_shift : (eτ τ) (shiftZ (γ.1 + τ.1, γ.2.1 + τ.2.1, γ.2.2 + τ.2.2) P₀) = shiftZ γ P₀ := by
          change (triShiftHom _ _ _).comp (triShiftHom _ _ _) P₀ = triShiftHom _ _ _ P₀
          rw [triShiftHom_comp]
          congr 2
          · push_cast; ring
          · push_cast; ring
          · rw [pow_add, pow_add, pow_add]; field_simp [hα₁.ne', hα₂.ne', hα₃.ne']
        dsimp only
        rw [← heq_shift]
        exact Ideal.mem_map_of_mem _ hmem2
      -- `𝔭` avoids `X₀, Y₀, Z₀, Z₁` (since `𝔭 ≤ ptIdeal (w₀ + τ)` and `Y(w₀ + τ) > 0`!)
      have hnv := ptIdeal_notMem_vars (grpPt α₁ α₂ α₃ k m (w₀.1 + τ.1, w₀.2.1 + τ.2.1, w₀.2.2 + τ.2.2))
      have hZ1_not : MvPolynomial.X (5 : Fin 6) ∉ 𝔭 := by
        intro h5
        have h5' := (mem_ptIdeal_iff_evalTri _ (isTriHomog_X 5)).mp (h𝔭_pt h5)
        simp only [evalTri, grpPt, MvPolynomial.eval_X] at h5'
        exact (by positivity : (0 : ℚ) < α₁ ^ (w₀.1 + τ.1) * α₂ ^ (w₀.2.1 + τ.2.1) * α₃ ^ (w₀.2.2 + τ.2.2)).ne' h5'
      obtain ⟨f', hf', hf'_mem⟩ := hexists_relFac 𝔭 h𝔭_pr (hI₁_le_𝔭 hP₀_mem_I₁)
        (fun h => hnv.1 (h𝔭_pt h)) (fun h => hnv.2.1 (h𝔭_pt h)) (fun h => hnv.2.2 (h𝔭_pt h)) hZ1_not
      have hPQ_le : Ideal.span ({f', Qf f' hf'} : Set TriS) ≤ 𝔭 := by
        rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · exact hf'_mem
        · exact hI₁_le_𝔭 (hQf_I₁ f' hf')
      -- `𝔭` has height ≤ 2 (same as `𝔮` via ring equiv!), while every prime containing `(f', Q_{f'})` has height ≥ 2!
      obtain ⟨𝔭₀, h𝔭₀_min, h𝔭₀_le⟩ := Ideal.exists_minimalPrimes_le hPQ_le
      have h𝔭₀_pr : 𝔭₀.IsPrime := h𝔭₀_min.1.1
      have h𝔭₀_ht2 : (2 : ℕ∞) ≤ 𝔭₀.height := by
        have hfm' := Multiset.mem_toFinset.mp (mem_filter.mp hf').1
        have hfirr' := hfacs_irr f' hfm'
        have hsf_pr : (Ideal.span {f'}).IsPrime :=
          (Ideal.span_singleton_prime hfirr'.ne_zero).mpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp hfirr')
        let P₀' : PrimeSpectrum TriS := ⟨⊥, Ideal.isPrime_bot⟩
        let P₁' : PrimeSpectrum TriS := ⟨Ideal.span {f'}, hsf_pr⟩
        let P₂' : PrimeSpectrum TriS := ⟨𝔭₀, h𝔭₀_pr⟩
        have h01' : P₀' < P₁' := lt_of_le_of_ne bot_le fun h => by
          have heq : Ideal.span {f'} = ⊥ := congrArg PrimeSpectrum.asIdeal h.symm
          exact hfirr'.ne_zero (Ideal.mem_bot.mp (heq ▸ Ideal.subset_span rfl))
        have h12' : P₁' < P₂' := by
          have hle12 : Ideal.span {f'} ≤ 𝔭₀ :=
            (Ideal.span_singleton_le_iff_mem _).mpr (h𝔭₀_min.1.2 (Ideal.subset_span (by simp)))
          refine lt_of_le_of_ne hle12 fun h => ?_
          have heq : 𝔭₀ = Ideal.span {f'} := congrArg PrimeSpectrum.asIdeal h.symm
          have hQmem : Qf f' hf' ∈ Ideal.span {f'} :=
            heq ▸ h𝔭₀_min.1.2 (Ideal.subset_span (by simp))
          exact hγQ_not f' hf' hQmem
        let ch : LTSeries (PrimeSpectrum TriS) :=
          { length := 2
            toFun := fun i => match i with | ⟨0, _⟩ => P₀' | ⟨1, _⟩ => P₁' | ⟨2, _⟩ => P₂'
            step := fun i => by fin_cases i <;> assumption }
        change (2 : ℕ∞) ≤ P₂'.asIdeal.height
        rw [PrimeSpectrum.height_eq_orderHeight]
        simpa [ch, RelSeries.last] using Order.length_le_height_last (p := ch)
      have h𝔭_ht : 𝔭.height ≤ 2 := by
        rw [show 𝔭.height = 𝔮.height from RingEquiv.height_map (eτ τ) 𝔮]
        exact h𝔮_ht
      have h𝔭₀_ht_le : 𝔭₀.height ≤ 2 := (Ideal.height_mono h𝔭₀_le).trans h𝔭_ht
      have : 𝔭₀.FiniteHeight := ⟨Or.inr (lt_of_le_of_lt h𝔭₀_ht_le (WithTop.coe_lt_top 2)).ne⟩
      have hpeq : 𝔭₀ = 𝔭 := Ideal.eq_of_le_of_height_le 𝔭₀ h𝔭₀_le (h𝔭_ht.trans h𝔭₀_ht2)
      exact ⟨f', hf', hpeq ▸ h𝔭₀_min, h𝔭_pt⟩
    -- Collect all hit minimal primes across all `f' ∈ relFacs`!
    let hitOf (f' : TriS) (hf' : f' ∈ relFacs) : Finset (Ideal TriS) :=
      (hMf_fin f' hf').toFinset.filter fun 𝔭 => ∃ p : ℚ × ℚ × ℚ, 𝔭 ≤ ptIdeal p
    let allHit : Finset (Ideal TriS) := relFacs.attach.biUnion fun x => hitOf x.1 x.2
    -- Bound `min(D₁, D₂, D₃) * allHit.card ≤ 6 D₁ D₂ D₃` using `bezout_tri_hit`!
    have hallHit_card : min D₁ (min D₂ D₃) * allHit.card ≤ 6 * D₁ * D₂ * D₃ := by
      have h1 : allHit.card ≤ ∑ x ∈ relFacs.attach, (hitOf x.1 x.2).card := Finset.card_biUnion_le
      calc min D₁ (min D₂ D₃) * allHit.card
          ≤ min D₁ (min D₂ D₃) * ∑ x ∈ relFacs.attach, (hitOf x.1 x.2).card :=
            Nat.mul_le_mul_left _ h1
        _ = ∑ x ∈ relFacs.attach, min D₁ (min D₂ D₃) * (hitOf x.1 x.2).card := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ relFacs.attach, 2 * ((df x.1).1 * D₂ * D₃ + (df x.1).2.1 * D₁ * D₃ + (df x.1).2.2 * D₁ * D₂) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hfm' := Multiset.mem_toFinset.mp (mem_filter.mp x.2).1
            have hda : (df x.1).1 ≤ D₁ :=
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) x.2).trans hrel_deg_sum.1
            have hdb : (df x.1).2.1 ≤ D₂ :=
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) x.2).trans hrel_deg_sum.2.1
            have hdc : (df x.1).2.2 ≤ D₃ :=
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) x.2).trans hrel_deg_sum.2.2
            exact bezout_tri_hit (hfacs_irr x.1 hfm') (hdf_hom x.1 hfm') (hQf_hom x.1 x.2)
              (hγQ_not x.1 x.2) hda hdb hdc (hitOf x.1 x.2)
              (fun 𝔭 h𝔭 => (hMf_fin x.1 x.2).mem_toFinset.mp (mem_filter.mp h𝔭).1)
              (fun 𝔭 h𝔭 => (mem_filter.mp h𝔭).2)
        _ = 2 * ((∑ f' ∈ relFacs, (df f').1) * D₂ * D₃ + (∑ f' ∈ relFacs, (df f').2.1) * D₁ * D₃ +
            (∑ f' ∈ relFacs, (df f').2.2) * D₁ * D₂) := by
            rw [Finset.sum_attach relFacs
              (fun f' => 2 * ((df f').1 * D₂ * D₃ + (df f').2.1 * D₁ * D₃ + (df f').2.2 * D₁ * D₂)),
              ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
              ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ 2 * (D₁ * D₂ * D₃ + D₂ * D₁ * D₃ + D₃ * D₁ * D₂) := by
            refine Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
            · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrel_deg_sum.1)
            · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrel_deg_sum.2.1)
            · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrel_deg_sum.2.2)
        _ = 6 * D₁ * D₂ * D₃ := by ring
    -- Since `allHit.card < S₂.card` (by `hZ2`), pigeonhole gives `τ₁ ≠ τ₂ ∈ S₂` with the same image!
    have hlt_card : allHit.card < S₂.card := by
      rw [card_rbox]
      have hmin_pos : 0 < min D₁ (min D₂ D₃) := by omega
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hallHit_card hZ2)
    have hmaps : Set.MapsTo (fun τ => 𝔮.map (eτ τ).toRingHom) (S₂ : Set (ℕ × ℕ × ℕ))
        (allHit : Set (Ideal TriS)) := by
      intro τ hτ
      obtain ⟨f', hf', hmin', hpt'⟩ := hhit τ hτ
      exact mem_coe.mpr (mem_biUnion.mpr ⟨⟨f', hf'⟩, mem_attach _ _,
        mem_filter.mpr ⟨(hMf_fin f' hf').mem_toFinset.mpr hmin', _, hpt'⟩⟩)
    obtain ⟨τ₁, hτ₁, τ₂, hτ₂, hne12, heq12⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
    let δ : ℤ × ℤ × ℤ := ((τ₂.1 : ℤ) - τ₁.1, (τ₂.2.1 : ℤ) - τ₁.2.1, (τ₂.2.2 : ℤ) - τ₁.2.2)
    have hδ_ne : δ ≠ 0 := by
      intro h0; apply hne12
      have c1 := congrArg Prod.fst h0
      have c2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h0
      have c3 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h0
      simp only [δ, Prod.fst_zero, Prod.snd_zero] at c1 c2 c3
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    have hδ_box : δ ∈ rdbox μ₁ μ₂ μ₃ := by
      rw [mem_rbox] at hτ₁ hτ₂
      simp only [δ, rdbox, mem_product, mem_Icc]; omega
    -- Show `𝔮.map (triShift δ) = 𝔮` and invoke `no_shift_invariant_curve`!
    have hstab_δ : 𝔮.map (triShift ((δ.1 : ℚ) * m + (δ.2.2 : ℚ) * k) ((δ.2.1 : ℚ) * m - δ.2.2)
        (α₁ ^ δ.1 * α₂ ^ δ.2.1 * α₃ ^ δ.2.2) (by positivity)).toRingHom = 𝔮 := by
      have hcomp_eq : (eτ τ₂).symm.toRingHom.comp (eτ τ₁).toRingHom =
          (triShift ((δ.1 : ℚ) * m + (δ.2.2 : ℚ) * k) ((δ.2.1 : ℚ) * m - δ.2.2)
            (α₁ ^ δ.1 * α₂ ^ δ.2.1 * α₃ ^ δ.2.2) (by positivity)).toRingHom := by
        change (triShiftHom _ _ _).comp (triShiftHom _ _ _) = triShiftHom _ _ _
        rw [triShiftHom_comp]
        congr 1
        · simp only [δ]; push_cast; ring
        · simp only [δ]; push_cast; ring
        · simp only [δ, inv_inv, zpow_sub₀ hα₁.ne', zpow_sub₀ hα₂.ne', zpow_sub₀ hα₃.ne',
            zpow_natCast]
          field_simp [hα₁.ne', hα₂.ne', hα₃.ne']
      rw [← hcomp_eq, ← Ideal.map_map, heq12, Ideal.map_map]
      have hid : (eτ τ₂).symm.toRingHom.comp (eτ τ₂).toRingHom = RingHom.id TriS :=
        RingHom.ext fun x => (eτ τ₂).symm_apply_apply x
      rw [hid, Ideal.map_id]
    have hfm := Multiset.mem_toFinset.mp (mem_filter.mp hf).1
    exact no_shift_invariant_curve (hfacs_irr f hfm) (hdf_hom f hfm) (hQf_hom f hf) (hγQ_not f hf)
      h𝔮.1.2 (σ₁ := (δ.1 : ℚ) * m + (δ.2.2 : ℚ) * k) (σ₂ := (δ.2.1 : ℚ) * m - δ.2.2)
      (by change (grpPt α₁ α₂ α₃ k m w₀).2.2 ≠ 0; simp only [grpPt]; positivity)
      (grpDiff_add_ne_zero (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hμ₃_lt hδ_box hδ_ne)
      (by positivity) (hMult δ hδ_box hδ_ne)
      h𝔮_w₀ hstab_δ
  -- STEP C (Final counting on `S₃`): every `w ∈ S₃` lies in `V(𝔮)` for some `f ∈ relFacs` and some Good `𝔮 ∈ M_f`!
  let ptsOf (𝔮 : Ideal TriS) : Finset (ℚ × ℚ × ℚ) :=
    (S₃.image (grpPt α₁ α₂ α₃ k m)).filter fun p => 𝔮 ≤ ptIdeal p
  let goodOf (f : TriS) (hf : f ∈ relFacs) : Finset (Ideal TriS) :=
    (hMf_fin f hf).toFinset.filter fun 𝔮 => (ptsOf 𝔮).Nonempty
  have hcover : S₃.image (grpPt α₁ α₂ α₃ k m) ⊆
      relFacs.attach.biUnion fun x => (goodOf x.1 x.2).biUnion ptsOf := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
    have hP₀_pt : P₀ ∈ ptIdeal (grpPt α₁ α₂ α₃ k m w) := by
      rw [mem_ptIdeal_iff_evalTri _ hP₀_hom]
      rw [mem_rbox] at hw
      exact hP₀_van w.1 w.2.1 w.2.2 (by omega) (by omega) (by omega)
    have hnv := ptIdeal_notMem_vars (grpPt α₁ α₂ α₃ k m w)
    have hZ1_not : MvPolynomial.X (5 : Fin 6) ∉ ptIdeal (grpPt α₁ α₂ α₃ k m w) := by
      intro h5
      have h5' := (mem_ptIdeal_iff_evalTri _ (isTriHomog_X 5)).mp h5
      simp only [evalTri, grpPt, MvPolynomial.eval_X] at h5'
      exact (by positivity : (0 : ℚ) < α₁ ^ w.1 * α₂ ^ w.2.1 * α₃ ^ w.2.2).ne' h5'
    obtain ⟨f, hf, hf_pt⟩ := hexists_relFac (ptIdeal (grpPt α₁ α₂ α₃ k m w)) (ptIdeal_isPrime _)
      hP₀_pt hnv.1 hnv.2.1 hnv.2.2 hZ1_not
    have hQf_pt : Qf f hf ∈ ptIdeal (grpPt α₁ α₂ α₃ k m w) := by
      have h0τ : (0, 0, 0) ∈ S₂ := by rw [mem_rbox]; dsimp; omega
      simpa using hI₁_van (Qf f hf) (hQf_I₁ f hf) (0, 0, 0) h0τ w hw
    have hPQ_pt : Ideal.span ({f, Qf f hf} : Set TriS) ≤ ptIdeal (grpPt α₁ α₂ α₃ k m w) := by
      rw [Ideal.span_le]; rintro x (rfl | rfl) <;> assumption
    obtain ⟨𝔮, h𝔮_min, h𝔮_le⟩ := Ideal.exists_minimalPrimes_le hPQ_pt
    have hp_mem : grpPt α₁ α₂ α₃ k m w ∈ ptsOf 𝔮 :=
      mem_filter.mpr ⟨mem_image_of_mem _ hw, h𝔮_le⟩
    exact mem_biUnion.mpr ⟨⟨f, hf⟩, mem_attach _ _,
      mem_biUnion.mpr ⟨𝔮, mem_filter.mpr ⟨(hMf_fin f hf).mem_toFinset.mpr h𝔮_min, ⟨_, hp_mem⟩⟩,
        hp_mem⟩⟩
  have hcard_S₃ : (S₃.image (grpPt α₁ α₂ α₃ k m)).card = ν₁ * ν₂ * ν₃ := by
    rw [card_image_of_injOn (grpPt_injOn hν₃_le), card_rbox]
  have hbound : (S₃.image (grpPt α₁ α₂ α₃ k m)).card ≤ 6 * D₁ * D₂ * D₃ := by
    calc (S₃.image (grpPt α₁ α₂ α₃ k m)).card
        ≤ (relFacs.attach.biUnion fun x => (goodOf x.1 x.2).biUnion ptsOf).card :=
          card_le_card hcover
      _ ≤ ∑ x ∈ relFacs.attach, ((goodOf x.1 x.2).biUnion ptsOf).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ relFacs.attach, ∑ 𝔮 ∈ goodOf x.1 x.2, (ptsOf 𝔮).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ x ∈ relFacs.attach, 2 * ((df x.1).1 * D₂ * D₃ + (df x.1).2.1 * D₁ * D₃ + (df x.1).2.2 * D₁ * D₂) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hfm := Multiset.mem_toFinset.mp (mem_filter.mp x.2).1
          have hda : (df x.1).1 ≤ D₁ :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) x.2).trans hrel_deg_sum.1
          have hdb : (df x.1).2.1 ≤ D₂ :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) x.2).trans hrel_deg_sum.2.1
          have hdc : (df x.1).2.2 ≤ D₃ :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) x.2).trans hrel_deg_sum.2.2
          refine bezout_tri_good (hfacs_irr x.1 hfm) (hdf_hom x.1 hfm) (hQf_hom x.1 x.2)
            (hγQ_not x.1 x.2) hda hdb hdc (goodOf x.1 x.2)
            (fun 𝔮 h𝔮 => (hMf_fin x.1 x.2).mem_toFinset.mp (mem_filter.mp h𝔮).1)
            ptsOf (fun 𝔮 _ p hp => (mem_filter.mp hp).2)
            (fun 𝔮 h𝔮 => (mem_filter.mp h𝔮).2) fun 𝔮 h𝔮 => ?_
          have h𝔮_min := (hMf_fin x.1 x.2).mem_toFinset.mp (mem_filter.mp h𝔮).1
          obtain ⟨p, hp⟩ := (mem_filter.mp h𝔮).2
          obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_filter.mp hp).1
          have hnotI₂ : ¬ I₂ ≤ 𝔮 := hBad_empty x.1 x.2 𝔮 h𝔮_min ⟨w, hw, (mem_filter.mp hp).2⟩
          have hexR : ∃ γ ∈ S₁, ∃ τ ∈ S₂,
              shiftZ (γ.1 + τ.1, γ.2.1 + τ.2.1, γ.2.2 + τ.2.2) P₀ ∉ 𝔮 := by
            by_contra hall; push Not at hall
            apply hnotI₂
            rw [Ideal.span_le]
            rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
            exact hall γ hγ τ hτ
          obtain ⟨γ, hγ, τ, hτ, hRnot⟩ := hexR
          refine ⟨shiftZ (γ.1 + τ.1, γ.2.1 + τ.2.1, γ.2.2 + τ.2.2) P₀,
            triShiftHom_isTriHomog _ _ _ hP₀_hom, hRnot, fun q hq => ?_⟩
          obtain ⟨w', hw', rfl⟩ := mem_image.mp (mem_filter.mp hq).1
          have hmemI₂ : shiftZ (γ.1 + τ.1, γ.2.1 + τ.2.1, γ.2.2 + τ.2.2) P₀ ∈ I₂ :=
            Ideal.subset_span ⟨γ, hγ, τ, hτ, rfl⟩
          exact (mem_ptIdeal_iff_evalTri _ (triShiftHom_isTriHomog _ _ _ hP₀_hom)).mp
            (hI₂_van _ hmemI₂ w' hw')
      _ = 2 * ((∑ f ∈ relFacs, (df f).1) * D₂ * D₃ + (∑ f ∈ relFacs, (df f).2.1) * D₁ * D₃ +
            (∑ f ∈ relFacs, (df f).2.2) * D₁ * D₂) := by
          rw [Finset.sum_attach relFacs
            (fun f => 2 * ((df f).1 * D₂ * D₃ + (df f).2.1 * D₁ * D₃ + (df f).2.2 * D₁ * D₂)),
            ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 2 * (D₁ * D₂ * D₃ + D₂ * D₁ * D₃ + D₃ * D₁ * D₂) := by
          refine Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrel_deg_sum.1)
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrel_deg_sum.2.1)
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrel_deg_sum.2.2)
      _ = 6 * D₁ * D₂ * D₃ := by ring
  omega

/-- **Upgraded `ThreeLogZeroEstimate` for the Collatz triple `(3, e/d, 2)` via 3D Bézout.** -/
theorem threeLogZeroEstimate_collatz_3d
    {d e k m K₁ K₂ L R₁ R₂ R₃ ν₁ ν₂ ν₃ μ₁ μ₂ μ₃ la₁ la₂ la₃ lamMax A B : ℕ}
    (hd : 0 < d) (he : 0 < e)
    (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂) (hL : 2 ≤ L)
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hν₃ : 1 ≤ ν₃)
    (hμ₁ : 1 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) (hμ₃ : 1 ≤ μ₃)
    (hla₁ : 1 ≤ la₁) (hla₂ : 1 ≤ la₂) (hla₃ : 1 ≤ la₃)
    (hlamMax1 : la₁ ≤ lamMax) (hlamMax2 : la₂ ≤ lamMax) (hlamMax3 : la₃ ≤ lamMax)
    (hlamMax_lt : lamMax < m) (hμ₃_lt : μ₃ < m) (hν₃_le : ν₃ ≤ m)
    (hla_le_μ : la₁ ≤ μ₁ ∧ la₂ ≤ μ₂ ∧ la₃ ≤ μ₃)
    (hR₁ : ν₁ + μ₁ + la₁ ≤ R₁ + 3) (hR₂ : ν₂ + μ₂ + la₂ ≤ R₂ + 3) (hR₃ : ν₃ + μ₃ + la₃ ≤ R₃ + 3)
    (hMult : NoMultRelation 3 ((e : ℚ) / d) 2 μ₁ μ₂ μ₃)
    (hND : NoSmallRelation k m A) (hB : 4 * lamMax ^ 2 < B * (A + 1))
    (hZ1 : ((K₁ - 1) + (K₂ - 1) + (L - 1)) * (B * lamMax) < la₁ * la₂ * la₃)
    (hZ2 : 6 * (K₁ - 1) * (K₂ - 1) * (L - 1) <
      min (K₁ - 1) (min (K₂ - 1) (L - 1)) * (μ₁ * μ₂ * μ₃))
    (hZ3 : 6 * (K₁ - 1) * (K₂ - 1) * (L - 1) < ν₁ * ν₂ * ν₃) :
    ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃ := by
  intro g hg
  have hed : (0 : ℚ) < (e : ℚ) / d := div_pos (by exact_mod_cast he) (by exact_mod_cast hd)
  refine zero_estimate_3d_sharp (α₁ := 3) (α₂ := (e : ℚ) / d) (α₃ := 2) (by norm_num) hed
    (by norm_num) hK₁ hK₂ hL hν₁ hν₂ hν₃ hμ₁ hμ₂ hμ₃ hla₁ hla₂ hla₃ hlamMax1 hlamMax2 hlamMax3 hlamMax_lt hμ₃_lt
    hν₃_le hla_le_μ hR₁ hR₂ hR₃ hMult hND hB hZ1 hZ2 hZ3 g ?_
  intro r s t hr hs ht
  have h := hg ⟨r, by omega⟩ ⟨s, by omega⟩ ⟨t, by omega⟩
  simpa using h

end TriHomogBezout

/-! ## Section 3: Feldman-normalized fibered Schwarz engine, analytic budget, and 2-log fallback -/

section FeldmanAnalytic

open Finset BigOperators
open Collatz.Theory.SharperThreeLogBaker
open Collatz.Theory.ThreeLogZeroEstimateAndBaker
open Collatz.Theory.SymmetricPadeAndThreeVarDet

/-- The Feldman-normalized three-logarithm interpolation matrix: monomials `u^a v^b` are
replaced by binomial polynomials `Δ(u; a) Δ(v; b)` with `Δ(z; k) = ∏_{j=1}^k (z + j) / k!`. -/
noncomputable def feldmanThreeLogMatrix {N : ℕ} (α₁ α₂ α₃ : ℚ) (b₁ b₂ b₃ : ℤ)
    (a b l r s t : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i c =>
    (feldmanPoly (a i)).eval ((r c : ℚ) * b₃ - (t c : ℚ) * b₁) *
      (feldmanPoly (b i)).eval ((s c : ℚ) * b₃ - (t c : ℚ) * b₂) *
      (α₁ ^ r c * α₂ ^ s c * α₃ ^ t c) ^ l i

/-- **Feldman-normalized fibered Schwarz lemma.** Every row is
`Δ(x_j; a_i) Δ(y_j; b_i) exp(c_i (λ x_j + μ y_j)) + E_{i,j}` with `a_i + b_i < J`.
Because all coefficients of `Δ(z; k)` are nonnegative and every monomial `X^{j₁} Y^{j₂} Ω^k`
appearing in row `i` has `j₁ + j₂ ≤ a_i + b_i < J`, the fibered mode-span bound applies
unchanged, while the row majorant drops from `R₁^{a_i} R₂^{b_i}` to
`Δ(R₁; a_i) Δ(R₂; b_i)` (gaining `1 / (a_i! b_i!)`!). -/
theorem det_exp_feldman_fibered_add_error_le {n W J : ℕ} (a b : Fin n → ℕ)
    (hJ : ∀ i, a i + b i < J) (c B : Fin n → ℝ) {lam mu : ℝ} (hlam : lam ≠ 0)
    (x y : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) {q R₁ R₂ : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hx : ∀ j, |x j| ≤ q * R₁) (hy : ∀ j, |y j| ≤ q * R₂) (hB : ∀ i, 0 ≤ B i)
    (hE : ∀ i j, |E i j| ≤ B i * q ^ W) :
    |(Matrix.of fun i j =>
        feldmanEval (a i) (x j) * feldmanEval (b i) (y j) *
          Real.exp (c i * (lam * x j + mu * y j)) + E i j).det| ≤
      (n.factorial * q ^ schwarzExponentFib J n W) *
        ∏ i, (feldmanEval (a i) R₁ * feldmanEval (b i) R₂ *
          Real.exp (|c i| * (|lam| * R₁ + |mu| * R₂)) + B i) := by
  have hM : 0 < |lam| * R₁ + |mu| * R₂ :=
    add_pos_of_pos_of_nonneg (mul_pos (abs_pos.mpr hlam) hR₁) (mul_nonneg (abs_nonneg _) hR₂.le)
  set M := |lam| * R₁ + |mu| * R₂ with hMdef
  let X (j : Fin n) := x j / R₁
  let Y (j : Fin n) := y j / R₂
  let Ω (j : Fin n) := (lam * x j + mu * y j) / M
  have hXq (j) : |X j| ≤ q := by
    rw [show |X j| = |x j| / R₁ by simp [X, abs_div, abs_of_pos hR₁], div_le_iff₀ hR₁]
    exact hx j
  have hYq (j) : |Y j| ≤ q := by
    rw [show |Y j| = |y j| / R₂ by simp [Y, abs_div, abs_of_pos hR₂], div_le_iff₀ hR₂]
    exact hy j
  have hΩq (j) : |Ω j| ≤ q := by
    rw [show |Ω j| = |lam * x j + mu * y j| / M by simp [Ω, abs_div, abs_of_pos hM],
      div_le_iff₀ hM]
    calc |lam * x j + mu * y j| ≤ |lam * x j| + |mu * y j| := abs_add_le _ _
      _ = |lam| * |x j| + |mu| * |y j| := by rw [abs_mul, abs_mul]
      _ ≤ |lam| * (q * R₁) + |mu| * (q * R₂) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))
      _ = q * M := by rw [hMdef]; ring
  have hXΩ (j) : X j = M / (lam * R₁) * Ω j + -(mu * R₂ / (lam * R₁)) * Y j := by
    simp only [X, Y, Ω]
    field_simp
    ring
  let wt (p : ℕ × ℕ × ℕ) : ℕ := p.1 + p.2.1 + p.2.2 + if p.1 + p.2.1 < J then 0 else W
  let v (p : ℕ × ℕ × ℕ) (j : Fin n) : ℝ := X j ^ p.1 * Y j ^ p.2.1 * Ω j ^ p.2.2
  have hspan : ∀ T, T ≤ W → ∃ g : Fin (J * T) → Fin n → ℝ,
      ∀ p : ℕ × ℕ × ℕ, wt p < T → v p ∈ Submodule.span ℝ (Set.range g) := by
    intro T hT
    refine ⟨fun idx : Fin (J * T) => fun j =>
        Y j ^ ((finProdFinEquiv.symm idx).1 : ℕ) * Ω j ^ ((finProdFinEquiv.symm idx).2 : ℕ),
      fun p hp => ?_⟩
    have hpJ : p.1 + p.2.1 < J := by
      by_contra hcon
      simp only [wt] at hp
      split_ifs at hp
      omega
    have hpT : p.1 + p.2.1 + p.2.2 < T := by
      simp only [wt] at hp
      split_ifs at hp
      omega
    exact fiber_mode_mem_span X Y Ω hXΩ hpJ hpT
  -- Index each row's series by `κ := Fin J × Fin J × ℕ` (`(j₁, j₂, k)`)
  -- Coefficient is `0` whenever `j₁ > a i` or `j₂ > b i` (since `natDegree (feldmanPoly m) = m`)!
  let cf (i : Fin n) (idx : Fin J × Fin J × ℕ) : ℝ :=
    (((feldmanPoly (a i)).coeff idx.1.1 : ℚ) : ℝ) * R₁ ^ idx.1.1 *
      ((((feldmanPoly (b i)).coeff idx.2.1.1 : ℚ) : ℝ) * R₂ ^ idx.2.1.1) *
      ((c i * M) ^ idx.2.2 / idx.2.2.factorial)
  -- For `j₁ + j₂ < J`, `wt (j₁, j₂, k) = j₁ + j₂ + k`; if `j₁ + j₂ ≥ J`, `cf i (j₁, j₂, k) = 0`!
  -- To make `hu` hold unconditionally for all `idx`, map `(j₁, j₂, k)` with `j₁ + j₂ ≥ J` to `(0, 0, 0)`
  -- and set the mode vector to `0` when `j₁ + j₂ ≥ J` (or simply check `j₁ ≤ a i ∧ j₂ ≤ b i`)!
  let modeIdx (i : Fin n) (idx : Fin J × Fin J × ℕ) : ℕ × ℕ × ℕ :=
    if idx.1.1 ≤ a i ∧ idx.2.1.1 ≤ b i then (idx.1.1, idx.2.1.1, idx.2.2) else (0, 0, 0)
  let uvec (i : Fin n) (idx : Fin J × Fin J × ℕ) (j : Fin n) : ℝ :=
    if idx.1.1 ≤ a i ∧ idx.2.1.1 ≤ b i then X j ^ idx.1.1 * Y j ^ idx.2.1.1 * Ω j ^ idx.2.2 else 1
  have hu (i : Fin n) (idx : Fin J × Fin J × ℕ) (j : Fin n) :
      |uvec i idx j| ≤ q ^ wt (modeIdx i idx) := by
    simp only [uvec, modeIdx]
    split_ifs with hle
    · have hltJ : idx.1.1 + idx.2.1.1 < J := by have := hJ i; omega
      have hw : wt (idx.1.1, idx.2.1.1, idx.2.2) = idx.1.1 + idx.2.1.1 + idx.2.2 := by
        simp [wt, hltJ]
      rw [hw, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, pow_add, pow_add]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hXq j) _)
        (pow_le_pow_left₀ (abs_nonneg _) (hYq j) _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) (hΩq j) _) (by positivity) (by positivity)
    · have hJpos : 0 < J := by have := hJ i; omega
      have hw : wt (0, 0, 0) = 0 := by simp [wt, hJpos]
      rw [hw, pow_zero, abs_one]
  have hvu (i : Fin n) (idx : Fin J × Fin J × ℕ) : uvec i idx = v (modeIdx i idx) := by
    ext j
    simp only [uvec, modeIdx, v]
    split_ifs <;> simp
  have hexp (z : ℝ) : HasSum (fun k : ℕ => z ^ k / k.factorial) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hasSum_fin_prod_nat : ∀ {A : Type} [Fintype A] [DecidableEq A]
      {f : A → ℕ → ℝ} {a : A → ℝ}, (∀ x : A, HasSum (f x) (a x)) →
      HasSum (fun p : A × ℕ => f p.1 p.2) (∑ x : A, a x) := by
    intro A _ _ f a hf
    have h1 : ∀ x : A, HasSum (fun p : A × ℕ => if p.1 = x then f x p.2 else 0) (a x) := by
      intro x
      have hinj : Function.Injective (fun k : ℕ => (x, k)) := fun _ _ h => (Prod.mk.inj h).2
      refine (hinj.hasSum_iff ?_).mp ?_
      · rintro ⟨y, k⟩ hy
        have hne : y ≠ x := fun hxy => hy ⟨k, by rw [hxy]⟩
        simp [hne]
      · exact (hf x).congr_fun fun k => by simp
    have hsum := hasSum_sum (s := (Finset.univ : Finset A)) fun x _ => h1 x
    refine hsum.congr_fun fun p => ?_
    simp
  -- Helper: finite sum of `feldmanPoly m` over `Fin J` (for `m < J`)
  have hfeld_sum : ∀ (m : ℕ) (hm : m < J) (t : ℝ),
      ∑ j : Fin J, (((feldmanPoly m).coeff j.1 : ℚ) : ℝ) * t ^ j.1 = feldmanEval m t := by
    intro m hm t
    have hdeg : (feldmanPoly m).natDegree = m := feldmanPoly_natDegree m
    have h1 : feldmanEval m t = Polynomial.eval t ((feldmanPoly m).map (Rat.castHom ℝ)) := by
      rw [feldmanEval, Polynomial.eval_map, feldmanPoly, ← Polynomial.coe_eval₂RingHom,
        map_mul, map_prod, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, div_eq_inv_mul]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
        simp
    rw [h1, Polynomial.eval_eq_sum_range' (show ((feldmanPoly m).map (Rat.castHom ℝ)).natDegree < J by
      exact lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.coeff_map]
  have hcf_zero_of_not : ∀ (i : Fin n) (idx : Fin J × Fin J × ℕ),
      ¬ (idx.1.1 ≤ a i ∧ idx.2.1.1 ≤ b i) → cf i idx = 0 := by
    intro i idx hnot
    simp only [cf]
    by_cases h1 : idx.1.1 ≤ a i
    · have h2 : (feldmanPoly (b i)).natDegree < idx.2.1.1 := by
        rw [feldmanPoly_natDegree]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2]; simp
    · have h2 : (feldmanPoly (a i)).natDegree < idx.1.1 := by
        rw [feldmanPoly_natDegree]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2]; simp
  have hF (i j : Fin n) : HasSum (fun idx : Fin J × Fin J × ℕ => cf i idx * uvec i idx j)
      (feldmanEval (a i) (x j) * feldmanEval (b i) (y j) *
        Real.exp (c i * (lam * x j + mu * y j))) := by
    have haJ : a i < J := by have := hJ i; omega
    have hbJ : b i < J := by have := hJ i; omega
    have hprod_sum : HasSum (fun idx : Fin J × Fin J × ℕ =>
        ((((feldmanPoly (a i)).coeff idx.1.1 : ℚ) : ℝ) * x j ^ idx.1.1 *
          ((((feldmanPoly (b i)).coeff idx.2.1.1 : ℚ) : ℝ) * y j ^ idx.2.1.1)) *
          ((c i * (lam * x j + mu * y j)) ^ idx.2.2 / idx.2.2.factorial))
        ((∑ j₁ : Fin J, (((feldmanPoly (a i)).coeff j₁.1 : ℚ) : ℝ) * x j ^ j₁.1) *
          (∑ j₂ : Fin J, (((feldmanPoly (b i)).coeff j₂.1 : ℚ) : ℝ) * y j ^ j₂.1) *
          Real.exp (c i * (lam * x j + mu * y j))) := by
      have hterm : ∀ j₁ : Fin J, ∀ j₂ : Fin J,
          HasSum (fun k : ℕ =>
            ((((feldmanPoly (a i)).coeff j₁.1 : ℚ) : ℝ) * x j ^ j₁.1 *
              ((((feldmanPoly (b i)).coeff j₂.1 : ℚ) : ℝ) * y j ^ j₂.1)) *
              ((c i * (lam * x j + mu * y j)) ^ k / k.factorial))
            (((((feldmanPoly (a i)).coeff j₁.1 : ℚ) : ℝ) * x j ^ j₁.1 *
              ((((feldmanPoly (b i)).coeff j₂.1 : ℚ) : ℝ) * y j ^ j₂.1)) *
              Real.exp (c i * (lam * x j + mu * y j))) := fun j₁ j₂ =>
        (hexp (c i * (lam * x j + mu * y j))).mul_left _
      have hsum_all := hasSum_fin_prod_nat (A := Fin J × Fin J)
        (f := fun (p : Fin J × Fin J) (k : ℕ) =>
          ((((feldmanPoly (a i)).coeff p.1.1 : ℚ) : ℝ) * x j ^ p.1.1 *
            ((((feldmanPoly (b i)).coeff p.2.1 : ℚ) : ℝ) * y j ^ p.2.1)) *
            ((c i * (lam * x j + mu * y j)) ^ k / k.factorial))
        (a := fun p : Fin J × Fin J =>
          ((((feldmanPoly (a i)).coeff p.1.1 : ℚ) : ℝ) * x j ^ p.1.1 *
            ((((feldmanPoly (b i)).coeff p.2.1 : ℚ) : ℝ) * y j ^ p.2.1)) *
            Real.exp (c i * (lam * x j + mu * y j)))
        (fun p => hterm p.1 p.2)
      let eqv : Fin J × Fin J × ℕ ≃ (Fin J × Fin J) × ℕ :=
        { toFun := fun idx => ((idx.1, idx.2.1), idx.2.2)
          invFun := fun s => (s.1.1, s.1.2, s.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 := (eqv.hasSum_iff).mpr hsum_all
      have hsum_eq : ∑ p : Fin J × Fin J,
          ((((feldmanPoly (a i)).coeff p.1.1 : ℚ) : ℝ) * x j ^ p.1.1 *
            ((((feldmanPoly (b i)).coeff p.2.1 : ℚ) : ℝ) * y j ^ p.2.1)) *
            Real.exp (c i * (lam * x j + mu * y j)) =
          (∑ j₁ : Fin J, (((feldmanPoly (a i)).coeff j₁.1 : ℚ) : ℝ) * x j ^ j₁.1) *
            (∑ j₂ : Fin J, (((feldmanPoly (b i)).coeff j₂.1 : ℚ) : ℝ) * y j ^ j₂.1) *
            Real.exp (c i * (lam * x j + mu * y j)) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
      rw [hsum_eq] at h1
      exact h1
    rw [hfeld_sum (a i) haJ (x j), hfeld_sum (b i) hbJ (y j)] at hprod_sum
    refine hprod_sum.congr_fun fun idx => ?_
    by_cases hle : idx.1.1 ≤ a i ∧ idx.2.1.1 ≤ b i
    · simp only [cf, uvec, hle.1, hle.2, and_self, ↓reduceIte, X, Y, Ω, div_pow, mul_pow]
      field_simp
    · rw [hcf_zero_of_not i idx hle, zero_mul]
      by_cases h1 : idx.1.1 ≤ a i
      · have h2 : (feldmanPoly (b i)).natDegree < idx.2.1.1 := by
          rw [feldmanPoly_natDegree]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2]; simp
      · have h2 : (feldmanPoly (a i)).natDegree < idx.1.1 := by
          rw [feldmanPoly_natDegree]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2]; simp
  have hH (i : Fin n) : HasSum (fun idx : Fin J × Fin J × ℕ => |cf i idx|)
      (feldmanEval (a i) R₁ * feldmanEval (b i) R₂ * Real.exp (|c i| * M)) := by
    have haJ : a i < J := by have := hJ i; omega
    have hbJ : b i < J := by have := hJ i; omega
    have hterm : ∀ j₁ : Fin J, ∀ j₂ : Fin J,
        HasSum (fun k : ℕ =>
          ((((feldmanPoly (a i)).coeff j₁.1 : ℚ) : ℝ) * R₁ ^ j₁.1 *
            ((((feldmanPoly (b i)).coeff j₂.1 : ℚ) : ℝ) * R₂ ^ j₂.1)) *
            ((|c i| * M) ^ k / k.factorial))
          (((((feldmanPoly (a i)).coeff j₁.1 : ℚ) : ℝ) * R₁ ^ j₁.1 *
            ((((feldmanPoly (b i)).coeff j₂.1 : ℚ) : ℝ) * R₂ ^ j₂.1)) *
            Real.exp (|c i| * M)) := fun j₁ j₂ =>
      (hexp (|c i| * M)).mul_left _
    have hsum_all := hasSum_fin_prod_nat (A := Fin J × Fin J)
      (f := fun (p : Fin J × Fin J) (k : ℕ) =>
        ((((feldmanPoly (a i)).coeff p.1.1 : ℚ) : ℝ) * R₁ ^ p.1.1 *
          ((((feldmanPoly (b i)).coeff p.2.1 : ℚ) : ℝ) * R₂ ^ p.2.1)) *
          ((|c i| * M) ^ k / k.factorial))
      (a := fun p : Fin J × Fin J =>
        ((((feldmanPoly (a i)).coeff p.1.1 : ℚ) : ℝ) * R₁ ^ p.1.1 *
          ((((feldmanPoly (b i)).coeff p.2.1 : ℚ) : ℝ) * R₂ ^ p.2.1)) *
          Real.exp (|c i| * M))
      (fun p => hterm p.1 p.2)
    let eqv : Fin J × Fin J × ℕ ≃ (Fin J × Fin J) × ℕ :=
      { toFun := fun idx => ((idx.1, idx.2.1), idx.2.2)
        invFun := fun s => (s.1.1, s.1.2, s.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := (eqv.hasSum_iff).mpr hsum_all
    have hsum_eq : ∑ p : Fin J × Fin J,
        ((((feldmanPoly (a i)).coeff p.1.1 : ℚ) : ℝ) * R₁ ^ p.1.1 *
          ((((feldmanPoly (b i)).coeff p.2.1 : ℚ) : ℝ) * R₂ ^ p.2.1)) *
          Real.exp (|c i| * M) =
        feldmanEval (a i) R₁ * feldmanEval (b i) R₂ * Real.exp (|c i| * M) := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, hfeld_sum (a i) haJ R₁, hfeld_sum (b i) hbJ R₂]
    rw [hsum_eq] at h1
    refine h1.congr_fun fun idx => ?_
    have hc1 : (0 : ℝ) ≤ ((feldmanPoly (a i)).coeff idx.1.1 : ℚ) := by
      exact_mod_cast feldmanPoly_coeff_nonneg (a i) idx.1.1
    have hc2 : (0 : ℝ) ≤ ((feldmanPoly (b i)).coeff idx.2.1.1 : ℚ) := by
      exact_mod_cast feldmanPoly_coeff_nonneg (b i) idx.2.1.1
    simp only [cf, abs_mul, abs_div, abs_pow, abs_of_nonneg hc1, abs_of_nonneg hc2,
      abs_of_pos hR₁, abs_of_pos hR₂, abs_of_pos hM, Nat.abs_cast]
    rfl
  exact det_spanned_series_add_error_le (P := ℕ × ℕ × ℕ) (κ := Fin J × Fin J × ℕ)
    wt (fun T => J * T) v hspan cf modeIdx uvec
    (fun i => feldmanEval (a i) R₁ * feldmanEval (b i) R₂ * Real.exp (|c i| * M)) B
    (Matrix.of fun i j => feldmanEval (a i) (x j) * feldmanEval (b i) (y j) *
      Real.exp (c i * (lam * x j + mu * y j))) E
    hq.le hq' hB hu hvu hF hH hE

/-- **Liouville bound for the Feldman-normalized determinant.** Since `Δ(z; k) ∈ ℤ` for all
integers `z ∈ ℤ`, multiplying row `i` by `d ^ (R₂ * l_i)` still makes every entry integral
with ZERO extra factorial denominator! -/
theorem feldman_collatz_det_liouville {N R₂ k m d e : ℕ} (hd : 0 < d) (a b l r s t : Fin N → ℕ)
    (hs : ∀ c, s c ≤ R₂)
    (hnz : (feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det ≠ 0) :
    1 ≤ |(feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det| *
      (d : ℚ) ^ (R₂ * ∑ i, l i) := by
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have hbase := det_liouville_of_column_denominators
    (feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).transpose
    (fun i => d ^ (R₂ * l i)) (fun i => pow_pos hd _) ?_ (by rwa [Matrix.det_transpose])
  · rw [Matrix.det_transpose] at hbase
    have e1 : ∏ c : Fin N, (((d ^ (R₂ * l c) : ℕ) : ℚ)) = (d : ℚ) ^ (R₂ * ∑ i, l i) := by
      push_cast
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    rwa [e1] at hbase
  · intro c i
    obtain ⟨za, hza⟩ := feldman_eval_int_mem_int (a i) ((r c : ℤ) * m + (t c : ℤ) * k)
    obtain ⟨zb, hzb⟩ := feldman_eval_int_mem_int (b i) ((s c : ℤ) * m - (t c : ℤ))
    refine ⟨za * zb * ((3 : ℤ) ^ r c * (e : ℤ) ^ s c * 2 ^ t c) ^ l i *
        ((d : ℤ) ^ (R₂ - s c)) ^ l i, ?_⟩
    have hsplit : (d : ℚ) ^ (R₂ * l i) =
        ((d : ℚ) ^ s c) ^ l i * ((d : ℚ) ^ (R₂ - s c)) ^ l i := by
      rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' (hs c), pow_mul]
    have hY : ((3 : ℚ) ^ r c * ((e : ℚ) / d) ^ s c * 2 ^ t c) ^ l i * (d : ℚ) ^ (R₂ * l i) =
        ((3 : ℚ) ^ r c * (e : ℚ) ^ s c * 2 ^ t c) ^ l i * ((d : ℚ) ^ (R₂ - s c)) ^ l i := by
      rw [hsplit, ← mul_assoc, ← mul_pow, div_pow]
      congr 2
      field_simp
    simp only [Matrix.transpose_apply, feldmanThreeLogMatrix, Matrix.of_apply]
    have hza' : (feldmanPoly (a i)).eval ((r c : ℚ) * ((m : ℤ) : ℚ) - (t c : ℚ) * ((-(k : ℤ) : ℤ) : ℚ)) = (za : ℚ) := by
      rw [← hza]; congr 1; push_cast; ring
    have hzb' : (feldmanPoly (b i)).eval ((s c : ℚ) * ((m : ℤ) : ℚ) - (t c : ℚ) * ((1 : ℤ) : ℚ)) = (zb : ℚ) := by
      rw [← hzb]; congr 1; push_cast; ring
    rw [hza', hzb', mul_assoc, Nat.cast_pow, hY]
    push_cast
    ring

/-- **Nonvanishing Feldman minor from `ThreeLogZeroEstimate`.** Because the change of basis from
`{u^a v^b}` to `{Δ(u; a) Δ(v; b)}` is upper-triangular with nonzero diagonal `1 / (a! b!)`,
linear independence of monomial rows on `[0, R₁] × [0, R₂] × [0, R₃]` immediately gives a
nonvanishing square Feldman interpolation determinant. -/
theorem feldman_minor_grid {α₁ α₂ α₃ : ℚ} {b₁ b₂ b₃ : ℤ} {K₁ K₂ L R₁ R₂ R₃ : ℕ}
    (hz : ThreeLogZeroEstimate α₁ α₂ α₃ b₁ b₂ b₃ K₁ K₂ L R₁ R₂ R₃) :
    ∃ (φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L)
      (r s t : Fin (K₁ * (K₂ * L)) → ℕ),
      (∀ c, r c ≤ R₁) ∧ (∀ c, s c ≤ R₂) ∧ (∀ c, t c ≤ R₃) ∧
      (feldmanThreeLogMatrix α₁ α₂ α₃ b₁ b₂ b₃ (fun i => ((φ i).1 : ℕ)) (fun i => ((φ i).2.1 : ℕ))
        (fun i => ((φ i).2.2 : ℕ)) r s t).det ≠ 0 := by
  classical
  let A : Matrix (Fin K₁ × Fin K₂ × Fin L) (Fin (R₁ + 1) × Fin (R₂ + 1) × Fin (R₃ + 1)) ℚ :=
    Matrix.of fun i c =>
      (feldmanPoly (i.1 : ℕ)).eval (((c.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₁) *
      (feldmanPoly (i.2.1 : ℕ)).eval (((c.2.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₂) *
      (α₁ ^ (c.1 : ℕ) * α₂ ^ (c.2.1 : ℕ) * α₃ ^ (c.2.2 : ℕ)) ^ (i.2.2 : ℕ)
  have hind : LinearIndependent ℚ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Expand `Δ(u; a) = ∑_{j₁ < K₁} c_{a, j₁} u^{j₁}` and `Δ(v; b) = ∑_{j₂ < K₂} c_{b, j₂} v^{j₂}`
    let gMon : Fin K₁ × Fin K₂ × Fin L → ℚ := fun idx =>
      ∑ a : Fin K₁, ∑ b : Fin K₂,
        g (a, b, idx.2.2) * (feldmanPoly (a : ℕ)).coeff (idx.1 : ℕ) *
          (feldmanPoly (b : ℕ)).coeff (idx.2.1 : ℕ)
    have hmon0 : gMon = 0 := by
      refine hz gMon fun r s t => ?_
      have h0 := congrFun hg (r, s, t)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, A,
        Matrix.of_apply] at h0
      set u : ℚ := ((r : ℕ) : ℚ) * b₃ - (t : ℕ) * b₁
      set v : ℚ := ((s : ℕ) : ℚ) * b₃ - (t : ℕ) * b₂
      set Y : ℚ := α₁ ^ (r : ℕ) * α₂ ^ (s : ℕ) * α₃ ^ (t : ℕ)
      have hev1 : ∀ a : Fin K₁, (feldmanPoly (a : ℕ)).eval u =
          ∑ j₁ : Fin K₁, (feldmanPoly (a : ℕ)).coeff (j₁ : ℕ) * u ^ (j₁ : ℕ) := fun a => by
        rw [Polynomial.eval_eq_sum_range' (by rw [feldmanPoly_natDegree]; exact a.isLt),
          ← Fin.sum_univ_eq_sum_range]
      have hev2 : ∀ b : Fin K₂, (feldmanPoly (b : ℕ)).eval v =
          ∑ j₂ : Fin K₂, (feldmanPoly (b : ℕ)).coeff (j₂ : ℕ) * v ^ (j₂ : ℕ) := fun b => by
        rw [Polynomial.eval_eq_sum_range' (by rw [feldmanPoly_natDegree]; exact b.isLt),
          ← Fin.sum_univ_eq_sum_range]
      have hrew : ∑ i : Fin K₁ × Fin K₂ × Fin L,
          gMon i * (u ^ (i.1 : ℕ) * v ^ (i.2.1 : ℕ) * Y ^ (i.2.2 : ℕ)) =
          ∑ i : Fin K₁ × Fin K₂ × Fin L,
          g i * ((feldmanPoly (i.1 : ℕ)).eval u * (feldmanPoly (i.2.1 : ℕ)).eval v * Y ^ (i.2.2 : ℕ)) := by
        let T (a j₁ : Fin K₁) (b j₂ : Fin K₂) (l : Fin L) : ℚ :=
          g (a, b, l) * ((feldmanPoly (a : ℕ)).coeff (j₁ : ℕ) * u ^ (j₁ : ℕ)) *
            ((feldmanPoly (b : ℕ)).coeff (j₂ : ℕ) * v ^ (j₂ : ℕ)) * Y ^ (l : ℕ)
        let eL : Fin K₁ × Fin K₂ × Fin L ≃ Fin L × (Fin K₁ × Fin K₂) :=
          { toFun := fun x => (x.2.2, (x.1, x.2.1))
            invFun := fun y => (y.2.1, y.2.2, y.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eL.symm, ← Equiv.sum_comp eL.symm,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hL : ∑ p : Fin K₁ × Fin K₂,
            gMon (p.1, p.2, l) * (u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ) * Y ^ (l : ℕ)) =
            ∑ p : Fin K₁ × Fin K₂, ∑ q : Fin K₁ × Fin K₂, T q.1 p.1 q.2 p.2 l := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [gMon, Fintype.sum_prod_type, Finset.sum_mul, T]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hR : ∑ q : Fin K₁ × Fin K₂,
            g (q.1, q.2, l) * ((feldmanPoly (q.1 : ℕ)).eval u * (feldmanPoly (q.2 : ℕ)).eval v * Y ^ (l : ℕ)) =
            ∑ q : Fin K₁ × Fin K₂, ∑ p : Fin K₁ × Fin K₂, T q.1 p.1 q.2 p.2 l := by
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [hev1, hev2, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, T]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
        change ∑ p : Fin K₁ × Fin K₂,
            gMon (p.1, p.2, l) * (u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ) * Y ^ (l : ℕ)) =
          ∑ q : Fin K₁ × Fin K₂,
            g (q.1, q.2, l) * ((feldmanPoly (q.1 : ℕ)).eval u * (feldmanPoly (q.2 : ℕ)).eval v * Y ^ (l : ℕ))
        rw [hL, hR, Finset.sum_comm]
      rw [hrew]; exact h0
    -- Downward induction on `(K₁ - 1 - a) + (K₂ - 1 - b)`!
    have hvan : ∀ n : ℕ, ∀ (a : Fin K₁) (b : Fin K₂) (l : Fin L),
        (K₁ - 1 - (a : ℕ)) + (K₂ - 1 - (b : ℕ)) = n → g (a, b, l) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b l hsum
        have h0 := congrFun hmon0 (a, b, l)
        simp only [gMon, Pi.zero_apply] at h0
        have hsing : ∑ a' : Fin K₁, ∑ b' : Fin K₂,
            g (a', b', l) * (feldmanPoly (a' : ℕ)).coeff (a : ℕ) * (feldmanPoly (b' : ℕ)).coeff (b : ℕ) =
            g (a, b, l) * (feldmanPoly (a : ℕ)).coeff (a : ℕ) * (feldmanPoly (b : ℕ)).coeff (b : ℕ) := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · intro b' _ hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have hd : (feldmanPoly (b' : ℕ)).natDegree < (b : ℕ) := by
                  rw [feldmanPoly_natDegree]; exact hlt
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero]
              · have := ih ((K₁ - 1 - (a : ℕ)) + (K₂ - 1 - (b' : ℕ)))
                  (by have := b'.isLt; omega) a b' l rfl
                rw [this, zero_mul, zero_mul]
            · intro hnot; exact absurd (mem_univ b) hnot
          · intro a' _ hne
            refine Finset.sum_eq_zero fun b' _ => ?_
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have hd : (feldmanPoly (a' : ℕ)).natDegree < (a : ℕ) := by
                rw [feldmanPoly_natDegree]; exact hlt
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero, zero_mul]
            · rcases lt_or_ge (b' : ℕ) (b : ℕ) with hblt | hbge
              · have hd : (feldmanPoly (b' : ℕ)).natDegree < (b : ℕ) := by
                  rw [feldmanPoly_natDegree]; exact hblt
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero]
              · have := ih ((K₁ - 1 - (a' : ℕ)) + (K₂ - 1 - (b' : ℕ)))
                  (by have := a'.isLt; have := b'.isLt; omega) a' b' l rfl
                rw [this, zero_mul, zero_mul]
          · intro hnot; exact absurd (mem_univ a) hnot
        rw [hsing] at h0
        have hca : (feldmanPoly (a : ℕ)).coeff (a : ℕ) ≠ 0 := by
          have := feldmanPoly_leadingCoeff (a : ℕ)
          rw [Polynomial.leadingCoeff, feldmanPoly_natDegree] at this
          rw [this]; positivity
        have hcb : (feldmanPoly (b : ℕ)).coeff (b : ℕ) ≠ 0 := by
          have := feldmanPoly_leadingCoeff (b : ℕ)
          rw [Polynomial.leadingCoeff, feldmanPoly_natDegree] at this
          rw [this]; positivity
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hcb)).resolve_right hca
    rintro ⟨a, b, l⟩
    exact hvan _ a b l rfl
  obtain ⟨e, he⟩ :=
    Collatz.Theory.InterpolationDeterminantTwoLogs.exists_nonzero_column_minor A hind
  let φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  refine ⟨φ, fun c => (e (φ c)).1, fun c => (e (φ c)).2.1, fun c => (e (φ c)).2.2,
    fun c => Nat.lt_succ_iff.mp (e (φ c)).1.isLt, fun c => Nat.lt_succ_iff.mp (e (φ c)).2.1.isLt,
    fun c => Nat.lt_succ_iff.mp (e (φ c)).2.2.isLt, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self φ] at he
  exact he

/-- **Conditional Feldman-normalized three-logarithm lower bound from a nonvanishing minor.** -/
theorem three_log_collatz_feldman_of_det {N J h₀ R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hm : 0 < m)
    (a b l r s t : Fin N → ℕ) (hJ : ∀ i, a i + b i < J) (hl : ∀ i, l i ≤ 2 * h₀)
    (hr : ∀ c, r c ≤ R₁) (hs : ∀ c, s c ≤ R₂) (ht : ∀ c, t c ≤ R₃)
    {q Rad₁ Rad₂ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad₁ : 0 < Rad₁) (hRad₂ : 0 < Rad₂)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad₁) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad₂)
    (hnz : (feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det ≠ 0)
    (hbudget : (N.factorial : ℝ) * q ^ schwarzExponentFib J N W *
        (∏ i, (2 * (feldmanEval (a i) Rad₁ * feldmanEval (b i) Rad₂ *
          Real.exp (|(l i : ℝ) - h₀| *
            ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m))))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) * (d : ℝ) ^ (R₂ * ∑ i, l i) < 1) :
    q ^ W * m < 2 * h₀ * R₃ *
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  classical
  by_contra! h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hed : (0 : ℝ) < (e : ℝ) / d := div_pos heR hdR
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set Λ : ℝ := (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d with hΛ
  have hloged : Real.log ((e : ℝ) / d) = Real.log e - Real.log d :=
    Real.log_div heR.ne' hdR.ne'
  let lam : ℝ := Real.log 3 / m
  let mu : ℝ := Real.log ((e : ℝ) / d) / m
  let x (c : Fin N) : ℝ := (r c : ℝ) * m + t c * k
  let y (c : Fin N) : ℝ := (s c : ℝ) * m - t c
  let cc (i : Fin N) : ℝ := (l i : ℝ) - h₀
  let Yc (c : Fin N) : ℝ := (3 : ℝ) ^ r c * ((e : ℝ) / d) ^ s c * 2 ^ t c
  let w (i c : Fin N) : ℝ := cc i * t c * Λ / m
  set X₀ : ℝ := (Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m with hX₀def
  have hX₀ : |lam| * Rad₁ + |mu| * Rad₂ = X₀ := by
    simp only [lam, mu, hX₀def]
    rw [abs_div, abs_div, abs_of_pos hl3, abs_of_pos hmR]
    ring
  have hfeld_nonneg (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ feldmanEval m R := by
    rw [feldmanEval]
    exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
  have hfeld_abs_le (m : ℕ) {z R : ℝ} (hz : |z| ≤ R) : |feldmanEval m z| ≤ feldmanEval m R := by
    rw [feldmanEval, feldmanEval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m.factorial),
      Finset.abs_prod]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    calc |z + (j : ℝ)| ≤ |z| + |(j : ℝ)| := abs_add_le _ _
      _ = |z| + (j : ℝ) := by rw [Nat.abs_cast]
      _ ≤ R + (j : ℝ) := add_le_add hz le_rfl
  let B (i : Fin N) : ℝ := feldmanEval (a i) Rad₁ * feldmanEval (b i) Rad₂ * Real.exp (|cc i| * X₀)
  have hYpos (c) : 0 < Yc c := by positivity
  have hkey (i c : Fin N) : Yc c ^ l i =
      Yc c ^ h₀ * (Real.exp (cc i * (lam * x c + mu * y c)) * Real.exp (w i c)) := by
    have hlogY : Real.log (Yc c) = lam * x c + mu * y c + t c * Λ / m := by
      simp only [Yc, lam, mu, x, y]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        hΛ, hloged]
      field_simp
      ring
    have hpow (n : ℕ) : Yc c ^ n = Real.exp (n * Real.log (Yc c)) := by
      rw [Real.exp_nat_mul, Real.exp_log (hYpos c)]
    rw [hpow (l i), hpow h₀, ← Real.exp_add, ← Real.exp_add, hlogY]
    congr 1
    simp only [w, cc]
    field_simp
    ring
  have hqW : q ^ W ≤ 1 := pow_le_one₀ hq.le hq'
  have hxq (c) : |x c| ≤ q * Rad₁ := by
    have h1 : (r c : ℝ) ≤ R₁ := by exact_mod_cast hr c
    have h2 : (t c : ℝ) ≤ R₃ := by exact_mod_cast ht c
    have h3 : (0 : ℝ) ≤ x c := by positivity
    have h4 : x c ≤ R₁ * m + R₃ * k :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hmR.le)
        (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k))
    rw [abs_of_nonneg h3]
    linarith
  have hyq (c) : |y c| ≤ q * Rad₂ := by
    have h1 : (s c : ℝ) ≤ R₂ := by exact_mod_cast hs c
    have h2 : (t c : ℝ) ≤ R₃ := by exact_mod_cast ht c
    have h3 : (s c : ℝ) * m ≤ R₂ * m := mul_le_mul_of_nonneg_right h1 hmR.le
    have h4 : (0 : ℝ) ≤ (s c : ℝ) * m := by positivity
    have h5 : (0 : ℝ) ≤ t c := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ (R₂ : ℝ) * m := by positivity
    rw [abs_le]
    constructor <;> simp only [y] <;> linarith
  have hcc (i) : |cc i| ≤ h₀ := by
    have h1 : (l i : ℝ) ≤ 2 * h₀ := by exact_mod_cast hl i
    have h2 : (0 : ℝ) ≤ l i := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> simp only [cc] <;> linarith
  have hw (i c) : 2 * |w i c| ≤ q ^ W := by
    have ht' : (t c : ℝ) ≤ R₃ := by exact_mod_cast ht c
    have h1 : |cc i| * t c ≤ h₀ * R₃ := mul_le_mul (hcc i) ht' (by positivity) (by positivity)
    have h2 : |cc i| * t c * |Λ| ≤ h₀ * R₃ * |Λ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    change 2 * |cc i * t c * Λ / m| ≤ q ^ W
    rw [abs_div, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos hmR, ← mul_div_assoc,
      div_le_iff₀ hmR]
    linarith
  have hB (i) : 0 ≤ B i := mul_nonneg (mul_nonneg (hfeld_nonneg _ hRad₁.le) (hfeld_nonneg _ hRad₂.le))
    (Real.exp_pos _).le
  let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i c =>
    feldmanEval (a i) (x c) * feldmanEval (b i) (y c) *
      Real.exp (cc i * (lam * x c + mu * y c)) * (Real.exp (w i c) - 1)
  have hE (i c) : |E i c| ≤ B i * q ^ W := by
    have hx1 : |x c| ≤ Rad₁ := (hxq c).trans (mul_le_of_le_one_left hRad₁.le hq')
    have hy1 : |y c| ≤ Rad₂ := (hyq c).trans (mul_le_of_le_one_left hRad₂.le hq')
    have hv' : |w i c| ≤ 1 := by linarith [hw i c, abs_nonneg (w i c)]
    have he' : |Real.exp (w i c) - 1| ≤ q ^ W := (Real.abs_exp_sub_one_le hv').trans (hw i c)
    have harg : cc i * (lam * x c + mu * y c) ≤ |cc i| * X₀ := by
      rw [← hX₀]
      calc cc i * (lam * x c + mu * y c) ≤ |cc i * (lam * x c + mu * y c)| := le_abs_self _
        _ = |cc i| * |lam * x c + mu * y c| := abs_mul _ _
        _ ≤ |cc i| * (|lam| * Rad₁ + |mu| * Rad₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |lam * x c + mu * y c| ≤ |lam * x c| + |mu * y c| := abs_add_le _ _
            _ = |lam| * |x c| + |mu| * |y c| := by rw [abs_mul, abs_mul]
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
    change |feldmanEval (a i) (x c) * feldmanEval (b i) (y c) *
      Real.exp (cc i * (lam * x c + mu * y c)) * (Real.exp (w i c) - 1)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hfeld_abs_le _ hx1) (hfeld_abs_le _ hy1)
      (abs_nonneg _) (hfeld_nonneg _ hRad₁.le)) (Real.exp_le_exp.mpr harg)
      (Real.exp_pos _).le (mul_nonneg (hfeld_nonneg _ hRad₁.le) (hfeld_nonneg _ hRad₂.le)))
      he' (abs_nonneg _) (hB i)
  have heval := det_exp_feldman_fibered_add_error_le (W := W) (J := J) a b hJ cc B
    (lam := lam) (mu := mu) (div_ne_zero hl3.ne' hmR.ne') x y E hq hq' hRad₁ hRad₂ hxq hyq hB hE
  rw [hX₀] at heval
  have hentry (i c) : (((feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2
      (-(k : ℤ)) 1 m a b l r s t) i c : ℚ) : ℝ) =
      Yc c ^ h₀ * (feldmanEval (a i) (x c) * feldmanEval (b i) (y c) *
        Real.exp (cc i * (lam * x c + mu * y c)) + E i c) := by
    have h1 : (((feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t) i c : ℚ) : ℝ) =
        feldmanEval (a i) (x c) * feldmanEval (b i) (y c) * Yc c ^ l i := by
      simp only [feldmanThreeLogMatrix, Matrix.of_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_ofNat, feldmanPoly_eval_cast, feldmanEval]
      congr 2
      · congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp only [x]; push_cast; ring
      · congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp only [y]; push_cast; ring
    rw [h1, hkey i c]
    change _ = Yc c ^ h₀ * (_ + feldmanEval (a i) (x c) * feldmanEval (b i) (y c) *
      Real.exp (cc i * (lam * x c + mu * y c)) * (Real.exp (w i c) - 1))
    ring
  have hdet : (((feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det : ℚ) : ℝ) =
      (∏ c, Yc c ^ h₀) * (Matrix.of fun i c =>
      feldmanEval (a i) (x c) * feldmanEval (b i) (y c) *
        Real.exp (cc i * (lam * x c + mu * y c)) + E i c).det := by
    rw [← Matrix.det_mul_row]
    have hmap : (((feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det : ℚ) : ℝ) =
        ((feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).map
        (Rat.castHom ℝ)).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [hmap]
    congr 1
    ext i c
    exact hentry i c
  have hliou : (1 : ℝ) ≤
      |(((feldmanThreeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det : ℚ) : ℝ)| *
      (d : ℝ) ^ (R₂ * ∑ i, l i) := by
    exact_mod_cast feldman_collatz_det_liouville (k := k) (m := m) (e := e) hd a b l r s t hs hnz
  have hY (c) : Yc c ^ h₀ ≤ ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ h₀ := by
    apply pow_le_pow_left₀ (hYpos c).le
    have h1 : (3 : ℝ) ^ r c ≤ 3 ^ R₁ := pow_le_pow_right₀ (by norm_num) (hr c)
    have h3 : (2 : ℝ) ^ t c ≤ 2 ^ R₃ := pow_le_pow_right₀ (by norm_num) (ht c)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h2 : ((e : ℝ) / d) ^ s c ≤ (e : ℝ) ^ R₂ :=
      (pow_le_pow_left₀ hed.le (div_le_self heR.le hd1) _).trans (pow_le_pow_right₀ he1 (hs c))
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
      (by positivity)
  have hYprod : ∏ c, Yc c ^ h₀ ≤ ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) := by
    calc ∏ c, Yc c ^ h₀ ≤ ∏ _c : Fin N, ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ h₀ :=
          Finset.prod_le_prod₀ (fun c _ => (pow_pos (hYpos c) _).le) (fun c _ => hY c)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hYprod0 : (0 : ℝ) ≤ ∏ c, Yc c ^ h₀ :=
    Finset.prod_nonneg fun c _ => (pow_pos (hYpos c) _).le
  have hrow : ∏ i, (feldmanEval (a i) Rad₁ * feldmanEval (b i) Rad₂ * Real.exp (|cc i| * X₀) + B i) =
      ∏ i, (2 * (feldmanEval (a i) Rad₁ * feldmanEval (b i) Rad₂ * Real.exp (|(l i : ℝ) - h₀| * X₀))) :=
    Finset.prod_congr rfl fun i _ => by simp only [B, cc]; ring
  rw [hrow] at heval
  rw [hdet, abs_mul, abs_of_nonneg hYprod0] at hliou
  have hD0 : (0 : ℝ) ≤ (d : ℝ) ^ (R₂ * ∑ i, l i) := by positivity
  have hfin := hliou.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hYprod heval (abs_nonneg _) (by positivity)) hD0)
  have hreorder : ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) *
      ((N.factorial : ℝ) * q ^ schwarzExponentFib J N W *
        ∏ i, (2 * (feldmanEval (a i) Rad₁ * feldmanEval (b i) Rad₂ * Real.exp (|(l i : ℝ) - h₀| * X₀)))) *
      (d : ℝ) ^ (R₂ * ∑ i, l i) =
      (N.factorial : ℝ) * q ^ schwarzExponentFib J N W *
        (∏ i, (2 * (feldmanEval (a i) Rad₁ * feldmanEval (b i) Rad₂ * Real.exp (|(l i : ℝ) - h₀| * X₀)))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) * (d : ℝ) ^ (R₂ * ∑ i, l i) := by
    ring
  rw [hreorder] at hfin
  exact absurd hbudget (not_lt.mpr hfin)

/-- **Feldman-normalized three-logarithm lower bound from `ThreeLogZeroEstimate`.**
Applies `feldman_majorant_bound` (`Δ(R; a) ≤ (2 (R + K) / K)^a · exp(K / 2)`) across all
`N = K² · (2 h₀)` grid rows, completely cancelling `a! b!` and eliminating T17's `p` penalty. -/
theorem three_log_collatz_feldman_of_zero_estimate {K h₀ J R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hm : 0 < m) (hK : 1 ≤ K) (hJ : K + K ≤ J + 1)
    {q Rad₁ Rad₂ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad₁ : 0 < Rad₁) (hRad₂ : 0 < Rad₂)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad₁) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad₂)
    (hz : ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K K (2 * h₀) R₁ R₂ R₃)
    (hbudget : ((K * (K * (2 * h₀))).factorial : ℝ) *
        q ^ schwarzExponentFib J (K * (K * (2 * h₀))) W *
        (2 ^ (K * (K * (2 * h₀))) *
          (2 * (Rad₁ + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
          (2 * (Rad₂ + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
          Real.exp ((K : ℝ) * (K * (K * (2 * h₀)))) *
          Real.exp (((K * K * h₀ ^ 2 : ℕ) : ℝ) *
            ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (K * (K * (2 * h₀)))) *
        (d : ℝ) ^ (R₂ * (K * K * (2 * h₀).choose 2)) < 1) :
    q ^ W * m < 2 * h₀ * R₃ *
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  obtain ⟨φ, r, s, t, hr, hs, ht, hnz⟩ := feldman_minor_grid hz
  refine three_log_collatz_feldman_of_det (J := J) (h₀ := h₀) (W := W) hd he hm
    (fun i => ((φ i).1 : ℕ)) (fun i => ((φ i).2.1 : ℕ)) (fun i => ((φ i).2.2 : ℕ)) r s t
    (fun i => by have := (φ i).1.isLt; have := (φ i).2.1.isLt; omega)
    (fun i => (φ i).2.2.isLt.le) hr hs ht hq hq' hRad₁ hRad₂ hu hv hnz ?_
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hfeld_nonneg (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ feldmanEval m R := by
    rw [feldmanEval]
    exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
  have hprod_le :
      ∏ i, (2 * (feldmanEval ((φ i).1 : ℕ) Rad₁ * feldmanEval ((φ i).2.1 : ℕ) Rad₂ *
        Real.exp (|(((φ i).2.2 : ℕ) : ℝ) - h₀| *
          ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)))) ≤
      2 ^ (K * (K * (2 * h₀))) *
        (2 * (Rad₁ + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
        (2 * (Rad₂ + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
        Real.exp ((K : ℝ) * (K * (K * (2 * h₀)))) *
        Real.exp (((K * K * h₀ ^ 2 : ℕ) : ℝ) *
          ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)) := by
    calc ∏ i, (2 * (feldmanEval ((φ i).1 : ℕ) Rad₁ * feldmanEval ((φ i).2.1 : ℕ) Rad₂ *
            Real.exp (|(((φ i).2.2 : ℕ) : ℝ) - h₀| *
              ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m))))
        ≤ ∏ i, (2 * (((2 * (Rad₁ + K) / K) ^ ((φ i).1 : ℕ) * Real.exp ((K : ℝ) / 2)) *
            ((2 * (Rad₂ + K) / K) ^ ((φ i).2.1 : ℕ) * Real.exp ((K : ℝ) / 2)) *
            Real.exp (|(((φ i).2.2 : ℕ) : ℝ) - h₀| *
              ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)))) := by
          refine Finset.prod_le_prod₀ (fun i _ => by
            exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hfeld_nonneg _ hRad₁.le)
              (hfeld_nonneg _ hRad₂.le)) (Real.exp_pos _).le)) fun i _ => ?_
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul (feldman_majorant_bound (φ i).1.isLt.le hK hRad₁.le)
              (feldman_majorant_bound (φ i).2.1.isLt.le hK hRad₂.le)
              (hfeld_nonneg _ hRad₂.le) (by positivity))
            (Real.exp_pos _).le) (by norm_num)
      _ = ∏ i, (2 * (2 * (Rad₁ + K) / K) ^ ((φ i).1 : ℕ) * (2 * (Rad₂ + K) / K) ^ ((φ i).2.1 : ℕ) *
            Real.exp (K : ℝ) *
            Real.exp (|(((φ i).2.2 : ℕ) : ℝ) - h₀| *
              ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have heK : Real.exp ((K : ℝ) / 2) * Real.exp ((K : ℝ) / 2) = Real.exp (K : ℝ) := by
            rw [← Real.exp_add]; congr 1; ring
          calc 2 * ((2 * (Rad₁ + K) / K) ^ ((φ i).1 : ℕ) * Real.exp ((K : ℝ) / 2) *
                ((2 * (Rad₂ + K) / K) ^ ((φ i).2.1 : ℕ) * Real.exp ((K : ℝ) / 2)) *
                Real.exp (|(((φ i).2.2 : ℕ) : ℝ) - h₀| *
                  ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)))
              = 2 * (2 * (Rad₁ + K) / K) ^ ((φ i).1 : ℕ) * (2 * (Rad₂ + K) / K) ^ ((φ i).2.1 : ℕ) *
                (Real.exp ((K : ℝ) / 2) * Real.exp ((K : ℝ) / 2)) *
                Real.exp (|(((φ i).2.2 : ℕ) : ℝ) - h₀| *
                  ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)) := by ring
            _ = _ := by rw [heK]
      _ = 2 ^ (K * (K * (2 * h₀))) *
            (2 * (Rad₁ + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
            (2 * (Rad₂ + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
            Real.exp ((K : ℝ) * (K * (K * (2 * h₀)))) *
            Real.exp (((K * K * h₀ ^ 2 : ℕ) : ℝ) *
              ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
            ← Real.exp_nat_mul, ← Real.exp_sum, ← Finset.sum_mul, sum_grid_fst, sum_grid_snd,
            sum_grid_centered]
          congr 1
          congr 1
          rw [mul_comm (K : ℝ)]
          push_cast
          rfl
  rw [sum_grid_thd]
  refine lt_of_le_of_lt ?_ hbudget
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)) (by positivity)

set_option maxHeartbeats 400000 in
/-- **The Feldman-normalized analytic budget in exact 17-scaled bit form.**
With `K₁ = K₂ = K`, `L = 2 h₀`, `J = 2 K`, `W = K h₀`, `q = 1 / 8`,
`Rad₁ = 8 m (R₁ + 2 (R₃ / 3))`, `Rad₂ = 8 m (R₂ + 1)`:
using `4 e² < 30`, `e² < 8 = 2³`, `3¹⁷ ≤ 2²⁷`, and the Feldman cancellation condition
`30 · 64 · (R₁ + 2 (R₃ / 3) + 1) · (R₂ + 2) ≤ 4 K²`, the full budget `< 1` follows from
`17 · (2n + 8 + (2n + 2)(K - 1) + h₀ (2 R₃ + H (12 R₂ + 8))) + 27 h₀ (10 R₁ + 16 (R₃ / 3)) < 17 · (3 K h₀)`. -/
theorem feldman_budget {d e m n H K h₀ R₁ R₂ R₃ : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hm0 : 0 < m) (hmn : m ≤ 2 ^ n) (hK : 1 ≤ K)
    (hh : 1 ≤ h₀) (hKm : K ≤ m) (hN : K * (K * (2 * h₀)) ≤ 2 ^ n)
    (hRad : 30 * 64 * (R₁ + 2 * (R₃ / 3) + 1) * (R₂ + 2) ≤ 4 * K ^ 2)
    (hlt : 17 * (2 * n + 8 + (2 * n + 2) * (K - 1) + h₀ * (2 * R₃ + H * (12 * R₂ + 8))) +
      27 * (h₀ * (10 * R₁ + 16 * (R₃ / 3))) < 17 * (3 * (K * h₀))) :
    ((K * (K * (2 * h₀))).factorial : ℝ) *
        (1 / 8) ^ schwarzExponentFib (2 * K) (K * (K * (2 * h₀))) (K * h₀) *
        (2 ^ (K * (K * (2 * h₀))) *
          (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
          (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + K) / K) ^ (K * (2 * h₀) * K.choose 2) *
          Real.exp ((K : ℝ) * (K * (K * (2 * h₀)))) *
          Real.exp (((K * K * h₀ ^ 2 : ℕ) : ℝ) *
            ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ)) +
              |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (K * (K * (2 * h₀)))) *
        (d : ℝ) ^ (R₂ * (K * K * (2 * h₀).choose 2)) < 1 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hlt
  obtain ⟨W', hW'⟩ : ∃ W', (K' + 1) * h₀ = W' + 1 :=
    ⟨(K' + 1) * h₀ - 1, by have := Nat.mul_pos (Nat.succ_pos K') hh; omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (K' + 1) * (W' + 1) := ⟨_, rfl⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmle : (m : ℝ) ≤ 2 ^ n := by exact_mod_cast hmn
  have hKpos : (0 : ℝ) < ((K' + 1 : ℕ) : ℝ) := by positivity
  have hKmR : ((K' + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hKm
  -- Shapes of the exponents
  have eN : (K' + 1) * ((K' + 1) * (2 * h₀)) = 2 * M := by rw [hM, ← hW']; ring
  have eS : schwarzExponentFib (2 * (K' + 1)) ((K' + 1) * ((K' + 1) * (2 * h₀)))
      ((K' + 1) * h₀) = M * W' := by
    rw [show (K' + 1) * ((K' + 1) * (2 * h₀)) = 2 * (K' + 1) * ((K' + 1) * h₀) by ring, hW',
      schwarzExponentFib_balanced, hM]
  have eC : (K' + 1) * (2 * h₀) * (K' + 1).choose 2 = M * K' := by
    have h2 := two_mul_choose_two (K' + 1)
    rw [Nat.add_sub_cancel] at h2
    calc (K' + 1) * (2 * h₀) * (K' + 1).choose 2
        = (K' + 1) * h₀ * (2 * (K' + 1).choose 2) := by ring
      _ = (W' + 1) * ((K' + 1) * K') := by rw [h2, hW']
      _ = M * K' := by rw [hM]; ring
  have eE : (K' + 1) * (K' + 1) * h₀ ^ 2 = M * h₀ := by rw [hM, ← hW']; ring
  have eD : (K' + 1) * (K' + 1) * (2 * h₀).choose 2 ≤ 2 * (M * h₀) := by
    have h2 := two_mul_choose_two (2 * h₀)
    have h4 : 2 * h₀ * (2 * h₀ - 1) ≤ 2 * (2 * h₀ * h₀) := by
      calc 2 * h₀ * (2 * h₀ - 1) ≤ 2 * h₀ * (2 * h₀) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * (2 * h₀ * h₀) := by ring
    have h3 : (2 * h₀).choose 2 ≤ 2 * h₀ * h₀ := by omega
    calc (K' + 1) * (K' + 1) * (2 * h₀).choose 2
        ≤ (K' + 1) * (K' + 1) * (2 * h₀ * h₀) := Nat.mul_le_mul_left _ h3
      _ = 2 * (M * h₀) := by rw [hM, ← hW']; ring
  rw [eN] at hN
  rw [eS, eN, eC, eE]
  -- Bounds on `e^2`
  have he1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2_lt8 : (Real.exp 1) ^ 2 < 8 := by
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 := by gcongr
      _ < 8 := by norm_num
  have h4e2_lt30 : 4 * (Real.exp 1) ^ 2 < 30 := by
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc 4 * (Real.exp 1) ^ 2 < 4 * (272 / 100 : ℝ) ^ 2 := by gcongr
      _ < 30 := by norm_num
  -- Split `exp((K' + 1) * (2 M)) = (exp 1 ^ 2) ^ (M * K') * (exp 1 ^ 2) ^ M`
  have hexpK : Real.exp (((K' + 1 : ℕ) : ℝ) * ((2 * M : ℕ) : ℝ)) =
      ((Real.exp 1) ^ 2) ^ (M * K') * ((Real.exp 1) ^ 2) ^ M := by
    have h1 : ((K' + 1 : ℕ) : ℝ) * ((2 * M : ℕ) : ℝ) =
        (((2 * (M * K') + 2 * M : ℕ) : ℝ)) * 1 := by push_cast; ring
    rw [h1, Real.exp_nat_mul, pow_add, pow_mul (Real.exp 1) 2 (M * K'), pow_mul (Real.exp 1) 2 M]
  -- Core Feldman radii product bound: `(2 (Rad₁ + K) / K) * (2 (Rad₂ + K) / K) * e² ≤ 2^(2n + 2)`!
  have hRR : (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) *
      (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) *
      (Real.exp 1) ^ 2 ≤ 2 ^ (2 * n + 2) := by
    have h1 : 8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ) ≤
        8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) + 1 : ℕ) : ℝ) := by
      push_cast at hKmR ⊢; linarith
    have h2 : 8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ) ≤
        8 * (m : ℝ) * ((R₂ + 2 : ℕ) : ℝ) := by
      push_cast at hKmR ⊢; linarith
    have hRadR : (30 : ℝ) * 64 * ((R₁ + 2 * (R₃ / 3) + 1 : ℕ) : ℝ) * ((R₂ + 2 : ℕ) : ℝ) ≤
        4 * (((K' + 1 : ℕ) : ℝ) ^ 2) := by exact_mod_cast hRad
    have hm2 : (m : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ hmR.le hmle 2
    calc (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) *
          (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) *
          (Real.exp 1) ^ 2
        ≤ (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) *
          (2 * (8 * (m : ℝ) * ((R₂ + 2 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) *
          (Real.exp 1) ^ 2 := by
          gcongr
      _ = (4 * (Real.exp 1) ^ 2) * (64 * ((R₁ + 2 * (R₃ / 3) + 1 : ℕ) : ℝ) * ((R₂ + 2 : ℕ) : ℝ)) *
          (m : ℝ) ^ 2 / (((K' + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ 30 * (64 * ((R₁ + 2 * (R₃ / 3) + 1 : ℕ) : ℝ) * ((R₂ + 2 : ℕ) : ℝ)) *
          (m : ℝ) ^ 2 / (((K' + 1 : ℕ) : ℝ) ^ 2) := by
          gcongr
      _ = (30 * 64 * ((R₁ + 2 * (R₃ / 3) + 1 : ℕ) : ℝ) * ((R₂ + 2 : ℕ) : ℝ)) *
          (m : ℝ) ^ 2 / (((K' + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ (4 * (((K' + 1 : ℕ) : ℝ) ^ 2)) * (m : ℝ) ^ 2 / (((K' + 1 : ℕ) : ℝ) ^ 2) := by
          gcongr
      _ = 4 * (m : ℝ) ^ 2 := by field_simp
      _ ≤ 4 * (2 ^ n) ^ 2 := by gcongr
      _ = 2 ^ (2 * n + 2) := by rw [pow_add, pow_mul']; norm_num; ring
  have hRadPow :
      (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
      (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
      ((Real.exp 1) ^ 2) ^ (M * K') ≤ 2 ^ ((2 * n + 2) * (M * K')) := by
    rw [← mul_pow, ← mul_pow, pow_mul (2 : ℝ) (2 * n + 2)]
    exact pow_le_pow_left₀ (by positivity) hRR _
  have he2M : ((Real.exp 1) ^ 2) ^ M ≤ 2 ^ (3 * M) := by
    rw [pow_mul (2 : ℝ) 3]
    exact pow_le_pow_left₀ (by positivity) (by linarith : (Real.exp 1) ^ 2 ≤ 2 ^ 3) M
  have hA : ((2 * M).factorial : ℝ) ≤ 2 ^ (n * (2 * M)) := by
    have h1 : (2 * M).factorial ≤ 2 ^ (n * (2 * M)) := by
      rw [pow_mul]
      exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hN _)
    exact_mod_cast h1
  have hExp : Real.exp (((M * h₀ : ℕ) : ℝ) *
      ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ)) +
        |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m)) ≤
      3 ^ (8 * (M * h₀ * (R₁ + 2 * (R₃ / 3)))) * 2 ^ (H * (8 * (M * h₀ * (R₂ + 1)))) := by
    have harg : ((M * h₀ : ℕ) : ℝ) *
        ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ)) +
          |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m) =
        ((8 * (M * h₀ * (R₁ + 2 * (R₃ / 3))) : ℕ) : ℝ) * Real.log 3 +
          ((8 * (M * h₀ * (R₂ + 1)) : ℕ) : ℝ) * |Real.log ((e : ℝ) / d)| := by
      push_cast
      field_simp
    rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_mul (2 : ℝ) H]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_abs_log_div_le hd he hdH heH) _
  have hCol : ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (2 * M)) ≤
      3 ^ (R₁ * (h₀ * (2 * M))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M))) := by
    have he2 : (e : ℝ) ≤ 2 ^ H := by exact_mod_cast heH
    have h1 : (3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃ ≤ 3 ^ R₁ * 2 ^ (H * R₂ + R₃) := by
      rw [pow_add, pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) he2 _) (by positivity)) (by positivity)
    calc ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (2 * M))
        ≤ (3 ^ R₁ * 2 ^ (H * R₂ + R₃)) ^ (h₀ * (2 * M)) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = 3 ^ (R₁ * (h₀ * (2 * M))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M))) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
  have hD : (d : ℝ) ^ (R₂ * ((K' + 1) * (K' + 1) * (2 * h₀).choose 2)) ≤
      2 ^ (H * (R₂ * (2 * (M * h₀)))) := by
    have hd2 : (d : ℝ) ≤ 2 ^ H := by exact_mod_cast hdH
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc (d : ℝ) ^ (R₂ * ((K' + 1) * (K' + 1) * (2 * h₀).choose 2))
        ≤ (d : ℝ) ^ (R₂ * (2 * (M * h₀))) :=
          pow_le_pow_right₀ hd1 (Nat.mul_le_mul_left _ eD)
      _ ≤ (2 ^ H) ^ (R₂ * (2 * (M * h₀))) := pow_le_pow_left₀ (by positivity) hd2 _
      _ = 2 ^ (H * (R₂ * (2 * (M * h₀)))) := by rw [← pow_mul]
  -- Combine all powers of `2` and `3`
  set A2 : ℕ := n * (2 * M) + 2 * M + 3 * M + (2 * n + 2) * (M * K') +
      H * (8 * (M * h₀ * (R₂ + 1))) + (H * R₂ + R₃) * (h₀ * (2 * M)) +
      H * (R₂ * (2 * (M * h₀)))
  set A3 : ℕ := 8 * (M * h₀ * (R₁ + 2 * (R₃ / 3))) + R₁ * (h₀ * (2 * M))
  have hLHS_le :
      ((2 * M).factorial : ℝ) * (1 / 8) ^ (M * W') *
        (2 ^ (2 * M) *
          (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
          (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
          Real.exp (((K' + 1 : ℕ) : ℝ) * ((2 * M : ℕ) : ℝ)) *
          Real.exp (((M * h₀ : ℕ) : ℝ) *
            ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ)) +
              |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (2 * M)) *
        (d : ℝ) ^ (R₂ * ((K' + 1) * (K' + 1) * (2 * h₀).choose 2)) ≤
      (2 : ℝ) ^ A2 * (3 : ℝ) ^ A3 * (1 / 2 : ℝ) ^ (3 * (M * W')) := by
    have h8 : ((1 : ℝ) / 8) ^ (M * W') = (1 / 2) ^ (3 * (M * W')) := by
      rw [pow_mul (1 / 2 : ℝ) 3]; norm_num
    have hmid : 2 ^ (2 * M) *
        (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
        (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
        Real.exp (((K' + 1 : ℕ) : ℝ) * ((2 * M : ℕ) : ℝ)) *
        Real.exp (((M * h₀ : ℕ) : ℝ) *
          ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ)) +
            |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m)) ≤
        2 ^ (2 * M) * 2 ^ (3 * M) * 2 ^ ((2 * n + 2) * (M * K')) *
          (3 ^ (8 * (M * h₀ * (R₁ + 2 * (R₃ / 3)))) * 2 ^ (H * (8 * (M * h₀ * (R₂ + 1))))) := by
      rw [hexpK]
      have hre : 2 ^ (2 * M) *
          (2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
          (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
          (((Real.exp 1) ^ 2) ^ (M * K') * ((Real.exp 1) ^ 2) ^ M) =
          2 ^ (2 * M) * ((Real.exp 1) ^ 2) ^ M *
          ((2 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
           (2 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) + ((K' + 1 : ℕ) : ℝ)) / ((K' + 1 : ℕ) : ℝ)) ^ (M * K') *
           ((Real.exp 1) ^ 2) ^ (M * K')) := by ring
      rw [hre]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he2M (by positivity)) hRadPow
        (by positivity) (by positivity)) hExp (Real.exp_pos _).le (by positivity)
    calc _ ≤ 2 ^ (n * (2 * M)) * (1 / 8) ^ (M * W') *
          (2 ^ (2 * M) * 2 ^ (3 * M) * 2 ^ ((2 * n + 2) * (M * K')) *
            (3 ^ (8 * (M * h₀ * (R₁ + 2 * (R₃ / 3)))) * 2 ^ (H * (8 * (M * h₀ * (R₂ + 1)))))) *
          (3 ^ (R₁ * (h₀ * (2 * M))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M)))) *
          2 ^ (H * (R₂ * (2 * (M * h₀)))) :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hA (by positivity)) hmid
            (by positivity) (by positivity)) hCol (by positivity) (by positivity)) hD
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ A2 * (3 : ℝ) ^ A3 * (1 / 2 : ℝ) ^ (3 * (M * W')) := by
          rw [h8]
          simp only [A2, A3, pow_add]
          ring
  -- Raise `(2^A2 * 3^A3 * (1/2)^(3 M W'))` to the 17th power and apply `3^17 ≤ 2^27`!
  have h17 : ((2 : ℝ) ^ A2 * (3 : ℝ) ^ A3 * (1 / 2 : ℝ) ^ (3 * (M * W'))) ^ 17 < 1 := by
    have hM0 : 0 < M := by rw [hM]; positivity
    have h3pow : ((3 : ℝ) ^ A3) ^ 17 ≤ (2 : ℝ) ^ (27 * A3) := by
      rw [← pow_mul, mul_comm A3 17, pow_mul (3 : ℝ) 17, pow_mul (2 : ℝ) 27]
      exact pow_le_pow_left₀ (by positivity) (by norm_num : (3 : ℝ) ^ 17 ≤ 2 ^ 27) A3
    have hXY : 17 * A2 + 27 * A3 < 17 * (3 * (M * W')) := by
      have h1 := Nat.mul_lt_mul_of_pos_left hlt hM0
      rw [hW'] at h1
      have eA2 : A2 + 3 * M = M * (2 * n + 8 + (2 * n + 2) * K' + h₀ * (2 * R₃ + H * (12 * R₂ + 8))) := by
        simp only [A2]; ring
      have eA3 : A3 = M * (h₀ * (10 * R₁ + 16 * (R₃ / 3))) := by
        simp only [A3]; ring
      have eR : M * (17 * (3 * (W' + 1))) = 17 * (3 * (M * W')) + 17 * (3 * M) := by ring
      have eL : M * (17 * (2 * n + 8 + (2 * n + 2) * K' + h₀ * (2 * R₃ + H * (12 * R₂ + 8))) +
          27 * (h₀ * (10 * R₁ + 16 * (R₃ / 3)))) =
          17 * A2 + 27 * A3 + 17 * (3 * M) := by
        calc _ = 17 * (M * (2 * n + 8 + (2 * n + 2) * K' + h₀ * (2 * R₃ + H * (12 * R₂ + 8)))) +
              27 * (M * (h₀ * (10 * R₁ + 16 * (R₃ / 3)))) := by ring
          _ = 17 * (A2 + 3 * M) + 27 * A3 := by rw [← eA2, ← eA3]
          _ = 17 * A2 + 27 * A3 + 17 * (3 * M) := by ring
      omega
    calc ((2 : ℝ) ^ A2 * (3 : ℝ) ^ A3 * (1 / 2 : ℝ) ^ (3 * (M * W'))) ^ 17
        = ((2 : ℝ) ^ A2) ^ 17 * ((3 : ℝ) ^ A3) ^ 17 * ((1 / 2 : ℝ) ^ (3 * (M * W'))) ^ 17 := by ring
      _ ≤ (2 : ℝ) ^ (17 * A2) * (2 : ℝ) ^ (27 * A3) * (1 / 2 : ℝ) ^ (17 * (3 * (M * W'))) := by
          rw [← pow_mul (2 : ℝ) A2 17, mul_comm A2 17,
            ← pow_mul (1 / 2 : ℝ) (3 * (M * W')) 17, mul_comm (3 * (M * W')) 17]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3pow (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (17 * A2 + 27 * A3) * (1 / 2 : ℝ) ^ (17 * (3 * (M * W'))) := by
          rw [pow_add]
      _ < 1 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
          exact pow_lt_pow_right₀ (by norm_num) hXY
  have hlt1 : (2 : ℝ) ^ A2 * (3 : ℝ) ^ A3 * (1 / 2 : ℝ) ^ (3 * (M * W')) < 1 := by
    by_contra hge
    push Not at hge
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ A2 * (3 : ℝ) ^ A3 * (1 / 2 : ℝ) ^ (3 * (M * W'))) ^ 17 :=
      one_le_pow₀ hge
    linarith
  have eNR : ((K' + 1 : ℕ) : ℝ) * (((K' + 1 : ℕ) : ℝ) * (2 * (h₀ : ℝ))) = ((2 * M : ℕ) : ℝ) := by
    rw [← eN]; push_cast; ring
  rw [eNR]
  exact lt_of_le_of_lt hLHS_le hlt1

/-- **Two-log fallback when `NoMultRelation` fails:** if there exists a nonzero integer vector
`δ ∈ rdbox μ₁ μ₂ μ₃` with `3^{δ₁} (e/d)^{δ₂} 2^{δ₃} = 1`, then `δ₂ ≠ 0` and
`δ₂ Λ = S' log 2 - K' log 3`, so T13's `two_log_power_bound_nine` gives
`|Λ| ≥ 2^(-(19 n + 2))` immediately! -/
theorem two_log_fallback_of_mult_relation {d e k m n μ₁ μ₂ μ₃ : ℕ}
    (hd : 0 < d) (he : 0 < e) (hmn : m < 2 ^ n) (hkm : k ≤ m)
    (hμ1 : μ₁ ≤ m) (hμ2 : μ₂ + 1 ≤ m) (hμ23 : 2 * μ₂ + μ₃ ≤ m)
    (hnot : ¬ NoMultRelation 3 ((e : ℚ) / d) 2 μ₁ μ₂ μ₃) :
    (1 / 2 : ℝ) ^ (19 * n + 2) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  rcases lt_or_ge |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| 1
    with hsmall | hbig
  swap
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hbig
  unfold NoMultRelation at hnot
  push Not at hnot
  obtain ⟨δ, hδ_box, hδ_ne, hrel⟩ := hnot
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  -- First show `δ.2.1 ≠ 0` (otherwise `3^{δ₁} 2^{δ₃} = 1` in `ℚ`, impossible for `(δ₁, δ₃) ≠ (0, 0)`)
  have hδ2_ne : δ.2.1 ≠ 0 := by
    intro h2
    rw [h2, zpow_zero, mul_one] at hrel
    have hrelR : (3 : ℝ) ^ δ.1 * (2 : ℝ) ^ δ.2.2 = 1 := by
      have h := congrArg (Rat.cast (K := ℝ)) hrel
      simpa [Rat.cast_mul, Rat.cast_zpow] using h
    have hlog := congrArg Real.log hrelR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_one] at hlog
    -- `δ.1 * log 3 + δ.2.2 * log 2 = 0` with `δ.1, δ.2.2 : ℤ` forces `δ.1 = 0 ∧ δ.2.2 = 0`
    have h1 : δ.1 = 0 := by
      by_contra h1ne
      -- `3^|δ.1| = 2^|δ.2.2|` in `ℕ`, impossible since LHS is odd and RHS is even when `|δ.2.2| ≥ 1`!
      have heq32 : (3 : ℚ) ^ δ.1 = (2 : ℚ) ^ (-δ.2.2) := by
        rw [zpow_neg]
        exact eq_inv_of_mul_eq_one_left hrel
      rcases lt_or_gt_of_ne h1ne with h1lt | h1gt
      · have hpos : (0 : ℝ) < (-δ.1 : ℤ) * Real.log 3 := by
          have : (0 : ℝ) < (-δ.1 : ℤ) := by exact_mod_cast (show (0 : ℤ) < -δ.1 by omega)
          exact mul_pos this (Real.log_pos (by norm_num))
        have h3pos : (0 : ℤ) < δ.2.2 := by
          have : (0 : ℝ) < (δ.2.2 : ℤ) * Real.log 2 := by
            have : (δ.2.2 : ℤ) * Real.log 2 = (-δ.1 : ℤ) * Real.log 3 := by push_cast; linarith
            linarith
          have h2p : (0 : ℝ) < (δ.2.2 : ℤ) := pos_of_mul_pos_left this (Real.log_pos (by norm_num)).le
          exact_mod_cast h2p
        have hnat : (2 : ℕ) ^ δ.2.2.toNat = (3 : ℕ) ^ (-δ.1).toNat := by
          have hq : ((2 : ℕ) ^ δ.2.2.toNat : ℚ) = ((3 : ℕ) ^ (-δ.1).toNat : ℚ) := by
            have hinv := congrArg Inv.inv heq32
            rw [← zpow_neg, ← zpow_neg, neg_neg] at hinv
            have ha : (-δ.1 : ℤ) = ((-δ.1).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            have hb : (δ.2.2 : ℤ) = (δ.2.2.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            rw [ha, hb, zpow_natCast, zpow_natCast] at hinv
            exact_mod_cast hinv.symm
          exact_mod_cast hq
        have heven : Even ((2 : ℕ) ^ δ.2.2.toNat) :=
          (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
        have hodd : Odd ((3 : ℕ) ^ (-δ.1).toNat) := Odd.pow (by decide)
        rw [hnat] at heven
        exact Nat.not_even_iff_odd.mpr hodd heven
      · have hpos : (0 : ℝ) < (δ.1 : ℤ) * Real.log 3 := by
          have : (0 : ℝ) < (δ.1 : ℤ) := by exact_mod_cast h1gt
          exact mul_pos this (Real.log_pos (by norm_num))
        have h3neg : (0 : ℤ) < -δ.2.2 := by
          have : (0 : ℝ) < (-δ.2.2 : ℤ) * Real.log 2 := by
            have : (-δ.2.2 : ℤ) * Real.log 2 = (δ.1 : ℤ) * Real.log 3 := by push_cast; linarith
            linarith
          have h2p : (0 : ℝ) < (-δ.2.2 : ℤ) := pos_of_mul_pos_left this (Real.log_pos (by norm_num)).le
          exact_mod_cast h2p
        have hnat : (2 : ℕ) ^ (-δ.2.2).toNat = (3 : ℕ) ^ δ.1.toNat := by
          have hq : ((2 : ℕ) ^ (-δ.2.2).toNat : ℚ) = ((3 : ℕ) ^ δ.1.toNat : ℚ) := by
            have ha : (δ.1 : ℤ) = (δ.1.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            have hb : (-δ.2.2 : ℤ) = ((-δ.2.2).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            rw [ha, hb, zpow_natCast, zpow_natCast] at heq32
            exact_mod_cast heq32.symm
          exact_mod_cast hq
        have heven : Even ((2 : ℕ) ^ (-δ.2.2).toNat) :=
          (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
        have hodd : Odd ((3 : ℕ) ^ δ.1.toNat) := Odd.pow (by decide)
        rw [hnat] at heven
        exact Nat.not_even_iff_odd.mpr hodd heven
    rw [h1, Int.cast_zero, zero_mul, zero_add] at hlog
    have h3 : δ.2.2 = 0 := by
      have h0 : ((δ.2.2 : ℤ) : ℝ) = 0 :=
        (mul_eq_zero.mp hlog).resolve_right (Real.log_pos (by norm_num)).ne'
      exact_mod_cast h0
    exact hδ_ne (Prod.ext h1 (Prod.ext h2 h3))
  -- Normalize sign so `d2 > 0`
  obtain ⟨d1, d2, d3, hd1_bd, hd2_pos, hd2_bd, hd3_bd, hrel'⟩ :
      ∃ d1 d2 d3 : ℤ, |d1| ≤ μ₁ ∧ 0 < d2 ∧ d2 ≤ μ₂ ∧ |d3| ≤ μ₃ ∧
        (3 : ℚ) ^ d1 * ((e : ℚ) / d) ^ d2 * (2 : ℚ) ^ d3 = 1 := by
    simp only [rdbox, mem_product, mem_Icc] at hδ_box
    rcases lt_or_gt_of_ne hδ2_ne with hlt | hgt
    · refine ⟨-δ.1, -δ.2.1, -δ.2.2, by rw [abs_neg, abs_le]; exact hδ_box.1,
        by omega, by omega, by rw [abs_neg, abs_le]; exact hδ_box.2.2, ?_⟩
      rw [zpow_neg, zpow_neg, zpow_neg, ← mul_inv, ← mul_inv, hrel, inv_one]
    · exact ⟨δ.1, δ.2.1, δ.2.2, abs_le.mpr hδ_box.1, hgt, hδ_box.2.1.2,
        abs_le.mpr hδ_box.2.2, hrel⟩
  -- Take real logarithms: `d1 log 3 + d2 (log e - log d) + d3 log 2 = 0`
  have hlog_rel : (d1 : ℝ) * Real.log 3 + (d2 : ℝ) * (Real.log e - Real.log d) +
      (d3 : ℝ) * Real.log 2 = 0 := by
    have hrelR : (3 : ℝ) ^ d1 * ((e : ℝ) / d) ^ d2 * (2 : ℝ) ^ d3 = 1 := by
      have h := congrArg (Rat.cast (K := ℝ)) hrel'
      simpa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_div] using h
    have h1 := congrArg Real.log hrelR
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_div heR.ne' hdR.ne',
      Real.log_one] at h1
    exact h1
  set Λ : ℝ := (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d
  have hS'_pos : (0 : ℤ) < d2 * m - d3 := by
    have h1 : (m : ℤ) ≤ d2 * m := le_mul_of_one_le_left (by positivity) (by omega)
    have h2 : d3 ≤ μ₃ := (abs_le.mp hd3_bd).2
    omega
  have hform_eq : (d2 : ℝ) * Λ = ((d2 * m - d3 : ℤ) : ℝ) * Real.log 2 -
      ((d2 * k + d1 : ℤ) : ℝ) * Real.log 3 := by
    simp only [Λ]
    push_cast
    linarith
  have hK'_pos : (0 : ℤ) < d2 * k + d1 := by
    by_contra hle
    push Not at hle
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hS_ge : ((m - μ₃ : ℕ) : ℝ) ≤ ((d2 * m - d3 : ℤ) : ℝ) := by
      have h1 : (m : ℤ) ≤ d2 * m := le_mul_of_one_le_left (by positivity) (by omega)
      have h2 : d3 ≤ μ₃ := (abs_le.mp hd3_bd).2
      have h3 : ((m - μ₃ : ℕ) : ℤ) ≤ d2 * m - d3 := by omega
      exact_mod_cast h3
    have hK_le0 : ((d2 * k + d1 : ℤ) : ℝ) * Real.log 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (Real.log_pos (by norm_num)).le
    have hlhs : ((m - μ₃ : ℕ) : ℝ) / 2 ≤ (d2 : ℝ) * Λ := by
      rw [hform_eq]
      have : ((m - μ₃ : ℕ) : ℝ) / 2 ≤ ((d2 * m - d3 : ℤ) : ℝ) * Real.log 2 := by
        calc ((m - μ₃ : ℕ) : ℝ) / 2 = ((m - μ₃ : ℕ) : ℝ) * (1 / 2) := by ring
          _ ≤ ((d2 * m - d3 : ℤ) : ℝ) * Real.log 2 :=
            mul_le_mul hS_ge hlog2 (by norm_num) (by exact_mod_cast hS'_pos.le)
      linarith
    have hd2R : (0 : ℝ) < d2 := by exact_mod_cast hd2_pos
    have hrhs : (d2 : ℝ) * Λ < (μ₂ : ℝ) := by
      have h1 : (d2 : ℝ) * Λ ≤ (d2 : ℝ) * |Λ| := mul_le_mul_of_nonneg_left (le_abs_self Λ) hd2R.le
      have h2 : (d2 : ℝ) * |Λ| < (d2 : ℝ) * 1 := mul_lt_mul_of_pos_left hsmall hd2R
      have h3 : (d2 : ℝ) ≤ (μ₂ : ℝ) := by exact_mod_cast hd2_bd
      linarith
    have hcontra : (2 * μ₂ : ℝ) ≤ ((m - μ₃ : ℕ) : ℝ) := by
      have : 2 * μ₂ ≤ m - μ₃ := by omega
      exact_mod_cast this
    linarith
  let S' : ℕ := (d2 * m - d3).toNat
  let K' : ℕ := (d2 * k + d1).toNat
  have hS'_cast : (S' : ℝ) = ((d2 * m - d3 : ℤ) : ℝ) := by
    have : (S' : ℤ) = d2 * m - d3 := Int.toNat_of_nonneg hS'_pos.le
    exact_mod_cast this
  have hK'_cast : (K' : ℝ) = ((d2 * k + d1 : ℤ) : ℝ) := by
    have : (K' : ℤ) = d2 * k + d1 := Int.toNat_of_nonneg hK'_pos.le
    exact_mod_cast this
  have hK'_gt0 : 0 < K' := by omega
  have hK'_le : K' < 2 ^ (2 * n) := by
    have hK'Z : (K' : ℤ) = d2 * k + d1 := Int.toNat_of_nonneg hK'_pos.le
    have h1 : d2 * k + d1 ≤ (μ₂ : ℤ) * m + μ₁ := by
      have ha : d2 * k ≤ (μ₂ : ℤ) * m :=
        mul_le_mul hd2_bd (by exact_mod_cast hkm) (by positivity) (by positivity)
      have hb : d1 ≤ μ₁ := (abs_le.mp hd1_bd).2
      linarith
    have h2 : (μ₂ : ℤ) * m + μ₁ ≤ (m : ℤ) * m := by
      have hμ2Z : (μ₂ : ℤ) + 1 ≤ m := by exact_mod_cast hμ2
      have hμ1Z : (μ₁ : ℤ) ≤ m := by exact_mod_cast hμ1
      nlinarith
    have h3 : K' ≤ m * m := by exact_mod_cast (hK'Z.le.trans (h1.trans h2))
    have h4 : m * m < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hmn hmn
    have h5 : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    omega
  have h2log := Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine S' K' hK'_gt0
  conv_rhs at h2log =>
    rw [hS'_cast, hK'_cast, ← hform_eq, abs_mul, abs_of_pos (by exact_mod_cast hd2_pos : (0 : ℝ) < d2)]
  have hlog43 : (1 : ℝ) / 4 ≤ Real.log (4 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hd2_lt : (d2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : d2 ≤ (2 ^ n : ℤ) := by
      have : μ₂ ≤ 2 ^ n := by omega
      exact hd2_bd.trans (by exact_mod_cast this)
    exact_mod_cast this
  have hK'9 : (K' : ℝ) ^ 9 ≤ ((2 : ℝ) ^ (2 * n)) ^ 9 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK'_le.le) 9
  have hdiv : Real.log (4 / 3) / ((K' : ℝ) ^ 9 * (d2 : ℝ)) ≤ |Λ| := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h2log
    linarith
  refine le_trans ?_ hdiv
  calc (1 / 2 : ℝ) ^ (19 * n + 2)
      = (1 / 4 : ℝ) / (((2 : ℝ) ^ (2 * n)) ^ 9 * (2 : ℝ) ^ n) := by
        rw [one_div_pow, ← pow_mul, ← pow_add, div_div, pow_add]
        have : 2 * n * 9 + n = 19 * n := by ring
        rw [this]
        ring
    _ ≤ Real.log (4 / 3) / ((K' : ℝ) ^ 9 * (d2 : ℝ)) := by
        refine div_le_div₀ (by positivity) hlog43 (by positivity) ?_
        exact mul_le_mul hK'9 hd2_lt (by positivity) (by positivity)

end FeldmanAnalytic

/-! ## Section 4: T18 unconditional 3-log Baker theorems (`E₁₈ = 1,980,000 n² H`), T17 comparison, and honest walls -/

section T18Sharp

open Collatz.Theory.SharperThreeLogBaker
open Collatz.Theory.PrimeCancellationPadeAndPairWall
open Collatz.Theory.ThreeLogZeroEstimateAndBaker
open Collatz.Theory.SymmetricPadeAndThreeVarDet

open private form_facts mono_le gap_aux from Collatz.Theory.ThreeLogZeroEstimateAndBaker

private theorem three_k_le_two_m {m k H : ℕ} (h27 : 27 * (H + 1) ≤ m)
    (hform : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1) : 3 * k ≤ 2 * m := by
  by_contra hgt
  push Not at hgt
  have h3k : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hgt
  have hlog98 : (1 : ℝ) / 9 ≤ Real.log (9 / 8) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    linarith
  have h98 : 2 * Real.log 3 - 3 * Real.log 2 = Real.log (9 / 8) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hup : (k : ℝ) * Real.log 3 < (m : ℝ) * Real.log 2 + ((H : ℝ) + 1) := by
    have := (abs_lt.mp hform).1
    linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : (2 * (m : ℝ) + 1) * Real.log 3 < 3 * (m : ℝ) * Real.log 2 + 3 * ((H : ℝ) + 1) := by
    have : ((2 * m + 1 : ℕ) : ℝ) * Real.log 3 ≤ 3 * (k : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right h3k hlog3_pos.le
    push_cast at this
    linarith
  have h2 : (m : ℝ) * (1 / 9) < 3 * ((H : ℝ) + 1) := by
    have hm_le : (m : ℝ) * (1 / 9) ≤ (m : ℝ) * Real.log (9 / 8) :=
      mul_le_mul_of_nonneg_left hlog98 (Nat.cast_nonneg m)
    have h98m : (m : ℝ) * Real.log (9 / 8) = 2 * (m : ℝ) * Real.log 3 - 3 * (m : ℝ) * Real.log 2 := by
      rw [← h98]; ring
    linarith
  have h27R : (27 : ℝ) * ((H : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h27
  linarith

/-- **The T18 Feldman + 3D Bézout engine.**
Combines:
1. The two-log fallback when `NoMultRelation` fails (`|Λ| ≥ 2^(-(19 n + 2)) ≥ 2^(-3 K h₀)`),
2. The 3D tri-homogeneous Bézout zero estimate `threeLogZeroEstimate_collatz_3d` on `S₁ + S₂ + S₃`,
3. The Feldman-normalized fibered Schwarz determinant + `feldman_budget`. -/
theorem three_log_baker_t18_engine {d e k m n H K h₀ R₁ R₂ R₃ ν₁ ν₂ ν₃ μ₁ μ₂ μ₃ la₁ la₂ la₃ lamMax A B : ℕ}
    (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H)
    (hmn : m < 2 ^ n) (hK : 2 ≤ K) (hh : 1 ≤ h₀)
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hν₃ : 1 ≤ ν₃)
    (hμ₁ : 1 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) (hμ₃ : 1 ≤ μ₃)
    (hla₁ : 1 ≤ la₁) (hla₂ : 1 ≤ la₂) (hla₃ : 1 ≤ la₃)
    (hlamMax1 : la₁ ≤ lamMax) (hlamMax2 : la₂ ≤ lamMax) (hlamMax3 : la₃ ≤ lamMax)
    (hlamMax_lt : lamMax < m) (hμ₃_lt : μ₃ < m) (hν₃_le : ν₃ ≤ m)
    (hla_le_μ : la₁ ≤ μ₁ ∧ la₂ ≤ μ₂ ∧ la₃ ≤ μ₃)
    (hR₁ : ν₁ + μ₁ + la₁ ≤ R₁ + 3) (hR₂ : ν₂ + μ₂ + la₂ ≤ R₂ + 3) (hR₃ : ν₃ + μ₃ + la₃ ≤ R₃ + 3)
    (hR₃_div : 3 ∣ R₃) (hR₁_pos : 1 ≤ R₁)
    (hμ1_m : μ₁ ≤ m) (hμ2_m : μ₂ + 1 ≤ m) (hμ23_m : 2 * μ₂ + μ₃ ≤ m)
    (h27H : 27 * (H + 1) ≤ m) (hKm : K ≤ m) (hR₃m : R₃ ≤ m) (hfin : 2 * h₀ * R₃ ≤ m)
    (hN : K * (K * (2 * h₀)) ≤ 2 ^ n) (h2log_le : 19 * n + 2 ≤ 3 * (K * h₀))
    (hB : 4 * lamMax ^ 2 < B * (A + 1))
    (hND : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1 → NoSmallRelation k m A)
    (hZ1 : ((K - 1) + (K - 1) + (2 * h₀ - 1)) * (B * lamMax) < la₁ * la₂ * la₃)
    (hZ2 : 6 * (K - 1) * (K - 1) * (2 * h₀ - 1) <
      min (K - 1) (min (K - 1) (2 * h₀ - 1)) * (μ₁ * μ₂ * μ₃))
    (hZ3 : 6 * (K - 1) * (K - 1) * (2 * h₀ - 1) < ν₁ * ν₂ * ν₃)
    (hRad : 30 * 64 * (R₁ + 2 * (R₃ / 3) + 1) * (R₂ + 2) ≤ 4 * K ^ 2)
    (hlt : 17 * (2 * n + 8 + (2 * n + 2) * (K - 1) + h₀ * (2 * R₃ + H * (12 * R₂ + 8))) +
      27 * (h₀ * (10 * R₁ + 16 * (R₃ / 3))) < 17 * (3 * (K * h₀))) :
    (1 / 2 : ℝ) ^ (3 * (K * h₀)) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  rcases lt_or_ge |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| 1
    with hsmall | hbig
  swap
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hbig
  obtain ⟨hform, hkm, -⟩ := form_facts hd he hdH heH hH (by omega) hsmall
  by_cases hMult : NoMultRelation 3 ((e : ℚ) / d) 2 μ₁ μ₂ μ₃
  · have hm0 : 0 < m := by omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    have h3k : 3 * k ≤ 2 * m := three_k_le_two_m h27H hform
    have hNDA := hND hform
    have hz : ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K K (2 * h₀) R₁ R₂ R₃ :=
      threeLogZeroEstimate_collatz_3d hd he hK hK (by omega) hν₁ hν₂ hν₃ hμ₁ hμ₂ hμ₃
        hla₁ hla₂ hla₃ hlamMax1 hlamMax2 hlamMax3 hlamMax_lt hμ₃_lt hν₃_le hla_le_μ
        hR₁ hR₂ hR₃ hMult hNDA hB hZ1 hZ2 hZ3
    -- Tight Feldman radii: `R₁ m + R₃ k ≤ (R₁ + 2 (R₃ / 3)) m` since `3 ∣ R₃` and `3 k ≤ 2 m`!
    have hR3_eq : R₃ = 3 * (R₃ / 3) := (Nat.mul_div_cancel' hR₃_div).symm
    have hu : (R₁ : ℝ) * m + R₃ * k ≤ 1 / 8 * (8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ)) := by
      have h1 : R₃ * k ≤ 2 * (R₃ / 3) * m := by
        calc R₃ * k = (R₃ / 3) * (3 * k) := by (conv_lhs => rw [hR3_eq]); ring
          _ ≤ (R₃ / 3) * (2 * m) := Nat.mul_le_mul_left _ h3k
          _ = 2 * (R₃ / 3) * m := by ring
      have h1R : (R₃ : ℝ) * k ≤ ((2 * (R₃ / 3) : ℕ) : ℝ) * m := by exact_mod_cast h1
      push_cast at h1R ⊢
      linarith
    have hv : (R₂ : ℝ) * m + R₃ ≤ 1 / 8 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) := by
      have hR₃mR : (R₃ : ℝ) ≤ m := by exact_mod_cast hR₃m
      push_cast
      linarith
    have hRad₁ : (0 : ℝ) < 8 * (m : ℝ) * ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((R₁ + 2 * (R₃ / 3) : ℕ) : ℝ) := by exact_mod_cast (show 0 < R₁ + 2 * (R₃ / 3) by omega)
      positivity
    have hRad₂ : (0 : ℝ) < 8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) := by positivity
    have hbudget := feldman_budget hd he hdH heH hm0 hmn.le (by omega) hh hKm hN hRad hlt
    have hfinal := three_log_collatz_feldman_of_zero_estimate (K := K) (h₀ := h₀) (J := 2 * K)
      (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) (W := K * h₀) (k := k) hd he hm0 (by omega) (by omega)
      (q := 1 / 8) (by norm_num) (by norm_num) hRad₁ hRad₂ hu hv hz hbudget
    have hc : (2 * (h₀ : ℝ) * R₃) ≤ m := by exact_mod_cast hfin
    have hres : (1 / 8 : ℝ) ^ (K * h₀) <
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
      have h1 := mul_le_mul_of_nonneg_right hc
        (abs_nonneg ((m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d))
      have h2 := lt_of_lt_of_le hfinal h1
      rw [mul_comm ((1 / 8 : ℝ) ^ (K * h₀))] at h2
      exact lt_of_mul_lt_mul_left h2 hmR.le
    rw [pow_mul, show ((1 : ℝ) / 2) ^ 3 = 1 / 8 by norm_num]
    exact hres.le
  · refine le_trans ?_ (two_log_fallback_of_mult_relation hd he hmn hkm hμ1_m hμ2_m hμ23_m hMult)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2log_le

/-- The T18 non-degeneracy level: `A₁₈(n, H) = 7,728,400 · n · H²`
(down from T17's `20,971,520,000 · n³ · H²`, a factor `2713 · n²` smaller!). -/
def sharpLevelT18 (n H : ℕ) : ℕ := 7728400 * n * H ^ 2

/-- The T18 exponent: `E₁₈(n, H) = 1,980,000 · n² · H`
(strictly collapsing T17's `63,600,000 · n³ · H` from `O(n³ H)` to `O(n² H)`!). -/
def sharpExponentT18 (n H : ℕ) : ℕ := 1980000 * n ^ 2 * H

/-- The T18 level is positive. -/
theorem sharpLevelT18_pos {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) :
    7728400 ≤ sharpLevelT18 n H := by
  unfold sharpLevelT18
  calc 7728400 = 7728400 * 1 * 1 := by norm_num
    _ ≤ 7728400 * n * H ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (Nat.one_le_pow _ _ hH)

private theorem sharp_thr_t18_facts {m n H : ℕ} (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m) :
    63 ≤ n ∧ 82 * 7728400 ^ 2 * n ^ 2 * H ^ 5 < m := by
  have hT : 82 * 7728400 ^ 2 * n ^ 2 * H ^ 5 < m := by
    refine lt_of_le_of_lt ?_ hthr
    unfold sharpLevelT18
    calc 82 * 7728400 ^ 2 * n ^ 2 * H ^ 5
        = 82 * (7728400 * n * H ^ 2) ^ 2 * H := by ring
      _ ≤ 82 * (7728400 * n * H ^ 2) ^ 2 * (H + 3) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, hT⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero, Nat.lt_one_iff] at hmn
    omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  by_contra hcon
  have h1 : (2 : ℕ) ^ n ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 : ℕ) ^ 62 ≤ 82 * 7728400 ^ 2 * 1 ^ 2 * 4 ^ 5 := by norm_num
  have h3 : 82 * 7728400 ^ 2 * 1 ^ 2 * 4 ^ 5 ≤ 82 * 7728400 ^ 2 * n ^ 2 * H ^ 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 2))
      (Nat.pow_le_pow_left hH 5)
  omega

private theorem n_pow11_le_two_pow3n {n : ℕ} (hn : 63 ≤ n) :
    (4 * 330000 ^ 2) ^ 5 * n ^ 11 ≤ (82 * 7728400 ^ 2) ^ 2 * 2 ^ (3 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 11 ≤ 8 * k ^ 11 := by
      have h63 : (k + 1) * 63 ≤ 64 * k := by omega
      have hpow : ((k + 1) * 63) ^ 11 ≤ (64 * k) ^ 11 := Nat.pow_le_pow_left h63 11
      rw [mul_pow, mul_pow] at hpow
      have hconst : 64 ^ 11 ≤ 8 * 63 ^ 11 := by norm_num
      have hmul : (k + 1) ^ 11 * 63 ^ 11 ≤ 8 * k ^ 11 * 63 ^ 11 :=
        hpow.trans (by calc 64 ^ 11 * k ^ 11 ≤ (8 * 63 ^ 11) * k ^ 11 := Nat.mul_le_mul_right _ hconst
          _ = 8 * k ^ 11 * 63 ^ 11 := by ring)
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    calc (4 * 330000 ^ 2) ^ 5 * (k + 1) ^ 11
        ≤ (4 * 330000 ^ 2) ^ 5 * (8 * k ^ 11) := Nat.mul_le_mul_left _ hstep
      _ = 8 * ((4 * 330000 ^ 2) ^ 5 * k ^ 11) := by ring
      _ ≤ 8 * ((82 * 7728400 ^ 2) ^ 2 * 2 ^ (3 * k)) := Nat.mul_le_mul_left _ ih
      _ = (82 * 7728400 ^ 2) ^ 2 * 2 ^ (3 * (k + 1)) := by
          rw [mul_add, pow_add]; norm_num; ring

/-- **The T18 sharp bound from a non-degeneracy hypothesis.**
For `1 ≤ d, e ≤ 2^H`, `H ≥ 4`, `m < 2^n`, `m > 82 A₁₈² (H + 3)` with `A₁₈ = 7,728,400 n H²`,
and `NoSmallRelation k m A₁₈` (needed only when `|m log 2 - k log 3| < H + 1`):
`|m log 2 + log e - k log 3 - log d| ≥ 2^(-(1,980,000 n² H))`. -/
theorem three_log_baker_t18_of_noSmallRelation {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m)
    (hND : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1 →
      NoSmallRelation k m (sharpLevelT18 n H)) :
    (1 / 2 : ℝ) ^ sharpExponentT18 n H ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  obtain ⟨hn63, hT⟩ := sharp_thr_t18_facts hH hmn hthr
  have hn1 : 1 ≤ n := by omega
  have hH1 : 1 ≤ H := by omega
  have hT' : ∀ c a b : ℕ, c ≤ 82 * 7728400 ^ 2 → a ≤ 2 → b ≤ 5 → c * n ^ a * H ^ b < m :=
    fun c a b hc ha hb => lt_of_le_of_lt (mono_le hn1 hH1 hc ha hb) hT
  set K : ℕ := 330000 * n * H
  set h₀ : ℕ := 2 * n
  set ν₁ : ℕ := 10920 * n * H
  set ν₂ : ℕ := 14520 * n
  set ν₃ : ℕ := 16680 * n * H
  set μ₁ : ℕ := 1820 * n * H
  set μ₂ : ℕ := 2420 * n
  set μ₃ : ℕ := 2780 * n * H
  set la₁ : ℕ := 910 * n * H
  set la₂ : ℕ := 1210 * n
  set la₃ : ℕ := 1390 * n * H
  set R₁ : ℕ := 13650 * n * H - 3
  set R₂ : ℕ := 18150 * n - 3
  set R₃ : ℕ := 20850 * n * H - 3
  have hnH : 1 ≤ n * H := Nat.mul_pos hn1 hH1
  have hexpo : sharpExponentT18 n H = 3 * (K * h₀) := by simp only [sharpExponentT18, K, h₀]; ring
  rw [hexpo]
  refine three_log_baker_t18_engine (K := K) (h₀ := h₀) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃)
    (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃)
    (la₁ := la₁) (la₂ := la₂) (la₃ := la₃) (lamMax := la₃) (A := sharpLevelT18 n H) (B := n)
    hd he hdH heH hH hmn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hND ?_ ?_ ?_ ?_ ?_
  · simp only [K]; nlinarith
  · simp only [h₀]; omega
  · simp only [ν₁]; nlinarith
  · simp only [ν₂]; omega
  · simp only [ν₃]; nlinarith
  · simp only [μ₁]; nlinarith
  · simp only [μ₂]; omega
  · simp only [μ₃]; nlinarith
  · simp only [la₁]; nlinarith
  · simp only [la₂]; omega
  · simp only [la₃]; nlinarith
  · simp only [la₁, la₃]; exact Nat.mul_le_mul_right H (Nat.mul_le_mul_right n (by norm_num))
  · simp only [la₂, la₃]
    calc 1210 * n ≤ 1390 * n := Nat.mul_le_mul_right n (by norm_num)
      _ ≤ 1390 * n * H := Nat.le_mul_of_pos_right _ hH1
  · exact le_rfl
  · have h := hT' 1390 1 1 (by norm_num) (by norm_num) (by norm_num)
    simpa [la₃] using h
  · have h := hT' 2780 1 1 (by norm_num) (by norm_num) (by norm_num)
    simpa [μ₃] using h
  · have h := hT' 16680 1 1 (by norm_num) (by norm_num) (by norm_num)
    exact (by simpa [ν₃] using h : ν₃ < m).le
  · refine ⟨?_, ?_, ?_⟩
    · simp only [la₁, μ₁]; exact Nat.mul_le_mul_right H (Nat.mul_le_mul_right n (by norm_num))
    · simp only [la₂, μ₂]; omega
    · simp only [la₃, μ₃]; exact Nat.mul_le_mul_right H (Nat.mul_le_mul_right n (by norm_num))
  · have h1 : ν₁ + μ₁ + la₁ = 13650 * n * H := by simp only [ν₁, μ₁, la₁]; ring
    have h2 : 3 ≤ 13650 * n * H := by nlinarith
    simp only [R₁]; omega
  · have h1 : ν₂ + μ₂ + la₂ = 18150 * n := by simp only [ν₂, μ₂, la₂]; ring
    simp only [R₂]; omega
  · have h1 : ν₃ + μ₃ + la₃ = 20850 * n * H := by simp only [ν₃, μ₃, la₃]; ring
    have h2 : 3 ≤ 20850 * n * H := by nlinarith
    simp only [R₃]; omega
  · refine ⟨6950 * n * H - 1, ?_⟩
    have h1 : 1 ≤ 6950 * n * H := by nlinarith
    have h3 : 20850 * n * H = 3 * (6950 * n * H) := by ring
    have h2 : 3 * (6950 * n * H - 1) = 20850 * n * H - 3 := by omega
    exact h2.symm
  · have : 4 ≤ 13650 * n * H := by nlinarith
    simp only [R₁]; omega
  · have h := hT' 1820 1 1 (by norm_num) (by norm_num) (by norm_num)
    exact (by simpa [μ₁] using h : μ₁ < m).le
  · have h := hT' 2421 1 0 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_one, pow_zero, mul_one] at h
    simp only [μ₂]; omega
  · have h := hT' 7620 1 1 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_one] at h
    have hle : 2 * μ₂ + μ₃ ≤ 7620 * n * H := by
      simp only [μ₂, μ₃]
      have : 2 * (2420 * n) ≤ 4840 * n * H := by
        calc 2 * (2420 * n) = 4840 * n := by ring
          _ ≤ 4840 * n * H := Nat.le_mul_of_pos_right _ hH1
      have hsum : 7620 * n * H = 4840 * n * H + 2780 * n * H := by ring
      omega
    omega
  · have h := hT' 54 0 1 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_zero, mul_one, pow_one] at h
    omega
  · have h := hT' 330000 1 1 (by norm_num) (by norm_num) (by norm_num)
    exact (by simpa [K] using h : K < m).le
  · have h := hT' 20850 1 1 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_one] at h
    simp only [R₃]; omega
  · have h := hT' 83400 2 1 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_one] at h
    have hle : 2 * h₀ * R₃ ≤ 83400 * n ^ 2 * H := by
      have : R₃ ≤ 20850 * n * H := Nat.sub_le _ _
      calc 2 * h₀ * R₃ ≤ 2 * (2 * n) * (20850 * n * H) := Nat.mul_le_mul_left _ this
        _ = 83400 * n ^ 2 * H := by ring
    omega
  · -- `N = K * (K * (2 * h₀)) = 4 * 330000^2 * n^3 * H^2 ≤ 2^n` via 5th-power inequality!
    have hN_eq : K * (K * (2 * h₀)) = (4 * 330000 ^ 2) * n ^ 3 * H ^ 2 := by
      simp only [K, h₀]; ring
    rw [hN_eq]
    have h5 : ((4 * 330000 ^ 2) * n ^ 3 * H ^ 2) ^ 5 < (2 ^ n) ^ 5 := by
      have hT2 : (82 * 7728400 ^ 2 * n ^ 2 * H ^ 5) ^ 2 < (2 ^ n) ^ 2 :=
        Nat.pow_lt_pow_left (hT.trans hmn) (by norm_num)
      have h11 := n_pow11_le_two_pow3n hn63
      calc ((4 * 330000 ^ 2) * n ^ 3 * H ^ 2) ^ 5
          = ((4 * 330000 ^ 2) ^ 5 * n ^ 11) * (n ^ 4 * H ^ 10) := by ring
        _ ≤ ((82 * 7728400 ^ 2) ^ 2 * 2 ^ (3 * n)) * (n ^ 4 * H ^ 10) :=
            Nat.mul_le_mul_right _ h11
        _ = (82 * 7728400 ^ 2 * n ^ 2 * H ^ 5) ^ 2 * 2 ^ (3 * n) := by ring
        _ < (2 ^ n) ^ 2 * 2 ^ (3 * n) := Nat.mul_lt_mul_of_pos_right hT2 (by positivity)
        _ = (2 ^ n) ^ 5 := by rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
    exact (lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5).le
  · have hpos : 3 * (K * h₀) = 1980000 * n ^ 2 * H := by simp only [K, h₀]; ring
    rw [hpos]
    have : 1980000 * 1 * 4 ≤ 1980000 * n * H :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn1) hH
    nlinarith
  · have he : n * (sharpLevelT18 n H + 1) = 4 * la₃ ^ 2 + n := by
      simp only [sharpLevelT18, la₃]; ring
    omega
  · -- Zero estimate Z1: `(2(K-1) + (2 h₀ - 1)) * (n * la₃) < la₁ * la₂ * la₃`
    have h4n : 2 * h₀ ≤ n * H := by simp only [h₀]; nlinarith
    have hdeg : (K - 1) + (K - 1) + (2 * h₀ - 1) ≤ 660001 * n * H := by
      have hsum : 660001 * n * H = 330000 * n * H + 330000 * n * H + n * H := by ring
      simp only [K]; omega
    have hpos : 0 < n ^ 2 * H * la₃ := by
      simp only [la₃]; positivity
    calc ((K - 1) + (K - 1) + (2 * h₀ - 1)) * (n * la₃)
        ≤ (660001 * n * H) * (n * la₃) := Nat.mul_le_mul_right _ hdeg
      _ = 660001 * (n ^ 2 * H * la₃) := by ring
      _ < 1101100 * (n ^ 2 * H * la₃) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
      _ = la₁ * la₂ * la₃ := by simp only [la₁, la₂]; ring
  · -- Zero estimate Z2: `6 (K-1)^2 (2 h₀ - 1) < min(K-1, min(K-1, 2 h₀ - 1)) * (μ₁ μ₂ μ₃)`
    have hmin_eq : min (K - 1) (min (K - 1) (2 * h₀ - 1)) = 2 * h₀ - 1 := by
      have hle0 : 2 * h₀ ≤ K := by simp only [K, h₀]; nlinarith
      have hle : 2 * h₀ - 1 ≤ K - 1 := by omega
      rw [min_eq_right hle, min_eq_right hle]
    rw [hmin_eq]
    have h2h0_pos : 0 < 2 * h₀ - 1 := by simp only [h₀]; omega
    have hcore : 6 * (K - 1) * (K - 1) < μ₁ * μ₂ * μ₃ := by
      have hpos : 0 < n ^ 2 * H ^ 2 := by positivity
      calc 6 * (K - 1) * (K - 1) ≤ 6 * K * K :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.sub_le _ _)) (Nat.sub_le _ _)
        _ = 653400000000 * (n ^ 2 * H ^ 2) := by simp only [K]; ring
        _ < (12244232000 * 63) * (n ^ 2 * H ^ 2) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
        _ ≤ (12244232000 * n) * (n ^ 2 * H ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn63)
        _ = μ₁ * μ₂ * μ₃ := by simp only [μ₁, μ₂, μ₃]; ring
    calc 6 * (K - 1) * (K - 1) * (2 * h₀ - 1)
        < (μ₁ * μ₂ * μ₃) * (2 * h₀ - 1) := Nat.mul_lt_mul_of_pos_right hcore h2h0_pos
      _ = (2 * h₀ - 1) * (μ₁ * μ₂ * μ₃) := by ring
  · -- Zero estimate Z3: `6 (K-1)^2 (2 h₀ - 1) < ν₁ ν₂ ν₃`
    have hpos : 0 < n ^ 3 * H ^ 2 := by positivity
    calc 6 * (K - 1) * (K - 1) * (2 * h₀ - 1)
        ≤ 6 * K * K * (2 * h₀) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.sub_le _ _)) (Nat.sub_le _ _))
            (Nat.sub_le _ _)
      _ = 2613600000000 * (n ^ 3 * H ^ 2) := by simp only [K, h₀]; ring
      _ < 2644754112000 * (n ^ 3 * H ^ 2) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
      _ = ν₁ * ν₂ * ν₃ := by simp only [ν₁, ν₂, ν₃]; ring
  · -- Feldman radii cancellation: `30 * 64 * (R₁ + 2*(R₃/3) + 1) * (R₂ + 2) ≤ 4 * K^2`
    have hR3_div3 : R₃ / 3 = 6950 * n * H - 1 := by
      have h1 : 1 ≤ 6950 * n * H := by nlinarith
      have h3 : 20850 * n * H = 3 * (6950 * n * H) := by ring
      have h2 : R₃ = 3 * (6950 * n * H - 1) := by simp only [R₃]; omega
      rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]
    have h1 : R₁ + 2 * (R₃ / 3) + 1 ≤ 27550 * n * H := by
      have hpos1 : 3 ≤ 13650 * n * H := by nlinarith
      have hsum : 13650 * n * H + 2 * (6950 * n * H) = 27550 * n * H := by ring
      rw [hR3_div3]; simp only [R₁]; omega
    have h2 : R₂ + 2 ≤ 18150 * n := by simp only [R₂]; omega
    calc 30 * 64 * (R₁ + 2 * (R₃ / 3) + 1) * (R₂ + 2)
        ≤ 30 * 64 * (27550 * n * H) * (18150 * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = 960062400000 * (n ^ 2 * H) := by ring
      _ ≤ (4 * 330000 ^ 2 * 4) * (n ^ 2 * H) :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (4 * 330000 ^ 2 * H) * (n ^ 2 * H) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hH)
      _ = 4 * K ^ 2 := by simp only [K]; ring
  · -- Analytic budget (17-scaled)!
    have hR3_div3 : R₃ / 3 ≤ 6950 * n * H := by
      have h3 : 20850 * n * H = 3 * (6950 * n * H) := by ring
      have h1 : R₃ ≤ 3 * (6950 * n * H) := by simp only [R₃]; omega
      omega
    have hR1_le : R₁ ≤ 13650 * n * H := Nat.sub_le _ _
    have hR2_le : R₂ ≤ 18150 * n := Nat.sub_le _ _
    have hR3_le : R₃ ≤ 20850 * n * H := Nat.sub_le _ _
    have hKsub : K - 1 ≤ K := Nat.sub_le _ _
    have hterm1 : (2 * n + 2) * (K - 1) ≤ 660000 * (n ^ 2 * H) + 660000 * (n * H) := by
      calc (2 * n + 2) * (K - 1) ≤ (2 * n + 2) * K := Nat.mul_le_mul_left _ hKsub
        _ = 660000 * (n ^ 2 * H) + 660000 * (n * H) := by simp only [K]; ring
    have hterm2 : h₀ * (2 * R₃ + H * (12 * R₂ + 8)) ≤ 519000 * (n ^ 2 * H) + 16 * (n * H) := by
      have h2R3_eq : 2 * (20850 * n * H) = 41700 * n * H := by ring
      have h2R3 : 2 * R₃ ≤ 41700 * n * H := by omega
      have h12R2 : 12 * R₂ + 8 ≤ 217800 * n + 8 := by omega
      calc h₀ * (2 * R₃ + H * (12 * R₂ + 8))
          ≤ (2 * n) * (41700 * n * H + H * (217800 * n + 8)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add h2R3 (Nat.mul_le_mul_left _ h12R2))
        _ = 519000 * (n ^ 2 * H) + 16 * (n * H) := by ring
    have hterm3 : h₀ * (10 * R₁ + 16 * (R₃ / 3)) ≤ 495400 * (n ^ 2 * H) := by
      have h10_eq : 10 * (13650 * n * H) + 16 * (6950 * n * H) = 247700 * n * H := by ring
      have h10 : 10 * R₁ + 16 * (R₃ / 3) ≤ 247700 * n * H := by omega
      calc h₀ * (10 * R₁ + 16 * (R₃ / 3))
          ≤ (2 * n) * (247700 * n * H) := Nat.mul_le_mul_left _ h10
        _ = 495400 * (n ^ 2 * H) := by ring
    have h2n8 : 2 * n + 8 ≤ 3 * (n * H) := by
      have h4n : 4 * n ≤ n * H := by
        calc 4 * n = n * 4 := by ring
          _ ≤ n * H := Nat.mul_le_mul_left n hH
      omega
    have hRHS : 17 * (3 * (K * h₀)) = 33660000 * (n ^ 2 * H) := by simp only [K, h₀]; ring
    have hgap : 63 * (n * H) ≤ n ^ 2 * H := by
      calc 63 * (n * H) ≤ n * (n * H) := Nat.mul_le_mul_right _ hn63
        _ = n ^ 2 * H := by ring
    have hLHS_le : 17 * (2 * n + 8 + (2 * n + 2) * (K - 1) + h₀ * (2 * R₃ + H * (12 * R₂ + 8))) +
        27 * (h₀ * (10 * R₁ + 16 * (R₃ / 3))) ≤
        33418800 * (n ^ 2 * H) + 11220323 * (n * H) := by omega
    rw [hRHS]
    omega

private theorem bit_length_pos_t18 {m n : ℕ} (hm : 0 < m) (hmn : m < 2 ^ n) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp only [pow_zero, Nat.lt_one_iff] at hmn; omega
  · exact h

private theorem pow_two_le_pow_ten_t18 {A : ℕ} (hA : 3 ≤ A) : 82 * A ^ 2 ≤ 4 * A ^ 10 := by
  have h8 : 3 ^ 8 ≤ A ^ 8 := Nat.pow_le_pow_left hA 8
  calc 82 * A ^ 2 ≤ (4 * 3 ^ 8) * A ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (4 * A ^ 8) * A ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8)
    _ = 4 * A ^ 10 := by ring

/-- **The T18 sharp bound inside any two-logarithm window `TwoLogWindow c N` (`c ≥ 82`).** -/
theorem three_log_baker_t18_of_window {c N d e k m n H : ℕ} (hw : TwoLogWindow c N)
    (hc : 82 ≤ c) (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H)
    (hmn : m < 2 ^ n) (hlevel : sharpLevelT18 n H ≤ N)
    (hthr : c * sharpLevelT18 n H ^ 2 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponentT18 n H ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hn1 : 1 ≤ n := bit_length_pos_t18 (by omega) hmn
  have hA := sharpLevelT18_pos hn1 (show 1 ≤ H by omega)
  have hthr' : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)) hthr
  exact three_log_baker_t18_of_noSmallRelation hd he hdH heH hH hmn hthr'
    (fun hform => noSmallRelation_of_window hw (by omega) (by omega) hlevel hthr hform)

/-- **T18 Primary Sharp Unconditional 3-Log Baker Bound (`E₁₈ = 1,980,000 n² H`).**
For `1 ≤ d, e ≤ 2^H`, `H ≥ 4`, `m < 2^n`, `sharpLevelT18 n H = 7,728,400 n H² ≤ 10^105`,
and `m > 82 · sharpLevelT18 n H ^ 2 · (H + 3)`:
`|m log 2 + log e - k log 3 - log d| ≥ 2 ^ (-(1,980,000 n² H))`.
Strictly improves T17's `63,600,000 n³ H` by a factor of `(32.12 · n)×` and drops the first
admissible bit length at `H = 4` from `n = 128` to **`n = 76`**! -/
theorem three_log_baker_t18_sharp {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : sharpLevelT18 n H ≤ 10 ^ 105)
    (hthr : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponentT18 n H ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| :=
  three_log_baker_t18_of_window twoLogWindow_sharp le_rfl hd he hdH heH hH hmn hlevel hthr

/-- T18 sharp bound in the large two-logarithm window (`sharpLevelT18 n H ≤ 10^3500`). -/
theorem three_log_baker_t18_large {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : sharpLevelT18 n H ≤ 10 ^ 3500)
    (hthr : 12000 * sharpLevelT18 n H ^ 2 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponentT18 n H ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| :=
  three_log_baker_t18_of_window twoLogWindow_large (by norm_num) hd he hdH heH hH hmn hlevel hthr

/-- T18 sharp bound at every height with no window cap (`m > 4 A₁₈¹⁰ (H + 3)`). -/
theorem three_log_baker_t18_all_heights {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 4 * sharpLevelT18 n H ^ 10 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponentT18 n H ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hn1 : 1 ≤ n := bit_length_pos_t18 (by omega) hmn
  have hA := sharpLevelT18_pos hn1 (show 1 ≤ H by omega)
  have hthr' : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (pow_two_le_pow_ten_t18 (by omega))) hthr
  exact three_log_baker_t18_of_noSmallRelation hd he hdH heH hH hmn hthr'
    (fun hform => noSmallRelation_of_form_bounded (by omega) hthr hform)

/-- The cap-free global threshold for T18: best available non-degeneracy regime at `A = sharpLevelT18 n H`. -/
def globalThresholdT18 (n H : ℕ) : ℕ :=
  if sharpLevelT18 n H ≤ 10 ^ 105 then 82 * sharpLevelT18 n H ^ 2 * (H + 3)
  else if sharpLevelT18 n H ≤ 10 ^ 3500 then 12000 * sharpLevelT18 n H ^ 2 * (H + 3)
  else 4 * sharpLevelT18 n H ^ 10 * (H + 3)

theorem globalThresholdT18_of_sharp_window {n H : ℕ} (h : sharpLevelT18 n H ≤ 10 ^ 105) :
    globalThresholdT18 n H = 82 * sharpLevelT18 n H ^ 2 * (H + 3) := by
  unfold globalThresholdT18
  split_ifs
  rfl

theorem globalThresholdT18_ge (n H : ℕ) :
    82 * sharpLevelT18 n H ^ 2 * (H + 3) ≤ globalThresholdT18 n H := by
  unfold globalThresholdT18
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  · have h3 : 3 ≤ sharpLevelT18 n H := by
      clear h2
      have h10 : 10 ^ 1 ≤ 10 ^ 105 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    exact Nat.mul_le_mul_right _ (pow_two_le_pow_ten_t18 h3)

/-- **Cap-free global unconditional 3-log Baker theorem (T18).** For all `n`, `H ≥ 4`,
`1 ≤ d, e ≤ 2^H`, `m < 2^n` with `m > globalThresholdT18 n H` and every `k`:
`|m log 2 + log e - k log 3 - log d| ≥ 2 ^ (-(1,980,000 n² H))`. -/
theorem three_log_baker_t18_global_unconditional {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : globalThresholdT18 n H < m) :
    (1 / 2 : ℝ) ^ sharpExponentT18 n H ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  unfold globalThresholdT18 at hthr
  split_ifs at hthr with h1 h2
  · exact three_log_baker_t18_sharp hd he hdH heH hH hmn h1 hthr
  · exact three_log_baker_t18_large hd he hdH heH hH hmn h2 hthr
  · exact three_log_baker_t18_all_heights hd he hdH heH hH hmn hthr

/-- Cap-free T18 theorem in closed logarithmic form: `n = ⌊log₂ m⌋ + 1`, `H = ⌈log₂ max(d, e)⌉ + 4`. -/
theorem three_log_baker_t18_global_log {d e k m : ℕ} (hd : 0 < d) (he : 0 < e)
    (hthr : globalThresholdT18 (Nat.log 2 m + 1) (Nat.clog 2 (max d e) + 4) < m) :
    (1 / 2 : ℝ) ^ sharpExponentT18 (Nat.log 2 m + 1) (Nat.clog 2 (max d e) + 4) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have h1 : max d e ≤ 2 ^ (Nat.clog 2 (max d e) + 4) :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact three_log_baker_t18_global_unconditional hd he ((le_max_left _ _).trans h1)
    ((le_max_right _ _).trans h1) (by omega) (Nat.lt_pow_succ_log_self (by norm_num) m) hthr

/-- Above the T18 global threshold the linear form never vanishes: `3^k d ≠ 2^m e`. -/
theorem collatz_ne_of_global_threshold_t18 {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : globalThresholdT18 n H < m) : 3 ^ k * d ≠ 2 ^ m * e := by
  intro heq
  have h := three_log_baker_t18_global_unconditional (k := k) hd he hdH heH hH hmn hthr
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have h2 : (k : ℝ) * Real.log 3 + Real.log d = m * Real.log 2 + Real.log e := by
    have h3 : ((3 ^ k * d : ℕ) : ℝ) = ((2 ^ m * e : ℕ) : ℝ) := by rw [heq]
    push_cast at h3
    have h4 := congrArg Real.log h3
    rwa [Real.log_mul (by positivity) hdR, Real.log_mul (by positivity) heR, Real.log_pow,
      Real.log_pow] at h4
  have h4 : (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d = 0 := by linarith
  rw [h4, abs_zero] at h
  exact absurd h (not_le.mpr (by positivity))

/-- **S-unit gap form (T18):** above `globalThresholdT18 n H`, `3^k d` and `2^m e` differ by at
least a `2^(-(1,980,000 n² H))` fraction of the smaller one. -/
theorem three_log_sunit_gap_t18 {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : globalThresholdT18 n H < m) :
    min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e) ≤
      2 ^ sharpExponentT18 n H * |(3 : ℝ) ^ k * d - (2 : ℝ) ^ m * e| := by
  have h := three_log_baker_t18_global_unconditional (k := k) hd he hdH heH hH hmn hthr
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have ha : (0 : ℝ) < 3 ^ k * d := by positivity
  have hb : (0 : ℝ) < 2 ^ m * e := by positivity
  have hΛ : (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d =
      Real.log (2 ^ m * e) - Real.log (3 ^ k * d) := by
    rw [Real.log_mul (by positivity) heR.ne', Real.log_mul (by positivity) hdR.ne',
      Real.log_pow, Real.log_pow]
    ring
  rw [hΛ] at h
  have h5 := gap_aux ha hb h
  have hpow : (2 : ℝ) ^ sharpExponentT18 n H * (1 / 2) ^ sharpExponentT18 n H = 1 := by
    rw [← mul_pow]; norm_num
  calc min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e)
      = 2 ^ sharpExponentT18 n H * (min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e) *
          (1 / 2) ^ sharpExponentT18 n H) := by rw [mul_left_comm, hpow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

set_option maxRecDepth 8000 in
/-- Above the T18 sharp threshold, `2^(-E₁₈)` strictly beats T14's two-sided Padé bound. -/
theorem three_log_t18_beats_two_sided {d e k m n H : ℕ} (he : 0 < e) (hn : 1 ≤ n)
    (hH : 1 ≤ H) (hthr : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m) :
    1 / (2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6) <
      ((1 / 2 : ℝ) ^ sharpExponentT18 n H) ^ 7 := by
  have h1 : sharpExponentT18 n H * 7 ≤ 82 * sharpLevelT18 n H ^ 2 * (H + 3) := by
    unfold sharpExponentT18 sharpLevelT18
    calc 1980000 * n ^ 2 * H * 7 = 13860000 * n ^ 2 * H ^ 1 := by ring
      _ ≤ 82 * 7728400 ^ 2 * n ^ 2 * H ^ 5 :=
        mono_le hn hH (by norm_num) le_rfl (by norm_num)
      _ = 82 * (7728400 * n * H ^ 2) ^ 2 * H := by ring
      _ ≤ 82 * (7728400 * n * H ^ 2) ^ 2 * (H + 3) := Nat.mul_le_mul_left _ (by omega)
  have hX : (2 : ℝ) ^ m ≤ ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) := by
    have h : 2 ^ m ≤ max (3 ^ k * d) (2 ^ m * e) :=
      (Nat.le_mul_of_pos_right _ he).trans (le_max_right _ _)
    calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by norm_cast
      _ ≤ _ := Nat.cast_le.mpr h
  have h2 : (2 : ℝ) ^ (sharpExponentT18 n H * 7) <
      2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6 := by
    calc (2 : ℝ) ^ (sharpExponentT18 n H * 7) < 2 ^ (400 + m * 6) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 400 * ((2 : ℝ) ^ m) ^ 6 := by rw [pow_add, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX 6) (by positivity)
  rw [← pow_mul, one_div_pow]
  exact one_div_lt_one_div_of_lt (by positivity) h2

/-- **Threshold-free all-`m` global three-logarithm theorem (T18).**
Matches T17's `three_log_all_m_global` API with `E₁₈(n, H) = 1,980,000 n² H`. -/
theorem three_log_all_m_t18 {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H)
    (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n) (hne : 3 ^ k * d ≠ 2 ^ m * e) :
    (1 / 2 : ℝ) ^ (if globalThresholdT18 n H < m then sharpExponentT18 n H else m + H + 2) ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| ∧
      (2 ^ 400 * (max d e) ^ 7 < max (3 ^ k * d) (2 ^ m * e) →
        1 / (2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6) ≤
            |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| ^ 7) ∧
      1 / ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ≤
          |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  refine ⟨?_, fun h => inhomogeneous_three_log_two_sided hd he hne h,
    three_log_liouville_all hd he hne⟩
  split_ifs with h
  · exact three_log_baker_t18_global_unconditional hd he hdH heH hH hmn h
  · exact three_log_all_m_bits hd he hdH heH hne

/-- **Single uniform exponent for every `m` (T18):** no threshold and no cap. -/
theorem three_log_all_m_t18_uniform {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H)
    (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n) (hne : 3 ^ k * d ≠ 2 ^ m * e) :
    (1 / 2 : ℝ) ^ (sharpExponentT18 n H + globalThresholdT18 n H + H + 2) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  refine le_trans ?_ (three_log_all_m_t18 hd he hdH heH hH hmn hne).1
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  split_ifs with h <;> omega

/-! ### Explicit T18 vs T17 comparisons and honest floor-gap walls -/

/-- `E₁₈(n, H) < E₁₇(n, H)` (by a factor exceeding `32 n`) for every `n, H ≥ 1`. -/
theorem sharpExponentT18_lt_t17 {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) :
    32 * n * sharpExponentT18 n H < sharpExponent n H := by
  unfold sharpExponentT18 sharpExponent
  have hpos : 0 < n ^ 3 * H := Nat.mul_pos (pow_pos hn 3) hH
  calc 32 * n * (1980000 * n ^ 2 * H) = 63360000 * (n ^ 3 * H) := by ring
    _ < 63600000 * (n ^ 3 * H) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = 63600000 * n ^ 3 * H := by ring

/-- `sharpLevelT18 n H < sharpLevel n H` (by a factor exceeding `2713 n²`) for every `n, H ≥ 1`. -/
theorem sharpLevelT18_lt_t17 {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) :
    2713 * n ^ 2 * sharpLevelT18 n H < sharpLevel n H := by
  unfold sharpLevelT18 sharpLevel
  have hpos : 0 < n ^ 3 * H ^ 2 := Nat.mul_pos (pow_pos hn 3) (pow_pos hH 2)
  calc 2713 * n ^ 2 * (7728400 * n * H ^ 2) = 20967149200 * (n ^ 3 * H ^ 2) := by ring
    _ < 20971520000 * (n ^ 3 * H ^ 2) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = 20971520000 * n ^ 3 * H ^ 2 := by ring

/-- **T18 strictly beats T17 on T17's exact domain.**
Under T17's exact hypotheses (`three_log_baker_sharp`), T18's exponent `E₁₈(n, H) = 1,980,000 n² H`
is strictly smaller than T17's `E₁₇(n, H) = 63,600,000 n³ H` (giving a strictly larger lower bound
`2^(-E₁₇) < 2^(-E₁₈) ≤ |Λ|`), and T18's level and threshold are both strictly below T17's. -/
theorem three_log_baker_t18_beats_t17 {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : sharpLevel n H ≤ 10 ^ 105)
    (hthr : 82 * sharpLevel n H ^ 2 * (H + 3) < m) :
    sharpExponentT18 n H < sharpExponent n H ∧
      (1 / 2 : ℝ) ^ sharpExponent n H < (1 / 2 : ℝ) ^ sharpExponentT18 n H ∧
      (1 / 2 : ℝ) ^ sharpExponentT18 n H ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hn1 : 1 ≤ n := bit_length_pos_t18 (by omega) hmn
  have hH1 : 1 ≤ H := by omega
  have hE_lt : sharpExponentT18 n H < sharpExponent n H := by
    have h := sharpExponentT18_lt_t17 hn1 hH1
    have h1 : sharpExponentT18 n H ≤ 32 * n * sharpExponentT18 n H :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hL_lt : sharpLevelT18 n H < sharpLevel n H := by
    have h := sharpLevelT18_lt_t17 hn1 hH1
    have h1 : sharpLevelT18 n H ≤ 2713 * n ^ 2 * sharpLevelT18 n H :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hthr18 : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m := by
    refine lt_of_le_of_lt ?_ hthr
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_lt.le 2))
  refine ⟨hE_lt, ?_, three_log_baker_t18_sharp hd he hdH heH hH hmn (hL_lt.le.trans hlevel) hthr18⟩
  rw [one_div_pow, one_div_pow]
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) hE_lt)

/-- **First admissible bit length at `H = 4` (T18):** drops from `n = 128` (T17), `n = 295` (T16),
and `n = 1740` (T15) down to **`n = 76`**, with level inside the sharp window `10^105`. -/
theorem t18_first_bit_length :
    (∀ n < 76, 2 ^ n ≤ 82 * (7728400 * n * 4 ^ 2) ^ 2 * (4 + 3) + 1) ∧
      82 * (7728400 * 76 * 4 ^ 2) ^ 2 * (4 + 3) + 1 < 2 ^ 76 ∧
      7728400 * 76 * 4 ^ 2 ≤ 10 ^ 105 := by
  decide +kernel

/-- **Honest bit-loss wall of T18:** every admissible instance (`H ≥ 4`, `m < 2^n`,
`m > 82 A₁₈² (H + 3)`) has `n ≥ 76`, `E₁₈(n, H) > 2^35` (`E₁₈(76, 4) = 45,745,920,000 ≈ 2^35.41`),
and `m > 2^75`. Thus T18's bound is never better than `2^(-2^35)`. -/
theorem t18_bit_loss_wall {m n H : ℕ} (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 82 * sharpLevelT18 n H ^ 2 * (H + 3) < m) :
    76 ≤ n ∧ 2 ^ 35 < sharpExponentT18 n H ∧ 2 ^ 75 < m := by
  have hmono : ∀ n', n' ≤ n → 82 * (7728400 * n' * 4 ^ 2) ^ 2 * (4 + 3) ≤
      82 * sharpLevelT18 n H ^ 2 * (H + 3) := by
    intro n' hn'
    unfold sharpLevelT18
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn') (Nat.pow_le_pow_left hH 2)) 2)) (by omega)
  have hn : 76 ≤ n := by
    by_contra hlt
    have h1 := t18_first_bit_length.1 n (by omega)
    have h2 := hmono n le_rfl
    omega
  refine ⟨hn, ?_, ?_⟩
  · unfold sharpExponentT18
    calc 2 ^ 35 < 1980000 * 76 ^ 2 * 4 := by norm_num
      _ ≤ 1980000 * n ^ 2 * H :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)) hH
  · calc 2 ^ 75 < 82 * (7728400 * 76 * 4 ^ 2) ^ 2 * (4 + 3) := by norm_num
      _ ≤ 82 * sharpLevelT18 n H ^ 2 * (H + 3) := hmono 76 hn
      _ < m := hthr

/-- **Honest gap to the Collatz `2^71` verification floor:** for every admissible T18 instance
(`n ≥ 76`, `H ≥ 4`) and every verification floor `2^F` with `F ≤ 2^35` (in particular `F = 71`),
T18's lower bound `2^(-E₁₈)` remains strictly below `m / 2^F` (hence T18 does NOT change any
closed circuit count!). -/
theorem t18_gap_to_floor {n H F m : ℕ} (hn : 76 ≤ n) (hH : 4 ≤ H) (hF : F ≤ 2 ^ 35)
    (hm : 1 ≤ m) : (1 / 2 : ℝ) ^ sharpExponentT18 n H < (m : ℝ) / 2 ^ F := by
  have hE : F < sharpExponentT18 n H := by
    unfold sharpExponentT18
    calc F ≤ 2 ^ 35 := hF
      _ < 1980000 * 76 ^ 2 * 4 := by norm_num
      _ ≤ 1980000 * n ^ 2 * H :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)) hH
  have h1 : (1 / 2 : ℝ) ^ sharpExponentT18 n H < 1 / 2 ^ F := by
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) hE)
  have h2 : (1 : ℝ) / 2 ^ F ≤ (m : ℝ) / 2 ^ F :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  exact lt_of_lt_of_le h1 h2

/-- **Benchmark comparison at `n = 76, 128, 295`, `H = 4`:**
* At `n = 76`: `2^35 < E₁₈(76, 4) < 2^36` (`45,745,920,000`),
* At `n = 128` (T17's first admissible point): `E₁₈` beats `E₁₇` by over `4,111×` (`2^36.91` vs `2^48.92`),
* At `n = 295` (T16's first admissible point): `E₁₈` beats `E₁₇` by over `9,475×` and `E₁₅` by over `2 × 10^17×`. -/
theorem t18_exponent_vs_t17_benchmarks :
    2 ^ 35 < sharpExponentT18 76 4 ∧ sharpExponentT18 76 4 < 2 ^ 36 ∧
      4111 * sharpExponentT18 128 4 < sharpExponent 128 4 ∧
      9475 * sharpExponentT18 295 4 < sharpExponent 295 4 ∧
      2 * 10 ^ 17 * sharpExponentT18 295 4 < 42000000 * 295 ^ 8 * 4 ^ 3 := by
  unfold sharpExponentT18 sharpExponent
  norm_num

end T18Sharp

end Collatz.Theory.SharperZeroEstimateAndFeldman

/-! ## Axiom audit: EVERY public theorem depends only on `[propext, Classical.choice, Quot.sound]`. -/

#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_zero
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_succ
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanEval_zero
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanEval_succ
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_eval_rat
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_eval_cast
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_eval_real
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_natDegree
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_leadingCoeff
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldmanPoly_coeff_nonneg
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_eval_nat_eq_choose
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_eval_int_mem_int
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_eval_abs_le
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_eval_int_abs_le_two_pow
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_majorant_bound
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_chu_vandermonde
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_lcm_clear_den
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_lcm_clear_den_three_pow
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_lcm_clear_den_285
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_cauchy_derivative_bound
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.trideg_zero
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.trideg_add
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.coeff_triPart
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triPart_add
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triPart_smul
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triPart_zero
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.isTriHomog_iff
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.isTriHomog_triPart
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.isTriHomog_mul
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triPart_mul_of_isTriHomog
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.sum_triPart_eq
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triExp_apply
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.trideg_triExp
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triExp_injective
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.finrank_triSub
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.isTriHomogIdeal_bot
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.isTriHomogIdeal_span
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.isTriHomogIdeal_sup
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.qDim_bot
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.qDim_anti
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.qDim_sup_singleton_prime
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.qDim_mono_of_notMem_vars
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.isTriHomog_of_dvd
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.minimalPrime_isTriHomog
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.sum_qDim_le_of_incomparable
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.ptIdeal_isTriHomog
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.ptIdeal_eq_ker
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.ptIdeal_notMem_vars
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.ptHom_of_isTriHomog
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.mem_ptIdeal_iff_evalTri
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_le_height_ptIdeal
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.card_le_qDim
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.qDim_span_pair_le
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.bezout_tri_good
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.bezout_tri_hit
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triShiftHom_comp
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triShiftHom_zero
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.evalTri_triShiftHom
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.triShiftHom_isTriHomog
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.exp_poly_vanish_nat
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.no_shift_invariant_curve
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.surface_shift_invariant_collinear
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.mem_rbox
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.card_rbox
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.grpPt_injOn
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.grpDiff_add_ne_zero
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.line_card_uv_le_of_level
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.zero_estimate_3d_sharp
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.threeLogZeroEstimate_collatz_3d
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.det_exp_feldman_fibered_add_error_le
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_collatz_det_liouville
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_minor_grid
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_collatz_feldman_of_det
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_collatz_feldman_of_zero_estimate
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.feldman_budget
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.two_log_fallback_of_mult_relation
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.sharpLevelT18_pos
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_engine
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_of_noSmallRelation
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_of_window
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_sharp
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_large
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_all_heights
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.globalThresholdT18_of_sharp_window
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.globalThresholdT18_ge
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_global_unconditional
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_global_log
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.collatz_ne_of_global_threshold_t18
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_sunit_gap_t18
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_t18_beats_two_sided
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_all_m_t18
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_all_m_t18_uniform
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.sharpExponentT18_lt_t17
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.sharpLevelT18_lt_t17
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.three_log_baker_t18_beats_t17
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.t18_first_bit_length
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.t18_bit_loss_wall
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.t18_gap_to_floor
#print axioms Collatz.Theory.SharperZeroEstimateAndFeldman.t18_exponent_vs_t17_benchmarks
