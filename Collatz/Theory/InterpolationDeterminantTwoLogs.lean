import Collatz.Theory.ChebyshevAndSharpPade

/-!
# Interpolation determinants for two logarithms

`two_log_interpolation_bound` proves the all-height bound with coefficient
145,000 and shift 1 directly from a nonzero integer interpolation minor at large
primitive heights. The analytic determinant bound and the two-block zero estimate
are independent of the bases. T5 covers the finite heights.

For the particular bases 2 and 3, `two_log_quadratic_bound` also gives coefficient
1 and shift 9/2 by applying T8. The file proves the exact comparison of both
floors with T8 and applies both estimates to closed circuit paths.
-/

namespace Collatz.Theory.InterpolationDeterminantTwoLogs

/-! ## Analytic determinant bound -/

section Interpolation

open Finset Filter
open scoped Topology

private theorem choose_two_le_sum_of_distinct_low {n : ℕ} (e : Fin n → ℕ)
    (he : ∀ i j, e i = e j → e i < n → i = j) : n.choose 2 ≤ ∑ i, e i := by
  let σ := Tuple.sort e
  let g := e ∘ σ
  have hg : Monotone g := Tuple.monotone_sort e
  have hmin (i : Fin n) : i.val ≤ g i := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i hi =>
        by_cases h : g i.succ < n+1
        · have hne : g i.castSucc ≠ g i.succ := by
            intro hEq
            apply (Fin.castSucc_lt_succ (i := i)).ne
            exact σ.injective (he _ _ hEq (le_of_eq hEq |>.trans_lt h))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt hi
            (lt_of_le_of_ne (hg Fin.castSucc_lt_succ.le) hne))
        · exact le_trans (Nat.le_of_lt i.succ.isLt) (by omega)
  calc
    n.choose 2 = ∑ i : Fin n, i.val := by
      simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
        (Finset.sum_range (n := n) id)
    _ ≤ ∑ i, g i := sum_le_sum fun i _ => hmin i
    _ = ∑ i, e i := Equiv.sum_comp σ e

private theorem det_modes_le {n : ℕ} (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hA : ∀ i j, |A i j| ≤ q ^ e i)
    (hrow : ∀ i j, e i = e j → e i < n → A i = A j) :
    |A.det| ≤ n.factorial * q ^ n.choose 2 := by
  classical
  by_cases hdet : A.det = 0
  · rw [hdet, abs_zero]
    positivity
  · have he (i j) (h : e i = e j) (hlt : e i < n) : i = j := by
      by_contra hne
      exact hdet (Matrix.det_zero_of_row_eq hne (hrow i j h hlt))
    calc
      |A.det| ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, |A (σ i) i| := by
        rw [Matrix.det_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        apply sum_congr rfl
        intro σ _
        change (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) _ = _
        rw [AbsoluteValue.map_units_int_smul, map_prod]
        rfl
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), q ^ (∑ i, e i) := by
        apply sum_le_sum
        intro σ _
        rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hA (σ i) i)
      _ ≤ n.factorial * q ^ n.choose 2 := by
        simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'
          (choose_two_le_sum_of_distinct_low e he)) (by positivity)

/-- A finite determinant expansion with common row profiles below degree `n`. Arbitrary
row-dependent terms are allowed starting at degree `n`. -/
theorem det_mode_sums_le {n : ℕ} {κ : Type*} [Fintype κ] (c : Fin n → κ → ℝ)
    (d : Fin n → κ → ℕ) (u : Fin n → κ → Fin n → ℝ) (v : ℕ → Fin n → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ i k j, |u i k j| ≤ q ^ d i k)
    (hv : ∀ i k, d i k < n → u i k = v (d i k)) :
    |(Matrix.of fun i j => ∑ k, c i k * u i k j).det| ≤
      (n.factorial * q ^ n.choose 2) * ∏ i, ∑ k, |c i k| := by
  classical
  let row (i : Fin n) (k : κ) (j : Fin n) := c i k * u i k j
  let D := (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap
  have hexpand : (Matrix.of fun i j => ∑ k, c i k * u i k j).det =
      ∑ r : Fin n → κ, (Matrix.of fun i j => row i (r i) j).det := by
    convert D.map_sum row using 1
    · change Matrix.det _ = Matrix.det _
      congr 1
      ext i j
      simp [row]
    · rfl
  rw [hexpand]
  calc
    _ ≤ ∑ r : Fin n → κ, |(Matrix.of fun i j => row i (r i) j).det| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n → κ, (n.factorial * q ^ n.choose 2) * ∏ i, |c i (r i)| := by
      apply sum_le_sum
      intro r _
      change |(Matrix.of fun i j => c i (r i) * (Matrix.of fun i j => u i (r i) j) i j).det| ≤ _
      rw [Matrix.det_mul_column, abs_mul, Finset.abs_prod, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine det_modes_le (fun i => d i (r i)) _ hq hq' (fun i j => hu i (r i) j) ?_
      intro i j h hlt
      change u i (r i) = u j (r j)
      rw [hv i _ hlt, hv j _ (h ▸ hlt), h]
    _ = _ := by rw [← mul_sum, Fintype.prod_sum]

/-- A determinant estimate for absolutely convergent row series at nodes of modulus
at most `q ≤ 1`. A rowwise perturbation of size `B i * q^n` contributes `B i` to
the coefficient majorant. -/
theorem det_series_add_error_le {n : ℕ} (c : Fin n → ℕ → ℝ) (d : Fin n → ℕ → ℕ)
    (t H B : Fin n → ℝ) (F E : Matrix (Fin n) (Fin n) ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : ∀ j, |t j| ≤ q) (hB : ∀ i, 0 ≤ B i)
    (hF : ∀ i j, HasSum (fun k => c i k * t j ^ d i k) (F i j))
    (hH : ∀ i, HasSum (fun k => |c i k|) (H i))
    (hE : ∀ i j, |E i j| ≤ B i * q ^ n) :
    |(F + E).det| ≤ (n.factorial * q ^ n.choose 2) * ∏ i, (H i + B i) := by
  classical
  let P (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k ∈ range m, c i k * t j ^ d i k
  have hP : Tendsto P atTop (𝓝 F) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (hF i j).tendsto_sum_nat
  have hcont : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => |(A + E).det| :=
    (continuous_id.add continuous_const).matrix_det.abs
  refine le_of_tendsto' (hcont.continuousAt.tendsto.comp hP) fun m => ?_
  let coeff (i : Fin n) : Option (Fin m) → ℝ
    | none => B i
    | some k => c i k
  let deg (i : Fin n) : Option (Fin m) → ℕ
    | none => n
    | some k => d i k
  let shape (i : Fin n) : Option (Fin m) → Fin n → ℝ
    | none => fun j => E i j / B i
    | some k => fun j => t j ^ d i k
  have hu (i k j) : |shape i k j| ≤ q ^ deg i k := by
    cases k with
    | none =>
      change |E i j / B i| ≤ q ^ n
      rcases (hB i).eq_or_lt with h | h
      · simp [← h, hq]
      · rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm]
        exact hE i j
    | some k =>
      simpa only [shape, deg, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (ht j) (d i k)
  have havg := det_mode_sums_le coeff deg shape (fun b j => t j ^ b) hq hq' hu
    (by intro i k hk; cases k with
        | none => exact (Nat.lt_irrefl n hk).elim
        | some k => rfl)
  have hrec (i j) : B i * (E i j / B i) = E i j := by
    rcases (hB i).eq_or_lt with h | h
    · have hz := hE i j
      simp [← h] at hz ⊢
      exact hz.symm
    · field_simp
  have hmat : (Matrix.of fun i j => ∑ k, coeff i k * shape i k j) = P m + E := by
    ext i j
    rw [Matrix.of_apply, Fintype.sum_option]
    change B i * (E i j / B i) + (∑ k : Fin m, c i k * t j ^ d i k) =
      (∑ k ∈ range m, c i k * t j ^ d i k) + E i j
    rw [hrec, Finset.sum_range]
    exact add_comm _ _
  rw [hmat] at havg
  apply havg.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => abs_nonneg _)
  intro i _
  rw [Fintype.sum_option]
  change |B i| + ∑ k : Fin m, |c i k| ≤ H i + B i
  rw [abs_of_nonneg (hB i), add_comm, ← Finset.sum_range (fun k => |c i k|)]
  exact add_le_add_left (sum_le_hasSum _ (fun _ _ => abs_nonneg _) (hH i)) _

/-- Exponential-polynomial interpolation on a real interval with entrywise error.
The only radius loss outside the row majorants is the triangular power of `q`. -/
theorem det_exp_polynomial_add_error_le {n : ℕ} (d : Fin n → ℕ)
    (lam t B : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) {q R : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hR : 0 < R) (ht : ∀ j, |t j| ≤ q * R)
    (hB : ∀ i, 0 ≤ B i) (hE : ∀ i j, |E i j| ≤ B i * q ^ n) :
    |(Matrix.of fun i j => t j ^ d i * Real.exp (lam i * t j) + E i j).det| ≤
      (n.factorial * q ^ n.choose 2) * ∏ i, (R ^ d i * Real.exp (|lam i| * R) + B i) := by
  let c (i : Fin n) (k : ℕ) := R ^ d i * (lam i * R) ^ k / k.factorial
  let x (j : Fin n) := t j / R
  have hx (j) : |x j| ≤ q := by
    rw [show |x j| = |t j| / R by simp [x, abs_div, abs_of_pos hR], div_le_iff₀ hR]
    exact ht j
  apply det_series_add_error_le c (fun i k => d i + k) x _ B
    (Matrix.of fun i j => t j ^ d i * Real.exp (lam i * t j)) E hq.le hq' hx hB _ _ hE
  · intro i j
    rw [Matrix.of_apply, Real.exp_eq_exp_ℝ]
    apply ((NormedSpace.expSeries_div_hasSum_exp (lam i * t j)).mul_left (t j ^ d i)).congr_fun
    intro k
    simp only [c, x, pow_add, div_pow, mul_pow]
    field_simp
  · intro i
    rw [Real.exp_eq_exp_ℝ]
    apply ((NormedSpace.expSeries_div_hasSum_exp (|lam i| * R)).mul_left (R ^ d i)).congr_fun
    intro k
    simp [c, abs_div, abs_mul, abs_pow, abs_of_pos hR, mul_div_assoc]

end Interpolation

/-! ## The two-block zero estimate and the integer minor -/

section ZeroEstimate

open Polynomial Matrix Finset

/-- Two-block zero estimate on the additive–multiplicative group. The first block has
distinct multiplicative coordinates; the second block has more distinct additive coordinates
than the sum of the degrees of the coefficient polynomials. -/
theorem twoBlock_zero_estimate {F : Type*} [Field F] {L : ℕ} {ι : Type*} [Fintype ι]
    (Q : Fin L → F[X]) (x y : Fin L → F) (u v : ι → F)
    (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (hu : Function.Injective u) (hv0 : ∀ i, v i ≠ 0)
    (hcard : ∑ j, (Q j).natDegree < Fintype.card ι)
    (hvan : ∀ i t, ∑ j : Fin L, (Q j).eval (u t + x i) * (y i * v t) ^ (j : ℕ) = 0) :
    ∀ j, Q j = 0 := by
  classical
  by_contra! hn
  obtain ⟨j₀, hj₀⟩ := hn
  let B (j : Fin L) : F[X] := if Q j = 0 then 1 else Q j
  have hB (j) : B j ≠ 0 := by simp [B]; split_ifs <;> simp_all
  have hdB (j) : (B j).natDegree = (Q j).natDegree := by
    by_cases h : Q j = 0 <;> simp [B, h]
  let A : Matrix (Fin L) (Fin L) F[X] :=
    of fun i j => (taylor (x i) (B j)) * C (y i ^ (j : ℕ))
  have ha (i j) : A i j ≠ 0 := by
    simp only [A, of_apply, ne_eq, mul_eq_zero, taylor_eq_zero, C_eq_zero]
    exact not_or_intro (hB j) (pow_ne_zero _ (hy0 i))
  have hdeg (i j) : (A i j).natDegree = (Q j).natDegree := by
    simp only [A, of_apply, natDegree_mul_C (pow_ne_zero _ (hy0 i)), natDegree_taylor, hdB]
  have hlc (i j) : (A i j).leadingCoeff = (B j).leadingCoeff * y i ^ (j : ℕ) := by
    simp [A, leadingCoeff_mul, leadingCoeff_taylor]
  let d := ∑ j, (Q j).natDegree
  have hprod (g : Equiv.Perm (Fin L)) : (∏ j, A (g j) j).natDegree = d := by
    rw [natDegree_prod _ _ fun j _ => ha _ _]; simp [d, hdeg]
  have hd : A.det.natDegree ≤ d := by
    rw [det_apply]
    apply natDegree_sum_le_of_forall_le
    intro g _
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h, hprod, Units.neg_smul]
  have hc : A.det.coeff d = (∏ j, (B j).leadingCoeff) * (vandermonde y).det := by
    rw [← det_mul_row, det_apply, det_apply, finsetSum_coeff]
    apply sum_congr rfl
    intro g _
    rw [AddMonoidAlgebra.coeff_smul_apply, ← hprod g, coeff_natDegree, leadingCoeff_prod]
    simp only [of_apply, vandermonde_apply, hlc]
  have hne : A.det ≠ 0 := by
    intro he
    rw [he, coeff_zero] at hc
    exact (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => leadingCoeff_ne_zero.mpr (hB j))
      (det_vandermonde_ne_zero_iff.mpr hy)) hc.symm
  apply hne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu _ (hd.trans_lt hcard)
  intro t
  let w (j : Fin L) : F := if Q j = 0 then 0 else v t ^ (j : ℕ)
  let D : Matrix (Fin L) (Fin L) F := A.map (evalRingHom (u t))
  have hw : w ≠ 0 := by
    intro he
    exact pow_ne_zero _ (hv0 t) (by simpa [w, hj₀] using congrFun he j₀)
  have hD : D *ᵥ w = 0 := by
    ext i
    change ∑ j, D i j * w j = 0
    rw [← hvan i t]
    apply sum_congr rfl
    intro j _
    by_cases h : Q j = 0 <;>
      simp [D, A, B, w, h, taylor_apply, eval_comp, mul_pow, mul_assoc]
  change (evalRingHom (u t)) A.det = 0
  rw [RingHom.map_det]
  by_contra h
  exact hw (Matrix.eq_zero_of_mulVec_eq_zero (M := D) h hD)

/-- The monomial interpolation matrix, indexed by the two degrees and by a family of nodes. -/
def gridInterpolationMatrix {F I : Type*} [CommRing F] (k l : ℕ) (X Y : I → F) :
    Matrix (Fin k × Fin l) I F :=
  of fun ij t => X t ^ (ij.1 : ℕ) * Y t ^ (ij.2 : ℕ)

/-- The two cardinality tests imply full row rank on any grid containing the two-block sums. -/
theorem gridInterpolation_independent {F I T : Type*} [Field F] [Fintype T] {k l : ℕ}
    (X Y : I → F) (x y : Fin l → F) (u v : T → F) (node : Fin l → T → I)
    (hX : ∀ i t, X (node i t) = u t + x i)
    (hY : ∀ i t, Y (node i t) = y i * v t)
    (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (hu : Function.Injective u) (hv0 : ∀ t, v t ≠ 0)
    (hcard : (k - 1) * l < Fintype.card T) :
    LinearIndependent F (gridInterpolationMatrix k l X Y).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let Q (j : Fin l) : F[X] := ∑ i : Fin k, monomial (i : ℕ) (c (i, j))
  have hdeg (j) : (Q j).natDegree ≤ k - 1 := by
    apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_monomial_le _).trans (by have := i.isLt; omega)
  have hcard' : ∑ j, (Q j).natDegree < Fintype.card T :=
    lt_of_le_of_lt (calc
      _ ≤ ∑ _j : Fin l, (k-1) := sum_le_sum fun j _ => hdeg j
      _ = _ := by simp [Nat.mul_comm]) hcard
  have hall := twoBlock_zero_estimate Q x y u v hy hy0 hu hv0 hcard' (by
    intro i t
    have ht := congrFun hc (node i t)
    simp only [Matrix.row, gridInterpolationMatrix, Pi.zero_apply, Fintype.sum_prod_type] at ht
    rw [sum_comm] at ht
    simpa [Q, eval_finsetSum, eval_monomial, sum_mul, mul_assoc, hX, hY] using ht)
  intro ij
  rcases ij with ⟨i, j⟩
  simpa only [Q, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj, sum_ite_eq', mem_univ,
    ite_true, coeff_zero] using
    congrArg (fun p : F[X] => p.coeff (i : ℕ)) (hall j)

/-- Extract a square nonzero minor from any finite field matrix with independent rows. -/
theorem exists_nonzero_column_minor {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I] (A : Matrix I J F) (h : LinearIndependent F A.row) :
    ∃ e : I ↪ J, (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨T, f, hf, hs, hi⟩ := exists_linearIndependent' F A.col
  let _ := Fintype.ofInjective f hf
  have hcard : Fintype.card I = Fintype.card T := by
    rw [← h.rank_matrix, A.rank_eq_finrank_span_cols, ← hs, finrank_span_eq_card hi]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨e.toEmbedding.trans ⟨f, hf⟩, nonsingular_iff_det_ne_zero.mp ?_⟩
  exact Nonsingular.of_linearIndependent_col (hi.comp _ e.injective)

/-- An integer minor for the Laurent grid with first block along the first axis and
second block a square. Its additive coordinates are required to be distinct only on
that second block. -/
theorem twoLog_grid_minor (K S : ℤ) (J L U : ℕ)
    (hcard : (J - 1) * L < U * U)
    (hu : Function.Injective (fun t : Fin U × Fin U =>
      (t.1.val : ℤ) * K + (t.2.val : ℤ) * S)) :
    ∃ e : (Fin J × Fin L) ↪ (Fin (U+L) × Fin U),
      ((gridInterpolationMatrix J L
        (fun t : Fin (U+L) × Fin U => (t.1.val : ℤ) * K + (t.2.val : ℤ) * S)
        (fun t => (2 : ℤ) ^ t.1.val * 3 ^ t.2.val)).submatrix id e).det ≠ 0 := by
  classical
  let x (i : Fin L) : ℚ := i.val * (K : ℚ)
  let y (i : Fin L) : ℚ := 2 ^ i.val
  let u (t : Fin U × Fin U) : ℚ := t.1.val * (K : ℚ) + t.2.val * (S : ℚ)
  let v (t : Fin U × Fin U) : ℚ := 2 ^ t.1.val * 3 ^ t.2.val
  let X (t : Fin (U+L) × Fin U) : ℚ := t.1.val * (K : ℚ) + t.2.val * (S : ℚ)
  let Y (t : Fin (U+L) × Fin U) : ℚ := 2 ^ t.1.val * 3 ^ t.2.val
  let node (i : Fin L) (t : Fin U × Fin U) : Fin (U+L) × Fin U :=
    (⟨t.1.val + i.val, by have := i.isLt; have := t.1.isLt; omega⟩, t.2)
  have hi := gridInterpolation_independent (k := J) X Y x y u v node
    (by intro i t; simp [X, x, u, node]; ring)
    (by intro i t; simp [Y, y, v, node, pow_add]; ring)
    (fun _ _ he => Fin.ext (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2)
      (by norm_num) he))
    (by intro i; exact pow_ne_zero _ (by norm_num))
    (by intro a b he; apply hu; dsimp [u] at he; dsimp; exact_mod_cast he)
    (by intro t; dsimp [v]; positivity)
    (by simpa using hcard)
  obtain ⟨e, he⟩ := exists_nonzero_column_minor _ hi
  refine ⟨e, fun h => he ?_⟩
  have hc := congrArg (Int.castRingHom ℚ) h
  rw [RingHom.map_det_submatrix, map_zero] at hc
  convert hc using 2
  ext ij t
  simp [gridInterpolationMatrix, X, Y]

/-- Enumerate both axes of the integer minor by the same finite ordinal. -/
theorem twoLog_grid_minor_fin {J L U K S : ℕ} (hLU : L ≤ U)
    (hcard : (J - 1) * L < U * U)
    (hu : Function.Injective (fun t : Fin U × Fin U =>
      (t.1.val : ℤ) * K + (t.2.val : ℤ) * S)) :
    ∃ d j r s : Fin (J*L) → ℕ,
      (∀ i, d i ≤ J) ∧ (∀ i, j i ≤ L) ∧
      (∀ c, r c ≤ 2*U) ∧ (∀ c, s c ≤ 2*U) ∧
      (of fun i c => ((r c : ℤ)*K + (s c : ℤ)*S) ^ d i *
        ((2 : ℤ) ^ r c * 3 ^ s c) ^ j i).det ≠ 0 := by
  obtain ⟨f, hf⟩ := twoLog_grid_minor K S J L U hcard hu
  let e : Fin (J*L) ≃ Fin J × Fin L := finProdFinEquiv.symm
  refine ⟨fun i => (e i).1.val, fun i => (e i).2.val,
    fun c => (f (e c)).1.val, fun c => (f (e c)).2.val,
    fun i => (e i).1.isLt.le, fun i => (e i).2.isLt.le,
    fun c => ?_, fun c => ?_, ?_⟩
  · change (f (e c)).1.val ≤ 2*U
    have := (f (e c)).1.isLt; omega
  · change (f (e c)).2.val ≤ 2*U
    have := (f (e c)).2.isLt; omega
  rw [← det_submatrix_equiv_self e] at hf
  exact hf

end ZeroEstimate

/-! ## The additive coordinate and its multiplicative perturbation -/

section Grid

/-- Coprimality gives distinct additive coordinates as soon as the second
coordinate runs over fewer than or exactly `K` consecutive integers. -/
theorem grid_additive_injective {K S U : ℕ} (hk : 0 < K) (hc : K.Coprime S) (hu : U ≤ K) :
    Function.Injective (fun t : Fin U × Fin U => (t.1 : ℤ) * K + (t.2 : ℤ) * S) := by
  rintro ⟨r,s⟩ ⟨r',s'⟩ h
  dsimp only at h
  have hn : r.val * K + s.val * S = r'.val * K + s'.val * S := by exact_mod_cast h
  have hm : s.val * S ≡ s'.val * S [MOD K] := by
    simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % K) hn
  have hs := Nat.ModEq.cancel_right_of_coprime hc hm
  change s.val % K = s'.val % K at hs
  rw [Nat.mod_eq_of_lt (s.isLt.trans_le hu), Nat.mod_eq_of_lt (s'.isLt.trans_le hu)] at hs
  have he : s = s' := Fin.ext hs
  subst s'
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel hn))) rfl

/-- The interpolation matrix entry splits exactly into its value on the
one-dimensional exponential curve and a factor involving the linear form. -/
theorem twoLog_grid_factorization (K S r s j : ℕ) (hk : 0 < K) :
    (((2 : ℝ)^r * 3^s)^j) =
      Real.exp ((j * Real.log 2 / K) * (r * (K : ℝ) + s * S)) *
      Real.exp (j * s * ((K : ℝ) * Real.log 3 - S * Real.log 2) / K) := by
  rw [← Real.exp_add]
  have h : (j * Real.log 2 / K) * (r * (K : ℝ) + s * S) +
      j * s * ((K : ℝ) * Real.log 3 - S * Real.log 2) / K =
      (j : ℝ) * (r * Real.log 2 + s * Real.log 3) := by
    field_simp [show (K : ℝ) ≠ 0 by positivity]
    ring
  rw [h, Real.exp_nat_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- Every entry of an integer interpolation minor is close to an exponential
polynomial. The tolerance is measured in units of that row's majorant at `R`. -/
theorem twoLog_grid_entry_error {K S r s i j : ℕ} (hk : 0 < K) {R ε : ℝ}
    (hx : (r : ℝ) * K + s * S ≤ R) (hε : ε ≤ 1)
    (hsmall : 2 * |(j : ℝ) * s * ((K : ℝ) * Real.log 3 - S * Real.log 2) / K| ≤ ε) :
    let x := (r : ℝ) * K + s * S
    let l := (j : ℝ) * Real.log 2 / K
    |x^i * ((2 : ℝ)^r * 3^s)^j - x^i * Real.exp (l*x)| ≤
      R^i * Real.exp (|l| * R) * ε := by
  dsimp only
  let x := (r : ℝ) * K + s * S
  let l := (j : ℝ) * Real.log 2 / K
  let v := (j : ℝ) * s * ((K : ℝ) * Real.log 3 - S * Real.log 2) / K
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hv : |v| ≤ 1 := by linarith [abs_nonneg v, show 2 * |v| ≤ ε from hsmall]
  have he : |Real.exp v - 1| ≤ ε := (Real.abs_exp_sub_one_le hv).trans hsmall
  rw [twoLog_grid_factorization K S r s j hk]
  change |x^i * (Real.exp (l*x) * Real.exp v) - x^i * Real.exp (l*x)| ≤ _
  rw [show x^i * (Real.exp (l*x) * Real.exp v) - x^i * Real.exp (l*x) =
    (x^i * Real.exp (l*x)) * (Real.exp v - 1) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ x^i * Real.exp (l*x) by positivity)]
  change _ ≤ R^i * Real.exp (|l| * R) * ε
  rw [abs_of_nonneg hl0]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx0 hx i)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hl0)) (Real.exp_pos _).le
    (pow_nonneg (hx0.trans hx) _)) he (abs_nonneg _) (mul_nonneg (pow_nonneg (hx0.trans hx) _) (Real.exp_pos _).le)

end Grid

section Minor

open Finset Matrix

/-- A nonzero arithmetic minor forces a quantitative lower bound on the linear
form whenever the displayed determinant majorant is less than one. -/
theorem twoLog_minor_gap {N J L U K S : ℕ} (hk : 0 < K) (hu : 0 < U)
    (hSK : S ≤ 2*K) (d j r s : Fin N → ℕ) (hd : ∀ i, d i ≤ J) (hj : ∀ i, j i ≤ L)
    (hr : ∀ c, r c ≤ 2*U) (hs : ∀ c, s c ≤ 2*U)
    (hnz : (Matrix.of fun i c => ((r c : ℤ)*K + s c*S)^d i *
        ((2 : ℤ)^r c * 3^s c)^j i).det ≠ 0)
    (hbudget : (N.factorial : ℝ) * (1/2 : ℝ)^N.choose 2 *
        (2 * (12 * (U : ℝ) * K)^J * Real.exp (12 * (U : ℝ) * L))^N < 1) :
    (1/2 : ℝ)^N < 4 * (L : ℝ) * U * |(S : ℝ)*Real.log 2 - K*Real.log 3| := by
  classical
  by_contra! h
  let M : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i c =>
    ((r c : ℤ)*K + s c*S)^d i * ((2 : ℤ)^r c * 3^s c)^j i
  let x (c : Fin N) := (r c : ℝ)*K + s c*S
  let freq (i : Fin N) := (j i : ℝ) * Real.log 2 / K
  let R := 12 * (U : ℝ) * K
  let B (i : Fin N) := R^(d i) * Real.exp (|freq i| * R)
  let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i c =>
    x c^(d i) * ((2 : ℝ)^r c * 3^s c)^j i - x c^(d i) * Real.exp (freq i * x c)
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hU : (1 : ℝ) ≤ U := by exact_mod_cast hu
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith [mul_le_mul hU hK (by norm_num) (by positivity)]
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hq : (1/2 : ℝ)^N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 (c) : 0 ≤ x c := by dsimp [x]; positivity
  have hrad (c) : |x c| ≤ (1/2 : ℝ)*R := by
    rw [abs_of_nonneg (hx0 _)]
    have hr' : (r c : ℝ) ≤ 2*U := by exact_mod_cast hr c
    have hs' : (s c : ℝ) ≤ 2*U := by exact_mod_cast hs c
    have hSK' : (S : ℝ) ≤ 2*K := by exact_mod_cast hSK
    dsimp [x, R]
    nlinarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg K (α := ℝ)),
      mul_le_mul hs' hSK' (Nat.cast_nonneg S) (by positivity : 0 ≤ 2*(U : ℝ))]
  have hB (i) : 0 ≤ B i := by dsimp [B]; positivity
  have hE (i c) : |E i c| ≤ B i * (1/2 : ℝ)^N := by
    apply twoLog_grid_entry_error hk ((le_abs_self _).trans ((hrad c).trans (by linarith))) hq
    have hj' : (j i : ℝ) ≤ L := by exact_mod_cast hj i
    have hs' : (s c : ℝ) ≤ 2*U := by exact_mod_cast hs c
    simp only [abs_div, abs_mul, Nat.abs_cast, abs_sub_comm ((K : ℝ) * Real.log 3)]
    apply le_trans _ h
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul hj' hs' (by positivity) (by positivity))
      (abs_nonneg ((S : ℝ)*Real.log 2 - K*Real.log 3))
    have hw := div_le_self (a := (j i : ℝ) * s c *
      |(S : ℝ)*Real.log 2 - K*Real.log 3|) (by positivity) hK
    linarith
  have heval := det_exp_polynomial_add_error_le d freq x B E (by norm_num : 0 < (1/2 : ℝ)) (by norm_num) hR hrad hB hE
  have heq : (Matrix.of fun i c => x c ^ d i * Real.exp (freq i * x c) + E i c) =
      M.map (fun z => (z : ℝ)) := by
    ext i c
    simp [M, E, x]
  rw [heq, ← Int.cast_det] at heval
  have hone : (1 : ℝ) ≤ |(M.det : ℝ)| := by
    have hv : 1 ≤ |M.det| := by
      have hp := abs_pos.mpr (show M.det ≠ 0 from hnz)
      omega
    exact_mod_cast hv
  have hrow (i) : R^d i * Real.exp (|freq i| * R) + B i ≤
      2 * R^J * Real.exp (12 * (U : ℝ)*L) := by
    have hl : 0 ≤ freq i := by dsimp [freq]; positivity
    have hj' : (j i : ℝ) ≤ L := by exact_mod_cast hj i
    have hfreq : |freq i| * R ≤ 12 * (U : ℝ) * L := by
      rw [abs_of_nonneg hl]
      have hcancel : freq i * R = (j i : ℝ) * Real.log 2 * (12 * U) := by
        dsimp [R, freq]
        field_simp [show (K : ℝ) ≠ 0 by positivity]
    
      rw [hcancel]
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul hj' hl2 (Real.log_nonneg (by norm_num)) (by positivity))
        (by positivity : 0 ≤ 12 * (U : ℝ))]
    have hb := mul_le_mul (pow_le_pow_right₀ hR1 (hd i)) (Real.exp_le_exp.mpr hfreq)
      (Real.exp_pos _).le (pow_nonneg hR.le J)
    dsimp [B]
    linarith
  have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N)))
    (fun i _ => add_nonneg (hB i) (hB i)) (fun i _ => hrow i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact (not_lt_of_ge (hone.trans (heval.trans
    (mul_le_mul_of_nonneg_left hprod (by positivity))))) hbudget

/-- The two-block zero estimate and the analytic determinant inequality give
a lower bound on the two-log form for every admissible grid. -/
theorem twoLog_grid_gap {J L U K S : ℕ} (hk : 0 < K) (hu : 0 < U)
    (hc : K.Coprime S) (huK : U ≤ K) (hSK : S ≤ 2*K) (hLU : L ≤ U)
    (hcard : (J-1)*L < U*U)
    (hbudget : ((J*L).factorial : ℝ) * (1/2 : ℝ)^((J*L).choose 2) *
        (2 * (12 * (U : ℝ) * K)^J * Real.exp (12 * (U : ℝ)*L))^(J*L) < 1) :
    (1/2 : ℝ)^(J*L) < 4 * (L : ℝ) * U * |(S : ℝ)*Real.log 2 - K*Real.log 3| := by
  obtain ⟨d, j, r, s, hd, hj, hr, hs, hm⟩ :=
    twoLog_grid_minor_fin hLU hcard (grid_additive_injective hk hc huK)
  exact twoLog_minor_gap hk hu hSK d j r s hd hj hr hs hm hbudget

end Minor

/-! ## Effective parameters for positive integer denominators -/

open Real

/-- It suffices to prove the quadratic-log floor on primitive pairs in the
large-denominator range. The finite range uses T5's rational approximation. -/
theorem quadratic_bound_of_primitive_large {C : ℝ} (hC : 1000 ≤ C)
    (primitive : ∀ (S K : ℕ), Nat.Coprime K S → 10^100 < K → K ≤ S → S ≤ 2*K →
      exp (-C * (log K + 1)^2) ≤ |(S : ℝ) * log 2 - K * log 3|)
    (S K : ℕ) (hk : 0 < K) :
    exp (-C * (log K + 1)^2) ≤ |(S : ℝ) * log 2 - K * log 3| := by
  obtain ⟨g, k, s, hg, hcop, hkg, hsg⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left S hk)
  have hk' : 0 < k := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hkg
    omega
  have hkg' : k ≤ K := hkg ▸ Nat.le_mul_of_pos_right k hg
  have hnonneg : 0 ≤ log (k : ℝ) := log_nonneg (by exact_mod_cast hk')
  have hsq : (1 : ℝ) ≤ (log k + 1)^2 := by nlinarith [sq_nonneg (log k)]
  have hfinite : exp (-C * (log k + 1)^2) ≤ 1 / (10 : ℝ)^110 := by
    apply (le_log_iff_exp_le (by positivity)).mp
    rw [one_div, log_inv, log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ C), hC,
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hred : exp (-C * (log k + 1)^2) ≤ |(s : ℝ) * log 2 - k * log 3| := by
    by_cases hsmall : k ≤ 10^100
    · exact hfinite.trans (EffectiveIrrationality.finite_two_log_bound hk' hsmall)
    by_cases hr : k ≤ s ∧ s ≤ 2*k
    · exact primitive s k hcop (by omega) hr.1 hr.2
    exact (hfinite.trans (by norm_num : 1 / (10 : ℝ)^110 ≤ 1/3)).trans
      (EffectiveIrrationality.Gelfond.one_third_le_abs_lam_of_range hk' (by omega))
  have hlog : log (k : ℝ) ≤ log K :=
    log_le_log (by exact_mod_cast hk') (by exact_mod_cast hkg')
  have hmono : exp (-C * (log K + 1)^2) ≤ exp (-C * (log k + 1)^2) := by
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    gcongr
  have heq : (S : ℝ) * log 2 - K * log 3 = ((s : ℝ) * log 2 - k * log 3) * g := by
    rw [hkg, hsg, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g)]
  exact (hmono.trans hred).trans
    (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hg))

set_option exponentiation.threshold 512 in
/-- Dyadic height estimates for grids whose side is 302 times the bit length. -/
theorem dyadic_height_bounds {K : ℕ} (hK : 10^100 < K) :
    let t := Nat.log 2 K + 1
    320 ≤ t ∧ 12 * 302 * t ≤ K ∧ (t : ℝ) ≤ 29/20 * (Real.log K + 1) ∧ K ≤ 2^t := by
  let n := Nat.log 2 K
  have hn : 319 ≤ n := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((by decide : 2^319 ≤ 10^100).trans hK.le)
  have hpow : 2^n ≤ K := Nat.pow_log_le_self 2 (by omega)
  have haux (m : ℕ) (hm : 319 ≤ m) : 12 * 302 * (m+1) ≤ 2^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih => rw [pow_succ]; omega
  refine ⟨by change 320 ≤ n+1; omega, (haux n hn).trans hpow, ?_,
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le⟩
  have hr : (2 : ℝ)^n ≤ K := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hlog
  have hlogLower : (20/29 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  change ((n+1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith [mul_le_mul_of_nonneg_left hlogLower (Nat.cast_nonneg (α := ℝ) n)]

/-- Convert the dyadic error allowance of the square grid into a single
quadratic in the natural logarithm of the denominator. -/
private theorem dyadic_error_budget {t K : ℕ}
    (ht : (t : ℝ) ≤ 29/20 * (Real.log K + 1)) :
    4 * ((4*t : ℕ) : ℝ) * ((302*t : ℕ) : ℝ) *
      Real.exp (-145000 * (Real.log K + 1)^2) ≤
      (1/2 : ℝ)^((22801*t)*(4*t)) := by
  let N := (22801*t)*(4*t)
  let H := Real.log K + 1
  have hN : (N : ℝ) = 91204 * (t : ℝ)^2 := by dsimp [N]; push_cast; ring
  have ht2 : (t : ℝ)^2 ≤ (29/20)^2 * H^2 := by
    have hm := mul_le_mul ht ht (Nat.cast_nonneg t) ((Nat.cast_nonneg t).trans ht)
    nlinarith
  have hlog := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg N (α := ℝ))
  push_cast
  change 4 * (4*(t : ℝ)) * (302*t) * Real.exp (-145000 * H^2) ≤ (1/2 : ℝ)^N
  calc
    _ ≤ Real.exp (4 * (4*(t : ℝ)) * (302*t)) * Real.exp (-145000 * H^2) := by
      exact mul_le_mul_of_nonneg_right ((lt_add_one _).le.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
    _ = Real.exp (4 * (4*(t : ℝ)) * (302*t) + -145000 * H^2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((N : ℝ) * Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hlog, hN, ht2, sq_nonneg H]
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
                simp

/-- The determinant majorant at the square grid parameters is strictly below the
least absolute value of a nonzero integer. -/
theorem twoLog_dyadic_budget {K t : ℕ} (ht : 320 ≤ t)
    (hKt : K ≤ 2^t) :
    let J := 22801*t
    let L := 4*t
    let U := 302*t
    let N := J*L
    (N.factorial : ℝ) * (1/2 : ℝ)^N.choose 2 *
        (2 * (12*(U : ℝ)*K)^J * Real.exp (12*(U : ℝ)*L))^N < 1 := by
  let J := 22801*t
  let L := 4*t
  let U := 302*t
  let N := J*L
  let a := 17+2*t
  let b := 1+(t+t/15)*J+70*U*t
  change (N.factorial : ℝ) * (1/2 : ℝ)^N.choose 2 *
        (2 * (12*(U : ℝ)*K)^J * Real.exp (12*(U : ℝ)*L))^N < 1
  have ht2 : t ≤ 2^t := t.lt_two_pow_self.le
  have hn2 : N ≤ 2^a := by
    calc
      N = 91204 * (t * t) := by dsimp [N,J,L]; ring
      _ ≤ 2^17 * (t*t) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2^17 * (2^t * 2^t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht2 ht2)
      _ = 2^a := by rw [← pow_add, ← pow_add]; dsimp [a]; congr 1; omega
  have hf : (N.factorial : ℝ) ≤ (2 : ℝ)^(a*N) := by
    exact_mod_cast (calc
      N.factorial ≤ N^N := N.factorial_le_pow
      _ ≤ (2^a)^N := Nat.pow_le_pow_left hn2 _
      _ = 2^(a*N) := (pow_mul _ _ _).symm)
  have hR : 12*(U : ℝ)*K ≤ (2 : ℝ)^(t+t/15) := by
    have haux (m : ℕ) (hm : 21 ≤ m) : 12*302*15*(m+1) ≤ 2^m := by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m _ ih => rw [pow_succ]; omega
    have hh := haux (t/15) (by omega)
    have hs : 12*U ≤ 2^(t/15) := by dsimp [U]; omega
    rw [add_comm, pow_add]
    exact_mod_cast Nat.mul_le_mul hs hKt
  have hexp : Real.exp (12*(U : ℝ)*L) ≤ (2 : ℝ)^(70*U*t) := by
    have hx : 12 * (U : ℝ) * L ≤ ((70*U*t : ℕ) : ℝ) * Real.log 2 := by
      dsimp [L]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : 24/35 ≤ Real.log 2)
        (show 0 ≤ 70*(U : ℝ)*t by positivity)]
    simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))] using
      Real.exp_le_exp.mpr hx
  have hrow : 2 * (12*(U : ℝ)*K)^J * Real.exp (12*(U : ℝ)*L) ≤ (2 : ℝ)^b := by
    calc
      _ ≤ 2 * ((2 : ℝ)^(t+t/15))^J * (2 : ℝ)^(70*U*t) := by gcongr
      _ = (2 : ℝ)^b := by
        rw [← pow_mul (2 : ℝ) (t+t/15) J]
        change _ = (2 : ℝ)^((1 + (t+t/15)*J) + 70*U*t)
        rw [pow_add, pow_add, pow_one]
  have hNpos : 0 < N := by dsimp [N,J,L]; positivity
  have hgap : (a+b)*N < N.choose 2 := by
    have hsq : t ≤ t*t := by nlinarith [Nat.mul_le_mul_right t (show 1 ≤ t by omega)]
    have h : 2*(a+b+1) ≤ N-1 := by
      suffices h' : 2*(a+b+1) < N by omega
      dsimp [N,J,L,U,a,b]
      have hd := Nat.mul_le_mul_right t (Nat.div_mul_le_self t 15)
      nlinarith only [hsq, ht, hd]
    have hm := Nat.mul_le_mul_right N h
    rw [Nat.choose_two_right]
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith [Nat.mul_comm (N-1) N]
  have hstrict : (2 : ℝ)^((a+b)*N) < (2 : ℝ)^N.choose 2 :=
    pow_lt_pow_right₀ (by norm_num) hgap
  have hpos : 0 < (2 : ℝ)^N.choose 2 := by positivity
  calc
    _ ≤ (2 : ℝ)^(a*N) * (1/2 : ℝ)^N.choose 2 * ((2 : ℝ)^b)^N := by
      gcongr
    _ = (2 : ℝ)^((a+b)*N) / (2 : ℝ)^N.choose 2 := by
      rw [← pow_mul (2 : ℝ) b N, add_mul a b N, pow_add (2 : ℝ) (a*N) (b*N), one_div, inv_pow, div_eq_mul_inv]
      ac_rfl
    _ < 1 := (div_lt_one hpos).mpr hstrict

/-- An effective quadratic-log estimate obtained from the interpolation determinant.
T5 supplies the finite-height and out-of-range branches. -/
theorem two_log_interpolation_bound (S K : ℕ) (hk : 0 < K) :
    Real.exp (-145000 * (Real.log K + 1)^2) ≤
      |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  apply quadratic_bound_of_primitive_large (C := 145000) (by norm_num) _ S K hk
  intro s k hc hlarge _ hsk
  obtain ⟨ht, hside, htlog, hkpow⟩ := dyadic_height_bounds hlarge
  generalize htdef : Nat.log 2 k + 1 = t at ht hside htlog hkpow
  let J := 22801*t
  let L := 4*t
  let U := 302*t
  have hR : 12*U ≤ k := by
    change 12*(302*t) ≤ k
    rw [← Nat.mul_assoc]
    exact hside
  have hsize : (J-1)*L < U*U := by
    have hJ : 0 < J := by dsimp [J]; omega
    have hL : 0 < L := by dsimp [L]; omega
    have heq : J*L = U*U := by dsimp [J,L,U]; ring
    rw [← heq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hL
  have hk' : 0 < k := by omega
  have ht1 : 1 ≤ t := (by decide : 1 ≤ 320).trans ht
  have hU : 0 < U := Nat.mul_pos (by decide : 0 < 302) ht1
  have hUK : U ≤ k := (Nat.le_mul_of_pos_left U (by decide : 0 < 12)).trans hR
  have hLU : L ≤ U := Nat.mul_le_mul_right t (by decide : 4 ≤ 302)
  have hbudget := twoLog_dyadic_budget (K := k) (t := t) ht hkpow
  have hdet := twoLog_grid_gap (J := J) (L := L) (U := U) (K := k) (S := s)
    hk' hU hc hUK hsk hLU hsize hbudget
  have herr := dyadic_error_budget (K := k) (t := t) htlog
  have hm := lt_of_le_of_lt herr hdet
  exact (lt_of_mul_lt_mul_left hm (by positivity)).le

/-! ## Comparison with the Padé bound and circuit applications -/

open Collatz.Wave3.TwoSidedCycles

/-- Comparing the explicit quadratic floor with the unit-prefactor exponent-18 floor
amounts to completing a square. -/
theorem quadratic_floor_mul_pow_eighteen {k : ℝ} (hk : 0 < k) :
    exp (-((log k + 9/2)^2)) * k^18 = exp (-((log k - 9/2)^2)) := by
  calc
    _ = exp (-((log k + 9/2)^2)) * exp ((18 : ℕ) * log k) := by
      rw [exp_nat_mul, exp_log hk]
    _ = _ := by rw [← exp_add]; congr 1; push_cast; ring

private theorem quarter_le_log_four_thirds : (1/4 : ℝ) ≤ log (4/3) := by
  convert one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4/3) using 1
  norm_num

/-- At every positive integer height the polynomial floor is strictly larger
than the floor furnished by the dyadic interpolation parameters. -/
theorem interpolation_floor_lt_t8 (K : ℕ) (hk : 0 < K) :
    exp (-145000 * (log K + 1)^2) < log (4/3) / (K : ℝ)^18 := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast hk
  have hx := log_nonneg (show 1 ≤ (K : ℝ) by exact_mod_cast hk)
  apply (lt_div_iff₀ (pow_pos hk' 18)).mpr
  rw [show (K : ℝ)^18 = exp ((18 : ℕ) * log K) by rw [exp_nat_mul, exp_log hk'], ← exp_add]
  apply lt_of_lt_of_le _ quarter_le_log_four_thirds
  apply (lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1/4)).mp
  rw [one_div, log_inv]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hx, sq_nonneg (log K), log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- The effective quadratic-log lower bound at all positive natural denominators.
The constants here specialize the Padé estimate for the bases two and three. -/
theorem two_log_quadratic_bound (S K : ℕ) (hk : 0 < K) :
    exp (-((log K + 9/2)^2)) ≤ |(S : ℝ) * log 2 - K * log 3| := by
  rcases eq_or_ne K 1 with rfl | hK
  · apply le_trans _ (ChebyshevAndSharpPade.two_log_power_bound_eighteen S 1 hk)
    simp only [Nat.cast_one, log_one, zero_add, one_pow, div_one]
    apply le_trans _ quarter_le_log_four_thirds
    apply (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 1/4)).mp
    rw [one_div, log_inv]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  · apply le_trans _ (ChebyshevAndSharpPade.two_log_power_bound_eighteen_of_two_le S K (by omega))
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ)^18)).mpr
    rw [quadratic_floor_mul_pow_eighteen (by exact_mod_cast hk)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

/-- For every positive coefficient and prefactor, any shifted quadratic-log floor
lies strictly below any fixed inverse power past an explicit height. -/
theorem quadratic_log_lt_scaled_inverse_power {k C D A b : ℝ} (hC : 0 < C) (hb : 0 < b)
    (h : exp (max 1 ((A - 2*C*D + |log b|) / C)) < k) :
    exp (-C * (log k + D)^2) < b / k^A := by
  have hk : 0 < k := (exp_pos _).trans h
  have hx := (lt_log_iff_exp_lt hk).mpr h
  have hx₁ := (le_max_left _ _).trans_lt hx
  have hx₂ := (div_lt_iff₀ hC).mp ((le_max_right _ _).trans_lt hx)
  have hx₃ : |log b| < C * log k + 2*C*D - A := by linarith
  apply (lt_log_iff_exp_lt (div_pos hb (rpow_pos_of_pos hk A))).mp
  rw [log_div hb.ne' (rpow_pos_of_pos hk A).ne', log_rpow hk]
  nlinarith only [mul_lt_mul_of_pos_right hx₃ (by linarith : 0 < log k),
    mul_le_mul_of_nonneg_left hx₁.le (abs_nonneg (log b)), neg_abs_le (log b),
    mul_nonneg hC.le (sq_nonneg D)]

/-- Exact comparison with the all-denominator T8 floor at a positive real height. -/
theorem t8_lt_quadratic_iff {k : ℝ} (hk : 0 < k) :
    log (4/3) / k^18 < exp (-((log k + 9/2)^2)) ↔
      (log k - 9/2)^2 < -log (log (4/3)) := by
  rw [div_lt_iff₀ (pow_pos hk 18), quadratic_floor_mul_pow_eighteen hk,
    ← log_lt_iff_lt_exp (log_pos (by norm_num : (1 : ℝ) < 4/3))]
  constructor <;> intro h <;> linarith

private theorem crossover_log_bounds :
    log 29 ≤ 3368/1000 ∧ 3400/1000 ≤ log 30 ∧
    log 274 ≤ 5614/1000 ∧ 56167/10000 ≤ log 275 ∧
    1245/1000 ≤ -log (log (4/3)) ∧ -log (log (4/3)) ≤ 1246/1000 := by
  have h29 := EffectiveIrrationality.log_enclose_rational (u := 3/32) (n := 6)
    (lo := 984/10000) (hi := 985/10000) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1 - ((3/32 : ℚ) : ℝ) = (29 : ℝ)/2^5 by norm_num,
    log_div (by norm_num) (by positivity), log_pow] at h29
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at h29
  have h30 := EffectiveIrrationality.log_enclose_rational (u := 2/32) (n := 6)
    (lo := 645/10000) (hi := 646/10000) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1 - ((2/32 : ℚ) : ℝ) = (30 : ℝ)/2^5 by norm_num,
    log_div (by norm_num) (by positivity), log_pow] at h30
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at h30
  have h274 := EffectiveIrrationality.log_enclose_rational (u := 238/512) (n := 18)
    (lo := 6251/10000) (hi := 6253/10000) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1 - ((238/512 : ℚ) : ℝ) = (274 : ℝ)/2^9 by norm_num,
    log_div (by norm_num) (by positivity), log_pow] at h274
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at h274
  have h275 := EffectiveIrrationality.log_enclose_rational (u := 237/512) (n := 18)
    (lo := 6215/10000) (hi := 6216/10000) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1 - ((237/512 : ℚ) : ℝ) = (275 : ℝ)/2^9 by norm_num,
    log_div (by norm_num) (by positivity), log_pow] at h275
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at h275

  have hα : (28768/100000 : ℝ) ≤ log (4/3) ∧ log (4/3) ≤ 28769/100000 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith [log_two_lt_d9, log_two_gt_d9, log_three_lt_d9, log_three_gt_d9]
  have h28768 := EffectiveIrrationality.log_enclose_rational (u := 71232/100000) (n := 42)
    (lo := 1245/1000) (hi := 1246/1000) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1 - ((71232/100000 : ℚ) : ℝ) = (28768 : ℝ)/100000 by norm_num] at h28768
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h28768
  have h28769 := EffectiveIrrationality.log_enclose_rational (u := 71231/100000) (n := 42)
    (lo := 1245/1000) (hi := 1246/1000) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1 - ((71231/100000 : ℚ) : ℝ) = (28769 : ℝ)/100000 by norm_num] at h28769
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h28769

  have hα₀ : 0 < log (4/3 : ℝ) := log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [h29.1, log_two_lt_d9]
  · linarith [h30.2, log_two_gt_d9]
  · linarith [h274.1, log_two_lt_d9]
  · linarith [h275.2, log_two_gt_d9]
  · linarith [h28769.1, log_le_log hα₀ hα.2]
  · linarith [h28768.2, log_le_log (by norm_num : (0 : ℝ) < 28768/100000) hα.1]

/-- Exactly these positive denominators improve the all-height prefactor; T8 also
supplies its stronger unit-prefactor estimate from denominator two onwards. -/
theorem t8_lt_quadratic_iff_range (K : ℕ) (hk : 0 < K) :
    log (4/3) / (K : ℝ)^18 < exp (-((log K + 9/2)^2)) ↔ 30 ≤ K ∧ K ≤ 274 := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  rw [t8_lt_quadratic_iff hk']
  obtain ⟨h29, h30, h274, h275, hlo, hhi⟩ := crossover_log_bounds
  constructor
  · intro hs
    constructor
    · by_contra! h
      have hlog := log_le_log hk' (by exact_mod_cast (show K ≤ 29 by omega) : (K : ℝ) ≤ 29)
      nlinarith [sq_nonneg (log K - 3368/1000)]
    · by_contra! h
      have hlog := log_le_log (by norm_num : (0 : ℝ) < 275)
        (by exact_mod_cast (show 275 ≤ K by omega) : (275 : ℝ) ≤ K)
      nlinarith [sq_nonneg (log K - 56167/10000)]
  · rintro ⟨h₁, h₂⟩
    have hl := log_le_log (by norm_num : (0 : ℝ) < 30) (by exact_mod_cast h₁ : (30 : ℝ) ≤ K)
    have hu := log_le_log hk' (by exact_mod_cast h₂ : (K : ℝ) ≤ 274)
    nlinarith [mul_nonneg (show 0 ≤ log K - 3400/1000 by linarith)
      (show 0 ≤ 5614/1000 - log K by linarith)]

/-- At every positive height outside the crossover interval the T8 floor is
strictly larger, including both adjacent boundary heights. -/
theorem quadratic_lt_t8_iff_outside (K : ℕ) (hk : 0 < K) :
    exp (-((log K + 9/2)^2)) < log (4/3) / (K : ℝ)^18 ↔ K ≤ 29 ∨ 275 ≤ K := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  constructor
  · intro h
    by_contra! hK
    exact (not_lt_of_gt h) ((t8_lt_quadratic_iff_range K hk).mpr ⟨by omega, by omega⟩)
  · intro hK
    rw [lt_div_iff₀ (pow_pos hk' 18), quadratic_floor_mul_pow_eighteen hk',
      ← lt_log_iff_exp_lt (log_pos (by norm_num : (1 : ℝ) < 4/3))]
    obtain ⟨h29, _, _, h275, _, hhi⟩ := crossover_log_bounds
    rcases hK with h | h
    · have hlog := log_le_log hk' (by exact_mod_cast h : (K : ℝ) ≤ 29)
      nlinarith [sq_nonneg (log K - 3368/1000)]
    · have hlog := log_le_log (by norm_num : (0 : ℝ) < 275) (by exact_mod_cast h : (275 : ℝ) ≤ K)
      nlinarith [sq_nonneg (log K - 56167/10000)]

/-- Interface for the repository's lower-bound filters on positive cycle log gaps. -/
theorem quadratic_linearFormBound :
    LinearFormBound (fun K => exp (-((log K + 9/2)^2))) := by
  intro S K hk hg
  have h := two_log_quadratic_bound S K hk
  change 0 < (S : ℝ) * log 2 - K * log 3 at hg
  rwa [abs_of_pos hg] at h

/-- Any lower bound on positive log gaps gives a relative lower bound on the
natural denominator of a nonempty closed circuit path. -/
theorem circuit_denominator_of_linearFormBound {F : ℕ → ℝ} (lower : LinearFormBound F)
    {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x) (hne : cs ≠ []) :
    (3 : ℝ)^(circuitOdds cs) * F (circuitOdds cs) ≤
      ((2^(circuitSteps cs) - 3^(circuitOdds cs) : ℕ) : ℝ) := by
  have hk := (List.length_pos_iff.mpr hne).trans_le hp.count_bounds.1
  have hoff : 0 < circuitOffset cs := by
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases hp with
      | cons fit _ =>
        have hpow := Nat.pow_lt_pow_left (by decide : 2 < 3) fit.choose_spec.1.ne'
        exact Nat.add_pos_left (Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hpow)) _
  have hden : 3 ^ circuitOdds cs < 2 ^ circuitSteps cs := by
    by_contra! hle
    rw [← hp.fundamental, Nat.sub_eq_zero_of_le hle, zero_mul] at hoff
    omega
  have hr : (3 : ℝ)^(circuitOdds cs) < 2^(circuitSteps cs) := by exact_mod_cast hden
  have hratio : 1 < (2 : ℝ)^(circuitSteps cs) / 3^(circuitOdds cs) :=
    (one_lt_div (by positivity)).mpr hr
  have hlog : log ((2 : ℝ)^(circuitSteps cs) / 3^(circuitOdds cs)) =
      logGap (circuitSteps cs) (circuitOdds cs) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow, logGap]
  have h := lower _ _ hk (hlog ▸ log_pos hratio)
  rw [← hlog] at h
  have h' := h.trans (log_le_sub_one_of_pos (zero_lt_one.trans hratio))
  rw [Nat.cast_sub hden.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 3^(circuitOdds cs))).mp
    (show F (circuitOdds cs) + 1 ≤
        (2 : ℝ)^(circuitSteps cs) / 3^(circuitOdds cs) by linarith)
  linarith only [hm]

/-- Apply the explicit Padé-derived quadratic floor to the cycle denominator. -/
theorem circuit_denominator_quadratic {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) :
    (3 : ℝ)^(circuitOdds cs) * exp (-((log (circuitOdds cs) + 9/2)^2)) ≤
      ((2^(circuitSteps cs) - 3^(circuitOdds cs) : ℕ) : ℝ) :=
  circuit_denominator_of_linearFormBound quadratic_linearFormBound hp hne

/-- The determinant estimate in the circuit-chain filter interface. -/
theorem interpolation_linearFormBound :
    LinearFormBound (fun k => exp (-145000 * (log k + 1)^2)) := by
  intro S K hk hg
  change 0 < (S : ℝ)*log 2 - K*log 3 at hg
  simpa only [logGap, abs_of_pos hg] using two_log_interpolation_bound S K hk

/-- The interpolation determinant gives an explicit fraction of the ternary
power as a lower bound on the denominator of every nonempty closed path. -/
theorem circuit_denominator_interpolation {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) :
    (3 : ℝ)^(circuitOdds cs) * exp (-145000 * (log (circuitOdds cs) + 1)^2) ≤
      ((2^(circuitSteps cs) - 3^(circuitOdds cs) : ℕ) : ℝ) :=
  circuit_denominator_of_linearFormBound interpolation_linearFormBound hp hne

end Collatz.Theory.InterpolationDeterminantTwoLogs

/-! ## Transitive dependencies -/

#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.det_mode_sums_le
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.det_series_add_error_le
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.det_exp_polynomial_add_error_le
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoBlock_zero_estimate
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.gridInterpolation_independent
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.exists_nonzero_column_minor
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoLog_grid_minor
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoLog_grid_minor_fin
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.grid_additive_injective
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoLog_grid_factorization
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoLog_grid_entry_error
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoLog_minor_gap
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoLog_grid_gap
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.quadratic_bound_of_primitive_large
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.dyadic_height_bounds
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.twoLog_dyadic_budget
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.two_log_interpolation_bound
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.quadratic_floor_mul_pow_eighteen
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.interpolation_floor_lt_t8
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.two_log_quadratic_bound
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.quadratic_log_lt_scaled_inverse_power
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.t8_lt_quadratic_iff
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.t8_lt_quadratic_iff_range
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.quadratic_lt_t8_iff_outside
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.quadratic_linearFormBound
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.circuit_denominator_of_linearFormBound
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.circuit_denominator_quadratic
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.interpolation_linearFormBound
#print axioms Collatz.Theory.InterpolationDeterminantTwoLogs.circuit_denominator_interpolation
