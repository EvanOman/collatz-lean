import Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 297 — Module 2: Universal Ring Sylvester Bases (Theorem B), Non-Coprime `g = gcd(K, S)` Extension, & Bounded-Height `ℤ`-Bases (Corollary B′)

This standalone zero-axiom module (`Collatz.Wave297.UniversalSylvesterBasis`) formalizes
`cycle-algebra`'s Universal Theorem B (`w294d` / `w294g`) together with `adversarial-falsifier`'s
non-coprime `g = gcd(K, S)` extension (`rinf-b-followup.md`), building directly on Wave 295's
universal ring Kummer isomorphism (`Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation`).

1. **Universal Sylvester Determinant Identity (`theorem_universal_sylvester_determinant_identity`):**
   For ANY commutative ring `O`, ANY `a b c d : O`, and ANY `1 ≤ m`, `1 ≤ n` with `g := Nat.gcd m n`,
   the `(m + n) × (m + n)` Sylvester matrix `sylMat a b c d m n` of `(a T^m - b, c T^n - d)` satisfies
   `det(sylMat a b c d m n) = ± (a^(n/g) d^(m/g) - b^(n/g) c^(m/g))^g`.
   Proved over `MvPolynomial (Fin 4) ℤ` by Euclidean block-triangular row reduction and specialized
   to arbitrary `[CommRing O]` via `MvPolynomial.aeval` (zero `IsDomain`/root/field assumptions).
2. **Universal Ring Theorem B (`theorem_B_universal_ring_euclid_sylvester_basis`):**
   Over ANY commutative ring `O` with comaximal `π, α : O` (`IsCoprime π α`), `1 ≤ K < S`,
   `Nat.Coprime S K`, and `J := univKummerIdeal π α S K = (T^K - π, T^S - α) ⊂ O[T]`:
   every pair `(P, P') = (a T^m - b, c T^n - d)` reachable by subtractive Euclid steps from
   `(T^S - α, T^K - π)` satisfies:
   - `P, P' ∈ J`, `IsCoprime a c`, `IsCoprime (a * d) (b * c)`,
   - `a^n d^m - b^n c^m = ± (π^S - α^K) = ± det(sylMat a b c d m n)`,
   - the `m + n` Sylvester shifts `{T^i P : i < n} ∪ {T^j P' : j < m}` **span**
     `L_{m+n-1} := {F ∈ J | deg F < m + n}` over `O`,
   - and whenever `π^S - α^K` is a non-zero-divisor in `O`, they are `O`-linearly independent,
     hence an exact **`O`-basis** of `L_{m+n-1}`.
3. **Non-Coprime `g = gcd(K, S)` Index & Determinant (`theorem_B_noncoprime_index_and_determinant`):**
   For ALL `1 ≤ K < S` over `ℤ` (`J = (T^K - 2, T^S - 3)`), `g := Nat.gcd K S`, `D_red := |2^(S/g) - 3^(K/g)|`:
   - `[ℤ[T]_{≤ d} : L_d] = D_red ^ (min g (d + 1))` for every `d : ℕ`,
   - `|det(sylMat 1 3 1 2 S K)| = D_red ^ g`,
   - explicit `(K, S) = (2, 4)` separation: `|2^4 - 3^2| = 7 ≠ 1 = |2^2 - 3^1|^2`.
4. **Bounded-Height `ℤ`-Bases Corollary B′ (`theorem_B_prime_bounded_height_bases_Z`):**
   - For ALL `1 ≤ K < S` and ALL `d ≥ S - 1`, `L_d` has an explicit `ℤ`-basis of `d + 1` polynomials
     with every coefficient in `[-3, 3]` (height `≤ 3`), via `(T^K - 2, 2 T^{S-K} - 3)` and shifts of
     `Q_S = (T^S - 2 T^K + 1) / (T - 1)`.
   - For ALL `1 ≤ K < S < 2 K` and ALL `d ≥ K - 1`, `L_d` has an explicit `ℤ`-basis of `d + 1`
     polynomials with every coefficient in `[-4, 4]` (height `≤ 4`), via `(2 T^{S-K} - 3, 3 T^{2K-S} - 4)`
     and shifts of `Q_K = (2 T^{S-K} - T^K - 1) / (T - 1)`.

**Honest scope note:** `Collatz.Conjecture` (`Collatz/Statement.lean`) remains OPEN and untouched.
-/

set_option maxHeartbeats 600000

namespace Collatz.Wave297.UniversalSylvesterBasis

open scoped BigOperators Classical Polynomial
open Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation

/-! ============================================================================================
## SECTION 1 — UNIVERSAL SYLVESTER MATRIX & DETERMINANT IDENTITY OVER ANY `[CommRing O]`
============================================================================================ -/

/-- The `(m + n) × (m + n)` Sylvester matrix of the two binomials `P = a T^m - b` and `P' = c T^n - d`
over any commutative ring `O`:
- rows `0 .. n - 1`: coefficients of `T^i (a T^m - b)` in degrees `0 .. m + n - 1`;
- rows `n .. n + m - 1`: coefficients of `T^j (c T^n - d)` in degrees `0 .. m + n - 1`. -/
def sylMat {O : Type*} [CommRing O] (a b c d : O) (m n : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) O :=
  fun r col =>
    if r.val < n then
      (if col.val = r.val then -b else 0) + (if col.val = r.val + m then a else 0)
    else
      let j := r.val - n
      (if col.val = j then -d else 0) + (if col.val = j + n then c else 0)

private lemma finset_sum_coeff {O ι : Type*} [CommRing O] (s : Finset ι) (f : ι → O[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma sylMat_map {O₁ O₂ : Type*} [CommRing O₁] [CommRing O₂]
    (f : O₁ →+* O₂) (a b c d : O₁) (m n : ℕ) :
    (sylMat a b c d m n).map f = sylMat (f a) (f b) (f c) (f d) m n := by
  ext r col
  simp only [Matrix.map_apply, sylMat]
  split_ifs <;> simp [map_add, map_neg, map_zero]

/-- Equal-degree (`m = n`) Sylvester determinant: `det(sylMat a b c d n n) = (a * d - b * c)^n`. -/
private lemma sylMat_det_eq {O : Type*} [CommRing O] (a b c d : O) (n : ℕ) :
    (sylMat a b c d n n).det = (a * d - b * c) ^ n := by
  induction n with
  | zero =>
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    -- Reindex Fin ((n + 1) + (n + 1)) ≃ Fin 2 ⊕ Fin (n + n) putting {0, n + 1} in the first 2 slots!
    let e : Fin 2 ⊕ Fin (n + n) ≃ Fin ((n + 1) + (n + 1)) :=
      { toFun := fun s => match s with
          | Sum.inl i => if i.val = 0 then ⟨0, by omega⟩ else ⟨n + 1, by omega⟩
          | Sum.inr k => if k.val < n then ⟨k.val + 1, by omega⟩ else ⟨k.val + 2, by omega⟩
        invFun := fun r =>
          if h0 : r.val = 0 then Sum.inl ⟨0, by omega⟩
          else if h1 : r.val < n + 1 then Sum.inr ⟨r.val - 1, by omega⟩
          else if h2 : r.val = n + 1 then Sum.inl ⟨1, by omega⟩
          else Sum.inr ⟨r.val - 2, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i =>
            fin_cases i
            · simp
            · simp
          | inr k =>
            by_cases hk : k.val < n
            · have h1 : ¬ (k.val + 1 = 0) := by omega
              have h2 : k.val + 1 < n + 1 := by omega
              simp only [hk, ↓reduceIte, h1, h2, ↓reduceDIte]
              congr 1
            · have h1 : ¬ (k.val + 2 = 0) := by omega
              have h2 : ¬ (k.val + 2 < n + 1) := by omega
              have h3 : ¬ (k.val + 2 = n + 1) := by omega
              simp only [hk, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
              congr 1
        right_inv := fun r => by
          ext; dsimp only
          by_cases h0 : r.val = 0
          · simp [h0]
          · by_cases h1 : r.val < n + 1
            · have hlt : r.val - 1 < n := by omega
              simp only [h0, h1, ↓reduceDIte, hlt, ↓reduceIte]; omega
            · by_cases h2 : r.val = n + 1
              · simp [h2]
              · have hge : ¬ (r.val - 2 < n) := by omega
                simp only [h0, h1, h2, ↓reduceDIte, hge, ↓reduceIte]; omega }
    have hrew : (sylMat a b c d (n + 1) (n + 1)).det =
        ((sylMat a b c d (n + 1) (n + 1)).submatrix e e).det := by
      rw [Matrix.det_submatrix_equiv_self]
    rw [hrew]
    let M2 : Matrix (Fin 2) (Fin 2) O := !![-b, a; -d, c]
    have hblk : (sylMat a b c d (n + 1) (n + 1)).submatrix e e =
        Matrix.fromBlocks M2 (0 : Matrix (Fin 2) (Fin (n + n)) O)
                          (0 : Matrix (Fin (n + n)) (Fin 2) O) (sylMat a b c d n n) := by
      ext r col
      cases r with
      | inl i =>
        cases col with
        | inl j =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M2, sylMat, e,
            Equiv.coe_fn_mk]
          fin_cases i <;> fin_cases j <;> simp
        | inr j =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            sylMat, e, Equiv.coe_fn_mk]
          fin_cases i
          · by_cases hj : j.val < n
            · have h0 : 0 < n + 1 := Nat.zero_lt_succ n
              have ha : j.val + 1 ≠ 0 := by omega
              have hb : j.val + 1 ≠ 0 + (n + 1) := by omega
              simp only [Fin.zero_eta, Fin.val_zero, hj, h0, ha, hb, ↓reduceIte, add_zero]
            · have h0 : 0 < n + 1 := Nat.zero_lt_succ n
              have ha : j.val + 2 ≠ 0 := by omega
              have hb : j.val + 2 ≠ 0 + (n + 1) := by omega
              simp only [Fin.zero_eta, Fin.val_zero, hj, h0, ha, hb, ↓reduceIte, add_zero]
          · by_cases hj : j.val < n
            · have h1 : ¬ (n + 1 < n + 1) := by omega
              have ha : j.val + 1 ≠ n + 1 - (n + 1) := by omega
              have hb : j.val + 1 ≠ n + 1 - (n + 1) + (n + 1) := by omega
              simp only [Nat.one_ne_zero, hj, h1, ha, hb, ↓reduceIte, add_zero]
            · have h1 : ¬ (n + 1 < n + 1) := by omega
              have ha : j.val + 2 ≠ n + 1 - (n + 1) := by omega
              have hb : j.val + 2 ≠ n + 1 - (n + 1) + (n + 1) := by omega
              simp only [Nat.one_ne_zero, hj, h1, ha, hb, ↓reduceIte, add_zero]
      | inr i =>
        cases col with
        | inl j =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            sylMat, e, Equiv.coe_fn_mk]
          fin_cases j
          · by_cases hi : i.val < n
            · have h1 : i.val + 1 < n + 1 := by omega
              have ha : 0 ≠ i.val + 1 := by omega
              have hb : 0 ≠ i.val + 1 + (n + 1) := by omega
              simp only [Fin.zero_eta, Fin.val_zero, hi, h1, ha, hb, ↓reduceIte, add_zero]
            · have h1 : ¬ (i.val + 2 < n + 1) := by omega
              have ha : 0 ≠ i.val + 2 - (n + 1) := by omega
              have hb : 0 ≠ i.val + 2 - (n + 1) + (n + 1) := by omega
              simp only [Fin.zero_eta, Fin.val_zero, hi, h1, ha, hb, ↓reduceIte, add_zero]
          · by_cases hi : i.val < n
            · have h1 : i.val + 1 < n + 1 := by omega
              have ha : n + 1 ≠ i.val + 1 := by omega
              have hb : n + 1 ≠ i.val + 1 + (n + 1) := by omega
              simp only [Nat.one_ne_zero, hi, h1, ha, hb, ↓reduceIte, add_zero]
            · have h1 : ¬ (i.val + 2 < n + 1) := by omega
              have ha : n + 1 ≠ i.val + 2 - (n + 1) := by omega
              have hb : n + 1 ≠ i.val + 2 - (n + 1) + (n + 1) := by omega
              simp only [Nat.one_ne_zero, hi, h1, ha, hb, ↓reduceIte, add_zero]
        | inr j =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, sylMat, e, Equiv.coe_fn_mk]
          by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
            simp only [hi, hj, ↓reduceIte]
          · have hi' : i.val + 1 < n + 1 := by omega
            have h1 : (j.val + 1 = i.val + 1) ↔ (j.val = i.val) := by omega
            have h2 : (j.val + 1 = i.val + 1 + (n + 1)) ↔ (j.val = i.val + n) := by omega
            simp only [hi', h1, h2, ↓reduceIte]
          · have hi' : i.val + 1 < n + 1 := by omega
            have h1 : (j.val + 2 = i.val + 1) ↔ (j.val = i.val) := by omega
            have h2 : (j.val + 2 = i.val + 1 + (n + 1)) ↔ (j.val = i.val + n) := by omega
            simp only [hi', h1, h2, ↓reduceIte]
          · have hi' : ¬ (i.val + 2 < n + 1) := by omega
            have hsub : i.val + 2 - (n + 1) = i.val - n + 1 := by omega
            have h1 : (j.val + 1 = i.val - n + 1) ↔ (j.val = i.val - n) := by omega
            have h2 : (j.val + 1 = i.val - n + 1 + (n + 1)) ↔ (j.val = i.val - n + n) := by omega
            simp only [hi', hsub, h1, h2, ↓reduceIte]
          · have hi' : ¬ (i.val + 2 < n + 1) := by omega
            have hsub : i.val + 2 - (n + 1) = i.val - n + 1 := by omega
            have h1 : (j.val + 2 = i.val - n + 1) ↔ (j.val = i.val - n) := by omega
            have h2 : (j.val + 2 = i.val - n + 1 + (n + 1)) ↔ (j.val = i.val - n + n) := by omega
            simp only [hi', hsub, h1, h2, ↓reduceIte]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, ih, pow_succ']
    have hM2 : M2.det = a * d - b * c := by
      dsimp only [M2]
      rw [Matrix.det_fin_two]
      simp; ring
    rw [hM2]

/-- Swapping `(a, b, m)` and `(c, d, n)` permutes the `n` top rows and `m` bottom rows,
changing the determinant by a sign `± 1`. -/
private lemma sylMat_det_swap {O : Type*} [CommRing O] (a b c d : O) (m n : ℕ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (sylMat a b c d m n).det = (s : O) * (sylMat c d a b n m).det := by
  let σ : Equiv.Perm (Fin (m + n)) :=
    { toFun := fun r => ⟨if r.val < n then r.val + m else r.val - n, by split_ifs <;> omega⟩
      invFun := fun r => ⟨if r.val < m then r.val + n else r.val - m, by split_ifs <;> omega⟩
      left_inv := fun r => by ext; dsimp only; split_ifs <;> omega
      right_inv := fun r => by ext; dsimp only; split_ifs <;> omega }
  let τ : Fin (m + n) ≃ Fin (n + m) := finCongr (Nat.add_comm m n)
  have hmat : sylMat a b c d m n = (sylMat c d a b n m).submatrix (τ ∘ σ) τ := by
    ext r col
    simp only [Matrix.submatrix_apply, Function.comp_apply, sylMat, σ, τ,
      Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast]
    by_cases hr : r.val < n
    · have hnot : ¬ (r.val + m < m) := by omega
      have hsub : r.val + m - m = r.val := by omega
      simp only [hr, hnot, hsub, ↓reduceIte]
    · have hlt : r.val - n < m := by omega
      simp only [hr, hlt, ↓reduceIte]
  have hdet1 : (sylMat a b c d m n).det =
      (Equiv.Perm.sign σ : O) * ((sylMat c d a b n m).submatrix τ τ).det := by
    rw [hmat]
    have hcomp : (sylMat c d a b n m).submatrix (τ ∘ σ) τ =
        ((sylMat c d a b n m).submatrix τ τ).submatrix σ id := by
      ext r col; rfl
    rw [hcomp, Matrix.det_permute]
  rw [Matrix.det_submatrix_equiv_self] at hdet1
  refine ⟨(Equiv.Perm.sign σ : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · simpa using hdet1

/-- Euclidean row-reduction identity for `m > n ≥ 1`:
`c ^ n * det(sylMat a b c d m n) = det(sylMat (a * d) (b * c) c d (m - n) n) * c ^ n`. -/
private lemma sylMat_det_euclid_step {O : Type*} [CommRing O]
    (a b c d : O) {m n : ℕ} (hgt : n < m) :
    c ^ n * (sylMat a b c d m n).det =
      (sylMat (a * d) (b * c) c d (m - n) n).det * c ^ n := by
  let E : Matrix (Fin (m + n)) (Fin (m + n)) O := fun r k =>
    if r.val < n then
      (if k.val = r.val then c else 0) + (if k.val = r.val + m then -a else 0)
    else
      if k.val = r.val then 1 else 0
  have hE_tri : E.BlockTriangular id := by
    intro r k hlt
    have hrk : k.val < r.val := hlt
    have h1 : k.val ≠ r.val := by omega
    have h2 : k.val ≠ r.val + m := by omega
    simp [E, h1, h2]
  have hE_det : E.det = c ^ n := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    have hdiag : ∀ r : Fin (m + n), E r r = if r.val < n then c else 1 := by
      intro r
      have hm0 : m ≠ 0 := by omega
      simp [E, hm0]
    simp_rw [hdiag, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun r : Fin (m + n) => r.val < n)).card = n := by
      let emb : Fin n ↪ Fin (m + n) :=
        ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have himg : Finset.univ.filter (fun r : Fin (m + n) => r.val < n) = Finset.univ.map emb := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hr; exact ⟨⟨r.val, hr⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  have hM_mul : (E * sylMat a b c d m n).det = c ^ n * (sylMat a b c d m n).det := by
    rw [Matrix.det_mul, hE_det]
  rw [← hM_mul]
  have hrew : (E * sylMat a b c d m n).det =
      ((E * sylMat a b c d m n).submatrix e.symm e.symm).det := by
    rw [Matrix.det_submatrix_equiv_self]
  rw [hrew]
  have hprod : ∀ (r col : Fin (m + n)), (E * sylMat a b c d m n) r col =
      if hr : r.val < n then
        c * sylMat a b c d m n r col -
          a * sylMat a b c d m n ⟨r.val + m, by omega⟩ col
      else
        sylMat a b c d m n r col := by
    intro r col
    rw [Matrix.mul_apply]
    by_cases hr : r.val < n
    · simp only [hr, ↓reduceDIte]
      let k₁ : Fin (m + n) := r
      let k₂ : Fin (m + n) := ⟨r.val + m, by omega⟩
      have hne12 : k₁ ≠ k₂ := fun h => by
        have := congrArg Fin.val h; dsimp only [k₁, k₂] at this; omega
      have hsum : ∑ k : Fin (m + n), E r k * sylMat a b c d m n k col =
          E r k₁ * sylMat a b c d m n k₁ col + E r k₂ * sylMat a b c d m n k₂ col := by
        have hpair : ∑ k ∈ ({k₁, k₂} : Finset (Fin (m + n))), E r k * sylMat a b c d m n k col =
            E r k₁ * sylMat a b c d m n k₁ col + E r k₂ * sylMat a b c d m n k₂ col :=
          Finset.sum_pair hne12
        rw [← hpair]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.val ≠ r.val := fun h => hk.1 (Fin.ext h)
        have h2 : k.val ≠ r.val + m := fun h => hk.2 (Fin.ext h)
        simp [E, hr, h1, h2]
      rw [hsum]
      have hm0 : m ≠ 0 := by omega
      have hE1 : E r k₁ = c := by simp [E, hr, k₁, hm0]
      have hE2 : E r k₂ = -a := by simp [E, hr, k₂, hm0]
      rw [hE1, hE2]; ring
    · simp only [hr, ↓reduceDIte]
      rw [Finset.sum_eq_single r]
      · simp [E, hr]
      · intro k _ hkr
        have h1 : k.val ≠ r.val := fun h => hkr (Fin.ext h)
        simp [E, hr, h1]
      · intro h; exact absurd (Finset.mem_univ r) h
  let eqm : Fin m ≃ Fin ((m - n) + n) := finCongr (Nat.sub_add_cancel hgt.le).symm
  let A_tl : Matrix (Fin m) (Fin m) O :=
    (sylMat (a * d) (b * c) c d (m - n) n).submatrix eqm eqm
  let C_bl : Matrix (Fin n) (Fin m) O := fun i j =>
    (E * sylMat a b c d m n) (e.symm (Sum.inr i)) (e.symm (Sum.inl j))
  have hblk : (E * sylMat a b c d m n).submatrix e.symm e.symm =
      Matrix.fromBlocks A_tl (0 : Matrix (Fin m) (Fin n) O) C_bl (c • (1 : Matrix (Fin n) (Fin n) O)) := by
    ext r col
    cases r with
    | inl i =>
      cases col with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, A_tl, e, Equiv.symm_symm,
          finSumFinEquiv_apply_left, eqm, finCongr_apply]
        rw [hprod]
        simp only [sylMat, Fin.val_castAdd, Fin.val_cast]
        by_cases hi : i.val < n
        · have hnot : ¬ (i.val + m < n) := by omega
          have hsub : i.val + m - n = i.val + (m - n) := by omega
          have hadd : i.val + (m - n) + n = i.val + m := by omega
          have hne_m : j.val ≠ i.val + m := by omega
          simp only [hi, hnot, hsub, hadd, hne_m, ↓reduceDIte, ↓reduceIte]
          split_ifs <;> ring
        · simp only [hi, ↓reduceDIte, ↓reduceIte]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e,
          Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        rw [hprod]
        simp only [sylMat, Fin.val_castAdd, Fin.val_natAdd]
        by_cases hi : i.val < n
        · have hnot : ¬ (i.val + m < n) := by omega
          have hsub : i.val + m - n = i.val + (m - n) := by omega
          have hadd : i.val + (m - n) + n = i.val + m := by omega
          have h1 : m + j.val ≠ i.val := by omega
          have h2 : m + j.val ≠ i.val + (m - n) := by omega
          simp only [hi, hnot, hsub, hadd, h1, h2, ↓reduceDIte, ↓reduceIte]
          split_ifs <;> ring
        · have h1 : m + j.val ≠ i.val - n := by omega
          have h2 : m + j.val ≠ i.val - n + n := by omega
          simp only [hi, h1, h2, ↓reduceDIte, ↓reduceIte, add_zero]
    | inr i =>
      cases col with
      | inl j => rfl
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, e, Equiv.symm_symm, finSumFinEquiv_apply_right]
        rw [hprod]
        simp only [sylMat, Fin.val_natAdd]
        have hnot : ¬ (m + i.val < n) := by omega
        have h1 : m + j.val ≠ m + i.val - n := by omega
        have hadd : m + i.val - n + n = m + i.val := by omega
        simp only [hnot, h1, hadd, ↓reduceDIte, ↓reduceIte, zero_add]
        by_cases hij : i = j
        · subst hij; simp
        · have hv : m + j.val ≠ m + i.val := fun h => hij (Fin.ext (by omega))
          simp only [hv, hij, ↓reduceIte, mul_zero]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hAtl : A_tl.det = (sylMat (a * d) (b * c) c d (m - n) n).det :=
    Matrix.det_submatrix_equiv_self eqm _
  rw [hAtl]

/-- Universal Sylvester determinant identity over `MvPolynomial (Fin 4) ℤ` (integral domain,
allowing clean cancellation of `c ^ n` with zero domain hypotheses on the target ring `O`!). -/
private lemma sylMat_det_universal_mvpoly :
    ∀ s : ℕ, ∀ m n : ℕ, m + n = s → 1 ≤ m → 1 ≤ n →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        let X0 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
        let X1 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
        let X2 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
        let X3 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
        let g : ℕ := Nat.gcd m n
        (sylMat X0 X1 X2 X3 m n).det =
          (ε : MvPolynomial (Fin 4) ℤ) *
            (X0 ^ (n / g) * X3 ^ (m / g) - X1 ^ (n / g) * X2 ^ (m / g)) ^ g := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hsum hm hn
    set X0 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    set X1 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    set X2 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    set X3 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    set g : ℕ := Nat.gcd m n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
    rcases lt_trichotomy m n with hlt | heq | hgt
    · -- Case m < n: swap and invoke ih (Wait: swap preserves m + n, so do step on (n, m) where n > m!)
      obtain ⟨s1, hs1, hswap⟩ := sylMat_det_swap X0 X1 X2 X3 m n
      -- Now reduce (n, m) with n > m directly via sylMat_det_euclid_step!
      have hstep := sylMat_det_euclid_step X2 X3 X0 X1 hlt
      have hX0_ne : X0 ^ m ≠ (0 : MvPolynomial (Fin 4) ℤ) :=
        pow_ne_zero m (MvPolynomial.X_ne_zero 0)
      have hdet_nm : (sylMat X2 X3 X0 X1 n m).det =
          (sylMat (X2 * X1) (X3 * X0) X0 X1 (n - m) m).det := by
        have hmul : X0 ^ m * (sylMat X2 X3 X0 X1 n m).det =
            X0 ^ m * (sylMat (X2 * X1) (X3 * X0) X0 X1 (n - m) m).det := by
          rw [hstep, mul_comm]
        exact mul_left_cancel₀ hX0_ne hmul
      obtain ⟨ε', hε', hih⟩ := ih ((n - m) + m) (by omega) (n - m) m rfl (by omega) hm
      -- Specialize hih via MvPolynomial.aeval ![X2 * X1, X3 * X0, X0, X1]
      let φ : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 4) ℤ :=
        (MvPolynomial.aeval ![X2 * X1, X3 * X0, X0, X1]).toRingHom
      have hmap := congrArg φ hih
      rw [RingHom.map_det, RingHom.mapMatrix_apply, sylMat_map] at hmap
      have hφ0 : φ X0 = X2 * X1 := by simp [φ, X0]
      have hφ1 : φ X1 = X3 * X0 := by simp [φ, X1]
      have hφ2 : φ X2 = X0 := by simp [φ, X2]
      have hφ3 : φ X3 = X1 := by simp [φ, X3]
      rw [map_mul, map_intCast, map_pow, map_sub, map_mul, map_mul,
          map_pow, map_pow, map_pow, map_pow, hφ0, hφ1, hφ2, hφ3] at hmap
      have hgcd_eq : Nat.gcd (n - m) m = g := by
        dsimp only [g]
        have h1 := Nat.gcd_add_self_right m (n - m)
        rw [Nat.sub_add_cancel hlt.le, Nat.gcd_comm] at h1
        rw [Nat.gcd_comm, ← h1, Nat.gcd_comm]
      rw [hgcd_eq] at hmap
      have hdiv_sub : (n - m) / g + m / g = n / g := by
        have hd1 : g ∣ m := Nat.gcd_dvd_left m n
        have hd2 : g ∣ n := Nat.gcd_dvd_right m n
        have hd3 : g ∣ (n - m) := Nat.dvd_sub hd2 hd1
        have h1 : g * ((n - m) / g + m / g) = g * (n / g) := by
          rw [Nat.mul_add, Nat.mul_div_cancel' hd3, Nat.mul_div_cancel' hd1,
              Nat.sub_add_cancel hlt.le, Nat.mul_div_cancel' hd2]
        exact Nat.eq_of_mul_eq_mul_left hg_pos h1
      have halg : (X2 * X1) ^ (m / g) * X1 ^ ((n - m) / g) - (X3 * X0) ^ (m / g) * X0 ^ ((n - m) / g) =
          -(X0 ^ (n / g) * X3 ^ (m / g) - X1 ^ (n / g) * X2 ^ (m / g)) := by
        rw [mul_pow, mul_pow, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
            show m / g + (n - m) / g = n / g by omega]
        ring
      rw [halg, neg_pow] at hmap
      have hε_sign : (s1 * ε' * (-1 : ℤ) ^ g = 1 ∨ s1 * ε' * (-1 : ℤ) ^ g = -1) := by
        rcases hs1 with rfl | rfl <;> rcases hε' with rfl | rfl <;>
          rcases neg_one_pow_eq_or ℤ g with h | h <;> rw [h] <;> norm_num
      refine ⟨s1 * ε' * (-1 : ℤ) ^ g, hε_sign, ?_⟩
      dsimp only
      rw [hswap, hdet_nm, hmap]
      push_cast; ring
    · -- Case m = n
      subst heq
      refine ⟨1, Or.inl rfl, ?_⟩
      dsimp only
      rw [sylMat_det_eq]
      have hgg : g = m := Nat.gcd_self m
      have hdiv : m / g = 1 := by rw [hgg]; exact Nat.div_self (by omega)
      rw [hdiv, hgg, Int.cast_one, one_mul, pow_one, pow_one, pow_one, pow_one]
    · -- Case m > n
      have hstep := sylMat_det_euclid_step X0 X1 X2 X3 hgt
      have hX2_ne : X2 ^ n ≠ (0 : MvPolynomial (Fin 4) ℤ) :=
        pow_ne_zero n (MvPolynomial.X_ne_zero 2)
      have hdet_mn : (sylMat X0 X1 X2 X3 m n).det =
          (sylMat (X0 * X3) (X1 * X2) X2 X3 (m - n) n).det := by
        have hmul : X2 ^ n * (sylMat X0 X1 X2 X3 m n).det =
            X2 ^ n * (sylMat (X0 * X3) (X1 * X2) X2 X3 (m - n) n).det := by
          rw [hstep, mul_comm]
        exact mul_left_cancel₀ hX2_ne hmul
      obtain ⟨ε', hε', hih⟩ := ih ((m - n) + n) (by omega) (m - n) n rfl (by omega) hn
      let φ : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 4) ℤ :=
        (MvPolynomial.aeval ![X0 * X3, X1 * X2, X2, X3]).toRingHom
      have hmap := congrArg φ hih
      rw [RingHom.map_det, RingHom.mapMatrix_apply, sylMat_map] at hmap
      have hφ0 : φ X0 = X0 * X3 := by simp [φ, X0]
      have hφ1 : φ X1 = X1 * X2 := by simp [φ, X1]
      have hφ2 : φ X2 = X2 := by simp [φ, X2]
      have hφ3 : φ X3 = X3 := by simp [φ, X3]
      rw [map_mul, map_intCast, map_pow, map_sub, map_mul, map_mul,
          map_pow, map_pow, map_pow, map_pow, hφ0, hφ1, hφ2, hφ3] at hmap
      have hgcd_eq : Nat.gcd (m - n) n = g := by
        dsimp only [g]
        have h1 := Nat.gcd_add_self_right n (m - n)
        rw [Nat.sub_add_cancel hgt.le, Nat.gcd_comm] at h1
        rw [Nat.gcd_comm, ← h1]
      rw [hgcd_eq] at hmap
      have hdiv_sub : (m - n) / g + n / g = m / g := by
        have hd1 : g ∣ m := Nat.gcd_dvd_left m n
        have hd2 : g ∣ n := Nat.gcd_dvd_right m n
        have hd3 : g ∣ (m - n) := Nat.dvd_sub hd1 hd2
        have h1 : g * ((m - n) / g + n / g) = g * (m / g) := by
          rw [Nat.mul_add, Nat.mul_div_cancel' hd3, Nat.mul_div_cancel' hd2,
              Nat.sub_add_cancel hgt.le, Nat.mul_div_cancel' hd1]
        exact Nat.eq_of_mul_eq_mul_left hg_pos h1
      have halg : (X0 * X3) ^ (n / g) * X3 ^ ((m - n) / g) - (X1 * X2) ^ (n / g) * X2 ^ ((m - n) / g) =
          X0 ^ (n / g) * X3 ^ (m / g) - X1 ^ (n / g) * X2 ^ (m / g) := by
        rw [mul_pow, mul_pow, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
            show n / g + (m - n) / g = m / g by omega]
      rw [halg] at hmap
      exact ⟨ε', hε', hdet_mn.trans hmap⟩

/-- **Headline Theorem 1 (Universal Sylvester Determinant Identity over ANY `[CommRing O]`):**
For ANY commutative ring `O`, ANY `a b c d : O`, and ANY `1 ≤ m`, `1 ≤ n` with `g := Nat.gcd m n`,
there exists a sign `ε ∈ {1, -1}` (depending ONLY on `m, n`) such that
`det(sylMat a b c d m n) = ε * (a^(n/g) * d^(m/g) - b^(n/g) * c^(m/g))^g`.
In particular, when `Nat.Coprime m n` (`g = 1`), `det(sylMat a b c d m n) = ± (a^n * d^m - b^n * c^m)`. -/
theorem theorem_universal_sylvester_determinant_identity
    {O : Type*} [CommRing O] (a b c d : O) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (sylMat a b c d m n).det =
        (ε : O) * (a ^ (n / Nat.gcd m n) * d ^ (m / Nat.gcd m n) -
          b ^ (n / Nat.gcd m n) * c ^ (m / Nat.gcd m n)) ^ (Nat.gcd m n) := by
  obtain ⟨ε, hε, huniv⟩ := sylMat_det_universal_mvpoly (m + n) m n rfl hm hn
  let φ : MvPolynomial (Fin 4) ℤ →+* O := (MvPolynomial.aeval ![a, b, c, d]).toRingHom
  have hmap := congrArg φ huniv
  rw [RingHom.map_det, RingHom.mapMatrix_apply, sylMat_map] at hmap
  have hφ0 : φ (MvPolynomial.X 0) = a := by simp [φ]
  have hφ1 : φ (MvPolynomial.X 1) = b := by simp [φ]
  have hφ2 : φ (MvPolynomial.X 2) = c := by simp [φ]
  have hφ3 : φ (MvPolynomial.X 3) = d := by simp [φ]
  rw [map_mul, map_intCast, map_pow, map_sub, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, hφ0, hφ1, hφ2, hφ3] at hmap
  exact ⟨ε, hε, hmap⟩

/-! ============================================================================================
## SECTION 2 — UNIVERSAL RING THEOREM B: EUCLID CHAIN & SYLVESTER `O`-BASES
============================================================================================ -/

/-- A binomial `a T^m - b ∈ O[X]`. -/
noncomputable def binomPoly {O : Type*} [CommRing O] (a b : O) (m : ℕ) : O[X] :=
  Polynomial.C a * Polynomial.X ^ m - Polynomial.C b

/-- The `m + n` Sylvester shift polynomials of `(a T^m - b, c T^n - d)`:
for `r < n`, `T^r * (a T^m - b)`; for `n ≤ r < m + n`, `T^(r - n) * (c T^n - d)`. -/
noncomputable def sylShift {O : Type*} [CommRing O] (a b c d : O) (m n : ℕ)
    (r : Fin (m + n)) : O[X] :=
  if r.val < n then
    Polynomial.X ^ r.val * binomPoly a b m
  else
    Polynomial.X ^ (r.val - n) * binomPoly c d n

private lemma coeff_sylShift {O : Type*} [CommRing O] (a b c d : O) (m n : ℕ)
    (r col : Fin (m + n)) :
    (sylShift a b c d m n r).coeff col.val = sylMat a b c d m n r col := by
  dsimp only [sylShift, binomPoly, sylMat]
  by_cases hr : r.val < n
  · simp only [hr, ↓reduceIte, Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [hr, ↓reduceIte, Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | (exfalso; omega) | ring

private lemma coeff_sylShift_ge {O : Type*} [CommRing O] (a b c d : O) (m n : ℕ)
    (r : Fin (m + n)) {k : ℕ} (hk : m + n ≤ k) :
    (sylShift a b c d m n r).coeff k = 0 := by
  dsimp only [sylShift, binomPoly]
  by_cases hr : r.val < n
  · simp only [hr, ↓reduceIte, Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [hr, ↓reduceIte, Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | (exfalso; omega) | ring

/-- Linear independence of the Sylvester shifts over ANY `[CommRing O]` whenever
`det(sylMat a b c d m n)` is a non-zero-divisor in `O`! (Pure adjugate proof!) -/
private lemma sylShift_linearIndependent_of_det_nzd {O : Type*} [CommRing O]
    (a b c d : O) (m n : ℕ)
    (hnzd : ∀ x : O, (sylMat a b c d m n).det * x = 0 → x = 0) :
    ∀ coeffs : Fin (m + n) → O,
      (∑ r : Fin (m + n), Polynomial.C (coeffs r) * sylShift a b c d m n r = 0) →
      ∀ r, coeffs r = 0 := by
  intro coeffs hsum
  have hvm : Matrix.vecMul coeffs (sylMat a b c d m n) = 0 := by
    ext col
    have hcoeff := congrArg (fun p : O[X] => p.coeff col.val) hsum
    rw [finset_sum_coeff, Polynomial.coeff_zero] at hcoeff
    simp only [Polynomial.coeff_C_mul, coeff_sylShift] at hcoeff
    simpa [Matrix.vecMul, dotProduct] using hcoeff
  have hadj := congrArg (fun v => Matrix.vecMul v (sylMat a b c d m n).adjugate) hvm
  rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
  intro r
  have hr := congrFun hadj r
  simp only [Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
  exact hnzd (coeffs r) hr

/-- Inductive specification of a pair `(a, b, m; c, d, n)` reachable along the subtractive
Euclid chain starting from `(1, α, S; 1, π, K)` in `O[X]`. -/
inductive EuclidChainPair {O : Type*} [CommRing O] (π α : O) (S K : ℕ) :
    O → O → ℕ → O → O → ℕ → Prop
  | init : EuclidChainPair π α S K 1 α S 1 π K
  | step_gt {a b c d : O} {m n : ℕ} :
      EuclidChainPair π α S K a b m c d n → n < m →
      EuclidChainPair π α S K (a * d) (b * c) (m - n) c d n
  | step_swap {a b c d : O} {m n : ℕ} :
      EuclidChainPair π α S K a b m c d n →
      EuclidChainPair π α S K c d n a b m

/-- Every polynomial `F` of degree `< m + n` in `span {a T^m - b, c T^n - d}` is an `O`-linear
combination of the `m + n` Sylvester shifts `sylShift a b c d m n r`, proved by Euclid-chain
induction using ONLY `IsCoprime a c` (ZERO `IsDomain` / field / quotient assumptions!). -/
private lemma euclidChainPair_invariants {O : Type*} [CommRing O]
    {π α : O} (hcop_elem : IsCoprime π α) {S K : ℕ} (hS : 1 ≤ S) (hK : 1 ≤ K)
    {a b c d : O} {m n : ℕ} (hchain : EuclidChainPair π α S K a b m c d n) :
    1 ≤ m ∧ 1 ≤ n ∧
    Nat.gcd m n = Nat.gcd S K ∧
    binomPoly a b m ∈ univKummerIdeal π α S K ∧
    binomPoly c d n ∈ univKummerIdeal π α S K ∧
    IsCoprime a c ∧
    IsCoprime (a * d) (b * c) ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      a ^ (n / Nat.gcd S K) * d ^ (m / Nat.gcd S K) -
        b ^ (n / Nat.gcd S K) * c ^ (m / Nat.gcd S K) =
      (ε : O) * (π ^ (S / Nat.gcd S K) - α ^ (K / Nat.gcd S K))) ∧
    (∀ F : O[X], F ∈ univKummerIdeal π α S K → (∀ k ≥ m + n, F.coeff k = 0) →
      ∃ coeffs : Fin (m + n) → O,
        F = ∑ r : Fin (m + n), Polynomial.C (coeffs r) * sylShift a b c d m n r) := by
  induction hchain with
  | init =>
    set g := Nat.gcd S K
    refine ⟨hS, hK, rfl, ?_, ?_, isCoprime_one_left, ?_, ?_, ?_⟩
    · -- 1 * X^S - α ∈ J
      have : binomPoly (1 : O) α S = Polynomial.X ^ S - Polynomial.C α := by
        simp [binomPoly]
      rw [this]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · -- 1 * X^K - π ∈ J
      have : binomPoly (1 : O) π K = Polynomial.X ^ K - Polynomial.C π := by
        simp [binomPoly]
      rw [this]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · simpa [one_mul, mul_one] using hcop_elem
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp [one_pow, one_mul]
    · -- Base spanning at (X^S - α, X^K - π): any F ∈ J with deg < S + K is in span of sylShift!
      intro F hFJ hFdeg
      nontriviality O
      -- Write F = U * (X^K - π) + V * (X^S - α)
      rw [univKummerIdeal, Ideal.mem_span_pair] at hFJ
      rcases hFJ with ⟨U, V, hUV⟩
      -- Divide V by the monic polynomial X^K - C π: V = Q * (X^K - C π) + R with deg R < K
      have hmon : (Polynomial.X ^ K - Polynomial.C π : O[X]).Monic :=
        Polynomial.monic_X_pow_sub_C π (by omega)
      set R : O[X] := V %ₘ (Polynomial.X ^ K - Polynomial.C π)
      set Q : O[X] := V /ₘ (Polynomial.X ^ K - Polynomial.C π)
      have hdiv : V = (Polynomial.X ^ K - Polynomial.C π) * Q + R :=
        (Polynomial.modByMonic_add_div V (Polynomial.X ^ K - Polynomial.C π)).symm.trans (add_comm _ _)
      have hR_deg : ∀ k ≥ K, R.coeff k = 0 := by
        intro k hk
        have hlt : R.degree < (Polynomial.X ^ K - Polynomial.C π : O[X]).degree :=
          Polynomial.degree_modByMonic_lt V hmon
        rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < K)] at hlt
        exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hk))
      set A : O[X] := U + Q * (Polynomial.X ^ S - Polynomial.C α)
      have hF_eq : F = R * (Polynomial.X ^ S - Polynomial.C α) + A * (Polynomial.X ^ K - Polynomial.C π) := by
        calc F = U * (Polynomial.X ^ K - Polynomial.C π) + V * (Polynomial.X ^ S - Polynomial.C α) := hUV.symm
          _ = U * (Polynomial.X ^ K - Polynomial.C π) +
                ((Polynomial.X ^ K - Polynomial.C π) * Q + R) * (Polynomial.X ^ S - Polynomial.C α) := by rw [hdiv]
          _ = R * (Polynomial.X ^ S - Polynomial.C α) + A * (Polynomial.X ^ K - Polynomial.C π) := by
                dsimp only [A]; ring
      -- Since deg F < S + K and deg(R * (X^S - α)) < S + K, we must have deg(A * (X^K - π)) < S + K,
      -- and since X^K - π is monic of degree K, this forces A.coeff k = 0 for all k ≥ S!
      have hRS_deg : ∀ k ≥ S + K, (R * (Polynomial.X ^ S - Polynomial.C α)).coeff k = 0 := by
        intro k hk
        rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
        rw [ite_eq_left (by omega), hR_deg (k - S) (by omega), hR_deg k (by omega), zero_mul, sub_zero]
      have hAK_deg : ∀ k ≥ S + K, (A * (Polynomial.X ^ K - Polynomial.C π)).coeff k = 0 := by
        intro k hk
        have h1 : F.coeff k = (R * (Polynomial.X ^ S - Polynomial.C α)).coeff k +
            (A * (Polynomial.X ^ K - Polynomial.C π)).coeff k := by
          rw [hF_eq, Polynomial.coeff_add]
        rw [hFdeg k hk, hRS_deg k hk, zero_add] at h1
        exact h1.symm
      have hA_deg : ∀ k ≥ S, A.coeff k = 0 := by
        -- Downward induction from A.natDegree + 1
        by_contra hne
        push Not at hne
        -- Find the largest k ≥ S with A.coeff k ≠ 0 (it's bounded by A.natDegree!)
        have hle_nd : ∀ k, A.coeff k ≠ 0 → k ≤ A.natDegree := fun k hk => Polynomial.le_natDegree_of_ne_zero hk
        rcases hne with ⟨k0, hk0S, hk0ne⟩
        have hnd_ge : S ≤ A.natDegree := le_trans hk0S (hle_nd k0 hk0ne)
        have hnd_ne : A.coeff A.natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => hk0ne (by simp [h0]))
        have htop := hAK_deg (A.natDegree + K) (by omega)
        rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C] at htop
        have hzero : A.coeff (A.natDegree + K) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, zero_mul, sub_zero] at htop
        exact hnd_ne htop
      -- Expand R = ∑_{i < K} R.coeff i * X^i and A = ∑_{j < S} A.coeff j * X^j!
      refine ⟨fun r => if r.val < K then R.coeff r.val else A.coeff (r.val - K), ?_⟩
      have hR_sum : R = ∑ i : Fin K, Polynomial.C (R.coeff i.val) * Polynomial.X ^ i.val := by
        ext k
        rw [finset_sum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hk : k < K
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hi; exact ite_eq_right (fun h => hi (Fin.ext h.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hR_deg k (by omega)]
          symm
          exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
      have hA_sum : A = ∑ j : Fin S, Polynomial.C (A.coeff j.val) * Polynomial.X ^ j.val := by
        ext k
        rw [finset_sum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hk : k < S
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro j _ hj; exact ite_eq_right (fun h => hj (Fin.ext h.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hA_deg k (by omega)]
          symm
          exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
      conv_lhs => rw [hF_eq, hR_sum, hA_sum, Finset.sum_mul, Finset.sum_mul]
      -- Split ∑ r : Fin (S + K) into r < K and r ≥ K
      let e : Fin (S + K) ≃ Fin K ⊕ Fin S :=
        { toFun := fun r => if h : r.val < K then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - K, by omega⟩
          invFun := fun s => match s with
            | Sum.inl i => ⟨i.val, by omega⟩
            | Sum.inr j => ⟨j.val + K, by omega⟩
          left_inv := fun r => by
            ext; dsimp only
            by_cases h : r.val < K
            · simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte]; omega
          right_inv := fun s => by
            cases s with
            | inl i => simp [i.isLt]
            | inr j =>
              have hnot : ¬ (j.val + K < K) := by omega
              simp [hnot] }
      symm
      rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [e, sylShift, binomPoly, i.isLt]; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (j.val + K < K) := by omega
        simp [e, sylShift, binomPoly, hnot]; ring
  | @step_gt a b c d m n _ hgt ih =>
    rcases ih with ⟨hm, hn, hgcd, hPJ, hP'J, hac, hadbc, ⟨ε, hε, hdet_id⟩, hspan⟩
    have hmn1 : 1 ≤ m - n := by omega
    have hgcd' : Nat.gcd (m - n) n = Nat.gcd S K := by
      have h1 := Nat.gcd_add_self_right n (m - n)
      rw [Nat.sub_add_cancel hgt.le, Nat.gcd_comm] at h1
      rw [Nat.gcd_comm, ← h1, hgcd]
    have hP''_eq : binomPoly (a * d) (b * c) (m - n) =
        Polynomial.C c * binomPoly a b m - Polynomial.C a * Polynomial.X ^ (m - n) * binomPoly c d n := by
      dsimp only [binomPoly]
      have hpow : Polynomial.X ^ (m - n) * (Polynomial.X : O[X]) ^ n = Polynomial.X ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hgt.le]
      rw [map_mul, map_mul]
      calc Polynomial.C a * Polynomial.C d * Polynomial.X ^ (m - n) - Polynomial.C b * Polynomial.C c
          = Polynomial.C c * (Polynomial.C a * (Polynomial.X ^ (m - n) * Polynomial.X ^ n) - Polynomial.C b) -
              Polynomial.C a * Polynomial.X ^ (m - n) * (Polynomial.C c * Polynomial.X ^ n - Polynomial.C d) := by
              ring
        _ = Polynomial.C c * (Polynomial.C a * Polynomial.X ^ m - Polynomial.C b) -
              Polynomial.C a * Polynomial.X ^ (m - n) * (Polynomial.C c * Polynomial.X ^ n - Polynomial.C d) := by
              rw [hpow]
    have hP''J : binomPoly (a * d) (b * c) (m - n) ∈ univKummerIdeal π α S K := by
      rw [hP''_eq]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hPJ) (Ideal.mul_mem_left _ _ hP'J)
    have had_c : IsCoprime (a * d) c :=
      IsCoprime.mul_left hac (IsCoprime.of_mul_right_right (IsCoprime.of_mul_left_right hadbc))
    have hnext_cop : IsCoprime ((a * d) * d) ((b * c) * c) := by
      have h1 : IsCoprime (a * d) c := had_c
      have h2 : IsCoprime d (b * c) := IsCoprime.of_mul_left_right hadbc
      have h3 : IsCoprime d c := IsCoprime.of_mul_right_right h2
      exact IsCoprime.mul_left (IsCoprime.mul_right hadbc h1) (IsCoprime.mul_right h2 h3)
    have hdet_id' : (a * d) ^ (n / Nat.gcd S K) * d ^ ((m - n) / Nat.gcd S K) -
        (b * c) ^ (n / Nat.gcd S K) * c ^ ((m - n) / Nat.gcd S K) =
        (ε : O) * (π ^ (S / Nat.gcd S K) - α ^ (K / Nat.gcd S K)) := by
      set g := Nat.gcd S K
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left K (by omega)
      have hd1 : g ∣ m := by rw [← hgcd]; exact Nat.gcd_dvd_left m n
      have hd2 : g ∣ n := by rw [← hgcd]; exact Nat.gcd_dvd_right m n
      have hd3 : g ∣ (m - n) := Nat.dvd_sub hd1 hd2
      have hdiv : n / g + (m - n) / g = m / g := by
        have h1 : g * (n / g + (m - n) / g) = g * (m / g) := by
          rw [Nat.mul_add, Nat.mul_div_cancel' hd2, Nat.mul_div_cancel' hd3,
              add_comm, Nat.sub_add_cancel hgt.le, Nat.mul_div_cancel' hd1]
        exact Nat.eq_of_mul_eq_mul_left hg_pos h1
      rw [mul_pow, mul_pow, mul_assoc, mul_assoc, ← pow_add, ← pow_add, hdiv]
      exact hdet_id
    refine ⟨hmn1, hn, hgcd', hP''J, hP'J, had_c, hnext_cop, ⟨ε, hε, hdet_id'⟩, ?_⟩
    -- Spanning step: F ∈ J with deg F < (m - n) + n = m!
    -- Since m < m + n, by IH F = A * P + B * P' with deg A < n, deg B < m.
    -- Split B = B_lo + X^(m-n) * B_hi with deg B_lo < m - n, deg B_hi < n.
    -- Look at coefficients in degrees m .. m + n - 1: a * A_i + c * B_hi_i = 0 for all i < n!
    -- Since IsCoprime a c (u * a + v * c = 1), Q_i = v * A_i - u * B_hi_i satisfies
    -- A_i = c * Q_i and B_hi_i = -a * Q_i, hence F = Q * P'' + B_lo * P'!
    intro F hFJ hFdeg
    have hFdeg_mn : ∀ k ≥ m + n, F.coeff k = 0 := fun k hk => hFdeg k (by omega)
    obtain ⟨coeffs, hFsum⟩ := hspan F hFJ hFdeg_mn
    -- Extract A_i = coeffs i (i < n), B_lo_j = coeffs (n + j) (j < m - n), B_hi_i = coeffs (m + i) (i < n)
    have htop_eq : ∀ i : Fin n, a * coeffs ⟨i.val, by omega⟩ + c * coeffs ⟨m + i.val, by omega⟩ = 0 := by
      intro i
      have h0 : F.coeff (m + i.val) = 0 := hFdeg (m + i.val) (by omega)
      rw [hFsum, finset_sum_coeff] at h0
      have hterm : ∀ r : Fin (m + n),
          (Polynomial.C (coeffs r) * sylShift a b c d m n r).coeff (m + i.val) =
          (if r.val = i.val then a * coeffs r else 0) +
          (if r.val = m + i.val then c * coeffs r else 0) := by
        intro r
        rw [Polynomial.coeff_C_mul, coeff_sylShift a b c d m n r ⟨m + i.val, by omega⟩]
        dsimp only [sylMat]
        split_ifs <;> first | (exfalso; omega) | ring
      simp_rw [hterm] at h0
      rw [Finset.sum_add_distrib] at h0
      have hs1 : ∑ r : Fin (m + n), (if r.val = i.val then a * coeffs r else 0) =
          a * coeffs ⟨i.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp
        · intro r _ hr; exact ite_eq_right (fun h => hr (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ∑ r : Fin (m + n), (if r.val = m + i.val then c * coeffs r else 0) =
          c * coeffs ⟨m + i.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨m + i.val, by omega⟩]
        · simp
        · intro r _ hr; exact ite_eq_right (fun h => hr (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2] at h0
      exact h0
    rcases hac with ⟨u, v, huv⟩
    let Qcoeff : Fin n → O := fun i => v * coeffs ⟨i.val, by omega⟩ - u * coeffs ⟨m + i.val, by omega⟩
    have hA_eq : ∀ i : Fin n, coeffs ⟨i.val, by omega⟩ = c * Qcoeff i := by
      intro i
      have ht := htop_eq i
      dsimp only [Qcoeff]
      linear_combination -coeffs ⟨i.val, by omega⟩ * huv + u * ht
    have hBhi_eq : ∀ i : Fin n, coeffs ⟨m + i.val, by omega⟩ = -a * Qcoeff i := by
      intro i
      have ht := htop_eq i
      dsimp only [Qcoeff]
      linear_combination -coeffs ⟨m + i.val, by omega⟩ * huv + v * ht
    refine ⟨fun r => if hr : r.val < n then Qcoeff ⟨r.val, hr⟩
        else coeffs ⟨r.val, by omega⟩, ?_⟩
    -- Verify equality of both polynomial sums!
    -- Split ∑_{r : Fin (m + n)} into 3 parts: i < n, j ∈ [n, m), i' ∈ [m, m + n)
    have hsplit_old : ∑ r : Fin (m + n), Polynomial.C (coeffs r) * sylShift a b c d m n r =
        (∑ i : Fin n, (Polynomial.C (coeffs ⟨i.val, by omega⟩) * (Polynomial.X ^ i.val * binomPoly a b m) +
          Polynomial.C (coeffs ⟨m + i.val, by omega⟩) * (Polynomial.X ^ (m - n + i.val) * binomPoly c d n))) +
        ∑ j : Fin (m - n), Polynomial.C (coeffs ⟨n + j.val, by omega⟩) * (Polynomial.X ^ j.val * binomPoly c d n) := by
      let e3 : Fin (m + n) ≃ (Fin n ⊕ Fin n) ⊕ Fin (m - n) :=
        { toFun := fun r =>
            if h1 : r.val < n then Sum.inl (Sum.inl ⟨r.val, h1⟩)
            else if h2 : r.val < m then Sum.inr ⟨r.val - n, by omega⟩
            else Sum.inl (Sum.inr ⟨r.val - m, by omega⟩)
          invFun := fun s => match s with
            | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
            | Sum.inl (Sum.inr i) => ⟨m + i.val, by omega⟩
            | Sum.inr j => ⟨n + j.val, by omega⟩
          left_inv := fun r => by
            ext; dsimp only
            by_cases h1 : r.val < n
            · simp only [h1, ↓reduceDIte]
            · by_cases h2 : r.val < m
              · simp only [h1, h2, ↓reduceDIte]; omega
              · simp only [h1, h2, ↓reduceDIte]; omega
          right_inv := fun s => by
            rcases s with (i | i) | j
            · simp [i.isLt]
            · have h1 : ¬ (m + i.val < n) := by omega
              have h2 : ¬ (m + i.val < m) := by omega
              simp [h1, h2]
            · have h1 : ¬ (n + j.val < n) := by omega
              have h2 : n + j.val < m := by omega
              simp [h1, h2] }
      rw [← Equiv.sum_comp e3.symm, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ (m + i.val < n) := by omega
        have hsub : m + i.val - n = m - n + i.val := by omega
        simp [e3, sylShift, i.isLt, hnot, hsub]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (n + j.val < n) := by omega
        simp [e3, sylShift, hnot]
    have hsplit_new :
        ∑ r : Fin ((m - n) + n),
          Polynomial.C (if hr : r.val < n then Qcoeff ⟨r.val, hr⟩ else coeffs ⟨r.val, by omega⟩) *
            sylShift (a * d) (b * c) c d (m - n) n r =
        (∑ i : Fin n, Polynomial.C (Qcoeff i) * (Polynomial.X ^ i.val * binomPoly (a * d) (b * c) (m - n))) +
        ∑ j : Fin (m - n), Polynomial.C (coeffs ⟨n + j.val, by omega⟩) * (Polynomial.X ^ j.val * binomPoly c d n) := by
      let e2 : Fin ((m - n) + n) ≃ Fin n ⊕ Fin (m - n) :=
        { toFun := fun r => if h : r.val < n then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - n, by omega⟩
          invFun := fun s => match s with
            | Sum.inl i => ⟨i.val, by omega⟩
            | Sum.inr j => ⟨n + j.val, by omega⟩
          left_inv := fun r => by
            ext; dsimp only
            by_cases h : r.val < n
            · simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte]; omega
          right_inv := fun s => by
            cases s with
            | inl i => simp [i.isLt]
            | inr j =>
              have hnot : ¬ (n + j.val < n) := by omega
              simp [hnot] }
      rw [← Equiv.sum_comp e2.symm, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [e2, sylShift, i.isLt]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (n + j.val < n) := by omega
        simp [e2, sylShift, hnot]
    rw [hFsum, hsplit_old, hsplit_new]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA_eq i, hBhi_eq i, hP''_eq, map_mul, map_mul, map_neg, pow_add]
    ring
  | @step_swap a b c d m n _ ih =>
    rcases ih with ⟨hm, hn, hgcd, hPJ, hP'J, hac, hadbc, ⟨ε, hε, hdet_id⟩, hspan⟩
    refine ⟨hn, hm, (Nat.gcd_comm n m).trans hgcd, hP'J, hPJ, hac.symm, ?_, ?_, ?_⟩
    · -- IsCoprime (c * b) (d * a) from IsCoprime (a * d) (b * c)
      rw [mul_comm c b, mul_comm d a]; exact hadbc.symm
    · refine ⟨-ε, by rcases hε with rfl | rfl <;> norm_num, ?_⟩
      have : c ^ (m / Nat.gcd S K) * b ^ (n / Nat.gcd S K) - d ^ (m / Nat.gcd S K) * a ^ (n / Nat.gcd S K) =
          -(a ^ (n / Nat.gcd S K) * d ^ (m / Nat.gcd S K) - b ^ (n / Nat.gcd S K) * c ^ (m / Nat.gcd S K)) := by ring
      rw [this, hdet_id]; push_cast; ring
    · -- Swap shifts via bijection Fin (n + m) ≃ Fin (m + n)
      intro F hFJ hFdeg
      obtain ⟨coeffs, hFsum⟩ := hspan F hFJ (fun k hk => hFdeg k (by omega))
      let σ : Fin (n + m) ≃ Fin (m + n) :=
        { toFun := fun r => ⟨if r.val < m then r.val + n else r.val - m, by split_ifs <;> omega⟩
          invFun := fun r => ⟨if r.val < n then r.val + m else r.val - n, by split_ifs <;> omega⟩
          left_inv := fun r => by ext; dsimp only; split_ifs <;> omega
          right_inv := fun r => by ext; dsimp only; split_ifs <;> omega }
      refine ⟨fun r => coeffs (σ r), ?_⟩
      rw [hFsum, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      dsimp only [sylShift, σ, Equiv.coe_fn_mk]
      by_cases hr : r.val < m
      · have hnot : ¬ (r.val + n < n) := by omega
        simp only [hr, hnot, ↓reduceIte, Nat.add_sub_cancel]
      · have hlt : r.val - m < n := by omega
        simp only [hr, hlt, ↓reduceIte]

/-- **Headline Theorem 2 (`cycle-algebra` Universal Ring Theorem B — Euclid-Chain Sylvester `O`-Bases):**
For ANY commutative ring `O`, comaximal `π, α : O` (`IsCoprime π α`), `1 ≤ S`, `1 ≤ K`,
`Nat.Coprime S K`, and ANY pair `(a, b, m; c, d, n)` reachable along `EuclidChainPair π α S K`:
1. `P := a T^m - b ∈ J`, `P' := c T^n - d ∈ J`, `IsCoprime a c`, `IsCoprime (a * d) (b * c)`;
2. `a^n d^m - b^n c^m = ± (π^S - α^K)` and `det(sylMat a b c d m n) = ± (π^S - α^K)`;
3. Every `F ∈ J` of degree `< m + n` is an `O`-linear combination of the `m + n` Sylvester shifts
   `sylShift a b c d m n r`;
4. Whenever `π^S - α^K` is a non-zero-divisor in `O`, those `m + n` Sylvester shifts are
   `O`-linearly independent (hence an exact `O`-basis of `L_{m+n-1}`). -/
theorem theorem_B_universal_ring_euclid_sylvester_basis
    {O : Type*} [CommRing O] {π α : O} (hcop_elem : IsCoprime π α)
    {S K : ℕ} (hS : 1 ≤ S) (hK : 1 ≤ K) (hcop : Nat.Coprime S K)
    {a b c d : O} {m n : ℕ} (hchain : EuclidChainPair π α S K a b m c d n) :
    binomPoly a b m ∈ univKummerIdeal π α S K ∧
    binomPoly c d n ∈ univKummerIdeal π α S K ∧
    IsCoprime a c ∧
    IsCoprime (a * d) (b * c) ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a ^ n * d ^ m - b ^ n * c ^ m = (ε : O) * (π ^ S - α ^ K)) ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (sylMat a b c d m n).det = (ε : O) * (π ^ S - α ^ K)) ∧
    (∀ F : O[X], F ∈ univKummerIdeal π α S K → (∀ k ≥ m + n, F.coeff k = 0) →
      ∃ coeffs : Fin (m + n) → O,
        F = ∑ r : Fin (m + n), Polynomial.C (coeffs r) * sylShift a b c d m n r) ∧
    ((∀ x : O, (π ^ S - α ^ K) * x = 0 → x = 0) →
      ∀ coeffs : Fin (m + n) → O,
        (∑ r : Fin (m + n), Polynomial.C (coeffs r) * sylShift a b c d m n r = 0) →
        ∀ r, coeffs r = 0) := by
  obtain ⟨hm, hn, hgcd, hPJ, hP'J, hac, hadbc, ⟨ε1, hε1, hdet_id⟩, hspan⟩ :=
    euclidChainPair_invariants hcop_elem hS hK hchain
  have hg1 : Nat.gcd S K = 1 := hcop.gcd_eq_one
  have hgmn1 : Nat.gcd m n = 1 := hgcd.trans hg1
  rw [hg1, Nat.div_one, Nat.div_one, Nat.div_one, Nat.div_one] at hdet_id
  obtain ⟨ε2, hε2, hdet_syl⟩ := theorem_universal_sylvester_determinant_identity a b c d hm hn
  rw [hgmn1, Nat.div_one, Nat.div_one, pow_one, hdet_id] at hdet_syl
  have hε12 : ε2 * ε1 = 1 ∨ ε2 * ε1 = -1 := by
    rcases hε2 with rfl | rfl <;> rcases hε1 with rfl | rfl <;> norm_num
  have hdet_D : (sylMat a b c d m n).det = ((ε2 * ε1 : ℤ) : O) * (π ^ S - α ^ K) := by
    rw [hdet_syl]; push_cast; ring
  refine ⟨hPJ, hP'J, hac, hadbc, ⟨ε1, hε1, hdet_id⟩, ⟨ε2 * ε1, hε12, hdet_D⟩, hspan, ?_⟩
  intro hnzd
  refine sylShift_linearIndependent_of_det_nzd a b c d m n fun x hx => ?_
  rw [hdet_D] at hx
  rcases hε12 with h1 | hm1
  · rw [h1, Int.cast_one, one_mul] at hx; exact hnzd x hx
  · rw [hm1, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_mul, neg_eq_zero] at hx; exact hnzd x hx

/-! ============================================================================================
## SECTION 3 — NON-COPRIME `g = gcd(K, S)` INDEX & DETERMINANT OVER `ℤ` (`rinf-b-followup.md`)
============================================================================================ -/

/-- The degree-`≤ d` polynomial lattice `L_d = J ∩ ℤ[T]_{≤ d}` represented as an `AddSubgroup` of
`Fin (d + 1) → ℤ` (coefficients of `1, T, ..., T^d`). -/
noncomputable def collatzPolySubgroup (S K d : ℕ) : AddSubgroup (Fin (d + 1) → ℤ) where
  carrier := {c | (∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ k.val) ∈
    univKummerIdeal (2 : ℤ) (3 : ℤ) S K}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    have hsum : ∑ k : Fin (d + 1), Polynomial.C (a k + b k) * Polynomial.X ^ k.val =
        (∑ k : Fin (d + 1), Polynomial.C (a k) * Polynomial.X ^ k.val) +
        (∑ k : Fin (d + 1), Polynomial.C (b k) * Polynomial.X ^ k.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_add, add_mul]
    rw [hsum]
    exact Ideal.add_mem _ ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
      Ideal.zero_mem]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at ha ⊢
    have hsum : ∑ k : Fin (d + 1), Polynomial.C (-a k) * Polynomial.X ^ k.val =
        -(∑ k : Fin (d + 1), Polynomial.C (a k) * Polynomial.X ^ k.val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_neg, neg_mul]
    rw [hsum]
    exact Submodule.neg_mem _ ha

/-- Extract the `j`-th mod-`g` slice polynomial `slicePoly g j F = ∑_q F.coeff (j + q * g) Y^q`. -/
noncomputable def slicePoly {O : Type*} [CommRing O] (g j : ℕ) (F : O[X]) : O[X] :=
  ∑ q ∈ Finset.range (F.natDegree + 1), Polynomial.C (F.coeff (j + q * g)) * Polynomial.X ^ q

private lemma coeff_slicePoly {O : Type*} [CommRing O] {g j : ℕ} (hg : 1 ≤ g) (F : O[X]) (q : ℕ) :
    (slicePoly g j F).coeff q = F.coeff (j + q * g) := by
  dsimp only [slicePoly]
  rw [finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hq : q < F.natDegree + 1
  · rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      have hne : q ≠ r := hr.symm
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_range.mpr hq) h
  · have hge : F.natDegree < j + q * g := by
      have : q ≤ q * g := Nat.le_mul_of_pos_right q (by omega)
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hge]
    exact Finset.sum_eq_zero fun r hr => by
      have hrlt : r < F.natDegree + 1 := Finset.mem_range.mp hr
      have hne : q ≠ r := by omega
      simp only [hne, ↓reduceIte]

private lemma slicePoly_add {O : Type*} [CommRing O] {g j : ℕ} (hg : 1 ≤ g) (F G : O[X]) :
    slicePoly g j (F + G) = slicePoly g j F + slicePoly g j G := by
  ext q
  rw [Polynomial.coeff_add, coeff_slicePoly hg, coeff_slicePoly hg, coeff_slicePoly hg,
      Polynomial.coeff_add]

private lemma slicePoly_mul_X_pow_mul {O : Type*} [CommRing O] {g j : ℕ} (hg : 1 ≤ g)
    (hj : j < g) (m : ℕ) (A : O[X]) :
    slicePoly g j (A * Polynomial.X ^ (m * g)) = slicePoly g j A * Polynomial.X ^ m := by
  ext q
  rw [coeff_slicePoly hg, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
  by_cases hqm : m ≤ q
  · have h1 : m * g ≤ j + q * g := by nlinarith
    rw [ite_eq_left h1, ite_eq_left hqm, coeff_slicePoly hg]
    congr 1
    have : (q - m) * g + m * g = q * g := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqm]
    omega
  · have h1 : ¬ (m * g ≤ j + q * g) := by
      have hqm' : q + 1 ≤ m := by omega
      have : (q + 1) * g ≤ m * g := Nat.mul_le_mul_right g hqm'
      nlinarith
    rw [ite_eq_right h1, ite_eq_right hqm]

private lemma slicePoly_sub {O : Type*} [CommRing O] {g j : ℕ} (hg : 1 ≤ g) (F G : O[X]) :
    slicePoly g j (F - G) = slicePoly g j F - slicePoly g j G := by
  ext q
  rw [Polynomial.coeff_sub, coeff_slicePoly hg, coeff_slicePoly hg, coeff_slicePoly hg,
      Polynomial.coeff_sub]

private lemma slicePoly_mul_C {O : Type*} [CommRing O] {g j : ℕ} (hg : 1 ≤ g) (A : O[X]) (c : O) :
    slicePoly g j (A * Polynomial.C c) = slicePoly g j A * Polynomial.C c := by
  ext q
  rw [coeff_slicePoly hg, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, coeff_slicePoly hg]

private lemma slicePoly_reconstruct {O : Type*} [CommRing O] {g : ℕ} (hg : 1 ≤ g) (F : O[X]) :
    F = ∑ j : Fin g, Polynomial.X ^ j.val * (slicePoly g j.val F).comp (Polynomial.X ^ g) := by
  have hcomp_coeff : ∀ (j : Fin g) (P : O[X]) (k : ℕ),
      (Polynomial.X ^ j.val * P.comp (Polynomial.X ^ g)).coeff k =
        if k % g = j.val then P.coeff (k / g) else 0 := by
    intro j P k
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.add_comp, mul_add, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
      split_ifs <;> simp
    | monomial q c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm g q,
          ← mul_assoc, mul_comm (Polynomial.X ^ j.val) (Polynomial.C c), mul_assoc, ← pow_add,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      by_cases hmod : k % g = j.val
      · rw [ite_eq_left hmod]
        have hdiv := Nat.div_add_mod k g
        have hiff : k = j.val + q * g ↔ k / g = q := by
          constructor
          · intro hk
            have h1 : g * (k / g) = g * q := by nlinarith
            exact Nat.eq_of_mul_eq_mul_left (by omega) h1
          · intro hq
            subst hq; nlinarith
        by_cases hq : k / g = q
        · rw [ite_eq_left (hiff.mpr hq), ite_eq_left hq]
        · rw [ite_eq_right (fun h => hq (hiff.mp h)), ite_eq_right hq]
      · rw [ite_eq_right hmod]
        have hne : k ≠ j.val + q * g := by
          intro hk
          have : k % g = j.val := by
            rw [hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          exact hmod this
        rw [ite_eq_right hne]
  ext k
  rw [finset_sum_coeff]
  simp_rw [hcomp_coeff]
  have hlt : k % g < g := Nat.mod_lt k (by omega)
  rw [Finset.sum_eq_single ⟨k % g, hlt⟩]
  · rw [ite_eq_left rfl, coeff_slicePoly hg]
    congr 1
    have := Nat.div_add_mod k g
    nlinarith
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext h.symm))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mem_univKummerIdeal_iff_slices {O : Type*} [CommRing O] (π α : O)
    {S K : ℕ} (_hS : 1 ≤ S) (hK : 1 ≤ K) (F : O[X]) :
    F ∈ univKummerIdeal π α S K ↔
      ∀ j : Fin (Nat.gcd K S), slicePoly (Nat.gcd K S) j.val F ∈
        univKummerIdeal π α (S / Nat.gcd K S) (K / Nat.gcd K S) := by
  set g := Nat.gcd K S
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left S (by omega)
  have hdK : g ∣ K := Nat.gcd_dvd_left K S
  have hdS : g ∣ S := Nat.gcd_dvd_right K S
  have hKg : K / g * g = K := Nat.div_mul_cancel hdK
  have hSg : S / g * g = S := Nat.div_mul_cancel hdS
  constructor
  · intro hF j
    rw [univKummerIdeal, Ideal.mem_span_pair] at hF ⊢
    rcases hF with ⟨A, B, hAB⟩
    refine ⟨slicePoly g j.val A, slicePoly g j.val B, ?_⟩
    conv_rhs =>
      rw [← hAB, mul_sub, mul_sub, slicePoly_add hg_pos, slicePoly_sub hg_pos, slicePoly_sub hg_pos,
          ← hKg, ← hSg,
          slicePoly_mul_X_pow_mul hg_pos j.isLt (K / g) A,
          slicePoly_mul_C hg_pos A π,
          slicePoly_mul_X_pow_mul hg_pos j.isLt (S / g) B,
          slicePoly_mul_C hg_pos B α]
    ring
  · intro hall
    rw [slicePoly_reconstruct hg_pos F]
    refine Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
    have hj := hall j
    rw [univKummerIdeal, Ideal.mem_span_pair] at hj ⊢
    rcases hj with ⟨A, B, hAB⟩
    refine ⟨A.comp (Polynomial.X ^ g), B.comp (Polynomial.X ^ g), ?_⟩
    have hcomp := congrArg (fun p : O[X] => p.comp (Polynomial.X ^ g)) hAB
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp, ← pow_mul] at hcomp
    rw [mul_comm g (K / g), hKg, mul_comm g (S / g), hSg] at hcomp
    exact hcomp

/-- `2^a ≠ 3^b` for `a ≥ 1, b ≥ 1` (by parity: `2^a` is even, `3^b` is odd). -/
private lemma two_pow_sub_three_pow_ne_zero {a b : ℕ} (ha : 1 ≤ a) :
    ((2 : ℤ) ^ a - (3 : ℤ) ^ b) ≠ 0 := by
  have h2 : (2 : ℤ) ^ a % 2 = 0 := by
    have : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    rw [this]; omega
  have h3 : (3 : ℤ) ^ b % 2 = 1 := by
    induction b with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  intro h0
  have heq : (2 : ℤ) ^ a = (3 : ℤ) ^ b := sub_eq_zero.mp h0
  have hmod := congrArg (· % 2) heq
  omega

/-- Ring isomorphism `ℤ ⧸ Ideal.span {D} ≃+* ZMod D.natAbs`. -/
private noncomputable def intQuotSpanEquivZMod (D : ℤ) :
    (ℤ ⧸ Ideal.span {D}) ≃+* ZMod D.natAbs := by
  have hker : RingHom.ker (Int.castRingHom (ZMod D.natAbs)) = Ideal.span {D} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd
  have hsurj : Function.Surjective (Int.castRingHom (ZMod D.natAbs)) := ZMod.ringHom_surjective _
  exact (Ideal.quotientEquivAlgOfEq ℤ hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

/-- **Headline Theorem 3 (`adversarial-falsifier` Non-Coprime `g = gcd(K, S)` Index & Determinant Extension):**
For ALL `1 ≤ K < S` over `ℤ`, let `g := Nat.gcd K S`, `D_red := ((2 : ℤ) ^ (S / g) - 3 ^ (K / g)).natAbs`,
and `L_d := collatzPolySubgroup S K d`:
1. For EVERY `d : ℕ`, `L_d.index = D_red ^ (min g (d + 1))`;
2. `((sylMat (1 : ℤ) 3 1 2 S K).det).natAbs = D_red ^ g`;
3. Concrete non-coprime separation at `(K, S) = (2, 4)`:
   `((2 : ℤ) ^ 4 - 3 ^ 2).natAbs = 7`, whereas `((sylMat (1 : ℤ) 3 1 2 4 2).det).natAbs = 1`
   and `((2 : ℤ) ^ (4 / Nat.gcd 2 4) - 3 ^ (2 / Nat.gcd 2 4)).natAbs ^ Nat.gcd 2 4 = 1`. -/
theorem theorem_B_noncoprime_index_and_determinant :
    (∀ S K d : ℕ, 1 ≤ K → K < S →
      let g := Nat.gcd K S
      let D_red := ((2 : ℤ) ^ (S / g) - (3 : ℤ) ^ (K / g)).natAbs
      (collatzPolySubgroup S K d).index = D_red ^ (min g (d + 1)) ∧
      ((sylMat (1 : ℤ) 3 1 2 S K).det).natAbs = D_red ^ g) ∧
    (((2 : ℤ) ^ 4 - (3 : ℤ) ^ 2).natAbs = 7 ∧
     ((sylMat (1 : ℤ) 3 1 2 4 2).det).natAbs = 1 ∧
     ((2 : ℤ) ^ (4 / Nat.gcd 2 4) - (3 : ℤ) ^ (2 / Nat.gcd 2 4)).natAbs ^ Nat.gcd 2 4 = 1) := by
  constructor
  · intro S K d hK hKS g D_red
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left S (by omega)
    have hK' : 1 ≤ K / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left K S)) hg_pos
    have hS' : 1 ≤ S / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right K S)) hg_pos
    have hcop_SK' : Nat.Coprime (S / g) (K / g) := by
      have := Nat.coprime_div_gcd_div_gcd (m := K) (n := S) hg_pos
      exact this.symm
    have hcop23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
    -- Part (a): Index via coordinatewise evaluation on Fin (min g (d + 1)) → ZMod D_red
    obtain ⟨ρ, _, _, _, _, _, _, heval_iff⟩ :=
      theorem_universal_ring_kummer_isomorphism hcop23 hS' hK' hcop_SK'
    let D : ℤ := (2 : ℤ) ^ (S / g) - (3 : ℤ) ^ (K / g)
    let I_D : Ideal ℤ := Ideal.span {D}
    have hD_ne : D ≠ 0 := two_pow_sub_three_pow_ne_zero hS'
    have hDred_pos : 0 < D_red := Int.natAbs_pos.mpr hD_ne
    have : NeZero D_red := ⟨Nat.ne_of_gt hDred_pos⟩
    let toPoly : (Fin (d + 1) → ℤ) →+ ℤ[X] :=
      { toFun := fun c => ∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
        map_zero' := by simp
        map_add' := fun a b => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Pi.add_apply, map_add, add_mul] }
    let Φ : (Fin (d + 1) → ℤ) →+ (Fin (min g (d + 1)) → ℤ ⧸ I_D) :=
      { toFun := fun c j => Polynomial.eval₂ (Ideal.Quotient.mk I_D) ρ (slicePoly g j.val (toPoly c))
        map_zero' := by
          ext j
          have h0 : slicePoly g j.val (0 : ℤ[X]) = 0 := by
            ext q; rw [coeff_slicePoly hg_pos, Polynomial.coeff_zero, Polynomial.coeff_zero]
          simp [toPoly, h0]
        map_add' := fun a b => by
          ext j
          simp only [Pi.add_apply, map_add, slicePoly_add hg_pos, Polynomial.eval₂_add] }
    have hker : Φ.ker = collatzPolySubgroup S K d := by
      ext c
      rw [AddMonoidHom.mem_ker, funext_iff]
      change (∀ j : Fin (min g (d + 1)),
        Polynomial.eval₂ (Ideal.Quotient.mk I_D) ρ (slicePoly g j.val (toPoly c)) = 0) ↔
        toPoly c ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K
      rw [mem_univKummerIdeal_iff_slices (2 : ℤ) (3 : ℤ) (by omega) hK (toPoly c)]
      constructor
      · intro h j
        by_cases hj : j.val < d + 1
        · exact (heval_iff _).mp (h ⟨j.val, lt_min j.isLt hj⟩)
        · -- Slice j ≥ d + 1 is identically zero since toPoly c has degree ≤ d!
          have hzero : slicePoly g j.val (toPoly c) = 0 := by
            ext q
            rw [coeff_slicePoly hg_pos, Polynomial.coeff_zero]
            simp only [toPoly, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [finset_sum_coeff]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : j.val + q * g ≠ k.val := by omega
            rw [Polynomial.coeff_C_mul_X_pow]
            simp only [hne, ↓reduceIte]
          rw [hzero]
          exact Ideal.zero_mem _
      · intro h j
        exact (heval_iff _).mpr (h ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left _ _)⟩)
    have hsurj : Function.Surjective Φ := by
      intro target
      have hlift : ∀ j : Fin (min g (d + 1)), ∃ a : ℤ, Ideal.Quotient.mk I_D a = target j :=
        fun j => Ideal.Quotient.mk_surjective (target j)
      choose a ha using hlift
      refine ⟨fun k => if hk : k.val < min g (d + 1) then a ⟨k.val, hk⟩ else 0, ?_⟩
      ext j
      have hslice : slicePoly g j.val (toPoly (fun k : Fin (d + 1) =>
          if hk : k.val < min g (d + 1) then a ⟨k.val, hk⟩ else 0)) = Polynomial.C (a j) := by
        ext q
        rw [coeff_slicePoly hg_pos, Polynomial.coeff_C]
        simp only [toPoly, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [finset_sum_coeff]
        by_cases hq0 : q = 0
        · subst hq0
          simp only [↓reduceIte, zero_mul, add_zero]
          have hj_lt : j.val < d + 1 := lt_of_lt_of_le j.isLt (min_le_right _ _)
          rw [Finset.sum_eq_single ⟨j.val, hj_lt⟩]
          · simp [j.isLt]
          · intro k _ hk
            have hne : j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
            rw [Polynomial.coeff_C_mul_X_pow]
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hq0, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          by_cases hk : j.val + q * g = k.val
          · have hnot : ¬ (k.val < min g (d + 1)) := by
              have hqg : g ≤ q * g := Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero hq0)
              have : g ≤ j.val + q * g := by omega
              omega
            simp only [hk, hnot, ↓reduceIte, ↓reduceDIte]
          · simp only [hk, ↓reduceIte]
      change Polynomial.eval₂ (Ideal.Quotient.mk I_D) ρ _ = target j
      rw [hslice, Polynomial.eval₂_C, ha j]
    -- Compute index via QuotientAddGroup.quotientKerEquivOfSurjective
    have hidx : (collatzPolySubgroup S K d).index = D_red ^ (min g (d + 1)) := by
      rw [← hker, AddSubgroup.index]
      let e1 := QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj
      let e2 : (Fin (min g (d + 1)) → ℤ ⧸ I_D) ≃ (Fin (min g (d + 1)) → ZMod D_red) :=
        Equiv.piCongrRight fun _ => (intQuotSpanEquivZMod D).toEquiv
      rw [Nat.card_congr (e1.toEquiv.trans e2), Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin, ZMod.card]
    -- Part (b): Determinant via Headline Theorem 1!
    have hdet : ((sylMat (1 : ℤ) 3 1 2 S K).det).natAbs = D_red ^ g := by
      obtain ⟨ε, hε, hdet_eq⟩ :=
        theorem_universal_sylvester_determinant_identity (1 : ℤ) 3 1 2 (by omega : 1 ≤ S) hK
      have hgcd_comm : Nat.gcd S K = g := Nat.gcd_comm S K
      rw [hgcd_comm, one_pow, one_pow, one_mul, mul_one, Int.cast_id] at hdet_eq
      rw [hdet_eq, Int.natAbs_mul, Int.natAbs_pow]
      have hε1 : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> decide
      rw [hε1, one_mul]
    exact ⟨hidx, hdet⟩
  · -- Concrete separation at (K, S) = (2, 4)
    refine ⟨by norm_num, ?_, by norm_num⟩
    obtain ⟨ε, hε, hdet_eq⟩ :=
      theorem_universal_sylvester_determinant_identity (1 : ℤ) 3 1 2 (by omega : 1 ≤ 4) (by omega : 1 ≤ 2)
    have hgcd42 : Nat.gcd 4 2 = 2 := by decide
    rw [hgcd42, Int.cast_id] at hdet_eq
    rw [hdet_eq]
    rcases hε with rfl | rfl <;> norm_num

/-! ============================================================================================
## SECTION 4 — COROLLARY B′: BOUNDED-HEIGHT `ℤ`-BASES (HEIGHT ≤ 3 FOR `d ≥ S-1`, HEIGHT ≤ 4 FOR `d ≥ K-1`)
============================================================================================ -/

/-- General unit-leading triangular extension of a `ℤ`-basis of `L_{m-1}` to `L_d` (`d ≥ m - 1`)
preserving the sup-norm height bound `H`. -/
private lemma extend_basis_by_unit_leading {J : Ideal ℤ[X]} {m H : ℕ} (hm : 1 ≤ m)
    {B₀ : Fin m → ℤ[X]}
    (hB₀_mem : ∀ i, B₀ i ∈ J)
    (hB₀_deg : ∀ i, ∀ k ≥ m, (B₀ i).coeff k = 0)
    (hB₀_ht : ∀ i k, ((B₀ i).coeff k).natAbs ≤ H)
    (hB₀_span : ∀ F : ℤ[X], F ∈ J → (∀ k ≥ m, F.coeff k = 0) →
      ∃ c : Fin m → ℤ, F = ∑ i : Fin m, Polynomial.C (c i) * B₀ i)
    (hB₀_ind : ∀ c : Fin m → ℤ,
      (∑ i : Fin m, Polynomial.C (c i) * B₀ i = 0) → ∀ i, c i = 0)
    {Q : ℤ[X]} (hQ_mem : Q ∈ J)
    (hQ_deg : ∀ k ≥ m, Q.coeff k = 0)
    (hQ_lead : Q.coeff (m - 1) = 1 ∨ Q.coeff (m - 1) = -1)
    (hQ_ht : ∀ k, (Q.coeff k).natAbs ≤ H)
    {d : ℕ} (hd : m - 1 ≤ d) :
    ∃ B : Fin (d + 1) → ℤ[X],
      (∀ i, B i ∈ J) ∧
      (∀ i, ∀ k > d, (B i).coeff k = 0) ∧
      (∀ i k, ((B i).coeff k).natAbs ≤ H) ∧
      (∀ F : ℤ[X], F ∈ J → (∀ k > d, F.coeff k = 0) →
        ∃ c : Fin (d + 1) → ℤ, F = ∑ i : Fin (d + 1), Polynomial.C (c i) * B i) ∧
      (∀ c : Fin (d + 1) → ℤ,
        (∑ i : Fin (d + 1), Polynomial.C (c i) * B i = 0) → ∀ i, c i = 0) := by
  let B : Fin (d + 1) → ℤ[X] := fun i =>
    if h : i.val < m then B₀ ⟨i.val, h⟩
    else Polynomial.X ^ (i.val - (m - 1)) * Q
  have hB_mem : ∀ i : Fin (d + 1), B i ∈ J := by
    intro i; dsimp only [B]; split_ifs with h
    · exact hB₀_mem _
    · exact Ideal.mul_mem_left _ _ hQ_mem
  have hB_deg : ∀ i : Fin (d + 1), ∀ k > i.val, k ≥ m → (B i).coeff k = 0 := by
    intro i k hki hkm
    dsimp only [B]; split_ifs with h
    · exact hB₀_deg _ k hkm
    · rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · exact hQ_deg (k - (i.val - (m - 1))) (by omega)
      · rfl
  have hB_deg_d : ∀ i : Fin (d + 1), ∀ k > d, (B i).coeff k = 0 :=
    fun i k hk => hB_deg i k (by omega) (by omega)
  have hB_ht : ∀ i : Fin (d + 1), ∀ k, ((B i).coeff k).natAbs ≤ H := by
    intro i k; dsimp only [B]; split_ifs with h
    · exact hB₀_ht _ k
    · rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · exact hQ_ht _
      · simp
  have hB_lead : ∀ i : Fin (d + 1), m ≤ i.val → (B i).coeff i.val = Q.coeff (m - 1) := by
    intro i hi
    dsimp only [B]
    rw [dite_eq_right (by omega), Polynomial.coeff_X_pow_mul', ite_eq_left (by omega)]
    congr 1; omega
  -- Prove spanning by induction on r = d + 1 - m (via strong induction on cutoff t ∈ [m, d + 1])
  have hspan_aux : ∀ t : ℕ, m ≤ t → t ≤ d + 1 →
      ∀ F : ℤ[X], F ∈ J → (∀ k ≥ t, F.coeff k = 0) →
        ∃ c : Fin (d + 1) → ℤ, (∀ i : Fin (d + 1), t ≤ i.val → c i = 0) ∧
          F = ∑ i : Fin (d + 1), Polynomial.C (c i) * B i := by
    intro t
    induction t with
    | zero => intro hm0; omega
    | succ t ih =>
      intro hmt htd F hFJ hFdeg
      by_cases htm : t < m
      · obtain ⟨c₀, hc₀⟩ := hB₀_span F hFJ (fun k hk => hFdeg k (by omega))
        refine ⟨fun i => if hi : i.val < m then c₀ ⟨i.val, hi⟩ else 0,
          fun i hi_t => by dsimp only; split_ifs; omega; rfl, ?_⟩
        rw [hc₀]
        symm
        have hsub : ∑ i : Fin (d + 1), Polynomial.C (if hi : i.val < m then c₀ ⟨i.val, hi⟩ else 0) * B i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < m),
              Polynomial.C (if hi : i.val < m then c₀ ⟨i.val, hi⟩ else 0) * B i := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          have hnot : ¬ (i.val < m) := by simpa using hi
          simp only [hnot, ↓reduceDIte, map_zero, zero_mul]
        rw [hsub]
        let f : Fin m → Fin (d + 1) := fun j => ⟨j.val, by omega⟩
        have hmap : Finset.univ.filter (fun i : Fin (d + 1) => i.val < m) =
            Finset.univ.map ⟨f, fun j₁ j₂ h => Fin.ext (by simpa [f] using congrArg Fin.val h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
        rw [hmap, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        change Polynomial.C (if hi : (f j).val < m then c₀ ⟨(f j).val, hi⟩ else 0) * B (f j) =
            Polynomial.C (c₀ j) * B₀ j
        simp [f, B]
      · have htm' : m ≤ t := by omega
        let idx : Fin (d + 1) := ⟨t, by omega⟩
        let u : ℤ := Q.coeff (m - 1)
        have hu2 : u * u = 1 := by rcases hQ_lead with h | h <;> simp [u, h]
        let a : ℤ := u * F.coeff t
        set F' : ℤ[X] := F - Polynomial.C a * B idx
        have hF'J : F' ∈ J := Ideal.sub_mem _ hFJ (Ideal.mul_mem_left _ _ (hB_mem idx))
        have hF'deg : ∀ k ≥ t, F'.coeff k = 0 := by
          intro k hk
          dsimp only [F']
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases hkt : k = t
          · subst hkt
            rw [hB_lead idx htm']
            dsimp only [a, u]
            calc F.coeff k - Q.coeff (m - 1) * F.coeff k * Q.coeff (m - 1)
                = F.coeff k * (1 - Q.coeff (m - 1) * Q.coeff (m - 1)) := by ring
              _ = F.coeff k * (1 - 1) := by rw [hu2]
              _ = 0 := by ring
          · rw [hFdeg k (by omega), hB_deg idx k (by dsimp only [idx]; omega) (by omega), mul_zero, sub_zero]
        obtain ⟨c', hc'0, hF'sum⟩ := ih htm' (by omega) F' hF'J hF'deg
        refine ⟨fun i => if i = idx then a else c' i, fun i hi => ?_, ?_⟩
        · have hne : i ≠ idx := fun h => by subst h; dsimp only [idx] at hi; omega
          simp only [hne, ↓reduceIte]
          exact hc'0 i (by omega)
        · have hF_eq : F = F' + Polynomial.C a * B idx := by dsimp only [F']; ring
          have hidx0 : c' idx = 0 := hc'0 idx le_rfl
          have hsum_er : ∑ i ∈ Finset.univ.erase idx,
              Polynomial.C (if i = idx then a else c' i) * B i =
              ∑ i ∈ Finset.univ.erase idx, Polynomial.C (c' i) * B i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne := Finset.ne_of_mem_erase hi
            simp only [hne, ↓reduceIte]
          calc F = (∑ i : Fin (d + 1), Polynomial.C (c' i) * B i) + Polynomial.C a * B idx := by rw [hF_eq, hF'sum]
            _ = (Polynomial.C (c' idx) * B idx + ∑ i ∈ Finset.univ.erase idx, Polynomial.C (c' i) * B i) +
                  Polynomial.C a * B idx := by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
            _ = Polynomial.C a * B idx + ∑ i ∈ Finset.univ.erase idx, Polynomial.C (c' i) * B i := by
                  rw [hidx0, map_zero, zero_mul, zero_add, add_comm]
            _ = Polynomial.C (if idx = idx then a else c' idx) * B idx +
                  ∑ i ∈ Finset.univ.erase idx, Polynomial.C (if i = idx then a else c' i) * B i := by
                  rw [← hsum_er]; simp
            _ = ∑ i : Fin (d + 1), Polynomial.C (if i = idx then a else c' i) * B i :=
                  Finset.add_sum_erase _ _ (Finset.mem_univ idx)
  -- Prove linear independence by downward induction from d down to m
  have hind : ∀ c : Fin (d + 1) → ℤ,
      (∑ i : Fin (d + 1), Polynomial.C (c i) * B i = 0) → ∀ i, c i = 0 := by
    intro c hsum
    have hhi_zero : ∀ t : ℕ, t ≤ d + 1 →
        ∀ i : Fin (d + 1), m ≤ i.val → d + 1 - t ≤ i.val → c i = 0 := by
      intro t
      induction t with
      | zero => intro _ i _ hi; omega
      | succ t ih =>
        intro ht i him hit
        by_cases hgt : d + 1 - t ≤ i.val
        · exact ih (by omega) i him hgt
        · have hieq : i.val = d - t := by omega
          have hcoeff := congrArg (fun p : ℤ[X] => p.coeff i.val) hsum
          rw [finset_sum_coeff, Polynomial.coeff_zero] at hcoeff
          rw [Finset.sum_eq_single i] at hcoeff
          · rw [Polynomial.coeff_C_mul, hB_lead i him] at hcoeff
            rcases hQ_lead with h1 | hm1
            · rw [h1, mul_one] at hcoeff; exact hcoeff
            · rw [hm1, mul_neg_one, neg_eq_zero] at hcoeff; exact hcoeff
          · intro j _ hji
            rw [Polynomial.coeff_C_mul]
            by_cases hji_lt : j.val < i.val
            · rw [hB_deg j i.val hji_lt him, mul_zero]
            · have hj_gt : i.val < j.val := by
                have : j.val ≠ i.val := fun h => hji (Fin.ext h)
                omega
              have hcj : c j = 0 := ih (by omega) j (by omega) (by omega)
              rw [hcj, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
    have hge_m : ∀ i : Fin (d + 1), m ≤ i.val → c i = 0 :=
      fun i him => hhi_zero (d + 1) le_rfl i him (by omega)
    -- Reduce to B₀ linear independence!
    let c₀ : Fin m → ℤ := fun j => c ⟨j.val, by omega⟩
    have hsum₀ : ∑ j : Fin m, Polynomial.C (c₀ j) * B₀ j = 0 := by
      rw [← hsum]
      have hsub : ∑ i : Fin (d + 1), Polynomial.C (c i) * B i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < m), Polynomial.C (c i) * B i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        have him : m ≤ i.val := by
          have : ¬ (i.val < m) := by simpa using hi
          omega
        rw [hge_m i him, map_zero, zero_mul]
      rw [hsub]
      let f : Fin m → Fin (d + 1) := fun j => ⟨j.val, by omega⟩
      have hmap : Finset.univ.filter (fun i : Fin (d + 1) => i.val < m) =
          Finset.univ.map ⟨f, fun j₁ j₂ h => Fin.ext (by simpa [f] using congrArg Fin.val h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      rw [hmap, Finset.sum_map]
      symm
      refine Finset.sum_congr rfl fun j _ => ?_
      change Polynomial.C (c (f j)) * B (f j) = Polynomial.C (c₀ j) * B₀ j
      simp [f, B, c₀]
    have hc₀ := hB₀_ind c₀ hsum₀
    intro i
    by_cases him : i.val < m
    · exact hc₀ ⟨i.val, him⟩
    · exact hge_m i (by omega)
  refine ⟨B, hB_mem, hB_deg_d, hB_ht, fun F hFJ hFdeg => ?_, hind⟩
  obtain ⟨c, _, hc⟩ := hspan_aux (d + 1) (by omega) le_rfl F hFJ (fun k hk => hFdeg k (by omega))
  exact ⟨c, hc⟩

/-- Geometric series identity `(X - 1) * ∑_{j < n} X^j = X^n - 1` in `ℤ[X]`. -/
private lemma X_sub_one_mul_geom_sum (n : ℕ) :
    (Polynomial.X - 1 : ℤ[X]) * (∑ j ∈ Finset.range n, (Polynomial.X : ℤ[X]) ^ j) =
      Polynomial.X ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **Headline Theorem 4 (`cycle-algebra` & `adversarial-falsifier` Corollary B′ — Bounded-Height `ℤ`-Bases):**
For `J := univKummerIdeal (2 : ℤ) (3 : ℤ) S K = (T^K - 2, T^S - 3) ⊂ ℤ[T]`:
1. **(Height ≤ 3 for `d ≥ S - 1`):** For ALL `1 ≤ K < S` (coprime OR non-coprime) and ALL `d ≥ S - 1`,
   `L_d = J ∩ ℤ[T]_{≤ d}` admits an explicit `ℤ`-basis `B : Fin (d + 1) → ℤ[X]` with EVERY
   coefficient satisfying `|coeff| ≤ 3`.
2. **(Height ≤ 4 for `d ≥ K - 1` when `K < S < 2 K`):** For ALL `1 ≤ K < S < 2 * K` (coprime OR
   non-coprime, including `2 S = 3 K`) and ALL `d ≥ K - 1`, `L_d` admits an explicit `ℤ`-basis
   `B : Fin (d + 1) → ℤ[X]` with EVERY coefficient satisfying `|coeff| ≤ 4`. -/
theorem theorem_B_prime_bounded_height_bases_Z :
    (∀ S K d : ℕ, 1 ≤ K → K < S → S - 1 ≤ d →
      ∃ B : Fin (d + 1) → ℤ[X],
        (∀ i, B i ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K) ∧
        (∀ i, ∀ k > d, (B i).coeff k = 0) ∧
        (∀ i k, ((B i).coeff k).natAbs ≤ 3) ∧
        (∀ F : ℤ[X], F ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K → (∀ k > d, F.coeff k = 0) →
          ∃ c : Fin (d + 1) → ℤ, F = ∑ i : Fin (d + 1), Polynomial.C (c i) * B i) ∧
        (∀ c : Fin (d + 1) → ℤ,
          (∑ i : Fin (d + 1), Polynomial.C (c i) * B i = 0) → ∀ i, c i = 0)) ∧
    (∀ S K d : ℕ, 1 ≤ K → K < S → S < 2 * K → K - 1 ≤ d →
      ∃ B : Fin (d + 1) → ℤ[X],
        (∀ i, B i ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K) ∧
        (∀ i, ∀ k > d, (B i).coeff k = 0) ∧
        (∀ i k, ((B i).coeff k).natAbs ≤ 4) ∧
        (∀ F : ℤ[X], F ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K → (∀ k > d, F.coeff k = 0) →
          ∃ c : Fin (d + 1) → ℤ, F = ∑ i : Fin (d + 1), Polynomial.C (c i) * B i) ∧
        (∀ c : Fin (d + 1) → ℤ,
          (∑ i : Fin (d + 1), Polynomial.C (c i) * B i = 0) → ∀ i, c i = 0)) := by
  have hcop23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  constructor
  · -- Part 1: Height ≤ 3 for d ≥ S - 1
    intro S K d hK hKS hd
    have hchain1 : EuclidChainPair (2 : ℤ) (3 : ℤ) S K 2 3 (S - K) 1 2 K := by
      have h := EuclidChainPair.step_gt (EuclidChainPair.init (π := (2 : ℤ)) (α := (3 : ℤ)) (S := S) (K := K)) hKS
      simpa only [one_mul, mul_one] using h
    obtain ⟨hmn1, _, hgcd1, hP1J, hP'1J, _, _, ⟨ε1, hε1, hdet_id1⟩, hspan1⟩ :=
      euclidChainPair_invariants hcop23 (by omega) hK hchain1
    -- Base basis B₀ on Fin S via sylShift 2 3 1 2 (S - K) K
    have hSK_eq : (S - K) + K = S := Nat.sub_add_cancel hKS.le
    let eS : Fin S ≃ Fin ((S - K) + K) := finCongr hSK_eq.symm
    let B₀ : Fin S → ℤ[X] := fun i => sylShift (2 : ℤ) 3 1 2 (S - K) K (eS i)
    have hdet_ne : (sylMat (2 : ℤ) 3 1 2 (S - K) K).det ≠ 0 := by
      obtain ⟨ε2, hε2, hdet_syl⟩ := theorem_universal_sylvester_determinant_identity (2 : ℤ) 3 1 2 hmn1 hK
      rw [hgcd1] at hdet_syl
      rw [hdet_syl, hdet_id1]
      have hDne : ((2 : ℤ) ^ (S / Nat.gcd S K) - (3 : ℤ) ^ (K / Nat.gcd S K)) ≠ 0 :=
        two_pow_sub_three_pow_ne_zero (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left S K))
          (Nat.gcd_pos_of_pos_left K (by omega)))
      have hε1ne : (ε1 : ℤ) ≠ 0 := by rcases hε1 with rfl | rfl <;> norm_num
      have hε2ne : (ε2 : ℤ) ≠ 0 := by rcases hε2 with rfl | rfl <;> norm_num
      exact mul_ne_zero hε2ne (pow_ne_zero _ (mul_ne_zero hε1ne hDne))
    have hB₀_mem : ∀ i, B₀ i ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K := by
      intro i; dsimp only [B₀, sylShift]; split_ifs
      · exact Ideal.mul_mem_left _ _ hP1J
      · exact Ideal.mul_mem_left _ _ hP'1J
    have hB₀_deg : ∀ i, ∀ k ≥ S, (B₀ i).coeff k = 0 :=
      fun i k hk => coeff_sylShift_ge 2 3 1 2 (S - K) K (eS i) (by omega)
    have hB₀_ht : ∀ i k, ((B₀ i).coeff k).natAbs ≤ 3 := by
      intro i k
      by_cases hk : k < (S - K) + K
      · have h1 := coeff_sylShift (2 : ℤ) 3 1 2 (S - K) K (eS i) ⟨k, hk⟩
        dsimp only [B₀]; rw [h1]; dsimp only [sylMat]
        split_ifs <;> decide
      · rw [coeff_sylShift_ge 2 3 1 2 (S - K) K (eS i) (by omega)]; simp
    have hB₀_span : ∀ F : ℤ[X], F ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K → (∀ k ≥ S, F.coeff k = 0) →
        ∃ c : Fin S → ℤ, F = ∑ i : Fin S, Polynomial.C (c i) * B₀ i := by
      intro F hFJ hFdeg
      obtain ⟨c, hc⟩ := hspan1 F hFJ (fun k hk => hFdeg k (by omega))
      refine ⟨fun i => c (eS i), ?_⟩
      rw [hc, ← Equiv.sum_comp eS]
    have hB₀_ind : ∀ c : Fin S → ℤ, (∑ i : Fin S, Polynomial.C (c i) * B₀ i = 0) → ∀ i, c i = 0 := by
      intro c hsum i
      have hsum' : ∑ r : Fin ((S - K) + K), Polynomial.C (c (eS.symm r)) * sylShift 2 3 1 2 (S - K) K r = 0 := by
        rw [← Equiv.sum_comp eS]
        simpa [B₀] using hsum
      have hzero := sylShift_linearIndependent_of_det_nzd (2 : ℤ) 3 1 2 (S - K) K
        (fun x hx => (mul_eq_zero.mp hx).resolve_left hdet_ne) (fun r => c (eS.symm r)) hsum' (eS i)
      simpa using hzero
    -- Height-1 monic polynomial Q_S = (X^S - 2 X^K + 1) / (X - 1) ∈ J!
    let G_K : ℤ[X] := ∑ j ∈ Finset.range K, (Polynomial.X : ℤ[X]) ^ j
    let G_S : ℤ[X] := ∑ j ∈ Finset.range S, (Polynomial.X : ℤ[X]) ^ j
    let Q_S : ℤ[X] := G_S - 2 * G_K
    have hQS_mul : (Polynomial.X - 1 : ℤ[X]) * Q_S =
        (Polynomial.X ^ S - Polynomial.C 3) - 2 * (Polynomial.X ^ K - Polynomial.C 2) := by
      dsimp only [Q_S, G_S, G_K]
      rw [mul_sub, mul_left_comm, X_sub_one_mul_geom_sum S, X_sub_one_mul_geom_sum K]
      simp only [map_ofNat]
      ring
    have hQS_mem : Q_S ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K := by
      have hXK : (Polynomial.X : ℤ[X]) ^ K - Polynomial.C 2 ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hXS : (Polynomial.X : ℤ[X]) ^ S - Polynomial.C 3 ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hprod_mem : (Polynomial.X - 1 : ℤ[X]) * Q_S ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K := by
        rw [hQS_mul]
        exact Ideal.sub_mem _ hXS (Ideal.mul_mem_left _ _ hXK)
      have hinv : G_K * ((Polynomial.X - 1 : ℤ[X]) * Q_S) -
          (Polynomial.X ^ K - Polynomial.C 2) * Q_S = Q_S := by
        have hGK : G_K * (Polynomial.X - 1 : ℤ[X]) = Polynomial.X ^ K - 1 := by
          rw [mul_comm]; exact X_sub_one_mul_geom_sum K
        calc G_K * ((Polynomial.X - 1 : ℤ[X]) * Q_S) - (Polynomial.X ^ K - Polynomial.C 2) * Q_S
            = (G_K * (Polynomial.X - 1 : ℤ[X]) - (Polynomial.X ^ K - 2)) * Q_S := by simp only [map_ofNat]; ring
          _ = ((Polynomial.X ^ K - 1) - (Polynomial.X ^ K - 2)) * Q_S := by rw [hGK]
          _ = Q_S := by ring
      rw [← hinv]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hprod_mem) (Ideal.mul_mem_right _ _ hXK)
    have hQS_coeff : ∀ k : ℕ, Q_S.coeff k =
        (if k < S then 1 else 0) - 2 * (if k < K then 1 else 0) := by
      intro k
      dsimp only [Q_S, G_S, G_K]
      rw [Polynomial.coeff_sub, show (2 : ℤ[X]) = Polynomial.C 2 by simp, Polynomial.coeff_C_mul,
          finset_sum_coeff, finset_sum_coeff]
      simp only [Polynomial.coeff_X_pow]
      have hsum_ind : ∀ n : ℕ, ∑ j ∈ Finset.range n, (if k = j then (1 : ℤ) else 0) =
          if k < n then 1 else 0 := by
        intro n
        by_cases hkn : k < n
        · rw [ite_eq_left hkn, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [ite_eq_right hjk.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hkn) h
        · rw [ite_eq_right hkn]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          rw [ite_eq_right (by omega)]
      rw [hsum_ind S, hsum_ind K]
    exact extend_basis_by_unit_leading (by omega : 1 ≤ S) hB₀_mem hB₀_deg hB₀_ht hB₀_span hB₀_ind
      hQS_mem
      (fun k hk => by rw [hQS_coeff k, ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num)
      (Or.inl (by rw [hQS_coeff (S - 1), ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num))
      (fun k => by rw [hQS_coeff k]; split_ifs <;> decide)
      hd
  · -- Part 2: Height ≤ 4 for d ≥ K - 1 when K < S < 2 * K
    intro S K d hK hKS hS2K hd
    have hchain1 : EuclidChainPair (2 : ℤ) (3 : ℤ) S K 2 3 (S - K) 1 2 K := by
      have h := EuclidChainPair.step_gt (EuclidChainPair.init (π := (2 : ℤ)) (α := (3 : ℤ)) (S := S) (K := K)) hKS
      simpa only [one_mul, mul_one] using h
    have hchain2 : EuclidChainPair (2 : ℤ) (3 : ℤ) S K 3 4 (2 * K - S) 2 3 (S - K) := by
      have h := EuclidChainPair.step_gt (EuclidChainPair.step_swap hchain1) (by omega : S - K < K)
      have hdeg : K - (S - K) = 2 * K - S := by omega
      rw [hdeg] at h
      simpa only [one_mul, show (2 : ℤ) * 2 = 4 by norm_num] using h
    obtain ⟨hm2, hn2, hgcd2, hP2J, hP'2J, _, _, ⟨ε1, hε1, hdet_id2⟩, hspan2⟩ :=
      euclidChainPair_invariants hcop23 (by omega) hK hchain2
    have hK_eq : (2 * K - S) + (S - K) = K := by omega
    let eK : Fin K ≃ Fin ((2 * K - S) + (S - K)) := finCongr hK_eq.symm
    let B₀ : Fin K → ℤ[X] := fun i => sylShift (3 : ℤ) 4 2 3 (2 * K - S) (S - K) (eK i)
    have hdet_ne : (sylMat (3 : ℤ) 4 2 3 (2 * K - S) (S - K)).det ≠ 0 := by
      obtain ⟨ε2, hε2, hdet_syl⟩ := theorem_universal_sylvester_determinant_identity (3 : ℤ) 4 2 3 hm2 hn2
      rw [hgcd2] at hdet_syl
      rw [hdet_syl, hdet_id2]
      have hDne : ((2 : ℤ) ^ (S / Nat.gcd S K) - (3 : ℤ) ^ (K / Nat.gcd S K)) ≠ 0 :=
        two_pow_sub_three_pow_ne_zero (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left S K))
          (Nat.gcd_pos_of_pos_left K (by omega)))
      have hε1ne : (ε1 : ℤ) ≠ 0 := by rcases hε1 with rfl | rfl <;> norm_num
      have hε2ne : (ε2 : ℤ) ≠ 0 := by rcases hε2 with rfl | rfl <;> norm_num
      exact mul_ne_zero hε2ne (pow_ne_zero _ (mul_ne_zero hε1ne hDne))
    have hB₀_mem : ∀ i, B₀ i ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K := by
      intro i; dsimp only [B₀, sylShift]; split_ifs
      · exact Ideal.mul_mem_left _ _ hP2J
      · exact Ideal.mul_mem_left _ _ hP'2J
    have hB₀_deg : ∀ i, ∀ k ≥ K, (B₀ i).coeff k = 0 :=
      fun i k hk => coeff_sylShift_ge 3 4 2 3 (2 * K - S) (S - K) (eK i) (by omega)
    have hB₀_ht : ∀ i k, ((B₀ i).coeff k).natAbs ≤ 4 := by
      intro i k
      by_cases hk : k < (2 * K - S) + (S - K)
      · have h1 := coeff_sylShift (3 : ℤ) 4 2 3 (2 * K - S) (S - K) (eK i) ⟨k, hk⟩
        dsimp only [B₀]; rw [h1]; dsimp only [sylMat]
        split_ifs <;> decide
      · rw [coeff_sylShift_ge 3 4 2 3 (2 * K - S) (S - K) (eK i) (by omega)]; simp
    have hB₀_span : ∀ F : ℤ[X], F ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K → (∀ k ≥ K, F.coeff k = 0) →
        ∃ c : Fin K → ℤ, F = ∑ i : Fin K, Polynomial.C (c i) * B₀ i := by
      intro F hFJ hFdeg
      obtain ⟨c, hc⟩ := hspan2 F hFJ (fun k hk => hFdeg k (by omega))
      refine ⟨fun i => c (eK i), ?_⟩
      rw [hc, ← Equiv.sum_comp eK]
    have hB₀_ind : ∀ c : Fin K → ℤ, (∑ i : Fin K, Polynomial.C (c i) * B₀ i = 0) → ∀ i, c i = 0 := by
      intro c hsum i
      have hsum' : ∑ r : Fin ((2 * K - S) + (S - K)),
          Polynomial.C (c (eK.symm r)) * sylShift 3 4 2 3 (2 * K - S) (S - K) r = 0 := by
        rw [← Equiv.sum_comp eK]
        simpa [B₀] using hsum
      have hzero := sylShift_linearIndependent_of_det_nzd (3 : ℤ) 4 2 3 (2 * K - S) (S - K)
        (fun x hx => (mul_eq_zero.mp hx).resolve_left hdet_ne) (fun r => c (eK.symm r)) hsum' (eK i)
      simpa using hzero
    -- Height-1 unit-leading polynomial Q_K = (2 X^{S-K} - X^K - 1) / (X - 1) ∈ J!
    let G_K : ℤ[X] := ∑ j ∈ Finset.range K, (Polynomial.X : ℤ[X]) ^ j
    let G_SK : ℤ[X] := ∑ j ∈ Finset.range (S - K), (Polynomial.X : ℤ[X]) ^ j
    let Q_K : ℤ[X] := 2 * G_SK - G_K
    have hQK_mul : (Polynomial.X - 1 : ℤ[X]) * Q_K =
        binomPoly (2 : ℤ) 3 (S - K) - (Polynomial.X ^ K - Polynomial.C 2) := by
      dsimp only [Q_K, G_SK, G_K, binomPoly]
      rw [mul_sub, mul_left_comm, X_sub_one_mul_geom_sum (S - K), X_sub_one_mul_geom_sum K]
      simp only [map_ofNat]
      ring
    have hQK_mem : Q_K ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K := by
      have hXK : (Polynomial.X : ℤ[X]) ^ K - Polynomial.C 2 ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hprod_mem : (Polynomial.X - 1 : ℤ[X]) * Q_K ∈ univKummerIdeal (2 : ℤ) (3 : ℤ) S K := by
        rw [hQK_mul]
        exact Ideal.sub_mem _ hP'2J hXK
      have hinv : G_K * ((Polynomial.X - 1 : ℤ[X]) * Q_K) -
          (Polynomial.X ^ K - Polynomial.C 2) * Q_K = Q_K := by
        have hGK : G_K * (Polynomial.X - 1 : ℤ[X]) = Polynomial.X ^ K - 1 := by
          rw [mul_comm]; exact X_sub_one_mul_geom_sum K
        calc G_K * ((Polynomial.X - 1 : ℤ[X]) * Q_K) - (Polynomial.X ^ K - Polynomial.C 2) * Q_K
            = (G_K * (Polynomial.X - 1 : ℤ[X]) - (Polynomial.X ^ K - 2)) * Q_K := by simp only [map_ofNat]; ring
          _ = ((Polynomial.X ^ K - 1) - (Polynomial.X ^ K - 2)) * Q_K := by rw [hGK]
          _ = Q_K := by ring
      rw [← hinv]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hprod_mem) (Ideal.mul_mem_right _ _ hXK)
    have hQK_coeff : ∀ k : ℕ, Q_K.coeff k =
        2 * (if k < S - K then 1 else 0) - (if k < K then 1 else 0) := by
      intro k
      dsimp only [Q_K, G_SK, G_K]
      rw [Polynomial.coeff_sub, show (2 : ℤ[X]) = Polynomial.C 2 by simp, Polynomial.coeff_C_mul,
          finset_sum_coeff, finset_sum_coeff]
      simp only [Polynomial.coeff_X_pow]
      have hsum_ind : ∀ n : ℕ, ∑ j ∈ Finset.range n, (if k = j then (1 : ℤ) else 0) =
          if k < n then 1 else 0 := by
        intro n
        by_cases hkn : k < n
        · rw [ite_eq_left hkn, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [ite_eq_right hjk.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hkn) h
        · rw [ite_eq_right hkn]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          rw [ite_eq_right (by omega)]
      rw [hsum_ind (S - K), hsum_ind K]
    exact extend_basis_by_unit_leading hK hB₀_mem hB₀_deg hB₀_ht hB₀_span hB₀_ind
      hQK_mem
      (fun k hk => by rw [hQK_coeff k, ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num)
      (Or.inr (by rw [hQK_coeff (K - 1), ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num))
      (fun k => by rw [hQK_coeff k]; split_ifs <;> decide)
      hd

end Collatz.Wave297.UniversalSylvesterBasis

/-! ============================================================================================
## AXIOM AUDIT (ALL 4 HEADLINE THEOREMS STRICTLY `[propext, Classical.choice, Quot.sound]`)
============================================================================================ -/

#print axioms Collatz.Wave297.UniversalSylvesterBasis.theorem_universal_sylvester_determinant_identity
#print axioms Collatz.Wave297.UniversalSylvesterBasis.theorem_B_universal_ring_euclid_sylvester_basis
#print axioms Collatz.Wave297.UniversalSylvesterBasis.theorem_B_noncoprime_index_and_determinant
#print axioms Collatz.Wave297.UniversalSylvesterBasis.theorem_B_prime_bounded_height_bases_Z

