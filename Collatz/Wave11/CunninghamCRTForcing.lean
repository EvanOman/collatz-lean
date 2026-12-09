import Mathlib
import Collatz.Statement
import Collatz.Wave1.AdversarialBarriers

/-!
# Wave 11E: Non-Periodic CRT Forcing on Cunningham / Aurifeuillean-Factored `2^(g*s) - 3^(g*k)`

This module formalizes:
1. Exact non-periodic `g`-block concatenation and twisted block polynomial decomposition of
   `ghostSum`, together with sharp block numerator bounds `[3^k - 2^k, 2^(s-k)*(3^k - 2^k)]`.
2. Homogeneous cyclotomic factorization `A^g - B^g = ∏_{d ∣ g} Φ_d^hom(A, B)` and all three
   homogeneous Aurifeuillean factorizations of `2^(g*s) - 3^(g*k)` (`Φ_4`, `Φ_6`, `Φ_12`).
3. Exact block-CRT separation between the `d = 1` sum condition `(A - B) ∣ ∑ C_r` and the `d > 1`
   cyclotomic DFT conditions (`Φ_2`, `Φ_3`, `Φ_4`, `Φ_6`, and general `Q_g`), plus the symbolic
   half-repeat family cancelling `Φ_1` and `Q_m` without period collapse.
4. Strict primitivity criterion: when `Nat.Coprime k s`, block-numerator aperiodicity prevents
   period collapse and forces `Function.minimalPeriod = g * s`.
5. Exact state-lattice bijection and the sharp all-`g` range-vs-cyclotomic obstruction theorem
   (`max C_r - min C_r ≥ A + B` for any non-periodic `Q_g ∣ P_g`), symbolic polynomial-degree
   collapse, individual `Φ_3`/`Φ_4` narrow-band walls, and Bařina scaling invariance.
6. Concrete verified non-periodic `3n + 1` base-factor cancellation witnesses, control-map
   composite cycle calibrations, and Bařina-clearing (`x_min ≥ 2^71`) modular prime witnesses.
-/

namespace Collatz.Wave11E

open Collatz.Wave1.AdversarialBarriers
open scoped BigOperators

/-! ## Section 1: Non-Periodic `g`-Block Concatenation and Sharp Numerator Bounds -/

/-- The twisted block polynomial `P_g(A, B; c) = ∑_{r=0}^{g-1} B^(g-1-r) * A^r * c_r`. -/
def twistedPolyZ (A B : ℤ) (g : ℕ) (c : Fin g → ℤ) : ℤ :=
  ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val * c r

/-- The geometric quotient `Q_g(A, B) = ∑_{r=0}^{g-1} B^(g-1-r) * A^r`. -/
def geomQuot (A B : ℤ) (g : ℕ) : ℤ :=
  ∑ r ∈ Finset.range g, B ^ (g - 1 - r) * A ^ r

private lemma twistedPolyZ_eq_sum_range (A B : ℤ) (g : ℕ) (c : Fin g → ℤ) :
    twistedPolyZ A B g c =
      ∑ r ∈ Finset.range g, if hr : r < g then B ^ (g - 1 - r) * A ^ r * c ⟨r, hr⟩ else 0 := by
  unfold twistedPolyZ
  rw [← Fin.sum_univ_eq_sum_range (fun r => if hr : r < g then B ^ (g - 1 - r) * A ^ r * c ⟨r, hr⟩ else 0) g]
  apply Finset.sum_congr rfl
  intro r _
  simp

/-- Exact concatenation law for the Collatz cycle numerator `ghostSum`. -/
theorem ghostSum_append (u v : List Bool) :
    ghostSum (u ++ v) = ghostMul v * ghostSum u + 2 ^ u.length * ghostSum v := by
  induction u with
  | nil => simp [ghostSum]
  | cons b u ih =>
    cases b with
    | false =>
      simp only [List.cons_append, ghostSum, List.length_cons, pow_succ, ih]
      ring
    | true =>
      have hmul : ghostMul (u ++ v) = ghostMul u * ghostMul v := by
        rw [ghostMul_eq, ghostMul_eq, ghostMul_eq, List.count_append, pow_add]
      simp only [List.cons_append, ghostSum, List.length_cons, pow_succ, ih, hmul]
      ring

/-- Concatenating `g` blocks of length `s` has length `g * s`. -/
theorem balanced_blocks_length (s : ℕ) (bs : List (List Bool))
    (hlen : ∀ b ∈ bs, b.length = s) :
    bs.flatten.length = bs.length * s := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [hlen b (by simp), ih (fun x hx => hlen x (by simp [hx]))]
    ring

/-- Concatenating `g` blocks of odd count `k` has odd count `g * k`. -/
theorem balanced_blocks_count (k : ℕ) (bs : List (List Bool))
    (hcnt : ∀ b ∈ bs, b.count true = k) :
    bs.flatten.count true = bs.length * k := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons, List.count_append, List.length_cons]
    rw [hcnt b (by simp), ih (fun x hx => hcnt x (by simp [hx]))]
    ring

/-- Exact non-periodic `g`-block decomposition of `ghostSum` into `twistedPolyZ`. -/
theorem ghostSum_balanced_blocks (k s : ℕ) (bs : List (List Bool))
    (hlen : ∀ b ∈ bs, b.length = s) (hcnt : ∀ b ∈ bs, b.count true = k) :
    (ghostSum bs.flatten : ℤ) =
      twistedPolyZ ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) bs.length (fun r => (ghostSum (bs.get r) : ℤ)) := by
  induction bs with
  | nil =>
    simp [twistedPolyZ, ghostSum]
  | cons b bs ih =>
    have hb_len : b.length = s := hlen b (by simp)
    have hrest_len : ∀ x ∈ bs, x.length = s := fun x hx => hlen x (by simp [hx])
    have hrest_cnt : ∀ x ∈ bs, x.count true = k := fun x hx => hcnt x (by simp [hx])
    have hflat_cnt : bs.flatten.count true = bs.length * k := balanced_blocks_count k bs hrest_cnt
    rw [List.flatten_cons, ghostSum_append, ghostMul_eq, hflat_cnt, hb_len]
    push_cast
    rw [ih hrest_len hrest_cnt]
    unfold twistedPolyZ
    have hsucc :
        (∑ r : Fin (b :: bs).length,
            ((3 : ℤ) ^ k) ^ ((b :: bs).length - 1 - r.val) * ((2 : ℤ) ^ s) ^ r.val *
              (ghostSum ((b :: bs).get r) : ℤ)) =
          ((3 : ℤ) ^ k) ^ bs.length * (ghostSum b : ℤ) +
            ∑ r : Fin bs.length,
              ((3 : ℤ) ^ k) ^ (bs.length - 1 - r.val) * ((2 : ℤ) ^ s) ^ (r.val + 1) *
                (ghostSum (bs.get r) : ℤ) := by
      change (∑ r : Fin (bs.length + 1),
          ((3 : ℤ) ^ k) ^ (bs.length + 1 - 1 - r.val) * ((2 : ℤ) ^ s) ^ r.val *
            (ghostSum ((b :: bs).get r) : ℤ)) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one,
        List.get_eq_getElem, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [show bs.length - (r.val + 1) = bs.length - 1 - r.val by omega]
    rw [hsucc]
    have h1 : ((3 : ℤ) ^ (bs.length * k)) = ((3 : ℤ) ^ k) ^ bs.length := by
      rw [mul_comm, pow_mul]
    rw [h1, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_succ']
    ring

/-- Sharp lower bound on `ghostSum w`: `3^k - 2^k ≤ ghostSum w`. -/
theorem ghostSum_lower_bound (w : List Bool) :
    3 ^ w.count true - 2 ^ w.count true ≤ ghostSum w := by
  induction w with
  | nil => simp [ghostSum]
  | cons b t ih =>
    cases b with
    | false =>
      have hc : (false :: t).count true = t.count true := by simp
      rw [hc, ghostSum]
      omega
    | true =>
      have hc : (true :: t).count true = t.count true + 1 := by simp
      rw [hc, ghostSum, ghostMul_eq]
      have hle : 2 ^ t.count true ≤ 3 ^ t.count true := Nat.pow_le_pow_left (by decide) _
      have h3 : 3 ^ (t.count true + 1) = 3 * 3 ^ t.count true := by rw [pow_succ, mul_comm]
      have h2 : 2 ^ (t.count true + 1) = 2 * 2 ^ t.count true := by rw [pow_succ, mul_comm]
      omega

/-- Sharp upper bound on `ghostSum w`: `ghostSum w ≤ 2^(s - k) * (3^k - 2^k)`. -/
theorem ghostSum_upper_bound (w : List Bool) :
    ghostSum w ≤ 2 ^ (w.length - w.count true) * (3 ^ w.count true - 2 ^ w.count true) := by
  induction w with
  | nil => simp [ghostSum]
  | cons b t ih =>
    have hcnt_le : t.count true ≤ t.length := List.count_le_length
    cases b with
    | false =>
      have hc : (false :: t).count true = t.count true := by simp
      rw [List.length_cons, hc, ghostSum]
      have hsub : t.length + 1 - t.count true = (t.length - t.count true) + 1 := by omega
      rw [hsub, pow_succ']
      linarith
    | true =>
      have hc : (true :: t).count true = t.count true + 1 := by simp
      rw [List.length_cons, hc, ghostSum, ghostMul_eq]
      have hsub : t.length + 1 - (t.count true + 1) = t.length - t.count true := by omega
      rw [hsub]
      have hle : 2 ^ t.count true ≤ 3 ^ t.count true := Nat.pow_le_pow_left (by decide) _
      have hpow : 1 ≤ 2 ^ (t.length - t.count true) := Nat.one_le_two_pow
      have h3 : 3 ^ (t.count true + 1) = 3 * 3 ^ t.count true := by rw [pow_succ, mul_comm]
      have h2 : 2 ^ (t.count true + 1) = 2 * 2 ^ t.count true := by rw [pow_succ, mul_comm]
      have hstep : 3 ^ t.count true ≤ 2 ^ (t.length - t.count true) * 3 ^ t.count true :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hmul_sub :
          2 ^ (t.length - t.count true) * (3 * 3 ^ t.count true - 2 * 2 ^ t.count true) =
            2 ^ (t.length - t.count true) * 3 ^ t.count true +
              2 * (2 ^ (t.length - t.count true) * (3 ^ t.count true - 2 ^ t.count true)) := by
        zify [hle, show 2 * 2 ^ t.count true ≤ 3 * 3 ^ t.count true by omega]
        ring
      rw [h3, h2, hmul_sub]
      omega

/-- Sharp width bound between any two balanced blocks of `(k, s)`. -/
theorem balanced_block_diff_bound {k s : ℕ} {b₁ b₂ : List Bool}
    (hl₁ : b₁.length = s) (hc₁ : b₁.count true = k)
    (_hl₂ : b₂.length = s) (hc₂ : b₂.count true = k) :
    (ghostSum b₁ : ℤ) - (ghostSum b₂ : ℤ) ≤
      ((2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k) : ℕ) := by
  have hlo := ghostSum_lower_bound b₂
  have hhi := ghostSum_upper_bound b₁
  rw [hl₁, hc₁] at hhi
  rw [hc₂] at hlo
  have h1 : 1 ≤ 2 ^ (s - k) := Nat.one_le_two_pow
  have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) _
  have hle_mul : 3 ^ k - 2 ^ k ≤ 2 ^ (s - k) * (3 ^ k - 2 ^ k) := Nat.le_mul_of_pos_left _ (by omega)
  have heq : (2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k) =
      2 ^ (s - k) * (3 ^ k - 2 ^ k) - (3 ^ k - 2 ^ k) := by
    zify [h1, hle, hle_mul]
    ring
  omega

/-! ## Section 2: Homogeneous Cyclotomic & Aurifeuillean Factorizations of `A^g - B^g` -/

/-- Homogeneous `d`-th cyclotomic polynomial evaluated at `(A, B) ∈ ℤ²`. -/
noncomputable def homCyclotomic (d : ℕ) (A B : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (Nat.totient d + 1),
    (Polynomial.cyclotomic d ℤ).coeff j * A ^ j * B ^ (Nat.totient d - j)

private lemma homCyclotomic_cast_rat (d : ℕ) (A B : ℤ) (hB : B ≠ 0) :
    (homCyclotomic d A B : ℚ) =
      (B : ℚ) ^ Nat.totient d *
        Polynomial.eval ((A : ℚ) / (B : ℚ)) (Polynomial.cyclotomic d ℚ) := by
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  unfold homCyclotomic
  rw [Polynomial.eval_eq_sum_range' (n := Nat.totient d + 1)
    (by rw [Polynomial.natDegree_cyclotomic]; omega)]
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ Nat.totient d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcoeff : (Polynomial.cyclotomic d ℚ).coeff j = ((Polynomial.cyclotomic d ℤ).coeff j : ℚ) := by
    rw [← Polynomial.map_cyclotomic_int d ℚ, Polynomial.coeff_map, eq_intCast]
  rw [hcoeff, div_pow]
  have hpow : (B : ℚ) ^ Nat.totient d / (B : ℚ) ^ j = (B : ℚ) ^ (Nat.totient d - j) := by
    rw [div_eq_iff (pow_ne_zero j hBq), ← pow_add, Nat.sub_add_cancel hjle]
  calc
    ((Polynomial.cyclotomic d ℤ).coeff j : ℚ) * (A : ℚ) ^ j * (B : ℚ) ^ (Nat.totient d - j)
      = ((Polynomial.cyclotomic d ℤ).coeff j : ℚ) *
          ((A : ℚ) ^ j * ((B : ℚ) ^ Nat.totient d / (B : ℚ) ^ j)) := by
          rw [hpow]; ring
    _ = (B : ℚ) ^ Nat.totient d *
          (((Polynomial.cyclotomic d ℤ).coeff j : ℚ) * ((A : ℚ) ^ j / (B : ℚ) ^ j)) := by
          ring

/-- Exact homogeneous cyclotomic factorization `∏_{d ∣ g} Φ_d^hom(A, B) = A^g - B^g`. -/
theorem homCyclotomic_prod (g : ℕ) (hg : 0 < g) (A B : ℤ) :
    ∏ d ∈ Nat.divisors g, homCyclotomic d A B = A ^ g - B ^ g := by
  by_cases hB : B = 0
  · subst hB
    have hterm : ∀ d ∈ Nat.divisors g, homCyclotomic d A 0 = A ^ Nat.totient d := by
      intro d _
      unfold homCyclotomic
      rw [Finset.sum_eq_single (Nat.totient d)]
      · have hmon : (Polynomial.cyclotomic d ℤ).coeff (Nat.totient d) = 1 := by
          rw [← Polynomial.natDegree_cyclotomic d ℤ]
          exact (Polynomial.cyclotomic.monic d ℤ).leadingCoeff
        simp [hmon]
      · intro j hj hne
        have hjlt : j < Nat.totient d :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
        have hpos : 0 < Nat.totient d - j := by omega
        simp [zero_pow (Nat.ne_of_gt hpos)]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum, Nat.sum_totient g,
      zero_pow (by omega), sub_zero]
  · apply Int.cast_injective (α := ℚ)
    push_cast
    have hprod : ∏ d ∈ Nat.divisors g, (homCyclotomic d A B : ℚ) =
        ∏ d ∈ Nat.divisors g, ((B : ℚ) ^ Nat.totient d *
          Polynomial.eval ((A : ℚ) / (B : ℚ)) (Polynomial.cyclotomic d ℚ)) := by
      apply Finset.prod_congr rfl
      intro d _
      exact homCyclotomic_cast_rat d A B hB
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient g]
    have hcyc : ∏ d ∈ Nat.divisors g,
          Polynomial.eval ((A : ℚ) / (B : ℚ)) (Polynomial.cyclotomic d ℚ) =
        Polynomial.eval ((A : ℚ) / (B : ℚ)) (Polynomial.X ^ g - 1) := by
      rw [← Polynomial.eval_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hg ℚ]
    rw [hcyc]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
    rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero g hBq)]

/-- Exact telescoping identity `(A - B) * geomQuot A B g = A^g - B^g`. -/
theorem geomQuot_mul_sub (A B : ℤ) (g : ℕ) :
    (A - B) * geomQuot A B g = A ^ g - B ^ g := by
  induction g with
  | zero => simp [geomQuot]
  | succ g ih =>
    unfold geomQuot at ih ⊢
    rw [Finset.sum_range_succ]
    have hshift :
        ∑ r ∈ Finset.range g, B ^ (g + 1 - 1 - r) * A ^ r =
          B * ∑ r ∈ Finset.range g, B ^ (g - 1 - r) * A ^ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrg : r < g := Finset.mem_range.mp hr
      have hexp : g + 1 - 1 - r = (g - 1 - r) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hshift, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
    have hmul : (A - B) * (B * ∑ r ∈ Finset.range g, B ^ (g - 1 - r) * A ^ r) =
        B * ((A - B) * ∑ r ∈ Finset.range g, B ^ (g - 1 - r) * A ^ r) := by ring
    rw [hmul, ih, pow_succ, pow_succ]
    ring

/-- Explicit homogeneous cyclotomic evaluations for `d = 1, 2, 3, 4, 6`. -/
theorem homCyclotomic_one (A B : ℤ) : homCyclotomic 1 A B = A - B := by
  unfold homCyclotomic
  rw [show Nat.totient 1 = 1 by decide, Polynomial.cyclotomic_one]
  simp [Finset.sum_range_succ, Polynomial.coeff_one]
  ring

theorem homCyclotomic_two (A B : ℤ) : homCyclotomic 2 A B = A + B := by
  unfold homCyclotomic
  rw [show Nat.totient 2 = 1 by decide, Polynomial.cyclotomic_two]
  simp [Finset.sum_range_succ, Polynomial.coeff_one]
  ring

theorem homCyclotomic_three (A B : ℤ) : homCyclotomic 3 A B = A ^ 2 + A * B + B ^ 2 := by
  unfold homCyclotomic
  rw [show Nat.totient 3 = 2 by decide, Polynomial.cyclotomic_three]
  simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
  ring

theorem homCyclotomic_four (A B : ℤ) : homCyclotomic 4 A B = A ^ 2 + B ^ 2 := by
  have hcyc4 : Polynomial.cyclotomic 4 ℤ = 1 + Polynomial.X ^ 2 := by
    have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    simpa [Finset.sum_range_succ] using h
  unfold homCyclotomic
  rw [show Nat.totient 4 = 2 by decide, hcyc4]
  simp [Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  ring

theorem homCyclotomic_six (A B : ℤ) : homCyclotomic 6 A B = A ^ 2 - A * B + B ^ 2 := by
  unfold homCyclotomic
  rw [show Nat.totient 6 = 2 by decide, Polynomial.cyclotomic_six]
  simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
  ring

/-- The geometric quotient `Q_g(A, B)` is the exact product of `Φ_d^hom(A, B)` for `d ∣ g, d > 1`. -/
theorem geomQuot_eq_prod_cyclotomic (g : ℕ) (hg : 0 < g) (A B : ℤ) (hAB : A ≠ B) :
    geomQuot A B g = ∏ d ∈ (Nat.divisors g).erase 1, homCyclotomic d A B := by
  have h1mem : 1 ∈ Nat.divisors g := Nat.mem_divisors.mpr ⟨one_dvd g, by omega⟩
  have hprod := homCyclotomic_prod g hg A B
  rw [← Finset.mul_prod_erase _ _ h1mem, homCyclotomic_one, ← geomQuot_mul_sub] at hprod
  exact mul_left_cancel₀ (sub_ne_zero.mpr hAB) hprod.symm

/-- `2`-Aurifeuillean factorization of `Φ_4^hom(2^(2u+1), 3^(2v))`. -/
theorem aurifeuillean_two (u v : ℕ) :
    ((2 : ℤ) ^ (2 * u + 1)) ^ 2 + ((3 : ℤ) ^ (2 * v)) ^ 2 =
      ((2 : ℤ) ^ (2 * u + 1) + (3 : ℤ) ^ (2 * v) - (2 : ℤ) ^ (u + 1) * (3 : ℤ) ^ v) *
        ((2 : ℤ) ^ (2 * u + 1) + (3 : ℤ) ^ (2 * v) + (2 : ℤ) ^ (u + 1) * (3 : ℤ) ^ v) := by
  have hM : ((2 : ℤ) ^ (u + 1) * (3 : ℤ) ^ v) ^ 2 =
      2 * ((2 : ℤ) ^ (2 * u + 1)) * ((3 : ℤ) ^ (2 * v)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h2 : (2 : ℤ) ^ ((u + 1) * 2) = 2 * (2 : ℤ) ^ (2 * u + 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : (3 : ℤ) ^ (v * 2) = (3 : ℤ) ^ (2 * v) := by congr 1; omega
    rw [h2, h3]
  linear_combination hM

/-- `3`-Aurifeuillean factorization of `Φ_6^hom(2^(2u), 3^(2v+1))`. -/
theorem aurifeuillean_three (u v : ℕ) :
    ((2 : ℤ) ^ (2 * u)) ^ 2 - (2 : ℤ) ^ (2 * u) * (3 : ℤ) ^ (2 * v + 1) + ((3 : ℤ) ^ (2 * v + 1)) ^ 2 =
      ((2 : ℤ) ^ (2 * u) + (3 : ℤ) ^ (2 * v + 1) - (2 : ℤ) ^ u * (3 : ℤ) ^ (v + 1)) *
        ((2 : ℤ) ^ (2 * u) + (3 : ℤ) ^ (2 * v + 1) + (2 : ℤ) ^ u * (3 : ℤ) ^ (v + 1)) := by
  have hM : ((2 : ℤ) ^ u * (3 : ℤ) ^ (v + 1)) ^ 2 =
      3 * ((2 : ℤ) ^ (2 * u)) * ((3 : ℤ) ^ (2 * v + 1)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h2 : (2 : ℤ) ^ (u * 2) = (2 : ℤ) ^ (2 * u) := by congr 1; omega
    have h3 : (3 : ℤ) ^ ((v + 1) * 2) = 3 * (3 : ℤ) ^ (2 * v + 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2, h3]; ring
  linear_combination hM

/-- `6`-Aurifeuillean factorization of `Φ_12^hom(2^(2u+1), 3^(2v+1))`. -/
theorem aurifeuillean_six (u v : ℕ) :
    let A : ℤ := (2 : ℤ) ^ (2 * u + 1)
    let B : ℤ := (3 : ℤ) ^ (2 * v + 1)
    let M : ℤ := (2 : ℤ) ^ (u + 1) * (3 : ℤ) ^ (v + 1)
    A ^ 4 - A ^ 2 * B ^ 2 + B ^ 4 =
      (A ^ 2 + 3 * A * B + B ^ 2 - M * (A + B)) *
        (A ^ 2 + 3 * A * B + B ^ 2 + M * (A + B)) := by
  dsimp only
  have hM : ((2 : ℤ) ^ (u + 1) * (3 : ℤ) ^ (v + 1)) ^ 2 =
      6 * ((2 : ℤ) ^ (2 * u + 1)) * ((3 : ℤ) ^ (2 * v + 1)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h2 : (2 : ℤ) ^ ((u + 1) * 2) = 2 * (2 : ℤ) ^ (2 * u + 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : (3 : ℤ) ^ ((v + 1) * 2) = 3 * (3 : ℤ) ^ (2 * v + 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2, h3]; ring
  linear_combination ((2 : ℤ) ^ (2 * u + 1) + (3 : ℤ) ^ (2 * v + 1)) ^ 2 * hM

/-! ## Section 3: Exact Non-Periodic Block-CRT Decomposition & Cyclotomic DFT Equivalences -/

/-- `A - B` is coprime to `A` whenever `A` and `B` are coprime. -/
theorem isCoprime_sub_left {A B : ℤ} (hAB : IsCoprime A B) : IsCoprime (A - B) A := by
  obtain ⟨u, v, huv⟩ := hAB
  refine ⟨-v, u + v, ?_⟩
  linear_combination huv

/-- `A + B` is coprime to `A` whenever `A` and `B` are coprime. -/
theorem isCoprime_add_left {A B : ℤ} (hAB : IsCoprime A B) : IsCoprime (A + B) A := by
  obtain ⟨u, v, huv⟩ := hAB
  refine ⟨v, u - v, ?_⟩
  linear_combination huv

/-- `2^s - 3^k` and `2^s + 3^k` are unconditionally coprime for all `s ≥ 1, k ≥ 0`. -/
theorem coprime_two_pow_sub_add_three_pow (s k : ℕ) (hs : 0 < s) :
    IsCoprime ((2 : ℤ) ^ s - (3 : ℤ) ^ k) ((2 : ℤ) ^ s + (3 : ℤ) ^ k) := by
  have h23 : IsCoprime ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  have hsubA : IsCoprime ((2 : ℤ) ^ s - (3 : ℤ) ^ k) ((2 : ℤ) ^ s) :=
    isCoprime_sub_left h23
  obtain ⟨t, ht⟩ := dvd_pow_self (2 : ℤ) (by omega : s ≠ 0)
  have hsub2 : IsCoprime ((2 : ℤ) ^ s - (3 : ℤ) ^ k) 2 := by
    have hmul : IsCoprime ((2 : ℤ) ^ s - (3 : ℤ) ^ k) (2 * t) := by rwa [← ht]
    exact IsCoprime.of_mul_right_left hmul
  have hsub2A : IsCoprime ((2 : ℤ) ^ s - (3 : ℤ) ^ k) (2 * (2 : ℤ) ^ s) :=
    hsub2.mul_right hsubA
  obtain ⟨u, v, huv⟩ := hsub2A
  refine ⟨u + v, v, ?_⟩
  linear_combination huv

private lemma sub_dvd_pow_sub_pow_rev (A B : ℤ) (n : ℕ) : (A - B) ∣ (B ^ n - A ^ n) := by
  have h := sub_dvd_pow_sub_pow B A n
  obtain ⟨t, ht⟩ := h
  refine ⟨-t, ?_⟩
  linear_combination ht

/-- `Q_g(A, B) ≡ g * A^(g - 1) (mod A - B)`. -/
theorem geomQuot_mod_sub (A B : ℤ) (g : ℕ) (hg : 0 < g) :
    (A - B) ∣ (geomQuot A B g - (g : ℤ) * A ^ (g - 1)) := by
  have hrewrite :
      geomQuot A B g - (g : ℤ) * A ^ (g - 1) =
        ∑ r ∈ Finset.range g, A ^ r * (B ^ (g - 1 - r) - A ^ (g - 1 - r)) := by
    unfold geomQuot
    rw [show (g : ℤ) * A ^ (g - 1) = ∑ _r ∈ Finset.range g, A ^ (g - 1) by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hrg : r < g := Finset.mem_range.mp hr
    have hexp : r + (g - 1 - r) = g - 1 := by omega
    rw [mul_sub, ← pow_add, hexp]
    ring
  rw [hrewrite]
  apply Finset.dvd_sum
  intro r _
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow_rev A B _) _

/-- When `gcd(A, B) = 1` and `gcd(A - B, g) = 1`, `A - B` and `Q_g(A, B)` are coprime. -/
theorem coprime_sub_geomQuot_of_coprime (A B : ℤ) (g : ℕ) (hg : 0 < g)
    (hAB : IsCoprime A B) (hcop : IsCoprime (A - B) (g : ℤ)) :
    IsCoprime (A - B) (geomQuot A B g) := by
  have h1 : IsCoprime (A - B) ((g : ℤ) * A ^ (g - 1)) :=
    hcop.mul_right ((isCoprime_sub_left hAB).pow_right)
  obtain ⟨t, ht⟩ := geomQuot_mod_sub A B g hg
  obtain ⟨u, v, huv⟩ := h1
  refine ⟨u - v * t, v, ?_⟩
  linear_combination huv + v * ht

/-- Unconditional `d = 1` congruence: `P_g(A, B; c) ≡ A^(g - 1) * ∑ c_r (mod A - B)`. -/
theorem twistedPolyZ_mod_sub (A B : ℤ) (g : ℕ) (hg : 0 < g) (c : Fin g → ℤ) :
    (A - B) ∣ (twistedPolyZ A B g c - A ^ (g - 1) * ∑ r : Fin g, c r) := by
  have hrewrite :
      twistedPolyZ A B g c - A ^ (g - 1) * ∑ r : Fin g, c r =
        ∑ r : Fin g, A ^ r.val * (B ^ (g - 1 - r.val) - A ^ (g - 1 - r.val)) * c r := by
    unfold twistedPolyZ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have hexp : r.val + (g - 1 - r.val) = g - 1 := by omega
    calc
      B ^ (g - 1 - r.val) * A ^ r.val * c r - A ^ (g - 1) * c r
        = (B ^ (g - 1 - r.val) * A ^ r.val - A ^ (r.val + (g - 1 - r.val))) * c r := by
            rw [hexp]; ring
      _ = A ^ r.val * (B ^ (g - 1 - r.val) - A ^ (g - 1 - r.val)) * c r := by
            rw [pow_add]; ring
  rw [hrewrite]
  apply Finset.dvd_sum
  intro r _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow_rev A B _) _) _

/-- Exact `d = 1` block-sum criterion: `(A - B) ∣ P_g(A, B; c) ↔ (A - B) ∣ ∑ c_r`. -/
theorem sub_dvd_twistedPolyZ_iff (A B : ℤ) (g : ℕ) (hg : 0 < g)
    (hAB : IsCoprime A B) (c : Fin g → ℤ) :
    (A - B) ∣ twistedPolyZ A B g c ↔ (A - B) ∣ ∑ r : Fin g, c r := by
  have hmod := twistedPolyZ_mod_sub A B g hg c
  have hcop : IsCoprime (A - B) (A ^ (g - 1)) := (isCoprime_sub_left hAB).pow_right
  constructor
  · intro h
    have hprod : (A - B) ∣ A ^ (g - 1) * ∑ r : Fin g, c r := by
      have := dvd_sub h hmod
      simpa using this
    exact hcop.dvd_of_dvd_mul_left hprod
  · intro h
    have hprod : (A - B) ∣ A ^ (g - 1) * ∑ r : Fin g, c r := dvd_mul_of_dvd_right h _
    have := dvd_add hmod hprod
    simpa using this

/-- Exact `d = 2` alternating-sum criterion for even `g = 2m`:
`(A + B) ∣ P_(2m)(A, B; c) ↔ (A + B) ∣ ∑ (-1)^r * c_r`. -/
theorem add_dvd_twistedPolyZ_iff (A B : ℤ) (m : ℕ) (hm : 0 < m)
    (hAB : IsCoprime A B) (c : Fin (2 * m) → ℤ) :
    (A + B) ∣ twistedPolyZ A B (2 * m) c ↔
      (A + B) ∣ ∑ r : Fin (2 * m), (-1 : ℤ) ^ r.val * c r := by
  have hmod :
      (A + B) ∣ (twistedPolyZ A B (2 * m) c +
        A ^ (2 * m - 1) * ∑ r : Fin (2 * m), (-1 : ℤ) ^ r.val * c r) := by
    have hrewrite :
        twistedPolyZ A B (2 * m) c +
          A ^ (2 * m - 1) * ∑ r : Fin (2 * m), (-1 : ℤ) ^ r.val * c r =
          ∑ r : Fin (2 * m), A ^ r.val * (B ^ (2 * m - 1 - r.val) - (-A) ^ (2 * m - 1 - r.val)) * c r := by
      unfold twistedPolyZ
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have hexp : r.val + (2 * m - 1 - r.val) = 2 * m - 1 := by omega
      have hsign : (-1 : ℤ) ^ (2 * m - 1 - r.val) = -(-1 : ℤ) ^ r.val := by
        have hodd : (-1 : ℤ) ^ (2 * m - 1) = -1 := by
          rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]
          norm_num
        have hmul : (-1 : ℤ) ^ (2 * m - 1 - r.val) * (-1 : ℤ) ^ r.val = -1 := by
          rw [← pow_add, show 2 * m - 1 - r.val + r.val = 2 * m - 1 by omega, hodd]
        have hsq : ((-1 : ℤ) ^ r.val) * ((-1 : ℤ) ^ r.val) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℤ) ^ (2 * m - 1 - r.val)
            = (-1 : ℤ) ^ (2 * m - 1 - r.val) * ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ r.val) := by
                rw [hsq, mul_one]
          _ = ((-1 : ℤ) ^ (2 * m - 1 - r.val) * (-1 : ℤ) ^ r.val) * (-1 : ℤ) ^ r.val := by ring
          _ = -(-1 : ℤ) ^ r.val := by rw [hmul]; ring
      have hneg : (-A) ^ (2 * m - 1 - r.val) = (-1 : ℤ) ^ (2 * m - 1 - r.val) * A ^ (2 * m - 1 - r.val) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hneg, hsign]
      calc
        B ^ (2 * m - 1 - r.val) * A ^ r.val * c r + A ^ (2 * m - 1) * ((-1 : ℤ) ^ r.val * c r)
          = B ^ (2 * m - 1 - r.val) * A ^ r.val * c r +
              A ^ (r.val + (2 * m - 1 - r.val)) * ((-1 : ℤ) ^ r.val * c r) := by rw [hexp]
        _ = A ^ r.val * (B ^ (2 * m - 1 - r.val) - -(-1 : ℤ) ^ r.val * A ^ (2 * m - 1 - r.val)) * c r := by
              rw [pow_add]; ring
    rw [hrewrite]
    apply Finset.dvd_sum
    intro r _
    have hd : (A + B) ∣ (B ^ (2 * m - 1 - r.val) - (-A) ^ (2 * m - 1 - r.val)) := by
      have h := sub_dvd_pow_sub_pow B (-A) (2 * m - 1 - r.val)
      have heq : B - -A = A + B := by ring
      rwa [heq] at h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  have hcop : IsCoprime (A + B) (A ^ (2 * m - 1)) := (isCoprime_add_left hAB).pow_right
  constructor
  · intro h
    have hprod : (A + B) ∣ A ^ (2 * m - 1) * ∑ r : Fin (2 * m), (-1 : ℤ) ^ r.val * c r := by
      have := dvd_sub hmod h
      simpa using this
    exact hcop.dvd_of_dvd_mul_left hprod
  · intro h
    have hprod : (A + B) ∣ A ^ (2 * m - 1) * ∑ r : Fin (2 * m), (-1 : ℤ) ^ r.val * c r :=
      dvd_mul_of_dvd_right h _
    have := dvd_sub hmod hprod
    simpa using this

/-- Exact `g = 2` CRT splitting theorem:
`(A^2 - B^2) ∣ (B*c0 + A*c1) ↔ (A - B) ∣ (c0 + c1) ∧ (A + B) ∣ (c1 - c0)`. -/
theorem crt_split_two (A B c0 c1 : ℤ) (hAB : IsCoprime A B)
    (hcop : IsCoprime (A - B) (A + B)) :
    (A ^ 2 - B ^ 2) ∣ (B * c0 + A * c1) ↔
      (A - B) ∣ (c0 + c1) ∧ (A + B) ∣ (c1 - c0) := by
  have hfac : A ^ 2 - B ^ 2 = (A - B) * (A + B) := by ring
  rw [hfac]
  have h1 : (A - B) ∣ (B * c0 + A * c1) ↔ (A - B) ∣ (c0 + c1) := by
    have h := sub_dvd_twistedPolyZ_iff A B 2 (by decide) hAB ![c0, c1]
    simpa [twistedPolyZ, Fin.sum_univ_two] using h
  have h2 : (A + B) ∣ (B * c0 + A * c1) ↔ (A + B) ∣ (c1 - c0) := by
    have h := add_dvd_twistedPolyZ_iff A B 1 (by decide) hAB ![c0, c1]
    simp only [twistedPolyZ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceMul,
      Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_mul] at h
    rw [show c0 + -c1 = -(c1 - c0) by ring, dvd_neg] at h
    exact h
  constructor
  · intro h
    exact ⟨h1.mp (dvd_trans (dvd_mul_right _ _) h), h2.mp (dvd_trans (dvd_mul_left _ _) h)⟩
  · rintro ⟨hd1, hd2⟩
    exact hcop.mul_dvd (h1.mpr hd1) (h2.mpr hd2)

/-- Exact general-`g` CRT separation between the `d = 1` sum condition and the `d > 1`
cyclotomic quotient `Q_g(A, B)` whenever `gcd(A - B, g) = 1`. -/
theorem crt_split_general (A B : ℤ) (g : ℕ) (hg : 0 < g)
    (hAB : IsCoprime A B) (hcop : IsCoprime (A - B) (g : ℤ)) (c : Fin g → ℤ) :
    (A ^ g - B ^ g) ∣ twistedPolyZ A B g c ↔
      (A - B) ∣ (∑ r : Fin g, c r) ∧ geomQuot A B g ∣ twistedPolyZ A B g c := by
  rw [← geomQuot_mul_sub]
  have hcg := coprime_sub_geomQuot_of_coprime A B g hg hAB hcop
  have h1 := sub_dvd_twistedPolyZ_iff A B g hg hAB c
  constructor
  · intro h
    exact ⟨h1.mp (dvd_trans (dvd_mul_right _ _) h), dvd_trans (dvd_mul_left _ _) h⟩
  · rintro ⟨hd1, hdq⟩
    exact hcg.mul_dvd (h1.mpr hd1) hdq

/-- Exact `Φ_3^hom(A, B)` cyclotomic DFT equivalence for `g = 3`. -/
theorem phi3_dvd_twistedPolyZ_iff (A B : ℤ) (hAB : IsCoprime A B) (c0 c1 c2 : ℤ) :
    (A ^ 2 + A * B + B ^ 2) ∣ (B ^ 2 * c0 + B * A * c1 + A ^ 2 * c2) ↔
      (A ^ 2 + A * B + B ^ 2) ∣ (B * (c1 - c0) + A * (c2 - c0)) := by
  have hid :
      B ^ 2 * c0 + B * A * c1 + A ^ 2 * c2 - c0 * (A ^ 2 + A * B + B ^ 2) =
        A * (B * (c1 - c0) + A * (c2 - c0)) := by ring
  have hcop : IsCoprime (A ^ 2 + A * B + B ^ 2) A := by
    obtain ⟨u, v, huv⟩ := hAB.pow_right (n := 2)
    refine ⟨v, u - v * (A + B), ?_⟩
    linear_combination huv
  constructor
  · intro h
    have hmul : (A ^ 2 + A * B + B ^ 2) ∣ A * (B * (c1 - c0) + A * (c2 - c0)) := by
      rw [← hid]
      exact dvd_sub h (dvd_mul_left _ _)
    exact hcop.dvd_of_dvd_mul_left hmul
  · intro h
    have hmul : (A ^ 2 + A * B + B ^ 2) ∣ A * (B * (c1 - c0) + A * (c2 - c0)) :=
      dvd_mul_of_dvd_right h _
    rw [← hid] at hmul
    have := dvd_add hmul (dvd_mul_left (A ^ 2 + A * B + B ^ 2) c0)
    simpa using this

/-- Exact `Φ_4^hom(A, B)` cyclotomic DFT equivalence for `g = 4`. -/
theorem phi4_dvd_twistedPolyZ_iff (A B : ℤ) (hAB : IsCoprime A B) (c0 c1 c2 c3 : ℤ) :
    (A ^ 2 + B ^ 2) ∣ (B ^ 3 * c0 + B ^ 2 * A * c1 + B * A ^ 2 * c2 + A ^ 3 * c3) ↔
      (A ^ 2 + B ^ 2) ∣ (B * (c0 - c2) + A * (c1 - c3)) := by
  have hid :
      B ^ 3 * c0 + B ^ 2 * A * c1 + B * A ^ 2 * c2 + A ^ 3 * c3 -
        (B * c2 + A * c3) * (A ^ 2 + B ^ 2) =
        B ^ 2 * (B * (c0 - c2) + A * (c1 - c3)) := by ring
  have hcop : IsCoprime (A ^ 2 + B ^ 2) (B ^ 2) := by
    obtain ⟨u, v, huv⟩ := hAB.pow (m := 2) (n := 2)
    refine ⟨u, v - u, ?_⟩
    linear_combination huv
  constructor
  · intro h
    have hmul : (A ^ 2 + B ^ 2) ∣ B ^ 2 * (B * (c0 - c2) + A * (c1 - c3)) := by
      rw [← hid]
      exact dvd_sub h (dvd_mul_left _ _)
    exact hcop.dvd_of_dvd_mul_left hmul
  · intro h
    have hmul : (A ^ 2 + B ^ 2) ∣ B ^ 2 * (B * (c0 - c2) + A * (c1 - c3)) :=
      dvd_mul_of_dvd_right h _
    rw [← hid] at hmul
    have := dvd_add hmul (dvd_mul_left (A ^ 2 + B ^ 2) (B * c2 + A * c3))
    simpa using this

/-- Exact `Φ_6^hom(A, B)` cyclotomic DFT equivalence for `g = 6`. -/
theorem phi6_dvd_twistedPolyZ_iff (A B : ℤ) (hAB : IsCoprime A B) (c0 c1 c2 c3 c4 c5 : ℤ) :
    (A ^ 2 - A * B + B ^ 2) ∣
      (B ^ 5 * c0 + B ^ 4 * A * c1 + B ^ 3 * A ^ 2 * c2 +
        B ^ 2 * A ^ 3 * c3 + B * A ^ 4 * c4 + A ^ 5 * c5) ↔
      (A ^ 2 - A * B + B ^ 2) ∣
        (B * ((c0 - c3) - (c2 - c5)) + A * ((c1 - c4) + (c2 - c5))) := by
  have hid :
      (B ^ 5 * c0 + B ^ 4 * A * c1 + B ^ 3 * A ^ 2 * c2 +
          B ^ 2 * A ^ 3 * c3 + B * A ^ 4 * c4 + A ^ 5 * c5) -
        ((B ^ 2 * c3 + B * A * c4 + A ^ 2 * c5) * (A + B) + B ^ 3 * (c2 - c5)) *
          (A ^ 2 - A * B + B ^ 2) =
        B ^ 4 * (B * ((c0 - c3) - (c2 - c5)) + A * ((c1 - c4) + (c2 - c5))) := by ring
  have hcop1 : IsCoprime (A ^ 2 - A * B + B ^ 2) B := by
    obtain ⟨u, v, huv⟩ := hAB.pow_left (m := 2)
    refine ⟨u, v + u * (A - B), ?_⟩
    linear_combination huv
  have hcop : IsCoprime (A ^ 2 - A * B + B ^ 2) (B ^ 4) := hcop1.pow_right
  constructor
  · intro h
    have hmul : (A ^ 2 - A * B + B ^ 2) ∣
        B ^ 4 * (B * ((c0 - c3) - (c2 - c5)) + A * ((c1 - c4) + (c2 - c5))) := by
      rw [← hid]
      exact dvd_sub h (dvd_mul_left _ _)
    exact hcop.dvd_of_dvd_mul_left hmul
  · intro h
    have hmul : (A ^ 2 - A * B + B ^ 2) ∣
        B ^ 4 * (B * ((c0 - c3) - (c2 - c5)) + A * ((c1 - c4) + (c2 - c5))) :=
      dvd_mul_of_dvd_right h _
    rw [← hid] at hmul
    have := dvd_add hmul
      (dvd_mul_left (A ^ 2 - A * B + B ^ 2)
        ((B ^ 2 * c3 + B * A * c4 + A ^ 2 * c5) * (A + B) + B ^ 3 * (c2 - c5)))
    simpa using this

/-- Symbolic half-repeat factorization for `g = 2m`:
`P_(2m)(A, B; a^m, b^m) = Q_m(A, B) * (B^m * a + A^m * b)`. -/
theorem half_repeat_symbolic_factor (A B a b : ℤ) (m : ℕ) :
    twistedPolyZ A B (2 * m) (fun r => if r.val < m then a else b) =
      geomQuot A B m * (B ^ m * a + A ^ m * b) := by
  unfold twistedPolyZ geomQuot
  rw [Fin.sum_univ_eq_sum_range (fun r => B ^ (2 * m - 1 - r) * A ^ r * (if r < m then a else b))]
  rw [show 2 * m = m + m by omega, Finset.sum_range_add]
  have hL :
      ∑ r ∈ Finset.range m, B ^ (m + m - 1 - r) * A ^ r * (if r < m then a else b) =
        (∑ r ∈ Finset.range m, B ^ (m - 1 - r) * A ^ r) * (B ^ m * a) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    simp only [hrm, ↓reduceIte]
    have hexp : m + m - 1 - r = (m - 1 - r) + m := by omega
    rw [hexp, pow_add]
    ring
  have hR :
      ∑ r ∈ Finset.range m, B ^ (m + m - 1 - (m + r)) * A ^ (m + r) * (if m + r < m then a else b) =
        (∑ r ∈ Finset.range m, B ^ (m - 1 - r) * A ^ r) * (A ^ m * b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    have hnot : ¬ (m + r < m) := by omega
    simp only [hnot, ↓reduceIte]
    have hexp : m + m - 1 - (m + r) = m - 1 - r := by omega
    rw [hexp, pow_add]
    ring
  rw [hL, hR, ← mul_add]

/-- The half-repeat family `(a^m, b^m)` simultaneously cancels 100% of the base factor `A - B`
(whenever `(A - B) ∣ (a + b)`) AND 100% of `Q_m(A, B) = ∏_{d ∣ m, d > 1} Φ_d^hom(A, B)`
while remaining non-periodic whenever `a ≠ b`. -/
theorem half_repeat_cancels_base_and_cyclotomics (A B a b : ℤ) (m : ℕ)
    (hd1 : (A - B) ∣ (a + b)) :
    (A - B) ∣ twistedPolyZ A B (2 * m) (fun r => if r.val < m then a else b) ∧
      geomQuot A B m ∣ twistedPolyZ A B (2 * m) (fun r => if r.val < m then a else b) := by
  rw [half_repeat_symbolic_factor]
  constructor
  · apply dvd_mul_of_dvd_right
    have hsplit : B ^ m * a + A ^ m * b = (B ^ m - A ^ m) * a + A ^ m * (a + b) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow_rev A B m) a)
      (dvd_mul_of_dvd_right hd1 _)
  · exact dvd_mul_right _ _

/-! ## Section 4: Strict Primitivity & Period-Collapse Prevention -/

private lemma rotate_mul_eq_self {α : Type*} (w : List α) (t : ℕ) (hrot : w.rotate t = w) :
    ∀ m : ℕ, w.rotate (m * t) = w := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← List.rotate_rotate, ih, hrot]

private lemma list_eq_replicate_take_of_rotate {α : Type*} (w : List α) {t q : ℕ}
    (ht : 0 < t) (hlen : w.length = q * t) (hrot : w.rotate t = w) :
    w = (List.replicate q (w.take t)).flatten := by
  have hq : q = 0 ∨ 0 < q := Nat.eq_zero_or_pos q
  rcases hq with rfl | hqpos
  · simp only [zero_mul, List.length_eq_zero_iff] at hlen
    simp [hlen]
  · have ht_le : t ≤ w.length := by
      rw [hlen]
      exact Nat.le_mul_of_pos_left t hqpos
    have htake_len : (w.take t).length = t := List.length_take_of_le ht_le
    have hflat_len : ((List.replicate q (w.take t)).flatten).length = w.length := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, htake_len, hlen]
    apply List.ext_getElem hflat_len.symm
    intro i hi1 hi2
    have hi_lt : i < q * t := hlen ▸ hi1
    have hj_lt : i % t < t := Nat.mod_lt i ht
    have hrot_m := rotate_mul_eq_self w t hrot (i / t)
    have hidx : (i % t + (i / t) * t) % w.length = i := by
      have hdiv : i % t + (i / t) * t = i := by
        have := Nat.div_add_mod i t
        linarith
      rw [hdiv, Nat.mod_eq_of_lt hi1]
    have hget_w : w[i] = w[i % t] := by
      have hj_w : i % t < w.length := Nat.lt_of_lt_of_le hj_lt ht_le
      have hj_rot : i % t < (w.rotate ((i / t) * t)).length := by
        rw [List.length_rotate]; exact hj_w
      have h1 : (w.rotate ((i / t) * t))[i % t]'hj_rot =
          w[(i % t + (i / t) * t) % w.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate w ((i / t) * t) (i % t) hj_rot
      have h2 : (w.rotate ((i / t) * t))[i % t]'hj_rot = w[i % t]'hj_w := by
        simp [hrot_m]
      rw [← h2, h1]
      congr 1
      exact hidx.symm
    have hget_flat : ∀ (n : ℕ) (u : List α) (j : ℕ) (hu : u.length = t) (hj : j < n * t),
        ((List.replicate n u).flatten)[j]'(by
          rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hu]; exact hj) =
        u[j % t]'(by rw [hu]; exact Nat.mod_lt j ht) := by
      intro n u
      induction n with
      | zero => intro j _ hj; omega
      | succ n ihn =>
        intro j hu hj
        simp only [List.replicate_succ, List.flatten_cons]
        by_cases hjt : j < t
        · rw [List.getElem_append_left (by omega)]
          congr 1
          exact (Nat.mod_eq_of_lt hjt).symm
        · rw [List.getElem_append_right (by omega)]
          have hsub : j - t < n * t := by
            rw [Nat.succ_mul] at hj; omega
          have hmod : (j - t) % t = j % t := by
            have hge : t ≤ j := by omega
            have hstep : j = (j - t) + t := (Nat.sub_add_cancel hge).symm
            conv_rhs => rw [hstep, Nat.add_mod_right]
          simpa [hu, hmod] using ihn (j - t) hu hsub
    rw [hget_w, hget_flat q (w.take t) i htake_len hi_lt, List.getElem_take]

/-- If `Nat.Coprime k s`, any divisor period `t ∣ g * s` of a concatenation of `g` balanced
`(k, s)` blocks MUST be a multiple of the block length `s`. -/
theorem balanced_block_period_multiple (k s g t : ℕ) (hks : Nat.Coprime k s)
    (hg : 0 < g) (bs : List (List Bool))
    (hbl : bs.length = g) (hlen : ∀ b ∈ bs, b.length = s) (hcnt : ∀ b ∈ bs, b.count true = k)
    (ht : 0 < t) (htd : t ∣ g * s) (hrot : bs.flatten.rotate t = bs.flatten) :
    s ∣ t := by
  obtain ⟨q, hq⟩ := htd
  have hflat_len : bs.flatten.length = q * t := by
    rw [balanced_blocks_length s bs hlen, hbl, hq, mul_comm]
  have hflat_cnt : bs.flatten.count true = g * k := by
    rw [balanced_blocks_count k bs hcnt, hbl]
  have hrep := list_eq_replicate_take_of_rotate bs.flatten ht hflat_len hrot
  have hcnt_rep : ((List.replicate q (bs.flatten.take t)).flatten).count true =
      q * (bs.flatten.take t).count true := by
    clear hrep hflat_len hflat_cnt hrot hq
    induction q with
    | zero => simp
    | succ q ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul]
      ring
  rw [hrep, hcnt_rep] at hflat_cnt
  have hmul : g * (t * k) = g * (s * (bs.flatten.take t).count true) := by
    calc
      g * (t * k) = t * (g * k) := by ring
      _ = t * (q * (bs.flatten.take t).count true) := by rw [← hflat_cnt]
      _ = (t * q) * (bs.flatten.take t).count true := by ring
      _ = (g * s) * (bs.flatten.take t).count true := by rw [← hq]
      _ = g * (s * (bs.flatten.take t).count true) := by ring
  have htk : t * k = s * (bs.flatten.take t).count true :=
    Nat.eq_of_mul_eq_mul_left hg hmul
  have hdvd : s ∣ t * k := ⟨(bs.flatten.take t).count true, htk⟩
  exact (hks.symm.dvd_of_dvd_mul_right hdvd)

private lemma rotate_flatten_of_uniform {α : Type*} (s : ℕ) (bs : List (List α))
    (hlen : ∀ b ∈ bs, b.length = s) (m : ℕ) :
    bs.flatten.rotate (m * s) = (bs.rotate m).flatten := by
  induction m generalizing bs with
  | zero => simp
  | succ m ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have hb : b.length = s := hlen b (by simp)
      have hrest : ∀ x ∈ bs, x.length = s := fun x hx => hlen x (by simp [hx])
      have hrot1 : (b :: bs).flatten.rotate s = (bs ++ [b]).flatten := by
        rw [List.flatten_cons, ← hb, List.rotate_append_length_eq, List.flatten_append,
          List.flatten_singleton]
      have hrot_bs : (b :: bs).rotate (m + 1) = (bs ++ [b]).rotate m := by
        rw [List.rotate_cons_succ]
      have hlen' : ∀ x ∈ bs ++ [b], x.length = s := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hrest x h
        · simp only [List.mem_singleton] at h; rw [h]; exact hb
      rw [Nat.succ_mul, add_comm (m * s) s, ← List.rotate_rotate, hrot1, ih (bs ++ [b]) hlen',
        hrot_bs]

private lemma flatten_injective_of_uniform {α : Type*} (s : ℕ) (hs : 0 < s)
    {bs₁ bs₂ : List (List α)}
    (hl₁ : ∀ b ∈ bs₁, b.length = s) (hl₂ : ∀ b ∈ bs₂, b.length = s)
    (heq : bs₁.flatten = bs₂.flatten) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons b bs₂ =>
      have h := congrArg List.length heq
      simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at h
      have hb := hl₂ b (by simp)
      omega
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil =>
      have h := congrArg List.length heq
      simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at h
      have hb := hl₁ b₁ (by simp)
      omega
    | cons b₂ bs₂ =>
      simp only [List.flatten_cons] at heq
      have hlen_eq : b₁.length = b₂.length :=
        (hl₁ b₁ (by simp)).trans (hl₂ b₂ (by simp)).symm
      obtain ⟨hb, hrest⟩ := List.append_inj heq hlen_eq
      rw [hb, ih (fun x hx => hl₁ x (by simp [hx])) (fun x hx => hl₂ x (by simp [hx])) hrest]

private lemma exists_nat_mul_mod_eq_gcd (t n : ℕ) (hn : 0 < n) (hlt : Nat.gcd t n < n) :
    ∃ a : ℕ, (a * t) % n = Nat.gcd t n := by
  let g := Nat.gcd t n
  let aZ : ℤ := Nat.gcdA t n
  let bZ : ℤ := Nat.gcdB t n
  have hbez : (g : ℤ) = (t : ℤ) * aZ + (n : ℤ) * bZ := Nat.gcd_eq_gcd_ab t n
  let a : ℕ := (aZ % (n : ℤ)).toNat
  have ha_nonneg : 0 ≤ aZ % (n : ℤ) := Int.emod_nonneg aZ (by positivity)
  have ha_cast : (a : ℤ) = aZ % (n : ℤ) := Int.toNat_of_nonneg ha_nonneg
  refine ⟨a, ?_⟩
  apply Int.ofNat.inj
  change ((a * t % n : ℕ) : ℤ) = (g : ℤ)
  rw [Int.natCast_emod, Int.natCast_mul, ha_cast]
  have hmod1 : (aZ % (n : ℤ) * (t : ℤ)) % (n : ℤ) = (aZ * (t : ℤ)) % (n : ℤ) := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hmod1]
  have hmod2 : (aZ * (t : ℤ)) % (n : ℤ) = (g : ℤ) % (n : ℤ) := by
    have heq : aZ * (t : ℤ) = (g : ℤ) + (-bZ) * (n : ℤ) := by linarith
    rw [heq, Int.add_mul_emod_self_right]
  rw [hmod2, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]

/-- Exact strict-primitivity theorem: when `Nat.Coprime k s`, aperiodicity of the block-numerator
sequence `bs.map ghostSum` rules out EVERY proper rotation period `0 < t < g * s`! -/
theorem strict_primitivity_of_aperiodic_blocks (k s g : ℕ) (hks : Nat.Coprime k s)
    (hg : 0 < g) (hs : 0 < s) (bs : List (List Bool))
    (hbl : bs.length = g) (hlen : ∀ b ∈ bs, b.length = s) (hcnt : ∀ b ∈ bs, b.count true = k)
    (haper : ∀ m : ℕ, 0 < m → m < g → m ∣ g → (bs.map ghostSum).rotate m ≠ bs.map ghostSum) :
    ∀ t : ℕ, 0 < t → t < g * s → bs.flatten.rotate t ≠ bs.flatten := by
  intro t ht hlt hrot
  have hflen : bs.flatten.length = g * s := by
    rw [balanced_blocks_length s bs hlen, hbl]
  let d := Nat.gcd t (g * s)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ ht
  have hd_dvd_gs : d ∣ g * s := Nat.gcd_dvd_right t (g * s)
  have hd_lt : d < g * s := lt_of_le_of_lt (Nat.gcd_le_left _ ht) hlt
  have hrot_d : bs.flatten.rotate d = bs.flatten := by
    obtain ⟨a, ha⟩ := exists_nat_mul_mod_eq_gcd t (g * s) (Nat.mul_pos hg hs) hd_lt
    have h1 := rotate_mul_eq_self bs.flatten t hrot a
    rw [← List.rotate_mod, hflen, ha] at h1
    exact h1
  have hs_dvd_d : s ∣ d :=
    balanced_block_period_multiple k s g d hks hg bs hbl hlen hcnt hd_pos hd_dvd_gs hrot_d
  obtain ⟨m, hm⟩ := hs_dvd_d
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0; interval_cases m; simp at hm; omega
  have hm_lt : m < g := by
    rw [hm] at hd_lt
    exact (Nat.mul_lt_mul_left hs).mp (by rwa [mul_comm g s] at hd_lt)
  have hm_dvd : m ∣ g := by
    rw [hm] at hd_dvd_gs
    exact (Nat.mul_dvd_mul_iff_right hs).mp (by rwa [mul_comm s m] at hd_dvd_gs)
  rw [hm, mul_comm s m, rotate_flatten_of_uniform s bs hlen m] at hrot_d
  have hlen_rot : ∀ b ∈ bs.rotate m, b.length = s := by
    intro b hb
    exact hlen b (List.mem_rotate.mp hb)
  have hbs_rot : bs.rotate m = bs := flatten_injective_of_uniform s hs hlen_rot hlen hrot_d
  have hmap_rot : (bs.map ghostSum).rotate m = bs.map ghostSum := by
    rw [← List.map_rotate, hbs_rot]
  exact haper m hm_pos hm_lt hm_dvd hmap_rot

private lemma ghostTrace_iterate_and_parity {q : ℕ} (w : List Bool) (x y : ℕ)
    (ht : ghostTrace q w x y) :
    (ghostStep q)^[w.length] x = y ∧
      ∀ i : ℕ, (hi : i < w.length) → ((ghostStep q)^[i] x) % 2 = (w[i]'hi).toNat := by
  induction w generalizing x with
  | nil =>
    exact ⟨ht, fun i hi => by simp at hi⟩
  | cons b t ih =>
    obtain ⟨hpar, hrest⟩ := ht
    obtain ⟨hend, hbits⟩ := ih (ghostStep q x) hrest
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, Function.iterate_succ_apply]
      exact hend
    · intro i hi
      cases i with
      | zero => simpa using hpar
      | succ i =>
        simp only [Function.iterate_succ_apply, List.getElem_cons_succ]
        exact hbits i (Nat.lt_of_succ_lt_succ hi)

/-- A strictly primitive contracting parity word `w` yields a rational ghost cycle of
EXACT minimal period `w.length` (zero period collapse). -/
theorem ghost_orbit_minimal_period_eq_length (w : List Bool)
    (hcontract : 3 ^ w.count true < 2 ^ w.length)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) :
    Function.minimalPeriod (ghostStep (2 ^ w.length - 3 ^ w.count true)) (ghostSum w) = w.length := by
  let q := 2 ^ w.length - 3 ^ w.count true
  let x := ghostSum w
  have hw_pos : 0 < w.length := by
    cases w with
    | nil => simp at hcontract
    | cons _ _ => simp
  have hcyc : ghostTrace q w x x := (ghostCycle_of_word w hcontract).2
  obtain ⟨hret, hbits⟩ := ghostTrace_iterate_and_parity w x x hcyc
  have hper : Function.IsPeriodicPt (ghostStep q) w.length x := hret
  let p := Function.minimalPeriod (ghostStep q) x
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.mem_periodicPts.mpr ⟨w.length, hw_pos, hper⟩)
  have hp_dvd : p ∣ w.length := hper.minimalPeriod_dvd
  have hp_le : p ≤ w.length := Nat.le_of_dvd hw_pos hp_dvd
  have hiter_p : (ghostStep q)^[p] x = x := Function.iterate_minimalPeriod
  have hrot_p : w.rotate p = w := by
    apply List.ext_getElem (List.length_rotate w p)
    intro i hi1 hi2
    have hidx : (w.rotate p)[i]'hi1 = w[(i + p) % w.length]'(Nat.mod_lt _ hw_pos) :=
      List.getElem_rotate w p i hi1
    rw [hidx]
    have h1 := hbits i hi2
    have h2 := hbits ((i + p) % w.length) (Nat.mod_lt _ hw_pos)
    have hstep_mod : ∀ n : ℕ, (ghostStep q)^[n] x = (ghostStep q)^[n % w.length] x := by
      intro n
      have hdiv := Nat.div_add_mod n w.length
      have hmul : ∀ m : ℕ, (ghostStep q)^[w.length * m] x = x := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihm, hret]
      calc
        (ghostStep q)^[n] x = (ghostStep q)^[w.length * (n / w.length) + n % w.length] x := by
            rw [hdiv]
        _ = (ghostStep q)^[n % w.length] ((ghostStep q)^[w.length * (n / w.length)] x) := by
            rw [add_comm, Function.iterate_add_apply]
        _ = (ghostStep q)^[n % w.length] x := by rw [hmul]
    have hsame : (ghostStep q)^[(i + p) % w.length] x = (ghostStep q)^[i] x := by
      rw [← hstep_mod (i + p), Function.iterate_add_apply, hiter_p]
    rw [hsame] at h2
    have htoNat : (w[(i + p) % w.length]'(Nat.mod_lt _ hw_pos)).toNat = (w[i]'hi2).toNat :=
      h2.symm.trans h1
    cases hA : w[(i + p) % w.length]'(Nat.mod_lt _ hw_pos) <;> cases hB : w[i]'hi2 <;>
      simp_all
  rcases Nat.eq_or_lt_of_le hp_le with hpeq | hplt
  · exact hpeq
  · exact absurd hrot_p (hprim p hp_pos hplt)

/-! ## Section 5: Exact State-Lattice Bijection & Structural Range-vs-Cyclotomic Obstructions -/

private def finNext {g : ℕ} (hg : 0 < g) (r : Fin g) : Fin g :=
  ⟨(r.val + 1) % g, Nat.mod_lt _ hg⟩

private lemma telescope_twisted_diff (A B : ℤ) (g : ℕ) (hg : 0 < g) (y : Fin g → ℤ) :
    twistedPolyZ A B g (fun r => A * y (finNext hg r) - B * y r) =
      (A ^ g - B ^ g) * y ⟨0, hg⟩ := by
  cases g with
  | zero => omega
  | succ m =>
    unfold twistedPolyZ
    have hsplit :
        ∑ r : Fin (m + 1), B ^ (m + 1 - 1 - r.val) * A ^ r.val * (A * y (finNext hg r) - B * y r) =
          (∑ r : Fin (m + 1), B ^ (m - r.val) * A ^ (r.val + 1) * y (finNext hg r)) -
            (∑ r : Fin (m + 1), B ^ (m + 1 - r.val) * A ^ r.val * y r) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have hexp : m + 1 - r.val = (m - r.val) + 1 := by omega
      rw [Nat.add_sub_cancel, hexp, pow_succ, pow_succ]
      ring
    rw [hsplit, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast_next : finNext hg (Fin.last m) = ⟨0, hg⟩ := by
      ext; simp [finNext]
    have hcast_next : ∀ r : Fin m, finNext hg r.castSucc = r.succ := by
      intro r; ext
      simp only [finNext, Fin.val_castSucc, Fin.val_succ]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ r.isLt)
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, hlast_next, Fin.val_zero,
      Nat.sub_zero, mul_one]
    have hcancel :
        (∑ r : Fin m, B ^ (m - r.castSucc.val) * A ^ (r.castSucc.val + 1) * y (finNext hg r.castSucc)) =
          (∑ r : Fin m, B ^ (m + 1 - r.succ.val) * A ^ r.succ.val * y r.succ) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hcast_next r]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [hcancel]
    have h0 : (0 : Fin (m + 1)) = ⟨0, hg⟩ := rfl
    rw [h0]
    ring

private lemma twistedPolyZ_sub_const (A B M : ℤ) (g : ℕ) (c : Fin g → ℤ) :
    twistedPolyZ A B g (fun r => c r - M) = twistedPolyZ A B g c - M * geomQuot A B g := by
  rw [twistedPolyZ_eq_sum_range, twistedPolyZ_eq_sum_range]
  unfold geomQuot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrg : r < g := Finset.mem_range.mp hr
  simp only [hrg, ↓reduceDIte]
  ring

private lemma twistedPolyZ_add_const (A B M : ℤ) (g : ℕ) (f : Fin g → ℤ) :
    twistedPolyZ A B g (fun r => M + f r) = M * geomQuot A B g + twistedPolyZ A B g f := by
  rw [twistedPolyZ_eq_sum_range, twistedPolyZ_eq_sum_range]
  unfold geomQuot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrg : r < g := Finset.mem_range.mp hr
  simp only [hrg, ↓reduceDIte]
  ring

/-- Exact cyclotomic-quotient state-offset bijection:
`Q_g(A, B) ∣ P_g(A, B; c)` iff there exist `M ∈ ℤ` and integer offsets `y : Fin g → ℤ`
with `y_0 = 0` and `c_r = M + A * y_{r+1} - B * y_r` for every `r ∈ ℤ / gℤ`. -/
theorem dvd_geomQuot_iff_offset_lattice (A B : ℤ) (g : ℕ) (hg : 0 < g)
    (hAB : IsCoprime A B) (hA : A ≠ 0) (c : Fin g → ℤ) :
    geomQuot A B g ∣ twistedPolyZ A B g c ↔
      ∃ (M : ℤ) (y : Fin g → ℤ), y ⟨0, hg⟩ = 0 ∧
        ∀ r : Fin g, c r = M + A * y (finNext hg r) - B * y r := by
  constructor
  · rintro ⟨M, hM⟩
    let d : Fin g → ℤ := fun r => c r - M
    have hd_zero : twistedPolyZ A B g d = 0 := by
      dsimp only [d]
      rw [twistedPolyZ_sub_const, hM]
      ring
    let L : ℕ → ℤ := fun r =>
      ∑ j ∈ Finset.range r, if hj : j < g then B ^ (r - 1 - j) * A ^ j * d ⟨j, hj⟩ else 0
    let R : ℕ → ℤ := fun r =>
      -(∑ j ∈ Finset.Ico r g, if hj : j < g then B ^ (g - 1 - j) * A ^ (j - r) * d ⟨j, hj⟩ else 0)
    have hLR : ∀ r ≤ g, B ^ (g - r) * L r = A ^ r * R r := by
      intro r hr
      have htot : B ^ (g - r) * L r - A ^ r * R r = twistedPolyZ A B g d := by
        rw [twistedPolyZ_eq_sum_range]
        dsimp only [L, R]
        rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum]
        have h1 :
            ∑ j ∈ Finset.range r,
                B ^ (g - r) * (if hj : j < g then B ^ (r - 1 - j) * A ^ j * d ⟨j, hj⟩ else 0) =
              ∑ j ∈ Finset.range r,
                if hj : j < g then B ^ (g - 1 - j) * A ^ j * d ⟨j, hj⟩ else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjr : j < r := Finset.mem_range.mp hj
          have hjg : j < g := lt_of_lt_of_le hjr hr
          simp only [hjg, ↓reduceDIte]
          have hexp : (g - r) + (r - 1 - j) = g - 1 - j := by omega
          calc
            B ^ (g - r) * (B ^ (r - 1 - j) * A ^ j * d ⟨j, hjg⟩)
              = (B ^ (g - r) * B ^ (r - 1 - j)) * A ^ j * d ⟨j, hjg⟩ := by ring
            _ = B ^ (g - 1 - j) * A ^ j * d ⟨j, hjg⟩ := by rw [← pow_add, hexp]
        have h2 :
            ∑ j ∈ Finset.Ico r g,
                A ^ r * (if hj : j < g then B ^ (g - 1 - j) * A ^ (j - r) * d ⟨j, hj⟩ else 0) =
              ∑ j ∈ Finset.Ico r g,
                if hj : j < g then B ^ (g - 1 - j) * A ^ j * d ⟨j, hj⟩ else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          obtain ⟨hrj, hjg⟩ := Finset.mem_Ico.mp hj
          simp only [hjg, ↓reduceDIte]
          have hexp : r + (j - r) = j := by omega
          calc
            A ^ r * (B ^ (g - 1 - j) * A ^ (j - r) * d ⟨j, hjg⟩)
              = B ^ (g - 1 - j) * (A ^ r * A ^ (j - r)) * d ⟨j, hjg⟩ := by ring
            _ = B ^ (g - 1 - j) * A ^ j * d ⟨j, hjg⟩ := by rw [← pow_add, hexp]
        rw [h1, h2]
        exact Finset.sum_range_add_sum_Ico _ hr
      linarith [hd_zero]
    have hAdvd : ∀ r ≤ g, A ^ r ∣ L r := by
      intro r hr
      have hcop : IsCoprime (A ^ r) (B ^ (g - r)) := hAB.pow
      have hmul : A ^ r ∣ B ^ (g - r) * L r := ⟨R r, hLR r hr⟩
      exact hcop.dvd_of_dvd_mul_left hmul
    let y : Fin g → ℤ := fun r => L r.val / A ^ r.val
    have hy_mul : ∀ r : Fin g, A ^ r.val * y r = L r.val := fun r =>
      Int.mul_ediv_cancel' (hAdvd r.val (le_of_lt r.isLt))
    have hL_succ : ∀ r : ℕ, (hr : r < g) → L (r + 1) = B * L r + A ^ r * d ⟨r, hr⟩ := by
      intro r hr
      dsimp only [L]
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [hr, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      have hjg : j < g := lt_trans hjr hr
      simp only [hjg, ↓reduceDIte]
      have hexp : r - j = (r - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    refine ⟨M, y, ?_, ?_⟩
    · simp [y, L]
    · intro r
      have hAr_ne : A ^ r.val ≠ 0 := pow_ne_zero r.val hA
      by_cases hlast : r.val + 1 < g
      · have hnext : finNext hg r = ⟨r.val + 1, hlast⟩ := by
          ext; simp [finNext, Nat.mod_eq_of_lt hlast]
        rw [hnext]
        have hstep : A ^ r.val * (A * y ⟨r.val + 1, hlast⟩ - B * y r) = A ^ r.val * d r := by
          have h1 := hy_mul ⟨r.val + 1, hlast⟩
          have h2 := hy_mul r
          have h3 := hL_succ r.val r.isLt
          calc
            A ^ r.val * (A * y ⟨r.val + 1, hlast⟩ - B * y r)
              = A ^ (r.val + 1) * y ⟨r.val + 1, hlast⟩ - B * (A ^ r.val * y r) := by
                  rw [pow_succ]; ring
            _ = L (r.val + 1) - B * L r.val := by rw [h1, h2]
            _ = A ^ r.val * d r := by rw [h3]; ring
        have hd_eq : A * y ⟨r.val + 1, hlast⟩ - B * y r = d r := mul_left_cancel₀ hAr_ne hstep
        dsimp only [d] at hd_eq
        linarith
      · have hrg : r.val + 1 = g := by omega
        have hnext : finNext hg r = ⟨0, hg⟩ := by
          ext; simp [finNext, hrg, Nat.mod_self]
        rw [hnext]
        have hy0 : y ⟨0, hg⟩ = 0 := by simp [y, L]
        have hLg : L g = 0 := by
          have h := hLR g le_rfl
          simp only [Nat.sub_self, pow_zero, one_mul] at h
          have hRg : R g = 0 := by simp [R]
          rw [hRg, mul_zero] at h
          exact h
        have hstep : A ^ r.val * (A * y ⟨0, hg⟩ - B * y r) = A ^ r.val * d r := by
          have h2 := hy_mul r
          have h3 := hL_succ r.val r.isLt
          rw [hrg, hLg] at h3
          rw [hy0]
          linear_combination h3 - B * h2
        have hd_eq : A * y ⟨0, hg⟩ - B * y r = d r := mul_left_cancel₀ hAr_ne hstep
        dsimp only [d] at hd_eq
        linarith
  · rintro ⟨M, y, hy0, hcr⟩
    have hfun : c = fun r => M + (A * y (finNext hg r) - B * y r) := by
      funext r; rw [hcr r]; ring
    rw [hfun, twistedPolyZ_add_const, telescope_twisted_diff, hy0, mul_zero, add_zero]
    exact dvd_mul_left _ _

/-- `Q_g(A, B) > 0` whenever `A > 0`, `B > 0`, and `g > 0`. -/
theorem geomQuot_pos {A B : ℤ} {g : ℕ} (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) :
    0 < geomQuot A B g := by
  unfold geomQuot
  have hmem : (0 : ℕ) ∈ Finset.range g := Finset.mem_range.mpr hg
  have hterm : 0 < B ^ (g - 1 - 0) * A ^ 0 := mul_pos (pow_pos hB _) (pow_pos hA _)
  have hnonneg : ∀ r ∈ Finset.range g, 0 ≤ B ^ (g - 1 - r) * A ^ r := fun r _ =>
    mul_nonneg (pow_nonneg (le_of_lt hB) _) (pow_nonneg (le_of_lt hA) _)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hmem)

/-- Exact full-denominator state-lattice bijection:
`(A^g - B^g) ∣ P_g(A, B; c)` iff there exist integer block-boundary states `x : Fin g → ℤ`
satisfying `c_r = A * x_{r+1} - B * x_r` for every `r ∈ ℤ / gℤ`. -/
theorem dvd_pow_sub_pow_iff_state_lattice (A B : ℤ) (g : ℕ) (hg : 0 < g)
    (hAB : IsCoprime A B) (hA : 0 < A) (hB : 0 < B) (c : Fin g → ℤ) :
    (A ^ g - B ^ g) ∣ twistedPolyZ A B g c ↔
      ∃ x : Fin g → ℤ, ∀ r : Fin g, c r = A * x (finNext hg r) - B * x r := by
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hq : geomQuot A B g ∣ twistedPolyZ A B g c := by
      refine ⟨(A - B) * x₀, ?_⟩
      rw [hx₀, ← geomQuot_mul_sub]; ring
    obtain ⟨M, y, hy0, hcr⟩ := (dvd_geomQuot_iff_offset_lattice A B g hg hAB (ne_of_gt hA) c).mp hq
    have hQne : geomQuot A B g ≠ 0 := ne_of_gt (geomQuot_pos hA hB hg)
    have hMeq : M = (A - B) * x₀ := by
      have hfun : c = fun r => M + (A * y (finNext hg r) - B * y r) := by
        funext r; rw [hcr r]; ring
      have h1 : twistedPolyZ A B g c = M * geomQuot A B g := by
        rw [hfun, twistedPolyZ_add_const, telescope_twisted_diff, hy0, mul_zero, add_zero]
      have h2 : M * geomQuot A B g = ((A - B) * x₀) * geomQuot A B g := by
        rw [← h1, hx₀, ← geomQuot_mul_sub]; ring
      exact mul_right_cancel₀ hQne h2
    refine ⟨fun r => x₀ + y r, fun r => ?_⟩
    rw [hcr r, hMeq]; ring
  · rintro ⟨x, hx⟩
    have hfun : c = fun r => A * x (finNext hg r) - B * x r := funext hx
    rw [hfun, telescope_twisted_diff]
    exact dvd_mul_right _ _

private lemma exists_exit_and_entry_max {g : ℕ} (hg : 0 < g) (y : Fin g → ℤ)
    (hnc : ∃ r₁ r₂ : Fin g, y r₁ ≠ y r₂) :
    ∃ (ymax : ℤ) (rPos rNeg : Fin g),
      (∀ r : Fin g, y r ≤ ymax) ∧
      y rNeg = ymax ∧ y (finNext hg rNeg) ≤ ymax - 1 ∧
      y rPos ≤ ymax - 1 ∧ y (finNext hg rPos) = ymax := by
  have hne : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, hg⟩, Finset.mem_univ _⟩
  obtain ⟨rmax, _, hmax⟩ := Finset.exists_max_image Finset.univ y hne
  let ymax := y rmax
  have hle : ∀ r : Fin g, y r ≤ ymax := fun r => hmax r (Finset.mem_univ r)
  have hlt_exists : ∃ r₀ : Fin g, y r₀ < ymax := by
    obtain ⟨r₁, r₂, hneq⟩ := hnc
    by_cases h1 : y r₁ = ymax
    · exact ⟨r₂, lt_of_le_of_ne (hle r₂) (fun h2 => hneq (h1.trans h2.symm))⟩
    · exact ⟨r₁, lt_of_le_of_ne (hle r₁) h1⟩
  obtain ⟨r₀, hr₀⟩ := hlt_exists
  let stepN : Fin g → ℕ → Fin g := fun a n => ⟨(a.val + n) % g, Nat.mod_lt _ hg⟩
  have hstep_zero : ∀ a : Fin g, stepN a 0 = a := fun a => by
    ext; simp [stepN, Nat.mod_eq_of_lt a.isLt]
  have hstep_succ : ∀ (a : Fin g) (n : ℕ), stepN a (n + 1) = finNext hg (stepN a n) := by
    intro a n
    ext
    simp only [stepN, finNext, Nat.mod_add_mod, Nat.add_assoc]
  have hexit : ∃ rNeg : Fin g, y rNeg = ymax ∧ y (finNext hg rNeg) ≤ ymax - 1 := by
    let dist := (r₀.val + g - rmax.val) % g
    have hreach : stepN rmax dist = r₀ := by
      ext
      simp only [stepN, dist]
      have h1 : (rmax.val + (r₀.val + g - rmax.val) % g) % g =
          (rmax.val + (r₀.val + g - rmax.val)) % g := Nat.add_mod_mod _ _ _
      rw [h1, show rmax.val + (r₀.val + g - rmax.val) = r₀.val + g by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt r₀.isLt]
    have hwalk : ∀ n : ℕ, y (stepN rmax n) < ymax →
        ∃ k < n, y (stepN rmax k) = ymax ∧ y (stepN rmax (k + 1)) < ymax := by
      intro n
      induction n with
      | zero =>
        rw [hstep_zero]; intro h; exact absurd h (lt_irrefl _)
      | succ n ih =>
        intro hn
        by_cases hprev : y (stepN rmax n) < ymax
        · obtain ⟨k, hkn, hk1, hk2⟩ := ih hprev
          exact ⟨k, Nat.lt_succ_of_lt hkn, hk1, hk2⟩
        · exact ⟨n, Nat.lt_succ_self n, le_antisymm (hle _) (not_lt.mp hprev), hn⟩
    obtain ⟨k, _, hk1, hk2⟩ := hwalk dist (by rw [hreach]; exact hr₀)
    refine ⟨stepN rmax k, hk1, ?_⟩
    rw [← hstep_succ]
    omega
  have hentry : ∃ rPos : Fin g, y rPos ≤ ymax - 1 ∧ y (finNext hg rPos) = ymax := by
    let dist := (rmax.val + g - r₀.val) % g
    have hreach : stepN r₀ dist = rmax := by
      ext
      simp only [stepN, dist]
      have h1 : (r₀.val + (rmax.val + g - r₀.val) % g) % g =
          (r₀.val + (rmax.val + g - r₀.val)) % g := Nat.add_mod_mod _ _ _
      rw [h1, show r₀.val + (rmax.val + g - r₀.val) = rmax.val + g by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt rmax.isLt]
    have hwalk : ∀ n : ℕ, y (stepN r₀ n) = ymax →
        ∃ k < n, y (stepN r₀ k) < ymax ∧ y (stepN r₀ (k + 1)) = ymax := by
      intro n
      induction n with
      | zero =>
        rw [hstep_zero]; intro h; exact absurd h (ne_of_lt hr₀)
      | succ n ih =>
        intro hn
        by_cases hprev : y (stepN r₀ n) = ymax
        · obtain ⟨k, hkn, hk1, hk2⟩ := ih hprev
          exact ⟨k, Nat.lt_succ_of_lt hkn, hk1, hk2⟩
        · exact ⟨n, Nat.lt_succ_self n, lt_of_le_of_ne (hle _) hprev, hn⟩
    obtain ⟨k, _, hk1, hk2⟩ := hwalk dist (by rw [hreach])
    refine ⟨stepN r₀ k, by omega, ?_⟩
    rw [← hstep_succ]; exact hk2
  obtain ⟨rNeg, hrNeg1, hrNeg2⟩ := hexit
  obtain ⟨rPos, hrPos1, hrPos2⟩ := hentry
  exact ⟨ymax, rPos, rNeg, hle, hrNeg1, hrNeg2, hrPos1, hrPos2⟩

/-- **SHARP ALL-`g` RANGE-VS-CYCLOTOMIC OBSTRUCTION THEOREM:**
For any `0 < A, B` with `gcd(A, B) = 1` and ANY `g ≥ 1`, if `Q_g(A, B) ∣ P_g(A, B; c)`
and `c` is NON-PERIODIC (not all block numerators equal), then the block numerators MUST span
at least `A + B`: `∃ rPos rNeg, A + B ≤ c rPos - c rNeg`. -/
theorem sharp_all_g_period_collapse (A B : ℤ) (g : ℕ) (hg : 0 < g)
    (hAB : IsCoprime A B) (hA : 0 < A) (hB : 0 < B) (c : Fin g → ℤ)
    (hdvd : geomQuot A B g ∣ twistedPolyZ A B g c)
    (hnc : ∃ r₁ r₂ : Fin g, c r₁ ≠ c r₂) :
    ∃ rPos rNeg : Fin g, A + B ≤ c rPos - c rNeg := by
  obtain ⟨M, y, _, hcr⟩ := (dvd_geomQuot_iff_offset_lattice A B g hg hAB (ne_of_gt hA) c).mp hdvd
  have hync : ∃ r₁ r₂ : Fin g, y r₁ ≠ y r₂ := by
    by_contra hconst
    push Not at hconst
    obtain ⟨r₁, r₂, hneq⟩ := hnc
    have h1 : c r₁ = M + (A - B) * y r₁ := by
      rw [hcr r₁, hconst (finNext hg r₁) r₁]; ring
    have h2 : c r₂ = M + (A - B) * y r₁ := by
      rw [hcr r₂, hconst (finNext hg r₂) r₁, hconst r₂ r₁]; ring
    exact hneq (h1.trans h2.symm)
  obtain ⟨ymax, rPos, rNeg, _, hrNeg_eq, hrNeg_lt, hrPos_lt, hrPos_eq⟩ :=
    exists_exit_and_entry_max hg y hync
  refine ⟨rPos, rNeg, ?_⟩
  have hc_pos : M + (A - B) * ymax + B ≤ c rPos := by
    rw [hcr rPos, hrPos_eq]
    nlinarith
  have hc_neg : c rNeg ≤ M + (A - B) * ymax - A := by
    rw [hcr rNeg, hrNeg_eq]
    nlinarith
  linarith

/-- Contrapositive form (**Universal Period-Collapse Wall**):
If `Q_g(A, B) ∣ P_g(A, B; c)` and every pair of blocks differs by `< A + B`,
then ALL block numerators are identical (`c r₁ = c r₂` for all `r₁, r₂`). -/
theorem universal_period_collapse_of_narrow_range (A B : ℤ) (g : ℕ) (hg : 0 < g)
    (hAB : IsCoprime A B) (hA : 0 < A) (hB : 0 < B) (c : Fin g → ℤ)
    (hdvd : geomQuot A B g ∣ twistedPolyZ A B g c)
    (hnarrow : ∀ r₁ r₂ : Fin g, c r₁ - c r₂ < A + B) :
    ∀ r₁ r₂ : Fin g, c r₁ = c r₂ := by
  by_contra h
  push Not at h
  obtain ⟨rPos, rNeg, hge⟩ := sharp_all_g_period_collapse A B g hg hAB hA hB c hdvd h
  exact not_lt_of_ge hge (hnarrow rPos rNeg)

/-- Exact sharpness of the `A + B` wall for EVERY `g ≥ 2`:
there exists a non-constant `c : Fin g → ℤ` with `Q_g(A, B) ∣ P_g(A, B; c)` and
`∀ r₁ r₂, c r₁ - c r₂ ≤ A + B` (attained with equality!). -/
theorem period_collapse_bound_sharp (A B : ℤ) (g : ℕ) (hg : 2 ≤ g)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ c : Fin g → ℤ,
      geomQuot A B g ∣ twistedPolyZ A B g c ∧
      (∃ r₁ r₂ : Fin g, c r₁ ≠ c r₂) ∧
      (∀ r₁ r₂ : Fin g, c r₁ - c r₂ ≤ A + B) ∧
      (∃ rPos rNeg : Fin g, c rPos - c rNeg = A + B) := by
  have hgpos : 0 < g := by omega
  let y : Fin g → ℤ := fun r => if r.val = g - 1 then 1 else 0
  let c : Fin g → ℤ := fun r => A * y (finNext hgpos r) - B * y r
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · have hzero : twistedPolyZ A B g c = 0 := by
      have ht := telescope_twisted_diff A B g hgpos y
      have hy0 : y ⟨0, hgpos⟩ = 0 := by
        dsimp [y]; split_ifs with h <;> omega
      rw [hy0, mul_zero] at ht
      exact ht
    rw [hzero]
    exact dvd_zero _
  · refine ⟨⟨g - 2, by omega⟩, ⟨g - 1, by omega⟩, ?_⟩
    have hc1 : c ⟨g - 2, by omega⟩ = A := by
      dsimp [c, y, finNext]
      have h1 : (g - 2 + 1) % g = g - 1 := by
        rw [show g - 2 + 1 = g - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2 : g - 2 ≠ g - 1 := by omega
      simp [h1, h2]
    have hc2 : c ⟨g - 1, by omega⟩ = -B := by
      dsimp [c, y, finNext]
      have h1 : (g - 1 + 1) % g = 0 := by
        rw [show g - 1 + 1 = g by omega, Nat.mod_self]
      have h2 : (0 : ℕ) ≠ g - 1 := by omega
      simp [h1, h2]
    rw [hc1, hc2]; linarith
  · intro r₁ r₂
    have hbounds : ∀ r : Fin g, -B ≤ c r ∧ c r ≤ A := by
      intro r
      dsimp [c, y]
      split_ifs <;> constructor <;> linarith
    have h1 := (hbounds r₁).2
    have h2 := (hbounds r₂).1
    linarith
  · refine ⟨⟨g - 2, by omega⟩, ⟨g - 1, by omega⟩, ?_⟩
    have hc1 : c ⟨g - 2, by omega⟩ = A := by
      dsimp [c, y, finNext]
      have h1 : (g - 2 + 1) % g = g - 1 := by
        rw [show g - 2 + 1 = g - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2 : g - 2 ≠ g - 1 := by omega
      simp [h1, h2]
    have hc2 : c ⟨g - 1, by omega⟩ = -B := by
      dsimp [c, y, finNext]
      have h1 : (g - 1 + 1) % g = 0 := by
        rw [show g - 1 + 1 = g by omega, Nat.mod_self]
      have h2 : (0 : ℕ) ≠ g - 1 := by omega
      simp [h1, h2]
    rw [hc1, hc2]; ring

/-- Unconditional exclusion of ALL non-constant balanced `g`-block solutions to `Q_g ∣ P_g`
(hence ZERO primitive balanced `g`-block cycles for EVERY `g ≥ 2`!) whenever the block width
`(2^(s-k) - 1) * (3^k - 2^k) < 2^s + 3^k`. -/
theorem no_primitive_balanced_cycle_of_narrow_width (k s : ℕ)
    (hwidth : (2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k) < 2 ^ s + 3 ^ k)
    (bs : List (List Bool)) (hg : 0 < bs.length)
    (hlen : ∀ b ∈ bs, b.length = s) (hcnt : ∀ b ∈ bs, b.count true = k)
    (hdvd : geomQuot ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) bs.length ∣ (ghostSum bs.flatten : ℤ)) :
    ∀ r₁ r₂ : Fin bs.length, ghostSum (bs.get r₁) = ghostSum (bs.get r₂) := by
  rw [ghostSum_balanced_blocks k s bs hlen hcnt] at hdvd
  have hAB : IsCoprime ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  have hnarrow : ∀ r₁ r₂ : Fin bs.length,
      (ghostSum (bs.get r₁) : ℤ) - (ghostSum (bs.get r₂) : ℤ) < (2 : ℤ) ^ s + (3 : ℤ) ^ k := by
    intro r₁ r₂
    have hdiff := balanced_block_diff_bound
      (hlen _ (List.get_mem bs r₁)) (hcnt _ (List.get_mem bs r₁))
      (hlen _ (List.get_mem bs r₂)) (hcnt _ (List.get_mem bs r₂))
    have hcast : (((2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k) : ℕ) : ℤ) < (2 : ℤ) ^ s + (3 : ℤ) ^ k := by
      exact_mod_cast hwidth
    linarith
  have heq := universal_period_collapse_of_narrow_range ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) bs.length hg
    hAB (by positivity) (by positivity) (fun r => (ghostSum (bs.get r) : ℤ)) hdvd hnarrow
  intro r₁ r₂
  exact_mod_cast heq r₁ r₂

/-- Concrete all-`g` exclusion corollary for `(k, s) = (2, 4)` (`W = 15 < 25 = 2^4 + 3^2`). -/
theorem no_primitive_balanced_cycle_2_4 (bs : List (List Bool)) (hg : 0 < bs.length)
    (hlen : ∀ b ∈ bs, b.length = 4) (hcnt : ∀ b ∈ bs, b.count true = 2)
    (hdvd : geomQuot ((2 : ℤ) ^ 4) ((3 : ℤ) ^ 2) bs.length ∣ (ghostSum bs.flatten : ℤ)) :
    ∀ r₁ r₂ : Fin bs.length, ghostSum (bs.get r₁) = ghostSum (bs.get r₂) :=
  no_primitive_balanced_cycle_of_narrow_width 2 4 (by decide) bs hg hlen hcnt hdvd

/-- Concrete all-`g` exclusion corollary for `(k, s) = (3, 5)` (`W = 57 < 59 = 2^5 + 3^3`). -/
theorem no_primitive_balanced_cycle_3_5 (bs : List (List Bool)) (hg : 0 < bs.length)
    (hlen : ∀ b ∈ bs, b.length = 5) (hcnt : ∀ b ∈ bs, b.count true = 3)
    (hdvd : geomQuot ((2 : ℤ) ^ 5) ((3 : ℤ) ^ 3) bs.length ∣ (ghostSum bs.flatten : ℤ)) :
    ∀ r₁ r₂ : Fin bs.length, ghostSum (bs.get r₁) = ghostSum (bs.get r₂) :=
  no_primitive_balanced_cycle_of_narrow_width 3 5 (by decide) bs hg hlen hcnt hdvd

/-- **Symbolic Polynomial-Degree Collapse Theorem:**
In `ℤ[X]`, if `F(X) = ∑_{r=0}^{g-1} c_r X^r` is divisible by `Q_g(X) = ∑_{r=0}^{g-1} X^r`,
then `c_0 = c_1 = … = c_{g-1}`. Thus NO symbolic cyclotomic divisibility can cancel all
`d > 1` factors simultaneously without total period collapse. -/
theorem polynomial_divisibility_forces_constant (g : ℕ) (hg : 0 < g) (c : Fin g → ℤ)
    (hdvd : (∑ r ∈ Finset.range g, (Polynomial.X : Polynomial ℤ) ^ r) ∣
      (∑ r : Fin g, Polynomial.C (c r) * (Polynomial.X : Polynomial ℤ) ^ r.val)) :
    ∀ r₁ r₂ : Fin g, c r₁ = c r₂ := by
  let Q : Polynomial ℤ := ∑ r ∈ Finset.range g, Polynomial.X ^ r
  let F : Polynomial ℤ := ∑ r : Fin g, Polynomial.C (c r) * Polynomial.X ^ r.val
  have hQ_coeff : ∀ j : ℕ, Q.coeff j = if j < g then 1 else 0 := by
    intro j
    have hsum : Q.coeff j = ∑ r ∈ Finset.range g, ((Polynomial.X : Polynomial ℤ) ^ r).coeff j := by
      simp [Q]
    rw [hsum]
    by_cases hj : j < g
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_X_pow]
      · intro r _ hne
        simp [Polynomial.coeff_X_pow, Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · simp only [hj, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro r hr
      have hrg : r < g := Finset.mem_range.mp hr
      have : j ≠ r := by omega
      simp [Polynomial.coeff_X_pow, this]
  have hQ_deg : Q.natDegree = g - 1 := by
    apply le_antisymm
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun r hr => ?_)
      have hrg : r < g := Finset.mem_range.mp hr
      rw [Polynomial.natDegree_X_pow]; omega
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff (g - 1)]; simp [show g - 1 < g by omega])
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    rw [hQ_coeff 0] at this
    simp [hg] at this
  have hF_coeff : ∀ r : Fin g, F.coeff r.val = c r := by
    intro r
    have hsum : F.coeff r.val =
        ∑ s : Fin g, (Polynomial.C (c s) * (Polynomial.X : Polynomial ℤ) ^ s.val).coeff r.val := by
      simp [F]
    rw [hsum, Finset.sum_eq_single r]
    · simp [Polynomial.coeff_X_pow]
    · intro s _ hne
      have hne' : r.val ≠ s.val := fun heq => hne (Fin.ext heq.symm)
      simp [Polynomial.coeff_X_pow, hne']
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  have hF_deg : F.natDegree ≤ g - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun r _ => ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le (c r) _) (by rw [Polynomial.natDegree_X_pow]; omega)
  obtain ⟨h, hh⟩ := hdvd
  change F = Q * h at hh
  by_cases hh0 : h = 0
  · rw [hh0, mul_zero] at hh
    intro r₁ r₂
    rw [← hF_coeff r₁, ← hF_coeff r₂, hh, Polynomial.coeff_zero, Polynomial.coeff_zero]
  · have hdeg_mul : F.natDegree = Q.natDegree + h.natDegree := by
      rw [hh, Polynomial.natDegree_mul hQ_ne hh0]
    have hh_deg0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg0] at hh
    intro r₁ r₂
    rw [← hF_coeff r₁, ← hF_coeff r₂, hh]
    simp [hQ_coeff r₁.val, hQ_coeff r₂.val, r₁.isLt, r₂.isLt]

/-- Individual `Φ_3` narrow-band collapse: if `(A^2 + A*B + B^2) ∣ (B*d₁ + A*d₂)` with
`|d₁| < A` and `|d₂| < A` (`0 < B < A`, `gcd(A, B) = 1`), then `d₁ = 0 ∧ d₂ = 0`. -/
theorem phi3_narrow_collapse (A B d₁ d₂ : ℤ) (hAB : IsCoprime A B)
    (hB : 0 < B) (hBA : B < A)
    (hdvd : (A ^ 2 + A * B + B ^ 2) ∣ (B * d₁ + A * d₂))
    (h1 : |d₁| < A) (h2 : |d₂| < A) :
    d₁ = 0 ∧ d₂ = 0 := by
  have hbound : |B * d₁ + A * d₂| < A ^ 2 + A * B + B ^ 2 := by
    have htri : |B * d₁ + A * d₂| ≤ |B * d₁| + |A * d₂| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_pos (lt_trans hB hBA)] at htri
    nlinarith
  have hzero : B * d₁ + A * d₂ = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; exact hq
    · have hqabs : 1 ≤ |q| := Int.one_le_abs hq0
      have hpos : 0 < A ^ 2 + A * B + B ^ 2 := by nlinarith
      have hge : A ^ 2 + A * B + B ^ 2 ≤ |B * d₁ + A * d₂| := by
        rw [hq, abs_mul, abs_of_pos hpos]
        nlinarith
      linarith
  have hAdvd : A ∣ B * d₁ := ⟨-d₂, by linarith⟩
  have hAd1 : A ∣ d₁ := hAB.dvd_of_dvd_mul_left hAdvd
  have hd10 : d₁ = 0 := by
    obtain ⟨t, ht⟩ := hAd1
    by_cases ht0 : t = 0
    · rw [ht0, mul_zero] at ht; exact ht
    · have htabs : 1 ≤ |t| := Int.one_le_abs ht0
      have hge : A ≤ |d₁| := by
        rw [ht, abs_mul, abs_of_pos (lt_trans hB hBA)]
        nlinarith
      linarith
  have hd20 : d₂ = 0 := by
    rw [hd10, mul_zero, zero_add] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (lt_trans hB hBA))
  exact ⟨hd10, hd20⟩

/-- Individual `Φ_4` narrow-band collapse: if `(A^2 + B^2) ∣ (B*t₀ + A*t₁)` with
`|t₀| ≤ B` and `|t₁| ≤ B` (`0 < B < A`, `gcd(A, B) = 1`), then `t₀ = 0 ∧ t₁ = 0`. -/
theorem phi4_narrow_collapse (A B t₀ t₁ : ℤ) (hAB : IsCoprime A B)
    (hB : 0 < B) (hBA : B < A)
    (hdvd : (A ^ 2 + B ^ 2) ∣ (B * t₀ + A * t₁))
    (h0 : |t₀| ≤ B) (h1 : |t₁| ≤ B) :
    t₀ = 0 ∧ t₁ = 0 := by
  have hbound : |B * t₀ + A * t₁| < A ^ 2 + B ^ 2 := by
    have htri : |B * t₀ + A * t₁| ≤ |B * t₀| + |A * t₁| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_pos (lt_trans hB hBA)] at htri
    nlinarith
  have hzero : B * t₀ + A * t₁ = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; exact hq
    · have hqabs : 1 ≤ |q| := Int.one_le_abs hq0
      have hpos : 0 < A ^ 2 + B ^ 2 := by nlinarith
      have hge : A ^ 2 + B ^ 2 ≤ |B * t₀ + A * t₁| := by
        rw [hq, abs_mul, abs_of_pos hpos]
        nlinarith
      linarith
  have hAdvd : A ∣ B * t₀ := ⟨-t₁, by linarith⟩
  have hAt0 : A ∣ t₀ := hAB.dvd_of_dvd_mul_left hAdvd
  have ht00 : t₀ = 0 := by
    obtain ⟨t, ht⟩ := hAt0
    by_cases ht_zero : t = 0
    · rw [ht_zero, mul_zero] at ht; exact ht
    · have htabs : 1 ≤ |t| := Int.one_le_abs ht_zero
      have hge : A ≤ |t₀| := by
        rw [ht, abs_mul, abs_of_pos (lt_trans hB hBA)]
        nlinarith
      linarith
  have ht10 : t₁ = 0 := by
    rw [ht00, mul_zero, zero_add] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (lt_trans hB hBA))
  exact ⟨ht00, ht10⟩

/-- **Bařina Scaling-Invariance Theorem:**
For every composite multiplier `g ≥ 1` and floor `m ≥ 1` (in particular `m = 2^71`),
a composite signature `(g*k, g*s)` clears the Eliahou/Bařina cycle inequality
`m^(g*k) * 2^(g*s) ≤ (3*m + 1)^(g*k)` IF AND ONLY IF the base pair `(k, s)` already does. -/
theorem barina_scaling_invariance (g k s m : ℕ) (hg : 0 < g) :
    m ^ (g * k) * 2 ^ (g * s) ≤ (3 * m + 1) ^ (g * k) ↔
      m ^ k * 2 ^ s ≤ (3 * m + 1) ^ k := by
  have hL : m ^ (g * k) * 2 ^ (g * s) = (m ^ k * 2 ^ s) ^ g := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k g, mul_comm s g]
  have hR : (3 * m + 1) ^ (g * k) = ((3 * m + 1) ^ k) ^ g := by
    rw [← pow_mul, mul_comm k g]
  rw [hL, hR]
  exact Nat.pow_le_pow_iff_left (Nat.ne_of_gt hg)

/-! ## Section 6: Verified Non-Periodic Witnesses, Control Calibrations & Bařina-Clearing Primes -/

/-- At `(k = 3, s = 5)` (`D_1 = 2^5 - 3^3 = 5`), NO single `(3, 5)` block has `5 ∣ ghostSum b`
(so periodic words CANNOT cancel `D_1 = 5`), YET the non-periodic 2-block concatenation
`b₀ ++ b₁` cancels 100% of `D_1 = 5` while achieving exact minimal period `10`. -/
theorem witness_3_5_nonperiodic_d1_vs_periodic_impossibility :
    let b₀ : List Bool := [true, true, true, false, false]
    let b₁ : List Bool := [true, true, false, false, true]
    b₀.length = 5 ∧ b₀.count true = 3 ∧
    b₁.length = 5 ∧ b₁.count true = 3 ∧
    ghostSum b₀ = 19 ∧ ghostSum b₁ = 31 ∧
    (5 : ℕ) ∣ (ghostSum b₀ + ghostSum b₁) ∧
    (5 : ℕ) ∣ ghostSum (b₀ ++ b₁) ∧
    Function.minimalPeriod (ghostStep (2 ^ 10 - 3 ^ 6)) (ghostSum (b₀ ++ b₁)) = 10 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hprim : ∀ t : ℕ, 0 < t → t < ([true, true, true, false, false] ++ [true, true, false, false, true]).length →
      ([true, true, true, false, false] ++ [true, true, false, false, true]).rotate t ≠
        ([true, true, true, false, false] ++ [true, true, false, false, true]) := by
    intro t ht hlt
    have : t < 10 := by simpa using hlt
    interval_cases t <;> decide
  exact ghost_orbit_minimal_period_eq_length _ (by decide) hprim

/-- Exhaustive proof that NO single `(3, 5)` block has `5 ∣ ghostSum b` (periodic impossibility). -/
theorem witness_3_5_no_periodic_d1 :
    ∀ b ∈ ([
      [true, true, true, false, false],
      [true, true, false, true, false],
      [true, true, false, false, true],
      [true, false, true, true, false],
      [true, false, true, false, true],
      [true, false, false, true, true],
      [false, true, true, true, false],
      [false, true, true, false, true],
      [false, true, false, true, true],
      [false, false, true, true, true]
    ] : List (List Bool)), b.length = 5 ∧ b.count true = 3 ∧ ¬ ((5 : ℕ) ∣ ghostSum b) := by
  decide

/-- Concrete verified `(k = 5, s = 8, g = 6)` strictly primitive non-periodic witness cancelling
100% of `Φ_1 * Φ_2 * Φ_3 = (2^8 - 3^5)(2^8 + 3^5)(2^16 + 2^8*3^5 + 3^10)` (`31/47` bits = `65.95%`
of `D = 2^48 - 3^30`) with all 6 blocks distinct and exact minimal period `48` (zero period collapse). -/
theorem witness_5_8_g6_phi1_phi2_phi3 :
    let b0 : List Bool := [false, true, true, true, true, true, false, false]
    let b1 : List Bool := [true, true, false, true, false, true, false, true]
    let b2 : List Bool := [true, true, false, false, true, true, false, true]
    let b3 : List Bool := [false, true, true, true, false, true, false, true]
    let b4 : List Bool := [true, false, true, false, true, true, false, true]
    let b5 : List Bool := [true, false, true, true, false, true, false, true]
    let bs : List (List Bool) := [b0, b1, b2, b3, b4, b5]
    (∀ x ∈ bs, x.length = 8 ∧ x.count true = 5) ∧
    bs.map ghostSum = [422, 431, 503, 566, 557, 485] ∧
    ((2 : ℤ) ^ 8 - 3 ^ 5) ∣ (ghostSum bs.flatten : ℤ) ∧
    ((2 : ℤ) ^ 8 + 3 ^ 5) ∣ (ghostSum bs.flatten : ℤ) ∧
    (((2 : ℤ) ^ 8) ^ 2 + (2 : ℤ) ^ 8 * 3 ^ 5 + ((3 : ℤ) ^ 5) ^ 2) ∣ (ghostSum bs.flatten : ℤ) ∧
    Function.minimalPeriod (ghostStep (2 ^ 48 - 3 ^ 30)) (ghostSum bs.flatten) = 48 := by
  dsimp only
  let b0 : List Bool := [false, true, true, true, true, true, false, false]
  let b1 : List Bool := [true, true, false, true, false, true, false, true]
  let b2 : List Bool := [true, true, false, false, true, true, false, true]
  let b3 : List Bool := [false, true, true, true, false, true, false, true]
  let b4 : List Bool := [true, false, true, false, true, true, false, true]
  let b5 : List Bool := [true, false, true, true, false, true, false, true]
  let bs : List (List Bool) := [b0, b1, b2, b3, b4, b5]
  have hlen : ∀ x ∈ bs, x.length = 8 := by decide
  have hcnt : ∀ x ∈ bs, x.count true = 5 := by decide
  have hmap : bs.map ghostSum = [422, 431, 503, 566, 557, 485] := by decide
  have hflat := ghostSum_balanced_blocks 5 8 bs hlen hcnt
  have hpoly : twistedPolyZ ((2 : ℤ) ^ 8) ((3 : ℤ) ^ 5) bs.length (fun r => (ghostSum (bs.get r) : ℤ)) =
      twistedPolyZ 256 243 6 ![422, 431, 503, 566, 557, 485] := by
    unfold twistedPolyZ
    simp only [bs, b0, b1, b2, b3, b4, b5, List.length_cons, List.length_nil]
    decide
  rw [hpoly] at hflat
  have hAB : IsCoprime (256 : ℤ) 243 := by
    have h := (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow (m := 8) (n := 5)
    simpa using h
  have hd1 : ((2 : ℤ) ^ 8 - 3 ^ 5) ∣ twistedPolyZ 256 243 6 ![422, 431, 503, 566, 557, 485] := by
    rw [show ((2 : ℤ) ^ 8 - 3 ^ 5) = 256 - 243 by norm_num,
      sub_dvd_twistedPolyZ_iff 256 243 6 (by decide) hAB]
    refine ⟨228, ?_⟩
    simp [Fin.sum_univ_six]
  have hd2 : ((2 : ℤ) ^ 8 + 3 ^ 5) ∣ twistedPolyZ 256 243 6 ![422, 431, 503, 566, 557, 485] := by
    rw [show ((2 : ℤ) ^ 8 + 3 ^ 5) = 256 + 243 by norm_num,
      add_dvd_twistedPolyZ_iff 256 243 3 (by decide) hAB]
    have halt : (∑ r : Fin 6, (-1 : ℤ) ^ r.val * (![422, 431, 503, 566, 557, 485] : Fin 6 → ℤ) r) = 0 := by
      simp [Fin.sum_univ_six]
    rw [halt]
    exact dvd_zero _
  have hd3 : (((2 : ℤ) ^ 8) ^ 2 + (2 : ℤ) ^ 8 * 3 ^ 5 + ((3 : ℤ) ^ 5) ^ 2) ∣
      twistedPolyZ 256 243 6 ![422, 431, 503, 566, 557, 485] := by
    refine ⟨(twistedPolyZ 256 243 6 ![422, 431, 503, 566, 557, 485]) / (256 ^ 2 + 256 * 243 + 243 ^ 2), ?_⟩
    norm_num [twistedPolyZ, Fin.sum_univ_six]
  have haper : ∀ m : ℕ, 0 < m → m < 6 → m ∣ 6 → (bs.map ghostSum).rotate m ≠ bs.map ghostSum := by
    intro m hm hlt _
    rw [hmap]
    interval_cases m <;> decide
  have hprim := strict_primitivity_of_aperiodic_blocks 5 8 6 (by decide) (by decide) (by decide)
    bs (by decide) hlen hcnt haper
  have hfl : bs.flatten.length = 48 := by decide
  have hfc : bs.flatten.count true = 30 := by decide
  have hmp := ghost_orbit_minimal_period_eq_length bs.flatten (by rw [hfl, hfc]; decide)
    (fun t ht hlt => hprim t ht (by rwa [hfl] at hlt))
  rw [hfl, hfc] at hmp
  refine ⟨by decide, hmap, hflat ▸ hd1, hflat ▸ hd2, hflat ▸ hd3, hmp⟩

/-- Concrete control-map composite block-CRT calibration on `3n + 7` (`(k=1, s=2, g=2)`, `min = 5`)
and `3n + 25` (`(k=1, s=2, g=4)`, `min = 17`): genuine non-periodic composite integer cycles! -/
theorem control_calibration_composite_block_crt :
    let A : ℤ := 2 ^ 2
    let B : ℤ := 3 ^ 1
    (A ^ 2 - B ^ 2) * 11 = 7 * twistedPolyZ A B 2 ![1, 2] ∧
    (A ^ 4 - B ^ 4) * 38 = 25 * twistedPolyZ A B 4 ![2, 1, 1, 2] := by
  decide

/-- Concrete 41-bit base-factor cancellation witness at `(k = 29, s = 46)` (`D_1 = 2^46 - 3^29 =
1,738,366,812,781`, 41 bits) lifted to strictly non-periodic `g = 8` (`Φ_1 * Φ_2`). -/
theorem witness_29_46_41bit_d1_cancellation :
    let A : ℤ := (2 : ℤ) ^ 46
    let B : ℤ := (3 : ℤ) ^ 29
    let c0 : ℤ := 935802033187502
    let c1 : ℤ := 2330583228872255
    let c2 : ℤ := 465370994128253
    let c3 : ℤ := 558533037755498
    A - B = 1738366812781 ∧
    (A - B) ∣ (c0 + c1 + c2 + c3) ∧
    (A - B) ∣ twistedPolyZ A B 4 ![c0, c1, c2, c3] ∧
    (A - B) ∣ twistedPolyZ A B 8 ![c0, c0, c1, c1, c2, c2, c3, c3] ∧
    (A + B) ∣ twistedPolyZ A B 8 ![c0, c0, c1, c1, c2, c2, c3, c3] := by
  dsimp only
  have hD1 : (2 : ℤ) ^ 46 - (3 : ℤ) ^ 29 = 1738366812781 := by norm_num
  have hsum : (1738366812781 : ℤ) ∣ (935802033187502 + 2330583228872255 + 465370994128253 + 558533037755498) := by
    exact ⟨2468, by norm_num⟩
  have hAB : IsCoprime ((2 : ℤ) ^ 46) ((3 : ℤ) ^ 29) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  refine ⟨hD1, ?_, ?_, ?_, ?_⟩
  · rwa [hD1]
  · rw [sub_dvd_twistedPolyZ_iff _ _ 4 (by decide) hAB]
    rw [hD1]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact hsum
  · rw [sub_dvd_twistedPolyZ_iff _ _ 8 (by decide) hAB]
    rw [hD1]
    have hsum8 : (∑ r : Fin 8, (![935802033187502, 935802033187502, 2330583228872255,
        2330583228872255, 465370994128253, 465370994128253, 558533037755498,
        558533037755498] : Fin 8 → ℤ) r) = 2 * (935802033187502 + 2330583228872255 +
        465370994128253 + 558533037755498) := by
      simp [Fin.sum_univ_eight]
    rw [hsum8]
    exact dvd_mul_of_dvd_right hsum 2
  · rw [add_dvd_twistedPolyZ_iff _ _ 4 (by decide) hAB]
    have halt : (∑ r : Fin 8, (-1 : ℤ) ^ r.val * (![935802033187502, 935802033187502,
        2330583228872255, 2330583228872255, 465370994128253, 465370994128253,
        558533037755498, 558533037755498] : Fin 8 → ℤ) r) = 0 := by
      simp [Fin.sum_univ_eight]
    rw [halt]
    exact dvd_zero _

/-- Verified modular Cunningham and `3`-Aurifeuillean prime factorizations at the Bařina-clearing
(`x_min ≥ 2^71`) `n = 27` convergent `(k = 11571718688839, s = 18340740190704)`:
- All 4 primes `23, 563, 1907, 18661` divide `D_1 = 2^s - 3^k` (product `460,809,938,123`),
- `61, 787, 2389` divide `Φ_2 = 2^s + 3^k`, `13` divides `Φ_3`,
- `7, 79` divide the `3`-Aurifeuillean factor `L_6 = 2^s + 3^k - 2^(s/2) * 3^((k+1)/2)`,
- `691` divides the complementary `3`-Aurifeuillean factor `M_6 = 2^s + 3^k + 2^(s/2) * 3^((k+1)/2)`. -/
theorem barina_n27_cunningham_and_aurifeuillean_primes :
    let k : ℕ := 11571718688839
    let s : ℕ := 18340740190704
    (∀ p ∈ ([23, 563, 1907, 18661] : List ℕ), Nat.powMod 2 s p = Nat.powMod 3 k p) ∧
    (∀ p ∈ ([61, 787, 2389] : List ℕ), (Nat.powMod 2 s p + Nat.powMod 3 k p) % p = 0) ∧
    ((Nat.powMod 2 s 13 * Nat.powMod 2 s 13 + Nat.powMod 2 s 13 * Nat.powMod 3 k 13 +
      Nat.powMod 3 k 13 * Nat.powMod 3 k 13) % 13 = 0) ∧
    (∀ p ∈ ([7, 79] : List ℕ),
      (Nat.powMod 2 s p + Nat.powMod 3 k p + p -
        (Nat.powMod 2 (s / 2) p * Nat.powMod 3 ((k + 1) / 2) p) % p) % p = 0) ∧
    ((Nat.powMod 2 s 691 + Nat.powMod 3 k 691 +
      (Nat.powMod 2 (s / 2) 691 * Nat.powMod 3 ((k + 1) / 2) 691) % 691) % 691 = 0) := by
  decide +kernel

end Collatz.Wave11E

#print axioms Collatz.Wave11E.ghostSum_append
#print axioms Collatz.Wave11E.balanced_blocks_length
#print axioms Collatz.Wave11E.balanced_blocks_count
#print axioms Collatz.Wave11E.ghostSum_balanced_blocks
#print axioms Collatz.Wave11E.ghostSum_lower_bound
#print axioms Collatz.Wave11E.ghostSum_upper_bound
#print axioms Collatz.Wave11E.balanced_block_diff_bound
#print axioms Collatz.Wave11E.homCyclotomic_prod
#print axioms Collatz.Wave11E.geomQuot_mul_sub
#print axioms Collatz.Wave11E.homCyclotomic_one
#print axioms Collatz.Wave11E.homCyclotomic_two
#print axioms Collatz.Wave11E.homCyclotomic_three
#print axioms Collatz.Wave11E.homCyclotomic_four
#print axioms Collatz.Wave11E.homCyclotomic_six
#print axioms Collatz.Wave11E.geomQuot_eq_prod_cyclotomic
#print axioms Collatz.Wave11E.aurifeuillean_two
#print axioms Collatz.Wave11E.aurifeuillean_three
#print axioms Collatz.Wave11E.aurifeuillean_six
#print axioms Collatz.Wave11E.isCoprime_sub_left
#print axioms Collatz.Wave11E.isCoprime_add_left
#print axioms Collatz.Wave11E.coprime_two_pow_sub_add_three_pow
#print axioms Collatz.Wave11E.geomQuot_mod_sub
#print axioms Collatz.Wave11E.coprime_sub_geomQuot_of_coprime
#print axioms Collatz.Wave11E.twistedPolyZ_mod_sub
#print axioms Collatz.Wave11E.sub_dvd_twistedPolyZ_iff
#print axioms Collatz.Wave11E.add_dvd_twistedPolyZ_iff
#print axioms Collatz.Wave11E.crt_split_two
#print axioms Collatz.Wave11E.crt_split_general
#print axioms Collatz.Wave11E.phi3_dvd_twistedPolyZ_iff
#print axioms Collatz.Wave11E.phi4_dvd_twistedPolyZ_iff
#print axioms Collatz.Wave11E.phi6_dvd_twistedPolyZ_iff
#print axioms Collatz.Wave11E.half_repeat_symbolic_factor
#print axioms Collatz.Wave11E.half_repeat_cancels_base_and_cyclotomics
#print axioms Collatz.Wave11E.balanced_block_period_multiple
#print axioms Collatz.Wave11E.strict_primitivity_of_aperiodic_blocks
#print axioms Collatz.Wave11E.ghost_orbit_minimal_period_eq_length
#print axioms Collatz.Wave11E.dvd_geomQuot_iff_offset_lattice
#print axioms Collatz.Wave11E.geomQuot_pos
#print axioms Collatz.Wave11E.dvd_pow_sub_pow_iff_state_lattice
#print axioms Collatz.Wave11E.sharp_all_g_period_collapse
#print axioms Collatz.Wave11E.universal_period_collapse_of_narrow_range
#print axioms Collatz.Wave11E.period_collapse_bound_sharp
#print axioms Collatz.Wave11E.no_primitive_balanced_cycle_of_narrow_width
#print axioms Collatz.Wave11E.no_primitive_balanced_cycle_2_4
#print axioms Collatz.Wave11E.no_primitive_balanced_cycle_3_5
#print axioms Collatz.Wave11E.polynomial_divisibility_forces_constant
#print axioms Collatz.Wave11E.phi3_narrow_collapse
#print axioms Collatz.Wave11E.phi4_narrow_collapse
#print axioms Collatz.Wave11E.barina_scaling_invariance
#print axioms Collatz.Wave11E.witness_3_5_nonperiodic_d1_vs_periodic_impossibility
#print axioms Collatz.Wave11E.witness_3_5_no_periodic_d1
#print axioms Collatz.Wave11E.witness_5_8_g6_phi1_phi2_phi3
#print axioms Collatz.Wave11E.control_calibration_composite_block_crt
#print axioms Collatz.Wave11E.witness_29_46_41bit_d1_cancellation
#print axioms Collatz.Wave11E.barina_n27_cunningham_and_aurifeuillean_primes
