import Collatz.Statement
import Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
import Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
import Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Rotate
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-!
# Wave 41B — Cyclotomic Resultant Classification, Primorial `D^{1 - o(1)}` Cancellation (Test 26), & Genuine Ordered Reflection + Rotation-2 Separation (Test 27)

This module kernel-verifies three global theorems on all-`K` reduced cycle denominators
`redDenom 3 a = D / gcd(D, Q(a))` and ordered word-recursion invariants, building directly
on Wave 36, Wave 39B, and Wave 40B with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and strictly targeted imports.
-/

namespace Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection

open Collatz
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
open Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
open Filter Polynomial
open scoped BigOperators

/-! ## Section 0 — Homogenized Polynomial Evaluation & Cyclotomic Infrastructure -/

section HomogenizationAndCyclotomic

private lemma prod_le_prod_nonneg {ι α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] {s : Finset ι} {f g : ι → α}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

private lemma coeff_finset_sum_41b {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.coeff_add, ih]

/-- Homogenized evaluation `V^d · p(U / V) = ∑_{k=0}^d p_k U^k V^{d - k} ∈ ℤ`. -/
def homogEval (p : ℤ[X]) (d : ℕ) (U V : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (d + 1), p.coeff k * U ^ k * V ^ (d - k)

/-- Homogenized `d`-th cyclotomic value `Φ_d(U, V) = V^{φ(d)} Φ_d(U / V) ∈ ℤ`. -/
noncomputable def homogCyclo (d : ℕ) (U V : ℤ) : ℤ :=
  homogEval (Polynomial.cyclotomic d ℤ) (Nat.totient d) U V

lemma homogEval_add (p q : ℤ[X]) (d : ℕ) (U V : ℤ) :
    homogEval (p + q) d U V = homogEval p d U V + homogEval q d U V := by
  unfold homogEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add]; ring

lemma homogEval_C (a : ℤ) (d : ℕ) (U V : ℤ) :
    homogEval (Polynomial.C a) d U V = a * V ^ d := by
  unfold homogEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [Polynomial.coeff_C_of_ne_zero hk, zero_mul, zero_mul]
  · simp

lemma homogEval_eq_pow_mul_eval_div {K : Type*} [Field K]
    (p : ℤ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (U V : ℤ) (hV : (V : K) ≠ 0) :
    ((homogEval p d U V : ℤ) : K) =
      (V : K) ^ d * Polynomial.eval ((U : K) / (V : K)) (p.map (Int.castRingHom K)) := by
  unfold homogEval
  rw [Polynomial.eval_eq_sum_range' (n := d + 1)]
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [Polynomial.coeff_map, eq_intCast, div_pow]
    have hVpow : (V : K) ^ k ≠ 0 := pow_ne_zero k hV
    have hsplit : (V : K) ^ d = (V : K) ^ (d - k) * (V : K) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    field_simp [hVpow]
  · exact lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hp)

lemma homogEval_mul (p q : ℤ[X]) (d₁ d₂ : ℕ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (U V : ℤ) :
    homogEval (p * q) (d₁ + d₂) U V = homogEval p d₁ U V * homogEval q d₂ U V := by
  by_cases hV : V = 0
  · subst hV
    unfold homogEval
    have h1 : ∀ (f : ℤ[X]) (m : ℕ),
        ∑ k ∈ Finset.range (m + 1), f.coeff k * U ^ k * (0 : ℤ) ^ (m - k) =
          f.coeff m * U ^ m := by
      intro f m
      rw [Finset.sum_eq_single m]
      · simp
      · intro k hk hne
        have hk' := Finset.mem_range.mp hk
        have hpos : m - k ≠ 0 := by omega
        simp [zero_pow hpos]
      · simp
    rw [h1, h1, h1]
    have hcoeff : (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
      · rintro ⟨a, b⟩ hab hne
        have hadd : a + b = d₁ + d₂ := by simpa using hab
        have hgt : d₁ < a ∨ d₂ < b := by
          by_contra h
          push Not at h
          have : a = d₁ ∧ b = d₂ := by omega
          exact hne (Prod.ext this.1 this.2)
        rcases hgt with ha | hb
        · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
        · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
      · simp
    rw [hcoeff, pow_add]; ring
  · have hVQ : (V : ℚ) ≠ 0 := by exact_mod_cast hV
    have hpq : (p * q).natDegree ≤ d₁ + d₂ :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hp hq)
    have hQ : ((homogEval (p * q) (d₁ + d₂) U V : ℤ) : ℚ) =
        ((homogEval p d₁ U V * homogEval q d₂ U V : ℤ) : ℚ) := by
      rw [homogEval_eq_pow_mul_eval_div (p * q) (d₁ + d₂) hpq U V hVQ,
        Int.cast_mul,
        homogEval_eq_pow_mul_eval_div p d₁ hp U V hVQ,
        homogEval_eq_pow_mul_eval_div q d₂ hq U V hVQ,
        Polynomial.map_mul, Polynomial.eval_mul, pow_add]
      ring
    exact_mod_cast hQ

lemma homogEval_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (deg : ι → ℕ)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ deg i) (U V : ℤ) :
    homogEval (∏ i ∈ s, f i) (∑ i ∈ s, deg i) U V =
      ∏ i ∈ s, homogEval (f i) (deg i) U V := by
  classical
  induction s using Finset.induction with
  | empty => simp [homogEval]
  | @insert a s has ih =>
    have hdeg_s : ∀ i ∈ s, (f i).natDegree ≤ deg i :=
      fun i hi => hdeg i (Finset.mem_insert_of_mem hi)
    have hdeg_prod : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, deg i :=
      le_trans (Polynomial.natDegree_prod_le s f) (Finset.sum_le_sum hdeg_s)
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.prod_insert has,
      homogEval_mul (f a) (∏ i ∈ s, f i) (deg a) (∑ i ∈ s, deg i)
        (hdeg a (Finset.mem_insert_self a s)) hdeg_prod U V,
      ih hdeg_s]

lemma homogEval_geom_sum {r : ℕ} (hr : 1 ≤ r) (U V : ℕ) :
    homogEval (∑ i ∈ Finset.range r, (Polynomial.X : ℤ[X]) ^ i) (r - 1) (U : ℤ) (V : ℤ) =
      (lucasQuot U V r : ℤ) := by
  unfold homogEval lucasQuot
  rw [Nat.sub_add_cancel hr]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hc : (∑ i ∈ Finset.range r, (Polynomial.X : ℤ[X]) ^ i).coeff k = 1 := by
    rw [coeff_finset_sum_41b]
    simp [Polynomial.coeff_X_pow, hk']
  rw [hc, one_mul]

lemma homogEval_X_pow_sub_one {r : ℕ} (hr : 1 ≤ r) (U V : ℤ) :
    homogEval (Polynomial.X ^ r - 1) r U V = U ^ r - V ^ r := by
  unfold homogEval
  rw [Finset.sum_range_succ]
  have hlast : (Polynomial.X ^ r - 1 : ℤ[X]).coeff r * U ^ r * V ^ (r - r) = U ^ r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hr0 : r ≠ 0 := by omega
    simp [hr0]
  have hfirst : ∑ k ∈ Finset.range r, (Polynomial.X ^ r - 1 : ℤ[X]).coeff k * U ^ k * V ^ (r - k) =
      -V ^ r := by
    rw [Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      have hr0 : 0 ≠ r := by omega
      simp [hr0]
    · intro k hk hne
      have hk' := Finset.mem_range.mp hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      have hkr : k ≠ r := by omega
      simp [hkr, hne]
    · intro h0
      exfalso
      exact h0 (Finset.mem_range.mpr (by omega))
  rw [hlast, hfirst]
  ring

private lemma monic_dvd_int_of_dvd_rat {f g : ℤ[X]} (hf : f.Monic)
    (hdvd : f.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ)) : f ∣ g := by
  have hdiv : g %ₘ f + f * (g /ₘ f) = g := Polynomial.modByMonic_add_div g f
  set rem := g %ₘ f with hrem_def
  have hrem_dvd : f.map (Int.castRingHom ℚ) ∣ rem.map (Int.castRingHom ℚ) := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul] at hmap
    have heq : rem.map (Int.castRingHom ℚ) =
        g.map (Int.castRingHom ℚ) - f.map (Int.castRingHom ℚ) * (g /ₘ f).map (Int.castRingHom ℚ) := by
      linear_combination hmap
    rw [heq]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hrem0 : rem.map (Int.castRingHom ℚ) = 0 := by
    by_contra hne
    have hle : (f.map (Int.castRingHom ℚ)).degree ≤ (rem.map (Int.castRingHom ℚ)).degree :=
      Polynomial.degree_le_of_dvd hrem_dvd hne
    have hdeg_f : (f.map (Int.castRingHom ℚ)).degree = f.degree :=
      hf.degree_map (Int.castRingHom ℚ)
    have hdeg_rem : (rem.map (Int.castRingHom ℚ)).degree ≤ rem.degree :=
      Polynomial.degree_map_le
    have hlt : rem.degree < f.degree := by
      rcases eq_or_ne f 1 with rfl | hf1
      · simp [rem] at hne
      · exact Polynomial.degree_modByMonic_lt g hf
    exact not_lt_of_ge (le_trans (hdeg_f ▸ hle) hdeg_rem) hlt
  have hrem_int : rem = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simpa using hrem0
  have hdiv' : rem + f * (g /ₘ f) = g := hdiv
  rw [hrem_int, zero_add] at hdiv'
  exact ⟨g /ₘ f, hdiv'.symm⟩

private lemma cyclotomic_dvd_int_iff_eval_zero {d : ℕ} (hd : 0 < d) (g : ℤ[X])
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    Polynomial.cyclotomic d ℤ ∣ g ↔ Polynomial.eval ζ (g.map (Int.castRingHom ℂ)) = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_cyclotomic]
    have hroot : (Polynomial.cyclotomic d ℂ).IsRoot ζ :=
      (Polynomial.isRoot_cyclotomic_iff_charZero hd).mpr hζ
    rw [hroot.eq_zero, zero_mul]
  · intro heval
    have hmin : Polynomial.cyclotomic d ℚ = minpoly ℚ ζ :=
      Polynomial.cyclotomic_eq_minpoly_rat hζ hd
    have haeval : Polynomial.aeval ζ (g.map (Int.castRingHom ℚ)) = 0 := by
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact heval
    have hdvdQ : minpoly ℚ ζ ∣ g.map (Int.castRingHom ℚ) := minpoly.dvd ℚ ζ haeval
    rw [← hmin] at hdvdQ
    have hmap : (Polynomial.cyclotomic d ℤ).map (Int.castRingHom ℚ) = Polynomial.cyclotomic d ℚ :=
      Polynomial.map_cyclotomic d (Int.castRingHom ℚ)
    exact monic_dvd_int_of_dvd_rat (Polynomial.cyclotomic.monic d ℤ) (hmap.symm ▸ hdvdQ)

lemma homogCyclo_pos {d : ℕ} (_hd : 1 < d) {U V : ℤ} (hV : 0 < V) (hVU : V < U) :
    0 < homogCyclo d U V := by
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hUR : (V : ℝ) < (U : ℝ) := by exact_mod_cast hVU
  have hdiv : (1 : ℝ) < (U : ℝ) / (V : ℝ) := (one_lt_div hVR).mpr hUR
  have hdeg : (Polynomial.cyclotomic d ℤ).natDegree ≤ Nat.totient d :=
    (Polynomial.natDegree_cyclotomic d ℤ).le
  have hR : ((homogCyclo d U V : ℤ) : ℝ) =
      (V : ℝ) ^ Nat.totient d * Polynomial.eval ((U : ℝ) / (V : ℝ)) (Polynomial.cyclotomic d ℝ) := by
    unfold homogCyclo
    rw [homogEval_eq_pow_mul_eval_div _ _ hdeg U V hVR.ne', Polynomial.map_cyclotomic]
  have hpos : (0 : ℝ) < ((homogCyclo d U V : ℤ) : ℝ) := by
    rw [hR]
    exact mul_pos (pow_pos hVR _) (Polynomial.cyclotomic_pos' d hdiv)
  exact_mod_cast hpos

lemma homogCyclo_ge_pow {d : ℕ} (hd : 1 < d) {U V : ℤ} (hV : 0 < V) (hVU : V < U) :
    V ^ Nat.totient d ≤ homogCyclo d U V := by
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hVC : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hUR : (V : ℝ) < (U : ℝ) := by exact_mod_cast hVU
  have hx1 : (1 : ℝ) < (U : ℝ) / (V : ℝ) := (one_lt_div hVR).mpr hUR
  set x : ℝ := (U : ℝ) / (V : ℝ) with hx_def
  have hdeg : (Polynomial.cyclotomic d ℤ).natDegree ≤ Nat.totient d :=
    (Polynomial.natDegree_cyclotomic d ℤ).le
  have hC : ((homogCyclo d U V : ℤ) : ℂ) =
      (V : ℂ) ^ Nat.totient d * Polynomial.eval (x : ℂ) (Polynomial.cyclotomic d ℂ) := by
    unfold homogCyclo
    rw [homogEval_eq_pow_mul_eval_div _ _ hdeg U V hVC, Polynomial.map_cyclotomic]
    congr 2
    simp [x]
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d (by omega)
  have hprod : Polynomial.cyclotomic d ℂ =
      ∏ ζ ∈ primitiveRoots d ℂ, (Polynomial.X - Polynomial.C ζ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim
  have hnorm_ge : ‖Polynomial.eval (1 : ℂ) (Polynomial.cyclotomic d ℂ)‖ ≤
      ‖Polynomial.eval (x : ℂ) (Polynomial.cyclotomic d ℂ)‖ := by
    rw [hprod, Polynomial.eval_prod, Polynomial.eval_prod, norm_prod, norm_prod]
    exact prod_le_prod_nonneg (fun _ _ => norm_nonneg _) fun ζ hζ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hζp : IsPrimitiveRoot ζ d := (mem_primitiveRoots (by omega)).mp hζ
      have hζnorm : ‖ζ‖ = 1 := hζp.norm'_eq_one (by omega)
      have hre : ζ.re ≤ 1 := by
        calc ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
          _ = 1 := hζnorm
      have hsq : ‖(1 : ℂ) - ζ‖ ^ 2 ≤ ‖(x : ℂ) - ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_mul_neg]
        nlinarith
      have hnn1 : 0 ≤ ‖(1 : ℂ) - ζ‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖(x : ℂ) - ζ‖ := norm_nonneg _
      nlinarith
  have heval1_ge : (1 : ℝ) ≤ ‖Polynomial.eval (1 : ℂ) (Polynomial.cyclotomic d ℂ)‖ := by
    have hnn : 0 ≤ Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic d ℤ) :=
      Polynomial.cyclotomic_nonneg d (le_refl 1)
    have hcast : Polynomial.eval (1 : ℂ) (Polynomial.cyclotomic d ℂ) =
        ((Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic d ℤ) : ℤ) : ℂ) := by
      rw [← Polynomial.map_cyclotomic d (Int.castRingHom ℂ),
        show (1 : ℂ) = Int.castRingHom ℂ 1 from (map_one _).symm,
        Polynomial.eval_map_apply]
      rfl
    have hne : Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic d ℤ) ≠ 0 := by
      intro h0
      have h0C : Polynomial.eval (1 : ℂ) (Polynomial.cyclotomic d ℂ) = 0 := by
        rw [hcast, h0, Int.cast_zero]
      have hroot : (Polynomial.cyclotomic d ℂ).IsRoot 1 := h0C
      have hprim1 : IsPrimitiveRoot (1 : ℂ) d :=
        (Polynomial.isRoot_cyclotomic_iff_charZero (by omega)).mp hroot
      have hd1 : d = 1 := hprim1.unique IsPrimitiveRoot.one
      omega
    have h1Z : (1 : ℤ) ≤ Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic d ℤ) := by omega
    rw [hcast, Complex.norm_intCast]
    have h1R : (1 : ℝ) ≤ ((Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic d ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1Z
    rw [abs_of_nonneg (by linarith)]
    exact h1R
  have hpos := homogCyclo_pos hd hV hVU
  have hR_le : (V : ℝ) ^ Nat.totient d ≤ ((homogCyclo d U V : ℤ) : ℝ) := by
    have hnormC : ‖((homogCyclo d U V : ℤ) : ℂ)‖ = ((homogCyclo d U V : ℤ) : ℝ) := by
      rw [Complex.norm_intCast, abs_of_pos (by exact_mod_cast hpos)]
    rw [← hnormC, hC, norm_mul, norm_pow, Complex.norm_intCast, abs_of_pos hVR]
    calc (V : ℝ) ^ Nat.totient d = (V : ℝ) ^ Nat.totient d * 1 := (mul_one _).symm
      _ ≤ (V : ℝ) ^ Nat.totient d * ‖Polynomial.eval (x : ℂ) (Polynomial.cyclotomic d ℂ)‖ :=
        mul_le_mul_of_nonneg_left (le_trans heval1_ge hnorm_ge) (by positivity)
  exact_mod_cast hR_le

lemma homogCyclo_le_add_pow {d : ℕ} (_hd : 1 < d) {U V : ℤ} (hV : 0 < V) (hVU : V < U) :
    homogCyclo d U V ≤ (U + V) ^ Nat.totient d := by
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hUR : (V : ℝ) < (U : ℝ) := by exact_mod_cast hVU
  have hx1 : (1 : ℝ) < (U : ℝ) / (V : ℝ) := (one_lt_div hVR).mpr hUR
  have hdeg : (Polynomial.cyclotomic d ℤ).natDegree ≤ Nat.totient d :=
    (Polynomial.natDegree_cyclotomic d ℤ).le
  have hR : ((homogCyclo d U V : ℤ) : ℝ) =
      (V : ℝ) ^ Nat.totient d * Polynomial.eval ((U : ℝ) / (V : ℝ)) (Polynomial.cyclotomic d ℝ) := by
    unfold homogCyclo
    rw [homogEval_eq_pow_mul_eval_div _ _ hdeg U V hVR.ne', Polynomial.map_cyclotomic]
  have hle : Polynomial.eval ((U : ℝ) / (V : ℝ)) (Polynomial.cyclotomic d ℝ) ≤
      ((U : ℝ) / (V : ℝ) + 1) ^ Nat.totient d :=
    Polynomial.cyclotomic_eval_le_add_one_pow_totient hx1 d
  have hR_le : ((homogCyclo d U V : ℤ) : ℝ) ≤ ((U + V : ℤ) : ℝ) ^ Nat.totient d := by
    rw [hR]
    calc (V : ℝ) ^ Nat.totient d * Polynomial.eval ((U : ℝ) / (V : ℝ)) (Polynomial.cyclotomic d ℝ)
        ≤ (V : ℝ) ^ Nat.totient d * ((U : ℝ) / (V : ℝ) + 1) ^ Nat.totient d :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((V : ℝ) * ((U : ℝ) / (V : ℝ) + 1)) ^ Nat.totient d := (mul_pow _ _ _).symm
      _ = ((U + V : ℤ) : ℝ) ^ Nat.totient d := by
          congr 1; push_cast; field_simp [hVR.ne']
  exact_mod_cast hR_le

lemma prod_homogCyclo_eq_lucasQuot {r : ℕ} (hr : 1 ≤ r) (U V : ℕ) :
    ∏ d ∈ (Nat.divisors r).erase 1, homogCyclo d (U : ℤ) (V : ℤ) = (lucasQuot U V r : ℤ) := by
  have hsum : ∑ d ∈ (Nat.divisors r).erase 1, Nat.totient d = r - 1 := by
    have htot := Nat.sum_totient r
    have h1mem : 1 ∈ Nat.divisors r := Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩
    have hadd := Finset.add_sum_erase (Nat.divisors r) Nat.totient h1mem
    rw [Nat.totient_one, htot] at hadd
    omega
  have hprod_poly : ∏ d ∈ (Nat.divisors r).erase 1, Polynomial.cyclotomic d ℤ =
      ∑ i ∈ Finset.range r, (Polynomial.X : ℤ[X]) ^ i :=
    Polynomial.prod_cyclotomic_eq_geom_sum (by omega) ℤ
  have h := homogEval_prod ((Nat.divisors r).erase 1) (fun d => Polynomial.cyclotomic d ℤ)
    Nat.totient (fun d _ => (Polynomial.natDegree_cyclotomic d ℤ).le) (U : ℤ) (V : ℤ)
  rw [hprod_poly, hsum, homogEval_geom_sum hr] at h
  simpa [homogCyclo] using h.symm

lemma homogCyclo_dvd_homogCyclo_pow {r t : ℕ} (ht : 1 < t) (htr : t ∣ r) (U V : ℤ) :
    homogCyclo r U V ∣ homogCyclo t (U ^ (r / t)) (V ^ (r / t)) := by
  set m := r / t with hm_def
  by_cases hr0 : r = 0
  · subst hr0
    simp [homogCyclo, homogEval, m]
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) htr) (by omega)
  have hmt : m * t = r := Nat.div_mul_cancel htr
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / r)) r :=
    Complex.isPrimitiveRoot_exp r hr0
  have hζm : IsPrimitiveRoot ((Complex.exp (2 * Real.pi * Complex.I / r)) ^ m) t := by
    have h1 := hζ.pow_of_dvd hm_pos.ne' (by rw [← hmt]; exact dvd_mul_right m t)
    rwa [show r / m = t by rw [← hmt, Nat.mul_div_cancel_left t hm_pos]] at h1
  set P : ℤ[X] := (Polynomial.cyclotomic t ℤ).comp (Polynomial.X ^ m) with hP_def
  have heval : Polynomial.eval (Complex.exp (2 * Real.pi * Complex.I / r))
      (P.map (Int.castRingHom ℂ)) = 0 := by
    rw [hP_def, Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    exact ((Polynomial.isRoot_cyclotomic_iff_charZero (by omega)).mpr hζm).eq_zero
  have hdvd : Polynomial.cyclotomic r ℤ ∣ P :=
    (cyclotomic_dvd_int_iff_eval_zero (Nat.pos_of_ne_zero hr0) P hζ).mpr heval
  obtain ⟨H, hH⟩ := hdvd
  have hP_deg : P.natDegree = m * Nat.totient t := by
    rw [hP_def, Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, Polynomial.natDegree_X_pow]
    ring
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hH
    have hlead : P.leadingCoeff = 1 := by
      have hmon : P.Monic := (Polynomial.cyclotomic.monic t ℤ).comp (Polynomial.monic_X_pow m)
        (by rw [Polynomial.natDegree_X_pow]; exact hm_pos.ne')
      exact hmon.leadingCoeff
    rw [hH] at hlead
    simp at hlead
  have hdeg_add : Nat.totient r + H.natDegree = m * Nat.totient t := by
    have h1 := congrArg Polynomial.natDegree hH
    rw [hP_deg, (Polynomial.cyclotomic.monic r ℤ).natDegree_mul' hH_ne,
      Polynomial.natDegree_cyclotomic] at h1
    exact h1.symm
  have hhom_P : homogEval P (m * Nat.totient t) U V = homogCyclo t (U ^ m) (V ^ m) := by
    by_cases hV0 : V = 0
    · subst hV0
      unfold homogCyclo homogEval
      have hL : ∑ k ∈ Finset.range (m * Nat.totient t + 1),
          P.coeff k * U ^ k * (0 : ℤ) ^ (m * Nat.totient t - k) =
            P.coeff (m * Nat.totient t) * U ^ (m * Nat.totient t) := by
        rw [Finset.sum_eq_single (m * Nat.totient t)]
        · simp
        · intro k hk hne
          have hk' := Finset.mem_range.mp hk
          simp [zero_pow (by omega : m * Nat.totient t - k ≠ 0)]
        · simp
      have hR : ∑ k ∈ Finset.range (Nat.totient t + 1),
          (Polynomial.cyclotomic t ℤ).coeff k * (U ^ m) ^ k *
            ((0 : ℤ) ^ m) ^ (Nat.totient t - k) =
            (Polynomial.cyclotomic t ℤ).coeff (Nat.totient t) * (U ^ m) ^ Nat.totient t := by
        rw [Finset.sum_eq_single (Nat.totient t)]
        · simp
        · intro k hk hne
          have hk' := Finset.mem_range.mp hk
          rw [zero_pow hm_pos.ne', zero_pow (by omega : Nat.totient t - k ≠ 0), mul_zero]
        · simp
      rw [hL, hR, ← pow_mul]
      have hlead1 : P.coeff (m * Nat.totient t) = 1 := by
        rw [← hP_deg]
        exact ((Polynomial.cyclotomic.monic t ℤ).comp (Polynomial.monic_X_pow m)
          (by rw [Polynomial.natDegree_X_pow]; exact hm_pos.ne')).leadingCoeff
      have hlead2 : (Polynomial.cyclotomic t ℤ).coeff (Nat.totient t) = 1 := by
        rw [← Polynomial.natDegree_cyclotomic t ℤ]
        exact (Polynomial.cyclotomic.monic t ℤ).leadingCoeff
      rw [hlead1, hlead2]
    · have hVQ : (V : ℚ) ≠ 0 := by exact_mod_cast hV0
      have hVmQ : ((V ^ m : ℤ) : ℚ) ≠ 0 := by push_cast; exact pow_ne_zero m hVQ
      have hQ : ((homogEval P (m * Nat.totient t) U V : ℤ) : ℚ) =
          ((homogCyclo t (U ^ m) (V ^ m) : ℤ) : ℚ) := by
        unfold homogCyclo
        rw [homogEval_eq_pow_mul_eval_div P (m * Nat.totient t) hP_deg.le U V hVQ,
          homogEval_eq_pow_mul_eval_div (Polynomial.cyclotomic t ℤ) (Nat.totient t)
            (Polynomial.natDegree_cyclotomic t ℤ).le (U ^ m) (V ^ m) hVmQ,
          hP_def, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
        push_cast
        rw [div_pow, pow_mul]
      exact_mod_cast hQ
  refine ⟨homogEval H H.natDegree U V, ?_⟩
  rw [← hhom_P, ← hdeg_add, hH,
    homogEval_mul (Polynomial.cyclotomic r ℤ) H (Nat.totient r) H.natDegree
      (Polynomial.natDegree_cyclotomic r ℤ).le le_rfl U V]
  rfl

end HomogenizationAndCyclotomic

/-! ## Pillar 1 — Global Cyclotomic Resultant Classification & Pure Ordered-Difference Obstruction -/

section Pillar1GlobalClassification

/-- Coefficient polynomial `C(X) = ∑_{i=0}^{r-1} c_i X^i ∈ ℤ[X]` of an `r`-block sequence. -/
noncomputable def coeffPoly (r : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range r, Polynomial.C (c i) * Polynomial.X ^ i

/-- Active nontrivial divisors `d ∣ r, d > 1` where `Φ_d(X) ∤ C(X)`. -/
noncomputable def activeDivisors (r : ℕ) (c : ℕ → ℤ) : Finset ℕ := by
  classical
  exact ((Nat.divisors r).erase 1).filter (fun d => ¬ (Polynomial.cyclotomic d ℤ ∣ coeffPoly r c))

/-- Inactive nontrivial divisors `d ∣ r, d > 1` where `Φ_d(X) ∣ C(X)`. -/
noncomputable def inactiveDivisors (r : ℕ) (c : ℕ → ℤ) : Finset ℕ := by
  classical
  exact ((Nat.divisors r).erase 1).filter (fun d => Polynomial.cyclotomic d ℤ ∣ coeffPoly r c)

lemma mem_activeDivisors {r d : ℕ} {c : ℕ → ℤ} :
    d ∈ activeDivisors r c ↔ d ∈ (Nat.divisors r).erase 1 ∧ ¬ (Polynomial.cyclotomic d ℤ ∣ coeffPoly r c) := by
  classical
  unfold activeDivisors
  simp

lemma mem_inactiveDivisors {r d : ℕ} {c : ℕ → ℤ} :
    d ∈ inactiveDivisors r c ↔ d ∈ (Nat.divisors r).erase 1 ∧ Polynomial.cyclotomic d ℤ ∣ coeffPoly r c := by
  classical
  unfold inactiveDivisors
  simp

/-- Active cyclotomic product `R(X) = ∏_{d ∈ activeDivisors r c} Φ_d(X) ∈ ℤ[X]`. -/
noncomputable def activePoly (r : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
  ∏ d ∈ activeDivisors r c, Polynomial.cyclotomic d ℤ

/-- Inactive cyclotomic product `S(X) = ∏_{d ∈ inactiveDivisors r c} Φ_d(X) ∈ ℤ[X]`. -/
noncomputable def inactivePoly (r : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
  ∏ d ∈ inactiveDivisors r c, Polynomial.cyclotomic d ℤ

/-- Number of active nontrivial `r`-th roots of unity `e = |E| = ∑_{d ∈ activeDivisors r c} φ(d)`. -/
noncomputable def activeModeCount (r : ℕ) (c : ℕ → ℤ) : ℕ :=
  ∑ d ∈ activeDivisors r c, Nat.totient d

/-- Set `E ⊆ ℂ` of nontrivial `r`-th roots of unity where `C(ζ) ≠ 0`. -/
noncomputable def activeRoots (r : ℕ) (c : ℕ → ℤ) : Finset ℂ :=
  (activeDivisors r c).biUnion (fun d => primitiveRoots d ℂ)

/-- Homogenized active cyclotomic factor `R_h(U, V) = V^e ∏_{ζ ∈ E} (U/V - ζ) ∈ ℤ`. -/
noncomputable def activeHomog (r : ℕ) (c : ℕ → ℤ) (U V : ℤ) : ℤ :=
  homogEval (activePoly r c) (activeModeCount r c) U V

/-- Homogenized inactive cyclotomic factor `S_h(U, V) ∈ ℤ`. -/
noncomputable def inactiveHomog (r : ℕ) (c : ℕ → ℤ) (U V : ℤ) : ℤ :=
  homogEval (inactivePoly r c) (∑ d ∈ inactiveDivisors r c, Nat.totient d) U V

/-- Primitivity of a cyclic `r`-block coefficient sequence `c : ℕ → ℤ` (no proper period `< r`). -/
def IsPrimitiveSeq (r : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ d : ℕ, 0 < d → d < r → ∃ i < r, c ((i + d) % r) ≠ c i

lemma coeffPoly_coeff (r : ℕ) (c : ℕ → ℤ) (k : ℕ) :
    (coeffPoly r c).coeff k = if k < r then c k else 0 := by
  unfold coeffPoly
  rw [coeff_finset_sum_41b]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hkr : k < r
  · simp only [hkr, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hk; exfalso; exact hk (Finset.mem_range.mpr hkr)
  · simp only [hkr, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hne : k ≠ i := by omega
    simp [hne]

lemma coeffPoly_natDegree_le {r : ℕ} (hr : 1 ≤ r) (c : ℕ → ℤ) :
    (coeffPoly r c).natDegree ≤ r - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeffPoly_coeff]
  have : ¬ k < r := by omega
  simp [this]

lemma activePoly_monic (r : ℕ) (c : ℕ → ℤ) : (activePoly r c).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.cyclotomic.monic d ℤ

lemma inactivePoly_monic (r : ℕ) (c : ℕ → ℤ) : (inactivePoly r c).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.cyclotomic.monic d ℤ

lemma activePoly_natDegree (r : ℕ) (c : ℕ → ℤ) :
    (activePoly r c).natDegree = activeModeCount r c := by
  unfold activePoly activeModeCount
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun d _ => Polynomial.cyclotomic.monic d ℤ)]
  refine Finset.sum_congr rfl fun d _ => Polynomial.natDegree_cyclotomic d ℤ

lemma inactivePoly_natDegree (r : ℕ) (c : ℕ → ℤ) :
    (inactivePoly r c).natDegree = ∑ d ∈ inactiveDivisors r c, Nat.totient d := by
  unfold inactivePoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun d _ => Polynomial.cyclotomic.monic d ℤ)]
  refine Finset.sum_congr rfl fun d _ => Polynomial.natDegree_cyclotomic d ℤ

lemma activeHomog_eq_prod (r : ℕ) (c : ℕ → ℤ) (U V : ℤ) :
    activeHomog r c U V = ∏ d ∈ activeDivisors r c, homogCyclo d U V := by
  unfold activeHomog activePoly activeModeCount
  exact homogEval_prod _ _ _ (fun d _ => (Polynomial.natDegree_cyclotomic d ℤ).le) U V

lemma activeHomog_pos {r : ℕ} (_hr : 1 ≤ r) (c : ℕ → ℤ) {U V : ℤ} (hV : 0 < V) (hVU : V < U) :
    0 < activeHomog r c U V := by
  rw [activeHomog_eq_prod]
  refine Finset.prod_pos fun d hd => ?_
  have hd_mem := (mem_activeDivisors.mp hd).1
  have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd_mem).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd_mem).2
  exact homogCyclo_pos (by omega) hV hVU

lemma activeHomog_ge_pow {r : ℕ} (_hr : 1 ≤ r) (c : ℕ → ℤ) {U V : ℤ} (hV : 0 < V) (hVU : V < U) :
    V ^ activeModeCount r c ≤ activeHomog r c U V := by
  rw [activeHomog_eq_prod, activeModeCount, ← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod_nonneg (fun _ _ => pow_nonneg hV.le _) fun d hd => by
    have hd_mem := (mem_activeDivisors.mp hd).1
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd_mem).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd_mem).2
    exact homogCyclo_ge_pow (by omega) hV hVU

lemma activeHomog_le_add_pow {r : ℕ} (_hr : 1 ≤ r) (c : ℕ → ℤ) {U V : ℤ} (hV : 0 < V) (hVU : V < U) :
    activeHomog r c U V ≤ (U + V) ^ activeModeCount r c := by
  rw [activeHomog_eq_prod, activeModeCount, ← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod_nonneg (fun d hd => by
    have hd_mem := (mem_activeDivisors.mp hd).1
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd_mem).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd_mem).2
    exact (homogCyclo_pos (by omega) hV hVU).le) fun d hd => by
    have hd_mem := (mem_activeDivisors.mp hd).1
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd_mem).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd_mem).2
    exact homogCyclo_le_add_pow (by omega) hV hVU

lemma activeHomog_mul_inactiveHomog {r : ℕ} (hr : 1 ≤ r) (c : ℕ → ℤ) (U V : ℕ) :
    activeHomog r c (U : ℤ) (V : ℤ) * inactiveHomog r c (U : ℤ) (V : ℤ) = (lucasQuot U V r : ℤ) := by
  have hdisj : Disjoint (activeDivisors r c) (inactiveDivisors r c) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (mem_activeDivisors.mp h1).2 (mem_inactiveDivisors.mp h2).2
  have hunion : activeDivisors r c ∪ inactiveDivisors r c = (Nat.divisors r).erase 1 := by
    ext d
    simp only [Finset.mem_union, mem_activeDivisors, mem_inactiveDivisors]
    tauto
  rw [activeHomog_eq_prod]
  have hinact : inactiveHomog r c (U : ℤ) (V : ℤ) =
      ∏ d ∈ inactiveDivisors r c, homogCyclo d (U : ℤ) (V : ℤ) := by
    unfold inactiveHomog inactivePoly
    exact homogEval_prod _ _ _ (fun d _ => (Polynomial.natDegree_cyclotomic d ℤ).le) (U : ℤ) (V : ℤ)
  rw [hinact, ← Finset.prod_union hdisj, hunion, prod_homogCyclo_eq_lucasQuot hr]

/-- **Pillar 1.1 — Exact Galois-Invariant Characterization of Active Roots `E` & Integrality of `R_h(U, V)`:**
1. `ζ ∈ activeRoots r c ↔ ζ ^ r = 1 ∧ ζ ≠ 1 ∧ eval ζ (C_ℂ) ≠ 0`,
2. `(activeRoots r c).card = activeModeCount r c`,
3. `(activePoly r c).map (Int.castRingHom ℂ) = ∏ ζ ∈ activeRoots r c, (X - C ζ)`,
4. `((activeHomog r c U V : ℤ) : ℂ) = (V : ℂ)^e * ∏ ζ ∈ activeRoots r c, ((U : ℂ)/(V : ℂ) - ζ)` (proving `R_h(U, V) ∈ ℤ`!). -/
theorem activeRoots_spec {r : ℕ} (hr : 1 ≤ r) (c : ℕ → ℤ) (U V : ℤ) (hV : (V : ℂ) ≠ 0) :
    (∀ ζ : ℂ, ζ ∈ activeRoots r c ↔
      ζ ^ r = 1 ∧ ζ ≠ 1 ∧ Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ)) ≠ 0) ∧
    (activeRoots r c).card = activeModeCount r c ∧
    (activePoly r c).map (Int.castRingHom ℂ) =
      ∏ ζ ∈ activeRoots r c, (Polynomial.X - Polynomial.C ζ) ∧
    ((activeHomog r c U V : ℤ) : ℂ) =
      (V : ℂ) ^ activeModeCount r c * ∏ ζ ∈ activeRoots r c, ((U : ℂ) / (V : ℂ) - ζ) := by
  have hpw_disj : Set.PairwiseDisjoint (activeDivisors r c : Set ℕ) (fun d => primitiveRoots d ℂ) := by
    intro d₁ hd₁ d₂ hd₂ hne
    change Disjoint (primitiveRoots d₁ ℂ) (primitiveRoots d₂ ℂ)
    rw [Finset.disjoint_left]
    intro ζ h1 h2
    have hd1_pos : 0 < d₁ :=
      Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_activeDivisors.mp hd₁).1).2
    have hd2_pos : 0 < d₂ :=
      Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_activeDivisors.mp hd₂).1).2
    have hp1 : IsPrimitiveRoot ζ d₁ := (mem_primitiveRoots hd1_pos).mp h1
    have hp2 : IsPrimitiveRoot ζ d₂ := (mem_primitiveRoots hd2_pos).mp h2
    exact hne (hp1.unique hp2)
  have hmem : ∀ ζ : ℂ, ζ ∈ activeRoots r c ↔
      ζ ^ r = 1 ∧ ζ ≠ 1 ∧ Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ)) ≠ 0 := by
    intro ζ
    simp only [activeRoots, Finset.mem_biUnion, mem_activeDivisors,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨d, ⟨⟨hd1, hdr, _⟩, hndvd⟩, hζd⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdr (by omega)
      have hprim : IsPrimitiveRoot ζ d := (mem_primitiveRoots hd_pos).mp hζd
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := hdr
        rw [pow_mul, hprim.pow_eq_one, one_pow]
      · intro h1
        rw [h1] at hprim
        exact hd1 (hprim.unique IsPrimitiveRoot.one)
      · intro hev
        exact hndvd ((cyclotomic_dvd_int_iff_eval_zero hd_pos (coeffPoly r c) hprim).mpr hev)
    · rintro ⟨hζr, hζ1, hev⟩
      set d := orderOf ζ with hd_def
      have hd_dvd : d ∣ r := orderOf_dvd_of_pow_eq_one hζr
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hprim : IsPrimitiveRoot ζ d := IsPrimitiveRoot.orderOf ζ
      have hd1 : d ≠ 1 := by
        intro h1
        exact hζ1 (orderOf_eq_one_iff.mp h1)
      refine ⟨d, ⟨⟨hd1, hd_dvd, by omega⟩, fun hdvd => hev ?_⟩, (mem_primitiveRoots hd_pos).mpr hprim⟩
      exact (cyclotomic_dvd_int_iff_eval_zero hd_pos (coeffPoly r c) hprim).mp hdvd
  have hcard : (activeRoots r c).card = activeModeCount r c := by
    unfold activeRoots activeModeCount
    rw [Finset.card_biUnion hpw_disj]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d :=
      Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_activeDivisors.mp hd).1).2
    exact (Complex.isPrimitiveRoot_exp d hd_pos.ne').card_primitiveRoots
  have hpoly : (activePoly r c).map (Int.castRingHom ℂ) =
      ∏ ζ ∈ activeRoots r c, (Polynomial.X - Polynomial.C ζ) := by
    unfold activePoly activeRoots
    rw [Polynomial.map_prod, Finset.prod_biUnion hpw_disj]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd_pos : 0 < d :=
      Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_activeDivisors.mp hd).1).2
    rw [Polynomial.map_cyclotomic]
    exact Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
      (Complex.isPrimitiveRoot_exp d hd_pos.ne')
  have hhom : ((activeHomog r c U V : ℤ) : ℂ) =
      (V : ℂ) ^ activeModeCount r c * ∏ ζ ∈ activeRoots r c, ((U : ℂ) / (V : ℂ) - ζ) := by
    unfold activeHomog
    rw [homogEval_eq_pow_mul_eval_div (activePoly r c) (activeModeCount r c)
      (activePoly_natDegree r c).le U V hV, hpoly, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun ζ _ => by simp
  exact ⟨hmem, hcard, hpoly, hhom⟩

private lemma cycQ_append_41b (q : ℤ) (u v : List ℕ) :
    cycQ q (u ++ v) = q ^ v.length * cycQ q u + 2 ^ u.sum * cycQ q v := by
  induction u with
  | nil => simp [cycQ]
  | cons x t ih =>
    simp only [List.cons_append, cycQ, ih, List.length_append, List.sum_cons, pow_add]
    ring

private lemma flatten_range_length_41b (B : ℕ → List ℕ) (ell : ℕ)
    (hB : ∀ i, (B i).length = ell) (n : ℕ) :
    (((List.range n).map B).flatten).length = n * ell := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [hB k]; ring

private lemma flatten_range_sum_41b (B : ℕ → List ℕ) (s : ℕ)
    (hB : ∀ i, (B i).sum = s) (n : ℕ) :
    (((List.range n).map B).flatten).sum = n * s := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.sum_append, ih]
    simp [hB k]; ring

private lemma cycQ_flatten_uniform_41b (B : ℕ → List ℕ) (ell s : ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s) (r : ℕ) :
    cycQ 3 (((List.range r).map B).flatten) =
      ∑ i ∈ Finset.range r, (3 ^ ell : ℤ) ^ (r - 1 - i) * (2 ^ s : ℤ) ^ i * cycQ 3 (B i) := by
  induction r with
  | zero => simp [cycQ]
  | succ r ih =>
    have hsum : (((List.range r).map B).flatten).sum = r * s :=
      flatten_range_sum_41b B s (fun i => (hB i).2) r
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, cycQ_append_41b, ih, (hB r).1, hsum, Finset.sum_range_succ,
      Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_comm r s, pow_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show r - i = (r - 1 - i) + 1 by omega, pow_succ]
    ring

/-- **Pillar 1.2 — Exact Ordered Block Recursion:**
For any `r`-block word `a = ((List.range r).map B).flatten` with equal-signature blocks
`(B i).length = ℓ`, `(B i).sum = s` and block numerators `cycQ 3 (B i) = q₀ + T * c i`:
`cycQ 3 a = q₀ * F_r(2^s, 3^ℓ) + T * homogEval (coeffPoly r c) (r - 1) (2^s) (3^ℓ)`. -/
theorem ordered_block_recursion_exact {r ell s : ℕ} (hr : 1 ≤ r)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (q0 T : ℤ) (c : ℕ → ℤ) (hq : ∀ i < r, cycQ 3 (B i) = q0 + T * c i) :
    cycQ 3 (((List.range r).map B).flatten) =
      q0 * (lucasQuot (2 ^ s) (3 ^ ell) r : ℤ) +
        T * homogEval (coeffPoly r c) (r - 1) ((2 : ℤ) ^ s) ((3 : ℤ) ^ ell) := by
  rw [cycQ_flatten_uniform_41b B ell s hB r]
  have h1 : ∀ i ∈ Finset.range r,
      ((3 : ℤ) ^ ell) ^ (r - 1 - i) * ((2 : ℤ) ^ s) ^ i * cycQ 3 (B i) =
        q0 * (((2 : ℤ) ^ s) ^ i * ((3 : ℤ) ^ ell) ^ (r - 1 - i)) +
        T * ((coeffPoly r c).coeff i * ((2 : ℤ) ^ s) ^ i * ((3 : ℤ) ^ ell) ^ (r - 1 - i)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hq i hi', coeffPoly_coeff]
    simp only [hi', ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · unfold lucasQuot; push_cast; rfl
  · unfold homogEval; rw [Nat.sub_add_cancel hr]

/-- Inactive cyclotomic product `S(X)` divides `C(X)` in `ℤ[X]`. -/
lemma inactivePoly_dvd_coeffPoly {r : ℕ} (_hr : 1 ≤ r) (c : ℕ → ℤ) :
    inactivePoly r c ∣ coeffPoly r c := by
  have hdvdQ : (inactivePoly r c).map (Int.castRingHom ℚ) ∣ (coeffPoly r c).map (Int.castRingHom ℚ) := by
    unfold inactivePoly
    rw [Polynomial.map_prod]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro d₁ hd₁ d₂ hd₂ hne
      have hd1_pos : 0 < d₁ :=
        Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_inactiveDivisors.mp hd₁).1).2
      have hd2_pos : 0 < d₂ :=
        Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_inactiveDivisors.mp hd₂).1).2
      change IsCoprime ((Polynomial.cyclotomic d₁ ℤ).map (Int.castRingHom ℚ))
        ((Polynomial.cyclotomic d₂ ℤ).map (Int.castRingHom ℚ))
      rw [Polynomial.map_cyclotomic, Polynomial.map_cyclotomic]
      have hirr1 := Polynomial.cyclotomic.irreducible_rat hd1_pos
      have hirr2 := Polynomial.cyclotomic.irreducible_rat hd2_pos
      rw [hirr1.coprime_iff_not_dvd]
      intro hdvd
      have hassoc : Associated (Polynomial.cyclotomic d₁ ℚ) (Polynomial.cyclotomic d₂ ℚ) :=
        hirr1.associated_of_dvd hirr2 hdvd
      have heq : Polynomial.cyclotomic d₁ ℚ = Polynomial.cyclotomic d₂ ℚ :=
        Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic d₁ ℚ)
          (Polynomial.cyclotomic.monic d₂ ℚ) hassoc
      have hζ := Complex.isPrimitiveRoot_exp d₁ hd1_pos.ne'
      have h0 : Polynomial.eval (Complex.exp (2 * Real.pi * Complex.I / d₁))
          (Polynomial.cyclotomic d₂ ℂ) = 0 := by
        have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) heq
        rw [Polynomial.map_cyclotomic, Polynomial.map_cyclotomic] at hmap
        rw [← hmap]
        exact ((Polynomial.isRoot_cyclotomic_iff_charZero hd1_pos).mpr hζ).eq_zero
      have hprim2 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d₁)) d₂ :=
        (Polynomial.isRoot_cyclotomic_iff_charZero hd2_pos).mp h0
      exact hne (hζ.unique hprim2)
    · intro d hd
      have hdvdZ : Polynomial.cyclotomic d ℤ ∣ coeffPoly r c := (mem_inactiveDivisors.mp hd).2
      exact Polynomial.map_dvd (Int.castRingHom ℚ) hdvdZ
  exact monic_dvd_int_of_dvd_rat (inactivePoly_monic r c) hdvdQ

private lemma lucasQuot_mul_sub_41b {U V : ℕ} (hVU : V ≤ U) (j : ℕ) :
    (U - V) * lucasQuot U V j = U ^ j - V ^ j := by
  have h1 : ((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ) = (U : ℤ) ^ j - (V : ℤ) ^ j := by
    induction j with
    | zero => simp [lucasQuot]
    | succ j ih =>
      have hsum : (lucasQuot U V (j + 1) : ℤ) = (V : ℤ) * (lucasQuot U V j : ℤ) + (U : ℤ) ^ j := by
        unfold lucasQuot
        rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_sum,
          Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        rw [show j - t = (j - 1 - t) + 1 by omega, pow_succ]; ring
      rw [hsum]
      calc ((U : ℤ) - (V : ℤ)) * ((V : ℤ) * (lucasQuot U V j : ℤ) + (U : ℤ) ^ j)
          = (V : ℤ) * (((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ)) +
            ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by ring
        _ = (V : ℤ) * ((U : ℤ) ^ j - (V : ℤ) ^ j) + ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by rw [ih]
        _ = (U : ℤ) ^ (j + 1) - (V : ℤ) ^ (j + 1) := by rw [pow_succ, pow_succ]; ring
  have hle : V ^ j ≤ U ^ j := Nat.pow_le_pow_left hVU j
  have hcast : (((U - V) * lucasQuot U V j : ℕ) : ℤ) = ((U ^ j - V ^ j : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hVU, Nat.cast_sub hle]; push_cast; exact h1
  exact_mod_cast hcast

/-- **Pillar 1.3 — Exact Cyclotomic Resultant Divisibility:**
Under `Nat.Coprime T.natAbs (cycD 3 a).natAbs` and `3^ℓ < 2^s`:
`Nat.gcd (cycQ 3 a).natAbs (activeHomog r c (2^s) (3^ℓ)).natAbs ∣ (Polynomial.resultant (activePoly r c) (coeffPoly r c) (activeModeCount r c) (r - 1)).natAbs`. -/
theorem cyclotomic_resultant_divisibility {r ell s : ℕ} (hr : 1 < r) (hVU : 3 ^ ell < 2 ^ s)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (q0 T : ℤ) (c : ℕ → ℤ) (hq : ∀ i < r, cycQ 3 (B i) = q0 + T * c i)
    (hT : Nat.Coprime T.natAbs (cycD 3 (((List.range r).map B).flatten)).natAbs) :
    Nat.gcd (cycQ 3 (((List.range r).map B).flatten)).natAbs
        (activeHomog r c ((2 : ℤ) ^ s) ((3 : ℤ) ^ ell)).natAbs ∣
      (Polynomial.resultant (activePoly r c) (coeffPoly r c) (activeModeCount r c) (r - 1)).natAbs := by
  set a := ((List.range r).map B).flatten with ha_def
  set U : ℕ := 2 ^ s with hU_def
  set V : ℕ := 3 ^ ell with hV_def
  set e : ℕ := activeModeCount r c with he_def
  set n : ℕ := r - 1 with hn_def
  have hQ_rec := ordered_block_recursion_exact (by omega : 1 ≤ r) B hB q0 T c hq
  have ha_len : a.length = r * ell := flatten_range_length_41b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_41b B s (fun i => (hB i).2) r
  have hD_nat : (cycD 3 a).natAbs = (U - V) * lucasQuot U V r := by
    have hD_eq : cycD 3 a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
      unfold cycD
      rw [ha_sum, ha_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r), hU_def, hV_def]
      push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
    rw [hD_eq, Int.natAbs_natCast, lucasQuot_mul_sub_41b hVU.le r]
  have hRh_dvd_Fr : (activeHomog r c (U : ℤ) (V : ℤ)) ∣ (lucasQuot U V r : ℤ) :=
    ⟨inactiveHomog r c (U : ℤ) (V : ℤ), (activeHomog_mul_inactiveHomog (by omega) c U V).symm⟩
  have hRh_dvd_D : (activeHomog r c (U : ℤ) (V : ℤ)).natAbs ∣ (cycD 3 a).natAbs := by
    rw [hD_nat]
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hRh_dvd_Fr) (U - V)
  set g := Nat.gcd (cycQ 3 a).natAbs (activeHomog r c (U : ℤ) (V : ℤ)).natAbs with hg_def
  have hg_dvd_Rh : (g : ℤ) ∣ activeHomog r c (U : ℤ) (V : ℤ) :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg_dvd_Q : (g : ℤ) ∣ cycQ 3 a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_Fr : (g : ℤ) ∣ (lucasQuot U V r : ℤ) := dvd_trans hg_dvd_Rh hRh_dvd_Fr
  have hg_dvd_TCh : (g : ℤ) ∣ T * homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) := by
    have heq : T * homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) =
        cycQ 3 a - q0 * (lucasQuot U V r : ℤ) := by
      have hQ' : cycQ 3 a = q0 * (lucasQuot U V r : ℤ) +
          T * homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) := by
        simpa [ha_def, hU_def, hV_def, hn_def] using hQ_rec
      linarith
    rw [heq]
    exact dvd_sub hg_dvd_Q (dvd_mul_of_dvd_right hg_dvd_Fr q0)
  have hg_cop_T : Nat.Coprime g T.natAbs :=
    (hT.coprime_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) hRh_dvd_D)).symm
  have hg_dvd_Ch : (g : ℤ) ∣ homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) := by
    have h1 : g ∣ T.natAbs * (homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ)).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hg_dvd_TCh
    exact Int.natCast_dvd.mpr (hg_cop_T.dvd_of_dvd_mul_left h1)
  obtain ⟨P, Qp, hP_deg, hQp_deg, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (activePoly r c) (coeffPoly r c)
      (m := e) (n := n) (activePoly_natDegree r c).le (coeffPoly_natDegree_le (by omega) c)
      (Or.inr (by omega))
  have hP_le : P.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le hP_deg.le
  have hQp_le : Qp.natDegree ≤ e := Polynomial.natDegree_le_of_degree_le hQp_deg.le
  have hhom_bez :
      activeHomog r c (U : ℤ) (V : ℤ) * homogEval P n (U : ℤ) (V : ℤ) +
      homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) * homogEval Qp e (U : ℤ) (V : ℤ) =
        Polynomial.resultant (activePoly r c) (coeffPoly r c) e n * (V : ℤ) ^ (e + n) := by
    have h1 := congrArg (fun f => homogEval f (e + n) (U : ℤ) (V : ℤ)) hbez
    rw [homogEval_add,
      homogEval_mul (activePoly r c) P e n (activePoly_natDegree r c).le hP_le (U : ℤ) (V : ℤ),
      show e + n = n + e by omega,
      homogEval_mul (coeffPoly r c) Qp n e (coeffPoly_natDegree_le (by omega) c) hQp_le (U : ℤ) (V : ℤ),
      show n + e = e + n by omega,
      homogEval_C] at h1
    exact h1
  have hg_dvd_resV : (g : ℤ) ∣
      Polynomial.resultant (activePoly r c) (coeffPoly r c) e n * (V : ℤ) ^ (e + n) := by
    rw [← hhom_bez]
    exact dvd_add (dvd_mul_of_dvd_left hg_dvd_Rh _) (dvd_mul_of_dvd_left hg_dvd_Ch _)
  have hg_cop_V : Nat.Coprime g (V ^ (e + n)) := by
    have hD_cop_V : Nat.Coprime (cycD 3 a).natAbs V := by
      refine Nat.coprime_of_dvd fun p hp hpD hpV => ?_
      have hpU : p ∣ U ^ r := by
        have hDsub : (cycD 3 a).natAbs = U ^ r - V ^ r := by
          rw [hD_nat, lucasQuot_mul_sub_41b hVU.le r]
        rw [hDsub] at hpD
        have hpVr : p ∣ V ^ r := dvd_pow hpV (by omega)
        have hle : V ^ r ≤ U ^ r := Nat.pow_le_pow_left hVU.le r
        have := Nat.dvd_add hpD hpVr
        rwa [Nat.sub_add_cancel hle] at this
      have hpU1 : p ∣ U := hp.dvd_of_dvd_pow hpU
      have hUV : Nat.Coprime U V := (by decide : Nat.Coprime 2 3).pow s ell
      have := Nat.dvd_gcd hpU1 hpV
      rw [hUV.gcd_eq_one] at this
      exact hp.not_dvd_one this
    exact (hD_cop_V.coprime_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) hRh_dvd_D)).pow_right (e + n)
  have hnat : g ∣ (Polynomial.resultant (activePoly r c) (coeffPoly r c) e n).natAbs * V ^ (e + n) := by
    have h := Int.natCast_dvd.mp hg_dvd_resV
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    exact h
  exact hg_cop_V.dvd_of_dvd_mul_right hnat

/-- Parseval identity on the `r`-th roots of unity:
`∑_{k < r} ‖C(e^{2πi k / r})‖^2 = r * ∑_{i < r} (c_i : ℝ)^2`. -/
private lemma coeffPoly_parseval {r : ℕ} (hr : 1 ≤ r) (c : ℕ → ℤ) :
    ∑ k ∈ Finset.range r,
      ‖Polynomial.eval (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (r : ℂ)))
        ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2 =
      (r : ℝ) * ∑ i ∈ Finset.range r, ((c i : ℝ) ^ 2) := by
  let ω : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (r : ℂ))
  have hω_conj : ∀ k : ℕ, starRingEnd ℂ (ω k) = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (r : ℂ))) := by
    intro k
    dsimp only [ω]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    ring
  have hsum_orth : ∀ i j : ℕ, i < r → j < r →
      ∑ k ∈ Finset.range r, ω k ^ i * starRingEnd ℂ (ω k ^ j) =
        if i = j then (r : ℂ) else 0 := by
    intro i j hi hj
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hterm : ∀ k ∈ Finset.range r, ω k ^ i * starRingEnd ℂ (ω k ^ i) = 1 := by
        intro k _
        rw [map_pow, hω_conj, ← mul_pow]
        have h1 : ω k * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (r : ℂ))) = 1 := by
          dsimp only [ω]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        rw [h1, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · simp only [hij, ↓reduceIte]
      set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / (r : ℂ)) with hz_def
      have hterm : ∀ k ∈ Finset.range r, ω k ^ i * starRingEnd ℂ (ω k ^ j) = z ^ k := by
        intro k _
        rw [map_pow, hω_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
          hz_def, ← Complex.exp_nat_mul]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm]
      have hz_ne : z ≠ 1 := by
        intro h1
        rw [hz_def, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have := Real.pi_pos.ne'
          exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this)) Complex.I_ne_zero
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        have heq : ((i : ℂ) - (j : ℂ)) = (n : ℂ) * (r : ℂ) := by
          have h2 : (2 * Real.pi * Complex.I) * (((i : ℂ) - (j : ℂ)) / (r : ℂ)) =
              (2 * Real.pi * Complex.I) * (n : ℂ) := by
            calc (2 * Real.pi * Complex.I) * (((i : ℂ) - (j : ℂ)) / (r : ℂ))
                = 2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / (r : ℂ) := by ring
              _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
              _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
          have h3 := mul_left_cancel₀ hpi h2
          exact (div_eq_iff hrC).mp h3
        have heqZ : (i : ℤ) - (j : ℤ) = n * (r : ℤ) := by exact_mod_cast heq
        have hlt1 : -(r : ℤ) < (i : ℤ) - (j : ℤ) := by omega
        have hlt2 : (i : ℤ) - (j : ℤ) < (r : ℤ) := by omega
        have hn0 : n = 0 := by nlinarith
        subst hn0
        omega
      have hzr : z ^ r = 1 := by
        rw [hz_def, ← Complex.exp_nat_mul]
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        have heq : (r : ℂ) * (2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / (r : ℂ)) =
            (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hrC]
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      have hgs := geom_sum_mul z r
      rw [hzr, sub_self] at hgs
      exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hz_ne)
  have hC : ((∑ k ∈ Finset.range r,
      ‖Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (((r : ℝ) * ∑ i ∈ Finset.range r, ((c i : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    have hnorm_sq : ∀ k ∈ Finset.range r,
        (‖Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ))‖ : ℂ) ^ 2 =
          Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ)) *
          starRingEnd ℂ (Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ))) := by
      intro k _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hnorm_sq]
    have heval : ∀ k : ℕ, Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ)) =
        ∑ i ∈ Finset.range r, (c i : ℂ) * ω k ^ i := by
      intro k
      unfold coeffPoly
      rw [Polynomial.map_sum,
        show Polynomial.eval (ω k) (∑ i ∈ Finset.range r, Polynomial.map (Int.castRingHom ℂ) (Polynomial.C (c i) * Polynomial.X ^ i)) =
          ∑ i ∈ Finset.range r, Polynomial.eval (ω k) (Polynomial.map (Int.castRingHom ℂ) (Polynomial.C (c i) * Polynomial.X ^ i)) from
          map_sum (Polynomial.evalRingHom (ω k)) _ _]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hstep1 : ∀ k ∈ Finset.range r,
        Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ)) *
          starRingEnd ℂ (Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ))) =
        ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
          (c i : ℂ) * ω k ^ i * ((c j : ℂ) * starRingEnd ℂ (ω k ^ j)) := by
      intro k _
      rw [heval k, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_intCast]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.range r,
        ∑ k ∈ Finset.range r, ∑ j ∈ Finset.range r, (c i : ℂ) * ω k ^ i * ((c j : ℂ) * starRingEnd ℂ (ω k ^ j)) =
          (r : ℂ) * (c i : ℂ) ^ 2 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Finset.sum_comm]
      have hterm : ∀ j ∈ Finset.range r,
          ∑ k ∈ Finset.range r, (c i : ℂ) * ω k ^ i * ((c j : ℂ) * starRingEnd ℂ (ω k ^ j)) =
            if i = j then (r : ℂ) * (c i : ℂ) ^ 2 else 0 := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hpull : ∀ k ∈ Finset.range r,
            (c i : ℂ) * ω k ^ i * ((c j : ℂ) * starRingEnd ℂ (ω k ^ j)) =
              ((c i : ℂ) * (c j : ℂ)) * (ω k ^ i * starRingEnd ℂ (ω k ^ j)) := fun k _ => by ring
        rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, hsum_orth i j hi' hj']
        split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range r) i]
      simp [hi']
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  exact Complex.ofReal_injective hC

/-- **Pillar 1.4 — Parseval + AM–GM Bound on the Cyclotomic Resultant:**
If `|c_i| ≤ M` for all `i < r` (`1 ≤ r`) and `1 ≤ e = activeModeCount r c`, then:
1. `Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1) ≠ 0`, AND
2. `((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) ≤ ((M : ℝ) * (r : ℝ) / Real.sqrt e) ^ e`. -/
theorem resultant_parseval_amgm_bound {r M : ℕ} (hr : 1 ≤ r) (c : ℕ → ℤ)
    (hcM : ∀ i < r, |c i| ≤ M) (he : 1 ≤ activeModeCount r c) :
    Polynomial.resultant (activePoly r c) (coeffPoly r c) (activeModeCount r c) (r - 1) ≠ 0 ∧
    ((Polynomial.resultant (activePoly r c) (coeffPoly r c) (activeModeCount r c) (r - 1)).natAbs : ℝ) ≤
      ((M : ℝ) * (r : ℝ) / Real.sqrt (activeModeCount r c : ℝ)) ^ activeModeCount r c := by
  set e := activeModeCount r c with he_def
  set E := activeRoots r c with hE_def
  obtain ⟨hEmem, hEcard, hRprod, -⟩ := activeRoots_spec hr c 1 1 one_ne_zero
  have hresC : ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1) : ℤ) : ℂ) =
      ∏ ζ ∈ E, Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ)) := by
    rw [show ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1) : ℤ) : ℂ) =
      (Int.castRingHom ℂ) (Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)) from rfl,
      ← Polynomial.resultant_map_map (activePoly r c) (coeffPoly r c) e (r - 1) (Int.castRingHom ℂ)]
    rw [hRprod]
    have hdeg_prod : (∏ ζ ∈ E, (Polynomial.X - Polynomial.C ζ)).natDegree = e := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun ζ _ => Polynomial.monic_X_sub_C ζ)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact hEcard
    rw [← hdeg_prod]
    have hlead : ∏ ζ ∈ E, (Polynomial.X - Polynomial.C ζ : ℂ[X]).leadingCoeff ≠ 0 := by
      simp [Polynomial.leadingCoeff_X_sub_C]
    have hdegC : ((coeffPoly r c).map (Int.castRingHom ℂ)).natDegree ≤ r - 1 :=
      le_trans Polynomial.natDegree_map_le (coeffPoly_natDegree_le hr c)
    rw [Polynomial.resultant_prod_left E (fun ζ => Polynomial.X - Polynomial.C ζ)
      ((coeffPoly r c).map (Int.castRingHom ℂ)) (r - 1) hlead hdegC]
    refine Finset.prod_congr rfl fun ζ _ => ?_
    rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ ζ hdegC]
  have hres_ne : Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1) ≠ 0 := by
    intro h0
    have h0C : (∏ ζ ∈ E, Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))) = 0 := by
      rw [← hresC, h0, Int.cast_zero]
    rw [Finset.prod_eq_zero_iff] at h0C
    obtain ⟨ζ, hζE, hζ0⟩ := h0C
    exact ((hEmem ζ).mp hζE).2.2 hζ0
  refine ⟨hres_ne, ?_⟩
  have hnorm_res : ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) =
      ∏ ζ ∈ E, ‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ := by
    have h1 := congrArg norm hresC
    rw [Complex.norm_intCast, norm_prod] at h1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
    exact h1
  let ω : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (r : ℂ))
  have hprim_r := Complex.isPrimitiveRoot_exp r (by omega)
  have hω_eq : ∀ k : ℕ, ω k = (Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))) ^ k := by
    intro k; dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hE_sub : E ⊆ (Finset.range r).image ω := by
    have : NeZero r := ⟨by omega⟩
    intro ζ hζ
    have hζr : ζ ^ r = 1 := ((hEmem ζ).mp hζ).1
    obtain ⟨k, hk_lt, rfl⟩ := hprim_r.eq_pow_of_pow_eq_one hζr
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hω_eq k⟩
  have hω_inj : Set.InjOn ω (Finset.range r : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [hω_eq k₁, hω_eq k₂] at heq
    exact hprim_r.injOn_pow hk₁ hk₂ heq
  have hsum_le : ∑ ζ ∈ E, ‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2 ≤
      ((M : ℝ) * (r : ℝ)) ^ 2 := by
    calc ∑ ζ ∈ E, ‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2
        ≤ ∑ ζ ∈ (Finset.range r).image ω,
            ‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ => sq_nonneg _
      _ = ∑ k ∈ Finset.range r,
            ‖Polynomial.eval (ω k) ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2 :=
          Finset.sum_image hω_inj
      _ = (r : ℝ) * ∑ i ∈ Finset.range r, ((c i : ℝ) ^ 2) := coeffPoly_parseval hr c
      _ ≤ (r : ℝ) * ∑ _i ∈ Finset.range r, ((M : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
          have h1 : |(c i : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hcM i (Finset.mem_range.mp hi)
          have h2 : |(c i : ℝ)| ≤ |(M : ℝ)| :=
            h1.trans_eq (abs_of_nonneg (Nat.cast_nonneg M)).symm
          exact sq_le_sq.mpr h2
      _ = ((M : ℝ) * (r : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hw_sum : ∑ _ζ ∈ E, (1 / (e : ℝ)) = 1 := by
    rw [Finset.sum_const, hEcard, nsmul_eq_mul, one_div, mul_inv_cancel₀ heR.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted E (fun _ => 1 / (e : ℝ))
    (fun ζ => ‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2)
    (fun _ _ => by positivity) hw_sum (fun _ _ => sq_nonneg _)
  have hprod_rpow : ∀ (s : Finset ℂ) (f : ℂ → ℝ) (y : ℝ), (∀ x ∈ s, 0 ≤ f x) →
      (∏ x ∈ s, f x) ^ y = ∏ x ∈ s, (f x) ^ y := by
    intro s f y hf
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
  have hlhs : ∏ ζ ∈ E, (‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2) ^ (1 / (e : ℝ)) =
      (((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) ^ 2) ^ (1 / (e : ℝ)) := by
    rw [hnorm_res, ← Finset.prod_pow, hprod_rpow E _ _ (fun _ _ => sq_nonneg _)]
  have hrhs : ∑ ζ ∈ E, (1 / (e : ℝ)) * ‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2 ≤
      ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ 2 := by
    rw [← Finset.mul_sum, div_pow, Real.sq_sqrt heR.le]
    calc (1 / (e : ℝ)) * ∑ ζ ∈ E, ‖Polynomial.eval ζ ((coeffPoly r c).map (Int.castRingHom ℂ))‖ ^ 2
        ≤ (1 / (e : ℝ)) * ((M : ℝ) * (r : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((M : ℝ) * (r : ℝ)) ^ 2 / (e : ℝ) := by ring
  have hcomb : (((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) ^ 2) ^ (1 / (e : ℝ)) ≤
      ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ 2 := le_trans (hlhs ▸ hamgm) hrhs
  have hpow_e : ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) ^ 2 ≤
      (((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hcomb e
    rw [← Real.rpow_natCast _ e, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ heR.ne',
      Real.rpow_one] at h1
    calc ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) ^ 2
        ≤ (((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ 2) ^ e := h1
      _ = (((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 e]
  have hnn1 : 0 ≤ ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) :=
    Nat.cast_nonneg _
  have hnn2 : 0 ≤ ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e := by positivity
  nlinarith

/-- **Pillar 1.5 — Global Two-Sided Denominator Sandwich for Arbitrary Bounded-Dictionary Equal-Signature Block Orderings:**
For ANY `r > 1`, equal-signature blocks `B_0, ..., B_{r-1}` of length `ℓ`, sum `s` with
`U = 2^s > V = 3^ℓ`, `Δ = U - V`, `q_i = q_0 + T c_i`, `|c_i| ≤ M` (`M ≥ 1`), `Nat.Coprime T D`,
and `1 ≤ e = activeModeCount r c`:
1. `V ^ e ≤ R_h(U, V) ≤ (U + V) ^ e`,
2. `redDenom 3 a ∣ Δ * R_h(U, V)`,
3. `(V * √e / (M * r)) ^ e ≤ redDenom 3 a ≤ Δ * R_h(U, V) ≤ Δ * (U + V) ^ e`. -/
theorem global_bounded_dictionary_denom_sandwich {r ell s M : ℕ} (hr : 1 < r)
    (hVU : 3 ^ ell < 2 ^ s) (hM : 1 ≤ M)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (q0 T : ℤ) (c : ℕ → ℤ) (hq : ∀ i < r, cycQ 3 (B i) = q0 + T * c i)
    (hcM : ∀ i < r, |c i| ≤ M)
    (hT : Nat.Coprime T.natAbs (cycD 3 (((List.range r).map B).flatten)).natAbs)
    (he : 1 ≤ activeModeCount r c) :
    let a := ((List.range r).map B).flatten
    let U : ℕ := 2 ^ s
    let V : ℕ := 3 ^ ell
    let Δ : ℕ := U - V
    let e : ℕ := activeModeCount r c
    let Rh : ℤ := activeHomog r c (U : ℤ) (V : ℤ)
    (V : ℤ) ^ e ≤ Rh ∧ Rh ≤ ((U + V : ℕ) : ℤ) ^ e ∧
    redDenom 3 a ∣ Δ * Rh.natAbs ∧
    ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ))) ^ e ≤ (redDenom 3 a : ℝ) ∧
    (redDenom 3 a : ℝ) ≤ (Δ : ℝ) * (Rh : ℝ) ∧
    (Δ : ℝ) * (Rh : ℝ) ≤ (Δ : ℝ) * ((U + V : ℕ) : ℝ) ^ e := by
  dsimp only
  set a := ((List.range r).map B).flatten with ha_def
  set U : ℕ := 2 ^ s with hU_def
  set V : ℕ := 3 ^ ell with hV_def
  set Δ : ℕ := U - V with hΔ_def
  set e : ℕ := activeModeCount r c with he_def
  set Rh : ℤ := activeHomog r c (U : ℤ) (V : ℤ) with hRh_def
  set Sh : ℤ := inactiveHomog r c (U : ℤ) (V : ℤ) with hSh_def
  have hV_posZ : (0 : ℤ) < (V : ℤ) := by positivity
  have hVU_Z : (V : ℤ) < (U : ℤ) := by exact_mod_cast hVU
  have hRh_ge : (V : ℤ) ^ e ≤ Rh := activeHomog_ge_pow (by omega) c hV_posZ hVU_Z
  have hRh_le : Rh ≤ ((U + V : ℕ) : ℤ) ^ e := by
    simpa [Nat.cast_add] using activeHomog_le_add_pow (by omega) c hV_posZ hVU_Z
  have hRh_pos : 0 < Rh := activeHomog_pos (by omega) c hV_posZ hVU_Z
  have ha_len : a.length = r * ell := flatten_range_length_41b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_41b B s (fun i => (hB i).2) r
  have hD_nat : (cycD 3 a).natAbs = Δ * lucasQuot U V r := by
    have hD_eq : cycD 3 a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
      unfold cycD
      rw [ha_sum, ha_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r), hU_def, hV_def]
      push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
    rw [hD_eq, Int.natAbs_natCast, lucasQuot_mul_sub_41b hVU.le r]
  have hRhSh : Rh * Sh = (lucasQuot U V r : ℤ) := activeHomog_mul_inactiveHomog (by omega) c U V
  have hSh_pos : 0 < Sh := by
    have hFr_pos : (0 : ℤ) < (lucasQuot U V r : ℤ) := by
      have : 0 < U ^ r - V ^ r := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by omega))
      rw [← lucasQuot_mul_sub_41b hVU.le r] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    nlinarith
  have hFr_nat : lucasQuot U V r = Rh.natAbs * Sh.natAbs := by
    have h1 := congrArg Int.natAbs hRhSh
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1.symm
  have hD_fact : (cycD 3 a).natAbs = Δ * Rh.natAbs * Sh.natAbs := by
    rw [hD_nat, hFr_nat]; ring
  -- Inactive factor Sh divides C_h(U, V) and hence Q(a)
  have hSh_dvd_Ch : Sh ∣ homogEval (coeffPoly r c) (r - 1) (U : ℤ) (V : ℤ) := by
    obtain ⟨C1, hC1⟩ := inactivePoly_dvd_coeffPoly (by omega : 1 ≤ r) c
    have hdeg_inact : ∑ d ∈ inactiveDivisors r c, Nat.totient d = r - 1 - e := by
      have htot := Nat.sum_totient r
      have h1mem : 1 ∈ Nat.divisors r := Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩
      have hsum_all : ∑ d ∈ (Nat.divisors r).erase 1, Nat.totient d = r - 1 := by
        have hadd := Finset.add_sum_erase (Nat.divisors r) Nat.totient h1mem
        rw [Nat.totient_one, htot] at hadd; omega
      have hdisj : Disjoint (activeDivisors r c) (inactiveDivisors r c) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        exact (mem_activeDivisors.mp h1).2 (mem_inactiveDivisors.mp h2).2
      have hunion : activeDivisors r c ∪ inactiveDivisors r c = (Nat.divisors r).erase 1 := by
        ext d; simp only [Finset.mem_union, mem_activeDivisors, mem_inactiveDivisors]; tauto
      have hadd := Finset.sum_union hdisj (f := Nat.totient)
      rw [hunion, hsum_all] at hadd
      change r - 1 = e + ∑ d ∈ inactiveDivisors r c, Nat.totient d at hadd
      omega
    have hC1_deg : C1.natDegree ≤ e := by
      by_cases hC10 : C1 = 0
      · simp [hC10]
      · have h1 := congrArg Polynomial.natDegree hC1
        rw [(inactivePoly_monic r c).natDegree_mul' hC10, inactivePoly_natDegree, hdeg_inact] at h1
        have hle := coeffPoly_natDegree_le (by omega : 1 ≤ r) c
        omega
    have hadd_deg : (∑ d ∈ inactiveDivisors r c, Nat.totient d) + e = r - 1 := by
      have he_le : e ≤ r - 1 := by
        have htot := Nat.sum_totient r
        have h1mem : 1 ∈ Nat.divisors r := Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩
        have hsum_all : ∑ d ∈ (Nat.divisors r).erase 1, Nat.totient d = r - 1 := by
          have hadd := Finset.add_sum_erase (Nat.divisors r) Nat.totient h1mem
          rw [Nat.totient_one, htot] at hadd; omega
        have hsub : activeDivisors r c ⊆ (Nat.divisors r).erase 1 :=
          fun d hd => (mem_activeDivisors.mp hd).1
        calc e = ∑ d ∈ activeDivisors r c, Nat.totient d := rfl
          _ ≤ ∑ d ∈ (Nat.divisors r).erase 1, Nat.totient d :=
            Finset.sum_le_sum_of_subset hsub
          _ = r - 1 := hsum_all
      omega
    refine ⟨homogEval C1 e (U : ℤ) (V : ℤ), ?_⟩
    rw [hC1, ← hadd_deg,
      homogEval_mul (inactivePoly r c) C1 _ e (inactivePoly_natDegree r c).le hC1_deg (U : ℤ) (V : ℤ)]
    rfl
  have hSh_dvd_Q : Sh.natAbs ∣ (cycQ 3 a).natAbs := by
    have hQrec := ordered_block_recursion_exact (by omega : 1 ≤ r) B hB q0 T c hq
    have hZ : Sh ∣ cycQ 3 a := by
      rw [hQrec]
      refine dvd_add ?_ (dvd_mul_of_dvd_right hSh_dvd_Ch T)
      exact dvd_mul_of_dvd_right ⟨Rh, by rw [← hRhSh]; ring⟩ q0
    exact Int.natCast_dvd.mp (by rwa [Int.natAbs_of_nonneg hSh_pos.le])
  have hSh_dvd_g : Sh.natAbs ∣ Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs :=
    Nat.dvd_gcd ⟨Δ * Rh.natAbs, by rw [hD_fact]; ring⟩ hSh_dvd_Q
  have hred_dvd : redDenom 3 a ∣ Δ * Rh.natAbs := by
    obtain ⟨k, hk⟩ := hSh_dvd_g
    have hSh_nat_pos : 0 < Sh.natAbs := Int.natAbs_pos.mpr hSh_pos.ne'
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hSh_nat_pos
    calc Δ * Rh.natAbs * Sh.natAbs = (cycD 3 a).natAbs := hD_fact.symm
      _ = redDenom 3 a * Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = redDenom 3 a * (Sh.natAbs * k) := by rw [hk]
      _ = redDenom 3 a * k * Sh.natAbs := by ring
  -- Lower bound: Rh / gcd(Q, Rh) ∣ redDenom 3 a, and gcd(Q, Rh) ∣ |Res| ≤ (M r / √e)^e
  have hg_dvd_res := cyclotomic_resultant_divisibility hr hVU B hB q0 T c hq hT
  obtain ⟨hres_ne, hres_bound⟩ := resultant_parseval_amgm_bound (by omega : 1 ≤ r) c hcM he
  set gR := Nat.gcd (cycQ 3 a).natAbs Rh.natAbs with hgR_def
  have hgR_le_res : gR ≤ (Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hres_ne) hg_dvd_res
  -- Show Rh.natAbs ≤ redDenom 3 a * gR
  have hRh_le_red_gR : Rh.natAbs ≤ redDenom 3 a * gR := by
    have hK_eq : (cycD 3 a).natAbs = Rh.natAbs * (Δ * Sh.natAbs) := by rw [hD_fact]; ring
    have hgcd_dvd : Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs ∣ gR * (Δ * Sh.natAbs) := by
      rw [hK_eq, hgR_def, Nat.gcd_comm (cycQ 3 a).natAbs Rh.natAbs, ← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have hD_pos : 0 < (cycD 3 a).natAbs := by
      rw [hD_fact]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hRh_pos.ne'))
        (Int.natAbs_pos.mpr hSh_pos.ne')
    have hK_pos : 0 < Δ * Sh.natAbs := Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hSh_pos.ne')
    have hle1 : Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs ≤ gR * (Δ * Sh.natAbs) :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hRh_pos.ne')) hK_pos) hgcd_dvd
    have hmul : Rh.natAbs * (Δ * Sh.natAbs) ≤ redDenom 3 a * gR * (Δ * Sh.natAbs) := by
      calc Rh.natAbs * (Δ * Sh.natAbs) = (cycD 3 a).natAbs := hK_eq.symm
        _ = redDenom 3 a * Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        _ ≤ redDenom 3 a * (gR * (Δ * Sh.natAbs)) := Nat.mul_le_mul_left _ hle1
        _ = redDenom 3 a * gR * (Δ * Sh.natAbs) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hK_pos
  have hlow : ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ))) ^ e ≤ (redDenom 3 a : ℝ) := by
    have hMr_pos : (0 : ℝ) < (M : ℝ) * (r : ℝ) := by positivity
    have hsq_pos : (0 : ℝ) < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < e))
    have hden_pos : (0 : ℝ) < ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e := by positivity
    have h1 : (V : ℝ) ^ e ≤ (redDenom 3 a : ℝ) * ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e := by
      calc (V : ℝ) ^ e ≤ (Rh : ℝ) := by exact_mod_cast hRh_ge
        _ = (Rh.natAbs : ℝ) := by
            have hZ : (Rh.natAbs : ℤ) = Rh := Int.natAbs_of_nonneg hRh_pos.le
            rw [← Int.cast_natCast, hZ]
        _ ≤ (redDenom 3 a : ℝ) * (gR : ℝ) := by exact_mod_cast hRh_le_red_gR
        _ ≤ (redDenom 3 a : ℝ) * ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hgR_le_res) (by positivity)
        _ ≤ (redDenom 3 a : ℝ) * ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e :=
          mul_le_mul_of_nonneg_left hres_bound (by positivity)
    have hdiv_eq : ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ))) ^ e =
        (V : ℝ) ^ e / ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e := by
      rw [← div_pow]; congr 1; field_simp [hMr_pos.ne', hsq_pos.ne']
    rw [hdiv_eq, div_le_iff₀ hden_pos]
    exact h1
  have hup1 : (redDenom 3 a : ℝ) ≤ (Δ : ℝ) * (Rh : ℝ) := by
    have hle_nat : redDenom 3 a ≤ Δ * Rh.natAbs :=
      Nat.le_of_dvd (Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hRh_pos.ne')) hred_dvd
    have hcast : (Rh.natAbs : ℝ) = (Rh : ℝ) := by
      have hZ : (Rh.natAbs : ℤ) = Rh := Int.natAbs_of_nonneg hRh_pos.le
      rw [← Int.cast_natCast, hZ]
    rw [← hcast]
    exact_mod_cast hle_nat
  have hup2 : (Δ : ℝ) * (Rh : ℝ) ≤ (Δ : ℝ) * ((U + V : ℕ) : ℝ) ^ e :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hRh_le) (by positivity)
  exact ⟨hRh_ge, hRh_le, hred_dvd, hlow, hup1, hup2⟩

/-! ### 1.6 Primitivity Forces `lcm(activeDivisors) = r`, `e → ∞`, Unconditional Divergence, & Near-Total Cancellation Classification -/

private lemma odd_le_totient_sq : ∀ d : ℕ, 1 ≤ d → Odd d → d ≤ (Nat.totient d) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hodd
    by_cases hd1 : d = 1
    · subst hd1; norm_num
    · have hp := Nat.minFac_prime hd1
      set p := d.minFac with hp_def
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        rcases eq_or_lt_of_le hp2 with h2 | hgt
        · rw [← h2] at hp_odd; exact absurd hp_odd (by decide)
        · exact hgt
      set k := d.factorization p with hk_def
      have hk_pos : 1 ≤ k := by
        have := Nat.Prime.dvd_iff_one_le_factorization hp (by omega) |>.mp hp_dvd
        exact this
      set pk := p ^ k with hpk_def
      set m := d / pk with hm_def
      have hpk_dvd : pk ∣ d := Nat.ordProj_dvd d p
      have hd_eq : d = pk * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime pk m := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hm_lt : m < d := by
        have hpk_gt1 : 1 < pk := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < pk * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = d := hd_eq.symm
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨pk, by rw [hd_eq, mul_comm]⟩
      have ihm := ih m hm_lt hm_pos hm_odd
      have hpk_le : pk ≤ (Nat.totient pk) ^ 2 := by
        rw [hpk_def, Nat.totient_prime_pow hp hk_pos, mul_pow, ← pow_mul]
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          have hp_eq : p = (p - 1) + 1 := by omega
          nlinarith
        have hpow_le : p ^ (k - 1) ≤ p ^ ((k - 1) * 2) :=
          Nat.pow_le_pow_right hp.pos (by omega)
        calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
          _ ≤ p ^ ((k - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hp_sq
      rw [hd_eq, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hpk_le ihm

private lemma le_two_mul_totient_sq {d : ℕ} (hd : 1 ≤ d) : d ≤ 2 * (Nat.totient d) ^ 2 := by
  set k := d.factorization 2 with hk_def
  set m := d / 2 ^ k with hm_def
  have h2k_dvd : 2 ^ k ∣ d := Nat.ordProj_dvd d 2
  have hd_eq : d = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_ordCompl Nat.prime_two (by omega)).pow_left k
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) h2k_dvd) (pow_pos (by decide) k)
  have hm_odd : Odd m := by
    have hnot2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hm_le := odd_le_totient_sq m hm_pos hm_odd
  by_cases hk0 : k = 0
  · have hdm : d = m := by rw [hd_eq, hk0, pow_zero, one_mul]
    rw [hdm]; nlinarith
  · have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp only [Nat.reduceSub, mul_one]
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [hd_eq, Nat.totient_mul hcop, mul_pow]
    exact (Nat.mul_le_mul h2k_le hm_le).trans_eq (by ring)

/-- **Pillar 1.6a — Primitivity Forces `lcm(activeDivisors) = r` and Unbounded Active Mode Count `e → ∞`:**
For any `r > 1` and primitive cyclic sequence `c : ℕ → ℤ`:
1. `(activeDivisors r c).lcm id = r`,
2. `1 ≤ activeModeCount r c`,
3. For every `B : ℕ`, once `r > (Finset.Icc 1 (2 * B ^ 2)).lcm id`, `B < activeModeCount r c`! -/
theorem primitive_seq_lcm_activeDivisors {r : ℕ} (hr : 1 < r) {c : ℕ → ℤ}
    (hc : IsPrimitiveSeq r c) :
    (activeDivisors r c).lcm id = r ∧ 1 ≤ activeModeCount r c := by
  set L := (activeDivisors r c).lcm id with hL_def
  have hL_dvd_r : L ∣ r := by
    refine Finset.lcm_dvd fun d hd => ?_
    exact (Nat.mem_divisors.mp (Finset.mem_erase.mp (mem_activeDivisors.mp hd).1).2).1
  have hL_pos : 1 ≤ L := Nat.pos_of_dvd_of_pos hL_dvd_r (by omega)
  have hL_le : L ≤ r := Nat.le_of_dvd (by omega) hL_dvd_r
  have hL_eq : L = r := by
    by_contra hne
    have hL_lt : L < r := lt_of_le_of_ne hL_le hne
    -- Show (X^r - 1) ∣ (X^L - 1) * coeffPoly r c in ℤ[X]
    set P : ℤ[X] := (Polynomial.X ^ L - 1) * coeffPoly r c with hP_def
    have hdvdQ : (Polynomial.X ^ r - 1 : ℚ[X]) ∣ P.map (Int.castRingHom ℚ) := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < r) ℚ]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro d₁ hd₁ d₂ hd₂ hneq
        have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
        have hd2_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
        change IsCoprime (Polynomial.cyclotomic d₁ ℚ) (Polynomial.cyclotomic d₂ ℚ)
        have hirr1 := Polynomial.cyclotomic.irreducible_rat hd1_pos
        have hirr2 := Polynomial.cyclotomic.irreducible_rat hd2_pos
        rw [hirr1.coprime_iff_not_dvd]
        intro hdvd
        have heq := Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic d₁ ℚ)
          (Polynomial.cyclotomic.monic d₂ ℚ) (hirr1.associated_of_dvd hirr2 hdvd)
        have hζ := Complex.isPrimitiveRoot_exp d₁ hd1_pos.ne'
        have h0 : Polynomial.eval (Complex.exp (2 * Real.pi * Complex.I / d₁))
            (Polynomial.cyclotomic d₂ ℂ) = 0 := by
          have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) heq
          rw [Polynomial.map_cyclotomic, Polynomial.map_cyclotomic] at hmap
          rw [← hmap]
          exact ((Polynomial.isRoot_cyclotomic_iff_charZero hd1_pos).mpr hζ).eq_zero
        exact hneq (hζ.unique ((Polynomial.isRoot_cyclotomic_iff_charZero hd2_pos).mp h0))
      · intro d hd
        rw [hP_def, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_one]
        by_cases hd1 : d = 1
        · subst hd1
          refine dvd_mul_of_dvd_left ?_ _
          rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < L) ℚ]
          exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨one_dvd L, by omega⟩)
        · by_cases hact : d ∈ activeDivisors r c
          · refine dvd_mul_of_dvd_left ?_ _
            have hdL : d ∣ L := Finset.dvd_lcm hact
            rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < L) ℚ]
            exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hdL, by omega⟩)
          · refine dvd_mul_of_dvd_right ?_ _
            have hdvdZ : Polynomial.cyclotomic d ℤ ∣ coeffPoly r c := by
              by_contra hndvd
              exact hact (mem_activeDivisors.mpr ⟨Finset.mem_erase.mpr ⟨hd1, hd⟩, hndvd⟩)
            have hmap := Polynomial.map_dvd (Int.castRingHom ℚ) hdvdZ
            rwa [Polynomial.map_cyclotomic] at hmap
    have hdvdZ : (Polynomial.X ^ r - 1 : ℤ[X]) ∣ P := by
      have hmon : (Polynomial.X ^ r - 1 : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
      have hmap : (Polynomial.X ^ r - 1 : ℤ[X]).map (Int.castRingHom ℚ) = Polynomial.X ^ r - 1 := by
        simp
      exact monic_dvd_int_of_dvd_rat hmon (hmap.symm ▸ hdvdQ)
    obtain ⟨Q_p, hQp⟩ := hdvdZ
    have hQp_deg : ∀ k, L ≤ k → Q_p.coeff k = 0 := by
      intro k hk
      by_cases hQ0 : Q_p = 0
      · simp [hQ0]
      · have hP_deg : P.natDegree ≤ L + (r - 1) := by
          rw [hP_def]
          refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ?_ (coeffPoly_natDegree_le (by omega) c))
          rw [← Polynomial.C_1]
          exact (Polynomial.natDegree_X_pow_sub_C (n := L) (a := (1 : ℤ))).le
        have hmon : (Polynomial.X ^ r - 1 : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
        have hdeg_mul : P.natDegree = r + Q_p.natDegree := by
          rw [hQp, hmon.natDegree_mul' hQ0, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
        have hlt : Q_p.natDegree < k := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have hP_coeff : ∀ k : ℕ, P.coeff k =
        (if L ≤ k then (coeffPoly r c).coeff (k - L) else 0) - (coeffPoly r c).coeff k := by
      intro k
      rw [hP_def, sub_mul, one_mul, Polynomial.coeff_sub, mul_comm (Polynomial.X ^ L),
        Polynomial.coeff_mul_X_pow']
    have hRHS_coeff : ∀ k : ℕ, ((Polynomial.X ^ r - 1) * Q_p).coeff k =
        (if r ≤ k then Q_p.coeff (k - r) else 0) - Q_p.coeff k := by
      intro k
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_comm (Polynomial.X ^ r),
        Polynomial.coeff_mul_X_pow']
    have hQ_small : ∀ j < L, Q_p.coeff j = c j := by
      intro j hj
      have h1 := congrArg (fun f => f.coeff j) hQp
      have hLj : ¬ L ≤ j := by omega
      have hrj : ¬ r ≤ j := by omega
      have hjr : j < r := by omega
      rw [hP_coeff, hRHS_coeff] at h1
      simp only [hLj, hrj, ↓reduceIte] at h1
      rw [coeffPoly_coeff] at h1
      simp only [hjr, ↓reduceIte] at h1
      linarith
    obtain ⟨i, hi_lt, hi_ne⟩ := hc L hL_pos hL_lt
    by_cases hiL : i + L < r
    · have hmod : (i + L) % r = i + L := Nat.mod_eq_of_lt hiL
      have h1 := congrArg (fun f => f.coeff (i + L)) hQp
      have hL1 : L ≤ i + L := by omega
      have hr1 : ¬ r ≤ i + L := by omega
      rw [hP_coeff, hRHS_coeff, hQp_deg (i + L) (by omega), Nat.add_sub_cancel,
        coeffPoly_coeff, coeffPoly_coeff] at h1
      simp only [hL1, hr1, hi_lt, hiL, ↓reduceIte] at h1
      rw [hmod] at hi_ne
      exact hi_ne (by linarith)
    · set j := i + L - r with hj_def
      have hj_lt : j < L := by omega
      have hmod : (i + L) % r = j := by
        have : i + L = r + j := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h1 := congrArg (fun f => f.coeff (r + j)) hQp
      have hL1 : L ≤ r + j := by omega
      have hr1 : r ≤ r + j := by omega
      have hrj : ¬ r + j < r := by omega
      rw [hP_coeff, hRHS_coeff, hQp_deg (r + j) (by omega), Nat.add_sub_cancel_left,
        hQ_small j hj_lt, show r + j - L = i by omega, coeffPoly_coeff, coeffPoly_coeff] at h1
      simp only [hL1, hr1, hi_lt, hrj, ↓reduceIte] at h1
      rw [hmod] at hi_ne
      exact hi_ne (by linarith)
  refine ⟨hL_eq, ?_⟩
  by_contra h0
  have he0 : activeModeCount r c = 0 := by omega
  have hempty : activeDivisors r c = ∅ := by
    by_contra hne
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_activeDivisors.mp hd).1).2
    have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd_pos
    have hle : Nat.totient d ≤ activeModeCount r c :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd
    omega
  rw [hL_def, hempty, Finset.lcm_empty] at hL_eq
  omega

/-- **Pillar 1.6b — Uniform Lower Bound on Active Modes `e → ∞` as `r → ∞`:** -/
theorem activeModeCount_gt_of_primitive {B : ℕ} :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ c : ℕ → ℤ, IsPrimitiveSeq r c → B < activeModeCount r c := by
  set M₀ := (Finset.Icc 1 (2 * B ^ 2)).lcm id with hM₀_def
  refine ⟨max 2 (M₀ + 1), le_max_left _ _, fun r hr c hc => ?_⟩
  have hr1 : 1 < r := by omega
  have hrM : M₀ < r := by omega
  obtain ⟨hlcm, _⟩ := primitive_seq_lcm_activeDivisors hr1 hc
  by_contra hle
  push Not at hle
  have hsub : activeDivisors r c ⊆ Finset.Icc 1 (2 * B ^ 2) := by
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_activeDivisors.mp hd).1).2
    have hphi_le : Nat.totient d ≤ B := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd) hle
    have hd_le : d ≤ 2 * B ^ 2 :=
      le_trans (le_two_mul_totient_sq hd_pos) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hphi_le 2))
    exact Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
  have hdvd : r ∣ M₀ := by
    rw [← hlcm]
    exact Finset.lcm_dvd fun d hd => Finset.dvd_lcm (hsub hd)
  have hM₀_pos : 0 < M₀ := by
    by_contra h0
    have hM0 : M₀ = 0 := by omega
    rw [hM0] at hdvd
    -- Actually Finset.lcm of positive numbers is positive
    have : ∃ d ∈ Finset.Icc 1 (2 * B ^ 2), id d = 0 := Finset.lcm_eq_zero_iff.mp hM0
    rcases this with ⟨d, hd, hd0⟩
    simp only [Finset.mem_Icc, id_eq] at hd hd0
    omega
  have hr_le : r ≤ M₀ := Nat.le_of_dvd hM₀_pos hdvd
  omega

/-- Helper: in the ceiling corridor `V < U` and `U^r < 2 V^r`, we ALWAYS have `r < V`! -/
private lemma r_lt_V_of_ceiling_corridor {r U V : ℕ} (hr : 1 ≤ r) (hVU : V < U)
    (hcorr : U ^ r < 2 * V ^ r) : r < V := by
  have hV1 : V + 1 ≤ U := hVU
  have hbern : V ^ r + r * V ^ (r - 1) ≤ (V + 1) ^ r := by
    clear hcorr hVU hV1
    induction r with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have ih' := ih (by omega)
        simp only [Nat.add_sub_cancel] at ih'
        have h1 : (V + 1) ^ (k + 2) = (V + 1) ^ (k + 1) * (V + 1) := pow_succ _ _
        rw [h1]
        have h2 : (V ^ (k + 1) + (k + 1) * V ^ k) * (V + 1) ≤ (V + 1) ^ (k + 1) * (V + 1) :=
          Nat.mul_le_mul_right (V + 1) ih'
        have h3 : V ^ (k + 2) + (k + 2) * V ^ (k + 1) ≤ (V ^ (k + 1) + (k + 1) * V ^ k) * (V + 1) := by
          have hpow : V ^ (k + 2) = V ^ (k + 1) * V := pow_succ _ _
          have hpow2 : V ^ (k + 1) = V ^ k * V := pow_succ _ _
          calc V ^ (k + 2) + (k + 2) * V ^ (k + 1)
              ≤ V ^ (k + 2) + (k + 2) * V ^ (k + 1) + (k + 1) * V ^ k := Nat.le_add_right _ _
            _ = (V ^ (k + 1) + (k + 1) * V ^ k) * (V + 1) := by rw [hpow, hpow2]; ring
        exact le_trans h3 h2
  have hle : V ^ r + r * V ^ (r - 1) < 2 * V ^ r :=
    lt_of_le_of_lt (le_trans hbern (Nat.pow_le_pow_left hV1 r)) hcorr
  have hlt : r * V ^ (r - 1) < V * V ^ (r - 1) := by
    have hpow : V ^ r = V * V ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
    omega
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Pillar 1.7 — Unconditional Denominator Divergence Across ALL Bounded-Dictionary Equal-Signature Block Orderings:**
For EVERY bound `M ≥ 1` and EVERY target `N : ℕ`, there exists `r₀ : ℕ` such that for EVERY
`r ≥ r₀`, EVERY ceiling-corridor `(ℓ, s)` (`3^ℓ < 2^s` and `2^{r s} < 2 · 3^{r ℓ}`), and EVERY
`r`-block word `a = ((List.range r).map B).flatten` with equal-signature blocks, `q_i = q_0 + T c_i`,
`|c_i| ≤ M`, `Nat.Coprime T D`, and primitive block-coefficient sequence `c` (regardless of how blocks
are scrambled!): **`N < redDenom 3 a`**! -/
theorem unconditional_bounded_dictionary_denom_divergence (M N : ℕ) (hM : 1 ≤ M) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ ell s : ℕ,
      3 ^ ell < 2 ^ s → 2 ^ (r * s) < 2 * 3 ^ (r * ell) →
      ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s) →
      ∀ (q0 T : ℤ) (c : ℕ → ℤ), (∀ i < r, cycQ 3 (B i) = q0 + T * c i) →
      (∀ i < r, |c i| ≤ M) →
      Nat.Coprime T.natAbs (cycD 3 (((List.range r).map B).flatten)).natAbs →
      IsPrimitiveSeq r c →
      N < redDenom 3 (((List.range r).map B).flatten) := by
  set B_e := max (4 * M ^ 2) N with hBe_def
  obtain ⟨r₀, hr₀2, hr₀⟩ := activeModeCount_gt_of_primitive (B := B_e)
  refine ⟨r₀, hr₀2, fun r hr ell s hVU hcorr B hB q0 T c hq hcM hT hc_prim => ?_⟩
  have he_gt : B_e < activeModeCount r c := hr₀ r hr c hc_prim
  set e := activeModeCount r c with he_def
  have he1 : 1 ≤ e := by omega
  have hsand := global_bounded_dictionary_denom_sandwich (by omega : 1 < r) hVU hM B hB q0 T c hq hcM hT he1
  have hcorr' : (2 ^ s) ^ r < 2 * (3 ^ ell) ^ r := by
    rwa [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
  have hr_lt_V : r < 3 ^ ell := r_lt_V_of_ceiling_corridor (by omega) hVU hcorr'
  have hbase_ge2 : (2 : ℝ) ≤ ((3 ^ ell : ℕ) : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ)) := by
    have hMr_pos : (0 : ℝ) < (M : ℝ) * (r : ℝ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast (by omega : 0 < r))
    rw [le_div_iff₀ hMr_pos]
    have hsqrt_ge : (2 : ℝ) * (M : ℝ) ≤ Real.sqrt (e : ℝ) := by
      have hsq : ((2 : ℝ) * (M : ℝ)) ^ 2 ≤ (e : ℝ) := by
        have : 4 * M ^ 2 ≤ e := by omega
        have hcast : ((4 * M ^ 2 : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast this
        push_cast at hcast
        linarith
      calc (2 : ℝ) * (M : ℝ) = Real.sqrt (((2 : ℝ) * (M : ℝ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (e : ℝ) := Real.sqrt_le_sqrt hsq
    have hr_le_V : (r : ℝ) ≤ ((3 ^ ell : ℕ) : ℝ) := by exact_mod_cast hr_lt_V.le
    nlinarith
  have hpow2 : (2 : ℝ) ^ e ≤ (redDenom 3 (((List.range r).map B).flatten) : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) hbase_ge2 e) hsand.2.2.2.1
  have hN_lt_2e : (N : ℝ) < (2 : ℝ) ^ e := by
    have h1 : N < e := by omega
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    have h3 : N < 2 ^ e := lt_trans h1 h2
    exact_mod_cast h3
  exact_mod_cast lt_of_lt_of_le hN_lt_2e hpow2

/-- **Pillar 1.8 — Exact Quantitative Classification of Near-Total Cancellation (`gcd(D, Q) = D^{1 - o(1)} ↔ e = o(r)`):**
1. Quantitative two-sided `log(redDenom 3 a) / log(cycD 3 a)` bounds in terms of `e / r`,
2. Exact asymptotic equivalence along ANY sequence of bounded-dictionary ceiling-corridor primitive
   block orderings with `r_n → ∞`:
   `log(redDenom 3 (a n)) / log(cycD 3 (a n)) → 0  ↔  e_n / r_n → 0`. -/
theorem near_total_cancellation_iff_sublinear_active_modes
    (M : ℕ) (hM : 1 ≤ M)
    (r ell s : ℕ → ℕ) (B : ℕ → ℕ → List ℕ) (q0 T : ℕ → ℤ) (c : ℕ → ℕ → ℤ)
    (hr_top : Tendsto r atTop atTop)
    (hVU : ∀ n, 3 ^ ell n < 2 ^ s n)
    (hcorr : ∀ n, 2 ^ (r n * s n) < 2 * 3 ^ (r n * ell n))
    (hB : ∀ n i, (B n i).length = ell n ∧ (B n i).sum = s n)
    (hq : ∀ n, ∀ i < r n, cycQ 3 (B n i) = q0 n + T n * c n i)
    (hcM : ∀ n, ∀ i < r n, |c n i| ≤ M)
    (hT : ∀ n, Nat.Coprime (T n).natAbs (cycD 3 (((List.range (r n)).map (B n)).flatten)).natAbs)
    (hc_prim : ∀ n, 1 < r n → IsPrimitiveSeq (r n) (c n)) :
    let a : ℕ → List ℕ := fun n => ((List.range (r n)).map (B n)).flatten
    Tendsto (fun n => Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ)) atTop (nhds 0) ↔
    Tendsto (fun n => (activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) atTop (nhds 0) := by
  dsimp only
  set a : ℕ → List ℕ := fun n => ((List.range (r n)).map (B n)).flatten with ha_def
  -- Key helper bounds for all n with r n ≥ 4
  have hbounds : ∀ n, 4 ≤ r n →
      let V : ℝ := ((3 ^ ell n : ℕ) : ℝ)
      let e : ℝ := (activeModeCount (r n) (c n) : ℝ)
      let rn : ℝ := (r n : ℝ)
      (0 < Real.log (cycD 3 (a n) : ℝ)) ∧
      ((e / rn) * ((1 / 2) * Real.log V + (1 / 2) * Real.log (e / rn) - Real.log (M : ℝ)) /
          (Real.log V + Real.log 2 / rn) ≤
        Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ)) ∧
      (Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ) ≤
        ((e + 1) / (rn - 1)) + (e / (rn - 1)) * (Real.log 3 / Real.log V)) ∧
      (rn < V) ∧ (0 < e) := by
    intro n hr4
    dsimp only
    have hr1 : 1 < r n := by omega
    have hprim := hc_prim n hr1
    obtain ⟨-, he1⟩ := primitive_seq_lcm_activeDivisors hr1 hprim
    have hsand := global_bounded_dictionary_denom_sandwich hr1 (hVU n) hM (B n) (hB n)
      (q0 n) (T n) (c n) (hq n) (hcM n) (hT n) he1
    set U : ℕ := 2 ^ s n with hU_def
    set V : ℕ := 3 ^ ell n with hV_def
    set e : ℕ := activeModeCount (r n) (c n) with he_def
    have hcorr' : U ^ r n < 2 * V ^ r n := by
      simpa [hU_def, hV_def, ← pow_mul, mul_comm (s n) (r n), mul_comm (ell n) (r n)] using hcorr n
    have hr_lt_V : r n < V := r_lt_V_of_ceiling_corridor (by omega) (hVU n) hcorr'
    have hV_ge5 : 5 ≤ V := by omega
    have hVR_gt1 : (1 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 1 < V)
    have hlogV_pos : 0 < Real.log (V : ℝ) := Real.log_pos hVR_gt1
    have hha_len : (a n).length = r n * ell n :=
      flatten_range_length_41b (B n) (ell n) (fun i => (hB n i).1) (r n)
    have hha_sum : (a n).sum = r n * s n :=
      flatten_range_sum_41b (B n) (s n) (fun i => (hB n i).2) (r n)
    have hD_eq : cycD 3 (a n) = ((U ^ r n - V ^ r n : ℕ) : ℤ) := by
      unfold cycD
      rw [hha_sum, hha_len, Nat.cast_sub (Nat.pow_le_pow_left (hVU n).le (r n))]
      push_cast; rw [← pow_mul, ← pow_mul, mul_comm (s n) (r n), mul_comm (ell n) (r n)]
    have hD_ge_V : V ^ (r n - 1) ≤ (cycD 3 (a n)).natAbs := by
      rw [hD_eq, Int.natAbs_natCast, ← lucasQuot_mul_sub_41b (hVU n).le (r n)]
      have h1 : 1 ≤ U - V := by have := hVU n; omega
      have h2 : V ^ (r n - 1) ≤ lucasQuot U V (r n) := by
        unfold lucasQuot
        have hmem : 0 ∈ Finset.range (r n) := Finset.mem_range.mpr (by omega)
        simpa using Finset.single_le_sum (f := fun t => U ^ t * V ^ (r n - 1 - t))
          (fun _ _ => Nat.zero_le _) hmem
      calc V ^ (r n - 1) = 1 * V ^ (r n - 1) := (one_mul _).symm
        _ ≤ (U - V) * lucasQuot U V (r n) := Nat.mul_le_mul h1 h2
    have hD_lt_2V : (cycD 3 (a n)).natAbs < 2 * V ^ (r n) := by
      rw [hD_eq, Int.natAbs_natCast]
      have : U ^ r n - V ^ r n < U ^ r n := Nat.sub_lt (pow_pos (by positivity) _) (pow_pos (by positivity) _)
      exact lt_trans this hcorr'
    have hD_posZ : 0 < cycD 3 (a n) := by
      rw [hD_eq]
      exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (hVU n) (by omega))
    have hDR_eq : (cycD 3 (a n) : ℝ) = ((cycD 3 (a n)).natAbs : ℝ) := by
      have hZ : ((cycD 3 (a n)).natAbs : ℤ) = cycD 3 (a n) := Int.natAbs_of_nonneg hD_posZ.le
      rw [← Int.cast_natCast, hZ]
    have hlogD_ge : ((r n - 1 : ℕ) : ℝ) * Real.log (V : ℝ) ≤ Real.log (cycD 3 (a n) : ℝ) := by
      rw [hDR_eq, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hD_ge_V)
    have hlogD_pos : 0 < Real.log (cycD 3 (a n) : ℝ) := by
      have h1 : (0 : ℝ) < ((r n - 1 : ℕ) : ℝ) * Real.log (V : ℝ) :=
        mul_pos (by exact_mod_cast (by omega : 0 < r n - 1)) hlogV_pos
      linarith
    have hlogD_le : Real.log (cycD 3 (a n) : ℝ) ≤ Real.log 2 + (r n : ℝ) * Real.log (V : ℝ) := by
      rw [hDR_eq, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr hD_posZ.ne') (by exact_mod_cast hD_lt_2V.le)
    have hred_pos : (0 : ℝ) < (redDenom 3 (a n) : ℝ) := by
      have h1 : (0 : ℝ) < ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r n : ℝ))) ^ e := by
        have : (0 : ℝ) < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < e))
        positivity
      exact lt_of_lt_of_le h1 hsand.2.2.2.1
    -- Lower bound on log(redDenom) / log(D)
    have hlog_low :
        ((e : ℝ) / (r n : ℝ)) *
          ((1 / 2) * Real.log (V : ℝ) + (1 / 2) * Real.log ((e : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)) /
            (Real.log (V : ℝ) + Real.log 2 / (r n : ℝ)) ≤
        Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ) := by
      have hbase_pos : (0 : ℝ) < (V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r n : ℝ)) := by
        have : (0 : ℝ) < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < e))
        positivity
      have hlog_b : (e : ℝ) * Real.log ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r n : ℝ))) ≤
          Real.log (redDenom 3 (a n) : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hbase_pos e) hsand.2.2.2.1
      have hrR_pos : (0 : ℝ) < (r n : ℝ) := by exact_mod_cast (by omega : 0 < r n)
      have heR_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
      have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hVR_pos : (0 : ℝ) < (V : ℝ) := by positivity
      have hlog_split : Real.log ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r n : ℝ))) =
          Real.log (V : ℝ) + (1 / 2) * Real.log (e : ℝ) - Real.log (M : ℝ) - Real.log (r n : ℝ) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hVR_pos.ne' (Real.sqrt_pos.mpr heR_pos).ne',
          Real.log_mul hMR_pos.ne' hrR_pos.ne', Real.log_sqrt heR_pos.le]
        ring
      have hlog_er : Real.log ((e : ℝ) / (r n : ℝ)) = Real.log (e : ℝ) - Real.log (r n : ℝ) :=
        Real.log_div heR_pos.ne' hrR_pos.ne'
      have hlog_r_lt_V : Real.log (r n : ℝ) < Real.log (V : ℝ) :=
        Real.log_lt_log hrR_pos (by exact_mod_cast hr_lt_V)
      have hinner_ge : (1 / 2) * Real.log (V : ℝ) + (1 / 2) * Real.log ((e : ℝ) / (r n : ℝ)) - Real.log (M : ℝ) ≤
          Real.log ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r n : ℝ))) := by
        rw [hlog_split, hlog_er]; linarith
      have hnum_le : (e : ℝ) * ((1 / 2) * Real.log (V : ℝ) + (1 / 2) * Real.log ((e : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)) ≤
          Real.log (redDenom 3 (a n) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hinner_ge heR_pos.le) hlog_b
      have hden_eq : Real.log 2 + (r n : ℝ) * Real.log (V : ℝ) =
          (r n : ℝ) * (Real.log (V : ℝ) + Real.log 2 / (r n : ℝ)) := by
        field_simp [hrR_pos.ne']; ring
      have hden_pos : 0 < Real.log (V : ℝ) + Real.log 2 / (r n : ℝ) := by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      by_cases hnum_nn : 0 ≤ (1 / 2) * Real.log (V : ℝ) + (1 / 2) * Real.log ((e : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)
      · calc ((e : ℝ) / (r n : ℝ)) *
              ((1 / 2) * Real.log (V : ℝ) + (1 / 2) * Real.log ((e : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)) /
              (Real.log (V : ℝ) + Real.log 2 / (r n : ℝ))
            = (e : ℝ) * ((1 / 2) * Real.log (V : ℝ) + (1 / 2) * Real.log ((e : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)) /
                (Real.log 2 + (r n : ℝ) * Real.log (V : ℝ)) := by
              rw [hden_eq]; field_simp [hrR_pos.ne', hden_pos.ne']
          _ ≤ Real.log (redDenom 3 (a n) : ℝ) / (Real.log 2 + (r n : ℝ) * Real.log (V : ℝ)) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ) := by
              have hlogred_nn : 0 ≤ Real.log (redDenom 3 (a n) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (show 1 ≤ redDenom 3 (a n) by
                  have := hred_pos; exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)))
              exact div_le_div_of_nonneg_left hlogred_nn hlogD_pos hlogD_le
      · push Not at hnum_nn
        have hLHS_neg : ((e : ℝ) / (r n : ℝ)) *
            ((1 / 2) * Real.log (V : ℝ) + (1 / 2) * Real.log ((e : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)) /
            (Real.log (V : ℝ) + Real.log 2 / (r n : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum_nn.le) hden_pos.le
        have hRHS_nn : 0 ≤ Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ) := by
          have hlogred_nn : 0 ≤ Real.log (redDenom 3 (a n) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ redDenom 3 (a n) by
              exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hred_pos)))
          exact div_nonneg hlogred_nn hlogD_pos.le
        exact le_trans hLHS_neg hRHS_nn
    -- Upper bound on log(redDenom) / log(D)
    have hlog_up : Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ) ≤
        (((e : ℝ) + 1) / ((r n : ℝ) - 1)) + ((e : ℝ) / ((r n : ℝ) - 1)) * (Real.log 3 / Real.log (V : ℝ)) := by
      have hU_lt_2V : U < 2 * V := by
        by_contra hge
        push Not at hge
        have h1 : (2 * V) ^ r n ≤ U ^ r n := Nat.pow_le_pow_left hge (r n)
        rw [mul_pow] at h1
        have h2r : 2 ≤ 2 ^ r n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : 2 * V ^ r n ≤ 2 ^ r n * V ^ r n := Nat.mul_le_mul_right _ h2r
        omega
      have hred_le_3V : (redDenom 3 (a n) : ℝ) ≤ (3 : ℝ) ^ e * (V : ℝ) ^ (e + 1) := by
        have hΔ_le_V : ((U - V : ℕ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast (by omega : U - V ≤ V)
        have hUV_le_3V : ((U + V : ℕ) : ℝ) ≤ 3 * (V : ℝ) := by exact_mod_cast (by omega : U + V ≤ 3 * V)
        calc (redDenom 3 (a n) : ℝ) ≤ ((U - V : ℕ) : ℝ) * ((U + V : ℕ) : ℝ) ^ e :=
              le_trans hsand.2.2.2.2.1 hsand.2.2.2.2.2
          _ ≤ (V : ℝ) * (3 * (V : ℝ)) ^ e :=
              mul_le_mul hΔ_le_V (pow_le_pow_left₀ (by positivity) hUV_le_3V e) (by positivity) (by positivity)
          _ = (3 : ℝ) ^ e * (V : ℝ) ^ (e + 1) := by rw [mul_pow, pow_succ']; ring
      have hlog_red_le : Real.log (redDenom 3 (a n) : ℝ) ≤
          (e : ℝ) * Real.log 3 + ((e : ℝ) + 1) * Real.log (V : ℝ) := by
        have h1 := Real.log_le_log hred_pos hred_le_3V
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
        push_cast at h1; exact h1
      have hr1_cast : ((r n - 1 : ℕ) : ℝ) = (r n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r n), Nat.cast_one]
      have hden_ge : ((r n : ℝ) - 1) * Real.log (V : ℝ) ≤ Real.log (cycD 3 (a n) : ℝ) := by
        rwa [hr1_cast] at hlogD_ge
      have hden_pos2 : 0 < ((r n : ℝ) - 1) * Real.log (V : ℝ) :=
        mul_pos (by linarith [show (4 : ℝ) ≤ (r n : ℝ) by exact_mod_cast hr4]) hlogV_pos
      have hlogred_nn : 0 ≤ Real.log (redDenom 3 (a n) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ redDenom 3 (a n) by
          exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hred_pos)))
      calc Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ)
          ≤ Real.log (redDenom 3 (a n) : ℝ) / (((r n : ℝ) - 1) * Real.log (V : ℝ)) :=
            div_le_div_of_nonneg_left hlogred_nn hden_pos2 hden_ge
        _ ≤ ((e : ℝ) * Real.log 3 + ((e : ℝ) + 1) * Real.log (V : ℝ)) / (((r n : ℝ) - 1) * Real.log (V : ℝ)) :=
            div_le_div_of_nonneg_right hlog_red_le hden_pos2.le
        _ = (((e : ℝ) + 1) / ((r n : ℝ) - 1)) + ((e : ℝ) / ((r n : ℝ) - 1)) * (Real.log 3 / Real.log (V : ℝ)) := by
            have hr1_ne : (r n : ℝ) - 1 ≠ 0 := by linarith [show (4 : ℝ) ≤ (r n : ℝ) by exact_mod_cast hr4]
            field_simp [hr1_ne, hlogV_pos.ne']
            ring
    exact ⟨hlogD_pos, hlog_low, hlog_up, by exact_mod_cast hr_lt_V, by exact_mod_cast (by omega : 0 < e)⟩
  -- Deduce the iff using Metric.tendsto_atTop
  constructor
  · intro hlog0
    rw [Metric.tendsto_atTop] at hlog0 ⊢
    intro ε hε
    -- If e/r ≥ ε, then for large r, log V ≥ 4(|log ε|/2 + log M + 1), so log b / log D ≥ ε / 4
    set C0 : ℝ := 6 * ((1 / 2) * |Real.log ε| + Real.log (M : ℝ) + 1) + 4 with hC0_def
    obtain ⟨N1, hN1⟩ := hlog0 (ε / 4) (by linarith)
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hr_top.eventually (Filter.eventually_ge_atTop (max 4 (Nat.ceil (Real.exp C0) + 1))))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hr_ge : max 4 (Nat.ceil (Real.exp C0) + 1) ≤ r n := hN2 n hn2
    have hr4 : 4 ≤ r n := le_trans (le_max_left _ _) hr_ge
    obtain ⟨hlogD_pos, hlog_low, -, hr_lt_V, he_pos⟩ := hbounds n hr4
    have hlog_lt : |Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ)| < ε / 4 := by
      have h := hN1 n hn1
      rwa [Real.dist_eq, sub_zero] at h
    have hr_exp : Real.exp C0 < (r n : ℝ) := by
      have h1 : Nat.ceil (Real.exp C0) < r n := by omega
      have h2 : Real.exp C0 ≤ (Nat.ceil (Real.exp C0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (Real.exp C0) : ℝ) < (r n : ℝ) := by exact_mod_cast h1
      linarith
    have hlogV_ge : C0 < Real.log ((3 ^ ell n : ℕ) : ℝ) := by
      have h1 : Real.exp C0 < ((3 ^ ell n : ℕ) : ℝ) := lt_trans hr_exp hr_lt_V
      have := Real.log_lt_log (Real.exp_pos C0) h1
      rwa [Real.log_exp] at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_contra hge
    push Not at hge
    have hlog_er_ge : Real.log ε ≤ Real.log ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) :=
      Real.log_le_log hε hge
    have habs_le : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
    have hlogV_pos : 0 < Real.log ((3 ^ ell n : ℕ) : ℝ) := by
      have hC0_pos : 0 < C0 := by
        have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
        have : 0 ≤ |Real.log ε| := abs_nonneg _
        linarith
      linarith
    have hnum_ge : (1 / 3) * Real.log ((3 ^ ell n : ℕ) : ℝ) ≤
        (1 / 2) * Real.log ((3 ^ ell n : ℕ) : ℝ) +
          (1 / 2) * Real.log ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) - Real.log (M : ℝ) := by
      linarith
    have hden_le : Real.log ((3 ^ ell n : ℕ) : ℝ) + Real.log 2 / (r n : ℝ) ≤
        (4 / 3) * Real.log ((3 ^ ell n : ℕ) : ℝ) := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have hr_ge4R : (4 : ℝ) ≤ (r n : ℝ) := by exact_mod_cast hr4
      have hdiv : Real.log 2 / (r n : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      have hC0_ge4 : (4 : ℝ) ≤ C0 := by have : 0 ≤ |Real.log ε| := abs_nonneg _; linarith
      linarith
    have hden_pos : 0 < Real.log ((3 ^ ell n : ℕ) : ℝ) + Real.log 2 / (r n : ℝ) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
    have hfrac_ge : ε / 4 ≤ Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ) := by
      have hnum_pos : 0 ≤ (1 / 3) * Real.log ((3 ^ ell n : ℕ) : ℝ) := by positivity
      have hnum2_nn : 0 ≤ ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) *
          ((1 / 2) * Real.log ((3 ^ ell n : ℕ) : ℝ) +
            (1 / 2) * Real.log ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)) :=
        mul_nonneg (by positivity) (le_trans hnum_pos hnum_ge)
      calc ε / 4 = ε * ((1 / 3) * Real.log ((3 ^ ell n : ℕ) : ℝ)) /
              ((4 / 3) * Real.log ((3 ^ ell n : ℕ) : ℝ)) := by
            field_simp [hlogV_pos.ne']
        _ ≤ ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) *
              ((1 / 2) * Real.log ((3 ^ ell n : ℕ) : ℝ) +
                (1 / 2) * Real.log ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) - Real.log (M : ℝ)) /
              (Real.log ((3 ^ ell n : ℕ) : ℝ) + Real.log 2 / (r n : ℝ)) :=
            div_le_div₀ hnum2_nn (mul_le_mul hge hnum_ge hnum_pos (by positivity)) hden_pos hden_le
        _ ≤ Real.log (redDenom 3 (a n) : ℝ) / Real.log (cycD 3 (a n) : ℝ) := hlog_low
    have hlt2 := (abs_lt.mp hlog_lt).2
    linarith
  · intro her0
    rw [Metric.tendsto_atTop] at her0 ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := her0 (ε / 8) (by linarith)
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hr_top.eventually (Filter.eventually_ge_atTop (max 4 (Nat.ceil (8 / ε) + 2))))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hr_ge : max 4 (Nat.ceil (8 / ε) + 2) ≤ r n := hN2 n hn2
    have hr4 : 4 ≤ r n := le_trans (le_max_left _ _) hr_ge
    obtain ⟨hlogD_pos, -, hlog_up, hr_lt_V, -⟩ := hbounds n hr4
    have her_lt : (activeModeCount (r n) (c n) : ℝ) / (r n : ℝ) < ε / 8 := by
      have h := hN1 n hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hr_gt_8e : 8 / ε < (r n : ℝ) - 1 := by
      have h1 : Nat.ceil (8 / ε) < r n - 1 := by omega
      have h2 : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (8 / ε) : ℝ) < ((r n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ r n), Nat.cast_one] at h3
      linarith
    have hinv_lt : 1 / ((r n : ℝ) - 1) < ε / 8 := by
      have hr1_pos : (0 : ℝ) < (r n : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ (r n : ℝ) by exact_mod_cast hr4]
      rw [div_lt_div_iff₀ hr1_pos (by norm_num)]
      have h8 := (div_lt_iff₀ hε).mp hr_gt_8e
      linarith
    have hlog3_le_logV : Real.log 3 / Real.log ((3 ^ ell n : ℕ) : ℝ) ≤ 1 := by
      have hV_ge3 : (3 : ℝ) ≤ ((3 ^ ell n : ℕ) : ℝ) := by
        have h4R : (4 : ℝ) < ((3 ^ ell n : ℕ) : ℝ) :=
          lt_of_le_of_lt (by exact_mod_cast hr4) hr_lt_V
        linarith
      have hlogV_pos : 0 < Real.log ((3 ^ ell n : ℕ) : ℝ) :=
        Real.log_pos (lt_of_lt_of_le (by norm_num) hV_ge3)
      rw [div_le_one hlogV_pos]
      exact Real.log_le_log (by norm_num) hV_ge3
    have hratio_le : (activeModeCount (r n) (c n) : ℝ) / ((r n : ℝ) - 1) < ε / 4 := by
      have hrR_pos : (0 : ℝ) < (r n : ℝ) := by exact_mod_cast (by omega : 0 < r n)
      have hr1_pos : (0 : ℝ) < (r n : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ (r n : ℝ) by exact_mod_cast hr4]
      have h2 : (r n : ℝ) ≤ 2 * ((r n : ℝ) - 1) := by linarith [show (4 : ℝ) ≤ (r n : ℝ) by exact_mod_cast hr4]
      calc (activeModeCount (r n) (c n) : ℝ) / ((r n : ℝ) - 1)
          = ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) * ((r n : ℝ) / ((r n : ℝ) - 1)) := by
            field_simp [hrR_pos.ne', hr1_pos.ne']
        _ ≤ ((activeModeCount (r n) (c n) : ℝ) / (r n : ℝ)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (div_le_iff₀ hr1_pos).mpr (by linarith)
        _ < (ε / 8) * 2 := by linarith
        _ = ε / 4 := by ring
    have hlogred_nn : 0 ≤ Real.log (redDenom 3 (a n) : ℝ) := by
      have hD_posZ : 0 < cycD 3 (a n) := by
        have hha_len : (a n).length = r n * ell n :=
          flatten_range_length_41b (B n) (ell n) (fun i => (hB n i).1) (r n)
        have hha_sum : (a n).sum = r n * s n :=
          flatten_range_sum_41b (B n) (s n) (fun i => (hB n i).2) (r n)
        unfold cycD; rw [hha_sum, hha_len]
        have h1 : (3 : ℤ) ^ (r n * ell n) < (2 : ℤ) ^ (r n * s n) := by
          rw [mul_comm (r n) (ell n), mul_comm (r n) (s n), pow_mul (3 : ℤ), pow_mul (2 : ℤ)]
          exact_mod_cast Nat.pow_lt_pow_left (hVU n) (by omega)
        linarith
      have hred_ge1 : 1 ≤ redDenom 3 (a n) := by
        unfold redDenom
        exact Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hD_posZ.ne') (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hD_posZ.ne'))
      exact Real.log_nonneg (by exact_mod_cast hred_ge1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlogred_nn hlogD_pos.le)]
    have hsplit : ((activeModeCount (r n) (c n) : ℝ) + 1) / ((r n : ℝ) - 1) =
        (activeModeCount (r n) (c n) : ℝ) / ((r n : ℝ) - 1) + 1 / ((r n : ℝ) - 1) := add_div _ _ _
    have hterm2 : ((activeModeCount (r n) (c n) : ℝ) / ((r n : ℝ) - 1)) *
        (Real.log 3 / Real.log ((3 ^ ell n : ℕ) : ℝ)) ≤
        (activeModeCount (r n) (c n) : ℝ) / ((r n : ℝ) - 1) := by
      have hr1_nn : 0 ≤ (r n : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ (r n : ℝ) by exact_mod_cast hr4]
      exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) hr1_nn) hlog3_le_logV
    linarith

/-! ### 1.9 Pure Ordered-Difference Block Obstruction (Zero Spectral Estimates!) -/

private lemma rotate_flatten_blocks {r ell : ℕ} (B : ℕ → List ℕ)
    (hB : ∀ i, (B i).length = ell) (i : ℕ) (hi : i < r) :
    (((List.range r).map B).flatten).rotate (i * ell) =
      B i ++ (((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten) ∧
    (((List.range r).map B).flatten).rotate ((i + 1) * ell) =
      (((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten) ++ B i := by
  set a := ((List.range r).map B).flatten with ha_def
  have ha_len : a.length = r * ell := flatten_range_length_41b B ell hB r
  have hsplit_r : List.range r =
      List.range i ++ (i :: (List.range (r - 1 - i)).map (fun t => i + 1 + t)) := by
    have h1 : List.range r = List.range i ++ (List.range (r - i)).map (fun x => i + x) := by
      have : r = i + (r - i) := by omega
      conv_lhs => rw [this]
      rw [List.range_add]
    rw [h1, show r - i = (r - 1 - i) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, add_zero, List.map_map, Function.comp_def]
    congr 2
    refine List.map_congr_left fun x _ => by omega
  set pre := ((List.range i).map B).flatten with hpre_def
  set suf := (((List.range (r - 1 - i)).map (fun t => i + 1 + t)).map B).flatten with hsuf_def
  have ha_eq : a = pre ++ B i ++ suf := by
    rw [ha_def, hsplit_r, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
      List.append_assoc]
  have hpre_len : pre.length = i * ell := flatten_range_length_41b B ell hB i
  have hrot1 : a.rotate (i * ell) = B i ++ (suf ++ pre) := by
    rw [List.rotate_eq_drop_append_take (by rw [ha_len]; exact Nat.mul_le_mul_right ell hi.le)]
    rw [ha_eq, List.append_assoc, List.drop_append_of_le_length (by rw [hpre_len]),
      List.take_append_of_le_length (by rw [hpre_len]),
      List.drop_eq_nil_of_le (by rw [hpre_len]), List.nil_append,
      List.take_of_length_le (by rw [hpre_len]), List.append_assoc]
  have hrot2 : a.rotate ((i + 1) * ell) = (suf ++ pre) ++ B i := by
    rw [show (i + 1) * ell = i * ell + ell by ring, ← List.rotate_rotate, hrot1]
    have hlen1 : (B i ++ (suf ++ pre)).length = r * ell := by
      rw [← hrot1, List.length_rotate, ha_len]
    rw [List.rotate_eq_drop_append_take (by rw [hlen1]; exact Nat.mul_le_mul_right ell (by omega : 1 ≤ r) |> le_trans (by simp))]
    rw [List.drop_append_of_le_length (by rw [hB i]),
      List.take_append_of_le_length (by rw [hB i]),
      List.drop_eq_nil_of_le (by rw [hB i]), List.nil_append,
      List.take_of_length_le (by rw [hB i])]
  have hsufpre : suf ++ pre = ((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten := by
    have hrange : List.range (r - 1) =
        List.range (r - 1 - i) ++ (List.range i).map (fun t => (r - 1 - i) + t) := by
      have : r - 1 = (r - 1 - i) + i := by omega
      conv_lhs => rw [this]
      rw [List.range_add]
    rw [hrange, List.map_append, List.flatten_append, hsuf_def, hpre_def, List.map_map, List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun t ht => ?_
      have ht' := List.mem_range.mp ht
      simp only [Function.comp_def]
      rw [Nat.mod_eq_of_lt (by omega)]
    · congr 1
      refine List.map_congr_left fun t ht => ?_
      have ht' := List.mem_range.mp ht
      simp only [Function.comp_def]
      have : i + 1 + (r - 1 - i + t) = r + t := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [← hsufpre]
  exact ⟨hrot1, hrot2⟩

private lemma cycQ_odd_of_pos {a : List ℕ} (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v) :
    Odd (cycQ 3 a) := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x t ih =>
    simp only [cycQ]
    have hx : 1 ≤ x := hpos x (List.mem_cons_self ..)
    have h3odd : Odd ((3 : ℤ) ^ t.length) := (by decide : Odd (3 : ℤ)).pow
    have h2even : Even ((2 : ℤ) ^ x * cycQ 3 t) := by
      have h2x : Even ((2 : ℤ) ^ x) := even_two.pow_of_ne_zero (by omega)
      exact h2x.mul_right _
    exact h3odd.add_even h2even

/-- **Pillar 1.9 — Pure Ordered-Difference Block Obstruction (Zero Spectral Estimates!):**
Let `a` be the concatenation of `r > 1` positive blocks `B_0, ..., B_{r-1}` of equal length `ℓ ≥ 1`
and equal sum `s ≥ 1`, with `U = 2^s`, `V = 3^ℓ`, `D = U^r - V^r > 0`, `q_i = cycQ 3 (B i)`.
If `q_i ≡ q_0 (mod T)` for all `i < r` (`1 ≤ T`, `Nat.Coprime T D.natAbs`), `L = Nat.lcm T 2`,
and `b > 0` satisfies `D ∣ b * cycQ 3 a` such that the cyclic block-entry sequence
`n_i = b * cycQ 3 (a.rotate (i * ℓ)) / D` is nonconstant on `Fin r`, then:
**`b * (q_max - q_min) ≥ (U + V) * L`**! -/
theorem pure_ordered_difference_block_obstruction {r ell s T : ℕ} (hr : 1 < r) (hell : 1 ≤ ell)
    (hVU : 3 ^ ell < 2 ^ s) (hT_pos : 1 ≤ T)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s ∧ ∀ v ∈ B i, 1 ≤ v)
    (hmod : ∀ i < r, (T : ℤ) ∣ cycQ 3 (B i) - cycQ 3 (B 0))
    (hT_cop : Nat.Coprime T (cycD 3 (((List.range r).map B).flatten)).natAbs)
    (b : ℤ) (hb_pos : 0 < b)
    (hb_dvd : cycD 3 (((List.range r).map B).flatten) ∣ b * cycQ 3 (((List.range r).map B).flatten))
    (hnonconst : ∃ i < r, ∃ j < r,
      b * cycQ 3 ((((List.range r).map B).flatten).rotate (i * ell)) /
          cycD 3 (((List.range r).map B).flatten) ≠
      b * cycQ 3 ((((List.range r).map B).flatten).rotate (j * ell)) /
          cycD 3 (((List.range r).map B).flatten)) :
    ∃ i₁ < r, ∃ i₂ < r,
      (((2 ^ s + 3 ^ ell : ℕ) : ℤ) * (Nat.lcm T 2 : ℤ)) ≤
        b * (cycQ 3 (B i₂) - cycQ 3 (B i₁)) := by
  set a := ((List.range r).map B).flatten with ha_def
  set U : ℤ := (2 : ℤ) ^ s with hU_def
  set V : ℤ := (3 : ℤ) ^ ell with hV_def
  set D : ℤ := cycD 3 a with hD_def
  set L : ℤ := (Nat.lcm T 2 : ℤ) with hL_def
  have ha_len : a.length = r * ell := flatten_range_length_41b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_41b B s (fun i => (hB i).2.1) r
  have ha_pos : ∀ v ∈ a, 1 ≤ v := by
    intro v hv
    simp only [a, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (hB i).2.2 v hvl
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (by rw [ha_len]; exact Nat.mul_pos (by omega) hell)
  have hD_eq : D = U ^ r - V ^ r := by
    unfold D cycD
    rw [ha_sum, ha_len, hU_def, hV_def, mul_comm r s, mul_comm r ell, pow_mul, pow_mul]
  have hD_pos : 0 < D := by
    rw [hD_eq]
    have : (3 ^ ell : ℕ) ^ r < (2 ^ s : ℕ) ^ r := Nat.pow_lt_pow_left hVU (by omega)
    have hZ : V ^ r < U ^ r := by rw [hV_def, hU_def]; exact_mod_cast this
    linarith
  have hD_odd : Odd D := cycD_odd (by decide) ha_ne ha_pos
  -- Exact block rotation identity: U * Q(rot_{(i+1)ℓ} a) - V * Q(rot_{iℓ} a) = D * cycQ 3 (B i)
  have hrot_id : ∀ i < r,
      U * cycQ 3 (a.rotate ((i + 1) * ell)) - V * cycQ 3 (a.rotate (i * ell)) = D * cycQ 3 (B i) := by
    intro i hi
    obtain ⟨hr1, hr2⟩ := rotate_flatten_blocks B (fun k => (hB k).1) i hi
    set rest := ((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten
    have hrest_len : rest.length = (r - 1) * ell :=
      flatten_range_length_41b (fun t => B ((i + 1 + t) % r)) ell (fun t => (hB _).1) (r - 1)
    have hrest_sum : rest.sum = (r - 1) * s :=
      flatten_range_sum_41b (fun t => B ((i + 1 + t) % r)) s (fun t => (hB _).2.1) (r - 1)
    rw [hr1, hr2, cycQ_append_41b, cycQ_append_41b, hrest_len, hrest_sum, (hB i).1, (hB i).2.1]
    have hpow3 : (3 : ℤ) ^ ((r - 1) * ell) = V ^ (r - 1) := by rw [hV_def, mul_comm, pow_mul]
    have hpow2 : (2 : ℤ) ^ ((r - 1) * s) = U ^ (r - 1) := by rw [hU_def, mul_comm, pow_mul]
    rw [hpow3, hpow2, ← hU_def, ← hV_def, hD_eq]
    have hUr : U * U ^ (r - 1) = U ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hVr : V * V ^ (r - 1) = V ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc U * (V * cycQ 3 rest + U ^ (r - 1) * cycQ 3 (B i)) -
          V * (V ^ (r - 1) * cycQ 3 (B i) + U * cycQ 3 rest)
        = (U * U ^ (r - 1) - V * V ^ (r - 1)) * cycQ 3 (B i) := by ring
      _ = (U ^ r - V ^ r) * cycQ 3 (B i) := by rw [hUr, hVr]
  -- Exact divisibility D ∣ b * Q(a.rotate k) for all k via rotation invariance of redDenom
  have hdvd_rot : ∀ k : ℕ, D ∣ b * cycQ 3 (a.rotate k) := by
    intro k
    have hred_eq : redDenom 3 (a.rotate k) = redDenom 3 a := redDenom_rotate a ha_ne ha_pos k
    have hb_red : redDenom 3 a ∣ b.natAbs := (redDenom_dvd_iff hD_pos.ne' b).mpr hb_dvd
    rw [← hred_eq] at hb_red
    have hDrot : cycD 3 (a.rotate k) = D := cycD_rotate 3 a k
    exact hDrot ▸ (redDenom_dvd_iff (hDrot.symm ▸ hD_pos.ne') b).mp hb_red
  let nv : ℕ → ℤ := fun i => b * cycQ 3 (a.rotate (i * ell)) / D
  have hnv_mul : ∀ i : ℕ, D * nv i = b * cycQ 3 (a.rotate (i * ell)) := fun i =>
    Int.mul_ediv_cancel' (hdvd_rot (i * ell))
  have hnv_per : ∀ i : ℕ, nv (i + r) = nv i := by
    intro i
    dsimp only [nv]
    rw [add_mul, ← ha_len, ← List.rotate_rotate, ← List.length_rotate (l := a) (n := i * ell),
      List.rotate_length]
  have hnv_step : ∀ i < r, U * nv (i + 1) - V * nv i = b * cycQ 3 (B i) := by
    intro i hi
    apply mul_left_cancel₀ hD_pos.ne'
    calc D * (U * nv (i + 1) - V * nv i)
        = U * (D * nv (i + 1)) - V * (D * nv i) := by ring
      _ = U * (b * cycQ 3 (a.rotate ((i + 1) * ell))) - V * (b * cycQ 3 (a.rotate (i * ell))) := by
          rw [hnv_mul, hnv_mul]
      _ = b * (U * cycQ 3 (a.rotate ((i + 1) * ell)) - V * cycQ 3 (a.rotate (i * ell))) := by ring
      _ = b * (D * cycQ 3 (B i)) := by rw [hrot_id i hi]
      _ = D * (b * cycQ 3 (B i)) := by ring
  -- Show 2 ∣ (nv i - nv j) and T ∣ (nv i - nv j), hence L ∣ (nv i - nv j)
  have hL_dvd_diff : ∀ i < r, ∀ j < r, L ∣ (nv i - nv j) := by
    intro i hi j hj
    have h2_dvd : (2 : ℤ) ∣ (nv i - nv j) := by
      have hQi : Odd (cycQ 3 (a.rotate (i * ell))) :=
        cycQ_odd_of_pos (by rwa [ne_eq, List.rotate_eq_nil_iff])
          (fun v hv => ha_pos v (List.mem_rotate.mp hv))
      have hQj : Odd (cycQ 3 (a.rotate (j * ell))) :=
        cycQ_odd_of_pos (by rwa [ne_eq, List.rotate_eq_nil_iff])
          (fun v hv => ha_pos v (List.mem_rotate.mp hv))
      have h2Q : (2 : ℤ) ∣ cycQ 3 (a.rotate (i * ell)) - cycQ 3 (a.rotate (j * ell)) := by
        obtain ⟨k1, hk1⟩ := hQi; obtain ⟨k2, hk2⟩ := hQj
        exact ⟨k1 - k2, by linarith⟩
      have h2D : (2 : ℤ) ∣ D * (nv i - nv j) := by
        have : D * (nv i - nv j) = b * (cycQ 3 (a.rotate (i * ell)) - cycQ 3 (a.rotate (j * ell))) := by
          rw [mul_sub, hnv_mul, hnv_mul]; ring
        rw [this]; exact dvd_mul_of_dvd_right h2Q b
      have hcop2 : Nat.Coprime 2 D.natAbs := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h2
        exact (Nat.not_even_iff_odd.mpr (Int.natAbs_odd.mpr hD_odd)) (even_iff_two_dvd.mpr h2)
      have hnat : 2 ∣ D.natAbs * (nv i - nv j).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp h2D
      exact Int.natCast_dvd.mpr (hcop2.dvd_of_dvd_mul_left hnat)
    have hT_dvd : (T : ℤ) ∣ (nv i - nv j) := by
      -- For every k < r, Q(a.rotate (k * ell)) ≡ cycQ 3 (B 0) * F_r (mod T)
      have hQ_mod : ∀ k < r, (T : ℤ) ∣ cycQ 3 (a.rotate (k * ell)) - cycQ 3 (B 0) * (lucasQuot (2 ^ s) (3 ^ ell) r : ℤ) := by
        intro k hk
        -- Express a.rotate (k * ell) as flatten of shifted blocks
        have hrot_flat : a.rotate (k * ell) =
            ((List.range r).map (fun t => B ((k + t) % r))).flatten := by
          have h1 := (rotate_flatten_blocks B (fun m => (hB m).1) k hk).1
          rw [h1]
          have hrange : List.range r = 0 :: (List.range (r - 1)).map (fun t => t + 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega]
            rw [List.range_succ_eq_map]
          conv_rhs => rw [hrange, List.map_cons, List.flatten_cons, add_zero, Nat.mod_eq_of_lt hk]
          congr 2
          rw [List.map_map]
          refine List.map_congr_left fun t _ => by
            simp only [Function.comp_def]
            congr 1; congr 1; omega
        rw [hrot_flat, cycQ_flatten_uniform_41b (fun t => B ((k + t) % r)) ell s
          (fun t => ⟨(hB _).1, (hB _).2.1⟩) r]
        have hFr : cycQ 3 (B 0) * (lucasQuot (2 ^ s) (3 ^ ell) r : ℤ) =
            ∑ t ∈ Finset.range r, ((3 : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t * cycQ 3 (B 0) := by
          unfold lucasQuot; push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hFr, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun t _ => ?_
        have hsub : ((3 : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t * cycQ 3 (B ((k + t) % r)) -
            ((3 : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t * cycQ 3 (B 0) =
            ((3 : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t * (cycQ 3 (B ((k + t) % r)) - cycQ 3 (B 0)) := by ring
        rw [hsub]
        exact dvd_mul_of_dvd_right (hmod ((k + t) % r) (Nat.mod_lt _ (by omega))) _
      have hTQ : (T : ℤ) ∣ cycQ 3 (a.rotate (i * ell)) - cycQ 3 (a.rotate (j * ell)) := by
        have := dvd_sub (hQ_mod i hi) (hQ_mod j hj)
        simpa using this
      have hTD : (T : ℤ) ∣ D * (nv i - nv j) := by
        have : D * (nv i - nv j) = b * (cycQ 3 (a.rotate (i * ell)) - cycQ 3 (a.rotate (j * ell))) := by
          rw [mul_sub, hnv_mul, hnv_mul]; ring
        rw [this]; exact dvd_mul_of_dvd_right hTQ b
      have hnat : T ∣ D.natAbs * (nv i - nv j).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hTD
      exact Int.natCast_dvd.mpr (hT_cop.dvd_of_dvd_mul_left hnat)
    have hnat_lcm : Nat.lcm T 2 ∣ (nv i - nv j).natAbs :=
      Nat.lcm_dvd (Int.natCast_dvd.mp hT_dvd) (Int.natCast_dvd.mp h2_dvd)
    exact Int.natCast_dvd.mpr hnat_lcm
  -- Find maximum of nv on Finset.range r
  have hne_range : (Finset.range r).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨m_idx, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range r) nv hne_range
  have hm_lt : m_idx < r := Finset.mem_range.mp hm_mem
  set nmax := nv m_idx with hnmax_def
  have hle_max : ∀ k < r, nv k ≤ nmax := fun k hk => hm_max k (Finset.mem_range.mpr hk)
  have hle_max_all : ∀ k : ℕ, nv k ≤ nmax := by
    intro k
    have hper : nv k = nv (k % r) := by
      have hdiv : k = k % r + (k / r) * r := by rw [mul_comm, Nat.mod_add_div]
      conv_lhs => rw [hdiv]
      induction (k / r) with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, hnv_per, ih]
    rw [hper]; exact hle_max (k % r) (Nat.mod_lt k (by omega))
  -- Since nv is nonconstant, there exists k < r with nv k < nmax
  obtain ⟨k0, hk0_lt, hk0_lt_max⟩ : ∃ k < r, nv k < nmax := by
    obtain ⟨i0, hi0, j0, hj0, hne⟩ := hnonconst
    change nv i0 ≠ nv j0 at hne
    have h1 := hle_max i0 hi0
    have h2 := hle_max j0 hj0
    by_cases h : nv i0 < nmax
    · exact ⟨i0, hi0, h⟩
    · exact ⟨j0, hj0, lt_of_le_of_ne h2 (by omega)⟩
  -- Existence of i₁ < r leaving nmax (nv i₁ = nmax and nv (i₁ + 1) < nmax)
  obtain ⟨i₁, hi₁_lt, hi₁_eq, hi₁_next⟩ : ∃ i₁ < r, nv i₁ = nmax ∧ nv (i₁ + 1) < nmax := by
    by_contra hall
    push Not at hall
    have hall_eq : ∀ t : ℕ, nv (m_idx + t) = nmax := by
      intro t
      induction t with
      | zero => simp [hnmax_def]
      | succ t ih =>
        set idx := (m_idx + t) % r
        have hidx_lt : idx < r := Nat.mod_lt _ (by omega)
        have hper1 : nv idx = nv (m_idx + t) := by
          have hdiv : m_idx + t = idx + ((m_idx + t) / r) * r := by rw [mul_comm, Nat.mod_add_div]
          conv_rhs => rw [hdiv]
          induction ((m_idx + t) / r) with
          | zero => simp
          | succ q ihq => rw [Nat.succ_mul, ← add_assoc, hnv_per, ihq]
        have hper2 : nv (idx + 1) = nv (m_idx + (t + 1)) := by
          have hdiv : m_idx + (t + 1) = (idx + 1) + ((m_idx + t) / r) * r := by
            have hmd := Nat.mod_add_div (m_idx + t) r
            rw [mul_comm r] at hmd
            dsimp only [idx]; omega
          conv_rhs => rw [hdiv]
          induction ((m_idx + t) / r) with
          | zero => simp
          | succ q ihq => rw [Nat.succ_mul, ← add_assoc, hnv_per, ihq]
        have hge := hall idx hidx_lt (hper1.trans ih)
        have hle := hle_max_all (idx + 1)
        rw [← hper2]; omega
    have hstep_k : ∃ t : ℕ, (m_idx + t) % r = k0 :=
      ⟨(r + k0 - m_idx) % r, by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m_idx + (r + k0 - m_idx) = r + k0 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hk0_lt]⟩
    obtain ⟨t, ht⟩ := hstep_k
    have hper : nv k0 = nv (m_idx + t) := by
      rw [← ht]
      have hdiv : m_idx + t = (m_idx + t) % r + ((m_idx + t) / r) * r := by rw [mul_comm, Nat.mod_add_div]
      conv_rhs => rw [hdiv]
      induction ((m_idx + t) / r) with
      | zero => simp
      | succ q ihq => rw [Nat.succ_mul, ← add_assoc, hnv_per, ihq]
    rw [hall_eq t] at hper
    omega
  -- Existence of i₂ < r entering nmax (nv i₂ < nmax and nv (i₂ + 1) = nmax)
  obtain ⟨i₂, hi₂_lt, hi₂_lt_max, hi₂_next⟩ : ∃ i₂ < r, nv i₂ < nmax ∧ nv (i₂ + 1) = nmax := by
    by_contra hall
    push Not at hall
    have hall_lt : ∀ t : ℕ, nv (k0 + t) < nmax := by
      intro t
      induction t with
      | zero => simpa using hk0_lt_max
      | succ t ih =>
        set idx := (k0 + t) % r
        have hidx_lt : idx < r := Nat.mod_lt _ (by omega)
        have hper1 : nv idx = nv (k0 + t) := by
          have hdiv : k0 + t = idx + ((k0 + t) / r) * r := by rw [mul_comm, Nat.mod_add_div]
          conv_rhs => rw [hdiv]
          induction ((k0 + t) / r) with
          | zero => simp
          | succ q ihq => rw [Nat.succ_mul, ← add_assoc, hnv_per, ihq]
        have hper2 : nv (idx + 1) = nv (k0 + (t + 1)) := by
          have hdiv : k0 + (t + 1) = (idx + 1) + ((k0 + t) / r) * r := by
            have hmd := Nat.mod_add_div (k0 + t) r
            rw [mul_comm r] at hmd
            dsimp only [idx]; omega
          conv_rhs => rw [hdiv]
          induction ((k0 + t) / r) with
          | zero => simp
          | succ q ihq => rw [Nat.succ_mul, ← add_assoc, hnv_per, ihq]
        have hne := hall idx hidx_lt (hper1.trans_lt ih)
        have hle := hle_max_all (idx + 1)
        rw [← hper2]; exact lt_of_le_of_ne hle hne
    have hstep_m : ∃ t : ℕ, (k0 + t) % r = m_idx :=
      ⟨(r + m_idx - k0) % r, by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k0 + (r + m_idx - k0) = r + m_idx by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hm_lt]⟩
    obtain ⟨t, ht⟩ := hstep_m
    have hper : nv m_idx = nv (k0 + t) := by
      rw [← ht]
      have hdiv : k0 + t = (k0 + t) % r + ((k0 + t) / r) * r := by rw [mul_comm, Nat.mod_add_div]
      conv_rhs => rw [hdiv]
      induction ((k0 + t) / r) with
      | zero => simp
      | succ q ihq => rw [Nat.succ_mul, ← add_assoc, hnv_per, ihq]
    have := hall_lt t
    rw [← hper] at this
    exact lt_irrefl _ this
  -- Both gaps nmax - nv (i₁ + 1) and nmax - nv i₂ are positive multiples of L, hence ≥ L
  have hL_pos : 0 < L := by
    have : 0 < Nat.lcm T 2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by decide))
    rw [hL_def]; exact_mod_cast this
  have hgap1 : nv (i₁ + 1) ≤ nmax - L := by
    have hper : nv ((i₁ + 1) % r) = nv (i₁ + 1) := by
      by_cases hlt : i₁ + 1 < r
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i₁ + 1 = r := by omega
        rw [heq, Nat.mod_self, ← zero_add r, hnv_per]
    have hdvd : L ∣ nmax - nv (i₁ + 1) := by
      rw [← hper, ← hi₁_eq]; exact hL_dvd_diff i₁ hi₁_lt ((i₁ + 1) % r) (Nat.mod_lt _ (by omega))
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by nlinarith
    nlinarith
  have hgap2 : nv i₂ ≤ nmax - L := by
    have hdvd : L ∣ nmax - nv i₂ := by
      rw [← hi₁_eq]; exact hL_dvd_diff i₁ hi₁_lt i₂ hi₂_lt
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by nlinarith
    nlinarith
  -- Subtract the two block-step identities!
  have hstep1 := hnv_step i₁ hi₁_lt
  have hstep2 := hnv_step i₂ hi₂_lt
  have hU_nn : 0 ≤ U := by positivity
  have hV_nn : 0 ≤ V := by positivity
  have hq1_le : b * cycQ 3 (B i₁) ≤ (U - V) * nmax - U * L := by
    rw [← hstep1, hi₁_eq]; nlinarith
  have hq2_ge : (U - V) * nmax + V * L ≤ b * cycQ 3 (B i₂) := by
    rw [← hstep2, hi₂_next]; nlinarith
  refine ⟨i₁, hi₁_lt, i₂, hi₂_lt, ?_⟩
  have hUV_cast : ((2 ^ s + 3 ^ ell : ℕ) : ℤ) = U + V := by push_cast [hU_def, hV_def]; rfl
  rw [hUV_cast]
  have _ := hb_pos
  nlinarith

end Pillar1GlobalClassification

/-! ## Pillar 2 — Test 26: Infinite Primitive-Only Strict Raney `D^{1 - o(1)}` Cancellation Family Defeating EVERY Proper-Period Additive Decomposition -/

section Pillar2Test26PrimorialFamily

/-- The four certified 7-letter valuation prefixes of length `7` and sum `11` with
`cycQ 3 (primorialPrefix c) = 3511 + 540 * c` for `c ∈ {-1, 0, 1, 2}`. -/
def primorialPrefix (c : ℤ) : List ℕ :=
  if c = -1 then [1, 1, 1, 3, 1, 1, 3]
  else if c = 0 then [1, 2, 1, 2, 1, 1, 3]
  else if c = 1 then [1, 1, 2, 1, 3, 2, 1]
  else [1, 3, 1, 1, 1, 1, 3]

/-- **Pillar 2.1 — Exact Certification of the 4 Seven-Letter Valuation Prefixes:**
Length `7`, sum `11`, all entries `≥ 1`, and exact arithmetic progression
`Q = 2971, 3511, 4051, 4591` (`3511 + 540 * c`). -/
theorem primorialPrefix_exact_values :
    (primorialPrefix (-1) = [1, 1, 1, 3, 1, 1, 3] ∧ cycQ 3 (primorialPrefix (-1)) = 2971) ∧
    (primorialPrefix 0 = [1, 2, 1, 2, 1, 1, 3] ∧ cycQ 3 (primorialPrefix 0) = 3511) ∧
    (primorialPrefix 1 = [1, 1, 2, 1, 3, 2, 1] ∧ cycQ 3 (primorialPrefix 1) = 4051) ∧
    (primorialPrefix 2 = [1, 3, 1, 1, 1, 1, 3] ∧ cycQ 3 (primorialPrefix 2) = 4591) ∧
    (∀ c : ℤ, (primorialPrefix c).length = 7 ∧ (primorialPrefix c).sum = 11 ∧
      (∀ v ∈ primorialPrefix c, 1 ≤ v)) ∧
    (∀ c ∈ ({-1, 0, 1, 2} : Finset ℤ), cycQ 3 (primorialPrefix c) = 3511 + 540 * c) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro c
    unfold primorialPrefix
    split_ifs <;> decide
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Common floor-increment suffix of length `ℓ - 7` and sum `s - 11`. -/
def floorSuffix7 (ell s : ℕ) : List ℕ :=
  (List.range (ell - 7)).map fun k =>
    (k + 1) * (s - 11) / (ell - 7) - k * (s - 11) / (ell - 7)

private lemma floorSuffix7_take_sum {ell s : ℕ} :
    ∀ k ≤ ell - 7, ((floorSuffix7 ell s).take k).sum = k * (s - 11) / (ell - 7) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < (floorSuffix7 ell s).length := by simp [floorSuffix7]; omega
    rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, ih (by omega)]
    simp only [floorSuffix7, List.getElem_map, List.getElem_range]
    have hmono : k * (s - 11) / (ell - 7) ≤ (k + 1) * (s - 11) / (ell - 7) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right (s - 11) (Nat.le_succ k))
    omega

private lemma floorSuffix7_specs {ell s : ℕ} (hell : 8 ≤ ell) (hs : ell + 4 ≤ s) :
    (floorSuffix7 ell s).length = ell - 7 ∧
    (floorSuffix7 ell s).sum = s - 11 ∧
    (∀ v ∈ floorSuffix7 ell s, 1 ≤ v) := by
  refine ⟨by simp [floorSuffix7], ?_, ?_⟩
  · have h := floorSuffix7_take_sum (ell := ell) (s := s) (ell - 7) le_rfl
    rw [List.take_of_length_le (by simp [floorSuffix7])] at h
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  · intro v hv
    simp only [floorSuffix7, List.mem_map, List.mem_range] at hv
    obtain ⟨k, _, rfl⟩ := hv
    have h1 : k * (s - 11) + (ell - 7) ≤ (k + 1) * (s - 11) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left (by omega) _
    have h2 : k * (s - 11) / (ell - 7) + 1 ≤ (k + 1) * (s - 11) / (ell - 7) := by
      have := Nat.div_le_div_right (c := ell - 7) h1
      rwa [Nat.add_div_right _ (by omega)] at this
    omega

/-- Admissible squarefree odd product `r` of `≥ 3` distinct odd primes satisfying
`p - 1 < r / p` for every prime `p ∣ r` (starting at `r = 3 * 5 * 7 = 105` and
including every odd primorial `∏_{3 ≤ p ≤ P} p` for `P ≥ 7`). -/
def IsAdmissiblePrimorial (r : ℕ) : Prop :=
  1 < r ∧ Odd r ∧ Squarefree r ∧ 3 ≤ r.primeFactors.card ∧ ∀ p ∈ r.primeFactors, p - 1 < r / p

/-- Positive primorial CRT indicator `c_+(i) = ∏_{p ∣ r} (1_{p ∣ i} - 1_{i ≡ 1 (mod p)})`. -/
def primorialCoeffPlus (r i : ℕ) : ℤ :=
  ∏ p ∈ r.primeFactors, ((if i % p = 0 then (1 : ℤ) else 0) - (if i % p = 1 then 1 else 0))

/-- Negative primorial CRT indicator `c_-(i) = ∏_{p ∣ r} (1_{p ∣ i} - 1_{i ≡ -1 (mod p)})`. -/
def primorialCoeffMinus (r i : ℕ) : ℤ :=
  ∏ p ∈ r.primeFactors, ((if i % p = 0 then (1 : ℤ) else 0) - (if i % p = p - 1 then 1 else 0))

/-- Combined primorial block coefficient `c(i) = c_+(i) + c_-(i) ∈ {-1, 0, 1, 2}`. -/
def primorialCoeff (r i : ℕ) : ℤ :=
  primorialCoeffPlus r i + primorialCoeffMinus r i

/-- Block `i` of length `ℓ` and sum `s` for the Test 26 primorial family. -/
def primorialBlock (ell s r i : ℕ) : List ℕ :=
  primorialPrefix (primorialCoeff r i) ++ floorSuffix7 ell s

/-- Unrotated primorial word of length `r * ℓ` and sum `r * s`. -/
def primorialWord (ell s r : ℕ) : List ℕ :=
  ((List.range r).map (primorialBlock ell s r)).flatten

/-- Strict Raney primitive primorial word rotated by `2` positions to its unique discrepancy maximum. -/
def strictRaneyPrimorial (ell s r : ℕ) : List ℕ :=
  (primorialWord ell s r).rotate 2

/-- Odd primorial `∏_{3 ≤ p ≤ N, p prime} p`. -/
def oddPrimorial (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p

private lemma prod_primeFactors_eq_of_squarefree {r : ℕ} (hr : 1 ≤ r) (hsq : Squarefree r) :
    ∏ p ∈ r.primeFactors, p = r := by
  have hfac := Nat.prod_primeFactors_pow_factorization (show r ≠ 0 by omega)
  have heq : ∀ p ∈ r.primeFactors, p ^ r.factorization p = p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hge1 : 1 ≤ r.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega)).mp hp_dvd
    have hle1 : r.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ r.factorization p := by omega
      have hpp : p * p ∣ r := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd r p)
      exact hp_prime.not_isUnit (hsq p hpp)
    rw [show r.factorization p = 1 by omega, pow_one]
  rw [← Finset.prod_congr rfl heq]
  exact hfac.symm

private lemma prime_ge_three_of_mem_odd {r p : ℕ} (hodd : Odd r) (hp : p ∈ r.primeFactors) :
    3 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
  have hp2 := hpr.two_le
  rcases eq_or_lt_of_le hp2 with h2 | hgt
  · subst h2
    exact absurd (even_iff_two_dvd.mpr hdvd) (Nat.not_even_iff_odd.mpr hodd)
  · exact hgt

/-- **Pillar 2.2 — Exact Range & Uniqueness of `c(0) = 2`:**
For any `IsAdmissiblePrimorial r`, `primorialCoeff r 0 = 2`, and for every `1 ≤ i < r`,
`primorialCoeff r i ∈ {-1, 0, 1}`. -/
theorem primorialCoeff_values_and_unique_two {r : ℕ} (hr : IsAdmissiblePrimorial r) :
    primorialCoeff r 0 = 2 ∧
    (∀ i, 1 ≤ i → i < r → primorialCoeff r i ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ i < r, primorialCoeff r i ∈ ({-1, 0, 1, 2} : Finset ℤ)) := by
  rcases hr with ⟨hr1, hodd, hsq, _, _⟩
  have h0_plus : primorialCoeffPlus r 0 = 1 := by
    unfold primorialCoeffPlus
    refine Finset.prod_eq_one fun p hp => ?_
    have h1 : (0 : ℕ) % p = 0 := Nat.zero_mod p
    simp [h1]
  have h0_minus : primorialCoeffMinus r 0 = 1 := by
    unfold primorialCoeffMinus
    refine Finset.prod_eq_one fun p hp => ?_
    have hp3 := prime_ge_three_of_mem_odd hodd hp
    have h1 : (0 : ℕ) % p = 0 := Nat.zero_mod p
    have h2 : ¬ (0 : ℕ) = p - 1 := by omega
    simp [h1, h2]
  have h0 : primorialCoeff r 0 = 2 := by unfold primorialCoeff; rw [h0_plus, h0_minus]; norm_num
  have hprod_in : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
      (∀ p ∈ s, f p ∈ ({-1, 0, 1} : Finset ℤ)) → (∏ p ∈ s, f p) ∈ ({-1, 0, 1} : Finset ℤ) := by
    intro s f hf
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha := hf a (Finset.mem_insert_self a s)
      have hs := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hs ⊢
      rcases ha with h1 | h1 | h1 <;> rcases hs with h2 | h2 | h2 <;> rw [h1, h2] <;> decide
  have hplus_in : ∀ i, primorialCoeffPlus r i ∈ ({-1, 0, 1} : Finset ℤ) := fun i =>
    hprod_in r.primeFactors _ fun p _ => by
      split_ifs <;> first | omega | decide
  have hminus_in : ∀ i, primorialCoeffMinus r i ∈ ({-1, 0, 1} : Finset ℤ) := fun i =>
    hprod_in r.primeFactors _ fun p hp => by
      have hp3 := prime_ge_three_of_mem_odd hodd hp
      split_ifs <;> first | omega | decide
  have hmid : ∀ i, 1 ≤ i → i < r → primorialCoeff r i ∈ ({-1, 0, 1} : Finset ℤ) := by
    intro i hi1 hir
    have hor : primorialCoeffPlus r i = 0 ∨ primorialCoeffMinus r i = 0 := by
      by_contra hboth
      push Not at hboth
      have hall_dvd : ∀ p ∈ r.primeFactors, p ∣ i := by
        intro p hp
        have hp3 := prime_ge_three_of_mem_odd hodd hp
        have hnz1 : ((if i % p = 0 then (1 : ℤ) else 0) - (if i % p = 1 then 1 else 0)) ≠ 0 := by
          intro hz
          exact hboth.1 (Finset.prod_eq_zero hp hz)
        have hnz2 : ((if i % p = 0 then (1 : ℤ) else 0) - (if i % p = p - 1 then 1 else 0)) ≠ 0 := by
          intro hz
          exact hboth.2 (Finset.prod_eq_zero hp hz)
        have hcase1 : i % p = 0 ∨ i % p = 1 := by
          by_contra h; push Not at h; simp [h.1, h.2] at hnz1
        have hcase2 : i % p = 0 ∨ i % p = p - 1 := by
          by_contra h; push Not at h; simp [h.1, h.2] at hnz2
        have h0p : i % p = 0 := by omega
        exact Nat.dvd_of_mod_eq_zero h0p
      have hrdvd : r ∣ i := by
        rw [← prod_primeFactors_eq_of_squarefree (by omega) hsq]
        exact Finset.prod_primes_dvd i (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hall_dvd
      have hle := Nat.le_of_dvd (by omega) hrdvd
      omega
    unfold primorialCoeff
    rcases hor with h1 | h2
    · rw [h1, zero_add]; exact hminus_in i
    · rw [h2, add_zero]; exact hplus_in i
  refine ⟨h0, hmid, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [h0]; simp
  · have hm := hmid i hpos hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    tauto

/-- **Pillar 2.3 — Universal CRT Factorization of `C(ζ)` at EVERY `r`-th Root of Unity in ANY Commutative Ring:**
For any `IsAdmissiblePrimorial r`, any commutative ring `R`, and any `ζ : R` with `ζ ^ r = 1`,
there exist CRT idempotents `m : ℕ → ℕ` (`m p % p = 1`, `(r / p) ∣ m p`) such that:
`ζ * eval ζ ((coeffPoly r (primorialCoeff r)).map (Int.castRingHom R)) = (ζ + (-1) ^ r.primeFactors.card) * ∏ p ∈ r.primeFactors, (1 - ζ ^ m p)`. -/
theorem primorial_poly_eval_root_of_unity {r : ℕ} (hr : IsAdmissiblePrimorial r) :
    ∃ m : ℕ → ℕ,
      (∀ p ∈ r.primeFactors, m p % p = 1 ∧ (r / p) ∣ m p) ∧
      ∀ {R : Type*} [CommRing R] (ζ : R), ζ ^ r = 1 →
        ζ * Polynomial.eval ζ ((coeffPoly r (primorialCoeff r)).map (Int.castRingHom R)) =
          (ζ + (-1 : R) ^ r.primeFactors.card) * ∏ p ∈ r.primeFactors, (1 - ζ ^ m p) := by
  rcases hr with ⟨hr1, hodd, hsq, hcard3, _⟩
  -- Define CRT idempotents m p = (r / p) * ((r / p : ZMod p)⁻¹).val
  let m : ℕ → ℕ := fun p => (r / p) * (((r / p : ZMod p)⁻¹).val)
  have hm_spec : ∀ p ∈ r.primeFactors, m p % p = 1 ∧ (r / p) ∣ m p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hndvd : ¬ p ∣ (r / p) := by
      intro h2
      have hpp : p * p ∣ r := by
        obtain ⟨k, hk⟩ := h2
        exact ⟨k, by rw [← Nat.mul_div_cancel' hp_dvd, hk]; ring⟩
      exact hp_prime.not_isUnit (hsq p hpp)
    have hnz : ((r / p : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hmul1 : ((m p : ℕ) : ZMod p) = 1 := by
      dsimp only [m]
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hnz]
    have hmod1 : m p % p = 1 := by
      have hval := congrArg ZMod.val hmul1
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    exact ⟨hmod1, dvd_mul_right _ _⟩
  refine ⟨m, hm_spec, ?_⟩
  intro R _ ζ hζr
  have hm_other : ∀ p ∈ r.primeFactors, ∀ p' ∈ r.primeFactors, p' ≠ p → p' ∣ m p := by
    intro p hp p' hp' hne
    have hp'_dvd : p' ∣ r := Nat.dvd_of_mem_primeFactors hp'
    have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hcop : Nat.Coprime p' p :=
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp') (Nat.prime_of_mem_primeFactors hp)).mpr hne
    have hp'_dvd_q : p' ∣ r / p := by
      have h1 : p' ∣ p * (r / p) := by rwa [Nat.mul_div_cancel' hp_dvd]
      exact hcop.dvd_of_dvd_mul_left h1
    exact dvd_trans hp'_dvd_q (hm_spec p hp).2
  have hpow_mod : ∀ a : ℕ, ζ ^ (a % r) = ζ ^ a := by
    intro a
    have hdiv : a = a % r + r * (a / r) := (Nat.mod_add_div a r).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hζr, one_pow, mul_one]
  -- Evaluate C(ζ) = ∑_{i < r} c_+(i) ζ^i + ∑_{i < r} c_-(i) ζ^i
  have heval_C : Polynomial.eval ζ ((coeffPoly r (primorialCoeff r)).map (Int.castRingHom R)) =
      (∑ i ∈ Finset.range r, (primorialCoeffPlus r i : R) * ζ ^ i) +
      (∑ i ∈ Finset.range r, (primorialCoeffMinus r i : R) * ζ ^ i) := by
    unfold coeffPoly primorialCoeff
    rw [Polynomial.map_sum,
      show Polynomial.eval ζ (∑ i ∈ Finset.range r, Polynomial.map (Int.castRingHom R)
        (Polynomial.C (primorialCoeffPlus r i + primorialCoeffMinus r i) * Polynomial.X ^ i)) =
        ∑ i ∈ Finset.range r, Polynomial.eval ζ (Polynomial.map (Int.castRingHom R)
        (Polynomial.C (primorialCoeffPlus r i + primorialCoeffMinus r i) * Polynomial.X ^ i)) from
        map_sum (Polynomial.evalRingHom ζ) _ _]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp; ring
  -- Part 1: ∏_{p ∣ r} (1 - ζ^{m p}) = ∑_{i < r} c_+(i) ζ^i
  have hprod_plus : ∏ p ∈ r.primeFactors, (1 - ζ ^ m p) =
      ∑ i ∈ Finset.range r, (primorialCoeffPlus r i : R) * ζ ^ i := by
    have hexp : ∏ p ∈ r.primeFactors, (1 - ζ ^ m p) =
        ∑ S ∈ r.primeFactors.powerset, (-1 : R) ^ S.card * ζ ^ ((∑ p ∈ S, m p) % r) := by
      have h1 : ∏ p ∈ r.primeFactors, (1 - ζ ^ m p) = ∏ p ∈ r.primeFactors, (1 + (-ζ ^ m p)) :=
        Finset.prod_congr rfl fun p _ => by ring
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h2 : ∏ p ∈ S, (-ζ ^ m p) = ∏ p ∈ S, ((-1 : R) * ζ ^ m p) :=
        Finset.prod_congr rfl fun p _ => by ring
      rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hpow_mod]
    rw [hexp]
    let φ : Finset ℕ → ℕ := fun S => (∑ p ∈ S, m p) % r
    have hφ_mod : ∀ S ∈ r.primeFactors.powerset, ∀ p ∈ r.primeFactors,
        φ S % p = if p ∈ S then 1 else 0 := by
      intro S hS p hp
      have hSsub := Finset.mem_powerset.mp hS
      have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
      have h1 : φ S % p = (∑ q ∈ S, m q) % p := Nat.mod_mod_of_dvd _ hp_dvd
      rw [h1]
      by_cases hpS : p ∈ S
      · simp only [hpS, ↓reduceIte]
        rw [← Finset.add_sum_erase S m hpS, Nat.add_mod]
        have hrest : (∑ q ∈ S.erase p, m q) % p = 0 := by
          apply Nat.mod_eq_zero_of_dvd
          refine Finset.dvd_sum fun q hq => ?_
          exact hm_other q (hSsub (Finset.mem_of_mem_erase hq)) p hp (Finset.ne_of_mem_erase hq).symm
        rw [hrest, add_zero, Nat.mod_mod, (hm_spec p hp).1]
      · simp only [hpS, ↓reduceIte]
        apply Nat.mod_eq_zero_of_dvd
        refine Finset.dvd_sum fun q hq => ?_
        exact hm_other q (hSsub hq) p hp (fun heq => hpS (heq ▸ hq))
    have hφ_inj : Set.InjOn φ (r.primeFactors.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      ext p
      by_cases hp : p ∈ r.primeFactors
      · have h1 := hφ_mod S₁ hS₁ p hp
        have h2 := hφ_mod S₂ hS₂ p hp
        rw [heq] at h1
        have hiff : (if p ∈ S₁ then (1 : ℕ) else 0) = (if p ∈ S₂ then 1 else 0) := h1.symm.trans h2
        by_cases h1p : p ∈ S₁ <;> by_cases h2p : p ∈ S₂ <;> simp [h1p, h2p] at hiff ⊢
      · have h1 : p ∉ S₁ := fun h => hp (Finset.mem_powerset.mp hS₁ h)
        have h2 : p ∉ S₂ := fun h => hp (Finset.mem_powerset.mp hS₂ h)
        simp [h1, h2]
    have hφ_coeff : ∀ S ∈ r.primeFactors.powerset,
        primorialCoeffPlus r (φ S) = (-1 : ℤ) ^ S.card := by
      intro S hS
      have hSsub := Finset.mem_powerset.mp hS
      unfold primorialCoeffPlus
      have hterm : ∀ p ∈ r.primeFactors,
          ((if φ S % p = 0 then (1 : ℤ) else 0) - (if φ S % p = 1 then 1 else 0)) =
            if p ∈ S then -1 else 1 := by
        intro p hp
        rw [hφ_mod S hS p hp]
        by_cases hpS : p ∈ S <;> simp [hpS]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      have hfilt : r.primeFactors.filter (· ∈ S) = S := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
      rw [hfilt]
    -- Rewrite RHS by restricting to image of φ
    have hsub_img : r.primeFactors.powerset.image φ ⊆ Finset.range r := by
      intro i hi
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hzero_out : ∀ i ∈ Finset.range r, i ∉ r.primeFactors.powerset.image φ →
        (primorialCoeffPlus r i : R) * ζ ^ i = 0 := by
      intro i hi hni
      have hci0 : primorialCoeffPlus r i = 0 := by
        by_contra hnz
        have hall : ∀ p ∈ r.primeFactors, i % p = 0 ∨ i % p = 1 := by
          intro p hp
          have hfnz : ((if i % p = 0 then (1 : ℤ) else 0) - (if i % p = 1 then 1 else 0)) ≠ 0 :=
            fun hz => hnz (Finset.prod_eq_zero hp hz)
          by_contra h; push Not at h; simp [h.1, h.2] at hfnz
        set S := r.primeFactors.filter (fun p => i % p = 1)
        have hSmem : S ∈ r.primeFactors.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        have hcongr : ∀ p ∈ r.primeFactors, p ∣ (i + r - φ S) := by
          intro p hp
          have h1 : φ S % p = i % p := by
            rw [hφ_mod S hSmem p hp]
            rcases hall p hp with h0 | h1p
            · have : p ∉ S := by simp [S, h0]
              simp [this, h0]
            · have : p ∈ S := by simp [S, hp, h1p]
              simp [this, h1p]
          have hφ_lt : φ S < r := Nat.mod_lt _ (by omega)
          have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
          have h1Z : (φ S : ℤ) % (p : ℤ) = (i : ℤ) % (p : ℤ) := by exact_mod_cast h1
          have hdiv_sub : (p : ℤ) ∣ ((i : ℤ) - (φ S : ℤ)) :=
            Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1Z, sub_self, Int.zero_emod])
          have hdiv_tot : (p : ℤ) ∣ ((i + r - φ S : ℕ) : ℤ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
            have : (i : ℤ) + (r : ℤ) - (φ S : ℤ) = ((i : ℤ) - (φ S : ℤ)) + (r : ℤ) := by ring
            rw [this]; exact dvd_add hdiv_sub (Int.natCast_dvd_natCast.mpr hp_dvd)
          exact Int.natCast_dvd_natCast.mp hdiv_tot
        have hrdvd : r ∣ (i + r - φ S) := by
          have h1 := Finset.prod_primes_dvd (i + r - φ S)
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hcongr
          rwa [prod_primeFactors_eq_of_squarefree (by omega) hsq] at h1
        have hi_lt : i < r := Finset.mem_range.mp hi
        have hφ_lt : φ S < r := Nat.mod_lt _ (by omega)
        have hpos_diff : 0 < i + r - φ S := by omega
        have hlt2_diff : i + r - φ S < 2 * r := by omega
        obtain ⟨k, hk⟩ := hrdvd
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        have heq : φ S = i := by omega
        exact hni (Finset.mem_image.mpr ⟨S, hSmem, heq⟩)
      rw [hci0, Int.cast_zero, zero_mul]
    rw [← Finset.sum_subset hsub_img hzero_out, Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hφ_coeff S hS, Int.cast_pow, Int.cast_neg, Int.cast_one]
  -- Part 2: ∏_{p ∣ r} (1 - ζ^{(p - 1) * m p}) = ∑_{i < r} c_-(i) ζ^i
  have hprod_minus : ∏ p ∈ r.primeFactors, (1 - ζ ^ ((p - 1) * m p)) =
      ∑ i ∈ Finset.range r, (primorialCoeffMinus r i : R) * ζ ^ i := by
    have hexp : ∏ p ∈ r.primeFactors, (1 - ζ ^ ((p - 1) * m p)) =
        ∑ S ∈ r.primeFactors.powerset, (-1 : R) ^ S.card * ζ ^ ((∑ p ∈ S, (p - 1) * m p) % r) := by
      have h1 : ∏ p ∈ r.primeFactors, (1 - ζ ^ ((p - 1) * m p)) =
          ∏ p ∈ r.primeFactors, (1 + (-ζ ^ ((p - 1) * m p))) :=
        Finset.prod_congr rfl fun p _ => by ring
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h2 : ∏ p ∈ S, (-ζ ^ ((p - 1) * m p)) = ∏ p ∈ S, ((-1 : R) * ζ ^ ((p - 1) * m p)) :=
        Finset.prod_congr rfl fun p _ => by ring
      rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hpow_mod]
    rw [hexp]
    let ψ : Finset ℕ → ℕ := fun S => (∑ p ∈ S, (p - 1) * m p) % r
    have hψ_mod : ∀ S ∈ r.primeFactors.powerset, ∀ p ∈ r.primeFactors,
        ψ S % p = if p ∈ S then p - 1 else 0 := by
      intro S hS p hp
      have hSsub := Finset.mem_powerset.mp hS
      have hp3 := prime_ge_three_of_mem_odd hodd hp
      have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
      have h1 : ψ S % p = (∑ q ∈ S, (q - 1) * m q) % p := Nat.mod_mod_of_dvd _ hp_dvd
      rw [h1]
      by_cases hpS : p ∈ S
      · simp only [hpS, ↓reduceIte]
        rw [← Finset.add_sum_erase S (fun q => (q - 1) * m q) hpS, Nat.add_mod]
        have hrest : (∑ q ∈ S.erase p, (q - 1) * m q) % p = 0 := by
          apply Nat.mod_eq_zero_of_dvd
          refine Finset.dvd_sum fun q hq => dvd_mul_of_dvd_right
            (hm_other q (hSsub (Finset.mem_of_mem_erase hq)) p hp (Finset.ne_of_mem_erase hq).symm) _
        rw [hrest, add_zero, Nat.mod_mod, Nat.mul_mod, (hm_spec p hp).1, mul_one,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      · simp only [hpS, ↓reduceIte]
        apply Nat.mod_eq_zero_of_dvd
        refine Finset.dvd_sum fun q hq => dvd_mul_of_dvd_right
          (hm_other q (hSsub hq) p hp (fun heq => hpS (heq ▸ hq))) _
    have hψ_inj : Set.InjOn ψ (r.primeFactors.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      ext p
      by_cases hp : p ∈ r.primeFactors
      · have hp3 := prime_ge_three_of_mem_odd hodd hp
        have h1 := hψ_mod S₁ hS₁ p hp
        have h2 := hψ_mod S₂ hS₂ p hp
        rw [heq] at h1
        have hiff : (if p ∈ S₁ then p - 1 else 0) = (if p ∈ S₂ then p - 1 else 0) := h1.symm.trans h2
        by_cases h1p : p ∈ S₁ <;> by_cases h2p : p ∈ S₂ <;> simp [h1p, h2p] at hiff ⊢ <;> omega
      · have h1 : p ∉ S₁ := fun h => hp (Finset.mem_powerset.mp hS₁ h)
        have h2 : p ∉ S₂ := fun h => hp (Finset.mem_powerset.mp hS₂ h)
        simp [h1, h2]
    have hψ_coeff : ∀ S ∈ r.primeFactors.powerset,
        primorialCoeffMinus r (ψ S) = (-1 : ℤ) ^ S.card := by
      intro S hS
      have hSsub := Finset.mem_powerset.mp hS
      unfold primorialCoeffMinus
      have hterm : ∀ p ∈ r.primeFactors,
          ((if ψ S % p = 0 then (1 : ℤ) else 0) - (if ψ S % p = p - 1 then 1 else 0)) =
            if p ∈ S then -1 else 1 := by
        intro p hp
        have hp3 := prime_ge_three_of_mem_odd hodd hp
        rw [hψ_mod S hS p hp]
        by_cases hpS : p ∈ S
        · have hne0 : p - 1 ≠ 0 := by omega
          simp [hpS, hne0]
        · have hne0 : 0 ≠ p - 1 := by omega
          simp [hpS, hne0]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      have hfilt : r.primeFactors.filter (· ∈ S) = S := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
      rw [hfilt]
    have hsub_img : r.primeFactors.powerset.image ψ ⊆ Finset.range r := by
      intro i hi
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hzero_out : ∀ i ∈ Finset.range r, i ∉ r.primeFactors.powerset.image ψ →
        (primorialCoeffMinus r i : R) * ζ ^ i = 0 := by
      intro i hi hni
      have hci0 : primorialCoeffMinus r i = 0 := by
        by_contra hnz
        have hall : ∀ p ∈ r.primeFactors, i % p = 0 ∨ i % p = p - 1 := by
          intro p hp
          have hfnz : ((if i % p = 0 then (1 : ℤ) else 0) - (if i % p = p - 1 then 1 else 0)) ≠ 0 :=
            fun hz => hnz (Finset.prod_eq_zero hp hz)
          by_contra h; push Not at h; simp [h.1, h.2] at hfnz
        set S := r.primeFactors.filter (fun p => i % p = p - 1)
        have hSmem : S ∈ r.primeFactors.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        have hcongr : ∀ p ∈ r.primeFactors, p ∣ (i + r - ψ S) := by
          intro p hp
          have hp3 := prime_ge_three_of_mem_odd hodd hp
          have h1 : ψ S % p = i % p := by
            rw [hψ_mod S hSmem p hp]
            rcases hall p hp with h0 | h1p
            · have : p ∉ S := by simp [S, h0]; omega
              simp [this, h0]
            · have : p ∈ S := by simp [S, hp, h1p]
              simp [this, h1p]
          have hψ_lt : ψ S < r := Nat.mod_lt _ (by omega)
          have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
          have h1Z : (ψ S : ℤ) % (p : ℤ) = (i : ℤ) % (p : ℤ) := by exact_mod_cast h1
          have hdiv_sub : (p : ℤ) ∣ ((i : ℤ) - (ψ S : ℤ)) :=
            Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1Z, sub_self, Int.zero_emod])
          have hdiv_tot : (p : ℤ) ∣ ((i + r - ψ S : ℕ) : ℤ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
            have : (i : ℤ) + (r : ℤ) - (ψ S : ℤ) = ((i : ℤ) - (ψ S : ℤ)) + (r : ℤ) := by ring
            rw [this]; exact dvd_add hdiv_sub (Int.natCast_dvd_natCast.mpr hp_dvd)
          exact Int.natCast_dvd_natCast.mp hdiv_tot
        have hrdvd : r ∣ (i + r - ψ S) := by
          have h1 := Finset.prod_primes_dvd (i + r - ψ S)
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hcongr
          rwa [prod_primeFactors_eq_of_squarefree (by omega) hsq] at h1
        have hi_lt : i < r := Finset.mem_range.mp hi
        have hψ_lt : ψ S < r := Nat.mod_lt _ (by omega)
        have hpos_diff : 0 < i + r - ψ S := by omega
        have hlt2_diff : i + r - ψ S < 2 * r := by omega
        obtain ⟨k, hk⟩ := hrdvd
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        have heq : ψ S = i := by omega
        exact hni (Finset.mem_image.mpr ⟨S, hSmem, heq⟩)
      rw [hci0, Int.cast_zero, zero_mul]
    rw [← Finset.sum_subset hsub_img hzero_out, Finset.sum_image hψ_inj]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hψ_coeff S hS, Int.cast_pow, Int.cast_neg, Int.cast_one]
  -- Part 3: Combine via ∏_{p ∣ r} ζ^{m p} = ζ and ζ^{m p} * (1 - ζ^{(p-1) m p}) = -(1 - ζ^{m p})
  have hprod_ζ : ∏ p ∈ r.primeFactors, ζ ^ m p = ζ := by
    rw [Finset.prod_pow_eq_pow_sum, ← hpow_mod]
    have hmod_one : (∑ p ∈ r.primeFactors, m p) % r = 1 := by
      have hall : ∀ p ∈ r.primeFactors, p ∣ ((∑ q ∈ r.primeFactors, m q) % r + r - 1) := by
        intro p hp
        have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
        have h1 : ((∑ q ∈ r.primeFactors, m q) % r) % p = 1 := by
          rw [Nat.mod_mod_of_dvd _ hp_dvd, ← Finset.add_sum_erase r.primeFactors m hp, Nat.add_mod]
          have hrest : (∑ q ∈ r.primeFactors.erase p, m q) % p = 0 := by
            apply Nat.mod_eq_zero_of_dvd
            refine Finset.dvd_sum fun q hq =>
              hm_other q (Finset.mem_of_mem_erase hq) p hp (Finset.ne_of_mem_erase hq).symm
          rw [hrest, add_zero, Nat.mod_mod, (hm_spec p hp).1]
        have hlt := Nat.mod_lt (∑ q ∈ r.primeFactors, m q) (by omega : 0 < r)
        have h1Z : (((∑ q ∈ r.primeFactors, m q) % r : ℕ) : ℤ) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
          have hp3 := prime_ge_three_of_mem_odd hodd hp
          have : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [this]; exact_mod_cast h1
        have hdiv_sub : (p : ℤ) ∣ ((((∑ q ∈ r.primeFactors, m q) % r : ℕ) : ℤ) - 1) :=
          Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1Z, sub_self, Int.zero_emod])
        have hdiv_tot : (p : ℤ) ∣ (((∑ q ∈ r.primeFactors, m q) % r + r - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          have : (((∑ q ∈ r.primeFactors, m q) % r : ℕ) : ℤ) + (r : ℤ) - 1 =
              ((((∑ q ∈ r.primeFactors, m q) % r : ℕ) : ℤ) - 1) + (r : ℤ) := by ring
          rw [this]; exact dvd_add hdiv_sub (Int.natCast_dvd_natCast.mpr hp_dvd)
        exact Int.natCast_dvd_natCast.mp hdiv_tot
      have hrdvd : r ∣ ((∑ q ∈ r.primeFactors, m q) % r + r - 1) := by
        have h1 := Finset.prod_primes_dvd ((∑ q ∈ r.primeFactors, m q) % r + r - 1)
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hall
        rwa [prod_primeFactors_eq_of_squarefree (by omega) hsq] at h1
      have hlt := Nat.mod_lt (∑ q ∈ r.primeFactors, m q) (by omega : 0 < r)
      have hpos_d : 0 < (∑ q ∈ r.primeFactors, m q) % r + r - 1 := by omega
      have hlt2_d : (∑ q ∈ r.primeFactors, m q) % r + r - 1 < 2 * r := by omega
      obtain ⟨k, hk⟩ := hrdvd
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      omega
    rw [hmod_one, pow_one]
  have hrel : ζ * ∏ p ∈ r.primeFactors, (1 - ζ ^ ((p - 1) * m p)) =
      (-1 : R) ^ r.primeFactors.card * ∏ p ∈ r.primeFactors, (1 - ζ ^ m p) := by
    conv_lhs => arg 1; rw [← hprod_ζ]
    rw [← Finset.prod_mul_distrib]
    have hfactor : ∀ p ∈ r.primeFactors,
        ζ ^ m p * (1 - ζ ^ ((p - 1) * m p)) = (-1 : R) * (1 - ζ ^ m p) := by
      intro p hp
      have hp3 := prime_ge_three_of_mem_odd hodd hp
      have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
      have hpm : r ∣ p * m p := by
        obtain ⟨k, hk⟩ := (hm_spec p hp).2
        exact ⟨k, by rw [hk, ← mul_assoc, Nat.mul_div_cancel' hp_dvd]⟩
      have hζpm : ζ ^ (p * m p) = 1 := by
        obtain ⟨k, hk⟩ := hpm
        rw [hk, pow_mul, hζr, one_pow]
      have hadd : m p + (p - 1) * m p = p * m p := by
        calc m p + (p - 1) * m p = (1 + (p - 1)) * m p := by ring
          _ = p * m p := by rw [Nat.add_sub_cancel' (by omega)]
      calc ζ ^ m p * (1 - ζ ^ ((p - 1) * m p))
          = ζ ^ m p - ζ ^ (m p + (p - 1) * m p) := by rw [mul_sub, mul_one, ← pow_add]
        _ = ζ ^ m p - 1 := by rw [hadd, hζpm]
        _ = (-1 : R) * (1 - ζ ^ m p) := by ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const]
  rw [heval_C, mul_add, ← hprod_plus, ← hprod_minus, hrel]
  ring

/-- **Pillar 2.4 — Zero Active Nonprimitive Fourier Modes (`activeDivisors r c = {r}`):**
For every `IsAdmissiblePrimorial r`, ONLY `Φ_r` is active (`activeModeCount r c = φ(r)`),
and `(X - 1) * inactivePoly r c ∣ coeffPoly r c`! -/
theorem primorial_activeDivisors_eq_singleton {r : ℕ} (hr : IsAdmissiblePrimorial r) :
    activeDivisors r (primorialCoeff r) = {r} ∧
    activeModeCount r (primorialCoeff r) = Nat.totient r ∧
    (Polynomial.X - 1) * inactivePoly r (primorialCoeff r) ∣ coeffPoly r (primorialCoeff r) := by
  obtain ⟨m, hm_spec, hcrt⟩ := primorial_poly_eval_root_of_unity hr
  rcases hr with ⟨hr1, hodd, hsq, hcard3, _⟩
  have hact : activeDivisors r (primorialCoeff r) = {r} := by
    ext d
    rw [mem_activeDivisors, Finset.mem_singleton, Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, hdr, _⟩, hndvd⟩
      by_contra hne
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdr (by omega)
      -- There exists p ∈ r.primeFactors not dividing d
      have hexp : ∃ p ∈ r.primeFactors, ¬ p ∣ d := by
        by_contra hall
        push Not at hall
        have hrdvd : r ∣ d := by
          rw [← prod_primeFactors_eq_of_squarefree (by omega) hsq]
          exact Finset.prod_primes_dvd d (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hall
        exact hne (Nat.dvd_antisymm hdr hrdvd)
      obtain ⟨p, hp, hpnd⟩ := hexp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
      have hcop : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hpnd).symm
      have hd_dvd_q : d ∣ r / p := hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hp_dvd])
      have hd_dvd_m : d ∣ m p := dvd_trans hd_dvd_q (hm_spec p hp).2
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
      have hζd : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
      have hζr : ζ ^ r = 1 := by obtain ⟨k, rfl⟩ := hdr; rw [pow_mul, hζd.pow_eq_one, one_pow]
      have hζm : ζ ^ m p = 1 := by obtain ⟨k, hk⟩ := hd_dvd_m; rw [hk, pow_mul, hζd.pow_eq_one, one_pow]
      have h0 := hcrt ζ hζr
      rw [Finset.prod_eq_zero hp (by rw [hζm, sub_self]), mul_zero] at h0
      have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
      have hev0 : Polynomial.eval ζ ((coeffPoly r (primorialCoeff r)).map (Int.castRingHom ℂ)) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hζ_ne
      exact hndvd ((cyclotomic_dvd_int_iff_eval_zero hd_pos _ hζd).mpr hev0)
    · intro hdeq; rw [hdeq]
      refine ⟨⟨by omega, dvd_refl r, by omega⟩, fun hdvd => ?_⟩
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
      have hζr : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
      have hev0 : Polynomial.eval ζ ((coeffPoly r (primorialCoeff r)).map (Int.castRingHom ℂ)) = 0 :=
        (cyclotomic_dvd_int_iff_eval_zero (by omega) _ hζr).mp hdvd
      have h0 := hcrt ζ hζr.pow_eq_one
      rw [hev0, mul_zero] at h0
      rcases mul_eq_zero.mp h0.symm with hsign | hprod0
      · have hζ_sq : ζ ^ 2 = 1 := by
          have h1 : ζ = -((-1 : ℂ) ^ r.primeFactors.card) := eq_neg_of_add_eq_zero_left hsign
          rw [h1, neg_sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hr2 : r ∣ 2 := hζr.dvd_of_pow_eq_one 2 hζ_sq
        have hle2 : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
        rcases hodd with ⟨k, hk⟩
        omega
      · rw [Finset.prod_eq_zero_iff] at hprod0
        obtain ⟨p, hp, hp0⟩ := hprod0
        have hζm1 : ζ ^ m p = 1 := (sub_eq_zero.mp hp0).symm
        have hrm : r ∣ m p := hζr.dvd_of_pow_eq_one (m p) hζm1
        have hpm : p ∣ m p := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hrm
        have hmod0 : m p % p = 0 := Nat.mod_eq_zero_of_dvd hpm
        have hmod1 := (hm_spec p hp).1
        omega
  have hmode : activeModeCount r (primorialCoeff r) = Nat.totient r := by
    unfold activeModeCount; rw [hact, Finset.sum_singleton]
  have hdvd_X1 : (Polynomial.X - 1 : ℤ[X]) ∣ coeffPoly r (primorialCoeff r) := by
    have h1 := hcrt (1 : ℂ) (one_pow r)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < r.primeFactors.card)
    rw [one_mul, Finset.prod_eq_zero hp (by simp), mul_zero] at h1
    have hprim1 : IsPrimitiveRoot (1 : ℂ) 1 := IsPrimitiveRoot.one
    have hcyc1 : Polynomial.cyclotomic 1 ℤ = Polynomial.X - 1 := Polynomial.cyclotomic_one ℤ
    rw [← hcyc1]
    exact (cyclotomic_dvd_int_iff_eval_zero one_pos _ hprim1).mpr h1
  have hdvd_prod : (Polynomial.X - 1) * inactivePoly r (primorialCoeff r) ∣ coeffPoly r (primorialCoeff r) := by
    have hcopQ : IsCoprime ((Polynomial.X - 1 : ℤ[X]).map (Int.castRingHom ℚ))
        ((inactivePoly r (primorialCoeff r)).map (Int.castRingHom ℚ)) := by
      unfold inactivePoly
      rw [Polynomial.map_prod]
      refine IsCoprime.prod_right fun d hd => ?_
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp (mem_inactiveDivisors.mp hd).1).1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (mem_inactiveDivisors.mp hd).1).2
      rw [Polynomial.map_cyclotomic, ← Polynomial.cyclotomic_one ℤ, Polynomial.map_cyclotomic]
      have hirr1 := Polynomial.cyclotomic.irreducible_rat one_pos
      have hirr2 := Polynomial.cyclotomic.irreducible_rat hd_pos
      rw [hirr1.coprime_iff_not_dvd]
      intro hdvd
      have heq := Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic 1 ℚ)
        (Polynomial.cyclotomic.monic d ℚ) (hirr1.associated_of_dvd hirr2 hdvd)
      have h0 : Polynomial.eval (1 : ℂ) (Polynomial.cyclotomic d ℂ) = 0 := by
        have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) heq
        rw [Polynomial.map_cyclotomic, Polynomial.map_cyclotomic] at hmap
        rw [← hmap, Polynomial.cyclotomic_one]; simp
      have hprim := (Polynomial.isRoot_cyclotomic_iff_charZero hd_pos).mp h0
      exact hd1 (hprim.unique IsPrimitiveRoot.one)
    have hmulQ : ((Polynomial.X - 1) * inactivePoly r (primorialCoeff r)).map (Int.castRingHom ℚ) ∣
        (coeffPoly r (primorialCoeff r)).map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul]
      exact hcopQ.mul_dvd (Polynomial.map_dvd _ hdvd_X1)
        (Polynomial.map_dvd _ (inactivePoly_dvd_coeffPoly (by omega) _))
    have hmon : ((Polynomial.X - 1 : ℤ[X]) * inactivePoly r (primorialCoeff r)).Monic :=
      (Polynomial.monic_X_sub_C 1).mul (inactivePoly_monic r _)
    exact monic_dvd_int_of_dvd_rat hmon hmulQ
  exact ⟨hact, hmode, hdvd_prod⟩

private lemma flatten_take_sum_41b (B : ℕ → List ℕ) (ell s : ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s) (r i j : ℕ) (hi : i < r) (hj : j ≤ ell) :
    ((((List.range r).map B).flatten).take (i * ell + j)).sum = i * s + ((B i).take j).sum := by
  have hsplit_range : List.range r =
      List.range i ++ (i :: (List.range (r - i - 1)).map (fun x => i + (x + 1))) := by
    have h1 : List.range r = List.range i ++ (List.range (r - i)).map (fun x => i + x) := by
      have : r = i + (r - i) := by omega
      conv_lhs => rw [this]
      rw [List.range_add]
    rw [h1, show r - i = (r - i - 1) + 1 by omega, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, add_comm]
  have hlen_pre : (((List.range i).map B).flatten).length = i * ell :=
    flatten_range_length_41b B ell (fun k => (hB k).1) i
  have hsum_pre : (((List.range i).map B).flatten).sum = i * s :=
    flatten_range_sum_41b B s (fun k => (hB k).2) i
  rw [hsplit_range, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
    List.take_append, hlen_pre,
    List.take_of_length_le (by rw [hlen_pre]; omega),
    show i * ell + j - i * ell = j by omega,
    List.take_append_of_le_length (by rw [(hB i).1]; exact hj),
    List.sum_append, hsum_pre]

/-- **Pillar 2.5 — Strict Raneyness, Primitivity, & Corridor Membership for `strictRaneyPrimorial`:**
For any `IsAdmissiblePrimorial r` and `ℓ ≥ 8` with `3^ℓ < 2^s` and `2^{r s} < 2 * 3^{r ℓ}`,
`a = strictRaneyPrimorial ell s r` has length `r * ℓ`, sum `r * s = ceilS (r * ℓ)`, all entries `≥ 1`,
`IsStrictRaney a`, `IsCorridorWord (r * ℓ) a`, and `IsPrimitiveWord a`. -/
theorem strictRaneyPrimorial_raney_and_prim {ell s r : ℕ}
    (hr : IsAdmissiblePrimorial r) (hell : 8 ≤ ell)
    (hVU : 3 ^ ell < 2 ^ s) (hcorr : 2 ^ (r * s) < 2 * 3 ^ (r * ell)) :
    let a := strictRaneyPrimorial ell s r
    a.length = r * ell ∧ a.sum = r * s ∧ (∀ v ∈ a, 1 ≤ v) ∧
    IsStrictRaney a ∧ IsCorridorWord (r * ell) a ∧ IsPrimitiveWord a := by
  dsimp only
  have hr1 : 1 < r := hr.1
  have h2s_lt : 2 ^ s < 2 * 3 ^ ell := by
    by_contra hge; push Not at hge
    have h1 : (2 * 3 ^ ell) ^ r ≤ (2 ^ s) ^ r := Nat.pow_le_pow_left hge r
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r] at h1
    have h2r : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 * 3 ^ (r * ell) ≤ 2 ^ r * 3 ^ (r * ell) := Nat.mul_le_mul_right _ h2r
    omega
  -- Deduce 11 * ell < 7 * s (from 2^11 < 3^7), 3 * ell < 2 * s (from 2^3 < 3^2), and s < 2 * ell
  have h11_7 : 11 * ell < 7 * s := by
    have h1 : (2 ^ 11) ^ ell < (3 ^ 7) ^ ell := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : (3 ^ ell) ^ 7 < (2 ^ s) ^ 7 := Nat.pow_lt_pow_left hVU (by decide)
    rw [← pow_mul, ← pow_mul] at h1 h2
    rw [mul_comm 7 ell] at h1
    have h3 : 2 ^ (11 * ell) < 2 ^ (s * 7) := lt_trans h1 h2
    have h4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    omega
  have h3_2 : 3 * ell < 2 * s := by
    have h1 : (2 ^ 3) ^ ell < (3 ^ 2) ^ ell := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : (3 ^ ell) ^ 2 < (2 ^ s) ^ 2 := Nat.pow_lt_pow_left hVU (by decide)
    rw [← pow_mul, ← pow_mul] at h1 h2
    rw [mul_comm 2 ell] at h1
    have h3 : 2 ^ (3 * ell) < 2 ^ (s * 2) := lt_trans h1 h2
    have h4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    omega
  have hs_lt_2ell : s < 2 * ell := by
    have h3_le : 2 * 3 ^ ell ≤ 4 ^ ell := by
      have h1 : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
      have h2 : 3 ^ (ell - 3) ≤ 4 ^ (ell - 3) := Nat.pow_le_pow_left (by decide) (ell - 3)
      calc 2 * 3 ^ ell = (2 * 3 ^ 3) * 3 ^ (ell - 3) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
        _ ≤ 4 ^ 3 * 4 ^ (ell - 3) := Nat.mul_le_mul h1 h2
        _ = 4 ^ ell := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h2s_4 : 2 ^ s < 2 ^ (2 * ell) := by
      rw [pow_mul]; exact lt_of_lt_of_le h2s_lt h3_le
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2s_4
  have hs_ge : ell + 4 ≤ s := by omega
  obtain ⟨hfl, hfs, hfp⟩ := floorSuffix7_specs hell hs_ge
  have hpref_spec := primorialPrefix_exact_values.2.2.2.2.1
  have hB : ∀ i, (primorialBlock ell s r i).length = ell ∧ (primorialBlock ell s r i).sum = s ∧
      ∀ v ∈ primorialBlock ell s r i, 1 ≤ v := by
    intro i
    obtain ⟨hpl, hps, hpp⟩ := hpref_spec (primorialCoeff r i)
    unfold primorialBlock
    refine ⟨by rw [List.length_append, hpl, hfl]; omega,
      by rw [List.sum_append, hps, hfs]; omega, fun v hv => ?_⟩
    rcases List.mem_append.mp hv with h1 | h2
    · exact hpp v h1
    · exact hfp v h2
  set w := primorialWord ell s r with hw_def
  have hw_len : w.length = r * ell := flatten_range_length_41b _ ell (fun i => (hB i).1) r
  have hw_sum : w.sum = r * s := flatten_range_sum_41b _ s (fun i => (hB i).2.1) r
  have hw_pos : ∀ v ∈ w, 1 ≤ v := by
    intro v hv
    simp only [w, primorialWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (hB i).2.2 v hvl
  obtain ⟨hc0, hcmid, _⟩ := primorialCoeff_values_and_unique_two hr
  -- (w.take 2).sum = 4 since block 0 has prefix [1, 3, 1, 1, 1, 1, 3]
  have hw2 : (w.take 2).sum = 4 := by
    have h1 := flatten_take_sum_41b (primorialBlock ell s r) ell s
      (fun i => ⟨(hB i).1, (hB i).2.1⟩) r 0 2 (by omega) (by omega)
    simp only [zero_mul, zero_add] at h1
    rw [hw_def, primorialWord, h1]
    have h0 : primorialBlock ell s r 0 = [1, 3, 1, 1, 1, 1, 3] ++ floorSuffix7 ell s := by
      unfold primorialBlock
      rw [hc0, primorialPrefix_exact_values.2.2.2.1.1]
    rw [h0, List.take_append_of_le_length (by decide)]
    decide
  -- Unique discrepancy maximum at position 2 of w!
  have hdisc : ∀ m < r * ell, m ≠ 2 →
      ((r * ell : ℤ) * ((w.take m).sum : ℤ) - (m : ℤ) * (r * s : ℤ)) <
        ((r * ell : ℤ) * 4 - 2 * (r * s : ℤ)) := by
    intro m hm hm2
    set i := m / ell with hi_def
    set j := m % ell with hj_def
    have hi_lt : i < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj_lt : j < ell := Nat.mod_lt m (by omega)
    have hm_eq : m = i * ell + j := by rw [mul_comm, Nat.div_add_mod]
    have htake : (w.take m).sum = i * s + ((primorialBlock ell s r i).take j).sum := by
      rw [hm_eq]
      exact flatten_take_sum_41b (primorialBlock ell s r) ell s
        (fun k => ⟨(hB k).1, (hB k).2.1⟩) r i j hi_lt hj_lt.le
    have hblock : (ell : ℤ) * (((primorialBlock ell s r i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ) <
        (ell : ℤ) * 4 - 2 * (s : ℤ) := by
      by_cases hj7 : j < 7
      · have htake_pref : (primorialBlock ell s r i).take j =
            (primorialPrefix (primorialCoeff r i)).take j := by
          unfold primorialBlock
          exact List.take_append_of_le_length (by rw [(hpref_spec _).1]; omega)
        rw [htake_pref]
        by_cases hi0 : i = 0
        · rw [hi0, zero_mul, zero_add] at hm_eq
          rw [hi0]
          have hj2 : j ≠ 2 := by omega
          rw [hc0, primorialPrefix_exact_values.2.2.2.1.1]
          interval_cases j <;> first | exact absurd rfl hj2 | (simp; omega)
        · have hci := hcmid i (Nat.pos_of_ne_zero hi0) hi_lt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hci
          rcases hci with h | h | h
          · rw [h, primorialPrefix_exact_values.1.1]
            interval_cases j <;> simp <;> omega
          · rw [h, primorialPrefix_exact_values.2.1.1]
            interval_cases j <;> simp <;> omega
          · rw [h, primorialPrefix_exact_values.2.2.1.1]
            interval_cases j <;> simp <;> omega
      · have htake_suf : ((primorialBlock ell s r i).take j).sum =
            11 + (j - 7) * (s - 11) / (ell - 7) := by
          unfold primorialBlock
          rw [List.take_append, List.take_of_length_le (by rw [(hpref_spec _).1]; omega),
            (hpref_spec _).1, List.sum_append, (hpref_spec _).2.1,
            floorSuffix7_take_sum (j - 7) (by omega)]
        rw [htake_suf]
        have hle0 : ell * (11 + (j - 7) * (s - 11) / (ell - 7)) ≤ j * s := by
          have hdiv_le : (ell - 7) * ((j - 7) * (s - 11) / (ell - 7)) ≤ (j - 7) * (s - 11) :=
            Nat.mul_div_le _ _
          refine Nat.le_of_mul_le_mul_left ?_ (show 0 < ell - 7 by omega)
          have h1 : (ell - 7) * (ell * (11 + (j - 7) * (s - 11) / (ell - 7))) ≤
              (ell - 7) * (ell * 11) + ell * ((j - 7) * (s - 11)) := by
            calc (ell - 7) * (ell * (11 + (j - 7) * (s - 11) / (ell - 7)))
                = (ell - 7) * (ell * 11) + ell * ((ell - 7) * ((j - 7) * (s - 11) / (ell - 7))) := by ring
              _ ≤ (ell - 7) * (ell * 11) + ell * ((j - 7) * (s - 11)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left ell hdiv_le) _
          have h2 : (ell - 7) * (ell * 11) + ell * ((j - 7) * (s - 11)) ≤ (ell - 7) * (j * s) := by
            have hz : (((ell - 7) * (ell * 11) + ell * ((j - 7) * (s - 11)) : ℕ) : ℤ) ≤
                (((ell - 7) * (j * s) : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_mul, Nat.cast_sub (by omega : 7 ≤ ell),
                Nat.cast_sub (by omega : 7 ≤ j), Nat.cast_sub (by omega : 11 ≤ s)]
              push_cast
              have hid : ((ell : ℤ) - 7) * ((j : ℤ) * s) -
                  (((ell : ℤ) - 7) * ((ell : ℤ) * 11) + (ell : ℤ) * (((j : ℤ) - 7) * ((s : ℤ) - 11))) =
                  ((ell : ℤ) - j) * (7 * (s : ℤ) - 11 * ell) := by ring
              have hnn : 0 ≤ ((ell : ℤ) - j) * (7 * (s : ℤ) - 11 * ell) :=
                mul_nonneg (by omega) (by omega)
              linarith
            exact_mod_cast hz
          exact le_trans h1 h2
        have hle0Z : (ell : ℤ) * (11 + (j - 7) * (s - 11) / (ell - 7) : ℕ) ≤ (j : ℤ) * (s : ℤ) := by
          exact_mod_cast hle0
        omega
    rw [htake, hm_eq]
    have hid1 : (r * ell : ℤ) * ((i * s + ((primorialBlock ell s r i).take j).sum : ℕ) : ℤ) -
        ((i * ell + j : ℕ) : ℤ) * (r * s : ℤ) =
        (r : ℤ) * ((ell : ℤ) * (((primorialBlock ell s r i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ)) := by
      push_cast; ring
    have hid2 : (r * ell : ℤ) * 4 - 2 * (r * s : ℤ) = (r : ℤ) * ((ell : ℤ) * 4 - 2 * (s : ℤ)) := by ring
    rw [hid1, hid2]
    exact mul_lt_mul_of_pos_left hblock (by exact_mod_cast (by omega : 0 < r))
  set a := w.rotate 2 with ha_def
  have ha_len : a.length = r * ell := by rw [ha_def, List.length_rotate, hw_len]
  have ha_sum : a.sum = r * s := by rw [ha_def, (List.rotate_perm w 2).sum_eq, hw_sum]
  have ha_pos : ∀ v ∈ a, 1 ≤ v := fun v hv => hw_pos v (List.mem_rotate.mp hv)
  have ha_strict : IsStrictRaney a := by
    intro t ht0 htK
    rw [ha_len] at htK ⊢
    rw [ha_sum]
    have hK_ge2 : 2 ≤ r * ell := by nlinarith
    have hrot : a = w.drop 2 ++ w.take 2 := by
      rw [ha_def]; exact List.rotate_eq_drop_append_take (by rw [hw_len]; omega)
    have htake_a : ∀ u, u ≤ r * ell → (a.take u).sum =
        if u ≤ r * ell - 2 then (w.take (2 + u)).sum - 4
        else r * s - 4 + (w.take (u - (r * ell - 2))).sum := by
      intro u hu
      rw [hrot]
      have hdrop_len : (w.drop 2).length = r * ell - 2 := by rw [List.length_drop, hw_len]
      have hdrop_sum : (w.drop 2).sum = r * s - 4 := by
        have := List.sum_take_add_sum_drop w 2
        rw [hw2, hw_sum] at this; omega
      split_ifs with hle
      · rw [List.take_append_of_le_length (by rw [hdrop_len]; exact hle)]
        have hcat : w.take (2 + u) = w.take 2 ++ (w.drop 2).take u := List.take_add
        have hs := congrArg List.sum hcat
        rw [List.sum_append, hw2] at hs
        omega
      · rw [List.take_append, List.take_of_length_le (by rw [hdrop_len]; omega), hdrop_len,
          List.take_take, Nat.min_eq_left (by omega), List.sum_append, hdrop_sum]
    rw [htake_a t htK.le]
    have h4le : 4 ≤ r * s := by nlinarith
    split_ifs with hle
    · have hw2_le : 4 ≤ (w.take (2 + t)).sum := by
        rw [List.take_add, List.sum_append, hw2]; omega
      by_cases h2t : 2 + t = r * ell
      · have hwt : (w.take (2 + t)).sum = r * s := by
          rw [h2t, ← hw_len, List.take_length, hw_sum]
        rw [hwt]
        have h0 := hdisc 0 (by nlinarith) (by decide)
        simp only [List.take_zero, List.sum_nil, Nat.cast_zero, mul_zero] at h0
        have hz : ((r * ell * (r * s - 4) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub h4le]
          push_cast
          have h2tZ : (2 : ℤ) + (t : ℤ) = (r : ℤ) * (ell : ℤ) := by exact_mod_cast h2t
          nlinarith
        exact_mod_cast hz
      · have hd := hdisc (2 + t) (by omega) (by omega)
        have hz : ((r * ell * ((w.take (2 + t)).sum - 4) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hw2_le]
          push_cast at hd ⊢; linarith
        exact_mod_cast hz
    · set u := t - (r * ell - 2) with hu_def
      have hu_lt : u < 2 := by omega
      have hu_pos : 0 < u := by omega
      have hd := hdisc u (by omega) (by omega)
      have hz : ((r * ell * (r * s - 4 + (w.take u).sum) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h4le]
        have htZ : (t : ℤ) = (r : ℤ) * (ell : ℤ) - 2 + (u : ℤ) := by
          have : t + 2 = r * ell + u := by omega
          exact_mod_cast (by omega : (t : ℤ) = (r * ell : ℕ) - 2 + u)
        push_cast at hd ⊢
        rw [htZ]; linarith
      exact_mod_cast hz
  have ha_prim : IsPrimitiveWord a := by
    intro i hi0 hiK hrot
    rw [ha_len] at hiK
    have h1 := ha_strict i hi0 (by rw [ha_len]; exact hiK)
    have h2 := ha_strict (r * ell - i) (by omega) (by rw [ha_len]; omega)
    rw [ha_len, ha_sum] at h1 h2
    have h3 : (a.take (r * ell - i)).sum + (a.take i).sum = r * s := by
      have e1 : a.rotate i = a.drop i ++ a.take i :=
        List.rotate_eq_drop_append_take (by rw [ha_len]; omega)
      have e2 : (a.rotate i).take (r * ell - i) = a.drop i := by
        rw [e1, List.take_left' (by rw [List.length_drop, ha_len])]
      rw [hrot] at e2; rw [e2]
      have := List.sum_take_add_sum_drop a i
      rw [ha_sum] at this; omega
    have hmul : (r * ell) * ((a.take (r * ell - i)).sum + (a.take i).sum) <
        ((r * ell - i) + i) * (r * s) := by rw [mul_add, add_mul]; omega
    rw [h3, Nat.sub_add_cancel hiK.le] at hmul
    omega
  have hceilS : ceilS (r * ell) = r * s := by
    refine ceilS_unique (by nlinarith) ?_ hcorr
    rw [mul_comm r ell, mul_comm r s, pow_mul 3 ell r, pow_mul 2 s r]
    exact Nat.pow_lt_pow_left hVU (by omega)
  have ha_corr : IsCorridorWord (r * ell) a := ⟨ha_len, ha_pos, by rw [ha_sum, hceilS]⟩
  exact ⟨ha_len, ha_sum, ha_pos, ha_strict, ha_corr, ha_prim⟩

private lemma cyclotomic_dvd_comp_pow {r t : ℕ} (ht : 1 < t) (htr : t ∣ r) (hr0 : r ≠ 0) :
    Polynomial.cyclotomic r ℤ ∣ (Polynomial.cyclotomic t ℤ).comp (Polynomial.X ^ (r / t)) := by
  set m := r / t with hm_def
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) htr) (by omega)
  have hmt : m * t = r := Nat.div_mul_cancel htr
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / r)) r :=
    Complex.isPrimitiveRoot_exp r hr0
  have hζm : IsPrimitiveRoot ((Complex.exp (2 * Real.pi * Complex.I / r)) ^ m) t := by
    have h1 := hζ.pow_of_dvd hm_pos.ne' (by rw [← hmt]; exact dvd_mul_right m t)
    rwa [show r / m = t by rw [← hmt, Nat.mul_div_cancel_left t hm_pos]] at h1
  set P : ℤ[X] := (Polynomial.cyclotomic t ℤ).comp (Polynomial.X ^ m) with hP_def
  have heval : Polynomial.eval (Complex.exp (2 * Real.pi * Complex.I / r))
      (P.map (Int.castRingHom ℂ)) = 0 := by
    rw [hP_def, Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    exact ((Polynomial.isRoot_cyclotomic_iff_charZero (by omega)).mpr hζm).eq_zero
  exact (cyclotomic_dvd_int_iff_eval_zero (Nat.pos_of_ne_zero hr0) P hζ).mpr heval

/-- **Pillar 2.6 — Exact Coprimality `gcd(Q(a), Φ_r(U, V)) = 1` & Exact Reduced Denominator Formula:**
For every `IsAdmissiblePrimorial r`, `8 ≤ ell`, `3^ell < 2^s`:
1. Every prime `q ∣ Φ_r(U, V)` has exact multiplicative order `r` for `U / V` in `(ZMod q)ˣ` (hence `q ≡ 1 (mod r)` and `q > 5`),
2. `Nat.Coprime (cycQ 3 a).natAbs (homogCyclo r (2^s) (3^ell)).natAbs`,
3. Exact reduced denominator **`redDenom 3 a = (homogCyclo r (2^s) (3^ell)).natAbs * ((2^s - 3^ell) / Nat.gcd (cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s)).natAbs (2^s - 3^ell))`**! -/
theorem strictRaneyPrimorial_coprime_cyclotomic_and_exact_denom {ell s r : ℕ}
    (hr : IsAdmissiblePrimorial r) (hell : 8 ≤ ell) (hVU : 3 ^ ell < 2 ^ s) :
    let a := strictRaneyPrimorial ell s r
    let U : ℕ := 2 ^ s
    let V : ℕ := 3 ^ ell
    let Δ : ℕ := U - V
    let q0 : ℤ := cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s)
    Nat.Coprime (cycQ 3 a).natAbs (homogCyclo r (U : ℤ) (V : ℤ)).natAbs ∧
    redDenom 3 a = (homogCyclo r (U : ℤ) (V : ℤ)).natAbs * (Δ / Nat.gcd q0.natAbs Δ) := by
  dsimp only
  set U : ℕ := 2 ^ s with hU_def
  set V : ℕ := 3 ^ ell with hV_def
  set Δ : ℕ := U - V with hΔ_def
  set q0 : ℤ := cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s) with hq0_def
  set w := primorialWord ell s r with hw_def
  set a := strictRaneyPrimorial ell s r with ha_def
  have hr1 : 1 < r := hr.1
  have hodd : Odd r := hr.2.1
  have hsq : Squarefree r := hr.2.2.1
  have hcard3 : 3 ≤ r.primeFactors.card := hr.2.2.2.1
  have hr_bound : ∀ p ∈ r.primeFactors, p - 1 < r / p := hr.2.2.2.2
  -- Deduce ell + 4 ≤ s from 3^ell < 2^s and 8 ≤ ell
  have h11_7 : 11 * ell < 7 * s := by
    have h1 : (2 ^ 11) ^ ell < (3 ^ 7) ^ ell := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : (3 ^ ell) ^ 7 < (2 ^ s) ^ 7 := Nat.pow_lt_pow_left hVU (by decide)
    rw [← pow_mul, ← pow_mul] at h1 h2
    rw [mul_comm 7 ell] at h1
    have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans h1 h2)
    omega
  have hs_ge : ell + 4 ≤ s := by omega
  obtain ⟨hfl, hfs, hfp⟩ := floorSuffix7_specs hell hs_ge
  have hpref_spec := primorialPrefix_exact_values.2.2.2.2.1
  have hB : ∀ i, (primorialBlock ell s r i).length = ell ∧ (primorialBlock ell s r i).sum = s ∧
      ∀ v ∈ primorialBlock ell s r i, 1 ≤ v := by
    intro i
    obtain ⟨hpl, hps, hpp⟩ := hpref_spec (primorialCoeff r i)
    unfold primorialBlock
    refine ⟨by rw [List.length_append, hpl, hfl]; omega,
      by rw [List.sum_append, hps, hfs]; omega, fun v hv => ?_⟩
    rcases List.mem_append.mp hv with h1 | h2
    · exact hpp v h1
    · exact hfp v h2
  have hw_len : w.length = r * ell := flatten_range_length_41b _ ell (fun i => (hB i).1) r
  have hw_sum : w.sum = r * s := flatten_range_sum_41b _ s (fun i => (hB i).2.1) r
  have hw_pos : ∀ v ∈ w, 1 ≤ v := by
    intro v hv
    simp only [w, primorialWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (hB i).2.2 v hvl
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by rw [hw_len]; nlinarith)
  -- Block numerator formula: cycQ 3 (primorialBlock i) = q0 + (540 * 3^(ell - 7)) * c i
  set T : ℤ := 540 * (3 : ℤ) ^ (ell - 7) with hT_def
  have hq_block : ∀ i < r, cycQ 3 (primorialBlock ell s r i) = q0 + T * primorialCoeff r i := by
    intro i hi
    unfold primorialBlock
    rw [cycQ_append_41b, hq0_def, cycQ_append_41b, hfl,
      (hpref_spec (primorialCoeff r i)).2.1, (hpref_spec 0).2.1]
    have hci := (primorialCoeff_values_and_unique_two hr).2.2 i hi
    have hQp := primorialPrefix_exact_values.2.2.2.2.2 (primorialCoeff r i) hci
    have hQ0 := primorialPrefix_exact_values.2.1.2
    rw [hQp, hQ0, hT_def]; ring
  have hQw_rec := ordered_block_recursion_exact (by omega : 1 ≤ r) (primorialBlock ell s r)
    (fun i => ⟨(hB i).1, (hB i).2.1⟩) q0 T (primorialCoeff r) hq_block
  obtain ⟨hact_eq, hmode_eq, hdvd_X1S⟩ := primorial_activeDivisors_eq_singleton hr
  have hRh_eq : activeHomog r (primorialCoeff r) (U : ℤ) (V : ℤ) = homogCyclo r (U : ℤ) (V : ℤ) := by
    rw [activeHomog_eq_prod, hact_eq, Finset.prod_singleton]
  have hΦ_pos : 0 < homogCyclo r (U : ℤ) (V : ℤ) :=
    homogCyclo_pos hr1 (by positivity) (by exact_mod_cast hVU)
  have hSh_pos : 0 < inactiveHomog r (primorialCoeff r) (U : ℤ) (V : ℤ) := by
    have h1 := activeHomog_mul_inactiveHomog (by omega : 1 ≤ r) (primorialCoeff r) U V
    rw [hRh_eq] at h1
    have hFr_pos : (0 : ℤ) < (lucasQuot U V r : ℤ) := by
      have : 0 < U ^ r - V ^ r := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by omega))
      rw [← lucasQuot_mul_sub_41b hVU.le r] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    nlinarith
  -- Step 1: Prove every prime q ∣ Φ_r(U, V) has orderOf(U/V) = r in (ZMod q)ˣ
  have hprime_order : ∀ (q : ℕ) [Fact q.Prime], q ∣ (homogCyclo r (U : ℤ) (V : ℤ)).natAbs →
      ∃ hV0 : (V : ZMod q) ≠ 0,
        IsPrimitiveRoot ((U : ZMod q) / (V : ZMod q)) r ∧ r ∣ (q - 1) := by
    intro q hqFact hqΦ
    have hq : q.Prime := hqFact.out
    have hΦ_dvd_D : (homogCyclo r (U : ℤ) (V : ℤ)).natAbs ∣ (U ^ r - V ^ r) := by
      rw [← lucasQuot_mul_sub_41b hVU.le r]
      have h1 := activeHomog_mul_inactiveHomog (by omega : 1 ≤ r) (primorialCoeff r) U V
      rw [hRh_eq] at h1
      exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr ⟨_, h1.symm⟩) Δ
    have hqD : q ∣ U ^ r - V ^ r := dvd_trans hqΦ hΦ_dvd_D
    have hUV_cop : Nat.Coprime U V := (by decide : Nat.Coprime 2 3).pow s ell
    have hqV : ¬ q ∣ V := by
      intro hdV
      have h1 : q ∣ U ^ r := by
        have hle := Nat.pow_le_pow_left hVU.le r
        have := Nat.dvd_add hqD (dvd_pow hdV (by omega : r ≠ 0))
        rwa [Nat.sub_add_cancel hle] at this
      have := Nat.dvd_gcd (hq.dvd_of_dvd_pow h1) hdV
      rw [hUV_cop.gcd_eq_one] at this
      exact hq.not_dvd_one this
    have hqU : ¬ q ∣ U := by
      intro hdU
      have h1 : q ∣ V ^ r := by
        have hle := Nat.pow_le_pow_left hVU.le r
        have := Nat.dvd_sub (dvd_pow hdU (by omega : r ≠ 0)) hqD
        rwa [Nat.sub_sub_self hle] at this
      exact hqV (hq.dvd_of_dvd_pow h1)
    have hV0 : (V : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hU0 : (U : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    set ζ : ZMod q := (U : ZMod q) / (V : ZMod q) with hζ_def
    have hζ0 : ζ ≠ 0 := div_ne_zero hU0 hV0
    have hΦζ0 : Polynomial.eval ζ (Polynomial.cyclotomic r (ZMod q)) = 0 := by
      have h0 : ((homogCyclo r (U : ℤ) (V : ℤ) : ℤ) : ZMod q) = 0 := by
        rw [← Int.natAbs_of_nonneg hΦ_pos.le, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
        exact hqΦ
      unfold homogCyclo at h0
      rw [homogEval_eq_pow_mul_eval_div _ _ (Polynomial.natDegree_cyclotomic r ℤ).le (U : ℤ) (V : ℤ)
        (by simpa using hV0), Polynomial.map_cyclotomic] at h0
      have hVpow : ((V : ℤ) : ZMod q) ^ Nat.totient r ≠ 0 := pow_ne_zero _ (by simpa using hV0)
      have hres := (mul_eq_zero.mp h0).resolve_left hVpow
      simpa [hζ_def] using hres
    -- Rule out q ∣ r using r / q > q - 1!
    have hq_not_dvd_r : ¬ q ∣ r := by
      intro hqr
      have hq_mem : q ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqr, by omega⟩
      set m := r / q with hm_def
      have hm_gt1 : 1 < m := by
        have hgt := hr_bound q hq_mem
        have hq3 := prime_ge_three_of_mem_odd hodd hq_mem
        omega
      have hm_dvd_r : m ∣ r := Nat.div_dvd_of_dvd hqr
      have hq_not_dvd_m : ¬ q ∣ m := by
        intro hqm
        have hqq : q * q ∣ r := by
          obtain ⟨k, hk⟩ := hqm
          exact ⟨k, by rw [← Nat.mul_div_cancel' hqr, ← hm_def, hk]; ring⟩
        exact hq.not_isUnit (hsq q hqq)
      have hrm_eq : r / m = q := by
        have h1 : m * q = r := Nat.div_mul_cancel hqr
        have hm_pos : 0 < m := by omega
        rw [← h1, Nat.mul_div_cancel_left q hm_pos]
      have hdvd_comp := cyclotomic_dvd_comp_pow hm_gt1 hm_dvd_r (by omega)
      rw [hrm_eq] at hdvd_comp
      obtain ⟨H, hH⟩ := hdvd_comp
      have hmap := congrArg (fun P => Polynomial.eval ζ (P.map (Int.castRingHom (ZMod q)))) hH
      rw [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_cyclotomic, Polynomial.eval_comp, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_mul, hΦζ0, zero_mul, ZMod.pow_card] at hmap
      have : NeZero (m : ZMod q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
      have hprim_m : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff (n := m)).mp hmap
      let u : (ZMod q)ˣ := Units.mk0 ζ hζ0
      have hu_ord : orderOf u = m := by
        have h1 : orderOf (u : ZMod q) = m := hprim_m.eq_orderOf.symm
        rwa [orderOf_units] at h1
      have hdvd_card : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
      rw [hu_ord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
      have hm_le : m ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd_card
      have hm_gt := hr_bound q hq_mem
      omega
    have : NeZero (r : ZMod q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    have hprim_r : IsPrimitiveRoot ζ r := (Polynomial.isRoot_cyclotomic_iff (n := r)).mp hΦζ0
    let u : (ZMod q)ˣ := Units.mk0 ζ hζ0
    have hu_ord : orderOf u = r := by
      have h1 : orderOf (u : ZMod q) = r := hprim_r.eq_orderOf.symm
      rwa [orderOf_units] at h1
    have hdvd_card : r ∣ q - 1 := by
      have := orderOf_dvd_card (x := u)
      rwa [hu_ord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at this
    exact ⟨hV0, hprim_r, hdvd_card⟩
  -- Step 2: Deduce Nat.Coprime (cycQ 3 w).natAbs (homogCyclo r U V).natAbs
  have hcop_w : Nat.Coprime (cycQ 3 w).natAbs (homogCyclo r (U : ℤ) (V : ℤ)).natAbs := by
    refine Nat.coprime_of_dvd fun q hq hqQ hqΦ => ?_
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨hV0, hprim_r, hr_dvd_q1⟩ := hprime_order q hqΦ
    have hq_ge : r + 1 ≤ q := by
      have : r ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hr_dvd_q1
      omega
    -- r is product of ≥ 3 odd primes, so r ≥ 3^3 = 27 > 5
    have hr_gt5 : 5 < r := by
      have h1 : ∏ _p ∈ r.primeFactors, (3 : ℕ) ≤ ∏ p ∈ r.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => prime_ge_three_of_mem_odd hodd hp)
      rw [Finset.prod_const, prod_primeFactors_eq_of_squarefree (by omega) hsq] at h1
      have h2 : 3 ^ 3 ≤ 3 ^ r.primeFactors.card := Nat.pow_le_pow_right (by decide) hcard3
      omega
    have hq_gt5 : 5 < q := by omega
    have h540_nz : (540 : ZMod q) ≠ 0 := by
      intro h0
      have h540 : q ∣ 540 := (ZMod.natCast_eq_zero_iff 540 q).mp (by simpa using h0)
      have h540_fac : 540 = 2 * (2 * (3 * (3 * (3 * 5)))) := by decide
      rw [h540_fac] at h540
      have : q ∣ 2 ∨ q ∣ 3 ∨ q ∣ 5 := by
        rcases hq.dvd_mul.mp h540 with h | h
        · exact Or.inl h
        · rcases hq.dvd_mul.mp h with h | h
          · exact Or.inl h
          · rcases hq.dvd_mul.mp h with h | h
            · exact Or.inr (Or.inl h)
            · rcases hq.dvd_mul.mp h with h | h
              · exact Or.inr (Or.inl h)
              · rcases hq.dvd_mul.mp h with h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
      rcases this with h2 | h3 | h5
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    have h3_nz : (3 : ZMod q) ≠ 0 := by
      intro h0
      have h3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) h3; omega
    have hT_nz : (T : ZMod q) ≠ 0 := by
      rw [hT_def]; push_cast; exact mul_ne_zero h540_nz (pow_ne_zero _ h3_nz)
    -- Reduce Q(w) = q0 * F_r + T * C_h(U, V) mod q
    have hFr_0 : ((lucasQuot U V r : ℕ) : ZMod q) = 0 := by
      have h1 := activeHomog_mul_inactiveHomog (by omega : 1 ≤ r) (primorialCoeff r) U V
      rw [hRh_eq] at h1
      have hΦ0 : (homogCyclo r (U : ℤ) (V : ℤ) : ZMod q) = 0 := by
        rw [← Int.natAbs_of_nonneg hΦ_pos.le, Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hqΦ
      have h2 := congrArg (Int.cast (R := ZMod q)) h1
      push_cast at h2; rw [hΦ0, zero_mul] at h2; exact h2.symm
    have hQw_0 : (cycQ 3 w : ZMod q) = 0 := by
      have hposQ : 0 ≤ cycQ 3 w := cycQ_nonneg (by decide) w
      rw [← Int.natAbs_of_nonneg hposQ, Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hqQ
    have hCh_0 : (homogEval (coeffPoly r (primorialCoeff r)) (r - 1) (U : ℤ) (V : ℤ) : ZMod q) = 0 := by
      have h1 := congrArg (Int.cast (R := ZMod q)) hQw_rec
      change (cycQ 3 w : ZMod q) = _ at h1
      push_cast at h1
      rw [hU_def, hV_def] at hFr_0
      rw [hQw_0, hFr_0, mul_zero, zero_add] at h1
      have h2 : (T : ZMod q) * (homogEval (coeffPoly r (primorialCoeff r)) (r - 1) (U : ℤ) (V : ℤ) : ZMod q) = 0 := by
        simpa [hU_def, hV_def] using h1.symm
      exact (mul_eq_zero.mp h2).resolve_left hT_nz
    set ζ : ZMod q := (U : ZMod q) / (V : ZMod q) with hζ_def
    have hev_0 : Polynomial.eval ζ ((coeffPoly r (primorialCoeff r)).map (Int.castRingHom (ZMod q))) = 0 := by
      rw [homogEval_eq_pow_mul_eval_div _ _ (coeffPoly_natDegree_le (by omega) _) (U : ℤ) (V : ℤ)
        (by simpa using hV0)] at hCh_0
      have hVpow : ((V : ℤ) : ZMod q) ^ (r - 1) ≠ 0 := pow_ne_zero _ (by simpa using hV0)
      have hres := (mul_eq_zero.mp hCh_0).resolve_left hVpow
      simpa [hζ_def] using hres
    -- Contradict via universal CRT factorization in ZMod q!
    obtain ⟨m, hm_spec, hcrt⟩ := primorial_poly_eval_root_of_unity hr
    have h0 := hcrt ζ hprim_r.pow_eq_one
    rw [hev_0, mul_zero] at h0
    rcases mul_eq_zero.mp h0.symm with hsign | hprod0
    · have hζ_sq : ζ ^ 2 = 1 := by
        have h1 : ζ = -((-1 : ZMod q) ^ r.primeFactors.card) := eq_neg_of_add_eq_zero_left hsign
        rw [h1, neg_sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hr2 : r ∣ 2 := hprim_r.dvd_of_pow_eq_one 2 hζ_sq
      have hle2 : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
      omega
    · rw [Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨p, hp, hp0⟩ := hprod0
      have hζm1 : ζ ^ m p = 1 := (sub_eq_zero.mp hp0).symm
      have hrm : r ∣ m p := hprim_r.dvd_of_pow_eq_one (m p) hζm1
      have hpm : p ∣ m p := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hrm
      have hmod0 : m p % p = 0 := Nat.mod_eq_zero_of_dvd hpm
      have hmod1 := (hm_spec p hp).1
      omega
  -- Step 3: Transfer coprimality to rotated word `a = w.rotate 2`
  have hD_nat : (cycD 3 w).natAbs = Δ * (homogCyclo r (U : ℤ) (V : ℤ)).natAbs *
      (inactiveHomog r (primorialCoeff r) (U : ℤ) (V : ℤ)).natAbs := by
    have hD_eq : cycD 3 w = ((U ^ r - V ^ r : ℕ) : ℤ) := by
      unfold cycD
      rw [hw_sum, hw_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r), hU_def, hV_def]
      push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
    have h1 := activeHomog_mul_inactiveHomog (by omega : 1 ≤ r) (primorialCoeff r) U V
    rw [hRh_eq] at h1
    have hFr_nat : lucasQuot U V r = (homogCyclo r (U : ℤ) (V : ℤ)).natAbs *
        (inactiveHomog r (primorialCoeff r) (U : ℤ) (V : ℤ)).natAbs := by
      have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h2; exact h2.symm
    rw [hD_eq, Int.natAbs_natCast, ← lucasQuot_mul_sub_41b hVU.le r, hFr_nat]; ring
  have hgcd_rot_eq : Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs =
      Nat.gcd (cycD 3 w).natAbs (cycQ 3 w).natAbs := by
    have hred_eq : redDenom 3 a = redDenom 3 w := redDenom_rotate w hw_ne hw_pos 2
    have hDa_eq : cycD 3 a = cycD 3 w := cycD_rotate 3 w 2
    have hD_pos : 0 < (cycD 3 w).natAbs := by
      rw [hD_nat]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hΦ_pos.ne'))
        (Int.natAbs_pos.mpr hSh_pos.ne')
    have hred_pos : 0 < redDenom 3 w := by
      unfold redDenom
      exact Nat.div_pos (Nat.le_of_dvd hD_pos (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ hD_pos)
    apply Nat.eq_of_mul_eq_mul_left hred_pos
    calc redDenom 3 w * Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs
        = redDenom 3 a * Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs := by rw [hred_eq]
      _ = (cycD 3 a).natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      _ = (cycD 3 w).natAbs := by rw [hDa_eq]
      _ = redDenom 3 w * Nat.gcd (cycD 3 w).natAbs (cycQ 3 w).natAbs :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hcop_a : Nat.Coprime (cycQ 3 a).natAbs (homogCyclo r (U : ℤ) (V : ℤ)).natAbs := by
    refine Nat.coprime_of_dvd fun q hq hqQa hqΦ => ?_
    have hqD : q ∣ (cycD 3 a).natAbs := by
      rw [ha_def, strictRaneyPrimorial, cycD_rotate 3 w 2, hD_nat]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqΦ Δ) _
    have hqg : q ∣ Nat.gcd (cycD 3 w).natAbs (cycQ 3 w).natAbs := by
      rw [← hgcd_rot_eq]; exact Nat.dvd_gcd hqD hqQa
    have hqQw : q ∣ (cycQ 3 w).natAbs := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have := Nat.dvd_gcd hqQw hqΦ
    rw [hcop_w.gcd_eq_one] at this
    exact hq.not_dvd_one this
  -- Step 4: Exact reduced denominator formula redDenom 3 a = Φ_r(U, V) * (Δ / gcd(q0, Δ))!
  -- First show Nat.Coprime Δ Φ_r(U, V)
  have hcop_ΔΦ : Nat.Coprime Δ (homogCyclo r (U : ℤ) (V : ℤ)).natAbs := by
    refine Nat.coprime_of_dvd fun q hq hqΔ hqΦ => ?_
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨hV0, hprim_r, _⟩ := hprime_order q hqΦ
    have hUVq : (U : ZMod q) = (V : ZMod q) := by
      have hz : ((U - V : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Δ q).mpr hqΔ
      rw [Nat.cast_sub hVU.le] at hz
      exact sub_eq_zero.mp hz
    have hζ1 : (U : ZMod q) / (V : ZMod q) = 1 := by rw [hUVq, div_self hV0]
    rw [hζ1] at hprim_r
    have hr_eq1 : r = 1 := hprim_r.unique IsPrimitiveRoot.one
    omega
  -- Next show (Δ * Sh) ∣ C_h(U, V) from ((X - 1) * inactivePoly) ∣ coeffPoly!
  set Sh := inactiveHomog r (primorialCoeff r) (U : ℤ) (V : ℤ) with hSh_def
  obtain ⟨H_c, hHc⟩ := hdvd_X1S
  have hdeg_inact : ∑ d ∈ inactiveDivisors r (primorialCoeff r), Nat.totient d = r - 1 - Nat.totient r := by
    have htot := Nat.sum_totient r
    have h1mem : 1 ∈ Nat.divisors r := Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩
    have hsum_all : ∑ d ∈ (Nat.divisors r).erase 1, Nat.totient d = r - 1 := by
      have hadd := Finset.add_sum_erase (Nat.divisors r) Nat.totient h1mem
      rw [Nat.totient_one, htot] at hadd; omega
    have hdisj : Disjoint (activeDivisors r (primorialCoeff r)) (inactiveDivisors r (primorialCoeff r)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      exact (mem_activeDivisors.mp h1).2 (mem_inactiveDivisors.mp h2).2
    have hunion : activeDivisors r (primorialCoeff r) ∪ inactiveDivisors r (primorialCoeff r) =
        (Nat.divisors r).erase 1 := by
      ext d; simp only [Finset.mem_union, mem_activeDivisors, mem_inactiveDivisors]; tauto
    have hadd := Finset.sum_union hdisj (f := Nat.totient)
    rw [hunion, hsum_all, hact_eq, Finset.sum_singleton] at hadd
    omega
  have hφr_pos : 1 ≤ Nat.totient r := Nat.totient_pos.mpr (by omega)
  have hφr_lt : Nat.totient r < r := Nat.totient_lt r hr1
  have hHc_deg : H_c.natDegree ≤ Nat.totient r - 1 := by
    by_cases hH0 : H_c = 0
    · simp [hH0]
    · have hmon1 : ((Polynomial.X - 1 : ℤ[X]) * inactivePoly r (primorialCoeff r)).Monic :=
        (Polynomial.monic_X_sub_C 1).mul (inactivePoly_monic r _)
      have hdeg1 : ((Polynomial.X - 1 : ℤ[X]) * inactivePoly r (primorialCoeff r)).natDegree =
          1 + (r - 1 - Nat.totient r) := by
        rw [← Polynomial.C_1,
          (Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul' (inactivePoly_monic r _).ne_zero,
          Polynomial.natDegree_X_sub_C, inactivePoly_natDegree, hdeg_inact]
      have h1 := congrArg Polynomial.natDegree hHc
      rw [hmon1.natDegree_mul' hH0, hdeg1] at h1
      have hle := coeffPoly_natDegree_le (by omega : 1 ≤ r) (primorialCoeff r)
      omega
  have hCh_fact : homogEval (coeffPoly r (primorialCoeff r)) (r - 1) (U : ℤ) (V : ℤ) =
      (Δ : ℤ) * Sh * homogEval H_c (Nat.totient r - 1) (U : ℤ) (V : ℤ) := by
    have hdeg_sum : (1 + (r - 1 - Nat.totient r)) + (Nat.totient r - 1) = r - 1 := by omega
    have h1 := congrArg (fun P => homogEval P (r - 1) (U : ℤ) (V : ℤ)) hHc
    rw [← hdeg_sum] at h1
    have hdeg_left : ((Polynomial.X - 1 : ℤ[X]) * inactivePoly r (primorialCoeff r)).natDegree ≤
        1 + (r - 1 - Nat.totient r) := by
      rw [← Polynomial.C_1,
        (Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul' (inactivePoly_monic r _).ne_zero,
        Polynomial.natDegree_X_sub_C, inactivePoly_natDegree, hdeg_inact]
    rw [homogEval_mul _ _ _ _ hdeg_left hHc_deg (U : ℤ) (V : ℤ),
      homogEval_mul (Polynomial.X - 1) (inactivePoly r (primorialCoeff r)) 1 (r - 1 - Nat.totient r)
        (by rw [← Polynomial.C_1]; exact (Polynomial.natDegree_X_sub_C (1 : ℤ)).le)
        (by rw [inactivePoly_natDegree, hdeg_inact]) (U : ℤ) (V : ℤ)] at h1
    have hX1 : homogEval (Polynomial.X - 1) 1 (U : ℤ) (V : ℤ) = (Δ : ℤ) := by
      have h := homogEval_X_pow_sub_one (r := 1) le_rfl (U : ℤ) (V : ℤ)
      simp only [pow_one] at h
      rw [h, hΔ_def, Nat.cast_sub hVU.le]
    have hSh_eq' : homogEval (inactivePoly r (primorialCoeff r)) (r - 1 - Nat.totient r) (U : ℤ) (V : ℤ) = Sh := by
      unfold Sh inactiveHomog; rw [hdeg_inact]
    rw [hX1, hSh_eq', hdeg_sum] at h1
    exact h1
  -- Therefore cycQ 3 w = Sh * (q0 * Φ_r(U, V) + T * Δ * H_h)!
  set Hh := homogEval H_c (Nat.totient r - 1) (U : ℤ) (V : ℤ) with hHh_def
  set M_rem : ℤ := q0 * homogCyclo r (U : ℤ) (V : ℤ) + T * (Δ : ℤ) * Hh with hMrem_def
  have hQw_fact : cycQ 3 w = Sh * M_rem := by
    have hFr_eq : (lucasQuot U V r : ℤ) = homogCyclo r (U : ℤ) (V : ℤ) * Sh := by
      rw [← hRh_eq]; exact (activeHomog_mul_inactiveHomog (by omega : 1 ≤ r) (primorialCoeff r) U V).symm
    change cycQ 3 w = q0 * (lucasQuot U V r : ℤ) + T * homogEval (coeffPoly r (primorialCoeff r)) (r - 1) (U : ℤ) (V : ℤ) at hQw_rec
    rw [hQw_rec, hFr_eq, hCh_fact, hMrem_def]; ring
  have hgcd_w : Nat.gcd (cycD 3 w).natAbs (cycQ 3 w).natAbs =
      Sh.natAbs * Nat.gcd q0.natAbs Δ := by
    rw [hD_nat, hQw_fact, Int.natAbs_mul]
    rw [show Δ * (homogCyclo r (U : ℤ) (V : ℤ)).natAbs * Sh.natAbs =
        Sh.natAbs * (Δ * (homogCyclo r (U : ℤ) (V : ℤ)).natAbs) by ring,
      Nat.gcd_mul_left]
    congr 1
    have hcop_ΦM : Nat.Coprime (homogCyclo r (U : ℤ) (V : ℤ)).natAbs M_rem.natAbs := by
      refine hcop_w.symm.coprime_dvd_right ?_
      rw [hQw_fact, Int.natAbs_mul]; exact dvd_mul_left _ _
    have hcancel_Φ : Nat.gcd (Δ * (homogCyclo r (U : ℤ) (V : ℤ)).natAbs) M_rem.natAbs =
        Nat.gcd Δ M_rem.natAbs :=
      hcop_ΦM.gcd_mul_right_cancel Δ
    rw [hcancel_Φ]
    -- Show Nat.gcd Δ M_rem.natAbs = Nat.gcd q0.natAbs Δ
    have hgcd_ΔM : Nat.gcd Δ M_rem.natAbs = Nat.gcd Δ (q0 * homogCyclo r (U : ℤ) (V : ℤ)).natAbs := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
        have hd1 : ((Nat.gcd Δ M_rem.natAbs : ℕ) : ℤ) ∣ (Δ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have hd2 : ((Nat.gcd Δ M_rem.natAbs : ℕ) : ℤ) ∣ M_rem := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hd3 : ((Nat.gcd Δ M_rem.natAbs : ℕ) : ℤ) ∣ q0 * homogCyclo r (U : ℤ) (V : ℤ) := by
          have heq : q0 * homogCyclo r (U : ℤ) (V : ℤ) = M_rem - T * (Δ : ℤ) * Hh := by rw [hMrem_def]; ring
          rw [heq]; exact dvd_sub hd2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 T) Hh)
        exact Int.natCast_dvd.mp hd3
      · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
        have hd1 : ((Nat.gcd Δ (q0 * homogCyclo r (U : ℤ) (V : ℤ)).natAbs : ℕ) : ℤ) ∣ (Δ : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have hd2 : ((Nat.gcd Δ (q0 * homogCyclo r (U : ℤ) (V : ℤ)).natAbs : ℕ) : ℤ) ∣
            q0 * homogCyclo r (U : ℤ) (V : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hd3 : ((Nat.gcd Δ (q0 * homogCyclo r (U : ℤ) (V : ℤ)).natAbs : ℕ) : ℤ) ∣ M_rem := by
          rw [hMrem_def]; exact dvd_add hd2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 T) Hh)
        exact Int.natCast_dvd.mp hd3
    rw [hgcd_ΔM, Int.natAbs_mul, Nat.gcd_comm, hcop_ΔΦ.symm.gcd_mul_right_cancel]
  have hred_eq : redDenom 3 a = (homogCyclo r (U : ℤ) (V : ℤ)).natAbs * (Δ / Nat.gcd q0.natAbs Δ) := by
    rw [ha_def, strictRaneyPrimorial, redDenom_rotate w hw_ne hw_pos 2]
    unfold redDenom
    rw [hgcd_w, hD_nat]
    have hSh_nat_pos : 0 < Sh.natAbs := Int.natAbs_pos.mpr hSh_pos.ne'
    have hg_pos : 0 < Nat.gcd q0.natAbs Δ := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg_dvd : Nat.gcd q0.natAbs Δ ∣ Δ := Nat.gcd_dvd_right _ _
    rw [show Δ * (homogCyclo r (U : ℤ) (V : ℤ)).natAbs * Sh.natAbs =
        Sh.natAbs * ((homogCyclo r (U : ℤ) (V : ℤ)).natAbs * Δ) by ring,
      Nat.mul_div_mul_left _ _ hSh_nat_pos, Nat.mul_div_assoc _ hg_dvd]
  exact ⟨hcop_a, hred_eq⟩

/-- **Pillar 2.7 — Defeat of EVERY Proper-Period Additive Decomposition at EVERY Homogeneous Reblocking & Rotation:**
If `Nat.Coprime ell s` (reduced convergent), then for EVERY rotation `k : ℕ`, EVERY homogeneous
reblocking of `(strictRaneyPrimorial ell s r).rotate k` into `t > 1` equal-signature blocks
`B'_0, ..., B'_{t-1}` (length `ell'`, sum `s'`):
1. `t ∣ r`, AND
2. `i ↦ cycQ 3 (B' i)` CANNOT be written as any sum `∑ d ∈ (Nat.divisors t).erase t, f d (i % d)`
   of proper-period functions `f : ℕ → ℕ → ℤ`! -/
theorem strictRaneyPrimorial_defeats_all_proper_period_decompositions {ell s r : ℕ}
    (hr : IsAdmissiblePrimorial r) (hell : 8 ≤ ell) (hVU : 3 ^ ell < 2 ^ s)
    (hcop_ls : Nat.Coprime ell s)
    (k t ell' s' : ℕ) (ht : 1 < t)
    (B' : ℕ → List ℕ) (hB' : ∀ i, (B' i).length = ell' ∧ (B' i).sum = s')
    (hreblock : (strictRaneyPrimorial ell s r).rotate k = ((List.range t).map B').flatten) :
    t ∣ r ∧
    ¬ ∃ f : ℕ → ℕ → ℤ, ∀ i < t, cycQ 3 (B' i) = ∑ d ∈ (Nat.divisors t).erase t, f d (i % d) := by
  have hr1 : 1 < r := hr.1
  have h11_7 : 11 * ell < 7 * s := by
    have h1 : (2 ^ 11) ^ ell < (3 ^ 7) ^ ell := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : (3 ^ ell) ^ 7 < (2 ^ s) ^ 7 := Nat.pow_lt_pow_left hVU (by decide)
    rw [← pow_mul, ← pow_mul] at h1 h2
    rw [mul_comm 7 ell] at h1
    have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans h1 h2)
    omega
  have hs_ge : ell + 4 ≤ s := by omega
  obtain ⟨hfl, hfs, hfp⟩ := floorSuffix7_specs hell hs_ge
  have hpref_spec := primorialPrefix_exact_values.2.2.2.2.1
  have hB : ∀ i, (primorialBlock ell s r i).length = ell ∧ (primorialBlock ell s r i).sum = s ∧
      ∀ v ∈ primorialBlock ell s r i, 1 ≤ v := by
    intro i
    obtain ⟨hpl, hps, hpp⟩ := hpref_spec (primorialCoeff r i)
    unfold primorialBlock
    refine ⟨by rw [List.length_append, hpl, hfl]; omega,
      by rw [List.sum_append, hps, hfs]; omega, fun v hv => ?_⟩
    rcases List.mem_append.mp hv with h1 | h2
    · exact hpp v h1
    · exact hfp v h2
  set a := strictRaneyPrimorial ell s r with ha_def
  have ha_len : a.length = r * ell := by
    rw [ha_def, strictRaneyPrimorial, List.length_rotate]
    exact flatten_range_length_41b _ ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := by
    rw [ha_def, strictRaneyPrimorial, (List.rotate_perm _ 2).sum_eq]
    exact flatten_range_sum_41b _ s (fun i => (hB i).2.1) r
  have ha_pos : ∀ v ∈ a, 1 ≤ v := by
    intro v hv
    rw [ha_def, strictRaneyPrimorial, List.mem_rotate] at hv
    simp only [primorialWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (hB i).2.2 v hvl
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (by rw [ha_len]; nlinarith)
  -- Part 1: t ∣ r since t * ell' = r * ell, t * s' = r * s, and Coprime ell s
  have ht_ell : t * ell' = r * ell := by
    have h1 := congrArg List.length hreblock
    rw [List.length_rotate, ha_len, flatten_range_length_41b B' ell' (fun i => (hB' i).1) t] at h1
    exact h1.symm
  have ht_s : t * s' = r * s := by
    have h1 := congrArg List.sum hreblock
    rw [(List.rotate_perm a k).sum_eq, ha_sum, flatten_range_sum_41b B' s' (fun i => (hB' i).2) t] at h1
    exact h1.symm
  have ht_dvd_r : t ∣ r := by
    have h1 : t ∣ Nat.gcd (r * ell) (r * s) := Nat.dvd_gcd ⟨ell', ht_ell.symm⟩ ⟨s', ht_s.symm⟩
    rwa [Nat.gcd_mul_left, hcop_ls.gcd_eq_one, mul_one] at h1
  refine ⟨ht_dvd_r, ?_⟩
  -- Part 2: Refute any proper-period additive decomposition
  rintro ⟨f, hf⟩
  set m := r / t with hm_def
  have hmt : m * t = r := Nat.div_mul_cancel ht_dvd_r
  have hell'_eq : ell' = m * ell := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < t by omega)
    rw [ht_ell, ← hmt]; ring
  have hs'_eq : s' = m * s := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < t by omega)
    rw [ht_s, ← hmt]; ring
  set U : ℤ := (2 : ℤ) ^ s with hU_def
  set V : ℤ := (3 : ℤ) ^ ell with hV_def
  set U' : ℤ := (2 : ℤ) ^ s' with hU'_def
  set V' : ℤ := (3 : ℤ) ^ ell' with hV'_def
  have hU'_pow : U' = U ^ m := by rw [hU'_def, hU_def, hs'_eq, mul_comm m s, pow_mul]
  have hV'_pow : V' = V ^ m := by rw [hV'_def, hV_def, hell'_eq, mul_comm m ell, pow_mul]
  -- Show homogCyclo t U' V' ∣ cycQ 3 (a.rotate k)
  have hΦt_dvd_Q : homogCyclo t U' V' ∣ cycQ 3 (a.rotate k) := by
    rw [hreblock, cycQ_flatten_uniform_41b B' ell' s' hB' t]
    have hrew : ∀ i ∈ Finset.range t,
        V' ^ (t - 1 - i) * U' ^ i * cycQ 3 (B' i) =
          ∑ d ∈ (Nat.divisors t).erase t, V' ^ (t - 1 - i) * U' ^ i * f d (i % d) := by
      intro i hi
      rw [hf i (Finset.mem_range.mp hi), Finset.mul_sum]
    change homogCyclo t U' V' ∣ ∑ i ∈ Finset.range t, V' ^ (t - 1 - i) * U' ^ i * cycQ 3 (B' i)
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.dvd_sum fun d hd => ?_
    have hd_ne : d ≠ t := (Finset.mem_erase.mp hd).1
    have hd_dvd : d ∣ t := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    set qd := t / d with hqd_def
    have hdqd : d * qd = t := Nat.mul_div_cancel' hd_dvd
    have hqd_ge2 : 2 ≤ qd := by
      have : d < t := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hd_ne
      by_contra hlt; have : qd ≤ 1 := by omega
      have : t ≤ d := by nlinarith
      omega
    -- Factor ∑_{i < t} V'^{t-1-i} U'^i f d (i % d) = (∑_{j < d} ...) * lucasQuot (2^s'^d) (3^ell'^d) qd
    have hsum_fac : ∑ i ∈ Finset.range t, V' ^ (t - 1 - i) * U' ^ i * f d (i % d) =
        (∑ j ∈ Finset.range d, f d j * V' ^ (d - 1 - j) * U' ^ j) *
        (lucasQuot ((2 ^ s') ^ d) ((3 ^ ell') ^ d) qd : ℤ) := by
      -- Bijection (q, j) ∈ range qd ×ˢ range d ↦ q * d + j ∈ range t
      have hbij : ∑ i ∈ Finset.range t, V' ^ (t - 1 - i) * U' ^ i * f d (i % d) =
          ∑ p ∈ Finset.range qd ×ˢ Finset.range d,
            V' ^ (t - 1 - (p.1 * d + p.2)) * U' ^ (p.1 * d + p.2) * f d ((p.1 * d + p.2) % d) := by
        refine (Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * d + p.2) ?_ ?_ ?_ ?_).symm
        · intro ⟨q, j⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hq, hj⟩
          have hq' := Finset.mem_range.mp hq; have hj' := Finset.mem_range.mp hj
          exact Finset.mem_range.mpr (by nlinarith)
        · intro ⟨q₁, j₁⟩ hp₁ ⟨q₂, j₂⟩ hp₂ heq
          rcases Finset.mem_product.mp hp₁ with ⟨hq₁, hj₁⟩
          rcases Finset.mem_product.mp hp₂ with ⟨hq₂, hj₂⟩
          have hj₁' := Finset.mem_range.mp hj₁; have hj₂' := Finset.mem_range.mp hj₂
          dsimp at heq
          have hj_eq : j₁ = j₂ := by
            have := congrArg (· % d) heq
            rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt hj₁', Nat.mod_eq_of_lt hj₂'] at this
          subst hj_eq
          have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
          exact Prod.ext hq_eq rfl
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          refine ⟨(i / d, i % d), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt i hd_pos)⟩), ?_⟩
          · exact Nat.div_lt_of_lt_mul (by rwa [hdqd])
          · dsimp; rw [mul_comm]; exact Nat.div_add_mod i d
        · intro _ _; rfl
      rw [hbij, Finset.sum_product, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      unfold lucasQuot; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := Finset.mem_range.mp hq
      have hmod : (q * d + j) % d = j := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj']
      have hexp : t - 1 - (q * d + j) = (d - 1 - j) + d * (qd - 1 - q) := by
        have h1 : d * (qd - 1 - q) + q * d + d = t := by
          rw [← hdqd, mul_comm q d]
          have h2 : (qd - 1 - q) + q + 1 = qd := by omega
          calc d * (qd - 1 - q) + d * q + d = d * ((qd - 1 - q) + q + 1) := by ring
            _ = d * qd := by rw [h2]
        omega
      rw [hmod, hexp, pow_add, pow_add, pow_mul, mul_comm q d, pow_mul, hU'_def, hV'_def]
      ring
    rw [hsum_fac]
    refine dvd_mul_of_dvd_right ?_ _
    -- Show homogCyclo t U' V' ∣ lucasQuot (U'^d) (V'^d) qd
    have hpoly_dvd : Polynomial.cyclotomic t ℤ ∣ ∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k := by
      have hX : Polynomial.X ^ t - 1 =
          (Polynomial.X ^ d - 1) * ∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k := by
        have h := geom_sum_mul (Polynomial.X ^ d : ℤ[X]) qd
        rw [← pow_mul, hdqd] at h
        rw [mul_comm]; exact h.symm
      have hprod_t : ∏ u ∈ Nat.divisors t, Polynomial.cyclotomic u ℤ = Polynomial.X ^ t - 1 :=
        Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
      have hprod_d : ∏ u ∈ Nat.divisors d, Polynomial.cyclotomic u ℤ = Polynomial.X ^ d - 1 :=
        Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ
      have hsub : Nat.divisors d ⊆ Nat.divisors t := Nat.divisors_subset_of_dvd (by omega) hd_dvd
      have hsplit := Finset.prod_sdiff hsub (f := fun u => Polynomial.cyclotomic u ℤ)
      rw [hprod_d, hprod_t, hX] at hsplit
      have hne : (Polynomial.X ^ d - 1 : ℤ[X]) ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 hd_pos.ne').ne_zero
      have heq : ∏ u ∈ Nat.divisors t \ Nat.divisors d, Polynomial.cyclotomic u ℤ =
          ∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k :=
        mul_left_cancel₀ hne (by rw [mul_comm, hsplit])
      rw [← heq]
      refine Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl t, by omega⟩, ?_⟩)
      intro ht_mem
      exact hd_ne (Nat.dvd_antisymm hd_dvd (Nat.mem_divisors.mp ht_mem).1)
    obtain ⟨H_q, hHq⟩ := hpoly_dvd
    have hsum_deg : (∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k).natDegree = d * (qd - 1) := by
      have hmon : (Polynomial.X ^ d - 1 : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hd_pos.ne'
      have hX : Polynomial.X ^ t - 1 =
          (Polynomial.X ^ d - 1) * ∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k := by
        have h := geom_sum_mul (Polynomial.X ^ d : ℤ[X]) qd
        rw [← pow_mul, hdqd] at h
        rw [mul_comm]; exact h.symm
      have hne_s : (∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hX
        exact (Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega : t ≠ 0)).ne_zero hX
      have h1 := congrArg Polynomial.natDegree hX
      rw [hmon.natDegree_mul' hne_s, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_X_pow_sub_C] at h1
      have : d + d * (qd - 1) = t := by rw [← hdqd, ← mul_one_add, Nat.add_sub_cancel' (by omega)]
      omega
    have hHq_ne : H_q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hHq
      have h1 := congrArg (Polynomial.eval 1) hHq
      have h2 : Polynomial.eval (1 : ℤ) (∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k) = (qd : ℤ) := by
        rw [show Polynomial.eval (1 : ℤ) _ = ∑ k ∈ Finset.range qd, Polynomial.eval (1 : ℤ) ((Polynomial.X ^ d : ℤ[X]) ^ k) from
          map_sum (Polynomial.evalRingHom 1) _ _]
        simp
      rw [h2] at h1
      simp at h1; omega
    have hdeg_add : Nat.totient t + H_q.natDegree = d * (qd - 1) := by
      have h1 := congrArg Polynomial.natDegree hHq
      rw [hsum_deg, (Polynomial.cyclotomic.monic t ℤ).natDegree_mul' hHq_ne,
        Polynomial.natDegree_cyclotomic] at h1
      exact h1.symm
    have hhom_sum : homogEval (∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k) (d * (qd - 1)) U' V' =
        (lucasQuot ((2 ^ s') ^ d) ((3 ^ ell') ^ d) qd : ℤ) := by
      have hVQ : (V' : ℚ) ≠ 0 := by rw [hV'_def]; positivity
      have hVdQ : (((3 ^ ell') ^ d : ℕ) : ℚ) ≠ 0 := by positivity
      have hQ : ((homogEval (∑ k ∈ Finset.range qd, (Polynomial.X ^ d : ℤ[X]) ^ k) (d * (qd - 1)) U' V' : ℤ) : ℚ) =
          (((lucasQuot ((2 ^ s') ^ d) ((3 ^ ell') ^ d) qd : ℤ) : ℚ)) := by
        rw [homogEval_eq_pow_mul_eval_div _ _ hsum_deg.le U' V' hVQ,
          ← homogEval_geom_sum (by omega : 1 ≤ qd) ((2 ^ s') ^ d) ((3 ^ ell') ^ d)]
        have hdeg_g : (∑ k ∈ Finset.range qd, (Polynomial.X : ℤ[X]) ^ k).natDegree ≤ qd - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [coeff_finset_sum_41b]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [Polynomial.coeff_X_pow]; simp [show k ≠ j by omega]
        rw [homogEval_eq_pow_mul_eval_div _ _ hdeg_g _ _ (by exact_mod_cast hVdQ),
          Polynomial.map_sum, Polynomial.map_sum]
        have hev1 : Polynomial.eval ((U' : ℚ) / (V' : ℚ))
            (∑ k ∈ Finset.range qd, Polynomial.map (Int.castRingHom ℚ) ((Polynomial.X ^ d : ℤ[X]) ^ k)) =
            ∑ k ∈ Finset.range qd, (((U' : ℚ) / (V' : ℚ)) ^ d) ^ k := by
          rw [show Polynomial.eval ((U' : ℚ) / (V' : ℚ)) _ = ∑ k ∈ Finset.range qd,
            Polynomial.eval ((U' : ℚ) / (V' : ℚ)) (Polynomial.map (Int.castRingHom ℚ) ((Polynomial.X ^ d : ℤ[X]) ^ k)) from
            map_sum (Polynomial.evalRingHom _) _ _]
          refine Finset.sum_congr rfl fun k _ => by simp
        have hev2 : Polynomial.eval (((((2 ^ s') ^ d : ℕ) : ℤ) : ℚ) / ((((3 ^ ell') ^ d : ℕ) : ℤ) : ℚ))
            (∑ k ∈ Finset.range qd, Polynomial.map (Int.castRingHom ℚ) ((Polynomial.X : ℤ[X]) ^ k)) =
            ∑ k ∈ Finset.range qd, (((U' : ℚ) / (V' : ℚ)) ^ d) ^ k := by
          rw [show Polynomial.eval _ _ = ∑ k ∈ Finset.range qd,
            Polynomial.eval _ (Polynomial.map (Int.castRingHom ℚ) ((Polynomial.X : ℤ[X]) ^ k)) from
            map_sum (Polynomial.evalRingHom _) _ _]
          refine Finset.sum_congr rfl fun k _ => by
            simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X,
              hU'_def, hV'_def]
            push_cast; simp only [div_pow]
        rw [hev1, hev2, hV'_def]; push_cast; rw [pow_mul]
      exact_mod_cast hQ
    refine ⟨homogEval H_q H_q.natDegree U' V', ?_⟩
    rw [← hhom_sum, ← hdeg_add, hHq,
      homogEval_mul (Polynomial.cyclotomic t ℤ) H_q (Nat.totient t) H_q.natDegree
        (Polynomial.natDegree_cyclotomic t ℤ).le le_rfl U' V']
    rfl
  -- Combine Φ_r(U, V) ∣ Φ_t(U', V') ∣ Q(a.rotate k) with gcd(Q(a), Φ_r(U, V)) = 1: contradiction!
  have hΦr_dvd_Φt : homogCyclo r U V ∣ homogCyclo t U' V' := by
    rw [hU'_pow, hV'_pow]
    exact homogCyclo_dvd_homogCyclo_pow ht ht_dvd_r U V
  have hΦr_dvd_Qrot : (homogCyclo r U V).natAbs ∣ (cycQ 3 (a.rotate k)).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (dvd_trans hΦr_dvd_Φt hΦt_dvd_Q)
  have hΦr_dvd_D : (homogCyclo r U V).natAbs ∣ (cycD 3 a).natAbs := by
    have hD_eq : (cycD 3 a).natAbs = (2 ^ s - 3 ^ ell) * lucasQuot (2 ^ s) (3 ^ ell) r := by
      have h1 : cycD 3 a = (((2 ^ s) ^ r - (3 ^ ell) ^ r : ℕ) : ℤ) := by
        unfold cycD
        rw [ha_sum, ha_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r)]
        push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
      rw [h1, Int.natAbs_natCast, lucasQuot_mul_sub_41b hVU.le r]
    rw [hD_eq]
    have h1 := prod_homogCyclo_eq_lucasQuot (by omega : 1 ≤ r) (2 ^ s) (3 ^ ell)
    have hrmem : r ∈ (Nat.divisors r).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl r, by omega⟩⟩
    have hdvd : homogCyclo r ((2 ^ s : ℕ) : ℤ) ((3 ^ ell : ℕ) : ℤ) ∣ (lucasQuot (2 ^ s) (3 ^ ell) r : ℤ) := by
      rw [← h1]; exact Finset.dvd_prod_of_mem _ hrmem
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr (by simpa [hU_def, hV_def] using hdvd)) _
  -- Since redDenom 3 (a.rotate k) = redDenom 3 a, gcd(D, Q(a.rotate k)) = gcd(D, Q(a))
  have hgcd_rot : Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate k)).natAbs =
      Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs := by
    have hred_eq := redDenom_rotate a ha_ne ha_pos k
    have hDa_eq := cycD_rotate 3 a k
    have hD_pos : 0 < (cycD 3 a).natAbs := by
      have h1 : cycD 3 a = (((2 ^ s) ^ r - (3 ^ ell) ^ r : ℕ) : ℤ) := by
        unfold cycD; rw [ha_sum, ha_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r)]
        push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
      rw [h1, Int.natAbs_natCast]
      exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by omega))
    have hred_pos : 0 < redDenom 3 a := by
      unfold redDenom
      exact Nat.div_pos (Nat.le_of_dvd hD_pos (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ hD_pos)
    apply Nat.eq_of_mul_eq_mul_left hred_pos
    calc redDenom 3 a * Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate k)).natAbs
        = redDenom 3 (a.rotate k) * Nat.gcd (cycD 3 (a.rotate k)).natAbs (cycQ 3 (a.rotate k)).natAbs := by
          rw [hred_eq, hDa_eq]
      _ = (cycD 3 (a.rotate k)).natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      _ = (cycD 3 a).natAbs := by rw [hDa_eq]
      _ = redDenom 3 a * Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hΦr_dvd_Qa : (homogCyclo r U V).natAbs ∣ (cycQ 3 a).natAbs := by
    have h1 : (homogCyclo r U V).natAbs ∣ Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate k)).natAbs :=
      Nat.dvd_gcd hΦr_dvd_D hΦr_dvd_Qrot
    rw [hgcd_rot] at h1
    exact dvd_trans h1 (Nat.gcd_dvd_right _ _)
  have hcop := (strictRaneyPrimorial_coprime_cyclotomic_and_exact_denom hr hell hVU).1
  have hcop' : Nat.Coprime (cycQ 3 a).natAbs (homogCyclo r U V).natAbs := by
    simpa [hU_def, hV_def] using hcop
  have hle1 : (homogCyclo r U V).natAbs ∣ 1 := by
    rw [← hcop'.gcd_eq_one]; exact Nat.dvd_gcd hΦr_dvd_Qa (dvd_refl _)
  have hge3 : (3 : ℤ) ≤ homogCyclo r U V := by
    have h1 := homogCyclo_ge_pow hr1 (U := U) (V := V) (by rw [hV_def]; positivity)
      (by rw [hU_def, hV_def]; exact_mod_cast hVU)
    have hφ1 : 1 ≤ Nat.totient r := Nat.totient_pos.mpr (by omega)
    have hV3 : (3 : ℤ) ≤ V := by
      rw [hV_def]; exact_mod_cast le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow : (3 : ℤ) ≤ V ^ Nat.totient r :=
      le_trans hV3 (le_self_pow₀ (by linarith) (by omega))
    linarith
  have hnat_ge3 : 3 ≤ (homogCyclo r U V).natAbs := by omega
  have hnat_le1 : (homogCyclo r U V).natAbs ≤ 1 := Nat.le_of_dvd one_pos hle1
  omega

/-! ### 2.8 Admissible Odd Primorials, Euler Product `φ(r)/r → 0`, & Reduced Upper Convergents -/

private lemma oddPrimorial_admissible {N : ℕ} (hN : 7 ≤ N) :
    IsAdmissiblePrimorial (oddPrimorial N) := by
  set S := (Finset.Icc 3 N).filter Nat.Prime with hS_def
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hS_ge3 : ∀ p ∈ S, 3 ≤ p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have h3mem : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩
  have h5mem : 5 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  have h7mem : 7 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  have hcard3 : 3 ≤ S.card := by
    have hsub : ({3, 5, 7} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact le_trans (by decide : 3 ≤ ({3, 5, 7} : Finset ℕ).card) (Finset.card_le_card hsub)
  have h105_dvd : 105 ∣ oddPrimorial N := by
    have hsub : ({3, 5, 7} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h1 := Finset.prod_dvd_prod_of_subset ({3, 5, 7} : Finset ℕ) S id hsub
    simpa [oddPrimorial, hS_def] using h1
  have hr_pos : 0 < oddPrimorial N := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  have hr1 : 1 < oddPrimorial N := by
    have hle := Nat.le_of_dvd hr_pos h105_dvd; omega
  have hodd : Odd (oddPrimorial N) := by
    unfold oddPrimorial
    have : ∀ T : Finset ℕ, (∀ p ∈ T, Odd p) → Odd (∏ p ∈ T, p) := by
      intro T hT
      classical
      induction T using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        exact (hT a (Finset.mem_insert_self a T)).mul (ih fun p hp => hT p (Finset.mem_insert_of_mem hp))
    refine this S fun p hp => ?_
    have hpr := hS_prime p hp
    have hge3 := hS_ge3 p hp
    exact hpr.odd_of_ne_two (by omega)
  have hsq : Squarefree (oddPrimorial N) := by
    unfold oddPrimorial
    have : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
      intro T hT
      classical
      induction T using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have ha_p := hT a (Finset.mem_insert_self a T)
        have hT_p : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ T, p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          exact (Nat.coprime_primes ha_p (hT_p p hp)).mpr (fun heq => ha (heq ▸ hp))
        exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hT_p⟩
    exact this S hS_prime
  have hpf_eq : (oddPrimorial N).primeFactors = S := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      unfold oddPrimorial at hdvd
      obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have heq : p = q := ((hS_prime q hqS).dvd_iff_eq hp.ne_one).mp hpq |>.symm
      rwa [heq]
    · intro hpS
      exact ⟨hS_prime p hpS, Finset.dvd_prod_of_mem id hpS, hr_pos.ne'⟩
  -- Prove p - 1 < oddPrimorial N / p for every p ∈ S by induction on N ≥ 7
  have hge_N1 : ∀ M : ℕ, 7 ≤ M → M + 1 ≤ oddPrimorial M := by
    intro M hM
    by_cases hM14 : M < 14
    · have h105 : 105 ∣ oddPrimorial M := by
        set SM := (Finset.Icc 3 M).filter Nat.Prime
        have hsub : ({3, 5, 7} : Finset ℕ) ⊆ SM := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
        simpa [oddPrimorial, SM] using Finset.prod_dvd_prod_of_subset ({3, 5, 7} : Finset ℕ) SM id hsub
      have hpos : 0 < oddPrimorial M := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      have := Nat.le_of_dvd hpos h105
      omega
    · -- M ≥ 14: Bertrand gives a prime p0 ∈ (M/2, M] with p0 > 7, so 3 * p0 ∣ oddPrimorial M
      obtain ⟨p0, hp0_prime, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega)
      have hp0_mem : p0 ∈ (Finset.Icc 3 M).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp0_prime⟩
      have h3_mem : 3 ∈ (Finset.Icc 3 M).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩
      have hne3 : (3 : ℕ) ≠ p0 := by omega
      have hsub : ({3, p0} : Finset ℕ) ⊆ (Finset.Icc 3 M).filter Nat.Prime := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd : 3 * p0 ∣ oddPrimorial M := by
        have h1 := Finset.prod_dvd_prod_of_subset ({3, p0} : Finset ℕ) _ id hsub
        rwa [Finset.prod_pair hne3] at h1
      have hpos : 0 < oddPrimorial M := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      have hle := Nat.le_of_dvd hpos hdvd
      omega
  have hbound : ∀ p ∈ (oddPrimorial N).primeFactors, p - 1 < oddPrimorial N / p := by
    intro p hp
    rw [hpf_eq] at hp
    have hp_leN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_ge3 := hS_ge3 p hp
    -- Case 1: p ≤ 7: oddPrimorial N / p ≥ 105 / 7 = 15 > 6 ≥ p - 1
    by_cases hp7 : p ≤ 7
    · have h105_le : 105 ≤ oddPrimorial N := Nat.le_of_dvd hr_pos h105_dvd
      have hdiv : 15 ≤ oddPrimorial N / p := by
        have : 15 * p ≤ oddPrimorial N := by nlinarith
        exact (Nat.le_div_iff_mul_le (by omega)).mpr this
      omega
    · -- Case 2: p ≥ 11: oddPrimorial (p - 1) ∣ oddPrimorial N / p, and oddPrimorial (p - 1) ≥ p > p - 1!
      have hsub : (Finset.Icc 3 (p - 1)).filter Nat.Prime ⊆ S.erase p := by
        intro q hq
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hqP := (Finset.mem_filter.mp hq).2
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqI.1, by omega⟩, hqP⟩⟩
      have hdvd : oddPrimorial (p - 1) ∣ oddPrimorial N / p := by
        have h1 := Finset.prod_dvd_prod_of_subset _ (S.erase p) id hsub
        have h2 : oddPrimorial N / p = ∏ q ∈ S.erase p, q := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
          have hpd : p ∣ oddPrimorial N := by
            unfold oddPrimorial; rw [← hS_def]; exact Finset.dvd_prod_of_mem id hp
          rw [Nat.mul_div_cancel' hpd]
          unfold oddPrimorial; rw [← hS_def]
          exact (Finset.mul_prod_erase S id hp).symm
        rw [h2]; exact h1
      have hdiv_pos : 0 < oddPrimorial N / p :=
        Nat.div_pos (Nat.le_of_dvd hr_pos (Finset.dvd_prod_of_mem id hp)) (by omega)
      have hle := Nat.le_of_dvd hdiv_pos hdvd
      have hge := hge_N1 (p - 1) (by omega)
      omega
  exact ⟨hr1, hodd, hsq, by rwa [hpf_eq], hbound⟩

private lemma exists_oddPrimorial_totient_ratio_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 7 ≤ N ∧ (Nat.totient (oddPrimorial N) : ℝ) / (oddPrimorial N : ℝ) < δ := by
  -- Show partial sums ∑_{3 ≤ p ≤ N, prime} 1/p are unbounded via not_summable_one_div_on_primes
  have hunbdd : ∀ B : ℝ, ∃ N : ℕ, 7 ≤ N ∧ B < ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    intro B
    by_contra hall
    push Not at hall
    have hsum_le : ∀ s : Finset ℕ,
        ∑ n ∈ s, Set.indicator {p | Nat.Prime p} (fun k : ℕ => (1 : ℝ) / (k : ℝ)) n ≤
          max B 0 + 1 := by
      intro s
      set M := max 7 (s.sup id)
      have hsub : s.filter Nat.Prime ⊆ {2} ∪ (Finset.Icc 3 M).filter Nat.Prime := by
        intro p hp
        have hp_s := (Finset.mem_filter.mp hp).1
        have hp_p := (Finset.mem_filter.mp hp).2
        have hp_le : p ≤ M := le_trans (Finset.le_sup (f := id) hp_s) (le_max_right _ _)
        by_cases hp2 : p = 2
        · subst hp2; simp
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hp_le⟩, hp_p⟩)
          have := hp_p.two_le; omega
      have hrew : ∑ n ∈ s, Set.indicator {p | Nat.Prime p} (fun k : ℕ => (1 : ℝ) / (k : ℝ)) n =
          ∑ p ∈ s.filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : Nat.Prime n <;> simp [Set.indicator, hn]
      rw [hrew]
      have hle1 : ∑ p ∈ s.filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ ({2} ∪ (Finset.Icc 3 M).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hdisj : (2 : ℕ) ∉ (Finset.Icc 3 M).filter Nat.Prime := by
        simp [Finset.mem_filter, Finset.mem_Icc]
      have hle2 : ∑ p ∈ ({2} ∪ (Finset.Icc 3 M).filter Nat.Prime), (1 : ℝ) / (p : ℝ) =
          (1 : ℝ) / 2 + ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.singleton_union, Finset.sum_insert hdisj]; norm_num
      have hM := hall M (le_max_left _ _)
      linarith [le_max_left B 0]
    exact not_summable_one_div_on_primes
      (summable_of_sum_le (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) hsum_le)
  -- Pick N ≥ 7 with ∑_{3 ≤ p ≤ N} 1/p > -log δ + 1
  obtain ⟨N, hN7, hsum_gt⟩ := hunbdd (max (-Real.log δ) 0 + 1)
  refine ⟨N, hN7, ?_⟩
  set S := (Finset.Icc 3 N).filter Nat.Prime with hS_def
  -- Compute φ(oddPrimorial N) / oddPrimorial N = ∏_{p ∈ S} (1 - 1/p)
  have hratio : (Nat.totient (oddPrimorial N) : ℝ) / (oddPrimorial N : ℝ) =
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hprod_tot : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        (Nat.totient (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) =
          ∏ p ∈ T, (1 - (1 : ℝ) / (p : ℝ)) := by
      intro T hT
      classical
      induction T using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        have ha_p := hT a (Finset.mem_insert_self a T)
        have hT_p : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
          Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes ha_p (hT_p p hp)).mpr (fun heq => ha (heq ▸ hp))
        rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_p,
          Finset.prod_insert ha, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hT_p]
        congr 1
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha_p.ne_zero
        rw [Nat.cast_sub ha_p.pos, Nat.cast_one]
        field_simp [haR]
    exact hprod_tot S fun p hp => (Finset.mem_filter.mp hp).2
  rw [hratio]
  -- Bound ∏ (1 - 1/p) ≤ ∏ exp(-1/p) = exp(-∑ 1/p) < δ
  have hprod_le : ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) ≤ ∏ p ∈ S, Real.exp (-((1 : ℝ) / (p : ℝ))) := by
    refine prod_le_prod_nonneg (fun p hp => ?_) (fun p _ => ?_)
    · have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    · have := Real.add_one_le_exp (-((1 : ℝ) / (p : ℝ)))
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod_le
  have hexp_lt : Real.exp (-(∑ p ∈ S, (1 : ℝ) / (p : ℝ))) < δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_lt_exp.mpr
    linarith [le_max_left (-Real.log δ) 0]
  exact lt_of_le_of_lt hprod_le hexp_lt

private lemma log2_three_irrational_41b (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (q : ℝ) * (Real.log 3 / Real.log 2) ≠ (p : ℝ) := by
  intro heq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : (q : ℝ) * Real.log 3 = (p : ℝ) * Real.log 2 := by
    have hmul := congrArg (· * Real.log 2) heq
    rwa [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
  have hp_pos : (0 : ℝ) < p := by
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    nlinarith [mul_pos hqR hlog3]
  have hpZ : 0 < p := by exact_mod_cast hp_pos
  set m : ℕ := p.toNat with hm_def
  have hm_eq : (m : ℤ) = p := Int.toNat_of_nonneg hpZ.le
  have hm_pos : 0 < m := by omega
  have h2 : Real.exp ((q : ℝ) * Real.log 3) = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [h1, ← hm_eq]; simp
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)] at h2
  have hnat : 3 ^ q = 2 ^ m := by exact_mod_cast h2
  have hodd : Odd (3 ^ q) := (by decide : Odd 3).pow
  have hev : Even (2 ^ m) := even_two.pow_of_ne_zero hm_pos.ne'
  rw [hnat] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Existence of a REDUCED upper convergent `(ℓ, s)` (`Nat.Coprime ℓ s`) with `L₀ ≤ ℓ`,
`3^ℓ < 2^s`, and `2^{r s} < 2 * 3^{r ℓ}`. -/
private lemma exists_reduced_upper_convergent (r : ℕ) (hr : 1 ≤ r) (L₀ : ℕ) :
    ∃ ell s : ℕ, L₀ ≤ ell ∧ Nat.Coprime ell s ∧ 3 ^ ell < 2 ^ s ∧ 2 ^ (r * s) < 2 * 3 ^ (r * ell) := by
  set R' : ℕ := max r (3 ^ L₀) with hR'_def
  have hR'_pos : 1 ≤ R' := le_trans hr (le_max_left _ _)
  -- Pigeonhole on {0, ..., M} with M = max R' 2
  set α : ℝ := Real.log 3 / Real.log 2 with hα_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := div_pos hlog3 hlog2
  set M : ℕ := max R' 2 with hM_def
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hM_ge_R : R' ≤ M := le_max_left _ _
  have hMR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let bucket : ℕ → ℕ := fun k => ⌊(M : ℝ) * Int.fract ((k : ℝ) * α)⌋.toNat
  have hmaps : ∀ k ∈ Finset.range (M + 1), bucket k ∈ Finset.range M := by
    intro k _
    rw [Finset.mem_range]
    have hf1 : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
    have hf0 : 0 ≤ Int.fract ((k : ℝ) * α) := Int.fract_nonneg _
    have hlt : (M : ℝ) * Int.fract ((k : ℝ) * α) < (M : ℝ) := by nlinarith
    have hfl : ⌊(M : ℝ) * Int.fract ((k : ℝ) * α)⌋ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
    have hnn : 0 ≤ ⌊(M : ℝ) * Int.fract ((k : ℝ) * α)⌋ := Int.floor_nonneg.mpr (mul_nonneg hMR.le hf0)
    dsimp only [bucket]; omega
  obtain ⟨a₁, ha₁, a₂, ha₂, hne, hbeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp : (Finset.range M).card < (Finset.range (M + 1)).card) hmaps
  obtain ⟨k₁, k₂, hlt_k, hb_eq⟩ : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ bucket k₁ = bucket k₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a₁, a₂, h, hbeq⟩
    · exact ⟨a₂, a₁, h, hbeq.symm⟩
  set d : ℕ := k₂ - k₁ with hd_def
  have hd_pos : 0 < d := by omega
  set δ : ℝ := Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α) with hδ_def
  have hδ_abs : |δ| < 1 / (M : ℝ) := by
    have hfl_eq : ⌊(M : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋ = ⌊(M : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋ := by
      have hnn1 : 0 ≤ ⌊(M : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hMR.le (Int.fract_nonneg _))
      have hnn2 : 0 ≤ ⌊(M : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hMR.le (Int.fract_nonneg _))
      dsimp only [bucket] at hb_eq; omega
    have h1a := Int.floor_le ((M : ℝ) * Int.fract ((k₁ : ℝ) * α))
    have h1b := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((k₁ : ℝ) * α))
    have h2a := Int.floor_le ((M : ℝ) * Int.fract ((k₂ : ℝ) * α))
    have h2b := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((k₂ : ℝ) * α))
    rw [hfl_eq] at h1a h1b
    have hMδ : |(M : ℝ) * δ| < 1 := by rw [abs_lt]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hMR] at hMδ
    rw [lt_div_iff₀ hMR]; linarith
  set n : ℤ := ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋ with hn_def
  have hdα : (d : ℝ) * α = (n : ℝ) + δ := by
    have hdR : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by exact_mod_cast Nat.cast_sub hlt_k.le
    rw [hdR, hn_def, hδ_def, Int.cast_sub]
    linarith [Int.floor_add_fract ((k₁ : ℝ) * α), Int.floor_add_fract ((k₂ : ℝ) * α)]
  have hδ_ne : δ ≠ 0 := by
    intro h0; rw [h0, add_zero] at hdα; exact log2_three_irrational_41b n d hd_pos hdα
  set L₁ : ℕ := max L₀ 1 with hL₁_def
  have hL₁_pos : 0 < L₁ := by omega
  set u₀ : ℝ := Int.fract ((L₁ : ℝ) * α) with hu₀_def
  have hu₀_pos : 0 < u₀ := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => ?_
    have hfl := Int.floor_add_fract ((L₁ : ℝ) * α)
    rw [← hu₀_def, ← h0, add_zero] at hfl
    exact log2_three_irrational_41b ⌊(L₁ : ℝ) * α⌋ L₁ hL₁_pos hfl.symm
  have hu₀_lt1 : u₀ < 1 := Int.fract_lt_one _
  obtain ⟨ell0, s0, hell0_pos, hlow, hhigh⟩ :
      ∃ ell0 s0 : ℕ, 1 ≤ ell0 ∧ 0 < (s0 : ℝ) - (ell0 : ℝ) * α ∧ (s0 : ℝ) - (ell0 : ℝ) * α < 1 / (M : ℝ) := by
    rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
    · set δ' : ℝ := -δ
      have hδ'_pos : 0 < δ' := by linarith
      have hδ'_lt : δ' < 1 / (M : ℝ) := by rw [abs_of_neg hδ_neg] at hδ_abs; linarith
      set m : ℕ := ⌊u₀ / δ'⌋.toNat + 1
      have hm_fl_nn : 0 ≤ ⌊u₀ / δ'⌋ := Int.floor_nonneg.mpr (div_nonneg hu₀_pos.le hδ'_pos.le)
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (⌊u₀ / δ'⌋ : ℝ) := by
        have : m - 1 = ⌊u₀ / δ'⌋.toNat := by omega
        rw [this, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m - 1 : ℝ) * δ' ≤ u₀ := by
        have h2 : (m - 1 : ℝ) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [h2, hm_cast]; exact (le_div_iff₀ hδ'_pos).mp (Int.floor_le _)
      have hm_gt : u₀ < (m : ℝ) * δ' := by
        have h2 : (m : ℝ) = (⌊u₀ / δ'⌋ : ℝ) + 1 := by
          have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
          rw [this, hm_cast]
        rw [h2]; exact (div_lt_iff₀ hδ'_pos).mp (Int.lt_floor_add_one _)
      set ell0 : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n
      have hdiff : (sZ : ℝ) - (ell0 : ℝ) * α = (m : ℝ) * δ' - u₀ := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ell0, sZ, δ']; push_cast; rw [add_mul, mul_assoc, hdα]; linarith
      have hsZ_nat : 0 < sZ := by
        have : (0 : ℝ) < (ell0 : ℝ) * α := mul_pos (by exact_mod_cast (by omega : 0 < ell0)) hα_pos
        exact_mod_cast (show (0 : ℝ) < (sZ : ℝ) by linarith)
      refine ⟨ell0, sZ.toNat, by omega, ?_, ?_⟩ <;>
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc, hdiff]; linarith
    · have hδ_lt : δ < 1 / (M : ℝ) := by rw [abs_of_pos hδ_pos] at hδ_abs; exact hδ_abs
      set m : ℕ := ⌊(1 - u₀) / δ⌋.toNat
      have hm_fl_nn : 0 ≤ ⌊(1 - u₀) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hδ_pos.le)
      have hm_cast : (m : ℝ) = (⌊(1 - u₀) / δ⌋ : ℝ) := by
        rw [show m = ⌊(1 - u₀) / δ⌋.toNat from rfl, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m : ℝ) * δ ≤ 1 - u₀ := by rw [hm_cast]; exact (le_div_iff₀ hδ_pos).mp (Int.floor_le _)
      have hm_gt : 1 - u₀ < ((m : ℝ) + 1) * δ := by
        rw [hm_cast]; exact (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one _)
      set ell0 : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n + 1
      have hdiff : (sZ : ℝ) - (ell0 : ℝ) * α = 1 - u₀ - (m : ℝ) * δ := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ell0, sZ]; push_cast; rw [add_mul, mul_assoc, hdα]; linarith
      have hdiff_pos : 0 < (sZ : ℝ) - (ell0 : ℝ) * α :=
        lt_of_le_of_ne (by linarith) fun h0 => log2_three_irrational_41b sZ ell0 (by omega) (by linarith)
      have hsZ_nat : 0 < sZ := by
        have : (0 : ℝ) < (ell0 : ℝ) * α := mul_pos (by exact_mod_cast (by omega : 0 < ell0)) hα_pos
        exact_mod_cast (show (0 : ℝ) < (sZ : ℝ) by linarith)
      refine ⟨ell0, sZ.toNat, by omega, ?_, ?_⟩
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc]; exact hdiff_pos
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc, hdiff]; linarith
  have h1R' : (s0 : ℝ) - (ell0 : ℝ) * α < 1 / (R' : ℝ) := by
    have hMR' : 1 / (M : ℝ) ≤ 1 / (R' : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hR'_pos) (by exact_mod_cast hM_ge_R)
    linarith
  have h3lt2_0 : 3 ^ ell0 < 2 ^ s0 := by
    have hmul : (ell0 : ℝ) * Real.log 3 < (s0 : ℝ) * Real.log 2 := by
      have := mul_lt_mul_of_pos_right hlow hlog2
      rw [zero_mul, sub_mul, hα_def, mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at this; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    exact_mod_cast hexp
  have h2lt3_0 : 2 ^ (R' * s0) < 2 * 3 ^ (R' * ell0) := by
    have hRR : (0 : ℝ) < R' := by exact_mod_cast hR'_pos
    have hr_lt : (R' : ℝ) * ((s0 : ℝ) - (ell0 : ℝ) * α) < 1 := by rwa [lt_div_iff₀ hRR, mul_comm] at h1R'
    have hmul : ((R' * s0 : ℕ) : ℝ) * Real.log 2 < Real.log 2 + ((R' * ell0 : ℕ) : ℝ) * Real.log 3 := by
      have := mul_lt_mul_of_pos_right hr_lt hlog2
      rw [one_mul, mul_sub, sub_mul, hα_def] at this
      have hrew : (R' : ℝ) * ((ell0 : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 =
          ((R' * ell0 : ℕ) : ℝ) * Real.log 3 := by push_cast; field_simp [hlog2.ne']
      rw [hrew] at this; push_cast at this ⊢; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)] at hexp
    exact_mod_cast hexp
  -- Reduce by g = gcd(ell0, s0)
  set g := Nat.gcd ell0 s0 with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s0 (by omega)
  set ell := ell0 / g with hell_def
  set s := s0 / g with hs_def
  have hcop : Nat.Coprime ell s := Nat.coprime_div_gcd_div_gcd hg_pos
  have hell_eq : ell * g = ell0 := Nat.div_mul_cancel (Nat.gcd_dvd_left ell0 s0)
  have hs_eq : s * g = s0 := Nat.div_mul_cancel (Nat.gcd_dvd_right ell0 s0)
  have h3lt2 : 3 ^ ell < 2 ^ s := by
    by_contra hge; push Not at hge
    have h1 := Nat.pow_le_pow_left hge g
    rw [← pow_mul, ← pow_mul, hell_eq, hs_eq] at h1; omega
  have h2lt3_R' : (2 ^ s) ^ R' < 2 * (3 ^ ell) ^ R' := by
    by_contra hge; push Not at hge
    have h1 := Nat.pow_le_pow_left hge g
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      show s * (R' * g) = R' * (s * g) by ring, show ell * (R' * g) = R' * (ell * g) by ring,
      hs_eq, hell_eq] at h1
    have h2g : 2 ≤ 2 ^ g := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hg_pos)
    have h2 : 2 * 3 ^ (R' * ell0) ≤ 2 ^ g * 3 ^ (R' * ell0) := Nat.mul_le_mul_right _ h2g
    omega
  -- By ceiling-corridor Bernoulli (r_lt_V_of_ceiling_corridor), R' < 3^ell, so 3^L₀ ≤ R' < 3^ell ⟹ L₀ ≤ ell!
  have hR'_lt_3ell : R' < 3 ^ ell := r_lt_V_of_ceiling_corridor hR'_pos h3lt2 h2lt3_R'
  have hL0_le : L₀ ≤ ell := by
    have h1 : 3 ^ L₀ < 3 ^ ell := lt_of_le_of_lt (le_max_right r (3 ^ L₀)) hR'_lt_3ell
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h1).le
  -- Also 2^(r * s) < 2 * 3^(r * ell) since r ≤ R'
  have h2lt3_r : 2 ^ (r * s) < 2 * 3 ^ (r * ell) := by
    have hr_le : r ≤ R' := le_max_left _ _
    have h1 : (2 ^ s) ^ r * (3 ^ ell) ^ (R' - r) ≤ (2 ^ s) ^ r * (2 ^ s) ^ (R' - r) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3lt2.le _)
    rw [← pow_add, Nat.add_sub_cancel' hr_le] at h1
    have h2 : (2 ^ s) ^ r * (3 ^ ell) ^ (R' - r) < 2 * (3 ^ ell) ^ r * (3 ^ ell) ^ (R' - r) := by
      have h3 : 2 * (3 ^ ell) ^ R' = 2 * (3 ^ ell) ^ r * (3 ^ ell) ^ (R' - r) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hr_le]
      rw [← h3]; exact lt_of_le_of_lt h1 h2lt3_R'
    have hlt := Nat.lt_of_mul_lt_mul_right h2
    rwa [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r] at hlt
  exact ⟨ell, s, hL0_le, hcop, h3lt2, h2lt3_r⟩

/-- **Pillar 2.8 — Test 26 Master Theorem (Infinite Primitive-Only Strict Raney `D^{1 - o(1)}` Cancellation Family Defeating EVERY Proper-Period Additive Decomposition):**
For EVERY `ε > 0`, EVERY `K₀ : ℕ`, and EVERY `M : ℕ`, there exist `K ≥ K₀`, an admissible odd
primorial `r`, a reduced upper convergent `(ℓ, s)` (`Nat.Coprime ℓ s`), and `a = strictRaneyPrimorial ℓ s r`
such that:
1. `IsStrictRaney a`, `IsCorridorWord K a`, `IsPrimitiveWord a`, `0 < cycD 3 a`,
2. ZERO active nonprimitive Fourier modes: `activeDivisors r (primorialCoeff r) = {r}` (`e = φ(r)`),
3. Exact coprimality `Nat.Coprime (cycQ 3 a).natAbs (homogCyclo r (2^s) (3^ℓ)).natAbs`,
4. Exact denominator formula `redDenom 3 a = Φ_r(2^s, 3^ℓ) * ((2^s - 3^ℓ) / gcd(q₀, 2^s - 3^ℓ))`,
5. Simultaneous divergence AND subexponential collapse:
   `M < redDenom 3 a ∧ (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε ∧ (cycD 3 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ)`,
6. Defeats EVERY proper-period additive decomposition at EVERY rotation `k` and EVERY homogeneous
   reblocking into `t > 1` equal-signature blocks! -/
theorem test26_infinite_primorial_strict_raney_family :
    ∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K r ell s : ℕ,
      K₀ ≤ K ∧ K = r * ell ∧ IsAdmissiblePrimorial r ∧ Nat.Coprime ell s ∧
      let a := strictRaneyPrimorial ell s r
      IsStrictRaney a ∧ IsCorridorWord K a ∧ IsPrimitiveWord a ∧ 0 < cycD 3 a ∧
      activeDivisors r (primorialCoeff r) = {r} ∧
      Nat.Coprime (cycQ 3 a).natAbs (homogCyclo r ((2 : ℤ) ^ s) ((3 : ℤ) ^ ell)).natAbs ∧
      redDenom 3 a = (homogCyclo r ((2 : ℤ) ^ s) ((3 : ℤ) ^ ell)).natAbs *
        ((2 ^ s - 3 ^ ell) / Nat.gcd (cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s)).natAbs (2 ^ s - 3 ^ ell)) ∧
      M < redDenom 3 a ∧
      (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε ∧
      (cycD 3 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) ∧
      (∀ k t ell' s' : ℕ, 1 < t → ∀ B' : ℕ → List ℕ,
        (∀ i, (B' i).length = ell' ∧ (B' i).sum = s') →
        a.rotate k = ((List.range t).map B').flatten →
        t ∣ r ∧ ¬ ∃ f : ℕ → ℕ → ℤ, ∀ i < t, cycQ 3 (B' i) = ∑ d ∈ (Nat.divisors t).erase t, f d (i % d)) := by
  intro ε hε K₀ M
  -- Choose N ≥ 7 so φ(r) / r < ε / 4 (and 1 / (r - 1) < ε / 4, wait: make N large enough so 2*φ(r) + 1 ≤ ε*(r - 1)!)
  -- Even simpler: pick δ = min (ε / 4) (1 / 10), then r ≥ 105; if 105 isn't big enough for 1/(r-1) < ε/4,
  -- pick N ≥ max 7 (Nat.ceil (4 / ε) + 7) so r ≥ N + 1 > 4 / ε + 1!
  -- Wait: φ(oddPrimorial N) / oddPrimorial N is decreasing in N! So pick N1 with ratio < ε/4 and set N = max N1 (Nat.ceil (4 / ε) + 7)!
  obtain ⟨N1, hN1_7, hrat1⟩ := exists_oddPrimorial_totient_ratio_lt (δ := ε / 8) (by linarith)
  set N := max N1 (Nat.ceil (4 / ε) + 7) with hN_def
  have hN7 : 7 ≤ N := le_trans hN1_7 (le_max_left _ _)
  set r := oddPrimorial N with hr_def
  have hr_adm : IsAdmissiblePrimorial r := oddPrimorial_admissible hN7
  have hr1 : 1 < r := hr_adm.1
  -- Show φ(r) / r ≤ φ(oddPrimorial N1) / oddPrimorial N1 < ε / 8
  have hrat : (Nat.totient r : ℝ) / (r : ℝ) < ε / 8 := by
    have hmono : (Nat.totient (oddPrimorial N) : ℝ) / (oddPrimorial N : ℝ) ≤
        (Nat.totient (oddPrimorial N1) : ℝ) / (oddPrimorial N1 : ℝ) := by
      set S1 := (Finset.Icc 3 N1).filter Nat.Prime
      set S2 := (Finset.Icc 3 N).filter Nat.Prime
      have hsub : S1 ⊆ S2 := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
          le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 (le_max_left _ _)⟩,
          (Finset.mem_filter.mp hp).2⟩
      have hprod_tot : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
          (Nat.totient (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) =
            ∏ p ∈ T, (1 - (1 : ℝ) / (p : ℝ)) := by
        intro T hT
        classical
        induction T using Finset.induction with
        | empty => simp
        | @insert a T ha ih =>
          have ha_p := hT a (Finset.mem_insert_self a T)
          have hT_p : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
            Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes ha_p (hT_p p hp)).mpr (fun heq => ha (heq ▸ hp))
          rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_p,
            Finset.prod_insert ha, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hT_p]
          congr 1
          have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha_p.ne_zero
          rw [Nat.cast_sub ha_p.pos, Nat.cast_one]; field_simp [haR]
      rw [oddPrimorial, oddPrimorial, hprod_tot S2 (fun p hp => (Finset.mem_filter.mp hp).2),
        hprod_tot S1 (fun p hp => (Finset.mem_filter.mp hp).2), ← Finset.prod_sdiff hsub]
      have hle1 : ∏ p ∈ S2 \ S1, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
        calc ∏ p ∈ S2 \ S1, (1 - (1 : ℝ) / (p : ℝ))
            ≤ ∏ _p ∈ S2 \ S1, (1 : ℝ) :=
              prod_le_prod_nonneg (fun p hp => by
                have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
                have : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
                linarith) (fun p _ => by
                have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
                linarith)
          _ = 1 := Finset.prod_const_one
      have hS1_nn : 0 ≤ ∏ p ∈ S1, (1 - (1 : ℝ) / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => by
          have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          linarith
      nlinarith
    exact lt_of_le_of_lt hmono hrat1
  -- Show 2 * φ(r) + 1 ≤ ε * (r - 1)
  have hr_ge : Nat.ceil (4 / ε) + 8 ≤ r := by
    -- oddPrimorial N ≥ N + 1 (we prove it directly or via hbound on any prime, or even simpler: N ≤ oddPrimorial N)
    have h105 : 105 ∣ r := by
      have hsub : ({3, 5, 7} : Finset ℕ) ⊆ (Finset.Icc 3 N).filter Nat.Prime := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
      simpa [r, oddPrimorial] using Finset.prod_dvd_prod_of_subset ({3, 5, 7} : Finset ℕ) _ id hsub
    have hpos : 0 < r := by omega
    by_cases hN14 : N < 14
    · have := Nat.le_of_dvd hpos h105; omega
    · obtain ⟨p0, hp0_prime, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
      have hp0_mem : p0 ∈ (Finset.Icc 3 N).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp0_prime⟩
      have h3_mem : 3 ∈ (Finset.Icc 3 N).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩
      have hsub : ({3, p0} : Finset ℕ) ⊆ (Finset.Icc 3 N).filter Nat.Prime := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd : 3 * p0 ∣ r := by
        have h1 := Finset.prod_dvd_prod_of_subset ({3, p0} : Finset ℕ) _ id hsub
        rwa [Finset.prod_pair (by omega : (3 : ℕ) ≠ p0)] at h1
      have := Nat.le_of_dvd hpos hdvd
      omega
  have hexp_ineq : ((2 * Nat.totient r + 1 : ℕ) : ℝ) ≤ ε * ((r - 1 : ℕ) : ℝ) := by
    have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hφ_lt : (Nat.totient r : ℝ) < (ε / 8) * (r : ℝ) := (div_lt_iff₀ hrR_pos).mp hrat
    have hr_gt_4e : 4 / ε < (r - 1 : ℝ) := by
      have h1 : Nat.ceil (4 / ε) < r - 1 := by omega
      have h2 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 / ε) : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h3
      linarith
    have h4_lt : (4 : ℝ) < ε * ((r : ℝ) - 1) := by
      have := (div_lt_iff₀ hε).mp hr_gt_4e; linarith
    have hr_le2 : (r : ℝ) ≤ 2 * ((r : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      linarith
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    push_cast
    nlinarith
  -- Choose reduced upper convergent (ℓ, s) with ℓ ≥ max 8 (max K₀ (M + 1))
  obtain ⟨ell, s, hell_ge, hcop_ls, hVU, hcorr⟩ :=
    exists_reduced_upper_convergent r (by omega) (max 8 (max K₀ (M + 1)))
  have hell8 : 8 ≤ ell := le_trans (le_max_left _ _) hell_ge
  have hell_K0 : K₀ ≤ ell := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hell_ge
  have hell_M : M + 1 ≤ ell := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hell_ge
  set K := r * ell with hK_def
  set a := strictRaneyPrimorial ell s r with ha_def
  obtain ⟨ha_len, ha_sum, ha_pos, ha_strict, ha_corr, ha_prim⟩ :=
    strictRaneyPrimorial_raney_and_prim hr_adm hell8 hVU hcorr
  obtain ⟨hact_eq, -, -⟩ := primorial_activeDivisors_eq_singleton hr_adm
  obtain ⟨hcop_Φ, hred_exact⟩ := strictRaneyPrimorial_coprime_cyclotomic_and_exact_denom hr_adm hell8 hVU
  set U : ℕ := 2 ^ s with hU_def
  set V : ℕ := 3 ^ ell with hV_def
  have hD_pos : 0 < cycD 3 a := by
    unfold cycD; rw [ha_sum, ha_len]
    have h1 : (3 : ℤ) ^ (r * ell) < (2 : ℤ) ^ (r * s) := by
      rw [mul_comm r ell, mul_comm r s, pow_mul (3 : ℤ), pow_mul (2 : ℤ)]
      exact_mod_cast Nat.pow_lt_pow_left hVU (by omega)
    linarith
  -- M < redDenom 3 a since redDenom 3 a ≥ Φ_r(U, V) ≥ V^{φ(r)} ≥ 3^ell > ell > M!
  have hM_lt : M < redDenom 3 a := by
    have hVU_Z : (V : ℤ) < (U : ℤ) := by rw [hU_def, hV_def]; exact_mod_cast hVU
    have hΦ_ge_V : (V : ℤ) ^ Nat.totient r ≤ homogCyclo r (U : ℤ) (V : ℤ) :=
      homogCyclo_ge_pow hr1 (by positivity) hVU_Z
    have hΔ_div_pos : 1 ≤ (U - V) / Nat.gcd (cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s)).natAbs (U - V) :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ (by omega))
    have hΦ_nat : V ^ Nat.totient r ≤ (homogCyclo r (U : ℤ) (V : ℤ)).natAbs := by
      have hpos := homogCyclo_pos hr1 (by positivity : (0 : ℤ) < (V : ℤ)) hVU_Z
      have hcast : ((V ^ Nat.totient r : ℕ) : ℤ) ≤ (((homogCyclo r (U : ℤ) (V : ℤ)).natAbs : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos.le]; exact_mod_cast hΦ_ge_V
      exact_mod_cast hcast
    have hV_le : V ≤ V ^ Nat.totient r := le_self_pow₀ (by rw [hV_def]; exact Nat.one_le_pow _ _ (by decide))
      (Nat.totient_pos.mpr (by omega)).ne'
    have hM_lt_V : M < V := by
      have h1 : M < ell := by omega
      have h2 : ell < 2 ^ ell := Nat.lt_two_pow_self
      have h3 : 2 ^ ell ≤ 3 ^ ell := Nat.pow_le_pow_left (by decide) ell
      omega
    calc M < V := hM_lt_V
      _ ≤ V ^ Nat.totient r := hV_le
      _ ≤ (homogCyclo r (U : ℤ) (V : ℤ)).natAbs := hΦ_nat
      _ = (homogCyclo r (U : ℤ) (V : ℤ)).natAbs * 1 := (mul_one _).symm
      _ ≤ (homogCyclo r (U : ℤ) (V : ℤ)).natAbs *
          ((U - V) / Nat.gcd (cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s)).natAbs (U - V)) :=
        Nat.mul_le_mul_left _ hΔ_div_pos
      _ = redDenom 3 a := hred_exact.symm
  -- redDenom 3 a ≤ (cycD 3 a)^ε
  have hred_le_Upow : redDenom 3 a ≤ U ^ (2 * Nat.totient r + 1) := by
    have hVU_Z : (V : ℤ) < (U : ℤ) := by rw [hU_def, hV_def]; exact_mod_cast hVU
    have hΦ_le : homogCyclo r (U : ℤ) (V : ℤ) ≤ ((U + V : ℕ) : ℤ) ^ Nat.totient r := by
      simpa [Nat.cast_add] using homogCyclo_le_add_pow hr1 (by positivity : (0 : ℤ) < (V : ℤ)) hVU_Z
    have hΦ_nat : (homogCyclo r (U : ℤ) (V : ℤ)).natAbs ≤ (U + V) ^ Nat.totient r := by
      have hpos := homogCyclo_pos hr1 (by positivity : (0 : ℤ) < (V : ℤ)) hVU_Z
      have hcast : (((homogCyclo r (U : ℤ) (V : ℤ)).natAbs : ℕ) : ℤ) ≤ (((U + V) ^ Nat.totient r : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos.le]; exact_mod_cast hΦ_le
      exact_mod_cast hcast
    have hUV_le_U2 : U + V ≤ U ^ 2 := by
      have hU2 : 2 ≤ U := le_trans (by decide : 2 ≤ 3 ^ 8) (le_trans (Nat.pow_le_pow_right (by decide) hell8) hVU.le)
      nlinarith
    have hΔ_le : (U - V) / Nat.gcd (cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s)).natAbs (U - V) ≤ U :=
      le_trans (Nat.div_le_self _ _) (Nat.sub_le U V)
    rw [hred_exact]
    calc (homogCyclo r (U : ℤ) (V : ℤ)).natAbs *
          ((U - V) / Nat.gcd (cycQ 3 (primorialPrefix 0 ++ floorSuffix7 ell s)).natAbs (U - V))
        ≤ (U + V) ^ Nat.totient r * U := Nat.mul_le_mul hΦ_nat hΔ_le
      _ ≤ (U ^ 2) ^ Nat.totient r * U := Nat.mul_le_mul_right U (Nat.pow_le_pow_left hUV_le_U2 _)
      _ = U ^ (2 * Nat.totient r + 1) := by rw [← pow_mul, pow_succ]
  have hD_ge_Upow : U ^ (r - 1) ≤ (cycD 3 a).natAbs := by
    have hD_nat : (cycD 3 a).natAbs = U ^ r - V ^ r := by
      have h1 : cycD 3 a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
        unfold cycD; rw [ha_sum, ha_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r), hU_def, hV_def]
        push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
      rw [h1, Int.natAbs_natCast]
    rw [hD_nat, ← lucasQuot_mul_sub_41b hVU.le r]
    have h2 : U ^ (r - 1) ≤ lucasQuot U V r := by
      unfold lucasQuot
      have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      simpa using Finset.single_le_sum (f := fun t => U ^ t * V ^ (r - 1 - t)) (fun _ _ => Nat.zero_le _) hmem
    calc U ^ (r - 1) = 1 * U ^ (r - 1) := (one_mul _).symm
      _ ≤ (U - V) * lucasQuot U V r := Nat.mul_le_mul (by omega) h2
  have hDR_eq : (cycD 3 a : ℝ) = ((cycD 3 a).natAbs : ℝ) := by
    have hZ : ((cycD 3 a).natAbs : ℤ) = cycD 3 a := Int.natAbs_of_nonneg hD_pos.le
    rw [← Int.cast_natCast, hZ]
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.one_le_pow s 2 (by decide)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hred_rpow : (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε := by
    calc (redDenom 3 a : ℝ) ≤ ((U ^ (2 * Nat.totient r + 1) : ℕ) : ℝ) := by exact_mod_cast hred_le_Upow
      _ = (U : ℝ) ^ ((2 * Nat.totient r + 1 : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (U : ℝ) ^ (ε * ((r - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hU_ge1 hexp_ineq
      _ = ((U : ℝ) ^ ((r - 1 : ℕ) : ℝ)) ^ ε := by rw [mul_comm, Real.rpow_mul hU_pos.le]
      _ = (((U ^ (r - 1) : ℕ) : ℝ)) ^ ε := by rw [Real.rpow_natCast, ← Nat.cast_pow]
      _ ≤ (cycD 3 a : ℝ) ^ ε := by
          rw [hDR_eq]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD_ge_Upow) hε.le
  have hgcd_rpow : (cycD 3 a : ℝ) ^ (1 - ε) ≤
      (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
    have hD_posR : (0 : ℝ) < (cycD 3 a : ℝ) := by exact_mod_cast hD_pos
    have hprod_eq : (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) =
        (cycD 3 a : ℝ) := by
      rw [hDR_eq]
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (cycD 3 a).natAbs (cycQ 3 a).natAbs)
    have hred_pos : (0 : ℝ) < (redDenom 3 a : ℝ) := by exact_mod_cast (by omega : 0 < redDenom 3 a)
    have hsplit : (cycD 3 a : ℝ) = (cycD 3 a : ℝ) ^ ε * (cycD 3 a : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hD_posR, add_sub_cancel, Real.rpow_one]
    have hmul : (redDenom 3 a : ℝ) * (cycD 3 a : ℝ) ^ (1 - ε) ≤
        (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
      conv_rhs => rw [hprod_eq, hsplit]
      exact mul_le_mul_of_nonneg_right hred_rpow (by positivity)
    exact le_of_mul_le_mul_left hmul hred_pos
  refine ⟨K, r, ell, s, le_trans hell_K0 (Nat.le_mul_of_pos_left ell (by omega)), rfl,
    hr_adm, hcop_ls, ha_strict, ha_corr, ha_prim, hD_pos, hact_eq, hcop_Φ, hred_exact,
    hM_lt, hred_rpow, hgcd_rpow, ?_⟩
  intro k t ell' s' ht B' hB' hreblock
  exact strictRaneyPrimorial_defeats_all_proper_period_decompositions hr_adm hell8 hVU hcop_ls
    k t ell' s' ht B' hB' hreblock

end Pillar2Test26PrimorialFamily

/-! ## Pillar 3 — Test 27: Genuine Ordered Strict Raney Reflection (`187`-Cycle Conductor `M = 71 · 14303`) & Rotation-`j = 2` Invariant Separation -/

section Pillar3Test27OrderedReflection

/-- **Pillar 3.1 — Exact Rotation-Conditioned Congruence:**
For ANY nonempty valuation word `a`, any rotation `j ≤ a.length`, and any modulus `m` dividing
`cycD 3 a`:
`((2 : ℤ) ^ (a.take j).sum * cycQ 3 (a.rotate j) : ZMod m) = ((3 : ℤ) ^ j * cycQ 3 a : ZMod m)`. -/
theorem cycQ_rotate_congruence (a : List ℕ) (ha : a ≠ []) (m : ℕ) (hm : (m : ℤ) ∣ cycD 3 a) :
    ∀ j ≤ a.length,
      (2 : ZMod m) ^ (a.take j).sum * (cycQ 3 (a.rotate j) : ZMod m) =
        (3 : ZMod m) ^ j * (cycQ 3 a : ZMod m) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < a.length := by omega
    have htake : (a.take (j + 1)).sum = (a.take j).sum + a[j] := by
      rw [List.take_succ_eq_append_getElem hj_lt, List.sum_append, List.sum_singleton]
    obtain ⟨h, -, hh_get, hstep⟩ := cycQ_rotation_step 3 a ha j
    have hh_eq : h = a[j] := hh_get hj_lt
    have hD0 : (cycD 3 a : ZMod m) = 0 := by
      obtain ⟨k, hk⟩ := hm
      rw [hk, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have hstep_mod : (2 : ZMod m) ^ a[j] * (cycQ 3 (a.rotate (j + 1)) : ZMod m) =
        (3 : ZMod m) * (cycQ 3 (a.rotate j) : ZMod m) := by
      have h1 := congrArg (Int.cast (R := ZMod m)) hstep
      push_cast at h1
      rw [hh_eq, hD0, add_zero] at h1
      exact h1
    rw [htake, pow_add, mul_assoc, hstep_mod]
    calc (2 : ZMod m) ^ (a.take j).sum * ((3 : ZMod m) * (cycQ 3 (a.rotate j) : ZMod m))
        = (3 : ZMod m) * ((2 : ZMod m) ^ (a.take j).sum * (cycQ 3 (a.rotate j) : ZMod m)) := by ring
      _ = (3 : ZMod m) * ((3 : ZMod m) ^ j * (cycQ 3 a : ZMod m)) := by rw [ih (by omega)]
      _ = (3 : ZMod m) ^ (j + 1) * (cycQ 3 a : ZMod m) := by rw [pow_succ']; ring

/-- The 8 genuine primitive strict Raney 17-letter valuation words at `(K, S, D) = (17, 27, 5077565)`,
conductor `M = D / 5 = 1,015,513 = 71 * 14303`. Row 0 realizes the `3x + 5` `187`-cycle. -/
def test27Row : Fin 8 → List ℕ
  | ⟨0, _⟩ => [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5]
  | ⟨1, _⟩ => [1, 1, 1, 1, 1, 1, 2, 3, 1, 2, 2, 1, 3, 1, 1, 2, 3]
  | ⟨2, _⟩ => [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 1, 1, 4, 1, 1, 2, 3]
  | ⟨3, _⟩ => [1, 2, 1, 1, 1, 2, 1, 2, 3, 1, 2, 1, 1, 1, 2, 3, 2]
  | ⟨4, _⟩ => [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 3, 1, 1, 4]
  | ⟨5, _⟩ => [1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 4, 1, 1, 1, 1, 2, 5]
  | ⟨6, _⟩ => [1, 2, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 3]
  | ⟨7, _⟩ => [1, 1, 2, 1, 1, 1, 1, 1, 1, 4, 3, 1, 1, 3, 1, 2, 2]

/-- Side `A` (containing the genuine `187`-cycle witness `Row 0`). -/
def test27A : List (List ℕ) := [test27Row 0, test27Row 3, test27Row 5, test27Row 6]

/-- Side `B` (the exact reflection counterpart avoiding `0 mod M`). -/
def test27B : List (List ℕ) := [test27Row 1, test27Row 2, test27Row 4, test27Row 7]

/-- Rotation-`j` residue multiset `R_{m, j}(L) = { Q(w.rotate j) mod m | w ∈ L }`. -/
def rotModResidues (m j : ℕ) (L : List (List ℕ)) : Multiset (ZMod m) :=
  (L.map (fun w => (cycQ 3 (w.rotate j) : ZMod m)) : Multiset (ZMod m))

private lemma isStrictRaney_of_fin {a : List ℕ}
    (h : ∀ j : Fin a.length, 0 < j.val → a.length * (a.take j.val).sum < j.val * a.sum) :
    IsStrictRaney a := fun j hj0 hjK => h ⟨j, hjK⟩ hj0

private lemma isPrimitiveWord_of_fin {a : List ℕ}
    (h : ∀ j : Fin a.length, 0 < j.val → a.rotate j.val ≠ a) :
    IsPrimitiveWord a := fun j hj0 hjK => h ⟨j, hjK⟩ hj0

/-- **Pillar 3.2 — Kernel Verification of All 8 Genuine Strict Raney Primitive Words & the `3x+5` `187`-Cycle Witness:** -/
theorem test27_rows_genuine_strict_raney_primitive :
    (∀ i : Fin 8, (test27Row i).length = 17 ∧ (test27Row i).sum = 27 ∧
      (∀ v ∈ test27Row i, 1 ≤ v) ∧ IsStrictRaney (test27Row i) ∧ IsPrimitiveWord (test27Row i)) ∧
    cycD 3 (test27Row 0) = 5077565 ∧
    5077565 = 5 * 1015513 ∧
    1015513 = 71 * 14303 ∧
    Nat.Prime 71 ∧ Nat.Prime 14303 ∧
    cycQ 3 (test27Row 0) = 189900931 ∧
    189900931 = 187 * 1015513 ∧
    redDenom 3 (test27Row 0) = 5 ∧
    RealizesCycle 3 5 (test27Row 0) := by
  have hall : ∀ i : Fin 8, (test27Row i).length = 17 ∧ (test27Row i).sum = 27 ∧
      (∀ v ∈ test27Row i, 1 ≤ v) ∧ IsStrictRaney (test27Row i) ∧ IsPrimitiveWord (test27Row i) := by
    intro i
    fin_cases i
    all_goals
      refine ⟨by decide, by decide, by decide,
        isStrictRaney_of_fin (by decide), isPrimitiveWord_of_fin (by decide)⟩
  have hD0 : cycD 3 (test27Row 0) = 5077565 := by decide
  have hQ0 : cycQ 3 (test27Row 0) = 189900931 := by decide
  have hred0 : redDenom 3 (test27Row 0) = 5 := by decide
  have hreal0 : RealizesCycle 3 5 (test27Row 0) := by
    have hiff := reduced_denom_dvd_iff_integer_cycle 3 5 (test27Row 0)
      (by decide) (hall 0).2.2.1 (by decide) (by decide) (by decide)
    exact hiff.mpr ⟨by rw [hred0]; decide, by rw [hD0]; decide⟩
  exact ⟨hall, hD0, by norm_num, by norm_num, by norm_num, by norm_num, hQ0, by norm_num, hred0, hreal0⟩

/-- **Pillar 3.3 — Test 27 Master Theorem (Genuine Ordered Reflection & Exact `rot j = 2` Separation Mod `71`):**
For `M = 1015513 = 71 * 14303`, `A = test27A`, `B = test27B`:
1. Exact reflection `Q(B) ≡ 411974 - Q(A) (mod M)` as multisets in `ZMod M`,
2. Identical proper projections mod `71` and mod `14303` as multisets,
3. Identical Fourier magnitudes `‖∑_{w ∈ A} stdAddChar(k * Q(w))‖ = ‖∑_{w ∈ B} stdAddChar(k * Q(w))‖`
   for EVERY `k : ZMod M`,
4. Identical ordered difference multisets `{(Q(u) - Q(v)) mod M}` on `A × A` and `B × B`,
5. Identical `rot j = 1` projections mod `71`: `rotModResidues 71 1 A = rotModResidues 71 1 B`,
6. `0 ∈ Q(A) mod M` while `0 ∉ Q(B) mod M`,
7. **Exact `rot j = 2` mod `71` separation:**
   `rotModResidues 71 2 A = {0, 0, 1, 36} ∧ rotModResidues 71 2 B = {0, 0, 1, 1} ∧ rotModResidues 71 2 A ≠ rotModResidues 71 2 B`! -/
theorem test27_genuine_ordered_reflection_and_rot2_separation :
    let M : ℕ := 1015513
    -- (1) Exact reflection mod M
    ((test27B.map (fun w => (cycQ 3 w : ZMod M)) : Multiset (ZMod M)) =
      (test27A.map (fun w => (411974 : ZMod M) - (cycQ 3 w : ZMod M)) : Multiset (ZMod M))) ∧
    -- (2) Matching proper projections mod 71 and mod 14303
    rotModResidues 71 0 test27A = rotModResidues 71 0 test27B ∧
    rotModResidues 14303 0 test27A = rotModResidues 14303 0 test27B ∧
    -- (3) Matching Fourier magnitudes at EVERY k : ZMod M
    (∀ k : ZMod M,
      ‖(test27A.map (fun w => (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ))).sum‖ =
      ‖(test27B.map (fun w => (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ))).sum‖) ∧
    -- (4) Matching ordered difference multisets mod M
    ((List.product test27A test27A).map (fun p => ((cycQ 3 p.1 : ZMod M) - (cycQ 3 p.2 : ZMod M))) : Multiset (ZMod M)) =
      ((List.product test27B test27B).map (fun p => ((cycQ 3 p.1 : ZMod M) - (cycQ 3 p.2 : ZMod M))) : Multiset (ZMod M)) ∧
    -- (5) Matching rot j = 1 projections mod 71
    rotModResidues 71 1 test27A = rotModResidues 71 1 test27B ∧
    -- (6) 0 ∈ Q(A) mod M while 0 ∉ Q(B) mod M
    ((0 : ZMod M) ∈ (test27A.map (fun w => (cycQ 3 w : ZMod M)) : Multiset (ZMod M)) ∧
     (0 : ZMod M) ∉ (test27B.map (fun w => (cycQ 3 w : ZMod M)) : Multiset (ZMod M))) ∧
    -- (7) Exact rot j = 2 mod 71 separation!
    (rotModResidues 71 2 test27A = ({0, 0, 1, 36} : Multiset (ZMod 71)) ∧
     rotModResidues 71 2 test27B = ({0, 0, 1, 1} : Multiset (ZMod 71)) ∧
     rotModResidues 71 2 test27A ≠ rotModResidues 71 2 test27B) := by
  dsimp only
  set M : ℕ := 1015513
  have hQA0 : (cycQ 3 (test27Row 0) : ZMod M) = 0 := by decide
  have hQA3 : (cycQ 3 (test27Row 3) : ZMod M) = 146860 := by decide
  have hQA5 : (cycQ 3 (test27Row 5) : ZMod M) = 279417 := by decide
  have hQA6 : (cycQ 3 (test27Row 6) : ZMod M) = 397671 := by decide
  have hQB1 : (cycQ 3 (test27Row 1) : ZMod M) = 14303 := by decide
  have hQB2 : (cycQ 3 (test27Row 2) : ZMod M) = 132557 := by decide
  have hQB4 : (cycQ 3 (test27Row 4) : ZMod M) = 265114 := by decide
  have hQB7 : (cycQ 3 (test27Row 7) : ZMod M) = 411974 := by decide
  have hrefl_list :
      (test27B.map (fun w => (cycQ 3 w : ZMod M))) =
      ((test27A.map (fun w => (411974 : ZMod M) - (cycQ 3 w : ZMod M))).reverse) := by
    simp only [test27A, test27B, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, hQA0, hQA3, hQA5, hQA6, hQB1, hQB2, hQB4, hQB7]
    refine List.cons.injEq .. |>.mpr ⟨by decide, List.cons.injEq .. |>.mpr ⟨by decide,
      List.cons.injEq .. |>.mpr ⟨by decide, List.cons.injEq .. |>.mpr ⟨by decide, rfl⟩⟩⟩⟩
  have h1_refl :
      (test27B.map (fun w => (cycQ 3 w : ZMod M)) : Multiset (ZMod M)) =
      (test27A.map (fun w => (411974 : ZMod M) - (cycQ 3 w : ZMod M)) : Multiset (ZMod M)) := by
    rw [hrefl_list, Multiset.coe_reverse]
  -- (2) Proper projections mod 71 and mod 14303
  have h2_71 : rotModResidues 71 0 test27A = rotModResidues 71 0 test27B := by
    have hA : test27A.map (fun w => (cycQ 3 (w.rotate 0) : ZMod 71)) = [0, 32, 32, 0] := by decide
    have hB : test27B.map (fun w => (cycQ 3 (w.rotate 0) : ZMod 71)) = [32, 0, 0, 32] := by decide
    unfold rotModResidues
    rw [hA, hB]
    exact Multiset.coe_eq_coe.mpr (by decide : List.Perm [0, 32, 32, 0] ([32, 0, 0, 32] : List (ZMod 71)))
  have h2_14303 : rotModResidues 14303 0 test27A = rotModResidues 14303 0 test27B := by
    have hA : test27A.map (fun w => (cycQ 3 (w.rotate 0) : ZMod 14303)) = [0, 3830, 7660, 11490] := by decide
    have hB : test27B.map (fun w => (cycQ 3 (w.rotate 0) : ZMod 14303)) = [0, 3830, 7660, 11490] := by decide
    unfold rotModResidues
    rw [hA, hB]
  -- (3) Fourier magnitudes match for EVERY k : ZMod M via exact reflection
  have h3_fourier : ∀ k : ZMod M,
      ‖(test27A.map (fun w => (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ))).sum‖ =
      ‖(test27B.map (fun w => (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ))).sum‖ := by
    intro k
    have hsumB : (test27B.map (fun w => (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ))).sum =
        (ZMod.stdAddChar (k * (411974 : ZMod M)) : ℂ) *
        starRingEnd ℂ ((test27A.map (fun w => (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ))).sum) := by
      have h1 : (test27B.map (fun w => (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ))).sum =
          ((test27B.map (fun w => (cycQ 3 w : ZMod M))).map (fun x => (ZMod.stdAddChar (k * x) : ℂ))).sum := by
        rw [List.map_map]; rfl
      rw [h1, hrefl_list, List.map_reverse, List.sum_reverse, List.map_map]
      have h2 : (test27A.map (fun w => (ZMod.stdAddChar (k * ((411974 : ZMod M) - (cycQ 3 w : ZMod M))) : ℂ))) =
          test27A.map (fun w => (ZMod.stdAddChar (k * (411974 : ZMod M)) : ℂ) *
            starRingEnd ℂ (ZMod.stdAddChar (k * (cycQ 3 w : ZMod M)) : ℂ)) := by
        refine List.map_congr_left fun w _ => ?_
        rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      change (test27A.map (fun w => (ZMod.stdAddChar (k * ((411974 : ZMod M) - (cycQ 3 w : ZMod M))) : ℂ))).sum = _
      rw [h2]
      clear h1 h2
      induction test27A with
      | nil => simp
      | cons x xs ih => simp [ih, mul_add]
    rw [hsumB, norm_mul, Complex.norm_conj]
    have hunit : ‖(ZMod.stdAddChar (k * (411974 : ZMod M)) : ℂ)‖ = 1 := by
      have hmul : ZMod.stdAddChar (k * (411974 : ZMod M)) *
          starRingEnd ℂ (ZMod.stdAddChar (k * (411974 : ZMod M))) = 1 := by
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      have hsq : ‖(ZMod.stdAddChar (k * (411974 : ZMod M)) : ℂ)‖ ^ 2 = 1 := by
        have h1 := Complex.mul_conj' (ZMod.stdAddChar (k * (411974 : ZMod M)))
        rw [hmul] at h1
        exact_mod_cast h1.symm
      nlinarith [norm_nonneg (ZMod.stdAddChar (k * (411974 : ZMod M)) : ℂ)]
    rw [hunit, one_mul]
  -- (4) Matching ordered difference multisets mod M
  have h4_diffs :
      ((List.product test27A test27A).map (fun p => ((cycQ 3 p.1 : ZMod M) - (cycQ 3 p.2 : ZMod M))) : Multiset (ZMod M)) =
      ((List.product test27B test27B).map (fun p => ((cycQ 3 p.1 : ZMod M) - (cycQ 3 p.2 : ZMod M))) : Multiset (ZMod M)) := by
    have hA_val : (test27A.map (fun w => (cycQ 3 w : ZMod M))) = [0, 146860, 279417, 397671] := by
      simp [test27A, hQA0, hQA3, hQA5, hQA6]
    have hB_val : (test27B.map (fun w => (cycQ 3 w : ZMod M))) = [14303, 132557, 265114, 411974] := by
      simp [test27B, hQB1, hQB2, hQB4, hQB7]
    have hL : ∀ L : List (List ℕ),
        (List.product L L).map (fun p => ((cycQ 3 p.1 : ZMod M) - (cycQ 3 p.2 : ZMod M))) =
        (List.product (L.map (fun w => (cycQ 3 w : ZMod M))) (L.map (fun w => (cycQ 3 w : ZMod M)))).map
          (fun p => p.1 - p.2) := by
      intro L
      simp [List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    rw [hL test27A, hL test27B, hA_val, hB_val]
    exact Multiset.coe_eq_coe.mpr (by decide)
  -- (5) Matching rot j = 1 projections mod 71
  have h5_rot1 : rotModResidues 71 1 test27A = rotModResidues 71 1 test27B := by
    have hA : test27A.map (fun w => (cycQ 3 (w.rotate 1) : ZMod 71)) = [0, 48, 48, 0] := by decide
    have hB : test27B.map (fun w => (cycQ 3 (w.rotate 1) : ZMod 71)) = [48, 0, 0, 48] := by decide
    unfold rotModResidues; rw [hA, hB]
    exact Multiset.coe_eq_coe.mpr (by decide : List.Perm [0, 48, 48, 0] ([48, 0, 0, 48] : List (ZMod 71)))
  -- (6) 0 ∈ Q(A) mod M while 0 ∉ Q(B) mod M
  have h6_zero :
      (0 : ZMod M) ∈ (test27A.map (fun w => (cycQ 3 w : ZMod M)) : Multiset (ZMod M)) ∧
      (0 : ZMod M) ∉ (test27B.map (fun w => (cycQ 3 w : ZMod M)) : Multiset (ZMod M)) := by
    have hA_val : (test27A.map (fun w => (cycQ 3 w : ZMod M))) = [0, 146860, 279417, 397671] := by
      simp [test27A, hQA0, hQA3, hQA5, hQA6]
    have hB_val : (test27B.map (fun w => (cycQ 3 w : ZMod M))) = [14303, 132557, 265114, 411974] := by
      simp [test27B, hQB1, hQB2, hQB4, hQB7]
    rw [hA_val, hB_val]
    exact ⟨by simp, by decide⟩
  -- (7) Exact rot j = 2 mod 71 separation: {0, 0, 1, 36} ≠ {0, 0, 1, 1}
  have h7_rot2 :
      rotModResidues 71 2 test27A = ({0, 0, 1, 36} : Multiset (ZMod 71)) ∧
      rotModResidues 71 2 test27B = ({0, 0, 1, 1} : Multiset (ZMod 71)) ∧
      rotModResidues 71 2 test27A ≠ rotModResidues 71 2 test27B := by
    have hA : test27A.map (fun w => (cycQ 3 (w.rotate 2) : ZMod 71)) = [0, 36, 1, 0] := by decide
    have hB : test27B.map (fun w => (cycQ 3 (w.rotate 2) : ZMod 71)) = [1, 0, 0, 1] := by decide
    have hAe : rotModResidues 71 2 test27A = ({0, 0, 1, 36} : Multiset (ZMod 71)) := by
      unfold rotModResidues; rw [hA]
      exact Multiset.coe_eq_coe.mpr (by decide : List.Perm [0, 36, 1, 0] ([0, 0, 1, 36] : List (ZMod 71)))
    have hBe : rotModResidues 71 2 test27B = ({0, 0, 1, 1} : Multiset (ZMod 71)) := by
      unfold rotModResidues; rw [hB]
      exact Multiset.coe_eq_coe.mpr (by decide : List.Perm [1, 0, 0, 1] ([0, 0, 1, 1] : List (ZMod 71)))
    have hne : rotModResidues 71 2 test27A ≠ rotModResidues 71 2 test27B := by
      rw [hAe, hBe]
      intro heq
      have h36A : (36 : ZMod 71) ∈ ({0, 0, 1, 36} : Multiset (ZMod 71)) := by simp
      rw [heq] at h36A
      have h36B : (36 : ZMod 71) ∉ ({0, 0, 1, 1} : Multiset (ZMod 71)) := by decide
      exact h36B h36A
    exact ⟨hAe, hBe, hne⟩
  exact ⟨h1_refl, h2_71, h2_14303, h3_fourier, h4_diffs, h5_rot1, h6_zero, h7_rot2⟩

end Pillar3Test27OrderedReflection

end Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection

/-! ## Soundness Axiom Audit (Every Public Theorem & Lemma) -/

#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogEval_add
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogEval_C
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogEval_eq_pow_mul_eval_div
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogEval_mul
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogEval_prod
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogEval_geom_sum
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogEval_X_pow_sub_one
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogCyclo_pos
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogCyclo_ge_pow
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogCyclo_le_add_pow
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.prod_homogCyclo_eq_lucasQuot
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.homogCyclo_dvd_homogCyclo_pow
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.mem_activeDivisors
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.mem_inactiveDivisors
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.coeffPoly_coeff
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.coeffPoly_natDegree_le
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activePoly_monic
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.inactivePoly_monic
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activePoly_natDegree
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.inactivePoly_natDegree
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activeHomog_eq_prod
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activeHomog_pos
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activeHomog_ge_pow
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activeHomog_le_add_pow
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activeHomog_mul_inactiveHomog
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activeRoots_spec
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.ordered_block_recursion_exact
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.inactivePoly_dvd_coeffPoly
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.cyclotomic_resultant_divisibility
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.resultant_parseval_amgm_bound
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.global_bounded_dictionary_denom_sandwich
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.primitive_seq_lcm_activeDivisors
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.activeModeCount_gt_of_primitive
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.unconditional_bounded_dictionary_denom_divergence
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.near_total_cancellation_iff_sublinear_active_modes
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.pure_ordered_difference_block_obstruction
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.primorialPrefix_exact_values
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.primorialCoeff_values_and_unique_two
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.primorial_poly_eval_root_of_unity
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.primorial_activeDivisors_eq_singleton
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.strictRaneyPrimorial_raney_and_prim
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.strictRaneyPrimorial_coprime_cyclotomic_and_exact_denom
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.strictRaneyPrimorial_defeats_all_proper_period_decompositions
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.test26_infinite_primorial_strict_raney_family
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.cycQ_rotate_congruence
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.test27_rows_genuine_strict_raney_primitive
#print axioms Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection.test27_genuine_ordered_reflection_and_rot2_separation
