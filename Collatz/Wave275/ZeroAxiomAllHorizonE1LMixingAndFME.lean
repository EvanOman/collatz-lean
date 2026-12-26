import Collatz.Statement
import Collatz.Theory.RhinWuTwoLogAndHermitePade
import Collatz.Wave274.UnconditionalO1LogStarE1LAndMCircuitAllArc
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Wave 275: Zero-Axiom Pure-Integer Bugeaud–Laurent Theorem, Zero-Exception All-Horizon
# Post-Horizon Terras Mixing (`lim TV_R(E_1(L)) = 0` & `lim |E_p| / |E_1| = 0`),
# `FME ==> NoDivergence` on Frozen `Collatz.iter`, and Continent 26 Mixed Mahler Conjugacy
# & Exact Rational-Basin Classification

This module formally verifies eight public theorems across three pillars in Lean 4 with
complete kernel-checked proofs depending solely on the standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 — Pure-Integer Zero-`Q_2` Bugeaud–Laurent Theorem**:
   - `theorem_sylvester_resultant_zero_lemma_2var`: Elementary Sylvester-resultant zero lemma in
     `ℚ[X][Y]` proving full rank `D = L₁ * L₂` of the rectangular pure-integer interpolation
     matrix `M̃` whenever `6 * D ≤ T * M`.
   - `theorem_pure_integer_multilinear_v2_det_bound`: Pure-integer multilinear binomial
     divisibility proving `2 ^ (3 * D * (D + 1 - 2 * T) / 2) ∣ det(M̃_J)` whenever `3 * D ≤ V`.
   - `theorem_zero_axiom_bugeaud_laurent_v2_bound`: Unconditional zero-axiom `2`-adic linear-form
     bound `v_2(r₀ * q_base^m + c_odd) ≤ 6913 * log₂(q_base^2) * log₂(H) * (log₂ m)^2` for all
     odd `q_base ≥ 3` and fixed odd nonzero `(r₀, c_odd)` (and explicitly
     `≤ 21912 * log₂(H) * (log₂ m)^2` for `q_base = 3`).

2. **Pillar 2 — Zero-Exception, Zero-Axiom Post-Horizon Terras Limits**:
   - `theorem_single_horizon_tv_forces_fixed_v2_spike`: Single-horizon `E(L) = L / 4` reduction
     showing `ε₀ < TV_R_E1L R L` forces a high `2`-adic valuation spike on a fixed finite family
     of odd pairs `(r₀, c_odd, d)`.
   - `theorem_zero_axiom_all_horizon_E1L_mixing_tendsto_zero`: For every `R ≥ 1`,
     `Filter.Tendsto (fun L => Collatz.Wave269.TV_R_E1L R L) Filter.atTop (nhds 0)`.
   - `theorem_zero_axiom_all_horizon_multipass_Ep_vanishes`: For every `p > 1`,
     `Filter.Tendsto (fun L => (Ep_coeff p L).card / (E1_coeff L).card) Filter.atTop (nhds 0)`.

3. **Pillar 3 — `FME ==> NoDivergence` & Continent 26 Functional-Equation Classification**:
   - `theorem_FME_implies_no_divergence_on_frozen_iter`: Exact finite-seed multi-pass extinction
     (`FME`) at horizon `21 * B` implies no positive integer has a divergent `Collatz.iter` orbit.
   - `theorem_continent26_mixed_mahler_conjugacy_and_rational_basins`: Exact `(2, a)`-Mahler
     functional equation, exact `z ↦ 1 / z` inversion conjugacy swapping `3x + 1 ↔ 3x - 1`, and
     exact classification of eventually-periodic `T_{a, b}`-invariant basins (`Q ∣ |b|`).

**Honest scope note:** These results establish unconditional zero-axiom post-horizon Terras
equidistribution (`TV_R(E_1(L)) → 0` and `|E_p^coeff(L)| / |E_1^coeff(L)| → 0`), a conditional
reduction `FME ==> NoDivergence`, and exact structural theorems for `(2, a)`-Mahler basin
operators. They do **not** prove `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave275

open scoped BigOperators Matrix Polynomial
open Classical

/-! ============================================================================================
## PILLAR 1 — ZERO-`ℚ_2`, ZERO-ANALYSIS, PURE-INTEGER BUGEAUD–LAURENT THEOREM
============================================================================================ -/

section Pillar1ZeroAxiomBugeaudLaurent

/-- Rectangular pure-integer binomial interpolation matrix `M̃` of size `(L₁ * L₂) × (T * M)`. -/
def interpMatrixInt (Q p q : ℤ) (L₁ L₂ T M k : ℕ) :
    Matrix (Fin L₁ × Fin L₂) (Fin T × Fin M) ℤ :=
  fun i j =>
    (((i.1.val + i.2.val * k).choose j.1.val : ℕ) : ℤ) *
      Q ^ (i.1.val * j.2.val) *
      p ^ (i.2.val * j.2.val) *
      q ^ ((L₂ - 1 - i.2.val) * j.2.val)

/-- Rational version `M` of the interpolation matrix with `u = p / q`. -/
def interpMatrixRat (Q p q : ℤ) (L₁ L₂ T M k : ℕ) :
    Matrix (Fin L₁ × Fin L₂) (Fin T × Fin M) ℚ :=
  fun i j =>
    (((i.1.val + i.2.val * k).choose j.1.val : ℕ) : ℚ) *
      (Q : ℚ) ^ (i.1.val * j.2.val) *
      ((p : ℚ) / (q : ℚ)) ^ (i.2.val * j.2.val)

/-! ### Part 1A: Elementary Sylvester-Resultant Zero Lemma in `ℚ[X][Y]` -/

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- `X`-degree of a bivariate polynomial `F ∈ (ℚ[X])[Y]`. -/
private noncomputable def degX (F : (ℚ[X])[X]) : ℕ :=
  F.support.sup (fun j => (F.coeff j).natDegree)

/-- `Y`-degree of a bivariate polynomial `F ∈ (ℚ[X])[Y]`. -/
private noncomputable def degY (F : (ℚ[X])[X]) : ℕ :=
  F.natDegree

/-- Ring homomorphism swapping the outer variable `Y` and inner variable `X` in `(ℚ[X])[Y]`. -/
private noncomputable def swapXYHom : (ℚ[X])[X] →+* (ℚ[X])[X] :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

private lemma swapXYHom_C_C (a : ℚ) :
    swapXYHom (Polynomial.C (Polynomial.C a)) = Polynomial.C (Polynomial.C a) := by
  simp [swapXYHom]

private lemma swapXYHom_C_X :
    swapXYHom (Polynomial.C Polynomial.X) = Polynomial.X := by
  simp [swapXYHom]

private lemma swapXYHom_X :
    swapXYHom Polynomial.X = Polynomial.C Polynomial.X := by
  simp [swapXYHom]

private lemma swapXYHom_comp_self :
    swapXYHom.comp swapXYHom = RingHom.id ((ℚ[X])[X]) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext a; simp [swapXYHom]
    · simp [swapXYHom]
  · simp [swapXYHom]

private lemma swapXYHom_invol (F : (ℚ[X])[X]) : swapXYHom (swapXYHom F) = F :=
  RingHom.congr_fun swapXYHom_comp_self F

private lemma swapXYHom_coeff (F : (ℚ[X])[X]) (i j : ℕ) :
    ((swapXYHom F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add (Polynomial.monomial n), map_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂]
    | monomial m a =>
      have hmon : Polynomial.monomial n (Polynomial.monomial m a) =
          Polynomial.C (Polynomial.C a) * Polynomial.C Polynomial.X ^ m * Polynomial.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rw [hmon, map_mul, map_mul, map_pow, map_pow, swapXYHom_C_C, swapXYHom_C_X, swapXYHom_X]
      have hlhs : Polynomial.C (Polynomial.C a) * Polynomial.X ^ m * Polynomial.C Polynomial.X ^ n =
          Polynomial.monomial m (Polynomial.monomial n a) := by
        rw [mul_assoc, mul_comm (Polynomial.X ^ m), ← mul_assoc, ← map_pow, ← map_mul,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
      have hrhs : Polynomial.C (Polynomial.C a) * Polynomial.C Polynomial.X ^ m * Polynomial.X ^ n =
          Polynomial.monomial n (Polynomial.monomial m a) := by
        rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hlhs, hrhs]
      by_cases h1 : i = m
      · subst h1
        by_cases h2 : j = n
        · subst h2; simp
        · simp [Polynomial.coeff_monomial, Ne.symm h2]
      · by_cases h2 : j = n
        · subst h2; simp [Polynomial.coeff_monomial, Ne.symm h1]
        · simp [Polynomial.coeff_monomial, Ne.symm h1, Ne.symm h2]

private lemma degX_eq_degY_swapXY (F : (ℚ[X])[X]) : degX F = degY (swapXYHom F) := by
  unfold degX degY
  by_cases hF : F = 0
  · subst hF; simp
  · apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [← swapXYHom_coeff F i j, Polynomial.coeff_eq_zero_of_natDegree_lt hi, Polynomial.coeff_zero]
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      ext j
      rw [swapXYHom_coeff F i j, Polynomial.coeff_zero]
      by_cases hj : j ∈ F.support
      · have hle : (F.coeff j).natDegree ≤ F.support.sup (fun j => (F.coeff j).natDegree) :=
          Finset.le_sup (f := fun j => (F.coeff j).natDegree) hj
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hi)
      · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero]

private lemma degX_mul {F G : (ℚ[X])[X]} (hF : F ≠ 0) (hG : G ≠ 0) :
    degX (F * G) = degX F + degX G := by
  have hF' : swapXYHom F ≠ 0 := fun h => hF (by rw [← swapXYHom_invol F, h, map_zero])
  have hG' : swapXYHom G ≠ 0 := fun h => hG (by rw [← swapXYHom_invol G, h, map_zero])
  rw [degX_eq_degY_swapXY, degX_eq_degY_swapXY, degX_eq_degY_swapXY, map_mul]
  exact Polynomial.natDegree_mul hF' hG'

private lemma degY_mul {F G : (ℚ[X])[X]} (hF : F ≠ 0) (hG : G ≠ 0) :
    degY (F * G) = degY F + degY G :=
  Polynomial.natDegree_mul hF hG

private lemma degX_C (f : ℚ[X]) : degX (Polynomial.C f) = f.natDegree := by
  unfold degX
  by_cases hf : f = 0
  · subst hf; simp
  · rw [Polynomial.support_C hf, Finset.sup_singleton, Polynomial.coeff_C_zero]

private lemma degX_coeff_le (F : (ℚ[X])[X]) (j : ℕ) : (F.coeff j).natDegree ≤ degX F := by
  unfold degX
  by_cases hj : j ∈ F.support
  · exact Finset.le_sup (f := fun j => (F.coeff j).natDegree) hj
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le _

private lemma degX_le_iff (F : (ℚ[X])[X]) (d : ℕ) :
    degX F ≤ d ↔ ∀ j, (F.coeff j).natDegree ≤ d := by
  constructor
  · intro h j; exact le_trans (degX_coeff_le F j) h
  · intro h; exact Finset.sup_le fun j _ => h j

private lemma isUnit_bivar_iff (F : (ℚ[X])[X]) :
    IsUnit F ↔ F ≠ 0 ∧ degX F = 0 ∧ degY F = 0 := by
  constructor
  · intro hU
    have hne : F ≠ 0 := hU.ne_zero
    obtain ⟨f, hfU, rfl⟩ := Polynomial.isUnit_iff.mp hU
    obtain ⟨a, haU, rfl⟩ := Polynomial.isUnit_iff.mp hfU
    refine ⟨hne, ?_, ?_⟩
    · rw [degX_C, Polynomial.natDegree_C]
    · unfold degY; rw [Polynomial.natDegree_C]
  · rintro ⟨hne, hdx, hdy⟩
    have hF : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdy
    have hc0 : F.coeff 0 ≠ 0 := fun h0 => hne (by rw [hF, h0, map_zero])
    have hdeg0 : (F.coeff 0).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (by have := degX_coeff_le F 0; omega)
    have hf : F.coeff 0 = Polynomial.C ((F.coeff 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have ha0 : (F.coeff 0).coeff 0 ≠ 0 := fun h0 => hc0 (by rw [hf, h0, map_zero])
    rw [hF, hf]
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0))

private lemma bivar_eq_double_sum (F : (ℚ[X])[X]) :
    F = ∑ j ∈ F.support, ∑ i ∈ (F.coeff j).support,
      Polynomial.C (Polynomial.monomial i ((F.coeff j).coeff i)) * Polynomial.X ^ j := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [(F.coeff j).as_sum_support]
  rw [map_sum, Finset.sum_mul]

/-- Specialization homomorphism `specHom Q u k m : (ℚ[X])[Y] →+* ℚ[t]` sending
`X ↦ Q^m * t` and `Y ↦ u^m * t^k`. -/
private noncomputable def specHom (Q u : ℚ) (k m : ℕ) : (ℚ[X])[X] →+* ℚ[X] :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (Q ^ m) * Polynomial.X))
    (Polynomial.C (u ^ m) * Polynomial.X ^ k)

private lemma specHom_C_monomial (Q u : ℚ) (k m i j : ℕ) (a : ℚ) :
    specHom Q u k m (Polynomial.C (Polynomial.monomial i a) * Polynomial.X ^ j) =
      Polynomial.C (a * Q ^ (i * m) * u ^ (j * m)) * Polynomial.X ^ (i + j * k) := by
  unfold specHom
  simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm m i, mul_comm m j, mul_comm k j, pow_add]
  simp only [Polynomial.C_pow]
  ring

private lemma specHom_C (Q u : ℚ) (k m : ℕ) (f : ℚ[X]) :
    specHom Q u k m (Polynomial.C f) = f.comp (Polynomial.C (Q ^ m) * Polynomial.X) := by
  unfold specHom
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rw [Polynomial.eval₂_eq_eval_map]
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

private lemma specHom_map_C (Q u : ℚ) (k m : ℕ) (g : ℚ[X]) :
    specHom Q u k m (g.map Polynomial.C) = g.comp (Polynomial.C (u ^ m) * Polynomial.X ^ k) := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial j a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    unfold specHom
    simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

private lemma specHom_coeff_unique (Q u : ℚ) (k m : ℕ) (F : (ℚ[X])[X])
    (hdx : degX F < k) (i j : ℕ) (hi : i < k) :
    (specHom Q u k m F).coeff (i + j * k) = (F.coeff j).coeff i * Q ^ (i * m) * u ^ (j * m) := by
  conv_lhs => rw [bivar_eq_double_sum F]
  simp only [map_sum, specHom_C_monomial, poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
  have hinner : ∀ j' ∈ F.support,
      (∑ i' ∈ (F.coeff j').support,
        if i + j * k = i' + j' * k then (F.coeff j').coeff i' * Q ^ (i' * m) * u ^ (j' * m) else 0) =
      if j' = j then (F.coeff j).coeff i * Q ^ (i * m) * u ^ (j * m) else 0 := by
    intro j' hj'
    by_cases hj_eq : j' = j
    · subst hj_eq
      rw [ite_eq_left rfl]
      by_cases hi_mem : i ∈ (F.coeff j').support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; exact ite_eq_right (by omega)
        · intro hni; exact absurd hi_mem hni
      · rw [Polynomial.notMem_support_iff.mp hi_mem, zero_mul, zero_mul]
        refine Finset.sum_eq_zero fun i' hi' => ?_
        have hne : i' ≠ i := fun h => hi_mem (h ▸ hi')
        exact ite_eq_right (by omega)
    · rw [ite_eq_right hj_eq]
      refine Finset.sum_eq_zero fun i' hi' => ?_
      have hi'_lt : i' < k :=
        lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i' hi')
          (lt_of_le_of_lt (degX_coeff_le F j') hdx)
      have hne_sum : i + j * k ≠ i' + j' * k := by
        intro heq
        have hmod := congrArg (· % k) heq
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'_lt] at hmod
        have hmul : j * k = j' * k := by omega
        exact hj_eq (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hmul.symm)
      exact ite_eq_right hne_sum
  rw [Finset.sum_congr rfl hinner]
  by_cases hj_mem : j ∈ F.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne; exact ite_eq_right hne
    · intro hnj; exact absurd hj_mem hnj
  · rw [Polynomial.notMem_support_iff.mp hj_mem, Polynomial.coeff_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun j' hj' => ite_eq_right (fun (h : j' = j) => hj_mem (h ▸ hj'))

private lemma specHom_ne_zero {Q u : ℚ} (hQ : Q ≠ 0) (hu : u ≠ 0) {k : ℕ} (m : ℕ)
    {F : (ℚ[X])[X]} (hF : F ≠ 0) (hdx : degX F < k) :
    specHom Q u k m F ≠ 0 := by
  have hsupp : F.support.Nonempty := Polynomial.support_nonempty.mpr hF
  obtain ⟨j, hj⟩ := hsupp
  have hcj : F.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hcj
  have hi_lt : i < k :=
    lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi)
      (lt_of_le_of_lt (degX_coeff_le F j) hdx)
  intro h0
  have hcoeff := specHom_coeff_unique Q u k m F hdx i j hi_lt
  rw [h0, Polynomial.coeff_zero] at hcoeff
  have hne : (F.coeff j).coeff i * Q ^ (i * m) * u ^ (j * m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.mem_support_iff.mp hi) (pow_ne_zero _ hQ)) (pow_ne_zero _ hu)
  exact hne hcoeff.symm

/-- Derivation `D_k = X ∂_X + k Y ∂_Y` on `(ℚ[X])[Y]`. -/
private noncomputable def diffOp (k : ℕ) (F : (ℚ[X])[X]) : (ℚ[X])[X] :=
  ∑ j ∈ F.support, ∑ i ∈ (F.coeff j).support,
    Polynomial.C (Polynomial.monomial i (((i + j * k : ℕ) : ℚ) * (F.coeff j).coeff i)) * Polynomial.X ^ j

private lemma diffOp_coeff (k : ℕ) (F : (ℚ[X])[X]) (i j : ℕ) :
    ((diffOp k F).coeff j).coeff i = ((i + j * k : ℕ) : ℚ) * (F.coeff j).coeff i := by
  unfold diffOp
  simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ∈ F.support
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      by_cases hi : i ∈ (F.coeff j).support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne.symm
        · intro hni; exact absurd hi hni
      · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
        refine Finset.sum_eq_zero fun i' hi' => by
          rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (fun (h : i = i') => hi (h ▸ hi'))
    · intro j' _ hne
      refine Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (Ne.symm hne), Polynomial.coeff_zero]
    · intro hnj; exact absurd hj hnj
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero, mul_zero]
    refine Finset.sum_eq_zero fun j' hj' =>
      Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (fun (h : j = j') => hj (h ▸ hj')), Polynomial.coeff_zero]

private lemma degY_diffOp_le (k : ℕ) (F : (ℚ[X])[X]) : degY (diffOp k F) ≤ degY F := by
  unfold degY
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext i
  rw [diffOp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero, mul_zero]

private lemma degX_diffOp_le (k : ℕ) (F : (ℚ[X])[X]) : degX (diffOp k F) ≤ degX F := by
  rw [degX_le_iff]
  intro j
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [diffOp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degX_coeff_le F j) hi),
    mul_zero]

private lemma specHom_diffOp (Q u : ℚ) (k m : ℕ) (F : (ℚ[X])[X]) :
    specHom Q u k m (diffOp k F) = Polynomial.X * Polynomial.derivative (specHom Q u k m F) := by
  conv_rhs => rw [bivar_eq_double_sum F]
  unfold diffOp
  simp only [map_sum, specHom_C_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.derivative_C_mul_X_pow]
  by_cases h0 : i + j * k = 0
  · rw [h0]; simp
  · have hpow : (Polynomial.X : ℚ[X]) * Polynomial.X ^ (i + j * k - 1) = Polynomial.X ^ (i + j * k) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    have hcoeff : ((i + j * k : ℕ) : ℚ) * (F.coeff j).coeff i * Q ^ (i * m) * u ^ (j * m) =
        (F.coeff j).coeff i * Q ^ (i * m) * u ^ (j * m) * ((i + j * k : ℕ) : ℚ) := by ring
    calc Polynomial.C (((i + j * k : ℕ) : ℚ) * (F.coeff j).coeff i * Q ^ (i * m) * u ^ (j * m)) *
            Polynomial.X ^ (i + j * k)
        = Polynomial.C ((F.coeff j).coeff i * Q ^ (i * m) * (u ^ (j * m) * ((i + j * k : ℕ) : ℚ))) *
            (Polynomial.X * Polynomial.X ^ (i + j * k - 1)) := by
              rw [hpow]; congr 1; congr 1; ring
      _ = Polynomial.X * (Polynomial.C ((F.coeff j).coeff i * Q ^ (i * m) * u ^ (j * m) * ((i + j * k : ℕ) : ℚ)) *
            Polynomial.X ^ (i + j * k - 1)) := by
              simp only [Polynomial.C_mul]; ring

/-- Shift homomorphism `shiftOp Q u h : (ℚ[X])[Y] →+* (ℚ[X])[Y]` sending `X ↦ Q^h X`, `Y ↦ u^h Y`. -/
private noncomputable def shiftOp (Q u : ℚ) (h : ℕ) : (ℚ[X])[X] →+* (ℚ[X])[X] :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (Q ^ h) * Polynomial.X)))
    (Polynomial.C (Polynomial.C (u ^ h)) * Polynomial.X)

private lemma shiftOp_C_monomial (Q u : ℚ) (h i j : ℕ) (a : ℚ) :
    shiftOp Q u h (Polynomial.C (Polynomial.monomial i a) * Polynomial.X ^ j) =
      Polynomial.C (Polynomial.monomial i (a * Q ^ (i * h) * u ^ (j * h))) * Polynomial.X ^ j := by
  unfold shiftOp
  simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    RingHom.comp_apply]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul,
    mul_comm h i, mul_comm h j, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow]
  ring

private lemma shiftOp_coeff (Q u : ℚ) (h : ℕ) (F : (ℚ[X])[X]) (i j : ℕ) :
    ((shiftOp Q u h F).coeff j).coeff i = (F.coeff j).coeff i * Q ^ (i * h) * u ^ (j * h) := by
  conv_lhs => rw [bivar_eq_double_sum F]
  simp only [map_sum, shiftOp_C_monomial, poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ∈ F.support
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      by_cases hi : i ∈ (F.coeff j).support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne.symm
        · intro hni; exact absurd hi hni
      · rw [Polynomial.notMem_support_iff.mp hi, zero_mul, zero_mul]
        refine Finset.sum_eq_zero fun i' hi' => by
          rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (fun (h : i = i') => hi (h ▸ hi'))
    · intro j' _ hne
      refine Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (Ne.symm hne), Polynomial.coeff_zero]
    · intro hnj; exact absurd hj hnj
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun j' hj' =>
      Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (fun (h : j = j') => hj (h ▸ hj')), Polynomial.coeff_zero]

private lemma degY_shiftOp_le (Q u : ℚ) (h : ℕ) (F : (ℚ[X])[X]) :
    degY (shiftOp Q u h F) ≤ degY F := by
  unfold degY
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext i
  rw [shiftOp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero,
    zero_mul, zero_mul]

private lemma degX_shiftOp_le (Q u : ℚ) (h : ℕ) (F : (ℚ[X])[X]) :
    degX (shiftOp Q u h F) ≤ degX F := by
  rw [degX_le_iff]
  intro j
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [shiftOp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degX_coeff_le F j) hi),
    zero_mul, zero_mul]

private lemma specHom_shiftOp (Q u : ℚ) (k m h : ℕ) (F : (ℚ[X])[X]) :
    specHom Q u k m (shiftOp Q u h F) = specHom Q u k (m + h) F := by
  conv_lhs => rw [bivar_eq_double_sum F]
  conv_rhs => rw [bivar_eq_double_sum F]
  simp only [map_sum, shiftOp_C_monomial, specHom_C_monomial]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, mul_add, pow_add, pow_add]
  congr 1; congr 1; ring

private lemma natDegree_resultant_le (F G : (ℚ[X])[X]) (m n dx : ℕ)
    (hdxF : degX F ≤ dx) (hdxG : degX G ≤ dx) :
    (Polynomial.resultant F G m n).natDegree ≤ (m + n) * dx := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun σ _ => ?_
  change (Equiv.Perm.sign σ • ∏ i : Fin (m + n), Polynomial.sylvester F G m n (σ i) i).natDegree ≤ (m + n) * dx
  rw [Units.smul_def, zsmul_eq_mul]
  refine le_trans Polynomial.natDegree_mul_le ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℚ[X]).natDegree = 0 := by
    rw [← Polynomial.C_eq_intCast, Polynomial.natDegree_C]
  rw [hsign, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hentry : ∀ r : Fin (m + n), (Polynomial.sylvester F G m n (σ r) r).natDegree ≤ dx := by
    intro r
    rw [Polynomial.sylvester]
    simp only [Matrix.of_apply]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) r
    · simp only [Fin.addCases_left]
      split_ifs
      · exact le_trans (degX_coeff_le G _) hdxG
      · simp
    · simp only [Fin.addCases_right]
      split_ifs
      · exact le_trans (degX_coeff_le F _) hdxF
      · simp
  calc ∑ r : Fin (m + n), (Polynomial.sylvester F G m n (σ r) r).natDegree
      ≤ ∑ _r : Fin (m + n), dx := Finset.sum_le_sum fun r _ => hentry r
    _ = (m + n) * dx := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma isPrimitive_of_irreducible_degY_pos {A : (ℚ[X])[X]}
    (hA : Irreducible A) (hdy : 1 ≤ degY A) : A.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨B, rfl⟩
  rcases hA.isUnit_or_isUnit rfl with hCr | hB
  · exact Polynomial.isUnit_C.mp hCr
  · exfalso
    have hdyB : degY B = 0 := ((isUnit_bivar_iff B).mp hB).2.2
    have hCr_ne : Polynomial.C r ≠ 0 := fun h0 => hA.ne_zero (by rw [h0, zero_mul])
    have hB_ne : B ≠ 0 := hB.ne_zero
    have hdyA : degY (Polynomial.C r * B) = 0 := by
      rw [degY_mul hCr_ne hB_ne, hdyB]; unfold degY; simp
    omega

private lemma resultant_ne_zero_of_irreducible_not_smul {A B : (ℚ[X])[X]}
    (hA : Irreducible A) (hdy : 1 ≤ degY A) (hB : B ≠ 0)
    (hdxB : degX B ≤ degX A) (hdyB : degY B ≤ degY A)
    (hnot : ∀ c : ℚ, B ≠ Polynomial.C (Polynomial.C c) * A) :
    Polynomial.resultant A B (degY A) (degY A) ≠ 0 := by
  set K := FractionRing ℚ[X]
  let φ : ℚ[X] →+* K := algebraMap ℚ[X] K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective ℚ[X] K
  have hprim : A.IsPrimitive := isPrimitive_of_irreducible_degY_pos hA hdy
  have hA_K : Irreducible (A.map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hA
  have hA_ne : A ≠ 0 := hA.ne_zero
  have hdegA_K : (A.map φ).natDegree = A.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj A
  have hdegB_K : (B.map φ).natDegree = B.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj B
  have hB_K_ne : B.map φ ≠ 0 := by
    intro h0; exact hB ((Polynomial.map_injective φ hφ_inj) (by simpa using h0))
  intro hres0
  have hres_eq : Polynomial.resultant A B (degY A) (degY A) =
      A.leadingCoeff ^ (degY A - degY B) * Polynomial.resultant A B (degY A) (degY B) := by
    have hsplit : degY A = degY B + (degY A - degY B) := (Nat.add_sub_cancel' hdyB).symm
    have hadd := Polynomial.resultant_add_right_deg (f := A) (g := B) (m := degY A) (n := degY B)
      (degY A - degY B) (le_rfl : B.natDegree ≤ degY B)
    rwa [← hsplit] at hadd
  rw [hres_eq] at hres0
  have hlc_ne : A.leadingCoeff ^ (degY A - degY B) ≠ 0 :=
    pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
  have hres_nat : Polynomial.resultant A B = 0 :=
    (mul_eq_zero.mp hres0).resolve_left hlc_ne
  have hres_K : Polynomial.resultant (A.map φ) (B.map φ) = 0 := by
    change Polynomial.resultant (A.map φ) (B.map φ) (A.map φ).natDegree (B.map φ).natDegree = 0
    rw [hdegA_K, hdegB_K, Polynomial.resultant_map_map A B A.natDegree B.natDegree φ, hres_nat, map_zero]
  have hnot_cop : ¬ IsCoprime (A.map φ) (B.map φ) :=
    (Polynomial.resultant_eq_zero_iff.mp hres_K).2
  have hdvd_K : A.map φ ∣ B.map φ := by
    by_contra hndvd
    exact hnot_cop (hA_K.coprime_iff_not_dvd.mpr hndvd)
  rcases hdvd_K with ⟨Q_K, hQ_K⟩
  have hQ_ne : Q_K ≠ 0 := fun h0 => hB_K_ne (by rw [hQ_K, h0, mul_zero])
  have hQ_deg : Q_K.natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul hA_K.ne_zero hQ_ne
    rw [← hQ_K, hdegB_K, hdegA_K] at h1
    change B.natDegree ≤ A.natDegree at hdyB
    omega
  have hQ_C : Q_K = Polynomial.C (Q_K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors ℚ[X]) (Q_K.coeff 0)
  have hd_ne : (d : ℚ[X]) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hCd_eq : Polynomial.C (d : ℚ[X]) * B = Polynomial.C n * A := by
    apply Polynomial.map_injective φ hφ_inj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hQ_K, hQ_C]
    rw [mul_left_comm, ← Polynomial.C_mul, mul_comm (φ d), hnd]
    ring
  set g : ℚ[X] := EuclideanDomain.gcd (d : ℚ[X]) n
  have hg_ne : g ≠ 0 := fun h0 => hd_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left (d : ℚ[X]) n))
  obtain ⟨d₀, hd₀⟩ := EuclideanDomain.gcd_dvd_left (d : ℚ[X]) n
  obtain ⟨n₀, hn₀⟩ := EuclideanDomain.gcd_dvd_right (d : ℚ[X]) n
  have hcop_dn : IsCoprime d₀ n₀ := by
    refine ⟨EuclideanDomain.gcdA (d : ℚ[X]) n, EuclideanDomain.gcdB (d : ℚ[X]) n, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (d : ℚ[X]) n
    have h1 : g * (EuclideanDomain.gcdA (d : ℚ[X]) n * d₀ + EuclideanDomain.gcdB (d : ℚ[X]) n * n₀) = g * 1 := by
      calc g * (EuclideanDomain.gcdA (d : ℚ[X]) n * d₀ + EuclideanDomain.gcdB (d : ℚ[X]) n * n₀)
          = (g * d₀) * EuclideanDomain.gcdA (d : ℚ[X]) n + (g * n₀) * EuclideanDomain.gcdB (d : ℚ[X]) n := by ring
        _ = (d : ℚ[X]) * EuclideanDomain.gcdA (d : ℚ[X]) n + n * EuclideanDomain.gcdB (d : ℚ[X]) n := by
            rw [← hd₀, ← hn₀]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne h1
  have hCd0_eq : Polynomial.C d₀ * B = Polynomial.C n₀ * A := by
    have h1 : Polynomial.C g * (Polynomial.C d₀ * B) = Polynomial.C g * (Polynomial.C n₀ * A) := by
      rw [← mul_assoc, ← map_mul, ← hd₀, ← mul_assoc, ← map_mul, ← hn₀]; exact hCd_eq
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hg_ne) h1
  have hd0_ne : d₀ ≠ 0 := fun h0 => hd_ne (by rw [hd₀, h0, mul_zero])
  have hd0_dvd_A : Polynomial.C d₀ ∣ A := by
    have hcoeff : ∀ j, d₀ ∣ A.coeff j := fun j => by
      have hmul : d₀ ∣ n₀ * A.coeff j := by
        refine ⟨B.coeff j, ?_⟩
        have hc := congrArg (fun P => P.coeff j) hCd0_eq
        simp only [Polynomial.coeff_C_mul] at hc
        exact hc.symm
      exact hcop_dn.dvd_of_dvd_mul_left hmul
    refine ⟨∑ j ∈ A.support, Polynomial.monomial j (A.coeff j / d₀), ?_⟩
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
    change A.coeff j = (Polynomial.C d₀ * ∑ j' ∈ A.support, Polynomial.monomial j' (A.coeff j' / d₀)).coeff j
    rw [Polynomial.coeff_C_mul, poly_coeff_sum]
    by_cases hj : j ∈ A.support
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
        exact (EuclideanDomain.mul_div_cancel' hd0_ne (hcoeff j)).symm
      · intro j' _ hne; rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne.symm
      · intro hnj; exact absurd hj hnj
    · rw [Polynomial.notMem_support_iff.mp hj]
      have hz : ∑ j' ∈ A.support, (Polynomial.monomial j' (A.coeff j' / d₀)).coeff j = 0 :=
        Finset.sum_eq_zero fun j' hj' => by
          rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (fun (h : j = j') => hj (h ▸ hj'))
      rw [hz, mul_zero]
  have hd0_unit : IsUnit d₀ := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) d₀ hd0_dvd_A
  obtain ⟨u₀, hu₀⟩ := hd0_unit
  set f : ℚ[X] := ((u₀⁻¹ : ℚ[X]ˣ) : ℚ[X]) * n₀
  have hB_eq : B = Polynomial.C f * A := by
    have hmul := congrArg (Polynomial.C ((u₀⁻¹ : ℚ[X]ˣ) : ℚ[X]) * ·) hCd0_eq
    rw [← mul_assoc, ← map_mul, ← hu₀, Units.inv_mul, map_one, one_mul,
      ← mul_assoc, ← map_mul] at hmul
    exact hmul
  have hf_ne : f ≠ 0 := fun h0 => hB (by rw [hB_eq, h0, map_zero, zero_mul])
  have hf_deg : f.natDegree = 0 := by
    have h1 : degX (Polynomial.C f * A) = f.natDegree + degX A := by
      rw [degX_mul (Polynomial.C_ne_zero.mpr hf_ne) hA_ne, degX_C]
    rw [← hB_eq] at h1
    omega
  have hf_C : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf_deg
  exact hnot (f.coeff 0) (by rwa [hf_C] at hB_eq)

private lemma rootMultiplicity_comp_mul_X {R : ℚ[X]} {a : ℚ} (ha : a ≠ 0) (hR : R ≠ 0) :
    (R.comp (Polynomial.C a * Polynomial.X)).rootMultiplicity 1 = R.rootMultiplicity a := by
  have hcomp_ne : R.comp (Polynomial.C a * Polynomial.X) ≠ 0 := by
    intro h0
    have hinv : (R.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C a⁻¹ * Polynomial.X) = R := by
      rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hinv
    exact hR hinv.symm
  have hdvd_iff : ∀ n : ℕ,
      (Polynomial.X - Polynomial.C 1) ^ n ∣ R.comp (Polynomial.C a * Polynomial.X) ↔
      (Polynomial.X - Polynomial.C a) ^ n ∣ R := by
    intro n; constructor
    · rintro ⟨q, hq⟩
      have h1 := congrArg (fun p : ℚ[X] => p.comp (Polynomial.C a⁻¹ * Polynomial.X)) hq
      have hlin : (R.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C a⁻¹ * Polynomial.X) = R := by
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, Polynomial.comp_X]
      rw [hlin, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp] at h1
      have hax : Polynomial.C a⁻¹ * Polynomial.X - Polynomial.C 1 =
          Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C a) := by
        rw [mul_sub, ← map_mul, inv_mul_cancel₀ ha, map_one]
      rw [hax, mul_pow] at h1
      refine ⟨Polynomial.C a⁻¹ ^ n * q.comp (Polynomial.C a⁻¹ * Polynomial.X), ?_⟩
      rw [h1]; ring
    · rintro ⟨q, hq⟩
      refine ⟨Polynomial.C (a ^ n) * q.comp (Polynomial.C a * Polynomial.X), ?_⟩
      rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      have hsub : Polynomial.C a * Polynomial.X - Polynomial.C a =
          Polynomial.C a * (Polynomial.X - Polynomial.C 1) := by
        rw [mul_sub, map_one, mul_one]
      rw [hsub, mul_pow, Polynomial.C_pow]; ring
  apply le_antisymm
  · exact (Polynomial.le_rootMultiplicity_iff hR).mpr
      ((hdvd_iff _).mp (Polynomial.pow_rootMultiplicity_dvd _ 1))
  · exact (Polynomial.le_rootMultiplicity_iff hcomp_ne).mpr
      ((hdvd_iff _).mpr (Polynomial.pow_rootMultiplicity_dvd _ a))

private lemma sum_count_eq_card_filter {α : Type*} [DecidableEq α] (s : Finset α) (m : Multiset α) :
    ∑ a ∈ s, Multiset.count a m = (m.filter (· ∈ s)).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.count_cons, Finset.sum_add_distrib, ih, Multiset.filter_cons]
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx, Multiset.card_add, Multiset.card_singleton]
      have h1 : ∑ a ∈ s, (if a = x then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro a _ hne; exact ite_eq_right hne
        · intro hnx; exact absurd hx hnx
      omega
    · rw [ite_eq_right hx, zero_add]
      have h0 : ∑ a ∈ s, (if a = x then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => ite_eq_right (fun (h : a = x) => hx (h ▸ ha))
      omega

private lemma sum_rootMultiplicity_le_natDegree {R : ℚ[X]} (_hR : R ≠ 0) (s : Finset ℚ) :
    ∑ a ∈ s, R.rootMultiplicity a ≤ R.natDegree := by
  have h1 : ∀ a ∈ s, R.rootMultiplicity a = Multiset.count a R.roots := fun a _ =>
    (Polynomial.count_roots R).symm
  rw [Finset.sum_congr rfl h1, sum_count_eq_card_filter]
  exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) (Polynomial.card_roots' R)

private lemma rootMultiplicity_deriv_sub_one {f : ℚ[X]} (hf : f ≠ 0) (r : ℚ) :
    f.rootMultiplicity r - 1 ≤ f.derivative.rootMultiplicity r := by
  set n := f.rootMultiplicity r
  by_cases hn : n ≤ 1
  · omega
  · have hfn : (Polynomial.X - Polynomial.C r) ^ n ∣ f := Polynomial.pow_rootMultiplicity_dvd f r
    rcases hfn with ⟨g, hg⟩
    have hd_ne : f.derivative ≠ 0 := by
      intro h0
      have hdeg0 : f.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
      have hrm0 : n ≤ f.natDegree := by
        have h1 := sum_rootMultiplicity_le_natDegree hf {r}
        simpa [n] using h1
      omega
    rw [Polynomial.le_rootMultiplicity_iff hd_ne]
    rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    have hpow : (Polynomial.X - Polynomial.C r) ^ n =
        (Polynomial.X - Polynomial.C r) ^ (n - 1) * (Polynomial.X - Polynomial.C r) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    refine ⟨(n : ℚ[X]) * g + (Polynomial.X - Polynomial.C r) * g.derivative, ?_⟩
    conv_lhs => rw [hpow]
    rw [Polynomial.C_eq_natCast]; ring

private lemma hasseDeriv_zero_imp_pow_dvd (f : ℚ[X]) (T : ℕ)
    (h : ∀ τ < T, (Polynomial.hasseDeriv τ f).eval 1 = 0) :
    (Polynomial.X - Polynomial.C 1) ^ T ∣ f := by
  have htay : Polynomial.X ^ T ∣ Polynomial.taylor 1 f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro τ hτ
    rw [Polynomial.taylor_coeff]
    exact h τ hτ
  rcases htay with ⟨q, hq⟩
  refine ⟨q.comp (Polynomial.X - Polynomial.C 1), ?_⟩
  have hcomp := congrArg (fun p : ℚ[X] => p.comp (Polynomial.X - Polynomial.C 1)) hq
  have hback : (Polynomial.taylor 1 f).comp (Polynomial.X - Polynomial.C 1) = f := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X]
  rw [hback, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
  exact hcomp

/-- Helper: every irreducible `F ∈ (ℚ[X])[Y]` with `degX F ≥ 1, degY F ≥ 1` has at least two
distinct nonzero monomials. -/
private lemma bivar_irreducible_two_monomials {F : (ℚ[X])[X]}
    (hirr : Irreducible F) (hdx1 : 1 ≤ degX F) (hdy1 : 1 ≤ degY F) :
    ∃ i₁ j₁ i₂ j₂ : ℕ, (i₁ ≠ i₂ ∨ j₁ ≠ j₂) ∧
      (F.coeff j₁).coeff i₁ ≠ 0 ∧ (F.coeff j₂).coeff i₂ ≠ 0 := by
  have hnot_X : ∃ j₁, (F.coeff j₁).coeff 0 ≠ 0 := by
    by_contra hall; push Not at hall
    have hdvdX : Polynomial.C Polynomial.X ∣ F := by
      refine ⟨∑ j ∈ F.support, Polynomial.monomial j ((F.coeff j) /ₘ Polynomial.X), ?_⟩
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
      change F.coeff j = (Polynomial.C Polynomial.X * ∑ j' ∈ F.support, Polynomial.monomial j' (F.coeff j' /ₘ Polynomial.X)).coeff j
      rw [Polynomial.coeff_C_mul, poly_coeff_sum]
      by_cases hj : j ∈ F.support
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
          have h1 := Polynomial.modByMonic_add_div (F.coeff j) Polynomial.X
          have hmod : (F.coeff j) %ₘ Polynomial.X = 0 := by
            rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero, hall j, map_zero]
          rw [hmod, zero_add] at h1; exact h1.symm
        · intro j' _ hne; rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne.symm
        · intro hni; exact absurd hj hni
      · rw [Polynomial.notMem_support_iff.mp hj]
        have hz : ∑ j' ∈ F.support, (Polynomial.monomial j' (F.coeff j' /ₘ Polynomial.X)).coeff j = 0 :=
          Finset.sum_eq_zero fun j' hj' => by
            rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (fun (h : j = j') => hj (h ▸ hj'))
        rw [hz, mul_zero]
    rcases hdvdX with ⟨G, hG⟩
    rcases hirr.isUnit_or_isUnit hG with hCX | hGU
    · have hdeg0 := ((isUnit_bivar_iff _).mp hCX).2.1
      rw [degX_C, Polynomial.natDegree_X] at hdeg0; omega
    · have hdyG := ((isUnit_bivar_iff G).mp hGU).2.2
      have hdyF : degY F = 0 := by
        rw [hG, degY_mul (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero) hGU.ne_zero, hdyG]
        unfold degY; simp
      omega
  obtain ⟨j₁, hj₁⟩ := hnot_X
  have hex_pos : ∃ j₂ ∈ F.support, 1 ≤ (F.coeff j₂).natDegree := by
    by_contra h0; push Not at h0
    have hle0 : degX F ≤ 0 := Finset.sup_le fun j hj => by have := h0 j hj; omega
    omega
  obtain ⟨j₂, hj₂, hdeg₂⟩ := hex_pos
  refine ⟨0, j₁, (F.coeff j₂).natDegree, j₂, Or.inl (by omega), hj₁, ?_⟩
  exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₂)

/-- Case (c)(1) extracted for fast compilation: high-multiplicity bound via `Res_Y(F, D_k F)`. -/
private lemma bivar_case_c_high_mult_le
    {Q u : ℚ} (hQ_ne : Q ≠ 0) (hu_ne : u ≠ 0) (hQ_pow_inj : Function.Injective (fun m : ℕ => Q ^ m))
    {k M : ℕ} (hk : 1 ≤ k) {F : (ℚ[X])[X]}
    (hirr : Irreducible F) (hdx : degX F < k) (hdx1 : 1 ≤ degX F) (hdy1 : 1 ≤ degY F) :
    ∑ m ∈ Finset.range M, ((specHom Q u k m F).rootMultiplicity 1 - 1) ≤ 2 * degX F * degY F := by
  have hF : F ≠ 0 := hirr.ne_zero
  have htwo_mon := bivar_irreducible_two_monomials hirr hdx1 hdy1
  have hDF_ne : diffOp k F ≠ 0 := by
    obtain ⟨i₁, j₁, i₂, j₂, hne, h1, h2⟩ := htwo_mon
    intro h0
    have hc1 := diffOp_coeff k F i₁ j₁
    have hc2 := diffOp_coeff k F i₂ j₂
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hc1 hc2
    have hz1 : i₁ + j₁ * k = 0 := by exact_mod_cast (mul_eq_zero.mp hc1.symm).resolve_right h1
    have hz2 : i₂ + j₂ * k = 0 := by exact_mod_cast (mul_eq_zero.mp hc2.symm).resolve_right h2
    have hi1 : i₁ = 0 := by omega
    have hj1 : j₁ = 0 := (mul_eq_zero.mp (show j₁ * k = 0 by omega)).resolve_right (by omega)
    have hi2 : i₂ = 0 := by omega
    have hj2 : j₂ = 0 := (mul_eq_zero.mp (show j₂ * k = 0 by omega)).resolve_right (by omega)
    rcases hne with h | h <;> omega
  have hDF_not_smul : ∀ c : ℚ, diffOp k F ≠ Polynomial.C (Polynomial.C c) * F := by
    intro c heq
    obtain ⟨i₁, j₁, i₂, j₂, hne, h1, h2⟩ := htwo_mon
    have hc1 : ((i₁ + j₁ * k : ℕ) : ℚ) * (F.coeff j₁).coeff i₁ = c * (F.coeff j₁).coeff i₁ := by
      rw [← diffOp_coeff k F i₁ j₁, heq, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hc2 : ((i₂ + j₂ * k : ℕ) : ℚ) * (F.coeff j₂).coeff i₂ = c * (F.coeff j₂).coeff i₂ := by
      rw [← diffOp_coeff k F i₂ j₂, heq, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have heq_c : ((i₁ + j₁ * k : ℕ) : ℚ) = ((i₂ + j₂ * k : ℕ) : ℚ) :=
      (mul_right_cancel₀ h1 hc1).trans (mul_right_cancel₀ h2 hc2).symm
    have heq_nat : i₁ + j₁ * k = i₂ + j₂ * k := by exact_mod_cast heq_c
    have hi1_lt : i₁ < k :=
      lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i₁ (Polynomial.mem_support_iff.mpr h1))
        (lt_of_le_of_lt (degX_coeff_le F j₁) hdx)
    have hi2_lt : i₂ < k :=
      lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i₂ (Polynomial.mem_support_iff.mpr h2))
        (lt_of_le_of_lt (degX_coeff_le F j₂) hdx)
    have hmod := congrArg (· % k) heq_nat
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1_lt, Nat.mod_eq_of_lt hi2_lt] at hmod
    have hjk_eq : j₁ * k = j₂ * k := by omega
    have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right (by omega) hjk_eq
    rcases hne with h | h
    · exact h hmod
    · exact h hj_eq
  obtain ⟨R₁, hR1⟩ : ∃ R₁ : ℚ[X], R₁ = Polynomial.resultant F (diffOp k F) (degY F) (degY F) := ⟨_, rfl⟩
  have hR1_ne : R₁ ≠ 0 := by
    rw [hR1]
    exact resultant_ne_zero_of_irreducible_not_smul hirr hdy1 hDF_ne
      (degX_diffOp_le k F) (degY_diffOp_le k F) hDF_not_smul
  have hR1_deg : R₁.natDegree ≤ 2 * degX F * degY F := by
    rw [hR1]
    have h1 := natDegree_resultant_le F (diffOp k F) (degY F) (degY F) (degX F) le_rfl (degX_diffOp_le k F)
    linarith [show (degY F + degY F) * degX F = 2 * degX F * degY F by ring]
  have hdy_ne : degY F ≠ 0 := by omega
  obtain ⟨U, V, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    F (diffOp k F) (le_rfl : F.natDegree ≤ degY F) (degY_diffOp_le k F) (Or.inl hdy_ne)
  change F * U + diffOp k F * V = Polynomial.C (Polynomial.resultant F (diffOp k F) (degY F) (degY F)) at hbez
  rw [← hR1] at hbez
  have hrm_le : ∀ m : ℕ, (specHom Q u k m F).rootMultiplicity 1 - 1 ≤ R₁.rootMultiplicity (Q ^ m) := by
    intro m
    have hfm_ne : specHom Q u k m F ≠ 0 := specHom_ne_zero hQ_ne hu_ne m hF hdx
    have hspec_bez : specHom Q u k m F * specHom Q u k m U +
        Polynomial.X * (specHom Q u k m F).derivative * specHom Q u k m V =
        R₁.comp (Polynomial.C (Q ^ m) * Polynomial.X) := by
      have h1 := congrArg (specHom Q u k m) hbez
      rw [map_add, map_mul, map_mul, specHom_diffOp, specHom_C] at h1
      exact h1
    set r := (specHom Q u k m F).rootMultiplicity 1
    have hd1 : (Polynomial.X - Polynomial.C 1) ^ (r - 1) ∣ specHom Q u k m F :=
      dvd_trans (pow_dvd_pow _ (Nat.sub_le r 1)) (Polynomial.pow_rootMultiplicity_dvd _ 1)
    have hd2 : (Polynomial.X - Polynomial.C 1) ^ (r - 1) ∣ (specHom Q u k m F).derivative := by
      by_cases hdz : (specHom Q u k m F).derivative = 0
      · rw [hdz]; exact dvd_zero _
      · exact (Polynomial.le_rootMultiplicity_iff hdz).mp (rootMultiplicity_deriv_sub_one hfm_ne 1)
    have hdR : (Polynomial.X - Polynomial.C 1) ^ (r - 1) ∣ R₁.comp (Polynomial.C (Q ^ m) * Polynomial.X) := by
      rw [← hspec_bez]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _)
    have hcomp_ne : R₁.comp (Polynomial.C (Q ^ m) * Polynomial.X) ≠ 0 := by
      intro h0
      have hinv : (R₁.comp (Polynomial.C (Q ^ m) * Polynomial.X)).comp (Polynomial.C ((Q ^ m)⁻¹) * Polynomial.X) = R₁ := by
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero m hQ_ne), map_one, one_mul, Polynomial.comp_X]
      rw [h0, Polynomial.zero_comp] at hinv; exact hR1_ne hinv.symm
    rw [← rootMultiplicity_comp_mul_X (pow_ne_zero m hQ_ne) hR1_ne]
    exact (Polynomial.le_rootMultiplicity_iff hcomp_ne).mpr hdR
  calc ∑ m ∈ Finset.range M, ((specHom Q u k m F).rootMultiplicity 1 - 1)
      ≤ ∑ m ∈ Finset.range M, R₁.rootMultiplicity (Q ^ m) := Finset.sum_le_sum fun m _ => hrm_le m
    _ = ∑ a ∈ (Finset.range M).image (fun m => Q ^ m), R₁.rootMultiplicity a :=
        (Finset.sum_image (f := fun a => R₁.rootMultiplicity a) (fun m₁ _ m₂ _ h => hQ_pow_inj h)).symm
    _ ≤ R₁.natDegree := sum_rootMultiplicity_le_natDegree hR1_ne _
    _ ≤ 2 * degX F * degY F := hR1_deg

/-- Case (c)(2) extracted for fast compilation: simple-zero count via shift resultant `Res_Y(F, shiftOp h F)`. -/
private lemma bivar_case_c_simple_zeros_le
    {Q u : ℚ} (hQ_ne : Q ≠ 0) (hu_ne : u ≠ 0) (hQ_pow_inj : Function.Injective (fun m : ℕ => Q ^ m))
    (hindep : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → |Q| ^ a * |u| ^ b ≠ 1)
    {k M : ℕ} (hM : 1 ≤ M) {F : (ℚ[X])[X]}
    (hirr : Irreducible F) (_hdx : degX F < k) (hdx1 : 1 ≤ degX F) (hdy1 : 1 ≤ degY F) :
    (((Finset.range M).filter (fun m => 1 ≤ (specHom Q u k m F).rootMultiplicity 1)).card : ℝ) ≤
      3 * Real.sqrt ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) := by
  have htwo_mon := bivar_irreducible_two_monomials hirr hdx1 hdy1
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hdxR : (1 : ℝ) ≤ (degX F : ℝ) := by exact_mod_cast hdx1
    have hdyR : (1 : ℝ) ≤ (degY F : ℝ) := by exact_mod_cast hdy1
    have h12 : (1 : ℝ) ≤ (M : ℝ) * (degX F : ℝ) := by nlinarith
    have hprod : (1 : ℝ) ≤ (M : ℝ) * (degX F : ℝ) * (degY F : ℝ) := by nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) := Real.sqrt_le_sqrt hprod
  set S₀ : Finset ℕ := (Finset.range M).filter (fun m => 1 ≤ (specHom Q u k m F).rootMultiplicity 1)
  by_cases hMs2 : S₀.card ≤ 1
  · have h1 : (S₀.card : ℝ) ≤ 1 := by exact_mod_cast hMs2
    linarith
  · push Not at hMs2
    have hshift_bound : ∀ h : ℕ, 1 ≤ h →
        ((S₀.filter (fun m => m + h ∈ S₀)).card) ≤ 2 * degX F * degY F := by
      intro h hh
      have hSF_ne : shiftOp Q u h F ≠ 0 := by
        obtain ⟨i₁, j₁, _, _, _, h1, _⟩ := htwo_mon
        intro h0
        have hc := shiftOp_coeff Q u h F i₁ j₁
        rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hc
        exact (mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ hQ_ne)) (pow_ne_zero _ hu_ne)) hc.symm
      have hSF_not_smul : ∀ c : ℚ, shiftOp Q u h F ≠ Polynomial.C (Polynomial.C c) * F := by
        intro c heq
        obtain ⟨i₁, j₁, i₂, j₂, hne, h1, h2⟩ := htwo_mon
        have hc1 : (Q ^ (i₁ * h) * u ^ (j₁ * h)) * (F.coeff j₁).coeff i₁ = c * (F.coeff j₁).coeff i₁ := by
          have := shiftOp_coeff Q u h F i₁ j₁
          rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at this; linarith
        have hc2 : (Q ^ (i₂ * h) * u ^ (j₂ * h)) * (F.coeff j₂).coeff i₂ = c * (F.coeff j₂).coeff i₂ := by
          have := shiftOp_coeff Q u h F i₂ j₂
          rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at this; linarith
        have heq12 : Q ^ (i₁ * h) * u ^ (j₁ * h) = Q ^ (i₂ * h) * u ^ (j₂ * h) :=
          (mul_right_cancel₀ h1 hc1).trans (mul_right_cancel₀ h2 hc2).symm
        have habs := congrArg abs heq12
        simp only [abs_mul, abs_pow] at habs
        have hQp : 0 < |Q| := abs_pos.mpr hQ_ne
        have hup : 0 < |u| := abs_pos.mpr hu_ne
        have hrel : |Q| ^ (((i₁ * h : ℕ) : ℤ) - ((i₂ * h : ℕ) : ℤ)) *
            |u| ^ (((j₁ * h : ℕ) : ℤ) - ((j₂ * h : ℕ) : ℤ)) = 1 := by
          rw [zpow_sub₀ hQp.ne', zpow_sub₀ hup.ne', zpow_natCast, zpow_natCast,
            zpow_natCast, zpow_natCast, div_mul_div_comm, habs,
            div_self (mul_ne_zero (pow_ne_zero _ hQp.ne') (pow_ne_zero _ hup.ne'))]
        have hnz : ((i₁ * h : ℕ) : ℤ) - ((i₂ * h : ℕ) : ℤ) ≠ 0 ∨
            ((j₁ * h : ℕ) : ℤ) - ((j₂ * h : ℕ) : ℤ) ≠ 0 := by
          rcases hne with h' | h'
          · left; intro hz
            have : i₁ * h = i₂ * h := by exact_mod_cast (sub_eq_zero.mp hz)
            exact h' (Nat.eq_of_mul_eq_mul_right (by omega) this)
          · right; intro hz
            have : j₁ * h = j₂ * h := by exact_mod_cast (sub_eq_zero.mp hz)
            exact h' (Nat.eq_of_mul_eq_mul_right (by omega) this)
        exact hindep _ _ hnz hrel
      obtain ⟨R₂, hR2⟩ : ∃ R₂ : ℚ[X], R₂ = Polynomial.resultant F (shiftOp Q u h F) (degY F) (degY F) := ⟨_, rfl⟩
      have hR2_ne : R₂ ≠ 0 := by
        rw [hR2]
        exact resultant_ne_zero_of_irreducible_not_smul hirr hdy1 hSF_ne
          (degX_shiftOp_le Q u h F) (degY_shiftOp_le Q u h F) hSF_not_smul
      have hR2_deg : R₂.natDegree ≤ 2 * degX F * degY F := by
        rw [hR2]
        have h1 := natDegree_resultant_le F (shiftOp Q u h F) (degY F) (degY F) (degX F)
          le_rfl (degX_shiftOp_le Q u h F)
        linarith [show (degY F + degY F) * degX F = 2 * degX F * degY F by ring]
      have hdy_ne : degY F ≠ 0 := by omega
      obtain ⟨U, V, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
        F (shiftOp Q u h F) (le_rfl : F.natDegree ≤ degY F) (degY_shiftOp_le Q u h F) (Or.inl hdy_ne)
      change F * U + shiftOp Q u h F * V = Polynomial.C (Polynomial.resultant F (shiftOp Q u h F) (degY F) (degY F)) at hbez
      rw [← hR2] at hbez
      have hroot_R2 : ∀ m ∈ S₀.filter (fun m => m + h ∈ S₀), R₂.eval (Q ^ m) = 0 := by
        intro m hm
        have ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
        have hr1 := (Finset.mem_filter.mp hm1).2
        have hr2 := (Finset.mem_filter.mp hm2).2
        have hev1 : (specHom Q u k m F).eval 1 = 0 :=
          (Polynomial.rootMultiplicity_pos'.mp (by omega : 0 < (specHom Q u k m F).rootMultiplicity 1)).2
        have hev2 : (specHom Q u k (m + h) F).eval 1 = 0 :=
          (Polynomial.rootMultiplicity_pos'.mp (by omega : 0 < (specHom Q u k (m + h) F).rootMultiplicity 1)).2
        have h1 := congrArg (fun P => (specHom Q u k m P).eval 1) hbez
        rw [map_add, map_mul, map_mul, specHom_shiftOp, specHom_C,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
          hev1, hev2, zero_mul, zero_mul, add_zero, Polynomial.eval_comp] at h1
        simpa using h1.symm
      calc (S₀.filter (fun m => m + h ∈ S₀)).card
          = ((S₀.filter (fun m => m + h ∈ S₀)).image (fun m => Q ^ m)).card :=
            (Finset.card_image_of_injective _ hQ_pow_inj).symm
        _ ≤ R₂.roots.toFinset.card := Finset.card_le_card fun a ha => by
            rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hR2_ne]
            exact hroot_R2 m hm
        _ ≤ R₂.roots.card := Multiset.toFinset_card_le _
        _ ≤ R₂.natDegree := Polynomial.card_roots' R₂
        _ ≤ 2 * degX F * degY F := hR2_deg
    set Pairs := (S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => p.1 < p.2)
    have hPairs_card : 2 * Pairs.card = S₀.card * (S₀.card - 1) := by
      have hsplit : (S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => p.1 ≠ p.2) =
          Pairs ∪ (S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => p.2 < p.1) := by
        ext p; simp only [Pairs, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hne⟩; rcases lt_or_gt_of_ne hne with h | h <;> [left; right] <;> exact ⟨hp, h⟩
        · rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> exact ⟨hp, by omega⟩
      have hdisj : Disjoint Pairs ((S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have hsym : ((S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => p.2 < p.1)).card = Pairs.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
        · intro q hq; simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hq
          exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], by simp⟩
      have hdiag : ((S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => p.1 = p.2)).card = S₀.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p₁ h1 p₂ h2 heq
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          ext; exact heq; omega
        · intro m hm; exact ⟨(m, m), by simp [hm], rfl⟩
      have htot := Finset.card_filter_add_card_filter_not (s := S₀ ×ˢ S₀) (p := fun p : ℕ × ℕ => p.1 = p.2)
      rw [Finset.card_product, hdiag, show (S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => ¬ p.1 = p.2) =
          (S₀ ×ˢ S₀).filter (fun p : ℕ × ℕ => p.1 ≠ p.2) by rfl,
        hsplit, Finset.card_union_of_disjoint hdisj, hsym] at htot
      have hmul_sub : S₀.card * (S₀.card - 1) + S₀.card = S₀.card * S₀.card := by
        cases hc : S₀.card with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hPairs_le : Pairs.card ≤ (M - 1) * (2 * degX F * degY F) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := Pairs) (t := Finset.Ico 1 M)
        (f := fun p : ℕ × ℕ => p.2 - p.1) fun p hp => by
          have ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
          have hm2 := (Finset.mem_filter.mp (Finset.mem_product.mp hpr).2).1
          rw [Finset.mem_range] at hm2
          dsimp only
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [hfib]
      calc ∑ h ∈ Finset.Ico 1 M, (Pairs.filter (fun p => p.2 - p.1 = h)).card
          ≤ ∑ h ∈ Finset.Ico 1 M, (S₀.filter (fun m => m + h ∈ S₀)).card := by
            refine Finset.sum_le_sum fun h hh => ?_
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro p hp
              have ⟨hP, hsub⟩ := Finset.mem_filter.mp hp
              have ⟨hpr, hlt⟩ := Finset.mem_filter.mp hP
              have ⟨hm1, hm2⟩ := Finset.mem_product.mp hpr
              rw [Finset.mem_coe, Finset.mem_filter]
              exact ⟨hm1, by rwa [show p.1 + h = p.2 by omega]⟩
            · intro p₁ h1 p₂ h2 heq
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              have l1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              have l2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
              have heq' : p₁.1 = p₂.1 := heq
              ext; exact heq'; omega
        _ ≤ ∑ _h ∈ Finset.Ico 1 M, (2 * degX F * degY F) :=
            Finset.sum_le_sum fun h hh => hshift_bound h (Finset.mem_Ico.mp hh).1
        _ = (M - 1) * (2 * degX F * degY F) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hMs_sq : (S₀.card - 1) * (S₀.card - 1) ≤ 4 * M * degX F * degY F := by
      have h1 : (S₀.card - 1) * (S₀.card - 1) ≤ S₀.card * (S₀.card - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have h2 : M - 1 ≤ M := Nat.sub_le _ _
      have h3 : 2 * Pairs.card ≤ 2 * ((M - 1) * (2 * degX F * degY F)) :=
        Nat.mul_le_mul_left 2 hPairs_le
      have h4 : 2 * ((M - 1) * (2 * degX F * degY F)) ≤ 4 * M * degX F * degY F := by
        calc 2 * ((M - 1) * (2 * degX F * degY F))
            = (M - 1) * (4 * degX F * degY F) := by ring
          _ ≤ M * (4 * degX F * degY F) := Nat.mul_le_mul_right _ h2
          _ = 4 * M * degX F * degY F := by ring
      omega
    have hMs_sqR : ((S₀.card : ℝ) - 1) ^ 2 ≤ 4 * ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) := by
      have hcast : (((S₀.card - 1) * (S₀.card - 1) : ℕ) : ℝ) ≤ ((4 * M * degX F * degY F : ℕ) : ℝ) := by
        exact_mod_cast hMs_sq
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ S₀.card), Nat.cast_one] at hcast
      push_cast at hcast; nlinarith
    have hcard1 : (1 : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S₀.card)
    have hsqrt_le : (S₀.card : ℝ) - 1 ≤ 2 * Real.sqrt ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) := by
      have hsr := Real.sqrt_le_sqrt hMs_sqR
      rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsr
      exact hsr
    linarith

/-- Master inductive zero-count bound for bivariate polynomials `F ∈ (ℚ[X])[Y]` (Lemma A1.1):
for ANY nonzero `F` with `degX F < k`:
`∑_{m < M} ord_{t=1}(specHom Q u k m F) ≤ degX F + degY F + 3 * √(M * degX F * degY F) + 2 * degX F * degY F`. -/
private lemma bivar_zero_count_bound
    {Q u : ℚ} (hQ_gt1 : 1 < |Q|) (hu_ne : u ≠ 0)
    (hindep : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → |Q| ^ a * |u| ^ b ≠ 1)
    (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    ∀ n : ℕ, ∀ F : (ℚ[X])[X], F ≠ 0 → degX F < k → degX F + degY F ≤ n →
      ((∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 : ℕ) : ℝ) ≤
        (degX F : ℝ) + (degY F : ℝ) +
          3 * Real.sqrt ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) +
          2 * (degX F : ℝ) * (degY F : ℝ) := by
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, abs_zero] at hQ_gt1; linarith
  have hQ_pow_inj : Function.Injective (fun m : ℕ => Q ^ m) := by
    intro m₁ m₂ heq
    by_contra hne
    have habs := congrArg abs heq
    rw [abs_pow, abs_pow] at habs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_right₀ hQ_gt1 hlt) habs
    · exact ne_of_gt (pow_lt_pow_right₀ hQ_gt1 hgt) habs
  have hu_pow_inj : Function.Injective (fun m : ℕ => u ^ m) := by
    intro m₁ m₂ heq
    by_contra hne
    have habs := congrArg abs heq
    rw [abs_pow, abs_pow] at habs
    have hu_pos : 0 < |u| := abs_pos.mpr hu_ne
    have hpow : |u| ^ ((m₁ : ℤ) - (m₂ : ℤ)) = 1 := by
      rw [zpow_sub₀ hu_pos.ne', zpow_natCast, zpow_natCast, habs, div_self (pow_ne_zero _ hu_pos.ne')]
    have := hindep 0 ((m₁ : ℤ) - (m₂ : ℤ)) (Or.inr (by omega))
    simp [hpow] at this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hF hdx hdeg
    by_cases hU : IsUnit F
    · obtain ⟨_, hdx0, hdy0⟩ := (isUnit_bivar_iff F).mp hU
      have h0 : ∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hF_C : F = Polynomial.C (Polynomial.C ((F.coeff 0).coeff 0)) := by
          have h1 : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdy0
          have hdeg0 : (F.coeff 0).natDegree = 0 :=
            Nat.eq_zero_of_le_zero (by have := degX_coeff_le F 0; omega)
          have h2 : F.coeff 0 = Polynomial.C ((F.coeff 0).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          conv_lhs => rw [h1, h2]
        rw [hF_C]; unfold specHom; simp
      rw [h0, Nat.cast_zero]; positivity
    · by_cases hirr : Irreducible F
      · by_cases hdy0 : degY F = 0
        · -- Case (a): `F = C f` with `f ∈ ℚ[X]` irreducible!
          have hF_C : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdy0
          set f := F.coeff 0
          have hf_ne : f ≠ 0 := fun h0 => hF (by rw [hF_C, h0, map_zero])
          have hsum_le : ∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 ≤ f.natDegree := by
            have hspec : ∀ m, (specHom Q u k m F).rootMultiplicity 1 = f.rootMultiplicity (Q ^ m) := fun m => by
              rw [hF_C, specHom_C]
              exact rootMultiplicity_comp_mul_X (pow_ne_zero m hQ_ne) hf_ne
            simp_rw [hspec]
            have himg := Finset.sum_image (s := Finset.range M) (g := fun m : ℕ => Q ^ m)
              (f := fun a => f.rootMultiplicity a) (fun m₁ _ m₂ _ h => hQ_pow_inj h)
            rw [← himg]
            exact sum_rootMultiplicity_le_natDegree hf_ne _
          have hdx_eq : degX F = f.natDegree := by rw [hF_C, degX_C]
          have hle_R : ((∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 : ℕ) : ℝ) ≤ (degX F : ℝ) := by
            rw [hdx_eq]; exact_mod_cast hsum_le
          have hnn : 0 ≤ (degY F : ℝ) + 3 * Real.sqrt ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) +
              2 * (degX F : ℝ) * (degY F : ℝ) := by positivity
          linarith
        · by_cases hdx0 : degX F = 0
          · -- Case (b): `F = g.map C` with `g ∈ ℚ[Y]` irreducible!
            set g : ℚ[X] := ∑ j ∈ F.support, Polynomial.monomial j ((F.coeff j).coeff 0)
            have hF_g : F = g.map Polynomial.C := by
              apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
              rw [Polynomial.coeff_map]
              have hdeg0 : (F.coeff j).natDegree = 0 :=
                Nat.eq_zero_of_le_zero (by have := degX_coeff_le F j; omega)
              have hcj : F.coeff j = Polynomial.C ((F.coeff j).coeff 0) :=
                Polynomial.eq_C_of_natDegree_eq_zero hdeg0
              rw [hcj]
              congr 1
              dsimp only [g]
              rw [poly_coeff_sum]
              by_cases hj : j ∈ F.support
              · rw [Finset.sum_eq_single j]
                · simp
                · intro j' _ hne; rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne.symm
                · intro hnj; exact absurd hj hnj
              · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero]
                symm
                refine Finset.sum_eq_zero fun j' hj' => by
                  rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (fun (h : j = j') => hj (h ▸ hj'))
            have hg_ne : g ≠ 0 := fun h0 => hF (by rw [hF_g, h0, Polynomial.map_zero])
            have hg_deg : g.natDegree = degY F := by
              unfold degY; rw [hF_g, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
            have hg_irr : Irreducible g := by
              refine ⟨fun hu => hU (hF_g ▸ hu.map (Polynomial.mapRingHom Polynomial.C)), fun a b hab => ?_⟩
              have h1 : F = a.map Polynomial.C * b.map Polynomial.C := by
                rw [hF_g, hab, Polynomial.map_mul]
              rcases hirr.isUnit_or_isUnit h1 with ha | hb
              · left
                have hda : (a.map Polynomial.C).natDegree = 0 := ((isUnit_bivar_iff _).mp ha).2.2
                rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at hda
                have ha_ne : a ≠ 0 := fun h0 => hg_ne (by rw [hab, h0, zero_mul])
                exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
                  isUnit_iff_ne_zero.mpr (fun h0 => ha_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hda, h0, map_zero])),
                  (Polynomial.eq_C_of_natDegree_eq_zero hda).symm⟩
              · right
                have hdb : (b.map Polynomial.C).natDegree = 0 := ((isUnit_bivar_iff _).mp hb).2.2
                rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at hdb
                have hb_ne : b ≠ 0 := fun h0 => hg_ne (by rw [hab, h0, mul_zero])
                exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
                  isUnit_iff_ne_zero.mpr (fun h0 => hb_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdb, h0, map_zero])),
                  (Polynomial.eq_C_of_natDegree_eq_zero hdb).symm⟩
            have hspec_rm : ∀ m : ℕ, (specHom Q u k m F).rootMultiplicity 1 ≤ if g.eval (u ^ m) = 0 then 1 else 0 := by
              intro m
              have hs_eq : specHom Q u k m F = g.comp (Polynomial.C (u ^ m) * Polynomial.X ^ k) := by
                rw [hF_g, specHom_map_C]
              have hs_ne : specHom Q u k m F ≠ 0 := specHom_ne_zero hQ_ne hu_ne m hF hdx
              by_cases hev : g.eval (u ^ m) = 0
              · rw [ite_eq_left hev]
                have hgd_ne : g.derivative ≠ 0 := by
                  intro h0
                  have := Polynomial.derivative_eq_zero.mp h0
                  rw [hg_deg] at this; exact hdy0 this
                have hg_cop : IsCoprime g g.derivative := by
                  refine hg_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
                  have hle := Polynomial.natDegree_le_of_dvd hdvd hgd_ne
                  have hlt := Polynomial.natDegree_derivative_lt (show g.natDegree ≠ 0 by omega)
                  omega
                have hgd_ev_ne : g.derivative.eval (u ^ m) ≠ 0 := by
                  intro h0
                  rcases hg_cop with ⟨p, q, hpq⟩
                  have h1 := congrArg (Polynomial.eval (u ^ m)) hpq
                  simp [hev, h0] at h1
                have hderiv_ev : (specHom Q u k m F).derivative.eval 1 ≠ 0 := by
                  rw [hs_eq, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
                    Polynomial.derivative_C_mul_X_pow]
                  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                    one_pow, mul_one]
                  exact mul_ne_zero (mul_ne_zero (pow_ne_zero m hu_ne) (Nat.cast_ne_zero.mpr (by omega))) hgd_ev_ne
                by_contra hgt1
                have h1le : 1 ≤ (specHom Q u k m F).derivative.rootMultiplicity 1 :=
                  le_trans (by omega) (rootMultiplicity_deriv_sub_one hs_ne 1)
                have hroot_d : (specHom Q u k m F).derivative.IsRoot 1 := by
                  by_cases hdz : (specHom Q u k m F).derivative = 0
                  · simp [hdz]
                  · exact (Polynomial.rootMultiplicity_pos'.mp (by omega : 0 < (specHom Q u k m F).derivative.rootMultiplicity 1)).2
                exact hderiv_ev hroot_d
              · rw [ite_eq_right hev]
                have hnr : ¬ (specHom Q u k m F).IsRoot 1 := by
                  rw [Polynomial.IsRoot, hs_eq, Polynomial.eval_comp]
                  simpa using hev
                exact Nat.le_of_eq (Polynomial.rootMultiplicity_eq_zero hnr)
            have hsum_le : ∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 ≤ g.natDegree := by
              calc ∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1
                  ≤ ∑ m ∈ Finset.range M, if g.eval (u ^ m) = 0 then 1 else 0 := Finset.sum_le_sum fun m _ => hspec_rm m
                _ = ((Finset.range M).filter (fun m => g.eval (u ^ m) = 0)).card := by
                    rw [Finset.sum_boole, Nat.cast_id]
                _ = (((Finset.range M).filter (fun m => g.eval (u ^ m) = 0)).image (fun m => u ^ m)).card :=
                    (Finset.card_image_of_injective _ hu_pow_inj).symm
                _ ≤ g.roots.toFinset.card := Finset.card_le_card fun a ha => by
                    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
                    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne]
                    exact (Finset.mem_filter.mp hm).2
                _ ≤ g.roots.card := Multiset.toFinset_card_le _
                _ ≤ g.natDegree := Polynomial.card_roots' g
            have hle_R : ((∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 : ℕ) : ℝ) ≤ (degY F : ℝ) := by
              rw [← hg_deg]; exact_mod_cast hsum_le
            have hnn : 0 ≤ (degX F : ℝ) + 3 * Real.sqrt ((M : ℝ) * (degX F : ℝ) * (degY F : ℝ)) +
                2 * (degX F : ℝ) * (degY F : ℝ) := by positivity
            linarith
          · -- Case (c): `degX F ≥ 1` AND `degY F ≥ 1`!
            have hdx1 : 1 ≤ degX F := by omega
            have hdy1 : 1 ≤ degY F := by omega
            have hhigh := bivar_case_c_high_mult_le (M := M) hQ_ne hu_ne hQ_pow_inj hk hirr hdx hdx1 hdy1
            have hsimp := bivar_case_c_simple_zeros_le hQ_ne hu_ne hQ_pow_inj hindep hM hirr hdx hdx1 hdy1
            set S₀ : Finset ℕ := (Finset.range M).filter (fun m => 1 ≤ (specHom Q u k m F).rootMultiplicity 1)
            have htot_nat : ∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 ≤
                S₀.card + ∑ m ∈ Finset.range M, ((specHom Q u k m F).rootMultiplicity 1 - 1) := by
              have hS0 : S₀.card = ∑ m ∈ Finset.range M, if 1 ≤ (specHom Q u k m F).rootMultiplicity 1 then 1 else 0 := by
                rw [Finset.sum_boole, Nat.cast_id]
              rw [hS0, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun m _ => by split_ifs <;> omega
            have htot_R : ((∑ m ∈ Finset.range M, (specHom Q u k m F).rootMultiplicity 1 : ℕ) : ℝ) ≤
                (S₀.card : ℝ) + ((∑ m ∈ Finset.range M, ((specHom Q u k m F).rootMultiplicity 1 - 1) : ℕ) : ℝ) := by
              exact_mod_cast htot_nat
            have hhigh_R : ((∑ m ∈ Finset.range M, ((specHom Q u k m F).rootMultiplicity 1 - 1) : ℕ) : ℝ) ≤
                2 * (degX F : ℝ) * (degY F : ℝ) := by exact_mod_cast hhigh
            have hxy_nn : 0 ≤ (degX F : ℝ) + (degY F : ℝ) := by positivity
            linarith
      · -- Reducible `F`: factor `F = G * H` and apply strong induction!
        have hnot_irr : ∃ G H : (ℚ[X])[X], F = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H := by
          rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hU
        obtain ⟨G, H, rfl, hGU, hHU⟩ := hnot_irr
        have hG_ne : G ≠ 0 := fun h0 => hF (by rw [h0, zero_mul])
        have hH_ne : H ≠ 0 := fun h0 => hF (by rw [h0, mul_zero])
        have hG_pos : 1 ≤ degX G + degY G := by
          by_contra h0; exact hGU ((isUnit_bivar_iff G).mpr ⟨hG_ne, by omega, by omega⟩)
        have hH_pos : 1 ≤ degX H + degY H := by
          by_contra h0; exact hHU ((isUnit_bivar_iff H).mpr ⟨hH_ne, by omega, by omega⟩)
        have hdx_eq : degX (G * H) = degX G + degX H := degX_mul hG_ne hH_ne
        have hdy_eq : degY (G * H) = degY G + degY H := degY_mul hG_ne hH_ne
        have ihG := ih (degX G + degY G) (by omega) G hG_ne (by omega) le_rfl
        have ihH := ih (degX H + degY H) (by omega) H hH_ne (by omega) le_rfl
        have hsum_add : ∑ m ∈ Finset.range M, (specHom Q u k m (G * H)).rootMultiplicity 1 =
            (∑ m ∈ Finset.range M, (specHom Q u k m G).rootMultiplicity 1) +
            (∑ m ∈ Finset.range M, (specHom Q u k m H).rootMultiplicity 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero
            (specHom_ne_zero hQ_ne hu_ne m hG_ne (by omega))
            (specHom_ne_zero hQ_ne hu_ne m hH_ne (by omega)))]
        have hcs : Real.sqrt ((M : ℝ) * (degX G : ℝ) * (degY G : ℝ)) +
            Real.sqrt ((M : ℝ) * (degX H : ℝ) * (degY H : ℝ)) ≤
            Real.sqrt ((M : ℝ) * ((degX G : ℝ) + (degX H : ℝ)) * ((degY G : ℝ) + (degY H : ℝ))) := by
          set a := (degX G : ℝ); set b := (degX H : ℝ)
          set c := (degY G : ℝ); set d := (degY H : ℝ)
          have ha : 0 ≤ a := Nat.cast_nonneg _; have hb : 0 ≤ b := Nat.cast_nonneg _
          have hc : 0 ≤ c := Nat.cast_nonneg _; have hd : 0 ≤ d := Nat.cast_nonneg _
          have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
          have hsq : (Real.sqrt ((M : ℝ) * a * c) + Real.sqrt ((M : ℝ) * b * d)) ^ 2 ≤
              (M : ℝ) * (a + b) * (c + d) := by
            have h1 : (Real.sqrt ((M : ℝ) * a * c)) ^ 2 = (M : ℝ) * a * c := Real.sq_sqrt (by positivity)
            have h2 : (Real.sqrt ((M : ℝ) * b * d)) ^ 2 = (M : ℝ) * b * d := Real.sq_sqrt (by positivity)
            have hcross : 2 * (Real.sqrt ((M : ℝ) * a * c) * Real.sqrt ((M : ℝ) * b * d)) ≤
                (M : ℝ) * a * d + (M : ℝ) * b * c := by
              have hprod : Real.sqrt ((M : ℝ) * a * c) * Real.sqrt ((M : ℝ) * b * d) =
                  Real.sqrt ((M : ℝ) * a * d * ((M : ℝ) * b * c)) := by
                rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
              rw [hprod]
              have hxy : (2 * Real.sqrt ((M : ℝ) * a * d * ((M : ℝ) * b * c))) ^ 2 ≤
                  ((M : ℝ) * a * d + (M : ℝ) * b * c) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]
                nlinarith [sq_nonneg ((M : ℝ) * a * d - (M : ℝ) * b * c)]
              nlinarith [Real.sqrt_nonneg ((M : ℝ) * a * d * ((M : ℝ) * b * c)),
                show 0 ≤ (M : ℝ) * a * d + (M : ℝ) * b * c by positivity]
            nlinarith
          have hsr := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at hsr
        have hprod_sup : (degX G : ℝ) * (degY G : ℝ) + (degX H : ℝ) * (degY H : ℝ) ≤
            ((degX G : ℝ) + (degX H : ℝ)) * ((degY G : ℝ) + (degY H : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ (degX G : ℝ) * (degY H : ℝ) by positivity,
            show (0 : ℝ) ≤ (degX H : ℝ) * (degY G : ℝ) by positivity]
        rw [hsum_add, Nat.cast_add, hdx_eq, hdy_eq, Nat.cast_add, Nat.cast_add]
        linarith

/-- **Pillar 1, Theorem 1 (`theorem_sylvester_resultant_zero_lemma_2var`).**
Elementary Sylvester-resultant zero lemma in `ℚ[X][Y]` (Wave 275D Lemma A1.1):
Whenever `Q ≥ 2`, `p, q ≠ 0` have `Q` and `|p / q|` multiplicatively independent in `ℚˣ`,
`2 ≤ L₁`, `2 ≤ L₂`, `L₁ ≤ k`, `M ≤ L₁ * L₂`, and `6 * (L₁ * L₂) ≤ T * M`, the rectangular
pure-integer interpolation matrix `interpMatrixInt Q p q L₁ L₂ T M k` has full row rank
`D = L₁ * L₂`, hence admits a `(L₁ * L₂)`-column square integer submatrix with nonzero
determinant! -/
theorem theorem_sylvester_resultant_zero_lemma_2var
    (Q p q : ℤ) (L₁ L₂ T M k : ℕ)
    (hQ : 2 ≤ Q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hindep : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → |(Q : ℚ)| ^ a * |(p : ℚ) / (q : ℚ)| ^ b ≠ 1)
    (hL1 : 2 ≤ L₁) (hL2 : 2 ≤ L₂) (hL1k : L₁ ≤ k) (hMD : M ≤ L₁ * L₂)
    (hTM : 6 * (L₁ * L₂) ≤ T * M) :
    ∃ col : Fin L₁ × Fin L₂ → Fin T × Fin M,
      (Matrix.of fun i j => interpMatrixInt Q p q L₁ L₂ T M k i (col j)).det ≠ 0 := by
  set u : ℚ := (p : ℚ) / (q : ℚ)
  have hQ_gt1 : (1 : ℚ) < |(Q : ℚ)| := by
    have h1 : (2 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
    rw [abs_of_pos (by linarith)]; linarith
  have hQ_ne : (Q : ℚ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hu_ne : u ≠ 0 := div_ne_zero (by exact_mod_cast hp) hq_ne
  have hM1 : 1 ≤ M := by
    by_contra h0; have hm0 : M = 0 := by omega
    rw [hm0, mul_zero] at hTM; nlinarith
  let A_row : (Fin L₁ × Fin L₂) → (Fin T × Fin M → ℚ) := fun i j => interpMatrixRat Q p q L₁ L₂ T M k i j
  have hrows_li : LinearIndependent ℚ A_row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot0
    push Not at hnot0
    let P : (ℚ[X])[X] := ∑ i : Fin L₁ × Fin L₂,
      Polynomial.C (Polynomial.monomial i.1.val (c i)) * Polynomial.X ^ i.2.val
    have hP_coeff : ∀ i₁ i₂ : ℕ, (P.coeff i₂).coeff i₁ =
        if h : i₁ < L₁ ∧ i₂ < L₂ then c (⟨i₁, h.1⟩, ⟨i₂, h.2⟩) else 0 := by
      intro i₁ i₂
      dsimp only [P]
      simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
      by_cases h : i₁ < L₁ ∧ i₂ < L₂
      · rw [dite_eq_left h, Finset.sum_eq_single (⟨i₁, h.1⟩, ⟨i₂, h.2⟩)]
        · simp
        · intro idx _ hne
          by_cases h2 : i₂ = idx.2.val
          · rw [ite_eq_left h2, Polynomial.coeff_monomial]
            exact Finsupp.single_eq_of_ne (fun (h1 : i₁ = idx.1.val) => hne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
          · rw [ite_eq_right h2, Polynomial.coeff_zero]
        · intro hni; exact absurd (Finset.mem_univ _) hni
      · rw [dite_eq_right h]
        refine Finset.sum_eq_zero fun idx _ => ?_
        by_cases h2 : i₂ = idx.2.val
        · rw [ite_eq_left h2, Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne (fun (h1 : i₁ = idx.1.val) => h ⟨h1.symm ▸ idx.1.isLt, h2.symm ▸ idx.2.isLt⟩)
        · rw [ite_eq_right h2, Polynomial.coeff_zero]
    have hP_ne : P ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hnot0
      intro h0
      have h1 := hP_coeff i₀.1.val i₀.2.val
      rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero, dite_eq_left ⟨i₀.1.isLt, i₀.2.isLt⟩] at h1
      exact hi₀ h1.symm
    have hdegX_P : degX P ≤ L₁ - 1 := by
      rw [degX_le_iff]; intro j
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro i hi
      rw [hP_coeff, dite_eq_right (by omega)]
    have hdegY_P : degY P ≤ L₂ - 1 := by
      unfold degY; rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
      ext i; rw [hP_coeff, dite_eq_right (by omega), Polynomial.coeff_zero]
    have hrm_ge : ∀ m ∈ Finset.range M, T ≤ (specHom (Q : ℚ) u k m P).rootMultiplicity 1 := by
      intro m hm
      have hmM : m < M := Finset.mem_range.mp hm
      have hdvd : (Polynomial.X - Polynomial.C 1) ^ T ∣ specHom (Q : ℚ) u k m P := by
        apply hasseDeriv_zero_imp_pow_dvd
        intro τ hτ
        have hzero_j := congrFun hc (⟨τ, hτ⟩, ⟨m, hmM⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A_row] at hzero_j
        dsimp only [P]
        rw [map_sum, map_sum, poly_eval_sum]
        have hterm : ∀ i : Fin L₁ × Fin L₂,
            (Polynomial.hasseDeriv τ (specHom (Q : ℚ) u k m
              (Polynomial.C (Polynomial.monomial i.1.val (c i)) * Polynomial.X ^ i.2.val))).eval 1 =
            c i * interpMatrixRat Q p q L₁ L₂ T M k i (⟨τ, hτ⟩, ⟨m, hmM⟩) := by
          intro i
          rw [specHom_C_monomial, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial,
            Polynomial.eval_monomial, one_pow, mul_one]
          unfold interpMatrixRat; dsimp only [u]; ring
        simp_rw [hterm]
        exact hzero_j
      exact (Polynomial.le_rootMultiplicity_iff (specHom_ne_zero hQ_ne hu_ne m hP_ne (by omega))).mpr hdvd
    have hsum_lo : ((T * M : ℕ) : ℝ) ≤ ((∑ m ∈ Finset.range M, (specHom (Q : ℚ) u k m P).rootMultiplicity 1 : ℕ) : ℝ) := by
      have h1 : T * M ≤ ∑ m ∈ Finset.range M, (specHom (Q : ℚ) u k m P).rootMultiplicity 1 := by
        calc T * M = M * T := mul_comm T M
          _ = ∑ _m ∈ Finset.range M, T := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ ∑ m ∈ Finset.range M, (specHom (Q : ℚ) u k m P).rootMultiplicity 1 := Finset.sum_le_sum hrm_ge
      exact_mod_cast h1
    have hsum_hi := bivar_zero_count_bound hQ_gt1 hu_ne hindep k M (by omega) hM1 (degX P + degY P) P hP_ne (by omega) le_rfl
    have hdx_lt : (degX P : ℝ) ≤ (L₁ : ℝ) - 1 := by
      have : ((degX P : ℕ) : ℝ) ≤ ((L₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hdegX_P
      rwa [Nat.cast_sub (by omega : 1 ≤ L₁), Nat.cast_one] at this
    have hdy_lt : (degY P : ℝ) ≤ (L₂ : ℝ) - 1 := by
      have : ((degY P : ℕ) : ℝ) ≤ ((L₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hdegY_P
      rwa [Nat.cast_sub (by omega : 1 ≤ L₂), Nat.cast_one] at this
    have hL1R : (2 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL1
    have hL2R : (2 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL2
    have hMR : (M : ℝ) ≤ (L₁ : ℝ) * (L₂ : ℝ) := by exact_mod_cast hMD
    have hdx_nn : 0 ≤ (degX P : ℝ) := Nat.cast_nonneg _
    have hdy_nn : 0 ≤ (degY P : ℝ) := Nat.cast_nonneg _
    have hprod_lt : (degX P : ℝ) * (degY P : ℝ) < (L₁ : ℝ) * (L₂ : ℝ) := by nlinarith
    have hsqrt_lt : Real.sqrt ((M : ℝ) * (degX P : ℝ) * (degY P : ℝ)) < (L₁ : ℝ) * (L₂ : ℝ) := by
      have h1 : (M : ℝ) * (degX P : ℝ) * (degY P : ℝ) < ((L₁ : ℝ) * (L₂ : ℝ)) ^ 2 := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        nlinarith
      calc Real.sqrt ((M : ℝ) * (degX P : ℝ) * (degY P : ℝ))
          < Real.sqrt (((L₁ : ℝ) * (L₂ : ℝ)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
        _ = (L₁ : ℝ) * (L₂ : ℝ) := Real.sqrt_sq (by positivity)
    have hsum_strict : (degX P : ℝ) + (degY P : ℝ) +
        3 * Real.sqrt ((M : ℝ) * (degX P : ℝ) * (degY P : ℝ)) +
        2 * (degX P : ℝ) * (degY P : ℝ) < 6 * ((L₁ : ℝ) * (L₂ : ℝ)) := by nlinarith
    have hTM_R : 6 * ((L₁ : ℝ) * (L₂ : ℝ)) ≤ ((T * M : ℕ) : ℝ) := by exact_mod_cast hTM
    linarith
  -- Step 2: Column space spans `Fin L₁ × Fin L₂ → ℚ`, extract `D = L₁ * L₂` independent columns!
  set A_rat := interpMatrixRat Q p q L₁ L₂ T M k
  set colSpace : Submodule ℚ (Fin L₁ × Fin L₂ → ℚ) := Submodule.span ℚ (Set.range (fun j => fun i => A_rat i j))
  have hcol_span : colSpace = ⊤ := by
    by_contra hne_top
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := colSpace.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne_top)
    let c : Fin L₁ × Fin L₂ → ℚ := fun i => φ (Pi.single i 1)
    have hc_sum : ∑ i : Fin L₁ × Fin L₂, c i • A_row i = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A_row]
      have hcol_mem : (fun i => A_rat i j) ∈ colSpace := Submodule.subset_span ⟨j, rfl⟩
      have hφ_col : φ (fun i => A_rat i j) = 0 := hφ_zero hcol_mem
      have hdecomp : (fun i => A_rat i j) = ∑ i : Fin L₁ × Fin L₂, A_rat i j • Pi.single i (1 : ℚ) := by
        ext i'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hφ_col
      simp only [map_smul, smul_eq_mul] at hφ_col
      simpa only [c, mul_comm] using hφ_col
    have hc_all0 := (Fintype.linearIndependent_iff.mp hrows_li) c hc_sum
    apply hφ_ne
    apply LinearMap.ext; intro v
    have hv : v = ∑ i : Fin L₁ × Fin L₂, v i • Pi.single i (1 : ℚ) := by
      ext i'; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [show φ (Pi.single i 1) = c i from rfl, hc_all0 i, mul_zero]
  obtain ⟨s, hs_sub, hs_span_eq, hs_li⟩ := exists_linearIndependent ℚ (Set.range (fun j => fun i => A_rat i j))
  have : Finite s := Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range _) hs_sub)
  have : Fintype s := Fintype.ofFinite s
  have hs_span : Submodule.span ℚ (Set.range (Subtype.val : s → (Fin L₁ × Fin L₂ → ℚ))) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span_eq]
    exact hcol_span
  let b : Module.Basis s ℚ (Fin L₁ × Fin L₂ → ℚ) := Module.Basis.mk hs_li (le_of_eq hs_span.symm)
  have hcard_s : Fintype.card s = Fintype.card (Fin L₁ × Fin L₂) := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e : (Fin L₁ × Fin L₂) ≃ s := (Fintype.equivOfCardEq hcard_s).symm
  let col : Fin L₁ × Fin L₂ → Fin T × Fin M := fun j => Classical.choose (hs_sub (e j).2)
  have hcol_spec : ∀ j : Fin L₁ × Fin L₂, (fun i => A_rat i (col j)) = (e j).1 :=
    fun j => Classical.choose_spec (hs_sub (e j).2)
  have hrat_det_ne : (Matrix.of fun i j => A_rat i (col j)).det ≠ 0 := by
    have hcols_li : LinearIndependent ℚ (fun j => fun i => A_rat i (col j)) := by
      have h1 : (fun j => fun i => A_rat i (col j)) = (fun j => b (e j)) := by
        ext j i
        have hb : b (e j) = (e j).1 := by simp [b]
        rw [hb]; exact congrFun (hcol_spec j) i
      rw [h1]
      exact b.linearIndependent.comp e e.injective
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : ∑ j : Fin L₁ × Fin L₂, v j • (fun i => A_rat i (col j)) = 0 := by
      ext i
      have h1 := congrFun hv_mul i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa only [mul_comm] using h1
    have hv0 := (Fintype.linearIndependent_iff.mp hcols_li) v hcomb
    exact hv_ne (funext hv0)
  refine ⟨col, ?_⟩
  intro hint_det0
  have hcast_det0 : ((Matrix.of fun i j => interpMatrixInt Q p q L₁ L₂ T M k i (col j)).map (Int.castRingHom ℚ)).det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j => interpMatrixInt Q p q L₁ L₂ T M k i (col j))).det = 0
    rw [← RingHom.map_det, hint_det0, map_zero]
  have hcol_scale : (Matrix.of fun i j => interpMatrixInt Q p q L₁ L₂ T M k i (col j)).map (Int.castRingHom ℚ) =
      (Matrix.of fun i j => A_rat i (col j)) *
        Matrix.diagonal (fun j => (q : ℚ) ^ ((L₂ - 1) * (col j).2.val)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Matrix.mul_diagonal,
      interpMatrixInt, A_rat, interpMatrixRat]
    push_cast
    rw [div_pow, div_eq_mul_inv]
    have hsub : i.2.val * (col j).2.val + (L₂ - 1 - i.2.val) * (col j).2.val = (L₂ - 1) * (col j).2.val := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega)]
    have hq_cancel : ((q : ℚ) ^ (i.2.val * (col j).2.val))⁻¹ * (q : ℚ) ^ ((L₂ - 1) * (col j).2.val) =
        (q : ℚ) ^ ((L₂ - 1 - i.2.val) * (col j).2.val) := by
      rw [← hsub, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq_ne), one_mul]
    calc (((i.1.val + i.2.val * k).choose (col j).1.val : ℕ) : ℚ) * (Q : ℚ) ^ (i.1.val * (col j).2.val) *
            (p : ℚ) ^ (i.2.val * (col j).2.val) * (q : ℚ) ^ ((L₂ - 1 - i.2.val) * (col j).2.val)
        = (((i.1.val + i.2.val * k).choose (col j).1.val : ℕ) : ℚ) * (Q : ℚ) ^ (i.1.val * (col j).2.val) *
            (p : ℚ) ^ (i.2.val * (col j).2.val) *
            (((q : ℚ) ^ (i.2.val * (col j).2.val))⁻¹ * (q : ℚ) ^ ((L₂ - 1) * (col j).2.val)) := by rw [hq_cancel]
      _ = _ := by ring
  rw [hcol_scale, Matrix.det_mul, Matrix.det_diagonal] at hcast_det0
  have hdiag_ne : ∏ j : Fin L₁ × Fin L₂, (q : ℚ) ^ ((L₂ - 1) * (col j).2.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ hq_ne
  exact hrat_det_ne ((mul_eq_zero.mp hcast_det0).resolve_right hdiag_ne)

/-! ### Part 1B: 10-Line Pure-Integer Multilinear Binomial Divisibility (Lemma A1.2) -/

/-- Columnwise multilinearity of `det(A + B)` over `S ∈ Finset.univ.powerset`. -/
private lemma det_add_cols_eq_sum_powerset {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] (A B : Matrix n n R) :
    (A + B).det = ∑ S : Finset n, (Matrix.of fun i j => if j ∈ S then B i j else A i j).det := by
  simp only [Matrix.det_apply, Matrix.add_apply, Matrix.of_apply]
  have hexp : ∀ σ : Equiv.Perm n,
      ∏ j : n, (A (σ j) j + B (σ j) j) =
      ∑ S : Finset n, ∏ j : n, (if j ∈ S then B (σ j) j else A (σ j) j) := by
    intro σ
    have hcomm : ∀ j : n, A (σ j) j + B (σ j) j = B (σ j) j + A (σ j) j := fun j => add_comm _ _
    simp_rw [hcomm]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
    have h1 : Finset.univ.filter (fun j : n => j ∈ S) = S := by ext j; simp
    have h2 : Finset.univ.filter (fun j : n => j ∉ S) = Finset.univ \ S := by ext j; simp
    rw [h1, h2]
    have hleft : ∏ j ∈ S, (if j ∈ S then B (σ j) j else A (σ j) j) = ∏ j ∈ S, B (σ j) j :=
      Finset.prod_congr rfl fun j hj => ite_eq_left hj
    have hright : ∏ j ∈ Finset.univ \ S, (if j ∈ S then B (σ j) j else A (σ j) j) =
        ∏ j ∈ Finset.univ \ S, A (σ j) j :=
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_sdiff.mp hj).2
    rw [hleft, hright]
  simp_rw [hexp, Finset.smul_sum]
  exact Finset.sum_comm

/-- Columnwise finite-sum expansion of `det` on a subset `U ⊆ Finset.univ` of columns. -/
private lemma det_sum_cols_on {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] (U : Finset n) (K : ℕ)
    (C : Matrix n n R) (F : n → Fin K → n → R)
    (hU : ∀ i, ∀ j ∈ U, C i j = ∑ ν : Fin K, F j ν i) :
    C.det = ∑ φ : U → Fin K,
      (Matrix.of fun i j => if hj : j ∈ U then F j (φ ⟨j, hj⟩) i else C i j).det := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  have hexp : ∀ σ : Equiv.Perm n,
      ∏ j : n, C (σ j) j =
      ∑ φ : U → Fin K, ∏ j : n, (if hj : j ∈ U then F j (φ ⟨j, hj⟩) (σ j) else C (σ j) j) := by
    intro σ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ U)]
    have h1 : Finset.univ.filter (fun j : n => j ∈ U) = U := by ext j; simp
    rw [h1]
    have hU_prod : ∏ j ∈ U, C (σ j) j = ∏ j : U, ∑ ν : Fin K, F j.1 ν (σ j.1) := by
      rw [← Finset.prod_attach U (fun j => C (σ j) j)]
      exact Finset.prod_congr rfl fun j _ => hU (σ j.1) j.1 j.2
    rw [hU_prod, Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ => ?_
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ U), h1]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Finset.prod_attach U]
      exact Finset.prod_congr rfl fun j _ => by simp [j.2]
    · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  simp_rw [hexp, Finset.smul_sum]
  exact Finset.sum_comm

/-- Sorting-free polynomial-degree linear dependence: if the columns `j ∈ U` of an integer
matrix `W` are evaluations of polynomials `P j ∈ ℚ[X]` at points `N i` with
`∑_{j ∈ U} natDegree (P j) < U.card * (U.card - 1) / 2`, then `W.det = 0`! -/
private lemma det_eq_zero_of_poly_cols_deg_sum_lt {n : Type*} [DecidableEq n] [Fintype n]
    (W : Matrix n n ℤ) (U : Finset n) (N : n → ℚ) (P : n → ℚ[X])
    (hcol : ∀ i, ∀ j ∈ U, (W i j : ℚ) = (P j).eval (N i))
    (hdeg : ∑ j ∈ U, (P j).natDegree < U.card * (U.card - 1) / 2) :
    W.det = 0 := by
  set x := U.card
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d < x ∧ d < (U.filter (fun j => (P j).natDegree < d)).card := by
    by_contra hall; push Not at hall
    have hge_each : ∀ d ∈ Finset.Ico 1 x, x - d ≤ (U.filter (fun j => d ≤ (P j).natDegree)).card := by
      intro d hd
      have ⟨hd1, hdx⟩ := Finset.mem_Ico.mp hd
      have hle_d := hall d hd1 hdx
      have htot := Finset.card_filter_add_card_filter_not (s := U) (p := fun j => (P j).natDegree < d)
      have hfilt : U.filter (fun j => ¬ (P j).natDegree < d) = U.filter (fun j => d ≤ (P j).natDegree) := by
        ext j; simp [not_lt]
      rw [hfilt] at htot; omega
    have hsum_tri : x * (x - 1) / 2 ≤ ∑ d ∈ Finset.Ico 1 x, (x - d) := by
      have hbij : ∑ d ∈ Finset.Ico 1 x, (x - d) = ∑ k ∈ Finset.range x, k := by
        cases hx : x with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ']
          simp only [add_zero]
          refine Finset.sum_bij (fun d _ => m - d) ?_ ?_ ?_ ?_
          · intro d hd; have ⟨h1, h2⟩ := Finset.mem_Ico.mp hd; exact Finset.mem_range.mpr (by omega)
          · intro d₁ h1 d₂ h2 heq
            have ⟨a1, b1⟩ := Finset.mem_Ico.mp h1; have ⟨a2, b2⟩ := Finset.mem_Ico.mp h2; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨m - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro d hd; have ⟨a1, b1⟩ := Finset.mem_Ico.mp hd; omega
      rw [hbij, Finset.sum_range_id]
    have hsum_deg : ∑ d ∈ Finset.Ico 1 x, (U.filter (fun j => d ≤ (P j).natDegree)).card ≤
        ∑ j ∈ U, (P j).natDegree := by
      have h1 : ∑ d ∈ Finset.Ico 1 x, (U.filter (fun j => d ≤ (P j).natDegree)).card =
          ∑ j ∈ U, ((Finset.Ico 1 x).filter (fun d => d ≤ (P j).natDegree)).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ((Finset.Ico 1 x).filter (fun d => d ≤ (P j).natDegree)).card
          ≤ (Finset.Icc 1 (P j).natDegree).card :=
            Finset.card_le_card fun d hd => by
              have ⟨hI, hle⟩ := Finset.mem_filter.mp hd
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hI).1, hle⟩
        _ = (P j).natDegree := by rw [Nat.card_Icc]; omega
    have hge_all := le_trans hsum_tri (le_trans (Finset.sum_le_sum hge_each) hsum_deg)
    omega
  obtain ⟨d, hd1, _, hd_lt⟩ := hex_d
  set V := U.filter (fun j => (P j).natDegree < d)
  let coeffVec : V → (Fin d → ℚ) := fun j k => (P j.1).coeff k.val
  have hnot_li : ¬ LinearIndependent ℚ coeffVec := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, j₀, hj₀⟩ := hnot_li
  let v : n → ℚ := fun j => if hj : j ∈ V then c ⟨j, hj⟩ else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 j₀.1
    simp [v, j₀.2] at this
    exact hj₀ this
  have hv_mul : (W.map (Int.castRingHom ℚ)).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply]
    have hsum_V : ∑ j : n, (W i j : ℚ) * v j = ∑ j : V, (P j.1).eval (N i) * c j := by
      calc ∑ j : n, (W i j : ℚ) * v j
          = ∑ j ∈ V, (W i j : ℚ) * v j := by
            rw [← Finset.sum_subset (Finset.subset_univ V)]
            intro j _ hjV; simp [v, hjV]
        _ = ∑ j : V, (W i j.1 : ℚ) * v j.1 := (Finset.sum_attach V _).symm
        _ = ∑ j : V, (P j.1).eval (N i) * c j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hjU : j.1 ∈ U := (Finset.mem_filter.mp j.2).1
            rw [hcol i j.1 hjU]; simp [v, j.2]
    rw [hsum_V]
    have hpoly_zero : ∑ j : V, c j • P j.1 = 0 := by
      ext k
      rw [poly_coeff_sum, Polynomial.coeff_zero]
      by_cases hk : k < d
      · have h1 := congrFun hc_sum ⟨k, hk⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coeffVec] at h1
        simpa [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using h1
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hlt : (P j.1).natDegree < d := (Finset.mem_filter.mp j.2).2
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.natDegree_smul_le (c j) (P j.1)) (by omega))]
    have hev0 := congrArg (Polynomial.eval (N i)) hpoly_zero
    rw [poly_eval_sum, Polynomial.eval_zero] at hev0
    simpa only [Polynomial.eval_smul, smul_eq_mul, mul_comm] using hev0
  have hdetQ : ((Int.castRingHom ℚ).mapMatrix W).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩
  rw [← RingHom.map_det] at hdetQ
  exact Int.cast_eq_zero.mp hdetQ

/-- Rational polynomial `choosePoly τ ∈ ℚ[X]` evaluating to `(N.choose τ : ℚ)` at every `N : ℕ`. -/
private noncomputable def choosePoly (τ : ℕ) : ℚ[X] :=
  Polynomial.C ((τ.factorial : ℚ)⁻¹) * descPochhammer ℚ τ

private lemma choosePoly_eval_nat (τ N : ℕ) :
    (choosePoly τ).eval (N : ℚ) = (N.choose τ : ℚ) := by
  unfold choosePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  have hfac : (τ.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero τ)
  have hch : (N.descFactorial τ : ℚ) = (τ.factorial : ℚ) * (N.choose τ : ℚ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N τ)
  rw [hch, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private lemma choosePoly_natDegree_le (τ : ℕ) : (choosePoly τ).natDegree ≤ τ := by
  unfold choosePoly
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add, descPochhammer_natDegree]

/-- **Pillar 1, Theorem 2 (`theorem_pure_integer_multilinear_v2_det_bound`).**
10-line pure-integer multilinear binomial divisibility (Wave 275D Lemma A1.2):
For ANY `Q = 1 + 8 * t`, `p, q : ℤ`, `L₁, L₂, T, M, k, V : ℕ` with `D := L₁ * L₂`, `1 ≤ T`,
`4 * T ≤ D`, `3 * D ≤ V`, `(2 : ℤ) ^ V ∣ (p - q * Q ^ k)`, and ANY `D`-column selection
`col : Fin L₁ × Fin L₂ → Fin T × Fin M`:
`(2 : ℤ) ^ (3 * D * (D + 1 - 2 * T) / 2) ∣ det(M̃_J)`! -/
theorem theorem_pure_integer_multilinear_v2_det_bound
    (t p q : ℤ) (L₁ L₂ T M k V : ℕ)
    (hT1 : 1 ≤ T) (h4T : 4 * T ≤ L₁ * L₂) (h3DV : 3 * (L₁ * L₂) ≤ V)
    (hdvdV : (2 : ℤ) ^ V ∣ (p - q * (1 + 8 * t) ^ k))
    (col : Fin L₁ × Fin L₂ → Fin T × Fin M) :
    (2 : ℤ) ^ (3 * (L₁ * L₂) * (L₁ * L₂ + 1 - 2 * T) / 2) ∣
      (Matrix.of fun i j => interpMatrixInt (1 + 8 * t) p q L₁ L₂ T M k i (col j)).det := by
  set Q : ℤ := 1 + 8 * t
  set D : ℕ := L₁ * L₂
  set ε : ℤ := p - q * Q ^ k
  set M_sub : Matrix (Fin L₁ × Fin L₂) (Fin L₁ × Fin L₂) ℤ :=
    Matrix.of fun i j => interpMatrixInt Q p q L₁ L₂ T M k i (col j)
  let A : Matrix (Fin L₁ × Fin L₂) (Fin L₁ × Fin L₂) ℤ :=
    Matrix.of fun i j =>
      (((i.1.val + i.2.val * k).choose (col j).1.val : ℕ) : ℤ) *
        q ^ ((L₂ - 1) * (col j).2.val) * Q ^ ((i.1.val + i.2.val * k) * (col j).2.val)
  let B : Matrix (Fin L₁ × Fin L₂) (Fin L₁ × Fin L₂) ℤ :=
    Matrix.of fun i j =>
      (((i.1.val + i.2.val * k).choose (col j).1.val : ℕ) : ℤ) *
        Q ^ (i.1.val * (col j).2.val) * q ^ ((L₂ - 1 - i.2.val) * (col j).2.val) *
        ∑ r ∈ Finset.range (i.2.val * (col j).2.val),
          (((i.2.val * (col j).2.val).choose (r + 1) : ℕ) : ℤ) *
            (q * Q ^ k) ^ (i.2.val * (col j).2.val - (r + 1)) * ε ^ r
  have hM_eq : M_sub = A + ε • B := by
    ext i j
    simp only [M_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A, B, Matrix.of_apply,
      interpMatrixInt]
    have hp_eq : p = q * Q ^ k + ε := by dsimp [ε]; ring
    have hbin : p ^ (i.2.val * (col j).2.val) = (q * Q ^ k) ^ (i.2.val * (col j).2.val) +
        ε * ∑ r ∈ Finset.range (i.2.val * (col j).2.val),
          (((i.2.val * (col j).2.val).choose (r + 1) : ℕ) : ℤ) *
            (q * Q ^ k) ^ (i.2.val * (col j).2.val - (r + 1)) * ε ^ r := by
      set e := i.2.val * (col j).2.val
      rw [hp_eq, add_comm (q * Q ^ k) ε, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, Nat.sub_zero]
      rw [add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']; ring
    rw [hbin, mul_pow, ← pow_mul]
    have hsub : i.2.val * (col j).2.val + (L₂ - 1 - i.2.val) * (col j).2.val = (L₂ - 1) * (col j).2.val := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega)]
    have hexpQ : (i.1.val + i.2.val * k) * (col j).2.val = i.1.val * (col j).2.val + k * (i.2.val * (col j).2.val) := by ring
    rw [hexpQ, pow_add, ← hsub, pow_add]; ring
  rw [hM_eq, det_add_cols_eq_sum_powerset]
  refine Finset.dvd_sum fun S _ => ?_
  set U : Finset (Fin L₁ × Fin L₂) := Finset.univ \ S
  have hU_card : U.card + S.card = D := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  set C_S : Matrix (Fin L₁ × Fin L₂) (Fin L₁ × Fin L₂) ℤ :=
    Matrix.of fun i j => if j ∈ S then ε * B i j else A i j
  set C_S' : Matrix (Fin L₁ × Fin L₂) (Fin L₁ × Fin L₂) ℤ :=
    Matrix.of fun i j => if j ∈ S then B i j else A i j
  have hC_factor : C_S.det = ε ^ S.card * C_S'.det := by
    have hmul : C_S = C_S' * Matrix.diagonal (fun j => if j ∈ S then ε else 1) := by
      ext i j; simp only [C_S, C_S', Matrix.mul_diagonal, Matrix.of_apply]
      split_ifs <;> ring
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    have hfilt : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
    rw [hfilt, mul_comm]
  change (2 : ℤ) ^ (3 * D * (D + 1 - 2 * T) / 2) ∣ C_S.det
  rw [hC_factor]
  set K_max : ℕ := (L₁ + L₂ * k) * M + 1
  let F_col : (Fin L₁ × Fin L₂) → Fin K_max → (Fin L₁ × Fin L₂) → ℤ := fun j ν i =>
    q ^ ((L₂ - 1) * (col j).2.val) * (8 * t) ^ ν.val *
      ((((i.1.val + i.2.val * k).choose (col j).1.val : ℕ) : ℤ) *
        ((((i.1.val + i.2.val * k) * (col j).2.val).choose ν.val : ℕ) : ℤ))
  have hC'_expand : ∀ i, ∀ j ∈ U, C_S' i j = ∑ ν : Fin K_max, F_col j ν i := by
    intro i j hjU
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hjU).2
    simp only [C_S', Matrix.of_apply, hjS, ↓reduceIte, A, F_col, Q]
    set E_ij : ℕ := (i.1.val + i.2.val * k) * (col j).2.val
    have hE_lt : E_ij < K_max := by
      have h1 : i.1.val + i.2.val * k ≤ L₁ + L₂ * k := by
        have := i.1.isLt; have := i.2.isLt; nlinarith
      have h2 : (col j).2.val < M := (col j).2.isLt
      have h3 : E_ij ≤ (L₁ + L₂ * k) * M := Nat.mul_le_mul h1 (le_of_lt h2)
      omega
    have hbin : (1 + 8 * t) ^ E_ij = ∑ ν : Fin K_max, ((E_ij.choose ν.val : ℕ) : ℤ) * (8 * t) ^ ν.val := by
      rw [add_comm (1 : ℤ) (8 * t), add_pow]
      simp only [one_pow, mul_one]
      rw [Fin.sum_univ_eq_sum_range (fun r => ((E_ij.choose r : ℕ) : ℤ) * (8 * t) ^ r)]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hE_lt))]
      · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      · intro r hr hrE
        rw [Finset.mem_range] at hr hrE
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [det_sum_cols_on U K_max C_S' F_col hC'_expand, Finset.mul_sum]
  refine Finset.dvd_sum fun φ _ => ?_
  set W : Matrix (Fin L₁ × Fin L₂) (Fin L₁ × Fin L₂) ℤ :=
    Matrix.of fun i j =>
      if hj : j ∈ U then
        ((((i.1.val + i.2.val * k).choose (col j).1.val : ℕ) : ℤ) *
          ((((i.1.val + i.2.val * k) * (col j).2.val).choose (φ ⟨j, hj⟩).val : ℕ) : ℤ))
      else C_S' i j
  have hW_factor : (Matrix.of fun i j => if hj : j ∈ U then F_col j (φ ⟨j, hj⟩) i else C_S' i j).det =
      (∏ j : U, q ^ ((L₂ - 1) * (col j.1).2.val) * (8 * t) ^ (φ j).val) * W.det := by
    have hmul : (Matrix.of fun i j => if hj : j ∈ U then F_col j (φ ⟨j, hj⟩) i else C_S' i j) =
        W * Matrix.diagonal (fun j => if hj : j ∈ U then q ^ ((L₂ - 1) * (col j).2.val) * (8 * t) ^ (φ ⟨j, hj⟩).val else 1) := by
      ext i j; simp only [W, F_col, Matrix.mul_diagonal, Matrix.of_apply]
      split_ifs <;> ring
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ U)]
    have h1 : Finset.univ.filter (fun j => j ∈ U) = U := by ext j; simp
    have h2 : ∏ j ∈ Finset.univ.filter (fun j => j ∉ U),
        (if hj : j ∈ U then q ^ ((L₂ - 1) * (col j).2.val) * (8 * t) ^ (φ ⟨j, hj⟩).val else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one, ← Finset.prod_attach U]
    exact Finset.prod_congr rfl fun j _ => by simp [j.2]
  rw [hW_factor]
  by_cases hW0 : W.det = 0
  · rw [hW0, mul_zero, mul_zero]; exact dvd_zero _
  let N_of : Fin L₁ × Fin L₂ → ℚ := fun i => ((i.1.val + i.2.val * k : ℕ) : ℚ)
  let P_of : Fin L₁ × Fin L₂ → ℚ[X] := fun j =>
    if hj : j ∈ U then
      choosePoly (col j).1.val * (choosePoly (φ ⟨j, hj⟩).val).comp (Polynomial.C ((col j).2.val : ℚ) * Polynomial.X)
    else 0
  have hcol_P : ∀ i, ∀ j ∈ U, (W i j : ℚ) = (P_of j).eval (N_of i) := by
    intro i j hj
    simp only [W, P_of, N_of, Matrix.of_apply, hj, ↓reduceDIte, Int.cast_mul, Int.cast_natCast,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
    rw [choosePoly_eval_nat, mul_comm ((col j).2.val : ℚ)]
    have hcast : (((i.1.val + i.2.val * k : ℕ) : ℚ) * ((col j).2.val : ℚ)) =
        (((i.1.val + i.2.val * k) * (col j).2.val : ℕ) : ℚ) := by push_cast; ring
    rw [hcast, choosePoly_eval_nat]
  have hdeg_ge : U.card * (U.card - 1) / 2 ≤ ∑ j ∈ U, (P_of j).natDegree := by
    by_contra hlt; push Not at hlt
    exact hW0 (det_eq_zero_of_poly_cols_deg_sum_lt W U N_of P_of hcol_P hlt)
  have hP_deg : ∀ j : U, (P_of j.1).natDegree ≤ (col j.1).1.val + (φ j).val := by
    intro j
    simp only [P_of, j.2, ↓reduceDIte]
    refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (choosePoly_natDegree_le _) ?_)
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (Polynomial.C ((col j.1).2.val : ℚ) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_; simp
    calc (choosePoly (φ j).val).natDegree * (Polynomial.C ((col j.1).2.val : ℚ) * Polynomial.X).natDegree
        ≤ (φ j).val * 1 := Nat.mul_le_mul (choosePoly_natDegree_le _) hlin
      _ = (φ j).val := mul_one _
  have hsum_deg_le : ∑ j ∈ U, (P_of j).natDegree ≤ U.card * (T - 1) + ∑ j : U, (φ j).val := by
    rw [← Finset.sum_attach U (fun j => (P_of j).natDegree)]
    calc ∑ j : U, (P_of j.1).natDegree
        ≤ ∑ j : U, ((col j.1).1.val + (φ j).val) := Finset.sum_le_sum fun j _ => hP_deg j
      _ = (∑ j : U, (col j.1).1.val) + ∑ j : U, (φ j).val := Finset.sum_add_distrib
      _ ≤ (∑ _j : U, (T - 1)) + ∑ j : U, (φ j).val :=
          Nat.add_le_add_right (Finset.sum_le_sum fun j _ => by have := (col j.1).1.isLt; omega) _
      _ = U.card * (T - 1) + ∑ j : U, (φ j).val := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  set x := U.card
  set s := S.card
  set sumNu := ∑ j : U, (φ j).val
  have h2_bound : 3 * D * (D + 1 - 2 * T) ≤ 2 * (s * V + 3 * sumNu) := by
    have h2_even : 2 ∣ x * (x - 1) := Nat.even_mul_pred_self x |>.two_dvd
    have h2_deg : x * (x - 1) ≤ 2 * (x * (T - 1) + sumNu) := by
      have h1 : x * (x - 1) / 2 ≤ x * (T - 1) + sumNu := le_trans hdeg_ge hsum_deg_le
      omega
    have hsZ : (s : ℤ) = (D : ℤ) - (x : ℤ) := by omega
    have hDZ : 4 * (T : ℤ) ≤ (D : ℤ) := by exact_mod_cast h4T
    have hTZ : 1 ≤ (T : ℤ) := by exact_mod_cast hT1
    have hVZ : 3 * (D : ℤ) ≤ (V : ℤ) := by exact_mod_cast h3DV
    have hxZ : (0 : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ (D : ℤ) := ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : x ≤ D)⟩
    have hnuZ : (0 : ℤ) ≤ (sumNu : ℤ) := Nat.cast_nonneg _
    have hgoalZ : 3 * (D : ℤ) * ((D : ℤ) + 1 - 2 * (T : ℤ)) ≤ 2 * ((s : ℤ) * (V : ℤ) + 3 * (sumNu : ℤ)) := by
      by_cases hx2T : x ≤ 2 * T - 1
      · have hx2TZ : (x : ℤ) ≤ 2 * (T : ℤ) - 1 := by omega
        nlinarith
      · have hdegZ : (x : ℤ) * ((x : ℤ) + 1 - 2 * (T : ℤ)) ≤ 2 * (sumNu : ℤ) := by
          have h1 : ((x * (x - 1) : ℕ) : ℤ) ≤ ((2 * (x * (T - 1) + sumNu) : ℕ) : ℤ) := by exact_mod_cast h2_deg
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at h1
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one, Nat.cast_ofNat] at h1
          linarith
        nlinarith
    have hcast : ((3 * D * (D + 1 - 2 * T) : ℕ) : ℤ) ≤ ((2 * (s * V + 3 * sumNu) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * T ≤ D + 1)]
      push_cast; exact hgoalZ
    exact_mod_cast hcast
  have hexp_le : 3 * D * (D + 1 - 2 * T) / 2 ≤ s * V + 3 * sumNu := by omega
  have h2_eps : (2 : ℤ) ^ (s * V) ∣ ε ^ s := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvdV s
  have h2_8t : (2 : ℤ) ^ (3 * sumNu) ∣ ∏ j : U, q ^ ((L₂ - 1) * (col j.1).2.val) * (8 * t) ^ (φ j).val := by
    rw [Finset.prod_mul_distrib]
    refine dvd_mul_of_dvd_right ?_ _
    have h8 : ∀ j ∈ (Finset.univ : Finset U), (2 : ℤ) ^ (3 * (φ j).val) ∣ (8 * t) ^ (φ j).val := fun j _ => by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd ⟨t, by ring⟩ _
    have hprod := Finset.prod_dvd_prod_of_dvd _ _ h8
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at hprod
    exact hprod
  refine dvd_trans (pow_dvd_pow (2 : ℤ) hexp_le) ?_
  rw [pow_add, ← mul_assoc]
  exact dvd_mul_of_dvd_left (mul_dvd_mul h2_eps h2_8t) W.det

/-! ### Part 1C: Complete Zero-Axiom Bugeaud–Laurent Bound (`Theorem A1`) -/

/-- Elementary LTE for `Q ≡ 1 (mod 4)`: `v_2(Q^d - 1) ≤ v_2(Q - 1) + v_2(d)`. -/
private lemma v2_pow_sub_one_le (Q : ℕ) (hQ : 4 ∣ Q - 1) (hQ2 : 2 ≤ Q) :
    ∀ d : ℕ, 1 ≤ d → (Q ^ d - 1).factorization 2 ≤ (Q - 1).factorization 2 + d.factorization 2 := by
  have hodd : ∀ m : ℕ, Odd m → (Q ^ m - 1).factorization 2 ≤ (Q - 1).factorization 2 := by
    intro m hm
    have hm1 : 1 ≤ m := by rcases hm with ⟨r, rfl⟩; omega
    have hgeom : Q ^ m - 1 = (Q - 1) * ∑ j ∈ Finset.range m, Q ^ j := by
      have h1 := geom_sum_mul (R := ℤ) (Q : ℤ) m
      have h2 : ((Q ^ m - 1 : ℕ) : ℤ) = ((Q - 1 : ℕ) : ℤ) * ((∑ j ∈ Finset.range m, Q ^ j : ℕ) : ℤ) := by
        rw [Nat.cast_sub (Nat.one_le_pow m Q (by omega)), Nat.cast_sub (by omega : 1 ≤ Q)]
        push_cast; linarith
      exact_mod_cast h2
    have hQodd : Odd Q := by rcases hQ with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
    have hsum_odd : Odd (∑ j ∈ Finset.range m, Q ^ j) := by
      have hmod2 : (∑ j ∈ Finset.range m, Q ^ j) % 2 = m % 2 := by
        rw [Finset.sum_nat_mod]
        have h1 : ∀ j ∈ Finset.range m, Q ^ j % 2 = 1 := fun j _ =>
          Nat.odd_iff.mp (hQodd.pow)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [Nat.odd_iff, hmod2]; exact Nat.odd_iff.mp hm
    have hsum_ne : ∑ j ∈ Finset.range m, Q ^ j ≠ 0 := by
      rcases hsum_odd with ⟨r, hr⟩; omega
    have hsum_v2 : (∑ j ∈ Finset.range m, Q ^ j).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hsum_odd))
    rw [hgeom, Nat.factorization_mul (by omega) hsum_ne, Finsupp.add_apply, hsum_v2, add_zero]
  have hsq : ∀ x : ℕ, 4 ∣ x - 1 → 2 ≤ x → (x ^ 2 - 1).factorization 2 ≤ (x - 1).factorization 2 + 1 := by
    intro x hx4 hx2
    have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by
      have h1 : ((x ^ 2 - 1 : ℕ) : ℤ) = ((x - 1 : ℕ) : ℤ) * ((x + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by nlinarith), Nat.cast_sub (by omega : 1 ≤ x)]; push_cast; ring
      exact_mod_cast h1
    have h4ndvd : ¬ (4 ∣ x + 1) := by rcases hx4 with ⟨k, hk⟩; omega
    have hv2_le1 : (x + 1).factorization 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h4 : 2 ^ 2 ∣ x + 1 := dvd_trans (pow_dvd_pow 2 hgt) (Nat.ordProj_dvd (x + 1) 2)
      exact h4ndvd (by simpa using h4)
    rw [hfac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    omega
  intro d hd
  set e := d.factorization 2
  set m := d / 2 ^ e
  have hd_eq : d = 2 ^ e * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)).symm
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]; by_contra hne1
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2e1 : 2 ^ (e + 1) ∣ d := by
      rw [hd_eq, pow_succ]; rcases h2m with ⟨r, hr⟩; exact ⟨r, by rw [hr]; ring⟩
    exact Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two h2e1
  have hbase : ∀ k : ℕ, (Q ^ (2 ^ k * m) - 1).factorization 2 ≤ (Q - 1).factorization 2 + k := by
    intro k
    induction k with
    | zero => simpa using hodd m hm_odd
    | succ k ih =>
      have hpow : Q ^ (2 ^ (k + 1) * m) = (Q ^ (2 ^ k * m)) ^ 2 := by
        rw [← pow_mul]; congr 1; rw [pow_succ]; ring
      have h4k : 4 ∣ Q ^ (2 ^ k * m) - 1 := by
        have h1 : Q - 1 ∣ Q ^ (2 ^ k * m) - 1 := by
          have hz : ((Q - 1 : ℕ) : ℤ) ∣ ((Q ^ (2 ^ k * m) - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub (by omega : 1 ≤ Q)]
            push_cast
            simpa using sub_dvd_pow_sub_pow (Q : ℤ) 1 (2 ^ k * m)
          exact Int.natCast_dvd_natCast.mp hz
        exact dvd_trans hQ h1
      have hge2 : 2 ≤ Q ^ (2 ^ k * m) := by
        obtain ⟨r, hr⟩ := hm_odd
        have hpos : 1 ≤ 2 ^ k * m := Nat.mul_pos Nat.one_le_two_pow (by omega)
        calc 2 ≤ Q := hQ2
          _ = Q ^ 1 := (pow_one Q).symm
          _ ≤ Q ^ (2 ^ k * m) := Nat.pow_le_pow_right (by omega) hpos
      rw [hpow]
      have hstep := hsq (Q ^ (2 ^ k * m)) h4k hge2
      omega
  rw [hd_eq]; exact hbase e

/-- Elementary `log_2` inequality `log_2(3^2) = log_2(9) < 466 / 147`. -/
private lemma logb_two_nine_lt : Real.logb 2 9 < 466 / 147 := by
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hnat_split : (9 : ℕ) ^ 73 * 9 ^ 74 < 2 ^ 233 * 2 ^ 233 := by decide
  have h1 : (9 : ℝ) ^ (73 : ℕ) * (9 : ℝ) ^ (74 : ℕ) < (2 : ℝ) ^ (233 : ℕ) * (2 : ℝ) ^ (233 : ℕ) := by
    exact_mod_cast hnat_split
  have h2 := Real.log_lt_log (mul_pos (pow_pos (by norm_num) 73) (pow_pos (by norm_num) 74)) h1
  rw [Real.log_mul (pow_ne_zero 73 (by norm_num)) (pow_ne_zero 74 (by norm_num)),
    Real.log_mul (pow_ne_zero 233 (by norm_num)) (pow_ne_zero 233 (by norm_num))] at h2
  simp only [Real.log_pow] at h2
  push_cast at h2; linarith

/-- Elementary bound `3 < log_2(q_base^2)` for all `q_base ≥ 3`. -/
private lemma three_lt_logb_two_sq {q_base : ℕ} (hq : 3 ≤ q_base) :
    (3 : ℝ) < Real.logb 2 ((q_base : ℝ) ^ 2) := by
  rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
  have h1 : (2 : ℝ) ^ (3 : ℕ) < (q_base : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ (q_base : ℝ) := by exact_mod_cast hq
    nlinarith
  have h2 := Real.log_lt_log (by positivity) h1
  rwa [Real.log_pow] at h2

/-- Trivial factorial determinant bound: `|det A| ≤ (Fintype.card n)^(Fintype.card n) * B^(Fintype.card n)`
whenever every entry satisfies `|A i j| ≤ B`. -/
private lemma abs_det_le_pow_mul_entry_pow {n : Type*} [DecidableEq n] [Fintype n]
    (A : Matrix n n ℤ) (B : ℕ) (hB : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ (Fintype.card n) ^ (Fintype.card n) * B ^ (Fintype.card n) := by
  have h1 : A.det.natAbs ≤ ∑ σ : Equiv.Perm n, (∏ i : n, A (σ i) i).natAbs := by
    rw [Matrix.det_apply]
    refine le_trans (Int.natAbs_sum_le _ _) (Finset.sum_le_sum fun σ _ => ?_)
    rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
    have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    change ((Equiv.Perm.sign σ : ℤ)).natAbs * (∏ i : n, A (σ i) i).natAbs ≤ _
    rw [hsign, one_mul]
  have h2 : ∀ σ : Equiv.Perm n, (∏ i : n, A (σ i) i).natAbs ≤ B ^ Fintype.card n := fun σ => by
    rw [Int.natAbs_prod]
    calc ∏ i : n, (A (σ i) i).natAbs ≤ ∏ _i : n, B :=
          Finset.prod_le_prod (fun i _ => hB (σ i) i)
      _ = B ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]
  calc A.det.natAbs ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := le_trans h1 (Finset.sum_le_sum fun σ _ => h2 σ)
    _ = (Fintype.card n).factorial * B ^ Fintype.card n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
    _ ≤ (Fintype.card n) ^ (Fintype.card n) * B ^ Fintype.card n :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow (Fintype.card n))

/-- Multiplicatively dependent subcase of Theorem A1 (extracted for fast compilation). -/
private lemma bugeaud_laurent_dep_case
    (q_base r H : ℕ) (hq_ge : 3 ≤ q_base) (hq_odd : Odd q_base) (hr : r ≤ 1)
    (r₀ c_odd : ℤ) (hr0_odd : Odd r₀) (hc_odd : Odd c_odd)
    (hH_ge16 : 16 ≤ H)
    (hdep : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      |((q_base ^ 2 : ℕ) : ℚ)| ^ a * |((-c_odd : ℚ) / ((r₀ * (q_base : ℤ) ^ r : ℤ) : ℚ))| ^ b = 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd) ≠ 0 →
      ((((r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd)).natAbs.factorization 2 : ℕ) : ℝ) ≤
        (691203 / 100 : ℝ) * Real.logb 2 ((q_base : ℝ) ^ 2) * Real.logb 2 (H : ℝ) *
          (Real.logb 2 ((2 * k + r : ℕ) : ℝ)) ^ 2 := by
  have hr0_ne : r₀ ≠ 0 := by rcases hr0_odd with ⟨x, rfl⟩; omega
  have hc_ne : c_odd ≠ 0 := by rcases hc_odd with ⟨x, rfl⟩; omega
  set Q_nat : ℕ := q_base ^ 2
  set Q : ℤ := (Q_nat : ℤ)
  have hQ_ge9 : 9 ≤ Q_nat := by dsimp only [Q_nat]; nlinarith
  have hQ_mod8 : Q_nat % 8 = 1 := by
    rcases hq_odd with ⟨a, rfl⟩
    have h1 : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
    rcases (Nat.even_mul_succ_self a).two_dvd with ⟨b, hb⟩
    dsimp only [Q_nat]; rw [h1, hb]; omega
  obtain ⟨t_nat, ht_nat⟩ : ∃ t_nat : ℕ, Q_nat = 1 + 8 * t_nat := ⟨Q_nat / 8, by omega⟩
  set q : ℤ := r₀ * (q_base : ℤ) ^ r
  set p : ℤ := -c_odd
  have hq_ne : q ≠ 0 := mul_ne_zero hr0_ne (pow_ne_zero r (by omega))
  set u : ℚ := (p : ℚ) / (q : ℚ)
  set g : ℝ := Real.logb 2 ((q_base : ℝ) ^ 2)
  set h : ℝ := Real.logb 2 (H : ℝ)
  have hg_gt3 : (3 : ℝ) < g := three_lt_logb_two_sq hq_ge
  have hh_ge4 : (4 : ℝ) ≤ h := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (H : ℝ) := by norm_num; exact_mod_cast hH_ge16
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    dsimp only [h]; rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]; push_cast at h2; linarith
  obtain ⟨a₀, b₀, hab₀, hrel₀⟩ := hdep
  have hQ_gt1 : (1 : ℚ) < |(Q : ℚ)| := by
    have h1 : (9 : ℚ) ≤ (Q : ℚ) := by dsimp only [Q]; exact_mod_cast hQ_ge9
    rw [abs_of_pos (by linarith)]; linarith
  have hb0_ne : b₀ ≠ 0 := by
    intro hb0; subst hb0
    have ha0_ne : a₀ ≠ 0 := hab₀.resolve_right (by simp)
    have hrel' : |(Q : ℚ)| ^ a₀ = 1 := by simpa [Q, Q_nat] using hrel₀
    rcases lt_or_gt_of_ne ha0_ne with hlt | hgt
    · have h1 : |(Q : ℚ)| ^ (-a₀) = 1 := by rw [zpow_neg, hrel', inv_one]
      have h2 : (1 : ℚ) < |(Q : ℚ)| ^ (-a₀).toNat := one_lt_pow₀ hQ_gt1 (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at h2; linarith
    · have h2 : (1 : ℚ) < |(Q : ℚ)| ^ a₀.toNat := one_lt_pow₀ hQ_gt1 (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at h2; linarith
  set a : ℤ := if 0 < b₀ then a₀ else -a₀
  set b : ℕ := b₀.natAbs
  have hb_pos : 1 ≤ b := Int.natAbs_pos.mpr hb0_ne
  have hrel : |(Q : ℚ)| ^ a * |u| ^ b = 1 := by
    have hrel0' : |(Q : ℚ)| ^ a₀ * |u| ^ b₀ = 1 := by simpa [Q, Q_nat, u, p, q] using hrel₀
    dsimp only [a, b]
    split_ifs with hbp
    · rw [← zpow_natCast, Int.natAbs_of_nonneg (le_of_lt hbp)]; exact hrel0'
    · have h1 : |(Q : ℚ)| ^ (-a₀) * |u| ^ (-b₀) = 1 := by
        rw [zpow_neg, zpow_neg, ← mul_inv, hrel0', inv_one]
      have h2 : ((-b₀).toNat : ℤ) = -b₀ := Int.toNat_of_nonneg (by omega)
      have h3 : b₀.natAbs = (-b₀).toNat := by omega
      rw [h3, ← zpow_natCast, h2]; exact h1
  have hQ_pos_Q : (0 : ℚ) < (Q : ℚ) := by dsimp only [Q]; exact_mod_cast (by omega : 0 < Q_nat)
  have hQpow_pos : (0 : ℚ) < (Q : ℚ) ^ (-a) := zpow_pos hQ_pos_Q (-a)
  have hu_pow_abs : |u ^ b| = (Q : ℚ) ^ (-a) := by
    rw [abs_pow, eq_inv_of_mul_eq_one_right hrel, ← zpow_neg, abs_of_pos hQ_pos_Q]
  set A_abs : ℕ := a.natAbs
  refine ⟨max (A_abs + 4) (max (Q_nat + b + 16) (2 ^ (Q_nat + b + A_abs + 4))), fun k hk hne => ?_⟩
  have hdvd_pow : (q * Q ^ k - p) ∣ ((q * Q ^ k) ^ b - p ^ b) := sub_dvd_pow_sub_pow _ _ b
  have hpb_eq : (p ^ b : ℚ) = (q ^ b : ℚ) * (Q : ℚ) ^ (-a) ∨ (p ^ b : ℚ) = -((q ^ b : ℚ) * (Q : ℚ) ^ (-a)) := by
    have h1 : |((p : ℚ) / (q : ℚ)) ^ b| = |(Q : ℚ) ^ (-a)| := by
      rw [abs_of_pos hQpow_pos]; exact hu_pow_abs
    rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
    · left; rw [div_pow, abs_of_pos hQpow_pos] at hpos
      have := (div_eq_iff (pow_ne_zero b (by exact_mod_cast hq_ne))).mp hpos
      linarith
    · right; rw [div_pow, abs_of_pos hQpow_pos] at hneg
      have := (div_eq_iff (pow_ne_zero b (by exact_mod_cast hq_ne))).mp hneg
      linarith
  have hpow_int : Q ^ A_abs * p ^ b = q ^ b * Q ^ (A_abs - a).toNat ∨
      Q ^ A_abs * p ^ b = -(q ^ b * Q ^ (A_abs - a).toNat) := by
    have hA_ge : 0 ≤ (A_abs : ℤ) - a := by dsimp [A_abs]; omega
    have hQ_exp : (Q : ℚ) ^ A_abs * (Q : ℚ) ^ (-a) = (Q : ℚ) ^ (A_abs - a).toNat := by
      rw [← zpow_natCast (Q : ℚ) A_abs, ← zpow_add₀ hQ_pos_Q.ne', ← zpow_natCast,
        Int.toNat_of_nonneg hA_ge]; ring_nf
    rcases hpb_eq with hpos | hneg
    · left
      have h1 : ((Q ^ A_abs * p ^ b : ℤ) : ℚ) = ((q ^ b * Q ^ (A_abs - a).toNat : ℤ) : ℚ) := by
        push_cast; rw [hpos, ← mul_assoc, mul_comm ((Q : ℚ) ^ A_abs), mul_assoc, hQ_exp]
      exact_mod_cast h1
    · right
      have h1 : ((Q ^ A_abs * p ^ b : ℤ) : ℚ) = ((-(q ^ b * Q ^ (A_abs - a).toNat) : ℤ) : ℚ) := by
        push_cast; rw [hneg]; linear_combination -((q : ℚ) ^ b * hQ_exp)
      exact_mod_cast h1
  have hv2_le : (q * Q ^ k - p).natAbs.factorization 2 ≤ Q_nat + Nat.log 2 (b * k + A_abs) + 1 := by
    have hne_z : q * Q ^ k - p ≠ 0 := hne
    have hdvd_scaled : (q * Q ^ k - p) ∣ (Q ^ A_abs * ((q * Q ^ k) ^ b - p ^ b)) :=
      dvd_mul_of_dvd_right hdvd_pow _
    have hq_odd_z : Odd q := hr0_odd.mul (Odd.pow (by exact_mod_cast hq_odd))
    have hQ_odd_z : Odd Q := by dsimp only [Q, Q_nat]; push_cast; exact Odd.pow (by exact_mod_cast hq_odd)
    have hQ_ne0 : Q ≠ 0 := by dsimp only [Q]; omega
    have hvq0 : (q ^ b).natAbs.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (by
        rcases hq_odd_z.pow (n := b) with ⟨w, hw⟩; rw [Nat.odd_iff]; omega)))
    have hvQ0 : (Q ^ (A_abs - a).toNat).natAbs.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (by
        rcases hQ_odd_z.pow (n := (A_abs - a).toNat) with ⟨w, hw⟩; rw [Nat.odd_iff]; omega)))
    set d_exp : ℕ := (b * k + a).toNat
    have hd_pos : 1 ≤ d_exp := by
      have hkA : A_abs + 4 ≤ k := le_trans (le_max_left _ _) hk
      have h1 : (A_abs : ℤ) + 4 ≤ (b : ℤ) * (k : ℤ) := by nlinarith
      dsimp only [d_exp, A_abs] at h1 ⊢; omega
    have hexp_sum : (A_abs - a).toNat + d_exp = A_abs + b * k := by dsimp only [d_exp, A_abs]; omega
    have hQd_gt1 : (1 : ℤ) < Q ^ d_exp := by
      have h1 : 1 < Q_nat ^ d_exp := one_lt_pow₀ (by omega) (by omega)
      dsimp only [Q]; exact_mod_cast h1
    rcases hpow_int with hpos | hneg
    · have hfac_eq : Q ^ A_abs * ((q * Q ^ k) ^ b - p ^ b) =
          q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp - 1) := by
        rw [mul_sub, hpos, mul_pow, ← pow_mul, mul_comm k b, ← mul_assoc, mul_comm (Q ^ A_abs),
          mul_assoc, ← pow_add, ← hexp_sum, pow_add]; ring
      have hdvd_nat : (q * Q ^ k - p).natAbs ∣ (q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp - 1)).natAbs := by
        rw [← hfac_eq]; exact Int.natAbs_dvd_natAbs.mpr hdvd_scaled
      have hne_rhs : (q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp - 1)).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq_ne) (pow_ne_zero _ hQ_ne0)) (by omega))
      have hle1 : (q * Q ^ k - p).natAbs.factorization 2 ≤
          (q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp - 1)).natAbs.factorization 2 :=
        (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hne_z) hne_rhs).mpr hdvd_nat 2
      rw [Int.natAbs_mul, Int.natAbs_mul,
        Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hq_ne))
          (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hQ_ne0))) (Int.natAbs_ne_zero.mpr (by omega)),
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hq_ne))
          (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hQ_ne0))] at hle1
      simp only [Finsupp.add_apply] at hle1
      have hsub_nat : (Q ^ d_exp - 1).natAbs = Q_nat ^ d_exp - 1 := by
        have h1 : ((Q_nat ^ d_exp - 1 : ℕ) : ℤ) = Q ^ d_exp - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; dsimp only [Q]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      rw [hvq0, hvQ0, zero_add, zero_add, hsub_nat] at hle1
      have hlte := v2_pow_sub_one_le Q_nat ⟨2 * t_nat, by omega⟩ (by omega) d_exp hd_pos
      have h1 : (Q_nat - 1).factorization 2 ≤ Q_nat := by
        have hpow_le : 2 ^ ((Q_nat - 1).factorization 2) ≤ Q_nat - 1 :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (Q_nat - 1) 2)
        have hlt := Nat.lt_two_pow_self (n := (Q_nat - 1).factorization 2)
        omega
      have h2 : d_exp.factorization 2 ≤ Nat.log 2 d_exp := by
        have hpow_le : 2 ^ (d_exp.factorization 2) ≤ d_exp :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d_exp 2)
        exact Nat.le_log_of_pow_le (by norm_num) hpow_le
      have h3 : d_exp ≤ b * k + A_abs := by dsimp only [d_exp, A_abs]; omega
      have h4 : Nat.log 2 d_exp ≤ Nat.log 2 (b * k + A_abs) := Nat.log_mono_right h3
      omega
    · have hfac_eq : Q ^ A_abs * ((q * Q ^ k) ^ b - p ^ b) =
          q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp + 1) := by
        rw [mul_sub, hneg, sub_neg_eq_add, mul_pow, ← pow_mul, mul_comm k b, ← mul_assoc,
          mul_comm (Q ^ A_abs), mul_assoc, ← pow_add, ← hexp_sum, pow_add]; ring
      have hdvd_nat : (q * Q ^ k - p).natAbs ∣ (q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp + 1)).natAbs := by
        rw [← hfac_eq]; exact Int.natAbs_dvd_natAbs.mpr hdvd_scaled
      have hne_rhs : (q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp + 1)).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq_ne) (pow_ne_zero _ hQ_ne0)) (by omega))
      have hle1 : (q * Q ^ k - p).natAbs.factorization 2 ≤
          (q ^ b * Q ^ (A_abs - a).toNat * (Q ^ d_exp + 1)).natAbs.factorization 2 :=
        (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hne_z) hne_rhs).mpr hdvd_nat 2
      rw [Int.natAbs_mul, Int.natAbs_mul,
        Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hq_ne))
          (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hQ_ne0))) (Int.natAbs_ne_zero.mpr (by omega)),
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hq_ne))
          (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hQ_ne0))] at hle1
      simp only [Finsupp.add_apply] at hle1
      have hadd_nat : (Q ^ d_exp + 1).natAbs = Q_nat ^ d_exp + 1 := by
        have h1 : ((Q_nat ^ d_exp + 1 : ℕ) : ℤ) = Q ^ d_exp + 1 := by dsimp only [Q]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      have h4ndvd : ¬ (4 ∣ Q_nat ^ d_exp + 1) := by
        have hmod4 : Q_nat ^ d_exp % 4 = 1 := by
          rw [Nat.pow_mod, show Q_nat % 4 = 1 by omega, one_pow]; norm_num
        omega
      have hv_le1 : (Q_nat ^ d_exp + 1).factorization 2 ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact h4ndvd (by simpa using dvd_trans (pow_dvd_pow 2 hgt) (Nat.ordProj_dvd (Q_nat ^ d_exp + 1) 2))
      rw [hvq0, hvQ0, zero_add, zero_add, hadd_nat] at hle1
      omega
  have hk_big : 2 ^ (Q_nat + b + A_abs + 4) ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  set L_m : ℝ := Real.logb 2 ((2 * k + r : ℕ) : ℝ)
  have hlogm_ge : ((Q_nat + b + A_abs + 4 : ℕ) : ℝ) ≤ L_m := by
    have hpow : (2 : ℝ) ^ (Q_nat + b + A_abs + 4) ≤ ((2 * k + r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (Q_nat + b + A_abs + 4) ≤ 2 * k + r)
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
  have hbk_le_m2 : b * k + A_abs ≤ (2 * k + r) ^ 2 := by
    have hb_le_k : b + A_abs + 1 ≤ k := by
      have := Nat.lt_two_pow_self (n := Q_nat + b + A_abs + 4)
      omega
    nlinarith
  have hbk_pos : 1 ≤ b * k + A_abs := by
    have hk1 : 1 ≤ k := by have := Nat.one_le_two_pow (n := Q_nat + b + A_abs + 4); omega
    nlinarith
  have hlog_bk : (Nat.log 2 (b * k + A_abs) : ℝ) ≤ 2 * L_m := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 (b * k + A_abs)) ≤ ((2 * k + r : ℕ) : ℝ) ^ (2 : ℕ) := by
      have hpow := Nat.pow_log_le_self 2 (by omega : b * k + A_abs ≠ 0)
      exact_mod_cast (le_trans hpow hbk_le_m2)
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Real.logb_pow] at h2
  have hv2_R : (((q * Q ^ k - p).natAbs.factorization 2 : ℕ) : ℝ) ≤
      (Q_nat : ℝ) + (Nat.log 2 (b * k + A_abs) : ℝ) + 1 := by exact_mod_cast hv2_le
  have hlogm_split : (Q_nat : ℝ) + (b : ℝ) + (A_abs : ℝ) + 4 ≤ L_m := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hlogm_ge
  have hQ_le_Lm : (Q_nat : ℝ) + 1 ≤ L_m := by
    have : 0 ≤ (b : ℝ) := Nat.cast_nonneg _; have : 0 ≤ (A_abs : ℝ) := Nat.cast_nonneg _; linarith
  have hLm_ge4 : (4 : ℝ) ≤ L_m := by
    have : 0 ≤ (Q_nat : ℝ) := Nat.cast_nonneg _; have : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (A_abs : ℝ) := Nat.cast_nonneg _; linarith
  have hgh : (12 : ℝ) ≤ g * h := by nlinarith
  have hLm_sq : 3 * L_m ≤ L_m ^ 2 := by nlinarith
  have hgoal : (Q_nat : ℝ) + (Nat.log 2 (b * k + A_abs) : ℝ) + 1 ≤ (691203 / 100 : ℝ) * g * h * L_m ^ 2 := by
    have h1 : (Q_nat : ℝ) + (Nat.log 2 (b * k + A_abs) : ℝ) + 1 ≤ 3 * L_m := by linarith
    have h2 : L_m ^ 2 ≤ (691203 / 100 : ℝ) * g * h * L_m ^ 2 := by nlinarith
    linarith
  exact le_trans hv2_R hgoal

/-- Elementary log growth bound: `Real.logb 2 x ≤ 16 * x ^ (1 / 8)` for all `x ≥ 1`. -/
private lemma logb_two_le_sixteen_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 16 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h8 : Real.log x = 8 * Real.log (x ^ (1 / 8 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have hle : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)) (by linarith)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hpow_nn : 0 ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg hx0.le _
  nlinarith

/-- Multiplicatively independent subcase of Theorem A1 (extracted for fast compilation). -/
private lemma bugeaud_laurent_indep_case
    (q_base r H : ℕ) (hq_ge : 3 ≤ q_base) (hq_odd : Odd q_base) (hr : r ≤ 1)
    (r₀ c_odd : ℤ) (hr0_odd : Odd r₀) (hc_odd : Odd c_odd)
    (hH_ge16 : 16 ≤ H)
    (hp_leH : (-c_odd).natAbs ≤ H) (hq_leH : (r₀ * (q_base : ℤ) ^ r).natAbs ≤ H)
    (hindep : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      |((q_base ^ 2 : ℕ) : ℚ)| ^ a * |((-c_odd : ℚ) / ((r₀ * (q_base : ℤ) ^ r : ℤ) : ℚ))| ^ b ≠ 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd) ≠ 0 →
      ((((r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd)).natAbs.factorization 2 : ℕ) : ℝ) ≤
        (691203 / 100 : ℝ) * Real.logb 2 ((q_base : ℝ) ^ 2) * Real.logb 2 (H : ℝ) *
          (Real.logb 2 ((2 * k + r : ℕ) : ℝ)) ^ 2 := by
  have hr0_ne : r₀ ≠ 0 := by rcases hr0_odd with ⟨x, rfl⟩; omega
  have hc_ne : c_odd ≠ 0 := by rcases hc_odd with ⟨x, rfl⟩; omega
  set Q_nat : ℕ := q_base ^ 2
  set Q : ℤ := (Q_nat : ℤ)
  have hQ_ge9 : 9 ≤ Q_nat := by dsimp only [Q_nat]; nlinarith
  have hQ_mod8 : Q_nat % 8 = 1 := by
    rcases hq_odd with ⟨a, rfl⟩
    have h1 : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
    rcases (Nat.even_mul_succ_self a).two_dvd with ⟨b, hb⟩
    dsimp only [Q_nat]; rw [h1, hb]; omega
  obtain ⟨t_nat, ht_nat⟩ : ∃ t_nat : ℕ, Q_nat = 1 + 8 * t_nat := ⟨Q_nat / 8, by omega⟩
  have hQ_eq_t : Q = 1 + 8 * (t_nat : ℤ) := by dsimp only [Q]; exact_mod_cast ht_nat
  set q : ℤ := r₀ * (q_base : ℤ) ^ r
  set p : ℤ := -c_odd
  have hp_ne : p ≠ 0 := neg_ne_zero.mpr hc_ne
  have hq_ne : q ≠ 0 := mul_ne_zero hr0_ne (pow_ne_zero r (by omega))
  set g : ℝ := Real.logb 2 ((q_base : ℝ) ^ 2)
  set h : ℝ := Real.logb 2 (H : ℝ)
  have hg_gt3 : (3 : ℝ) < g := three_lt_logb_two_sq hq_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh_ge4 : (4 : ℝ) ≤ h := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (H : ℝ) := by norm_num; exact_mod_cast hH_ge16
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    dsimp only [h]; rw [Real.logb, le_div_iff₀ hlog2_pos]; push_cast at h2; linarith
  -- Explicit threshold `k₀` using `Nat.ceil (Real.exp (100000 * Real.log 2))` (avoids large literal `2^100000`!)
  set C_gh : ℕ := Nat.ceil (max (1600 * g) (1600 * h)) + 1
  set k_exp : ℕ := max 100 (Nat.ceil (Real.exp (100000 * Real.log 2)))
  set k₀ : ℕ := max k_exp (C_gh ^ 8)
  refine ⟨k₀, fun k hk _hne => ?_⟩
  have hk_exp : k_exp ≤ k := le_trans (le_max_left _ _) hk
  have hk_C : C_gh ^ 8 ≤ k := le_trans (le_max_right _ _) hk
  have hk100 : 100 ≤ k := le_trans (le_max_left _ _) hk_exp
  set B : ℝ := Real.logb 2 (k : ℝ)
  have hB_ge : (100000 : ℝ) ≤ B := by
    have h1 : Real.exp (100000 * Real.log 2) ≤ (k : ℝ) := by
      have hceil : Real.exp (100000 * Real.log 2) ≤ (Nat.ceil (Real.exp (100000 * Real.log 2)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (Real.exp (100000 * Real.log 2)) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hk_exp)
      linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    dsimp only [B]; rw [Real.logb, le_div_iff₀ hlog2_pos]; exact h2
  have hB_pos : 0 < B := by linarith
  have hk18_ge : (C_gh : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (C_gh : ℝ) ^ (8 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk_C
    have h2 : ((C_gh : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
  have hCgh_g : 1600 * g ≤ (C_gh : ℝ) := by
    have h1 : max (1600 * g) (1600 * h) ≤ (Nat.ceil (max (1600 * g) (1600 * h)) : ℝ) := Nat.le_ceil _
    have h2 : 1600 * g ≤ max (1600 * g) (1600 * h) := le_max_left _ _
    dsimp only [C_gh]; push_cast; linarith
  have hCgh_h : 1600 * h ≤ (C_gh : ℝ) := by
    have h1 : max (1600 * g) (1600 * h) ≤ (Nat.ceil (max (1600 * g) (1600 * h)) : ℝ) := Nat.le_ceil _
    have h2 : 1600 * h ≤ max (1600 * g) (1600 * h) := le_max_right _ _
    dsimp only [C_gh]; push_cast; linarith
  have hB_le_16k18 : B ≤ 16 * (k : ℝ) ^ (1 / 8 : ℝ) :=
    logb_two_le_sixteen_rpow (by exact_mod_cast (by omega : 1 ≤ k))
  have hk18_pos : 0 < (k : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hBg_le_k14 : 100 * g * B ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    have hsq : (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [← hsq]
    have h1 : 100 * g * B ≤ 100 * g * (16 * (k : ℝ) ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hB_le_16k18 (by positivity)
    have h2 : 1600 * g * (k : ℝ) ^ (1 / 8 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hCgh_g hk18_ge) hk18_pos.le
    linarith
  have hBh_le_k : 100 * h * B ≤ (k : ℝ) := by
    have hk14_le_k : (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) := by
      calc (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
    have hsq : (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h1 : 100 * h * B ≤ 100 * h * (16 * (k : ℝ) ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hB_le_16k18 (by positivity)
    have h2 : 1600 * h * (k : ℝ) ^ (1 / 8 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hCgh_h hk18_ge) hk18_pos.le
    linarith
  set M : ℕ := Nat.ceil (16 * B)
  set L₂ : ℕ := Nat.ceil (3 * (M : ℝ) * g)
  set L₁ : ℕ := Nat.ceil (3 * (M : ℝ) * h)
  set D : ℕ := L₁ * L₂
  set T : ℕ := Nat.ceil (6 * (D : ℝ) / (M : ℝ))
  have hM_lo : 16 * B ≤ (M : ℝ) := Nat.le_ceil _
  have hM_hi : (M : ℝ) < 16 * B + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_ge : (1600000 : ℝ) ≤ (M : ℝ) := by linarith
  have hL1_lo : 3 * (M : ℝ) * h ≤ (L₁ : ℝ) := Nat.le_ceil _
  have hL1_hi : (L₁ : ℝ) < 3 * (M : ℝ) * h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL2_lo : 3 * (M : ℝ) * g ≤ (L₂ : ℝ) := Nat.le_ceil _
  have hL2_hi : (L₂ : ℝ) < 3 * (M : ℝ) * g + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL1_ge12M : 12 * (M : ℝ) ≤ (L₁ : ℝ) := by nlinarith
  have hL2_ge9M : 9 * (M : ℝ) ≤ (L₂ : ℝ) := by nlinarith
  have hL1_ge2 : 2 ≤ L₁ := by
    have h1 : (2 : ℝ) ≤ (L₁ : ℝ) := by linarith
    exact_mod_cast h1
  have hL2_ge2 : 2 ≤ L₂ := by
    have h1 : (2 : ℝ) ≤ (L₂ : ℝ) := by linarith
    exact_mod_cast h1
  have hD_cast : (D : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) := by dsimp only [D]; push_cast; rfl
  have hD_ge_108M2 : 108 * (M : ℝ) * (M : ℝ) ≤ (D : ℝ) := by
    rw [hD_cast]
    have h1 := mul_le_mul hL1_ge12M hL2_ge9M (by positivity) (by positivity)
    linarith
  have hD_ge_1000000 : (1000000 : ℝ) ≤ (D : ℝ) := by nlinarith [hM_ge, hD_ge_108M2]
  have hL1_le_k : L₁ ≤ k := by
    have hL1R : (L₁ : ℝ) ≤ (k : ℝ) := by
      have h1 : 3 * (M : ℝ) * h ≤ 3 * (16 * B + 1) * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_hi.le (by norm_num)) (by positivity)
      have h2 : 3 * (16 * B + 1) * h + 1 ≤ 100 * h * B := by nlinarith [hB_ge, hh_ge4]
      linarith
    exact_mod_cast hL1R
  have hMD : M ≤ D := by
    have h1 : (M : ℝ) ≤ (D : ℝ) := by nlinarith [hM_ge, hD_ge_108M2]
    exact_mod_cast h1
  have hTM : 6 * D ≤ T * M := by
    have h1 : 6 * (D : ℝ) / (M : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
    have h2 : 6 * (D : ℝ) ≤ (T : ℝ) * (M : ℝ) := (div_le_iff₀ (by positivity)).mp h1
    exact_mod_cast h2
  have hT_hi : (T : ℝ) < 6 * (D : ℝ) / (M : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT1 : 1 ≤ T := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) := by
      have h2 : 6 * (D : ℝ) / (M : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
      have h3 : (6 : ℝ) ≤ 6 * (D : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hMD_R : (M : ℝ) ≤ (D : ℝ) := by exact_mod_cast hMD
        linarith
      linarith
    exact_mod_cast h1
  have h6DM_le : 6 * (D : ℝ) / (M : ℝ) ≤ (D : ℝ) / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hD_pos : 0 < (D : ℝ) := by linarith
    nlinarith [hM_ge]
  have h4T : 4 * T ≤ D := by
    have h1 : 4 * (T : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast h1
  have hindep' : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → |(Q : ℚ)| ^ a * |(p : ℚ) / (q : ℚ)| ^ b ≠ 1 := by
    simpa [Q, Q_nat, p, q] using hindep
  obtain ⟨col, hdet_ne⟩ := theorem_sylvester_resultant_zero_lemma_2var Q p q L₁ L₂ T M k
    (by dsimp only [Q]; exact_mod_cast (by omega : 2 ≤ Q_nat)) hp_ne hq_ne hindep' hL1_ge2 hL2_ge2 hL1_le_k hMD hTM
  set V : ℕ := (q * Q ^ k - p).natAbs.factorization 2
  have hV_lt : V < 3 * D := by
    by_contra h3DV; push Not at h3DV
    have hdvdV : (2 : ℤ) ^ V ∣ (p - q * (1 + 8 * (t_nat : ℤ)) ^ k) := by
      rw [← hQ_eq_t]
      have h1 : (2 : ℤ) ^ V ∣ (q * Q ^ k - p) :=
        Int.natCast_dvd.mpr (Nat.ordProj_dvd (q * Q ^ k - p).natAbs 2)
      have h2 : p - q * Q ^ k = -(q * Q ^ k - p) := by ring
      rw [h2]; exact dvd_neg.mpr h1
    have hdet_dvd := theorem_pure_integer_multilinear_v2_det_bound (t_nat : ℤ) p q L₁ L₂ T M k V
      hT1 h4T h3DV hdvdV col
    rw [← hQ_eq_t] at hdet_dvd
    set M_sub := Matrix.of fun i j => interpMatrixInt Q p q L₁ L₂ T M k i (col j)
    have hdet_pos : 0 < M_sub.det.natAbs := Int.natAbs_pos.mpr hdet_ne
    have hpow_le_det : 2 ^ (3 * D * (D + 1 - 2 * T) / 2) ≤ M_sub.det.natAbs := by
      have hdvd_nat : 2 ^ (3 * D * (D + 1 - 2 * T) / 2) ∣ M_sub.det.natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdet_dvd
        rw [Int.natAbs_pow] at h1
        exact h1
      exact Nat.le_of_dvd hdet_pos hdvd_nat
    set B_ent : ℕ := (L₁ + L₂ * k) ^ T * Q_nat ^ ((L₁ - 1) * (M - 1)) * H ^ ((L₂ - 1) * (M - 1))
    have hent : ∀ i j, (M_sub i j).natAbs ≤ B_ent := by
      intro i j
      simp only [M_sub, Matrix.of_apply, interpMatrixInt, Int.natAbs_mul, Int.natAbs_pow,
        Int.natAbs_natCast]
      have hch : (i.1.val + i.2.val * k).choose (col j).1.val ≤ (L₁ + L₂ * k) ^ T := by
        have h1 : (i.1.val + i.2.val * k).choose (col j).1.val ≤ (i.1.val + i.2.val * k) ^ (col j).1.val := by
          have hd : (i.1.val + i.2.val * k).choose (col j).1.val ≤ (i.1.val + i.2.val * k).descFactorial (col j).1.val := by
            have := Nat.descFactorial_eq_factorial_mul_choose (i.1.val + i.2.val * k) (col j).1.val
            have hf : 1 ≤ (col j).1.val.factorial := Nat.factorial_pos _
            nlinarith
          exact le_trans hd (Nat.descFactorial_le_pow _ _)
        have h2 : i.1.val + i.2.val * k ≤ L₁ + L₂ * k := by
          have := i.1.isLt; have := i.2.isLt; nlinarith
        calc _ ≤ (L₁ + L₂ * k) ^ (col j).1.val := le_trans h1 (Nat.pow_le_pow_left h2 _)
          _ ≤ (L₁ + L₂ * k) ^ T := Nat.pow_le_pow_right (by omega) (le_of_lt (col j).1.isLt)
      have hQ_p : Q.natAbs ^ (i.1.val * (col j).2.val) ≤ Q_nat ^ ((L₁ - 1) * (M - 1)) := by
        have hQn : Q.natAbs = Q_nat := Int.natAbs_natCast Q_nat
        rw [hQn]
        exact Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul (by have := i.1.isLt; omega) (by have := (col j).2.isLt; omega))
      have hpq_p : p.natAbs ^ (i.2.val * (col j).2.val) * q.natAbs ^ ((L₂ - 1 - i.2.val) * (col j).2.val) ≤
          H ^ ((L₂ - 1) * (M - 1)) := by
        have hsub : i.2.val * (col j).2.val + (L₂ - 1 - i.2.val) * (col j).2.val = (L₂ - 1) * (col j).2.val := by
          rw [← add_mul, Nat.add_sub_cancel' (by have := i.2.isLt; omega)]
        calc p.natAbs ^ (i.2.val * (col j).2.val) * q.natAbs ^ ((L₂ - 1 - i.2.val) * (col j).2.val)
            ≤ H ^ (i.2.val * (col j).2.val) * H ^ ((L₂ - 1 - i.2.val) * (col j).2.val) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hp_leH _) (Nat.pow_le_pow_left hq_leH _)
          _ = H ^ ((L₂ - 1) * (col j).2.val) := by rw [← pow_add, hsub]
          _ ≤ H ^ ((L₂ - 1) * (M - 1)) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by have := (col j).2.isLt; omega))
      rw [mul_assoc (_ * _)]
      exact Nat.mul_le_mul (Nat.mul_le_mul hch hQ_p) hpq_p
    have hdet_ub := abs_det_le_pow_mul_entry_pow M_sub B_ent hent
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hdet_ub
    have hcomb_nat : 2 ^ (3 * D * (D + 1 - 2 * T) / 2) ≤ D ^ D * B_ent ^ D :=
      le_trans hpow_le_det hdet_ub
    have hcomb_R : ((2 : ℝ) ^ (3 * D * (D + 1 - 2 * T) / 2)) ≤ (D : ℝ) ^ D * (B_ent : ℝ) ^ D := by
      exact_mod_cast hcomb_nat
    have hlog_ineq := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcomb_R
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at hlog_ineq
    have hlog_Bent : Real.logb 2 (B_ent : ℝ) =
        (T : ℝ) * Real.logb 2 ((L₁ + L₂ * k : ℕ) : ℝ) +
        (((L₁ - 1) * (M - 1) : ℕ) : ℝ) * g +
        (((L₂ - 1) * (M - 1) : ℕ) : ℝ) * h := by
      have hcastB : (B_ent : ℝ) = (((L₁ + L₂ * k : ℕ) : ℝ) ^ T *
          ((q_base : ℝ) ^ 2) ^ ((L₁ - 1) * (M - 1))) * (H : ℝ) ^ ((L₂ - 1) * (M - 1)) := by
        dsimp only [B_ent, Q_nat]; push_cast; rfl
      rw [hcastB, Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_pow]
      simp only [g, h, Real.logb_pow]
    rw [hlog_Bent] at hlog_ineq
    have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith only [hD_ge_1000000]
    have hlogD_le : Real.logb 2 (D : ℝ) ≤ (2 / 100 : ℝ) * (D : ℝ) := by
      have hsr : Real.log (Real.sqrt (D : ℝ)) ≤ Real.sqrt (D : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hD_pos)) (by linarith only)
      have hsq : Real.log (D : ℝ) = 2 * Real.log (Real.sqrt (D : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt hD_pos.le, Real.log_pow]
        push_cast; ring
      have hsqrt_le : Real.sqrt (D : ℝ) ≤ (D : ℝ) / 1000 := by
        have h1 : (D : ℝ) ≤ ((D : ℝ) / 1000) ^ 2 := by nlinarith only [hD_ge_1000000]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have h1 : Real.log (D : ℝ) ≤ 2 * ((D : ℝ) / 1000) := by linarith only [hsr, hsq, hsqrt_le]
      nlinarith only [h1, hlog2_gt, hD_pos]
    have hlog_Nk : Real.logb 2 ((L₁ + L₂ * k : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * B := by
      have hL2_le_k14 : (L₂ : ℝ) + 1 ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : 3 * (M : ℝ) * g ≤ 3 * (16 * B + 1) * g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_hi.le (by norm_num)) (by positivity)
        have h2 : 3 * (16 * B + 1) * g + 2 ≤ 100 * g * B := by nlinarith only [hB_ge, hg_gt3]
        linarith only [hL2_hi, h1, h2, hBg_le_k14]
      have hsum_le : ((L₁ + L₂ * k : ℕ) : ℝ) ≤ (k : ℝ) ^ (5 / 4 : ℝ) := by
        have hL1kR : (L₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hL1_le_k
        have h1 : ((L₁ + L₂ * k : ℕ) : ℝ) ≤ ((L₂ : ℝ) + 1) * (k : ℝ) := by push_cast; linarith only [hL1kR]
        have h2 : ((L₂ : ℝ) + 1) * (k : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hL2_le_k14 (by positivity)
        have h3' : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) = (k : ℝ) ^ (5 / 4 : ℝ) := by
          rw [show (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add (by positivity)]; norm_num
        linarith only [h1, h2, h3']
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hsum_le
      rwa [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog_le
    have hT_term : (T : ℝ) * Real.logb 2 ((L₁ + L₂ * k : ℕ) : ℝ) ≤ (48 / 100 : ℝ) * (D : ℝ) := by
      have hdiv : 6 * (D : ℝ) / (M : ℝ) * B ≤ (6 / 16 : ℝ) * (D : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hM_lo (show (0 : ℝ) ≤ (6 / 16 : ℝ) * (D : ℝ) by positivity)
        linarith only [h1]
      have hB_le_D : B ≤ (D : ℝ) / 1000 := by
        have h1 : (M : ℝ) ≤ (D : ℝ) / 1000 := by nlinarith only [hM_ge, hD_ge_108M2]
        linarith only [hM_lo, h1]
      have h1 : (T : ℝ) * ((5 / 4 : ℝ) * B) ≤ (48 / 100 : ℝ) * (D : ℝ) := by
        have h2 : (T : ℝ) * ((5 / 4 : ℝ) * B) ≤ (6 * (D : ℝ) / (M : ℝ) + 1) * ((5 / 4 : ℝ) * B) :=
          mul_le_mul_of_nonneg_right hT_hi.le (by positivity)
        linarith only [h2, hdiv, hB_le_D]
      exact le_trans (mul_le_mul_of_nonneg_left hlog_Nk (by positivity)) h1
    have hg_term : (((L₁ - 1) * (M - 1) : ℕ) : ℝ) * g ≤ (1 / 3 : ℝ) * (D : ℝ) := by
      have h1 : (((L₁ - 1) * (M - 1) : ℕ) : ℝ) ≤ (L₁ : ℝ) * (M : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      have h2 : (L₁ : ℝ) * (M : ℝ) * g ≤ (1 / 3 : ℝ) * ((L₁ : ℝ) * (L₂ : ℝ)) := by
        have h3 := mul_le_mul_of_nonneg_left hL2_lo (show (0 : ℝ) ≤ (L₁ : ℝ) by positivity)
        linarith only [h3]
      rw [hD_cast]
      have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ g)
      linarith only [h2, h3]
    have hh_term : (((L₂ - 1) * (M - 1) : ℕ) : ℝ) * h ≤ (1 / 3 : ℝ) * (D : ℝ) := by
      have h1 : (((L₂ - 1) * (M - 1) : ℕ) : ℝ) ≤ (L₂ : ℝ) * (M : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      have h2 : (L₂ : ℝ) * (M : ℝ) * h ≤ (1 / 3 : ℝ) * ((L₁ : ℝ) * (L₂ : ℝ)) := by
        have h3 := mul_le_mul_of_nonneg_left hL1_lo (show (0 : ℝ) ≤ (L₂ : ℝ) by positivity)
        linarith only [h3]
      rw [hD_cast]
      have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ h)
      linarith only [h2, h3]
    have hlhs_ge : (14 / 10 : ℝ) * (D : ℝ) * (D : ℝ) ≤ ((3 * D * (D + 1 - 2 * T) / 2 : ℕ) : ℝ) := by
      have heven : 2 ∣ 3 * D * (D + 1 - 2 * T) := by
        rcases Nat.even_or_odd D with ⟨d', hd'⟩ | ⟨d', hd'⟩
        · exact ⟨3 * d' * (D + 1 - 2 * T), by rw [hd']; ring⟩
        · have : D + 1 - 2 * T = 2 * (d' + 1 - T) := by omega
          exact ⟨3 * D * (d' + 1 - T), by rw [this]; ring⟩
      have hdiv_eq : ((3 * D * (D + 1 - 2 * T) / 2 : ℕ) : ℝ) =
          (3 / 2 : ℝ) * (D : ℝ) * ((D : ℝ) + 1 - 2 * (T : ℝ)) := by
        have h2 : 2 * (3 * D * (D + 1 - 2 * T) / 2) = 3 * D * (D + 1 - 2 * T) := Nat.mul_div_cancel' heven
        have h2R : (2 : ℝ) * ((3 * D * (D + 1 - 2 * T) / 2 : ℕ) : ℝ) =
            3 * (D : ℝ) * ((D : ℝ) + 1 - 2 * (T : ℝ)) := by
          have hcast : ((2 * (3 * D * (D + 1 - 2 * T) / 2) : ℕ) : ℝ) =
              ((3 * D * (D + 1 - 2 * T) : ℕ) : ℝ) := by exact_mod_cast h2
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * T ≤ D + 1)] at hcast
          push_cast at hcast; exact hcast
        linarith only [h2R]
      rw [hdiv_eq]
      have h2T_le : 2 * (T : ℝ) ≤ (1 / 20 : ℝ) * (D : ℝ) := by linarith only [hT_hi, h6DM_le, hD_ge_1000000]
      have hfac : (14 / 10 : ℝ) * (D : ℝ) ≤ (3 / 2 : ℝ) * ((D : ℝ) + 1 - 2 * (T : ℝ)) := by linarith only [h2T_le]
      have hmul := mul_le_mul_of_nonneg_left hfac hD_pos.le
      linarith only [hmul]
    have hrhs_le : (D : ℝ) * Real.logb 2 (D : ℝ) +
        (D : ℝ) * ((T : ℝ) * Real.logb 2 ((L₁ + L₂ * k : ℕ) : ℝ) +
          (((L₁ - 1) * (M - 1) : ℕ) : ℝ) * g + (((L₂ - 1) * (M - 1) : ℕ) : ℝ) * h) ≤
        (12 / 10 : ℝ) * (D : ℝ) * (D : ℝ) := by
      have hsum_in : Real.logb 2 (D : ℝ) +
          ((T : ℝ) * Real.logb 2 ((L₁ + L₂ * k : ℕ) : ℝ) +
            (((L₁ - 1) * (M - 1) : ℕ) : ℝ) * g + (((L₂ - 1) * (M - 1) : ℕ) : ℝ) * h) ≤
          (12 / 10 : ℝ) * (D : ℝ) := by linarith only [hlogD_le, hT_term, hg_term, hh_term]
      have hmul := mul_le_mul_of_nonneg_left hsum_in hD_pos.le
      linarith only [hmul]
    have hD2_pos : (0 : ℝ) < (D : ℝ) * (D : ℝ) := mul_pos hD_pos hD_pos
    linarith only [hlhs_ge, hlog_ineq, hrhs_le, hD2_pos]
  have h3D_le : (3 * (D : ℝ)) ≤ (691203 / 100 : ℝ) * g * h * B ^ 2 := by
    have hM_mul : (M : ℝ) ≤ (1600001 / 100000 : ℝ) * B := by linarith only [hM_hi, hB_ge]
    have hL1_mul : (L₁ : ℝ) ≤ (480001 / 10000 : ℝ) * h * B := by
      have h1 : 3 * (M : ℝ) * h ≤ 3 * ((1600001 / 100000 : ℝ) * B) * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_mul (by norm_num)) (by positivity)
      have h2 : (1 : ℝ) ≤ (7 / 100000 : ℝ) * h * B := by nlinarith only [hB_ge, hh_ge4]
      linarith only [hL1_hi, h1, h2]
    have hL2_mul : (L₂ : ℝ) ≤ (480001 / 10000 : ℝ) * g * B := by
      have h1 : 3 * (M : ℝ) * g ≤ 3 * ((1600001 / 100000 : ℝ) * B) * g :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_mul (by norm_num)) (by positivity)
      have h2 : (1 : ℝ) ≤ (7 / 100000 : ℝ) * g * B := by nlinarith only [hB_ge, hg_gt3]
      linarith only [hL2_hi, h1, h2]
    have hD_mul : (D : ℝ) ≤ (480001 / 10000 : ℝ) ^ 2 * g * h * B ^ 2 := by
      rw [hD_cast]
      have h1 := mul_le_mul hL1_mul hL2_mul (by positivity) (by positivity)
      linarith only [h1]
    have hnum : 3 * (480001 / 10000 : ℝ) ^ 2 ≤ (691203 / 100 : ℝ) := by norm_num
    have h2 := mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ g * h * B ^ 2 by positivity)
    linarith only [hD_mul, h2]
  have hB_le_m : B ≤ Real.logb 2 ((2 * k + r : ℕ) : ℝ) := by
    refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) ?_
    exact_mod_cast (by omega : k ≤ 2 * k + r)
  have hVR : (V : ℝ) ≤ 3 * (D : ℝ) := by exact_mod_cast le_of_lt hV_lt
  have hB2_le : B ^ 2 ≤ (Real.logb 2 ((2 * k + r : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hB_pos.le hB_le_m 2
  have hgh_pos : 0 ≤ (691203 / 100 : ℝ) * g * h := by positivity
  exact le_trans hVR (le_trans h3D_le (mul_le_mul_of_nonneg_left hB2_le hgh_pos))

/-- **Pillar 1, Theorem 3 (`theorem_zero_axiom_bugeaud_laurent_v2_bound`).**
**ZERO-`ℚ_2`, ZERO-ANALYSIS, PURE-INTEGER BUGEAUD–LAURENT THEOREM (Wave 275D Theorem A1):**
For EVERY odd integer `q_base ≥ 3` and EVERY fixed nonzero odd pair `(r₀, c_odd)`, setting
`H := max (max c_odd.natAbs (q_base * r₀.natAbs)) 16`, there exists `m₀ : ℕ` such that for
EVERY `m ≥ m₀` with `r₀ * (q_base : ℤ) ^ m + c_odd ≠ 0`:
1. `((r₀ * (q_base : ℤ) ^ m + c_odd).natAbs.factorization 2 : ℝ) ≤ 6913 * Real.logb 2 ((q_base : ℝ) ^ 2) * Real.logb 2 (H : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2`;
2. And specifically for `q_base = 3`:
   `((r₀ * (3 : ℤ) ^ m + c_odd).natAbs.factorization 2 : ℝ) ≤ 21912 * Real.logb 2 (H : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2`! -/
theorem theorem_zero_axiom_bugeaud_laurent_v2_bound
    (q_base : ℕ) (hq_ge : 3 ≤ q_base) (hq_odd : Odd q_base)
    (r₀ c_odd : ℤ) (hr0_odd : Odd r₀) (hc_odd : Odd c_odd) :
    let H : ℕ := max (max c_odd.natAbs (q_base * r₀.natAbs)) 16
    ∃ m₀ : ℕ, ∀ m ≥ m₀, r₀ * (q_base : ℤ) ^ m + c_odd ≠ 0 →
      (((r₀ * (q_base : ℤ) ^ m + c_odd).natAbs.factorization 2 : ℕ) : ℝ) ≤
        6913 * Real.logb 2 ((q_base : ℝ) ^ 2) * Real.logb 2 (H : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 ∧
      (q_base = 3 →
        (((r₀ * (3 : ℤ) ^ m + c_odd).natAbs.factorization 2 : ℕ) : ℝ) ≤
          21912 * Real.logb 2 (H : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2) := by
  intro H
  have hH_ge16 : 16 ≤ H := le_max_right _ _
  set g : ℝ := Real.logb 2 ((q_base : ℝ) ^ 2)
  set h : ℝ := Real.logb 2 (H : ℝ)
  have hg_gt3 : (3 : ℝ) < g := three_lt_logb_two_sq hq_ge
  have hh_ge4 : (4 : ℝ) ≤ h := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (H : ℝ) := by norm_num; exact_mod_cast hH_ge16
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    dsimp only [h]; rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]; push_cast at h2; linarith
  suffices hsharp : ∃ m₀ : ℕ, ∀ m ≥ m₀, r₀ * (q_base : ℤ) ^ m + c_odd ≠ 0 →
      (((r₀ * (q_base : ℤ) ^ m + c_odd).natAbs.factorization 2 : ℕ) : ℝ) ≤
        (691203 / 100 : ℝ) * g * h * (Real.logb 2 (m : ℝ)) ^ 2 by
    obtain ⟨m₀, hm₀⟩ := hsharp
    refine ⟨m₀, fun m hm hne => ?_⟩
    have hmain := hm₀ m hm hne
    have hpos_fac : 0 ≤ g * h * (Real.logb 2 (m : ℝ)) ^ 2 := by positivity
    refine ⟨by nlinarith, fun hq3 => ?_⟩
    subst hq3
    have hg_lt : g < 466 / 147 := by dsimp only [g]; norm_num; exact logb_two_nine_lt
    have hconst_lt : (691203 / 100 : ℝ) * g < 21912 := by nlinarith
    have hfac2 : 0 ≤ h * (Real.logb 2 (m : ℝ)) ^ 2 := by positivity
    have hstep : (691203 / 100 : ℝ) * g * h * (Real.logb 2 (m : ℝ)) ^ 2 ≤
        21912 * h * (Real.logb 2 (m : ℝ)) ^ 2 := by
      have : ((691203 / 100 : ℝ) * g) * (h * (Real.logb 2 (m : ℝ)) ^ 2) ≤
          21912 * (h * (Real.logb 2 (m : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hconst_lt.le hfac2
      linarith
    exact le_trans hmain hstep
  have hparity : ∀ r : ℕ, r ≤ 1 →
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        (r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd) ≠ 0 →
        ((((r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd)).natAbs.factorization 2 : ℕ) : ℝ) ≤
          (691203 / 100 : ℝ) * g * h * (Real.logb 2 ((2 * k + r : ℕ) : ℝ)) ^ 2 := by
    intro r hr
    have hp_leH : (-c_odd).natAbs ≤ H := by
      dsimp only [H]; rw [Int.natAbs_neg]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hq_leH : (r₀ * (q_base : ℤ) ^ r).natAbs ≤ H := by
      dsimp only [H]; rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have h1 : q_base ^ r ≤ q_base := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · rw [pow_zero]; omega
        · simp
      calc r₀.natAbs * q_base ^ r ≤ r₀.natAbs * q_base := Nat.mul_le_mul_left _ h1
        _ = q_base * r₀.natAbs := mul_comm _ _
        _ ≤ max c_odd.natAbs (q_base * r₀.natAbs) := le_max_right _ _
        _ ≤ H := le_max_left _ _
    by_cases hdep : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
        |((q_base ^ 2 : ℕ) : ℚ)| ^ a * |((-c_odd : ℚ) / ((r₀ * (q_base : ℤ) ^ r : ℤ) : ℚ))| ^ b = 1
    · exact bugeaud_laurent_dep_case q_base r H hq_ge hq_odd hr r₀ c_odd hr0_odd hc_odd hH_ge16 hdep
    · push Not at hdep
      exact bugeaud_laurent_indep_case q_base r H hq_ge hq_odd hr r₀ c_odd hr0_odd hc_odd hH_ge16
        hp_leH hq_leH hdep
  obtain ⟨k₀, hk₀⟩ := hparity 0 (by omega)
  obtain ⟨k₁, hk₁⟩ := hparity 1 (by omega)
  refine ⟨2 * max k₀ k₁ + 2, fun m hm hne => ?_⟩
  set k := m / 2
  set r := m % 2
  have hm_eq : m = 2 * k + r := (Nat.div_add_mod m 2).symm
  have hr_le : r ≤ 1 := by omega
  have hrew : (r₀ * (q_base : ℤ) ^ m + c_odd).natAbs =
      ((r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd)).natAbs := by
    congr 1; rw [hm_eq, pow_add, pow_mul]; push_cast; ring
  rw [hrew]
  have hne' : (r₀ * (q_base : ℤ) ^ r) * ((q_base ^ 2 : ℕ) : ℤ) ^ k - (-c_odd) ≠ 0 := by
    intro h0; exact hne (by
      have := congrArg Int.natAbs h0
      rw [← hrew, Int.natAbs_zero] at this
      exact Int.natAbs_eq_zero.mp this)
  rw [hm_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le with hr0 | hr1
  · rw [hr0]; exact hk₀ k (by omega) (by rwa [hr0] at hne')
  · rw [hr1]; exact hk₁ k (by omega) (by rwa [hr1] at hne')

end Pillar1ZeroAxiomBugeaudLaurent

/-! ============================================================================================
## PILLAR 2 — ALL-TIME ZERO-EXCEPTION, ZERO-AXIOM POST-HORIZON TERRAS LIMITS
## (`lim_{L → ∞} TV_R(E_1(L)) = 0` AND `lim_{L → ∞} |E_p^coeff(L)| / |E_1^coeff(L)| = 0`)
============================================================================================ -/

section Pillar2ZeroAxiomAllHorizonTerrasLimits

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269
open Collatz.Wave271
open Collatz.Wave274

/-! ### Part 2A: Self-Contained Doob / `YE_polylog` / Single-Horizon Reciprocity Bridge -/

private lemma prod_le_prod_real_w275 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs (le_trans hfa hga)

private lemma theta_p_q_brackets_w275 :
    (3 / 2 : ℝ) < θ_c ∧ θ_c < 8 / 5 ∧
    (5 / 8 : ℝ) < p_c ∧ p_c < 2 / 3 ∧
    (1 / 3 : ℝ) < q_c ∧ q_c < 3 / 8 ∧
    p_c * θ_c = 1 ∧ p_c + q_c = 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hth_lo : (3 / 2 : ℝ) < θ_c := by
    unfold θ_c; rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hth_hi : θ_c < 8 / 5 := by
    unfold θ_c; rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hpth : p_c * θ_c = 1 := by unfold p_c θ_c; field_simp [hlog2_pos.ne', hlog3_pos.ne']
  have hpq : p_c + q_c = 1 := by unfold q_c; ring
  exact ⟨hth_lo, hth_hi, by nlinarith, by nlinarith, by nlinarith, by nlinarith, hpth, hpq⟩

private lemma rho9_bounds_w275 : (1 / 2000 : ℝ) < rho9 ∧ rho9 < 1 / 2 := by
  obtain ⟨_, _, hp_lo, hp_hi, hq_lo, hq_hi, _, _⟩ := theta_p_q_brackets_w275
  unfold rho9
  have hp3_lo : (5 / 8 : ℝ) ^ 3 < p_c ^ 3 := pow_lt_pow_left₀ hp_lo (by norm_num) (by norm_num)
  have hq6_lo : (1 / 3 : ℝ) ^ 6 < q_c ^ 6 := pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num)
  have hp3_hi : p_c ^ 3 < (2 / 3 : ℝ) ^ 3 := pow_lt_pow_left₀ hp_hi (by linarith) (by norm_num)
  have hq6_hi : q_c ^ 6 < (3 / 8 : ℝ) ^ 6 := pow_lt_pow_left₀ hq_hi (by linarith) (by norm_num)
  constructor
  · have hprod : (5 / 8 : ℝ) ^ 3 * (1 / 3 : ℝ) ^ 6 < p_c ^ 3 * q_c ^ 6 :=
      mul_lt_mul'' hp3_lo hq6_lo (by positivity) (by positivity)
    linarith
  · have hprod : p_c ^ 3 * q_c ^ 6 < (2 / 3 : ℝ) ^ 3 * (3 / 8 : ℝ) ^ 6 :=
      mul_lt_mul'' hp3_hi hq6_hi (by positivity) (by positivity)
    linarith

private lemma doobG_false_eq_doobH_w275 (rem : ℕ) (par : Bool) (x : ℝ) :
    doobG rem false par x = doobH rem x := by
  induction rem generalizing par x with
  | zero => rfl
  | succ rem ih =>
    unfold doobH doobG
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_and]
      rw [ih par (x + 1), ih (!par) (x + 1 - θ_c), ih false (x + 1), ih (!false) (x + 1 - θ_c)]
    · simp only [hx, ↓reduceIte]

private lemma bitProb_nonneg_w275 {B : ℕ} (b : Fin B → Bool) : 0 ≤ bitProb b := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w275
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

private lemma doobW_nonneg_w275 {B : ℕ} (x : ℝ) (b : Fin B → Bool) : 0 ≤ doobW x b := by
  unfold doobW; split_ifs with h
  · have hB := h B le_rfl
    exact mul_nonneg (bitProb_nonneg_w275 b) (by linarith)
  · exact le_rfl

private lemma doobW_filter_mono_w275 {B_end : ℕ} (x₀ : ℝ)
    {P Q : (Fin B_end → Bool) → Prop} {hp : DecidablePred P} {hq : DecidablePred Q}
    (himp : ∀ b, P b → Q b) :
    ∑ b ∈ @Finset.filter _ P hp Finset.univ, doobW x₀ b ≤
      ∑ b ∈ @Finset.filter _ Q hq Finset.univ, doobW x₀ b := by
  let _ : DecidablePred P := hp
  let _ : DecidablePred Q := hq
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp b (Finset.mem_filter.mp hb).2⟩)
    (fun b _ _ => doobW_nonneg_w275 x₀ b)

private lemma doobH_eq_sum_w275 (B : ℕ) (x : ℝ) :
    doobH B x = ∑ b : Fin B → Bool, doobW x b := by
  induction B generalizing x with
  | zero =>
    unfold doobH doobG
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    unfold doobW bitProb prefSurv prefHeight
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Nat.cast_zero, add_zero, Finset.filter_empty, Finset.card_empty, zero_mul, sub_zero]
      have hall : ∀ s : ℕ, s ≤ 0 → 0 < x + (s : ℝ) := fun s hs => by
        have hs0 : s = 0 := by omega
        rw [hs0, Nat.cast_zero, add_zero]; exact hx
      rw [ite_eq_left hall]
    · simp only [hx, ↓reduceIte]
      rw [ite_eq_right (fun h => hx (by simpa using h 0 le_rfl))]
  | succ B ih =>
    have hsplit : ∑ b : Fin (B + 1) → Bool, doobW x b =
        (∑ b' : Fin B → Bool, doobW x (Fin.cons false b')) +
        (∑ b' : Fin B → Bool, doobW x (Fin.cons true b')) := by
      have hη : ∀ b : Fin (B + 1) → Bool,
          Fin.cons (α := fun _ => Bool) (b 0) (fun i => b i.succ) = b := fun b => by
        ext i; cases i using Fin.cases <;> rfl
      let eCons : (Fin (B + 1) → Bool) ≃ Bool × (Fin B → Bool) :=
        { toFun := fun b => (b 0, fun i => b i.succ)
          invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          left_inv := hη
          right_inv := fun p => by ext <;> simp }
      rw [Fintype.sum_equiv eCons (doobW x)
        (fun p => doobW x (Fin.cons (α := fun _ => Bool) p.1 p.2))
        (fun b => congrArg (doobW x) (hη b).symm),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hheight_cons : ∀ (bit : Bool) (b' : Fin B → Bool) (s : ℕ),
        prefHeight x (Fin.cons (α := fun _ => Bool) bit b') (s + 1) =
          prefHeight (x + 1 - if bit = true then θ_c else 0) b' s := by
      intro bit b' s; unfold prefHeight
      have hcard : (Finset.univ.filter (fun i : Fin (B + 1) =>
            i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
          (if bit = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card := by
        have h1 : (Finset.univ.filter (fun i : Fin (B + 1) =>
              i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
            ∑ i : Fin (B + 1), if i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        have h2 : (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card =
            ∑ i : Fin B, if i.val < s ∧ b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [h1, h2, Fin.sum_univ_succ]; simp
      rw [hcard]; push_cast; split_ifs <;> ring
    have hsurv_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        prefSurv x (Fin.cons bit b') ↔
          (0 < x ∧ prefSurv (x + 1 - if bit = true then θ_c else 0) b') := by
      intro bit b'; unfold prefSurv; constructor
      · intro h; refine ⟨by simpa [prefHeight] using h 0 (Nat.zero_le _), fun s hs => ?_⟩
        rw [← hheight_cons bit b' s]; exact h (s + 1) (by omega)
      · rintro ⟨hx', h'⟩ s hs
        cases s with
        | zero => simpa [prefHeight] using hx'
        | succ s => rw [hheight_cons bit b' s]; exact h' s (by omega)
    have hW_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        doobW x (Fin.cons bit b') =
          if 0 < x then
            (if bit = true then p_c else q_c) * doobW (x + 1 - if bit = true then θ_c else 0) b'
          else 0 := by
      intro bit b'; unfold doobW bitProb
      rw [hsurv_cons bit b', hheight_cons bit b' B, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      by_cases hx : 0 < x
      · simp only [hx, true_and, ↓reduceIte]; split_ifs <;> ring
      · simp only [hx, false_and, ↓reduceIte]
    rw [hsplit]
    unfold doobH doobG
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_and]
      rw [doobG_false_eq_doobH_w275, doobG_false_eq_doobH_w275, ih (x + 1), ih (x + 1 - θ_c)]
      simp_rw [hW_cons, ite_eq_left hx]
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Finset.mul_sum]
    · simp only [hx, ↓reduceIte]
      simp_rw [hW_cons, ite_eq_right hx]; simp

private def glueBits_w275 {B k : ℕ} (hk : k ≤ B) (b_pre : Fin k → Bool) (s : Fin (B - k) → Bool) :
    Fin B → Bool :=
  fun i => if h : i.val < k then b_pre ⟨i.val, h⟩ else s ⟨i.val - k, by omega⟩

private lemma prefHeight_glue_le_w275 {B k : ℕ} (hk : k ≤ B) (x : ℝ)
    (b_pre : Fin k → Bool) (s : Fin (B - k) → Bool) (t : ℕ) (ht : t ≤ k) :
    prefHeight x (glueBits_w275 hk b_pre s) t = prefHeight x b_pre t := by
  unfold prefHeight; congr 2; congr 1
  refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
  · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
    simpa [glueBits_w275, show i.val < k by omega] using h2
  · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
    simpa [glueBits_w275, j.isLt] using h2

private lemma prefHeight_glue_add_w275 {B k : ℕ} (hk : k ≤ B) (x : ℝ)
    (b_pre : Fin k → Bool) (s : Fin (B - k) → Bool) (t : ℕ) (ht : t ≤ B - k) :
    prefHeight x (glueBits_w275 hk b_pre s) (k + t) = prefHeight (prefHeight x b_pre k) s t := by
  unfold prefHeight
  have hcard : (Finset.univ.filter (fun i : Fin B => i.val < k + t ∧ glueBits_w275 hk b_pre s i = true)).card =
      (Finset.univ.filter (fun i : Fin k => i.val < k ∧ b_pre i = true)).card +
      (Finset.univ.filter (fun j : Fin (B - k) => j.val < t ∧ s j = true)).card := by
    have hsplit : Finset.univ.filter (fun i : Fin B => i.val < k + t ∧ glueBits_w275 hk b_pre s i = true) =
        (Finset.univ.filter (fun i : Fin B => i.val < k ∧ glueBits_w275 hk b_pre s i = true)) ∪
        (Finset.univ.filter (fun i : Fin B => k ≤ i.val ∧ i.val < k + t ∧ glueBits_w275 hk b_pre s i = true)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hik : i.val < k
        · exact Or.inl ⟨hik, h2⟩
        · exact Or.inr ⟨by omega, h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨h1, h2⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin B => i.val < k ∧ glueBits_w275 hk b_pre s i = true))
        (Finset.univ.filter (fun i : Fin B => k ≤ i.val ∧ i.val < k + t ∧ glueBits_w275 hk b_pre s i = true)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
        simpa [glueBits_w275, h1] using h2
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hjlt := j.isLt
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
        simpa [glueBits_w275, j.isLt] using h2
    · refine Finset.card_bij (fun i hi => ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2.1; have := (Finset.mem_filter.mp hi).2.2.1; omega⟩) ?_ ?_ ?_
      · intro i hi; have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        simpa [glueBits_w275, show ¬ (i.val < k) by omega] using h3
      · intro i₁ h1 i₂ h2 heq
        have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2.1
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hjlt := j.isLt
        refine ⟨⟨k + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩⟩,
          Fin.ext (by dsimp only; omega)⟩
        simpa [glueBits_w275, show ¬ (k + j.val < k) by omega] using h2
  rw [hcard]; push_cast; ring

private lemma bitProb_glue_w275 {B k : ℕ} (hk : k ≤ B) (b_pre : Fin k → Bool)
    (s : Fin (B - k) → Bool) :
    bitProb (glueBits_w275 hk b_pre s) = bitProb b_pre * bitProb s := by
  unfold bitProb
  have hB : k + (B - k) = B := Nat.add_sub_cancel' hk
  have heq := Fintype.prod_equiv (finCongr hB)
    (fun i : Fin (k + (B - k)) => if glueBits_w275 hk b_pre s (Fin.cast hB i) = true then p_c else q_c)
    (fun i : Fin B => if glueBits_w275 hk b_pre s i = true then p_c else q_c) (fun _ => rfl)
  rw [← heq, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => by simp [glueBits_w275, j.isLt]
  · refine Finset.prod_congr rfl fun j _ => by simp [glueBits_w275, show ¬ (k + j.val < k) by omega]

private lemma doobW_glue_w275 {B k : ℕ} (hk : k ≤ B) (x : ℝ)
    (b_pre : Fin k → Bool) (hpre : prefSurv x b_pre) (s : Fin (B - k) → Bool) :
    doobW x (glueBits_w275 hk b_pre s) = bitProb b_pre * doobW (prefHeight x b_pre k) s := by
  have hsurv : prefSurv x (glueBits_w275 hk b_pre s) ↔ prefSurv (prefHeight x b_pre k) s := by
    unfold prefSurv; constructor
    · intro h t ht; rw [← prefHeight_glue_add_w275 hk x b_pre s t ht]; exact h (k + t) (by omega)
    · intro h t ht
      by_cases htk : t ≤ k
      · rw [prefHeight_glue_le_w275 hk x b_pre s t htk]; exact hpre t htk
      · rw [show t = k + (t - k) by omega, prefHeight_glue_add_w275 hk x b_pre s (t - k) (by omega)]
        exact h (t - k) (by omega)
  unfold doobW
  have hHB : prefHeight x (glueBits_w275 hk b_pre s) B = prefHeight (prefHeight x b_pre k) s (B - k) := by
    have := prefHeight_glue_add_w275 hk x b_pre s (B - k) le_rfl
    rwa [Nat.add_sub_cancel' hk] at this
  rw [hsurv, bitProb_glue_w275, hHB]; split_ifs <;> ring

private lemma sum_doobW_fiber_w275 {B k : ℕ} (hk : k ≤ B) (x : ℝ) (b_pre : Fin k → Bool) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin k, b ⟨i.val, by omega⟩ = b_pre i),
      doobW x b =
    if prefSurv x b_pre then bitProb b_pre * doobH (B - k) (prefHeight x b_pre k) else 0 := by
  by_cases hpre : prefSurv x b_pre
  · rw [ite_eq_left hpre, doobH_eq_sum_w275, Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => fun j : Fin (B - k) => b ⟨k + j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_filter.mp hb₁).2; have h2 := (Finset.mem_filter.mp hb₂).2
      ext i
      by_cases hik : i.val < k
      · exact (h1 ⟨i.val, hik⟩).trans (h2 ⟨i.val, hik⟩).symm
      · have := congrFun heq ⟨i.val - k, by omega⟩
        dsimp only at this
        have hidx : (⟨k + (i.val - k), by omega⟩ : Fin B) = i := Fin.ext (by dsimp; omega)
        rwa [hidx] at this
    · intro s _
      refine ⟨glueBits_w275 hk b_pre s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [glueBits_w275, i.isLt]⟩, ?_⟩
      ext j; simp [glueBits_w275, show ¬ (k + j.val < k) by omega]
    · intro b hb
      have hb_pre := (Finset.mem_filter.mp hb).2
      have hbg : b = glueBits_w275 hk b_pre (fun j : Fin (B - k) => b ⟨k + j.val, by omega⟩) := by
        ext i; dsimp only [glueBits_w275]; split_ifs with hik
        · exact hb_pre ⟨i.val, hik⟩
        · congr 1; exact Fin.ext (by dsimp; omega)
      conv_lhs => rw [hbg]
      exact doobW_glue_w275 hk x b_pre hpre _
  · rw [ite_eq_right hpre]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_pre := (Finset.mem_filter.mp hb).2
    unfold doobW; rw [ite_eq_right]
    intro hsurv; apply hpre; intro s hs
    have hbg : b = glueBits_w275 hk b_pre (fun j : Fin (B - k) => b ⟨k + j.val, by omega⟩) := by
      ext i; dsimp only [glueBits_w275]; split_ifs with hik
      · exact hb_pre ⟨i.val, hik⟩
      · congr 1; exact Fin.ext (by dsimp; omega)
    have := hsurv s (by omega)
    rwa [hbg, prefHeight_glue_le_w275 hk x b_pre _ s hs] at this

private lemma single_window_doob_lower_w275 {B : ℕ} (x : ℝ) (y : ℕ) (hy1 : 5 ≤ y) (hy2 : y + 3 < B)
    (b_pre : Fin (y - 5) → Bool) :
    rho9 * (∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin (y - 5), b ⟨i.val, by omega⟩ = b_pre i),
        doobW x b) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool =>
          (∀ i : Fin (y - 5), b ⟨i.val, by omega⟩ = b_pre i) ∧ isActiveWin9 b y),
        doobW x b := by
  obtain ⟨hth_lo, hth_hi, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w275
  have hkB : y - 5 ≤ B := by omega
  rw [sum_doobW_fiber_w275 hkB x b_pre]
  let k := y - 5
  by_cases hpre : prefSurv x b_pre
  · rw [ite_eq_left hpre]
    set x_k : ℝ := prefHeight x b_pre k
    have hxk_pos : 0 < x_k := hpre k le_rfl
    set rem := B - k
    set rem2 := B - (k + 9)
    let patA : Fin 9 → Bool := fun j => decide (j.val = 5 ∨ j.val = 6 ∨ j.val = 8)
    let patB : Fin 9 → Bool := fun j => decide (j.val = 5 ∨ j.val = 7 ∨ j.val = 8)
    let mkExt : (Fin 9 → Bool) → (Fin rem2 → Bool) → (Fin B → Bool) := fun pat tail =>
      glueBits_w275 hkB b_pre (fun j : Fin rem =>
        if h : j.val < 9 then pat ⟨j.val, h⟩ else tail ⟨j.val - 9, by omega⟩)
    have hmk_prop : ∀ pat : Fin 9 → Bool, pat = patA ∨ pat = patB → ∀ tail : Fin rem2 → Bool,
        (∀ i : Fin k, mkExt pat tail ⟨i.val, by omega⟩ = b_pre i) ∧
        isActiveWin9 (mkExt pat tail) y ∧
        doobW x (mkExt pat tail) = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobW (x_k + 9 - 3 * θ_c) tail := by
      intro pat hpat tail
      set s : Fin rem → Bool := fun j => if h : j.val < 9 then pat ⟨j.val, h⟩ else tail ⟨j.val - 9, by omega⟩
      have hpre_ok : ∀ i : Fin k, mkExt pat tail ⟨i.val, by omega⟩ = b_pre i := fun i => by
        dsimp only [mkExt, glueBits_w275]
        rw [dite_eq_left i.isLt]
      have hwin_ok : isActiveWin9 (mkExt pat tail) y := by
        refine ⟨hy1, hy2, ?_⟩
        have hidx : ∀ r : ℕ, (hr : r < 9) → mkExt pat tail ⟨k + r, by omega⟩ = pat ⟨r, hr⟩ := fun r hr => by
          dsimp only [mkExt, glueBits_w275]
          rw [dite_eq_right (by dsimp only [k]; omega), dite_eq_left (by dsimp only [k]; omega)]
          congr 1; exact Fin.ext (by dsimp only [k]; omega)
        have heq0 : (⟨y - 5, by omega⟩ : Fin B) = ⟨k + 0, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq1 : (⟨y - 4, by omega⟩ : Fin B) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq2 : (⟨y - 3, by omega⟩ : Fin B) = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq3 : (⟨y - 2, by omega⟩ : Fin B) = ⟨k + 3, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq4 : (⟨y - 1, by omega⟩ : Fin B) = ⟨k + 4, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq5 : (⟨y, by omega⟩ : Fin B) = ⟨k + 5, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq6 : (⟨y + 1, by omega⟩ : Fin B) = ⟨k + 6, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq7 : (⟨y + 2, by omega⟩ : Fin B) = ⟨k + 7, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq8 : (⟨y + 3, by omega⟩ : Fin B) = ⟨k + 8, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8,
          hidx 0 (by omega), hidx 1 (by omega), hidx 2 (by omega), hidx 3 (by omega), hidx 4 (by omega),
          hidx 5 (by omega), hidx 6 (by omega), hidx 7 (by omega), hidx 8 (by omega)]
        rcases hpat with rfl | rfl <;> simp [patA, patB]
      have hpat_prob : bitProb pat = p_c ^ 3 * q_c ^ 6 := by
        rcases hpat with rfl | rfl <;>
          (unfold bitProb; rw [Fin.prod_univ_succ, Fin.prod_univ_eight]; simp [patA, patB]; ring)
      have hpat_cnt9 : (Finset.univ.filter (fun j : Fin 9 => pat j = true)).card = 3 := by
        rcases hpat with rfl | rfl <;> decide
      have hpat_surv : prefSurv x_k pat := by
        intro t ht; unfold prefHeight
        have hcnt_le : (Finset.univ.filter (fun j : Fin 9 => j.val < t ∧ pat j = true)).card ≤
            if t ≤ 5 then 0 else if t ≤ 6 then 1 else if t ≤ 8 then 2 else 3 := by
          rcases hpat with rfl | rfl <;> (interval_cases t <;> decide)
        have hcnt_r : ((Finset.univ.filter (fun j : Fin 9 => j.val < t ∧ pat j = true)).card : ℝ) ≤
            ((if t ≤ 5 then 0 else if t ≤ 6 then 1 else if t ≤ 8 then 2 else 3 : ℕ) : ℝ) := by
          exact_mod_cast hcnt_le
        split_ifs at hcnt_r with h5 h6 h8
        · have h0 : ((Finset.univ.filter (fun j : Fin 9 => j.val < t ∧ pat j = true)).card : ℝ) ≤ 0 := by
            simpa using hcnt_r
          nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
        · have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 6 ≤ t by omega)
          push_cast at hcnt_r; nlinarith
        · have : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 7 ≤ t by omega)
          push_cast at hcnt_r; nlinarith
        · have : (9 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 9 ≤ t by omega)
          push_cast at hcnt_r; nlinarith
      have hpat_h9 : prefHeight x_k pat 9 = x_k + 9 - 3 * θ_c := by
        unfold prefHeight
        have : (Finset.univ.filter (fun j : Fin 9 => j.val < 9 ∧ pat j = true)).card = 3 := by
          rw [← hpat_cnt9]; exact congrArg Finset.card (by ext j; simp)
        rw [this]; push_cast; ring
      have hs_eq : s = glueBits_w275 (show 9 ≤ rem by omega) pat (fun j : Fin (rem - 9) => tail ⟨j.val, by omega⟩) := by
        ext j; by_cases hj : j.val < 9 <;> simp [s, glueBits_w275, hj]
      have htail_doob : doobW (x_k + 9 - 3 * θ_c) (fun j : Fin (rem - 9) => tail ⟨j.val, by omega⟩) =
          doobW (x_k + 9 - 3 * θ_c) tail := by
        have hreidx : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Fin n₂ → Bool),
            doobW (x_k + 9 - 3 * θ_c) (fun j : Fin n₁ => f ⟨j.val, by omega⟩) = doobW (x_k + 9 - 3 * θ_c) f := by
          intro n₁ n₂ hn f; subst hn; rfl
        exact hreidx (by omega) tail
      refine ⟨hpre_ok, hwin_ok, ?_⟩
      change doobW x (glueBits_w275 hkB b_pre s) = _
      rw [doobW_glue_w275 hkB x b_pre hpre s, hs_eq, doobW_glue_w275 (show 9 ≤ rem by omega) x_k pat hpat_surv,
        hpat_prob, hpat_h9, htail_doob]
      ring
    set S_act := Finset.univ.filter (fun b : Fin B → Bool =>
        (∀ i : Fin k, b ⟨i.val, by omega⟩ = b_pre i) ∧ isActiveWin9 b y)
    set ImA := Finset.univ.image (mkExt patA)
    set ImB := Finset.univ.image (mkExt patB)
    have hsubA : ImA ⊆ S_act := fun b hb => by
      rcases Finset.mem_image.mp hb with ⟨tail, _, rfl⟩
      have hp := hmk_prop patA (Or.inl rfl) tail
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
    have hsubB : ImB ⊆ S_act := fun b hb => by
      rcases Finset.mem_image.mp hb with ⟨tail, _, rfl⟩
      have hp := hmk_prop patB (Or.inr rfl) tail
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
    have hdisjAB : Disjoint ImA ImB := by
      rw [Finset.disjoint_left]; intro b hA hB
      rcases Finset.mem_image.mp hA with ⟨tA, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨tB, _, heq⟩
      have hval := congrFun heq ⟨y + 1, by omega⟩
      simp [mkExt, glueBits_w275, patA, patB, k, show ¬ (y + 1 < y - 5) by omega,
        show y + 1 - (y - 5) = 6 by omega] at hval
    have hinj : ∀ pat : Fin 9 → Bool, Function.Injective (mkExt pat) := by
      intro pat t1 t2 heq; ext j
      have hval := congrFun heq ⟨k + (9 + j.val), by omega⟩
      dsimp only [mkExt, glueBits_w275] at hval
      rw [dite_eq_right (by dsimp only [k]; omega), dite_eq_right (by dsimp only [k]; omega),
        dite_eq_right (by dsimp only [k]; omega), dite_eq_right (by dsimp only [k]; omega)] at hval
      have hj1 : (⟨k + (9 + j.val) - (y - 5) - 9, by omega⟩ : Fin rem2) = j := Fin.ext (by dsimp only [k]; omega)
      simpa only [hj1] using hval
    have hsumA : ∑ b ∈ ImA, doobW x b = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobH rem2 (x_k + 9 - 3 * θ_c) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj patA h), doobH_eq_sum_w275, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ => (hmk_prop patA (Or.inl rfl) tail).2.2
    have hsumB : ∑ b ∈ ImB, doobW x b = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobH rem2 (x_k + 9 - 3 * θ_c) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj patB h), doobH_eq_sum_w275, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ => (hmk_prop patB (Or.inr rfl) tail).2.2
    have hge_AB : bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c) ≤ ∑ b ∈ S_act, doobW x b := by
      calc bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c)
          = (∑ b ∈ ImA, doobW x b) + (∑ b ∈ ImB, doobW x b) := by rw [hsumA, hsumB]; unfold rho9; ring
        _ = ∑ b ∈ ImA ∪ ImB, doobW x b := (Finset.sum_union hdisjAB).symm
        _ ≤ ∑ b ∈ S_act, doobW x b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsubA hsubB)
                (fun b _ _ => doobW_nonneg_w275 x b)
    have hdoob_cmp : doobH rem x_k ≤ doobH rem2 (x_k + 9 - 3 * θ_c) := by
      have ⟨_, hhi⟩ := theorem_doob_h_transform_ballot_sandwich.1 rem false false x_k hxk_pos
      have ⟨hlo, _⟩ := theorem_doob_h_transform_ballot_sandwich.1 rem2 false false (x_k + 9 - 3 * θ_c) (by linarith)
      change doobH rem x_k ≤ x_k + 1 at hhi
      change x_k + 9 - 3 * θ_c < doobH rem2 (x_k + 9 - 3 * θ_c) at hlo
      linarith
    have hrho_nn : 0 ≤ rho9 := le_of_lt (lt_trans (by norm_num) rho9_bounds_w275.1)
    calc rho9 * (bitProb b_pre * doobH rem x_k)
        = bitProb b_pre * rho9 * doobH rem x_k := by ring
      _ ≤ bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c) :=
          mul_le_mul_of_nonneg_left hdoob_cmp (mul_nonneg (bitProb_nonneg_w275 b_pre) hrho_nn)
      _ ≤ ∑ b ∈ S_act, doobW x b := hge_AB
  · rw [ite_eq_right hpre, mul_zero]
    exact Finset.sum_nonneg fun b _ => doobW_nonneg_w275 x b

private lemma abs_cos_add_int_pi_w275 (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * Real.pi)| = |Real.cos x| := by
  have h := Real.cos_add_int_mul_pi x k
  rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma abs_cos_pi_le_of_isBadPhase_w275 {t δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hbad : isBadPhase t δ) :
    |Real.cos (Real.pi * t)| ≤ 1 - 2 * δ ^ 2 := by
  set n : ℤ := round t
  set d : ℝ := t - (n : ℝ)
  have hd_le : |d| ≤ 1 / 2 := abs_sub_round t
  have hd_ge : δ ≤ |d| := hbad n
  have hrew : Real.pi * t = Real.pi * d + (n : ℝ) * Real.pi := by dsimp only [d]; ring
  rw [hrew, abs_cos_add_int_pi_w275]
  have hcos_abs : |Real.cos (Real.pi * d)| = Real.cos (Real.pi * |d|) := by
    have heq : Real.cos (Real.pi * d) = Real.cos (Real.pi * |d|) := by
      rcases le_total 0 d with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
    rw [heq, abs_of_nonneg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg d],
      by nlinarith [Real.pi_pos, hd_le]⟩
  rw [hcos_abs]
  have hmono : Real.cos (Real.pi * |d|) ≤ Real.cos (Real.pi * δ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, hd_le])
      (mul_le_mul_of_nonneg_left hd_ge Real.pi_pos.le)
  have hhalf : Real.cos (Real.pi * δ) = 1 - 2 * (Real.sin (Real.pi * δ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul' (Real.pi * δ / 2)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * δ / 2)
    rw [show 2 * (Real.pi * δ / 2) = Real.pi * δ by ring] at h1
    linarith
  have hsin_ge : δ ≤ Real.sin (Real.pi * δ / 2) := by
    have h1 := Real.mul_le_sin (show 0 ≤ Real.pi * δ / 2 by positivity)
      (by nlinarith [Real.pi_pos, hδ4])
    have hsimp : 2 / Real.pi * (Real.pi * δ / 2) = δ := by field_simp [Real.pi_pos.ne']
    rwa [hsimp] at h1
  have hsq : δ ^ 2 ≤ (Real.sin (Real.pi * δ / 2)) ^ 2 := pow_le_pow_left₀ hδ0.le hsin_ge 2
  linarith

private lemma bad_win9_count_lt_of_cos_prod_gt_w275 {E B_end : ℕ}
    (A₀ B_eff R_pow v M₀ : ℕ) (c_odd : ℤ) (b : Fin B_end → Bool) (z : ZMod (2 ^ E))
    (ε δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hM0 : (1 - 2 * δ ^ 2) ^ M₀ ≤ ε / 2)
    (hprod : ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z) :
    ((Finset.Icc A₀ B_eff).filter (fun y =>
        isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ)).card < M₀ := by
  by_contra hge; push Not at hge
  set S_bad := (Finset.Icc A₀ B_eff).filter (fun y =>
    isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ)
  set S_act := (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y)
  have hsub : S_bad ⊆ S_act := fun y hy => by
    have ⟨hI, ha, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hI, ha⟩
  have hle1 : win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤
      ∏ y ∈ S_bad, |Real.cos (Real.pi * phaseAt R_pow v c_odd b z y)| := by
    unfold win9CosProd
    have hrew : ∀ y, Real.pi * ((c_odd * (3 : ℤ) ^ countLe b y : ℤ) : ℝ) * (z.val : ℝ) /
        (2 ^ (y + 3 + R_pow - v) : ℝ) = Real.pi * phaseAt R_pow v c_odd b z y := fun y => by
      unfold phaseAt; ring
    simp_rw [hrew]
    change ∏ y ∈ S_act, |Real.cos (Real.pi * phaseAt R_pow v c_odd b z y)| ≤ _
    rw [← Finset.prod_sdiff hsub]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
    simpa using prod_le_prod_real_w275 _ _ (fun _ => 1) (fun _ _ => abs_nonneg _)
      (fun _ _ => Real.abs_cos_le_one _)
  have hle2 : ∏ y ∈ S_bad, |Real.cos (Real.pi * phaseAt R_pow v c_odd b z y)| ≤
      (1 - 2 * δ ^ 2) ^ S_bad.card := by
    calc _ ≤ ∏ _y ∈ S_bad, (1 - 2 * δ ^ 2) :=
          prod_le_prod_real_w275 _ _ _ (fun _ _ => abs_nonneg _) fun y hy =>
            abs_cos_pi_le_of_isBadPhase_w275 hδ0 hδ4 (Finset.mem_filter.mp hy).2.2
      _ = (1 - 2 * δ ^ 2) ^ S_bad.card := Finset.prod_const _
  have hle3 : (1 - 2 * δ ^ 2) ^ S_bad.card ≤ (1 - 2 * δ ^ 2) ^ M₀ :=
    pow_le_pow_of_le_one (by nlinarith) (by nlinarith) hge
  linarith

private lemma isActiveWin9_congr_lt_w275 {B_end : ℕ} {b₁ b₂ : Fin B_end → Bool} {y : ℕ}
    (h : ∀ i : Fin B_end, i.val < y + 4 → b₁ i = b₂ i) :
    isActiveWin9 b₁ y ↔ isActiveWin9 b₂ y := by
  unfold isActiveWin9
  constructor <;> rintro ⟨h1, h2, c0, c1, c2, c3, c4, c5, c6, c7⟩ <;> refine ⟨h1, h2, ?_⟩
  · rw [← h ⟨y - 5, by omega⟩ (by dsimp only; omega), ← h ⟨y - 4, by omega⟩ (by dsimp only; omega),
      ← h ⟨y - 3, by omega⟩ (by dsimp only; omega), ← h ⟨y - 2, by omega⟩ (by dsimp only; omega),
      ← h ⟨y - 1, by omega⟩ (by dsimp only; omega), ← h ⟨y, by omega⟩ (by dsimp only; omega),
      ← h ⟨y + 1, by omega⟩ (by dsimp only; omega), ← h ⟨y + 2, by omega⟩ (by dsimp only; omega),
      ← h ⟨y + 3, by omega⟩ (by dsimp only; omega)]
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  · rw [h ⟨y - 5, by omega⟩ (by dsimp only; omega), h ⟨y - 4, by omega⟩ (by dsimp only; omega),
      h ⟨y - 3, by omega⟩ (by dsimp only; omega), h ⟨y - 2, by omega⟩ (by dsimp only; omega),
      h ⟨y - 1, by omega⟩ (by dsimp only; omega), h ⟨y, by omega⟩ (by dsimp only; omega),
      h ⟨y + 1, by omega⟩ (by dsimp only; omega), h ⟨y + 2, by omega⟩ (by dsimp only; omega),
      h ⟨y + 3, by omega⟩ (by dsimp only; omega)]
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

private lemma countLe_congr_lt_w275 {B_end : ℕ} {b₁ b₂ : Fin B_end → Bool} {s y : ℕ}
    (hy : y < s) (h : ∀ i : Fin B_end, i.val < s → b₁ i = b₂ i) :
    countLe b₁ y = countLe b₂ y := by
  unfold countLe; refine congrArg Finset.card ?_
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hi => by rw [h i (by omega)]

private lemma doobW_half_pow_active_blocks_le_w275 {B_end : ℕ} (x₀ : ℝ) :
    ∀ (N_blk y_start : ℕ) (_hy1 : 5 ≤ y_start) (_hy2 : y_start + 9 * N_blk ≤ B_end + 5)
      (pre : Fin (y_start - 5) → Bool),
      ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
          ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i),
        doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤
      (1 - rho9 / 2) ^ N_blk *
        ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
          ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i), doobW x₀ b := by
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w275
  have h1m_nn : 0 ≤ 1 - rho9 / 2 := by linarith
  intro N_blk
  induction N_blk with
  | zero =>
    intro y_start _ _ pre
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one, one_mul, le_rfl]
  | succ N_blk ih =>
    intro y_start hy1 hy2 pre
    have hsplit_cnt : ∀ b : Fin B_end → Bool,
        ((Finset.range (N_blk + 1)).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card =
        (if isActiveWin9 b y_start then 1 else 0) +
        ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card := by
      intro b
      have h1 : ((Finset.range (N_blk + 1)).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card =
          ∑ j ∈ Finset.range (N_blk + 1), if isActiveWin9 b (y_start + 9 * j) then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      have h2 : ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card =
          ∑ j ∈ Finset.range N_blk, if isActiveWin9 b ((y_start + 9) + 9 * j) then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h2, Finset.sum_range_succ']
      simp only [mul_zero, add_zero, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show y_start + 9 * (j + 1) = y_start + 9 + 9 * j by omega]
    set Fib := Finset.univ.filter (fun b : Fin B_end → Bool =>
      ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i)
    have hpow_split : ∀ b : Fin B_end → Bool,
        doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range (N_blk + 1)).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card =
        (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) *
          (doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card) := by
      intro b; rw [hsplit_cnt b, pow_add]
      by_cases h : isActiveWin9 b y_start
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte, pow_zero, one_mul]
    simp_rw [hpow_split]
    let proj9 : (Fin B_end → Bool) → (Fin (y_start + 4) → Bool) := fun b i => b ⟨i.val, by omega⟩
    let Ext9 : Finset (Fin (y_start + 4) → Bool) := Finset.univ.filter (fun pre9 =>
      ∀ i : Fin (y_start - 5), pre9 ⟨i.val, by omega⟩ = pre i)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Fib) (t := Ext9) (g := proj9)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)]
    have hinner : ∀ pre9 ∈ Ext9,
        ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
          (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) *
            (doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card) ≤
        (1 - rho9 / 2) ^ N_blk *
          ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
            (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b := by
      intro pre9 hpre9
      have hfib_eq : Fib.filter (fun b => proj9 b = pre9) =
          Finset.univ.filter (fun b : Fin B_end → Bool =>
            ∀ i : Fin ((y_start + 9) - 5), b ⟨i.val, by omega⟩ = pre9 ⟨i.val, by omega⟩) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fib]
        have hpre9_ext := (Finset.mem_filter.mp hpre9).2
        constructor
        · rintro ⟨_, hp⟩ i; rw [← hp]
        · intro h; refine ⟨fun i => by rw [h ⟨i.val, by have := i.isLt; omega⟩, hpre9_ext i],
            funext fun i => h ⟨i.val, by have := i.isLt; omega⟩⟩
      by_cases hne : (Fib.filter (fun b => proj9 b = pre9)).Nonempty
      · rcases hne with ⟨b₀, hb₀⟩
        have hp₀ : proj9 b₀ = pre9 := (Finset.mem_filter.mp hb₀).2
        have hconst : ∀ b ∈ Fib.filter (fun b => proj9 b = pre9),
            (isActiveWin9 b y_start ↔ isActiveWin9 b₀ y_start) := fun b hb => by
          have hp : proj9 b = pre9 := (Finset.mem_filter.mp hb).2
          exact isActiveWin9_congr_lt_w275 fun i hi => by
            have h1 := congrFun hp ⟨i.val, hi⟩; have h2 := congrFun hp₀ ⟨i.val, hi⟩
            dsimp only [proj9] at h1 h2; rw [h1, ← h2]
        have hfac : ∀ b ∈ Fib.filter (fun b => proj9 b = pre9),
            (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) =
            (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) := fun b hb => by
          rw [if_congr (hconst b hb) rfl rfl]
        have hrew1 : ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
              (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) *
                (doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card) =
            (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) *
              ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
                doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hfac b hb]
        have hrew2 : ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
              (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b =
            (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) *
              ∑ b ∈ Fib.filter (fun b => proj9 b = pre9), doobW x₀ b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hfac b hb]
        rw [hrew1, hrew2, hfib_eq]
        have hih := ih (y_start + 9) (by omega) (by omega) (fun i => pre9 ⟨i.val, by omega⟩)
        have hcoeff_nn : 0 ≤ (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) := by split_ifs <;> norm_num
        calc _ ≤ (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) *
              ((1 - rho9 / 2) ^ N_blk * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
                ∀ i : Fin ((y_start + 9) - 5), b ⟨i.val, by omega⟩ = pre9 ⟨i.val, by omega⟩), doobW x₀ b) :=
              mul_le_mul_of_nonneg_left hih hcoeff_nn
          _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.sum_empty, mul_zero]
    refine le_trans (Finset.sum_le_sum hinner) ?_
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (s := Fib) (t := Ext9) (g := proj9)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)]
    have hstep_y : ∑ b ∈ Fib, (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b ≤
        (1 - rho9 / 2) * ∑ b ∈ Fib, doobW x₀ b := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not Fib (fun b => isActiveWin9 b y_start) (doobW x₀)).symm
      have hrew : ∑ b ∈ Fib, (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b =
          (1 / 2 : ℝ) * (∑ b ∈ Fib.filter (fun b => isActiveWin9 b y_start), doobW x₀ b) +
          ∑ b ∈ Fib.filter (fun b => ¬ isActiveWin9 b y_start), doobW x₀ b := by
        rw [← Finset.sum_filter_add_sum_filter_not Fib (fun b => isActiveWin9 b y_start), Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.mp hb).2]
        · exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.mp hb).2, one_mul]
      have hlow := single_window_doob_lower_w275 (B := B_end) x₀ y_start hy1 (by omega) pre
      have hfeq : Finset.univ.filter (fun b : Fin B_end → Bool =>
            (∀ i : Fin (y_start - 5), b ⟨i.val, by have := i.isLt; omega⟩ = pre i) ∧ isActiveWin9 b y_start) =
          Fib.filter (fun b => isActiveWin9 b y_start) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fib]
      rw [hfeq] at hlow
      linarith
    rw [pow_succ]
    calc (1 - rho9 / 2) ^ N_blk * _ ≤ (1 - rho9 / 2) ^ N_blk * ((1 - rho9 / 2) * ∑ b ∈ Fib, doobW x₀ b) :=
          mul_le_mul_of_nonneg_left hstep_y (pow_nonneg h1m_nn N_blk)
      _ = _ := by ring

private lemma doobW_few_active_blocks_le_w275 {B_end : ℕ} (x₀ : ℝ) (N_blk y_start M₀ : ℕ)
    (hy1 : 5 ≤ y_start) (hy2 : y_start + 9 * N_blk ≤ B_end + 5) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
        ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤ M₀),
      doobW x₀ b ≤
    (2 : ℝ) ^ M₀ * (1 - rho9 / 2) ^ N_blk * doobH B_end x₀ := by
  let proj : (Fin B_end → Bool) → (Fin (y_start - 5) → Bool) := fun b i => b ⟨i.val, by omega⟩
  have hmarkov : ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
        ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤ M₀),
      doobW x₀ b ≤
      (2 : ℝ) ^ M₀ * ∑ b : Fin B_end → Bool,
        doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun b hb => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_nonneg (by positivity) (mul_nonneg (doobW_nonneg_w275 _ _) (by positivity)))
    have hle : ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤ M₀ :=
      (Finset.mem_filter.mp hb).2
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M₀ * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card := by
      have hpow : (1 / 2 : ℝ) ^ M₀ ≤ (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      have hcan : (2 : ℝ) ^ M₀ * (1 / 2 : ℝ) ^ M₀ = 1 := by rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ M₀ by positivity]
    have hnn := doobW_nonneg_w275 x₀ b
    nlinarith
  refine le_trans hmarkov ?_
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := proj)]
  have hfib_sum : ∑ pre : Fin (y_start - 5) → Bool,
        ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre),
          doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤
      (1 - rho9 / 2) ^ N_blk * doobH B_end x₀ := by
    calc _ ≤ ∑ pre : Fin (y_start - 5) → Bool, (1 - rho9 / 2) ^ N_blk *
            ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre), doobW x₀ b := by
          refine Finset.sum_le_sum fun pre _ => ?_
          have hfeq : Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre) =
              Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i) := by
            ext b; simp [proj, funext_iff]
          rw [hfeq]; exact doobW_half_pow_active_blocks_le_w275 x₀ N_blk y_start hy1 hy2 pre
      _ = (1 - rho9 / 2) ^ N_blk * ∑ pre : Fin (y_start - 5) → Bool,
            ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre), doobW x₀ b := (Finset.mul_sum ..).symm
      _ = (1 - rho9 / 2) ^ N_blk * doobH B_end x₀ := by rw [Finset.sum_fiberwise, ← doobH_eq_sum_w275]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfib_sum (by positivity)

private lemma YE_polylog_nobad_le_w275
    (E R_pow v m yr yend ynext Ymin_r : ℕ)
    (c_odd : ℤ) (z : ZMod (2 ^ E)) (ε x₀ : ℝ)
    (hm1 : 1 ≤ m) (hx0_pos : 0 < x₀)
    (hm_esc : (1 - rho9) ^ m ≤ ε / 16)
    (hyr_v : v + 5 ≤ yr)
    (hyend_le : yend ≤ ynext)
    (hYmin_next : Ymin_r + v + 9 * m + 20 ≤ ynext)
    (hE_ynext : ynext + 3 + R_pow + 20 ≤ E)
    (GoodSet : (Fin ((E + v - 3 - R_pow) + 4) → Bool) → Finset ℕ)
    (tauOf : (Fin ((E + v - 3 - R_pow) + 4) → Bool) → ℕ)
    (pairOf : (Fin ((E + v - 3 - R_pow) + 4) → Bool) → ℕ × ℕ)
    (HeavyP : Finset (ℕ × ℕ))
    (E_r : Finset (Fin ((E + v - 3 - R_pow) + 4) → Bool))
    (r0Of : ℕ → ℕ → ℤ)
    (hEr_sub : ∀ b ∈ E_r, (GoodSet b).Nonempty ∧ pairOf b ∈ HeavyP)
    (hHeavy_Ico : ∀ p ∈ HeavyP, p.1 ∈ Finset.Ico yr yend)
    (hpair_def : ∀ b, pairOf b = (tauOf b, countLe b (tauOf b)))
    (hact_tau : ∀ b, (GoodSet b).Nonempty → isActiveWin9 b (tauOf b))
    (htau_adapted : ∀ b₁ b₂ : Fin ((E + v - 3 - R_pow) + 4) → Bool, ∀ τ ∈ Finset.Ico yr yend,
      (GoodSet b₁).Nonempty → tauOf b₁ = τ →
      (∀ i : Fin ((E + v - 3 - R_pow) + 4), i.val < τ + 4 → b₁ i = b₂ i) →
      (GoodSet b₂).Nonempty ∧ tauOf b₂ = τ ∧ countLe b₂ τ = countLe b₁ τ)
    (hheavy_prop : ∀ p ∈ HeavyP,
      let τ := p.1; let k₀ := p.2; let r₀ := r0Of τ k₀
      let M_diff := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
      |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) < (1 / 2 : ℝ) ^ (16 * m + 20) ∧
      M_diff ≠ 0 ∧ M_diff.natAbs.factorization 2 < Ymin_r ∧
      τ + 3 + R_pow - v ≤ M_diff.natAbs.factorization 2) :
    ∑ b ∈ E_r.filter (fun b => ¬ ∃ y ∈ Finset.Ioo yr ynext,
        isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) ((1 / 2 : ℝ) ^ (16 * m + 20))),
      doobW x₀ b ≤
    (ε / 16) * doobH ((E + v - 3 - R_pow) + 4) x₀ := by
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w275
  have hdoob_pos : 0 < doobH ((E + v - 3 - R_pow) + 4) x₀ :=
    lt_trans hx0_pos (theorem_doob_h_transform_ballot_sandwich.1 _ false false x₀ hx0_pos).1
  let HasBad : (Fin ((E + v - 3 - R_pow) + 4) → Bool) → Prop := fun b =>
    ∃ y ∈ Finset.Ioo yr ynext, isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) ((1 / 2 : ℝ) ^ (16 * m + 20))
  set NoBad_r := E_r.filter (fun b => ¬ HasBad b)
  have hmaps_nb : ∀ b ∈ NoBad_r, tauOf b ∈ Finset.Ico yr yend := fun b hb => by
    have hb_Er := (Finset.mem_filter.mp hb).1
    have hp := (hEr_sub b hb_Er).2
    have h1 := hHeavy_Ico (pairOf b) hp
    rwa [hpair_def b] at h1
  rw [← Finset.sum_fiberwise_of_maps_to (s := NoBad_r) (t := Finset.Ico yr yend) (g := tauOf) hmaps_nb]
  have hstep_tau : ∀ τ ∈ Finset.Ico yr yend,
      ∑ b ∈ NoBad_r.filter (fun b => tauOf b = τ), doobW x₀ b ≤
      (1 - rho9) ^ m * ∑ b ∈ Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool =>
        (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP), doobW x₀ b := by
    intro τ hτI
    have ⟨hτ_lo, hτ_hi⟩ := Finset.mem_Ico.mp hτI
    let projT : (Fin ((E + v - 3 - R_pow) + 4) → Bool) → (Fin (τ + 4) → Bool) := fun b i => b ⟨i.val, by omega⟩
    rw [← Finset.sum_fiberwise (s := NoBad_r.filter (fun b => tauOf b = τ)) (g := projT),
      ← Finset.sum_fiberwise (s := Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool =>
        (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP)) (g := projT),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun pre _ => ?_
    by_cases hne_p : ((NoBad_r.filter (fun b => tauOf b = τ)).filter (fun b => projT b = pre)).Nonempty
    · rcases hne_p with ⟨b₀, hb₀⟩
      have ⟨h1_b0, hproj₀⟩ := Finset.mem_filter.mp hb₀
      have ⟨hb₀_nb, htau₀⟩ := Finset.mem_filter.mp h1_b0
      have hb₀_Er := (Finset.mem_filter.mp hb₀_nb).1
      have ⟨hne₀, hp_heavy⟩ := hEr_sub b₀ hb₀_Er
      set k₀ := countLe b₀ τ
      have hp_eq : pairOf b₀ = (τ, k₀) := by rw [hpair_def b₀, htau₀]
      rw [hp_eq] at hp_heavy
      have ⟨hr0_lt_δ, hM_ne, hV_lt, hV_ge⟩ := hheavy_prop (τ, k₀) hp_heavy
      set Vstar := ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r0Of τ k₀).natAbs.factorization 2
      set Ystar := Vstar + v - 3 - R_pow
      have hY_ge_τ : τ ≤ Ystar := by dsimp only [Ystar]; omega
      have hV_eq : Vstar = Ystar + 3 + R_pow - v := by dsimp only [Ystar]; omega
      have hY_9m_lt : Ystar + 9 * m < ynext := by dsimp only [Ystar]; omega
      have hY_end : Ystar + 9 * m + 4 ≤ (E + v - 3 - R_pow) + 4 := by omega
      have hact₀ : isActiveWin9 b₀ τ := by rw [← htau₀]; exact hact_tau b₀ hne₀
      have hsuf1 : pre ⟨τ + 1, by omega⟩ ≠ pre ⟨τ + 2, by omega⟩ := by
        rw [← hproj₀]; exact hact₀.2.2.2.2.2.2.2.2.1
      have hsuf2 : pre ⟨τ + 3, by omega⟩ = true := by
        rw [← hproj₀]; exact hact₀.2.2.2.2.2.2.2.2.2
      have hk0_pre : (Finset.univ.filter (fun i : Fin (τ + 4) => i.val ≤ τ ∧ pre i = true)).card = k₀ := by
        dsimp only [k₀]; unfold countLe
        refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
        · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
          rw [← hproj₀] at h2; exact h2
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, Fin.ext rfl⟩
          rw [← hproj₀]; exact h2
      have hesc2 := theorem_unified_stopping_time_zero_escape E R_pow v m τ Ystar x₀ c_odd (r0Of τ k₀) z
        hm1 (by omega) hY_ge_τ hY_end pre hsuf1 hsuf2 hr0_lt_δ
        (by rwa [hk0_pre]) (by rw [hk0_pre]; exact hV_eq)
      have heq_rhs : (Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool =>
            (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP)).filter (fun b => projT b = pre) =
          Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool => ∀ i : Fin (τ + 4), b ⟨i.val, by omega⟩ = pre i) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hp⟩ i; exact congrFun hp i
        · intro hpi
          have hagree : ∀ i : Fin ((E + v - 3 - R_pow) + 4), i.val < τ + 4 → b₀ i = b i := fun i hi => by
            have h1 : b₀ i = pre ⟨i.val, hi⟩ := by rw [← hproj₀]
            rw [h1, hpi ⟨i.val, hi⟩]
          have ⟨hne_b, htau_b, hcnt_b⟩ := htau_adapted b₀ b τ hτI hne₀ htau₀ hagree
          refine ⟨⟨hne_b, htau_b, ?_⟩, funext hpi⟩
          have hpb_eq : pairOf b = (τ, k₀) := by rw [hpair_def b, htau_b, hcnt_b]
          rwa [hpb_eq]
      rw [heq_rhs]
      have hfilter_eq : (NoBad_r.filter (fun b => tauOf b = τ)).filter (fun b => projT b = pre) =
          Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool =>
            b ∈ NoBad_r ∧ tauOf b = τ ∧ projT b = pre) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hfilter_eq]
      refine le_trans (doobW_filter_mono_w275 x₀ fun b hb => ?_) hesc2
      have hno_b : ¬ HasBad b := (Finset.mem_filter.mp hb.1).2
      refine ⟨fun i => congrFun hb.2.2 i, fun y hy ha hbad => ?_⟩
      have ⟨hy1, hy2⟩ := Finset.mem_Ioc.mp hy
      exact hno_b ⟨y, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ha, hbad⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_p, Finset.sum_empty]
      exact mul_nonneg (pow_nonneg (by linarith) m) (Finset.sum_nonneg fun _ _ => doobW_nonneg_w275 _ _)
  refine le_trans (Finset.sum_le_sum hstep_tau) ?_
  rw [← Finset.mul_sum]
  have htot_le : ∑ τ ∈ Finset.Ico yr yend,
        ∑ b ∈ Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool =>
          (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP), doobW x₀ b ≤
      doobH ((E + v - 3 - R_pow) + 4) x₀ := by
    set AllH := Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool =>
      (GoodSet b).Nonempty ∧ pairOf b ∈ HeavyP)
    have hrew : ∑ τ ∈ Finset.Ico yr yend,
          ∑ b ∈ Finset.univ.filter (fun b : Fin ((E + v - 3 - R_pow) + 4) → Bool =>
            (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP), doobW x₀ b =
        ∑ b ∈ AllH, doobW x₀ b := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := AllH) (t := Finset.Ico yr yend) (g := tauOf)
        (fun b hb => by have hp := (Finset.mem_filter.mp hb).2.2; have h1 := hHeavy_Ico _ hp; rwa [hpair_def b] at h1)]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, AllH]; tauto
    rw [hrew, doobH_eq_sum_w275]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => doobW_nonneg_w275 _ _
  calc (1 - rho9) ^ m * _ ≤ (1 - rho9) ^ m * doobH ((E + v - 3 - R_pow) + 4) x₀ :=
        mul_le_mul_of_nonneg_left htot_le (pow_nonneg (by linarith) m)
    _ ≤ (ε / 16) * doobH ((E + v - 3 - R_pow) + 4) x₀ := mul_le_mul_of_nonneg_right hm_esc hdoob_pos.le

private lemma YE_polylog_interval_bad_mass_w275
    (E B_eff B_end R_pow v u A₀ m M₀ N_blk yr ynext Lr Ymin_r : ℕ)
    (c_odd : ℤ) (z : ZMod (2 ^ E)) (ε x₀ δ : ℝ)
    (hBeff : B_eff = E + v - 3 - R_pow)
    (hBend : B_end = B_eff + 4)
    (hx0_eq : x₀ = ((u : ℝ) + 1) * θ_c)
    (hδ_eq : δ = (1 / 2 : ℝ) ^ (16 * m + 20))
    (hm1 : 1 ≤ m) (hA0 : v + 5 ≤ A₀) (hε_pos : 0 < ε)
    (hm_esc : (1 - rho9) ^ m ≤ ε / 16)
    (hM0_pow : (1 - 2 * δ ^ 2) ^ M₀ ≤ ε / 2)
    (hNblk_ge1 : 1 ≤ N_blk)
    (hNblk_pow : (2 : ℝ) ^ M₀ * (1 - rho9 / 2) ^ N_blk ≤ ε / 8)
    (hyr_ge_A0 : A₀ ≤ yr)
    (hYmin_next : Ymin_r + v + 9 * m + 20 ≤ ynext)
    (hyr_step : yr + (9 * N_blk + 10) + 20 ≤ ynext)
    (hE_ynext : ynext + 3 + R_pow + 20 ≤ E)
    (hkink_prop : ∀ (r₀ : ℤ) (k₀ : ℕ) (B_q : Finset (Fin B_end → Bool)),
      k₀ ≤ yr + (9 * N_blk + 10) →
      |(r₀ : ℝ)| ≤ (2 : ℝ) ^ ((yr + (9 * N_blk + 10)) + 3 + R_pow) →
      (∀ b ∈ B_q, prefSurv x₀ b ∧ k₀ ≤ countLe b (yr + (9 * N_blk + 10)) ∧
        ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z) →
      (ε / (8 * (((9 * N_blk + 10) * (yr + (9 * N_blk + 10) + 1) : ℕ) : ℝ))) *
          doobH B_end x₀ ≤
        ∑ b ∈ B_q, doobW x₀ b →
      let M_diff : ℤ := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
      M_diff ≠ 0 → Ymin_r ≤ M_diff.natAbs.factorization 2 →
      E - M_diff.natAbs.factorization 2 < Lr)
    (hBz_mass : (ε / 2) * doobH B_end x₀ ≤
      ∑ b ∈ (Finset.univ : Finset (Fin B_end → Bool)).filter (fun b =>
        prefSurv x₀ b ∧
          ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z),
      doobW x₀ b)
    (hno_r : ∀ k₀ ∈ Finset.range (yr + (9 * N_blk + 10) + 1),
      ∀ r₀ ∈ Finset.Icc (-((2 : ℤ) ^ ((yr + (9 * N_blk + 10)) + 3 + R_pow)))
          ((2 : ℤ) ^ ((yr + (9 * N_blk + 10)) + 3 + R_pow)),
        ¬ ((2 : ℤ) ^ (E - Lr)) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀)) :
    (ε / 8) * doobH B_end x₀ <
      ∑ b ∈ ((Finset.univ : Finset (Fin B_end → Bool)).filter (fun b =>
          prefSurv x₀ b ∧
            ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)).filter
        (fun b => ∃ y ∈ Finset.Ioo yr ynext,
          isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ),
        doobW x₀ b := by
  obtain ⟨hth_lo, _, _, _, _, _, _, _⟩ := theta_p_q_brackets_w275
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w275
  have hx0_pos : 0 < x₀ := by rw [hx0_eq]; positivity
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le4 : δ ≤ 1 / 4 := by
    rw [hδ_eq]
    have : (1 / 2 : ℝ) ^ (16 * m + 20) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    norm_num at this; exact this
  set J₀ : ℕ := 9 * N_blk + 10
  set yend : ℕ := yr + J₀
  set Hr : ℕ := yend + 3 + R_pow
  set Nr : ℕ := J₀ * (yend + 1)
  set ηr : ℝ := ε / (8 * (Nr : ℝ))
  have hdoob_pos : 0 < doobH B_end x₀ :=
    lt_trans hx0_pos (theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ hx0_pos).1
  have hyend_le_Beff : yend ≤ B_eff := by dsimp only [yend, J₀]; omega
  set B_z : Finset (Fin B_end → Bool) := Finset.univ.filter (fun b =>
    prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)
  let HasBad : (Fin B_end → Bool) → Prop := fun b =>
    ∃ y ∈ Finset.Ioo yr ynext, isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ
  let GoodSet : (Fin B_end → Bool) → Finset ℕ := fun b =>
    (Finset.Ico yr yend).filter (fun y => isActiveWin9 b y ∧ ¬ isBadPhase (phaseAt R_pow v c_odd b z y) δ)
  have hno_good_le : ∑ b ∈ B_z.filter (fun b => ¬ (GoodSet b).Nonempty), doobW x₀ b ≤
      (ε / 8) * doobH B_end x₀ := by
    have hsub_few : B_z.filter (fun b => ¬ (GoodSet b).Nonempty) ⊆
        Finset.univ.filter (fun b : Fin B_end → Bool =>
          ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((yr + 5) + 9 * j))).card ≤ M₀) := by
      intro b hb
      have ⟨hbz, hne⟩ := Finset.mem_filter.mp hb
      have hltM0 := bad_win9_count_lt_of_cos_prod_gt_w275 A₀ B_eff R_pow v M₀ c_odd b z ε δ
        hδ_pos hδ_le4 hM0_pow (Finset.mem_filter.mp hbz).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_le_of_lt ?_ hltM0)⟩
      refine Finset.card_le_card_of_injOn (fun j => (yr + 5) + 9 * j) ?_ (fun a _ b' _ h => by dsimp at h; omega)
      intro j hj
      have ⟨hjN, hact⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hjN
      have hy_Ico : (yr + 5) + 9 * j ∈ Finset.Ico yr yend := by
        rw [Finset.mem_Ico]; dsimp only [yend, J₀]; omega
      have hbad : isBadPhase (phaseAt R_pow v c_odd b z ((yr + 5) + 9 * j)) δ := by
        by_contra hnb
        exact hne ⟨(yr + 5) + 9 * j, Finset.mem_filter.mpr ⟨hy_Ico, hact, hnb⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega,
        by dsimp only [yend, J₀] at hy_Ico ⊢; omega⟩, hact, hbad⟩)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_few fun _ _ _ => doobW_nonneg_w275 _ _) ?_
    have hfew := doobW_few_active_blocks_le_w275 (B_end := B_end) x₀ N_blk (yr + 5) M₀ (by omega)
      (by dsimp only [yend, J₀] at hyend_le_Beff; omega)
    exact le_trans hfew (mul_le_mul_of_nonneg_right hNblk_pow hdoob_pos.le)
  set B_good := B_z.filter (fun b => (GoodSet b).Nonempty)
  have hBgood_mass : (3 * ε / 8) * doobH B_end x₀ ≤ ∑ b ∈ B_good, doobW x₀ b := by
    have hsp := (Finset.sum_filter_add_sum_filter_not B_z (fun b => (GoodSet b).Nonempty) (doobW x₀)).symm
    linarith
  let tauOf : (Fin B_end → Bool) → ℕ := fun b =>
    if hne : (GoodSet b).Nonempty then (GoodSet b).min' hne else yr
  let pairOf : (Fin B_end → Bool) → ℕ × ℕ := fun b => (tauOf b, countLe b (tauOf b))
  set P_set : Finset (ℕ × ℕ) := Finset.Ico yr yend ×ˢ Finset.range (yend + 1)
  have hP_card : P_set.card = Nr := by
    dsimp only [P_set, Nr]; rw [Finset.card_product, Nat.card_Ico, Finset.card_range]
    congr 1; omega
  have hmaps_P : ∀ b ∈ B_good, pairOf b ∈ P_set := by
    intro b hb
    have hne := (Finset.mem_filter.mp hb).2
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem (GoodSet b) hne)).1
    have htau : tauOf b = (GoodSet b).min' hne := dite_eq_left hne
    rw [Finset.mem_Ico] at hmem
    refine Finset.mem_product.mpr ⟨by dsimp only [pairOf]; rw [htau]; exact Finset.mem_Ico.mpr hmem, Finset.mem_range.mpr ?_⟩
    have hcle : countLe b (tauOf b) ≤ tauOf b + 1 := by
      unfold countLe
      have hsub : Finset.univ.filter (fun i : Fin B_end => i.val ≤ tauOf b ∧ b i = true) ⊆
          Finset.univ.filter (fun i : Fin B_end => i.val < tauOf b + 1) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.1; omega⟩
      refine le_trans (Finset.card_le_card hsub) ?_
      calc (Finset.univ.filter (fun i : Fin B_end => i.val < tauOf b + 1)).card
          ≤ (Finset.range (tauOf b + 1)).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun i hi => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
              (fun _ _ _ _ h => Fin.ext h)
        _ = tauOf b + 1 := Finset.card_range _
    dsimp only [pairOf]; omega
  set HeavyP : Finset (ℕ × ℕ) := P_set.filter (fun p =>
    ηr * doobH B_end x₀ ≤ ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)
  set E_r : Finset (Fin B_end → Bool) := B_good.filter (fun b => pairOf b ∈ HeavyP)
  have hEr_mass : (ε / 4) * doobH B_end x₀ ≤ ∑ b ∈ E_r, doobW x₀ b := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := B_good) (t := P_set) (g := pairOf)
      hmaps_P (doobW x₀)).symm
    have hfib_Er : ∑ b ∈ E_r, doobW x₀ b =
        ∑ p ∈ HeavyP, ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := E_r) (t := HeavyP) (g := pairOf)
        (fun b hb => (Finset.mem_filter.mp hb).2)]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ fun _ _ => rfl
      ext b; simp only [Finset.mem_filter, E_r]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rwa [h.2]⟩, h.2⟩⟩
    have hlight : ∑ p ∈ P_set.filter (fun p => ¬ (ηr * doobH B_end x₀ ≤
          ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)),
        ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b ≤
        (ε / 8) * doobH B_end x₀ := by
      calc _ ≤ ∑ _p ∈ P_set.filter (fun p => ¬ (ηr * doobH B_end x₀ ≤
              ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)),
            (ηr * doobH B_end x₀) :=
            Finset.sum_le_sum fun p hp => le_of_not_ge (Finset.mem_filter.mp hp).2
        _ ≤ ∑ _p ∈ P_set, (ηr * doobH B_end x₀) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              have : 0 < Nr := Nat.mul_pos (by omega) (by omega); positivity
        _ = (Nr : ℝ) * (ηr * doobH B_end x₀) := by rw [Finset.sum_const, hP_card, nsmul_eq_mul]
        _ = (ε / 8) * doobH B_end x₀ := by
            have hNr_pos : (0 : ℝ) < (Nr : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
            dsimp only [ηr]; field_simp [hNr_pos.ne']
    have hsp_P := (Finset.sum_filter_add_sum_filter_not P_set
      (fun p => ηr * doobH B_end x₀ ≤ ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)
      (fun p => ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)).symm
    change ∑ p ∈ P_set, _ = ∑ p ∈ HeavyP, _ + _ at hsp_P
    linarith
  let r0Of : ℕ → ℕ → ℤ := fun τ k₀ =>
    (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) -
      round (((c_odd * (3 : ℤ) ^ k₀ : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ)) *
        (2 : ℤ) ^ (τ + 3 + R_pow - v)
  have hheavy_prop : ∀ p ∈ HeavyP,
      let τ := p.1; let k₀ := p.2; let r₀ := r0Of τ k₀
      let M_diff := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
      |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) < δ ∧
      M_diff ≠ 0 ∧ M_diff.natAbs.factorization 2 < Ymin_r ∧
      τ + 3 + R_pow - v ≤ M_diff.natAbs.factorization 2 := by
    intro p hp
    set τ := p.1; set k₀ := p.2; set r₀ := r0Of τ k₀
    set M_diff := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
    have ⟨hpP, hp_mass⟩ := Finset.mem_filter.mp hp
    have ⟨hτ_Ico, hk0_rng⟩ := Finset.mem_product.mp hpP
    have ⟨hτ_lo, hτ_hi⟩ := Finset.mem_Ico.mp hτ_Ico
    have hk0_le : k₀ ≤ yend := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0_rng)
    have hne_b : (B_good.filter (fun b => pairOf b = p)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hp_mass
      have hNr_pos : (0 : ℝ) < (Nr : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have : 0 < ηr * doobH B_end x₀ := by dsimp only [ηr]; positivity
      linarith
    rcases hne_b with ⟨b₀, hb₀⟩
    have ⟨hb₀_g, hp₀⟩ := Finset.mem_filter.mp hb₀
    have hne₀ := (Finset.mem_filter.mp hb₀_g).2
    have hτ₀ : tauOf b₀ = τ := congrArg Prod.fst hp₀
    have hk₀ : countLe b₀ τ = k₀ := by rw [← hτ₀]; exact congrArg Prod.snd hp₀
    have hnbad : ¬ isBadPhase (phaseAt R_pow v c_odd b₀ z τ) δ := by
      have hmem := Finset.min'_mem (GoodSet b₀) hne₀
      have : (GoodSet b₀).min' hne₀ = τ := by rw [← hτ₀]; exact (dite_eq_left hne₀).symm
      rw [this] at hmem; exact (Finset.mem_filter.mp hmem).2.2
    have hr0_lt_δ : |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) < δ := by
      unfold isBadPhase at hnbad; push Not at hnbad
      rcases hnbad with ⟨n₀, hn₀⟩
      set ph := ((c_odd * (3 : ℤ) ^ k₀ : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ)
      have hph_eq : phaseAt R_pow v c_odd b₀ z τ = ph := by unfold phaseAt; rw [hk₀]
      rw [hph_eq] at hn₀
      have hround_eq : round ph = n₀ := by
        have h1 := abs_sub_round ph
        have hdiff : |(n₀ : ℝ) - (round ph : ℝ)| < 1 := by
          have htri := abs_add_le ((n₀ : ℝ) - ph) (ph - (round ph : ℝ))
          rw [show (n₀ : ℝ) - ph + (ph - (round ph : ℝ)) = (n₀ : ℝ) - (round ph : ℝ) by ring,
            abs_sub_comm (n₀ : ℝ) ph] at htri
          linarith
        have hZ : |n₀ - round ph| < 1 := by exact_mod_cast (by push_cast; exact hdiff : |((n₀ - round ph : ℤ) : ℝ)| < 1)
        rw [abs_lt] at hZ; omega
      have hr0_div : |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) = |ph - (round ph : ℝ)| := by
        have hrew : (r₀ : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ) = ph - (round ph : ℝ) := by
          dsimp only [r₀, r0Of, ph]; push_cast
          field_simp [(by positivity : (2 : ℝ) ^ (τ + 3 + R_pow - v) ≠ 0)]
        rw [← abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (τ + 3 + R_pow - v)), ← abs_div, hrew]
      rw [hr0_div, hround_eq]; exact hn₀
    have hr0_le_2H : |(r₀ : ℝ)| ≤ (2 : ℝ) ^ Hr := by
      have h1 : |(r₀ : ℝ)| < δ * (2 : ℝ) ^ (τ + 3 + R_pow - v) :=
        (div_lt_iff₀ (by positivity)).mp hr0_lt_δ
      have h2 : (2 : ℝ) ^ (τ + 3 + R_pow - v) ≤ (2 : ℝ) ^ Hr :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [Hr]; omega)
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (τ + 3 + R_pow - v) := by positivity
      nlinarith
    have hr0_Icc : r₀ ∈ Finset.Icc (-((2 : ℤ) ^ Hr)) ((2 : ℤ) ^ Hr) := by
      rw [Finset.mem_Icc]
      have h1 : |(r₀ : ℝ)| ≤ (((2 : ℤ) ^ Hr : ℤ) : ℝ) := by push_cast; exact hr0_le_2H
      have h2 : |r₀| ≤ (2 : ℤ) ^ Hr := by exact_mod_cast h1
      exact abs_le.mp h2
    have hnot_dvd := hno_r k₀ (Finset.mem_range.mpr (by omega)) r₀ hr0_Icc
    have hM_ne : M_diff ≠ 0 := fun h0 => hnot_dvd (by change (2 : ℤ) ^ (E - Lr) ∣ M_diff; rw [h0]; exact dvd_zero _)
    have hV_lt : M_diff.natAbs.factorization 2 < Ymin_r := by
      by_contra hge_Y; push Not at hge_Y
      have hBq_ok : ∀ b ∈ B_good.filter (fun b => pairOf b = p),
          prefSurv x₀ b ∧ k₀ ≤ countLe b yend ∧
          ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z := by
        intro b hb
        have h1 := Finset.mem_filter.mp hb
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := (Finset.mem_filter.mp h2.1).2
        refine ⟨h3.1, ?_, h3.2⟩
        have htb : tauOf b = τ := congrArg Prod.fst h1.2
        have hkb : countLe b τ = k₀ := by rw [← htb]; exact congrArg Prod.snd h1.2
        rw [← hkb]; unfold countLe
        exact Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.1; omega,
            (Finset.mem_filter.mp hi).2.2⟩
      have hkink := hkink_prop r₀ k₀ (B_good.filter (fun b => pairOf b = p)) hk0_le hr0_le_2H
        hBq_ok hp_mass hM_ne hge_Y
      have hle_V : E - Lr ≤ M_diff.natAbs.factorization 2 := by
        change E - M_diff.natAbs.factorization 2 < Lr at hkink; omega
      have hdvd : (2 : ℤ) ^ (E - Lr) ∣ M_diff :=
        dvd_trans (pow_dvd_pow (2 : ℤ) hle_V) (Int.natCast_dvd.mpr (Nat.ordProj_dvd M_diff.natAbs 2))
      exact hnot_dvd hdvd
    have hV_ge : τ + 3 + R_pow - v ≤ M_diff.natAbs.factorization 2 := by
      have h2dvd : (2 : ℤ) ^ (τ + 3 + R_pow - v) ∣ M_diff := by
        refine ⟨round (((c_odd * (3 : ℤ) ^ k₀ : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ)), ?_⟩
        dsimp only [M_diff, r₀, r0Of]; ring
      have hnat : 2 ^ (τ + 3 + R_pow - v) ∣ M_diff.natAbs := Int.natCast_dvd.mp (by simpa using h2dvd)
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hM_ne)).mp hnat
    exact ⟨hr0_lt_δ, hM_ne, hV_lt, hV_ge⟩
  have htau_adapted : ∀ b₁ b₂ : Fin B_end → Bool, ∀ τ ∈ Finset.Ico yr yend,
      (GoodSet b₁).Nonempty → tauOf b₁ = τ →
      (∀ i : Fin B_end, i.val < τ + 4 → b₁ i = b₂ i) →
      (GoodSet b₂).Nonempty ∧ tauOf b₂ = τ ∧ countLe b₂ τ = countLe b₁ τ := by
    intro b₁ b₂ τ _ hne1 htau1 hagree
    have hgood_iff : ∀ y ≤ τ, (y ∈ GoodSet b₁ ↔ y ∈ GoodSet b₂) := fun y hy => by
      simp only [GoodSet, Finset.mem_filter]
      refine and_congr_right fun _ => and_congr
        (isActiveWin9_congr_lt_w275 fun i hi => hagree i (by omega))
        (not_congr ?_)
      have hcle := countLe_congr_lt_w275 (by omega : y < τ + 4) hagree
      unfold phaseAt; rw [hcle]
    have hmem1 : τ ∈ GoodSet b₁ := by
      have : (GoodSet b₁).min' hne1 = τ := by rw [← htau1]; exact (dite_eq_left hne1).symm
      rw [← this]; exact Finset.min'_mem (GoodSet b₁) hne1
    have hmem2 : τ ∈ GoodSet b₂ := (hgood_iff τ le_rfl).mp hmem1
    have hne2 : (GoodSet b₂).Nonempty := ⟨τ, hmem2⟩
    have htau2 : tauOf b₂ = τ := by
      rw [show tauOf b₂ = (GoodSet b₂).min' hne2 from dite_eq_left hne2]
      refine le_antisymm (Finset.min'_le _ τ hmem2) ?_
      set m2 := (GoodSet b₂).min' hne2
      have hm2_le : m2 ≤ τ := Finset.min'_le _ τ hmem2
      have hm2_1 : m2 ∈ GoodSet b₁ := (hgood_iff m2 hm2_le).mpr (Finset.min'_mem _ hne2)
      have h1le := Finset.min'_le _ m2 hm2_1
      have : (GoodSet b₁).min' hne1 = τ := by rw [← htau1]; exact (dite_eq_left hne1).symm
      omega
    exact ⟨hne2, htau2, (countLe_congr_lt_w275 (by omega) hagree).symm⟩
  set NoBad_r : Finset (Fin B_end → Bool) := E_r.filter (fun b => ¬ HasBad b)
  have hNoBad_le : ∑ b ∈ NoBad_r, doobW x₀ b ≤ (ε / 16) * doobH B_end x₀ := by
    subst hBend; subst hBeff; subst hδ_eq
    exact YE_polylog_nobad_le_w275 E R_pow v m yr yend ynext Ymin_r c_odd z ε x₀
      hm1 hx0_pos hm_esc (by omega) (by dsimp only [yend, J₀]; omega) hYmin_next hE_ynext
      GoodSet tauOf pairOf HeavyP E_r r0Of
      (fun b hb => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2, (Finset.mem_filter.mp hb).2⟩)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun _ => rfl)
      (fun b hne => by
        have hmem := Finset.min'_mem (GoodSet b) hne
        have htau : tauOf b = (GoodSet b).min' hne := dite_eq_left hne
        rw [htau]; exact (Finset.mem_filter.mp hmem).2.1)
      htau_adapted hheavy_prop
  have hhas_bad : (3 * ε / 16) * doobH B_end x₀ ≤
      ∑ b ∈ E_r.filter (fun b => HasBad b), doobW x₀ b := by
    have hsp := (Finset.sum_filter_add_sum_filter_not E_r (fun b => HasBad b) (doobW x₀)).symm
    change ∑ b ∈ E_r, doobW x₀ b = ∑ b ∈ E_r.filter (fun b => HasBad b), doobW x₀ b + ∑ b ∈ NoBad_r, doobW x₀ b at hsp
    linarith
  have hsub_Bz : E_r.filter (fun b => HasBad b) ⊆ B_z.filter (fun b => HasBad b) := fun b hb => by
    have ⟨h1, h2⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1, h2⟩
  have hle_Bz : ∑ b ∈ E_r.filter (fun b => HasBad b), doobW x₀ b ≤
      ∑ b ∈ B_z.filter (fun b => HasBad b), doobW x₀ b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_Bz fun _ _ _ => doobW_nonneg_w275 _ _
  have hstrict : (ε / 8) * doobH B_end x₀ < (3 * ε / 16) * doobH B_end x₀ := by
    nlinarith [mul_pos hε_pos hdoob_pos]
  linarith

/-- Witness-returning version of `Wave274.theorem_unconditional_O1_level_set_freezing_YE`:
for fixed `(R_pow, v, u, A₀, ε₁)`, there exist `E_small, L_max, K_max, H_max` (all independent
of `E` and `c_odd`) such that whenever `E ≥ E_small`, `Odd c_odd`, and
`ε₁ < YE_polylog E (E + v - 3 - R_pow + 4) A₀ (E + v - 3 - R_pow) R_pow v u c_odd z`,
there exist `k₀ ≤ K_max` and `|r₀| ≤ 2^H_max` with
`(2 : ℤ) ^ (E - L_max) ∣ (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀`! -/
private lemma YE_polylog_gt_implies_fixed_congruence
    (R_pow v u A₀ : ℕ) (ε₁ : ℝ) (hA0 : v + 5 ≤ A₀) (hε₁ : 0 < ε₁) :
    ∃ (E_small L_max K_max H_max : ℕ), ∀ (E : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)),
      E_small ≤ E → Odd c_odd →
      ε₁ < YE_polylog E ((E + v - 3 - R_pow) + 4) A₀ (E + v - 3 - R_pow) R_pow v u c_odd z →
      ∃ k₀ ≤ K_max, ∃ r₀ ∈ Finset.Icc (-((2 : ℤ) ^ H_max)) ((2 : ℤ) ^ H_max),
        (2 : ℤ) ^ (E - L_max) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀) := by
  obtain ⟨hth_lo, _, _, _, _, _, _, _⟩ := theta_p_q_brackets_w275
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w275
  set x₀ : ℝ := ((u : ℝ) + 1) * θ_c
  have hx0_pos : 0 < x₀ := by positivity
  set ε : ℝ := min (ε₁ / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le_third : ε ≤ ε₁ / 3 := min_le_left _ _
  have hm_ex : ∃ m : ℕ, 1 ≤ m ∧ (1 - rho9) ^ m ≤ ε / 16 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 - rho9 by linarith) (by linarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 16) (by positivity)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h1; exact h1.le
  obtain ⟨m, hm1, hm_esc⟩ := hm_ex
  set δ : ℝ := (1 / 2 : ℝ) ^ (16 * m + 20)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le4 : δ ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ (16 * m + 20) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    norm_num at this; exact this
  have hM0_ex : ∃ M₀ : ℕ, 1 ≤ M₀ ∧ (1 - 2 * δ ^ 2) ^ M₀ ≤ ε / 2 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 - 2 * δ ^ 2 by nlinarith) (by nlinarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by positivity)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by nlinarith) _)] at h1; exact h1.le
  obtain ⟨M₀, hM0_ge1, hM0_pow⟩ := hM0_ex
  have hNblk_ex : ∃ N_blk : ℕ, 1 ≤ N_blk ∧ (2 : ℝ) ^ M₀ * (1 - rho9 / 2) ^ N_blk ≤ ε / 8 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 - rho9 / 2 by linarith) (by linarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / (8 * (2 : ℝ) ^ M₀)) (by positivity)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1.le (show (0 : ℝ) ≤ (2 : ℝ) ^ M₀ by positivity)
    have hsimp : (2 : ℝ) ^ M₀ * (ε / (8 * (2 : ℝ) ^ M₀)) = ε / 8 := by
      field_simp [(by positivity : (2 : ℝ) ^ M₀ ≠ 0)]
    linarith
  obtain ⟨N_blk, hNblk_ge1, hNblk_pow⟩ := hNblk_ex
  set J₀ : ℕ := 9 * N_blk + 10
  set K : ℕ := Nat.ceil (8 * (M₀ : ℝ) / ε) + 1
  have hK_gt : (M₀ : ℝ) < (K : ℝ) * (ε / 8) := by
    have h1 : 8 * (M₀ : ℝ) / ε < (K : ℝ) := by
      have hcl : 8 * (M₀ : ℝ) / ε ≤ (Nat.ceil (8 * (M₀ : ℝ) / ε) : ℝ) := Nat.le_ceil _
      dsimp only [K]; push_cast; linarith
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < ε / 8 by positivity)
    have hsimp : 8 * (M₀ : ℝ) / ε * (ε / 8) = (M₀ : ℝ) := by field_simp [hε_pos.ne']
    rwa [hsimp] at h2
  let stepKink : (y_cur : ℕ) → A₀ ≤ y_cur → { p : ℕ × ℕ //
      16 ≤ p.1 ∧ (y_cur + J₀) + 3 + R_pow - v ≤ p.2 ∧
      ∀ (E : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)) (r₀ : ℤ) (k₀ : ℕ)
        (B_q : Finset (Fin ((E + v - 3 - R_pow) + 4) → Bool)),
        A₀ + 3 + R_pow + 20 ≤ E → Odd c_odd →
        k₀ ≤ y_cur + J₀ → |(r₀ : ℝ)| ≤ (2 : ℝ) ^ ((y_cur + J₀) + 3 + R_pow) →
        (∀ b ∈ B_q, prefSurv x₀ b ∧ k₀ ≤ countLe b (y_cur + J₀) ∧
          ε / 2 < win9CosProd E ((E + v - 3 - R_pow) + 4) A₀ (E + v - 3 - R_pow) R_pow v c_odd b z) →
        (ε / (8 * ((J₀ * (y_cur + J₀ + 1) : ℕ) : ℝ))) * doobH ((E + v - 3 - R_pow) + 4) x₀ ≤
          ∑ b ∈ B_q, doobW x₀ b →
        let M_diff : ℤ := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
        M_diff ≠ 0 → p.2 ≤ M_diff.natAbs.factorization 2 →
        E - M_diff.natAbs.factorization 2 < p.1 } := fun y_cur hyA => by
    have hη_pos : 0 < ε / (8 * ((J₀ * (y_cur + J₀ + 1) : ℕ) : ℝ)) := by
      have : 0 < J₀ * (y_cur + J₀ + 1) := Nat.mul_pos (by omega) (by omega)
      positivity
    have hex := theorem_p1_large_scale_kink_kill R_pow v u A₀ (y_cur + J₀) ((y_cur + J₀) + 3 + R_pow)
      ε (ε / (8 * ((J₀ * (y_cur + J₀ + 1) : ℕ) : ℝ))) hε_pos hη_pos hA0 (by omega)
    exact ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
      Classical.choose_spec (Classical.choose_spec hex)⟩
  let yAt : ℕ → ℕ := Nat.rec (A₀ + 5) (fun _ y_cur =>
    let Ym := (stepKink (max A₀ y_cur) (le_max_left _ _)).1.2
    max (y_cur + J₀ + 20) (Ym + v + 9 * m + 20))
  have hyAt_0 : yAt 0 = A₀ + 5 := rfl
  have hyAt_succ : ∀ r : ℕ, yAt (r + 1) =
      max (yAt r + J₀ + 20) ((stepKink (max A₀ (yAt r)) (le_max_left _ _)).1.2 + v + 9 * m + 20) := fun _ => rfl
  have hyAt_ge_A0 : ∀ r : ℕ, A₀ ≤ yAt r := by
    intro r; induction r with
    | zero => rw [hyAt_0]; omega
    | succ r ihr => rw [hyAt_succ]; exact le_trans ihr (le_trans (by omega) (le_max_left _ _))
  let LAt : ℕ → ℕ := fun r => (stepKink (yAt r) (hyAt_ge_A0 r)).1.1
  let YminAt : ℕ → ℕ := fun r => (stepKink (yAt r) (hyAt_ge_A0 r)).1.2
  have hYmin_next : ∀ r : ℕ, YminAt r + v + 9 * m + 20 ≤ yAt (r + 1) := by
    intro r
    have heq : max A₀ (yAt r) = yAt r := max_eq_right (hyAt_ge_A0 r)
    rw [hyAt_succ]
    have hYm_eq : (stepKink (max A₀ (yAt r)) (le_max_left _ _)).1.2 = YminAt r := by
      dsimp only [YminAt]
      have hfun : ∀ (a b : ℕ) (ha : A₀ ≤ a) (hb : A₀ ≤ b), a = b → (stepKink a ha).1 = (stepKink b hb).1 := by
        intro a b ha hb hab; subst hab; rfl
      exact congrArg Prod.snd (hfun (max A₀ (yAt r)) (yAt r) (le_max_left _ _) (hyAt_ge_A0 r) heq)
    rw [hYm_eq]; exact le_max_right _ _
  have hyAt_step : ∀ r : ℕ, yAt r + J₀ + 20 ≤ yAt (r + 1) := fun r => by rw [hyAt_succ]; exact le_max_left _ _
  have hyAt_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → yAt r₁ ≤ yAt r₂ := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (by have := hyAt_step k; rw [Nat.succ_eq_add_one]; omega)
  set L_max : ℕ := (Finset.range K).sup LAt
  set K_max : ℕ := yAt K + J₀
  set H_max : ℕ := K_max + 3 + R_pow
  set E_small : ℕ := yAt K + 3 + R_pow + 20
  refine ⟨E_small, L_max, K_max, H_max, fun E c_odd z hE_ge hc_odd hYE_gt => ?_⟩
  let B_eff := E + v - 3 - R_pow
  let B_end := B_eff + 4
  have hcase1 : ∃ r ∈ Finset.range K, ∃ k₀ ∈ Finset.range (yAt r + J₀ + 1),
      ∃ r₀ ∈ Finset.Icc (-((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow))) ((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow)),
        ((2 : ℤ) ^ (E - LAt r)) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀) := by
    have hdoob_pos : 0 < doobH B_end x₀ :=
      lt_trans hx0_pos (theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ hx0_pos).1
    have hdoob_le3 : doobH B_end x₀ ≤ 3 * ((u : ℝ) * θ_c + 1) := by
      have h1 := (theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ hx0_pos).2
      change doobH B_end x₀ ≤ x₀ + 1 at h1
      dsimp only [x₀] at h1
      nlinarith [show (0 : ℝ) ≤ (u : ℝ) * θ_c by positivity]
    have hYE_eq : YE_polylog E B_end A₀ B_eff R_pow v u c_odd z =
        (∑ b : Fin B_end → Bool, doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z) /
          ((u : ℝ) * θ_c + 1) := by
      unfold YE_polylog doobW
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hs : prefSurv x₀ b
      · rw [ite_eq_left hs, ite_eq_left hs]; ring
      · rw [ite_eq_right hs, ite_eq_right hs, zero_mul, zero_div]
    have hexp_gt : ε * doobH B_end x₀ <
        ∑ b : Fin B_end → Bool, doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z := by
      have hden_pos : (0 : ℝ) < (u : ℝ) * θ_c + 1 := by positivity
      rw [hYE_eq, lt_div_iff₀ hden_pos] at hYE_gt
      have h3 : ε * doobH B_end x₀ ≤ ε₁ * ((u : ℝ) * θ_c + 1) := by nlinarith
      linarith
    set B_z : Finset (Fin B_end → Bool) := Finset.univ.filter (fun b =>
      prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)
    have hBz_mass : (ε / 2) * doobH B_end x₀ ≤ ∑ b ∈ B_z, doobW x₀ b := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin B_end → Bool))
        (fun b => prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)
        (fun b => doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)).symm
      have hpart1 : ∑ b ∈ B_z, doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤
          ∑ b ∈ B_z, doobW x₀ b := by
        refine Finset.sum_le_sum fun b _ => ?_
        have hle1 : win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤ 1 := by
          unfold win9CosProd
          simpa using prod_le_prod_real_w275 _ _ (fun _ => 1) (fun _ _ => abs_nonneg _)
            (fun _ _ => Real.abs_cos_le_one _)
        nlinarith [doobW_nonneg_w275 x₀ b]
      have hpart2 : ∑ b ∈ Finset.univ.filter (fun b => ¬ (prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)),
            doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤
          (ε / 2) * doobH B_end x₀ := by
        calc _ ≤ ∑ b ∈ Finset.univ.filter (fun b => ¬ (prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)),
                (ε / 2) * doobW x₀ b := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hnot := (Finset.mem_filter.mp hb).2
              by_cases hs : prefSurv x₀ b
              · have hle : win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤ ε / 2 := by
                  by_contra hgt; push Not at hgt; exact hnot ⟨hs, hgt⟩
                nlinarith [doobW_nonneg_w275 x₀ b]
              · unfold doobW; rw [ite_eq_right hs, zero_mul, mul_zero]
          _ = (ε / 2) * ∑ b ∈ Finset.univ.filter (fun b => ¬ (prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)),
                doobW x₀ b := (Finset.mul_sum ..).symm
          _ ≤ (ε / 2) * doobH B_end x₀ := by
              rw [doobH_eq_sum_w275]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => doobW_nonneg_w275 _ _)
                (by positivity)
      linarith
    by_contra hno_case1; push Not at hno_case1
    let HasBad : ℕ → (Fin B_end → Bool) → Prop := fun r b =>
      ∃ y ∈ Finset.Ioo (yAt r) (yAt (r + 1)),
        isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ
    have hbad_int_mass : ∀ r ∈ Finset.range K,
        (ε / 8) * doobH B_end x₀ <
          ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b := by
      intro r hr
      have hrK : r < K := Finset.mem_range.mp hr
      have hy_next_K : yAt (r + 1) ≤ yAt K := hyAt_mono (r + 1) K (by omega)
      have hy_r_K : yAt r ≤ yAt K := hyAt_mono r K (le_of_lt hrK)
      exact YE_polylog_interval_bad_mass_w275 E B_eff B_end R_pow v u A₀ m M₀ N_blk
        (yAt r) (yAt (r + 1)) (LAt r) (YminAt r) c_odd z ε x₀ δ rfl rfl rfl rfl
        hm1 hA0 hε_pos hm_esc hM0_pow hNblk_ge1 hNblk_pow (hyAt_ge_A0 r)
        (hYmin_next r) (hyAt_step r) (by dsimp only [E_small] at hE_ge; omega)
        (fun r₀ k₀ B_q hk0 hr0 hBq hmass hM hV =>
          (stepKink (yAt r) (hyAt_ge_A0 r)).2.2.2 E c_odd z r₀ k₀ B_q
            (by have := hyAt_ge_A0 r; dsimp only [E_small] at hE_ge; omega) hc_odd hk0 hr0 hBq hmass hM hV)
        hBz_mass (hno_case1 r hr)
    have hlhs_gt : (M₀ : ℝ) * doobH B_end x₀ <
        ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b := by
      have h1 : ∑ _r ∈ Finset.range K, (ε / 8) * doobH B_end x₀ <
          ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by dsimp only [K]; omega)) hbad_int_mass
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at h1
      have h2 : (M₀ : ℝ) * doobH B_end x₀ < (K : ℝ) * (ε / 8) * doobH B_end x₀ :=
        mul_lt_mul_of_pos_right hK_gt hdoob_pos
      linarith
    have hrhs_le : ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b ≤
        (M₀ : ℝ) * doobH B_end x₀ := by
      have hswap : ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b =
          ∑ b ∈ B_z, (((Finset.range K).filter (fun r => HasBad r b)).card : ℝ) * doobW x₀ b := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hcnt_le_M0 : ∀ b ∈ B_z,
          ((Finset.range K).filter (fun r => HasBad r b)).card ≤ M₀ := by
        intro b hb
        have hlt := bad_win9_count_lt_of_cos_prod_gt_w275 A₀ B_eff R_pow v M₀ c_odd b z ε δ
          hδ_pos hδ_le4 hM0_pow (Finset.mem_filter.mp hb).2.2
        refine le_of_lt (lt_of_le_of_lt ?_ hlt)
        let pickY : ℕ → ℕ := fun r => if h : HasBad r b then Classical.choose h else 0
        refine Finset.card_le_card_of_injOn pickY ?_ ?_
        · intro r hr
          have ⟨hrK, hex⟩ := Finset.mem_filter.mp hr
          have hrK' := Finset.mem_range.mp hrK
          have hspec := Classical.choose_spec hex
          rw [Finset.mem_coe, show pickY r = Classical.choose hex from dite_eq_left hex]
          have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hspec.1
          have h1 := hyAt_ge_A0 r
          have h2 := hyAt_mono (r + 1) K (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp only [B_eff, E_small] at hE_ge ⊢; omega⟩, hspec.2⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          have hex1 := (Finset.mem_filter.mp hr₁).2
          have hex2 := (Finset.mem_filter.mp hr₂).2
          rw [show pickY r₁ = Classical.choose hex1 from dite_eq_left hex1,
            show pickY r₂ = Classical.choose hex2 from dite_eq_left hex2] at heq
          have ⟨hl1, hh1⟩ := Finset.mem_Ioo.mp (Classical.choose_spec hex1).1
          have ⟨hl2, hh2⟩ := Finset.mem_Ioo.mp (Classical.choose_spec hex2).1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have hm := hyAt_mono (r₁ + 1) r₂ (by omega); omega
          · have hm := hyAt_mono (r₂ + 1) r₁ (by omega); omega
      calc _ ≤ ∑ b ∈ B_z, (M₀ : ℝ) * doobW x₀ b :=
            Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt_le_M0 b hb) (doobW_nonneg_w275 _ _)
        _ = (M₀ : ℝ) * ∑ b ∈ B_z, doobW x₀ b := (Finset.mul_sum ..).symm
        _ ≤ (M₀ : ℝ) * doobH B_end x₀ := by
            rw [doobH_eq_sum_w275]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => doobW_nonneg_w275 _ _)
              (by positivity)
    linarith
  obtain ⟨r, hr, k₀, hk0, r₀, hr0, hdvd⟩ := hcase1
  have hrK : r < K := Finset.mem_range.mp hr
  have hy_le : yAt r ≤ yAt K := hyAt_mono r K (le_of_lt hrK)
  have hL_le : LAt r ≤ L_max := Finset.le_sup (f := LAt) hr
  have hk0_le : k₀ ≤ K_max := by have := Finset.mem_range.mp hk0; dsimp only [K_max]; omega
  have hr0_mem : r₀ ∈ Finset.Icc (-((2 : ℤ) ^ H_max)) ((2 : ℤ) ^ H_max) := by
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hr0
    have hpow : (2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow) ≤ (2 : ℤ) ^ H_max :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [H_max, K_max]; omega)
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  refine ⟨k₀, hk0_le, r₀, hr0_mem, dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : E - L_max ≤ E - LAt r)) hdvd⟩

/-! ### Part 2B: Single-Horizon `E = L / 4` Reciprocity & Theorems 4–5 -/

private lemma eTorus_add_w275 (x y : ℝ) : eTorus (x + y) = eTorus x * eTorus y := by
  unfold eTorus; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma eTorus_zero_w275 : eTorus 0 = 1 := by unfold eTorus; simp

private lemma eTorus_int_w275 (n : ℤ) : eTorus (n : ℝ) = 1 := by
  unfold eTorus
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eTorus_norm_w275 (x : ℝ) : ‖eTorus x‖ = 1 := by
  unfold eTorus
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_add_eTorus_div_two_w275 (θ : ℝ) :
    ‖(1 + eTorus θ) / 2‖ = |Real.cos (Real.pi * θ)| := by
  have hfac : (1 + eTorus θ) / 2 =
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; unfold eTorus
    have h1 : Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Real.pi * θ : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show (((Real.pi * θ : ℝ) : ℂ) * Complex.I) + (-(((Real.pi * θ : ℝ) : ℂ)) * Complex.I) = 0 by ring,
        Complex.exp_zero]
    rw [mul_div_assoc', mul_add, h1, h2]; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma TV_R_E1L_le_sum_char_w275 (R L : ℕ) (_hR : 1 ≤ R) (hne : (E1_set L).Nonempty) :
    TV_R_E1L R L ≤ (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
      ‖(1 / ((E1_set L).card : ℂ)) *
        ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
  have h2R_pos : 0 < 2 ^ R := by positivity
  have : NeZero (2 ^ R) := ⟨h2R_pos.ne'⟩
  have hcard_pos : (0 : ℝ) < ((E1_set L).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have h2RC_ne : (2 ^ R : ℂ) ≠ 0 := pow_ne_zero R two_ne_zero
  have horth : ∀ (m : ℕ) (r : ZMod (2 ^ R)),
      ((1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.range (2 ^ R),
        eTorus ((a : ℝ) * ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ))) =
      if (m : ZMod (2 ^ R)) = r then (1 : ℂ) else 0 := by
    intro m r
    set ζ : ℂ := eTorus (((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ))
    have hpow : ∀ a : ℕ, eTorus ((a : ℝ) * ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ)) = ζ ^ a := by
      intro a; dsimp only [ζ]; unfold eTorus; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    by_cases hmr : (m : ZMod (2 ^ R)) = r
    · rw [ite_eq_left hmr]
      have hdiv : ((2 ^ R : ℕ) : ℤ) ∣ ((m : ℤ) - (r.val : ℤ)) := by
        have h1 : (m : ZMod (2 ^ R)) = (r.val : ZMod (2 ^ R)) := by simpa [ZMod.natCast_zmod_val] using hmr
        have h2 : (((m : ℤ) - (r.val : ℤ) : ℤ) : ZMod (2 ^ R)) = 0 := by push_cast; exact sub_eq_zero.mpr h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
      obtain ⟨k, hk⟩ := hdiv
      have hζ1 : ζ = 1 := by
        dsimp only [ζ]
        have hq : ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) = (k : ℝ) := by
          have hkR : (m : ℝ) - (r.val : ℝ) = (2 ^ R : ℝ) * (k : ℝ) := by exact_mod_cast hk
          rw [hkR, mul_div_cancel_left₀ _ (by positivity)]
        rw [hq]; exact eTorus_int_w275 k
      simp [hζ1, h2RC_ne]
    · rw [ite_eq_right hmr]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1; apply hmr; dsimp only [ζ, eTorus] at h1; rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hkR : ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) = (k : ℝ) := by
          have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
            exact_mod_cast Real.pi_ne_zero
          have heqC : ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
            apply mul_left_cancel₀ h2piI
            calc 2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ)
                = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
              _ = _ := by push_cast; ring
          exact_mod_cast heqC
        have hdvd : ((2 ^ R : ℕ) : ℤ) ∣ ((m : ℤ) - (r.val : ℤ)) := by
          refine ⟨k, ?_⟩
          have hR : (m : ℝ) - (r.val : ℝ) = (2 ^ R : ℝ) * (k : ℝ) := by
            have := (div_eq_iff (by positivity : (2 ^ R : ℝ) ≠ 0)).mp hkR; linarith
          exact_mod_cast hR
        have h0 : (((m : ℤ) - (r.val : ℤ) : ℤ) : ZMod (2 ^ R)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0; have := sub_eq_zero.mp h0; simpa [ZMod.natCast_zmod_val] using this
      have hζ_pow : ζ ^ (2 ^ R) = 1 := by
        dsimp only [ζ]; unfold eTorus; rw [← Complex.exp_nat_mul]
        have harg : (2 ^ R : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ)) =
            (((m : ℤ) - (r.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [h2RC_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]
  have hpoint : ∀ r : ZMod (2 ^ R),
      |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| ≤
      (1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
        ‖(1 / ((E1_set L).card : ℂ)) *
          ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
    intro r
    have hCeq : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
          ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
        (1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            ((1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
      have hcard_sum : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) =
          ∑ Z ∈ E1_set L, if (y0Terras Z : ZMod (2 ^ R)) = r then (1 : ℂ) else 0 := by rw [Finset.sum_boole]
      have h1 : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) =
          (1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.range (2 ^ R),
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
              ((1 / ((E1_set L).card : ℂ)) *
                ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
        rw [hcard_sum, div_eq_mul_inv, mul_comm, ← one_div]
        simp_rw [← horth _ r, ← Finset.mul_sum]
        rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => ?_
        have hsplit : eTorus ((a : ℝ) * ((y0Terras Z : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ)) =
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) := by
          rw [← eTorus_add_w275]; congr 1; ring
        rw [hsplit]; ring
      have hsplit_range : Finset.range (2 ^ R) = insert 0 (Finset.Ico (1 : ℕ) (2 ^ R)) := by
        ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit_range, Finset.sum_insert (by simp)] at h1
      have ha0 : eTorus (-(((0 : ℕ) : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
          ((1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ E1_set L, eTorus (((0 : ℕ) : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) = 1 := by
        simp [eTorus_zero_w275, (by exact_mod_cast hcard_pos.ne' : ((E1_set L).card : ℂ) ≠ 0)]
      rw [ha0, mul_add, mul_one] at h1
      have hcast : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) - 1 / (2 ^ R : ℂ) := by push_cast; rfl
      rw [hcast, h1]; ring
    have hnorm : |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| =
        ‖(1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            ((1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)))‖ := by
      have hcast : (((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℝ) : ℂ) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) - 1 / (2 ^ R : ℂ) := by push_cast; rfl
      push_cast at hCeq
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, hCeq]
    rw [hnorm, norm_mul, one_div, norm_inv, Complex.norm_pow, Complex.norm_ofNat, ← one_div]
    refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
    rw [norm_mul, eTorus_norm_w275, one_mul]
  unfold TV_R_E1L
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ r : ZMod (2 ^ R), _ ≤ ∑ _r : ZMod (2 ^ R),
          (1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ :=
        Finset.sum_le_sum fun r _ => hpoint r
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

private lemma nat_succ_le_two_mul_four_thirds_pow_w275 (u : ℕ) :
    (u : ℝ) + 1 ≤ 2 * (4 / 3 : ℝ) ^ u := by
  induction u with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | _ | m
    · norm_num
    · norm_num
    · push_cast at ih ⊢
      have h1 : (m : ℝ) + 1 + 1 + 1 + 1 ≤ (4 / 3 : ℝ) * ((m : ℝ) + 1 + 1 + 1) := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
      calc (m : ℝ) + 1 + 1 + 1 + 1 ≤ (4 / 3 : ℝ) * ((m : ℝ) + 1 + 1 + 1) := h1
        _ ≤ (4 / 3 : ℝ) * (2 * (4 / 3 : ℝ) ^ (m + 1 + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (4 / 3 : ℝ) ^ (m + 1 + 1 + 1) := by rw [pow_succ']; ring

private lemma EKL_tail_sum_le_w275 (L U : ℕ) (hL : 100 ≤ L) :
    ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K),
      ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) ≤ 240 * (4 / 5 : ℝ) ^ (U + 1) := by
  obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w275
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (K_star L) L : Set ℕ) (EKL_set L) := by
    intro K₁ _ K₂ _ hne
    show Disjoint (EKL_set L K₁) (EKL_set L K₂)
    rw [Finset.disjoint_left]; intro Z h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hcard_E1 : ((E1_set L).card : ℝ) = ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
    unfold E1_set; rw [Finset.card_biUnion hdisj]; push_cast; rfl
  rw [hcard_E1]
  have hsub : ((Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K)) =
      (Finset.Icc (U + 1) (L - K_star L)).image (fun u => K_star L + u) := by
    ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨K - K_star L, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hsub, Finset.sum_image (fun u₁ _ u₂ _ h => by omega)]
  have hterm : ∀ u ∈ Finset.Icc (U + 1) (L - K_star L),
      ((EKL_set L (K_star L + u)).card : ℝ) / (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) ≤
      48 * (4 / 5 : ℝ) ^ u := by
    intro u hu
    have hu2 := (Finset.mem_Icc.mp hu).2
    have htail := Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_explicit_ballot_RN_and_geom_K_tail.2 L u hL hu2
    have hbase : 0 ≤ θ_c - 1 := by have := theta_p_q_brackets_w275.1; linarith
    have hpow : (θ_c - 1) ^ u ≤ (3 / 5 : ℝ) ^ u := pow_le_pow_left₀ hbase (by linarith) u
    have hu1 := nat_succ_le_two_mul_four_thirds_pow_w275 u
    calc _ ≤ 24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u := htail
      _ ≤ 24 * (2 * (4 / 3 : ℝ) ^ u) * (3 / 5 : ℝ) ^ u :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by norm_num)) hpow (by positivity) (by positivity)
      _ = 48 * ((4 / 3 : ℝ) * (3 / 5 : ℝ)) ^ u := by rw [mul_pow]; ring
      _ = 48 * (4 / 5 : ℝ) ^ u := by norm_num
  calc ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), _
      ≤ ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), 48 * (4 / 5 : ℝ) ^ u := Finset.sum_le_sum hterm
    _ = 48 * ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), (4 / 5 : ℝ) ^ u := by rw [Finset.mul_sum]
    _ ≤ 48 * (5 * (4 / 5 : ℝ) ^ (U + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        by_cases hle : U + 1 ≤ L - K_star L
        · set m := L - K_star L - (U + 1) + 1
          have hbij : ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), (4 / 5 : ℝ) ^ u =
              (4 / 5 : ℝ) ^ (U + 1) * ∑ j ∈ Finset.range m, (4 / 5 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun u _ => u - (U + 1)) ?_ ?_ ?_ ?_
            · intro u hu; have ⟨a, b⟩ := Finset.mem_Icc.mp hu; simp only [Finset.mem_range, m]; omega
            · intro u₁ hu₁ u₂ hu₂ h; have ⟨a1, _⟩ := Finset.mem_Icc.mp hu₁
              have ⟨a2, _⟩ := Finset.mem_Icc.mp hu₂; omega
            · intro j hj; simp only [Finset.mem_range, m] at hj
              exact ⟨U + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro u hu; have ⟨a, _⟩ := Finset.mem_Icc.mp hu
              rw [← pow_add, Nat.add_sub_cancel' a]
          rw [hbij, geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
          have hquot : ((4 / 5 : ℝ) ^ m - 1) / ((4 / 5 : ℝ) - 1) ≤ 5 := by
            have hrew : ((4 / 5 : ℝ) ^ m - 1) / ((4 / 5 : ℝ) - 1) = 5 * (1 - (4 / 5 : ℝ) ^ m) := by ring
            rw [hrew]; linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ m by positivity]
          nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (U + 1) by positivity]
        · have hem : Finset.Icc (U + 1) (L - K_star L) = ∅ := Finset.Icc_eq_empty hle
          rw [hem, Finset.sum_empty]; positivity
    _ = 240 * (4 / 5 : ℝ) ^ (U + 1) := by ring

private lemma K_mul_theta_ne_L_w275 (K L : ℕ) (hL : 1 ≤ L) : (K : ℝ) * θ_c ≠ (L : ℝ) := by
  intro heq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (K : ℝ) * Real.log 3 = (L : ℝ) * Real.log 2 := by
    unfold θ_c at heq; rw [mul_div_assoc', div_eq_iff hlog2_pos.ne'] at heq; exact heq
  have h2 : Real.log ((3 : ℝ) ^ K) = Real.log ((2 : ℝ) ^ L) := by
    rw [Real.log_pow, Real.log_pow]; exact h1
  have h3 : (3 : ℝ) ^ K = (2 : ℝ) ^ L :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h2
  have hnat : 3 ^ K = 2 ^ L := by exact_mod_cast h3
  have hdvd : 2 ∣ 3 ^ K := by rw [hnat]; exact dvd_pow_self 2 (by omega)
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd; omega

private def assembleZ_w275 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool) (suf : Fin (L - B) → Bool) :
    Fin L → Bool :=
  fun i => if h : i.val < L - B then suf ⟨i.val, h⟩ else b ⟨L - 1 - i.val, by omega⟩

private lemma countTrue_assembleZ_w275 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool)
    (suf : Fin (L - B) → Bool) :
    countTrue (assembleZ_w275 L B hBL b suf) = countTrue suf + countTrue b := by
  unfold countTrue
  have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
      (Finset.univ.filter (fun i : Fin n => f i = true)).card =
      ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
  rw [h1, h1, h1]
  have hLeq : L = (L - B) + B := (Nat.sub_add_cancel hBL).symm
  have hadd := Fin.sum_univ_add (a := L - B) (b := B)
    (fun i : Fin ((L - B) + B) => if assembleZ_w275 L B hBL b suf (Fin.cast hLeq.symm i) = true then 1 else 0)
  have heq := Fintype.sum_equiv (finCongr hLeq.symm)
    (fun i : Fin ((L - B) + B) => if assembleZ_w275 L B hBL b suf (Fin.cast hLeq.symm i) = true then 1 else 0)
    (fun i : Fin L => if assembleZ_w275 L B hBL b suf i = true then 1 else 0) (fun _ => rfl)
  rw [← heq, hadd]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => by simp [assembleZ_w275, j.isLt]
  · refine Fintype.sum_equiv (Equiv.ofBijective (fun j : Fin B => (⟨B - 1 - j.val, by omega⟩ : Fin B))
      ⟨fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
       fun j => ⟨⟨B - 1 - j.val, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩) _ _ fun j => ?_
    have hnlt : ¬ (L - B + j.val < L - B) := by omega
    show (if assembleZ_w275 L B hBL b suf ⟨L - B + j.val, by omega⟩ = true then 1 else 0) =
      if b ⟨B - 1 - j.val, by omega⟩ = true then 1 else 0
    simp only [assembleZ_w275, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - (L - B + j.val), by omega⟩ : Fin B) = ⟨B - 1 - j.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]

private lemma bernWeight_assembleZ_w275 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool)
    (suf : Fin (L - B) → Bool) :
    bernWeight p_c (assembleZ_w275 L B hBL b suf) = bitProb b * bernWeight p_c suf := by
  have hbit : bitProb b = bernWeight p_c b := by
    unfold bitProb bernWeight q_c countTrue
    have hpart : ∏ i : Fin B, (if b i = true then p_c else 1 - p_c) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin B => b i = true), p_c) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin B => b i ≠ true), (1 - p_c)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin B)) (fun i => b i = true)]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
        (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [hpart, Finset.prod_const, Finset.prod_const]
    have hcomp : (Finset.univ.filter (fun i : Fin B => b i ≠ true)).card =
        B - (Finset.univ.filter (fun i : Fin B => b i = true)).card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B))) (p := fun i => b i = true)
      rw [Finset.card_univ, Fintype.card_fin] at htot; simp only [ne_eq]; omega
    rw [hcomp]
  rw [hbit]; unfold bernWeight; rw [countTrue_assembleZ_w275 L B hBL b suf]
  have hsub : L - (countTrue suf + countTrue b) = (B - countTrue b) + (L - B - countTrue suf) := by
    have h1 : countTrue b ≤ B := by unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    have h2 : countTrue suf ≤ L - B := by unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  rw [hsub, pow_add, pow_add]; ring

private lemma mem_EKL_assembleZ_iff_w275 (L B K : ℕ) (hBL : B < L) (hd : 0 < (K : ℝ) * θ_c - (L : ℝ))
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool) :
    assembleZ_w275 L B (le_of_lt hBL) b suf ∈ EKL_set L K ↔
      countTrue b ≤ K ∧ prefSurv ((K : ℝ) * θ_c - (L : ℝ)) b ∧
      suf ∈ EKL_set (L - B) (K - countTrue b) := by
  have hth_pos : 0 < θ_c := lt_trans (by norm_num) theta_p_q_brackets_w275.1
  have hpc_eq : p_c * θ_c = 1 := theta_p_q_brackets_w275.2.2.2.2.2.2.1
  have hpref_lo : ∀ t ≤ L - B, countTruePrefix (assembleZ_w275 L B (le_of_lt hBL) b suf) t = countTruePrefix suf t := by
    intro t ht; unfold countTruePrefix
    refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
      simpa [assembleZ_w275, show i.val < L - B by omega] using h2
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have hjlt := j.isLt
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
      simpa [assembleZ_w275, j.isLt] using h2
  have hpref_hi : ∀ s ≤ B,
      countTruePrefix (assembleZ_w275 L B (le_of_lt hBL) b suf) (L - s) +
        (Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card =
      countTrue (assembleZ_w275 L B (le_of_lt hBL) b suf) := by
    intro s hs; unfold countTruePrefix countTrue
    have hbij : (Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card =
        (Finset.univ.filter (fun i : Fin L => ¬ (i.val < L - s) ∧ assembleZ_w275 L B (le_of_lt hBL) b suf i = true)).card := by
      refine Finset.card_bij (fun j _ => ⟨L - 1 - j.val, by omega⟩) ?_ ?_ ?_
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        have hnlt : ¬ (L - 1 - j.val < L - B) := by omega
        simp only [assembleZ_w275, hnlt, ↓reduceDIte]
        have hidx : (⟨L - 1 - (L - 1 - j.val), by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        rwa [hidx]
      · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        have hnlt : ¬ (i.val < L - B) := by omega
        simp only [assembleZ_w275, hnlt, ↓reduceDIte] at h2
        refine ⟨⟨L - 1 - i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, h2⟩, ?_⟩
        ext; dsimp; omega
    rw [hbij, ← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  unfold EKL_set prefSurv prefHeight
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨hcnt, hsurv⟩
    have hcnt_eq : countTrue suf + countTrue b = K := by rwa [countTrue_assembleZ_w275] at hcnt
    refine ⟨by omega, ?_, ⟨by omega, ?_⟩⟩
    · intro s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hd]
      · have ht_lt : L - s - 1 < L := by omega
        have hst := hsurv ⟨L - s - 1, ht_lt⟩
        have hidx : L - s - 1 + 1 = L - s := by omega
        rw [hidx] at hst
        have hph := hpref_hi s hs; rw [hcnt] at hph
        have hsub_r : ((countTruePrefix (assembleZ_w275 L B (le_of_lt hBL) b suf) (L - s) : ℕ) : ℝ) =
            (K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) := by
          have : (countTruePrefix (assembleZ_w275 L B (le_of_lt hBL) b suf) (L - s) : ℝ) +
              ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) = (K : ℝ) := by
            exact_mod_cast hph
          linarith
        have hLs_r : ((L - s : ℕ) : ℝ) = (L : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
        have hmul := mul_lt_mul_of_pos_right hst hth_pos
        have hval_eq : (((⟨L - s - 1, ht_lt⟩ : Fin L).val : ℝ) + 1) = (L : ℝ) - (s : ℝ) := by
          dsimp only; rw [← hLs_r]; exact_mod_cast hidx
        rw [hsub_r, hval_eq] at hmul
        have hpc1 : p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (L : ℝ) - (s : ℝ) := by
          calc p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (p_c * θ_c) * ((L : ℝ) - (s : ℝ)) := by ring
            _ = (L : ℝ) - (s : ℝ) := by rw [hpc_eq, one_mul]
        rw [hpc1] at hmul; linarith
    · intro t; have hst := hsurv ⟨t.val, by omega⟩; rwa [hpref_lo (t.val + 1) (by omega)] at hst
  · intro ⟨hbK, hps, hsuf_cnt, hsuf_surv⟩
    refine ⟨by rw [countTrue_assembleZ_w275]; omega, ?_⟩
    intro t
    by_cases ht : t.val + 1 ≤ L - B
    · rw [hpref_lo (t.val + 1) ht]; exact hsuf_surv ⟨t.val, by omega⟩
    · set s := L - (t.val + 1)
      have hs_le : s ≤ B := by omega
      have hLs : L - s = t.val + 1 := by omega
      have hph := hpref_hi s hs_le
      rw [countTrue_assembleZ_w275, hsuf_cnt, Nat.sub_add_cancel hbK, hLs] at hph
      have hsub_r : ((countTruePrefix (assembleZ_w275 L B (le_of_lt hBL) b suf) (t.val + 1) : ℕ) : ℝ) =
          (K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) := by
        have : (countTruePrefix (assembleZ_w275 L B (le_of_lt hBL) b suf) (t.val + 1) : ℝ) +
            ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) = (K : ℝ) := by
          exact_mod_cast hph
        linarith
      have hpos := hps s hs_le
      have hLs_r : (t.val : ℝ) + 1 = (L : ℝ) - (s : ℝ) := by
        have : (t.val + 1 : ℕ) + s = L := by omega
        have hr : ((t.val : ℝ) + 1) + (s : ℝ) = (L : ℝ) := by exact_mod_cast this
        linarith
      rw [gt_iff_lt, hsub_r, hLs_r]
      have hmul : p_c * ((L : ℝ) - (s : ℝ)) * θ_c <
          ((K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ)) * θ_c := by
        have hpc1 : p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (L : ℝ) - (s : ℝ) := by
          calc p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (p_c * θ_c) * ((L : ℝ) - (s : ℝ)) := by ring
            _ = (L : ℝ) - (s : ℝ) := by rw [hpc_eq, one_mul]
        rw [hpc1]; linarith
      exact lt_of_mul_lt_mul_right hmul hth_pos.le

private lemma isActiveWin9_disjoint_w275 {B : ℕ} (b : Fin B → Bool) (y₁ y₂ : ℕ)
    (h1 : isActiveWin9 b y₁) (h2 : isActiveWin9 b y₂) (hne : y₁ ≠ y₂) :
    y₁ + 9 ≤ y₂ ∨ y₂ + 9 ≤ y₁ := by
  have hsym : ∀ a c : ℕ, isActiveWin9 b a → isActiveWin9 b c → a < c → a + 9 ≤ c := by
    intro a c ha hc hlt; by_contra hlt9; push Not at hlt9
    obtain ⟨_, _, _, _, _, _, _, ha0, _, ha3⟩ := ha
    obtain ⟨_, _, hz5, hz4, hz3, hz2, hz1, _, _, _⟩ := hc
    have hdiff : c - a = 1 ∨ c - a = 2 ∨ c - a = 3 ∨ c - a = 4 ∨ c - a = 5 ∨
        c - a = 6 ∨ c - a = 7 ∨ c - a = 8 := by omega
    rcases hdiff with h | h | h | h | h | h | h | h
    · have : (⟨c - 1, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz1; cases hz1
    · have : (⟨c - 2, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz2; cases hz2
    · have : (⟨c - 3, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz3; cases hz3
    · have : (⟨c - 4, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz4; cases hz4
    · have : (⟨c - 5, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz5; cases hz5
    · have : (⟨c - 3, by omega⟩ : Fin B) = ⟨a + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha3] at hz3; cases hz3
    · have : (⟨c - 4, by omega⟩ : Fin B) = ⟨a + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha3] at hz4; cases hz4
    · have : (⟨c - 5, by omega⟩ : Fin B) = ⟨a + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha3] at hz5; cases hz5
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (hsym y₁ y₂ h1 h2 hlt)
  · exact Or.inr (hsym y₂ y₁ h2 h1 hgt)

private def flipOn_w275 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ) : Fin B → Bool :=
  fun i => if ∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2 then !(b i) else b i

private lemma flipOn_invol_w275 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ) :
    flipOn_w275 (flipOn_w275 b T) T = b := by ext i; unfold flipOn_w275; split_ifs <;> simp

private lemma isActiveWin9_flipOn_iff_w275 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) (y' : ℕ) :
    isActiveWin9 (flipOn_w275 b T) y' ↔ isActiveWin9 b y' := by
  have hflip_at : ∀ (y : ℕ) (hy : y ∈ T),
      flipOn_w275 b T ⟨y + 1, by have := (hT y hy).2.1; omega⟩ = !(b ⟨y + 1, by have := (hT y hy).2.1; omega⟩) ∧
      flipOn_w275 b T ⟨y + 2, by have := (hT y hy).2.1; omega⟩ = !(b ⟨y + 2, by have := (hT y hy).2.1; omega⟩) := by
    intro y hy; constructor <;> (unfold flipOn_w275; simp only [ite_eq_left_iff]; intro h; exfalso; apply h; exact ⟨y, hy, by omega⟩)
  have hkeep : ∀ i : Fin B, (∀ y ∈ T, i.val ≠ y + 1 ∧ i.val ≠ y + 2) → flipOn_w275 b T i = b i := by
    intro i hi; unfold flipOn_w275
    have hnot : ¬ (∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2) := by
      rintro ⟨y, hy, h | h⟩; exact (hi y hy).1 h; exact (hi y hy).2 h
    rw [ite_eq_right hnot]
  have hanchor : ∀ (y : ℕ) (hy : y ∈ T),
      flipOn_w275 b T ⟨y, by have := (hT y hy).2.1; omega⟩ = true ∧
      flipOn_w275 b T ⟨y + 3, by have := (hT y hy).2.1; omega⟩ = true := by
    intro y hy; have hact := hT y hy
    have hne : ∀ z ∈ T, (y ≠ z + 1 ∧ y ≠ z + 2) ∧ (y + 3 ≠ z + 1 ∧ y + 3 ≠ z + 2) := by
      intro z hz
      by_cases hyz : y = z
      · subst hyz; omega
      · have hgap := isActiveWin9_disjoint_w275 b y z hact (hT z hz) hyz; omega
    exact ⟨by rw [hkeep _ (fun z hz => (hne z hz).1)]; exact hact.2.2.2.2.2.2.2.1,
           by rw [hkeep _ (fun z hz => (hne z hz).2)]; exact hact.2.2.2.2.2.2.2.2.2⟩
  constructor
  · intro hact'
    by_cases hmem : y' ∈ T
    · exact hT y' hmem
    · have hno_ov : ∀ y ∈ T, y' + 3 < y + 1 ∨ y + 2 < y' - 5 := by
        intro y hy; by_contra hov; push Not at hov
        obtain ⟨hy0, hy3⟩ := hanchor y hy
        obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, _, _⟩ := hact'
        have hzero_y : ∀ d ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
            flipOn_w275 b T ⟨y - d, by have := (hT y hy).2.1; omega⟩ = false := by
          intro d hd
          have hno_z : ∀ z ∈ T, y - d ≠ z + 1 ∧ y - d ≠ z + 2 := by
            intro z hz
            by_cases hyz : y = z
            · subst hyz; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
            · have hgap := isActiveWin9_disjoint_w275 b y z (hT y hy) (hT z hz) hyz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [hkeep _ hno_z]
          obtain ⟨_, _, a5, a4, a3, a2, a1, _⟩ := hT y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · exact a1
          · exact a2
          · exact a3
          · exact a4
          · exact a5
        by_cases hc : y' = y
        · exact hmem (hc ▸ hy)
        · by_cases h1 : y' = y - 2 ∨ y' = y - 1
          · rcases h1 with rfl | rfl
            · have := hzero_y 2 (by decide); rw [this] at ho0; cases ho0
            · have := hzero_y 1 (by decide); rw [this] at ho0; cases ho0
          · by_cases h2 : y' = y + 1 ∨ y' = y + 2 ∨ y' = y + 3 ∨ y' = y + 4 ∨ y' = y + 5
            · rcases h2 with rfl | rfl | rfl | rfl | rfl
              · have : (⟨y + 1 - 1, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz1; cases hz1
              · have : (⟨y + 2 - 2, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz2; cases hz2
              · have : (⟨y + 3 - 3, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz3; cases hz3
              · have : (⟨y + 4 - 4, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz4; cases hz4
              · have : (⟨y + 5 - 5, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz5; cases hz5
            · have h3' : y' = y + 6 ∨ y' = y + 7 := by omega
              rcases h3' with rfl | rfl
              · have : (⟨y + 6 - 3, by omega⟩ : Fin B) = ⟨y + 3, by omega⟩ := by ext; simp
                rw [this, hy3] at hz3; cases hz3
              · have : (⟨y + 7 - 4, by omega⟩ : Fin B) = ⟨y + 3, by omega⟩ := by ext; simp
                rw [this, hy3] at hz4; cases hz4
      have heq_on : ∀ (idx : ℕ) (hidx : idx < B), y' - 5 ≤ idx → idx ≤ y' + 3 →
          flipOn_w275 b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ := fun idx hidx hi1 hi2 =>
        hkeep ⟨idx, hidx⟩ (fun y hy => by dsimp only; rcases hno_ov y hy with h | h <;> omega)
      obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, hne, ho3⟩ := hact'
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [heq_on (y' - 5) _ (by omega) (by omega)] at hz5
      · rwa [heq_on (y' - 4) _ (by omega) (by omega)] at hz4
      · rwa [heq_on (y' - 3) _ (by omega) (by omega)] at hz3
      · rwa [heq_on (y' - 2) _ (by omega) (by omega)] at hz2
      · rwa [heq_on (y' - 1) _ (by omega) (by omega)] at hz1
      · rwa [heq_on y' _ (by omega) (by omega)] at ho0
      · rwa [heq_on (y' + 1) _ (by omega) (by omega), heq_on (y' + 2) _ (by omega) (by omega)] at hne
      · rwa [heq_on (y' + 3) _ (by omega) (by omega)] at ho3
  · intro hact; have hact0 := hact
    obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, hne, ho3⟩ := hact
    by_cases hmem : y' ∈ T
    · have hkeep_y : ∀ (idx : ℕ) (hidx : idx < B), (y' - 5 ≤ idx ∧ idx ≤ y' + 3) →
          idx ≠ y' + 1 → idx ≠ y' + 2 → flipOn_w275 b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ :=
        fun idx hidx hi h1 h2 =>
          hkeep ⟨idx, hidx⟩ (fun z hz => by
            dsimp only; by_cases hzy : y' = z
            · subst hzy; exact ⟨h1, h2⟩
            · have hgap := isActiveWin9_disjoint_w275 b y' z hact0 (hT z hz) hzy; omega)
      obtain ⟨hf1, hf2⟩ := hflip_at y' hmem
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep_y (y' - 5) _ (by omega) (by omega) (by omega)]; exact hz5
      · rw [hkeep_y (y' - 4) _ (by omega) (by omega) (by omega)]; exact hz4
      · rw [hkeep_y (y' - 3) _ (by omega) (by omega) (by omega)]; exact hz3
      · rw [hkeep_y (y' - 2) _ (by omega) (by omega) (by omega)]; exact hz2
      · rw [hkeep_y (y' - 1) _ (by omega) (by omega) (by omega)]; exact hz1
      · rw [hkeep_y y' _ (by omega) (by omega) (by omega)]; exact ho0
      · rw [hf1, hf2]; intro heq; exact hne (Bool.not_inj heq)
      · rw [hkeep_y (y' + 3) _ (by omega) (by omega) (by omega)]; exact ho3
    · have hkeep_all : ∀ (idx : ℕ) (hidx : idx < B), y' - 5 ≤ idx → idx ≤ y' + 3 →
          flipOn_w275 b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ := fun idx hidx hi1 hi2 =>
        hkeep ⟨idx, hidx⟩ (fun z hz => by
          dsimp only
          have hgap := isActiveWin9_disjoint_w275 b y' z hact0 (hT z hz) (fun h => hmem (h ▸ hz)); omega)
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep_all (y' - 5) _ (by omega) (by omega)]; exact hz5
      · rw [hkeep_all (y' - 4) _ (by omega) (by omega)]; exact hz4
      · rw [hkeep_all (y' - 3) _ (by omega) (by omega)]; exact hz3
      · rw [hkeep_all (y' - 2) _ (by omega) (by omega)]; exact hz2
      · rw [hkeep_all (y' - 1) _ (by omega) (by omega)]; exact hz1
      · rw [hkeep_all y' _ (by omega) (by omega)]; exact ho0
      · rw [hkeep_all (y' + 1) _ (by omega) (by omega), hkeep_all (y' + 2) _ (by omega) (by omega)]; exact hne
      · rw [hkeep_all (y' + 3) _ (by omega) (by omega)]; exact ho3

private lemma flipOn_preserves_stats_w275 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) :
    countTrue (flipOn_w275 b T) = countTrue b ∧
    bitProb (flipOn_w275 b T) = bitProb b ∧
    (∀ y ∈ T, countLe (flipOn_w275 b T) y = countLe b y) ∧
    (∀ d : ℝ, 0 < d → (prefSurv d (flipOn_w275 b T) ↔ prefSurv d b)) := by
  have hcount_prefix : ∀ t ≤ B, (∀ y ∈ T, t ≠ y + 2) →
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ flipOn_w275 b T i = true)).card =
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ b i = true)).card := by
    intro t ht hnot
    let sw : Fin B → Fin B := fun i =>
      if h : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2) then
        let y := Classical.choose h
        have hy := Classical.choose_spec h
        ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hy.1).2.1; split_ifs <;> omega⟩
      else i
    have hdisj : ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≠ y₂ → y₁ + 8 < y₂ ∨ y₂ + 8 < y₁ := fun y₁ h1 y₂ h2 hne => by
      have := isActiveWin9_disjoint_w275 b y₁ y₂ (hT y₁ h1) (hT y₂ h2) hne; omega
    have hsw_val : ∀ i : Fin B, i.val < t → (sw i).val < t ∧ flipOn_w275 b T (sw i) = b i := by
      intro i hi
      by_cases hex : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2)
      · set y := Classical.choose hex
        have ⟨hyT, hy2t, hyi⟩ := Classical.choose_spec hex
        have hsw_eq : sw i = ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ := by
          simp only [sw, hex, ↓reduceDIte]; rfl
        rw [hsw_eq]; have hact := hT y hyT
        have hfl_in : ∃ z ∈ T, (if i.val = y + 1 then y + 2 else y + 1) = z + 1 ∨
            (if i.val = y + 1 then y + 2 else y + 1) = z + 2 := by
          refine ⟨y, hyT, ?_⟩; split_ifs <;> [right; left] <;> rfl
        have hne_bits := hact.2.2.2.2.2.2.2.2.1
        refine ⟨by dsimp; split_ifs <;> omega, ?_⟩
        unfold flipOn_w275; dsimp only; rw [ite_eq_left hfl_in]
        rcases hyi with hi1 | hi2
        · have harg : (⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ : Fin B) =
              ⟨y + 2, by have := hact.2.1; omega⟩ := Fin.ext (ite_eq_left hi1)
          have hbi : b i = b ⟨y + 1, by have := hact.2.1; omega⟩ := congrArg b (Fin.ext hi1)
          rw [harg, hbi]
          cases h1 : b ⟨y + 1, by have := hact.2.1; omega⟩ <;>
            cases h2 : b ⟨y + 2, by have := hact.2.1; omega⟩
          · exact absurd (h1.trans h2.symm) hne_bits
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hne_bits
        · have hne1 : i.val ≠ y + 1 := by omega
          have harg : (⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ : Fin B) =
              ⟨y + 1, by have := hact.2.1; omega⟩ := Fin.ext (ite_eq_right hne1)
          have hbi : b i = b ⟨y + 2, by have := hact.2.1; omega⟩ := congrArg b (Fin.ext hi2)
          rw [harg, hbi]
          cases h1 : b ⟨y + 1, by have := hact.2.1; omega⟩ <;>
            cases h2 : b ⟨y + 2, by have := hact.2.1; omega⟩
          · exact absurd (h1.trans h2.symm) hne_bits
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hne_bits
      · have hsw_eq : sw i = i := by simp only [sw, hex, ↓reduceDIte]
        rw [hsw_eq]; refine ⟨hi, ?_⟩; unfold flipOn_w275
        have hnot2 : ¬ (∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2) := by
          rintro ⟨y, hyT, h | h⟩
          · exact hex ⟨y, hyT, by have := hnot y hyT; omega, Or.inl h⟩
          · exact hex ⟨y, hyT, by omega, Or.inr h⟩
        rw [ite_eq_right hnot2]
    have hsw_invol : ∀ i : Fin B, i.val < t → sw (sw i) = i := by
      intro i hi
      by_cases hex : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2)
      · set y := Classical.choose hex
        have ⟨hyT, hy2t, hyi⟩ := Classical.choose_spec hex
        have hsw1 : sw i = ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ := by
          simp only [sw, hex, ↓reduceDIte]; rfl
        rw [hsw1]
        have hex2 : ∃ z ∈ T, z + 2 < t ∧
            ((if i.val = y + 1 then y + 2 else y + 1) = z + 1 ∨
             (if i.val = y + 1 then y + 2 else y + 1) = z + 2) :=
          ⟨y, hyT, hy2t, by split_ifs <;> [right; left] <;> rfl⟩
        have hz_eq : Classical.choose hex2 = y := by
          set z := Classical.choose hex2
          have ⟨hzT, _, hzi⟩ := Classical.choose_spec hex2
          set w := if i.val = y + 1 then y + 2 else y + 1
          have hw_in : w = y + 2 ∨ w = y + 1 := by dsimp only [w]; split_ifs <;> simp
          have hzi' : w = z + 1 ∨ w = z + 2 := hzi
          by_contra hne
          rcases hdisj y hyT z hzT (Ne.symm hne) with h | h <;> omega
        simp only [sw, hex2, ↓reduceDIte, hz_eq]
        exact Fin.ext (by dsimp only; rcases hyi with h | h <;> split_ifs <;> omega)
      · have hsw1 : sw i = i := by simp only [sw, hex, ↓reduceDIte]
        rw [hsw1, hsw1]
    symm; refine Finset.card_bij (fun i _ => sw i) ?_ ?_ ?_
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      have ⟨h3, h4⟩ := hsw_val i h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4.trans h2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2.1; have h2 := (Finset.mem_filter.mp hi₂).2.1
      rw [← hsw_invol i₁ h1, ← hsw_invol i₂ h2, heq]
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have ⟨h3, _⟩ := hsw_val j h1
      refine ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, ?_⟩, hsw_invol j h1⟩
      have ⟨_, h5⟩ := hsw_val (sw j) h3; rw [hsw_invol j h1] at h5; exact h5.symm.trans h2
  have hcnt : countTrue (flipOn_w275 b T) = countTrue b := by
    have hnot : ∀ y ∈ T, B ≠ y + 2 := fun y hy => by have := (hT y hy).2.1; omega
    have h1 := hcount_prefix B le_rfl hnot
    unfold countTrue
    have heq1 : (Finset.univ.filter (fun i : Fin B => i.val < B ∧ flipOn_w275 b T i = true)) =
        Finset.univ.filter (fun i : Fin B => flipOn_w275 b T i = true) := by ext i; simp
    have heq2 : (Finset.univ.filter (fun i : Fin B => i.val < B ∧ b i = true)) =
        Finset.univ.filter (fun i : Fin B => b i = true) := by ext i; simp
    rwa [heq1, heq2] at h1
  have hprob : bitProb (flipOn_w275 b T) = bitProb b := by
    have hbit : ∀ f : Fin B → Bool, bitProb f = p_c ^ countTrue f * q_c ^ (B - countTrue f) := by
      intro f; unfold bitProb countTrue
      have hpart : ∏ i : Fin B, (if f i = true then p_c else q_c) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin B => f i = true), p_c) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin B => f i ≠ true), q_c) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin B)) (fun i => f i = true)]
        refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      rw [hpart, Finset.prod_const, Finset.prod_const]
      have hcomp : (Finset.univ.filter (fun i : Fin B => f i ≠ true)).card =
          B - (Finset.univ.filter (fun i : Fin B => f i = true)).card := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B))) (p := fun i => f i = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot; simp only [ne_eq]; omega
      rw [hcomp]
    rw [hbit, hbit, hcnt]
  have hry : ∀ y ∈ T, countLe (flipOn_w275 b T) y = countLe b y := by
    intro y hy
    have hnot : ∀ z ∈ T, y + 1 ≠ z + 2 := fun z hz => by
      by_cases hzy : y = z
      · subst hzy; omega
      · have := isActiveWin9_disjoint_w275 b y z (hT y hy) (hT z hz) hzy; omega
    have h1 := hcount_prefix (y + 1) (by have := (hT y hy).2.1; omega) hnot
    unfold countLe
    have heq1 : (Finset.univ.filter (fun i : Fin B => i.val < y + 1 ∧ flipOn_w275 b T i = true)) =
        Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ flipOn_w275 b T i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    have heq2 : (Finset.univ.filter (fun i : Fin B => i.val < y + 1 ∧ b i = true)) =
        Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rwa [heq1, heq2] at h1
  have hsurv_dir : ∀ (f g : Fin B → Bool) (_hfg : ∀ t ≤ B, (∀ y ∈ T, t ≠ y + 2) →
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ f i = true)).card =
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ g i = true)).card)
      (_hTf : ∀ y ∈ T, isActiveWin9 f y) (d : ℝ), prefSurv d g → prefSurv d f := by
    intro f g hfg hTf d hsg t ht
    obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w275
    by_cases hex : ∃ y ∈ T, t = y + 2
    · obtain ⟨y, hyT, rfl⟩ := hex
      have hact := hTf y hyT
      have hnot5 : ∀ z ∈ T, y - 5 ≠ z + 2 := fun z hz => by
        by_cases hzy : y = z
        · subst hzy; omega
        · have := isActiveWin9_disjoint_w275 b y z (hT y hyT) (hT z hz) hzy; omega
      have h5_eq := hfg (y - 5) (by have := hact.2.1; omega) hnot5
      have hcnt_step : (Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ f i = true)).card ≤
          (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ f i = true)).card + 2 := by
        have hsub : Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ f i = true) ⊆
            Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ f i = true) ∪
            {⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩} := by
          intro i hi; have ⟨hlt, htr⟩ := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          by_cases h5 : i.val < y - 5
          · left; exact ⟨Finset.mem_univ _, h5, htr⟩
          · right; obtain ⟨_, _, hz5, hz4, hz3, hz2, hz1, _, _, _⟩ := hact
            have hcases : i.val = y - 5 ∨ i.val = y - 4 ∨ i.val = y - 3 ∨ i.val = y - 2 ∨
                i.val = y - 1 ∨ i.val = y ∨ i.val = y + 1 := by omega
            rcases hcases with h | h | h | h | h | h | h
            · have : i = ⟨y - 5, by omega⟩ := Fin.ext h; rw [this, hz5] at htr; cases htr
            · have : i = ⟨y - 4, by omega⟩ := Fin.ext h; rw [this, hz4] at htr; cases htr
            · have : i = ⟨y - 3, by omega⟩ := Fin.ext h; rw [this, hz3] at htr; cases htr
            · have : i = ⟨y - 2, by omega⟩ := Fin.ext h; rw [this, hz2] at htr; cases htr
            · have : i = ⟨y - 1, by omega⟩ := Fin.ext h; rw [this, hz1] at htr; cases htr
            · left; exact Fin.ext h
            · right; exact Fin.ext h
        have hcard := Finset.card_le_card hsub
        have hu := Finset.card_union_le
          (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ f i = true))
          {⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩}
        have hpair : ({⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩} : Finset (Fin B)).card ≤ 2 :=
          Finset.card_le_two
        omega
      have hpos5 : 0 < prefHeight d g (y - 5) := hsg (y - 5) (by have := hact.2.1; omega)
      unfold prefHeight at hpos5 ⊢
      have hcnt_r : ((Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ f i = true)).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ g i = true)).card : ℝ) + 2 := by
        rw [← h5_eq]; exact_mod_cast hcnt_step
      have hy2_r : ((y + 2 : ℕ) : ℝ) = ((y - 5 : ℕ) : ℝ) + 7 := by
        have := hact.1; exact_mod_cast (by omega : y + 2 = (y - 5) + 7)
      rw [hy2_r]; nlinarith
    · push Not at hex; have heq := hfg t ht hex; unfold prefHeight; rw [heq]; exact hsg t ht
  exact ⟨hcnt, hprob, hry, fun d _ =>
    ⟨hsurv_dir b (flipOn_w275 b T) (fun t ht hnot => (hcount_prefix t ht hnot).symm) hT d,
     hsurv_dir (flipOn_w275 b T) b hcount_prefix (fun y hy => (isActiveWin9_flipOn_iff_w275 b T hT y).mpr (hT y hy)) d⟩⟩

private lemma y0Terras_flipSingle_w275 (L B K y : ℕ) (hBL : B ≤ L)
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool)
    (hact : isActiveWin9 b y) (hK_eq : K = countTrue suf + countTrue b) :
    let Z := assembleZ_w275 L B hBL b suf
    let Z' := assembleZ_w275 L B hBL (flipOn_w275 b {y}) suf
    let r_y := countLe b y
    let σ : ℤ := if b ⟨y + 1, by have := hact.2.1; omega⟩ = false then 1 else -1
    (y0Terras Z' : ZMod (3 ^ K)) = (y0Terras Z : ZMod (3 ^ K)) +
      (σ : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ r_y * (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) := by
  intro Z Z' r_y σ
  have hy3 : y + 3 < B := hact.2.1
  have hcnt_b : countTrue (flipOn_w275 b {y}) = countTrue b :=
    (flipOn_preserves_stats_w275 b {y} (by simpa using hact)).1
  have hcntZ : countTrue Z = K := by rw [countTrue_assembleZ_w275]; omega
  have hcntZ' : countTrue Z' = K := by rw [countTrue_assembleZ_w275, hcnt_b]; omega
  have hy0Z : (y0Terras Z : ZMod (3 ^ K)) =
      (carryTerras Z : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ L) := by
    unfold y0Terras; rw [hcntZ]; exact ZMod.natCast_zmod_val _
  have hy0Z' : (y0Terras Z' : ZMod (3 ^ K)) =
      (carryTerras Z' : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ L) := by
    unfold y0Terras; rw [hcntZ']; exact ZMod.natCast_zmod_val _
  rw [hy0Z, hy0Z']
  set i₁ : Fin L := ⟨L - 1 - (y + 2), by omega⟩
  set i₂ : Fin L := ⟨L - 1 - (y + 1), by omega⟩
  have hi12 : i₁.val + 1 = i₂.val := by dsimp [i₁, i₂]; omega
  have hne12 : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
  have hZ_i1 : Z i₁ = b ⟨y + 2, by omega⟩ := by
    have hnlt : ¬ (i₁.val < L - B) := by dsimp [i₁]; omega
    simp only [Z, assembleZ_w275, hnlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp [i₁]; omega)
  have hZ_i2 : Z i₂ = b ⟨y + 1, by omega⟩ := by
    have hnlt : ¬ (i₂.val < L - B) := by dsimp [i₂]; omega
    simp only [Z, assembleZ_w275, hnlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp [i₂]; omega)
  have hZ'_i1 : Z' i₁ = !(b ⟨y + 2, by omega⟩) := by
    have hnlt : ¬ (i₁.val < L - B) := by dsimp [i₁]; omega
    simp only [Z', assembleZ_w275, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - i₁.val, by omega⟩ : Fin B) = ⟨y + 2, by omega⟩ := Fin.ext (by dsimp [i₁]; omega)
    rw [hidx]; unfold flipOn_w275; simp
  have hZ'_i2 : Z' i₂ = !(b ⟨y + 1, by omega⟩) := by
    have hnlt : ¬ (i₂.val < L - B) := by dsimp [i₂]; omega
    simp only [Z', assembleZ_w275, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - i₂.val, by omega⟩ : Fin B) = ⟨y + 1, by omega⟩ := Fin.ext (by dsimp [i₂]; omega)
    rw [hidx]; unfold flipOn_w275; simp
  have hZ_eq_other : ∀ i : Fin L, i ≠ i₁ → i ≠ i₂ → Z' i = Z i := by
    intro i h1 h2; dsimp only [Z, Z', assembleZ_w275]
    split_ifs with hlt
    · rfl
    · unfold flipOn_w275
      have hnot : ¬ (∃ z ∈ ({y} : Finset ℕ), L - 1 - i.val = z + 1 ∨ L - 1 - i.val = z + 2) := by
        rintro ⟨z, hz, heq | heq⟩
        · rw [Finset.mem_singleton] at hz; subst hz; exact h2 (Fin.ext (by dsimp [i₂]; omega))
        · rw [Finset.mem_singleton] at hz; subst hz; exact h1 (Fin.ext (by dsimp [i₁]; omega))
      rw [ite_eq_right hnot]
  have hne_b := hact.2.2.2.2.2.2.2.2.1
  have hpref_other : ∀ i : Fin L, i ≠ i₁ → i ≠ i₂ → countTruePrefix Z' i.val = countTruePrefix Z i.val := by
    intro i h1 h2; unfold countTruePrefix
    by_cases hlt : i.val < i₁.val
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hj => ?_
      rw [hZ_eq_other j (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; omega)]
    · have hgt : i₂.val < i.val := by
        have h1v : i.val ≠ i₁.val := fun h => h1 (Fin.ext h)
        have h2v : i.val ≠ i₂.val := fun h => h2 (Fin.ext h)
        omega
      let sw : Fin L → Fin L := fun j => if j = i₁ then i₂ else if j = i₂ then i₁ else j
      refine Finset.card_bij (fun j _ => sw j) ?_ ?_ ?_
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [sw]; split_ifs <;> omega
        · dsimp only [sw]; split_ifs with hc1 hc2
          · subst hc1; rw [hZ'_i1] at hj2; rw [hZ_i2]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · subst hc2; rw [hZ'_i2] at hj2; rw [hZ_i1]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · rwa [hZ_eq_other j hc1 hc2] at hj2
      · intro j₁ _ j₂ _ heq
        have hinv : ∀ j : Fin L, sw (sw j) = j := fun j => by
          dsimp only [sw]; split_ifs with h1 h2 <;> simp_all [hne12.symm]
        rw [← hinv j₁, ← hinv j₂, heq]
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hinv : ∀ u : Fin L, sw (sw u) = u := fun u => by
          dsimp only [sw]; split_ifs with h1 h2 <;> simp_all [hne12.symm]
        refine ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hinv j⟩
        · dsimp only [sw]; split_ifs <;> omega
        · dsimp only [sw]; split_ifs with hc1 hc2
          · subst hc1; rw [hZ_i1] at hj2; rw [hZ'_i2]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · subst hc2; rw [hZ_i2] at hj2; rw [hZ'_i1]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · rw [hZ_eq_other j hc1 hc2]; exact hj2
  have hpref_i1_eq : countTruePrefix Z' i₁.val = countTruePrefix Z i₁.val := by
    unfold countTruePrefix; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hj => ?_
    rw [hZ_eq_other j (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; omega)]
  have hK_sub_c : K - 1 - countTruePrefix Z i₁.val = r_y := by
    have hbij_gt : (Finset.univ.filter (fun j : Fin L => i₂.val < j.val ∧ Z j = true)).card = r_y := by
      symm; dsimp only [r_y]; unfold countLe
      refine Finset.card_bij (fun k _ => ⟨L - 1 - k.val, by omega⟩) ?_ ?_ ?_
      · intro k hk; have ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp [i₂]; omega, ?_⟩
        have hnlt : ¬ (L - 1 - k.val < L - B) := by omega
        simp only [Z, assembleZ_w275, hnlt, ↓reduceDIte]
        have hidx : (⟨L - 1 - (L - 1 - k.val), by omega⟩ : Fin B) = k := Fin.ext (by dsimp only; omega)
        rwa [hidx]
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hnlt : ¬ (j.val < L - B) := by dsimp [i₂] at hj1; omega
        simp only [Z, assembleZ_w275, hnlt, ↓reduceDIte] at hj2
        refine ⟨⟨L - 1 - j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₂] at hj1 ⊢; omega, hj2⟩, ?_⟩
        ext; dsimp; omega
    have hmid : (Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true)).card = 1 := by
      cases hb1 : b ⟨y + 1, _⟩ <;> cases hb2 : b ⟨y + 2, _⟩
      · exact absurd (hb1.trans hb2.symm) hne_b
      · have heq : Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true) = {i₁} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, htr⟩; rfl; rw [hZ_i2, hb1] at htr; cases htr
          · rintro rfl; exact ⟨Or.inl rfl, by rw [hZ_i1, hb2]⟩
        rw [heq, Finset.card_singleton]
      · have heq : Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true) = {i₂} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, htr⟩; rw [hZ_i1, hb2] at htr; cases htr; rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [hZ_i2, hb1]⟩
        rw [heq, Finset.card_singleton]
      · exact absurd (hb1.trans hb2.symm) hne_b
    have htot : countTruePrefix Z i₁.val + 1 + r_y = K := by
      rw [← hcntZ, ← hbij_gt, ← hmid]; unfold countTrue countTruePrefix
      rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        · intro h
          by_cases h1 : j.val < i₁.val
          · left; left; exact ⟨h1, h⟩
          · by_cases h2 : j.val = i₁.val
            · left; right; exact ⟨Or.inl (Fin.ext h2), h⟩
            · by_cases h3 : j.val = i₂.val
              · left; right; exact ⟨Or.inr (Fin.ext h3), h⟩
              · right; exact ⟨by omega, h⟩
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, hlt, _⟩ | ⟨_, rfl | rfl, _⟩ <;> omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter] at h1 h2
        rcases h2.2.1 with rfl | rfl <;> omega
    omega
  have hcarry_diff : (carryTerras Z' : ℤ) - (carryTerras Z : ℤ) =
      σ * (3 : ℤ) ^ r_y * (2 : ℤ) ^ i₁.val := by
    unfold carryTerras; push_cast; rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ f : Fin L → ℤ,
        ∑ i : Fin L, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩), add_assoc]
    rw [hsplit]
    have hrest0 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
        ((if Z' i = true then (3 : ℤ) ^ (countTrue Z' - 1 - countTruePrefix Z' i.val) * (2 : ℤ) ^ i.val else 0) -
         (if Z i = true then (3 : ℤ) ^ (countTrue Z - 1 - countTruePrefix Z i.val) * (2 : ℤ) ^ i.val else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hZ_eq_other i h1 h2, hcntZ', hcntZ, hpref_other i h1 h2, sub_self]
    rw [hrest0, add_zero, hcntZ', hcntZ]
    have hpref_i2_of : ∀ (f : Fin L → Bool), f i₁ = false → countTruePrefix f i₂.val = countTruePrefix f i₁.val := by
      intro f hf; unfold countTruePrefix; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        by_contra hge; have heq : j = i₁ := Fin.ext (by omega)
        rw [heq, hf] at h2; cases h2
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have h2pow : (2 : ℤ) ^ i₂.val = 2 * (2 : ℤ) ^ i₁.val := by rw [← hi12, pow_succ']
    cases hb1 : b ⟨y + 1, _⟩ <;> cases hb2 : b ⟨y + 2, _⟩
    · exact absurd (hb1.trans hb2.symm) hne_b
    · have hσ : σ = 1 := by simp [σ, hb1]
      have hZi1 : Z i₁ = true := by rw [hZ_i1, hb2]
      have hZi2 : Z i₂ = false := by rw [hZ_i2, hb1]
      have hZ'i1 : Z' i₁ = false := by rw [hZ'_i1, hb2]; rfl
      have hZ'i2 : Z' i₂ = true := by rw [hZ'_i2, hb1]; rfl
      rw [hσ, hZi1, hZi2, hZ'i1, hZ'i2, hpref_i2_of Z' hZ'i1, hpref_i1_eq, hK_sub_c, h2pow]; simp; ring
    · have hσ : σ = -1 := by simp [σ, hb1]
      have hZi1 : Z i₁ = false := by rw [hZ_i1, hb2]
      have hZi2 : Z i₂ = true := by rw [hZ_i2, hb1]
      have hZ'i1 : Z' i₁ = true := by rw [hZ'_i1, hb2]; rfl
      have hZ'i2 : Z' i₂ = false := by rw [hZ'_i2, hb1]; rfl
      rw [hσ, hZi1, hZi2, hZ'i1, hZ'i2, hpref_i2_of Z hZi1, hpref_i1_eq, hK_sub_c, h2pow]; simp; ring
    · exact absurd (hb1.trans hb2.symm) hne_b
  have hcarry_zmod : (carryTerras Z' : ZMod (3 ^ K)) =
      (carryTerras Z : ZMod (3 ^ K)) + (σ : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ r_y * (2 : ZMod (3 ^ K)) ^ i₁.val := by
    have hz : (((carryTerras Z' : ℤ) - (carryTerras Z : ℤ) : ℤ) : ZMod (3 ^ K)) =
        (((σ * (3 : ℤ) ^ r_y * (2 : ℤ) ^ i₁.val : ℤ)) : ZMod (3 ^ K)) :=
      congrArg (fun x : ℤ => (x : ZMod (3 ^ K))) hcarry_diff
    push_cast at hz; exact eq_add_of_sub_eq' hz
  have hu2 : IsUnit (2 : ZMod (3 ^ K)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr ((by decide : Nat.Coprime 2 3).pow_right K)
  have h2_cancel : (2 : ZMod (3 ^ K)) ^ i₁.val * ((2 : ZMod (3 ^ K))⁻¹) ^ L =
      ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹ := by
    have hL_split : L = i₁.val + (y + 3) := by dsimp [i₁]; omega
    have hL_pow : ((2 : ZMod (3 ^ K))⁻¹) ^ L =
        ((2 : ZMod (3 ^ K))⁻¹) ^ i₁.val * ((2 : ZMod (3 ^ K))⁻¹) ^ (y + 3) := by
      rw [← pow_add, ← hL_split]
    rw [hL_pow, ← mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow, one_mul]
    apply (hu2.pow (y + 3)).mul_left_cancel
    rw [← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow, ZMod.mul_inv_of_unit _ (hu2.pow (y + 3))]
  rw [hcarry_zmod, add_mul, mul_assoc, mul_assoc, h2_cancel, ← mul_assoc]

private lemma y0Terras_flipOn_w275 (L B K : ℕ) (hBL : B ≤ L)
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) (hK_eq : K = countTrue suf + countTrue b) :
    (y0Terras (assembleZ_w275 L B hBL (flipOn_w275 b T) suf) : ZMod (3 ^ K)) =
    (y0Terras (assembleZ_w275 L B hBL b suf) : ZMod (3 ^ K)) +
    ∑ y ∈ T, ((if ∃ h : y + 1 < B, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ZMod (3 ^ K)) *
      (3 : ZMod (3 ^ K)) ^ (countLe b y) * (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) := by
  induction T using Finset.induction_on with
  | empty =>
    have hf0 : flipOn_w275 b ∅ = b := by ext i; unfold flipOn_w275; simp
    rw [hf0, Finset.sum_empty, add_zero]
  | @insert y T' hyT' ih =>
    have hT' : ∀ z ∈ T', isActiveWin9 b z := fun z hz => hT z (Finset.mem_insert_of_mem hz)
    have hact_y : isActiveWin9 b y := hT y (Finset.mem_insert_self y T')
    have hflip_step : flipOn_w275 b (insert y T') = flipOn_w275 (flipOn_w275 b T') {y} := by
      ext i; unfold flipOn_w275
      by_cases hiy : i.val = y + 1 ∨ i.val = y + 2
      · have hnotT' : ¬ (∃ z ∈ T', i.val = z + 1 ∨ i.val = z + 2) := by
          rintro ⟨z, hz, hiz⟩
          have hgap := isActiveWin9_disjoint_w275 b y z hact_y (hT' z hz) (fun h => hyT' (h ▸ hz))
          rcases hiy with h1 | h1 <;> rcases hiz with h2 | h2 <;> omega
        simp [hiy, hnotT']
      · have hiff : (∃ z ∈ insert y T', i.val = z + 1 ∨ i.val = z + 2) ↔
            (∃ z ∈ T', i.val = z + 1 ∨ i.val = z + 2) := by
          constructor
          · rintro ⟨z, hz, hiz⟩; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact absurd hiz hiy
            · exact ⟨z, hz', hiz⟩
          · rintro ⟨z, hz, hiz⟩; exact ⟨z, Finset.mem_insert_of_mem hz, hiz⟩
        have hnoty : ¬ (∃ z ∈ ({y} : Finset ℕ), i.val = z + 1 ∨ i.val = z + 2) := by simpa using hiy
        simp only [hnoty, ↓reduceIte, hiff]
    have hact_y' : isActiveWin9 (flipOn_w275 b T') y := (isActiveWin9_flipOn_iff_w275 b T' hT' y).mpr hact_y
    have hK' : K = countTrue suf + countTrue (flipOn_w275 b T') := by
      rw [(flipOn_preserves_stats_w275 b T' hT').1]; exact hK_eq
    rw [hflip_step, y0Terras_flipSingle_w275 L B K y hBL (flipOn_w275 b T') suf hact_y' hK', ih hT',
      Finset.sum_insert hyT']
    have hry_eq : countLe (flipOn_w275 b T') y = countLe b y := by
      have hstats := (flipOn_preserves_stats_w275 b (insert y T') hT).2.2.1 y (Finset.mem_insert_self y T')
      have hle_eq : ∀ i : Fin B, i.val ≤ y → flipOn_w275 b (insert y T') i = flipOn_w275 b T' i := by
        intro i hi; rw [hflip_step]; unfold flipOn_w275
        have hnot : ¬ (∃ z ∈ ({y} : Finset ℕ), i.val = z + 1 ∨ i.val = z + 2) := by
          simp only [Finset.mem_singleton, exists_eq_left]; omega
        rw [ite_eq_right hnot]
      rw [← hstats]; unfold countLe; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by rw [hle_eq i hi]
    have hb1_eq : flipOn_w275 b T' ⟨y + 1, by have := hact_y.2.1; omega⟩ = b ⟨y + 1, by have := hact_y.2.1; omega⟩ := by
      unfold flipOn_w275
      have hnot : ¬ (∃ z ∈ T', y + 1 = z + 1 ∨ y + 1 = z + 2) := by
        rintro ⟨z, hz, h | h⟩
        · have h_eq : y = z := by omega
          exact hyT' (h_eq.symm ▸ hz)
        · have := isActiveWin9_disjoint_w275 b y z hact_y (hT' z hz) (fun heq => hyT' (heq ▸ hz)); omega
      rw [ite_eq_right hnot]
    have hcond_eq : (if flipOn_w275 b T' ⟨y + 1, by have := hact_y.2.1; omega⟩ = false then (1 : ℤ) else -1) =
        (if ∃ h : y + 1 < B, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1) := by
      rw [hb1_eq]; by_cases hb : b ⟨y + 1, by have := hact_y.2.1; omega⟩ = false
      · simp [hb, show y + 1 < B by have := hact_y.2.1; omega]
      · simp [hb]
    rw [hry_eq, hcond_eq]; ring

private lemma reciprocity_cos_diff_w275 (E K R_pow v y r_y : ℕ) (ξ c_odd : ℤ)
    (hK : 1 ≤ K) (_hn_lo : 1 ≤ y + 3 + R_pow - v) (hn_hi : y + 3 + R_pow - v ≤ E)
    (hv_le : v ≤ y + 3 + R_pow)
    (hcong : (2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K)) =
      (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v) :
    let n := y + 3 + R_pow - v
    let z₀ : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
    let u_inv := (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val
    |(|Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)))| -
      |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ))|)| ≤
    4 * |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by
  intro n z₀ u_inv
  have h3K_pos : 0 < 3 ^ K := by positivity
  have h2n_pos : 0 < 2 ^ n := by positivity
  have h2E_pos : 0 < 2 ^ E := by positivity
  have : NeZero (3 ^ K) := ⟨h3K_pos.ne'⟩
  have : NeZero (2 ^ n) := ⟨h2n_pos.ne'⟩
  have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
  have hu2_3K : IsUnit (2 : ZMod (3 ^ K)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr ((by decide : Nat.Coprime 2 3).pow_right K)
  have hu3_2n : IsUnit (3 : ZMod (2 ^ n)) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ n)).mpr ((by decide : Nat.Coprime 3 2).pow_right n)
  have hstep1 : (ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹ =
      (c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹ := by
    have hpow_eq : (2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow =
        (2 : ZMod (3 ^ K)) ^ n * (2 : ZMod (3 ^ K)) ^ v := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [n]; omega
    have hu_lhs : IsUnit ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) :=
      (hu2_3K.pow _).mul (hu2_3K.pow _)
    have hmul : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
        ((ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) =
        ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
        ((c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) := by
      have hl : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
          ((ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) =
          (2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K)) := by
        calc _ = ((2 : ZMod (3 ^ K)) ^ (y + 3) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) *
              ((2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K))) := by ring
          _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ (hu2_3K.pow _)]
          _ = _ := one_mul _
      have hr : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
          ((c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) =
          (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
        rw [hpow_eq]
        calc _ = ((2 : ZMod (3 ^ K)) ^ n * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) *
              ((c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v) := by ring
          _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ (hu2_3K.pow _)]
          _ = _ := one_mul _
      rw [hl, hr]; exact hcong
    exact hu_lhs.mul_left_cancel hmul
  set w_inv : ℕ := (((2 : ZMod (3 ^ K)) ^ n)⁻¹).val
  have hw_mul : ((2 ^ n * w_inv : ℕ) : ZMod (3 ^ K)) = 1 := by
    push_cast; dsimp only [w_inv]; rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ (hu2_3K.pow n)]
  have hw_pos : 1 ≤ 2 ^ n * w_inv := by
    by_contra h0; have hz : 2 ^ n * w_inv = 0 := by omega
    rw [hz, Nat.cast_zero] at hw_mul
    have : Fact (1 < 3 ^ K) := ⟨by have : 3 ≤ 3 ^ K := le_self_pow₀ (by norm_num) (by omega); omega⟩
    have hv := congrArg ZMod.val hw_mul; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  have hdvd_3K : 3 ^ K ∣ (2 ^ n * w_inv - 1) := by
    have h0 : ((2 ^ n * w_inv - 1 : ℕ) : ZMod (3 ^ K)) = 0 := by
      rw [Nat.cast_sub hw_pos, hw_mul, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  obtain ⟨w_rec, hw_rec⟩ := hdvd_3K
  have hrec_eq : 2 ^ n * w_inv = 1 + w_rec * 3 ^ K := by rw [mul_comm w_rec]; omega
  have hw_mod_2n : (w_rec : ZMod (2 ^ n)) = (z₀.val : ZMod (2 ^ n)) := by
    have hz_cast : (z₀.val : ZMod (2 ^ n)) = -((3 : ZMod (2 ^ n))⁻¹) ^ K := by
      have hdvd : 2 ^ n ∣ 2 ^ E := pow_dvd_pow 2 hn_hi
      have h1 := map_natCast (ZMod.castHom hdvd (ZMod (2 ^ n))) z₀.val
      rw [ZMod.natCast_zmod_val] at h1; rw [← h1]; dsimp only [z₀]; rw [map_neg, map_pow]
      have hinv : ZMod.castHom hdvd (ZMod (2 ^ n)) ((3 : ZMod (2 ^ E))⁻¹) = (3 : ZMod (2 ^ n))⁻¹ := by
        have hu3E : IsUnit (3 : ZMod (2 ^ E)) :=
          (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
        apply hu3_2n.mul_left_cancel
        have h3 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ n))) (ZMod.mul_inv_of_unit (3 : ZMod (2 ^ E)) hu3E)
        rw [map_mul, map_one, map_ofNat] at h3; rw [h3, ZMod.mul_inv_of_unit _ hu3_2n]
      rw [hinv]
    rw [hz_cast]
    have hmul3 : (w_rec : ZMod (2 ^ n)) * (3 : ZMod (2 ^ n)) ^ K = -1 := by
      have h := congrArg (fun m : ℕ => (m : ZMod (2 ^ n))) hrec_eq
      push_cast at h
      rw [show (2 : ZMod (2 ^ n)) ^ n = ((2 ^ n : ℕ) : ZMod (2 ^ n)) by push_cast; rfl,
        ZMod.natCast_self, zero_mul] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have := congrArg (· * ((3 : ZMod (2 ^ n))⁻¹) ^ K) hmul3
    rw [mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit _ hu3_2n, one_pow, mul_one, neg_one_mul] at this
    exact this
  have hint_diff : ∃ k : ℤ,
      ((ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)) -
      (((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ)) =
      (k : ℝ) + ((c_odd : ℝ) * (3 : ℝ) ^ r_y) / ((2 ^ n : ℝ) * (3 ^ K : ℝ)) := by
    have hd1 : ((3 ^ K : ℕ) : ℤ) ∣ (ξ * (u_inv : ℤ) - c_odd * (w_inv : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; dsimp only [u_inv, w_inv]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hstep1, sub_self]
    obtain ⟨k₁, hk₁⟩ := hd1
    have hd2 : ((2 ^ n : ℕ) : ℤ) ∣ ((w_rec : ℤ) - (z₀.val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; exact sub_eq_zero.mpr hw_mod_2n
    obtain ⟨k₂, hk₂⟩ := hd2
    refine ⟨k₁ * (3 : ℤ) ^ r_y + c_odd * (3 : ℤ) ^ r_y * k₂, ?_⟩
    have hrec_R : (w_inv : ℝ) / (3 ^ K : ℝ) = (w_rec : ℝ) / (2 ^ n : ℝ) + 1 / ((2 ^ n : ℝ) * (3 ^ K : ℝ)) := by
      have hR : (2 ^ n : ℝ) * (w_inv : ℝ) = 1 + (w_rec : ℝ) * (3 ^ K : ℝ) := by exact_mod_cast hrec_eq
      field_simp [(by positivity : (3 ^ K : ℝ) ≠ 0), (by positivity : (2 ^ n : ℝ) ≠ 0)]; linarith
    have hk1_R : (ξ : ℝ) * (u_inv : ℝ) = (c_odd : ℝ) * (w_inv : ℝ) + (3 ^ K : ℝ) * (k₁ : ℝ) := by
      have h1 : (ξ : ℝ) * (u_inv : ℝ) - (c_odd : ℝ) * (w_inv : ℝ) = (3 ^ K : ℝ) * (k₁ : ℝ) := by exact_mod_cast hk₁
      linarith
    have hk2_R : (w_rec : ℝ) = (z₀.val : ℝ) + (2 ^ n : ℝ) * (k₂ : ℝ) := by
      have h2 : (w_rec : ℝ) - (z₀.val : ℝ) = (2 ^ n : ℝ) * (k₂ : ℝ) := by exact_mod_cast hk₂
      linarith
    have h1 : (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ) =
        (k₁ : ℝ) * (3 : ℝ) ^ r_y + (c_odd : ℝ) * (3 : ℝ) ^ r_y * ((w_inv : ℝ) / (3 ^ K : ℝ)) := by
      have h3K_ne : (3 ^ K : ℝ) ≠ 0 := by positivity
      calc (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)
          = ((ξ : ℝ) * (u_inv : ℝ)) * (3 : ℝ) ^ r_y / (3 ^ K : ℝ) := by ring
        _ = ((c_odd : ℝ) * (w_inv : ℝ) + (3 ^ K : ℝ) * (k₁ : ℝ)) * (3 : ℝ) ^ r_y / (3 ^ K : ℝ) := by rw [hk1_R]
        _ = _ := by field_simp [h3K_ne]; ring
    rw [h1, hrec_R, hk2_R]; push_cast
    field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0), (by positivity : (3 ^ K : ℝ) ≠ 0)]; ring
  obtain ⟨k, hk⟩ := hint_diff
  set θ₁ : ℝ := (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)
  set θ₂ : ℝ := ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ)
  set δ : ℝ := ((c_odd : ℝ) * (3 : ℝ) ^ r_y) / ((2 ^ n : ℝ) * (3 ^ K : ℝ))
  have hθ1 : θ₁ = θ₂ + (k : ℝ) + δ := by linarith
  have hcos_per : |Real.cos (Real.pi * (θ₂ + (k : ℝ)))| = |Real.cos (Real.pi * θ₂)| := by
    rw [mul_add, mul_comm Real.pi (k : ℝ), abs_cos_add_int_pi_w275]
  have hθ2_eq : Real.pi * ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ) = Real.pi * θ₂ := by
    dsimp [θ₂]; ring
  rw [hθ2_eq, hθ1, ← hcos_per]
  calc |(|Real.cos (Real.pi * (θ₂ + (k : ℝ) + δ))| - |Real.cos (Real.pi * (θ₂ + (k : ℝ)))|)|
      ≤ |Real.cos (Real.pi * (θ₂ + (k : ℝ) + δ)) - Real.cos (Real.pi * (θ₂ + (k : ℝ)))| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ |Real.pi * (θ₂ + (k : ℝ) + δ) - Real.pi * (θ₂ + (k : ℝ))| := Real.abs_cos_sub_cos_le _ _
    _ = Real.pi * |δ| := by rw [show Real.pi * (θ₂ + (k : ℝ) + δ) - Real.pi * (θ₂ + (k : ℝ)) = Real.pi * δ by ring,
        abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ 4 * (|(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K) := by
        have hδ : |δ| ≤ |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by
          dsimp only [δ]
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r_y),
            abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ) * (3 ^ K : ℝ))]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have h2n1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ n)
          nlinarith [show (0 : ℝ) < (3 : ℝ) ^ K by positivity]
        calc Real.pi * |δ| ≤ 4 * |δ| := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) (abs_nonneg _)
          _ ≤ 4 * (|(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hδ (by norm_num)
    _ = 4 * |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by ring

private lemma abs_prod_sub_prod_le_sum_w275 {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have ha' : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hpa1 : |∏ i ∈ s, a i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => (ha' i hi).1)]
      simpa using prod_le_prod_real_w275 s a (fun _ => 1) (fun i hi => (ha' i hi).1) (fun i hi => (ha' i hi).2)
    have hbx1 : |b x| ≤ 1 := by
      have ⟨h1, h2⟩ := hb x (Finset.mem_insert_self x s); rw [abs_of_nonneg h1]; exact h2
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa1 (abs_nonneg _))
            (mul_le_mul hbx1 (ih ha' hb') (abs_nonneg _) (by norm_num))
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

private lemma EKL_swap_reciprocity_YE_bound_w275
    (E L B_end A₀ B_eff R_pow v u : ℕ) (ξ c_odd : ℤ)
    (hL : 100 ≤ L) (hB_half : 2 * B_end ≤ L) (hA0_ge5 : 5 ≤ A₀) (hBeff_lt : B_eff + 3 < B_end)
    (hAB : A₀ ≤ B_eff) (hscale_lo : 1 + v ≤ A₀ + 3 + R_pow) (hscale_hi : B_eff + 3 + R_pow - v ≤ E)
    (hKL : K_star L + u < L) (hu_small : 8 * (u + 1) ^ 2 ≤ L)
    (hcong : (2 : ZMod (3 ^ (K_star L + u))) ^ R_pow * (ξ : ZMod (3 ^ (K_star L + u))) =
      (c_odd : ZMod (3 ^ (K_star L + u))) * (2 : ZMod (3 ^ (K_star L + u))) ^ v) :
    let K := K_star L + u
    let z₀ : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
    ‖(1 / ((EKL_set L K).card : ℂ)) *
      ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
    800 * YE_polylog E B_end A₀ B_eff R_pow v u c_odd z₀ +
      3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
  intro K z₀
  obtain ⟨hth_lo, hth_hi, hp_lo, hp_hi, hq_lo, _, _, _⟩ := theta_p_q_brackets_w275
  have hth_pos : 0 < θ_c := by linarith
  have hBL_lt : B_end < L := by omega
  have hBL_le : B_end ≤ L := le_of_lt hBL_lt
  set d₀ : ℝ := (K : ℝ) * θ_c - (L : ℝ)
  set x₀ : ℝ := ((u : ℝ) + 1) * θ_c
  have hd0_lo : (u : ℝ) * θ_c < d₀ := by
    have hceil : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have hKst : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ hth_pos).mp hceil
    have hne := K_mul_theta_ne_L_w275 (K_star L) L (by omega)
    have hlt : (L : ℝ) < (K_star L : ℝ) * θ_c := lt_of_le_of_ne hKst hne.symm
    dsimp only [d₀, K]; push_cast; linarith
  have hd0_pos : 0 < d₀ := lt_of_le_of_lt (by positivity) hd0_lo
  have hd0_hi : d₀ < x₀ := by
    have hlt : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (K_star L : ℝ) * θ_c < (L : ℝ) + θ_c := by
      have := mul_lt_mul_of_pos_right hlt hth_pos
      rwa [add_mul, div_mul_cancel₀ _ hth_pos.ne', one_mul] at this
    dsimp only [d₀, x₀, K]; push_cast; linarith
  have hK_pos : 1 ≤ K := by
    have : 0 < (K : ℝ) * θ_c := by linarith [show (0 : ℝ) < (L : ℝ) by positivity]
    have hK0 : 0 < (K : ℝ) := pos_of_mul_pos_left this hth_pos.le
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hK0; linarith)
  have hEKL_prob_pos : 0 < EKL_prob L K := by
    have hlo := (Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_skip_free_cycle_lemma_EKL_lower
      L K (by omega) hKL hd0_pos).2
    exact lt_of_lt_of_le (by positivity) hlo
  set wK : ℝ := p_c ^ K * (1 - p_c) ^ (L - K)
  have hwK_pos : 0 < wK := by dsimp [wK]; exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  have hEKL_prob_eq : EKL_prob L K = ((EKL_set L K).card : ℝ) * wK := by
    unfold EKL_prob
    have hconst : ∀ Z ∈ EKL_set L K, bernWeight p_c Z = wK := fun Z hZ => by
      have hc := (Finset.mem_filter.mp hZ).2.1; unfold bernWeight; rw [hc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hrewrite_sum : (1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) =
      (1 / (EKL_prob L K : ℂ)) *
        ∑ b : Fin B_end → Bool,
          if countTrue b ≤ K ∧ prefSurv d₀ b then
            (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
              (bernWeight p_c suf : ℂ) *
                eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
          else 0 := by
    have hwK_ne : (wK : ℂ) ≠ 0 := by exact_mod_cast hwK_pos.ne'
    have hprob_eq_C : (EKL_prob L K : ℂ) = ((EKL_set L K).card : ℂ) * (wK : ℂ) := by exact_mod_cast hEKL_prob_eq
    rw [hprob_eq_C, show (1 : ℂ) / (((EKL_set L K).card : ℂ) * (wK : ℂ)) *
        (∑ b : Fin B_end → Bool, if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) =
      (1 / ((EKL_set L K).card : ℂ)) * ((1 / (wK : ℂ)) *
        ∑ b : Fin B_end → Bool, if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) by ring]
    congr 1
    rw [eq_comm, mul_comm, ← div_eq_mul_one_div, div_eq_iff hwK_ne, Finset.sum_mul]
    have hsum_eq : ∑ b : Fin B_end → Bool,
        (if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) =
        ∑ p : (Fin B_end → Bool) × (Fin (L - B_end) → Bool),
          if assembleZ_w275 L B_end hBL_le p.1 p.2 ∈ EKL_set L K then
            (bernWeight p_c (assembleZ_w275 L B_end hBL_le p.1 p.2) : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le p.1 p.2) : ℝ) / (3 ^ K : ℝ))
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
      · rw [ite_eq_left hb, Finset.mul_sum]
        have hfilt_suf : EKL_set (L - B_end) (K - countTrue b) =
            Finset.univ.filter (fun suf => suf ∈ EKL_set (L - B_end) (K - countTrue b)) := by ext s; simp
        rw [hfilt_suf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun suf _ => ?_
        have hmem_iff := mem_EKL_assembleZ_iff_w275 L B_end K hBL_lt hd0_pos b suf
        by_cases hsuf : suf ∈ EKL_set (L - B_end) (K - countTrue b)
        · have hmem : assembleZ_w275 L B_end hBL_le b suf ∈ EKL_set L K := hmem_iff.mpr ⟨hb.1, hb.2, hsuf⟩
          simp only [hsuf, hmem, ↓reduceIte]
          rw [bernWeight_assembleZ_w275 L B_end hBL_le b suf]; push_cast; ring
        · have hnot : assembleZ_w275 L B_end hBL_le b suf ∉ EKL_set L K := fun h => hsuf (hmem_iff.mp h).2.2
          simp only [hsuf, hnot, ↓reduceIte]
      · rw [ite_eq_right hb]; symm
        refine Finset.sum_eq_zero fun suf _ => ?_
        have hnot : assembleZ_w275 L B_end hBL_le b suf ∉ EKL_set L K := by
          rw [mem_EKL_assembleZ_iff_w275 L B_end K hBL_lt hd0_pos b suf]
          exact fun h => hb ⟨h.1, h.2.1⟩
        simp only [hnot, ↓reduceIte]
    rw [hsum_eq]
    let eAsm : ((Fin B_end → Bool) × (Fin (L - B_end) → Bool)) ≃ (Fin L → Bool) :=
      { toFun := fun p => assembleZ_w275 L B_end hBL_le p.1 p.2
        invFun := fun Z => (fun i => Z ⟨L - 1 - i.val, by omega⟩, fun j => Z ⟨j.val, by omega⟩)
        left_inv := fun ⟨b, suf⟩ => by
          ext i
          · dsimp only [assembleZ_w275]
            have hnlt : ¬ (L - 1 - i.val < L - B_end) := by omega
            simp only [hnlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          · dsimp only [assembleZ_w275]; simp [i.isLt]
        right_inv := fun Z => by
          ext i; dsimp only [assembleZ_w275]; split_ifs with hlt
          · rfl
          · congr 1; exact Fin.ext (by dsimp only; omega) }
    rw [Fintype.sum_equiv eAsm
      (fun p => if assembleZ_w275 L B_end hBL_le p.1 p.2 ∈ EKL_set L K then
        (bernWeight p_c (assembleZ_w275 L B_end hBL_le p.1 p.2) : ℂ) *
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le p.1 p.2) : ℝ) / (3 ^ K : ℝ)) else 0)
      (fun Z : Fin L → Bool =>
        if Z ∈ EKL_set L K then (bernWeight p_c Z : ℂ) * eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) else 0)
      (fun _ => rfl)]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun Z : Fin L → Bool => Z ∈ EKL_set L K) = EKL_set L K := by ext Z; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hc := (Finset.mem_filter.mp hZ).2.1
    have hbw : bernWeight p_c Z = wK := by unfold bernWeight; rw [hc]
    rw [hbw]; ring
  rw [hrewrite_sum]
  let S_act (b : Fin B_end → Bool) : Finset ℕ := (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y)
  have hSact_inv : ∀ (b : Fin B_end → Bool) (T : Finset ℕ), T ⊆ S_act b → S_act (flipOn_w275 b T) = S_act b := by
    intro b T hT; ext y; simp only [S_act, Finset.mem_filter, Finset.mem_Icc]
    refine and_congr_right fun _ => isActiveWin9_flipOn_iff_w275 b T
      (fun z hz => (Finset.mem_filter.mp (hT hz)).2) y
  let F_b (b : Fin B_end → Bool) : ℂ :=
    if countTrue b ≤ K ∧ prefSurv d₀ b then
      (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
        (bernWeight p_c suf : ℂ) *
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
    else 0
  have hdouble : ∑ b : Fin B_end → Bool, F_b b =
      ∑ b : Fin B_end → Bool, (1 / (2 ^ (S_act b).card : ℂ)) *
        ∑ T ∈ (S_act b).powerset, F_b (flipOn_w275 b T) := by
    calc ∑ b : Fin B_end → Bool, F_b b
        = ∑ b : Fin B_end → Bool, ∑ T ∈ (Finset.Icc A₀ B_eff).powerset,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc A₀ B_eff).powerset.filter (fun T => T ⊆ S_act b) = (S_act b).powerset := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨le_trans h (Finset.filter_subset _ _), h⟩⟩
          rw [hfilt, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero : (2 : ℂ) ^ (S_act b).card ≠ 0), one_mul]
      _ = ∑ T ∈ (Finset.Icc A₀ B_eff).powerset, ∑ b : Fin B_end → Bool,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b b else 0 := Finset.sum_comm
      _ = ∑ T ∈ (Finset.Icc A₀ B_eff).powerset, ∑ b : Fin B_end → Bool,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b (flipOn_w275 b T) else 0 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          let eFlip : (Fin B_end → Bool) ≃ (Fin B_end → Bool) :=
            { toFun := fun b => flipOn_w275 b T
              invFun := fun b => flipOn_w275 b T
              left_inv := fun b => flipOn_invol_w275 b T
              right_inv := fun b => flipOn_invol_w275 b T }
          refine Fintype.sum_equiv eFlip _ _ fun b => ?_
          dsimp only [eFlip, Equiv.coe_fn_mk]
          by_cases hT : T ⊆ S_act b
          · have hS := hSact_inv b T hT
            have hT' : T ⊆ S_act (flipOn_w275 b T) := hS.symm ▸ hT
            rw [ite_eq_left hT, ite_eq_left hT', hS, flipOn_invol_w275]
          · have hT' : ¬ (T ⊆ S_act (flipOn_w275 b T)) := fun h => by
              have hS := hSact_inv (flipOn_w275 b T) T h
              rw [flipOn_invol_w275] at hS; exact hT (hS ▸ h)
            rw [ite_eq_right hT, ite_eq_right hT']
      _ = ∑ b : Fin B_end → Bool, ∑ T ∈ (Finset.Icc A₀ B_eff).powerset,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b (flipOn_w275 b T) else 0 := Finset.sum_comm
      _ = ∑ b : Fin B_end → Bool, (1 / (2 ^ (S_act b).card : ℂ)) *
            ∑ T ∈ (S_act b).powerset, F_b (flipOn_w275 b T) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfilt : (Finset.Icc A₀ B_eff).powerset.filter (fun T => T ⊆ S_act b) = (S_act b).powerset := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨le_trans h (Finset.filter_subset _ _), h⟩⟩
          rw [hfilt]
  have horbit_bound : ∀ b : Fin B_end → Bool,
      ‖(1 / (2 ^ (S_act b).card : ℂ)) * ∑ T ∈ (S_act b).powerset, F_b (flipOn_w275 b T)‖ ≤
      if countTrue b ≤ K ∧ prefSurv d₀ b then
        bitProb b * EKL_prob (L - B_end) (K - countTrue b) *
          ∏ y ∈ S_act b,
            |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|
      else 0 := by
    intro b
    by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
    · rw [ite_eq_left hb]
      have hF_T : ∀ T ∈ (S_act b).powerset, F_b (flipOn_w275 b T) =
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ℝ) / (3 ^ K : ℝ)) := by
        intro T hT
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have ⟨hcnt, hprob, _, hsurv⟩ := flipOn_preserves_stats_w275 b T hTact
        dsimp only [F_b]; rw [hcnt, hprob, hsurv d₀ hd0_pos, ite_eq_left hb]
      rw [Finset.sum_congr rfl hF_T, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / _), mul_assoc]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bitProb_nonneg_w275 b), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (bitProb_nonneg_w275 b)
      rw [Finset.mul_sum]; refine le_trans (norm_sum_le _ _) ?_
      have hEKL_sum : EKL_prob (L - B_end) (K - countTrue b) *
            ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| =
          ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b), bernWeight p_c suf *
            ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| := by
        unfold EKL_prob; rw [Finset.sum_mul]
      rw [hEKL_sum]; refine Finset.sum_le_sum fun suf hsuf => ?_
      have hsuf_cnt : countTrue suf = K - countTrue b := (Finset.mem_filter.mp hsuf).2.1
      have hK_eq : K = countTrue suf + countTrue b := by have := hb.1; omega
      have hbw_nn : 0 ≤ bernWeight p_c suf := by
        unfold bernWeight; exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      let θ_of (y : ℕ) : ℝ :=
        ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
        ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ))
      have heT_T : ∀ T ∈ (S_act b).powerset,
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ℝ) / (3 ^ K : ℝ)) =
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ)) *
            ∏ y ∈ T, eTorus (θ_of y) := by
        intro T hT
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have hy0 := y0Terras_flipOn_w275 L B_end K hBL_le b suf T hTact hK_eq
        have hdiff_zmod : ((ξ : ZMod (3 ^ K)) * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ZMod (3 ^ K))) -
            ((ξ : ZMod (3 ^ K)) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ZMod (3 ^ K)) +
              ∑ y ∈ T, (ξ : ZMod (3 ^ K)) *
                ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ZMod (3 ^ K)) *
                (3 : ZMod (3 ^ K)) ^ (countLe b y) * (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹)) = 0 := by
          rw [hy0, mul_add, Finset.mul_sum]; simp_rw [← mul_assoc]; exact sub_self _
        have hdvd : ((3 ^ K : ℕ) : ℤ) ∣
            (ξ * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ℤ) -
              (ξ * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℤ) +
                ∑ y ∈ T, ξ * (if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1) *
                  (3 : ℤ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℤ))) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast; simp_rw [ZMod.natCast_zmod_val]
          convert hdiff_zmod using 2
          congr 1; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        obtain ⟨k_int, hk_int⟩ := hdvd
        have hangle : (ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ℝ) / (3 ^ K : ℝ) =
            (k_int : ℝ) + ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ) +
              ∑ y ∈ T, θ_of y) := by
          have hkR : (ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ℝ) =
              (3 ^ K : ℝ) * (k_int : ℝ) +
              ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) +
                ∑ y ∈ T, (ξ : ℝ) * ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
                  (3 : ℝ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ)) := by
            have h1 : (ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ℝ) -
                ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) +
                  ∑ y ∈ T, (ξ : ℝ) * ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
                    (3 : ℝ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ)) = (3 ^ K : ℝ) * (k_int : ℝ) := by
              exact_mod_cast hk_int
            linarith
          rw [hkR, add_div, mul_div_cancel_left₀ _ (by positivity), add_div, Finset.sum_div]
          congr 2; refine Finset.sum_congr rfl fun y _ => by dsimp only [θ_of]; ring
        have hprod_eT : ∀ S : Finset ℕ, eTorus (∑ y ∈ S, θ_of y) = ∏ y ∈ S, eTorus (θ_of y) := fun S => by
          induction S using Finset.induction_on with
          | empty => simp [eTorus_zero_w275]
          | @insert y s hys ihs => rw [Finset.sum_insert hys, Finset.prod_insert hys, eTorus_add_w275, ihs]
        rw [hangle, eTorus_add_w275, eTorus_int_w275, one_mul, eTorus_add_w275, hprod_eT T]
      have hfac_suf : (1 / (2 ^ (S_act b).card : ℂ)) *
            ∑ T ∈ (S_act b).powerset, (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le (flipOn_w275 b T) suf) : ℝ) / (3 ^ K : ℝ)) =
          (bernWeight p_c suf : ℂ) *
            eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w275 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ)) *
            ∏ y ∈ S_act b, ((1 + eTorus (θ_of y)) / 2) := by
        rw [Finset.sum_congr rfl fun T hT => by rw [heT_T T hT]]
        simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.prod_one_add]
        rw [Finset.prod_div_distrib, Finset.prod_const]; ring
      rw [hfac_suf, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbw_nn,
        eTorus_norm_w275, mul_one, norm_prod]
      refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun y _ => ?_)) hbw_nn
      rw [norm_one_add_eTorus_div_two_w275]; dsimp only [θ_of]
      by_cases hsign : ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false
      · simp [hsign]
      · simp [hsign, Real.cos_neg]
    · rw [ite_eq_right hb]
      have hzero : ∑ T ∈ (S_act b).powerset, F_b (flipOn_w275 b T) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have ⟨hcnt, _, _, hsurv⟩ := flipOn_preserves_stats_w275 b T hTact
        dsimp only [F_b]; rw [hcnt, hsurv d₀ hd0_pos, ite_eq_right hb]
      rw [hzero, mul_zero, norm_zero]
  have hRN_const : ∀ b : Fin B_end → Bool, countTrue b ≤ K → prefSurv d₀ b →
      EKL_prob (L - B_end) (K - countTrue b) / EKL_prob L K ≤
      800 * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) := by
    intro b hbK hsurv
    have hm_pos : 0 < ((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ) := by
      have hB := hsurv B_end le_rfl; unfold prefHeight at hB
      have hcnt_eq : (Finset.univ.filter (fun i : Fin B_end => i.val < B_end ∧ b i = true)).card = countTrue b := by
        unfold countTrue; congr 1; ext i; simp
      rw [hcnt_eq] at hB; rw [Nat.cast_sub hbK, Nat.cast_sub hBL_le]; dsimp only [d₀] at hB; linarith
    by_cases hm_le : K - countTrue b ≤ L - B_end
    · have hm1 : 1 ≤ K - countTrue b := by
        by_contra h0; have hm0 : K - countTrue b = 0 := by omega
        rw [hm0, Nat.cast_zero, zero_mul] at hm_pos
        have : (0 : ℝ) < ((L - B_end : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - B_end)
        linarith
      have hRN := Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_explicit_ballot_RN_and_geom_K_tail.1
        L K (L - B_end) (K - countTrue b) (by omega) hKL hd0_pos (by omega) hm1 hm_le hm_pos
      have hL_ratio : ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ 3 := by
        have hle2 : (L : ℝ) / ((L - B_end : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L - B_end))]
          have : L ≤ 2 * (L - B_end) := by omega
          exact_mod_cast this
        calc ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)
            ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hle2 (by norm_num)
          _ ≤ 3 := by
              rw [show (3 : ℝ) / 2 = (3 : ℝ) * (1 / 2) by norm_num, Real.rpow_mul (by norm_num)]
              have h8 : (2 : ℝ) ^ (3 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) := by norm_num
              calc ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow (by positivity) h8 (by norm_num)
                _ = 3 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hexp_le : Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 3 := by
        have harg : p_c * d₀ ^ 2 / (q_c * (L : ℝ)) ≤ 1 := by
          rw [div_le_one (by exact mul_pos (by linarith) (by positivity))]
          have hd0_sq : d₀ ^ 2 ≤ 4 * ((u : ℝ) + 1) ^ 2 := by
            have h1 : d₀ ≤ 2 * ((u : ℝ) + 1) := by dsimp only [x₀] at hd0_hi; nlinarith
            nlinarith
          have huL : 8 * ((u : ℝ) + 1) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hu_small
          nlinarith
        exact le_trans (Real.exp_le_exp.mpr harg) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hfrac_le : ((((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ)) + 1) / (d₀ + 1) ≤
          (prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1) := by
        have hnum_le : (((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ)) + 1 ≤
            prefHeight x₀ b B_end + 1 := by
          unfold prefHeight
          have hcnt_eq : (Finset.univ.filter (fun i : Fin B_end => i.val < B_end ∧ b i = true)).card = countTrue b := by
            unfold countTrue; congr 1; ext i; simp
          rw [hcnt_eq, Nat.cast_sub hbK, Nat.cast_sub hBL_le]; dsimp only [d₀] at hd0_hi; linarith
        exact div_le_div₀ (by linarith) hnum_le (by positivity) (by linarith)
      have hconst : (41 / (47 / 100 : ℝ)) * ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) *
          Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 800 := by
        have h1 : (41 / (47 / 100 : ℝ)) * 3 * 3 ≤ 800 := by norm_num
        have h2 := mul_le_mul hL_ratio hexp_le (Real.exp_pos _).le (by norm_num)
        nlinarith
      exact le_trans hRN (mul_le_mul hconst hfrac_le (div_nonneg (by linarith) (by linarith)) (by norm_num))
    · have hem : EKL_set (L - B_end) (K - countTrue b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro suf hsuf
        have hc := (Finset.mem_filter.mp hsuf).2.1
        have hle : countTrue suf ≤ L - B_end := by unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
        omega
      have hp0 : EKL_prob (L - B_end) (K - countTrue b) = 0 := by unfold EKL_prob; rw [hem, Finset.sum_empty]
      rw [hp0, zero_div]
      have hB := hsurv B_end le_rfl
      have hBx : 0 < prefHeight x₀ b B_end := by unfold prefHeight at hB ⊢; linarith
      exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
  rw [hdouble, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEKL_prob_pos, ← one_div]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => horbit_bound b))
    (by positivity)) ?_
  rw [Finset.mul_sum]
  have hterm_b : ∀ b : Fin B_end → Bool,
      (1 / EKL_prob L K) * (if countTrue b ≤ K ∧ prefSurv d₀ b then
        bitProb b * EKL_prob (L - B_end) (K - countTrue b) *
          ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
            ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|
      else 0) ≤
      800 * (if prefSurv x₀ b then
        bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) *
          win9CosProd E B_end A₀ B_eff R_pow v c_odd b z₀
      else 0) +
      (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) *
        (doobW x₀ b / ((u : ℝ) * θ_c + 1)) := by
    intro b
    by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
    · have hsurv_x0 : prefSurv x₀ b := fun t ht => by
        have h1 := hb.2 t ht; unfold prefHeight at h1 ⊢; linarith
      rw [ite_eq_left hb, ite_eq_left hsurv_x0]
      have hprod_diff :
          ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
            ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| ≤
          win9CosProd E B_end A₀ B_eff R_pow v c_odd b z₀ +
          4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
        unfold win9CosProd
        have hlip := abs_prod_sub_prod_le_sum_w275 (S_act b)
          (fun y => |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
            ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|)
          (fun y => |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ (countLe b y) : ℤ) : ℝ) *
            (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|)
          (fun _ _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩)
          (fun _ _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩)
        have hsum_le : ∑ y ∈ S_act b,
            |(|Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| -
              |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ (countLe b y) : ℤ) : ℝ) *
              (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|)| ≤
            4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
          have hcard_S : (S_act b).card ≤ E := by
            have h1 : (S_act b).card ≤ (Finset.Icc A₀ B_eff).card := Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc] at h1; omega
          calc ∑ y ∈ S_act b, _
              ≤ ∑ _y ∈ S_act b, (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have ⟨hI1, hI2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
                have hrec := reciprocity_cos_diff_w275 E K R_pow v y (countLe b y)
                  ξ c_odd hK_pos (by omega) (by omega) (by omega) hcong
                refine le_trans hrec (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
                    (le_trans (Finset.card_le_univ _) (by simp))) (by positivity)) (by positivity))
            _ = ((S_act b).card : ℝ) * (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (E : ℝ) * (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S) (by positivity)
            _ = 4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by ring
        linarith [(abs_le.mp hlip).2]
      have hRN := hRN_const b hb.1 hb.2
      have hdw : doobW x₀ b / ((u : ℝ) * θ_c + 1) =
          bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) := by
        unfold doobW; rw [ite_eq_left hsurv_x0]; ring
      rw [hdw]
      have hfactor_nn : 0 ≤ bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) :=
        mul_nonneg (bitProb_nonneg_w275 b) (div_nonneg (by linarith [hsurv_x0 B_end le_rfl]) (by positivity))
      calc (1 / EKL_prob L K) * (bitProb b * EKL_prob (L - B_end) (K - countTrue b) * _)
          = bitProb b * (EKL_prob (L - B_end) (K - countTrue b) / EKL_prob L K) * _ := by ring
        _ ≤ bitProb b * (800 * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRN (bitProb_nonneg_w275 b))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        _ = 800 * (bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) * _ := by ring
        _ ≤ 800 * (bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) *
            (win9CosProd E B_end A₀ B_eff R_pow v c_odd b z₀ +
              4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left hprod_diff (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hb, mul_zero]
      refine add_nonneg (mul_nonneg (by norm_num) ?_)
        (mul_nonneg (by positivity) (div_nonneg (doobW_nonneg_w275 x₀ b) (by positivity)))
      split_ifs with hs
      · exact mul_nonneg (mul_nonneg (bitProb_nonneg_w275 b)
          (div_nonneg (by linarith [hs B_end le_rfl]) (by positivity)))
          (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun b _ => hterm_b b) ?_
  have hsum_doob : ∑ b : Fin B_end → Bool, doobW x₀ b = doobH B_end x₀ := (doobH_eq_sum_w275 B_end x₀).symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hsum_doob]
  have hdoob_le : doobH B_end x₀ / ((u : ℝ) * θ_c + 1) ≤ θ_c + 1 := by
    have ⟨_, hhi⟩ := theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ (by positivity)
    change doobH B_end x₀ ≤ x₀ + 1 at hhi
    rw [div_le_iff₀ (by positivity)]; dsimp only [x₀]; nlinarith
  refine add_le_add (le_of_eq rfl) ?_
  calc (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) * (doobH B_end x₀ / ((u : ℝ) * θ_c + 1))
      ≤ (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) * (θ_c + 1) :=
        mul_le_mul_of_nonneg_left hdoob_le (by positivity)
    _ = 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by ring

private lemma single_horizon_SaK_ub_w275
    (R L u U A₀_max a : ℕ) (ε₀ η ε₁ : ℝ)
    (hR : 1 ≤ R) (hε₀_pos : 0 < ε₀) (hη_pos : 0 < η) (hη_le4 : η ≤ 1 / 4)
    (h10η : 10 * η ≤ ε₀ / (4 * (2 ^ R : ℝ))) (hε₁_pos : 0 < ε₁)
    (hA0_geR : R + 5 ≤ A₀_max) (hA0_geT : Nat.ceil (η⁻¹ ^ 2) + 6 ≤ A₀_max)
    (hE_ge : A₀_max + 3 + R + 20 ≤ L / 4) (hL100 : 100 ≤ L)
    (h8U2 : 8 * (U + 1) ^ 2 ≤ L)
    (h2B : 2 * (L / 4 + Nat.ceil (η⁻¹ ^ 2) + 5) ≤ L)
    (hKB_gap : L / 4 + (L / 4 + Nat.ceil (η⁻¹ ^ 2) + 5) ≤ K_star L + u)
    (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R) (hu : u ≤ U) (hK_lt : K_star L + u < L)
    (hEKL_ne : (EKL_set L (K_star L + u)).Nonempty)
    (h800_ε1 : 800 * ε₁ ≤ (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2)
    (herr_small : (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((Nat.ceil (η⁻¹ ^ 2) : ℝ) + 1))) *
        (L : ℝ) / (3 : ℝ) ^ (L / 4) ≤
      (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2)
    (hmain_ok : ∀ t ∈ Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ),
      let E := L / 4
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let s : ℕ := zL.val % 2 ^ R
      let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
      let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
      let v : ℕ := c_m.natAbs.factorization 2
      let c_odd : ℤ := c_m / (2 : ℤ) ^ v
      let B_eff := E + v - 3 - R
      YE_polylog E (B_eff + 4) A₀_max B_eff R v u c_odd zL ≤ ε₁)
    (hedge_ok : ∀ t ∈ (Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ)).erase 0,
      let E := L / 4
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let v : ℕ := t.natAbs.factorization 2
      let c_odd : ℤ := t / (2 : ℤ) ^ v
      let B_eff := E + v - 3
      YE_polylog E (B_eff + 4) A₀_max B_eff 0 v u c_odd zL ≤ ε₁) :
    ‖(1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
      ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
    (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
  obtain ⟨hth_lo, _, _, _, _, _, _, _⟩ := theta_p_q_brackets_w275
  have hth_pos : 0 < θ_c + 1 := by linarith
  set E := L / 4
  set T_sm : ℕ := Nat.ceil (η⁻¹ ^ 2)
  set log_fac : ℝ := 3 * Real.log (1 / η) + 5
  have hlog_fac_ge5 : 5 ≤ log_fac := by
    have h1 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
    dsimp [log_fac]; linarith
  set ε_thr : ℝ := ε₀ / (16 * (2 ^ R : ℝ) * log_fac)
  have hε_thr_pos : 0 < ε_thr := by dsimp [ε_thr]; positivity
  set K := K_star L + u
  have hy0_lt : ∀ Z ∈ EKL_set L K, y0Terras Z < 3 ^ K := fun Z hZ => by
    have hc := (Finset.mem_filter.mp hZ).2.1
    rw [← hc]; unfold y0Terras; have : NeZero (3 ^ countTrue Z) := ⟨by positivity⟩; exact ZMod.val_lt _
  have hbez := theorem_bezout_smoothing_explicit_l1
    (EKL_set L K) hEKL_ne y0Terras K R a hR ha1 ha2 hy0_lt η hη_pos hη_le4
  obtain ⟨hdiv_prop, hramp_sum, hchi_sum, hS_le⟩ := hbez
  set a' := bezoutAPrime K R a
  set ξ_R := bezoutXi K R
  set zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
  have hzL_mod : zL.val % 2 ^ R = bezoutS K R := by
    have hdvd : 2 ^ R ∣ 2 ^ E := pow_dvd_pow 2 (by omega)
    have hu3R : IsUnit (3 : ZMod (2 ^ R)) :=
      (ZMod.isUnit_iff_coprime 3 (2 ^ R)).mpr ((by decide : Nat.Coprime 3 2).pow_right R)
    have hu3E : IsUnit (3 : ZMod (2 ^ E)) :=
      (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
    have h1 : (zL.val : ZMod (2 ^ R)) = -(((3 : ZMod (2 ^ R)) ^ K)⁻¹) := by
      have hc := map_natCast (ZMod.castHom hdvd (ZMod (2 ^ R))) zL.val
      rw [ZMod.natCast_zmod_val] at hc; rw [← hc]; dsimp only [zL]; rw [map_neg, map_pow]
      have hinv : ZMod.castHom hdvd (ZMod (2 ^ R)) ((3 : ZMod (2 ^ E))⁻¹) = (3 : ZMod (2 ^ R))⁻¹ := by
        apply hu3R.mul_left_cancel
        have h3 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ R))) (ZMod.mul_inv_of_unit (3 : ZMod (2 ^ E)) hu3E)
        rw [map_mul, map_one, map_ofNat] at h3; rw [h3, ZMod.mul_inv_of_unit _ hu3R]
      rw [hinv]; congr 1
      apply (hu3R.pow K).mul_left_cancel
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hu3R, one_pow, ZMod.mul_inv_of_unit _ (hu3R.pow K)]
    have hv := congrArg ZMod.val h1
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    rw [ZMod.val_natCast] at hv; exact hv
  have hbez_id : 2 ^ R * ξ_R = 1 + bezoutS K R * 3 ^ K := by
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    have hu3K : IsUnit ((3 : ZMod (2 ^ R)) ^ K) :=
      ((ZMod.isUnit_iff_coprime 3 (2 ^ R)).mpr ((by decide : Nat.Coprime 3 2).pow_right R)).pow K
    have h0 : ((1 + bezoutS K R * 3 ^ K : ℕ) : ZMod (2 ^ R)) = 0 := by
      push_cast; unfold bezoutS; rw [ZMod.natCast_zmod_val, neg_mul, ZMod.inv_mul_of_unit _ hu3K, add_neg_cancel]
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    unfold ξ_R bezoutXi; exact Nat.mul_div_cancel' hdvd
  have h8uL : 8 * (u + 1) ^ 2 ≤ L :=
    le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)) h8U2
  have hE_le_L : (E : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : E ≤ L)
  have hmain_ub : ∀ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ),
      ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((((a' * ξ_R : ℕ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    intro t ht
    set c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
    set v : ℕ := c_m.natAbs.factorization 2
    set c_odd : ℤ := c_m / (2 : ℤ) ^ v
    have hv_lt_R : v < R := by
      by_contra hge; push Not at hge
      have h2v : 2 ^ v ∣ c_m.natAbs := Nat.ordProj_dvd c_m.natAbs 2
      have h2R : 2 ^ R ∣ c_m.natAbs := dvd_trans (pow_dvd_pow 2 hge) h2v
      exact (hdiv_prop t).1 (Int.natCast_dvd.mpr h2R)
    have hcm_eq : c_m = c_odd * (2 : ℤ) ^ v := by
      have h2vz : (2 : ℤ) ^ v ∣ c_m := Int.natCast_dvd.mpr (Nat.ordProj_dvd c_m.natAbs 2)
      exact (Int.ediv_mul_cancel h2vz).symm
    have hcong : (2 : ZMod (3 ^ K)) ^ R * ((((a' * ξ_R : ℕ) + t : ℤ)) : ZMod (3 ^ K)) =
        (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
      have h1 : (2 : ZMod (3 ^ K)) ^ R * ((((a' * ξ_R : ℕ) + t : ℤ)) : ZMod (3 ^ K)) = (c_m : ZMod (3 ^ K)) := by
        push_cast
        have h2xi : (2 : ZMod (3 ^ K)) ^ R * (ξ_R : ZMod (3 ^ K)) = 1 := by
          have h := congrArg (fun m : ℕ => (m : ZMod (3 ^ K))) hbez_id
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
            ZMod.natCast_self, mul_zero, add_zero] at h; exact h
        calc (2 : ZMod (3 ^ K)) ^ R * ((a' : ZMod (3 ^ K)) * (ξ_R : ZMod (3 ^ K)) + (t : ZMod (3 ^ K)))
            = (a' : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ R * (ξ_R : ZMod (3 ^ K))) +
              (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by ring
          _ = (a' : ZMod (3 ^ K)) + (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by rw [h2xi, mul_one]
          _ = (c_m : ZMod (3 ^ K)) := by dsimp only [c_m]; push_cast; rfl
      rw [h1, hcm_eq]; push_cast; rfl
    set B_eff := E + v - 3 - R
    set B_end := B_eff + 4
    have hYE_ub := EKL_swap_reciprocity_YE_bound_w275 E L B_end A₀_max B_eff R v u
      ((a' * ξ_R : ℕ) + t) c_odd hL100 (by dsimp [B_end, B_eff, E]; omega) (by omega) (by dsimp [B_end]; omega)
      (by dsimp [B_eff]; omega) (by omega) (by dsimp [B_eff]; omega) hK_lt h8uL hcong
    have hYE_le_ε1 : YE_polylog E B_end A₀_max B_eff R v u c_odd zL ≤ ε₁ := by
      have hm := hmain_ok t ht
      dsimp only [B_end, B_eff, c_odd, v, c_m, a', bezoutAPrime, zL, K, E] at hm ⊢
      rwa [hzL_mod] at hm
    have herr_le : 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ ε_thr / 2 := by
      have hc_le : |(c_odd : ℝ)| ≤ (2 ^ R : ℝ) * ((T_sm : ℝ) + 1) := by
        have h1 : |(c_odd : ℝ)| ≤ |(c_m : ℝ)| := by
          rw [hcm_eq]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)]
          exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ v))
        have ha'_lt : (a' : ℝ) ≤ (2 ^ R : ℝ) := by
          have : NeZero (2 ^ R) := ⟨by positivity⟩; exact_mod_cast le_of_lt (ZMod.val_lt _)
        have ht_abs : |(t : ℝ)| ≤ (T_sm : ℝ) := by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht; rw [abs_le]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        have htri : |(c_m : ℝ)| ≤ (a' : ℝ) + (2 ^ R : ℝ) * |(t : ℝ)| := by
          dsimp only [c_m]; push_cast
          calc |(a' : ℝ) + (2 ^ R : ℝ) * (t : ℝ)| ≤ |(a' : ℝ)| + |(2 ^ R : ℝ) * (t : ℝ)| := abs_add_le _ _
            _ = (a' : ℝ) + (2 ^ R : ℝ) * |(t : ℝ)| := by
                rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos (by positivity)]
        nlinarith
      have h3_ratio : (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ 1 / (3 : ℝ) ^ (L / 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by dsimp [B_end, B_eff, K, E]; omega)
      calc 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K
          = (3200 * (θ_c + 1) * |(c_odd : ℝ)| * (E : ℝ)) * ((3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by ring
        _ ≤ (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) * (L : ℝ)) * (1 / (3 : ℝ) ^ (L / 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) hE_le_L (by positivity) (by positivity))
              h3_ratio (by positivity) (by positivity)
        _ = (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1))) * (L : ℝ) / (3 : ℝ) ^ (L / 4) := by ring
        _ ≤ ε_thr / 2 := herr_small
    calc _ ≤ 800 * YE_polylog E B_end A₀_max B_eff R v u c_odd zL +
            3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := hYE_ub
      _ ≤ 800 * ε₁ + ε_thr / 2 := add_le_add (mul_le_mul_of_nonneg_left hYE_le_ε1 (by norm_num)) herr_le
      _ ≤ ε_thr := by linarith
  have hedge_ub : ∀ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
      ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have htI := (Finset.mem_erase.mp ht).2
    set v : ℕ := t.natAbs.factorization 2
    set c_odd : ℤ := t / (2 : ℤ) ^ v
    have hv_le : v ≤ T_sm := by
      have h2v : 2 ^ v ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) (Nat.ordProj_dvd t.natAbs 2)
      have ht_le : t.natAbs ≤ T_sm := by have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; omega
      have hv_lt : v < 2 ^ v := Nat.lt_two_pow_self
      omega
    have ht_eq : t = c_odd * (2 : ℤ) ^ v := by
      have h2vz : (2 : ℤ) ^ v ∣ t := Int.natCast_dvd.mpr (Nat.ordProj_dvd t.natAbs 2)
      exact (Int.ediv_mul_cancel h2vz).symm
    have hcong : (2 : ZMod (3 ^ K)) ^ 0 * (t : ZMod (3 ^ K)) =
        (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
      rw [pow_zero, one_mul, ht_eq]; push_cast; rfl
    set B_eff := E + v - 3
    set B_end := B_eff + 4
    have hYE_ub := EKL_swap_reciprocity_YE_bound_w275 E L B_end A₀_max B_eff 0 v u t c_odd
      hL100 (by dsimp [B_end, B_eff, E]; omega) (by omega) (by dsimp [B_end]; omega)
      (by dsimp [B_eff]; omega) (by omega) (by dsimp [B_eff]; omega) hK_lt h8uL hcong
    have hYE_le_ε1 : YE_polylog E B_end A₀_max B_eff 0 v u c_odd zL ≤ ε₁ := hedge_ok t ht
    have herr_le : 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ ε_thr / 2 := by
      have hc_le : |(c_odd : ℝ)| ≤ (2 ^ R : ℝ) * ((T_sm : ℝ) + 1) := by
        have h1 : |(c_odd : ℝ)| ≤ |(t : ℝ)| := by
          rw [ht_eq]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)]
          exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ v))
        have ht_abs : |(t : ℝ)| ≤ (T_sm : ℝ) := by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; rw [abs_le]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        have h2R1 : (1 : ℝ) ≤ (2 ^ R : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ R)
        nlinarith
      have h3_ratio : (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ 1 / (3 : ℝ) ^ (L / 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by dsimp [B_end, B_eff, K, E]; omega)
      calc 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K
          = (3200 * (θ_c + 1) * |(c_odd : ℝ)| * (E : ℝ)) * ((3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by ring
        _ ≤ (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) * (L : ℝ)) * (1 / (3 : ℝ) ^ (L / 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) hE_le_L (by positivity) (by positivity))
              h3_ratio (by positivity) (by positivity)
        _ = (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1))) * (L : ℝ) / (3 : ℝ) ^ (L / 4) := by ring
        _ ≤ ε_thr / 2 := herr_small
    calc _ ≤ 800 * YE_polylog E B_end A₀_max B_eff 0 v u c_odd zL +
            3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := hYE_ub
      _ ≤ 800 * ε₁ + ε_thr / 2 := add_le_add (mul_le_mul_of_nonneg_left hYE_le_ε1 (by norm_num)) herr_le
      _ ≤ ε_thr := by linarith
  have hramp_nn : ∀ t : ℤ, 0 ≤ rampMaj η t := fun t => by
    unfold rampMaj; split_ifs
    · norm_num
    · exact le_min (div_nonneg (by positivity) (abs_nonneg _)) (div_nonneg (by norm_num) (by positivity))
  have hchi_nn : ∀ t : ℤ, 0 ≤ (Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η) :=
    fun t => div_nonneg (sq_nonneg _) (by positivity)
  have hsum1 : ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ),
      rampMaj η t * ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((((a' * ξ_R : ℕ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      log_fac * ε_thr := by
    calc _ ≤ ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t * ε_thr :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmain_ub t ht) (hramp_nn t)
      _ = (∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t) * ε_thr := (Finset.sum_mul ..).symm
      _ ≤ log_fac * ε_thr := mul_le_mul_of_nonneg_right hramp_sum hε_thr_pos.le
  have hsum2 : ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
      ((Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)) *
        ‖(1 / ((EKL_set L K).card : ℂ)) *
          ∑ Z ∈ EKL_set L K, eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    calc _ ≤ ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
            ((Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)) * ε_thr :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hedge_ub t ht) (hchi_nn t)
      _ = (∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, _) * ε_thr := (Finset.sum_mul ..).symm
      _ ≤ 1 * ε_thr := mul_le_mul_of_nonneg_right hchi_sum hε_thr_pos.le
      _ = ε_thr := one_mul _
  have hlog_thr : log_fac * ε_thr = ε₀ / (16 * (2 ^ R : ℝ)) := by
    dsimp only [ε_thr]; field_simp [(by linarith : log_fac ≠ 0), (by positivity : (2 ^ R : ℝ) ≠ 0)]
  have h4thr_le : 4 * ε_thr ≤ ε₀ / (16 * (2 ^ R : ℝ)) := by
    rw [← hlog_thr]; nlinarith [hlog_fac_ge5, hε_thr_pos]
  have hS_step : ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      10 * η + log_fac * ε_thr + 4 * ε_thr :=
    le_trans hS_le (add_le_add (add_le_add le_rfl hsum1) (mul_le_mul_of_nonneg_left hsum2 (by norm_num)))
  calc _ ≤ 10 * η + log_fac * ε_thr + 4 * ε_thr := hS_step
    _ ≤ ε₀ / (4 * (2 ^ R : ℝ)) + ε₀ / (16 * (2 ^ R : ℝ)) + ε₀ / (16 * (2 ^ R : ℝ)) :=
        add_le_add (add_le_add h10η (le_of_eq hlog_thr)) h4thr_le
    _ = (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by ring

/-- Helper: given `(2 : ℤ) ^ (E - L_max) ∣ 3^k₀ * c_odd * zL.val - r₀` where
`zL = -(3⁻¹)^(K_star L + u) mod 2^E` and `Odd c_odd`, derives
`(2 : ℤ) ^ (E - L_max) ∣ r₀ * 3^(K_star L + u - k₀) + c_odd` and `Odd r₀` (when `L_max < E`). -/
private lemma congruence_to_v2_spike_w275
    (E L_max K k₀ : ℕ) (c_odd r₀ : ℤ)
    (hc_odd : Odd c_odd) (hE_gt : L_max < E) (hk0_le : k₀ ≤ K)
    (hdvd : (2 : ℤ) ^ (E - L_max) ∣
      ((3 : ℤ) ^ k₀ * c_odd * (((-((3 : ZMod (2 ^ E))⁻¹) ^ K : ZMod (2 ^ E)).val : ℤ)) - r₀)) :
    Odd r₀ ∧ (2 : ℤ) ^ (E - L_max) ∣ (r₀ * (3 : ℤ) ^ (K - k₀) + c_odd) := by
  set zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
  have h2E_pos : 0 < 2 ^ E := by positivity
  have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
  have hu3E : IsUnit (3 : ZMod (2 ^ E)) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
  have hz_id : (3 : ZMod (2 ^ E)) ^ K * (zL.val : ZMod (2 ^ E)) + 1 = 0 := by
    rw [ZMod.natCast_zmod_val]; dsimp only [zL]
    rw [mul_neg, ← mul_pow, ZMod.mul_inv_of_unit _ hu3E, one_pow, neg_add_cancel]
  have hdvd_z : (2 : ℤ) ^ E ∣ ((3 : ℤ) ^ K * (zL.val : ℤ) + 1) := by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 : ℤ) ^ K * (zL.val : ℤ) + 1) (2 ^ E)).mp (by push_cast; exact hz_id)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
  have h1 : (2 : ℤ) ^ (E - L_max) ∣ (c_odd * ((3 : ℤ) ^ K * (zL.val : ℤ) + 1)) :=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.sub_le E L_max)) hdvd_z) c_odd
  have h2 : (2 : ℤ) ^ (E - L_max) ∣
      ((3 : ℤ) ^ (K - k₀) * ((3 : ℤ) ^ k₀ * c_odd * (zL.val : ℤ) - r₀)) :=
    dvd_mul_of_dvd_right hdvd _
  have hsub := dvd_sub h1 h2
  have hrew : c_odd * ((3 : ℤ) ^ K * (zL.val : ℤ) + 1) -
      (3 : ℤ) ^ (K - k₀) * ((3 : ℤ) ^ k₀ * c_odd * (zL.val : ℤ) - r₀) =
      r₀ * (3 : ℤ) ^ (K - k₀) + c_odd := by
    have hpow : (3 : ℤ) ^ (K - k₀) * (3 : ℤ) ^ k₀ = (3 : ℤ) ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hk0_le]
    linear_combination -(c_odd * (zL.val : ℤ)) * hpow
  rw [hrew] at hsub
  have hodd_r0 : Odd r₀ := by
    have h2dvd : (2 : ℤ) ∣ (r₀ * (3 : ℤ) ^ (K - k₀) + c_odd) :=
      dvd_trans (dvd_pow_self (2 : ℤ) (by omega : E - L_max ≠ 0)) hsub
    have hodd3 : Odd ((3 : ℤ) ^ (K - k₀)) := Odd.pow ⟨1, by norm_num⟩
    rcases hc_odd with ⟨a, ha⟩
    rcases hodd3 with ⟨b, hb⟩
    rcases h2dvd with ⟨q, hq⟩
    rw [ha, hb] at hq
    have h2eq : 2 * (q - a - r₀ * b) = r₀ + 1 := by linarith
    exact ⟨q - a - r₀ * b - 1, by linarith⟩
  exact ⟨hodd_r0, hsub⟩

/-- **Pillar 2, Theorem 4 (`theorem_single_horizon_tv_forces_fixed_v2_spike`).**
Single-horizon `E(L) = L / 4` reduction (Wave 274B Axis 1):
For EVERY `R ≥ 1` and `ε₀ > 0`, there exist `L₀ L_max : ℕ` and a FIXED finite set
`F : Finset (ℤ × ℤ × ℕ × ℕ)` (100% independent of `L`) of tuples `(r₀, c_odd, u, k₀)` with
`Odd r₀` and `Odd c_odd` such that for EVERY `L ≥ L₀`:
if `ε₀ < Collatz.Wave269.TV_R_E1L R L`, then some `(r₀, c_odd, u, k₀) ∈ F` has
`k₀ ≤ K_star L + u`, `r₀ * 3^(K_star L + u - k₀) + c_odd ≠ 0`, and
`L / 4 - L_max ≤ (r₀ * (3 : ℤ) ^ (K_star L + u - k₀) + c_odd).natAbs.factorization 2`! -/
theorem theorem_single_horizon_tv_forces_fixed_v2_spike
    (R : ℕ) (ε₀ : ℝ) (hR : 1 ≤ R) (hε₀_pos : 0 < ε₀) :
    ∃ (L₀ L_max : ℕ) (F : Finset (ℤ × ℤ × ℕ × ℕ)),
      (∀ p ∈ F, Odd p.1 ∧ Odd p.2.1) ∧
      ∀ L ≥ L₀, ε₀ < Collatz.Wave269.TV_R_E1L R L →
        ∃ p ∈ F, p.2.2.2 ≤ K_star L + p.2.2.1 ∧
          let m := K_star L + p.2.2.1 - p.2.2.2
          p.1 * (3 : ℤ) ^ m + p.2.1 ≠ 0 ∧
          L / 4 - L_max ≤ (p.1 * (3 : ℤ) ^ m + p.2.1).natAbs.factorization 2 := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w275
  set η : ℝ := min (1 / 4 : ℝ) (ε₀ / (40 * (2 ^ R : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le4 : η ≤ 1 / 4 := min_le_left _ _
  have h10η : 10 * η ≤ ε₀ / (4 * (2 ^ R : ℝ)) := by
    have h1 : η ≤ ε₀ / (40 * (2 ^ R : ℝ)) := min_le_right _ _
    have h2 : 10 * (ε₀ / (40 * (2 ^ R : ℝ))) = ε₀ / (4 * (2 ^ R : ℝ)) := by ring
    linarith
  set T_sm : ℕ := Nat.ceil (η⁻¹ ^ 2)
  set log_fac : ℝ := 3 * Real.log (1 / η) + 5
  have hlog_fac_ge5 : 5 ≤ log_fac := by
    have h1 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
    dsimp [log_fac]; linarith
  have hex_U : ∃ U : ℕ, 240 * (4 / 5 : ℝ) ^ (U + 1) ≤ ε₀ / (4 * (2 ^ R : ℝ)) := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp hlim) (ε₀ / (960 * (2 ^ R : ℝ))) (by positivity)
    refine ⟨U, ?_⟩
    have h1 := hU (U + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : 240 * (ε₀ / (960 * (2 ^ R : ℝ))) = ε₀ / (4 * (2 ^ R : ℝ)) := by ring
    nlinarith
  obtain ⟨U, hU_tail⟩ := hex_U
  set ε_thr : ℝ := ε₀ / (16 * (2 ^ R : ℝ) * log_fac)
  have hε_thr_pos : 0 < ε_thr := by dsimp [ε_thr]; positivity
  set ε₁ : ℝ := min 1 (ε_thr / 1600)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have h800_ε1 : 800 * ε₁ ≤ ε_thr / 2 := by have : ε₁ ≤ ε_thr / 1600 := min_le_right _ _; linarith
  set A₀_max : ℕ := max (R + 5) (T_sm + 6)
  have hA0_geR : R + 5 ≤ A₀_max := le_max_left _ _
  have hA0_geT : T_sm + 6 ≤ A₀_max := le_max_right _ _
  -- Build the finite parameter set `Params` of `(R_pow, v, u, c_odd)` covering both main & edge families!
  let oddRes : Finset ℕ := (Finset.range (2 ^ R)).filter (fun s => s % 2 = 1)
  let mainParams : Finset (ℕ × ℕ × ℕ × ℤ) :=
    (Finset.Ico (1 : ℕ) (2 ^ R)).biUnion fun a =>
      (Finset.range (U + 1)).biUnion fun u =>
        (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t =>
          oddRes.image fun (s : ℕ) =>
            let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
            let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
            let v : ℕ := c_m.natAbs.factorization 2
            (R, v, u, c_m / (2 : ℤ) ^ v)
  let edgeParams : Finset (ℕ × ℕ × ℕ × ℤ) :=
    (Finset.range (U + 1)).biUnion fun u =>
      ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).image fun t =>
        let v : ℕ := t.natAbs.factorization 2
        (0, v, u, t / (2 : ℤ) ^ v)
  let Params : Finset (ℕ × ℕ × ℕ × ℤ) := mainParams ∪ edgeParams
  have hParams_ok : ∀ q ∈ Params, q.2.1 + 5 ≤ A₀_max ∧ Odd q.2.2.2 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hm | he
    · rcases Finset.mem_biUnion.mp hm with ⟨a, ha, hm1⟩
      rcases Finset.mem_biUnion.mp hm1 with ⟨u, _, hm2⟩
      rcases Finset.mem_biUnion.mp hm2 with ⟨t, _, hm3⟩
      rcases Finset.mem_image.mp hm3 with ⟨s, hs, rfl⟩
      have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
      have hs1 : s % 2 = 1 := (Finset.mem_filter.mp hs).2
      have : NeZero (2 ^ R) := ⟨by positivity⟩
      have hu_s : IsUnit (s : ZMod (2 ^ R)) :=
        (ZMod.isUnit_iff_coprime s (2 ^ R)).mpr (Nat.Coprime.pow_right R (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hs1)))
      set a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
      set c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
      have hcm_ne : c_m ≠ 0 := by
        intro h0
        have ha'0 : (a' : ZMod (2 ^ R)) = 0 := by
          have hz := congrArg (fun x : ℤ => (x : ZMod (2 ^ R))) h0
          dsimp only [c_m] at hz; push_cast at hz
          rw [show (2 : ZMod (2 ^ R)) ^ R = ((2 ^ R : ℕ) : ZMod (2 ^ R)) by push_cast; rfl,
            ZMod.natCast_self, zero_mul, add_zero] at hz
          exact hz
        have ha0 : (a : ZMod (2 ^ R)) = 0 := by
          have h1 : (a' : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹) := ZMod.natCast_zmod_val _
          rw [ha'0] at h1
          have h2 := congrArg (· * (s : ZMod (2 ^ R))) h1
          rw [zero_mul, mul_assoc, ZMod.inv_mul_of_unit _ hu_s, mul_one] at h2
          exact h2.symm
        have hdvd : 2 ^ R ∣ a := (ZMod.natCast_eq_zero_iff a (2 ^ R)).mp ha0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hv_lt_R : c_m.natAbs.factorization 2 < R := by
        by_contra hge; push Not at hge
        have h2R : 2 ^ R ∣ c_m.natAbs := dvd_trans (pow_dvd_pow 2 hge) (Nat.ordProj_dvd c_m.natAbs 2)
        have h2Rz : ((2 ^ R : ℕ) : ℤ) ∣ c_m := Int.natCast_dvd.mpr h2R
        have h0 : (c_m : ZMod (2 ^ R)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2Rz
        dsimp only [c_m] at h0; push_cast at h0
        rw [show (2 : ZMod (2 ^ R)) ^ R = ((2 ^ R : ℕ) : ZMod (2 ^ R)) by push_cast; rfl,
          ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at h0
        have h2 := congrArg (· * (s : ZMod (2 ^ R))) h0
        rw [mul_assoc, ZMod.inv_mul_of_unit _ hu_s, mul_one, zero_mul] at h2
        have hdvd : 2 ^ R ∣ a := (ZMod.natCast_eq_zero_iff a (2 ^ R)).mp h2
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hodd_c : Odd (c_m / (2 : ℤ) ^ (c_m.natAbs.factorization 2)) := by
        set v := c_m.natAbs.factorization 2
        apply Int.not_even_iff_odd.mp; intro ⟨m, hm⟩
        have h2v : (2 : ℤ) ^ v ∣ c_m :=
          by simpa using Int.natCast_dvd.mpr (Nat.ordProj_dvd c_m.natAbs 2)
        have h2v1 : (2 : ℤ) ^ (v + 1) ∣ c_m := by
          refine ⟨m, ?_⟩; have heq := Int.ediv_mul_cancel h2v; rw [← heq, hm, pow_succ]; ring
        have hnat : 2 ^ (v + 1) ∣ c_m.natAbs :=
          Int.natCast_dvd.mp (by simpa using h2v1)
        exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hcm_ne) Nat.prime_two hnat
      exact ⟨by dsimp only [c_m] at hv_lt_R; dsimp only; omega, hodd_c⟩
    · rcases Finset.mem_biUnion.mp he with ⟨u, _, he1⟩
      rcases Finset.mem_image.mp he1 with ⟨t, ht, rfl⟩
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      have htI := (Finset.mem_erase.mp ht).2
      have hv_le : t.natAbs.factorization 2 ≤ T_sm := by
        have h2v : 2 ^ (t.natAbs.factorization 2) ≤ t.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) (Nat.ordProj_dvd t.natAbs 2)
        have ht_le : t.natAbs ≤ T_sm := by have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; omega
        have hv_lt : t.natAbs.factorization 2 < 2 ^ (t.natAbs.factorization 2) := Nat.lt_two_pow_self
        omega
      have hodd_c : Odd (t / (2 : ℤ) ^ (t.natAbs.factorization 2)) := by
        set v := t.natAbs.factorization 2
        apply Int.not_even_iff_odd.mp; intro ⟨m, hm⟩
        have h2v : (2 : ℤ) ^ v ∣ t :=
          by simpa using Int.natCast_dvd.mpr (Nat.ordProj_dvd t.natAbs 2)
        have h2v1 : (2 : ℤ) ^ (v + 1) ∣ t := by
          refine ⟨m, ?_⟩; have heq := Int.ediv_mul_cancel h2v; rw [← heq, hm, pow_succ]; ring
        have hnat : 2 ^ (v + 1) ∣ t.natAbs :=
          Int.natCast_dvd.mp (by simpa using h2v1)
        exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr ht0) Nat.prime_two hnat
      exact ⟨by dsimp only; omega, hodd_c⟩
  -- Apply `YE_polylog_gt_implies_fixed_congruence` to each `q ∈ Params`!
  let getData (q : ℕ × ℕ × ℕ × ℤ) : ℕ × ℕ × ℕ × ℕ :=
    if h : q.2.1 + 5 ≤ A₀_max then
      let hex := YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ h hε₁_pos
      let E_s := Classical.choose hex
      let L_m := Classical.choose (Classical.choose_spec hex)
      let K_m := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      let H_m := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
      (E_s, L_m, K_m, H_m)
    else (0, 0, 0, 0)
  set E_small_max : ℕ := Params.sup (fun q => (getData q).1)
  set L_max : ℕ := Params.sup (fun q => (getData q).2.1)
  set K_max : ℕ := Params.sup (fun q => (getData q).2.2.1)
  set H_max : ℕ := Params.sup (fun q => (getData q).2.2.2)
  set C_max : ℕ := Params.sup (fun q => q.2.2.2.natAbs)
  let F : Finset (ℤ × ℤ × ℕ × ℕ) :=
    Params.biUnion fun q =>
      ((Finset.Icc (-((2 : ℤ) ^ H_max)) ((2 : ℤ) ^ H_max)).filter Odd).biUnion fun r₀ =>
        (Finset.range (K_max + 1)).image fun k₀ => (r₀, q.2.2.2, q.2.2.1, k₀)
  have hF_odd : ∀ p ∈ F, Odd p.1 ∧ Odd p.2.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hp1⟩
    rcases Finset.mem_biUnion.mp hp1 with ⟨r₀, hr₀, hp2⟩
    rcases Finset.mem_image.mp hp2 with ⟨k₀, _, rfl⟩
    exact ⟨(Finset.mem_filter.mp hr₀).2, (hParams_ok q hq).2⟩
  -- Pick `L₀` large enough for all single-horizon bounds + `3^(K_star L - K_max) > C_max`!
  set M_c0 : ℝ := 3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1))
  have hex_err : ∃ L_err : ℕ, ∀ L ≥ L_err, M_c0 * (L : ℝ) / (3 : ℝ) ^ (L / 4) ≤ ε_thr / 2 := by
    have hlim : Filter.Tendsto (fun n : ℕ => M_c0 * ((n : ℝ) / (3 : ℝ) ^ (n / 4))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (3 : ℝ) ^ (n / 4)) Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun m : ℕ => ((m : ℝ) / (3 : ℝ) ^ m)) Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3))
        refine squeeze_zero (fun n => by positivity) (fun n => ?_)
          (show Filter.Tendsto (fun n : ℕ => 4 * ((n / 4 : ℕ) : ℝ) / (3 : ℝ) ^ (n / 4) + 3 / (3 : ℝ) ^ (n / 4))
            Filter.atTop (nhds 0) by
            have hdiv : Filter.Tendsto (fun n : ℕ => n / 4) Filter.atTop Filter.atTop :=
              Filter.tendsto_atTop_atTop.mpr fun b => ⟨4 * b, fun n hn => by omega⟩
            have ha := (hsub.comp hdiv).const_mul 4
            have hb : Filter.Tendsto (fun n : ℕ => 3 * ((1 / 3 : ℝ) ^ (n / 4))) Filter.atTop (nhds 0) := by
              have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
                (by norm_num : (1 / 3 : ℝ) < 1)).comp hdiv
              simpa using h0.const_mul 3
            have hsum := ha.add hb; simp only [mul_zero, add_zero] at hsum
            refine hsum.congr fun n => ?_
            simp only [Function.comp_apply, one_div, inv_pow]; ring)
        have hn : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : n ≤ 4 * (n / 4) + 3)
        rw [← add_div]; exact div_le_div_of_nonneg_right hn (by positivity)
      simpa using h1.const_mul M_c0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε_thr / 2) (by positivity)
    refine ⟨N, fun L hL => ?_⟩
    have h1 := hN L hL
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    linarith [show M_c0 * (L : ℝ) / (3 : ℝ) ^ (L / 4) = M_c0 * ((L : ℝ) / (3 : ℝ) ^ (L / 4)) by ring]
  obtain ⟨L_err, hL_err⟩ := hex_err
  set L₀ : ℕ := max (max (max 100 (8 * (U + 1) ^ 2)) (max (16 * (T_sm + 20)) (4 * (A₀_max + 3 + R + 20))))
    (max (max (4 * (max E_small_max (L_max + 1))) L_err) (2 * (K_max + C_max + 2)))
  refine ⟨L₀, L_max, F, hF_odd, fun L hL hTV => ?_⟩
  have hL100 : 100 ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL
  have h8U2 : 8 * (U + 1) ^ 2 ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL
  have hLT : 16 * (T_sm + 20) ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL
  have hLE0 : 4 * (A₀_max + 3 + R + 20) ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL
  have hLE_small : 4 * max E_small_max (L_max + 1) ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hLL_err : L_err ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hLK_big : 2 * (K_max + C_max + 2) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  set E := L / 4
  have hE_ge : A₀_max + 3 + R + 20 ≤ E := by dsimp only [E]; omega
  have hE_ge_small : E_small_max ≤ E := by have := le_max_left E_small_max (L_max + 1); dsimp only [E]; omega
  have hE_gt_Lmax : L_max < E := by have := le_max_right E_small_max (L_max + 1); dsimp only [E]; omega
  have h2B : 2 * (E + T_sm + 5) ≤ L := by dsimp only [E]; omega
  have hK_ge_58 : 5 * L ≤ 8 * K_star L := by
    have h1 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have h2 : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ (by linarith)).mp h1
    have h3 : (5 : ℝ) * (L : ℝ) ≤ 8 * (K_star L : ℝ) := by nlinarith
    exact_mod_cast h3
  have hKB_gap : ∀ u : ℕ, L / 4 + (E + T_sm + 5) ≤ K_star L + u := fun u => by dsimp only [E]; omega
  -- Step 1: By `single_horizon_SaK_ub_w275`, `ε₀ < TV_R_E1L R L` forces some `(R_pow, v, u, c_odd) ∈ Params` with `ε₁ < YE_polylog E ...`!
  have hex_q : ∃ (R_pow v u : ℕ) (c_odd : ℤ), (R_pow, v, u, c_odd) ∈ Params ∧
      ε₁ < YE_polylog E ((E + v - 3 - R_pow) + 4) A₀_max (E + v - 3 - R_pow) R_pow v u c_odd
        (-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)) := by
    by_contra hno_q; push Not at hno_q
    have hK_lt_L : ∀ u ≤ U, K_star L + u < L := by
      intro u hu
      have h1 : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
      have hU_sq : U + 1 ≤ (U + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have hL8 : 8 * ((U : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast (by omega : 8 * (U + 1) ≤ L)
      have huU : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
      have hdiv : (L : ℝ) / θ_c ≤ (2 / 3 : ℝ) * (L : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
      exact_mod_cast (by linarith : (K_star L : ℝ) + (u : ℝ) < (L : ℝ))
    have hEKL_ne : ∀ u ≤ U, (EKL_set L (K_star L + u)).Nonempty := by
      intro u hu
      have hd : 0 < ((K_star L + u : ℕ) : ℝ) * θ_c - (L : ℝ) := by
        have h1 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
        have h2 : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ (by linarith)).mp h1
        have hne := K_mul_theta_ne_L_w275 (K_star L) L (by omega)
        push_cast; nlinarith [lt_of_le_of_ne h2 hne.symm]
      have hlo := (Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_skip_free_cycle_lemma_EKL_lower
        L (K_star L + u) (by omega) (hK_lt_L u hu) hd).1
      have hch_pos : (0 : ℝ) < (L.choose (K_star L + u) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt (hK_lt_L u hu)))
      have hcard_pos : (0 : ℝ) < ((EKL_set L (K_star L + u)).card : ℝ) :=
        lt_of_lt_of_le (mul_pos (div_pos (by linarith) (by positivity)) hch_pos) hlo
      exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
    have hE1_ne : (E1_set L).Nonempty := by
      obtain ⟨Z, hZ⟩ := hEKL_ne 0 (Nat.zero_le U)
      exact ⟨Z, Finset.mem_biUnion.mpr ⟨K_star L, Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt (hK_lt_L 0 (Nat.zero_le U))⟩,
        by simpa using hZ⟩⟩
    have hSaK_ub : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ∀ u ≤ U,
        ‖(1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
          ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
        (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
      intro a ha u hu
      have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
      refine single_horizon_SaK_ub_w275 R L u U A₀_max a ε₀ η ε₁ hR hε₀_pos hη_pos hη_le4 h10η hε₁_pos
        hA0_geR hA0_geT hE_ge hL100 h8U2 h2B (hKB_gap u) ha1 ha2 hu (hK_lt_L u hu) (hEKL_ne u hu)
        h800_ε1 (hL_err L hLL_err) ?_ ?_
      · intro t ht
        dsimp only
        have hzL_odd : ((-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u) : ZMod (2 ^ E)).val) % 2 = 1 := by
          have hu3 : IsUnit (3 : ZMod (2 ^ E)) :=
            (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
          have hu' : IsUnit (-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)) :=
            ((isUnit_iff_exists_inv.mpr ⟨3, ZMod.inv_mul_of_unit 3 hu3⟩).pow _).neg
          have : NeZero (2 ^ E) := ⟨by positivity⟩
          have hcop_z : Nat.Coprime ((-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u) : ZMod (2 ^ E)).val) (2 ^ E) := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu'
          exact Nat.odd_iff.mp (Nat.coprime_two_right.mp (hcop_z.coprime_dvd_right (dvd_pow_self 2 (by omega))))
        have hs_mem : ((-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u) : ZMod (2 ^ E)).val) % 2 ^ R ∈ oddRes := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]; exact hzL_odd
        have hq_mem : (R,
            ((((((a : ZMod (2 ^ R)) * (((((-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u) : ZMod (2 ^ E)).val) % 2 ^ R : ℕ) : ZMod (2 ^ R))⁻¹)).val : ℤ) +
              (2 ^ R : ℤ) * t).natAbs.factorization 2)),
            u,
            (((((a : ZMod (2 ^ R)) * (((((-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u) : ZMod (2 ^ E)).val) % 2 ^ R : ℕ) : ZMod (2 ^ R))⁻¹)).val : ℤ) +
              (2 ^ R : ℤ) * t) / (2 : ℤ) ^
              ((((((a : ZMod (2 ^ R)) * (((((-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u) : ZMod (2 ^ E)).val) % 2 ^ R : ℕ) : ZMod (2 ^ R))⁻¹)).val : ℤ) +
                (2 ^ R : ℤ) * t).natAbs.factorization 2)))) ∈ Params :=
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr
            ⟨u, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr
              ⟨t, ht, Finset.mem_image.mpr ⟨_, hs_mem, rfl⟩⟩⟩⟩)
        exact hno_q _ _ _ _ hq_mem
      · intro t ht
        dsimp only
        have hq_mem : (0, t.natAbs.factorization 2, u, t / (2 : ℤ) ^ (t.natAbs.factorization 2)) ∈ Params :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨u, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩)
        simpa only [Nat.sub_zero] using hno_q _ _ _ _ hq_mem
    have hSa_ub : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
        ‖(1 / ((E1_set L).card : ℂ)) *
          ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
        (5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
      intro a ha
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (K_star L) L : Set ℕ) (EKL_set L) := by
        intro K₁ _ K₂ _ hne; show Disjoint (EKL_set L K₁) (EKL_set L K₂)
        rw [Finset.disjoint_left]; intro Z h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hsum_bi : ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) =
          ∑ K ∈ Finset.Icc (K_star L) L, ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) := by
        unfold E1_set; exact Finset.sum_biUnion hdisj
      rw [hsum_bi, Finset.mul_sum]; refine le_trans (norm_sum_le _ _) ?_
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc (K_star L) L)
        (fun K => K ≤ K_star L + U)
        (fun K => ‖(1 / ((E1_set L).card : ℂ)) *
          ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖)).symm
      rw [hpart]
      have hhead : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
          ‖(1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
          (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
        have hterm : ∀ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
            (((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ)) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) := by
          intro K hK; have ⟨hKI, hKU⟩ := Finset.mem_filter.mp hK; have ⟨hK1, _⟩ := Finset.mem_Icc.mp hKI
          set u := K - K_star L; have hK_eq : K = K_star L + u := by omega
          have hneK := hEKL_ne u (by omega)
          have hcardK_ne : ((EKL_set L K).card : ℂ) ≠ 0 := by rw [hK_eq]; exact Nat.cast_ne_zero.mpr hneK.card_pos.ne'
          have hrew : (1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) =
              (((EKL_set L K).card : ℂ) / ((E1_set L).card : ℂ)) *
                ((1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
            rw [← mul_assoc]; congr 1
            rw [div_mul_div_comm, mul_comm ((E1_set L).card : ℂ), mul_div_mul_left _ _ hcardK_ne]
          rw [hrew, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (by rw [hK_eq]; exact hSaK_ub a ha u (by omega))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hsum_w : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
            ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) ≤ 1 := by
          rw [← Finset.sum_div, div_le_one (Nat.cast_pos.mpr hE1_ne.card_pos)]
          have hcardE1 : ((E1_set L).card : ℝ) = ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
            unfold E1_set; rw [Finset.card_biUnion hdisj]; push_cast; rfl
          rw [hcardE1]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        calc _ ≤ ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
                (((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ)) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = (∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U), _) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
              (Finset.sum_mul ..).symm
          _ ≤ 1 * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) := mul_le_mul_of_nonneg_right hsum_w (by positivity)
          _ = _ := one_mul _
      have htail : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => ¬ K ≤ K_star L + U),
          ‖(1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
          ε₀ / (4 * (2 ^ R : ℝ)) := by
        have hfilt_eq : (Finset.Icc (K_star L) L).filter (fun K => ¬ K ≤ K_star L + U) =
            (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K) := by ext K; simp [not_le]
        rw [hfilt_eq]
        have hterm : ∀ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
            ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) := by
          intro K _; rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc ‖∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖
              ≤ ∑ Z ∈ EKL_set L K, ‖eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := norm_sum_le _ _
            _ = ((EKL_set L K).card : ℝ) := by simp [eTorus_norm_w275]
        exact le_trans (Finset.sum_le_sum hterm) (le_trans (EKL_tail_sum_le_w275 L U hL100) hU_tail)
      have hsum58 : (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) + ε₀ / (4 * (2 ^ R : ℝ)) = (5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by ring
      linarith
    have hTV_le : Collatz.Wave269.TV_R_E1L R L ≤ ε₀ := by
      calc Collatz.Wave269.TV_R_E1L R L
          ≤ (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
              ‖(1 / ((E1_set L).card : ℂ)) *
                ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ :=
            TV_R_E1L_le_sum_char_w275 R L hR hE1_ne
        _ ≤ (1 / 2 : ℝ) * ∑ _a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSa_ub) (by norm_num)
        _ = (1 / 2 : ℝ) * (((2 ^ R - 1 : ℕ) : ℝ) * ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (1 / 2 : ℝ) * ((2 ^ R : ℝ) * ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by norm_num)
            exact_mod_cast Nat.sub_le (2 ^ R) 1
        _ = (5 / 16 : ℝ) * ε₀ := by field_simp [(by positivity : (2 ^ R : ℝ) ≠ 0)]; ring
        _ ≤ ε₀ := by linarith
    linarith
  -- Step 2: Convert `ε₁ < YE_polylog E ...` into a fixed congruence, then into the `2`-adic spike!
  obtain ⟨R_pow, v, u, c_odd, hq_mem, hYE_q⟩ := hex_q
  set q : ℕ × ℕ × ℕ × ℤ := (R_pow, v, u, c_odd)
  obtain ⟨hq_A0, hq_odd⟩ := hParams_ok q hq_mem
  have hEs_le : (getData q).1 ≤ E_small_max := Finset.le_sup (f := fun q => (getData q).1) hq_mem
  have hLm_le : (getData q).2.1 ≤ L_max := Finset.le_sup (f := fun q => (getData q).2.1) hq_mem
  have hKm_le : (getData q).2.2.1 ≤ K_max := Finset.le_sup (f := fun q => (getData q).2.2.1) hq_mem
  have hHm_le : (getData q).2.2.2 ≤ H_max := Finset.le_sup (f := fun q => (getData q).2.2.2) hq_mem
  have hCm_le : q.2.2.2.natAbs ≤ C_max := Finset.le_sup (f := fun q => q.2.2.2.natAbs) hq_mem
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos))))
  have hgd_eq : getData q =
      (Classical.choose (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos),
       Classical.choose (Classical.choose_spec (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos)),
       Classical.choose (Classical.choose_spec (Classical.choose_spec (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos))),
       Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos))))) :=
    dite_eq_left hq_A0
  have hEs_q : Classical.choose (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos) ≤ E := by
    have := congrArg Prod.fst hgd_eq; omega
  obtain ⟨k₀, hk0_le, r₀, hr0_Icc, hdvd_q⟩ := hspec E q.2.2.2 (-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + q.2.2.1))
    hEs_q hq_odd hYE_q
  have hLm_q : Classical.choose (Classical.choose_spec (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos)) ≤ L_max := by
    have := congrArg (fun x => x.2.1) hgd_eq; dsimp only at this; omega
  have hKm_q : k₀ ≤ K_max := by have := congrArg (fun x => x.2.2.1) hgd_eq; dsimp only at this; omega
  have hHm_q : r₀ ∈ Finset.Icc (-((2 : ℤ) ^ H_max)) ((2 : ℤ) ^ H_max) := by
    have hH_le : Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (YE_polylog_gt_implies_fixed_congruence q.1 q.2.1 q.2.2.1 A₀_max ε₁ hq_A0 hε₁_pos)))) ≤ H_max := by
      have := congrArg (fun x => x.2.2.2) hgd_eq; dsimp only at this; omega
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hr0_Icc
    have hpow : (2 : ℤ) ^ _ ≤ (2 : ℤ) ^ H_max := pow_le_pow_right₀ (by norm_num) hH_le
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hdvd_Lmax : (2 : ℤ) ^ (E - L_max) ∣
      ((3 : ℤ) ^ k₀ * q.2.2.2 * (((-((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + q.2.2.1) : ZMod (2 ^ E)).val : ℤ)) - r₀) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdvd_q
  have hk0_le_K : k₀ ≤ K_star L + q.2.2.1 := by omega
  obtain ⟨hr0_odd, hdvd_spike⟩ := congruence_to_v2_spike_w275 E L_max (K_star L + q.2.2.1) k₀ q.2.2.2 r₀
    hq_odd hE_gt_Lmax hk0_le_K hdvd_Lmax
  set m := K_star L + q.2.2.1 - k₀
  have hm_big : C_max + 1 ≤ m := by dsimp only [m]; omega
  have hspike_ne : r₀ * (3 : ℤ) ^ m + q.2.2.2 ≠ 0 := by
    intro h0
    have h3m_gt : q.2.2.2.natAbs < (3 : ℕ) ^ m := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
      omega
    have hr0_ge1 : 1 ≤ r₀.natAbs := by rcases hr0_odd with ⟨x, rfl⟩; omega
    have heq_abs : (r₀ * (3 : ℤ) ^ m).natAbs = q.2.2.2.natAbs := by
      have h1 : r₀ * (3 : ℤ) ^ m = -q.2.2.2 := by linarith
      rw [h1, Int.natAbs_neg]
    rw [Int.natAbs_mul, Int.natAbs_pow] at heq_abs
    have h3m_le : 3 ^ m ≤ r₀.natAbs * (3 : ℤ).natAbs ^ m := by
      simpa using Nat.le_mul_of_pos_left (3 ^ m) hr0_ge1
    omega
  have hv2_ge : E - L_max ≤ (r₀ * (3 : ℤ) ^ m + q.2.2.2).natAbs.factorization 2 := by
    have hnat : 2 ^ (E - L_max) ∣ (r₀ * (3 : ℤ) ^ m + q.2.2.2).natAbs :=
      Int.natCast_dvd.mp (by simpa using hdvd_spike)
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hspike_ne)).mp hnat
  have hp_mem : (r₀, q.2.2.2, q.2.2.1, k₀) ∈ F :=
    Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_biUnion.mpr
      ⟨r₀, Finset.mem_filter.mpr ⟨hHm_q, hr0_odd⟩,
       Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩
  exact ⟨(r₀, q.2.2.2, q.2.2.1, k₀), hp_mem, hk0_le_K, hspike_ne, hv2_ge⟩

/-- **Pillar 2, Theorem 5 (`theorem_zero_axiom_all_horizon_E1L_mixing_tendsto_zero`).**
**ALL-TIME HISTORIC ZERO-EXCEPTION, ZERO-AXIOM POST-HORIZON TERRAS MIXING (`B = ∅`, ZERO AXIOMS!):**
For EVERY `R ≥ 1`:
`Filter.Tendsto (fun L => Collatz.Wave269.TV_R_E1L R L) Filter.atTop (nhds 0)`!
Proved 100% unconditionally by wiring Theorem 4 (`theorem_single_horizon_tv_forces_fixed_v2_spike`)
directly into Pillar 1's pure-integer zero-axiom Bugeaud–Laurent bound
(`theorem_zero_axiom_bugeaud_laurent_v2_bound` at `q_base = 3`)! -/
theorem theorem_zero_axiom_all_horizon_E1L_mixing_tendsto_zero (R : ℕ) (hR : 1 ≤ R) :
    Filter.Tendsto (fun L => Collatz.Wave269.TV_R_E1L R L) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, L_max, F, hF_odd, hspike⟩ := theorem_single_horizon_tv_forces_fixed_v2_spike R (ε / 2) hR (by positivity)
  have hTV_nn : ∀ L : ℕ, 0 ≤ Collatz.Wave269.TV_R_E1L R L := fun L => by
    unfold TV_R_E1L; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- For each `p = (r₀, c_odd, u, k₀) ∈ F`, Pillar 1 gives an explicit threshold `L_kill p` above which the spike is impossible!
  have hkill_each : ∀ p ∈ F, ∃ L_p : ℕ, ∀ L ≥ L_p,
      p.2.2.2 ≤ K_star L + p.2.2.1 →
      let m := K_star L + p.2.2.1 - p.2.2.2
      p.1 * (3 : ℤ) ^ m + p.2.1 ≠ 0 →
      ¬ (L / 4 - L_max ≤ (p.1 * (3 : ℤ) ^ m + p.2.1).natAbs.factorization 2) := by
    intro p hp
    obtain ⟨hr0_odd, hc_odd⟩ := hF_odd p hp
    obtain ⟨m₀, hm₀⟩ := theorem_zero_axiom_bugeaud_laurent_v2_bound 3 le_rfl ⟨1, by norm_num⟩ p.1 p.2.1 hr0_odd hc_odd
    set H : ℕ := max (max p.2.1.natAbs (3 * p.1.natAbs)) 16
    set C_bl : ℝ := 21912 * Real.logb 2 (H : ℝ) * 256
    have hH16 : 16 ≤ H := le_max_right _ _
    have hC_pos : 0 < C_bl := by
      have hlogH : 0 < Real.logb 2 (H : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < H))
      dsimp only [C_bl]; positivity
    set A_thr : ℕ := Nat.ceil (8 * C_bl) + 1
    set L_p : ℕ := max (max (2 * (m₀ + p.2.2.2) + 8) (8 * (L_max + 2))) (max (p.2.2.1 + 2) (2 * A_thr ^ 4))
    refine ⟨L_p, fun L hL hk0_le hne hge => ?_⟩
    set m := K_star L + p.2.2.1 - p.2.2.2
    have hL_m0 : 2 * (m₀ + p.2.2.2) + 8 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
    have hL_Lm : 8 * (L_max + 2) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have hL_u : p.2.2.1 + 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hL_A : 2 * A_thr ^ 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w275
    have hK_ge : 5 * L ≤ 8 * K_star L := by
      have h1 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
      have h2 : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ (by linarith)).mp h1
      exact_mod_cast (by nlinarith : (5 : ℝ) * (L : ℝ) ≤ 8 * (K_star L : ℝ))
    have hK_le : K_star L ≤ L := by
      have h1 : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiv : (L : ℝ) / θ_c ≤ (2 / 3 : ℝ) * (L : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 ≤ L)
      exact_mod_cast (by linarith : (K_star L : ℝ) ≤ (L : ℝ))
    have hm_ge_m0 : m₀ ≤ m := by dsimp only [m]; omega
    have hm_ge1 : 1 ≤ m := by dsimp only [m]; omega
    have hm_le_2L : m ≤ 2 * L := by dsimp only [m]; omega
    have hbl := (hm₀ m hm_ge_m0 hne).2 rfl
    have hlogm : Real.logb 2 (m : ℝ) ≤ 16 * (2 * (L : ℝ)) ^ (1 / 8 : ℝ) := by
      have h1 : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (2 * (L : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm_ge1) (by exact_mod_cast hm_le_2L)
      exact le_trans h1 (logb_two_le_sixteen_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * L)))
    have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm_ge1)
    have hlogm_sq : (Real.logb 2 (m : ℝ)) ^ 2 ≤ 256 * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlogm_nn hlogm 2
      have hsq : (16 * (2 * (L : ℝ)) ^ (1 / 8 : ℝ)) ^ 2 = 256 * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 * (L : ℝ)) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [hsq] at h1
    have hv2_ub : (((p.1 * (3 : ℤ) ^ m + p.2.1).natAbs.factorization 2 : ℕ) : ℝ) ≤
        C_bl * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := by
      have hlogH_nn : 0 ≤ Real.logb 2 (H : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ H))
      have hmul := mul_le_mul_of_nonneg_left hlogm_sq (show 0 ≤ 21912 * Real.logb 2 (H : ℝ) by positivity)
      calc _ ≤ 21912 * Real.logb 2 (H : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := hbl
        _ ≤ 21912 * Real.logb 2 (H : ℝ) * (256 * (2 * (L : ℝ)) ^ (1 / 4 : ℝ)) := hmul
        _ = C_bl * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := by dsimp only [C_bl]; ring
    have hv2_lb : (L : ℝ) / 8 ≤ (((p.1 * (3 : ℤ) ^ m + p.2.1).natAbs.factorization 2 : ℕ) : ℝ) := by
      have hnat : L / 8 ≤ L / 4 - L_max := by omega
      have h1 : (L : ℝ) / 8 ≤ ((L / 4 - L_max : ℕ) : ℝ) := by
        have h2 : (L : ℝ) ≤ 8 * ((L / 4 - L_max : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 8 * (L / 4 - L_max))
        linarith
      exact le_trans h1 (by exact_mod_cast hge)
    -- Show `C_bl * (2 * L)^(1/4) < L / 8` from `2 * A_thr^4 ≤ L`!
    have hA_gt : 8 * C_bl < (A_thr : ℝ) := by
      have h1 : 8 * C_bl ≤ (Nat.ceil (8 * C_bl) : ℝ) := Nat.le_ceil _
      dsimp only [A_thr]; push_cast; linarith
    have h2L_14_lt : (2 * (L : ℝ)) ^ (1 / 4 : ℝ) * (A_thr : ℝ) ≤ (L : ℝ) := by
      have h1 : (2 * (L : ℝ)) * (A_thr : ℝ) ^ (4 : ℕ) ≤ (L : ℝ) ^ (4 : ℕ) := by
        have hA4 : (A_thr : ℝ) ^ (4 : ℕ) ≤ (L : ℝ) / 2 := by
          have : 2 * (A_thr : ℝ) ^ (4 : ℕ) ≤ (L : ℝ) := by exact_mod_cast hL_A
          linarith
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        have hL2 : (L : ℝ) ^ (2 : ℕ) ≤ (L : ℝ) ^ (4 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hA4 (show (0 : ℝ) ≤ 2 * (L : ℝ) by positivity)
        have hsimp : 2 * (L : ℝ) * ((L : ℝ) / 2) = (L : ℝ) ^ (2 : ℕ) := by ring
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (A_thr : ℝ) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (L : ℝ) 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hpow
      exact hpow
    have hstrict : C_bl * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) < (L : ℝ) / 8 := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hpos14 : 0 < (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have h1 : (8 * C_bl) * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) < (A_thr : ℝ) * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) :=
        mul_lt_mul_of_pos_right hA_gt hpos14
      linarith
    linarith
  let getL (p : ℤ × ℤ × ℕ × ℕ) : ℕ :=
    if h : p ∈ F then Classical.choose (hkill_each p h) else 0
  refine ⟨max L₀ (F.sup getL), fun L hL => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hTV_nn L)]
  have hle_half : Collatz.Wave269.TV_R_E1L R L ≤ ε / 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨p, hp, hk0, hne, hge⟩ := hspike L (le_trans (le_max_left _ _) hL) hgt
    have hLp : Classical.choose (hkill_each p hp) ≤ L := by
      have h1 : getL p ≤ F.sup getL := Finset.le_sup hp
      have h2 : getL p = Classical.choose (hkill_each p hp) := dite_eq_left hp
      have h3 : F.sup getL ≤ L := le_trans (le_max_right _ _) hL
      omega
    exact Classical.choose_spec (hkill_each p hp) L hLp hk0 hne hge
  linarith

/-! ### Part 2C: Exact Terras Bijection, Carry Bound, Rational Chernoff, & Theorem 6 -/

/-- Accelerated (Terras) Collatz map on `ℕ`: `T_comp x = x / 2` if even, `(3 * x + 1) / 2` if odd. -/
def T_comp (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Length-`L` Terras parity vector of `x : ℕ`. -/
def terrasVec (L x : ℕ) : Fin L → Bool :=
  fun i => decide (T_comp^[i.val] x % 2 = 1)

/-- Single-pass Terras exceedance set `E_1^coeff(L) ⊆ [0, 2^L)`. -/
noncomputable def E1_coeff (L : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ L)).filter (fun x => terrasVec L x ∈ E1_set L)

/-- `p`-pass Terras exceedance set `E_p^coeff(L) ⊆ [0, 2^L)`: all `x < 2^L` whose `j`-th `L`-step
block `T_comp^[j * L] x` belongs to `E_1(L)` for every `j < p`. -/
noncomputable def Ep_coeff (p L : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ L)).filter (fun x => ∀ j ∈ Finset.range p, terrasVec L (T_comp^[j * L] x) ∈ E1_set L)

/-- Exact Terras affine identity: `2 ^ L * T_comp^[L] x = 3 ^ (countTrue Z) * x + carryTerras Z`. -/
private lemma terras_affine_identity (L x : ℕ) :
    2 ^ L * T_comp^[L] x =
      3 ^ (countTrue (terrasVec L x)) * x + carryTerras (terrasVec L x) := by
  induction L with
  | zero =>
    simp only [pow_zero, Function.iterate_zero_apply, one_mul]
    have hc0 : countTrue (terrasVec 0 x) = 0 := by unfold countTrue; simp
    have hcar0 : carryTerras (terrasVec 0 x) = 0 := by unfold carryTerras; simp
    rw [hc0, hcar0, pow_zero, one_mul, add_zero]
  | succ L ih =>
    have hstep_it : T_comp^[L + 1] x = T_comp (T_comp^[L] x) := Function.iterate_succ_apply' T_comp L x
    set y := T_comp^[L] x
    have hpref_eq : ∀ i : Fin L, terrasVec (L + 1) x i.castSucc = terrasVec L x i := fun _ => rfl
    have hlast : terrasVec (L + 1) x (Fin.last L) = decide (y % 2 = 1) := rfl
    have hcnt_succ : countTrue (terrasVec (L + 1) x) =
        countTrue (terrasVec L x) + if y % 2 = 1 then 1 else 0 := by
      unfold countTrue
      have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
          (Finset.univ.filter (fun i : Fin n => f i = true)).card =
          ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h1, Fin.sum_univ_castSucc]
      simp only [hpref_eq, hlast, decide_eq_true_eq]
    have hpref_lt : ∀ i : Fin L, countTruePrefix (terrasVec (L + 1) x) i.val =
        countTruePrefix (terrasVec L x) i.val := by
      intro i; unfold countTruePrefix
      refine Finset.card_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
    have hpref_L : countTruePrefix (terrasVec (L + 1) x) L = countTrue (terrasVec L x) := by
      unfold countTruePrefix countTrue
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk; exact ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩
    have hcar_succ : carryTerras (terrasVec (L + 1) x) =
        if y % 2 = 1 then 3 * carryTerras (terrasVec L x) + 2 ^ L else carryTerras (terrasVec L x) := by
      unfold carryTerras
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hpref_eq, hlast, decide_eq_true_eq, hpref_L]
      by_cases hy : y % 2 = 1
      · rw [ite_eq_left hy, ite_eq_left hy, hcnt_succ, ite_eq_left hy, Nat.add_sub_cancel, Nat.sub_self,
          pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : terrasVec L x i = true
        · rw [ite_eq_left hi, ite_eq_left hi, hpref_lt i]
          have hlt_cnt : countTruePrefix (terrasVec L x) i.val < countTrue (terrasVec L x) := by
            unfold countTruePrefix countTrue
            refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
            intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L => terrasVec L x j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have := (Finset.mem_filter.mp (hsub hi_mem)).2.1; omega
          have hexp : countTrue (terrasVec L x) - countTruePrefix (terrasVec L x) i.val =
              (countTrue (terrasVec L x) - 1 - countTruePrefix (terrasVec L x) i.val) + 1 := by omega
          rw [hexp, pow_succ']; ring
        · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
      · rw [ite_eq_right hy, ite_eq_right hy, add_zero, hcnt_succ, ite_eq_right hy, add_zero]
        refine Finset.sum_congr rfl fun i _ => by rw [hpref_lt i]
    rw [hstep_it, hcnt_succ, hcar_succ, pow_succ']
    by_cases hy : y % 2 = 1
    · have hy_ne0 : y % 2 ≠ 0 := by omega
      have hT : T_comp y = (3 * y + 1) / 2 := by unfold T_comp; exact ite_eq_right hy_ne0
      have h2T : 2 * T_comp y = 3 * y + 1 := by rw [hT]; omega
      rw [ite_eq_left hy, ite_eq_left hy]
      calc 2 * 2 ^ L * T_comp y = 2 ^ L * (2 * T_comp y) := by ring
        _ = 2 ^ L * (3 * y + 1) := by rw [h2T]
        _ = 3 * (2 ^ L * y) + 2 ^ L := by ring
        _ = 3 * (3 ^ countTrue (terrasVec L x) * x + carryTerras (terrasVec L x)) + 2 ^ L := by rw [ih]
        _ = 3 ^ (countTrue (terrasVec L x) + 1) * x + (3 * carryTerras (terrasVec L x) + 2 ^ L) := by rw [pow_succ]; ring
    · have hy0 : y % 2 = 0 := by omega
      have hT : T_comp y = y / 2 := by unfold T_comp; exact ite_eq_left hy0
      have h2T : 2 * T_comp y = y := by rw [hT]; omega
      rw [ite_eq_right hy, ite_eq_right hy, add_zero]
      calc 2 * 2 ^ L * T_comp y = 2 ^ L * (2 * T_comp y) := by ring
        _ = 2 ^ L * y := by rw [h2T]
        _ = 3 ^ countTrue (terrasVec L x) * x + carryTerras (terrasVec L x) := ih

/-- Congruence invariance: `terrasVec L` depends only on `x mod 2 ^ L`. -/
private lemma terrasVec_mod_eq (L x y : ℕ) (h : x % 2 ^ L = y % 2 ^ L) :
    terrasVec L x = terrasVec L y := by
  have hstep : ∀ k a b : ℕ, a % 2 ^ (k + 1) = b % 2 ^ (k + 1) →
      a % 2 = b % 2 ∧ T_comp a % 2 ^ k = T_comp b % 2 ^ k := by
    intro k a b hab
    have h2 : a % 2 = b % 2 := by
      have hdvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
      rw [← Nat.mod_mod_of_dvd a hdvd, ← Nat.mod_mod_of_dvd b hdvd, hab]
    refine ⟨h2, ?_⟩
    unfold T_comp
    by_cases ha : a % 2 = 0
    · rw [ite_eq_left ha, ite_eq_left (h2 ▸ ha)]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [h2k] at hab
      have h1 : (a / 2) % 2 ^ k = (a % (2 * 2 ^ k)) / 2 := by
        rw [Nat.mod_mul_right_div_self]
      have h2' : (b / 2) % 2 ^ k = (b % (2 * 2 ^ k)) / 2 := by
        rw [Nat.mod_mul_right_div_self]
      rw [h1, h2', hab]
    · rw [ite_eq_right ha, ite_eq_right (h2 ▸ ha)]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [h2k] at hab
      have h3ab : (3 * a + 1) % (2 * 2 ^ k) = (3 * b + 1) % (2 * 2 ^ k) := by
        rw [Nat.add_mod, Nat.mul_mod, hab, ← Nat.mul_mod, ← Nat.add_mod]
      have h1 : ((3 * a + 1) / 2) % 2 ^ k = ((3 * a + 1) % (2 * 2 ^ k)) / 2 := by
        rw [Nat.mod_mul_right_div_self]
      have h2' : ((3 * b + 1) / 2) % 2 ^ k = ((3 * b + 1) % (2 * 2 ^ k)) / 2 := by
        rw [Nat.mod_mul_right_div_self]
      rw [h1, h2', h3ab]
  have hind : ∀ L a b : ℕ, a % 2 ^ L = b % 2 ^ L → terrasVec L a = terrasVec L b := by
    intro L
    induction L with
    | zero => intro a b _; ext i; exact Fin.elim0 i
    | succ L ih =>
      intro a b hab
      obtain ⟨hmod2, hTmod⟩ := hstep L a b hab
      have hsub := ih (T_comp a) (T_comp b) hTmod
      ext i
      cases i using Fin.cases with
      | zero => simp only [terrasVec, Fin.val_zero, Function.iterate_zero_apply, hmod2]; rfl
      | succ j =>
        have h1 := congrFun hsub j
        simp only [terrasVec, Fin.val_succ, Function.iterate_succ_apply] at h1 ⊢
        exact h1
  exact hind L x y h

/-- Exact Terras bijection: `terrasVec L` is injective on `[0, 2^L)`, hence bijective onto `Fin L → Bool`! -/
private lemma terrasVec_injOn_range (L : ℕ) :
    Set.InjOn (terrasVec L) (Finset.range (2 ^ L) : Set ℕ) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_range] at hx hy
  have hid_x := terras_affine_identity L x
  have hid_y := terras_affine_identity L y
  rw [hxy] at hid_x
  set K := countTrue (terrasVec L y)
  have hdiff : ((2 ^ L : ℕ) : ℤ) ∣ ((3 ^ K : ℕ) : ℤ) * ((x : ℤ) - (y : ℤ)) := by
    refine ⟨(T_comp^[L] x : ℤ) - (T_comp^[L] y : ℤ), ?_⟩
    have hxZ : ((2 ^ L : ℕ) : ℤ) * (T_comp^[L] x : ℤ) = ((3 ^ K : ℕ) : ℤ) * (x : ℤ) + (carryTerras (terrasVec L y) : ℤ) := by
      exact_mod_cast hid_x
    have hyZ : ((2 ^ L : ℕ) : ℤ) * (T_comp^[L] y : ℤ) = ((3 ^ K : ℕ) : ℤ) * (y : ℤ) + (carryTerras (terrasVec L y) : ℤ) := by
      exact_mod_cast hid_y
    linarith
  have hcop : IsCoprime ((2 ^ L : ℕ) : ℤ) ((3 ^ K : ℕ) : ℤ) := by
    have hc : Nat.Coprime (2 ^ L) (3 ^ K) := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right K
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hc)
  have hdvd : ((2 ^ L : ℕ) : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := hcop.dvd_of_dvd_mul_left hdiff
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hne
    have h1 : (2 ^ L : ℤ) ≤ |(x : ℤ) - (y : ℤ)| := by
      rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 ^ L : ℕ))]
      have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
      have : (2 ^ L : ℤ) * 1 ≤ (2 ^ L : ℤ) * |q| := mul_le_mul_of_nonneg_left hq1 (by positivity)
      simpa using this
    have h2 : |(x : ℤ) - (y : ℤ)| < (2 ^ L : ℤ) := by
      have hx' : (x : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hx
      have hy' : (y : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hy
      rw [abs_lt]; constructor <;> linarith
    linarith
  have hxyZ : (x : ℤ) - (y : ℤ) = 0 := by rw [hq, hq0, mul_zero]
  omega

private lemma terrasVec_bij_range (L : ℕ) :
    (Finset.range (2 ^ L)).image (terrasVec L) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (terrasVec_injOn_range L), Finset.card_range,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma E1_coeff_card_eq (L : ℕ) : (E1_coeff L).card = (E1_set L).card := by
  unfold E1_coeff
  have him : ((Finset.range (2 ^ L)).filter (fun x => terrasVec L x ∈ E1_set L)).image (terrasVec L) = E1_set L := by
    ext Z; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hZ⟩, rfl⟩; exact hZ
    · intro hZ
      have hmem : Z ∈ (Finset.range (2 ^ L)).image (terrasVec L) := by rw [terrasVec_bij_range]; exact Finset.mem_univ Z
      rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hZ⟩, rfl⟩
  conv_rhs => rw [← him]
  exact (Finset.card_image_of_injOn (Set.InjOn.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1) (terrasVec_injOn_range L))).symm

/-- Exact Terras carry bound on `E1_set L`: `3 * carryTerras Z ≤ L * 3 ^ countTrue Z`! -/
private lemma carryTerras_le_on_E1 (L : ℕ) (Z : Fin L → Bool) (hZ : Z ∈ E1_set L) :
    3 * carryTerras Z ≤ L * 3 ^ countTrue Z := by
  obtain ⟨K, hKI, hZEKL⟩ := Finset.mem_biUnion.mp hZ
  have ⟨hcnt, hsurv⟩ := (Finset.mem_filter.mp hZEKL).2
  have h2le3 : ∀ i : Fin L, 2 ^ i.val ≤ 3 ^ countTruePrefix Z i.val := by
    intro i
    cases hi : i.val with
    | zero => exact Nat.one_le_pow _ _ (by norm_num)
    | succ m =>
      have hst := hsurv ⟨m, by omega⟩
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h1 : (m + 1 : ℝ) * Real.log 2 < (countTruePrefix Z (m + 1) : ℝ) * Real.log 3 := by
        unfold p_c at hst
        have := mul_lt_mul_of_pos_right hst hlog3_pos
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hlog3_pos.ne'] at this
        have hcast : ((m : ℝ) + 1) = (m + 1 : ℝ) := rfl
        linarith
      have h2 : Real.log ((2 : ℝ) ^ (m + 1)) < Real.log ((3 : ℝ) ^ countTruePrefix Z (m + 1)) := by
        rw [Real.log_pow, Real.log_pow]; push_cast at h1 ⊢; linarith
      have h3 : (2 : ℝ) ^ (m + 1) < (3 : ℝ) ^ countTruePrefix Z (m + 1) :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2
      have h4 : 2 ^ (m + 1) < 3 ^ countTruePrefix Z (m + 1) := by exact_mod_cast h3
      omega
  unfold carryTerras
  rw [Finset.mul_sum]
  calc ∑ i : Fin L, 3 * (if Z i = true then 3 ^ (countTrue Z - 1 - countTruePrefix Z i.val) * 2 ^ i.val else 0)
      ≤ ∑ _i : Fin L, 3 ^ countTrue Z := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : Z i = true
        · rw [ite_eq_left hi]
          have hlt_cnt : countTruePrefix Z i.val < countTrue Z := by
            unfold countTruePrefix countTrue
            refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
            intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L => Z j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have := (Finset.mem_filter.mp (hsub hi_mem)).2.1; omega
          calc 3 * (3 ^ (countTrue Z - 1 - countTruePrefix Z i.val) * 2 ^ i.val)
              ≤ 3 * (3 ^ (countTrue Z - 1 - countTruePrefix Z i.val) * 3 ^ countTruePrefix Z i.val) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (h2le3 i))
            _ = 3 ^ (1 + (countTrue Z - 1 - countTruePrefix Z i.val) + countTruePrefix Z i.val) := by
                rw [pow_add, pow_add, pow_one]; ring
            _ = 3 ^ countTrue Z := by congr 1; omega
        · rw [ite_eq_right hi, mul_zero]; exact Nat.zero_le _
    _ = L * 3 ^ countTrue Z := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact post-horizon equality `T_comp^[L] x = y0Terras (terrasVec L x)` in `ℕ` for every
`x` with `terrasVec L x ∈ E1_set L` and `3 * x + L < 3 * 2 ^ L`! -/
private lemma T_comp_iter_eq_y0Terras (L x : ℕ) (hE1 : terrasVec L x ∈ E1_set L)
    (hx : 3 * x + L < 3 * 2 ^ L) :
    T_comp^[L] x = y0Terras (terrasVec L x) := by
  set Z := terrasVec L x
  set K := countTrue Z
  have hid := terras_affine_identity L x
  have hcar := carryTerras_le_on_E1 L Z hE1
  have hlt : T_comp^[L] x < 3 ^ K := by
    have h1 : 3 * (2 ^ L * T_comp^[L] x) < (3 * 2 ^ L) * 3 ^ K := by
      calc 3 * (2 ^ L * T_comp^[L] x)
          = 3 * (3 ^ K * x) + 3 * carryTerras Z := by rw [hid, mul_add]
        _ ≤ 3 * (3 ^ K * x) + L * 3 ^ K := Nat.add_le_add_left hcar _
        _ = (3 * x + L) * 3 ^ K := by ring
        _ < (3 * 2 ^ L) * 3 ^ K := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    have h2 : (3 * 2 ^ L) * T_comp^[L] x < (3 * 2 ^ L) * 3 ^ K := by linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hu2 : IsUnit (2 : ZMod (3 ^ K)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr ((by decide : Nat.Coprime 2 3).pow_right K)
  have hmod : (T_comp^[L] x : ZMod (3 ^ K)) =
      (carryTerras Z : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ L) := by
    have hz := congrArg (fun m : ℕ => (m : ZMod (3 ^ K))) hid
    push_cast at hz
    rw [show (3 : ZMod (3 ^ K)) ^ K = ((3 ^ K : ℕ) : ZMod (3 ^ K)) by push_cast; rfl,
      ZMod.natCast_self, zero_mul, zero_add] at hz
    have hmul := congrArg (· * (((2 : ZMod (3 ^ K))⁻¹) ^ L)) hz
    rw [mul_right_comm, ← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow, one_mul] at hmul
    exact hmul
  have : NeZero (3 ^ K) := ⟨by positivity⟩
  unfold y0Terras
  rw [← hmod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Elementary exponential lower bound `2 ^ (L / 4) ≤ (E1_set L).card` for all `L ≥ 12`. -/
private lemma E1_set_card_ge_two_pow_quarter (L : ℕ) (hL : 12 ≤ L) :
    2 ^ (L / 4) ≤ (E1_set L).card := by
  obtain ⟨hth_lo, _, _, hp_hi, _, _, hpc_th, _⟩ := theta_p_q_brackets_w275
  set m := 2 * L / 3 + 1
  have hm_le : m ≤ L := by dsimp only [m]; omega
  set S_tr : Finset (Fin L → Bool) := Finset.univ.filter (fun Z => ∀ i : Fin L, i.val < m → Z i = true)
  have hsub : S_tr ⊆ E1_set L := by
    intro Z hZ
    have htr := (Finset.mem_filter.mp hZ).2
    have hpref_ge : ∀ t : ℕ, 1 ≤ t → t ≤ L → p_c * (t : ℝ) < (countTruePrefix Z t : ℝ) := by
      intro t ht1 htL
      by_cases htm : t ≤ m
      · have heq : countTruePrefix Z t = t := by
          unfold countTruePrefix
          have h1 : Finset.univ.filter (fun i : Fin L => i.val < t ∧ Z i = true) =
              Finset.univ.filter (fun i : Fin L => i.val < t) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, htr i (by omega)⟩⟩
          rw [h1]
          calc (Finset.univ.filter (fun i : Fin L => i.val < t)).card
              = (Finset.range t).card := Finset.card_bij (fun i _ => i.val)
                  (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun j hj => ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
            _ = t := Finset.card_range t
        rw [heq]; have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
        nlinarith
      · have hge_m : m ≤ countTruePrefix Z t := by
          unfold countTruePrefix
          have h1 : Finset.univ.filter (fun i : Fin L => i.val < m) ⊆
              Finset.univ.filter (fun i : Fin L => i.val < t ∧ Z i = true) := fun i hi => by
            have him := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, htr i him⟩
          have hcard : (Finset.univ.filter (fun i : Fin L => i.val < m)).card = m := by
            calc _ = (Finset.range m).card := Finset.card_bij (fun i _ => i.val)
                    (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                    (fun _ _ _ _ h => Fin.ext h)
                    (fun j hj => ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
              _ = m := Finset.card_range m
          rw [← hcard]; exact Finset.card_le_card h1
        have hmR : (2 / 3 : ℝ) * (L : ℝ) < (m : ℝ) := by
          have : 2 * L < 3 * m := by dsimp only [m]; omega
          have : (2 : ℝ) * (L : ℝ) < 3 * (m : ℝ) := by exact_mod_cast this
          linarith
        have htR : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast htL
        have hm_cnt : (m : ℝ) ≤ (countTruePrefix Z t : ℝ) := by exact_mod_cast hge_m
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
        nlinarith
    have hcnt_ge : K_star L ≤ countTrue Z := by
      have hL_eq : countTruePrefix Z L = countTrue Z := by
        unfold countTruePrefix countTrue; congr 1; ext i; simp
      have h1 := hpref_ge L (by omega) le_rfl
      rw [hL_eq] at h1
      have h2 : (L : ℝ) / θ_c = p_c * (L : ℝ) := by
        rw [div_eq_iff (by linarith : θ_c ≠ 0)]; linear_combination (L : ℝ) * hpc_th.symm
      rw [← h2] at h1
      exact Nat.ceil_le.mpr h1.le
    have hcnt_le : countTrue Z ≤ L := by unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    refine Finset.mem_biUnion.mpr ⟨countTrue Z, Finset.mem_Icc.mpr ⟨hcnt_ge, hcnt_le⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun t => by
      simpa [Nat.cast_add, Nat.cast_one] using hpref_ge (t.val + 1) (by omega) (by omega)⟩
  have hStr_card : S_tr.card = 2 ^ (L - m) := by
    have hbij : S_tr.card = (Finset.univ : Finset (Fin (L - m) → Bool)).card := by
      refine Finset.card_bij (fun Z _ => fun j : Fin (L - m) => Z ⟨m + j.val, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro Z₁ h1 Z₂ h2 heq
        have ht1 := (Finset.mem_filter.mp h1).2; have ht2 := (Finset.mem_filter.mp h2).2
        ext i; by_cases him : i.val < m
        · rw [ht1 i him, ht2 i him]
        · have := congrFun heq ⟨i.val - m, by omega⟩
          have hidx : (⟨m + (i.val - m), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
          rwa [hidx] at this
      · intro g _
        refine ⟨fun i => if h : i.val < m then true else g ⟨i.val - m, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
        ext j; simp [show ¬ (m + j.val < m) by omega]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc 2 ^ (L / 4) ≤ 2 ^ (L - m) := Nat.pow_le_pow_right (by norm_num) (by dsimp only [m]; omega)
    _ = S_tr.card := hStr_card.symm
    _ ≤ (E1_set L).card := Finset.card_le_card hsub

/-- Pure-rational Chernoff bound (at `r₀ = 5 / 3`) on the high-odd-density set `5 * R < 8 * countTrue Z`:
`(#{Z : Fin R → Bool | 5 * R < 8 * countTrue Z} / 2^R) ^ 8 ≤ (65536 / 84375) ^ R`! -/
private lemma rational_chernoff_5_8_bound (R : ℕ) :
    (((Finset.univ.filter (fun Z : Fin R → Bool => 5 * R < 8 * countTrue Z)).card : ℝ) / (2 ^ R : ℝ)) ^ 8 ≤
      (65536 / 84375 : ℝ) ^ R := by
  set S := Finset.univ.filter (fun Z : Fin R → Bool => 5 * R < 8 * countTrue Z)
  have hmgf : ∑ Z : Fin R → Bool, (5 / 3 : ℝ) ^ countTrue Z = (8 / 3 : ℝ) ^ R := by
    have hprod : ∀ Z : Fin R → Bool, (5 / 3 : ℝ) ^ countTrue Z = ∏ i : Fin R, if Z i = true then (5 / 3 : ℝ) else 1 := by
      intro Z; unfold countTrue
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin R)) (fun i => Z i = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin R => Z i = true), (if Z i = true then (5 / 3 : ℝ) else 1) =
          (5 / 3 : ℝ) ^ (Finset.univ.filter (fun i : Fin R => Z i = true)).card := by
        rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin R => ¬ Z i = true), (if Z i = true then (5 / 3 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => if b = true then (5 / 3 : ℝ) else 1)]
    have h1 : (∑ b : Bool, if b = true then (5 / 3 : ℝ) else 1) = 8 / 3 := by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; norm_num
    simp_rw [h1]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmarkov : (S.card : ℝ) * ((5 / 3 : ℝ) ^ (5 / 8 : ℝ)) ^ R ≤ (8 / 3 : ℝ) ^ R := by
    rw [← hmgf]
    calc (S.card : ℝ) * ((5 / 3 : ℝ) ^ (5 / 8 : ℝ)) ^ R
        = ∑ _Z ∈ S, ((5 / 3 : ℝ) ^ (5 / 8 : ℝ)) ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Z ∈ S, (5 / 3 : ℝ) ^ countTrue Z := by
          refine Finset.sum_le_sum fun Z hZ => ?_
          have h58 : 5 * R < 8 * countTrue Z := (Finset.mem_filter.mp hZ).2
          have hexp : (5 / 8 : ℝ) * (R : ℝ) ≤ (countTrue Z : ℝ) := by
            have : (5 : ℝ) * (R : ℝ) < 8 * (countTrue Z : ℝ) := by exact_mod_cast h58
            linarith
          rw [← Real.rpow_natCast ((5 / 3 : ℝ) ^ (5 / 8 : ℝ)) R, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (5 / 3 : ℝ) (countTrue Z)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ ∑ Z : Fin R → Bool, (5 / 3 : ℝ) ^ countTrue Z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hdiv : ((S.card : ℝ) / (2 ^ R : ℝ)) * ((5 / 3 : ℝ) ^ (5 / 8 : ℝ)) ^ R ≤ (4 / 3 : ℝ) ^ R := by
    have h1 := div_le_div_of_nonneg_right hmarkov (show (0 : ℝ) ≤ (2 ^ R : ℝ) by positivity)
    rw [mul_div_right_comm, ← div_pow] at h1
    have h82 : (8 / 3 : ℝ) / 2 = 4 / 3 := by norm_num
    rwa [h82] at h1
  have hpow8 := pow_le_pow_left₀ (by positivity) hdiv 8
  have h58_pow : (((5 / 3 : ℝ) ^ (5 / 8 : ℝ)) ^ R) ^ 8 = ((5 / 3 : ℝ) ^ 5) ^ R := by
    rw [← pow_mul, mul_comm R 8, pow_mul, ← Real.rpow_natCast ((5 / 3 : ℝ) ^ (5 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by norm_num), show (5 / 8 : ℝ) * (8 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  have h43_pow : ((4 / 3 : ℝ) ^ R) ^ 8 = ((4 / 3 : ℝ) ^ 8) ^ R := by
    rw [← pow_mul, mul_comm R 8, pow_mul]
  rw [mul_pow, h58_pow, h43_pow] at hpow8
  have hrew : ((S.card : ℝ) / (2 ^ R : ℝ)) ^ 8 ≤ ((4 / 3 : ℝ) ^ 8 / (5 / 3 : ℝ) ^ 5) ^ R := by
    rw [div_pow ((4 / 3 : ℝ) ^ 8), le_div_iff₀ (by positivity)]
    exact hpow8
  have hconst : ((4 / 3 : ℝ) ^ 8 / (5 / 3 : ℝ) ^ 5) = 65536 / 84375 := by norm_num
  rwa [hconst] at hrew

/-- **Pillar 2, Theorem 6 (`theorem_zero_axiom_all_horizon_multipass_Ep_vanishes`).**
**ALL-TIME HISTORIC ZERO-EXCEPTION, ZERO-AXIOM MULTI-PASS EXTINCTION (`B = ∅`, ZERO AXIOMS!):**
For EVERY `p > 1`, the `p`-pass Terras exceedance fraction vanishes unconditionally at EVERY horizon:
`Filter.Tendsto (fun L => ((Ep_coeff p L).card : ℝ) / ((E1_coeff L).card : ℝ)) Filter.atTop (nhds 0)`! -/
theorem theorem_zero_axiom_all_horizon_multipass_Ep_vanishes (p : ℕ) (hp : 1 < p) :
    Filter.Tendsto (fun L => ((Ep_coeff p L).card : ℝ) / ((E1_coeff L).card : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, _, hp_lo, _, _, _, _, _⟩ := theta_p_q_brackets_w275
  -- Step 1: Choose `R ≥ 1` so the rational Chernoff density `(65536/84375)^(R/8) < ε / 3`!
  have hR_ex : ∃ R : ℕ, 1 ≤ R ∧ (65536 / 84375 : ℝ) ^ R < (ε / 3) ^ 8 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 65536 / 84375) (by norm_num)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ((ε / 3) ^ 8) (by positivity)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  obtain ⟨R, hR1, hR_ch⟩ := hR_ex
  -- Step 2: By Theorem 5 at fixed `R`, `TV_R_E1L R L < ε / 6` for all `L ≥ L₁`!
  have hlim_TV := theorem_zero_axiom_all_horizon_E1L_mixing_tendsto_zero R hR1
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hlim_TV) (ε / 6) (by positivity)
  -- Step 3: `L / 2^(L/4) < ε / 3` for all `L ≥ L₂`!
  have hlim_bd : ∃ L₂ : ℕ, ∀ L ≥ L₂, (L : ℝ) / (2 ^ (L / 4) : ℝ) < ε / 3 := by
    have hlim : Filter.Tendsto (fun L : ℕ => (L : ℝ) / (2 : ℝ) ^ (L / 4)) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun m : ℕ => ((m : ℝ) / (2 : ℝ) ^ m)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2))
      have hdiv : Filter.Tendsto (fun n : ℕ => n / 4) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨4 * b, fun n hn => by omega⟩
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (show Filter.Tendsto (fun n : ℕ => 4 * ((n / 4 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 4) + 3 / (2 : ℝ) ^ (n / 4))
          Filter.atTop (nhds 0) by
          have ha := (hsub.comp hdiv).const_mul 4
          have hb : Filter.Tendsto (fun n : ℕ => 3 * ((1 / 2 : ℝ) ^ (n / 4))) Filter.atTop (nhds 0) := by
            have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).comp hdiv
            simpa using h0.const_mul 3
          have hsum := ha.add hb; simp only [mul_zero, add_zero] at hsum
          refine hsum.congr fun n => ?_; simp only [Function.comp_apply, one_div, inv_pow]; ring)
      have hn : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : n ≤ 4 * (n / 4) + 3)
      rw [← add_div]; exact div_le_div_of_nonneg_right hn (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 3) (by positivity)
    refine ⟨N, fun L hL => ?_⟩
    have h1 := hN L hL
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  obtain ⟨L₂, hL₂⟩ := hlim_bd
  refine ⟨max (max L₁ L₂) (max R 12), fun L hL => ?_⟩
  have hLL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hRL : R ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL12 : 12 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), E1_coeff_card_eq]
  have hE1_ge : 2 ^ (L / 4) ≤ (E1_set L).card := E1_set_card_ge_two_pow_quarter L hL12
  have hE1_pos : (0 : ℝ) < ((E1_set L).card : ℝ) := by
    have : 1 ≤ (E1_set L).card := le_trans Nat.one_le_two_pow hE1_ge
    exact_mod_cast this
  -- Define bad residue set `S_R ⊆ ZMod (2^R)` forcing `5 * R < 8 * countTrue (terrasVec R r.val)`.
  set S_R : Finset (ZMod (2 ^ R)) :=
    Finset.univ.filter (fun r : ZMod (2 ^ R) => 5 * R < 8 * countTrue (terrasVec R r.val))
  have hSR_card : S_R.card = (Finset.univ.filter (fun Z : Fin R → Bool => 5 * R < 8 * countTrue Z)).card := by
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    refine Finset.card_bij (fun r _ => terrasVec R r.val) ?_ ?_ ?_
    · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro r₁ _ r₂ _ heq
      have hval := terrasVec_injOn_range R (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt r₁)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt r₂))) heq
      exact ZMod.val_injective (2 ^ R) hval
    · intro Z hZ
      have hmem : Z ∈ (Finset.range (2 ^ R)).image (terrasVec R) := by rw [terrasVec_bij_range]; exact Finset.mem_univ Z
      rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
      have hx_lt : x < 2 ^ R := Finset.mem_range.mp hx
      refine ⟨(x : ZMod (2 ^ R)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt]; exact (Finset.mem_filter.mp hZ).2
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt]
  -- Split `Ep_coeff p L` into boundary (`3 * x + L ≥ 3 * 2^L`, size `≤ L`) and interior (`y0Terras Z mod 2^R ∈ S_R`)!
  set Bd := (Finset.range (2 ^ L)).filter (fun x => 3 * 2 ^ L ≤ 3 * x + L)
  set IntSet := (Ep_coeff p L).filter (fun x => 3 * x + L < 3 * 2 ^ L)
  have hEp_le : (Ep_coeff p L).card ≤ Bd.card + IntSet.card := by
    have hsub : Ep_coeff p L ⊆ Bd ∪ IntSet := fun x hx => by
      by_cases hlt : 3 * x + L < 3 * 2 ^ L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by omega⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hBd_le : Bd.card ≤ L := by
    have hsub : Bd ⊆ Finset.Ico (2 ^ L - L) (2 ^ L) := fun x hx => by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hx; rw [Finset.mem_range] at h1
      exact Finset.mem_Ico.mpr ⟨by omega, h1⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Ico]; omega)
  have hInt_le : IntSet.card ≤ ((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R)).card := by
    have hmaps : ∀ x ∈ IntSet, terrasVec L x ∈ (E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R) := by
      intro x hx
      have ⟨hxEp, hxlt⟩ := Finset.mem_filter.mp hx
      have hpass := (Finset.mem_filter.mp hxEp).2
      have hpass0 : terrasVec L x ∈ E1_set L := by
        simpa using hpass 0 (Finset.mem_range.mpr (by omega))
      have hpass1 : terrasVec L (T_comp^[L] x) ∈ E1_set L := by
        simpa using hpass 1 (Finset.mem_range.mpr (by omega))
      have hy0_eq : T_comp^[L] x = y0Terras (terrasVec L x) := T_comp_iter_eq_y0Terras L x hpass0 hxlt
      rw [hy0_eq] at hpass1
      refine Finset.mem_filter.mpr ⟨hpass0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      obtain ⟨K, _, hZEKL⟩ := Finset.mem_biUnion.mp hpass1
      have hsurv := (Finset.mem_filter.mp hZEKL).2.2
      have hR_surv := hsurv ⟨R - 1, by omega⟩
      have hidx : R - 1 + 1 = R := by omega
      have hcastR : ((⟨R - 1, by omega⟩ : Fin L).val : ℝ) + 1 = (R : ℝ) := by dsimp only; exact_mod_cast hidx
      rw [hidx, hcastR] at hR_surv
      have hpref_R : countTruePrefix (terrasVec L (y0Terras (terrasVec L x))) R =
          countTrue (terrasVec R (y0Terras (terrasVec L x))) := by
        unfold countTruePrefix countTrue
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
      have hvec_mod : terrasVec R ((y0Terras (terrasVec L x) : ZMod (2 ^ R)).val) =
          terrasVec R (y0Terras (terrasVec L x)) := by
        have : NeZero (2 ^ R) := ⟨by positivity⟩
        apply terrasVec_mod_eq; rw [ZMod.val_natCast, Nat.mod_mod]
      rw [hvec_mod, ← hpref_R]
      have h58 : (5 / 8 : ℝ) * (R : ℝ) < (countTruePrefix (terrasVec L (y0Terras (terrasVec L x))) R : ℝ) := by
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
        nlinarith
      have h58' : (5 : ℝ) * (R : ℝ) < 8 * (countTruePrefix (terrasVec L (y0Terras (terrasVec L x))) R : ℝ) := by linarith
      exact_mod_cast h58'
    have hinj : Set.InjOn (terrasVec L) (IntSet : Set ℕ) :=
      Set.InjOn.mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (terrasVec_injOn_range L)
    calc IntSet.card = (IntSet.image (terrasVec L)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R)).card :=
        Finset.card_le_card fun Z hZ => by rcases Finset.mem_image.mp hZ with ⟨x, hx, rfl⟩; exact hmaps x hx
  -- Express the interior ratio via `TV_R_E1L R L` + `S_R.card / 2^R`!
  have hInt_ratio : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R)).card : ℝ) / ((E1_set L).card : ℝ) ≤
      (S_R.card : ℝ) / (2 ^ R : ℝ) + 2 * Collatz.Wave269.TV_R_E1L R L := by
    have hpart : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R)).card : ℝ) =
        ∑ r ∈ S_R, (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) := by
      have hnat : ((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R)).card =
          ∑ r ∈ S_R, ((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (s := (E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R))
          (f := fun Z => (y0Terras Z : ZMod (2 ^ R))) (t := S_R)
          (fun Z hZ => (Finset.mem_filter.mp hZ).2)]
        refine Finset.sum_congr rfl fun r hr => congrArg Finset.card ?_
        ext Z; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hr⟩, h.2⟩⟩
      exact_mod_cast hnat
    rw [hpart, Finset.sum_div]
    have hdiff : ∑ r ∈ S_R, (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) / ((E1_set L).card : ℝ) -
        (S_R.card : ℝ) / (2 ^ R : ℝ) ≤ 2 * Collatz.Wave269.TV_R_E1L R L := by
      have hSR_sum : (S_R.card : ℝ) / (2 ^ R : ℝ) = ∑ _r ∈ S_R, (1 / (2 ^ R : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hSR_sum, ← Finset.sum_sub_distrib]
      calc ∑ r ∈ S_R, ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) / ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ))
          ≤ ∑ r ∈ S_R, |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) / ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| :=
            Finset.sum_le_sum fun r _ => le_abs_self _
        _ ≤ ∑ r : ZMod (2 ^ R), |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) / ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
        _ = 2 * Collatz.Wave269.TV_R_E1L R L := by unfold TV_R_E1L; ring
    linarith
  have hSR_lt : (S_R.card : ℝ) / (2 ^ R : ℝ) < ε / 3 := by
    have hpow := rational_chernoff_5_8_bound R
    rw [← hSR_card] at hpow
    have hlt8 : ((S_R.card : ℝ) / (2 ^ R : ℝ)) ^ 8 < (ε / 3) ^ 8 := lt_of_le_of_lt hpow hR_ch
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge 8
    linarith
  have hTV_lt : Collatz.Wave269.TV_R_E1L R L < ε / 6 := by
    have h1 := hL₁ L hLL1
    have hnn : 0 ≤ Collatz.Wave269.TV_R_E1L R L := by
      unfold TV_R_E1L; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  have hBd_lt : (L : ℝ) / ((E1_set L).card : ℝ) < ε / 3 := by
    have h1 : (L : ℝ) / ((E1_set L).card : ℝ) ≤ (L : ℝ) / (2 ^ (L / 4) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hE1_ge)
    exact lt_of_le_of_lt h1 (hL₂ L hLL2)
  have hEp_split : ((Ep_coeff p L).card : ℝ) / ((E1_set L).card : ℝ) ≤
      (L : ℝ) / ((E1_set L).card : ℝ) +
      (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) ∈ S_R)).card : ℝ) / ((E1_set L).card : ℝ) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hE1_pos.le
    exact_mod_cast (le_trans hEp_le (Nat.add_le_add hBd_le hInt_le))
  linarith

end Pillar2ZeroAxiomAllHorizonTerrasLimits

/-! ============================================================================================
## PILLAR 3 — `FME ==> NoDivergence` ON FROZEN `Collatz.iter` & CONTINENT 26 MIXED `(2, a)`-MAHLER
## CONJUGACY AND EXACT RATIONAL-BASIN CLASSIFICATION
============================================================================================ -/

section Pillar3FMEAndContinent26

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269
open Collatz.Theory.RhinWuTwoLogAndHermitePade

/-! ### Part 3A: 4-Line `FME ==> NoDivergence` on Frozen `Collatz.iter` (Theorem 7) -/

private lemma collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.add_right_comm, Collatz.iter, Collatz.iter, ih]

private def collatzStepCount (x : ℕ) : ℕ :=
  if x % 2 = 0 then 1 else 2

private def collatzEmbedIdx (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => collatzEmbedIdx n t + collatzStepCount (T_comp^[t] n)

private lemma collatzEmbedIdx_strictMono (n : ℕ) : StrictMono (collatzEmbedIdx n) := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  change collatzEmbedIdx n t < collatzEmbedIdx n t + collatzStepCount (T_comp^[t] n)
  unfold collatzStepCount
  split_ifs <;> omega

private lemma collatz_iter_embedIdx_eq_T_comp (n t : ℕ) :
    Collatz.iter (collatzEmbedIdx n t) n = T_comp^[t] n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [collatzEmbedIdx, collatz_iter_add, ih, Function.iterate_succ_apply']
    set y := T_comp^[t] n
    by_cases hy : y % 2 = 0
    · simp [collatzStepCount, T_comp, Collatz.iter, Collatz.step, hy]
    · have h3y : (3 * y + 1) % 2 = 0 := by omega
      simp [collatzStepCount, T_comp, Collatz.iter, Collatz.step, hy, h3y]

/-- Rhin–Wu effective carry bridge: for every `B ≥ B_RW`, every `m ∈ [2^(B-1), 2^B)` whose
accelerated orbit stays strictly above `m` for `1 ≤ t ≤ 21 * B` necessarily has its length-`21 * B`
Terras vector in `E1_set (21 * B)`! -/
private lemma rhin_wu_carry_bridge_E1 :
    ∃ B_RW : ℕ, 2 ≤ B_RW ∧ ∀ B ≥ B_RW, ∀ m ∈ Finset.Ico (2 ^ (B - 1)) (2 ^ B),
      (∀ t ∈ Finset.Icc 1 (21 * B), m < T_comp^[t] m) →
      terrasVec (21 * B) m ∈ E1_set (21 * B) := by
  set C_rw : ℝ := 4 * Real.exp (3 * 10 ^ 12) * (21 : ℝ) ^ 10
  have hlim : Filter.Tendsto (fun B : ℕ => C_rw * ((B : ℝ) ^ 10 / (2 : ℝ) ^ B)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1 : ℝ) < 2)
    simpa using h1.const_mul C_rw
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 (by norm_num)
  refine ⟨max 2 N, le_max_left _ _, fun B hB m hm hstay => ?_⟩
  have hB2 : 2 ≤ B := le_trans (le_max_left _ _) hB
  have hBN : N ≤ B := le_trans (le_max_right _ _) hB
  have ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm
  have hB_exp : 2 * Real.exp (3 * 10 ^ 12) * (21 * (B : ℝ)) ^ 10 ≤ (2 : ℝ) ^ (B - 1) := by
    have h1 := hN B hBN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [C_rw]; positivity)] at h1
    have h2 : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
      have : B = (B - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h3 : C_rw * ((B : ℝ) ^ 10 / (2 : ℝ) ^ B) =
        (2 * Real.exp (3 * 10 ^ 12) * (21 * (B : ℝ)) ^ 10) / (2 : ℝ) ^ (B - 1) := by
      rw [h2]; dsimp only [C_rw]; rw [mul_pow]; ring
    rw [h3, div_lt_one (by positivity)] at h1
    exact h1.le
  -- Show `2 ^ t < 3 ^ countTrue (terrasVec t m)` for EVERY `1 ≤ t ≤ 21 * B`.
  have hall_gt : ∀ t ∈ Finset.Icc 1 (21 * B), 2 ^ t < 3 ^ countTrue (terrasVec t m) := by
    by_contra hnot; push Not at hnot
    set BadT := (Finset.Icc 1 (21 * B)).filter (fun t => 3 ^ countTrue (terrasVec t m) ≤ 2 ^ t)
    have hBad_ne : BadT.Nonempty := by
      rcases hnot with ⟨t, ht, hle⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, hle⟩⟩
    set t := BadT.min' hBad_ne
    have ht_mem := Finset.min'_mem BadT hBad_ne
    have ⟨htI, h3le2⟩ := Finset.mem_filter.mp ht_mem
    have ⟨ht1, ht_le⟩ := Finset.mem_Icc.mp htI
    set K_t := countTrue (terrasVec t m)
    -- Step 1: `m` must be odd (since `m < T_comp^[1] m`), so `1 ≤ K_t`!
    have hm_odd : m % 2 = 1 := by
      have h1 := hstay 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      simp only [Function.iterate_one] at h1
      unfold T_comp at h1; by_cases he : m % 2 = 0
      · rw [ite_eq_left he] at h1; omega
      · omega
    have hKt_pos : 0 < K_t := by
      unfold K_t countTrue
      exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [terrasVec, hm_odd]⟩⟩
    have hKt_le_t : K_t ≤ t := by
      unfold K_t countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    -- Step 2: By minimality of `t`, every prefix `i < t` has `2 ^ i ≤ 3 ^ countTruePrefix (terrasVec t m) i`.
    have hpref_ok : ∀ i : Fin t, 2 ^ i.val ≤ 3 ^ countTruePrefix (terrasVec t m) i.val := by
      intro i
      cases hi : i.val with
      | zero => exact Nat.one_le_pow _ _ (by norm_num)
      | succ s =>
        have hs_lt : s + 1 < t := by omega
        have hs_not : s + 1 ∉ BadT := fun hmem => by
          have := Finset.min'_le BadT (s + 1) hmem; omega
        have hs_gt : 2 ^ (s + 1) < 3 ^ countTrue (terrasVec (s + 1) m) := by
          by_contra hle; push Not at hle
          exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
        have hcnt_eq : countTruePrefix (terrasVec t m) (s + 1) = countTrue (terrasVec (s + 1) m) := by
          unfold countTruePrefix countTrue
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k hk; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩
        rw [hcnt_eq]; exact le_of_lt hs_gt
    -- Step 3: Carry bound `carryTerras (terrasVec t m) ≤ t * 2 ^ t`.
    have hcar_le : 3 * carryTerras (terrasVec t m) ≤ t * 3 ^ K_t := by
      unfold carryTerras; rw [Finset.mul_sum]
      calc ∑ i : Fin t, 3 * (if terrasVec t m i = true then 3 ^ (K_t - 1 - countTruePrefix (terrasVec t m) i.val) * 2 ^ i.val else 0)
          ≤ ∑ _i : Fin t, 3 ^ K_t := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : terrasVec t m i = true
            · rw [ite_eq_left hi]
              have hlt_cnt : countTruePrefix (terrasVec t m) i.val < K_t := by
                unfold K_t countTruePrefix countTrue
                refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
                intro hsub
                have hi_mem : i ∈ Finset.univ.filter (fun j : Fin t => terrasVec t m j = true) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
                have := (Finset.mem_filter.mp (hsub hi_mem)).2.1; omega
              calc 3 * (3 ^ (K_t - 1 - countTruePrefix (terrasVec t m) i.val) * 2 ^ i.val)
                  ≤ 3 * (3 ^ (K_t - 1 - countTruePrefix (terrasVec t m) i.val) * 3 ^ countTruePrefix (terrasVec t m) i.val) :=
                    Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (hpref_ok i))
                _ = 3 ^ (1 + (K_t - 1 - countTruePrefix (terrasVec t m) i.val) + countTruePrefix (terrasVec t m) i.val) := by
                    rw [pow_add, pow_add, pow_one]; ring
                _ = 3 ^ K_t := by congr 1; omega
            · rw [ite_eq_right hi, mul_zero]; exact Nat.zero_le _
        _ = t * 3 ^ K_t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcar_lt : carryTerras (terrasVec t m) < t * 2 ^ t := by
      have h1 : 3 * carryTerras (terrasVec t m) ≤ t * 2 ^ t :=
        le_trans hcar_le (Nat.mul_le_mul_left t h3le2)
      have hpos : 0 < t * 2 ^ t := Nat.mul_pos (by omega) (by positivity)
      omega
    -- Step 4: Plug into `terras_affine_identity t m` + Rhin–Wu effective bound!
    have hid := terras_affine_identity t m
    have hstay_t : m < T_comp^[t] m := hstay t htI
    have hgap_nat : (2 ^ t - 3 ^ K_t) * m < t * 2 ^ t := by
      have h1 : 2 ^ t * m < 2 ^ t * T_comp^[t] m := Nat.mul_lt_mul_of_pos_left hstay_t (by positivity)
      have h2 : 2 ^ t * m < 3 ^ K_t * m + carryTerras (terrasVec t m) := by rwa [← hid]
      have h3 : (2 ^ t - 3 ^ K_t) * m + 3 ^ K_t * m = 2 ^ t * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h3le2]
      omega
    have hgap_real : (1 - (3 : ℝ) ^ K_t / (2 : ℝ) ^ t) * (m : ℝ) < (t : ℝ) := by
      have h1 : ((2 : ℝ) ^ t - (3 : ℝ) ^ K_t) * (m : ℝ) < (t : ℝ) * (2 : ℝ) ^ t := by
        have hcast : (((2 ^ t - 3 ^ K_t) * m : ℕ) : ℝ) < ((t * 2 ^ t : ℕ) : ℝ) := by exact_mod_cast hgap_nat
        rw [Nat.cast_mul, Nat.cast_sub h3le2] at hcast
        simpa [Nat.cast_pow] using hcast
      have hdiv := div_lt_div_of_pos_right h1 (show (0 : ℝ) < (2 : ℝ) ^ t by positivity)
      rw [mul_div_cancel_right₀ _ (by positivity), mul_div_right_comm, sub_div,
        div_self (by positivity)] at hdiv
      exact hdiv
    -- Lower-bound `1 - 3^{K_t} / 2^t` using `two_log_power_bound_nine_effective`!
    set Δ : ℝ := (t : ℝ) * Real.log 2 - (K_t : ℝ) * Real.log 3
    have hΔ_nn : 0 ≤ Δ := by
      have h32 : (3 : ℝ) ^ K_t ≤ (2 : ℝ) ^ t := by exact_mod_cast h3le2
      have hlog := Real.log_le_log (by positivity) h32
      rw [Real.log_pow, Real.log_pow] at hlog
      dsimp only [Δ]; linarith
    set δ : ℝ := 1 / (Real.exp (3 * 10 ^ 12) * (K_t : ℝ) ^ 9)
    have hδ_pos : 0 < δ := by
      have hK_pos : (0 : ℝ) < (K_t : ℝ) := by exact_mod_cast hKt_pos
      dsimp only [δ]; positivity
    have hδ_le1 : δ ≤ 1 := by
      have hK1 : (1 : ℝ) ≤ (K_t : ℝ) := by exact_mod_cast hKt_pos
      have hKp1 : (1 : ℝ) ≤ (K_t : ℝ) ^ 9 := one_le_pow₀ hK1
      have hexp1 : (1 : ℝ) ≤ Real.exp (3 * 10 ^ 12) := Real.one_le_exp (by norm_num)
      dsimp only [δ]; rw [div_le_one (by positivity)]; nlinarith
    have hΔ_ge_δ : δ ≤ Δ := by
      have hrw := two_log_power_bound_nine_effective t K_t hKt_pos
      rwa [abs_of_nonneg hΔ_nn] at hrw
    have hratio_eq : (3 : ℝ) ^ K_t / (2 : ℝ) ^ t = Real.exp (-Δ) := by
      have h1 : Real.log ((3 : ℝ) ^ K_t / (2 : ℝ) ^ t) = -Δ := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        dsimp only [Δ]; ring
      rw [← h1, Real.exp_log (by positivity)]
    have hexp_le : Real.exp (-Δ) ≤ 1 - δ / 2 := by
      have h1 : Real.exp (-Δ) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
      have h2 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      have h3 : Real.exp (-δ) ≤ 1 / (1 + δ) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) h2
      have h4 : 1 / (1 + δ) ≤ 1 - δ / 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hm_lt : (m : ℝ) < 2 * (t : ℝ) * Real.exp (3 * 10 ^ 12) * (K_t : ℝ) ^ 9 := by
      have h1 : (δ / 2) * (m : ℝ) < (t : ℝ) := by
        rw [hratio_eq] at hgap_real
        have : δ / 2 ≤ 1 - Real.exp (-Δ) := by linarith
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have h2 : (m : ℝ) < (t : ℝ) / (δ / 2) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : (t : ℝ) / (δ / 2) = 2 * (t : ℝ) * Real.exp (3 * 10 ^ 12) * (K_t : ℝ) ^ 9 := by
        have hK_pos : (0 : ℝ) < (K_t : ℝ) := by exact_mod_cast hKt_pos
        dsimp only [δ]; field_simp [hK_pos.ne', (Real.exp_pos _).ne']
      rw [h3] at h2; exact h2
    have hm_ub : (m : ℝ) < 2 * Real.exp (3 * 10 ^ 12) * (21 * (B : ℝ)) ^ 10 := by
      have htR : (t : ℝ) ≤ 21 * (B : ℝ) := by exact_mod_cast ht_le
      have hKR : (K_t : ℝ) ≤ 21 * (B : ℝ) := by exact_mod_cast (le_trans hKt_le_t ht_le)
      have hK9 : (K_t : ℝ) ^ 9 ≤ (21 * (B : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hKR 9
      have hprod : (t : ℝ) * (K_t : ℝ) ^ 9 ≤ (21 * (B : ℝ)) ^ 10 := by
        calc (t : ℝ) * (K_t : ℝ) ^ 9 ≤ (21 * (B : ℝ)) * (21 * (B : ℝ)) ^ 9 :=
              mul_le_mul htR hK9 (by positivity) (by positivity)
          _ = (21 * (B : ℝ)) ^ 10 := by ring
      have hexp_pos : 0 < Real.exp (3 * 10 ^ 12) := Real.exp_pos _
      calc (m : ℝ) < 2 * Real.exp (3 * 10 ^ 12) * ((t : ℝ) * (K_t : ℝ) ^ 9) := by linarith
        _ ≤ 2 * Real.exp (3 * 10 ^ 12) * (21 * (B : ℝ)) ^ 10 :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    have hm_lb : (2 : ℝ) ^ (B - 1) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    linarith
  -- Step 5: Convert `∀ t ∈ [1, 21*B], 2^t < 3^{countTrue (terrasVec t m)}` into `terrasVec (21*B) m ∈ E1_set (21*B)`!
  set L := 21 * B
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsurv : ∀ t : Fin L, p_c * ((t.val : ℝ) + 1) < (countTruePrefix (terrasVec L m) (t.val + 1) : ℝ) := by
    intro t
    have hgt := hall_gt (t.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcnt_eq : countTruePrefix (terrasVec L m) (t.val + 1) = countTrue (terrasVec (t.val + 1) m) := by
      unfold countTruePrefix countTrue
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩
    rw [hcnt_eq]
    have hR : (2 : ℝ) ^ (t.val + 1) < (3 : ℝ) ^ countTrue (terrasVec (t.val + 1) m) := by exact_mod_cast hgt
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold p_c
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3_pos]
    push_cast at hlog; linarith
  have hK_ge : K_star L ≤ countTrue (terrasVec L m) := by
    have h1 := hsurv ⟨L - 1, by dsimp only [L]; omega⟩
    have hL1 : L - 1 + 1 = L := by dsimp only [L]; omega
    have hcastL : ((⟨L - 1, by dsimp only [L]; omega⟩ : Fin L).val : ℝ) + 1 = (L : ℝ) := by
      dsimp only; exact_mod_cast hL1
    have hprefL : countTruePrefix (terrasVec L m) L = countTrue (terrasVec L m) := by
      unfold countTruePrefix countTrue; congr 1; ext i; simp
    rw [hL1, hcastL, hprefL] at h1
    obtain ⟨hth_lo, _, _, _, _, _, hpc_th, _⟩ := theta_p_q_brackets_w275
    have h2 : (L : ℝ) / θ_c = p_c * (L : ℝ) := by
      rw [div_eq_iff (by linarith : θ_c ≠ 0)]; linear_combination (L : ℝ) * hpc_th.symm
    rw [← h2] at h1
    exact Nat.ceil_le.mpr h1.le
  have hK_le : countTrue (terrasVec L m) ≤ L := by
    unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
  exact Finset.mem_biUnion.mpr ⟨countTrue (terrasVec L m), Finset.mem_Icc.mpr ⟨hK_ge, hK_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsurv⟩⟩

/-- **Pillar 3, Theorem 7 (`theorem_FME_implies_no_divergence_on_frozen_iter`).**
4-line running-future-minima proof directly on frozen `Collatz.iter` (Wave 275D Axis 2B):
If exact finite-seed multi-pass extinction holds at horizon `21 * B` — namely
`∃ B₀, ∀ B ≥ B₀, (Finset.Ico (2 ^ (B - 1)) (2 ^ B) ∩ E1_coeff (21 * B)).card = 0` —
then NO positive integer has a divergent `Collatz.iter` orbit (`NoDivergence`)! -/
theorem theorem_FME_implies_no_divergence_on_frozen_iter
    (hFME : ∃ B₀ : ℕ, ∀ B ≥ B₀,
      (Finset.Ico (2 ^ (B - 1)) (2 ^ B) ∩ E1_coeff (21 * B)).card = 0) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ Filter.Tendsto (fun t => Collatz.iter t n) Filter.atTop Filter.atTop := by
  obtain ⟨B₀, hB₀⟩ := hFME
  obtain ⟨B_RW, hBRW2, hbridge⟩ := rhin_wu_carry_bridge_E1
  rintro ⟨n, _, hdiv⟩
  -- Pull divergence of `Collatz.iter` back to divergence of `T_comp` via `collatzEmbedIdx`.
  have hdiv_T : Filter.Tendsto (fun t => T_comp^[t] n) Filter.atTop Filter.atTop := by
    have hcomp := hdiv.comp (collatzEmbedIdx_strictMono n).tendsto_atTop
    refine hcomp.congr fun t => ?_
    exact collatz_iter_embedIdx_eq_T_comp n t
  -- Step 1: Take `t_start` so the tail stays `≥ 2 ^ (max B₀ B_RW + 2)`.
  obtain ⟨t_start, ht_start⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv_T (2 ^ (max B₀ B_RW + 2)))
  -- Step 2: Let `m` be the minimum value of the tail `{ T_comp^[t] n | t ≥ t_start }`.
  have hS_ne : ∃ v : ℕ, ∃ t ≥ t_start, T_comp^[t] n = v := ⟨T_comp^[t_start] n, t_start, le_rfl, rfl⟩
  set m := Nat.find hS_ne
  obtain ⟨t₀, ht0_ge, ht0_eq⟩ := Nat.find_spec hS_ne
  have hm_min : ∀ t ≥ t_start, m ≤ T_comp^[t] n := fun t ht =>
    Nat.find_min' hS_ne ⟨t, ht, rfl⟩
  have hm_ge : 2 ^ (max B₀ B_RW + 2) ≤ m := by
    change 2 ^ (max B₀ B_RW + 2) ≤ Nat.find hS_ne
    rw [← ht0_eq]; exact ht_start t₀ ht0_ge
  -- Step 3: Let `t_*` be the LAST index `≥ t_start` hitting `m`; then `∀ t ≥ 1, m < T_comp^[t] m`!
  obtain ⟨t_hi, ht_hi⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv_T (m + 1))
  set Hits := (Finset.Icc t_start t_hi).filter (fun t => T_comp^[t] n = m)
  have hHits_ne : Hits.Nonempty := by
    have ht0_lt : t₀ < t_hi := by
      by_contra hge; push Not at hge
      have := ht_hi t₀ hge; omega
    exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht0_ge, le_of_lt ht0_lt⟩, ht0_eq⟩⟩
  set t_star := Hits.max' hHits_ne
  have ht_star_mem := Finset.max'_mem Hits hHits_ne
  have ht_star_ge : t_start ≤ t_star := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_star_mem).1).1
  have ht_star_eq : T_comp^[t_star] n = m := (Finset.mem_filter.mp ht_star_mem).2
  have hstay : ∀ t : ℕ, 1 ≤ t → m < T_comp^[t] m := by
    intro t ht1
    have hit_eq : T_comp^[t] m = T_comp^[t + t_star] n := by
      rw [← ht_star_eq, ← Function.iterate_add_apply]
    rw [hit_eq]
    have hge_m : m ≤ T_comp^[t + t_star] n := hm_min (t + t_star) (by omega)
    have hne_m : T_comp^[t + t_star] n ≠ m := by
      intro heq
      by_cases hle : t + t_star ≤ t_hi
      · have hmem : t + t_star ∈ Hits :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, heq⟩
        have := Finset.le_max' Hits (t + t_star) hmem; omega
      · have := ht_hi (t + t_star) (by omega); omega
    omega
  -- Step 4: Place `m` in its dyadic shell `[2^(B-1), 2^B)` and contradict `FME`!
  set B := Nat.log 2 m + 1
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  have hB_ge : max B₀ B_RW ≤ B := by
    have hlog : max B₀ B_RW + 2 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm_ge
    dsimp only [B]; omega
  have hm_Ico : m ∈ Finset.Ico (2 ^ (B - 1)) (2 ^ B) := by
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · simpa only [B, Nat.add_sub_cancel] using Nat.pow_log_le_self 2 hm_pos.ne'
    · exact Nat.lt_pow_succ_log_self (by norm_num) m
  have hm_E1 : terrasVec (21 * B) m ∈ E1_set (21 * B) :=
    hbridge B (le_trans (le_max_right _ _) hB_ge) m hm_Ico fun t ht => hstay t (Finset.mem_Icc.mp ht).1
  have hm_coeff : m ∈ E1_coeff (21 * B) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hm_E1⟩
    have hm_lt : m < 2 ^ B := (Finset.mem_Ico.mp hm_Ico).2
    have hpow : 2 ^ B ≤ 2 ^ (21 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcard_pos : 0 < (Finset.Ico (2 ^ (B - 1)) (2 ^ B) ∩ E1_coeff (21 * B)).card :=
    Finset.card_pos.mpr ⟨m, Finset.mem_inter.mpr ⟨hm_Ico, hm_coeff⟩⟩
  have hcard_zero := hB₀ B (le_trans (le_max_left _ _) hB_ge)
  omega

/-! ### Part 3B: Continent 26 Mixed `(2, a)`-Mahler Conjugacy & Exact Rational-Basin Classification (Theorem 8) -/

/-- Generalized accelerated `(a, b)`-Collatz map `T_{a, b}` on `ℕ`. -/
def T_ab (a : ℕ) (b : ℤ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (((a : ℤ) * (n : ℤ) + b) / 2).toNat

/-- Primitive `a`-th root of unity `ζ_a = exp(2πi / a)`. -/
noncomputable def zetaA (a : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (a : ℂ))

/-- Primitive cube root of unity `ω = exp(2πi / 3)`. -/
noncomputable def omega3 : ℂ :=
  zetaA 3

/-- Basin generating function `f_S(z) = ∑_{n ≥ 1, n ∈ S} z^n`. -/
noncomputable def basinGF (S : Set ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n + 1 ∈ S then z ^ (n + 1) else 0

/-- Mixed `(2, 3)`-Mahler operator for `3x + 1`. -/
noncomputable def mahlerOp31 (g : ℂ → ℂ) (u : ℂ) : ℂ :=
  g (u ^ 3) - g (u ^ 6) - (1 / (3 * u)) * (g (u ^ 2) + omega3 * g (omega3 * u ^ 2) + omega3 ^ 2 * g (omega3 ^ 2 * u ^ 2))

/-- Mixed `(2, 3)`-Mahler operator for `3x - 1`. -/
noncomputable def mahlerOp3m1 (g : ℂ → ℂ) (u : ℂ) : ℂ :=
  g (u ^ 3) - g (u ^ 6) - (u / 3) * (g (u ^ 2) + omega3 ^ 2 * g (omega3 * u ^ 2) + omega3 * g (omega3 ^ 2 * u ^ 2))

private lemma zetaA_pow_self (a : ℕ) (ha : 0 < a) : (zetaA a) ^ a = 1 := by
  unfold zetaA
  rw [← Complex.exp_nat_mul]
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have h1 : (a : ℂ) * (2 * Real.pi * Complex.I / (a : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [ha0]
  rw [h1, Complex.exp_two_pi_mul_I]

private lemma zetaA_norm (a : ℕ) : ‖zetaA a‖ = 1 := by
  unfold zetaA
  have h : 2 * (Real.pi : ℂ) * Complex.I / (a : ℂ) = ((2 * Real.pi / (a : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega3_cube : omega3 ^ 3 = 1 := zetaA_pow_self 3 (by norm_num)

private lemma omega3_inv : omega3⁻¹ = omega3 ^ 2 := by
  have h : omega3 * omega3 ^ 2 = 1 := by rw [← pow_succ', omega3_cube]
  have hne : omega3 ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  exact (eq_inv_of_mul_eq_one_right h).symm

private lemma omega3_sq_inv : (omega3 ^ 2)⁻¹ = omega3 := by
  have h : omega3 ^ 2 * omega3 = 1 := by rw [← pow_succ, omega3_cube]
  exact (eq_inv_of_mul_eq_one_right h).symm

/-- Exact unit-circle inversion conjugacy swapping `3x + 1 ↔ 3x - 1`. -/
private lemma mahlerOp31_inv_eq_mahlerOp3m1 (g : ℂ → ℂ) (u : ℂ) :
    mahlerOp31 (fun z => g z⁻¹) u = mahlerOp3m1 g u⁻¹ := by
  unfold mahlerOp31 mahlerOp3m1
  dsimp only
  rw [inv_pow, inv_pow, inv_pow, mul_inv, mul_inv, omega3_inv, omega3_sq_inv]
  have hcoeff : (1 : ℂ) / (3 * u) = u⁻¹ / 3 := by
    rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
  rw [hcoeff]; ring

private lemma summable_basinGF_term (S : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => if n + 1 ∈ S then z ^ (n + 1) else 0) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖z‖ * ‖z‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖) fun n => ?_
  by_cases h : n + 1 ∈ S
  · rw [ite_eq_left h, norm_pow, pow_succ']
  · rw [ite_eq_right h, norm_zero]; positivity

private lemma zetaA_orthogonality (a : ℕ) (ha : 0 < a) (d : ℤ) :
    ∑ j : Fin a, (zetaA a) ^ ((j.val : ℤ) * d) = if (a : ℤ) ∣ d then (a : ℂ) else 0 := by
  set w : ℂ := (zetaA a) ^ d
  have hterm : ∀ j : Fin a, (zetaA a) ^ ((j.val : ℤ) * d) = w ^ j.val := fun j => by
    dsimp only [w]; rw [mul_comm, zpow_mul, zpow_natCast]
  simp_rw [hterm]
  have hwa : w ^ a = 1 := by
    dsimp only [w]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      zetaA_pow_self a ha, one_zpow]
  by_cases hd : (a : ℤ) ∣ d
  · rw [ite_eq_left hd]
    rcases hd with ⟨q, rfl⟩
    have hw1 : w = 1 := by
      dsimp only [w]; rw [zpow_mul, zpow_natCast, zetaA_pow_self a ha, one_zpow]
    simp [hw1]
  · rw [ite_eq_right hd]
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      have harg : w = Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (a : ℂ))) := by
        dsimp only [w, zetaA]
        rw [← Complex.exp_int_mul]; congr 1; ring
      rw [harg, Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨k, hk⟩
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hdiv : (d : ℂ) / (a : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi; linear_combination hk
      have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      have hd_eq : (d : ℂ) = (a : ℂ) * (k : ℂ) := by
        rw [div_eq_iff ha0] at hdiv; linear_combination hdiv
      have hdZ : d = (a : ℤ) * k := by exact_mod_cast hd_eq
      exact hd ⟨k, hdZ⟩
    have hsum_range : ∑ j : Fin a, w ^ j.val = ∑ j ∈ Finset.range a, w ^ j :=
      Fin.sum_univ_eq_sum_range (fun j => w ^ j) a
    rw [hsum_range]
    have hgeom := geom_sum_mul w a
    rw [hwa, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

/-- Exact `(2, a)`-Mahler functional equation (Wave 275B Theorem 1.1). -/
private lemma mixed_2a_mahler_functional_eq
    (a : ℕ) (b : ℤ) (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (hb_odd : Odd b) (hab : 2 ≤ (a : ℤ) + b)
    (S : Set ℕ) (hInv : ∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ T_ab a b n ∈ S))
    (u : ℂ) (hu_pos : 0 < ‖u‖) (hu_lt : ‖u‖ < 1) :
    let c : ℕ := (((a : ℤ) + b) / 2).toNat
    basinGF S (u ^ a) - basinGF S (u ^ (2 * a)) =
      (u ^ (-b) / (a : ℂ)) *
        (∑ j : Fin a, (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) * basinGF S ((zetaA a) ^ j.val * u ^ 2)) -
      ∑ m ∈ (Finset.Ico 1 c).filter (fun m => m % a = c % a),
        if m ∈ S then u ^ (2 * (m : ℤ) - b) else 0 := by
  intro c
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  have ha_pos : 0 < a := by omega
  have h2c : 2 * (c : ℤ) = (a : ℤ) + b := by
    rcases hb_odd with ⟨q, rfl⟩
    have hev : (a : ℤ) + (2 * q + 1) = 2 * ((a / 2 : ℕ) + q + 1) := by omega
    have hc_val : (c : ℤ) = ((a : ℤ) + (2 * q + 1)) / 2 := Int.toNat_of_nonneg (by omega)
    omega
  have hc_ge1 : 1 ≤ c := by omega
  have hTab_even : ∀ k : ℕ, T_ab a b (2 * k) = k := fun k => by
    unfold T_ab; simp
  have hTab_odd : ∀ k : ℕ, T_ab a b (2 * k + 1) = a * k + c := fun k => by
    unfold T_ab
    have hne : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hne]
    have hnum : (a : ℤ) * ((2 * k + 1 : ℕ) : ℤ) + b = 2 * (((a * k + c : ℕ) : ℤ)) := by
      push_cast; linarith
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_natCast]
  have hua_lt : ‖u ^ a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu_lt (by omega)
  have hu2a_lt : ‖u ^ (2 * a)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu_lt (by omega)
  have hu2_lt : ∀ j : Fin a, ‖(zetaA a) ^ j.val * u ^ 2‖ < 1 := fun j => by
    rw [norm_mul, norm_pow, zetaA_norm, one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg u) hu_lt (by norm_num)
  -- Step 1: Split `basinGF S (u^a)` into even (`= basinGF S (u^(2a))`) and odd (`k ↦ a*k + c`) terms!
  have hLHS : basinGF S (u ^ a) - basinGF S (u ^ (2 * a)) =
      ∑' k : ℕ, if a * k + c ∈ S then u ^ (-b) * (u ^ 2) ^ (a * k + c) else 0 := by
    set f : ℕ → ℂ := fun n => if n + 1 ∈ S then (u ^ a) ^ (n + 1) else 0
    have hf_sum : Summable f := summable_basinGF_term S hua_lt
    have hf_even_sum : Summable (fun n : ℕ => if n % 2 = 0 then f n else 0) :=
      Summable.of_norm_bounded hf_sum.norm fun n => by split_ifs <;> simp
    have hf_odd_sum : Summable (fun n : ℕ => if n % 2 ≠ 0 then f n else 0) :=
      Summable.of_norm_bounded hf_sum.norm fun n => by split_ifs <;> simp
    have hsplit : basinGF S (u ^ a) =
        (∑' n : ℕ, if n % 2 = 0 then f n else 0) + (∑' n : ℕ, if n % 2 ≠ 0 then f n else 0) := by
      unfold basinGF; change ∑' n, f n = _
      rw [← hf_even_sum.tsum_add hf_odd_sum]
      refine tsum_congr fun n => ?_; by_cases h : n % 2 = 0 <;> simp [h]
    have hpart_odd_n : (∑' n : ℕ, if n % 2 ≠ 0 then f n else 0) = basinGF S (u ^ (2 * a)) := by
      have hbij : (∑' k : ℕ, (fun n => if n % 2 ≠ 0 then f n else 0) (2 * k + 1)) =
          ∑' n : ℕ, if n % 2 ≠ 0 then f n else 0 :=
        Function.Injective.tsum_eq (f := fun n => if n % 2 ≠ 0 then f n else 0)
          (g := fun k => 2 * k + 1) (fun x y h => by dsimp at h; omega) fun n hn => by
          rw [Function.mem_support] at hn
          have hodd : n % 2 ≠ 0 := fun he => hn (by simp [he])
          exact ⟨n / 2, by dsimp; omega⟩
      rw [← hbij]; unfold basinGF
      refine tsum_congr fun k => ?_
      dsimp only
      have hne : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left hne]; dsimp only [f]
      have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have hiff : 2 * (k + 1) ∈ S ↔ k + 1 ∈ S := by
        simpa [hTab_even] using hInv (2 * (k + 1)) (by omega)
      rw [hidx, if_congr hiff rfl rfl]
      by_cases hk : k + 1 ∈ S
      · rw [ite_eq_left hk, ite_eq_left hk, ← pow_mul, ← pow_mul]; congr 1; ring
      · rw [ite_eq_right hk, ite_eq_right hk]
    have hpart_even_n : (∑' n : ℕ, if n % 2 = 0 then f n else 0) =
        ∑' k : ℕ, if a * k + c ∈ S then u ^ (-b) * (u ^ 2) ^ (a * k + c) else 0 := by
      have hbij : (∑' k : ℕ, (fun n => if n % 2 = 0 then f n else 0) (2 * k)) =
          ∑' n : ℕ, if n % 2 = 0 then f n else 0 :=
        Function.Injective.tsum_eq (f := fun n => if n % 2 = 0 then f n else 0)
          (g := fun k => 2 * k) (fun x y h => by dsimp at h; omega) fun n hn => by
          rw [Function.mem_support] at hn
          have hev : n % 2 = 0 := by by_contra hne; exact hn (by simp [hne])
          exact ⟨n / 2, by dsimp; omega⟩
      rw [← hbij]
      refine tsum_congr fun k => ?_
      dsimp only
      have hev : (2 * k) % 2 = 0 := by omega
      rw [ite_eq_left hev]; dsimp only [f]
      have hiff : 2 * k + 1 ∈ S ↔ a * k + c ∈ S := by
        simpa [hTab_odd] using hInv (2 * k + 1) (by omega)
      rw [if_congr hiff rfl rfl]
      by_cases hk : a * k + c ∈ S
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hexp : (((a * (2 * k + 1) : ℕ) : ℤ)) = -b + ((2 * (a * k + c) : ℕ) : ℤ) := by
          push_cast; linarith
        rw [← pow_mul, ← pow_mul, ← zpow_natCast u (a * (2 * k + 1)), ← zpow_natCast u (2 * (a * k + c)),
          ← zpow_add₀ hu_ne, hexp]
      · rw [ite_eq_right hk, ite_eq_right hk]
    rw [hsplit, hpart_odd_n, hpart_even_n, add_sub_cancel_right]
  -- Step 2: Evaluate the root-of-unity multisection sum!
  have hRHS1 : (u ^ (-b) / (a : ℂ)) *
        (∑ j : Fin a, (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) * basinGF S ((zetaA a) ^ j.val * u ^ 2)) =
      ∑' n : ℕ, if (n + 1 ∈ S ∧ (n + 1) % a = c % a) then u ^ (-b) * (u ^ 2) ^ (n + 1) else 0 := by
    have hsum_j : ∀ j : Fin a,
        Summable (fun n : ℕ => (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) *
          (if n + 1 ∈ S then ((zetaA a) ^ j.val * u ^ 2) ^ (n + 1) else 0)) := fun j =>
      (summable_basinGF_term S (hu2_lt j)).mul_left _
    have hrew1 : ∑ j : Fin a, (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) * basinGF S ((zetaA a) ^ j.val * u ^ 2) =
        ∑' n : ℕ, ∑ j : Fin a, (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) *
          (if n + 1 ∈ S then ((zetaA a) ^ j.val * u ^ 2) ^ (n + 1) else 0) := by
      have h1 : ∀ j : Fin a, (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) * basinGF S ((zetaA a) ^ j.val * u ^ 2) =
          ∑' n : ℕ, (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) *
            (if n + 1 ∈ S then ((zetaA a) ^ j.val * u ^ 2) ^ (n + 1) else 0) := fun j => by
        unfold basinGF; rw [tsum_mul_left]
      simp_rw [h1]
      exact (Summable.tsum_finsetSum fun j _ => hsum_j j).symm
    rw [hrew1, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hnS : n + 1 ∈ S
    · simp only [hnS, ite_true, true_and]
      have hfac : ∀ j : Fin a,
          (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) * ((zetaA a) ^ j.val * u ^ 2) ^ (n + 1) =
          (zetaA a) ^ ((j.val : ℤ) * (((n + 1 : ℕ) : ℤ) - (c : ℤ))) * (u ^ 2) ^ (n + 1) := fun j => by
        have hza_ne : zetaA a ≠ 0 := by
          intro h0; have := zetaA_norm a; rw [h0, norm_zero] at this; norm_num at this
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← zpow_natCast (zetaA a), ← zpow_add₀ hza_ne]
        congr 2; push_cast; ring
      simp_rw [hfac, ← Finset.sum_mul, zetaA_orthogonality a ha_pos (((n + 1 : ℕ) : ℤ) - (c : ℤ))]
      have hdvd_iff : ((a : ℤ) ∣ (((n + 1 : ℕ) : ℤ) - (c : ℤ))) ↔ (n + 1) % a = c % a := by
        constructor
        · rintro ⟨q, hq⟩
          have h1 : (((n + 1 : ℕ) : ℤ)) % (a : ℤ) = (c : ℤ) % (a : ℤ) := by
            have : (((n + 1 : ℕ) : ℤ)) = (c : ℤ) + (a : ℤ) * q := by linarith
            rw [this, Int.add_mul_emod_self_left]
          exact_mod_cast h1
        · intro hmod
          have h1 : (((n + 1 : ℕ) : ℤ)) % (a : ℤ) = (c : ℤ) % (a : ℤ) := by exact_mod_cast hmod
          exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
      rw [if_congr hdvd_iff rfl rfl]
      by_cases hm : (n + 1) % a = c % a
      · rw [ite_eq_left hm, ite_eq_left hm]
        have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
        field_simp [ha0]
      · rw [ite_eq_right hm, ite_eq_right hm, zero_mul, mul_zero]
    · simp [hnS]
  -- Step 3: Split `{ n | n + 1 ∈ S ∧ (n + 1) % a = c % a }` into `n + 1 < c` (finite) and `n + 1 ≥ c` (`a * k + c`)!
  set g : ℕ → ℂ := fun n => if (n + 1 ∈ S ∧ (n + 1) % a = c % a) then u ^ (-b) * (u ^ 2) ^ (n + 1) else 0
  have hg_sum : Summable g := by
    have hbase : Summable (fun n : ℕ => ‖u ^ (-b)‖ * (‖u ^ 2‖ * ‖u ^ 2‖ ^ n)) :=
      ((summable_geometric_of_lt_one (norm_nonneg (u ^ 2)) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu_lt (by norm_num))).mul_left _).mul_left _
    refine Summable.of_norm_bounded hbase fun n => ?_
    dsimp only [g]; by_cases h : n + 1 ∈ S ∧ (n + 1) % a = c % a
    · rw [ite_eq_left h, norm_mul, norm_pow, pow_succ']
    · rw [ite_eq_right h, norm_zero]; positivity
  have hg_lo_sum : Summable (fun n : ℕ => if n + 1 < c then g n else 0) :=
    Summable.of_norm_bounded hg_sum.norm fun n => by split_ifs <;> simp
  have hg_hi_sum : Summable (fun n : ℕ => if ¬ n + 1 < c then g n else 0) :=
    Summable.of_norm_bounded hg_sum.norm fun n => by split_ifs <;> simp
  have hsplit_g : (∑' n : ℕ, g n) =
      (∑' n : ℕ, if n + 1 < c then g n else 0) + (∑' n : ℕ, if ¬ n + 1 < c then g n else 0) := by
    rw [← hg_lo_sum.tsum_add hg_hi_sum]
    refine tsum_congr fun n => ?_; by_cases h : n + 1 < c <;> simp [h]
  have hhi_eq : (∑' n : ℕ, if ¬ n + 1 < c then g n else 0) =
      ∑' k : ℕ, if a * k + c ∈ S then u ^ (-b) * (u ^ 2) ^ (a * k + c) else 0 := by
    have hbij : (∑' k : ℕ, (fun n => if ¬ n + 1 < c then g n else 0) (a * k + c - 1)) =
        ∑' n : ℕ, if ¬ n + 1 < c then g n else 0 :=
      Function.Injective.tsum_eq (f := fun n => if ¬ n + 1 < c then g n else 0)
        (g := fun k => a * k + c - 1) (fun x y h => by
          dsimp at h; have h1 : a * x = a * y := by omega
          exact Nat.eq_of_mul_eq_mul_left ha_pos h1) fun n hn => by
        rw [Function.mem_support] at hn
        have hge : ¬ n + 1 < c := fun hlt => hn (by simp [hlt])
        have hmod : (n + 1) % a = c % a := by
          by_contra hne
          exact hn (by simp [hge, g, hne])
        refine ⟨(n + 1 - c) / a, ?_⟩
        have hdvd : a ∣ (n + 1 - c) := by
          have h1 : ((n + 1 : ℤ) - (c : ℤ)) % (a : ℤ) = 0 := by
            rw [Int.sub_emod, show ((n + 1 : ℤ) % (a : ℤ)) = (c : ℤ) % (a : ℤ) by exact_mod_cast hmod,
              sub_self, Int.zero_emod]
          have h2 : (a : ℤ) ∣ (((n + 1 - c : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega)]; exact Int.dvd_iff_emod_eq_zero.mpr h1
          exact Int.natCast_dvd_natCast.mp h2
        have hmul := Nat.mul_div_cancel' hdvd
        dsimp; omega
    rw [← hbij]
    refine tsum_congr fun k => ?_
    dsimp only
    have hidx : a * k + c - 1 + 1 = a * k + c := by omega
    have hge : ¬ (a * k + c - 1 + 1 < c) := by omega
    have hmod : (a * k + c) % a = c % a := by rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    rw [ite_eq_left hge]; dsimp only [g]; rw [hidx]
    simp [hmod]
  have hlo_eq : (∑' n : ℕ, if n + 1 < c then g n else 0) =
      ∑ m ∈ (Finset.Ico 1 c).filter (fun m => m % a = c % a),
        if m ∈ S then u ^ (2 * (m : ℤ) - b) else 0 := by
    rw [tsum_eq_sum (s := Finset.range (c - 1)) fun n hn => by
      rw [Finset.mem_range] at hn; simp [show ¬ n + 1 < c by omega]]
    rw [Finset.sum_filter (p := fun m => m % a = c % a) (s := Finset.Ico 1 c)]
    refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n hn; rw [Finset.mem_range] at hn
      have hlt : n + 1 < c := by omega
      rw [ite_eq_left hlt]; dsimp only [g]
      by_cases hmod : (n + 1) % a = c % a
      · rw [ite_eq_left hmod]
        by_cases hS : n + 1 ∈ S
        · rw [ite_eq_left ⟨hS, hmod⟩, ite_eq_left hS]
          rw [← pow_mul, ← zpow_natCast u (2 * (n + 1)), ← zpow_add₀ hu_ne]
          congr 1; push_cast; ring
        · rw [ite_eq_right (fun h => hS h.1), ite_eq_right hS]
      · rw [ite_eq_right hmod, ite_eq_right (fun h => hmod h.2)]
  rw [hLHS, hRHS1]
  change (∑' k : ℕ, if a * k + c ∈ S then u ^ (-b) * (u ^ 2) ^ (a * k + c) else 0) = (∑' n : ℕ, g n) - _
  rw [hsplit_g, hhi_eq, hlo_eq]; ring

/-- Exact Collatz equivalence (Wave 275B Theorem 1.2): `Collatz.Conjecture` holds iff every
`T_ab 3 1`-invariant function `φ : ℕ → ℂ` is constant on `ℕ_+`. -/
private lemma collatz_conjecture_iff_invariant_const :
    Collatz.Conjecture ↔
      ∀ φ : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → φ (T_ab 3 1 n) = φ n) → ∀ n : ℕ, 1 ≤ n → φ n = φ 1 := by
  have hTab31 : ∀ n : ℕ, T_ab 3 1 n = T_comp n := fun n => by
    unfold T_ab T_comp
    by_cases h : n % 2 = 0
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h]
      have h1 : ((3 : ℕ) : ℤ) * (n : ℤ) + 1 = ((3 * n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1]; exact_mod_cast Int.toNat_natCast ((3 * n + 1) / 2)
  constructor
  · intro hC φ hφ n hn
    have hstep : ∀ m : ℕ, 1 ≤ m → φ (Collatz.step m) = φ m := by
      intro m hm
      unfold Collatz.step
      by_cases he : m % 2 = 0
      · rw [ite_eq_left he]
        have := hφ m hm; rw [hTab31] at this; unfold T_comp at this; rwa [ite_eq_left he] at this
      · rw [ite_eq_right he]
        have h1 := hφ (3 * m + 1) (by omega)
        have h2 := hφ m hm
        rw [hTab31] at h1 h2; unfold T_comp at h1 h2
        rw [ite_eq_left (by omega : (3 * m + 1) % 2 = 0)] at h1
        rw [ite_eq_right he] at h2
        rw [← h1, h2]
    have hiter : ∀ k m : ℕ, 1 ≤ m → φ (Collatz.iter k m) = φ m := by
      intro k; induction k with
      | zero => intro m _; rfl
      | succ k ih =>
        intro m hm
        have hsm : 1 ≤ Collatz.step m := by
          unfold Collatz.step; split_ifs with he <;> omega
        rw [Collatz.iter, ih (Collatz.step m) hsm, hstep m hm]
    obtain ⟨k, hk⟩ := hC n hn
    rw [← hiter k n hn, hk]
  · intro hAll n hn
    let φ : ℕ → ℂ := fun m => if ∃ k : ℕ, Collatz.iter k m = 1 then 1 else 0
    have hφ_inv : ∀ m : ℕ, 1 ≤ m → φ (T_ab 3 1 m) = φ m := by
      intro m hm
      rw [hTab31]
      have hstep_eq : Collatz.iter (collatzStepCount m) m = T_comp m := by
        simpa [collatzEmbedIdx] using collatz_iter_embedIdx_eq_T_comp m 1
      have hiff : (∃ k : ℕ, Collatz.iter k (T_comp m) = 1) ↔ (∃ k : ℕ, Collatz.iter k m = 1) := by
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨collatzStepCount m + k, by rw [collatz_iter_add, hstep_eq, hk]⟩
        · rintro ⟨k, hk⟩
          by_cases hge : collatzStepCount m ≤ k
          · refine ⟨k - collatzStepCount m, ?_⟩
            rw [← hstep_eq, ← collatz_iter_add, Nat.add_sub_of_le hge, hk]
          · unfold collatzStepCount at hge
            by_cases he : m % 2 = 0
            · rw [ite_eq_left he] at hge
              have hk0 : k = 0 := by omega
              subst hk0; simp [Collatz.iter] at hk; omega
            · rw [ite_eq_right he] at hge
              rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
              · simp [Collatz.iter] at hk; subst hk
                exact ⟨1, by simp [T_comp, Collatz.iter, Collatz.step]⟩
              · simp [Collatz.iter, Collatz.step, he] at hk; omega
      dsimp only [φ]; rw [if_congr hiff rfl rfl]
    have heq := hAll φ hφ_inv n hn
    have h1 : φ 1 = 1 := by dsimp only [φ]; rw [ite_eq_left ⟨0, rfl⟩]
    rw [h1] at heq
    by_contra hno
    dsimp only [φ] at heq; rw [ite_eq_right hno] at heq; exact zero_ne_one heq

/-- Wave 275B Theorem 2: Exact classification of eventually-periodic `T_{a, b}`-invariant basins. -/
private lemma eventually_periodic_basin_iff_dvd_b
    (a : ℕ) (b : ℤ) (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (hb_odd : Odd b) (hab : 2 ≤ (a : ℤ) + b)
    (S : Set ℕ) (hInv : ∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ T_ab a b n ∈ S)) :
    (∃ P : ℕ, 1 ≤ P ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, (n + P ∈ S ↔ n ∈ S)) ↔
      (∃ Q : ℕ, 1 ≤ Q ∧ Q ∣ b.natAbs ∧
        (∀ n : ℕ, 1 ≤ n → (n + Q ∈ S ↔ n ∈ S)) ∧
        (∀ n : ℕ, 1 ≤ n → (2 * n ∈ S ↔ n ∈ S) ∧ (a * n ∈ S ↔ n ∈ S))) := by
  have hTab_even : ∀ n : ℕ, T_ab a b (2 * n) = n := fun n => by unfold T_ab; simp
  have h2_inv : ∀ n : ℕ, 1 ≤ n → (2 * n ∈ S ↔ n ∈ S) := fun n hn => by
    simpa [hTab_even] using hInv (2 * n) (by omega)
  have h2pow_inv : ∀ k n : ℕ, 1 ≤ n → (2 ^ k * n ∈ S ↔ n ∈ S) := by
    intro k; induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      rw [pow_succ', mul_assoc]
      exact (h2_inv (2 ^ k * n) (Nat.mul_pos (by positivity) hn)).trans (ih n hn)
  constructor
  · rintro ⟨P, hP1, N₀, hEP⟩
    -- Step 1: Upgrade eventual periodicity to strict periodicity on `ℕ_+` via multiplication by `2^k`.
    have hStrictP : ∀ n : ℕ, 1 ≤ n → (n + P ∈ S ↔ n ∈ S) := by
      intro n hn
      have h2k_ge : N₀ ≤ 2 ^ N₀ := le_of_lt Nat.lt_two_pow_self
      have hstep_m : ∀ m : ℕ, ∀ x : ℕ, N₀ ≤ x → (x + m * P ∈ S ↔ x ∈ S) := by
        intro m; induction m with
        | zero => intro x _; simp
        | succ m ih =>
          intro x hx
          rw [Nat.succ_mul, ← add_assoc]
          exact (hEP (x + m * P) (by omega)).trans (ih x hx)
      calc n + P ∈ S ↔ 2 ^ N₀ * (n + P) ∈ S := (h2pow_inv N₀ (n + P) (by omega)).symm
        _ ↔ 2 ^ N₀ * n + 2 ^ N₀ * P ∈ S := by rw [Nat.mul_add]
        _ ↔ 2 ^ N₀ * n ∈ S := hstep_m (2 ^ N₀) (2 ^ N₀ * n) (by nlinarith)
        _ ↔ n ∈ S := h2pow_inv N₀ n hn
    -- Step 2: Minimal positive period `Q`.
    have hexQ : ∃ Q : ℕ, 1 ≤ Q ∧ ∀ n : ℕ, 1 ≤ n → (n + Q ∈ S ↔ n ∈ S) := ⟨P, hP1, hStrictP⟩
    set Q := Nat.find hexQ
    have ⟨hQ1, hQ_per⟩ := Nat.find_spec hexQ
    have hQ_min : ∀ R : ℕ, 1 ≤ R → (∀ n : ℕ, 1 ≤ n → (n + R ∈ S ↔ n ∈ S)) → Q ≤ R := fun R hR1 hR =>
      Nat.find_min' hexQ ⟨hR1, hR⟩
    have hQ_mul : ∀ m n : ℕ, 1 ≤ n → (n + m * Q ∈ S ↔ n ∈ S) := by
      intro m; induction m with
      | zero => intro n _; simp
      | succ m ih =>
        intro n hn; rw [Nat.succ_mul, ← add_assoc]
        exact (hQ_per (n + m * Q) (by omega)).trans (ih n hn)
    have hQ_dvd_of_per : ∀ R : ℕ, 1 ≤ R → (∀ n : ℕ, 1 ≤ n → (n + R ∈ S ↔ n ∈ S)) → Q ∣ R := by
      intro R hR1 hR
      by_contra hndvd
      have hr_pos : 1 ≤ R % Q := by
        have hne0 : R % Q ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h); omega
      have hr_lt : R % Q < Q := Nat.mod_lt R hQ1
      have hr_per : ∀ n : ℕ, 1 ≤ n → (n + R % Q ∈ S ↔ n ∈ S) := fun n hn => by
        have hdiv : n + R % Q + (R / Q) * Q = n + R := by
          have := Nat.div_add_mod R Q; rw [mul_comm (R / Q) Q]; omega
        calc n + R % Q ∈ S ↔ n + R % Q + (R / Q) * Q ∈ S := (hQ_mul (R / Q) (n + R % Q) (by omega)).symm
          _ ↔ n + R ∈ S := by rw [hdiv]
          _ ↔ n ∈ S := hR n hn
      exact Nat.not_le_of_gt hr_lt (hQ_min (R % Q) hr_pos hr_per)
    -- Step 3: `Q` is odd!
    have hQ_odd : Q % 2 = 1 := by
      by_contra hne
      have hQ_even : Q % 2 = 0 := by omega
      set Q' := Q / 2
      have hQ'1 : 1 ≤ Q' := by dsimp only [Q']; omega
      have hQ'lt : Q' < Q := by dsimp only [Q']; omega
      have hQ'_per : ∀ n : ℕ, 1 ≤ n → (n + Q' ∈ S ↔ n ∈ S) := fun n hn => by
        have h2eq : 2 * (n + Q') = 2 * n + Q := by dsimp only [Q']; omega
        calc n + Q' ∈ S ↔ 2 * (n + Q') ∈ S := (h2_inv (n + Q') (by omega)).symm
          _ ↔ 2 * n + Q ∈ S := by rw [h2eq]
          _ ↔ 2 * n ∈ S := hQ_per (2 * n) (by omega)
          _ ↔ n ∈ S := h2_inv n hn
      exact Nat.not_le_of_gt hQ'lt (hQ_min Q' hQ'1 hQ'_per)
    -- Step 4: Descent to `g : ZMod Q → Prop` and prove `g (2 * r) ↔ g r` and `g (a * r + b) ↔ g r`.
    have : NeZero Q := ⟨by omega⟩
    let g : ZMod Q → Prop := fun r => r.val + Q ∈ S
    have hg_iff : ∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ g (n : ZMod Q)) := by
      intro n hn
      dsimp only [g]
      rw [ZMod.val_natCast]
      by_cases hm0 : n % Q = 0
      · rw [hm0, zero_add]
        have hdiv : n = Q + (n / Q - 1) * Q := by
          have := Nat.div_add_mod n Q
          have hq1 : 1 ≤ n / Q := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hm0)) hQ1
          rw [hm0, add_zero] at this
          calc n = Q * (n / Q) := this.symm
            _ = Q * (1 + (n / Q - 1)) := by congr 1; omega
            _ = Q + (n / Q - 1) * Q := by ring
        conv_lhs => rw [hdiv]
        exact hQ_mul (n / Q - 1) Q hQ1
      · have hmod1 : 1 ≤ n % Q := by omega
        have hdiv : n = n % Q + (n / Q) * Q := by
          have := Nat.div_add_mod n Q; rw [mul_comm (n / Q) Q]; omega
        calc n ∈ S ↔ n % Q + (n / Q) * Q ∈ S := by rw [← hdiv]
          _ ↔ n % Q ∈ S := hQ_mul (n / Q) (n % Q) hmod1
          _ ↔ n % Q + Q ∈ S := (hQ_per (n % Q) hmod1).symm
    have hg_2 : ∀ r : ZMod Q, g (2 * r) ↔ g r := by
      intro r
      set n := r.val + Q
      have hnr : (n : ZMod Q) = r := by dsimp only [n]; push_cast; simp
      have h2n : ((2 * n : ℕ) : ZMod Q) = 2 * r := by push_cast; rw [hnr]
      calc g (2 * r) ↔ g ((2 * n : ℕ) : ZMod Q) := by rw [h2n]
        _ ↔ 2 * n ∈ S := (hg_iff (2 * n) (by omega)).symm
        _ ↔ n ∈ S := h2_inv n (by omega)
        _ ↔ g (n : ZMod Q) := hg_iff n (by omega)
        _ ↔ g r := by rw [hnr]
    have hg_ab : ∀ r : ZMod Q, g ((a : ZMod Q) * r + (b : ZMod Q)) ↔ g r := by
      intro r
      -- Choose an odd representative `n ≥ 1` of `r` in `ZMod Q` (either `r.val + Q` or `r.val + 2 * Q`).
      set n : ℕ := if (r.val + Q) % 2 = 1 then r.val + Q else r.val + 2 * Q
      have hn1 : 1 ≤ n := by dsimp only [n]; split_ifs <;> omega
      have hn_odd : n % 2 = 1 := by dsimp only [n]; split_ifs with h <;> omega
      have hnr : (n : ZMod Q) = r := by
        dsimp only [n]; split_ifs <;> (push_cast; simp)
      have hTab_pos : 1 ≤ T_ab a b n := by
        unfold T_ab; rw [ite_eq_right (by omega : n % 2 ≠ 0)]
        have hge2 : 2 ≤ (a : ℤ) * (n : ℤ) + b := by nlinarith
        omega
      have h2Tab : 2 * (T_ab a b n : ℤ) = (a : ℤ) * (n : ℤ) + b := by
        unfold T_ab; rw [ite_eq_right (by omega : n % 2 ≠ 0)]
        rcases hb_odd with ⟨q, rfl⟩
        have hge2 : 2 ≤ (a : ℤ) * (n : ℤ) + (2 * q + 1) := by nlinarith
        have hge0 : 0 ≤ ((a : ℤ) * (n : ℤ) + (2 * q + 1)) / 2 := by omega
        rw [Int.toNat_of_nonneg hge0]
        have hev : ((a : ℤ) * (n : ℤ) + (2 * q + 1)) % 2 = 0 := by
          have ha1 : (a : ℤ) % 2 = 1 := by exact_mod_cast ha_odd
          have hn1' : (n : ℤ) % 2 = 1 := by exact_mod_cast hn_odd
          rw [Int.add_emod, Int.mul_emod, ha1, hn1']; omega
        exact Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr hev)
      have hmodQ : ((2 * T_ab a b n : ℕ) : ZMod Q) = (a : ZMod Q) * r + (b : ZMod Q) := by
        have hcast := congrArg (fun x : ℤ => (x : ZMod Q)) h2Tab
        push_cast at hcast
        rw [hnr] at hcast
        exact_mod_cast hcast
      calc g ((a : ZMod Q) * r + (b : ZMod Q))
          ↔ g (2 * (T_ab a b n : ZMod Q)) := by rw [← hmodQ]; push_cast; rfl
        _ ↔ g (T_ab a b n : ZMod Q) := hg_2 _
        _ ↔ T_ab a b n ∈ S := (hg_iff (T_ab a b n) hTab_pos).symm
        _ ↔ n ∈ S := (hInv n hn1).symm
        _ ↔ g (n : ZMod Q) := hg_iff n hn1
        _ ↔ g r := by rw [hnr]
    -- Step 5: `Nat.Coprime Q a` (otherwise `Q / gcd(Q, a)` is a smaller period!).
    have hcop_Qa : Nat.Coprime Q a := by
      set d := Nat.gcd Q a
      by_contra hncop
      have hd_gt1 : 1 < d := by
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a hQ1
        have hd_ne1 : d ≠ 1 := hncop
        omega
      set Q' := Q / d
      have hdQ : d ∣ Q := Nat.gcd_dvd_left Q a
      have hda : d ∣ a := Nat.gcd_dvd_right Q a
      have hQ'1 : 1 ≤ Q' := Nat.div_pos (Nat.le_of_dvd hQ1 hdQ) (by omega)
      have hQ'lt : Q' < Q := Nat.div_lt_self hQ1 hd_gt1
      have haQ'_dvd : Q ∣ a * Q' := by
        rcases hda with ⟨ka, hka⟩
        refine ⟨ka, ?_⟩
        calc a * Q' = d * ka * (Q / d) := by rw [hka]
          _ = (d * (Q / d)) * ka := by ring
          _ = Q * ka := by rw [Nat.mul_div_cancel' hdQ]
      have hQ'_per : ∀ n : ℕ, 1 ≤ n → (n + Q' ∈ S ↔ n ∈ S) := fun n hn => by
        have harg : (a : ZMod Q) * ((n + Q' : ℕ) : ZMod Q) + (b : ZMod Q) =
            (a : ZMod Q) * (n : ZMod Q) + (b : ZMod Q) := by
          have haQ0 : ((a * Q' : ℕ) : ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr haQ'_dvd
          push_cast at haQ0 ⊢
          linear_combination haQ0
        calc n + Q' ∈ S ↔ g ((n + Q' : ℕ) : ZMod Q) := hg_iff (n + Q') (by omega)
          _ ↔ g ((a : ZMod Q) * ((n + Q' : ℕ) : ZMod Q) + (b : ZMod Q)) := (hg_ab _).symm
          _ ↔ g ((a : ZMod Q) * (n : ZMod Q) + (b : ZMod Q)) := by rw [harg]
          _ ↔ g (n : ZMod Q) := hg_ab _
          _ ↔ n ∈ S := (hg_iff n hn).symm
      exact Nat.not_le_of_gt hQ'lt (hQ_min Q' hQ'1 hQ'_per)
    -- Step 6: `g (y + b) ↔ g y` for all `y : ZMod Q`, hence `Q ∣ b.natAbs`!
    have hu2 : IsUnit (2 : ZMod Q) :=
      (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ_odd))
    have hua : IsUnit (a : ZMod Q) :=
      (ZMod.isUnit_iff_coprime a Q).mpr hcop_Qa.symm
    have hg_shift_b : ∀ y : ZMod Q, g (y + (b : ZMod Q)) ↔ g y := by
      intro y
      set r : ZMod Q := (a : ZMod Q)⁻¹ * (2 : ZMod Q)⁻¹ * (y - (b : ZMod Q))
      have hy_eq : (a : ZMod Q) * (2 * r) + (b : ZMod Q) = y := by
        dsimp only [r]
        calc (a : ZMod Q) * (2 * ((a : ZMod Q)⁻¹ * (2 : ZMod Q)⁻¹ * (y - (b : ZMod Q)))) + (b : ZMod Q)
            = ((a : ZMod Q) * (a : ZMod Q)⁻¹) * ((2 : ZMod Q) * (2 : ZMod Q)⁻¹) * (y - (b : ZMod Q)) + (b : ZMod Q) := by ring
          _ = 1 * 1 * (y - (b : ZMod Q)) + (b : ZMod Q) := by
              rw [ZMod.mul_inv_of_unit _ hua, ZMod.mul_inv_of_unit _ hu2]
          _ = y := by ring
      have h2eq : 2 * ((a : ZMod Q) * r + (b : ZMod Q)) = y + (b : ZMod Q) := by
        linear_combination hy_eq
      calc g (y + (b : ZMod Q)) ↔ g (2 * ((a : ZMod Q) * r + (b : ZMod Q))) := by rw [h2eq]
        _ ↔ g ((a : ZMod Q) * r + (b : ZMod Q)) := hg_2 _
        _ ↔ g r := hg_ab r
        _ ↔ g (2 * r) := (hg_2 r).symm
        _ ↔ g ((a : ZMod Q) * (2 * r) + (b : ZMod Q)) := (hg_ab (2 * r)).symm
        _ ↔ g y := by rw [hy_eq]
    have hg_shift_babs : ∀ y : ZMod Q, g (y + (b.natAbs : ZMod Q)) ↔ g y := by
      intro y
      rcases le_total 0 b with hb0 | hb0
      · have heq : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb0
        have hc : (b.natAbs : ZMod Q) = (b : ZMod Q) := by rw [← Int.cast_natCast, heq]
        rw [hc]; exact hg_shift_b y
      · have heq : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hb0
        have hc : (b.natAbs : ZMod Q) = -(b : ZMod Q) := by rw [← Int.cast_natCast, heq, Int.cast_neg]
        rw [hc, ← sub_eq_add_neg]
        have h := (hg_shift_b (y - (b : ZMod Q))).symm
        rwa [sub_add_cancel] at h
    have hbabs_pos : 1 ≤ b.natAbs := by rcases hb_odd with ⟨q, rfl⟩; omega
    have hbabs_per : ∀ n : ℕ, 1 ≤ n → (n + b.natAbs ∈ S ↔ n ∈ S) := fun n hn => by
      calc n + b.natAbs ∈ S ↔ g ((n + b.natAbs : ℕ) : ZMod Q) := hg_iff (n + b.natAbs) (by omega)
        _ ↔ g ((n : ZMod Q) + (b.natAbs : ZMod Q)) := by push_cast; rfl
        _ ↔ g (n : ZMod Q) := hg_shift_babs _
        _ ↔ n ∈ S := (hg_iff n hn).symm
    have hQ_dvd_b : Q ∣ b.natAbs := hQ_dvd_of_per b.natAbs hbabs_pos hbabs_per
    have hbQ0 : (b : ZMod Q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b Q).mpr (Int.natCast_dvd.mpr hQ_dvd_b)
    have ha_inv : ∀ n : ℕ, 1 ≤ n → (a * n ∈ S ↔ n ∈ S) := fun n hn => by
      calc a * n ∈ S ↔ g ((a * n : ℕ) : ZMod Q) := hg_iff (a * n) (Nat.mul_pos (by omega) hn)
        _ ↔ g ((a : ZMod Q) * (n : ZMod Q) + (b : ZMod Q)) := by rw [hbQ0, add_zero]; push_cast; rfl
        _ ↔ g (n : ZMod Q) := hg_ab _
        _ ↔ n ∈ S := (hg_iff n hn).symm
    exact ⟨Q, hQ1, hQ_dvd_b, hQ_per, fun n hn => ⟨h2_inv n hn, ha_inv n hn⟩⟩
  · rintro ⟨Q, hQ1, _, hQ_per, _⟩
    exact ⟨Q, hQ1, 1, hQ_per⟩

/-- **Pillar 3, Theorem 8 (`theorem_continent26_mixed_mahler_conjugacy_and_rational_basins`).**
Packages ALL FOUR Continent 26 exact structural theorems (Wave 275B Theorems 1.1, 1.2, 2,
Corollary 2.1, and unit-circle inversion conjugacy) with ZERO axioms:
1. Exact `(2, a)`-Mahler basin functional equation on `0 < ‖u‖ < 1`.
2. Exact unit-circle inversion conjugacy `mahlerOp31 (fun z => g z⁻¹) u = mahlerOp3m1 g u⁻¹`
   swapping `3x + 1 ↔ 3x - 1`.
3. Exact equivalence `Collatz.Conjecture ↔ ∀ φ, T_{3, 1}-invariant → φ constant on ℕ_+`.
4. Exact eventually-periodic / rational-basin classification `Q ∣ |b|`, yielding:
   - `(3, 1)`, `(3, -1)`, `(5, 1)` have **NO nontrivial eventually-periodic basins**;
   - `(3, 5)` has **uniquely** `5ℕ_+` (and its complement `ℕ_+ \ 5ℕ_+`) as its nontrivial
     eventually-periodic basins! -/
theorem theorem_continent26_mixed_mahler_conjugacy_and_rational_basins :
    -- (1) Exact `(2, a)`-Mahler functional equation (Wave 275B Thm 1.1)
    (∀ (a : ℕ) (b : ℤ), 3 ≤ a → a % 2 = 1 → Odd b → 2 ≤ (a : ℤ) + b →
      ∀ (S : Set ℕ), (∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ T_ab a b n ∈ S)) →
      ∀ u : ℂ, 0 < ‖u‖ → ‖u‖ < 1 →
        let c : ℕ := (((a : ℤ) + b) / 2).toNat
        basinGF S (u ^ a) - basinGF S (u ^ (2 * a)) =
          (u ^ (-b) / (a : ℂ)) *
            (∑ j : Fin a, (zetaA a) ^ (-((j.val * c : ℕ) : ℤ)) * basinGF S ((zetaA a) ^ j.val * u ^ 2)) -
          ∑ m ∈ (Finset.Ico 1 c).filter (fun m => m % a = c % a),
            if m ∈ S then u ^ (2 * (m : ℤ) - b) else 0) ∧
    -- (2) Exact unit-circle inversion conjugacy `z ↦ 1/z` swapping `3x + 1 ↔ 3x - 1`
    (∀ (g : ℂ → ℂ) (u : ℂ), mahlerOp31 (fun z => g z⁻¹) u = mahlerOp3m1 g u⁻¹) ∧
    -- (3) Exact Collatz equivalence (Wave 275B Thm 1.2)
    (Collatz.Conjecture ↔
      ∀ φ : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → φ (T_ab 3 1 n) = φ n) → ∀ n : ℕ, 1 ≤ n → φ n = φ 1) ∧
    -- (4a) Exact `Q ∣ |b|` classification (Wave 275B Thm 2)
    (∀ (a : ℕ) (b : ℤ), 3 ≤ a → a % 2 = 1 → Odd b → 2 ≤ (a : ℤ) + b →
      ∀ (S : Set ℕ), (∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ T_ab a b n ∈ S)) →
      ((∃ P : ℕ, 1 ≤ P ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, (n + P ∈ S ↔ n ∈ S)) ↔
        (∃ Q : ℕ, 1 ≤ Q ∧ Q ∣ b.natAbs ∧
          (∀ n : ℕ, 1 ≤ n → (n + Q ∈ S ↔ n ∈ S)) ∧
          (∀ n : ℕ, 1 ≤ n → (2 * n ∈ S ↔ n ∈ S) ∧ (a * n ∈ S ↔ n ∈ S))))) ∧
    -- (4b) Corollary 2.1(i): `(3, 1)`, `(3, -1)`, `(5, 1)` have NO nontrivial eventually-periodic basins
    (∀ (a : ℕ) (b : ℤ), ((a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = -1) ∨ (a = 5 ∧ b = 1)) →
      ∀ (S : Set ℕ), (∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ T_ab a b n ∈ S)) →
      (∃ P : ℕ, 1 ≤ P ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, (n + P ∈ S ↔ n ∈ S)) →
        (∀ n : ℕ, 1 ≤ n → n ∈ S) ∨ (∀ n : ℕ, 1 ≤ n → n ∉ S)) ∧
    -- (4c) Corollary 2.1(ii): `(3, 5)` has uniquely `5ℕ_+` (and its complement) as nontrivial rational basins!
    ((∀ n : ℕ, 1 ≤ n → (5 ∣ n ↔ 5 ∣ T_ab 3 5 n)) ∧
      ∀ (S : Set ℕ), (∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ T_ab 3 5 n ∈ S)) →
      (∃ P : ℕ, 1 ≤ P ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, (n + P ∈ S ↔ n ∈ S)) →
        (∀ n : ℕ, 1 ≤ n → n ∈ S) ∨ (∀ n : ℕ, 1 ≤ n → n ∉ S) ∨
        (∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ 5 ∣ n)) ∨ (∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ ¬ 5 ∣ n))) := by
  refine ⟨fun a b ha3 ha_odd hb_odd hab S hInv u hu0 hu1 =>
      mixed_2a_mahler_functional_eq a b ha3 ha_odd hb_odd hab S hInv u hu0 hu1,
    mahlerOp31_inv_eq_mahlerOp3m1,
    collatz_conjecture_iff_invariant_const,
    fun a b ha3 ha_odd hb_odd hab S hInv =>
      eventually_periodic_basin_iff_dvd_b a b ha3 ha_odd hb_odd hab S hInv, ?_, ?_⟩
  · -- Proof of Corollary 2.1(i): `|b| = 1 ⇒ Q = 1 ⇒ S` is constant on `ℕ_+`.
    intro a b hab_case S hInv hEP
    have ⟨ha3, ha_odd, hb_odd, hab, hb1⟩ :
        3 ≤ a ∧ a % 2 = 1 ∧ Odd b ∧ 2 ≤ (a : ℤ) + b ∧ b.natAbs = 1 := by
      rcases hab_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by omega, rfl, ⟨0, by norm_num⟩, by omega, rfl⟩
      · exact ⟨by omega, rfl, ⟨-1, by norm_num⟩, by omega, rfl⟩
      · exact ⟨by omega, rfl, ⟨0, by norm_num⟩, by omega, rfl⟩
    obtain ⟨Q, hQ1, hQdvd, hQ_per, _⟩ :=
      (eventually_periodic_basin_iff_dvd_b a b ha3 ha_odd hb_odd hab S hInv).mp hEP
    rw [hb1, Nat.dvd_one] at hQdvd
    subst hQdvd
    have hconst : ∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ 1 ∈ S) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; rfl
        · exact (hQ_per k (by omega)).trans (ih (by omega))
    by_cases h1 : 1 ∈ S
    · exact Or.inl fun n hn => (hconst n hn).mpr h1
    · exact Or.inr fun n hn => fun h => h1 ((hconst n hn).mp h)
  · -- Proof of Corollary 2.1(ii): `(3, 5)` invariance of `5ℕ_+` + uniqueness!
    constructor
    · intro n _
      unfold T_ab
      by_cases he : n % 2 = 0
      · rw [ite_eq_left he]; omega
      · rw [ite_eq_right he]
        have h3n : ((3 : ℕ) : ℤ) * (n : ℤ) + 5 = ((3 * n + 5 : ℕ) : ℤ) := by push_cast; ring
        rw [h3n]
        have hnat : (((3 * n + 5 : ℕ) : ℤ) / 2).toNat = (3 * n + 5) / 2 := by
          exact_mod_cast Int.toNat_natCast ((3 * n + 5) / 2)
        rw [hnat]; omega
    · intro S hInv hEP
      obtain ⟨Q, hQ1, hQdvd, hQ_per, h2a⟩ :=
        (eventually_periodic_basin_iff_dvd_b 3 5 (by omega) rfl ⟨2, by norm_num⟩ (by omega) S hInv).mp hEP
      have hQ15 : Q = 1 ∨ Q = 5 := by
        have hle : Q ≤ 5 := Nat.le_of_dvd (by norm_num) hQdvd
        have hcases : Q = 1 ∨ Q = 2 ∨ Q = 3 ∨ Q = 4 ∨ Q = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hQdvd (by decide)
        · exact absurd hQdvd (by decide)
        · exact absurd hQdvd (by decide)
        · exact Or.inr rfl
      rcases hQ15 with rfl | rfl
      · have hconst : ∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ 1 ∈ S) := by
          intro n hn; induction n with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = 0
            · subst hk; rfl
            · exact (hQ_per k (by omega)).trans (ih (by omega))
        by_cases h1 : 1 ∈ S
        · exact Or.inl fun n hn => (hconst n hn).mpr h1
        · exact Or.inr (Or.inl fun n hn h => h1 ((hconst n hn).mp h))
      · -- `Q = 5`: `5`-periodic + `2 * n ∈ S ↔ n ∈ S` forces `{1, 2, 3, 4} mod 5` all equal!
        have h5_mul : ∀ m n : ℕ, 1 ≤ n → (n + m * 5 ∈ S ↔ n ∈ S) := by
          intro m; induction m with
          | zero => intro n _; simp
          | succ m ih =>
            intro n hn; rw [Nat.succ_mul, ← add_assoc]
            exact (hQ_per (n + m * 5) (by omega)).trans (ih n hn)
        have h21 : 2 ∈ S ↔ 1 ∈ S := (h2a 1 (by omega)).1
        have h41 : 4 ∈ S ↔ 1 ∈ S := ((h2a 2 (by omega)).1).trans h21
        have h31 : 3 ∈ S ↔ 1 ∈ S := by
          have h8 : 8 ∈ S ↔ 4 ∈ S := (h2a 4 (by omega)).1
          have h83 : 8 ∈ S ↔ 3 ∈ S := hQ_per 3 (by omega)
          exact h83.symm.trans (h8.trans h41)
        have hmod5 : ∀ n : ℕ, 1 ≤ n → (n ∈ S ↔ if 5 ∣ n then 5 ∈ S else 1 ∈ S) := by
          intro n hn
          by_cases hd5 : 5 ∣ n
          · rw [ite_eq_left hd5]
            have hdiv : n = 5 + (n / 5 - 1) * 5 := by omega
            conv_lhs => rw [hdiv]
            exact h5_mul (n / 5 - 1) 5 (by omega)
          · rw [ite_eq_right hd5]
            have hr_pos : 1 ≤ n % 5 := by omega
            have hr_lt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
            have hdiv : n = n % 5 + (n / 5) * 5 := by omega
            have h1 : n ∈ S ↔ n % 5 ∈ S := by
              conv_lhs => rw [hdiv]
              exact h5_mul (n / 5) (n % 5) hr_pos
            have h2 : n % 5 ∈ S ↔ 1 ∈ S := by
              have hcases : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
              rcases hcases with h | h | h | h
              · rw [h]
              · rw [h]; exact h21
              · rw [h]; exact h31
              · rw [h]; exact h41
            exact h1.trans h2
        by_cases h5 : 5 ∈ S <;> by_cases h1 : 1 ∈ S
        · exact Or.inl fun n hn => by rw [hmod5 n hn]; split_ifs <;> assumption
        · exact Or.inr (Or.inr (Or.inl fun n hn => by rw [hmod5 n hn]; split_ifs with hd <;> simp [hd, h5, h1]))
        · exact Or.inr (Or.inr (Or.inr fun n hn => by rw [hmod5 n hn]; split_ifs with hd <;> simp [hd, h5, h1]))
        · exact Or.inr (Or.inl fun n hn h => by rw [hmod5 n hn] at h; split_ifs at h <;> contradiction)

end Pillar3FMEAndContinent26

end Collatz.Wave275
