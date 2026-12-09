import Collatz.Theory.SymmetricPadeAndThreeVarDet
import Collatz.Theory.InterpolationDeterminantTwoLogs
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Int.Interval

/-!
# Theory Track T15: the three-logarithm zero estimate and an unconditional lower bound

T14 (`SymmetricPadeAndThreeVarDet`) reduced an effective lower bound for
`Λ = m log 2 + log e - k log 3 - log d` to one open hypothesis, `ThreeLogZeroEstimate`.
This file proves that hypothesis for a usable parameter range and closes the bound.

* Sections 1-3: bivariate polynomials over `ℚ`, resultants, and a planar zero estimate
  (`planar_zero_estimate`) by Bézout plus translation pair counting.
* Section 4: elimination of the multiplicative variable (`exists_eliminant`).
* Sections 5-6: the Collatz point set and the zero estimate (`zero_estimate_core`), under the
  non-degeneracy condition `NoSmallRelation k m (2 ν²)`.
* Section 7: the analytic budget in bit form (`budget_of_exponents`).
* Section 8: non-degeneracy from the two-logarithm measure (`noSmallRelation_of_form_bounded`).
* Section 9: `three_log_baker_unconditional` and its corollaries.

Main result: for `d, e ≤ 2^H`, `H ≥ 4`, `m < 2^n` and `m > 8192 · 450⁴⁰ · n¹²⁰ · H⁴¹`,
`|Λ| ≥ 2^(-42000000 n⁸ H³)`. The threshold on `m` is a real restriction: below it this file
proves nothing, and T14's `inhomogeneous_three_log_two_sided` remains the available bound.
-/

namespace Collatz.Theory.ThreeLogZeroEstimateAndBaker

open Polynomial Finset

local notation "𝔓" => Polynomial (Polynomial ℚ)

/-! ## Section 1: bivariate polynomials, translations and the inner degree -/

section Bivariate

/-- The degree of a bivariate polynomial in the inner variable. -/
noncomputable def degX (p : 𝔓) : ℕ := (Bivariate.swap p).natDegree

theorem coeff_coeff_swap (p : 𝔓) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h1 : m = j <;> by_cases h2 : n = i <;> simp [coeff_monomial, h1, h2]

theorem natDegree_coeff_le_degX (p : 𝔓) (i : ℕ) : (p.coeff i).natDegree ≤ degX p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hN, coeff_zero]

theorem degX_le_of_coeff {p : 𝔓} {a : ℕ} (h : ∀ i, (p.coeff i).natDegree ≤ a) : degX p ≤ a := by
  rw [degX, natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext i
  rw [coeff_coeff_swap, coeff_zero, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i) hN)]

theorem degX_mul {p q : 𝔓} (hp : p ≠ 0) (hq : q ≠ 0) : degX (p * q) = degX p + degX q := by
  rw [degX, map_mul, natDegree_mul
    ((map_ne_zero_iff _ (Bivariate.swap (R := ℚ)).injective).mpr hp)
    ((map_ne_zero_iff _ (Bivariate.swap (R := ℚ)).injective).mpr hq)]
  rfl

/-- Translation of the plane, as a ring automorphism of the bivariate polynomials. -/
noncomputable def shift (σ : ℚ × ℚ) : 𝔓 ≃+* 𝔓 :=
  (mapEquiv (algEquivAevalXAddC σ.1).toRingEquiv).trans (algEquivAevalXAddC (C σ.2)).toRingEquiv

theorem evalEval_shift (σ : ℚ × ℚ) (x y : ℚ) (p : 𝔓) :
    (shift σ p).evalEval x y = p.evalEval (x + σ.1) (y + σ.2) := by
  have h : (evalEvalRingHom x y).comp (shift σ : 𝔓 →+* 𝔓) =
      evalEvalRingHom (x + σ.1) (y + σ.2) := by
    apply ringHom_ext'
    · apply ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [shift]
    · simp [shift]
  exact DFunLike.congr_fun h p

theorem natDegree_shift (σ : ℚ × ℚ) (p : 𝔓) : (shift σ p).natDegree = p.natDegree := by
  have h : shift σ p = (p.map ((algEquivAevalXAddC σ.1).toRingEquiv : ℚ[X] →+* ℚ[X])).comp
      (X + C (C σ.2)) := by
    simp [shift, comp_eq_aeval]
  rw [h, natDegree_comp, natDegree_X_add_C, mul_one,
    natDegree_map_eq_of_injective (RingEquiv.injective _)]

theorem swap_shift (σ : ℚ × ℚ) (p : 𝔓) :
    Bivariate.swap (shift σ p) = shift σ.swap (Bivariate.swap p) := by
  have h : ((Bivariate.swap (R := ℚ) : 𝔓 ≃ₐ[ℚ] 𝔓) : 𝔓 →+* 𝔓).comp (shift σ : 𝔓 →+* 𝔓) =
      (shift σ.swap : 𝔓 →+* 𝔓).comp ((Bivariate.swap (R := ℚ) : 𝔓 ≃ₐ[ℚ] 𝔓) : 𝔓 →+* 𝔓) := by
    apply ringHom_ext'
    · apply ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [shift, Bivariate.swap_C]
    · simp [shift, Bivariate.swap_Y, Bivariate.swap_C_C]
  exact DFunLike.congr_fun h p

theorem degX_shift (σ : ℚ × ℚ) (p : 𝔓) : degX (shift σ p) = degX p := by
  rw [degX, swap_shift, natDegree_shift, degX]

theorem eval_eval_eq_evalEval (P : 𝔓) (h : ℚ[X]) (x : ℚ) :
    (P.eval h).eval x = P.evalEval x (h.eval x) := by
  have := hom_eval₂ P (RingHom.id ℚ[X]) (evalRingHom x) h
  simpa [eval₂_id, eval₂_evalRingHom] using this

end Bivariate

/-! ## Section 2: resultants of bivariate polynomials -/

section Resultant

theorem natDegree_resultant_le (f g : 𝔓) (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ a) (hg : ∀ i, (g.coeff i).natDegree ≤ b) :
    (resultant f g m n).natDegree ≤ m * b + n * a := by
  rw [resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hterm : (∏ i, sylvester f g m n (σ i) i).natDegree ≤ m * b + n * a := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin (m + n), (sylvester f g m n (σ i) i).natDegree
        ≤ ∑ i : Fin (m + n), Fin.addCases (fun _ : Fin m => b) (fun _ : Fin n => a) i := by
          refine Finset.sum_le_sum fun i _ => ?_
          induction i using Fin.addCases with
          | left j =>
            simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
            split_ifs
            · exact hg _
            · simp
          | right j =>
            simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
            split_ifs
            · exact hf _
            · simp
      _ = m * b + n * a := by rw [Fin.sum_univ_add]; simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hterm]

theorem resultant_eval_eq_zero {f g : 𝔓} (hm : f.natDegree ≠ 0) {x y : ℚ}
    (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) : (resultant f g).eval x = 0 := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hm)
  have := congrArg (evalEval x y) h
  simpa [evalEval_mul, evalEval_add, hf, hg, evalEval_C] using this.symm

theorem associated_of_resultant_eq_zero {f g : 𝔓} (hf : Irreducible f) (hg : Irreducible g)
    (hf' : f.natDegree ≠ 0) (h : resultant f g = 0) : Associated f g := by
  let K := FractionRing ℚ[X]
  have hinj : Function.Injective (algebraMap ℚ[X] K) := IsFractionRing.injective _ _
  have hfp : f.IsPrimitive := hf.isPrimitive hf'
  have hres : resultant (f.map (algebraMap ℚ[X] K)) (g.map (algebraMap ℚ[X] K)) = 0 := by
    show resultant (f.map (algebraMap ℚ[X] K)) (g.map (algebraMap ℚ[X] K))
      (f.map (algebraMap ℚ[X] K)).natDegree (g.map (algebraMap ℚ[X] K)).natDegree = 0
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, h, map_zero]
  have hirr : Irreducible (f.map (algebraMap ℚ[X] K)) :=
    (hfp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hdvd : f.map (algebraMap ℚ[X] K) ∣ g.map (algebraMap ℚ[X] K) :=
    hirr.dvd_iff_not_isCoprime.mpr (resultant_eq_zero_iff.mp hres).2
  exact hf.associated_of_dvd hg ((hfp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hdvd)

end Resultant

/-! ## Section 3: the planar zero estimate (Bézout plus translations) -/

section Planar

/-- An irreducible curve whose rational zeros are stable under a translation is a line in
the direction of that translation: all its rational zeros are collinear along `σ`. -/
theorem collinear_of_shift_invariant {P : 𝔓} (hP : Irreducible P) {σ : ℚ × ℚ}
    (hinv : ∀ x y, P.evalEval x y = 0 → P.evalEval (x + σ.1) (y + σ.2) = 0)
    {p q : ℚ × ℚ} (hp : P.evalEval p.1 p.2 = 0) (hq : P.evalEval q.1 q.2 = 0) :
    (q.1 - p.1) * σ.2 = (q.2 - p.2) * σ.1 := by
  have hn : ∀ n : ℕ, P.evalEval (p.1 + n * σ.1) (p.2 + n * σ.2) = 0 := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have := hinv _ _ ih
      convert this using 2 <;> push_cast <;> ring
  have hinjN : ∀ {c a : ℚ}, a ≠ 0 → Function.Injective fun n : ℕ => c + n * a := by
    intro c a ha m n hmn
    have : (m : ℚ) * a = n * a := add_left_cancel hmn
    exact_mod_cast mul_right_cancel₀ ha this
  by_cases h1 : σ.1 = 0
  · by_cases h2 : σ.2 = 0
    · rw [h1, h2, mul_zero, mul_zero]
    have hz : P.map (evalRingHom p.1) = 0 := by
      apply eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (hinjN (c := p.2) h2) fun n => ?_
      have := hn n
      rw [h1, mul_zero, add_zero] at this
      simpa only [Set.mem_ofPred_eq, IsRoot.def, eval_map, eval₂_evalRingHom] using this
    have hdvd : C (X - C p.1) ∣ P := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [dvd_iff_isRoot, IsRoot.def]
      have := congrArg (fun r => r.coeff i) hz
      simpa [coeff_map] using this
    obtain ⟨U, hU⟩ := hdvd
    have hunit : IsUnit U := (hP.isUnit_or_isUnit hU).resolve_left (by
      rw [isUnit_C]; exact not_isUnit_X_sub_C _)
    have hUq : U.evalEval q.1 q.2 ≠ 0 := (hunit.map (evalEvalRingHom q.1 q.2)).ne_zero
    rw [hU, evalEval_mul, evalEval_C] at hq
    have h0 : q.1 - p.1 = 0 := by simpa [hUq] using hq
    rw [h0, h1, zero_mul, mul_zero]
  · let h : ℚ[X] := C p.2 + C (σ.2 / σ.1) * (X - C p.1)
    have hroot : P.eval h = 0 := by
      apply eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (hinjN (c := p.1) h1) fun n => ?_
      have := hn n
      rw [Set.mem_ofPred_eq, IsRoot.def, eval_eval_eq_evalEval]
      convert this using 2
      simp only [h, eval_add, eval_mul, eval_sub, eval_C, eval_X]
      field_simp
      ring
    obtain ⟨U, hU⟩ := dvd_iff_isRoot.mpr hroot
    have hunit : IsUnit U := (hP.isUnit_or_isUnit hU).resolve_left (not_isUnit_X_sub_C _)
    have hUq : U.evalEval q.1 q.2 ≠ 0 := (hunit.map (evalEvalRingHom q.1 q.2)).ne_zero
    rw [hU, evalEval_mul, evalEval_sub, evalEval_X, evalEval_C] at hq
    have h0 : q.2 - eval q.1 h = 0 := by simpa [hUq] using hq
    simp only [h, eval_add, eval_mul, eval_sub, eval_C, eval_X] at h0
    have h3 : q.2 - p.2 = σ.2 / σ.1 * (q.1 - p.1) := by linarith
    rw [h3]
    field_simp

variable {S₀ Δ : Finset (ℚ × ℚ)} {lam Θ : ℕ}

/-- The number of points of a planar configuration on one irreducible curve. Either the
curve is a line along a difference vector (at most `lam` points), or it meets each of its
translates in at most `2 deg_X deg_Y` points and the pairs of points are counted by their
difference. -/
theorem card_zeros_irreducible {P : 𝔓} (hP : Irreducible P) {T : Finset (ℚ × ℚ)}
    (hinj : Set.InjOn Prod.fst (S₀ : Set (ℚ × ℚ)))
    (hΔ : ∀ p ∈ S₀, ∀ q ∈ S₀, p ≠ q → q - p ∈ Δ) (hΔc : Δ.card ≤ 2 * Θ ^ 2)
    (hline : ∀ p ∈ S₀, ∀ σ ∈ Δ,
      (S₀.filter fun q => (q.1 - p.1) * σ.2 = (q.2 - p.2) * σ.1).card ≤ lam)
    (hT : T ⊆ S₀) (hz : ∀ p ∈ T, P.evalEval p.1 p.2 = 0) :
    T.card ≤ (degX P + P.natDegree) * (lam + 1 + Θ) := by
  classical
  have hinjT : Set.InjOn Prod.fst (T : Set (ℚ × ℚ)) := hinj.mono (by exact_mod_cast hT)
  by_cases hb : P.natDegree = 0
  · have hPC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hb
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, C_0] at hPC
      exact hP.ne_zero hPC
    have hsub : T.image Prod.fst ⊆ (P.coeff 0).roots.toFinset := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hc0, IsRoot.def]
      have := hz p hp
      rwa [hPC, evalEval_C] at this
    calc T.card = (T.image Prod.fst).card := (card_image_of_injOn hinjT).symm
      _ ≤ (P.coeff 0).roots.toFinset.card := card_le_card hsub
      _ ≤ Multiset.card (P.coeff 0).roots := Multiset.toFinset_card_le _
      _ ≤ (P.coeff 0).natDegree := card_roots' _
      _ ≤ degX P := natDegree_coeff_le_degX P 0
      _ ≤ (degX P + P.natDegree) * (lam + 1 + Θ) := by
        rw [hb, add_zero]
        exact Nat.le_mul_of_pos_right _ (by omega)
  have hpos : 1 ≤ degX P + P.natDegree := by omega
  by_cases hres : ∃ σ ∈ Δ, resultant P (shift σ P) = 0
  · obtain ⟨σ, hσ, hr⟩ := hres
    have hirr : Irreducible (shift σ P) := (MulEquiv.irreducible_iff (shift σ)).mpr hP
    obtain ⟨u, hu⟩ := associated_of_resultant_eq_zero hP hirr hb hr
    have hinv : ∀ x y, P.evalEval x y = 0 → P.evalEval (x + σ.1) (y + σ.2) = 0 := by
      intro x y h
      rw [← evalEval_shift, ← hu, evalEval_mul, h, zero_mul]
    rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    calc T.card ≤ (S₀.filter fun q => (q.1 - p.1) * σ.2 = (q.2 - p.2) * σ.1).card :=
          card_le_card fun q hq => mem_filter.mpr
            ⟨hT hq, collinear_of_shift_invariant hP hinv (hz p hp) (hz q hq)⟩
      _ ≤ lam := hline p (hT hp) σ hσ
      _ ≤ (degX P + P.natDegree) * (lam + 1 + Θ) := by nlinarith
  · push Not at hres
    have hfib : ∀ σ ∈ Δ, (T.filter fun p => p + σ ∈ T).card ≤ 2 * (degX P * P.natDegree) := by
      intro σ hσ
      have hR0 := hres σ hσ
      have hdeg : (resultant P (shift σ P)).natDegree ≤
          P.natDegree * degX P + P.natDegree * degX P :=
        (natDegree_resultant_le P (shift σ P) P.natDegree (shift σ P).natDegree
          (degX P) (degX P) (natDegree_coeff_le_degX P)
          (fun i => (natDegree_coeff_le_degX _ i).trans (degX_shift σ P).le)).trans
          (by rw [natDegree_shift])
      have hsub : (T.filter fun p => p + σ ∈ T).image Prod.fst ⊆
          (resultant P (shift σ P)).roots.toFinset := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        rw [mem_filter] at hp
        rw [Multiset.mem_toFinset, mem_roots hR0, IsRoot.def]
        refine resultant_eval_eq_zero hb (hz p hp.1) ?_
        have h2 := hz _ hp.2
        rw [Prod.fst_add, Prod.snd_add] at h2
        rw [evalEval_shift]
        exact h2
      have hc1 : (T.filter fun p => p + σ ∈ T).card =
          ((T.filter fun p => p + σ ∈ T).image Prod.fst).card :=
        (card_image_of_injOn (hinjT.mono (coe_subset.mpr (filter_subset _ T)))).symm
      have hc2 := card_le_card hsub
      have hc3 := Multiset.toFinset_card_le (resultant P (shift σ P)).roots
      have hc4 := card_roots' (resultant P (shift σ P))
      have hc5 : P.natDegree * degX P = degX P * P.natDegree := mul_comm _ _
      omega
    have hpairs : T.card * T.card - T.card ≤ Δ.card * (2 * (degX P * P.natDegree)) := by
      rw [← offDiag_card]
      calc T.offDiag.card
          ≤ (Δ.sigma fun σ => T.filter fun p => p + σ ∈ T).card := by
            apply card_le_card_of_injOn
              (fun z : (ℚ × ℚ) × (ℚ × ℚ) => (⟨z.2 - z.1, z.1⟩ : Σ _ : ℚ × ℚ, ℚ × ℚ))
            · intro z hz'
              rw [mem_coe, mem_offDiag] at hz'
              rw [mem_coe, mem_sigma, mem_filter]
              exact ⟨hΔ _ (hT hz'.1) _ (hT hz'.2.1) hz'.2.2, hz'.1, by simpa using hz'.2.1⟩
            · intro z₁ _ z₂ _ he
              simp only [Sigma.mk.injEq, heq_eq_eq] at he
              obtain ⟨h1, h2⟩ := he
              rw [h2] at h1
              exact Prod.ext h2 (sub_left_injective h1)
        _ = ∑ σ ∈ Δ, (T.filter fun p => p + σ ∈ T).card := card_sigma _ _
        _ ≤ ∑ _σ ∈ Δ, 2 * (degX P * P.natDegree) := sum_le_sum hfib
        _ = Δ.card * (2 * (degX P * P.natDegree)) := by simp
    by_contra hcon
    push Not at hcon
    set n := T.card
    set a := degX P
    set b := P.natDegree
    have h1 : n * n ≤ Δ.card * (2 * (a * b)) + n := Nat.sub_le_iff_le_add.mp hpairs
    have h2 : Δ.card * (2 * (a * b)) ≤ (2 * Θ ^ 2) * (2 * (a * b)) :=
      Nat.mul_le_mul_right _ hΔc
    have h3 : (a + b) * Θ + 2 ≤ n := by nlinarith
    have h4 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    have h5 : (2 * Θ ^ 2) * (2 * (a * b)) ≤ ((a + b) * Θ) ^ 2 := by
      calc (2 * Θ ^ 2) * (2 * (a * b)) = Θ ^ 2 * (4 * (a * b)) := by ring
        _ ≤ Θ ^ 2 * (a + b) ^ 2 := Nat.mul_le_mul_left _ h4
        _ = _ := by ring
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h3
    have h6 : n * n ≤ ((a + b) * Θ) ^ 2 + n := by omega
    rw [hc] at h6
    generalize (a + b) * Θ = w at h6
    nlinarith [Nat.zero_le (w * c), Nat.zero_le (c * c)]

/-- **Planar zero estimate.** Let `S₀` be a finite set of rational points with distinct
first coordinates, whose differences lie in a set `Δ` of at most `2 Θ²` vectors, and such
that every line along a vector of `Δ` contains at most `lam` points of `S₀`. Then a nonzero
bivariate polynomial vanishes on at most `(deg_X + deg_Y) (lam + 1 + Θ)` points of `S₀`. -/
theorem planar_zero_estimate (D : 𝔓) (hD : D ≠ 0)
    (hinj : Set.InjOn Prod.fst (S₀ : Set (ℚ × ℚ)))
    (hΔ : ∀ p ∈ S₀, ∀ q ∈ S₀, p ≠ q → q - p ∈ Δ) (hΔc : Δ.card ≤ 2 * Θ ^ 2)
    (hline : ∀ p ∈ S₀, ∀ σ ∈ Δ,
      (S₀.filter fun q => (q.1 - p.1) * σ.2 = (q.2 - p.2) * σ.1).card ≤ lam)
    {T : Finset (ℚ × ℚ)} (hT : T ⊆ S₀) (hz : ∀ p ∈ T, D.evalEval p.1 p.2 = 0) :
    T.card ≤ (degX D + D.natDegree) * (lam + 1 + Θ) := by
  classical
  revert T
  induction D using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hD
  | h₂ x hx =>
    intro T _ hz
    have : T = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      exact (hx.map (evalEvalRingHom p.1 p.2)).ne_zero (hz p hp)
    simp [this]
  | h₃ a P ha hP ih =>
    intro T hT hz
    have hP0 : P ≠ 0 := hP.ne_zero
    have h1 := card_zeros_irreducible hP.irreducible hinj hΔ hΔc hline
      (T := T.filter fun p => P.evalEval p.1 p.2 = 0) ((filter_subset _ _).trans hT)
      (fun p hp => (mem_filter.mp hp).2)
    have h2 := ih ha (T := T.filter fun p => ¬ P.evalEval p.1 p.2 = 0)
      ((filter_subset _ _).trans hT) (fun p hp => by
        rw [mem_filter] at hp
        have := hz p hp.1
        rw [evalEval_mul] at this
        exact (mul_eq_zero.mp this).resolve_left hp.2)
    rw [← card_filter_add_card_filter_not (fun p => P.evalEval p.1 p.2 = 0),
      degX_mul hP0 ha, natDegree_mul hP0 ha]
    nlinarith

end Planar

/-! ## Section 4: eliminating the multiplicative variable -/

section Eliminant

theorem coeff_prod_of_natDegree_le_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (mem_insert_self a s))
        ((natDegree_prod_le _ _).trans (sum_le_sum fun i hi => h i (mem_insert_of_mem hi))),
      ih fun i hi => h i (mem_insert_of_mem hi)]

theorem det_natDegree_le {R : Type*} [CommRing R] {L : ℕ} (M : Matrix (Fin L) (Fin L) R[X])
    (n : Fin L → ℕ) (h : ∀ i j, (M i j).natDegree ≤ n j) : M.det.natDegree ≤ ∑ j, n j := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have h' : (∏ j, M (σ j) j).natDegree ≤ ∑ j, n j :=
    (natDegree_prod_le _ _).trans (sum_le_sum fun j _ => h _ j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, h']

theorem det_coeff_sum {R : Type*} [CommRing R] {L : ℕ} (M : Matrix (Fin L) (Fin L) R[X])
    (n : Fin L → ℕ) (h : ∀ i j, (M i j).natDegree ≤ n j) :
    M.det.coeff (∑ j, n j) = (Matrix.of fun i j => (M i j).coeff (n j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  have h' := coeff_prod_of_natDegree_le_sum univ (fun j => M (σ j) j) n fun j _ => h _ j
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp [hs, h', Matrix.of_apply]

/-- **Elimination of the multiplicative variable.** If the `F l` are not all zero, there
is a nonzero bivariate polynomial `D` of controlled bidegree vanishing at every planar
point `(x, y)` over which `∑ F l (x, y) Y ^ l` vanishes along a block of `L` consecutive
translates `(x + i, y, y₀ ^ i η)`. -/
theorem exists_eliminant {L : ℕ} (F : Fin L → 𝔓) (hF : ∃ l, F l ≠ 0) (y₀ : ℚ)
    (hy : Function.Injective fun i : Fin L => y₀ ^ (i : ℕ)) {A₀ B₀ : ℕ}
    (hA : ∀ l, degX (F l) ≤ A₀) (hB : ∀ l, (F l).natDegree ≤ B₀) :
    ∃ D : 𝔓, D ≠ 0 ∧ degX D ≤ L * A₀ ∧ D.natDegree ≤ L * B₀ ∧
      ∀ x y η : ℚ, η ≠ 0 →
        (∀ i : Fin L, ∑ l : Fin L,
          (F l).evalEval (x + (i : ℕ)) y * (y₀ ^ (i : ℕ) * η) ^ (l : ℕ) = 0) →
        D.evalEval x y = 0 := by
  classical
  obtain ⟨l₀, hl₀⟩ := hF
  let φ (i : Fin L) : ℚ[X] →+* ℚ[X] := (taylorAlgHom (((i : ℕ) : ℚ)) : ℚ[X] →ₐ[ℚ] ℚ[X])
  have hφ (i : Fin L) (c : ℚ[X]) : φ i c = taylor (((i : ℕ) : ℚ)) c := rfl
  let B (l : Fin L) : 𝔓 := if F l = 0 then 1 else F l
  have hB0 (l) : B l ≠ 0 := by simp only [B]; split_ifs <;> simp_all
  have hBA (l) : degX (B l) ≤ A₀ := by
    simp only [B]; split_ifs
    · simp [degX]
    · exact hA l
  have hBB (l) : (B l).natDegree ≤ B₀ := by
    simp only [B]; split_ifs
    · simp
    · exact hB l
  let M : Matrix (Fin L) (Fin L) 𝔓 :=
    Matrix.of fun i l => (B l).map (φ i) * C (C (y₀ ^ ((i : ℕ) * (l : ℕ))))
  let n (l : Fin L) : ℕ := (B l).natDegree
  have hdeg (i l) : (M i l).natDegree ≤ n l :=
    (natDegree_mul_C_le _ _).trans natDegree_map_le
  have htay (r : ℚ) (c : ℚ[X]) : (taylor r c).coeff c.natDegree = c.leadingCoeff := by
    have := leadingCoeff_taylor (r := r) (f := c)
    rwa [leadingCoeff, natDegree_taylor] at this
  let M' : Matrix (Fin L) (Fin L) ℚ[X] :=
    Matrix.of fun i l => taylor (((i : ℕ) : ℚ)) (B l).leadingCoeff * C (y₀ ^ ((i : ℕ) * (l : ℕ)))
  have hM' : (Matrix.of fun i l => (M i l).coeff (n l)) = M' := by
    ext i l : 1
    simp only [M, M', n, Matrix.of_apply, coeff_mul_C, coeff_map, hφ, coeff_natDegree]
  have hdeg' (i l) : (M' i l).natDegree ≤ (B l).leadingCoeff.natDegree :=
    (natDegree_mul_C_le _ _).trans (natDegree_taylor _ _).le
  have hM'det : M'.det ≠ 0 := by
    intro h0
    have hc := det_coeff_sum M' (fun l => (B l).leadingCoeff.natDegree) hdeg'
    rw [h0, coeff_zero] at hc
    have hmat : (Matrix.of fun i l => (M' i l).coeff (B l).leadingCoeff.natDegree) =
        Matrix.of fun i l => (B l).leadingCoeff.leadingCoeff *
          Matrix.vandermonde (fun i : Fin L => y₀ ^ (i : ℕ)) i l := by
      ext i l
      simp only [M', Matrix.of_apply, coeff_mul_C, htay, Matrix.vandermonde_apply, pow_mul]
    rw [hmat, Matrix.det_mul_row] at hc
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun l _ =>
      leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hB0 l)))
      (Matrix.det_vandermonde_ne_zero_iff.mpr hy) hc.symm
  have hDne : M.det ≠ 0 := by
    intro h0
    have hc := det_coeff_sum M n hdeg
    rw [h0, coeff_zero, hM'] at hc
    exact hM'det hc.symm
  refine ⟨M.det, hDne, ?_, ?_, ?_⟩
  · have hsw : Bivariate.swap M.det =
        (((Bivariate.swap (R := ℚ) : 𝔓 ≃ₐ[ℚ] 𝔓) : 𝔓 →+* 𝔓).mapMatrix M).det :=
      RingHom.map_det ((Bivariate.swap (R := ℚ) : 𝔓 ≃ₐ[ℚ] 𝔓) : 𝔓 →+* 𝔓) M
    rw [degX, hsw]
    refine (det_natDegree_le _ (fun _ => A₀) fun i l => ?_).trans (by simp)
    change degX (M i l) ≤ A₀
    refine degX_le_of_coeff fun k => ?_
    simp only [M, Matrix.of_apply, coeff_mul_C, coeff_map, hφ]
    exact (natDegree_mul_C_le _ _).trans ((natDegree_taylor _ _).le.trans
      ((natDegree_coeff_le_degX _ _).trans (hBA l)))
  · refine (det_natDegree_le M n hdeg).trans ?_
    calc ∑ l, n l ≤ ∑ _l : Fin L, B₀ := sum_le_sum fun l _ => hBB l
      _ = L * B₀ := by simp
  · intro x y η hη hvan
    let w (l : Fin L) : ℚ := if F l = 0 then 0 else η ^ (l : ℕ)
    have hw : w ≠ 0 := by
      intro he
      exact pow_ne_zero _ hη (by simpa [w, hl₀] using congrFun he l₀)
    have hmap : (M.det).evalEval x y = ((evalEvalRingHom x y).mapMatrix M).det :=
      RingHom.map_det (evalEvalRingHom x y) M
    rw [hmap]
    by_contra hne
    apply hw
    apply Matrix.eq_zero_of_mulVec_eq_zero hne
    ext i
    change ∑ l, (evalEvalRingHom x y).mapMatrix M i l * w l = 0
    rw [← hvan i]
    refine sum_congr rfl fun l _ => ?_
    have hev (G : 𝔓) : (G.map (φ i)).evalEval x y = G.evalEval (x + (i : ℕ)) y := by
      rw [← eval₂_evalRingHom, eval₂_map, ← eval₂_evalRingHom]
      congr 1
      ext c
      · simp
      · simp [hφ]
    by_cases h : F l = 0
    · simp [w, h]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
        coe_evalEvalRingHom, evalEval_mul, evalEval_C, eval_C, w, h, ite_false, B, mul_pow,
        pow_mul, hev]
      ring

end Eliminant

/-! ## Section 5: the Collatz lattice points in the plane -/

section CollatzPoints

/-- The non-degeneracy condition: no small integer relation `a k + b = c m`. -/
def NoSmallRelation (k m A : ℕ) : Prop :=
  ∀ a b c : ℤ, |a| ≤ A → |b| ≤ A → |c| ≤ A → a * k + b = c * m → a = 0 ∧ b = 0 ∧ c = 0

/-- The planar coordinates `(x, y) = (r + (k + m ν) s - ν t, s m - t)` of a lattice vector.
They satisfy `m x - (k + m ν) y = r m + t k`. -/
def ptZ (k m ν : ℕ) (w : ℤ × ℤ × ℤ) : ℚ × ℚ :=
  ((w.1 : ℚ) + ((k : ℚ) + m * ν) * w.2.1 - ν * w.2.2, (w.2.1 : ℚ) * m - w.2.2)

/-- The planar point of a lattice point of the box. -/
def pt (k m ν : ℕ) (z : ℕ × ℕ × ℕ) : ℚ × ℚ := ptZ k m ν ((z.1 : ℤ), (z.2.1 : ℤ), (z.2.2 : ℤ))

/-- The base box `[0, ν)³`. -/
def box (ν : ℕ) : Finset (ℕ × ℕ × ℕ) := range ν ×ˢ range ν ×ˢ range ν

/-- The box of differences. -/
def dbox (ν : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc (-(ν : ℤ)) ν ×ˢ Icc (-(ν : ℤ)) ν ×ˢ Icc (-(ν : ℤ)) ν

theorem mem_box {ν : ℕ} {z : ℕ × ℕ × ℕ} : z ∈ box ν ↔ z.1 < ν ∧ z.2.1 < ν ∧ z.2.2 < ν := by
  simp [box]

theorem card_box (ν : ℕ) : (box ν).card = ν ^ 3 := by
  simp [box]; ring

theorem card_dbox (ν : ℕ) : (dbox ν).card = (2 * ν + 1) ^ 3 := by
  have h : (Icc (-(ν : ℤ)) ν).card = 2 * ν + 1 := by
    rw [Int.card_Icc]; omega
  simp only [dbox, card_product, h]; ring

private theorem mixed_radix_inj {ν C r s t r' s' t' : ℤ} (hC : ν * ν ≤ C)
    (hr : 0 ≤ r) (hrν : r < ν) (ht : 0 ≤ t) (htν : t < ν)
    (hr' : 0 ≤ r') (hrν' : r' < ν) (ht' : 0 ≤ t') (htν' : t' < ν)
    (h : r + C * s - ν * t = r' + C * s' - ν * t') : r = r' ∧ s = s' ∧ t = t' := by
  have hν : 0 < ν := by linarith
  have hC0 : 0 ≤ C := le_trans (mul_self_nonneg ν) hC
  have hs : s = s' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : C ≤ C * (s' - s) := le_mul_of_one_le_right hC0 (by linarith)
      have h3 : ν * (t' - t) ≤ ν * (ν - 1) := mul_le_mul_of_nonneg_left (by linarith) hν.le
      nlinarith
    · have h2 : C ≤ C * (s - s') := le_mul_of_one_le_right hC0 (by linarith)
      have h3 : ν * (t - t') ≤ ν * (ν - 1) := mul_le_mul_of_nonneg_left (by linarith) hν.le
      nlinarith
  subst hs
  have htt : t = t' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : ν ≤ ν * (t' - t) := le_mul_of_one_le_right hν.le (by linarith)
      nlinarith
    · have h2 : ν ≤ ν * (t - t') := le_mul_of_one_le_right hν.le (by linarith)
      nlinarith
  subst htt
  exact ⟨by linarith, rfl, rfl⟩

theorem pt_fst_injOn {k m ν : ℕ} (hν : ν ≤ m) {z z' : ℕ × ℕ × ℕ} (hz : z ∈ box ν)
    (hz' : z' ∈ box ν) (h : (pt k m ν z).1 = (pt k m ν z').1) : z = z' := by
  rw [mem_box] at hz hz'
  have hC : (ν : ℤ) * ν ≤ (k : ℤ) + m * ν := by
    have : (ν : ℤ) * ν ≤ m * ν := mul_le_mul_of_nonneg_right (by exact_mod_cast hν) (by positivity)
    have : (0 : ℤ) ≤ k := by positivity
    linarith
  have h' : (z.1 : ℤ) + ((k : ℤ) + m * ν) * z.2.1 - ν * z.2.2 =
      z'.1 + ((k : ℤ) + m * ν) * z'.2.1 - ν * z'.2.2 := by
    simp only [pt, ptZ] at h
    exact_mod_cast h
  obtain ⟨h1, h2, h3⟩ := mixed_radix_inj hC (by positivity) (by exact_mod_cast hz.1)
    (by positivity) (by exact_mod_cast hz.2.2) (by positivity) (by exact_mod_cast hz'.1)
    (by positivity) (by exact_mod_cast hz'.2.2) h'
  exact Prod.ext (by exact_mod_cast h1) (Prod.ext (by exact_mod_cast h2) (by exact_mod_cast h3))

private theorem abs_cross_le {a b c d N : ℤ} (ha : |a| ≤ N) (hb : |b| ≤ N) (hc : |c| ≤ N)
    (hd : |d| ≤ N) : |a * b - c * d| ≤ 2 * N ^ 2 := by
  have hN : 0 ≤ N := (abs_nonneg a).trans ha
  calc |a * b - c * d| ≤ |a * b| + |c * d| := abs_sub _ _
    _ = |a| * |b| + |c| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ N * N + N * N := add_le_add (mul_le_mul ha hb (abs_nonneg _) hN)
        (mul_le_mul hc hd (abs_nonneg _) hN)
    _ = 2 * N ^ 2 := by ring

/-- Under the non-degeneracy condition, a line along a nonzero difference vector contains
at most `ν` points of the projected box. -/
theorem line_card_le {k m ν : ℕ} (hND : NoSmallRelation k m (2 * ν ^ 2))
    {z₀ : ℕ × ℕ × ℕ} (hz₀ : z₀ ∈ box ν) {δ : ℤ × ℤ × ℤ} (hδ : δ ∈ dbox ν) (hδ0 : δ ≠ 0) :
    (((box ν).image (pt k m ν)).filter fun q =>
      (q.1 - (pt k m ν z₀).1) * (ptZ k m ν δ).2 =
        (q.2 - (pt k m ν z₀).2) * (ptZ k m ν δ).1).card ≤ ν := by
  classical
  obtain ⟨δ₁, δ₂, δ₃⟩ := δ
  simp only [dbox, mem_product, mem_Icc] at hδ
  obtain ⟨hd1, hd2, hd3⟩ := hδ
  rw [mem_box] at hz₀
  let Z := (box ν).filter fun z : ℕ × ℕ × ℕ =>
    ((z.2.1 : ℤ) - z₀.2.1) * δ₃ - ((z.2.2 : ℤ) - z₀.2.2) * δ₂ = 0 ∧
    ((z.2.2 : ℤ) - z₀.2.2) * δ₁ - ((z.1 : ℤ) - z₀.1) * δ₃ = 0 ∧
    ((z.1 : ℤ) - z₀.1) * δ₂ - ((z.2.1 : ℤ) - z₀.2.1) * δ₁ = 0
  have hsub : (((box ν).image (pt k m ν)).filter fun q =>
      (q.1 - (pt k m ν z₀).1) * (ptZ k m ν (δ₁, δ₂, δ₃)).2 =
        (q.2 - (pt k m ν z₀).2) * (ptZ k m ν (δ₁, δ₂, δ₃)).1) ⊆ Z.image (pt k m ν) := by
    intro q hq
    rw [mem_filter, mem_image] at hq
    obtain ⟨⟨z, hz, rfl⟩, hcol⟩ := hq
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, ?_⟩, rfl⟩
    rw [mem_box] at hz
    have hrel : (((z.2.1 : ℤ) - z₀.2.1) * δ₃ - ((z.2.2 : ℤ) - z₀.2.2) * δ₂) * k +
        -(((z.2.2 : ℤ) - z₀.2.2) * δ₁ - ((z.1 : ℤ) - z₀.1) * δ₃) =
        (((z.1 : ℤ) - z₀.1) * δ₂ - ((z.2.1 : ℤ) - z₀.2.1) * δ₁) * m := by
      have hq : ((((((z.2.1 : ℤ) - z₀.2.1) * δ₃ - ((z.2.2 : ℤ) - z₀.2.2) * δ₂) * k +
        -(((z.2.2 : ℤ) - z₀.2.2) * δ₁ - ((z.1 : ℤ) - z₀.1) * δ₃) : ℤ) : ℚ)) =
        (((((z.1 : ℤ) - z₀.1) * δ₂ - ((z.2.1 : ℤ) - z₀.2.1) * δ₁) * m : ℤ) : ℚ) := by
        simp only [pt, ptZ] at hcol
        push_cast at hcol ⊢
        linear_combination (-1 : ℚ) * hcol
      exact_mod_cast hq
    have hbd (a a₀ : ℕ) (ha : a < ν) (ha₀ : a₀ < ν) : |(a : ℤ) - a₀| ≤ ν := by
      rw [abs_le]; constructor <;> omega
    have hν2 : ((2 * ν ^ 2 : ℕ) : ℤ) = 2 * (ν : ℤ) ^ 2 := by push_cast; ring
    obtain ⟨h1, h2, h3⟩ := hND _ _ _
      (hν2 ▸ abs_cross_le (hbd _ _ hz.2.1 hz₀.2.1) (abs_le.mpr hd3)
        (hbd _ _ hz.2.2 hz₀.2.2) (abs_le.mpr hd2))
      (by
        rw [hν2, abs_neg]
        exact abs_cross_le (hbd _ _ hz.2.2 hz₀.2.2) (abs_le.mpr hd1)
          (hbd _ _ hz.1 hz₀.1) (abs_le.mpr hd3))
      (hν2 ▸ abs_cross_le (hbd _ _ hz.1 hz₀.1) (abs_le.mpr hd2)
        (hbd _ _ hz.2.1 hz₀.2.1) (abs_le.mpr hd1)) hrel
    exact ⟨h1, neg_eq_zero.mp h2, h3⟩
  have hZ : Z.card ≤ ν := by
    have hne : δ₁ ≠ 0 ∨ δ₂ ≠ 0 ∨ δ₃ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hδ0 (by rw [hcon.1, hcon.2.1, hcon.2.2]; rfl)
    have hcancel {a b d : ℤ} (hd : d ≠ 0) (h : (a - b) * d = 0) : a = b :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hd)
    rcases hne with h | h | h
    · calc Z.card ≤ (range ν).card := by
            apply card_le_card_of_injOn (fun z => z.1)
            · intro z hz
              exact mem_range.mpr (mem_box.mp (mem_filter.mp hz).1).1
            · intro z hz z' hz' he
              obtain ⟨-, -, e2, e3⟩ := mem_filter.mp hz
              obtain ⟨-, -, e2', e3'⟩ := mem_filter.mp hz'
              have he' : (z.1 : ℤ) = z'.1 := by exact_mod_cast he
              have a1 : (z.2.2 : ℤ) = z'.2.2 := hcancel h (by
                rw [he'] at e2; linear_combination e2 - e2')
              have a2 : (z.2.1 : ℤ) = z'.2.1 := hcancel h (by
                rw [he'] at e3; linear_combination e3' - e3)
              exact Prod.ext he (Prod.ext (by exact_mod_cast a2) (by exact_mod_cast a1))
        _ = ν := card_range ν
    · calc Z.card ≤ (range ν).card := by
            apply card_le_card_of_injOn (fun z => z.2.1)
            · intro z hz
              exact mem_range.mpr (mem_box.mp (mem_filter.mp hz).1).2.1
            · intro z hz z' hz' he
              obtain ⟨-, e1, -, e3⟩ := mem_filter.mp hz
              obtain ⟨-, e1', -, e3'⟩ := mem_filter.mp hz'
              have he' : (z.2.1 : ℤ) = z'.2.1 := by exact_mod_cast he
              have a1 : (z.2.2 : ℤ) = z'.2.2 := hcancel h (by
                rw [he'] at e1; linear_combination e1' - e1)
              have a2 : (z.1 : ℤ) = z'.1 := hcancel h (by
                rw [he'] at e3; linear_combination e3 - e3')
              exact Prod.ext (by exact_mod_cast a2) (Prod.ext he (by exact_mod_cast a1))
        _ = ν := card_range ν
    · calc Z.card ≤ (range ν).card := by
            apply card_le_card_of_injOn (fun z => z.2.2)
            · intro z hz
              exact mem_range.mpr (mem_box.mp (mem_filter.mp hz).1).2.2
            · intro z hz z' hz' he
              obtain ⟨-, e1, e2, -⟩ := mem_filter.mp hz
              obtain ⟨-, e1', e2', -⟩ := mem_filter.mp hz'
              have he' : (z.2.2 : ℤ) = z'.2.2 := by exact_mod_cast he
              have a1 : (z.2.1 : ℤ) = z'.2.1 := hcancel h (by
                rw [he'] at e1; linear_combination e1 - e1')
              have a2 : (z.1 : ℤ) = z'.1 := hcancel h (by
                rw [he'] at e2; linear_combination e2' - e2)
              exact Prod.ext (by exact_mod_cast a2) (Prod.ext (by exact_mod_cast a1) he)
        _ = ν := card_range ν
  exact (card_le_card hsub).trans (card_image_le.trans hZ)

end CollatzPoints

/-! ## Section 6: the zero estimate on `𝔾ₐ² × 𝔾ₘ` for the Collatz lattice -/

section ZeroEstimate

private theorem coeff_zero_of_forall_eval {K : ℕ} (c : Fin K → ℚ)
    (h : ∀ u : ℚ, ∑ a, c a * u ^ (a : ℕ) = 0) (a : Fin K) : c a = 0 := by
  let p : ℚ[X] := ∑ a : Fin K, monomial (a : ℕ) (c a)
  have hp : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    have hall : {x | IsRoot p x} = Set.univ := by
      ext u
      simpa [p, eval_finsetSum, eval_monomial] using h u
    rw [hall]
    exact Set.infinite_univ
  simpa only [p, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj, sum_ite_eq', mem_univ,
    ite_true, coeff_zero] using congrArg (fun p : ℚ[X] => p.coeff (a : ℕ)) hp

private theorem coeff_zero_of_forall_eval₂ {K₁ K₂ : ℕ} (c : Fin K₁ → Fin K₂ → ℚ)
    (h : ∀ u v : ℚ, ∑ a, ∑ b, c a b * u ^ (a : ℕ) * v ^ (b : ℕ) = 0)
    (a : Fin K₁) (b : Fin K₂) : c a b = 0 := by
  have h1 (v : ℚ) (a : Fin K₁) : ∑ b, c a b * v ^ (b : ℕ) = 0 :=
    coeff_zero_of_forall_eval (fun a => ∑ b, c a b * v ^ (b : ℕ)) (fun u => by
      rw [← h u v]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun b _ => by ring) a
  exact coeff_zero_of_forall_eval (c a) (fun v => h1 v a) b

/-- **Zero estimate for the Collatz three-logarithm lattice.** Let `ν ≤ m` and suppose
there is no integer relation `a k + b = c m` with `|a|, |b|, |c| ≤ 2 ν²`. A polynomial
`∑ g(a, b, l) u^a v^b Y^l` of degree below `K₁`, `K₂`, `L` vanishing at all points
`(r m + t k, s m - t, α₁^r α₂^s α₃^t)` with `r ≤ R₁`, `s ≤ R₂`, `t ≤ R₃` is zero, as soon as
the box contains `[0, ν + L - 2] × [0, ν)²` and
`L (2 K₁ + K₂ - 3) (ν + 1 + Θ) < ν³` for some `Θ` with `(2 ν + 1)³ ≤ 2 Θ²`. -/
theorem zero_estimate_core {α₁ α₂ α₃ : ℚ} (hα₁ : 0 < α₁) (hα₁' : α₁ ≠ 1) (hα₂ : α₂ ≠ 0)
    (hα₃ : α₃ ≠ 0) {k m ν K₁ K₂ L R₁ R₂ R₃ Θ : ℕ} (hν : ν ≤ m)
    (hR₁ : ν + L ≤ R₁ + 2) (hR₂ : ν ≤ R₂ + 1) (hR₃ : ν ≤ R₃ + 1)
    (hΘ : (2 * ν + 1) ^ 3 ≤ 2 * Θ ^ 2)
    (hND : NoSmallRelation k m (2 * ν ^ 2))
    (hcount : L * ((K₁ - 1) + ((K₁ - 1) + (K₂ - 1))) * (ν + 1 + Θ) < ν ^ 3)
    (g : Fin K₁ × Fin K₂ × Fin L → ℚ)
    (hg : ∀ r s t : ℕ, r ≤ R₁ → s ≤ R₂ → t ≤ R₃ →
      ∑ i, g i * (((r : ℚ) * m + t * k) ^ (i.1 : ℕ) * ((s : ℚ) * m - t) ^ (i.2.1 : ℕ) *
        (α₁ ^ r * α₂ ^ s * α₃ ^ t) ^ (i.2.2 : ℕ)) = 0) : g = 0 := by
  classical
  by_contra hg0
  obtain ⟨⟨a₀, b₀, l₀⟩, hne⟩ : ∃ i, g i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg0 (funext hcon)
  have hν0 : 0 < ν := by
    rcases Nat.eq_zero_or_pos ν with h | h
    · rw [h] at hcount; simp at hcount
    · exact h
  have hm0 : (m : ℚ) ≠ 0 := by
    have : 0 < m := lt_of_lt_of_le hν0 hν
    positivity
  let c₁ : ℚ := (k : ℚ) + m * ν
  let lin : 𝔓 := C (C (m : ℚ) * X) - C (C c₁) * X
  let F (l : Fin L) : 𝔓 :=
    ∑ a : Fin K₁, ∑ b : Fin K₂, C (C (g (a, b, l))) * lin ^ (a : ℕ) * X ^ (b : ℕ)
  have hFev (l : Fin L) (x y : ℚ) : (F l).evalEval x y =
      ∑ a : Fin K₁, ∑ b : Fin K₂, g (a, b, l) * (m * x - c₁ * y) ^ (a : ℕ) * y ^ (b : ℕ) := by
    simp only [F, lin, evalEval_finsetSum, evalEval_mul, evalEval_pow, evalEval_sub, evalEval_C,
      evalEval_X, eval_mul, eval_C, eval_X]
  have hF : F l₀ ≠ 0 := by
    intro h0
    apply hne
    refine coeff_zero_of_forall_eval₂ (fun a b => g (a, b, l₀)) (fun u v => ?_) a₀ b₀
    have h1 := hFev l₀ ((u + c₁ * v) / m) v
    have e : (m : ℚ) * ((u + c₁ * v) / m) - c₁ * v = u := by field_simp; ring
    rw [h0, evalEval_zero, e] at h1
    exact h1.symm
  have hlin : lin.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hB (l : Fin L) : (F l).natDegree ≤ (K₁ - 1) + (K₂ - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    have h1 : (C (C (g (a, b, l))) * lin ^ (a : ℕ)).natDegree ≤ (a : ℕ) :=
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ hlin).trans (by simp))
    have h2 := natDegree_mul_le_of_le h1 (natDegree_X_pow_le (R := ℚ[X]) (b : ℕ))
    have := a.isLt
    have := b.isLt
    omega
  have hslin : (Bivariate.swap lin).natDegree ≤ 1 := by
    have e : Bivariate.swap lin = C (C (m : ℚ)) * X - C (C c₁) * C X := by
      simp [lin, Bivariate.swap_C, Bivariate.swap_Y]
    rw [e]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (by rw [← C_mul, natDegree_C]; exact Nat.zero_le _))
  have hA (l : Fin L) : degX (F l) ≤ K₁ - 1 := by
    have e : Bivariate.swap (F l) = ∑ a : Fin K₁, ∑ b : Fin K₂,
        C (C (g (a, b, l))) * Bivariate.swap lin ^ (a : ℕ) * C (X ^ (b : ℕ)) := by
      simp only [F, map_sum, map_mul, map_pow, Bivariate.swap_C_C, Bivariate.swap_Y]
    rw [degX, e]
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    have h1 : (C (C (g (a, b, l))) * Bivariate.swap lin ^ (a : ℕ)).natDegree ≤ (a : ℕ) :=
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ hslin).trans (by simp))
    have h2 := (natDegree_mul_C_le (C (C (g (a, b, l))) * Bivariate.swap lin ^ (a : ℕ))
      (X ^ (b : ℕ))).trans h1
    have := a.isLt
    omega
  obtain ⟨D, hD, hDA, hDB, hDvan⟩ := exists_eliminant F ⟨l₀, hF⟩ α₁
    (fun i j h => Fin.ext (pow_right_injective₀ hα₁ hα₁' h)) hA hB
  let S₀ := (box ν).image (pt k m ν)
  let Δ := ((dbox ν).erase 0).image (ptZ k m ν)
  have hptinj : Set.InjOn (pt k m ν) (box ν : Set (ℕ × ℕ × ℕ)) := fun z hz z' hz' h =>
    pt_fst_injOn hν hz hz' (congrArg Prod.fst h)
  have hcard : S₀.card = ν ^ 3 := by rw [card_image_of_injOn hptinj, card_box]
  have hinj : Set.InjOn Prod.fst (S₀ : Set (ℚ × ℚ)) := by
    intro p hp q hq h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hp)
    obtain ⟨z', hz', rfl⟩ := mem_image.mp (mem_coe.mp hq)
    rw [pt_fst_injOn hν hz hz' h]
  have hz : ∀ p ∈ S₀, D.evalEval p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨⟨r, s, t⟩, hz', rfl⟩ := mem_image.mp hp
    have hz : r < ν ∧ s < ν ∧ t < ν := mem_box.mp hz'
    refine hDvan _ _ (α₁ ^ r * α₂ ^ s * α₃ ^ t)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα₁.ne') (pow_ne_zero _ hα₂)) (pow_ne_zero _ hα₃))
      fun i => ?_
    have hi := i.isLt
    have h0 := hg (r + i) s t (by omega) (by omega) (by omega)
    have e1 : (m : ℚ) * ((pt k m ν (r, s, t)).1 + ((i : ℕ) : ℚ)) - c₁ * (pt k m ν (r, s, t)).2 =
        ((r + (i : ℕ) : ℕ) : ℚ) * m + t * k := by
      simp only [pt, ptZ, c₁]; push_cast; ring
    have e2 : (pt k m ν (r, s, t)).2 = (s : ℚ) * m - t := by simp [pt, ptZ]
    have e3 : α₁ ^ (i : ℕ) * (α₁ ^ r * α₂ ^ s * α₃ ^ t) = α₁ ^ (r + (i : ℕ)) * α₂ ^ s * α₃ ^ t := by
      rw [pow_add]; ring
    rw [← h0, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hFev, e1, e2, e3, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
  have hΔ : ∀ p ∈ S₀, ∀ q ∈ S₀, p ≠ q → q - p ∈ Δ := by
    intro p hp q hq hpq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hq
    rw [mem_box] at hz hz'
    refine mem_image.mpr ⟨((z'.1 : ℤ) - z.1, (z'.2.1 : ℤ) - z.2.1, (z'.2.2 : ℤ) - z.2.2),
      mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
    · intro h0
      apply hpq
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg (fun w : ℤ × ℤ × ℤ => w.2.1) h0
      have h3 := congrArg (fun w : ℤ × ℤ × ℤ => w.2.2) h0
      simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
      have : z = z' := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
      rw [this]
    · simp only [dbox, mem_product, mem_Icc]
      omega
    · ext <;> simp [pt, ptZ] <;> ring
  have hΔc : Δ.card ≤ 2 * Θ ^ 2 :=
    card_image_le.trans ((card_erase_le.trans (card_dbox ν).le).trans hΘ)
  have hline : ∀ p ∈ S₀, ∀ σ ∈ Δ,
      (S₀.filter fun q => (q.1 - p.1) * σ.2 = (q.2 - p.2) * σ.1).card ≤ ν := by
    intro p hp σ hσ
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp hp
    obtain ⟨δ, hδ, rfl⟩ := mem_image.mp hσ
    rw [mem_erase] at hδ
    exact line_card_le hND hz₀ hδ.2 hδ.1
  have h1 := planar_zero_estimate D hD hinj hΔ hΔc hline (T := S₀) subset_rfl hz
  have h2 : (degX D + D.natDegree) * (ν + 1 + Θ) ≤
      L * ((K₁ - 1) + ((K₁ - 1) + (K₂ - 1))) * (ν + 1 + Θ) :=
    Nat.mul_le_mul_right _ (by rw [mul_add]; exact add_le_add hDA hDB)
  omega

end ZeroEstimate

/-! ## Section 7: the Schwarz exponent and the analytic budget -/

section Budget

open Collatz.Theory.SymmetricPadeAndThreeVarDet

private theorem two_mul_choose_two (T : ℕ) : 2 * (T + 1).choose 2 = T * (T + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (T + 1) T]
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self T)

private theorem six_mul_sum_choose (W : ℕ) :
    6 * ∑ T ∈ Icc 1 W, (T + 1).choose 2 = W * (W + 1) * (W + 2) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    have := two_mul_choose_two (W + 1)
    nlinarith

/-- For `W² = 2 N` the two-variable Schwarz exponent is at least `N (2 W - 6) / 3`. -/
theorem schwarzExponent₂_ge {N W : ℕ} (h : W ^ 2 = 2 * N) :
    N * (2 * W - 6) ≤ 3 * schwarzExponent₂ N W := by
  have h1 : W * N ≤ schwarzExponent₂ N W + ∑ T ∈ Icc 1 W, (T + 1).choose 2 := by
    rw [schwarzExponent₂, ← sum_add_distrib]
    calc W * N = ∑ _T ∈ Icc 1 W, N := by simp
      _ ≤ _ := sum_le_sum fun T _ => by omega
  have h2 := six_mul_sum_choose W
  rcases Nat.lt_or_ge W 3 with h3 | h3
  · have h0 : 2 * W - 6 = 0 := by omega
    simp [h0]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h3
    have h0 : 2 * (3 + c) - 6 = 2 * c := by omega
    have h4 : (9 + c) * (3 + c) ^ 2 = (9 + c) * (2 * N) := by rw [h]
    rw [h0]
    nlinarith

/-- The analytic budget of T14 in exponent form: with `q = 1/8`, row majorant `B ≤ 2^E₁`,
Liouville factor `D ≤ 2^E₂`, `N ≤ 2^n` and Schwarz gain `N w ≤ 3 schwarzExponent₂ N W`,
the budget holds as soon as `n + E₁ + E₂ < w`. -/
theorem budget_of_exponents {N W n E₁ E₂ w : ℕ} (hN : 0 < N) (hNn : N ≤ 2 ^ n)
    (hSE : N * w ≤ 3 * schwarzExponent₂ N W) (hlt : n + E₁ + E₂ < w) {B D : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ 2 ^ E₁) (hD0 : 0 ≤ D) (hD : D ≤ 2 ^ E₂) :
    (N.factorial : ℝ) * (1 / 8) ^ schwarzExponent₂ N W * B ^ N * D ^ N < 1 := by
  have h1 : (N.factorial : ℝ) ≤ (2 ^ n) ^ N := by
    have : N.factorial ≤ (2 ^ n) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left hNn N)
    exact_mod_cast this
  have h2 : ((1 : ℝ) / 8) ^ schwarzExponent₂ N W ≤ ((1 / 2 : ℝ) ^ w) ^ N := by
    rw [show ((1 : ℝ) / 8) = (1 / 2) ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm w N]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hSE
  have h3 : B ^ N ≤ (2 ^ E₁) ^ N := pow_le_pow_left₀ hB0 hB N
  have h4 : D ^ N ≤ (2 ^ E₂) ^ N := pow_le_pow_left₀ hD0 hD N
  have hbase : (2 : ℝ) ^ n * (1 / 2) ^ w * 2 ^ E₁ * 2 ^ E₂ ≤ 1 / 2 := by
    have hw : (0 : ℝ) < 2 ^ w := by positivity
    have h5 : (2 : ℝ) ^ (n + E₁ + E₂) * 2 ≤ 2 ^ w := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hlt
    rw [show (2 : ℝ) ^ n * (1 / 2) ^ w * 2 ^ E₁ * 2 ^ E₂ = 2 ^ (n + E₁ + E₂) / 2 ^ w by
      rw [pow_add, pow_add, one_div, inv_pow]; field_simp]
    rw [div_le_div_iff₀ hw two_pos]
    linarith
  calc (N.factorial : ℝ) * (1 / 8) ^ schwarzExponent₂ N W * B ^ N * D ^ N
      ≤ (2 ^ n) ^ N * ((1 / 2 : ℝ) ^ w) ^ N * (2 ^ E₁) ^ N * (2 ^ E₂) ^ N :=
        mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (pow_nonneg hB0 N) (by positivity)) h4 (pow_nonneg hD0 N) (by positivity)
    _ = ((2 : ℝ) ^ n * (1 / 2) ^ w * 2 ^ E₁ * 2 ^ E₂) ^ N := by rw [mul_pow, mul_pow, mul_pow]
    _ ≤ (1 / 2) ^ N := pow_le_pow_left₀ (by positivity) hbase N
    _ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hN.ne'

end Budget

/-! ## Section 8: non-degeneracy from the two-logarithm measure -/

section NonDegenerate

open Collatz.Theory.SymmetricPadeAndThreeVarDet

private theorem two_log_int_lower {A : ℕ} {a c : ℤ} (ha : a ≠ 0) (hcA : |c| ≤ A)
    (hA : 1 ≤ A) :
    1 / (4 * (A : ℝ) ^ 9) ≤ |(a : ℝ) * Real.log 2 - c * Real.log 3| := by
  wlog hpos : 0 < a generalizing a c
  · have h := this (a := -a) (c := -c) (neg_ne_zero.mpr ha) (by simpa using hcA) (by omega)
    rwa [show ((-a : ℤ) : ℝ) * Real.log 2 - ((-c : ℤ) : ℝ) * Real.log 3 =
      -((a : ℝ) * Real.log 2 - c * Real.log 3) by push_cast; ring, abs_neg] at h
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA9 : (1 : ℝ) ≤ (A : ℝ) ^ 9 := one_le_pow₀ hA'
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hsmall : 1 / (4 * (A : ℝ) ^ 9) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rcases le_or_gt c 0 with hc | hc
  · have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hpos
    have hc0 : (c : ℝ) ≤ 0 := by exact_mod_cast hc
    have h4 : Real.log 2 ≤ (a : ℝ) * Real.log 2 - c * Real.log 3 := by nlinarith
    exact hsmall.trans (hl2.trans (h4.trans (le_abs_self _)))
  · obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
    have hK : 0 < K := by exact_mod_cast hc
    have h := two_log_power_bound_889 S K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hKA : (K : ℝ) ≤ A := by
      have : (K : ℤ) ≤ A := (le_abs_self _).trans hcA
      exact_mod_cast this
    have h9 : (K : ℝ) ^ (889 / 100 : ℝ) ≤ (A : ℝ) ^ 9 := by
      calc (K : ℝ) ^ (889 / 100 : ℝ) ≤ (K : ℝ) ^ ((9 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
        _ = (K : ℝ) ^ 9 := Real.rpow_natCast _ _
        _ ≤ (A : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hKA 9
    have h43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      norm_num at this
      linarith
    have hKpos : (0 : ℝ) < (K : ℝ) ^ (889 / 100 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    calc 1 / (4 * (A : ℝ) ^ 9) = (1 / 4) / (A : ℝ) ^ 9 := by rw [div_div]
      _ ≤ Real.log (4 / 3) / (K : ℝ) ^ (889 / 100 : ℝ) :=
        div_le_div₀ (by linarith) h43 hKpos h9
      _ ≤ _ := by simpa using h

/-- **Non-degeneracy.** If `|m log 2 - k log 3| < H + 1` and `m > 4 A¹⁰ (H + 3)`, there is no
integer relation `a k + b = c m` with `|a|, |b|, |c| ≤ A`. The proof uses the unconditional
two-logarithm measure `|S log 2 - K log 3| ≥ log (4/3) / K^8.89` of T14. -/
theorem noSmallRelation_of_form_bounded {k m A H : ℕ} (hA : 1 ≤ A)
    (hm : 4 * A ^ 10 * (H + 3) < m)
    (hform : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1) : NoSmallRelation k m A := by
  intro a b c ha hb hc hrel
  by_contra hne
  have hA10 : A ≤ A ^ 10 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 10 := Nat.pow_le_pow_right hA (by norm_num)
  have hmA : A < m := by nlinarith
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, zero_add] at hrel
    by_cases hc0 : c = 0
    · subst hc0
      simp only [zero_mul] at hrel
      exact hne ⟨rfl, hrel, rfl⟩
    · have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
      have h2 : |b| = |c| * m := by rw [hrel, abs_mul, Nat.abs_cast]
      have h3 : (m : ℤ) ≤ |b| := by rw [h2]; nlinarith
      have h4 : (A : ℤ) < m := by exact_mod_cast hmA
      linarith
  · have h1 := two_log_int_lower (c := c) ha0 hc hA
    have hr : (a : ℝ) * k + b = c * m := by exact_mod_cast hrel
    have hid : (m : ℝ) * ((a : ℝ) * Real.log 2 - c * Real.log 3) =
        a * ((m : ℝ) * Real.log 2 - k * Real.log 3) - b * Real.log 3 := by
      linear_combination Real.log 3 * hr
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have h3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have haA : |(a : ℝ)| ≤ A := by exact_mod_cast ha
    have hbA : |(b : ℝ)| ≤ A := by exact_mod_cast hb
    have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h5 : (m : ℝ) * |(a : ℝ) * Real.log 2 - c * Real.log 3| ≤ A * (H + 3) := by
      rw [← abs_of_nonneg hm0, ← abs_mul, hid]
      calc |(a : ℝ) * ((m : ℝ) * Real.log 2 - k * Real.log 3) - b * Real.log 3|
          ≤ |(a : ℝ) * ((m : ℝ) * Real.log 2 - k * Real.log 3)| + |(b : ℝ) * Real.log 3| :=
            abs_sub _ _
        _ = |(a : ℝ)| * |(m : ℝ) * Real.log 2 - k * Real.log 3| + |(b : ℝ)| * Real.log 3 := by
            rw [abs_mul, abs_mul, abs_of_nonneg h3']
        _ ≤ A * (H + 1) + A * 2 :=
            add_le_add (mul_le_mul haA hform.le (abs_nonneg _) hA0.le)
              (mul_le_mul hbA h3 h3' hA0.le)
        _ = A * (H + 3) := by ring
    have hA9 : (0 : ℝ) < 4 * (A : ℝ) ^ 9 := by positivity
    have h6 : (m : ℝ) / (4 * (A : ℝ) ^ 9) ≤ A * (H + 3) := by
      refine le_trans ?_ h5
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left h1 hm0
    rw [div_le_iff₀ hA9] at h6
    have h7 : (m : ℝ) ≤ ((4 * A ^ 10 * (H + 3) : ℕ) : ℝ) := by
      push_cast
      linarith
    have h8 : m ≤ 4 * A ^ 10 * (H + 3) := by exact_mod_cast h7
    omega

end NonDegenerate

/-! ## Section 9: the unconditional three-logarithm lower bound -/

section Main

open Collatz.Theory.SymmetricPadeAndThreeVarDet

private theorem mono_le {c C a A b B n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) (hc : c ≤ C)
    (ha : a ≤ A) (hb : b ≤ B) : c * n ^ a * H ^ b ≤ C * n ^ A * H ^ B :=
  Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_right hn ha)) (Nat.pow_le_pow_right hH hb)

private theorem arith_count {n H K₀ L ρ : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hK : K₀ = 7000000 * n ^ 7 * H ^ 3) (hL : L = 2 * n ^ 2) (hρ : ρ = 450 * n ^ 3 * H) :
    L * ((K₀ - 1) + ((K₀ - 1) + (K₀ - 1))) * (ρ ^ 2 + 1 + (2 * ρ ^ 3 + 2 * ρ)) <
      (ρ ^ 2) ^ 3 := by
  have h0 : K₀ - 1 ≤ K₀ := Nat.sub_le _ _
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (add_le_add h0 (add_le_add h0 h0)))) ?_
  subst hK hL hρ
  have e1 : 1 * n ^ 15 * H ^ 5 ≤ 1 * n ^ 18 * H ^ 6 :=
    mono_le hn hH le_rfl (by norm_num) (by norm_num)
  have e2 : 1 * n ^ 12 * H ^ 4 ≤ 1 * n ^ 18 * H ^ 6 :=
    mono_le hn hH le_rfl (by norm_num) (by norm_num)
  have e3 : 1 * n ^ 9 * H ^ 3 ≤ 1 * n ^ 18 * H ^ 6 :=
    mono_le hn hH le_rfl (by norm_num) (by norm_num)
  have e4 : 0 < n ^ 18 * H ^ 6 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  nlinarith

private theorem arith_theta {ρ : ℕ} (hρ : 1 ≤ ρ) :
    (2 * ρ ^ 2 + 1) ^ 3 ≤ 2 * (2 * ρ ^ 3 + 2 * ρ) ^ 2 := by
  have h2 : 1 ≤ ρ ^ 2 := Nat.one_le_pow _ _ hρ
  have h4 : 1 ≤ ρ ^ 4 := Nat.one_le_pow _ _ hρ
  nlinarith

private theorem arith_budget {n H K₀' L ν Rs R₂ : ℕ} (hn : 200 ≤ n) (hH : 1 ≤ H)
    (hK : K₀' = 3500000 * n ^ 7 * H ^ 3) (hL : L = 2 * n ^ 2)
    (hν : ν = (450 * n ^ 3 * H) ^ 2) (hRs : Rs ≤ 2 * ν + L) (hR₂ : R₂ ≤ ν) :
    n + (1 + (5 * n + 12) * K₀' + 3 * (4 * L * H * Rs)) + H * R₂ * L <
      2 * (2 * n * (2 * K₀')) - 6 := by
  have b1 : 4 * L * H * Rs ≤ 4 * L * H * (2 * ν + L) := Nat.mul_le_mul_left _ hRs
  have b2 : H * R₂ * L ≤ H * ν * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR₂)
  apply Nat.lt_sub_of_add_lt
  have key : n + (1 + (5 * n + 12) * K₀' + 3 * (4 * L * H * (2 * ν + L))) + H * ν * L + 6 <
      2 * (2 * n * (2 * K₀')) := by
    subst hK hL hν
    have hn1 : 1 ≤ n := by omega
    have f1 : 200 * (n ^ 7 * H ^ 3) ≤ n ^ 8 * H ^ 3 := by
      calc 200 * (n ^ 7 * H ^ 3) ≤ n * (n ^ 7 * H ^ 3) := Nat.mul_le_mul_right _ hn
        _ = n ^ 8 * H ^ 3 := by ring
    have f2 : 1 * n ^ 4 * H ^ 1 ≤ 1 * n ^ 7 * H ^ 3 :=
      mono_le hn1 hH le_rfl (by norm_num) (by norm_num)
    have f3 : 1 * n ^ 1 * H ^ 0 ≤ 1 * n ^ 7 * H ^ 3 :=
      mono_le hn1 hH le_rfl (by norm_num) (by norm_num)
    have f4 : 0 < n ^ 7 * H ^ 3 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    nlinarith
  linarith

private theorem thr_facts {m n H K₀ L ρ : ℕ} (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 < m)
    (hK : K₀ = 7000000 * n ^ 7 * H ^ 3) (hL : L = 2 * n ^ 2) (hρ : ρ = 450 * n ^ 3 * H) :
    200 ≤ n ∧ 450 ≤ ρ ∧ 2 ≤ L ∧ 0 < K₀ ∧ L ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ m ∧ (3 * ρ ^ 2) ^ 4 ≤ m ∧
      K₀ * (K₀ * L) ≤ 2 ^ n ∧ 2 * L * ρ ^ 2 ≤ m ∧
      4 * (2 * (ρ ^ 2) ^ 2) ^ 10 * (H + 3) < m ∧ 3 * (H + 1) ≤ m := by
  have hH1 : 1 ≤ H := by omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero, Nat.lt_one_iff] at hmn
    omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hthr1 : 2 ^ 200 ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 := by
    calc 2 ^ 200 ≤ 8192 * 450 ^ 40 * n ^ 0 * H ^ 0 := by norm_num
      _ ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 :=
        mono_le hn1 hH1 le_rfl (by norm_num) (by norm_num)
  have hn200 : 200 ≤ n := by
    by_contra hcon
    have h1 : (2 : ℕ) ^ n ≤ 2 ^ 200 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact absurd (lt_of_le_of_lt (hthr1.trans hthr.le) hmn) (not_lt.mpr h1)
  have hν_eq : ρ ^ 2 = 450 ^ 2 * n ^ 6 * H ^ 2 := by rw [hρ]; ring
  refine ⟨hn200, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ]
    calc 450 = 450 * 1 * 1 := by norm_num
      _ ≤ 450 * n ^ 3 * H := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hn1)) hH1
  · rw [hL]
    have := Nat.one_le_pow 2 n hn1
    omega
  · rw [hK]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (pow_pos (by omega) _)
  · rw [hL, hν_eq]
    calc 2 * n ^ 2 = 2 * n ^ 2 * H ^ 0 := by ring
      _ ≤ 450 ^ 2 * n ^ 6 * H ^ 2 := mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
  · have h1 : ρ ^ 2 ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 := by
      rw [hν_eq]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans hthr.le
  · have h2 : (3 * ρ ^ 2) ^ 4 ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 := by
      rw [show (3 * ρ ^ 2) ^ 4 = 81 * 450 ^ 8 * n ^ 24 * H ^ 8 by rw [hρ]; ring]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact h2.trans hthr.le
  · have h1 : K₀ * (K₀ * L) ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 := by
      rw [show K₀ * (K₀ * L) = 2 * 7000000 ^ 2 * n ^ 16 * H ^ 6 by rw [hK, hL]; ring]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact (h1.trans hthr.le).trans hmn.le
  · have h2 : 2 * L * ρ ^ 2 ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 := by
      rw [show 2 * L * ρ ^ 2 = 4 * 450 ^ 2 * n ^ 8 * H ^ 2 by rw [hL, hρ]; ring]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact h2.trans hthr.le
  · have h1 : 4 * (2 * (ρ ^ 2) ^ 2) ^ 10 * (H + 3) ≤ 4 * (2 * (ρ ^ 2) ^ 2) ^ 10 * (2 * H) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 4 * (2 * (ρ ^ 2) ^ 2) ^ 10 * (2 * H) = 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 := by
      rw [hρ]; ring
    exact lt_of_le_of_lt (h1.trans h2.le) hthr
  · have h2 : 6 * H ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 := by
      calc 6 * H = 6 * n ^ 0 * H ^ 1 := by ring
        _ ≤ _ := mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    omega

private theorem form_facts {d e k m H : ℕ} (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H)
    (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (t6 : 3 * (H + 1) ≤ m)
    (hsmall : |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| < 1) :
    |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1 ∧ k ≤ m ∧
      Real.log 3 + |Real.log ((e : ℝ) / d)| ≤ H := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  have hlog_le (x : ℕ) (hx0 : 0 < x) (hx : x ≤ 2 ^ H) :
      0 ≤ Real.log x ∧ Real.log x ≤ H * Real.log 2 := by
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx0
    refine ⟨Real.log_nonneg h1, ?_⟩
    have h2 : (x : ℝ) ≤ 2 ^ H := by exact_mod_cast hx
    calc Real.log x ≤ Real.log (2 ^ H) := Real.log_le_log (by linarith) h2
      _ = H * Real.log 2 := by rw [Real.log_pow]
  obtain ⟨hd0, hdl⟩ := hlog_le d hd hdH
  obtain ⟨he0, hel⟩ := hlog_le e he heH
  have hHR : (4 : ℝ) ≤ H := by exact_mod_cast hH
  have hHl : (H : ℝ) * Real.log 2 ≤ H * 0.6932 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hed : |Real.log e - Real.log d| ≤ H * Real.log 2 := by
    rw [abs_le]; constructor <;> linarith
  have hform : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1 := by
    rw [abs_lt] at hsmall ⊢
    have h1 := abs_le.mp hed
    constructor <;> linarith [h1.1, h1.2]
  have hl3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl32lo : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this
    linarith
  have hl32hi : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  refine ⟨hform, ?_, ?_⟩
  · by_contra hcon
    have hk : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.lt_of_not_le hcon
    have h1 := (abs_lt.mp hform).1
    have h3pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2 : ((m : ℝ) + 1) * Real.log 3 ≤ k * Real.log 3 := mul_le_mul_of_nonneg_right hk h3pos
    have h4 : (m : ℝ) * (1 / 3) ≤ m * Real.log (3 / 2) := mul_le_mul_of_nonneg_left hl32lo hmR.le
    have h5 : ((3 * (H + 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast t6
    push_cast at h5
    rw [hl3] at h1 h2
    linarith
  · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    rw [Real.log_div heR hdR, hl3]
    linarith

private theorem real_budget {d e m n H K₀ K₀' L R₂ Rs W : ℕ} (hdH : d ≤ 2 ^ H) (hm0 : 0 < m)
    (hmn : m ≤ 2 ^ n) (hlogsum : Real.log 3 + |Real.log ((e : ℝ) / d)| ≤ H)
    (hKK : K₀ = 2 * K₀') (hN0 : 0 < K₀ * (K₀ * L)) (t2 : K₀ * (K₀ * L) ≤ 2 ^ n)
    (t1 : Rs ^ 4 ≤ 2 ^ n) (hW2 : W ^ 2 = 2 * (K₀ * (K₀ * L)))
    (hlt : n + (1 + (5 * n + 12) * K₀' + 3 * (4 * L * H * Rs)) + H * R₂ * L < 2 * W - 6) :
    ((K₀ * (K₀ * L)).factorial : ℝ) *
      (1 / 8) ^ schwarzExponent₂ (K₀ * (K₀ * L)) W *
      (2 * (8 * (m : ℝ) * Rs) ^ (K₀ + K₀) *
        Real.exp ((L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * (8 * m * Rs) / m)) ^
          (K₀ * (K₀ * L)) *
      ((d : ℝ) ^ R₂) ^ (L * (K₀ * (K₀ * L))) < 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hSE := schwarzExponent₂_ge hW2
  have hmle : (m : ℝ) ≤ 2 ^ n := by exact_mod_cast hmn
  have hRs4 : (Rs : ℝ) ^ 4 ≤ 2 ^ n := by exact_mod_cast t1
  have hRad4 : (8 * (m : ℝ) * Rs) ^ 4 ≤ 2 ^ (5 * n + 12) := by
    have hm4 : (m : ℝ) ^ 4 ≤ (2 ^ n) ^ 4 := pow_le_pow_left₀ hmR.le hmle 4
    calc (8 * (m : ℝ) * Rs) ^ 4 = 4096 * (m : ℝ) ^ 4 * (Rs : ℝ) ^ 4 := by ring
      _ ≤ 4096 * (2 ^ n) ^ 4 * 2 ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm4 (by norm_num)) hRs4 (by positivity)
          (by positivity)
      _ = 2 ^ (5 * n + 12) := by
        rw [show 5 * n + 12 = n * 4 + n + 12 by ring, pow_add, pow_add, pow_mul]; ring
  have hRadK : (8 * (m : ℝ) * Rs) ^ (K₀ + K₀) ≤ 2 ^ ((5 * n + 12) * K₀') := by
    rw [show K₀ + K₀ = 4 * K₀' by omega, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hRad4 K₀'
  have hexp2 : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hexp : Real.exp ((L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * (8 * m * Rs) / m) ≤
      2 ^ (3 * (4 * L * H * Rs)) := by
    have harg : (L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * (8 * m * Rs) / m ≤
        ((4 * L * H * Rs : ℕ) : ℝ) * 2 := by
      have e1 : (L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * (8 * m * Rs) / m =
          (L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * (8 * Rs) := by
        field_simp
      have h1 : (L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) ≤ L * H :=
        mul_le_mul_of_nonneg_left hlogsum (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 8 * Rs by positivity)
      rw [e1]
      push_cast
      linarith
    calc Real.exp ((L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * (8 * m * Rs) / m)
        ≤ Real.exp (((4 * L * H * Rs : ℕ) : ℝ) * 2) := Real.exp_le_exp.mpr harg
      _ = Real.exp 2 ^ (4 * L * H * Rs) := Real.exp_nat_mul _ _
      _ ≤ 8 ^ (4 * L * H * Rs) := pow_le_pow_left₀ (Real.exp_pos _).le hexp2 _
      _ = 2 ^ (3 * (4 * L * H * Rs)) := by rw [pow_mul (2 : ℝ) 3]; norm_num
  have hB : 2 * (8 * (m : ℝ) * Rs) ^ (K₀ + K₀) *
      Real.exp ((L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * (8 * m * Rs) / m) ≤
      2 ^ (1 + (5 * n + 12) * K₀' + 3 * (4 * L * H * Rs)) := by
    rw [show (2 : ℝ) ^ (1 + (5 * n + 12) * K₀' + 3 * (4 * L * H * Rs)) =
      2 * 2 ^ ((5 * n + 12) * K₀') * 2 ^ (3 * (4 * L * H * Rs)) by
      rw [pow_add, pow_add, pow_one]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hRadK (by norm_num)) hexp (Real.exp_pos _).le
      (by positivity)
  have hD : ((d : ℝ) ^ R₂) ^ L ≤ 2 ^ (H * R₂ * L) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdH) R₂) L
  have hbud := budget_of_exponents (N := K₀ * (K₀ * L)) (W := W) (n := n) hN0 t2 hSE hlt
    (by positivity) hB (by positivity) hD
  rw [pow_mul ((d : ℝ) ^ R₂) L]
  exact hbud

/-- **T14's open hypothesis `ThreeLogZeroEstimate`, proved** for the Collatz triple
`(3, e/d, 2)`, `b = (-k, 1, m)`, on boxes of side `ν` with `K₁ K₂ L` up to about
`ν^(3/2) / L` columns, under the non-degeneracy condition `NoSmallRelation k m (2 ν²)`. -/
theorem threeLogZeroEstimate_collatz {d e k m ν K₁ K₂ L R₁ R₂ R₃ Θ : ℕ} (hd : 0 < d)
    (he : 0 < e) (hν : ν ≤ m) (hR₁ : ν + L ≤ R₁ + 2) (hR₂ : ν ≤ R₂ + 1) (hR₃ : ν ≤ R₃ + 1)
    (hΘ : (2 * ν + 1) ^ 3 ≤ 2 * Θ ^ 2) (hND : NoSmallRelation k m (2 * ν ^ 2))
    (hcount : L * ((K₁ - 1) + ((K₁ - 1) + (K₂ - 1))) * (ν + 1 + Θ) < ν ^ 3) :
    ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃ := by
  intro g hg
  have hed : (e : ℚ) / d ≠ 0 :=
    div_ne_zero (by exact_mod_cast he.ne') (by exact_mod_cast hd.ne')
  refine zero_estimate_core (α₁ := 3) (α₂ := (e : ℚ) / d) (α₃ := 2) (by norm_num)
    (by norm_num) hed (by norm_num) hν hR₁ hR₂ hR₃ hΘ hND hcount g ?_
  intro r s t hr hs ht
  have h := hg ⟨r, by omega⟩ ⟨s, by omega⟩ ⟨t, by omega⟩
  simpa using h

/-- **Unconditional effective three-logarithm lower bound (bit form).** Let `d, e ≥ 1` be at
most `2^H` with `H ≥ 4`, let `m < 2^n` and `m > 8192 · 450⁴⁰ · n¹²⁰ · H⁴¹`. Then for every `k`
`|m log 2 + log e - k log 3 - log d| ≥ 2^(-42000000 n⁸ H³)`.
The bound is polylogarithmic in `m`; no hypothesis is left open. -/
theorem three_log_baker_unconditional {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 < m) :
    (1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  rcases lt_or_ge |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| 1
    with hsmall | hbig
  swap
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hbig
  have hH1 : 1 ≤ H := by omega
  -- the parameters
  obtain ⟨K₀', hK'⟩ : ∃ x : ℕ, x = 3500000 * n ^ 7 * H ^ 3 := ⟨_, rfl⟩
  obtain ⟨K₀, hK⟩ : ∃ x : ℕ, x = 7000000 * n ^ 7 * H ^ 3 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℕ, x = 2 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ x : ℕ, x = 450 * n ^ 3 * H := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x : ℕ, x = 2 * n * K₀ := ⟨_, rfl⟩
  have hKK : K₀ = 2 * K₀' := by rw [hK, hK']; ring
  obtain ⟨hn200, hρ450, hL2, hK1, hLν, t4, t1', t2, t3', t5, t6⟩ :=
    thr_facts hH hmn hthr hK hL hρ
  have hn1 : 1 ≤ n := by omega
  have hρ1 : 1 ≤ ρ := by omega
  have hν4 : 4 ≤ ρ ^ 2 := by nlinarith
  obtain ⟨R₂, hR₂⟩ : ∃ x : ℕ, x + 1 = ρ ^ 2 := ⟨ρ ^ 2 - 1, by omega⟩
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℕ, x + 2 = ρ ^ 2 + L := ⟨ρ ^ 2 + L - 2, by omega⟩
  obtain ⟨Rs, hRs⟩ : ∃ x : ℕ, x = R₁ + R₂ := ⟨_, rfl⟩
  have t1 : Rs ^ 4 ≤ 2 ^ n :=
    ((Nat.pow_le_pow_left (show Rs ≤ 3 * ρ ^ 2 by omega) 4).trans t1').trans hmn.le
  have t3 : 2 * L * R₂ ≤ m := (Nat.mul_le_mul_left _ (show R₂ ≤ ρ ^ 2 by omega)).trans t3'
  obtain ⟨hform, hkm, hlogsum⟩ := form_facts hd he hdH heH hH t6 hsmall
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  -- non-degeneracy and the zero estimate
  have hND : NoSmallRelation k m (2 * (ρ ^ 2) ^ 2) :=
    noSmallRelation_of_form_bounded (by nlinarith) t5 hform
  have hz : ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K₀ K₀ L R₁ R₂ R₂ :=
    threeLogZeroEstimate_collatz (ν := ρ ^ 2) (Θ := 2 * ρ ^ 3 + 2 * ρ) hd he t4 (by omega)
      (by omega) (by omega) (arith_theta hρ1) hND (arith_count hn1 hH1 hK hL hρ)
  -- the analytic budget
  have hRsR : (Rs : ℝ) = R₁ + R₂ := by rw [hRs]; push_cast; ring
  have hR₂R₁ : (R₂ : ℝ) ≤ R₁ := by
    have : R₂ ≤ R₁ := by omega
    exact_mod_cast this
  have hR₂0 : (0 : ℝ) ≤ R₂ := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hRad1 : (1 : ℝ) ≤ 8 * m * Rs := by
    have h2 : (1 : ℝ) ≤ Rs := by exact_mod_cast (show 1 ≤ Rs by omega)
    have h3 : (1 : ℝ) * 1 ≤ m * Rs := mul_le_mul hm1 h2 zero_le_one hmR.le
    linarith
  have hu : (R₁ : ℝ) * m + R₂ * k ≤ 1 / 8 * (8 * m * Rs) := by
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have h1 : (R₂ : ℝ) * k ≤ R₂ * m := mul_le_mul_of_nonneg_left hk' hR₂0
    rw [hRsR]
    linarith
  have hv : (R₂ : ℝ) * m + R₂ ≤ 1 / 8 * (8 * m * Rs) := by
    have h2 : (R₂ : ℝ) * 1 ≤ R₁ * m := mul_le_mul hR₂R₁ hm1 zero_le_one (hR₂0.trans hR₂R₁)
    rw [hRsR]
    linarith
  have hN0 : 0 < K₀ * (K₀ * L) := Nat.mul_pos hK1 (Nat.mul_pos hK1 (by omega))
  have hW2 : W ^ 2 = 2 * (K₀ * (K₀ * L)) := by rw [hW, hL]; ring
  have hlt : n + (1 + (5 * n + 12) * K₀' + 3 * (4 * L * H * Rs)) + H * R₂ * L < 2 * W - 6 := by
    rw [hW, hKK]
    exact arith_budget (ν := ρ ^ 2) hn200 hH1 hK' hL (by rw [hρ]) (by omega) (by omega)
  have hbudget := real_budget (d := d) (e := e) (R₂ := R₂) hdH hm0 hmn.le hlogsum hKK hN0 t2 t1
    hW2 hlt
  have hfin := three_log_collatz_of_zero_estimate (K₁ := K₀) (K₂ := K₀) (L := L) (R₁ := R₁)
    (R₂ := R₂) (R₃ := R₂) (W := W) (k := k) hd he hm0 (q := 1 / 8) (Rad := 8 * m * Rs)
    (by norm_num) (by norm_num) hRad1 hu hv hz hbudget
  have hLR : (0 : ℝ) < 2 * L * R₂ := by
    have h1 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have h2 : (0 : ℝ) < R₂ := by exact_mod_cast (show 0 < R₂ by omega)
    positivity
  have hmge : (2 * L * R₂ : ℝ) ≤ m := by exact_mod_cast t3
  have h8 : (0 : ℝ) < (1 / 8) ^ W := by positivity
  have hres : (1 / 8 : ℝ) ^ W <
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
    have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmge h8.le) hfin
    rw [mul_comm ((1 / 8 : ℝ) ^ W)] at h1
    exact lt_of_mul_lt_mul_left h1 hLR.le
  have hexpo : 42000000 * n ^ 8 * H ^ 3 = 3 * W := by rw [hW, hK]; ring
  rw [hexpo, pow_mul, show ((1 : ℝ) / 2) ^ 3 = 1 / 8 by norm_num]
  exact hres.le

/-- **Explicit form in `m, d, e` only**, with `n = ⌊log₂ m⌋ + 1` and
`H = ⌈log₂ max(d, e)⌉ + 4`. -/
theorem three_log_baker_unconditional_log {d e k m : ℕ} (hd : 0 < d) (he : 0 < e)
    (hthr : 8192 * 450 ^ 40 * (Nat.log 2 m + 1) ^ 120 * (Nat.clog 2 (max d e) + 4) ^ 41 < m) :
    (1 / 2 : ℝ) ^ (42000000 * (Nat.log 2 m + 1) ^ 8 * (Nat.clog 2 (max d e) + 4) ^ 3) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have h1 : max d e ≤ 2 ^ (Nat.clog 2 (max d e) + 4) :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact three_log_baker_unconditional hd he ((le_max_left _ _).trans h1)
    ((le_max_right _ _).trans h1) (by omega) (Nat.lt_pow_succ_log_self (by norm_num) m) hthr

/-- On the range of validity the linear form never vanishes: `3^k d ≠ 2^m e`. -/
theorem collatz_ne_of_threshold {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 < m) : 3 ^ k * d ≠ 2 ^ m * e := by
  intro heq
  have h := three_log_baker_unconditional (k := k) hd he hdH heH hH hmn hthr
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

private theorem log_gap_key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b - a := by
  have h1 := Real.add_one_le_exp (Real.log b - Real.log a)
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (b / a) = b := by field_simp
  rw [h3] at h2
  linarith

private theorem gap_aux {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : ε ≤ |Real.log b - Real.log a|) : min a b * ε ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hl : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hab)
    rw [abs_of_nonneg hl] at hε
    exact (mul_le_mul_of_nonneg_left hε ha.le).trans (log_gap_key ha hb)
  · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hl : Real.log b - Real.log a ≤ 0 := sub_nonpos.mpr (Real.log_le_log hb hab)
    rw [abs_of_nonpos hl] at hε
    have hε' : ε ≤ Real.log a - Real.log b := by linarith
    exact (mul_le_mul_of_nonneg_left hε' hb.le).trans (log_gap_key hb ha)

/-- **S-unit gap form (moving shift).** Above the threshold, `3^k d` and `2^m e` differ by at
least a `2^(-42000000 n⁸ H³)` fraction of the smaller one. -/
theorem three_log_sunit_gap {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 < m) :
    min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e) ≤
      2 ^ (42000000 * n ^ 8 * H ^ 3) * |(3 : ℝ) ^ k * d - (2 : ℝ) ^ m * e| := by
  have h := three_log_baker_unconditional (k := k) hd he hdH heH hH hmn hthr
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
  have hpow : (2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3) * (1 / 2) ^ (42000000 * n ^ 8 * H ^ 3) = 1 := by
    rw [← mul_pow]; norm_num
  calc min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e)
      = 2 ^ (42000000 * n ^ 8 * H ^ 3) * (min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e) *
          (1 / 2) ^ (42000000 * n ^ 8 * H ^ 3)) := by rw [mul_left_comm, hpow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

set_option maxRecDepth 8000 in
/-- **Comparison with T14's two-sided Padé bound.** T14 proves
`|Λ|^7 ≥ 1 / (2^400 X^6)` with `X = max (3^k d) (2^m e)`. Above the T15 threshold the
polylogarithmic bound of `three_log_baker_unconditional` is strictly stronger. -/
theorem three_log_beats_two_sided {d e k m n H : ℕ} (he : 0 < e) (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hthr : 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 < m) :
    1 / (2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6) <
      ((1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3)) ^ 7 := by
  have h0 : 42000000 * n ^ 8 * H ^ 3 * 7 = 294000000 * n ^ 8 * H ^ 3 := by ring
  have h1 : 294000000 * n ^ 8 * H ^ 3 ≤ 8192 * 450 ^ 40 * n ^ 120 * H ^ 41 :=
    mono_le hn hH (by norm_num) (by norm_num) (by norm_num)
  have hX : (2 : ℝ) ^ m ≤ ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) := by
    have h : 2 ^ m ≤ max (3 ^ k * d) (2 ^ m * e) :=
      (Nat.le_mul_of_pos_right _ he).trans (le_max_right _ _)
    calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by norm_cast
      _ ≤ _ := Nat.cast_le.mpr h
  have h2 : (2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3 * 7) <
      2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6 := by
    calc (2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3 * 7) < 2 ^ (400 + m * 6) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 400 * ((2 : ℝ) ^ m) ^ 6 := by rw [pow_add, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX 6) (by positivity)
  rw [← pow_mul, one_div_pow]
  exact one_div_lt_one_div_of_lt (by positivity) h2

end Main

end Collatz.Theory.ThreeLogZeroEstimateAndBaker

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`,
`Quot.sound`. -/

#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.coeff_coeff_swap
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.natDegree_coeff_le_degX
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.degX_le_of_coeff
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.degX_mul
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.evalEval_shift
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.natDegree_shift
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.swap_shift
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.degX_shift
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.eval_eval_eq_evalEval
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.natDegree_resultant_le
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.resultant_eval_eq_zero
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.associated_of_resultant_eq_zero
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.collinear_of_shift_invariant
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.card_zeros_irreducible
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.planar_zero_estimate
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.coeff_prod_of_natDegree_le_sum
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.det_natDegree_le
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.det_coeff_sum
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.exists_eliminant
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.mem_box
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.card_box
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.card_dbox
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.pt_fst_injOn
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.line_card_le
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.zero_estimate_core
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.schwarzExponent₂_ge
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.budget_of_exponents
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.noSmallRelation_of_form_bounded
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.threeLogZeroEstimate_collatz
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.three_log_baker_unconditional
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.three_log_baker_unconditional_log
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.collatz_ne_of_threshold
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.three_log_sunit_gap
#print axioms Collatz.Theory.ThreeLogZeroEstimateAndBaker.three_log_beats_two_sided
