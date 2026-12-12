import Collatz.Statement
import Collatz.Wave33.GlobalPotentialAndModNineEquivalences
import Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Wave 37A — Exact Gram–Hankel Global Determinant-Ratio Equivalence & Positivity Barrier,
`(z^2, z^3)` Mahler / Local Bergman Arc-Energy Rigidity, and `2`-Adic `K_{8/9}` & Mod-9 Dual Flow

`Collatz.Conjecture` remains **open**. Nothing in this module proves or disproves it. Every
global equivalence below is an exact reformulation anchored directly to frozen `Collatz.iter`
(`Collatz/Statement.lean`), and every positivity / spectral-gap barrier holds across the cycling
control maps `3n - 1`, `5n + 1`, and `3n + 5`.

## Pillar 1 — Exact Global Gram–Hankel Variational Ratio & Universal Finite-`N` Positivity Barrier

Working on the real Hilbert space `H = ℓ²(ℕ ⊕ ℕ)` with block-diagonal bounded operator
`A = diag(B, J)` (reusing the arithmetic divergence operator `B` and grounded conserved-current
operator `J` from Wave 35B) and self-adjoint positive semidefinite Gram operator `G = A† ∘L A`,
with probe vector `v = ((2^{-n})_{n ≥ 1}, (2^{-n})_{n ≥ 2})` and moments `m_k = ⟪v, G^k v⟫`:

* `gram_hankel_quadratic_form_eq`: `‖p(G) v‖² = ∑_{i,j ≤ N} c_i c_j m_{i+j}`.
* `gram_hankel_tendsto_proj_ker`: elementary Hilbert-space proof (no spectral theorem) via
  `p_N(t) = (1 - t / R)^N` that `gramHankelRatio N → ‖P_{ker G} v‖²`.
* `gram_hankel_exact_defect_formula`: exact positive defect bounds per divergent `T`-component
  and per nontrivial shortcut cycle inside `‖P_{ker G} v‖²`.
* `collatz_conjecture_iff_gram_hankel_vanishes`: `Collatz.Conjecture ↔ gramHankelRatio N → 0`.
* `finite_hankel_strictly_positive_all_controls`: on all four maps (`3n+1`, `3n-1`, `5n+1`,
  `3n+5`) and every finite `N : ℕ`, the Krylov vectors `v, G v, …, G^N v` are linearly
  independent (via the `a · 2^r` ray leading coefficient `(-1/2)^k`), so every finite Hankel
  matrix `H_N` is strictly positive definite (`PosDef` and `0 < det H_N`).
* `gram_hankel_ratio_eq_det_ratio` & `collatz_conjecture_iff_det_ratio_vanishes`:
  `gramHankelRatio N = det H_N / det (m_{i+j})_{1 ≤ i,j ≤ N}` via Schur complements.
* `exact_first_moments_certified`: certifies `m_0 = 5/12`, `⟨v_div, B^* B v_div⟩` on all four
  maps (`11/372`, `185/2604`, `205901/3637788`, `1937/10416`), `⟨v_cur, J^* J v_cur⟩`, and
  `m_1 = 8980853657 / 240279621120`.

## Pillar 2 — Exact `(z^2, z^3)` Mahler / Berg–Meinardus Functional Equations & Local Bergman Rigidity

* `mahler_functional_eq_iff_invariant` & `basin_one_mahler_functional_eq`: exact equivalence between
  `T`-invariance and the four disk functional equations (`(FE)`, doubling, Berg–Meinardus `(z^2, z^3)`,
  and odd projection) for `F_1(z)` and `F_E(z) = z/(1-z) - F_1(z)`.
* `hardy_l2_blowup_and_nonperiodicity_unconditional`: unconditional `H^2` radial blowup for every
  nonempty `T`-invariant set (and explicitly the `3n-1` `5`-cycle complement) and non-periodicity.
* `basin_one_approx_fixed_points_no_spectral_gap`: constructive binary approximate fixed points
  inside `Basin(1)` via `3^L ∣ 2^(3^L) + 1`, refuting any uniform anchored spectral gap.
* `mirror_error_jump_energy_equivalence`: `J(X) ≤ 3 K(X)` and `K(X) ≤ 4 J(3X + 1)`.
* `finite_jump_energy_forces_density_zero_or_one` & `local_bergman_arc_energy_rigidity`:
  unconditional jump-energy dichotomy (`J < ∞ → dyadicDensity → 0 ∨ 1`) and conditional arc-energy
  rigidity implying `Collatz.Conjecture` under explicit named hypotheses (zero extra axioms).

## Pillar 3 — Exact `2`-Adic Cantor Target `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` & Mod-9 Pointwise Dual Flow

* `cantor_eight_ninths_bounded_int_intersection`: unconditionally `K_{8/9} ∩ {0,…,9} = {0,1,8,9}`
  in `ℤ_[2]`.
* `cantor_eight_ninths_int_intersection_iff_no_nine_eighths_orbit`: `K_{8/9} ∩ ℤ = {0, 1, 8, 9}`
  is equivalent to non-existence of integer `9/8` orbits (`u_n ≥ 3`) and to the `9/8` centered-window
  conjecture (via Wave 33A).
* `dualIter_sup_eq_norm_l1` & `mod9_pointwise_dual_recurrence_iff_conjecture`: exact strong duality
  `sup_{Test H f} (6 B(f) - M(f)) = ‖x_H‖_{ℓ¹}` for `x_{h+1} = (c + P x_h)_+`, yielding
  `Collatz.Conjecture ↔ ‖x_H‖_{ℓ¹} / H → 0`.
* `mod9_pointwise_syracuse_certificate` & `mod9_control_map_cut_charges_certified`: pointwise
  Syracuse `(5/169)` dissipation certificate on `U` away from `1` and exact positive cut charges
  on `3n-1`, `5n+1`, and `3n+5`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace Collatz.Wave37.GramHankelPositivityAndMahlerBergman

open Collatz
open Collatz.Theory
open Collatz.Wave33.GlobalPotentialAndModNineEquivalences
open Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace

/-! ## Section 0: Lightweight Infinite-Sum Helpers -/

section Helpers

private theorem summable_sum_of_parts {f : ℕ ⊕ ℕ → ℝ}
    (hl : Summable (fun n : ℕ => f (Sum.inl n)))
    (hr : Summable (fun n : ℕ => f (Sum.inr n))) : Summable f := by
  have h1 : HasSum (fun i : ℕ ⊕ ℕ => match i with | Sum.inl n => f (Sum.inl n) | Sum.inr _ => 0)
      (∑' n, f (Sum.inl n)) := by
    refine (Sum.inl_injective.hasSum_iff ?_).mp hl.hasSum
    intro i hi
    cases i with
    | inl n => exact absurd ⟨n, rfl⟩ hi
    | inr _ => rfl
  have h2 : HasSum (fun i : ℕ ⊕ ℕ => match i with | Sum.inl _ => 0 | Sum.inr n => f (Sum.inr n))
      (∑' n, f (Sum.inr n)) := by
    refine (Sum.inr_injective.hasSum_iff ?_).mp hr.hasSum
    intro i hi
    cases i with
    | inl _ => rfl
    | inr n => exact absurd ⟨n, rfl⟩ hi
  have hadd := h1.add h2
  have heq : (fun i : ℕ ⊕ ℕ =>
      (match i with | Sum.inl n => f (Sum.inl n) | Sum.inr _ => 0) +
      (match i with | Sum.inl _ => 0 | Sum.inr n => f (Sum.inr n))) = f := by
    funext i; cases i <;> simp
  rw [heq] at hadd
  exact hadd.summable

private theorem tsum_sum_eq_add {f : ℕ ⊕ ℕ → ℝ}
    (hl : Summable (fun n : ℕ => f (Sum.inl n)))
    (hr : Summable (fun n : ℕ => f (Sum.inr n))) :
    (∑' i : ℕ ⊕ ℕ, f i) = (∑' n : ℕ, f (Sum.inl n)) + (∑' n : ℕ, f (Sum.inr n)) := by
  have h1 : HasSum (fun i : ℕ ⊕ ℕ => match i with | Sum.inl n => f (Sum.inl n) | Sum.inr _ => 0)
      (∑' n, f (Sum.inl n)) := by
    refine (Sum.inl_injective.hasSum_iff ?_).mp hl.hasSum
    intro i hi; cases i with
    | inl n => exact absurd ⟨n, rfl⟩ hi
    | inr _ => rfl
  have h2 : HasSum (fun i : ℕ ⊕ ℕ => match i with | Sum.inl _ => 0 | Sum.inr n => f (Sum.inr n))
      (∑' n, f (Sum.inr n)) := by
    refine (Sum.inr_injective.hasSum_iff ?_).mp hr.hasSum
    intro i hi; cases i with
    | inl _ => rfl
    | inr n => exact absurd ⟨n, rfl⟩ hi
  have hadd := h1.add h2
  have heq : (fun i : ℕ ⊕ ℕ =>
      (match i with | Sum.inl n => f (Sum.inl n) | Sum.inr _ => 0) +
      (match i with | Sum.inl _ => 0 | Sum.inr n => f (Sum.inr n))) = f := by
    funext i; cases i <;> simp
  rw [heq] at hadd
  exact hadd.tsum_eq

private theorem summable_of_even_and_odd {f : ℕ → ℝ}
    (he : Summable (fun r : ℕ => f (2 * r)))
    (ho : Summable (fun r : ℕ => f (2 * r + 1))) : Summable f := by
  have he_inj : Function.Injective (fun r : ℕ => 2 * r) := fun x y h => by dsimp only at h; omega
  have ho_inj : Function.Injective (fun r : ℕ => 2 * r + 1) := fun x y h => by dsimp only at h; omega
  have h1 : HasSum (fun n : ℕ => if n % 2 = 0 then f n else 0) (∑' r, f (2 * r)) := by
    have hcomp : ((fun n : ℕ => if n % 2 = 0 then f n else 0) ∘ fun r => 2 * r) =
        fun r => f (2 * r) := by funext r; simp
    refine (he_inj.hasSum_iff ?_).mp (by rw [hcomp]; exact he.hasSum)
    intro n hn
    have hodd : ¬ n % 2 = 0 := fun h => hn ⟨n / 2, by dsimp only; omega⟩
    simp [hodd]
  have h2 : HasSum (fun n : ℕ => if n % 2 = 0 then 0 else f n) (∑' r, f (2 * r + 1)) := by
    have hcomp : ((fun n : ℕ => if n % 2 = 0 then 0 else f n) ∘ fun r => 2 * r + 1) =
        fun r => f (2 * r + 1) := by
      funext r; simp only [Function.comp]; rw [ite_eq_right (by omega)]
    refine (ho_inj.hasSum_iff ?_).mp (by rw [hcomp]; exact ho.hasSum)
    intro n hn
    have hev : n % 2 = 0 := by
      by_contra h
      exact hn ⟨n / 2, by dsimp only; omega⟩
    simp [hev]
  have hadd := h1.add h2
  have heq : (fun n : ℕ => (if n % 2 = 0 then f n else 0) + (if n % 2 = 0 then 0 else f n)) = f := by
    funext n; split_ifs <;> ring
  rw [heq] at hadd
  exact hadd.summable

private theorem tsum_comp_le_tsum_of_nonneg {f : ℕ → ℝ} {g : ℕ → ℕ}
    (hg : Function.Injective g) (hnn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    (∑' k : ℕ, f (g k)) ≤ ∑' n : ℕ, f n := by
  have hcomp : Summable (fun k : ℕ => f (g k)) := hf.comp_injective hg
  refine hcomp.tsum_le_of_sum_range_le (fun N => ?_)
  have hsub : (Finset.range N).image g ⊆ (Finset.range N).image g := Finset.Subset.refl _
  have heq : ∑ k ∈ Finset.range N, f (g k) = ∑ n ∈ (Finset.range N).image g, f n :=
    (Finset.sum_image (fun x _ y _ h => hg h)).symm
  rw [heq]
  exact hf.sum_le_tsum _ (fun n _ => hnn n)

private theorem tendsto_finset_sum_37a {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi)))

private theorem summable_ite_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (p : ℕ → Prop) [DecidablePred p] :
    Summable (fun n : ℕ => if p n then (0 : ℝ) else r ^ n) :=
  Summable.of_nonneg_of_le
    (fun n => by split_ifs; exact le_rfl; exact pow_nonneg hr0 n)
    (fun n => by split_ifs; exact pow_nonneg hr0 n; exact le_rfl)
    (summable_geometric_of_lt_one hr0 hr1)

private theorem ker_hasOrthogonalProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) :
    (LinearMap.ker T.toLinearMap).HasOrthogonalProjection := by
  have hcl : IsClosed ((LinearMap.ker T.toLinearMap : Submodule ℝ E) : Set E) := by
    have heq : ((LinearMap.ker T.toLinearMap : Submodule ℝ E) : Set E) = {x : E | T x = 0} := rfl
    rw [heq]
    exact isClosed_eq T.continuous continuous_const
  have : CompleteSpace (LinearMap.ker T.toLinearMap) := hcl.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

end Helpers

/-! ## Section 1: Pillar 1 — Exact Global Gram–Hankel Criterion & Finite-`N` Positivity Barrier -/

section Pillar1GramHankel

/-- Real Hilbert space `ℓ²(ℕ ⊕ ℕ)` carrying the divergence block (`inl`) and current block (`inr`). -/
abbrev GramSpace := lp (fun _ : ℕ ⊕ ℕ => ℝ) 2

/-- Norm squared in `GramSpace` equals the `tsum` of squared coordinates. -/
private theorem gramSpace_norm_sq_eq (u : GramSpace) :
    ‖u‖ ^ 2 = ∑' i : ℕ ⊕ ℕ, (u i) ^ 2 := by
  have h1 : ‖u‖ ^ 2 = ⟪u, u⟫ := (real_inner_self_eq_norm_sq u).symm
  rw [h1, lp.inner_eq_tsum]
  congr 1; funext i
  rw [RCLike.inner_apply, conj_trivial, sq]

private theorem gramSpace_inner_eq (u w : GramSpace) :
    ⟪u, w⟫ = ∑' i : ℕ ⊕ ℕ, u i * w i := by
  rw [lp.inner_eq_tsum]
  congr 1; funext i
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem gramSpace_summable_sq (u : GramSpace) :
    Summable (fun i : ℕ ⊕ ℕ => (u i) ^ 2) := by
  have h := lp.memℓp u
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private theorem gramSpace_summable_sq_inl (u : GramSpace) :
    Summable (fun n : ℕ => (u (Sum.inl n)) ^ 2) :=
  (gramSpace_summable_sq u).comp_injective Sum.inl_injective

private theorem gramSpace_summable_sq_inr (u : GramSpace) :
    Summable (fun n : ℕ => (u (Sum.inr n)) ^ 2) :=
  (gramSpace_summable_sq u).comp_injective Sum.inr_injective

private theorem gramSpace_memℓp_of_summable_sq {f : ℕ ⊕ ℕ → ℝ}
    (hf : Summable (fun i : ℕ ⊕ ℕ => (f i) ^ 2)) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simpa [Real.norm_eq_abs, sq_abs] using hf

private theorem gramSpace_norm_sq_split (u : GramSpace) :
    ‖u‖ ^ 2 = (∑' n : ℕ, (u (Sum.inl n)) ^ 2) + (∑' n : ℕ, (u (Sum.inr n)) ^ 2) := by
  rw [gramSpace_norm_sq_eq]
  exact tsum_sum_eq_add (gramSpace_summable_sq_inl u) (gramSpace_summable_sq_inr u)

private theorem gramSpace_inner_split (u w : GramSpace) :
    ⟪u, w⟫ = (∑' n : ℕ, u (Sum.inl n) * w (Sum.inl n)) +
      (∑' n : ℕ, u (Sum.inr n) * w (Sum.inr n)) := by
  rw [gramSpace_inner_eq]
  have hmul : ∀ i : ℕ ⊕ ℕ, |u i * w i| ≤ ((u i) ^ 2 + (w i) ^ 2) / 2 := by
    intro i
    have h1 : 0 ≤ (|u i| - |w i|) ^ 2 := sq_nonneg _
    rw [abs_mul]; nlinarith [sq_abs (u i), sq_abs (w i)]
  have hsum_all : Summable (fun i : ℕ ⊕ ℕ => u i * w i) := by
    refine Summable.of_norm_bounded (((gramSpace_summable_sq u).add (gramSpace_summable_sq w)).div_const 2)
      (fun i => ?_)
    simpa [Real.norm_eq_abs] using hmul i
  exact tsum_sum_eq_add (hsum_all.comp_injective Sum.inl_injective)
    (hsum_all.comp_injective Sum.inr_injective)

/-- Generalized affine multiplier `1/2` (even) or `a/2` (odd) for `genT a s`. -/
noncomputable def multGen (a n : ℕ) : ℝ :=
  if n % 2 = 0 then (1 / 2 : ℝ) else (a : ℝ) / 2

/-- Raw coordinate formula for the generalized divergence block `B_{a,s}` on `ℕ → ℝ`. -/
noncomputable def divRaw (a s : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else f n - multGen a n * f (genT a s n)

/-- Grounded weighted current `j_h(n) = 0` (`n ≤ 1`), `2^{-n} h(n)` (`n ≥ 2`). -/
noncomputable def weightedCurr (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ((1 / 2 : ℝ) ^ n) * h n

/-- Raw coordinate formula for the conserved-current block `J` on `ℕ → ℝ`. -/
noncomputable def currRaw (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else weightedCurr h m - weightedCurr h (2 * m) -
    if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0

/-- Raw coordinate formula for the block-diagonal operator `A_{a,s} = diag(B_{a,s}, J)`. -/
noncomputable def blockRaw (a s : ℕ) (u : GramSpace) : ℕ ⊕ ℕ → ℝ
  | Sum.inl n => divRaw a s (fun k => u (Sum.inl k)) n
  | Sum.inr m => currRaw (fun k => u (Sum.inr k)) m

private theorem divRaw_sq_bound (a s : ℕ) (ha : 1 ≤ a) (u : GramSpace) :
    Summable (fun n : ℕ => (divRaw a s (fun k => u (Sum.inl k)) n) ^ 2) ∧
    (∑' n : ℕ, (divRaw a s (fun k => u (Sum.inl k)) n) ^ 2) ≤
      (2 + (1 + (a : ℝ) ^ 2) / 2) * ∑' n : ℕ, (u (Sum.inl n)) ^ 2 := by
  set f : ℕ → ℝ := fun k => u (Sum.inl k)
  have hf : Summable (fun n => (f n) ^ 2) := gramSpace_summable_sq_inl u
  have hodd_inj : Function.Injective (fun r : ℕ => a * r + s) := fun x y h => by
    dsimp only at h
    have : a * x = a * y := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hcomp_odd : Summable (fun r : ℕ => (f (a * r + s)) ^ 2) := hf.comp_injective hodd_inj
  have hterm : ∀ n : ℕ, (divRaw a s f n) ^ 2 ≤
      2 * (f n) ^ 2 + 2 * (multGen a n * f (genT a s n)) ^ 2 := by
    intro n
    unfold divRaw
    split_ifs
    · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
    · nlinarith [sq_nonneg (f n + multGen a n * f (genT a s n))]
  have hpush_even : Summable (fun r : ℕ => (multGen a (2 * r) * f (genT a s (2 * r))) ^ 2) := by
    have heq : (fun r : ℕ => (multGen a (2 * r) * f (genT a s (2 * r))) ^ 2) =
        fun r : ℕ => (1 / 4 : ℝ) * (f r) ^ 2 := by
      funext r
      have hpar : (2 * r) % 2 = 0 := by omega
      have hgt : genT a s (2 * r) = r := by unfold genT; simp [hpar]
      unfold multGen; rw [ite_eq_left hpar, hgt]; ring
    rw [heq]; exact hf.mul_left _
  have hpush_odd : Summable (fun r : ℕ => (multGen a (2 * r + 1) * f (genT a s (2 * r + 1))) ^ 2) := by
    have heq : (fun r : ℕ => (multGen a (2 * r + 1) * f (genT a s (2 * r + 1))) ^ 2) =
        fun r : ℕ => ((a : ℝ) ^ 2 / 4) * (f (a * r + s)) ^ 2 := by
      funext r
      have hpar : ¬ (2 * r + 1) % 2 = 0 := by omega
      have hgt : genT a s (2 * r + 1) = a * r + s := by
        unfold genT; rw [ite_eq_right hpar]; congr 2; omega
      unfold multGen; rw [ite_eq_right hpar, hgt]; ring
    rw [heq]; exact hcomp_odd.mul_left _
  have hpush : Summable (fun n : ℕ => (multGen a n * f (genT a s n)) ^ 2) :=
    summable_of_even_and_odd hpush_even hpush_odd
  have hdom : Summable (fun n : ℕ => 2 * (f n) ^ 2 + 2 * (multGen a n * f (genT a s n)) ^ 2) :=
    (hf.mul_left 2).add (hpush.mul_left 2)
  have hsum : Summable (fun n => (divRaw a s f n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm hdom
  refine ⟨hsum, ?_⟩
  have hle1 := Summable.tsum_le_tsum hterm hsum hdom
  rw [(hf.mul_left 2).tsum_add (hpush.mul_left 2), tsum_mul_left, tsum_mul_left] at hle1
  have hsplit : ∑' n : ℕ, (multGen a n * f (genT a s n)) ^ 2 =
      (∑' r : ℕ, (multGen a (2 * r) * f (genT a s (2 * r))) ^ 2) +
      (∑' r : ℕ, (multGen a (2 * r + 1) * f (genT a s (2 * r + 1))) ^ 2) :=
    (tsum_even_add_odd hpush_even hpush_odd).symm
  have hev_val : ∑' r : ℕ, (multGen a (2 * r) * f (genT a s (2 * r))) ^ 2 =
      (1 / 4 : ℝ) * ∑' r : ℕ, (f r) ^ 2 := by
    have heq : (fun r : ℕ => (multGen a (2 * r) * f (genT a s (2 * r))) ^ 2) =
        fun r : ℕ => (1 / 4 : ℝ) * (f r) ^ 2 := by
      funext r
      have hpar : (2 * r) % 2 = 0 := by omega
      have hgt : genT a s (2 * r) = r := by unfold genT; simp [hpar]
      unfold multGen; rw [ite_eq_left hpar, hgt]; ring
    rw [heq, tsum_mul_left]
  have hodd_le : ∑' r : ℕ, (multGen a (2 * r + 1) * f (genT a s (2 * r + 1))) ^ 2 ≤
      ((a : ℝ) ^ 2 / 4) * ∑' r : ℕ, (f r) ^ 2 := by
    have heq : (fun r : ℕ => (multGen a (2 * r + 1) * f (genT a s (2 * r + 1))) ^ 2) =
        fun r : ℕ => ((a : ℝ) ^ 2 / 4) * (f (a * r + s)) ^ 2 := by
      funext r
      have hpar : ¬ (2 * r + 1) % 2 = 0 := by omega
      have hgt : genT a s (2 * r + 1) = a * r + s := by
        unfold genT; rw [ite_eq_right hpar]; congr 2; omega
      unfold multGen; rw [ite_eq_right hpar, hgt]; ring
    rw [heq, tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact tsum_comp_le_tsum_of_nonneg (f := fun n => (f n) ^ 2) hodd_inj (fun _ => sq_nonneg _) hf
  rw [hsplit, hev_val] at hle1
  linarith

private theorem currRaw_sq_bound (u : GramSpace) :
    Summable (fun m : ℕ => (currRaw (fun k => u (Sum.inr k)) m) ^ 2) ∧
    (∑' m : ℕ, (currRaw (fun k => u (Sum.inr k)) m) ^ 2) ≤
      9 * ∑' n : ℕ, (u (Sum.inr n)) ^ 2 := by
  set h : ℕ → ℝ := fun k => u (Sum.inr k)
  have hh : Summable (fun n => (h n) ^ 2) := gramSpace_summable_sq_inr u
  have hw_le : ∀ n : ℕ, (weightedCurr h n) ^ 2 ≤ (h n) ^ 2 := by
    intro n
    unfold weightedCurr
    split_ifs
    · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
    · rw [mul_pow]
      have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ 1 := by
        have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
      nlinarith [sq_nonneg (h n)]
  have hws : Summable (fun n => (weightedCurr h n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hw_le hh
  have hev_inj : Function.Injective (fun m : ℕ => 2 * m) := fun x y hx => by dsimp only at hx; omega
  have hws_2m : Summable (fun m => (weightedCurr h (2 * m)) ^ 2) := hws.comp_injective hev_inj
  have hodd_inj : Function.Injective (fun t : ℕ => 3 * t + 2) := fun x y hx => by dsimp only at hx; omega
  have hws_odd_pre : Summable (fun m : ℕ => (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2) := by
    have hcomp : ((fun m : ℕ => (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2) ∘
        fun t : ℕ => 3 * t + 2) = fun t : ℕ => (weightedCurr h (2 * t + 1)) ^ 2 := by
      funext t
      have h3 : (3 * t + 2) % 3 = 2 := by omega
      have h4 : (2 * (3 * t + 2) - 1) / 3 = 2 * t + 1 := by omega
      simp only [Function.comp, h3, ↓reduceIte, h4]
    have hsub : Summable (fun t : ℕ => (weightedCurr h (2 * t + 1)) ^ 2) :=
      hws.comp_injective (fun x y hx => by omega)
    rw [← hodd_inj.summable_iff]
    · rw [hcomp]; exact hsub
    · intro m hm
      have h3 : ¬ m % 3 = 2 := fun h3 => hm ⟨m / 3, by dsimp only; omega⟩
      simp [h3]
  have hterm : ∀ m : ℕ, (currRaw h m) ^ 2 ≤
      3 * (weightedCurr h m) ^ 2 + 3 * (weightedCurr h (2 * m)) ^ 2 +
      3 * (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2 := by
    intro m
    unfold currRaw
    by_cases hm0 : m = 0
    · rw [ite_eq_left hm0, zero_pow (by decide : 2 ≠ 0)]; positivity
    · rw [ite_eq_right hm0]
      have h3sq : ∀ x y z : ℝ, (x - y - z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
        intro x y z; nlinarith [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (y - z)]
      exact h3sq _ _ _
  have hdom : Summable (fun m : ℕ =>
      3 * (weightedCurr h m) ^ 2 + 3 * (weightedCurr h (2 * m)) ^ 2 +
      3 * (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2) :=
    ((hws.mul_left 3).add (hws_2m.mul_left 3)).add (hws_odd_pre.mul_left 3)
  have hsum : Summable (fun m => (currRaw h m) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm hdom
  refine ⟨hsum, ?_⟩
  have hle1 := Summable.tsum_le_tsum hterm hsum hdom
  rw [((hws.mul_left 3).add (hws_2m.mul_left 3)).tsum_add (hws_odd_pre.mul_left 3),
      (hws.mul_left 3).tsum_add (hws_2m.mul_left 3),
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at hle1
  have hle_w : ∑' n, (weightedCurr h n) ^ 2 ≤ ∑' n, (h n) ^ 2 :=
    Summable.tsum_le_tsum hw_le hws hh
  have hle_2m : ∑' m, (weightedCurr h (2 * m)) ^ 2 ≤ ∑' n, (weightedCurr h n) ^ 2 :=
    tsum_comp_le_tsum_of_nonneg (f := fun n => (weightedCurr h n) ^ 2) hev_inj (fun _ => sq_nonneg _) hws
  have hle_odd : ∑' m, (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2 ≤
      ∑' n, (weightedCurr h n) ^ 2 := by
    have heq : ∑' m, (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2 =
        ∑' t, (weightedCurr h (2 * t + 1)) ^ 2 := by
      have h1 : HasSum (fun m : ℕ => (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2)
          (∑' t, (weightedCurr h (2 * t + 1)) ^ 2) := by
        have hcomp : ((fun m : ℕ => (if m % 3 = 2 then weightedCurr h ((2 * m - 1) / 3) else 0) ^ 2) ∘
            fun t : ℕ => 3 * t + 2) = fun t : ℕ => (weightedCurr h (2 * t + 1)) ^ 2 := by
          funext t
          have h3 : (3 * t + 2) % 3 = 2 := by omega
          have h4 : (2 * (3 * t + 2) - 1) / 3 = 2 * t + 1 := by omega
          simp only [Function.comp, h3, ↓reduceIte, h4]
        refine (hodd_inj.hasSum_iff ?_).mp ?_
        · intro m hm
          have h3 : ¬ m % 3 = 2 := fun h3 => hm ⟨m / 3, by dsimp only; omega⟩
          simp [h3]
        · rw [hcomp]
          exact (hws.comp_injective (fun x y hx => by omega)).hasSum
      exact h1.tsum_eq
    rw [heq]
    exact tsum_comp_le_tsum_of_nonneg (f := fun n => (weightedCurr h n) ^ 2)
      (show Function.Injective (fun t : ℕ => 2 * t + 1) from fun x y hx => by dsimp only at hx; omega)
      (fun _ => sq_nonneg _) hws
  linarith

/-- Bounded linear block operator `A_{a,s} = diag(B_{a,s}, J)` on `GramSpace`. -/
noncomputable def blockOpGen (a s : ℕ) (ha : 1 ≤ a) : GramSpace →L[ℝ] GramSpace :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨blockRaw a s u, gramSpace_memℓp_of_summable_sq <|
        summable_sum_of_parts (divRaw_sq_bound a s ha u).1 (currRaw_sq_bound u).1⟩
      map_add' := fun u w => by
        ext i
        cases i with
        | inl n =>
          change divRaw a s (fun k => u (Sum.inl k) + w (Sum.inl k)) n =
            divRaw a s (fun k => u (Sum.inl k)) n + divRaw a s (fun k => w (Sum.inl k)) n
          unfold divRaw; split_ifs <;> ring
        | inr m =>
          change currRaw (fun k => u (Sum.inr k) + w (Sum.inr k)) m =
            currRaw (fun k => u (Sum.inr k)) m + currRaw (fun k => w (Sum.inr k)) m
          unfold currRaw weightedCurr; split_ifs <;> ring
      map_smul' := fun c u => by
        ext i
        cases i with
        | inl n =>
          change divRaw a s (fun k => c * u (Sum.inl k)) n =
            c * divRaw a s (fun k => u (Sum.inl k)) n
          unfold divRaw; split_ifs <;> ring
        | inr m =>
          change currRaw (fun k => c * u (Sum.inr k)) m =
            c * currRaw (fun k => u (Sum.inr k)) m
          unfold currRaw weightedCurr; split_ifs <;> ring }
    (Real.sqrt (max (2 + (1 + (a : ℝ) ^ 2) / 2) 9))
    (fun u => by
      set C : ℝ := max (2 + (1 + (a : ℝ) ^ 2) / 2) 9
      have hC0 : 0 ≤ C := le_trans (by norm_num) (le_max_right _ _)
      let w : GramSpace := ⟨blockRaw a s u, gramSpace_memℓp_of_summable_sq <|
        summable_sum_of_parts (divRaw_sq_bound a s ha u).1 (currRaw_sq_bound u).1⟩
      have hnorm : ‖w‖ ^ 2 ≤ (Real.sqrt C * ‖u‖) ^ 2 := by
        rw [gramSpace_norm_sq_split w, mul_pow, Real.sq_sqrt hC0, gramSpace_norm_sq_split u]
        have h1 : (∑' n : ℕ, (w (Sum.inl n)) ^ 2) ≤ (2 + (1 + (a : ℝ) ^ 2) / 2) * ∑' n, (u (Sum.inl n)) ^ 2 :=
          (divRaw_sq_bound a s ha u).2
        have h2 : (∑' m : ℕ, (w (Sum.inr m)) ^ 2) ≤ 9 * ∑' n, (u (Sum.inr n)) ^ 2 :=
          (currRaw_sq_bound u).2
        have hC1 : 2 + (1 + (a : ℝ) ^ 2) / 2 ≤ C := le_max_left _ _
        have hC2 : (9 : ℝ) ≤ C := le_max_right _ _
        have hs1 : 0 ≤ ∑' n, (u (Sum.inl n)) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
        have hs2 : 0 ≤ ∑' n, (u (Sum.inr n)) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
        nlinarith
      exact le_of_sq_le_sq hnorm (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- Standard Collatz block operator `A = diag(B, J)`. -/
noncomputable def blockOp : GramSpace →L[ℝ] GramSpace := blockOpGen 3 2 (by decide)

/-- Self-adjoint positive semidefinite Gram operator `G_{a,s} = A_{a,s}† ∘L A_{a,s}`. -/
noncomputable def gramOpGen (a s : ℕ) (ha : 1 ≤ a) : GramSpace →L[ℝ] GramSpace :=
  (blockOpGen a s ha).adjoint.comp (blockOpGen a s ha)

/-- Standard Collatz Gram operator `G = A† ∘L A = diag(B^* B, J^* J)`. -/
noncomputable def gramOp : GramSpace →L[ℝ] GramSpace := gramOpGen 3 2 (by decide)

private theorem gramOpGen_inner_eq (a s : ℕ) (ha : 1 ≤ a) (u w : GramSpace) :
    ⟪gramOpGen a s ha u, w⟫ = ⟪blockOpGen a s ha u, blockOpGen a s ha w⟫ := by
  unfold gramOpGen
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

private theorem gramOpGen_inner_self_eq (a s : ℕ) (ha : 1 ≤ a) (u : GramSpace) :
    ⟪gramOpGen a s ha u, u⟫ = ‖blockOpGen a s ha u‖ ^ 2 := by
  rw [gramOpGen_inner_eq, real_inner_self_eq_norm_sq]

private theorem gramOpGen_nonneg (a s : ℕ) (ha : 1 ≤ a) (u : GramSpace) :
    0 ≤ ⟪gramOpGen a s ha u, u⟫ := by
  rw [gramOpGen_inner_self_eq]; positivity

private theorem gramOpGen_symm (a s : ℕ) (ha : 1 ≤ a) (u w : GramSpace) :
    ⟪gramOpGen a s ha u, w⟫ = ⟪u, gramOpGen a s ha w⟫ := by
  rw [gramOpGen_inner_eq, real_inner_comm, ← gramOpGen_inner_eq, real_inner_comm]

private theorem gramOpGen_pow_symm (a s : ℕ) (ha : 1 ≤ a) (k : ℕ) (u w : GramSpace) :
    ⟪((gramOpGen a s ha) ^ k) u, w⟫ = ⟪u, ((gramOpGen a s ha) ^ k) w⟫ := by
  induction k generalizing u w with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ]
    conv_rhs => rw [pow_succ']
    change ⟪((gramOpGen a s ha) ^ k) (gramOpGen a s ha u), w⟫ =
      ⟪u, gramOpGen a s ha (((gramOpGen a s ha) ^ k) w)⟫
    rw [ih, gramOpGen_symm]

/-- Explicit probe vector `v = ((2^{-n})_{n ≥ 1}, (2^{-n})_{n ≥ 2})` in `GramSpace`. -/
noncomputable def probeV : GramSpace :=
  ⟨fun i => match i with
    | Sum.inl n => if n = 0 then 0 else (1 / 2 : ℝ) ^ n
    | Sum.inr n => if n ≤ 1 then 0 else (1 / 2 : ℝ) ^ n,
   gramSpace_memℓp_of_summable_sq <| summable_sum_of_parts
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      dsimp only; split_ifs
      · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
      · rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)))
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      dsimp only; split_ifs
      · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
      · rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)))⟩

/-- Generalized Hankel moments `m_k(a, s) = ⟪v, G_{a,s}^k v⟫`. -/
noncomputable def momentGen (a s : ℕ) (ha : 1 ≤ a) (k : ℕ) : ℝ :=
  ⟪probeV, ((gramOpGen a s ha) ^ k) probeV⟫

/-- Standard Collatz Hankel moments `m_k = ⟪v, G^k v⟫`. -/
noncomputable def moment (k : ℕ) : ℝ := momentGen 3 2 (by decide) k

/-- `(N + 1) × (N + 1)` Hankel matrix `H_N = (m_{i + j})_{0 ≤ i, j ≤ N}`. -/
noncomputable def hankelMatrixGen (a s : ℕ) (ha : 1 ≤ a) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => momentGen a s ha (i.1 + j.1)

/-- Standard Collatz `(N + 1) × (N + 1)` Hankel matrix `H_N`. -/
noncomputable def hankelMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  hankelMatrixGen 3 2 (by decide) N

/-- Shifted `N × N` Hankel submatrix `(m_{i + j})_{1 ≤ i, j ≤ N}` (denominator of `Δ_N`). -/
noncomputable def shiftedHankelMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => moment (i.1 + j.1 + 2)

/-- Variational Gram–Hankel ratio `Δ_N = inf_{deg p ≤ N, p(0) = 1} ‖p(G) v‖²`. -/
noncomputable def gramHankelRatio (N : ℕ) : ℝ :=
  ⨅ p : { p : Polynomial ℝ // p.natDegree ≤ N ∧ p.eval 0 = 1 },
    ‖(Polynomial.aeval gramOp p.1) probeV‖ ^ 2

private theorem aeval_gramOpGen_eq_sum (a s : ℕ) (ha : 1 ≤ a) (N : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ N) (u : GramSpace) :
    (Polynomial.aeval (gramOpGen a s ha) p) u =
      ∑ i : Fin (N + 1), p.coeff i.1 • ((gramOpGen a s ha) ^ i.1) u := by
  have h1 : Polynomial.aeval (gramOpGen a s ha) p =
      ∑ i ∈ Finset.range (N + 1), p.coeff i • (gramOpGen a s ha) ^ i := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [h1, sum_apply, Fin.sum_univ_eq_sum_range (fun i => p.coeff i • ((gramOpGen a s ha) ^ i) u)]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- **Pillar 1.0 — Quadratic form identity**: `‖p(G) v‖² = ∑_{i,j ≤ N} c_i c_j m_{i+j}`. -/
theorem gram_hankel_quadratic_form_eq (a s : ℕ) (ha : 1 ≤ a) (N : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ N) :
    ‖(Polynomial.aeval (gramOpGen a s ha) p) probeV‖ ^ 2 =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        p.coeff i.1 * p.coeff j.1 * momentGen a s ha (i.1 + j.1) := by
  rw [← real_inner_self_eq_norm_sq, aeval_gramOpGen_eq_sum a s ha N p hp probeV, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hpow : ⟪((gramOpGen a s ha) ^ i.1) probeV, ((gramOpGen a s ha) ^ j.1) probeV⟫ =
      momentGen a s ha (i.1 + j.1) := by
    unfold momentGen
    rw [gramOpGen_pow_symm, pow_add]; rfl
  rw [hpow]; ring

/-! ### 1.1 Elementary Hilbert-space proof of `gram_hankel_tendsto_proj_ker` (no spectral theorem) -/

/-- PSD Cauchy–Schwarz for a self-adjoint operator `T` with `0 ≤ ⟪T x, x⟫ ≤ ‖x‖²`: `‖T x‖² ≤ ⟪T x, x⟫`. -/
private theorem psd_contraction_norm_sq_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hsym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hnn : ∀ x, 0 ≤ ⟪T x, x⟫) (hle : ∀ x, ⟪T x, x⟫ ≤ ‖x‖ ^ 2) (x : E) :
    ‖T x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  have hcs : (‖T x‖ ^ 2) ^ 2 ≤ ⟪T x, x⟫ * ⟪T (T x), T x⟫ := by
    by_cases hA : ⟪T (T x), T x⟫ = 0
    · have hquad : ∀ t : ℝ, 0 ≤ ⟪T x, x⟫ + 2 * t * ‖T x‖ ^ 2 := by
        intro t
        have h0 := hnn (x + t • T x)
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at h0
        simp only [RCLike.conj_to_real] at h0
        have h1 : ⟪T x, T x⟫ = ‖T x‖ ^ 2 := real_inner_self_eq_norm_sq (T x)
        have h2 : ⟪T (T x), x⟫ = ‖T x‖ ^ 2 := by rw [hsym, real_inner_self_eq_norm_sq]
        rw [h1, h2, hA] at h0
        linarith
      have hzero : ‖T x‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < ‖T x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have := hquad (-(⟪T x, x⟫ + 1) / (2 * ‖T x‖ ^ 2))
        have hmul : 2 * (-(⟪T x, x⟫ + 1) / (2 * ‖T x‖ ^ 2)) * ‖T x‖ ^ 2 = -(⟪T x, x⟫ + 1) := by
          have hnorm0 : ‖T x‖ ≠ 0 := by intro h; rw [h, sq, mul_zero] at hne; exact hne rfl
          field_simp
        linarith
      rw [hzero, hA]; norm_num
    · have hpos : 0 < ⟪T (T x), T x⟫ := lt_of_le_of_ne (hnn (T x)) (Ne.symm hA)
      have h0 := hnn (x + (-(‖T x‖ ^ 2) / ⟪T (T x), T x⟫) • T x)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at h0
      simp only [RCLike.conj_to_real] at h0
      have h1 : ⟪T x, T x⟫ = ‖T x‖ ^ 2 := real_inner_self_eq_norm_sq (T x)
      have h2 : ⟪T (T x), x⟫ = ‖T x‖ ^ 2 := by rw [hsym, real_inner_self_eq_norm_sq]
      rw [h1, h2] at h0
      have hmul := mul_nonneg h0 (le_of_lt hpos)
      have halg : (⟪T x, x⟫ + -(‖T x‖ ^ 2) / ⟪T (T x), T x⟫ * ‖T x‖ ^ 2 +
          (-(‖T x‖ ^ 2) / ⟪T (T x), T x⟫ * ‖T x‖ ^ 2 +
          -(‖T x‖ ^ 2) / ⟪T (T x), T x⟫ * (-(‖T x‖ ^ 2) / ⟪T (T x), T x⟫ * ⟪T (T x), T x⟫))) *
          ⟪T (T x), T x⟫ =
          ⟪T x, x⟫ * ⟪T (T x), T x⟫ - (‖T x‖ ^ 2) ^ 2 := by
        field_simp; ring
      linarith
  have h2 : ⟪T (T x), T x⟫ ≤ ‖T x‖ ^ 2 := hle (T x)
  have h3 : (‖T x‖ ^ 2) ^ 2 ≤ ⟪T x, x⟫ * ‖T x‖ ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_left h2 (hnn x))
  by_cases hz : ‖T x‖ ^ 2 = 0
  · rw [hz]; exact hnn x
  · have hpos : 0 < ‖T x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    nlinarith

/-- Self-adjoint PSD contraction `S = I - (1/R) G` satisfies `‖S^N u‖² → ‖P_{ker G} u‖²`. -/
private theorem psd_iter_tendsto_proj_ker (G : GramSpace →L[ℝ] GramSpace)
    (hsym : ∀ x y, ⟪G x, y⟫ = ⟪x, G y⟫) (hnn : ∀ x, 0 ≤ ⟪G x, x⟫)
    (R : ℝ) (hR : ‖G‖ + 1 ≤ R) (u : GramSpace) :
    haveI := ker_hasOrthogonalProjection G
    Tendsto (fun N : ℕ => ‖((1 - (1 / R) • G) ^ N) u‖ ^ 2) atTop
      (nhds (‖(LinearMap.ker G.toLinearMap).starProjection u‖ ^ 2)) := by
  have hRpos : 0 < R := by linarith [norm_nonneg G]
  set T : GramSpace →L[ℝ] GramSpace := (1 / R) • G
  set S : GramSpace →L[ℝ] GramSpace := 1 - T
  have hT_sym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := by
    intro x y; dsimp only [T]
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym]
  have hT_nn : ∀ x, 0 ≤ ⟪T x, x⟫ := by
    intro x; dsimp only [T]; rw [smul_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg (by positivity) (hnn x)
  have hT_le : ∀ x, ⟪T x, x⟫ ≤ ‖x‖ ^ 2 := by
    intro x; dsimp only [T]; rw [smul_apply, inner_smul_left, RCLike.conj_to_real]
    have hcs : ⟪G x, x⟫ ≤ ‖G x‖ * ‖x‖ := real_inner_le_norm (G x) x
    have hop : ‖G x‖ ≤ ‖G‖ * ‖x‖ := G.le_opNorm x
    have h1 : ⟪G x, x⟫ ≤ ‖G‖ * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h2 : (1 / R) * (‖G‖ * ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 := by
      rw [one_div, inv_mul_le_iff₀ hRpos]
      nlinarith [sq_nonneg ‖x‖]
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  have hT_norm_sq : ∀ x, ‖T x‖ ^ 2 ≤ ⟪T x, x⟫ :=
    psd_contraction_norm_sq_le_inner T hT_sym hT_nn hT_le
  have hS_step : ∀ x, ‖S x‖ ^ 2 + ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x
    have h1 : ‖S x‖ ^ 2 = ‖x - T x‖ ^ 2 := rfl
    rw [h1, norm_sub_sq_real, real_inner_comm]
    linarith [hT_norm_sq x]
  have hS_le : ∀ x, ‖S x‖ ≤ ‖x‖ := by
    intro x
    have h1 : ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [hS_step x, sq_nonneg ‖T x‖]
    exact le_of_sq_le_sq h1 (norm_nonneg x)
  have hS_pow_le : ∀ N x, ‖(S ^ N) x‖ ≤ ‖x‖ := by
    intro N
    induction N with
    | zero => intro x; simp
    | succ N ih =>
      intro x
      rw [pow_succ]
      change ‖(S ^ N) (S x)‖ ≤ ‖x‖
      exact (ih (S x)).trans (hS_le x)
  have hST_comm : S * T = T * S := by
    dsimp only [S]; rw [sub_mul, mul_sub, one_mul, mul_one]
  have hS_pow_T : ∀ N x, (S ^ N) (T x) = T ((S ^ N) x) := by
    intro N x
    have hcomm : S ^ N * T = T * S ^ N := Commute.pow_left hST_comm N
    change (S ^ N * T) x = (T * S ^ N) x
    rw [hcomm]
  have hdecay_range : ∀ y : GramSpace, Tendsto (fun N : ℕ => ‖(S ^ N) (G y)‖) atTop (nhds 0) := by
    intro y
    have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖T ((S ^ k) y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      intro N
      have hsub : ∀ M : ℕ,
          (∑ k ∈ Finset.range M, ‖T ((S ^ k) y)‖ ^ 2) + ‖(S ^ M) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ]
          have hs := hS_step ((S ^ M) y)
          have hpow : S ((S ^ M) y) = (S ^ (M + 1)) y := by rw [pow_succ']; rfl
          rw [hpow] at hs
          linarith
      linarith [hsub N, sq_nonneg ‖(S ^ N) y‖]
    have hmono : ∀ k : ℕ, ‖T ((S ^ (k + 1)) y)‖ ≤ ‖T ((S ^ k) y)‖ := by
      intro k
      rw [← hS_pow_T (k + 1) y, ← hS_pow_T k y, pow_succ']
      exact hS_le _
    have hmono_le : ∀ {k N : ℕ}, k ≤ N → ‖T ((S ^ N) y)‖ ≤ ‖T ((S ^ k) y)‖ := by
      intro k N hk
      induction hk with
      | refl => exact le_rfl
      | step _ ih => exact (hmono _).trans ih
    have hrate : ∀ N : ℕ, (N : ℝ) * ‖T ((S ^ N) y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      intro N
      calc (N : ℝ) * ‖T ((S ^ N) y)‖ ^ 2
          = ∑ _k ∈ Finset.range N, ‖T ((S ^ N) y)‖ ^ 2 := by simp
        _ ≤ ∑ k ∈ Finset.range N, ‖T ((S ^ k) y)‖ ^ 2 :=
            Finset.sum_le_sum (fun k hk =>
              pow_le_pow_left₀ (norm_nonneg _) (hmono_le (le_of_lt (Finset.mem_range.mp hk))) 2)
        _ ≤ ‖y‖ ^ 2 := htele N
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((R * ‖y‖ / ε) ^ 2)
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hGy : (S ^ N) (G y) = R • T ((S ^ N) y) := by
      rw [← hS_pow_T N y]
      have h1 : G y = R • T y := by
        dsimp only [T]
        rw [smul_apply, smul_smul, mul_one_div_cancel (ne_of_gt hRpos), one_smul]
      rw [h1, map_smul]
    rw [hGy, norm_smul, Real.norm_of_nonneg (le_of_lt hRpos)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hsq : (R * ‖T ((S ^ N) y)‖) ^ 2 < ε ^ 2 := by
      have h1 : ‖T ((S ^ N) y)‖ ^ 2 ≤ ‖y‖ ^ 2 / N := (le_div_iff₀ hNpos).mpr (by linarith [hrate N])
      have h2 : (R * ‖T ((S ^ N) y)‖) ^ 2 ≤ R ^ 2 * (‖y‖ ^ 2 / N) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
      have h3 : (R * ‖y‖ / ε) ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (show N₀ ≤ N by omega))
      have h4 : R ^ 2 * (‖y‖ ^ 2 / N) < ε ^ 2 := by
        rw [mul_div_assoc', div_lt_iff₀ hNpos]
        rw [div_pow, mul_pow, div_lt_iff₀ (sq_pos_of_pos hε)] at h3
        linarith
      linarith
    nlinarith [norm_nonneg (T ((S ^ N) y))]
  set K : Submodule ℝ GramSpace := LinearMap.ker G.toLinearMap
  have : K.HasOrthogonalProjection := ker_hasOrthogonalProjection G
  set u₀ : GramSpace := K.starProjection u
  set u₁ : GramSpace := u - u₀
  have hu₀_mem : u₀ ∈ K := by
    have hmem : K.starProjection u = (K.orthogonalProjectionOnto u : GramSpace) := rfl
    rw [show u₀ = K.starProjection u from rfl, hmem]
    exact (K.orthogonalProjectionOnto u).2
  have hu₀_ker : G u₀ = 0 := hu₀_mem
  have hu₁_orth : u₁ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal u
  have hker_eq : (LinearMap.range G.toLinearMap)ᗮ = K := by
    ext x
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, K, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    constructor
    · intro h
      have h0 := h (G (G x)) ⟨G x, rfl⟩
      rw [hsym, real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rintro hx _ ⟨y, rfl⟩
      rw [hsym, hx, inner_zero_right]
  have hu₁_cl : u₁ ∈ (LinearMap.range G.toLinearMap).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hker_eq]
    exact hu₁_orth
  have hu₁_tendsto : Tendsto (fun N : ℕ => ‖(S ^ N) u₁‖) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem : u₁ ∈ closure (LinearMap.range G.toLinearMap : Set GramSpace) := hu₁_cl
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨w, hw, hdist⟩ := hmem (ε / 2) (by linarith)
    obtain ⟨y, rfl⟩ := hw
    have hd := Metric.tendsto_atTop.mp (hdecay_range y) (ε / 2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := hd
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have htri : ‖(S ^ N) u₁‖ ≤ ‖(S ^ N) (u₁ - G y)‖ + ‖(S ^ N) (G y)‖ := by
      have heq : (S ^ N) u₁ = (S ^ N) (u₁ - G y) + (S ^ N) (G y) := by
        rw [← map_add, sub_add_cancel]
      rw [heq]; exact norm_add_le _ _
    have h1 : ‖(S ^ N) (u₁ - G y)‖ ≤ ‖u₁ - G y‖ := hS_pow_le N _
    have h2 : ‖u₁ - G y‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
    have h3 : ‖(S ^ N) (G y)‖ < ε / 2 := by
      have := hN₀ N hN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    linarith
  have hS_fix : ∀ N : ℕ, (S ^ N) u₀ = u₀ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ']
      change S ((S ^ N) u₀) = u₀
      rw [ih]
      dsimp only [S, T]
      simp [hu₀_ker]
  have hS_orth : ∀ N : ℕ, (S ^ N) u₁ ∈ Kᗮ := by
    intro N
    induction N with
    | zero => simpa using hu₁_orth
    | succ N ih =>
      rw [pow_succ']
      intro x hx
      have hGx : G x = 0 := hx
      have hSx : S x = x := by dsimp only [S, T]; simp [hGx]
      have hSsym : ∀ a b, ⟪S a, b⟫ = ⟪a, S b⟫ := by
        intro a b; dsimp only [S]
        change ⟪a - T a, b⟫ = ⟪a, b - T b⟫
        rw [inner_sub_left, inner_sub_right, hT_sym]
      change ⟪x, S ((S ^ N) u₁)⟫ = 0
      rw [← hSsym, hSx]
      exact ih x hx
  have hpyth : ∀ N : ℕ, ‖(S ^ N) u‖ ^ 2 = ‖u₀‖ ^ 2 + ‖(S ^ N) u₁‖ ^ 2 := by
    intro N
    have hu_eq : u = u₀ + u₁ := by simp [u₁]
    rw [hu_eq, map_add, hS_fix N, norm_add_sq_real]
    have horth : ⟪u₀, (S ^ N) u₁⟫ = 0 := hS_orth N u₀ hu₀_mem
    rw [horth]; ring
  have hlim : Tendsto (fun N : ℕ => ‖u₀‖ ^ 2 + ‖(S ^ N) u₁‖ ^ 2) atTop (nhds (‖u₀‖ ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hu₁_tendsto.pow 2)
  simpa [hpyth, u₀] using hlim

/-- Orthogonal projection of `probeV` onto `ker gramOp`. -/
noncomputable def kerProjV : GramSpace :=
  haveI := ker_hasOrthogonalProjection gramOp
  (LinearMap.ker gramOp.toLinearMap).starProjection probeV

/-- **Pillar 1.1 — Exact convergence of the Gram–Hankel variational ratio to `‖P_{ker G} v‖²`.** -/
theorem gram_hankel_tendsto_proj_ker :
    Tendsto gramHankelRatio atTop (nhds (‖kerProjV‖ ^ 2)) := by
  set K : Submodule ℝ GramSpace := LinearMap.ker gramOp.toLinearMap
  have : K.HasOrthogonalProjection := ker_hasOrthogonalProjection gramOp
  set L : ℝ := ‖K.starProjection probeV‖ ^ 2
  have hlower_poly : ∀ (p : Polynomial ℝ), p.eval 0 = 1 →
      L ≤ ‖(Polynomial.aeval gramOp p) probeV‖ ^ 2 := by
    intro p hp0
    have hdiv : Polynomial.X ∣ p - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, hp0]
      simp
    obtain ⟨q, hq⟩ := hdiv
    have hp_eq : p = 1 + Polynomial.X * q := by linear_combination hq
    have hval : (Polynomial.aeval gramOp p) probeV =
        probeV + gramOp ((Polynomial.aeval gramOp q) probeV) := by
      rw [hp_eq, map_add, map_one, map_mul, Polynomial.aeval_X]
      simp
    set w : GramSpace := gramOp ((Polynomial.aeval gramOp q) probeV)
    have hw_orth : w ∈ Kᗮ := by
      intro x hx
      have hGx : gramOpGen 3 2 (by decide) x = 0 := hx
      dsimp only [w]
      rw [real_inner_comm]
      exact (gramOpGen_symm 3 2 (by decide) _ x).trans (by rw [hGx, inner_zero_right])
    have hproj_w : K.starProjection w = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using hw_orth)
    have hproj : K.starProjection (probeV + w) = K.starProjection probeV := by
      rw [map_add, hproj_w, add_zero]
    have hmem : K.starProjection (probeV + w) ∈ K :=
      (K.orthogonalProjectionOnto (probeV + w)).2
    have hpyth : ‖probeV + w‖ ^ 2 =
        ‖K.starProjection (probeV + w)‖ ^ 2 +
        ‖(probeV + w) - K.starProjection (probeV + w)‖ ^ 2 := by
      have heq : probeV + w = K.starProjection (probeV + w) +
          ((probeV + w) - K.starProjection (probeV + w)) := by abel
      conv_lhs => rw [heq]
      rw [norm_add_sq_real]
      have h0 : ⟪K.starProjection (probeV + w),
          (probeV + w) - K.starProjection (probeV + w)⟫ = 0 :=
        K.sub_starProjection_mem_orthogonal (probeV + w) _ hmem
      rw [h0]; ring
    rw [hval, hpyth, hproj]
    linarith [sq_nonneg ‖(probeV + w) - K.starProjection probeV‖]
  have hlower : ∀ N : ℕ, L ≤ gramHankelRatio N := by
    intro N
    unfold gramHankelRatio
    have : Nonempty { p : Polynomial ℝ // p.natDegree ≤ N ∧ p.eval 0 = 1 } :=
      ⟨⟨1, by simp, by simp⟩⟩
    exact le_ciInf (fun p => hlower_poly p.1 p.2.2)
  set R : ℝ := ‖gramOp‖ + 1
  have hupper : ∀ N : ℕ, gramHankelRatio N ≤ ‖((1 - (1 / R) • gramOp) ^ N) probeV‖ ^ 2 := by
    intro N
    let pN : Polynomial ℝ := (1 - Polynomial.C (1 / R) * Polynomial.X) ^ N
    have hdeg : pN.natDegree ≤ N := by
      calc pN.natDegree ≤ N * (1 - Polynomial.C (1 / R) * Polynomial.X).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ N * 1 := Nat.mul_le_mul_left N (by
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
            exact le_trans Polynomial.natDegree_mul_le (by simp))
        _ = N := mul_one N
    have hev : pN.eval 0 = 1 := by simp [pN]
    have haeval : Polynomial.aeval gramOp pN = (1 - (1 / R) • gramOp) ^ N := by
      dsimp only [pN]
      rw [map_pow, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hbdd : BddBelow (Set.range (fun p : { p : Polynomial ℝ // p.natDegree ≤ N ∧ p.eval 0 = 1 } =>
        ‖(Polynomial.aeval gramOp p.1) probeV‖ ^ 2)) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; positivity⟩
    have hle := ciInf_le hbdd ⟨pN, hdeg, hev⟩
    simpa [gramHankelRatio, haeval] using hle
  have ht := psd_iter_tendsto_proj_ker gramOp (gramOpGen_symm 3 2 (by decide))
    (gramOpGen_nonneg 3 2 (by decide)) R le_rfl probeV
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hlower hupper

/-! ### 1.2 Exact defect formula & global equivalence with `Collatz.Conjecture` -/

private theorem mem_ker_gramOp_iff (u : GramSpace) :
    u ∈ LinearMap.ker gramOp.toLinearMap ↔
      (∀ r ≥ 1, 2 * u (Sum.inl (2 * r)) = u (Sum.inl r)) ∧
      (∀ r ≥ 1, 2 * u (Sum.inl (2 * r - 1)) = 3 * u (Sum.inl (3 * r - 1))) ∧
      (∀ m ≥ 1, weightedCurr (fun k => u (Sum.inr k)) m =
        weightedCurr (fun k => u (Sum.inr k)) (2 * m) +
        if m % 3 = 2 then weightedCurr (fun k => u (Sum.inr k)) ((2 * m - 1) / 3) else 0) := by
  have hker : u ∈ LinearMap.ker gramOp.toLinearMap ↔ blockOp u = 0 := by
    change gramOp u = 0 ↔ blockOp u = 0
    constructor
    · intro h
      have h0 : ‖blockOp u‖ ^ 2 = 0 := by
        change ‖blockOpGen 3 2 (by decide) u‖ ^ 2 = 0
        rw [← gramOpGen_inner_self_eq 3 2 (by decide)]
        change ⟪gramOp u, u⟫ = 0
        rw [h, inner_zero_left]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · intro h
      change (blockOp.adjoint.comp blockOp) u = 0
      rw [ContinuousLinearMap.comp_apply, h, map_zero]
  rw [hker]
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hc : (blockOp u) (Sum.inl (2 * r)) = 0 := by rw [h0]; rfl
      change divRaw 3 2 (fun k => u (Sum.inl k)) (2 * r) = 0 at hc
      have hne : 2 * r ≠ 0 := by omega
      have hpar : (2 * r) % 2 = 0 := by omega
      have hT : genT 3 2 (2 * r) = r := by unfold genT; simp [hpar]
      unfold divRaw multGen at hc
      rw [ite_eq_right hne, ite_eq_left hpar, hT] at hc
      linarith
    · intro r hr
      have hc : (blockOp u) (Sum.inl (2 * r - 1)) = 0 := by rw [h0]; rfl
      change divRaw 3 2 (fun k => u (Sum.inl k)) (2 * r - 1) = 0 at hc
      have hne : 2 * r - 1 ≠ 0 := by omega
      have hpar : ¬ (2 * r - 1) % 2 = 0 := by omega
      have hT : genT 3 2 (2 * r - 1) = 3 * r - 1 := by
        unfold genT; rw [ite_eq_right hpar]; omega
      unfold divRaw multGen at hc
      rw [ite_eq_right hne, ite_eq_right hpar, hT] at hc
      norm_num at hc; linarith
    · intro m hm
      have hc : (blockOp u) (Sum.inr m) = 0 := by rw [h0]; rfl
      change currRaw (fun k => u (Sum.inr k)) m = 0 at hc
      have hne : m ≠ 0 := by omega
      unfold currRaw at hc
      rw [ite_eq_right hne] at hc
      linarith
  · rintro ⟨hev, hodd, hcurr⟩
    ext i
    cases i with
    | inl n =>
      change divRaw 3 2 (fun k => u (Sum.inl k)) n = 0
      unfold divRaw
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [ite_eq_right hn0]
        by_cases hpar : n % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
          have hr : 1 ≤ r := by omega
          have hT : genT 3 2 (2 * r) = r := by unfold genT; simp
          unfold multGen; rw [ite_eq_left hpar, hT]
          linarith [hev r hr]
        · obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ n = 2 * r - 1 := ⟨(n + 1) / 2, by omega, by omega⟩
          have hT : genT 3 2 (2 * r - 1) = 3 * r - 1 := by
            unfold genT; rw [ite_eq_right hpar]; omega
          unfold multGen; rw [ite_eq_right hpar, hT]
          norm_num; linarith [hodd r hr]
    | inr m =>
      change currRaw (fun k => u (Sum.inr k)) m = 0
      unfold currRaw
      by_cases hm0 : m = 0
      · simp [hm0]
      · rw [ite_eq_right hm0]
        linarith [hcurr m (by omega)]

private theorem proj_norm_sq_ge_of_mem_ker (u : GramSpace)
    (hu : u ∈ LinearMap.ker gramOp.toLinearMap) (hne : u ≠ 0) :
    ⟪u, probeV⟫ ^ 2 / ‖u‖ ^ 2 ≤ ‖kerProjV‖ ^ 2 := by
  set K : Submodule ℝ GramSpace := LinearMap.ker gramOp.toLinearMap
  have : K.HasOrthogonalProjection := ker_hasOrthogonalProjection gramOp
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [div_le_iff₀ hu_pos]
  have heq : ⟪u, probeV⟫ = ⟪u, kerProjV⟫ := by
    have h0 : ⟪probeV - K.starProjection probeV, u⟫ = 0 := K.starProjection_inner_eq_zero probeV u hu
    rw [inner_sub_left] at h0
    have h1 : ⟪probeV, u⟫ = ⟪K.starProjection probeV, u⟫ := by linarith
    change ⟪u, probeV⟫ = ⟪u, K.starProjection probeV⟫
    rw [real_inner_comm, h1, real_inner_comm]
  rw [heq]
  have hcs := abs_real_inner_le_norm u kerProjV
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow] at hsq
  linarith

/-- Two positive integers lie in the same undirected `T`-component. -/
def sameShortcutComp (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ ∃ a b : ℕ, (T^[a]) m = (T^[b]) n

/-- Canonical `GramSpace` divergence mode supported on the `T`-component of `n₀`. -/
noncomputable def divCompMode (n₀ : ℕ) : GramSpace :=
  ⟨fun i => match i with
    | Sum.inl n => if sameShortcutComp n n₀ then zeroMode n else 0
    | Sum.inr _ => 0,
   gramSpace_memℓp_of_summable_sq <| summable_sum_of_parts
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      dsimp only; split_ifs
      · exact le_rfl
      · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity)
      divergent_zero_mode_spec.1)
    (by simp)⟩

/-- Canonical `GramSpace` cycle mode supported on a finite nontrivial `T`-cycle `C`. -/
noncomputable def cycleCompMode (C : Finset ℕ) : GramSpace :=
  ⟨fun i => match i with
    | Sum.inl _ => 0
    | Sum.inr n => if n ∈ C then (2 : ℝ) ^ n else 0,
   gramSpace_memℓp_of_summable_sq <| summable_sum_of_parts
    (by simp)
    (summable_of_ne_finset_zero (s := C) (fun n hn => by dsimp only; simp [hn]))⟩

private theorem divCompMode_mem_ker (n₀ : ℕ) :
    divCompMode n₀ ∈ LinearMap.ker gramOp.toLinearMap := by
  rw [mem_ker_gramOp_iff]
  have hspec := divergent_zero_mode_spec
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    change 2 * (if sameShortcutComp (2 * r) n₀ then zeroMode (2 * r) else 0) =
      if sameShortcutComp r n₀ then zeroMode r else 0
    have hiff : sameShortcutComp (2 * r) n₀ ↔ sameShortcutComp r n₀ := by
      unfold sameShortcutComp
      constructor
      · rintro ⟨_, hn₀, a, b, hab⟩
        refine ⟨by omega, hn₀, ?_⟩
        cases a with
        | zero =>
          refine ⟨0, b + 1, ?_⟩
          simp only [Function.iterate_zero_apply] at hab ⊢
          rw [Function.iterate_succ_apply', ← hab]
          unfold T; simp
        | succ a =>
          refine ⟨a, b, ?_⟩
          rw [Function.iterate_succ_apply] at hab
          have hT : T (2 * r) = r := by unfold T; simp
          rwa [hT] at hab
      · rintro ⟨_, hn₀, a, b, hab⟩
        refine ⟨by omega, hn₀, a + 1, b, ?_⟩
        rw [Function.iterate_succ_apply]
        have hT : T (2 * r) = r := by unfold T; simp
        rwa [hT]
    by_cases h : sameShortcutComp r n₀
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      exact hspec.2.2.1 r hr
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; ring
  · intro r hr
    change 2 * (if sameShortcutComp (2 * r - 1) n₀ then zeroMode (2 * r - 1) else 0) =
      3 * (if sameShortcutComp (3 * r - 1) n₀ then zeroMode (3 * r - 1) else 0)
    have hT : T (2 * r - 1) = 3 * r - 1 := by
      unfold T
      have hpar : ¬ (2 * r - 1) % 2 = 0 := by omega
      rw [ite_eq_right hpar]; omega
    have hiff : sameShortcutComp (2 * r - 1) n₀ ↔ sameShortcutComp (3 * r - 1) n₀ := by
      unfold sameShortcutComp
      constructor
      · rintro ⟨_, hn₀, a, b, hab⟩
        refine ⟨by omega, hn₀, ?_⟩
        cases a with
        | zero =>
          refine ⟨0, b + 1, ?_⟩
          simp only [Function.iterate_zero_apply] at hab ⊢
          rw [Function.iterate_succ_apply', ← hab, hT]
        | succ a =>
          refine ⟨a, b, ?_⟩
          rw [Function.iterate_succ_apply, hT] at hab
          exact hab
      · rintro ⟨_, hn₀, a, b, hab⟩
        refine ⟨by omega, hn₀, a + 1, b, ?_⟩
        rw [Function.iterate_succ_apply, hT]
        exact hab
    by_cases h : sameShortcutComp (3 * r - 1) n₀
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      exact hspec.2.2.2.1 r hr
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; ring
  · intro m _
    simp [divCompMode, weightedCurr]

private theorem cycleCompMode_mem_ker (C : Finset ℕ) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (himg : C.image T = C) :
    cycleCompMode C ∈ LinearMap.ker gramOp.toLinearMap := by
  have hinj : Set.InjOn T (C : Set ℕ) := Finset.card_image_iff.mp (by rw [himg])
  have hclosed : ∀ m ∈ C, T m ∈ C := by
    intro m hm; rw [← himg]; exact Finset.mem_image_of_mem T hm
  have hpre : ∀ m ∈ C, ∃ n ∈ C, T n = m := by
    intro m hm; rw [← himg] at hm; exact Finset.mem_image.mp hm
  rw [mem_ker_gramOp_iff]
  refine ⟨fun _ _ => by simp [cycleCompMode], fun _ _ => by simp [cycleCompMode], ?_⟩
  intro m hm
  have hw : ∀ k : ℕ, weightedCurr (fun n => cycleCompMode C (Sum.inr n)) k =
      if k ∈ C then 1 else 0 := by
    intro k
    change weightedCurr (fun n => if n ∈ C then (2 : ℝ) ^ n else 0) k = _
    unfold weightedCurr
    by_cases hk1 : k ≤ 1
    · have hkC : k ∉ C := by
        intro hmem
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> contradiction
      simp [hk1, hkC]
    · rw [ite_eq_right hk1]
      by_cases hkC : k ∈ C
      · simp only [hkC, ↓reduceIte]
        rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      · simp [hkC]
  rw [hw m, hw (2 * m)]
  have hT2m : T (2 * m) = m := by unfold T; simp
  have hTodd : m % 3 = 2 → T ((2 * m - 1) / 3) = m := by
    intro h3; unfold T
    have hpar : ¬ ((2 * m - 1) / 3) % 2 = 0 := by omega
    rw [ite_eq_right hpar]; omega
  by_cases hmC : m ∈ C
  · obtain ⟨n, hnC, hnm⟩ := hpre m hmC
    have hcases : n = 2 * m ∨ (m % 3 = 2 ∧ n = (2 * m - 1) / 3) := by
      unfold T at hnm; split_ifs at hnm <;> omega
    rcases hcases with rfl | ⟨h3, rfl⟩
    · have hodd_not : m % 3 = 2 → (2 * m - 1) / 3 ∉ C := by
        intro h3 hmem
        have := hinj (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr hnC) (by rw [hTodd h3, hT2m])
        omega
      by_cases h3 : m % 3 = 2
      · rw [ite_eq_left h3, hw, ite_eq_left hmC, ite_eq_left hnC, ite_eq_right (hodd_not h3)]; ring
      · rw [ite_eq_right h3, ite_eq_left hmC, ite_eq_left hnC]; ring
    · have h2m_not : 2 * m ∉ C := by
        intro hmem
        have := hinj (Finset.mem_coe.mpr hnC) (Finset.mem_coe.mpr hmem) (by rw [hTodd h3, hT2m])
        omega
      rw [ite_eq_left h3, hw, ite_eq_left hmC, ite_eq_right h2m_not, ite_eq_left hnC]; ring
  · have h2m_not : 2 * m ∉ C := fun hmem => hmC (hT2m ▸ hclosed _ hmem)
    by_cases h3 : m % 3 = 2
    · have hodd_not : (2 * m - 1) / 3 ∉ C := fun hmem => hmC (hTodd h3 ▸ hclosed _ hmem)
      rw [ite_eq_left h3, hw, ite_eq_right hmC, ite_eq_right h2m_not, ite_eq_right hodd_not]; ring
    · rw [ite_eq_right h3, ite_eq_right hmC, ite_eq_right h2m_not]; ring

/-- **Pillar 1.2 — Exact positive defect formula per divergent component and per nontrivial cycle.** -/
theorem gram_hankel_exact_defect_formula :
    (∀ n₀ : ℕ, 0 < n₀ → ¬ BddAbove (Set.range (fun k => Collatz.iter k n₀)) →
      0 < (∑' n : ℕ, if sameShortcutComp n n₀ then (1 / 2 : ℝ) ^ n * zeroMode n else 0) ^ 2 /
          (∑' n : ℕ, if sameShortcutComp n n₀ then (zeroMode n) ^ 2 else 0) ∧
      (∑' n : ℕ, if sameShortcutComp n n₀ then (1 / 2 : ℝ) ^ n * zeroMode n else 0) ^ 2 /
          (∑' n : ℕ, if sameShortcutComp n n₀ then (zeroMode n) ^ 2 else 0) ≤
        ‖kerProjV‖ ^ 2) ∧
    (∀ C : Finset ℕ, C.Nonempty → 0 ∉ C → 1 ∉ C → C.image T = C →
      0 < (C.card : ℝ) ^ 2 / (∑ n ∈ C, (4 : ℝ) ^ n) ∧
      (C.card : ℝ) ^ 2 / (∑ n ∈ C, (4 : ℝ) ^ n) ≤ ‖kerProjV‖ ^ 2) := by
  constructor
  · intro n₀ hn₀ hdiv
    set u := divCompMode n₀
    have hu_ker := divCompMode_mem_ker n₀
    have hself : sameShortcutComp n₀ n₀ := ⟨hn₀, hn₀, 0, 0, rfl⟩
    have hz_pos : 0 < zeroMode n₀ := divergent_zero_mode_spec.2.2.2.2 n₀ hn₀ hdiv
    have hu_ne : u ≠ 0 := by
      intro h0
      have : u (Sum.inl n₀) = 0 := by rw [h0]; rfl
      change (if sameShortcutComp n₀ n₀ then zeroMode n₀ else 0) = 0 at this
      rw [ite_eq_left hself] at this
      linarith
    have hnorm : ‖u‖ ^ 2 = ∑' n : ℕ, if sameShortcutComp n n₀ then (zeroMode n) ^ 2 else 0 := by
      rw [gramSpace_norm_sq_split]
      have hr : (∑' n : ℕ, (u (Sum.inr n)) ^ 2) = 0 := by simp [u, divCompMode]
      rw [hr, add_zero]
      congr 1; funext n
      change (if sameShortcutComp n n₀ then zeroMode n else 0) ^ 2 = _
      split_ifs <;> simp
    have hinner : ⟪u, probeV⟫ =
        ∑' n : ℕ, if sameShortcutComp n n₀ then (1 / 2 : ℝ) ^ n * zeroMode n else 0 := by
      rw [gramSpace_inner_split]
      have hr : (∑' n : ℕ, u (Sum.inr n) * probeV (Sum.inr n)) = 0 := by simp [u, divCompMode]
      rw [hr, add_zero]
      congr 1; funext n
      change (if sameShortcutComp n n₀ then zeroMode n else 0) *
        (if n = 0 then 0 else (1 / 2 : ℝ) ^ n) = _
      by_cases h : sameShortcutComp n n₀
      · have hn_ne : n ≠ 0 := by have := h.1; omega
        simp [h, hn_ne, mul_comm]
      · simp [h]
    have hnorm_pos : 0 < ∑' n : ℕ, if sameShortcutComp n n₀ then (zeroMode n) ^ 2 else 0 := by
      rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hinner_pos : 0 < ∑' n : ℕ, if sameShortcutComp n n₀ then (1 / 2 : ℝ) ^ n * zeroMode n else 0 := by
      have hsum : Summable (fun n : ℕ => if sameShortcutComp n n₀ then (1 / 2 : ℝ) ^ n * zeroMode n else 0) := by
        refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
        · split_ifs
          · exact mul_nonneg (by positivity) (divergent_zero_mode_spec.2.1 n).1
          · exact le_rfl
        · split_ifs with h
          · have hle := (divergent_zero_mode_spec.2.1 n).2
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1
            have h1 : zeroMode n ≤ 1 := le_trans hle (div_le_one_of_le₀ hn1 (by positivity))
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
          · positivity
      have hterm := Summable.le_tsum hsum n₀ (fun n _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (divergent_zero_mode_spec.2.1 n).1
        · exact le_rfl)
      rw [ite_eq_left hself] at hterm
      have hp : 0 < (1 / 2 : ℝ) ^ n₀ * zeroMode n₀ := by positivity
      linarith
    refine ⟨div_pos (sq_pos_of_pos hinner_pos) hnorm_pos, ?_⟩
    rw [← hinner, ← hnorm]
    exact proj_norm_sq_ge_of_mem_ker u hu_ker hu_ne
  · intro C hneC h0 h1 himg
    set u := cycleCompMode C
    have hu_ker := cycleCompMode_mem_ker C h0 h1 himg
    obtain ⟨p, hp⟩ := hneC
    have hu_ne : u ≠ 0 := by
      intro hzero
      have : u (Sum.inr p) = 0 := by rw [hzero]; rfl
      change (if p ∈ C then (2 : ℝ) ^ p else 0) = 0 at this
      rw [ite_eq_left hp] at this
      exact absurd this (by positivity)
    have hnorm : ‖u‖ ^ 2 = ∑ n ∈ C, (4 : ℝ) ^ n := by
      rw [gramSpace_norm_sq_split]
      have hl : (∑' n : ℕ, (u (Sum.inl n)) ^ 2) = 0 := by simp [u, cycleCompMode]
      rw [hl, zero_add]
      rw [tsum_eq_sum (s := C) (fun n hn => by change (if n ∈ C then (2 : ℝ) ^ n else 0) ^ 2 = 0; simp [hn])]
      apply Finset.sum_congr rfl
      intro n hn
      change (if n ∈ C then (2 : ℝ) ^ n else 0) ^ 2 = (4 : ℝ) ^ n
      rw [ite_eq_left hn, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have hinner : ⟪u, probeV⟫ = (C.card : ℝ) := by
      rw [gramSpace_inner_split]
      have hl : (∑' n : ℕ, u (Sum.inl n) * probeV (Sum.inl n)) = 0 := by simp [u, cycleCompMode]
      rw [hl, zero_add]
      rw [tsum_eq_sum (s := C) (fun n hn => by
        change (if n ∈ C then (2 : ℝ) ^ n else 0) * _ = 0; simp [hn])]
      have hterm : ∀ n ∈ C, u (Sum.inr n) * probeV (Sum.inr n) = 1 := by
        intro n hn
        change (if n ∈ C then (2 : ℝ) ^ n else 0) * (if n ≤ 1 then 0 else (1 / 2 : ℝ) ^ n) = 1
        have hn2 : ¬ n ≤ 1 := by
          intro hle
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl <;> contradiction
        rw [ite_eq_left hn, ite_eq_right hn2, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨p, hp⟩)
    have hden_pos : 0 < ∑ n ∈ C, (4 : ℝ) ^ n := by
      rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    refine ⟨div_pos (sq_pos_of_pos hcard_pos) hden_pos, ?_⟩
    rw [← hinner, ← hnorm]
    exact proj_norm_sq_ge_of_mem_ker u hu_ker hu_ne

private theorem iter_add_37a (a b m : ℕ) :
    Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
  induction a generalizing m with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step m)

/-- **Pillar 1.3 — Exact global Gram–Hankel equivalence with frozen `Collatz.Conjecture`.** -/
theorem collatz_conjecture_iff_gram_hankel_vanishes :
    Collatz.Conjecture ↔ Tendsto gramHankelRatio atTop (nhds 0) := by
  set K : Submodule ℝ GramSpace := LinearMap.ker gramOp.toLinearMap
  have : K.HasOrthogonalProjection := ker_hasOrthogonalProjection gramOp
  have htend := gram_hankel_tendsto_proj_ker
  constructor
  · intro hconj
    have hcomb := combined_arithmetic_operators_iff_conjecture.mp hconj
    have horth : probeV ∈ Kᗮ := by
      intro u hu
      obtain ⟨hev, hodd, hcurr⟩ := (mem_ker_gramOp_iff u).mp hu
      have hdiv0 : ∀ n ≥ 1, u (Sum.inl n) = 0 :=
        hcomb.1 (fun n => u (Sum.inl n)) (gramSpace_summable_sq_inl u) hev hodd
      have hcurr_sum : Summable (fun n : ℕ => |weightedCurr (fun k => u (Sum.inr k)) n|) := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
          (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).add
            (gramSpace_summable_sq_inr u)).div_const 2)
        unfold weightedCurr
        split_ifs
        · rw [abs_zero]; positivity
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          have hsq : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
          nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ n - |u (Sum.inr n)|), sq_abs (u (Sum.inr n))]
      have hcurr0 : ∀ m ≥ 1, weightedCurr (fun k => u (Sum.inr k)) m = 0 :=
        hcomb.2 _ hcurr_sum (by simp [weightedCurr]) (by simp [weightedCurr]) hcurr
      rw [gramSpace_inner_split]
      have hl : (∑' n : ℕ, u (Sum.inl n) * probeV (Sum.inl n)) = 0 := by
        have hz : ∀ n : ℕ, u (Sum.inl n) * probeV (Sum.inl n) = 0 := by
          intro n
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [probeV]
          · rw [hdiv0 n hn, zero_mul]
        simp [hz]
      have hr : (∑' n : ℕ, u (Sum.inr n) * probeV (Sum.inr n)) = 0 := by
        have hz : ∀ n : ℕ, u (Sum.inr n) * probeV (Sum.inr n) = 0 := by
          intro n
          by_cases hn : n ≤ 1
          · simp [probeV, hn]
          · have h1 := hcurr0 n (by omega)
            unfold weightedCurr at h1
            rw [ite_eq_right hn] at h1
            have hu0 : u (Sum.inr n) = 0 := by
              rcases mul_eq_zero.mp h1 with hpow | hu0
              · exact absurd hpow (by positivity)
              · exact hu0
            rw [hu0, zero_mul]
        simp [hz]
      rw [hl, hr, add_zero]
    have hproj0 : kerProjV = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using horth)
    simpa [hproj0] using htend
  · intro hvan
    have hL0 : ‖kerProjV‖ ^ 2 = 0 := tendsto_nhds_unique htend hvan
    rw [conjecture_iff_bounded_and_no_nontrivial_cycles]
    constructor
    · intro n hn
      by_contra hdiv
      have ⟨hpos, hle⟩ := gram_hankel_exact_defect_formula.1 n hn hdiv
      linarith
    · intro x hx ⟨k, hk, hcyc⟩
      by_contra hne
      have hper : ∀ N, Collatz.iter (k * N) x = x := by
        intro N; induction N with
        | zero => rfl
        | succ N ih => rw [Nat.mul_succ, iter_add_37a, ih, hcyc]
      have hbdd : BddAbove (Set.range (fun i => Collatz.iter i x)) := by
        refine ⟨(Finset.range k).sup (fun i => Collatz.iter i x), ?_⟩
        rintro _ ⟨i, rfl⟩
        dsimp only
        have hi : Collatz.iter i x = Collatz.iter (i % k) x := by
          conv_lhs => rw [← Nat.div_add_mod i k]
          rw [iter_add_37a, hper]
        rw [hi]
        exact Finset.le_sup (f := fun i => Collatz.iter i x) (Finset.mem_range.mpr (Nat.mod_lt i hk))
      have hno1 : ∀ i : ℕ, Collatz.iter i x ≠ 1 := by
        intro i hi
        have htriv : ∀ t y, (y = 1 ∨ y = 2 ∨ y = 4) →
            Collatz.iter t y = 1 ∨ Collatz.iter t y = 2 ∨ Collatz.iter t y = 4 := by
          intro t; induction t with
          | zero => intro y hy; exact hy
          | succ t ih => intro y hy; apply ih; rcases hy with rfl | rfl | rfl <;> decide
        have hle : i ≤ k * i := Nat.le_mul_of_pos_left i hk
        have h1 : Collatz.iter (k * i) x = Collatz.iter (k * i - i) (Collatz.iter i x) := by
          rw [← iter_add_37a]; congr 1; omega
        rw [hper i, hi] at h1
        have := htriv (k * i - i) 1 (Or.inl rfl)
        rw [← h1] at this; exact hne this
      have hstep_T : ∀ m, ∃ t, (t = 1 ∨ t = 2) ∧ T m = Collatz.iter t m := by
        intro m
        unfold T
        by_cases hpar : m % 2 = 0
        · exact ⟨1, Or.inl rfl, by simp [Collatz.iter, Collatz.step, hpar]⟩
        · refine ⟨2, Or.inr rfl, ?_⟩
          have h3 : (3 * m + 1) % 2 = 0 := by omega
          simp [Collatz.iter, Collatz.step, hpar, h3]
      have hiter_T_collatz : ∀ s m, ∃ t, (T^[s]) m = Collatz.iter t m := by
        intro s
        induction s with
        | zero => intro m; exact ⟨0, rfl⟩
        | succ s ih =>
          intro m
          obtain ⟨t1, -, ht1⟩ := hstep_T m
          obtain ⟨t2, ht2⟩ := ih (T m)
          refine ⟨t1 + t2, ?_⟩
          rw [Function.iterate_succ_apply, ht2, ht1, iter_add_37a]
      obtain ⟨B, hB⟩ := hbdd
      have hmaps : ∀ s ∈ Finset.range (B + 2), (T^[s]) x ∈ Finset.range (B + 1) := by
        intro s _
        obtain ⟨t, ht⟩ := hiter_T_collatz s x
        rw [Finset.mem_range, ht]
        exact Nat.lt_succ_of_le (hB (Set.mem_range_self t))
      have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
      obtain ⟨a₀, -, b₀, -, hne0, heq0⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      obtain ⟨a, b, hab, heq⟩ : ∃ a b, a < b ∧ (T^[a]) x = (T^[b]) x := by
        rcases Nat.lt_or_gt_of_ne hne0 with h | h
        · exact ⟨a₀, b₀, h, heq0⟩
        · exact ⟨b₀, a₀, h, heq0.symm⟩
      set p := (T^[a]) x
      set P := b - a
      have hP : 0 < P := by omega
      have hperT : (T^[P]) p = p := by
        dsimp only [p, P]
        rw [← Function.iterate_add_apply, show b - a + a = b by omega, ← heq]
      set C : Finset ℕ := (Finset.range P).image (fun i => (T^[i]) p)
      have hneC : C.Nonempty := ⟨p, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hP, rfl⟩⟩
      have hmem_pos_ne1 : ∀ i, 0 < (T^[i]) p ∧ (T^[i]) p ≠ 1 := by
        intro i
        have hstep_pos : ∀ {m}, 0 < m → 0 < Collatz.step m := fun {m} hm => by
          unfold Collatz.step; split_ifs <;> omega
        have hiter_pos : ∀ t {m}, 0 < m → 0 < Collatz.iter t m := by
          intro t; induction t with
          | zero => intro m hm; exact hm
          | succ t ih => intro m hm; exact ih (hstep_pos hm)
        obtain ⟨t, ht⟩ := hiter_T_collatz (i + a) x
        have heqi : (T^[i]) p = Collatz.iter t x := by
          dsimp only [p]; rw [← Function.iterate_add_apply]; exact ht
        rw [heqi]; exact ⟨hiter_pos t hx, hno1 t⟩
      have h0C : 0 ∉ C := by
        intro hm; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
        have := (hmem_pos_ne1 i).1; omega
      have h1C : 1 ∉ C := by
        intro hm; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
        exact (hmem_pos_ne1 i).2 hi
      have himg : C.image T = C := by
        ext m; rw [Finset.mem_image]
        constructor
        · rintro ⟨n, hn, rfl⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
          rw [Finset.mem_range] at hi
          have hstep_eq : T ((T^[i]) p) = (T^[i + 1]) p := (Function.iterate_succ_apply' T i p).symm
          rw [hstep_eq]
          by_cases hlast : i + 1 < P
          · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hlast, rfl⟩
          · rw [show i + 1 = P by omega, hperT]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hP, rfl⟩
        · intro hm
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          rw [Finset.mem_range] at hi
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · refine ⟨(T^[P - 1]) p, Finset.mem_image.mpr ⟨P - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
            have h1 : T ((T^[P - 1]) p) = (T^[P - 1 + 1]) p := (Function.iterate_succ_apply' T (P - 1) p).symm
            rw [h1, show P - 1 + 1 = P by omega, hperT]; rfl
          · refine ⟨(T^[i - 1]) p, Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
            have h1 : T ((T^[i - 1]) p) = (T^[i - 1 + 1]) p := (Function.iterate_succ_apply' T (i - 1) p).symm
            rw [h1, show i - 1 + 1 = i by omega]
      have ⟨hpos, hle⟩ := gram_hankel_exact_defect_formula.2 C hneC h0C h1C himg
      linarith

/-! ### 1.3 Universal finite-`N` strict positivity barrier on all four control maps -/

private theorem gramOpGen_ray_formula (a s : ℕ) (ha : 1 ≤ a) (hndvd : ¬ a ∣ s)
    (u : GramSpace) (r : ℕ) (hr : 1 ≤ r) :
    (gramOpGen a s ha u) (Sum.inl (a * 2 ^ r)) =
      (5 / 4 : ℝ) * u (Sum.inl (a * 2 ^ r))
      - (1 / 2 : ℝ) * u (Sum.inl (a * 2 ^ (r - 1)))
      - (1 / 2 : ℝ) * u (Sum.inl (a * 2 ^ (r + 1))) := by
  set n : ℕ := a * 2 ^ r
  have hn_pos : 0 < n := by positivity
  have hn_even : n % 2 = 0 := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    dsimp only [n]
    rw [show a * 2 ^ (r' + 1) = 2 * (a * 2 ^ r') by rw [pow_succ]; ring]
    exact Nat.mul_mod_right 2 _
  have hhalf : n / 2 = a * 2 ^ (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    dsimp only [n]
    rw [show a * 2 ^ (r' + 1) = 2 * (a * 2 ^ r') by rw [pow_succ]; ring,
      Nat.mul_div_right _ (by decide : 0 < 2), Nat.add_sub_cancel]
  have hdouble : 2 * n = a * 2 ^ (r + 1) := by
    dsimp only [n]; rw [pow_succ]; ring
  set e : GramSpace := lp.single 2 (Sum.inl n) (1 : ℝ)
  have hcoord : (gramOpGen a s ha u) (Sum.inl n) = ⟪gramOpGen a s ha u, e⟫ := by
    rw [gramSpace_inner_eq]
    rw [tsum_eq_single (Sum.inl n)]
    · simp [e, lp.single_apply]
    · intro i hi
      simp [e, lp.single_apply, hi]
  rw [hcoord, gramOpGen_inner_eq, gramSpace_inner_split]
  have hAe_inr : ∀ m : ℕ, (blockOpGen a s ha e) (Sum.inr m) = 0 := by
    intro m
    change currRaw (fun k => e (Sum.inr k)) m = 0
    have hz : ∀ k, e (Sum.inr k) = 0 := fun k => by simp [e, lp.single_apply]
    unfold currRaw weightedCurr
    simp [hz]
  have hr0 : (∑' m : ℕ, (blockOpGen a s ha u) (Sum.inr m) * (blockOpGen a s ha e) (Sum.inr m)) = 0 := by
    simp [hAe_inr]
  rw [hr0, add_zero]
  have hAe_inl : ∀ k : ℕ, (blockOpGen a s ha e) (Sum.inl k) =
      (if k = n then 1 else 0) - (if k = 2 * n then 1 / 2 else 0) := by
    intro k
    change divRaw a s (fun j => e (Sum.inl j)) k = _
    have hek : ∀ j, e (Sum.inl j) = if j = n then 1 else 0 := fun j => by
      dsimp only [e]
      rw [lp.coeFn_single]
      by_cases hjn : j = n
      · subst hjn; simp
      · simp [hjn]
    unfold divRaw
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (0 : ℕ) ≠ n := by omega
      have h2 : (0 : ℕ) ≠ 2 * n := by omega
      simp [h1, h2]
    · rw [ite_eq_right hk0]
      change e (Sum.inl k) - multGen a k * e (Sum.inl (genT a s k)) = _
      rw [hek k, hek (genT a s k)]
      by_cases hpar : k % 2 = 0
      · have hT : genT a s k = k / 2 := by unfold genT; simp [hpar]
        have hm : multGen a k = 1 / 2 := by unfold multGen; simp [hpar]
        have hiff : k / 2 = n ↔ k = 2 * n := by omega
        rw [hT, hm]
        by_cases h2n : k = 2 * n
        · rw [ite_eq_left (hiff.mpr h2n), ite_eq_left h2n]; ring
        · rw [ite_eq_right (fun h => h2n (hiff.mp h)), ite_eq_right h2n]; ring
      · have hne2n : k ≠ 2 * n := by omega
        have hTne : genT a s k ≠ n := by
          intro hT
          unfold genT at hT
          rw [ite_eq_right hpar] at hT
          have hdvd : a ∣ s := ⟨2 ^ r - k / 2, by
            dsimp only [n] at hT
            have hle : k / 2 ≤ 2 ^ r := by nlinarith
            rw [Nat.mul_sub_left_distrib]; omega⟩
          exact hndvd hdvd
        rw [ite_eq_right hTne, ite_eq_right hne2n]; ring
  rw [tsum_eq_sum (s := ({n, 2 * n} : Finset ℕ)) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hAe_inl k, ite_eq_right hk.1, ite_eq_right hk.2]; ring)]
  have hne_n2n : n ≠ 2 * n := by omega
  rw [Finset.sum_pair hne_n2n, hAe_inl n, hAe_inl (2 * n),
    ite_eq_left rfl, ite_eq_right hne_n2n, ite_eq_right hne_n2n.symm, ite_eq_left rfl]
  have hAu_n : (blockOpGen a s ha u) (Sum.inl n) =
      u (Sum.inl n) - (1 / 2 : ℝ) * u (Sum.inl (a * 2 ^ (r - 1))) := by
    change divRaw a s (fun k => u (Sum.inl k)) n = _
    unfold divRaw multGen genT
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_left hn_even, ite_eq_left hn_even, hhalf]
  have hAu_2n : (blockOpGen a s ha u) (Sum.inl (2 * n)) =
      u (Sum.inl (a * 2 ^ (r + 1))) - (1 / 2 : ℝ) * u (Sum.inl n) := by
    change divRaw a s (fun k => u (Sum.inl k)) (2 * n) = _
    have h2ne : 2 * n ≠ 0 := by omega
    have h2ev : (2 * n) % 2 = 0 := by omega
    unfold divRaw multGen genT
    rw [ite_eq_right h2ne, ite_eq_left h2ev, ite_eq_left h2ev,
      Nat.mul_div_right n (by decide), hdouble]
  rw [hAu_n, hAu_2n]; ring

private theorem gramOpGen_pow_ray_expansion (a s : ℕ) (ha : 1 ≤ a) (hndvd : ¬ a ∣ s) (k : ℕ) :
    ∃ coeff : Fin (2 * k + 1) → ℝ, coeff ⟨0, by omega⟩ = (-1 / 2 : ℝ) ^ k ∧
      ∀ r : ℕ, k + 1 ≤ r →
        (((gramOpGen a s ha) ^ k) probeV) (Sum.inl (a * 2 ^ r)) =
          ∑ j : Fin (2 * k + 1), coeff j * (1 / 2 : ℝ) ^ (a * 2 ^ (r - k + j.1)) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, by simp, fun r _ => ?_⟩
    have h1 : (((gramOpGen a s ha) ^ 0) probeV) (Sum.inl (a * 2 ^ r)) = probeV (Sum.inl (a * 2 ^ r)) := by
      rw [pow_zero]; rfl
    rw [h1]
    have hsum : (∑ j : Fin (2 * 0 + 1), (1 : ℝ) * (1 / 2 : ℝ) ^ (a * 2 ^ (r - 0 + j.1))) =
        (1 / 2 : ℝ) ^ (a * 2 ^ r) := by
      simp
    rw [hsum]
    change (if a * 2 ^ r = 0 then 0 else (1 / 2 : ℝ) ^ (a * 2 ^ r)) = _
    have hpos : a * 2 ^ r ≠ 0 := by positivity
    rw [ite_eq_right hpos]
  | succ k ih =>
    obtain ⟨c, hc0, hrec⟩ := ih
    let c' : Fin (2 * (k + 1) + 1) → ℝ := fun j =>
      (if h0 : j.1 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨j.1, h0⟩ else 0) +
      (if h1 : 1 ≤ j.1 ∧ j.1 - 1 < 2 * k + 1 then (5 / 4 : ℝ) * c ⟨j.1 - 1, h1.2⟩ else 0) +
      (if h2 : 2 ≤ j.1 ∧ j.1 - 2 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨j.1 - 2, h2.2⟩ else 0)
    refine ⟨c', ?_, ?_⟩
    · dsimp only [c']
      simp only [Nat.zero_lt_succ, ↓reduceDIte, false_and, add_zero, Nat.reduceLeDiff]
      rw [hc0, pow_succ']
    · intro r hr
      rw [pow_succ']
      change (gramOpGen a s ha (((gramOpGen a s ha) ^ k) probeV)) (Sum.inl (a * 2 ^ r)) = _
      rw [gramOpGen_ray_formula a s ha hndvd _ r (by omega),
        hrec r (by omega), hrec (r - 1) (by omega), hrec (r + 1) (by omega)]
      have hsplit :
          (∑ j : Fin (2 * (k + 1) + 1), c' j * (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + j.1))) =
          (∑ j : Fin (2 * (k + 1) + 1),
            (if h0 : j.1 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨j.1, h0⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + j.1))) +
          (∑ j : Fin (2 * (k + 1) + 1),
            (if h1 : 1 ≤ j.1 ∧ j.1 - 1 < 2 * k + 1 then (5 / 4 : ℝ) * c ⟨j.1 - 1, h1.2⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + j.1))) +
          (∑ j : Fin (2 * (k + 1) + 1),
            (if h2 : 2 ≤ j.1 ∧ j.1 - 2 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨j.1 - 2, h2.2⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + j.1))) := by
        simp only [c', add_mul, Finset.sum_add_distrib]
      rw [hsplit]
      have hsum0 :
          (∑ j : Fin (2 * (k + 1) + 1),
            (if h0 : j.1 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨j.1, h0⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + j.1))) =
          (-1 / 2 : ℝ) * ∑ i : Fin (2 * k + 1), c i * (1 / 2 : ℝ) ^ (a * 2 ^ (r - 1 - k + i.1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun x =>
          (if h0 : x < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨x, h0⟩ else 0) *
            (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + x)))]
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_add]
        have htail : ∑ x ∈ Finset.range 2,
            (if h0 : 2 * k + 1 + x < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨2 * k + 1 + x, h0⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + (2 * k + 1 + x))) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          rw [dite_eq_right (by omega), zero_mul]
        rw [htail, add_zero, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        rw [dite_eq_left i.2, show r - (k + 1) + i.1 = r - 1 - k + i.1 by omega]; ring
      have hsum1 :
          (∑ j : Fin (2 * (k + 1) + 1),
            (if h1 : 1 ≤ j.1 ∧ j.1 - 1 < 2 * k + 1 then (5 / 4 : ℝ) * c ⟨j.1 - 1, h1.2⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + j.1))) =
          (5 / 4 : ℝ) * ∑ i : Fin (2 * k + 1), c i * (1 / 2 : ℝ) ^ (a * 2 ^ (r - k + i.1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun x =>
          (if h1 : 1 ≤ x ∧ x - 1 < 2 * k + 1 then (5 / 4 : ℝ) * c ⟨x - 1, h1.2⟩ else 0) *
            (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + x)))]
        rw [show 2 * (k + 1) + 1 = 1 + ((2 * k + 1) + 1) by omega, Finset.sum_range_add,
          Finset.sum_range_one]
        have hhead : (if h1 : 1 ≤ 0 ∧ 0 - 1 < 2 * k + 1 then (5 / 4 : ℝ) * c ⟨0 - 1, h1.2⟩ else 0) *
            (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + 0)) = 0 := by simp
        rw [hhead, zero_add, Finset.sum_range_succ]
        have hlast : (if h1 : 1 ≤ 1 + (2 * k + 1) ∧ 1 + (2 * k + 1) - 1 < 2 * k + 1
            then (5 / 4 : ℝ) * c ⟨1 + (2 * k + 1) - 1, h1.2⟩ else 0) *
            (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + (1 + (2 * k + 1)))) = 0 := by
          rw [dite_eq_right (by omega), zero_mul]
        rw [hlast, add_zero, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        have hcond : 1 ≤ 1 + i.1 ∧ 1 + i.1 - 1 < 2 * k + 1 := by omega
        rw [dite_eq_left hcond]
        have hfin : (⟨1 + i.1 - 1, hcond.2⟩ : Fin (2 * k + 1)) = i := by ext; dsimp only; omega
        rw [hfin, show r - (k + 1) + (1 + i.1) = r - k + i.1 by omega]; ring
      have hsum2 :
          (∑ j : Fin (2 * (k + 1) + 1),
            (if h2 : 2 ≤ j.1 ∧ j.1 - 2 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨j.1 - 2, h2.2⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + j.1))) =
          (-1 / 2 : ℝ) * ∑ i : Fin (2 * k + 1), c i * (1 / 2 : ℝ) ^ (a * 2 ^ (r + 1 - k + i.1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun x =>
          (if h2 : 2 ≤ x ∧ x - 2 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨x - 2, h2.2⟩ else 0) *
            (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + x)))]
        rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, Finset.sum_range_add]
        have hhead : ∑ x ∈ Finset.range 2,
            (if h2 : 2 ≤ x ∧ x - 2 < 2 * k + 1 then (-1 / 2 : ℝ) * c ⟨x - 2, h2.2⟩ else 0) *
              (1 / 2 : ℝ) ^ (a * 2 ^ (r - (k + 1) + x)) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have : x < 2 := Finset.mem_range.mp hx
          rw [dite_eq_right (by omega), zero_mul]
        rw [hhead, zero_add, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        have hcond : 2 ≤ 2 + i.1 ∧ 2 + i.1 - 2 < 2 * k + 1 := by omega
        rw [dite_eq_left hcond]
        have hfin : (⟨2 + i.1 - 2, hcond.2⟩ : Fin (2 * k + 1)) = i := by ext; dsimp only; omega
        rw [hfin, show r - (k + 1) + (2 + i.1) = r + 1 - k + i.1 by omega]; ring
      rw [hsum0, hsum1, hsum2]; ring

/-- For any `(a, s)` with `a ≥ 1` and `a ∤ s`, the Krylov vectors `{v, G v, …, G^N v}` are
linearly independent and `H_N` is strictly positive definite (`PosDef`, `det H_N > 0`). -/
theorem finite_hankel_strictly_positive_gen (a s : ℕ) (ha : 1 ≤ a) (hndvd : ¬ a ∣ s) (N : ℕ) :
    (∀ c : Fin (N + 1) → ℝ,
      (∑ k : Fin (N + 1), c k • ((gramOpGen a s ha) ^ k.1) probeV) = 0 → c = 0) ∧
    (∀ c : Fin (N + 1) → ℝ, c ≠ 0 →
      0 < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * momentGen a s ha (i.1 + j.1)) ∧
    (hankelMatrixGen a s ha N).PosDef ∧
    0 < (hankelMatrixGen a s ha N).det := by
  have hlin : ∀ c : Fin (N + 1) → ℝ,
      (∑ k : Fin (N + 1), c k • ((gramOpGen a s ha) ^ k.1) probeV) = 0 → c = 0 := by
    intro c hc0
    by_contra hne
    have hex : ∃ K : Fin (N + 1), c K ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    set S : Finset (Fin (N + 1)) := Finset.univ.filter (fun k => c k ≠ 0)
    have hSne : S.Nonempty := by obtain ⟨K, hK⟩ := hex; exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩⟩
    set K : Fin (N + 1) := S.max' hSne
    have hcK : c K ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hmax : ∀ k : Fin (N + 1), K < k → c k = 0 := by
      intro k hk
      by_contra hck
      have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)
      exact not_lt_of_ge hle hk
    choose coeff hcoeff0 hray using fun k : ℕ => gramOpGen_pow_ray_expansion a s ha hndvd k
    have hdom_ratio : ∀ (m : ℕ), 1 ≤ m →
        Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1 + m)) /
          (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1))) atTop (nhds 0) := by
      intro m hm
      have hge : ∀ r : ℕ, (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1 + m)) /
          (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1)) ≤ (1 / 2 : ℝ) ^ (r - K.1) := by
        intro r
        have hle_exp : a * 2 ^ (r - K.1) + (r - K.1) ≤ a * 2 ^ (r - K.1 + m) := by
          have h2m : 2 ≤ 2 ^ m := by
            calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
          have hlin2 : r - K.1 ≤ 2 ^ (r - K.1) := Nat.le_of_lt Nat.lt_two_pow_self
          have hmul : 2 * (a * 2 ^ (r - K.1)) ≤ a * 2 ^ (r - K.1 + m) := by
            rw [pow_add]
            calc 2 * (a * 2 ^ (r - K.1)) = a * (2 ^ (r - K.1) * 2) := by ring
              _ ≤ a * (2 ^ (r - K.1) * 2 ^ m) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left _ h2m)
          have ha2 : r - K.1 ≤ a * 2 ^ (r - K.1) := by nlinarith
          omega
        have hpow_le : (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1 + m)) ≤
            (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1)) * (1 / 2 : ℝ) ^ (r - K.1) := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
        rw [div_le_iff₀ (by positivity)]
        linarith
      refine squeeze_zero (fun r => by positivity) hge ?_
      have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact ht.comp (tendsto_sub_atTop_nat K.1)
    have htend : Tendsto (fun r : ℕ =>
        (∑ k : Fin (N + 1), c k * (((gramOpGen a s ha) ^ k.1) probeV) (Sum.inl (a * 2 ^ r))) /
          (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1))) atTop (nhds (c K * (-1 / 2 : ℝ) ^ K.1)) := by
      have hterm : ∀ k : Fin (N + 1), Tendsto (fun r : ℕ =>
          c k * (((gramOpGen a s ha) ^ k.1) probeV) (Sum.inl (a * 2 ^ r)) /
            (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1))) atTop
          (nhds (if k = K then c K * (-1 / 2 : ℝ) ^ K.1 else 0)) := by
        intro k
        by_cases hgt : K < k
        · have hck0 : c k = 0 := hmax k hgt
          have hne : k ≠ K := ne_of_gt hgt
          simp [hck0, hne]
        · by_cases heq : k = K
          · subst heq
            rw [ite_eq_left rfl]
            have hev : ∀ᶠ r : ℕ in atTop,
                c K * (((gramOpGen a s ha) ^ K.1) probeV) (Sum.inl (a * 2 ^ r)) /
                  (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1)) =
                c K * (-1 / 2 : ℝ) ^ K.1 +
                ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * K.1 + 1)),
                  c K * coeff K.1 j *
                    ((1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1 + j.1)) / (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1))) := by
              filter_upwards [eventually_ge_atTop (K.1 + 1)] with r hr
              rw [hray K.1 r hr, Finset.mul_sum, Finset.sum_div]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * K.1 + 1)))]
              congr 1
              · simp only [add_zero, hcoeff0 K.1]
                rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
              · apply Finset.sum_congr rfl; intro j _; ring
            refine Tendsto.congr' (hev.mono (fun _ h => h.symm)) ?_
            have h0 : Tendsto (fun r : ℕ =>
                ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * K.1 + 1)),
                  c K * coeff K.1 j *
                    ((1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1 + j.1)) / (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1))))
                atTop (nhds (∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * K.1 + 1)), (0 : ℝ))) := by
              refine tendsto_finset_sum_37a _ _ _ (fun j hj => ?_)
              have hj0 : 1 ≤ j.1 := by
                have hne : j ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hj
                have : j.1 ≠ 0 := fun h => hne (Fin.ext h)
                omega
              simpa using (hdom_ratio j.1 hj0).const_mul (c K * coeff K.1 j)
            simpa using tendsto_const_nhds.add h0
          · have hlt : k.1 < K.1 := by
              have : k ≤ K := le_of_not_gt hgt
              exact lt_of_le_of_ne this (fun h => heq (Fin.ext h))
            rw [ite_eq_right heq]
            have hev : ∀ᶠ r : ℕ in atTop,
                c k * (((gramOpGen a s ha) ^ k.1) probeV) (Sum.inl (a * 2 ^ r)) /
                  (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1)) =
                ∑ j : Fin (2 * k.1 + 1),
                  c k * coeff k.1 j *
                    ((1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1 + (K.1 - k.1 + j.1))) /
                      (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1))) := by
              filter_upwards [eventually_ge_atTop (K.1 + 1)] with r hr
              rw [hray k.1 r (by omega), Finset.mul_sum, Finset.sum_div]
              apply Finset.sum_congr rfl
              intro j _
              have hexp : r - k.1 + j.1 = r - K.1 + (K.1 - k.1 + j.1) := by omega
              rw [hexp]; ring
            refine Tendsto.congr' (hev.mono (fun _ h => h.symm)) ?_
            have h0 : Tendsto (fun r : ℕ =>
                ∑ j : Fin (2 * k.1 + 1),
                  c k * coeff k.1 j *
                    ((1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1 + (K.1 - k.1 + j.1))) /
                      (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1))))
                atTop (nhds (∑ _j : Fin (2 * k.1 + 1), (0 : ℝ))) := by
              refine tendsto_finset_sum_37a _ _ _ (fun j _ => ?_)
              simpa using (hdom_ratio (K.1 - k.1 + j.1) (by omega)).const_mul (c k * coeff k.1 j)
            simpa using h0
      have hsum_t := tendsto_finset_sum_37a Finset.univ _ _ (fun k _ => hterm k)
      have hfin : (∑ k : Fin (N + 1), if k = K then c K * (-1 / 2 : ℝ) ^ K.1 else 0) =
          c K * (-1 / 2 : ℝ) ^ K.1 := by simp
      rw [hfin] at hsum_t
      refine hsum_t.congr (fun r => ?_)
      rw [Finset.sum_div]
    have hzero : ∀ r : ℕ,
        (∑ k : Fin (N + 1), c k * (((gramOpGen a s ha) ^ k.1) probeV) (Sum.inl (a * 2 ^ r))) /
          (1 / 2 : ℝ) ^ (a * 2 ^ (r - K.1)) = 0 := by
      intro r
      have hcoord : (∑ k : Fin (N + 1), c k • ((gramOpGen a s ha) ^ k.1) probeV) (Sum.inl (a * 2 ^ r)) = 0 := by
        rw [hc0]; rfl
      have hpush : (∑ k : Fin (N + 1), c k • ((gramOpGen a s ha) ^ k.1) probeV) (Sum.inl (a * 2 ^ r)) =
          ∑ k : Fin (N + 1), c k * (((gramOpGen a s ha) ^ k.1) probeV) (Sum.inl (a * 2 ^ r)) := by
        have hcoe : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → GramSpace) (i : ℕ ⊕ ℕ),
            (∑ k ∈ s, f k) i = ∑ k ∈ s, (f k) i := by
          intro s f i
          induction s using Finset.cons_induction with
          | empty => simp
          | cons x s hx ih =>
            rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        rw [hcoe]; apply Finset.sum_congr rfl; intro k _; rfl
      rw [← hpush, hcoord, zero_div]
    have h0lim : c K * (-1 / 2 : ℝ) ^ K.1 = 0 :=
      tendsto_nhds_unique htend (tendsto_const_nhds.congr (fun r => (hzero r).symm))
    rcases mul_eq_zero.mp h0lim with h | h
    · exact hcK h
    · exact pow_ne_zero K.1 (by norm_num) h
  have hquad_pos : ∀ c : Fin (N + 1) → ℝ, c ≠ 0 →
      0 < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * momentGen a s ha (i.1 + j.1) := by
    intro c hc
    have hnorm : ‖∑ k : Fin (N + 1), c k • ((gramOpGen a s ha) ^ k.1) probeV‖ ^ 2 =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * momentGen a s ha (i.1 + j.1) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hpow : ⟪((gramOpGen a s ha) ^ i.1) probeV, ((gramOpGen a s ha) ^ j.1) probeV⟫ =
          momentGen a s ha (i.1 + j.1) := by
        unfold momentGen
        rw [gramOpGen_pow_symm, pow_add]; rfl
      rw [hpow]; ring
    rw [← hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h0 => hc (hlin c h0)))
  have hposdef : (hankelMatrixGen a s ha N).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hankelMatrixGen, add_comm]
    · intro c hc
      have hdot : star c ⬝ᵥ (hankelMatrixGen a s ha N).mulVec c =
          ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * momentGen a s ha (i.1 + j.1) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, hankelMatrixGen, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hdot]; exact hquad_pos c hc
  exact ⟨hlin, hquad_pos, hposdef, hposdef.det_pos⟩

/-- **Pillar 1.4 — Universal finite-`N` positivity barrier across all four control maps**
(`3n + 1`, `3n - 1`, `5n + 1`, `3n + 5`): every finite Hankel matrix `H_N` is strictly
positive definite (`PosDef` and `0 < det H_N`) on all four maps! -/
theorem finite_hankel_strictly_positive_all_controls (N : ℕ) :
    ((hankelMatrixGen 3 2 (by decide) N).PosDef ∧ 0 < (hankelMatrixGen 3 2 (by decide) N).det) ∧
    ((hankelMatrixGen 3 1 (by decide) N).PosDef ∧ 0 < (hankelMatrixGen 3 1 (by decide) N).det) ∧
    ((hankelMatrixGen 5 3 (by decide) N).PosDef ∧ 0 < (hankelMatrixGen 5 3 (by decide) N).det) ∧
    ((hankelMatrixGen 3 4 (by decide) N).PosDef ∧ 0 < (hankelMatrixGen 3 4 (by decide) N).det) := by
  have h1 := finite_hankel_strictly_positive_gen 3 2 (by decide) (by decide) N
  have h2 := finite_hankel_strictly_positive_gen 3 1 (by decide) (by decide) N
  have h3 := finite_hankel_strictly_positive_gen 5 3 (by decide) (by decide) N
  have h4 := finite_hankel_strictly_positive_gen 3 4 (by decide) (by decide) N
  exact ⟨⟨h1.2.2.1, h1.2.2.2⟩, ⟨h2.2.2.1, h2.2.2.2⟩, ⟨h3.2.2.1, h3.2.2.2⟩, ⟨h4.2.2.1, h4.2.2.2⟩⟩

/-! ### 1.4 Exact Schur-complement determinant-ratio identity `Δ_N = det H_N / det M_N` -/

/-- **Pillar 1.4b — Exact determinant-ratio identity**: `gramHankelRatio N = det H_N / det M_N`. -/
theorem gram_hankel_ratio_eq_det_ratio (N : ℕ) :
    gramHankelRatio N = (hankelMatrix N).det / (shiftedHankelMatrix N).det := by
  have hH_pd : (hankelMatrix N).PosDef :=
    (finite_hankel_strictly_positive_all_controls N).1.1
  let e : Unit ⊕ Fin N ≃ Fin (N + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := fun k => if h : k.1 = 0 then Sum.inl () else Sum.inr ⟨k.1 - 1, by omega⟩
      left_inv := by rintro (⟨⟩ | i) <;> simp
      right_inv := by
        intro k
        by_cases h : k.1 = 0
        · ext; simp [h]
        · ext; simp [h]; omega }
  let A : Matrix Unit Unit ℝ := Matrix.of (fun _ _ => moment 0)
  let B : Matrix Unit (Fin N) ℝ := Matrix.of (fun _ j => moment (j.1 + 1))
  let C : Matrix (Fin N) Unit ℝ := Matrix.of (fun i _ => moment (i.1 + 1))
  let D : Matrix (Fin N) (Fin N) ℝ := shiftedHankelMatrix N
  have hblock : (hankelMatrix N).submatrix e e = Matrix.fromBlocks A B C D := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · simp [e, A, hankelMatrix, hankelMatrixGen, moment]
    · simp [e, B, hankelMatrix, hankelMatrixGen, moment]
    · simp [e, C, hankelMatrix, hankelMatrixGen, moment]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, Equiv.coe_fn_mk,
        Sum.elim_inr, hankelMatrix, hankelMatrixGen, D, shiftedHankelMatrix, moment, Fin.val_succ]
      congr 1; omega
  have hD_pd : D.PosDef := by
    have hsub : D = (hankelMatrix N).submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [D, shiftedHankelMatrix, Matrix.submatrix_apply, hankelMatrix, hankelMatrixGen,
        moment, Fin.val_succ]
      congr 1; omega
    rw [hsub]
    exact hH_pd.submatrix (Fin.succ_injective N)
  let : Invertible D := hD_pd.isUnit.invertible
  have hdet_D_pos : 0 < D.det := hD_pd.det_pos
  set b : Fin N → ℝ := fun j => moment (j.1 + 1)
  have hdet_eq : (hankelMatrix N).det = (moment 0 - b ⬝ᵥ (⅟D).mulVec b) * D.det := by
    have h1 : (hankelMatrix N).det = ((hankelMatrix N).submatrix e e).det := by
      rw [Matrix.det_submatrix_equiv_self]
    rw [h1, hblock, Matrix.det_fromBlocks₂₂, mul_comm D.det]
    congr 1
    rw [Matrix.det_unique, Matrix.sub_apply]
    have hA0 : A default default = moment 0 := rfl
    rw [hA0]
    congr 1
    -- (B * ⅟D * C) () () = b ⬝ᵥ (⅟D).mulVec b
    change ∑ k : Fin N, (∑ j : Fin N, B default j * (⅟D) j k) * C k default =
      ∑ j : Fin N, b j * ∑ k : Fin N, (⅟D) j k * b k
    simp only [B, C, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    dsimp only [b]; ring
  set schur : ℝ := moment 0 - b ⬝ᵥ (⅟D).mulVec b
  have hratio_eq : (hankelMatrix N).det / D.det = schur := by
    rw [hdet_eq, mul_div_cancel_right₀ _ (ne_of_gt hdet_D_pos)]
  rw [hratio_eq]
  have hcomplete : ∀ x : Fin N → ℝ,
      moment 0 + 2 * (b ⬝ᵥ x) + x ⬝ᵥ D.mulVec x =
        schur + (x + (⅟D).mulVec b) ⬝ᵥ D.mulVec (x + (⅟D).mulVec b) := by
    intro x
    have hDb : D.mulVec ((⅟D).mulVec b) = b := by
      rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
    have hsym_dot : ∀ u w : Fin N → ℝ, u ⬝ᵥ D.mulVec w = w ⬝ᵥ D.mulVec u := by
      intro u w
      have hDT : Matrix.transpose D = D := hD_pd.isHermitian
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDT, dotProduct_comm]
    rw [Matrix.mulVec_add, hDb, dotProduct_add, add_dotProduct, add_dotProduct,
      hsym_dot ((⅟D).mulVec b) x, hDb, dotProduct_comm x b, dotProduct_comm ((⅟D).mulVec b) b]
    dsimp only [schur]
    ring
  have hquad_x : ∀ p : Polynomial ℝ, p.natDegree ≤ N → p.eval 0 = 1 →
      ‖(Polynomial.aeval gramOp p) probeV‖ ^ 2 =
        moment 0 + 2 * (b ⬝ᵥ (fun j : Fin N => p.coeff (j.1 + 1))) +
          (fun j : Fin N => p.coeff (j.1 + 1)) ⬝ᵥ D.mulVec (fun j : Fin N => p.coeff (j.1 + 1)) := by
    intro p hp hp0
    unfold gramOp
    rw [gram_hankel_quadratic_form_eq 3 2 (by decide) N p hp]
    have hc0 : p.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, hc0, one_mul, zero_add]
    have hinner0 : (∑ j : Fin (N + 1), p.coeff j.1 * momentGen 3 2 (by decide) j.1) =
        moment 0 + b ⬝ᵥ (fun j : Fin N => p.coeff (j.1 + 1)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, hc0, one_mul, dotProduct, b, moment]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    have htail : (∑ i : Fin N, ∑ j : Fin (N + 1),
          p.coeff (i.1 + 1) * p.coeff j.1 * momentGen 3 2 (by decide) (i.1 + 1 + j.1)) =
        b ⬝ᵥ (fun j : Fin N => p.coeff (j.1 + 1)) +
        (fun j : Fin N => p.coeff (j.1 + 1)) ⬝ᵥ D.mulVec (fun j : Fin N => p.coeff (j.1 + 1)) := by
      have hsplit : ∀ i : Fin N,
          (∑ j : Fin (N + 1), p.coeff (i.1 + 1) * p.coeff j.1 * momentGen 3 2 (by decide) (i.1 + 1 + j.1)) =
          p.coeff (i.1 + 1) * moment (i.1 + 1) +
          ∑ j : Fin N, p.coeff (i.1 + 1) * p.coeff (j.1 + 1) * moment (i.1 + j.1 + 2) := by
        intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, hc0, mul_one, add_zero, moment]
        congr 1; apply Finset.sum_congr rfl; intro j _
        congr 1; congr 1; omega
      simp only [hsplit, Finset.sum_add_distrib]
      congr 1
      · simp only [dotProduct, b]; apply Finset.sum_congr rfl; intro i _; ring
      · simp only [dotProduct, Matrix.mulVec, D, shiftedHankelMatrix, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
    rw [hinner0, htail]; ring
  apply le_antisymm
  · let xstar : Fin N → ℝ := -((⅟D).mulVec b)
    let pstar : Polynomial ℝ :=
      1 + ∑ j : Fin N, Polynomial.C (xstar j) * Polynomial.X ^ (j.1 + 1)
    have hpstar_deg : pstar.natDegree ≤ N := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
        le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) j.2)
    have hpstar_eval : pstar.eval 0 = 1 := by
      dsimp only [pstar]
      rw [Polynomial.eval_add, Polynomial.eval_one]
      have h0 : Polynomial.eval 0 (∑ j : Fin N, Polynomial.C (xstar j) * Polynomial.X ^ (j.1 + 1)) = 0 := by
        change Polynomial.evalRingHom 0 (∑ j : Fin N, Polynomial.C (xstar j) * Polynomial.X ^ (j.1 + 1)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero (fun j _ => by simp)
      rw [h0, add_zero]
    have hpstar_coeff : ∀ j : Fin N, pstar.coeff (j.1 + 1) = xstar j := by
      intro j
      dsimp only [pstar]
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega : j.1 + 1 ≠ 0), zero_add]
      change (Polynomial.lcoeff ℝ (j.1 + 1)) (∑ k : Fin N, Polynomial.C (xstar k) * Polynomial.X ^ (k.1 + 1)) = xstar j
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hbdd : BddBelow (Set.range (fun p : { p : Polynomial ℝ // p.natDegree ≤ N ∧ p.eval 0 = 1 } =>
        ‖(Polynomial.aeval gramOp p.1) probeV‖ ^ 2)) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; positivity⟩
    have hle := ciInf_le hbdd ⟨pstar, hpstar_deg, hpstar_eval⟩
    have heval_star : ‖(Polynomial.aeval gramOp pstar) probeV‖ ^ 2 = schur := by
      rw [hquad_x pstar hpstar_deg hpstar_eval]
      have hfun : (fun j : Fin N => pstar.coeff (j.1 + 1)) = xstar := funext hpstar_coeff
      rw [hfun, hcomplete xstar]
      have h0 : xstar + (⅟D).mulVec b = 0 := neg_add_cancel _
      rw [h0]; simp
    simpa [gramHankelRatio, heval_star] using hle
  · unfold gramHankelRatio
    have : Nonempty { p : Polynomial ℝ // p.natDegree ≤ N ∧ p.eval 0 = 1 } :=
      ⟨⟨1, by simp, by simp⟩⟩
    refine le_ciInf (fun p => ?_)
    rw [hquad_x p.1 p.2.1 p.2.2, hcomplete]
    have hnn : 0 ≤ ((fun j : Fin N => p.1.coeff (j.1 + 1)) + (⅟D).mulVec b) ⬝ᵥ
        D.mulVec ((fun j : Fin N => p.1.coeff (j.1 + 1)) + (⅟D).mulVec b) := by
      have hpsd := hD_pd.posSemidef
      have := hpsd.dotProduct_mulVec_nonneg ((fun j : Fin N => p.1.coeff (j.1 + 1)) + (⅟D).mulVec b)
      simpa only [star_trivial] using this
    linarith

/-- **Pillar 1.4c — Exact determinant-ratio equivalence directly on frozen `Collatz.Conjecture`.** -/
theorem collatz_conjecture_iff_det_ratio_vanishes :
    Collatz.Conjecture ↔
      Tendsto (fun N : ℕ => (hankelMatrix N).det / (shiftedHankelMatrix N).det) atTop (nhds 0) := by
  have heq : (fun N : ℕ => (hankelMatrix N).det / (shiftedHankelMatrix N).det) = gramHankelRatio :=
    funext (fun N => (gram_hankel_ratio_eq_det_ratio N).symm)
  rw [heq]
  exact collatz_conjecture_iff_gram_hankel_vanishes

/-! ### 1.5 Exact first moments certified -/

private theorem tsum_geom_from_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else r ^ n) = r / (1 - r) := by
  have hs := summable_geometric_of_lt_one hr0 hr1
  have h1 : (∑' n : ℕ, if n = 0 then (0 : ℝ) else r ^ n) = (∑' n : ℕ, r ^ n) - 1 := by
    have hadd : (fun n : ℕ => (if n = 0 then (0 : ℝ) else r ^ n) + (if n = 0 then (1 : ℝ) else 0)) =
        fun n : ℕ => r ^ n := by
      funext n; split_ifs with h <;> simp [h]
    have hs1 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else r ^ n) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> [positivity; exact le_rfl]) hs
    have hs2 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn])
    have hsum := hs1.tsum_add hs2
    rw [hadd] at hsum
    have h2 : (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) = 1 := by
      rw [tsum_eq_single 0 (fun n hn => by simp [hn])]; simp
    linarith
  rw [h1, tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - r ≠ 0 := by linarith
  field_simp; ring

private theorem tsum_geom_from_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, if n ≤ 1 then (0 : ℝ) else r ^ n) = r ^ 2 / (1 - r) := by
  have hs := summable_geometric_of_lt_one hr0 hr1
  have h1 : (∑' n : ℕ, if n ≤ 1 then (0 : ℝ) else r ^ n) = (∑' n : ℕ, r ^ n) - 1 - r := by
    have hadd : (fun n : ℕ => (if n ≤ 1 then (0 : ℝ) else r ^ n) + (if n ≤ 1 then r ^ n else 0)) =
        fun n : ℕ => r ^ n := by
      funext n; split_ifs <;> ring
    have hs1 : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else r ^ n) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> [positivity; exact le_rfl]) hs
    have hs2 : Summable (fun n : ℕ => if n ≤ 1 then r ^ n else 0) :=
      summable_of_ne_finset_zero (s := {0, 1}) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [ite_eq_right (by omega)])
    have hsum := hs1.tsum_add hs2
    rw [hadd] at hsum
    have h2 : (∑' n : ℕ, if n ≤ 1 then r ^ n else 0) = 1 + r := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [ite_eq_right (by omega)])]
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp
    linarith
  rw [h1, tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - r ≠ 0 := by linarith
  field_simp; ring

private theorem div_energy_even (a s : ℕ) :
    (∑' r : ℕ, (divRaw a s (fun k => probeV (Sum.inl k)) (2 * r)) ^ 2) = 1 / 140 := by
  have hfn : (fun r : ℕ => (divRaw a s (fun k => probeV (Sum.inl k)) (2 * r)) ^ 2) =
      fun r : ℕ => (if r = 0 then (0 : ℝ) else (1 / 16 : ℝ) ^ r) -
        (if r = 0 then (0 : ℝ) else (1 / 8 : ℝ) ^ r) +
        (1 / 4 : ℝ) * (if r = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ r) := by
    funext r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [divRaw]
    · have h2r : 2 * r ≠ 0 := by omega
      have hr0 : r ≠ 0 := by omega
      have hpar : (2 * r) % 2 = 0 := by omega
      have hT : genT a s (2 * r) = r := by unfold genT; simp [hpar]
      unfold divRaw multGen
      rw [ite_eq_right h2r, ite_eq_left hpar, hT]
      have hp1 : probeV (Sum.inl (2 * r)) = (1 / 2 : ℝ) ^ (2 * r) := by
        change (if 2 * r = 0 then 0 else (1 / 2 : ℝ) ^ (2 * r)) = _; rw [ite_eq_right h2r]
      have hp2 : probeV (Sum.inl r) = (1 / 2 : ℝ) ^ r := by
        change (if r = 0 then 0 else (1 / 2 : ℝ) ^ r) = _; rw [ite_eq_right hr0]
      dsimp only
      rw [hp1, hp2, ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hr0]
      have h1 : ((1 / 2 : ℝ) ^ (2 * r)) ^ 2 = (1 / 16 : ℝ) ^ r := by
        rw [← pow_mul, show 2 * r * 2 = 4 * r by ring, pow_mul]; norm_num
      have h2 : (1 / 2 : ℝ) ^ (2 * r) * (1 / 2 : ℝ) ^ r = (1 / 8 : ℝ) ^ r := by
        rw [← pow_add, show 2 * r + r = 3 * r by ring, pow_mul]; norm_num
      have h3 : ((1 / 2 : ℝ) ^ r) ^ 2 = (1 / 4 : ℝ) ^ r := by
        rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have halg : ∀ x y : ℝ, (x - 1 / 2 * y) ^ 2 = x ^ 2 - x * y + 1 / 4 * y ^ 2 := by
        intro x y; ring
      rw [halg, h1, h2, h3]
  have hs16 := summable_ite_geom (r := 1 / 16) (by norm_num) (by norm_num) (fun r : ℕ => r = 0)
  have hs8 := summable_ite_geom (r := 1 / 8) (by norm_num) (by norm_num) (fun r : ℕ => r = 0)
  have hs4 := summable_ite_geom (r := 1 / 4) (by norm_num) (by norm_num) (fun r : ℕ => r = 0)
  rw [hfn, (hs16.sub hs8).tsum_add (hs4.mul_left _), hs16.tsum_sub hs8, tsum_mul_left,
    tsum_geom_from_one (r := 1 / 16) (by norm_num) (by norm_num),
    tsum_geom_from_one (r := 1 / 8) (by norm_num) (by norm_num),
    tsum_geom_from_one (r := 1 / 4) (by norm_num) (by norm_num)]
  norm_num

private theorem div_energy_odd (a s : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s) :
    (∑' r : ℕ, (divRaw a s (fun k => probeV (Sum.inl k)) (2 * r + 1)) ^ 2) =
      (1 / 4 : ℝ) * (1 / (1 - 1 / 16))
      - ((a : ℝ) / (2 : ℝ) ^ (s + 1)) * (1 / (1 - 1 / (2 : ℝ) ^ (a + 2)))
      + ((a : ℝ) ^ 2 / (4 * (4 : ℝ) ^ s)) * (1 / (1 - 1 / (4 : ℝ) ^ a)) := by
  have hfn : (fun r : ℕ => (divRaw a s (fun k => probeV (Sum.inl k)) (2 * r + 1)) ^ 2) =
      fun r : ℕ =>
        (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ r
        - ((a : ℝ) / (2 : ℝ) ^ (s + 1)) * (1 / (2 : ℝ) ^ (a + 2)) ^ r
        + ((a : ℝ) ^ 2 / (4 * (4 : ℝ) ^ s)) * (1 / (4 : ℝ) ^ a) ^ r := by
    funext r
    have hne1 : 2 * r + 1 ≠ 0 := by omega
    have hpar : ¬ (2 * r + 1) % 2 = 0 := by omega
    have hT : genT a s (2 * r + 1) = a * r + s := by
      unfold genT; rw [ite_eq_right hpar]; congr 2; omega
    have hne2 : a * r + s ≠ 0 := by omega
    unfold divRaw multGen
    rw [ite_eq_right hne1, ite_eq_right hpar, hT]
    have hp1 : probeV (Sum.inl (2 * r + 1)) = (1 / 2 : ℝ) ^ (2 * r + 1) := by
      change (if 2 * r + 1 = 0 then 0 else (1 / 2 : ℝ) ^ (2 * r + 1)) = _; rw [ite_eq_right hne1]
    have hp2 : probeV (Sum.inl (a * r + s)) = (1 / 2 : ℝ) ^ (a * r + s) := by
      change (if a * r + s = 0 then 0 else (1 / 2 : ℝ) ^ (a * r + s)) = _; rw [ite_eq_right hne2]
    dsimp only
    rw [hp1, hp2]
    have h1 : ((1 / 2 : ℝ) ^ (2 * r + 1)) ^ 2 = (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ r := by
      rw [pow_add, pow_one, mul_pow, ← pow_mul, show 2 * r * 2 = 4 * r by ring, pow_mul]
      norm_num; ring
    have h2 : 2 * ((1 / 2 : ℝ) ^ (2 * r + 1) * ((a : ℝ) / 2 * (1 / 2 : ℝ) ^ (a * r + s))) =
        ((a : ℝ) / (2 : ℝ) ^ (s + 1)) * (1 / (2 : ℝ) ^ (a + 2)) ^ r := by
      have hp : (1 / 2 : ℝ) ^ (2 * r + 1) * (1 / 2 : ℝ) ^ (a * r + s) =
          (1 / (2 : ℝ) ^ (s + 1)) * (1 / (2 : ℝ) ^ (a + 2)) ^ r := by
        rw [← pow_add, show 2 * r + 1 + (a * r + s) = (s + 1) + (a + 2) * r by ring,
          pow_add, pow_mul, one_div_pow, one_div_pow]
      calc 2 * ((1 / 2 : ℝ) ^ (2 * r + 1) * ((a : ℝ) / 2 * (1 / 2 : ℝ) ^ (a * r + s)))
          = (a : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1) * (1 / 2 : ℝ) ^ (a * r + s)) := by ring
        _ = (a : ℝ) * ((1 / (2 : ℝ) ^ (s + 1)) * (1 / (2 : ℝ) ^ (a + 2)) ^ r) := by rw [hp]
        _ = ((a : ℝ) / (2 : ℝ) ^ (s + 1)) * (1 / (2 : ℝ) ^ (a + 2)) ^ r := by ring
    have h3 : ((a : ℝ) / 2 * (1 / 2 : ℝ) ^ (a * r + s)) ^ 2 =
        ((a : ℝ) ^ 2 / (4 * (4 : ℝ) ^ s)) * (1 / (4 : ℝ) ^ a) ^ r := by
      have hp : ((1 / 2 : ℝ) ^ (a * r + s)) ^ 2 = (1 / (4 : ℝ) ^ s) * (1 / (4 : ℝ) ^ a) ^ r := by
        have hs4 : (1 / 2 : ℝ) ^ (2 * s) = 1 / (4 : ℝ) ^ s := by
          rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
        have ha4 : (1 / 2 : ℝ) ^ (2 * a) = 1 / (4 : ℝ) ^ a := by
          rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
        rw [← pow_mul, show (a * r + s) * 2 = 2 * s + (2 * a) * r by ring, pow_add,
          pow_mul (1 / 2 : ℝ) (2 * a) r, hs4, ha4]
      calc ((a : ℝ) / 2 * (1 / 2 : ℝ) ^ (a * r + s)) ^ 2
          = ((a : ℝ) ^ 2 / 4) * ((1 / 2 : ℝ) ^ (a * r + s)) ^ 2 := by ring
        _ = ((a : ℝ) ^ 2 / 4) * ((1 / (4 : ℝ) ^ s) * (1 / (4 : ℝ) ^ a) ^ r) := by rw [hp]
        _ = ((a : ℝ) ^ 2 / (4 * (4 : ℝ) ^ s)) * (1 / (4 : ℝ) ^ a) ^ r := by ring
    have halg : ∀ x y : ℝ, (x - y) ^ 2 = x ^ 2 - 2 * (x * y) + y ^ 2 := by intro x y; ring
    rw [halg, h1, h2, h3]
  have hr1 : (1 : ℝ) / (2 : ℝ) ^ (a + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ^ (1 : ℕ) < (2 : ℝ) ^ (a + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith [show (2 : ℝ) ^ (1 : ℕ) = 2 by norm_num]
  have hr2 : (1 : ℝ) / (4 : ℝ) ^ a < 1 := by
    rw [div_lt_one (by positivity)]
    have : (4 : ℝ) ^ (1 : ℕ) ≤ (4 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    linarith [show (4 : ℝ) ^ (1 : ℕ) = 4 by norm_num]
  have hs1 := (summable_geometric_of_lt_one (r := 1 / 16) (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
  have hs2 := (summable_geometric_of_lt_one (r := 1 / (2 : ℝ) ^ (a + 2)) (by positivity) hr1).mul_left
    ((a : ℝ) / (2 : ℝ) ^ (s + 1))
  have hs3 := (summable_geometric_of_lt_one (r := 1 / (4 : ℝ) ^ a) (by positivity) hr2).mul_left
    ((a : ℝ) ^ 2 / (4 * (4 : ℝ) ^ s))
  rw [hfn, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (r := 1 / 16) (by norm_num) (by norm_num),
    tsum_geometric_of_lt_one (r := 1 / (2 : ℝ) ^ (a + 2)) (by positivity) hr1,
    tsum_geometric_of_lt_one (r := 1 / (4 : ℝ) ^ a) (by positivity) hr2]
  simp only [one_div]

private theorem div_energy_gen_formula (a s : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s) :
    (∑' n : ℕ, (divRaw a s (fun k => probeV (Sum.inl k)) n) ^ 2) =
      (1 : ℝ) / 140 + (1 / 4 : ℝ) * (1 / (1 - 1 / 16))
      - ((a : ℝ) / (2 : ℝ) ^ (s + 1)) * (1 / (1 - 1 / (2 : ℝ) ^ (a + 2)))
      + ((a : ℝ) ^ 2 / (4 * (4 : ℝ) ^ s)) * (1 / (1 - 1 / (4 : ℝ) ^ a)) := by
  have hsum := (divRaw_sq_bound a s ha probeV).1
  have hev : Summable (fun r : ℕ => (divRaw a s (fun k => probeV (Sum.inl k)) (2 * r)) ^ 2) :=
    hsum.comp_injective (fun x y h => by omega)
  have hodd : Summable (fun r : ℕ => (divRaw a s (fun k => probeV (Sum.inl k)) (2 * r + 1)) ^ 2) :=
    hsum.comp_injective (fun x y h => by omega)
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => (divRaw a s (fun k => probeV (Sum.inl k)) n) ^ 2)
    hev hodd
  rw [← hsplit, div_energy_even a s, div_energy_odd a s ha hs]
  ring

private theorem curr_energy_exact :
    (∑' m : ℕ, (currRaw (fun k => probeV (Sum.inr k)) m) ^ 2) =
      1875811097 / 240279621120 := by
  set g : ℕ → ℝ := fun m => (currRaw (fun k => probeV (Sum.inr k)) m) ^ 2
  have hg : Summable g := (currRaw_sq_bound probeV).1
  have hw : ∀ k : ℕ, weightedCurr (fun n => probeV (Sum.inr n)) k =
      if k ≤ 1 then 0 else (1 / 4 : ℝ) ^ k := by
    intro k
    change weightedCurr (fun n => if n ≤ 1 then 0 else (1 / 2 : ℝ) ^ n) k = _
    unfold weightedCurr
    by_cases hk1 : k ≤ 1
    · simp [hk1]
    · simp only [hk1, ↓reduceIte]
      rw [← mul_pow]; norm_num
  let plain : ℕ → ℝ := fun m => if m ≤ 2 then 0 else ((1 / 4 : ℝ) ^ m - (1 / 16 : ℝ) ^ m) ^ 2
  let corr : ℕ → ℝ := fun m => g m - plain m
  have hplain_s : Summable plain := by
    refine Summable.of_nonneg_of_le (fun m => by dsimp only [plain]; split_ifs <;> positivity)
      (fun m => ?_) (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num))
    dsimp only [plain]
    split_ifs
    · positivity
    · have h1 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ m := pow_nonneg (by norm_num) m
      have h2 : (1 / 16 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have h3 : ((1 / 4 : ℝ) ^ m) ^ 2 = (1 / 16 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
      have h4 : ((1 / 4 : ℝ) ^ m - (1 / 16 : ℝ) ^ m) ^ 2 ≤ ((1 / 4 : ℝ) ^ m) ^ 2 := by nlinarith
      linarith
  have hcorr_s : Summable corr := hg.sub hplain_s
  have hsplit_g : ∑' m, g m = (∑' m, plain m) + (∑' m, corr m) := by
    have : g = fun m => plain m + corr m := by funext m; dsimp only [corr]; ring
    rw [this, hplain_s.tsum_add hcorr_s]
  have hplain_val : ∑' m, plain m =
      ((1 / 16 : ℝ) ^ 3 / (1 - 1 / 16)) - 2 * ((1 / 64 : ℝ) ^ 3 / (1 - 1 / 64)) +
      ((1 / 256 : ℝ) ^ 3 / (1 - 1 / 256)) := by
    have hgeom3 : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
        (∑' m : ℕ, if m ≤ 2 then (0 : ℝ) else r ^ m) = r ^ 3 / (1 - r) := by
      intro r hr0 hr1
      have h1 : (∑' m : ℕ, if m ≤ 2 then (0 : ℝ) else r ^ m) =
          (∑' m : ℕ, if m ≤ 1 then (0 : ℝ) else r ^ m) - r ^ 2 := by
        have hadd : (fun m : ℕ => (if m ≤ 2 then (0 : ℝ) else r ^ m) + (if m = 2 then r ^ 2 else 0)) =
            fun m : ℕ => if m ≤ 1 then (0 : ℝ) else r ^ m := by
          funext m
          by_cases hm2 : m = 2
          · subst hm2; simp
          · by_cases hm1 : m ≤ 1
            · have : m ≤ 2 := by omega
              simp [hm1, this, hm2]
            · have : ¬ m ≤ 2 := by omega
              simp [hm1, this, hm2]
        have hs1 : Summable (fun m : ℕ => if m ≤ 2 then (0 : ℝ) else r ^ m) :=
          Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [positivity; exact le_rfl])
            (summable_geometric_of_lt_one hr0 hr1)
        have hs2 : Summable (fun m : ℕ => if m = 2 then r ^ 2 else 0) :=
          summable_of_ne_finset_zero (s := {2}) (fun m hm => by simp at hm; simp [hm])
        have hsum := hs1.tsum_add hs2
        rw [hadd] at hsum
        have h2 : (∑' m : ℕ, if m = 2 then r ^ 2 else 0) = r ^ 2 := by
          rw [tsum_eq_single 2 (fun m hm => by simp [hm])]; simp
        linarith
      rw [h1, tsum_geom_from_two hr0 hr1]
      have hne : 1 - r ≠ 0 := by linarith
      field_simp; ring
    have hfn : plain = fun m : ℕ =>
        (if m ≤ 2 then (0 : ℝ) else (1 / 16 : ℝ) ^ m) -
        2 * (if m ≤ 2 then (0 : ℝ) else (1 / 64 : ℝ) ^ m) +
        (if m ≤ 2 then (0 : ℝ) else (1 / 256 : ℝ) ^ m) := by
      funext m; dsimp only [plain]
      split_ifs
      · ring
      · have h1 : ((1 / 4 : ℝ) ^ m) ^ 2 = (1 / 16 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
        have h2 : (1 / 4 : ℝ) ^ m * (1 / 16 : ℝ) ^ m = (1 / 64 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        have h3 : ((1 / 16 : ℝ) ^ m) ^ 2 = (1 / 256 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
        nlinarith
    have hs16 : Summable (fun m : ℕ => if m ≤ 2 then (0 : ℝ) else (1 / 16 : ℝ) ^ m) :=
      summable_ite_geom (r := 1 / 16) (by norm_num) (by norm_num) _
    have hs64 : Summable (fun m : ℕ => if m ≤ 2 then (0 : ℝ) else (1 / 64 : ℝ) ^ m) :=
      summable_ite_geom (r := 1 / 64) (by norm_num) (by norm_num) _
    have hs256 : Summable (fun m : ℕ => if m ≤ 2 then (0 : ℝ) else (1 / 256 : ℝ) ^ m) :=
      summable_ite_geom (r := 1 / 256) (by norm_num) (by norm_num) _
    rw [hfn, (hs16.sub (hs64.mul_left 2)).tsum_add hs256, hs16.tsum_sub (hs64.mul_left 2),
      tsum_mul_left, hgeom3 (by norm_num) (by norm_num),
      hgeom3 (by norm_num) (by norm_num), hgeom3 (by norm_num) (by norm_num)]
  have hcorr_zero : ∀ m : ℕ, m ≠ 1 → m ≠ 2 → m % 3 ≠ 2 → corr m = 0 := by
    intro m hm1 hm2 hm3
    dsimp only [corr, g, plain]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [currRaw]
    · have hmge3 : ¬ m ≤ 2 := by omega
      have h2m : ¬ 2 * m ≤ 1 := by omega
      have hm_gt1 : ¬ m ≤ 1 := by omega
      unfold currRaw
      rw [ite_eq_right (by omega : m ≠ 0), ite_eq_right hm3, hw m, hw (2 * m),
        ite_eq_right hm_gt1, ite_eq_right h2m, ite_eq_right hmge3]
      have h16 : (1 / 4 : ℝ) ^ (2 * m) = (1 / 16 : ℝ) ^ m := by rw [pow_mul]; norm_num
      rw [h16]; ring
  let c12 : ℕ → ℝ := fun m => if m = 1 ∨ m = 2 then corr m else 0
  let c3 : ℕ → ℝ := fun m => if m ≥ 5 ∧ m % 3 = 2 then corr m else 0
  have hcorr_split : corr = fun m => c12 m + c3 m := by
    funext m
    dsimp only [c12, c3]
    by_cases h12 : m = 1 ∨ m = 2
    · rw [ite_eq_left h12, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h12, zero_add]
      by_cases h3 : m % 3 = 2
      · have h5 : m ≥ 5 := by omega
        rw [ite_eq_left ⟨h5, h3⟩]
      · rw [ite_eq_right (fun h => h3 h.2)]
        exact hcorr_zero m (by omega) (by omega) h3
  have hc12_s : Summable c12 :=
    summable_of_ne_finset_zero (s := {1, 2}) (fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      dsimp only [c12]; rw [ite_eq_right (by tauto)])
  have hc3_s : Summable c3 := by
    have : c3 = fun m => corr m - c12 m := by
      funext m; have := congrFun hcorr_split m; linarith
    rw [this]; exact hcorr_s.sub hc12_s
  have hc12_val : ∑' m, c12 m = (1 / 256 : ℝ) + 225 / 65536 := by
    rw [tsum_eq_sum (s := ({1, 2} : Finset ℕ)) (fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      dsimp only [c12]; rw [ite_eq_right (by tauto)])]
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    dsimp only [c12, corr, g, plain]
    simp only [true_or, or_true, ↓reduceIte, currRaw, hw]
    norm_num
  have hc3_val : ∑' m, c3 m =
      -(2 / 64 : ℝ) * ((1 / 1024 : ℝ) / (1 - 1 / 1024))
      + (2 / 1024 : ℝ) * ((1 / 65536 : ℝ) / (1 - 1 / 65536))
      + (1 / 16 : ℝ) * ((1 / 256 : ℝ) / (1 - 1 / 256)) := by
    have hinj : Function.Injective (fun k : ℕ => 3 * k + 2) := fun x y h => by dsimp only at h; omega
    have heq : ∑' m, c3 m = ∑' k : ℕ, c3 (3 * k + 2) := by
      have h1 : HasSum c3 (∑' k : ℕ, c3 (3 * k + 2)) := by
        refine (hinj.hasSum_iff ?_).mp (hc3_s.comp_injective hinj).hasSum
        intro m hm
        dsimp only [c3]
        have h3 : ¬ m % 3 = 2 := fun h3 => hm ⟨m / 3, by dsimp only; omega⟩
        rw [ite_eq_right (fun h => h3 h.2)]
      exact h1.tsum_eq
    rw [heq]
    have hfn : (fun k : ℕ => c3 (3 * k + 2)) = fun k : ℕ =>
        -(2 / 64 : ℝ) * (if k = 0 then (0 : ℝ) else (1 / 1024 : ℝ) ^ k)
        + (2 / 1024 : ℝ) * (if k = 0 then (0 : ℝ) else (1 / 65536 : ℝ) ^ k)
        + (1 / 16 : ℝ) * (if k = 0 then (0 : ℝ) else (1 / 256 : ℝ) ^ k) := by
      funext k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [c3]
      · dsimp only [c3, corr, g, plain]
        have hge5 : 3 * k + 2 ≥ 5 ∧ (3 * k + 2) % 3 = 2 := by omega
        have hk0 : k ≠ 0 := by omega
        rw [ite_eq_left hge5, ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hk0]
        unfold currRaw
        rw [ite_eq_right (by omega : 3 * k + 2 ≠ 0), ite_eq_left hge5.2,
          hw (3 * k + 2), hw (2 * (3 * k + 2)), hw ((2 * (3 * k + 2) - 1) / 3),
          ite_eq_right (by omega : ¬ 3 * k + 2 ≤ 1),
          ite_eq_right (by omega : ¬ 2 * (3 * k + 2) ≤ 1),
          ite_eq_right (by omega : ¬ (2 * (3 * k + 2) - 1) / 3 ≤ 1),
          ite_eq_right (by omega : ¬ 3 * k + 2 ≤ 2),
          show (2 * (3 * k + 2) - 1) / 3 = 2 * k + 1 by omega]
        have hB : (1 / 4 : ℝ) ^ (2 * (3 * k + 2)) = (1 / 16 : ℝ) ^ (3 * k + 2) := by
          rw [pow_mul]; norm_num
        rw [hB]
        have hAC : (1 / 4 : ℝ) ^ (3 * k + 2) * (1 / 4 : ℝ) ^ (2 * k + 1) =
            (1 / 64 : ℝ) * (1 / 1024 : ℝ) ^ k := by
          rw [← pow_add, show 3 * k + 2 + (2 * k + 1) = 5 * k + 3 by ring, pow_add, pow_mul]
          norm_num; ring
        have hBC : (1 / 16 : ℝ) ^ (3 * k + 2) * (1 / 4 : ℝ) ^ (2 * k + 1) =
            (1 / 1024 : ℝ) * (1 / 65536 : ℝ) ^ k := by
          rw [pow_add, pow_add, pow_mul, pow_mul]
          have h1 : ((1 / 16 : ℝ) ^ 3) ^ k * ((1 / 4 : ℝ) ^ 2) ^ k = (1 / 65536 : ℝ) ^ k := by
            rw [← mul_pow]; norm_num
          calc ((1 / 16 : ℝ) ^ 3) ^ k * (1 / 16) ^ 2 * (((1 / 4) ^ 2) ^ k * (1 / 4) ^ 1)
              = ((1 / 16 : ℝ) ^ 2 * (1 / 4) ^ 1) * (((1 / 16) ^ 3) ^ k * ((1 / 4) ^ 2) ^ k) := by ring
            _ = (1 / 1024 : ℝ) * (1 / 65536 : ℝ) ^ k := by rw [h1]; norm_num
        have hCC : ((1 / 4 : ℝ) ^ (2 * k + 1)) ^ 2 = (1 / 16 : ℝ) * (1 / 256 : ℝ) ^ k := by
          rw [pow_add, pow_one, mul_pow, ← pow_mul, show 2 * k * 2 = 4 * k by ring, pow_mul]
          norm_num; ring
        have halg : ∀ A B C : ℝ, (A - B - C) ^ 2 - (A - B) ^ 2 = -2 * (A * C) + 2 * (B * C) + C ^ 2 := by
          intro A B C; ring
        rw [halg, hAC, hBC, hCC]; ring
    have hs1 : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (1 / 1024 : ℝ) ^ k) :=
      summable_ite_geom (r := 1 / 1024) (by norm_num) (by norm_num) _
    have hs2 : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (1 / 65536 : ℝ) ^ k) :=
      summable_ite_geom (r := 1 / 65536) (by norm_num) (by norm_num) _
    have hs3 : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (1 / 256 : ℝ) ^ k) :=
      summable_ite_geom (r := 1 / 256) (by norm_num) (by norm_num) _
    rw [hfn, ((hs1.mul_left _).add (hs2.mul_left _)).tsum_add (hs3.mul_left _),
      (hs1.mul_left _).tsum_add (hs2.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geom_from_one (by norm_num) (by norm_num),
      tsum_geom_from_one (by norm_num) (by norm_num),
      tsum_geom_from_one (by norm_num) (by norm_num)]
  rw [hsplit_g, hplain_val, hcorr_split, hc12_s.tsum_add hc3_s, hc12_val, hc3_val]
  norm_num

/-- **Pillar 1.5 — Exact certified first moments** across all four control maps and combined `3n + 1`:
`m_0 = 5/12`, `<v_div, B^* B v_div>` on `3n+1` (`11/372`), `3n-1` (`185/2604`),
`5n+1` (`205901/3637788`), `3n+5` (`1937/10416`), `<v_cur, J^* J v_cur>`, and
`m_1 = 8980853657 / 240279621120`. -/
theorem exact_first_moments_certified :
    moment 0 = 5 / 12 ∧
    (∑' n : ℕ, (divRaw 3 2 (fun k => probeV (Sum.inl k)) n) ^ 2) = 11 / 372 ∧
    (∑' n : ℕ, (divRaw 3 1 (fun k => probeV (Sum.inl k)) n) ^ 2) = 185 / 2604 ∧
    (∑' n : ℕ, (divRaw 5 3 (fun k => probeV (Sum.inl k)) n) ^ 2) = 205901 / 3637788 ∧
    (∑' n : ℕ, (divRaw 3 4 (fun k => probeV (Sum.inl k)) n) ^ 2) = 1937 / 10416 ∧
    (∑' m : ℕ, (currRaw (fun k => probeV (Sum.inr k)) m) ^ 2) = 1875811097 / 240279621120 ∧
    moment 1 = 8980853657 / 240279621120 := by
  have hm0 : moment 0 = 5 / 12 := by
    have h0 : moment 0 = ‖probeV‖ ^ 2 := by
      unfold moment momentGen
      rw [pow_zero]
      exact real_inner_self_eq_norm_sq probeV
    rw [h0, gramSpace_norm_sq_split]
    have hl : (∑' n : ℕ, (probeV (Sum.inl n)) ^ 2) = 1 / 3 := by
      have hfn : (fun n : ℕ => (probeV (Sum.inl n)) ^ 2) =
          fun n : ℕ => if n = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ n := by
        funext n
        change (if n = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ n) ^ 2 = _
        split_ifs
        · norm_num
        · rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [hfn, tsum_geom_from_one (by norm_num) (by norm_num)]; norm_num
    have hr : (∑' n : ℕ, (probeV (Sum.inr n)) ^ 2) = 1 / 12 := by
      have hfn : (fun n : ℕ => (probeV (Sum.inr n)) ^ 2) =
          fun n : ℕ => if n ≤ 1 then (0 : ℝ) else (1 / 4 : ℝ) ^ n := by
        funext n
        change (if n ≤ 1 then (0 : ℝ) else (1 / 2 : ℝ) ^ n) ^ 2 = _
        split_ifs
        · norm_num
        · rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [hfn, tsum_geom_from_two (by norm_num) (by norm_num)]; norm_num
    rw [hl, hr]; norm_num
  have hb32 : (∑' n : ℕ, (divRaw 3 2 (fun k => probeV (Sum.inl k)) n) ^ 2) = 11 / 372 := by
    rw [div_energy_gen_formula 3 2 (by decide) (by decide)]; norm_num
  have hb31 : (∑' n : ℕ, (divRaw 3 1 (fun k => probeV (Sum.inl k)) n) ^ 2) = 185 / 2604 := by
    rw [div_energy_gen_formula 3 1 (by decide) (by decide)]; norm_num
  have hb53 : (∑' n : ℕ, (divRaw 5 3 (fun k => probeV (Sum.inl k)) n) ^ 2) = 205901 / 3637788 := by
    rw [div_energy_gen_formula 5 3 (by decide) (by decide)]; norm_num
  have hb34 : (∑' n : ℕ, (divRaw 3 4 (fun k => probeV (Sum.inl k)) n) ^ 2) = 1937 / 10416 := by
    rw [div_energy_gen_formula 3 4 (by decide) (by decide)]; norm_num
  have hj := curr_energy_exact
  have hm1 : moment 1 = 8980853657 / 240279621120 := by
    unfold moment momentGen
    rw [pow_one, real_inner_comm, gramOpGen_inner_self_eq, gramSpace_norm_sq_split]
    change (∑' n : ℕ, (divRaw 3 2 (fun k => probeV (Sum.inl k)) n) ^ 2) +
      (∑' m : ℕ, (currRaw (fun k => probeV (Sum.inr k)) m) ^ 2) = _
    rw [hb32, hj]; norm_num
  exact ⟨hm0, hb32, hb31, hb53, hb34, hj, hm1⟩

end Pillar1GramHankel

/-! ## Section 2: Pillar 2 — Exact `(z^2, z^3)` Mahler / Berg–Meinardus Functional Equations,
Mirror-Error Equivalence, Jump-Energy Dichotomy & Local Bergman Rigidity -/

section Pillar2MahlerBergman

/-- Power series `F_a(z) = ∑_{n ≥ 1} a_n z^n` on the open unit disk `‖z‖ < 1`. -/
noncomputable def genSeries (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else a n * z ^ n

/-- Primitive sixth root of unity `ω = exp(2πi / 6)`. -/
noncomputable def omega6 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)

/-- Primitive cube root of unity `ξ = exp(2πi / 3) = ω^2`. -/
noncomputable def xi3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Residue-class Fourier projector `P_j^{(6)} F(z) = (1/6) ∑_{l < 6} ω^{-jl} F(ω^l z)`. -/
noncomputable def projMod6 (j : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 6 : ℂ) * ∑ l ∈ Finset.range 6, omega6 ^ (5 * j * l) * F (omega6 ^ l * z)

private theorem omega6_pow_six : omega6 ^ 6 = 1 := by
  unfold omega6
  rw [← Complex.exp_nat_mul]
  have h : ((6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 6) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private theorem omega6_norm : ‖omega6‖ = 1 := by
  unfold omega6
  have h : (2 * Real.pi * Complex.I / 6 : ℂ) = ((2 * Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem xi3_eq_omega6_sq : xi3 = omega6 ^ 2 := by
  unfold xi3 omega6
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem xi3_pow_three : xi3 ^ 3 = 1 := by
  rw [xi3_eq_omega6_sq, ← pow_mul, omega6_pow_six]

private theorem xi3_norm : ‖xi3‖ = 1 := by
  rw [xi3_eq_omega6_sq, norm_pow, omega6_norm, one_pow]

private theorem omega6_pow_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) : omega6 ^ k ≠ 1 := by
  unfold omega6
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((k : ℂ) / 6) * (2 * Real.pi * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    calc ((k : ℂ) / 6) * (2 * Real.pi * Complex.I)
        = (k : ℂ) * (2 * Real.pi * Complex.I / 6) := by ring
      _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
  have hrat : (k : ℂ) / 6 = (m : ℂ) := mul_right_cancel₀ hpi hmul
  have h6 : (k : ℂ) = (6 * m : ℤ) := by
    have : (k : ℂ) = (m : ℂ) * 6 := (div_eq_iff (by norm_num : (6 : ℂ) ≠ 0)).mp hrat
    push_cast; rw [this]; ring
  have hint : (k : ℤ) = 6 * m := by exact_mod_cast h6
  omega

private theorem omega6_geom_sum (r : ℕ) :
    (∑ l ∈ Finset.range 6, (omega6 ^ r) ^ l) = if r % 6 = 0 then (6 : ℂ) else 0 := by
  have hr6 : omega6 ^ r = omega6 ^ (r % 6) := by
    conv_lhs => rw [← Nat.div_add_mod r 6, pow_add, pow_mul, omega6_pow_six, one_pow, one_mul]
  rw [hr6]
  by_cases h0 : r % 6 = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    have hlt : r % 6 < 6 := Nat.mod_lt r (by decide)
    have hne : omega6 ^ (r % 6) ≠ 1 := omega6_pow_ne_one (by omega) (by omega)
    have hmul := geom_sum_mul (omega6 ^ (r % 6)) 6
    have hpow : (omega6 ^ (r % 6)) ^ 6 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, omega6_pow_six, one_pow]
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private theorem xi3_geom_sum (r : ℕ) :
    (1 : ℂ) + xi3 ^ r + xi3 ^ (2 * r) = if r % 3 = 0 then 3 else 0 := by
  have hr3 : xi3 ^ r = xi3 ^ (r % 3) := by
    conv_lhs => rw [← Nat.div_add_mod r 3, pow_add, pow_mul, xi3_pow_three, one_pow, one_mul]
  have h2r : xi3 ^ (2 * r) = (xi3 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2r, hr3]
  by_cases h0 : r % 3 = 0
  · simp [h0]; norm_num
  · rw [ite_eq_right h0]
    have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
    have hne : xi3 ^ (r % 3) ≠ 1 := by
      rw [xi3_eq_omega6_sq, ← pow_mul]
      exact omega6_pow_ne_one (by omega) (by omega)
    have hmul : (1 + xi3 ^ (r % 3) + (xi3 ^ (r % 3)) ^ 2) * (xi3 ^ (r % 3) - 1) = 0 := by
      have h3 : (xi3 ^ (r % 3)) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, xi3_pow_three, one_pow]
      linear_combination h3
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private theorem genSeries_summable {a : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * z ^ n) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (a 0)) (hM 0)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M) (fun n => ?_)
  split_ifs
  · rw [norm_zero]; exact mul_nonneg hM0 (pow_nonneg (norm_nonneg z) n)
  · rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg z) n)

private theorem power_series_unique_zero {c : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖c n‖ ≤ M)
    (hzero : ∀ z : ℂ, ‖z‖ < 1 → (∑' n : ℕ, c n * z ^ n) = 0) : ∀ n : ℕ, c n = 0 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (c 0)) (hM 0)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra hcn
    have hcpos : 0 < ‖c n‖ := norm_pos_iff.mpr hcn
    let r : ℝ := min (1 / 2) (‖c n‖ / (4 * (M + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
    have hr_lt_one : r < 1 := by linarith
    have hr_le_bound : r ≤ ‖c n‖ / (4 * (M + 1)) := min_le_right _ _
    have hz_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]; exact hr_lt_one
    have hsum_all : Summable (fun k : ℕ => c k * (r : ℂ) ^ k) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one).mul_left M)
        (fun k => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
          exact mul_le_mul_of_nonneg_right (hM k) (pow_nonneg (le_of_lt hr_pos) k))
    have h0 := hzero (r : ℂ) hz_norm
    -- Shift index by n since c k = 0 for k < n
    have hshift : (∑' k : ℕ, c (n + k) * (r : ℂ) ^ (n + k)) = 0 := by
      have heq : (∑' k : ℕ, c k * (r : ℂ) ^ k) =
          (∑ k ∈ Finset.range n, c k * (r : ℂ) ^ k) + ∑' k : ℕ, c (k + n) * (r : ℂ) ^ (k + n) :=
        (hsum_all.sum_add_tsum_nat_add n).symm
      have hhead : ∑ k ∈ Finset.range n, c k * (r : ℂ) ^ k = 0 :=
        Finset.sum_eq_zero (fun k hk => by rw [ih k (Finset.mem_range.mp hk), zero_mul])
      rw [hhead, zero_add] at heq
      have hcomm : (∑' k : ℕ, c (n + k) * (r : ℂ) ^ (n + k)) =
          ∑' k : ℕ, c (k + n) * (r : ℂ) ^ (k + n) := by
        congr 1; funext k; rw [add_comm]
      rw [hcomm, ← heq]; exact h0
    have hsum_tail : Summable (fun k : ℕ => c (n + k) * (r : ℂ) ^ (n + k)) :=
      ((summable_nat_add_iff n).mpr hsum_all).congr (fun k => by rw [add_comm])
    rw [hsum_tail.tsum_eq_zero_add, add_zero] at hshift
    -- Factor out (r : ℂ) ^ n
    have htail_eq : (∑' k : ℕ, c (n + (k + 1)) * (r : ℂ) ^ (n + (k + 1))) =
        (r : ℂ) ^ n * ((r : ℂ) * ∑' k : ℕ, c (n + 1 + k) * (r : ℂ) ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext k
      rw [show n + (k + 1) = n + 1 + k by omega, pow_add, pow_add, pow_one]; ring
    rw [htail_eq] at hshift
    have hfac : (r : ℂ) ^ n * (c n + (r : ℂ) * ∑' k : ℕ, c (n + 1 + k) * (r : ℂ) ^ k) = 0 := by
      linear_combination hshift
    have hrn_ne : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos))
    have hcancel : c n = -((r : ℂ) * ∑' k : ℕ, c (n + 1 + k) * (r : ℂ) ^ k) := by
      have := (mul_eq_zero.mp hfac).resolve_left hrn_ne
      linear_combination this
    have htail_norm : ‖∑' k : ℕ, c (n + 1 + k) * (r : ℂ) ^ k‖ ≤ 2 * M := by
      have hs_tail : Summable (fun k : ℕ => ‖c (n + 1 + k) * (r : ℂ) ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
          exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (le_of_lt hr_pos) k))
          ((summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one).mul_left M)
      calc ‖∑' k : ℕ, c (n + 1 + k) * (r : ℂ) ^ k‖
          ≤ ∑' k : ℕ, ‖c (n + 1 + k) * (r : ℂ) ^ k‖ := norm_tsum_le_tsum_norm hs_tail
        _ ≤ ∑' k : ℕ, M * r ^ k := Summable.tsum_le_tsum (fun k => by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
            exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (le_of_lt hr_pos) k))
            hs_tail ((summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one).mul_left M)
        _ = M * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one]
        _ ≤ M * 2 := by
            apply mul_le_mul_of_nonneg_left _ hM0
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        _ = 2 * M := by ring
    have hle : ‖c n‖ ≤ r * (2 * M) := by
      rw [hcancel, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      exact mul_le_mul_of_nonneg_left htail_norm (le_of_lt hr_pos)
    have hlt : r * (2 * M) < ‖c n‖ := by
      have h1 : r * (2 * M) ≤ (‖c n‖ / (4 * (M + 1))) * (2 * M) :=
        mul_le_mul_of_nonneg_right hr_le_bound (by linarith)
      have h2 : (‖c n‖ / (4 * (M + 1))) * (2 * M) = ‖c n‖ * (M / (2 * (M + 1))) := by
        field_simp; ring
      have h3 : M / (2 * (M + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    linarith

private theorem projMod6_genSeries {a : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    projMod6 j (genSeries a) z =
      ∑' n : ℕ, if n ≠ 0 ∧ n % 6 = j % 6 then a n * z ^ n else 0 := by
  unfold projMod6 genSeries
  have hsum_l : ∀ l ∈ Finset.range 6,
      Summable (fun n : ℕ => omega6 ^ (5 * j * l) * (if n = 0 then 0 else a n * (omega6 ^ l * z) ^ n)) := by
    intro l _
    have hzl : ‖omega6 ^ l * z‖ < 1 := by
      rw [norm_mul, norm_pow, omega6_norm, one_pow, one_mul]; exact hz
    exact (genSeries_summable hM hzl).mul_left _
  have hcomm : ∑ l ∈ Finset.range 6,
        omega6 ^ (5 * j * l) * ∑' n : ℕ, (if n = 0 then 0 else a n * (omega6 ^ l * z) ^ n) =
      ∑' n : ℕ, ∑ l ∈ Finset.range 6,
        omega6 ^ (5 * j * l) * (if n = 0 then 0 else a n * (omega6 ^ l * z) ^ n) := by
    have h1 : ∀ l ∈ Finset.range 6,
        omega6 ^ (5 * j * l) * ∑' n : ℕ, (if n = 0 then 0 else a n * (omega6 ^ l * z) ^ n) =
        ∑' n : ℕ, omega6 ^ (5 * j * l) * (if n = 0 then 0 else a n * (omega6 ^ l * z) ^ n) :=
      fun l _ => tsum_mul_left.symm
    rw [Finset.sum_congr rfl h1, Summable.tsum_finsetSum hsum_l]
  rw [hcomm, ← tsum_mul_left]
  congr 1; funext n
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    have hterm : ∀ l ∈ Finset.range 6,
        omega6 ^ (5 * j * l) * (a n * (omega6 ^ l * z) ^ n) =
        (a n * z ^ n) * (omega6 ^ (5 * j + n)) ^ l := by
      intro l _
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l n]
      calc omega6 ^ (5 * j * l) * (a n * (omega6 ^ (n * l) * z ^ n))
          = (a n * z ^ n) * (omega6 ^ (5 * j * l) * omega6 ^ (n * l)) := by ring
        _ = (a n * z ^ n) * omega6 ^ (5 * j * l + n * l) := by rw [pow_add]
        _ = (a n * z ^ n) * omega6 ^ ((5 * j + n) * l) := by congr 2; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, omega6_geom_sum]
    have hmod : (5 * j + n) % 6 = 0 ↔ n % 6 = j % 6 := by omega
    by_cases h6 : n % 6 = j % 6
    · rw [ite_eq_left (hmod.mpr h6), ite_eq_left h6]; ring
    · rw [ite_eq_right (fun h => h6 (hmod.mp h)), ite_eq_right h6]; ring

private theorem doubling_genSeries {a : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) :
    genSeries a z + genSeries a (-z) =
      2 * ∑' k : ℕ, if k = 0 then (0 : ℂ) else a (2 * k) * (z ^ 2) ^ k := by
  unfold genSeries
  have hs1 := genSeries_summable hM hz
  have hs2 := genSeries_summable hM (by rwa [norm_neg] : ‖-z‖ < 1)
  rw [← hs1.tsum_add hs2]
  have hsum_add : Summable (fun n : ℕ =>
      (if n = 0 then (0 : ℂ) else a n * z ^ n) + (if n = 0 then 0 else a n * (-z) ^ n)) :=
    hs1.add hs2
  have hev : Summable (fun k : ℕ =>
      (if 2 * k = 0 then (0 : ℂ) else a (2 * k) * z ^ (2 * k)) +
      (if 2 * k = 0 then 0 else a (2 * k) * (-z) ^ (2 * k))) :=
    hsum_add.comp_injective (fun x y h => by omega)
  have hodd : Summable (fun k : ℕ =>
      (if 2 * k + 1 = 0 then (0 : ℂ) else a (2 * k + 1) * z ^ (2 * k + 1)) +
      (if 2 * k + 1 = 0 then 0 else a (2 * k + 1) * (-z) ^ (2 * k + 1))) :=
    hsum_add.comp_injective (fun x y h => by omega)
  have hsplit := tsum_even_add_odd (f := fun n : ℕ =>
      (if n = 0 then (0 : ℂ) else a n * z ^ n) + (if n = 0 then 0 else a n * (-z) ^ n)) hev hodd
  rw [← hsplit]
  have hodd0 : (∑' k : ℕ,
      ((if 2 * k + 1 = 0 then (0 : ℂ) else a (2 * k + 1) * z ^ (2 * k + 1)) +
       (if 2 * k + 1 = 0 then 0 else a (2 * k + 1) * (-z) ^ (2 * k + 1)))) = 0 := by
    have hz0 : ∀ k : ℕ,
        (if 2 * k + 1 = 0 then (0 : ℂ) else a (2 * k + 1) * z ^ (2 * k + 1)) +
        (if 2 * k + 1 = 0 then 0 else a (2 * k + 1) * (-z) ^ (2 * k + 1)) = 0 := by
      intro k
      simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, Odd.neg_pow ⟨k, rfl⟩]; ring
    rw [tsum_congr hz0, tsum_zero]
  rw [hodd0, add_zero, ← tsum_mul_left]
  congr 1; funext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [show 2 * k ≠ 0 by omega, show k ≠ 0 by omega, ↓reduceIte]
    rw [Even.neg_pow ⟨k, by ring⟩, pow_mul]; ring

/-- **Pillar 2.1 — Exact `(z^2, z^3)` Mahler / Berg–Meinardus & `(FE)` equivalence on the unit disk**:
for any bounded `a : ℕ → ℂ` with `a 0 = 0`, `T`-invariance is equivalent to the single functional
equation `(FE)`, and equivalent to exact doubling + Berg–Meinardus `(z^2, z^3)`! -/
theorem mahler_functional_eq_iff_invariant (a : ℕ → ℂ) (_ha0 : a 0 = 0)
    (M : ℝ) (hM : ∀ n, ‖a n‖ ≤ M) :
    (∀ n ≥ 1, a n = a (T n)) ↔
      (∀ z : ℂ, ‖z‖ < 1 →
        z * (genSeries a (z ^ 3) - genSeries a (z ^ 6)) = projMod6 4 (genSeries a) z) ∧
      (∀ z : ℂ, ‖z‖ < 1 →
        genSeries a z + genSeries a (-z) = 2 * genSeries a (z ^ 2)) ∧
      (∀ z : ℂ, ‖z‖ < 1 →
        3 * z * (genSeries a (z ^ 3) - genSeries a (z ^ 6)) =
          genSeries a (z ^ 2) + xi3 * genSeries a (xi3 * z ^ 2) +
            xi3 ^ 2 * genSeries a (xi3 ^ 2 * z ^ 2)) ∧
      (∀ z : ℂ, ‖z‖ < 1 →
        z * (genSeries a (z ^ 3) - genSeries a (-z ^ 3)) = 2 * projMod6 4 (genSeries a) z) := by
  -- Helper: expand LHS of (FE) as a power series in z
  have hFE_lhs : ∀ z : ℂ, ‖z‖ < 1 →
      z * (genSeries a (z ^ 3) - genSeries a (z ^ 6)) =
      ∑' m : ℕ, (if m % 6 = 1 ∧ 7 ≤ m then a ((m - 1) / 3) - a ((m - 1) / 6)
        else if m % 6 = 4 then a ((m - 1) / 3) else 0) * z ^ m := by
    intro z hz
    have hz3 : ‖z ^ 3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
    have hz6 : ‖z ^ 6‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
    unfold genSeries
    have hs3 := genSeries_summable hM hz3
    have hs6 := genSeries_summable hM hz6
    -- Rewrite ∑_n a_n z^{3n+1} - ∑_k a_k z^{6k+1} via HasSum on the two residue classes
    have h1 : HasSum (fun m : ℕ => if m % 3 = 1 ∧ 4 ≤ m then a ((m - 1) / 3) * z ^ m else 0)
        (z * ∑' n : ℕ, if n = 0 then (0 : ℂ) else a n * (z ^ 3) ^ n) := by
      rw [← tsum_mul_left]
      have hinj : Function.Injective (fun n : ℕ => 3 * n + 1) := fun x y h => by dsimp only at h; omega
      have hcomp : ((fun m : ℕ => if m % 3 = 1 ∧ 4 ≤ m then a ((m - 1) / 3) * z ^ m else 0) ∘
          fun n => 3 * n + 1) = fun n => z * (if n = 0 then 0 else a n * (z ^ 3) ^ n) := by
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp only [Function.comp]
          have hcond : (3 * n + 1) % 3 = 1 ∧ 4 ≤ 3 * n + 1 := by omega
          rw [ite_eq_left hcond, ite_eq_right (by omega : n ≠ 0),
            show (3 * n + 1 - 1) / 3 = n by omega, pow_succ, pow_mul]; ring
      refine (hinj.hasSum_iff ?_).mp (by rw [hcomp]; exact (hs3.mul_left z).hasSum)
      intro m hm
      have hnot : ¬ (m % 3 = 1 ∧ 4 ≤ m) := by
        rintro ⟨hmod, h4⟩; exact hm ⟨m / 3, by dsimp only; omega⟩
      simp [hnot]
    have h2 : HasSum (fun m : ℕ => if m % 6 = 1 ∧ 7 ≤ m then a ((m - 1) / 6) * z ^ m else 0)
        (z * ∑' k : ℕ, if k = 0 then (0 : ℂ) else a k * (z ^ 6) ^ k) := by
      rw [← tsum_mul_left]
      have hinj : Function.Injective (fun k : ℕ => 6 * k + 1) := fun x y h => by dsimp only at h; omega
      have hcomp : ((fun m : ℕ => if m % 6 = 1 ∧ 7 ≤ m then a ((m - 1) / 6) * z ^ m else 0) ∘
          fun k => 6 * k + 1) = fun k => z * (if k = 0 then 0 else a k * (z ^ 6) ^ k) := by
        funext k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · simp only [Function.comp]
          have hcond : (6 * k + 1) % 6 = 1 ∧ 7 ≤ 6 * k + 1 := by omega
          rw [ite_eq_left hcond, ite_eq_right (by omega : k ≠ 0),
            show (6 * k + 1 - 1) / 6 = k by omega, pow_succ, pow_mul]; ring
      refine (hinj.hasSum_iff ?_).mp (by rw [hcomp]; exact (hs6.mul_left z).hasSum)
      intro m hm
      have hnot : ¬ (m % 6 = 1 ∧ 7 ≤ m) := by
        rintro ⟨hmod, h7⟩; exact hm ⟨m / 6, by dsimp only; omega⟩
      simp [hnot]
    have hsub := h1.sub h2
    rw [← mul_sub] at hsub
    rw [← hsub.tsum_eq]
    congr 1; funext m
    by_cases h16 : m % 6 = 1 ∧ 7 ≤ m
    · have h3 : m % 3 = 1 ∧ 4 ≤ m := by omega
      have h4 : ¬ m % 6 = 4 := by omega
      rw [ite_eq_left h3, ite_eq_left h16, ite_eq_left h16]; ring
    · by_cases h4 : m % 6 = 4
      · have h3 : m % 3 = 1 ∧ 4 ≤ m := by omega
        rw [ite_eq_left h3, ite_eq_right h16, ite_eq_right h16, ite_eq_left h4]; ring
      · have h3 : ¬ (m % 3 = 1 ∧ 4 ≤ m) := by omega
        rw [ite_eq_right h3, ite_eq_right h16, ite_eq_right h16, ite_eq_right h4]; ring
  constructor
  · intro hinv
    have hdoub : ∀ k ≥ 1, a (2 * k) = a k := by
      intro k hk
      have h := hinv (2 * k) (by omega)
      have hT : T (2 * k) = k := by unfold T; simp
      rwa [hT] at h
    have hodd_step : ∀ k : ℕ, a (2 * k + 1) = a (3 * k + 2) := by
      intro k
      have h := hinv (2 * k + 1) (by omega)
      have hT : T (2 * k + 1) = 3 * k + 2 := by
        unfold T; rw [ite_eq_right (by omega)]; omega
      rwa [hT] at h
    have hodd6 : ∀ k : ℕ, a (2 * k + 1) = a (6 * k + 4) := by
      intro k
      rw [hodd_step k, ← hdoub (3 * k + 2) (by omega)]
      congr 1; omega
    have hFE : ∀ z : ℂ, ‖z‖ < 1 →
        z * (genSeries a (z ^ 3) - genSeries a (z ^ 6)) = projMod6 4 (genSeries a) z := by
      intro z hz
      rw [hFE_lhs z hz, projMod6_genSeries hM 4 hz]
      congr 1; funext m
      by_cases h16 : m % 6 = 1 ∧ 7 ≤ m
      · have hne4 : ¬ (m ≠ 0 ∧ m % 6 = 4 % 6) := by omega
        have hk : (m - 1) / 3 = 2 * ((m - 1) / 6) := by omega
        have hk1 : 1 ≤ (m - 1) / 6 := by omega
        rw [ite_eq_left h16, ite_eq_right hne4, hk, hdoub _ hk1, sub_self, zero_mul]
      · by_cases h4 : m % 6 = 4
        · have hm4 : m ≠ 0 ∧ m % 6 = 4 % 6 := by omega
          have hm_eq : m = 6 * ((m - 4) / 6) + 4 := by omega
          have hdiv : (m - 1) / 3 = 2 * ((m - 4) / 6) + 1 := by omega
          rw [ite_eq_right h16, ite_eq_left h4, ite_eq_left hm4, hdiv, hodd6, ← hm_eq]
        · have hne4 : ¬ (m ≠ 0 ∧ m % 6 = 4 % 6) := by omega
          rw [ite_eq_right h16, ite_eq_right h4, ite_eq_right hne4, zero_mul]
    have hD : ∀ z : ℂ, ‖z‖ < 1 →
        genSeries a z + genSeries a (-z) = 2 * genSeries a (z ^ 2) := by
      intro z hz
      rw [doubling_genSeries hM hz]
      unfold genSeries
      congr 1; congr 1; funext k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [show k ≠ 0 by omega, ↓reduceIte, hdoub k hk]
    have hBM : ∀ z : ℂ, ‖z‖ < 1 →
        3 * z * (genSeries a (z ^ 3) - genSeries a (z ^ 6)) =
          genSeries a (z ^ 2) + xi3 * genSeries a (xi3 * z ^ 2) +
            xi3 ^ 2 * genSeries a (xi3 ^ 2 * z ^ 2) := by
      intro z hz
      have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
      have hxz2 : ‖xi3 * z ^ 2‖ < 1 := by rw [norm_mul, xi3_norm, one_mul]; exact hz2
      have hx2z2 : ‖xi3 ^ 2 * z ^ 2‖ < 1 := by rw [norm_mul, norm_pow, xi3_norm, one_pow, one_mul]; exact hz2
      have hrhs : genSeries a (z ^ 2) + xi3 * genSeries a (xi3 * z ^ 2) +
          xi3 ^ 2 * genSeries a (xi3 ^ 2 * z ^ 2) =
          3 * ∑' k : ℕ, a (3 * k + 2) * z ^ (6 * k + 4) := by
        unfold genSeries
        have hs0 := genSeries_summable hM hz2
        have hs1 := (genSeries_summable hM hxz2).mul_left xi3
        have hs2 := (genSeries_summable hM hx2z2).mul_left (xi3 ^ 2)
        rw [← tsum_mul_left, ← tsum_mul_left, ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
        have hcomb : (fun n : ℕ =>
            (if n = 0 then (0 : ℂ) else a n * (z ^ 2) ^ n) +
            xi3 * (if n = 0 then 0 else a n * (xi3 * z ^ 2) ^ n) +
            xi3 ^ 2 * (if n = 0 then 0 else a n * (xi3 ^ 2 * z ^ 2) ^ n)) =
            fun n : ℕ => if n % 3 = 2 then 3 * (a n * z ^ (2 * n)) else 0 := by
          funext n
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · simp only [show n ≠ 0 by omega, ↓reduceIte]
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
            have hfac : a n * z ^ (2 * n) + xi3 * (a n * (xi3 ^ n * z ^ (2 * n))) +
                xi3 ^ 2 * (a n * (xi3 ^ (2 * n) * z ^ (2 * n))) =
                (1 + xi3 ^ (n + 1) + xi3 ^ (2 * (n + 1))) * (a n * z ^ (2 * n)) := by
              rw [pow_succ, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
            rw [hfac, xi3_geom_sum]
            have hmod : (n + 1) % 3 = 0 ↔ n % 3 = 2 := by omega
            by_cases h3 : n % 3 = 2
            · rw [ite_eq_left (hmod.mpr h3), ite_eq_left h3]
            · rw [ite_eq_right (fun h => h3 (hmod.mp h)), ite_eq_right h3, zero_mul]
        rw [hcomb, ← tsum_mul_left]
        have hinj : Function.Injective (fun k : ℕ => 3 * k + 2) := fun x y h => by dsimp only at h; omega
        have hsum_full : Summable (fun n : ℕ => if n % 3 = 2 then 3 * (a n * z ^ (2 * n)) else 0) := by
          rw [← hcomb]; exact (hs0.add hs1).add hs2
        have hcomp : ((fun n : ℕ => if n % 3 = 2 then 3 * (a n * z ^ (2 * n)) else 0) ∘
            fun k => 3 * k + 2) = fun k => 3 * (a (3 * k + 2) * z ^ (6 * k + 4)) := by
          funext k
          simp only [Function.comp, show (3 * k + 2) % 3 = 2 by omega, ↓reduceIte,
            show 2 * (3 * k + 2) = 6 * k + 4 by ring]
        have hhs : HasSum (fun n : ℕ => if n % 3 = 2 then 3 * (a n * z ^ (2 * n)) else 0)
            (∑' k : ℕ, 3 * (a (3 * k + 2) * z ^ (6 * k + 4))) := by
          refine (hinj.hasSum_iff ?_).mp (by rw [hcomp]; exact ((hsum_full.comp_injective hinj).congr (fun k => congrFun hcomp k)).hasSum)
          intro n hn
          have h3 : ¬ n % 3 = 2 := fun h => hn ⟨n / 3, by dsimp only; omega⟩
          simp [h3]
        exact hhs.tsum_eq
      rw [hrhs, mul_assoc, hFE z hz, projMod6_genSeries hM 4 hz]
      congr 1
      have hinj : Function.Injective (fun k : ℕ => 6 * k + 4) := fun x y h => by dsimp only at h; omega
      have hsum_p : Summable (fun m : ℕ => if m ≠ 0 ∧ m % 6 = 4 % 6 then a m * z ^ m else 0) := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (max M 0)) (fun m => ?_)
        split_ifs
        · rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right ((hM m).trans (le_max_left _ _)) (pow_nonneg (norm_nonneg z) m)
        · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (pow_nonneg (norm_nonneg z) m)
      have hcomp : ((fun m : ℕ => if m ≠ 0 ∧ m % 6 = 4 % 6 then a m * z ^ m else 0) ∘
          fun k => 6 * k + 4) = fun k => a (3 * k + 2) * z ^ (6 * k + 4) := by
        funext k
        simp only [Function.comp]
        have hc : 6 * k + 4 ≠ 0 ∧ (6 * k + 4) % 6 = 4 % 6 := by omega
        rw [ite_eq_left hc, show 6 * k + 4 = 2 * (3 * k + 2) by ring, hdoub (3 * k + 2) (by omega)]
      have hhs : HasSum (fun m : ℕ => if m ≠ 0 ∧ m % 6 = 4 % 6 then a m * z ^ m else 0)
          (∑' k : ℕ, a (3 * k + 2) * z ^ (6 * k + 4)) := by
        refine (hinj.hasSum_iff ?_).mp (by rw [hcomp]; exact ((hsum_p.comp_injective hinj).congr (fun k => congrFun hcomp k)).hasSum)
        intro m hm
        have hnot : ¬ (m ≠ 0 ∧ m % 6 = 4 % 6) := by rintro ⟨_, h4⟩; exact hm ⟨m / 6, by dsimp only; omega⟩
        simp [hnot]
      exact hhs.tsum_eq
    have hOddProj : ∀ z : ℂ, ‖z‖ < 1 →
        z * (genSeries a (z ^ 3) - genSeries a (-z ^ 3)) = 2 * projMod6 4 (genSeries a) z := by
      intro z hz
      have hz3 : ‖z ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
      have h1 := hD (z ^ 3) hz3
      have h2 := hFE z hz
      have hsq : (z ^ 3) ^ 2 = z ^ 6 := by ring
      rw [hsq] at h1
      linear_combination 2 * h2 - z * h1
    exact ⟨hFE, hD, hBM, hOddProj⟩
  · rintro ⟨hFE, -, -, -⟩ n hn
    -- Apply power_series_unique_zero to LHS - RHS of (FE)
    let diff : ℕ → ℂ := fun m =>
      (if m % 6 = 1 ∧ 7 ≤ m then a ((m - 1) / 3) - a ((m - 1) / 6)
        else if m % 6 = 4 then a ((m - 1) / 3) else 0) -
      (if m ≠ 0 ∧ m % 6 = 4 % 6 then a m else 0)
    have hdiff_bdd : ∀ m, ‖diff m‖ ≤ 2 * max M 0 + max M 0 := by
      intro m
      have hM' : ∀ k, ‖a k‖ ≤ max M 0 := fun k => (hM k).trans (le_max_left _ _)
      have hM0 : 0 ≤ max M 0 := le_max_right _ _
      dsimp only [diff]
      refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
      · split_ifs
        · exact le_trans (norm_sub_le _ _) (by linarith [hM' ((m - 1) / 3), hM' ((m - 1) / 6)])
        · linarith [hM' ((m - 1) / 3)]
        · rw [norm_zero]; linarith
      · split_ifs
        · exact hM' m
        · rw [norm_zero]; exact hM0
    have hdiff_zero : ∀ z : ℂ, ‖z‖ < 1 → (∑' m : ℕ, diff m * z ^ m) = 0 := by
      intro z hz
      have h1 := hFE z hz
      rw [hFE_lhs z hz, projMod6_genSeries hM 4 hz] at h1
      have hs1 : Summable (fun m : ℕ =>
          (if m % 6 = 1 ∧ 7 ≤ m then a ((m - 1) / 3) - a ((m - 1) / 6)
            else if m % 6 = 4 then a ((m - 1) / 3) else 0) * z ^ m) := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (2 * max M 0)) (fun m => ?_)
        rw [norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) m)
        have hM' : ∀ k, ‖a k‖ ≤ max M 0 := fun k => (hM k).trans (le_max_left _ _)
        split_ifs
        · exact le_trans (norm_sub_le _ _) (by linarith [hM' ((m - 1) / 3), hM' ((m - 1) / 6)])
        · linarith [hM' ((m - 1) / 3), le_max_right M 0]
        · rw [norm_zero]; linarith [le_max_right M 0]
      have hs2 : Summable (fun m : ℕ => if m ≠ 0 ∧ m % 6 = 4 % 6 then a m * z ^ m else 0) := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (max M 0)) (fun m => ?_)
        split_ifs
        · rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right ((hM m).trans (le_max_left _ _)) (pow_nonneg (norm_nonneg z) m)
        · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (pow_nonneg (norm_nonneg z) m)
      have heq : (fun m : ℕ => diff m * z ^ m) = fun m =>
          (if m % 6 = 1 ∧ 7 ≤ m then a ((m - 1) / 3) - a ((m - 1) / 6)
            else if m % 6 = 4 then a ((m - 1) / 3) else 0) * z ^ m -
          (if m ≠ 0 ∧ m % 6 = 4 % 6 then a m * z ^ m else 0) := by
        funext m; dsimp only [diff]; split_ifs <;> ring
      rw [heq, hs1.tsum_sub hs2, h1, sub_self]
    have hcoeff0 := power_series_unique_zero hdiff_bdd hdiff_zero
    have hdoub : ∀ k ≥ 1, a (2 * k) = a k := by
      intro k hk
      have h0 := hcoeff0 (6 * k + 1)
      dsimp only [diff] at h0
      have h16 : (6 * k + 1) % 6 = 1 ∧ 7 ≤ 6 * k + 1 := by omega
      have hne4 : ¬ (6 * k + 1 ≠ 0 ∧ (6 * k + 1) % 6 = 4 % 6) := by omega
      rw [ite_eq_left h16, ite_eq_right hne4, sub_zero,
        show (6 * k + 1 - 1) / 3 = 2 * k by omega,
        show (6 * k + 1 - 1) / 6 = k by omega] at h0
      exact sub_eq_zero.mp h0
    by_cases hpar : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have hT : T (2 * k) = k := by unfold T; simp
      rw [hT]; exact hdoub k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      have h0 := hcoeff0 (6 * k + 4)
      dsimp only [diff] at h0
      have hnot1 : ¬ ((6 * k + 4) % 6 = 1 ∧ 7 ≤ 6 * k + 4) := by omega
      have h4 : (6 * k + 4) % 6 = 4 := by omega
      have h4' : 6 * k + 4 ≠ 0 ∧ (6 * k + 4) % 6 = 4 % 6 := by omega
      rw [ite_eq_right hnot1, ite_eq_left h4, ite_eq_left h4',
        show (6 * k + 4 - 1) / 3 = 2 * k + 1 by omega] at h0
      have hT : T (2 * k + 1) = 3 * k + 2 := by
        unfold T; rw [ite_eq_right (by omega)]; omega
      rw [hT, sub_eq_zero.mp h0, show 6 * k + 4 = 2 * (3 * k + 2) by ring]
      exact hdoub (3 * k + 2) (by omega)

/-- Basin of `1` under frozen `Collatz.iter`. -/
def basinOne (n : ℕ) : Prop := 0 < n ∧ ∃ k : ℕ, Collatz.iter k n = 1

/-- Complement of `Basin(1)` inside `ℕ_{>0}`. -/
def basinComp (n : ℕ) : Prop := 0 < n ∧ ¬ ∃ k : ℕ, Collatz.iter k n = 1

/-- Indicator generating function `F_1(z) = ∑_{n ∈ Basin(1)} z^n`. -/
noncomputable def basinOneSeries (z : ℂ) : ℂ :=
  genSeries (fun n => if basinOne n then 1 else 0) z

/-- Indicator generating function `F_E(z) = ∑_{n ∈ ℕ_{>0} \ Basin(1)} z^n`. -/
noncomputable def basinCompSeries (z : ℂ) : ℂ :=
  genSeries (fun n => if basinComp n then 1 else 0) z

private theorem basinOne_T_iff {n : ℕ} (hn : 1 ≤ n) : basinOne n ↔ basinOne (T n) := by
  have hT_pos : 0 < T n := by unfold T; split_ifs <;> omega
  have hstep : ∃ t, (t = 1 ∨ t = 2) ∧ T n = Collatz.iter t n := by
    unfold T
    by_cases hpar : n % 2 = 0
    · exact ⟨1, Or.inl rfl, by simp [Collatz.iter, Collatz.step, hpar]⟩
    · refine ⟨2, Or.inr rfl, ?_⟩
      have h3 : (3 * n + 1) % 2 = 0 := by omega
      simp [Collatz.iter, Collatz.step, hpar, h3]
  obtain ⟨t, ht, hTn⟩ := hstep
  unfold basinOne
  constructor
  · rintro ⟨_, k, hk⟩
    refine ⟨hT_pos, ?_⟩
    by_cases htk : t ≤ k
    · refine ⟨k - t, ?_⟩
      rw [hTn, ← iter_add_37a, show t + (k - t) = k by omega, hk]
    · have htriv : ∀ s, Collatz.iter s 1 = 1 ∨ Collatz.iter s 1 = 2 ∨ Collatz.iter s 1 = 4 := by
        intro s; induction s with
        | zero => left; rfl
        | succ s ih =>
          rw [show s + 1 = s + 1 from rfl, iter_add_37a]
          rcases ih with h | h | h <;> rw [h] <;> decide
      have h1 : T n = Collatz.iter (t - k) 1 := by
        rw [← hk, ← iter_add_37a, show k + (t - k) = t by omega, hTn]
      rcases htriv (t - k) with h | h | h
      · exact ⟨0, by rw [h1, h]; rfl⟩
      · exact ⟨1, by rw [h1, h]; rfl⟩
      · exact ⟨2, by rw [h1, h]; rfl⟩
  · rintro ⟨_, k, hk⟩
    exact ⟨hn, t + k, by rw [iter_add_37a, ← hTn, hk]⟩

/-- **Pillar 2.2 — Exact Mahler `(z^2, z^3)` & `(FE)` functional equation for `Basin(1)` and its
complement `E = ℕ_{>0} \ Basin(1)`**, plus `F_1(z) + F_E(z) = z / (1 - z)` and the exact
equivalence `Collatz.Conjecture ↔ F_E ≡ 0` on the open unit disk. -/
theorem basin_one_mahler_functional_eq :
    (∀ z : ℂ, ‖z‖ < 1 → basinOneSeries z + basinCompSeries z = z / (1 - z)) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      z * (basinOneSeries (z ^ 3) - basinOneSeries (z ^ 6)) = projMod6 4 basinOneSeries z ∧
      basinOneSeries z + basinOneSeries (-z) = 2 * basinOneSeries (z ^ 2) ∧
      3 * z * (basinOneSeries (z ^ 3) - basinOneSeries (z ^ 6)) =
        basinOneSeries (z ^ 2) + xi3 * basinOneSeries (xi3 * z ^ 2) +
          xi3 ^ 2 * basinOneSeries (xi3 ^ 2 * z ^ 2) ∧
      z * (basinOneSeries (z ^ 3) - basinOneSeries (-z ^ 3)) = 2 * projMod6 4 basinOneSeries z) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      z * (basinCompSeries (z ^ 3) - basinCompSeries (z ^ 6)) = projMod6 4 basinCompSeries z ∧
      basinCompSeries z + basinCompSeries (-z) = 2 * basinCompSeries (z ^ 2) ∧
      3 * z * (basinCompSeries (z ^ 3) - basinCompSeries (z ^ 6)) =
        basinCompSeries (z ^ 2) + xi3 * basinCompSeries (xi3 * z ^ 2) +
          xi3 ^ 2 * basinCompSeries (xi3 ^ 2 * z ^ 2) ∧
      z * (basinCompSeries (z ^ 3) - basinCompSeries (-z ^ 3)) = 2 * projMod6 4 basinCompSeries z) ∧
    (Collatz.Conjecture ↔ ∀ z : ℂ, ‖z‖ < 1 → basinCompSeries z = 0) := by
  have hbdd1 : ∀ n, ‖(if basinOne n then (1 : ℂ) else 0)‖ ≤ 1 := fun n => by
    split_ifs <;> simp
  have hbddE : ∀ n, ‖(if basinComp n then (1 : ℂ) else 0)‖ ≤ 1 := fun n => by
    split_ifs <;> simp
  have hinv1 : ∀ n ≥ 1, (if basinOne n then (1 : ℂ) else 0) =
      (if basinOne (T n) then 1 else 0) := fun n hn => by
    simp only [basinOne_T_iff hn]
  have hinvE : ∀ n ≥ 1, (if basinComp n then (1 : ℂ) else 0) =
      (if basinComp (T n) then 1 else 0) := fun n hn => by
    have hT_pos : 0 < T n := by unfold T; split_ifs <;> omega
    have hiff : basinComp n ↔ basinComp (T n) := by
      unfold basinComp
      have h1 := basinOne_T_iff hn
      unfold basinOne at h1
      tauto
    simp only [hiff]
  have hm1 := (mahler_functional_eq_iff_invariant (fun n => if basinOne n then 1 else 0)
    (by simp [basinOne]) 1 hbdd1).mp hinv1
  have hmE := (mahler_functional_eq_iff_invariant (fun n => if basinComp n then 1 else 0)
    (by simp [basinComp]) 1 hbddE).mp hinvE
  refine ⟨?_, fun z hz => ⟨hm1.1 z hz, hm1.2.1 z hz, hm1.2.2.1 z hz, hm1.2.2.2 z hz⟩,
    fun z hz => ⟨hmE.1 z hz, hmE.2.1 z hz, hmE.2.2.1 z hz, hmE.2.2.2 z hz⟩, ?_⟩
  · intro z hz
    unfold basinOneSeries basinCompSeries genSeries
    have hs1 := genSeries_summable hbdd1 hz
    have hsE := genSeries_summable hbddE hz
    rw [← hs1.tsum_add hsE]
    have hcomb : (fun n : ℕ =>
        (if n = 0 then (0 : ℂ) else (if basinOne n then 1 else 0) * z ^ n) +
        (if n = 0 then 0 else (if basinComp n then 1 else 0) * z ^ n)) =
        fun n : ℕ => if n = 0 then 0 else z ^ n := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 0),
          ite_eq_right (by omega : n ≠ 0)]
        by_cases h : ∃ k, Collatz.iter k n = 1
        · have h1 : basinOne n := ⟨hn, h⟩
          have h2 : ¬ basinComp n := fun hc => hc.2 h
          simp [h1, h2]
        · have h1 : ¬ basinOne n := fun hb => h hb.2
          have h2 : basinComp n := ⟨hn, h⟩
          simp [h1, h2]
    rw [hcomb]
    have hgeom : Summable (fun n : ℕ => z ^ n) := summable_geometric_of_norm_lt_one hz
    have hshift : (∑' n : ℕ, if n = 0 then (0 : ℂ) else z ^ n) = z * ∑' n : ℕ, z ^ n := by
      have hs0 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else z ^ n) :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) (fun n => by
          split_ifs
          · rw [norm_zero]; exact pow_nonneg (norm_nonneg z) n
          · rw [norm_pow])
      rw [hs0.tsum_eq_zero_add, ite_eq_left rfl, zero_add, ← tsum_mul_left]
      congr 1; funext n
      rw [ite_eq_right (Nat.succ_ne_zero n), pow_succ']
    rw [hshift, tsum_geometric_of_norm_lt_one hz]; ring
  · constructor
    · intro hconj z hz
      unfold basinCompSeries genSeries
      have hz0 : ∀ n : ℕ, (if n = 0 then (0 : ℂ) else (if basinComp n then 1 else 0) * z ^ n) = 0 := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hnot : ¬ basinComp n := fun hc => hc.2 (hconj n hn)
          simp [hnot]
      rw [tsum_congr hz0, tsum_zero]
    · intro hzero n hn
      have hcoeff0 := power_series_unique_zero (c := fun m => if basinComp m then (1 : ℂ) else 0)
        hbddE (fun z hz => by
          have h := hzero z hz
          unfold basinCompSeries genSeries at h
          have heq : (fun m : ℕ => (if basinComp m then (1 : ℂ) else 0) * z ^ m) =
              fun m => if m = 0 then 0 else (if basinComp m then 1 else 0) * z ^ m := by
            funext m
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp [basinComp]
            · simp [show m ≠ 0 by omega]
          rw [heq]; exact h) n
      by_contra hbad
      have hc : basinComp n := ⟨hn, hbad⟩
      simp [hc] at hcoeff0

/-! ### 2.2 Unconditional `H^2` blowup, non-periodicity, and `Basin(1)` approximate fixed points -/

/-- **Pillar 2.3 — Unconditional `H^2` radial blowup and non-periodicity** for every nonempty
proper `T`-invariant set (and explicitly for the `3n - 1` `5`-cycle complement!). -/
theorem hardy_l2_blowup_and_nonperiodicity_unconditional :
    (∀ E : Set ℕ, (∃ m ∈ E, 0 < m) → (∀ n ≥ 1, n ∈ E ↔ T n ∈ E) →
      ¬ BddAbove (Set.range (fun r : { r : ℝ // 0 < r ∧ r < 1 } =>
        ∑' n : ℕ, if n ∈ E then r.1 ^ (2 * n) else 0))) ∧
    (¬ BddAbove (Set.range (fun r : { r : ℝ // 0 < r ∧ r < 1 } =>
      ∑' n : ℕ, if ∃ k : ℕ, (Tminus^[k]) n = 5 then r.1 ^ (2 * n) else 0))) ∧
    (∀ a : ℕ → Bool, (∀ n ≥ 1, a n = a (T n)) →
      (∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, a (n + P) = a n) →
      ∀ m ≥ 1, ∀ n ≥ 1, a m = a n) := by
  have hray_blowup : ∀ (P : ℕ → Prop) (m : ℕ), 0 < m → (∀ k : ℕ, P (m * 2 ^ k)) →
      ¬ BddAbove (Set.range (fun r : { r : ℝ // 0 < r ∧ r < 1 } =>
        ∑' n : ℕ, if P n then r.1 ^ (2 * n) else 0)) := by
    intro P m hm hray ⟨B, hB⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * max B 0 + 1)
    set N : ℕ := m * 2 ^ K
    have hNpos : 0 < N := by positivity
    -- Choose r ∈ (0, 1) with r ^ (2 * N) ≥ 1 / 2
    have hlim : Tendsto (fun t : ℝ => t ^ (2 * N)) (nhds 1) (nhds (1 ^ (2 * N))) :=
      (continuous_pow (2 * N)).continuousAt
    rw [one_pow, Metric.tendsto_nhds_nhds] at hlim
    obtain ⟨δ, hδpos, hδ⟩ := hlim (1 / 2) (by norm_num)
    set r : ℝ := 1 - min (1 / 2) (δ / 2)
    have hr0 : 0 < r := by
      have : min (1 / 2) (δ / 2) ≤ 1 / 2 := min_le_left _ _
      linarith
    have hr1 : r < 1 := by
      have : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (by linarith)
      linarith
    have hr_dist : dist r 1 < δ := by
      rw [Real.dist_eq, show r - 1 = -min (1 / 2) (δ / 2) by ring, abs_neg,
        abs_of_pos (lt_min (by norm_num) (by linarith))]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hr_pow : (1 / 2 : ℝ) ≤ r ^ (2 * N) := by
      have h := hδ hr_dist
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    have hsum : Summable (fun n : ℕ => if P n then r ^ (2 * n) else 0) := by
      refine Summable.of_nonneg_of_le (fun n => by split_ifs; exact pow_nonneg (le_of_lt hr0) _; exact le_rfl)
        (fun n => by
          split_ifs
          · rw [pow_mul]
          · exact pow_nonneg (sq_nonneg r) n)
        (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith))
    let S : Finset ℕ := (Finset.range K).image (fun k => m * 2 ^ k)
    have hinj : Set.InjOn (fun k => m * 2 ^ k) (Finset.range K : Set ℕ) := by
      intro a _ b _ h
      dsimp only at h
      have h2 : 2 ^ a = 2 ^ b := Nat.eq_of_mul_eq_mul_left hm h
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2
    have hge : (K : ℝ) / 2 ≤ ∑' n : ℕ, if P n then r ^ (2 * n) else 0 := by
      calc (K : ℝ) / 2 = ∑ _k ∈ Finset.range K, (1 / 2 : ℝ) := by simp; ring
        _ ≤ ∑ k ∈ Finset.range K, r ^ (2 * (m * 2 ^ k)) := by
            apply Finset.sum_le_sum; intro k hk
            have hklt : k < K := Finset.mem_range.mp hk
            have hle : 2 * (m * 2 ^ k) ≤ 2 * N := by
              dsimp only [N]
              exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) (le_of_lt hklt)))
            exact le_trans hr_pow (pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) hle)
        _ = ∑ n ∈ S, if P n then r ^ (2 * n) else 0 := by
            rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
            apply Finset.sum_congr rfl; intro k _
            rw [ite_eq_left (hray k)]
        _ ≤ ∑' n : ℕ, if P n then r ^ (2 * n) else 0 :=
            hsum.sum_le_tsum S (fun n _ => by split_ifs; exact pow_nonneg (le_of_lt hr0) _; exact le_rfl)
    have hleB : (∑' n : ℕ, if P n then r ^ (2 * n) else 0) ≤ B :=
      hB ⟨⟨r, hr0, hr1⟩, rfl⟩
    have hBmax : B ≤ max B 0 := le_max_left B 0
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro E ⟨m, hmE, hmpos⟩ hinv
    refine hray_blowup (fun n => n ∈ E) m hmpos (fun k => ?_)
    induction k with
    | zero => simpa using hmE
    | succ k ih =>
      have hpos : 1 ≤ m * 2 ^ (k + 1) := Nat.succ_le_of_lt (by positivity)
      have hT : T (m * 2 ^ (k + 1)) = m * 2 ^ k := by
        unfold T
        rw [show m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) by rw [pow_succ]; ring,
          ite_eq_left (Nat.mul_mod_right 2 _), Nat.mul_div_right _ (by decide)]
      exact (hinv _ hpos).mpr (by rw [hT]; exact ih)
  · refine hray_blowup (fun n => ∃ k : ℕ, (Tminus^[k]) n = 5) 5 (by decide) (fun k => ?_)
    refine ⟨k, ?_⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hTm : Tminus (5 * 2 ^ (k + 1)) = 5 * 2 ^ k := by
        unfold Tminus
        rw [show 5 * 2 ^ (k + 1) = 2 * (5 * 2 ^ k) by rw [pow_succ]; ring,
          ite_eq_left (Nat.mul_mod_right 2 _), Nat.mul_div_right _ (by decide)]
      rw [hTm]; exact ih
  · -- Non-periodicity (Moonshot #4 §4.1)
    intro a hinv ⟨N, P, hPpos, hper⟩
    have hdoub : ∀ n ≥ 1, a (2 * n) = a n := fun n hn => by
      have h := hinv (2 * n) (by omega)
      have hT : T (2 * n) = n := by unfold T; simp
      rwa [hT] at h
    have hdoub_pow : ∀ k n, 1 ≤ n → a (2 ^ k * n) = a n := by
      intro k; induction k with
      | zero => intro n _; simp
      | succ k ih =>
        intro n hn
        rw [pow_succ', mul_assoc, hdoub _ (Nat.succ_le_of_lt (by positivity)), ih n hn]
    have hodd_step : ∀ n ≥ 1, n % 2 = 1 → a n = a (3 * n + 1) := by
      intro n hn hpar
      have h := hinv n hn
      have hT : T n = (3 * n + 1) / 2 := by unfold T; rw [ite_eq_right (by omega)]
      rw [h, hT, ← hdoub ((3 * n + 1) / 2) (by omega), show 2 * ((3 * n + 1) / 2) = 3 * n + 1 by omega]
    -- Upgrade eventual periodicity to global periodicity on ℕ_{>0} via doubling!
    have hper_all : ∀ n ≥ 1, a (n + P) = a n := by
      intro n hn
      have hN : N ≤ 2 ^ N * n := by
        have h1 : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
        nlinarith
      have h1 : a (2 ^ N * (n + P)) = a (2 ^ N * n + 2 ^ N * P) := by ring_nf
      have hstep_per : ∀ t m, N ≤ m → a (m + t * P) = a m := by
        intro t; induction t with
        | zero => intro m _; simp
        | succ t ih =>
          intro m hm
          rw [show m + (t + 1) * P = (m + t * P) + P by ring, hper _ (by omega), ih m hm]
      rw [← hdoub_pow N (n + P) (by omega), h1, hstep_per (2 ^ N) (2 ^ N * n) hN,
        hdoub_pow N n hn]
    -- Factor P = 2^e * 3^f * Q with gcd(Q, 6) = 1
    -- Strip factors of 2 from the period using doubling
    have hstrip2 : ∀ (q : ℕ), 0 < q → (∀ n ≥ 1, a (n + 2 * q) = a n) →
        ∀ n ≥ 1, a (n + q) = a n := by
      intro q hq h2q n hn
      rw [← hdoub (n + q) (by omega), ← hdoub n hn, show 2 * (n + q) = 2 * n + 2 * q by ring]
      exact h2q (2 * n) (by omega)
    have hstrip3 : ∀ (q : ℕ), 0 < q → q % 2 = 1 → (∀ n ≥ 1, a (n + 3 * q) = a n) →
        ∀ n ≥ 1, a (n + q) = a n := by
      intro q hq hqodd h3q n hn
      have h2q : ∀ n ≥ 1, a (n + 2 * q) = a n := by
        intro n hn
        by_cases hnodd : n % 2 = 1
        · have hn2q : (n + 2 * q) % 2 = 1 := by omega
          rw [hodd_step (n + 2 * q) (by omega) hn2q, hodd_step n hn hnodd]
          have h1 : 3 * (n + 2 * q) + 1 = (3 * n + 1 + 3 * q) + 3 * q := by ring
          rw [h1, h3q _ (by omega), h3q _ (by omega)]
        · -- n is even: n + 3*q is odd!
          have hm_odd : (n + 3 * q) % 2 = 1 := by omega
          have hm2q_odd : (n + 3 * q + 2 * q) % 2 = 1 := by omega
          rw [← h3q (n + 2 * q) (by omega), ← h3q n hn,
            show n + 2 * q + 3 * q = (n + 3 * q) + 2 * q by ring,
            hodd_step _ (by omega) hm2q_odd, hodd_step _ (by omega) hm_odd,
            show 3 * (n + 3 * q + 2 * q) + 1 = (3 * (n + 3 * q) + 1 + 3 * q) + 3 * q by ring,
            h3q _ (by omega), h3q _ (by omega)]
      exact hstrip2 q hq h2q n hn
    -- Reduce P to minimal period Q coprime to 6
    have hex_Q : ∃ Q : ℕ, 0 < Q ∧ Q % 2 = 1 ∧ Q % 3 ≠ 0 ∧ ∀ n ≥ 1, a (n + Q) = a n := by
      clear hper
      revert hPpos hper_all
      induction P using Nat.strongRecOn with
      | ind P ih =>
        intro hPpos hper_all
        by_cases h2 : P % 2 = 0
        · exact ih (P / 2) (by omega) (by omega)
            (hstrip2 (P / 2) (by omega) (by simpa [show 2 * (P / 2) = P by omega] using hper_all))
        · by_cases h3 : P % 3 = 0
          · exact ih (P / 3) (by omega) (by omega)
              (hstrip3 (P / 3) (by omega) (by omega)
                (by simpa [show 3 * (P / 3) = P by omega] using hper_all))
          · exact ⟨P, hPpos, by omega, h3, hper_all⟩
    obtain ⟨Q, hQpos, hQ2, hQ3, hQper⟩ := hex_Q
    have hmod_dvd : ∀ u v : ℕ, u ≤ v → u % Q = v % Q → Q ∣ v - u := by
      intro u v hle hmod
      refine ⟨v / Q - u / Q, ?_⟩
      have h1 := Nat.div_add_mod u Q
      have h2 := Nat.div_add_mod v Q
      have h3 : Q * (u / Q) ≤ Q * (v / Q) := Nat.mul_le_mul_left Q (Nat.div_le_div_right hle)
      rw [Nat.mul_sub_left_distrib]; omega
    -- Since Q is odd, a(3n + 1) = a(n) holds for ALL n ≥ 1 (pick odd m ∈ {n, n + Q})!
    have h3_all : ∀ n ≥ 1, a (3 * n + 1) = a n := by
      intro n hn
      by_cases hnodd : n % 2 = 1
      · exact (hodd_step n hn hnodd).symm
      · have hmodd : (n + Q) % 2 = 1 := by omega
        have hstep := hodd_step (n + Q) (by omega) hmodd
        rw [hQper n hn] at hstep
        have h3Q : a (3 * (n + Q) + 1) = a (3 * n + 1) := by
          rw [show 3 * (n + Q) + 1 = ((3 * n + 1 + Q) + Q) + Q by ring,
            hQper _ (by omega), hQper _ (by omega), hQper _ (by omega)]
        rw [← h3Q, ← hstep]
    -- Compose doubling and 3n+1 in opposite orders: a(6n + 1) = a(2n) = a(n) = a(3n+1) = a(6n+2)!
    have h6_shift : ∀ n ≥ 1, a (6 * n + 2) = a (6 * n + 1) := by
      intro n hn
      calc a (6 * n + 2) = a (2 * (3 * n + 1)) := by congr 1; ring
        _ = a (3 * n + 1) := hdoub (3 * n + 1) (by omega)
        _ = a n := h3_all n hn
        _ = a (2 * n) := (hdoub n hn).symm
        _ = a (3 * (2 * n) + 1) := (h3_all (2 * n) (by omega)).symm
        _ = a (6 * n + 1) := by congr 1; ring
    -- Since gcd(6, Q) = 1, 6 is invertible mod Q, so a(n + 1) = a(n) for all n ≥ 1!
    have hstep1 : ∀ n ≥ 1, a (n + 1) = a n := by
      intro n hn
      have hcop : Nat.Coprime 6 Q := by
        have h2 : Nat.Coprime 2 Q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ2)
        have h3 : Nat.Coprime 3 Q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
        simpa using h2.mul_left h3
      -- Find x ≥ 1 with 6 * x + 1 ≡ n (mod Q)
      obtain ⟨x, hx1, hxmod⟩ : ∃ x : ℕ, 1 ≤ x ∧ (6 * x + 1) % Q = n % Q := by
        -- Pick inverse of 6 mod Q using ZMod or Nat.gcdA; even simpler, Finset pigeonhole!
        have hcard : (Finset.range Q).card = ((Finset.range Q).image (fun x => (6 * (x + 1) + 1) % Q)).card := by
          symm
          rw [Finset.card_image_iff]
          intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at hx₁ hx₂
          rcases le_total x₂ x₁ with hle | hle
          · have hd := hmod_dvd (6 * (x₂ + 1) + 1) (6 * (x₁ + 1) + 1) (by omega) heq.symm
            have h6d : Q ∣ 6 * (x₁ - x₂) := by
              have : 6 * (x₁ + 1) + 1 - (6 * (x₂ + 1) + 1) = 6 * (x₁ - x₂) := by omega
              rwa [this] at hd
            have hxd := hcop.symm.dvd_of_dvd_mul_left h6d
            have : x₁ - x₂ = 0 := Nat.eq_zero_of_dvd_of_lt hxd (by omega)
            omega
          · have hd := hmod_dvd (6 * (x₁ + 1) + 1) (6 * (x₂ + 1) + 1) (by omega) heq
            have h6d : Q ∣ 6 * (x₂ - x₁) := by
              have : 6 * (x₂ + 1) + 1 - (6 * (x₁ + 1) + 1) = 6 * (x₂ - x₁) := by omega
              rwa [this] at hd
            have hxd := hcop.symm.dvd_of_dvd_mul_left h6d
            have : x₂ - x₁ = 0 := Nat.eq_zero_of_dvd_of_lt hxd (by omega)
            omega
        have hsub_img : (Finset.range Q).image (fun x => (6 * (x + 1) + 1) % Q) ⊆ Finset.range Q := by
          intro y hy
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_range.mpr (Nat.mod_lt _ hQpos)
        have heq_set := Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard)
        have hmem : n % Q ∈ (Finset.range Q).image (fun x => (6 * (x + 1) + 1) % Q) := by
          rw [heq_set]; exact Finset.mem_range.mpr (Nat.mod_lt n hQpos)
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
        exact ⟨x + 1, by omega, hx⟩
      have hper_mul : ∀ t m, 1 ≤ m → a (m + t * Q) = a m := by
        intro t; induction t with
        | zero => intro m _; simp
        | succ t ih =>
          intro m hm
          rw [show m + (t + 1) * Q = (m + t * Q) + Q by ring, hQper _ (by omega), ih m hm]
      have hmod_eq : ∀ u v, 1 ≤ u → 1 ≤ v → u % Q = v % Q → a u = a v := by
        intro u v hu hv hmod
        rcases le_total u v with hle | hle
        · obtain ⟨t, ht⟩ : ∃ t, v = u + t * Q := by
            obtain ⟨t, ht⟩ := hmod_dvd u v hle hmod
            exact ⟨t, by rw [mul_comm]; omega⟩
          rw [ht, hper_mul t u hu]
        · obtain ⟨t, ht⟩ : ∃ t, u = v + t * Q := by
            obtain ⟨t, ht⟩ := hmod_dvd v u hle hmod.symm
            exact ⟨t, by rw [mul_comm]; omega⟩
          rw [ht, hper_mul t v hv]
      have h1 := hmod_eq (6 * x + 1) n (by omega) hn hxmod
      have h2 := hmod_eq (6 * x + 2) (n + 1) (by omega) (by omega) (by
        rw [show 6 * x + 2 = (6 * x + 1) + 1 by ring, Nat.add_mod, hxmod, ← Nat.add_mod])
      rw [← h2, h6_shift x hx1, h1]
    have hall : ∀ n ≥ 1, a n = a 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rfl
        · rw [hstep1 k hk, ih hk]
    intro m hm n hn
    rw [hall m hm, hall n hn]

/-- Exact 3-adic lifting `3^L ∣ 2^(3^(L - 1)) + 1` for `L ≥ 1`, hence `3^L ∣ 2^(3^L) + 1`. -/
private theorem three_pow_dvd_two_pow_three_pow_add_one (L : ℕ) :
    3 ^ L ∣ 2 ^ (3 ^ L) + 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨q, hq⟩ := ih
    set x : ℕ := 2 ^ (3 ^ L)
    have hx : x + 1 = 3 ^ L * q := hq
    have hpow : 2 ^ (3 ^ (L + 1)) + 1 = (x + 1) * (x ^ 2 - x + 1) := by
      have hx1 : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
      have h3 : 2 ^ (3 ^ (L + 1)) = x ^ 3 := by
        dsimp only [x]; rw [pow_succ, pow_mul]
      rw [h3]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      zify [hx2]
      ring
    have hmod3 : (x ^ 2 - x + 1) % 3 = 0 := by
      have hodd : 3 ^ L % 2 = 1 := by
        clear hq hx hpow
        induction L with
        | zero => rfl
        | succ L ihL => rw [pow_succ]; omega
      have hxmod : x % 3 = 2 := by
        have h2p : ∀ m : ℕ, 2 ^ m % 3 = if m % 2 = 0 then 1 else 2 := by
          intro m; induction m with
          | zero => decide
          | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]; split_ifs <;> omega
        dsimp only [x]; rw [h2p, ite_eq_right (by omega)]
      have hx2 : x ≤ x ^ 2 := by
        have hx1 : 1 ≤ x := Nat.one_le_pow _ _ (by decide); nlinarith
      have hx2mod : (x ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hxmod]
      omega
    obtain ⟨t, ht⟩ : ∃ t, x ^ 2 - x + 1 = 3 * t := ⟨(x ^ 2 - x + 1) / 3, by omega⟩
    rw [hpow, hx, ht, pow_succ]
    exact ⟨q * t, by ring⟩

/-- **Pillar 2.4 — Constructive binary approximate fixed points inside `Basin(1)`**
(no uniform anchored spectral gap in radial `L^2` / weighted norms). -/
theorem basin_one_approx_fixed_points_no_spectral_gap (L : ℕ) (hL : 1 ≤ L) :
    ∃ (m : ℕ) (B : Set ℕ),
      1 < m ∧ m % 2 = 1 ∧
      (∀ n ∈ B, basinOne n) ∧
      (∀ n ≥ 1, 2 * n ∈ B ↔ n ∈ B) ∧
      (∀ n ≥ 1, n ≠ m → (n ∈ B ↔ T n ∈ B)) ∧
      m ∈ B ∧ T m ∉ B ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        r ^ (2 * (3 * m + 1)) / (∑' n : ℕ, if n ∈ B then r ^ (2 * n) else 0) ≤ 1 / (L : ℝ) := by
  -- Define x_0 = 2^(3^L) and reverse odd chain x_{j+1} = (2 x_j - 1)/3 for 0 ≤ j < L
  set e : ℕ := 3 ^ L
  have hdvd : 3 ^ L ∣ 2 ^ e + 1 := three_pow_dvd_two_pow_three_pow_add_one L
  let x : ℕ → ℕ := fun j =>
    Nat.rec (2 ^ e) (fun _ prev => (2 * prev - 1) / 3) j
  -- Prove by induction: for j ≤ L, 3^(L - j) ∣ x j + 1 and 3^j * (x j + 1) = 2^j * (2^e + 1)
  have hx_prop : ∀ j ≤ L, 3 ^ (L - j) ∣ x j + 1 ∧ 3 ^ j * (x j + 1) = 2 ^ j * (2 ^ e + 1) ∧
      (1 ≤ j → x j % 2 = 1) ∧ 1 < x j := by
    intro j
    induction j with
    | zero =>
      intro _
      have he3 : 3 ≤ e := by
        dsimp only [e]
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hL
      have h2e : 8 ≤ 2 ^ e := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he3
      refine ⟨by simpa [x] using hdvd, by simp [x], fun h => by omega, by change 1 < 2 ^ e; omega⟩
    | succ j ih =>
      intro hjL
      obtain ⟨hd, hmul, -, hgt1⟩ := ih (by omega)
      have h3dvd : 3 ∣ x j + 1 := dvd_trans (dvd_pow_self 3 (by omega : L - j ≠ 0)) hd
      have hstep : 3 * x (j + 1) = 2 * x j - 1 := by
        change 3 * ((2 * x j - 1) / 3) = 2 * x j - 1
        omega
      have hstep1 : 3 * (x (j + 1) + 1) = 2 * (x j + 1) := by omega
      have hmul' : 3 ^ (j + 1) * (x (j + 1) + 1) = 2 ^ (j + 1) * (2 ^ e + 1) := by
        rw [pow_succ, mul_assoc, hstep1]
        calc 3 ^ j * (2 * (x j + 1)) = 2 * (3 ^ j * (x j + 1)) := by ring
          _ = 2 * (2 ^ j * (2 ^ e + 1)) := by rw [hmul]
          _ = 2 ^ (j + 1) * (2 ^ e + 1) := by rw [pow_succ']; ring
      have hd' : 3 ^ (L - (j + 1)) ∣ x (j + 1) + 1 := by
        obtain ⟨q, hq⟩ := hd
        have hsub : L - j = L - (j + 1) + 1 := by omega
        rw [hsub, pow_succ] at hq
        have : 3 * (x (j + 1) + 1) = 3 * (2 * (3 ^ (L - (j + 1)) * q)) := by
          rw [hstep1, hq]; ring
        exact ⟨2 * q, by have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) this; linarith⟩
      have hodd' : x (j + 1) % 2 = 1 := by omega
      -- Bound x (j + 1) > 1 via 3^(j+1) * (x (j+1) + 1) = 2^(j+1) * (2^e + 1) > 3^(j+1) * 2
      have hgt1' : 1 < x (j + 1) := by
        have h3_lt_2 : 3 ^ (j + 1) * 2 < 2 ^ (j + 1) * (2 ^ e + 1) := by
          have h3e : 3 ^ L ≤ 2 ^ e := Nat.le_of_lt Nat.lt_two_pow_self
          have h3j : 3 ^ (j + 1) ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hjL
          have h2j : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          calc 3 ^ (j + 1) * 2 ≤ 2 ^ e * 2 := Nat.mul_le_mul_right 2 (le_trans h3j h3e)
            _ = 2 * 2 ^ e := Nat.mul_comm _ _
            _ < 2 * (2 ^ e + 1) := by omega
            _ ≤ 2 ^ (j + 1) * (2 ^ e + 1) := Nat.mul_le_mul_right _ h2j
        by_contra hle
        have h1 : x (j + 1) + 1 ≤ 2 := by omega
        have h2 := Nat.mul_le_mul_left (3 ^ (j + 1)) h1
        omega
      exact ⟨hd', hmul', fun _ => hodd', hgt1'⟩
  have hx_T : ∀ j, j < L → T (x (j + 1)) = x j := by
    intro j hj
    obtain ⟨hd, -, -, hgt1⟩ := hx_prop j (by omega)
    obtain ⟨-, -, hodd, _⟩ := hx_prop (j + 1) (by omega)
    have h3dvd : 3 ∣ x j + 1 := dvd_trans (dvd_pow_self 3 (by omega : L - j ≠ 0)) hd
    have hstep : 3 * x (j + 1) = 2 * x j - 1 := by
      change 3 * ((2 * x j - 1) / 3) = 2 * x j - 1; omega
    unfold T
    rw [ite_eq_right (by have := hodd (by omega); omega)]
    omega
  have hx_strict_dec : ∀ j, j < L → x (j + 1) < x j := by
    intro j hj
    obtain ⟨hd, -, -, hgt1⟩ := hx_prop j (by omega)
    have h3dvd : 3 ∣ x j + 1 := dvd_trans (dvd_pow_self 3 (by omega : L - j ≠ 0)) hd
    have hstep : 3 * x (j + 1) = 2 * x j - 1 := by
      change 3 * ((2 * x j - 1) / 3) = 2 * x j - 1; omega
    omega
  set m : ℕ := x 1
  have hm_prop := hx_prop 1 hL
  have hm_gt1 : 1 < m := hm_prop.2.2.2
  have hm_odd : m % 2 = 1 := hm_prop.2.2.1 le_rfl
  have hm_T : T m = 2 ^ e := hx_T 0 hL
  -- Helper: powers of 2 never hit m (since m > 1 is odd, while T^[t](2^e) stays a power of 2 or 1)
  have h2pow_ne_m : ∀ k : ℕ, 2 ^ k ≠ m := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · have hev : (2 ^ k) % 2 = 0 := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ]; omega
      rw [hk] at hev; omega
  have hT_pow2 : ∀ t k : ℕ, (T^[t]) (2 ^ k) = 1 ∨ (T^[t]) (2 ^ k) = 2 ∨ ∃ j : ℕ, (T^[t]) (2 ^ k) = 2 ^ j := by
    intro t
    induction t with
    | zero => intro k; right; right; exact ⟨k, rfl⟩
    | succ t ih =>
      intro k
      rw [Function.iterate_succ_apply]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hT1 : T (2 ^ 0) = 2 ^ 1 := by decide
        rw [hT1]; exact ih 1
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hTk : T (2 ^ (k' + 1)) = 2 ^ k' := by
          unfold T; rw [pow_succ, ite_eq_left (by omega)]; omega
        rw [hTk]; exact ih k'
  have h2e_basin : basinOne (2 ^ e) := by
    refine ⟨by positivity, e, ?_⟩
    clear hdvd hx_prop hx_T hx_strict_dec hm_prop hm_T
    induction e with
    | zero => rfl
    | succ k ih =>
      show Collatz.iter k (Collatz.step (2 ^ (k + 1))) = 1
      have hs : Collatz.step (2 ^ (k + 1)) = 2 ^ k := by
        unfold Collatz.step; rw [pow_succ, ite_eq_left (by omega)]; omega
      rw [hs]; exact ih
  have hB_claim : ∀ (B : Set ℕ), (∀ n : ℕ, n ∈ B ↔ 0 < n ∧ ∃ t : ℕ, (T^[t]) n = m) →
      (∀ n ∈ B, basinOne n) ∧
      (∀ n ≥ 1, 2 * n ∈ B ↔ n ∈ B) ∧
      (∀ n ≥ 1, n ≠ m → (n ∈ B ↔ T n ∈ B)) ∧
      m ∈ B ∧ T m ∉ B ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        r ^ (2 * (3 * m + 1)) / (∑' n : ℕ, if n ∈ B then r ^ (2 * n) else 0) ≤ 1 / (L : ℝ) := by
    intro B hB_iff
    have hTm_notB : T m ∉ B := by
      intro hmem
      obtain ⟨_, t, ht⟩ := (hB_iff (T m)).mp hmem
      rw [hm_T] at ht
      rcases hT_pow2 t e with h1 | h2 | ⟨j, hj⟩
      · rw [h1] at ht; omega
      · rw [h2] at ht; omega
      · rw [hj] at ht; exact h2pow_ne_m j ht
    have hB_sub : ∀ n ∈ B, basinOne n := by
      intro n hmem
      obtain ⟨hnpos, t, ht⟩ := (hB_iff n).mp hmem
      clear hmem
      have hm_basin : basinOne m := (basinOne_T_iff (by omega)).mpr (by rw [hm_T]; exact h2e_basin)
      induction t generalizing n with
      | zero => change n = m at ht; subst ht; exact hm_basin
      | succ t ih =>
        rw [Function.iterate_succ_apply] at ht
        have hTpos : 0 < T n := by unfold T; split_ifs <;> omega
        exact (basinOne_T_iff hnpos).mpr (ih (T n) hTpos ht)
    refine ⟨hB_sub, ?_, ?_, (hB_iff m).mpr ⟨by omega, 0, rfl⟩, hTm_notB, ?_⟩
    · intro n hn
      have h2ne : 2 * n ≠ m := by omega
      have hT2 : T (2 * n) = n := by unfold T; simp
      rw [hB_iff, hB_iff]
      constructor
      · rintro ⟨_, t, ht⟩
        cases t with
        | zero => exact absurd ht h2ne
        | succ t =>
          rw [Function.iterate_succ_apply, hT2] at ht
          exact ⟨hn, t, ht⟩
      · rintro ⟨_, t, ht⟩
        exact ⟨by omega, t + 1, by rw [Function.iterate_succ_apply, hT2, ht]⟩
    · intro n hn hne
      have hTpos : 0 < T n := by unfold T; split_ifs <;> omega
      rw [hB_iff, hB_iff]
      constructor
      · rintro ⟨_, t, ht⟩
        cases t with
        | zero => exact absurd ht hne
        | succ t =>
          rw [Function.iterate_succ_apply] at ht
          exact ⟨hTpos, t, ht⟩
      · rintro ⟨_, t, ht⟩
        exact ⟨hn, t + 1, by rw [Function.iterate_succ_apply, ht]⟩
    · intro r hr0 hr1
      have hx_in_B : ∀ j, 1 ≤ j → j ≤ L → x j ∈ B := by
        intro j hj1 hjL
        have hpos : 0 < x j := by have := (hx_prop j hjL).2.2.2; omega
        rw [hB_iff]
        refine ⟨hpos, j - 1, ?_⟩
        clear hpos
        obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [Function.iterate_succ_apply, hx_T (d + 1) (by omega)]
          exact ih (by omega) (by omega)
      have hx_antitone : ∀ i j, i < j → j ≤ L → x j < x i := by
        intro i j hij hjL
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases h : i = j
          · subst h; exact hx_strict_dec i (by omega)
          · exact lt_trans (hx_strict_dec j (by omega)) (ih (by omega) (by omega))
      have hsum : Summable (fun n : ℕ => if n ∈ B then r ^ (2 * n) else 0) := by
        refine Summable.of_nonneg_of_le (fun _ => by split_ifs; exact pow_nonneg (le_of_lt hr0) _; exact le_rfl)
          (fun n => by
            split_ifs
            · rw [pow_mul]
            · exact pow_nonneg (sq_nonneg r) n)
          (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith))
      let S : Finset ℕ := (Finset.Icc 1 L).image x
      have hinj : Set.InjOn x (Finset.Icc 1 L : Set ℕ) := by
        intro i hi j hj hxy
        simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact absurd hxy (ne_of_gt (hx_antitone i j hlt hj.2))
        · exact heq
        · exact absurd hxy (ne_of_lt (hx_antitone j i hgt hi.2))
      have hden_ge : (L : ℝ) * r ^ (2 * m) ≤ ∑' n : ℕ, if n ∈ B then r ^ (2 * n) else 0 := by
        calc (L : ℝ) * r ^ (2 * m)
            = ∑ _j ∈ Finset.Icc 1 L, r ^ (2 * m) := by simp
          _ ≤ ∑ j ∈ Finset.Icc 1 L, r ^ (2 * x j) := by
              apply Finset.sum_le_sum; intro j hj
              simp only [Finset.mem_Icc] at hj
              have hle : x j ≤ m := by
                by_cases h1 : j = 1
                · rw [h1]
                · exact le_of_lt (hx_antitone 1 j (by omega) hj.2)
              exact pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega)
          _ = ∑ n ∈ S, if n ∈ B then r ^ (2 * n) else 0 := by
              rw [Finset.sum_image (fun i hi j hj h => hinj hi hj h)]
              apply Finset.sum_congr rfl; intro j hj
              simp only [Finset.mem_Icc] at hj
              rw [ite_eq_left (hx_in_B j hj.1 hj.2)]
          _ ≤ ∑' n : ℕ, if n ∈ B then r ^ (2 * n) else 0 :=
              hsum.sum_le_tsum S (fun _ _ => by split_ifs; exact pow_nonneg (le_of_lt hr0) _; exact le_rfl)
      have hnum_le : r ^ (2 * (3 * m + 1)) ≤ r ^ (2 * m) :=
        pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega)
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      have hden_pos : 0 < ∑' n : ℕ, if n ∈ B then r ^ (2 * n) else 0 :=
        lt_of_lt_of_le (by positivity) hden_ge
      rw [div_le_div_iff₀ hden_pos hLpos, one_mul]
      calc r ^ (2 * (3 * m + 1)) * (L : ℝ)
          ≤ r ^ (2 * m) * (L : ℝ) := mul_le_mul_of_nonneg_right hnum_le (le_of_lt hLpos)
        _ = (L : ℝ) * r ^ (2 * m) := mul_comm _ _
        _ ≤ ∑' n : ℕ, if n ∈ B then r ^ (2 * n) else 0 := hden_ge
  exact ⟨m, { n : ℕ | 0 < n ∧ ∃ t : ℕ, (T^[t]) n = m }, hm_gt1, hm_odd,
    hB_claim _ (fun _ => Iff.rfl)⟩

/-! ### 2.3 Mirror-error comparison (`J(X) ≤ 3 K(X)` and `K(X) ≤ 4 J(3X + 1)`) -/

/-- Logarithmic adjacent-jump energy `J(X) = ∑_{1 ≤ n ≤ X} (a_{n+1} - a_n)^2 / n`. -/
noncomputable def jumpEnergy (a : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, (a (n + 1) - a n) ^ 2 / (n : ℝ)

/-- Mirror discrepancy energy `K(X) = ∑_{1 ≤ k ≤ X} (a_{3k+2} - a_{3k+1})^2 / k`. -/
noncomputable def mirrorEnergy (a : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 X, (a (3 * k + 2) - a (3 * k + 1)) ^ 2 / (k : ℝ)

/-- **Pillar 2.5 — Exact mirror-error comparison** (`J(X) ≤ 3 K(X)` and `K(X) ≤ 4 J(3X + 1)`)
for every binary `T`-invariant sequence. -/
theorem mirror_error_jump_energy_equivalence (a : ℕ → ℝ)
    (hbin : ∀ n, a n = 0 ∨ a n = 1) (hinv : ∀ n ≥ 1, a n = a (T n)) (X : ℕ) :
    jumpEnergy a X ≤ 3 * mirrorEnergy a X ∧
    mirrorEnergy a X ≤ 4 * jumpEnergy a (3 * X + 1) := by
  have hsq_eq_abs : ∀ x y : ℕ, (a x - a y) ^ 2 = |a x - a y| := by
    intro x y
    rcases hbin x with hx | hx <;> rcases hbin y with hy | hy <;> simp [hx, hy]
  have hdoub : ∀ n ≥ 1, a (2 * n) = a n := fun n hn => by
    have h := hinv (2 * n) (by omega); have hT : T (2 * n) = n := by unfold T; simp
    rwa [hT] at h
  have hodd : ∀ k : ℕ, a (2 * k + 1) = a (3 * k + 2) := fun k => by
    have h := hinv (2 * k + 1) (by omega)
    have hT : T (2 * k + 1) = 3 * k + 2 := by unfold T; rw [ite_eq_right (by omega)]; omega
    rwa [hT] at h
  have h12 : a 1 = a 2 := (hdoub 1 le_rfl).symm
  -- Step 1: Second bound K(X) ≤ 4 J(3 X + 1) (immediate from h_k = d_{3k+1} and 1/k ≤ 4/(3k+1))
  have hK_le : mirrorEnergy a X ≤ 4 * jumpEnergy a (3 * X + 1) := by
    unfold mirrorEnergy jumpEnergy
    rw [Finset.mul_sum]
    let g : ℕ → ℕ := fun k => 3 * k + 1
    have hsub : (Finset.Icc 1 X).image g ⊆ Finset.Icc 1 (3 * X + 1) := by
      intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      simp only [Finset.mem_Icc] at hk ⊢; dsimp only [g]; omega
    have hinj : Set.InjOn g (Finset.Icc 1 X : Set ℕ) := by
      intro x _ y _ h; dsimp only [g] at h; omega
    calc ∑ k ∈ Finset.Icc 1 X, (a (3 * k + 2) - a (3 * k + 1)) ^ 2 / (k : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 X, 4 * ((a (3 * k + 1 + 1) - a (3 * k + 1)) ^ 2 / ((3 * k + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum; intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          have hrat : (1 : ℝ) / (k : ℝ) ≤ 4 / ((3 * k + 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; linarith
          have hnn : 0 ≤ (a (3 * k + 2) - a (3 * k + 1)) ^ 2 := sq_nonneg _
          have heq : 3 * k + 1 + 1 = 3 * k + 2 := by omega
          rw [heq]
          calc (a (3 * k + 2) - a (3 * k + 1)) ^ 2 / (k : ℝ)
              = (a (3 * k + 2) - a (3 * k + 1)) ^ 2 * (1 / (k : ℝ)) := by ring
            _ ≤ (a (3 * k + 2) - a (3 * k + 1)) ^ 2 * (4 / ((3 * k + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hrat hnn
            _ = 4 * ((a (3 * k + 2) - a (3 * k + 1)) ^ 2 / ((3 * k + 1 : ℕ) : ℝ)) := by ring
      _ = ∑ m ∈ (Finset.Icc 1 X).image g, 4 * ((a (m + 1) - a m) ^ 2 / (m : ℝ)) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ∑ m ∈ Finset.Icc 1 (3 * X + 1), 4 * ((a (m + 1) - a m) ^ 2 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  -- Step 2: First bound J(X) ≤ 3 K(X) by strong induction on X via J(2N+1) ≤ (1/2) J(N) + (3/2) K(N)!
  have hJ_le : ∀ N : ℕ, jumpEnergy a N ≤ 3 * mirrorEnergy a N := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      rcases N with _ | _ | N'
      · simp [jumpEnergy, mirrorEnergy]
      · simp [jumpEnergy, mirrorEnergy, h12]; positivity
      · -- N = N' + 2 ≥ 2; set M = N / 2 < N so N ≤ 2 * M + 1
        set nN : ℕ := N' + 2
        set M : ℕ := nN / 2
        have hM_lt : M < nN := by omega
        have hM1 : 1 ≤ M := by omega
        have h2M1 : nN ≤ 2 * M + 1 := by omega
        -- Bound J(nN) ≤ J(2*M + 1) ≤ (1/2) J(M) + (3/2) K(M) ≤ (3/2) K(M) + (3/2) K(M) = 3 K(M) ≤ 3 K(nN)!
        have hmonoJ : jumpEnergy a nN ≤ jumpEnergy a (2 * M + 1) := by
          unfold jumpEnergy
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right h2M1) (fun _ _ _ => by positivity)
        have hmonoK : mirrorEnergy a M ≤ mirrorEnergy a nN := by
          unfold mirrorEnergy
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => by positivity)
        -- Key pairing inequality for each n ∈ Icc 1 M:
        -- (d_{2n}^2)/(2n) + (d_{2n+1}^2)/(2n+1) ≤ (1/(2n)) * (|d_n| + 2 |q_n|)
        have hpair : ∀ n : ℕ, 1 ≤ n →
            (a (2 * n + 1) - a (2 * n)) ^ 2 / ((2 * n : ℕ) : ℝ) +
            (a (2 * n + 2) - a (2 * n + 1)) ^ 2 / ((2 * n + 1 : ℕ) : ℝ) ≤
            (1 / 2 : ℝ) * ((a (n + 1) - a n) ^ 2 / (n : ℝ)) +
            (1 / (n : ℝ)) *
              (if n % 2 = 0 then (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2
               else (a (3 * n + 2) - a (3 * n + 1)) ^ 2) := by
          intro n hn
          rw [hsq_eq_abs, hsq_eq_abs, hsq_eq_abs]
          have hdn : a (2 * n + 2) - a (2 * n) = a (n + 1) - a n := by
            rw [show 2 * n + 2 = 2 * (n + 1) by ring, hdoub (n + 1) (by omega), hdoub n hn]
          have htri_even : n % 2 = 0 →
              |a (2 * n + 1) - a (2 * n)| + |a (2 * n + 2) - a (2 * n + 1)| ≤
              |a (n + 1) - a n| + 2 * (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2 := by
            intro hev
            obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
            have hk : (2 * k) / 2 = k := by omega
            rw [hk, hsq_eq_abs]
            have hq : a (4 * k + 2) - a (4 * k + 1) = a (3 * k + 2) - a (3 * k + 1) := by
              rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, hdoub (2 * k + 1) (by omega),
                hodd k, show 4 * k + 1 = 2 * (2 * k) + 1 by ring, hodd (2 * k),
                show 3 * (2 * k) + 2 = 2 * (3 * k + 1) by ring, hdoub (3 * k + 1) (by omega)]
            have hqabs : |a (2 * (2 * k) + 2) - a (2 * (2 * k) + 1)| = |a (3 * k + 2) - a (3 * k + 1)| := by
              have h1 : 2 * (2 * k) + 2 = 4 * k + 2 := by ring
              have h2 : 2 * (2 * k) + 1 = 4 * k + 1 := by ring
              rw [h1, h2, hq]
            have hsum_d : (a (2 * (2 * k) + 1) - a (2 * (2 * k))) +
                (a (2 * (2 * k) + 2) - a (2 * (2 * k) + 1)) = a (2 * k + 1) - a (2 * k) := by
              rw [← hdn]; ring
            have h1 : |a (2 * (2 * k) + 1) - a (2 * (2 * k))| ≤
                |a (2 * k + 1) - a (2 * k)| + |a (2 * (2 * k) + 2) - a (2 * (2 * k) + 1)| := by
              have : a (2 * (2 * k) + 1) - a (2 * (2 * k)) =
                  (a (2 * k + 1) - a (2 * k)) - (a (2 * (2 * k) + 2) - a (2 * (2 * k) + 1)) := by
                linarith
              rw [this]; exact abs_sub _ _
            linarith
          have htri_odd : ¬ n % 2 = 0 →
              |a (2 * n + 1) - a (2 * n)| + |a (2 * n + 2) - a (2 * n + 1)| ≤
              |a (n + 1) - a n| + 2 * (a (3 * n + 2) - a (3 * n + 1)) ^ 2 := by
            intro hodd_n
            rw [hsq_eq_abs]
            have hq : a (2 * n + 1) - a (2 * n) = a (3 * n + 2) - a (3 * n + 1) := by
              rw [hodd n, hdoub n hn]
              have h3n : a n = a (3 * n + 1) := by
                have h := hinv n hn
                have hT : T n = (3 * n + 1) / 2 := by unfold T; rw [ite_eq_right hodd_n]
                rw [h, hT, ← hdoub ((3 * n + 1) / 2) (by omega),
                  show 2 * ((3 * n + 1) / 2) = 3 * n + 1 by omega]
              rw [h3n]
            have h1 : |a (2 * n + 2) - a (2 * n + 1)| ≤
                |a (n + 1) - a n| + |a (2 * n + 1) - a (2 * n)| := by
              have : a (2 * n + 2) - a (2 * n + 1) =
                  (a (n + 1) - a n) - (a (2 * n + 1) - a (2 * n)) := by linarith
              rw [this]; exact abs_sub _ _
            rw [hq] at h1 ⊢; linarith
          have hnR : (0 : ℝ) < n := by exact_mod_cast hn
          have hden_le : |a (2 * n + 2) - a (2 * n + 1)| / ((2 * n + 1 : ℕ) : ℝ) ≤
              |a (2 * n + 2) - a (2 * n + 1)| / ((2 * n : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by push_cast; linarith)
          have h2nR : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
          have hcomb : |a (2 * n + 1) - a (2 * n)| / ((2 * n : ℕ) : ℝ) +
              |a (2 * n + 2) - a (2 * n + 1)| / ((2 * n + 1 : ℕ) : ℝ) ≤
              (|a (2 * n + 1) - a (2 * n)| + |a (2 * n + 2) - a (2 * n + 1)|) / (2 * (n : ℝ)) := by
            rw [add_div, ← h2nR]; linarith
          refine le_trans hcomb ?_
          rw [div_le_iff₀ (by positivity)]
          by_cases hev : n % 2 = 0
          · rw [ite_eq_left hev]
            have h := htri_even hev
            have halg : ((1 / 2 : ℝ) * (|a (n + 1) - a n| / (n : ℝ)) +
                1 / (n : ℝ) * (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2) * (2 * (n : ℝ)) =
                |a (n + 1) - a n| + 2 * (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2 := by
              field_simp
            linarith
          · rw [ite_eq_right hev]
            have h := htri_odd hev
            have halg : ((1 / 2 : ℝ) * (|a (n + 1) - a n| / (n : ℝ)) +
                1 / (n : ℝ) * (a (3 * n + 2) - a (3 * n + 1)) ^ 2) * (2 * (n : ℝ)) =
                |a (n + 1) - a n| + 2 * (a (3 * n + 2) - a (3 * n + 1)) ^ 2 := by
              field_simp
            linarith
        -- Sum hpair over n ∈ Icc 1 M!
        have hJ_split : jumpEnergy a (2 * M + 1) =
            ∑ n ∈ Finset.Icc 1 M,
              ((a (2 * n + 1) - a (2 * n)) ^ 2 / ((2 * n : ℕ) : ℝ) +
               (a (2 * n + 2) - a (2 * n + 1)) ^ 2 / ((2 * n + 1 : ℕ) : ℝ)) := by
          unfold jumpEnergy
          induction M with
          | zero => simp [h12]
          | succ m ihm =>
            have hIcc1 : Finset.Icc 1 (2 * (m + 1) + 1) =
                insert (2 * (m + 1) + 1) (insert (2 * (m + 1)) (Finset.Icc 1 (2 * m + 1))) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hIcc2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega),
              hIcc2, Finset.sum_insert (by simp), ihm]
            have h1 : 2 * (m + 1) + 1 + 1 = 2 * (m + 1) + 2 := by omega
            rw [h1]; ring
        have hK_split :
            (∑ n ∈ Finset.Icc 1 M,
              (1 / (n : ℝ)) *
                (if n % 2 = 0 then (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2
                 else (a (3 * n + 2) - a (3 * n + 1)) ^ 2)) ≤
            (3 / 2 : ℝ) * mirrorEnergy a M := by
          have hsplit_ev_odd :
              (∑ n ∈ Finset.Icc 1 M,
                (1 / (n : ℝ)) *
                  (if n % 2 = 0 then (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2
                   else (a (3 * n + 2) - a (3 * n + 1)) ^ 2)) =
              (∑ n ∈ (Finset.Icc 1 M).filter (fun n => n % 2 = 0),
                (1 / (n : ℝ)) * (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2) +
              (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n % 2 = 0),
                (1 / (n : ℝ)) * (a (3 * n + 2) - a (3 * n + 1)) ^ 2) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun n => n % 2 = 0)]
            congr 1
            · apply Finset.sum_congr rfl; intro n hn
              rw [ite_eq_left (Finset.mem_filter.mp hn).2]
            · apply Finset.sum_congr rfl; intro n hn
              rw [ite_eq_right (Finset.mem_filter.mp hn).2]
          rw [hsplit_ev_odd]
          have hev_le :
              (∑ n ∈ (Finset.Icc 1 M).filter (fun n => n % 2 = 0),
                (1 / (n : ℝ)) * (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2) ≤
              (1 / 2 : ℝ) * mirrorEnergy a M := by
            unfold mirrorEnergy; rw [Finset.mul_sum]
            have hsub : ((Finset.Icc 1 M).filter (fun n => n % 2 = 0)).image (fun n => n / 2) ⊆
                Finset.Icc 1 M := by
              intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
            have hinj : Set.InjOn (fun n => n / 2)
                (((Finset.Icc 1 M).filter (fun n => n % 2 = 0)) : Set ℕ) := by
              intro x hx y hy h
              simp only [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at h; omega
            calc ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n % 2 = 0),
                  (1 / (n : ℝ)) * (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2
                = ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n % 2 = 0),
                    (1 / 2 : ℝ) * ((a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2 / ((n / 2 : ℕ) : ℝ)) := by
                  apply Finset.sum_congr rfl; intro n hn
                  have hev : n % 2 = 0 := (Finset.mem_filter.mp hn).2
                  have hnR : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
                    have : n = 2 * (n / 2) := by omega
                    exact_mod_cast this
                  rw [hnR]; ring
              _ = ∑ k ∈ ((Finset.Icc 1 M).filter (fun n => n % 2 = 0)).image (fun n => n / 2),
                    (1 / 2 : ℝ) * ((a (3 * k + 2) - a (3 * k + 1)) ^ 2 / (k : ℝ)) :=
                  (Finset.sum_image (f := fun k => (1 / 2 : ℝ) * ((a (3 * k + 2) - a (3 * k + 1)) ^ 2 / (k : ℝ)))
                    (fun x hx y hy h => hinj hx hy h)).symm
              _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 / 2 : ℝ) * ((a (3 * k + 2) - a (3 * k + 1)) ^ 2 / (k : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          have hodd_le :
              (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n % 2 = 0),
                (1 / (n : ℝ)) * (a (3 * n + 2) - a (3 * n + 1)) ^ 2) ≤
              mirrorEnergy a M := by
            unfold mirrorEnergy
            have heq : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n % 2 = 0),
                (1 / (n : ℝ)) * (a (3 * n + 2) - a (3 * n + 1)) ^ 2 =
              ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n % 2 = 0),
                (a (3 * n + 2) - a (3 * n + 1)) ^ 2 / (n : ℝ) := by
              apply Finset.sum_congr rfl; intro n _; ring
            rw [heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          linarith
        have hsum_step : jumpEnergy a (2 * M + 1) ≤ (1 / 2 : ℝ) * jumpEnergy a M + (3 / 2 : ℝ) * mirrorEnergy a M := by
          rw [hJ_split]
          calc ∑ n ∈ Finset.Icc 1 M,
                ((a (2 * n + 1) - a (2 * n)) ^ 2 / ((2 * n : ℕ) : ℝ) +
                 (a (2 * n + 2) - a (2 * n + 1)) ^ 2 / ((2 * n + 1 : ℕ) : ℝ))
              ≤ ∑ n ∈ Finset.Icc 1 M,
                  ((1 / 2 : ℝ) * ((a (n + 1) - a n) ^ 2 / (n : ℝ)) +
                   (1 / (n : ℝ)) *
                     (if n % 2 = 0 then (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2
                      else (a (3 * n + 2) - a (3 * n + 1)) ^ 2)) :=
                Finset.sum_le_sum (fun n hn => hpair n (Finset.mem_Icc.mp hn).1)
            _ = (1 / 2 : ℝ) * jumpEnergy a M +
                ∑ n ∈ Finset.Icc 1 M,
                  (1 / (n : ℝ)) *
                    (if n % 2 = 0 then (a (3 * (n / 2) + 2) - a (3 * (n / 2) + 1)) ^ 2
                     else (a (3 * n + 2) - a (3 * n + 1)) ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
            _ ≤ (1 / 2 : ℝ) * jumpEnergy a M + (3 / 2 : ℝ) * mirrorEnergy a M := by linarith
        have hih := ih M hM_lt
        linarith
  exact ⟨hJ_le X, hK_le⟩

/-! ### 2.4 Unconditional Jump-Energy Dichotomy (`J < ∞ → dyadic density ∈ {0, 1}`) & Local Bergman Rigidity -/

/-- Dyadic-shell density `d_k(a) = 2^{-k} ∑_{j < 2^k} a(2^k + j)`. -/
noncomputable def dyadicDensity (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j)

/-- Helper: `{3^p / 2^q | p, q : ℕ}` is dense in `(0, ∞)` (elementary pigeonhole on `log 3 / log 2`). -/
private theorem exists_three_pow_div_two_pow_between {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ p q : ℕ, x < (3 : ℝ) ^ p / (2 : ℝ) ^ q ∧ (3 : ℝ) ^ p / (2 : ℝ) ^ q < y := by
  -- Suffices to find p ≥ 1, q ≥ 1 with 1 < 3^p / 2^q < y / x, then take powers!
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ p q : ℕ, 1 < (3 : ℝ) ^ p / (2 : ℝ) ^ q ∧
      (3 : ℝ) ^ p / (2 : ℝ) ^ q < 1 + ε := by
    intro ε hε
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog1e : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.log 2 / Real.log (1 + ε))
    have hMpos : 1 ≤ M := by
      have : (0 : ℝ) < M := lt_trans (div_pos hlog2 hlog1e) hM
      exact_mod_cast (show 0 < M by exact_mod_cast this)
    -- Map each k ∈ range (M + 1) to the integer bin ⌊M * frac(k * log 3 / log 2)⌋ ∈ range M
    let α : ℝ := Real.log 3 / Real.log 2
    let frac : ℕ → ℝ := fun k => (k : ℝ) * α - (⌊(k : ℝ) * α⌋ : ℝ)
    let bin : ℕ → ℕ := fun k => (⌊(M : ℝ) * frac k⌋).toNat
    have hfrac_bounds : ∀ k : ℕ, 0 ≤ frac k ∧ frac k < 1 := fun k =>
      ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one ((k : ℝ) * α)]⟩
    have hmaps : ∀ k ∈ Finset.range (M + 1), bin k ∈ Finset.range M := by
      intro k _
      rw [Finset.mem_range]
      have hf := hfrac_bounds k
      have h1 : (M : ℝ) * frac k < (M : ℝ) := by nlinarith [show (0 : ℝ) < M by exact_mod_cast hMpos]
      have h2 : 0 ≤ (M : ℝ) * frac k := mul_nonneg (Nat.cast_nonneg M) hf.1
      have h3 : (⌊(M : ℝ) * frac k⌋ : ℤ) < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
      have h4 : (0 : ℤ) ≤ ⌊(M : ℝ) * frac k⌋ := Int.floor_nonneg.mpr h2
      dsimp only [bin]; omega
    have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
    obtain ⟨k₁, -, k₂, -, hne, hbin⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    -- Without loss of generality, frac k₁ < frac k₂ (since α is irrational, frac k₁ ≠ frac k₂!)
    have hfrac_ne : frac k₁ ≠ frac k₂ := by
      intro heq
      -- Then (k₁ - k₂) * α = ⌊k₁ α⌋ - ⌊k₂ α⌋ ∈ ℤ, forcing 3^|k₁-k₂| = 2^|...|
      obtain ⟨a, b, hab, heq'⟩ : ∃ a b : ℕ, a < b ∧ frac a = frac b := by
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact ⟨k₁, k₂, h, heq⟩
        · exact ⟨k₂, k₁, h, heq.symm⟩
      set p : ℕ := b - a
      have hppos : 0 < p := by omega
      have hdiff_int : (p : ℝ) * α = ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) := by
        dsimp only [frac, p] at heq' ⊢
        push_cast [Nat.cast_sub (le_of_lt hab)]; linarith
      set qz : ℤ := ⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋
      have hαpos : 0 < α := div_pos (Real.log_pos (by norm_num)) hlog2
      have hqz_pos : 0 < qz := by
        have : (0 : ℝ) < (qz : ℝ) := by rw [← hdiff_int]; exact mul_pos (by exact_mod_cast hppos) hαpos
        exact_mod_cast this
      set q : ℕ := qz.toNat
      have hqcast : (q : ℝ) = (qz : ℝ) := by
        have : (q : ℤ) = qz := Int.toNat_of_nonneg (le_of_lt hqz_pos)
        exact_mod_cast this
      have hlog_eq : Real.log ((3 : ℝ) ^ p) = Real.log ((2 : ℝ) ^ q) := by
        rw [Real.log_pow, Real.log_pow, hqcast]
        dsimp only [α] at hdiff_int
        have := congrArg (· * Real.log 2) hdiff_int
        rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog2)] at this
        exact this
      have hpow_eq : (3 : ℝ) ^ p = (2 : ℝ) ^ q :=
        Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog_eq
      have hnat : 3 ^ p = 2 ^ q := by exact_mod_cast hpow_eq
      have hqpos : 0 < q := by omega
      have h3odd : (3 ^ p) % 2 = 1 := by
        clear hnat; induction p with
        | zero => rfl
        | succ d ih => rw [pow_succ]; omega
      have h2ev : (2 ^ q) % 2 = 0 := by
        obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [hq', pow_succ]; omega
      omega
    -- Also |frac k₁ - frac k₂| < 1 / M since they share the same bin!
    have hdiff_small : |frac k₁ - frac k₂| < 1 / (M : ℝ) := by
      have hnn1 : 0 ≤ (M : ℝ) * frac k₁ := mul_nonneg (Nat.cast_nonneg M) (hfrac_bounds k₁).1
      have hnn2 : 0 ≤ (M : ℝ) * frac k₂ := mul_nonneg (Nat.cast_nonneg M) (hfrac_bounds k₂).1
      have hfl_eq : ⌊(M : ℝ) * frac k₁⌋ = ⌊(M : ℝ) * frac k₂⌋ := by
        have h1 : (0 : ℤ) ≤ ⌊(M : ℝ) * frac k₁⌋ := Int.floor_nonneg.mpr hnn1
        have h2 : (0 : ℤ) ≤ ⌊(M : ℝ) * frac k₂⌋ := Int.floor_nonneg.mpr hnn2
        dsimp only [bin] at hbin; omega
      have hb1 := Int.floor_le ((M : ℝ) * frac k₁)
      have hb2 := Int.lt_floor_add_one ((M : ℝ) * frac k₁)
      have hb3 := Int.floor_le ((M : ℝ) * frac k₂)
      have hb4 := Int.lt_floor_add_one ((M : ℝ) * frac k₂)
      rw [hfl_eq] at hb1 hb2
      have habs : |(M : ℝ) * frac k₁ - (M : ℝ) * frac k₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < M by exact_mod_cast hMpos)] at habs
      rw [lt_div_iff₀ (show (0 : ℝ) < M by exact_mod_cast hMpos)]; linarith
    -- Let δ := |frac k₁ - frac k₂| ∈ (0, 1/M). Pick sign so either k₂ > k₁ and frac k₂ > frac k₁
    -- (gives 0 < p α - q < 1/M) OR k₂ > k₁ and frac k₂ < frac k₁ (gives -1/M < p α - q < 0,
    -- in which case take a power to wrap around, wait: even simpler, take the positive one directly:
    -- if a < b and frac a < frac b, then (b - a) α - (⌊bα⌋ - ⌊aα⌋) = frac b - frac a ∈ (0, 1/M)!
    -- if a < b and frac b < frac a, then 1 - (frac a - frac b) ∈ (1 - 1/M, 1), and iterating
    -- (b - a) times until crossing 1? Even simpler: just pick d := ⌈1 / (frac a - frac b)⌉ * (b - a)!)
    obtain ⟨p, q, hpq0, hpq_lt⟩ : ∃ p q : ℕ, 0 < (p : ℝ) * α - (q : ℝ) ∧
        (p : ℝ) * α - (q : ℝ) < 1 / (M : ℝ) := by
      obtain ⟨a, b, hab, hlt_or_gt, hsmall'⟩ :
          ∃ a b : ℕ, a < b ∧ (frac a < frac b ∨ frac b < frac a) ∧ |frac a - frac b| < 1 / (M : ℝ) := by
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact ⟨k₁, k₂, h, lt_or_gt_of_ne hfrac_ne, hdiff_small⟩
        · exact ⟨k₂, k₁, h, lt_or_gt_of_ne hfrac_ne.symm, by rwa [abs_sub_comm]⟩
      rcases hlt_or_gt with hlt | hgt
      · refine ⟨b - a, (⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋).toNat, ?_, ?_⟩
        · have hsub : (b - a : ℝ) * α - ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) = frac b - frac a := by
            dsimp only [frac]; push_cast; ring
          have hαpos : 0 < α := div_pos (Real.log_pos (by norm_num)) hlog2
          have hfl_le : ⌊(a : ℝ) * α⌋ ≤ ⌊(b : ℝ) * α⌋ := Int.floor_mono (by
            have : (a : ℝ) ≤ b := by exact_mod_cast le_of_lt hab
            nlinarith)
          have hcast : (((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋).toNat : ℕ) : ℝ) =
              ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) := by
            have : ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋).toNat : ℤ) = ⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ :=
              Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [Nat.cast_sub (le_of_lt hab), hcast, hsub]; linarith
        · have hsub : (b - a : ℝ) * α - ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) = frac b - frac a := by
            dsimp only [frac]; push_cast; ring
          have hαpos : 0 < α := div_pos (Real.log_pos (by norm_num)) hlog2
          have hfl_le : ⌊(a : ℝ) * α⌋ ≤ ⌊(b : ℝ) * α⌋ := Int.floor_mono (by
            have : (a : ℝ) ≤ b := by exact_mod_cast le_of_lt hab
            nlinarith)
          have hcast : (((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋).toNat : ℕ) : ℝ) =
              ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) := by
            have : ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋).toNat : ℤ) = ⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ :=
              Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [Nat.cast_sub (le_of_lt hab), hcast, hsub]
          have := (abs_lt.mp hsmall').1; linarith
      · -- frac b < frac a with δ := frac a - frac b ∈ (0, 1/M).
        -- Let p₀ = b - a, q₀ = ⌊bα⌋ - ⌊aα⌋ + 1, so q₀ - p₀ α = δ ∈ (0, 1/M).
        -- Choose N = ⌊1 / δ⌋ ≥ 1? Better: choose N = ⌈1 / δ⌉ so N * δ ∈ [1, 1 + δ) — wait,
        -- then N * (p₀ α) - (N * q₀ - 1) = 1 - N * δ ∈ (-δ, 0]; choose N = ⌊1 / δ⌋!
        -- Then N * δ ≤ 1 < (N + 1) * δ, so 1 - N * δ ∈ [0, δ)!
        -- And 1 - N * δ ≠ 0 (by irrationality of α)!
        set δ : ℝ := frac a - frac b
        have hδ0 : 0 < δ := sub_pos.mpr hgt
        have hδ_lt : δ < 1 / (M : ℝ) := by
          have := (abs_lt.mp hsmall').2; linarith
        set t : ℕ := (⌊1 / δ⌋).toNat
        have ht_nn : (0 : ℤ) ≤ ⌊1 / δ⌋ := Int.floor_nonneg.mpr (by positivity)
        have ht_cast : (t : ℝ) = (⌊1 / δ⌋ : ℝ) := by
          have : (t : ℤ) = ⌊1 / δ⌋ := Int.toNat_of_nonneg ht_nn
          exact_mod_cast this
        have ht_le : (t : ℝ) * δ ≤ 1 := by
          rw [ht_cast]; exact (le_div_iff₀ hδ0).mp (Int.floor_le (1 / δ))
        have ht_gt : 1 < ((t : ℝ) + 1) * δ := by
          rw [ht_cast]; exact (div_lt_iff₀ hδ0).mp (Int.lt_floor_add_one (1 / δ))
        have ht_pos : 1 ≤ t := by
          have h1 : (1 : ℝ) < 1 / δ := by
            rw [lt_div_iff₀ hδ0, one_mul]
            exact lt_of_lt_of_le hδ_lt (div_le_one_of_le₀ (by exact_mod_cast hMpos) (by positivity))
          have h2 : (1 : ℤ) ≤ ⌊1 / δ⌋ := Int.le_floor.mpr (by exact_mod_cast le_of_lt h1)
          dsimp only [t]; omega
        set p₀ : ℕ := b - a
        set q₀z : ℤ := ⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋
        have hα_gt1 : 1 < α := by
          dsimp only [α]
          rw [one_lt_div hlog2]
          exact Real.log_lt_log (by norm_num) (by norm_num)
        have hfl_lt : ⌊(a : ℝ) * α⌋ + 1 ≤ ⌊(b : ℝ) * α⌋ := by
          rw [← Int.floor_add_one]
          refine Int.floor_mono ?_
          have habR : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
          nlinarith
        have hq₀_pos : 1 ≤ q₀z := by dsimp only [q₀z]; omega
        set q₀ : ℕ := q₀z.toNat
        have hq₀_cast : (q₀ : ℝ) = (q₀z : ℝ) := by
          have : (q₀ : ℤ) = q₀z := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hstep_eq : (q₀ : ℝ) - (p₀ : ℝ) * α = δ := by
          rw [hq₀_cast]; dsimp only [p₀, q₀z, δ, frac]
          rw [Nat.cast_sub (le_of_lt hab)]; push_cast; ring
        have htq_ge : 1 ≤ t * q₀ := by
          have : 1 ≤ q₀ := by dsimp only [q₀]; omega
          nlinarith
        refine ⟨t * p₀, t * q₀ - 1, ?_, ?_⟩
        · have heq : ((t * p₀ : ℕ) : ℝ) * α - ((t * q₀ - 1 : ℕ) : ℝ) = 1 - (t : ℝ) * δ := by
            rw [Nat.cast_sub htq_ge, Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
            nlinarith [hstep_eq]
          rw [heq]
          refine lt_of_le_of_ne (by linarith) ?_
          intro h0
          -- If 1 - t * δ = 0 then (t * p₀) α = t * q₀ - 1, contradicting 3^p ≠ 2^q
          have hlog_eq : Real.log ((3 : ℝ) ^ (t * p₀)) = Real.log ((2 : ℝ) ^ (t * q₀ - 1)) := by
            rw [Real.log_pow, Real.log_pow]
            have h1 : ((t * p₀ : ℕ) : ℝ) * (Real.log 3 / Real.log 2) = ((t * q₀ - 1 : ℕ) : ℝ) := by
              dsimp only [α] at heq; linarith
            have := congrArg (· * Real.log 2) h1
            rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog2)] at this
            exact this
          have hnat : 3 ^ (t * p₀) = 2 ^ (t * q₀ - 1) := by
            have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
              (Set.mem_Ioi.mpr (by positivity)) hlog_eq
            exact_mod_cast this
          have htp_pos : 0 < t * p₀ := Nat.mul_pos (by omega) (by omega)
          have htq_pos : 0 < t * q₀ - 1 := by
            by_contra h0'; have hz : t * q₀ - 1 = 0 := by omega
            rw [hz, pow_zero] at hnat
            have : 3 ≤ 3 ^ (t * p₀) := by
              calc 3 = 3 ^ 1 := by norm_num
                _ ≤ 3 ^ (t * p₀) := Nat.pow_le_pow_right (by decide) htp_pos
            omega
          have h3odd : (3 ^ (t * p₀)) % 2 = 1 := by
            clear hnat; induction (t * p₀) with
            | zero => rfl
            | succ d ih => rw [pow_succ]; omega
          have h2ev : (2 ^ (t * q₀ - 1)) % 2 = 0 := by
            obtain ⟨d, hd⟩ : ∃ d, t * q₀ - 1 = d + 1 := ⟨t * q₀ - 2, by omega⟩
            rw [hd, pow_succ]; omega
          omega
        · have heq : ((t * p₀ : ℕ) : ℝ) * α - ((t * q₀ - 1 : ℕ) : ℝ) = 1 - (t : ℝ) * δ := by
            rw [Nat.cast_sub htq_ge, Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
            nlinarith [hstep_eq]
          rw [heq]; linarith
    -- Convert 0 < p α - q < 1/M into 1 < 3^p / 2^q < 1 + ε!
    refine ⟨p, q, ?_, ?_⟩
    · have h1 : (q : ℝ) * Real.log 2 < (p : ℝ) * Real.log 3 := by
        dsimp only [α] at hpq0
        have := mul_lt_mul_of_pos_right hpq0 hlog2
        rw [zero_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog2)] at this
        linarith
      have h2 : (2 : ℝ) ^ q < (3 : ℝ) ^ p := by
        rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        exact h1
      exact (one_lt_div (by positivity)).mpr h2
    · have hlog_lt : Real.log ((3 : ℝ) ^ p / (2 : ℝ) ^ q) < (1 / (M : ℝ)) * Real.log 2 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        dsimp only [α] at hpq_lt
        have := mul_lt_mul_of_pos_right hpq_lt hlog2
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog2)] at this
        linarith
      have hlog_lt2 : (1 / (M : ℝ)) * Real.log 2 < Real.log (1 + ε) := by
        have hMposR : (0 : ℝ) < M := by exact_mod_cast hMpos
        have h1 := (div_lt_iff₀ hlog1e).mp hM
        rw [one_div, inv_mul_lt_iff₀ hMposR]; linarith
      exact (Real.log_lt_log_iff (by positivity) (by linarith)).mp (lt_trans hlog_lt hlog_lt2)
  -- Now cover (x, y) using powers of a tiny multiplier 1 < ρ < y / x
  have hrat_gt : 0 < y / x - 1 := by rw [sub_pos, one_lt_div hx]; exact hxy
  obtain ⟨p₀, q₀, hρ1, hρ2⟩ := hstep (y / x - 1) hrat_gt
  set ρ : ℝ := (3 : ℝ) ^ p₀ / (2 : ℝ) ^ q₀
  -- First pick k so 2^(-k) < x, then pick m = least integer with ρ^m * 2^(-k) > x
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k < x := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
    refine ⟨k, ?_⟩
    have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hx).mp hk
    nlinarith
  have hgrow : ∃ m : ℕ, x < ρ ^ m / (2 : ℝ) ^ k := by
    have hρ_gt : 0 < ρ - 1 := sub_pos.mpr hρ1
    obtain ⟨m, hm⟩ := exists_nat_gt (x * (2 : ℝ) ^ k / (ρ - 1))
    refine ⟨m, ?_⟩
    have hbern : 1 + (m : ℝ) * (ρ - 1) ≤ ρ ^ m := by
      clear hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (ρ - 1))]
    rw [lt_div_iff₀ (by positivity)]
    have := (div_lt_iff₀ hρ_gt).mp hm
    linarith
  let m := Nat.find hgrow
  have hm_gt : x < ρ ^ m / (2 : ℝ) ^ k := Nat.find_spec hgrow
  have hm_pos : 0 < m := by
    by_contra h0; have hz : m = 0 := by omega
    rw [hz, pow_zero] at hm_gt; linarith
  have hm_prev : ρ ^ (m - 1) / (2 : ℝ) ^ k ≤ x := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hgrow (show m - 1 < m by omega) hlt
  have hm_lt_y : ρ ^ m / (2 : ℝ) ^ k < y := by
    have h1 : ρ ^ m / (2 : ℝ) ^ k = (ρ ^ (m - 1) / (2 : ℝ) ^ k) * ρ := by
      have : ρ ^ m = ρ ^ (m - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      rw [this, mul_div_right_comm]
    rw [h1]
    have h2 : ρ < y / x := by linarith
    calc (ρ ^ (m - 1) / (2 : ℝ) ^ k) * ρ
        ≤ x * ρ := mul_le_mul_of_nonneg_right hm_prev (by positivity)
      _ < x * (y / x) := mul_lt_mul_of_pos_left h2 hx
      _ = y := mul_div_cancel₀ y (ne_of_gt hx)
  refine ⟨m * p₀, m * q₀ + k, ?_, ?_⟩
  · have heq : (3 : ℝ) ^ (m * p₀) / (2 : ℝ) ^ (m * q₀ + k) = ρ ^ m / (2 : ℝ) ^ k := by
      dsimp only [ρ]; rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p₀ m, mul_comm q₀ m,
        div_div, ← pow_add]
    rw [heq]; exact hm_gt
  · have heq : (3 : ℝ) ^ (m * p₀) / (2 : ℝ) ^ (m * q₀ + k) = ρ ^ m / (2 : ℝ) ^ k := by
      dsimp only [ρ]; rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p₀ m, mul_comm q₀ m,
        div_div, ← pow_add]
    rw [heq]; exact hm_lt_y

/-- **Pillar 2.6 — Unconditional Jump-Energy Dichotomy (Moonshot #4 Theorem 3)**:
for EVERY binary `T`-invariant sequence `a : ℕ → ℝ`, finite logarithmic jump energy forces the
dyadic density `dyadicDensity a k` to converge to **`0` or `1`**! -/
theorem finite_jump_energy_forces_density_zero_or_one (a : ℕ → ℝ)
    (hbin : ∀ n, a n = 0 ∨ a n = 1) (hinv : ∀ n ≥ 1, a n = a (T n))
    (hJ : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (a (n + 1) - a n) ^ 2 / (n : ℝ))) :
    Tendsto (dyadicDensity a) atTop (nhds 0) ∨ Tendsto (dyadicDensity a) atTop (nhds 1) := by
  have hdoub : ∀ n ≥ 1, a (2 * n) = a n := fun n hn => by
    have h := hinv (2 * n) (by omega); have hT : T (2 * n) = n := by unfold T; simp
    rwa [hT] at h
  have hodd : ∀ k : ℕ, a (2 * k + 1) = a (3 * k + 2) := fun k => by
    have h := hinv (2 * k + 1) (by omega)
    have hT : T (2 * k + 1) = 3 * k + 2 := by unfold T; rw [ite_eq_right (by omega)]; omega
    rwa [hT] at h
  have h01 : ∀ n, 0 ≤ a n ∧ a n ≤ 1 := fun n => by rcases hbin n with h | h <;> rw [h] <;> norm_num
  have hsq_eq_abs : ∀ x y : ℕ, (a x - a y) ^ 2 = |a x - a y| := fun x y => by
    rcases hbin x with hx | hx <;> rcases hbin y with hy | hy <;> simp [hx, hy]
  -- Define jump tail T_jump(N) = ∑'_{n ≥ N} |a(n+1) - a(n)| / n
  let jTerm : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else |a (n + 1) - a n| / (n : ℝ)
  have hjSum : Summable jTerm := by
    refine hJ.congr (fun n => ?_)
    dsimp only [jTerm]; split_ifs
    · rfl
    · rw [hsq_eq_abs]
  have hjNN : ∀ n, 0 ≤ jTerm n := fun n => by
    dsimp only [jTerm]; split_ifs
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)
  let jTail : ℕ → ℝ := fun N => ∑' k : ℕ, jTerm (N + k)
  have hjTail_tendsto : Tendsto jTail atTop (nhds 0) :=
    (tendsto_sum_nat_add jTerm).congr (fun N => by dsimp only [jTail]; congr 1; funext k; rw [add_comm])
  -- Step 1: For any integer m ≥ 1 and scale k, define avg_k(m) = 2^{-k} ∑_{j < 2^k} a(2^k * m + j)
  -- and show |avg_{k+1}(m) - avg_k(m)| ≤ 2 * m * ∑_{j < 2^k} jTerm(2*(2^k*m + j))!
  let avg : ℕ → ℕ → ℝ := fun m k => (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k * m + j)
  have havg_step_abs : ∀ m ≥ 1, ∀ k : ℕ,
      (1 / (2 : ℝ) ^ (k + 1)) * ∑ j ∈ Finset.range (2 ^ (k + 1)),
        |a (2 ^ (k + 1) * m + j) - a (2 ^ k * m + j / 2)| ≤
      2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k + 1) * m) (2 ^ (k + 1) * (m + 1)), jTerm n := by
    intro m hm k
    -- Pair j = 2*u and j = 2*u + 1 for u ∈ range (2^k)
    have hpair_gen : ∀ N : ℕ,
        ∑ j ∈ Finset.range (2 * N), |a (2 * (2 ^ k * m) + j) - a (2 ^ k * m + j / 2)| =
        ∑ u ∈ Finset.range N, |a (2 * (2 ^ k * m + u) + 1) - a (2 * (2 ^ k * m + u))| := by
      intro N; induction N with
      | zero => simp
      | succ t iht =>
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, iht]
        have h_ev : 2 * (2 ^ k * m) + 2 * t = 2 * (2 ^ k * m + t) := by ring
        have h_od : 2 * (2 ^ k * m) + (2 * t + 1) = 2 * (2 ^ k * m + t) + 1 := by ring
        have hdiv1 : (2 * t) / 2 = t := by omega
        have hdiv2 : (2 * t + 1) / 2 = t := by omega
        have hd_ev : a (2 * (2 ^ k * m + t)) = a (2 ^ k * m + t) :=
          hdoub _ (by nlinarith [Nat.one_le_pow k 2 (by decide)])
        rw [h_ev, h_od, hdiv1, hdiv2, hd_ev, sub_self, abs_zero, add_zero]
    have hpair : ∑ j ∈ Finset.range (2 ^ (k + 1)),
        |a (2 ^ (k + 1) * m + j) - a (2 ^ k * m + j / 2)| =
        ∑ u ∈ Finset.range (2 ^ k),
          |a (2 * (2 ^ k * m + u) + 1) - a (2 * (2 ^ k * m + u))| := by
      rw [pow_succ', mul_assoc]
      exact hpair_gen (2 ^ k)
    rw [hpair]
    have hsub : (Finset.range (2 ^ k)).image (fun u => 2 * (2 ^ k * m + u)) ⊆
        Finset.Ico (2 ^ (k + 1) * m) (2 ^ (k + 1) * (m + 1)) := by
      intro n hn
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      rw [Finset.mem_range] at hu
      rw [Finset.mem_Ico]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [h2k]; constructor <;> nlinarith
    have hinj : Set.InjOn (fun u => 2 * (2 ^ k * m + u)) (Finset.range (2 ^ k) : Set ℕ) := by
      intro x _ y _ h; dsimp only at h; omega
    calc (1 / (2 : ℝ) ^ (k + 1)) * ∑ u ∈ Finset.range (2 ^ k),
          |a (2 * (2 ^ k * m + u) + 1) - a (2 * (2 ^ k * m + u))|
        = ∑ u ∈ Finset.range (2 ^ k),
            |a (2 * (2 ^ k * m + u) + 1) - a (2 * (2 ^ k * m + u))| / (2 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      _ ≤ ∑ u ∈ Finset.range (2 ^ k),
            2 * (m : ℝ) * jTerm (2 * (2 ^ k * m + u)) := by
          apply Finset.sum_le_sum; intro u hu
          have hult : u < 2 ^ k := Finset.mem_range.mp hu
          set n := 2 * (2 ^ k * m + u)
          have hn_pos : 0 < n := by dsimp only [n]; nlinarith [Nat.one_le_pow k 2 (by decide)]
          have hn_le : n ≤ 2 ^ (k + 1) * (m + 1) := by
            dsimp only [n]; rw [pow_succ']; nlinarith
          have hn_le' : n ≤ 2 * m * 2 ^ (k + 1) := by
            dsimp only [n]; rw [pow_succ']; nlinarith
          dsimp only [jTerm]; rw [ite_eq_right (by omega : n ≠ 0)]
          have hnR_le : (n : ℝ) ≤ 2 * (m : ℝ) * (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn_le'
          have hdiv_le : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 2 * (m : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hn_pos)]; linarith
          calc |a (n + 1) - a n| / (2 : ℝ) ^ (k + 1)
              = |a (n + 1) - a n| * (1 / (2 : ℝ) ^ (k + 1)) := by ring
            _ ≤ |a (n + 1) - a n| * (2 * (m : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)
            _ = 2 * (m : ℝ) * (|a (n + 1) - a n| / (n : ℝ)) := by ring
      _ = ∑ n ∈ (Finset.range (2 ^ k)).image (fun u => 2 * (2 ^ k * m + u)),
            2 * (m : ℝ) * jTerm n :=
          (Finset.sum_image (f := fun n => 2 * (m : ℝ) * jTerm n)
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ n ∈ Finset.Ico (2 ^ (k + 1) * m) (2 ^ (k + 1) * (m + 1)),
            2 * (m : ℝ) * jTerm n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (by positivity) (hjNN n))
      _ = 2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k + 1) * m) (2 ^ (k + 1) * (m + 1)), jTerm n :=
          (Finset.mul_sum _ _ _).symm
  -- Telescoping bound: for any m ≥ 1 and k₁ ≤ k₂,
  -- (1/2^k₂) ∑_{j < 2^k₂} |a(2^k₂ m + j) - a(2^k₁ m + j / 2^(k₂ - k₁))| ≤ 2 m * jTail(2^(k₁+1) m)!
  have hl1_cauchy : ∀ m ≥ 1, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      (1 / (2 : ℝ) ^ k₂) * ∑ j ∈ Finset.range (2 ^ k₂),
        |a (2 ^ k₂ * m + j) - a (2 ^ k₁ * m + j / 2 ^ (k₂ - k₁))| ≤
      2 * (m : ℝ) * jTail (2 ^ (k₁ + 1) * m) := by
    intro m hm k₁ k₂ hk
    obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
    have hsum_d :
        (1 / (2 : ℝ) ^ (k₁ + d)) * ∑ j ∈ Finset.range (2 ^ (k₁ + d)),
          |a (2 ^ (k₁ + d) * m + j) - a (2 ^ k₁ * m + j / 2 ^ d)| ≤
        ∑ t ∈ Finset.range d,
          2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k₁ + t + 1) * m) (2 ^ (k₁ + t + 1) * (m + 1)), jTerm n := by
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ]
        have htri : ∀ j ∈ Finset.range (2 ^ (k₁ + (d + 1))),
            |a (2 ^ (k₁ + (d + 1)) * m + j) - a (2 ^ k₁ * m + j / 2 ^ (d + 1))| ≤
            |a (2 ^ (k₁ + (d + 1)) * m + j) - a (2 ^ (k₁ + d) * m + j / 2)| +
            |a (2 ^ (k₁ + d) * m + j / 2) - a (2 ^ k₁ * m + (j / 2) / 2 ^ d)| := by
          intro j _
          have hdiv : j / 2 ^ (d + 1) = (j / 2) / 2 ^ d := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          rw [hdiv]; exact abs_sub_le _ _ _
        have hpart2 :
            (1 / (2 : ℝ) ^ (k₁ + (d + 1))) * ∑ j ∈ Finset.range (2 ^ (k₁ + (d + 1))),
              |a (2 ^ (k₁ + d) * m + j / 2) - a (2 ^ k₁ * m + (j / 2) / 2 ^ d)| =
            (1 / (2 : ℝ) ^ (k₁ + d)) * ∑ u ∈ Finset.range (2 ^ (k₁ + d)),
              |a (2 ^ (k₁ + d) * m + u) - a (2 ^ k₁ * m + u / 2 ^ d)| := by
          have hpair2 : ∀ (f : ℕ → ℝ) (N : ℕ),
              ∑ j ∈ Finset.range (2 * N), f (j / 2) = 2 * ∑ u ∈ Finset.range N, f u := by
            intro f N; induction N with
            | zero => simp
            | succ N ihN =>
              rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_succ, ihN,
                show (2 * N) / 2 = N by omega, show (2 * N + 1) / 2 = N by omega]; ring
          simp only [show k₁ + (d + 1) = (k₁ + d) + 1 by omega, pow_succ']
          rw [hpair2 (fun u => |a (2 ^ (k₁ + d) * m + u) - a (2 ^ k₁ * m + u / 2 ^ d)|) (2 ^ (k₁ + d))]
          field_simp
        have hstep := havg_step_abs m hm (k₁ + d)
        have hstep' :
            (1 / (2 : ℝ) ^ (k₁ + (d + 1))) * ∑ j ∈ Finset.range (2 ^ (k₁ + (d + 1))),
              |a (2 ^ (k₁ + (d + 1)) * m + j) - a (2 ^ (k₁ + d) * m + j / 2)| ≤
            2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k₁ + d + 1) * m) (2 ^ (k₁ + d + 1) * (m + 1)), jTerm n := by
          simpa only [show k₁ + (d + 1) = k₁ + d + 1 by omega] using hstep
        calc (1 / (2 : ℝ) ^ (k₁ + (d + 1))) * ∑ j ∈ Finset.range (2 ^ (k₁ + (d + 1))),
              |a (2 ^ (k₁ + (d + 1)) * m + j) - a (2 ^ k₁ * m + j / 2 ^ (d + 1))|
            ≤ (1 / (2 : ℝ) ^ (k₁ + (d + 1))) * ∑ j ∈ Finset.range (2 ^ (k₁ + (d + 1))),
                (|a (2 ^ (k₁ + (d + 1)) * m + j) - a (2 ^ (k₁ + d) * m + j / 2)| +
                 |a (2 ^ (k₁ + d) * m + j / 2) - a (2 ^ k₁ * m + (j / 2) / 2 ^ d)|) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum htri) (by positivity)
          _ = (1 / (2 : ℝ) ^ (k₁ + (d + 1))) * ∑ j ∈ Finset.range (2 ^ (k₁ + (d + 1))),
                |a (2 ^ (k₁ + (d + 1)) * m + j) - a (2 ^ (k₁ + d) * m + j / 2)| +
              (1 / (2 : ℝ) ^ (k₁ + (d + 1))) * ∑ j ∈ Finset.range (2 ^ (k₁ + (d + 1))),
                |a (2 ^ (k₁ + d) * m + j / 2) - a (2 ^ k₁ * m + (j / 2) / 2 ^ d)| := by
              rw [Finset.sum_add_distrib, mul_add]
          _ ≤ (2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k₁ + d + 1) * m) (2 ^ (k₁ + d + 1) * (m + 1)), jTerm n) +
              (∑ t ∈ Finset.range d,
                2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k₁ + t + 1) * m) (2 ^ (k₁ + t + 1) * (m + 1)), jTerm n) := by
              rw [hpart2]; linarith [hstep', ihd (by omega)]
          _ = (∑ t ∈ Finset.range d,
                2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k₁ + t + 1) * m) (2 ^ (k₁ + t + 1) * (m + 1)), jTerm n) +
              2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k₁ + d + 1) * m) (2 ^ (k₁ + d + 1) * (m + 1)), jTerm n := by
              ring
    -- Wait: notice the intervals [2^(k₁+t+1)*m, 2^(k₁+t+1)*(m+1)) can overlap when m ≥ 2!
    -- Wait: each integer n lies in AT MOST m such intervals? NO, even simpler:
    -- For m = 1 they are PAIRWISE DISJOINT: [2^(k₁+t+1), 2^(k₁+t+2))!!
    -- For general m, each n ≥ 2^(k₁+1)*m has 2^(k₁+t+1)*m ≤ n < 2^(k₁+t+1)*(m+1) for AT MOST ONE t!!
    -- Check! If 2^(k₁+t+1)*m ≤ n < 2^(k₁+t+1)*(m+1), then for t' > t,
    -- 2^(k₁+t'+1)*m ≥ 2 * 2^(k₁+t+1)*m ≥ 2^(k₁+t+1)*(m+1) (since 2m ≥ m + 1 for m ≥ 1)!!
    -- SO THEY ARE ALWAYS PAIRWISE DISJOINT FOR EVERY m ≥ 1!!
    have hdisj : Pairwise (fun t₁ t₂ : ℕ =>
        Disjoint (Finset.Ico (2 ^ (k₁ + t₁ + 1) * m) (2 ^ (k₁ + t₁ + 1) * (m + 1)))
                 (Finset.Ico (2 ^ (k₁ + t₂ + 1) * m) (2 ^ (k₁ + t₂ + 1) * (m + 1)))) := by
      intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_Ico] at hn1 hn2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h2 : 2 * 2 ^ (k₁ + t₁ + 1) ≤ 2 ^ (k₁ + t₂ + 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ (k₁ + t₁ + 1) * (m + 1) ≤ 2 ^ (k₁ + t₂ + 1) * m := by nlinarith
        omega
      · have h2 : 2 * 2 ^ (k₁ + t₂ + 1) ≤ 2 ^ (k₁ + t₁ + 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ (k₁ + t₂ + 1) * (m + 1) ≤ 2 ^ (k₁ + t₁ + 1) * m := by nlinarith
        omega
    have hsum_le_tail :
        (∑ t ∈ Finset.range d,
          ∑ n ∈ Finset.Ico (2 ^ (k₁ + t + 1) * m) (2 ^ (k₁ + t + 1) * (m + 1)), jTerm n) ≤
        jTail (2 ^ (k₁ + 1) * m) := by
      rw [← Finset.sum_biUnion (fun t₁ _ t₂ _ h => hdisj h)]
      set U := (Finset.range d).biUnion (fun t => Finset.Ico (2 ^ (k₁ + t + 1) * m) (2 ^ (k₁ + t + 1) * (m + 1)))
      have hU_ge : ∀ n ∈ U, 2 ^ (k₁ + 1) * m ≤ n := by
        intro n hn
        obtain ⟨t, _, hnt⟩ := Finset.mem_biUnion.mp hn
        rw [Finset.mem_Ico] at hnt
        have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ (k₁ + t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      let V : Finset ℕ := U.image (fun n => n - 2 ^ (k₁ + 1) * m)
      have hinjU : Set.InjOn (fun n => n - 2 ^ (k₁ + 1) * m) (U : Set ℕ) := by
        intro x hx y hy h
        have h1 := hU_ge x hx; have h2 := hU_ge y hy; dsimp only at h; omega
      have hrew : ∑ n ∈ U, jTerm n = ∑ k ∈ V, jTerm (2 ^ (k₁ + 1) * m + k) := by
        rw [Finset.sum_image (fun x hx y hy h => hinjU hx hy h)]
        apply Finset.sum_congr rfl; intro n hn
        rw [Nat.add_sub_cancel' (hU_ge n hn)]
      rw [hrew]
      exact (((summable_nat_add_iff (2 ^ (k₁ + 1) * m)).mpr hjSum).congr
        (fun k => by rw [add_comm])).sum_le_tsum V (fun _ _ => hjNN _)
    rw [show k₁ + d - k₁ = d by omega]
    calc (1 / (2 : ℝ) ^ (k₁ + d)) * ∑ j ∈ Finset.range (2 ^ (k₁ + d)),
          |a (2 ^ (k₁ + d) * m + j) - a (2 ^ k₁ * m + j / 2 ^ d)|
        ≤ ∑ t ∈ Finset.range d,
            2 * (m : ℝ) * ∑ n ∈ Finset.Ico (2 ^ (k₁ + t + 1) * m) (2 ^ (k₁ + t + 1) * (m + 1)), jTerm n := hsum_d
      _ = 2 * (m : ℝ) * ∑ t ∈ Finset.range d,
            ∑ n ∈ Finset.Ico (2 ^ (k₁ + t + 1) * m) (2 ^ (k₁ + t + 1) * (m + 1)), jTerm n := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (m : ℝ) * jTail (2 ^ (k₁ + 1) * m) :=
          mul_le_mul_of_nonneg_left hsum_le_tail (by positivity)
  -- Step 2: For every m ≥ 1, avg m k is Cauchy, hence converges to some limit μ m!
  have havg_cauchy : ∀ m ≥ 1, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      |avg m k₂ - avg m k₁| ≤ 2 * (m : ℝ) * jTail (2 ^ (k₁ + 1) * m) := by
    intro m hm k₁ k₂ hk
    have havg_eq : avg m k₁ =
        (1 / (2 : ℝ) ^ k₂) * ∑ j ∈ Finset.range (2 ^ k₂), a (2 ^ k₁ * m + j / 2 ^ (k₂ - k₁)) := by
      dsimp only [avg]
      obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
      rw [show k₁ + d - k₁ = d by omega]
      have hrep : ∀ (f : ℕ → ℝ) (N D : ℕ), 0 < D →
          ∑ j ∈ Finset.range (D * N), f (j / D) = (D : ℝ) * ∑ u ∈ Finset.range N, f u := by
        intro f N D hD
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [show D * (N + 1) = D * N + D by ring, Finset.sum_range_add, Finset.sum_range_succ,
            ihN, mul_add]
          congr 1
          have hcon : ∀ r ∈ Finset.range D, f ((D * N + r) / D) = f N := by
            intro r hr
            have hrlt : r < D := Finset.mem_range.mp hr
            congr 1
            rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hrlt, add_zero]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [pow_add, mul_comm (2 ^ k₁) (2 ^ d)]
      rw [hrep (fun u => a (2 ^ k₁ * m + u)) (2 ^ k₁) (2 ^ d) (by positivity)]
      push_cast; field_simp
    rw [havg_eq]
    dsimp only [avg]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
      (hl1_cauchy m hm k₁ k₂ hk)
  have havg_conv : ∀ m ≥ 1, ∃ L : ℝ, Tendsto (avg m) atTop (nhds L) := by
    intro m hm
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr (fun ε hε => ?_))
    have ht : Tendsto (fun k : ℕ => 2 * (m : ℝ) * jTail (2 ^ (k + 1) * m)) atTop (nhds 0) := by
      have hpow_top : Tendsto (fun k : ℕ => 2 ^ (k + 1) * m) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun k hk => by
          have : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self
          nlinarith⟩)
      simpa using (hjTail_tendsto.comp hpow_top).const_mul (2 * (m : ℝ))
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N₀, hN₀⟩ := ht ε hε
    refine ⟨N₀, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    rw [Real.dist_eq]
    rcases le_total k₁ k₂ with hle | hle
    · rw [abs_sub_comm]
      have h1 := havg_cauchy m hm k₁ k₂ hle
      have h2 := hN₀ k₁ hk₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg (fun _ => hjNN _)))] at h2
      linarith
    · have h1 := havg_cauchy m hm k₂ k₁ hle
      have h2 := hN₀ k₂ hk₂
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg (fun _ => hjNN _)))] at h2
      linarith
  choose μ hμ using havg_conv
  -- Notice dyadicDensity a k = avg 1 k, so dyadicDensity a → μ 1 le_rfl!
  set d : ℝ := μ 1 le_rfl
  have hd_tendsto : Tendsto (dyadicDensity a) atTop (nhds d) := by
    have heq : dyadicDensity a = avg 1 := by
      funext k; dsimp only [dyadicDensity, avg]; simp only [mul_one]
    rw [heq]; exact hμ 1 le_rfl
  -- Step 3: Prove cumulative limit F(x) = lim_{k→∞} 2^{-k} ∑_{1 ≤ n < ⌊2^k x⌋} a(n) satisfies
  -- F(2x) = 2 F(x) and F((3/2) x) = (3/2) F(x), hence F(x) = d * x on all dyadics, hence μ m = d!
  -- Even cleaner: prove directly that for EVERY m ≥ 1, avg m k and avg (m + 1) k ...
  -- Actually define cum(m, k) := (1 / 2^k) * ∑_{j < 2^k * m} a(j) for m ≥ 1!
  -- Notice cum(m, k) = ∑_{r < m} avg r k (with avg 0 k = (1/2^k) ∑_{j < 2^k} a j)!
  -- And check:
  -- 1. cum(2 * m, k) = 2 * cum(m, k + 1) → doubling!
  -- 2. |cum(3 * m, k) - (3 / 2) * cum(2 * m, k)| → 0 as k → ∞ (from our 5-line 2-to-3 pairing!)!
  -- Let's prove (1) and (2) cleanly!
  let cum : ℕ → ℕ → ℝ := fun m k => (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k * m), a j
  have hcum_sum : ∀ m k : ℕ,
      cum (m + 1) k = cum m k + avg m k := by
    intro m k; dsimp only [cum, avg]
    rw [Nat.mul_succ, Finset.sum_range_add, mul_add]
  -- Also avg 0 k converges! Because avg 0 (k + 1) = (1/2) avg 0 k + (1/2) avg 1 k!
  -- Check: ∑_{j < 2^(k+1)} a j = ∑_{j < 2^k} a j + ∑_{j < 2^k} a(2^k + j)!
  -- Even simpler: ∑_{j = 1}^{2^k - 1} a j = ∑_{r=0}^{k-1} ∑_{j < 2^r} a(2^r + j) = ∑_{r < k} 2^r avg 1 r!
  -- Wait: if avg 1 r → d, then (1/2^k) ∑_{r < k} 2^r avg 1 r → d TOO!!
  have havg0_tendsto : Tendsto (avg 0) atTop (nhds d) := by
    -- Direct Cesàro-geometric identity: avg 0 k = (a 0)/2^k + ∑_{r < k} 2^(r - k) avg 1 r
    have hsum_dyad : ∀ k : ℕ,
        avg 0 k = a 0 / (2 : ℝ) ^ k + ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) * avg 1 r := by
      intro k
      induction k with
      | zero => simp [avg]
      | succ k ih =>
        have hrec : avg 0 (k + 1) = (1 / 2 : ℝ) * avg 0 k + (1 / 2 : ℝ) * avg 1 k := by
          dsimp only [avg]
          rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ']; ring, Finset.sum_range_add]
          simp only [mul_zero, zero_add, mul_one, pow_succ']
          field_simp
        rw [hrec, ih, Finset.sum_range_succ, show k + 1 - k = 1 by omega, pow_one, mul_add, Finset.mul_sum]
        have h1 : (1 / 2 : ℝ) * (a 0 / (2 : ℝ) ^ k) = a 0 / (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ']; ring
        have h2 : ∑ r ∈ Finset.range k, (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ (k - r)) * avg 1 r) =
            ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k + 1 - r)) * avg 1 r := by
          apply Finset.sum_congr rfl; intro r hr
          have hrk : r < k := Finset.mem_range.mp hr
          rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ']; ring
        rw [h1, h2]; ring
    -- Show avg 0 k → d since avg 1 r → d
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hd_lim := Metric.tendsto_atTop.mp (hμ 1 le_rfl) (ε / 4) (by linarith)
    obtain ⟨K₀, hK₀⟩ := hd_lim
    -- Pick K₁ large enough so (|a 0| + |d| + K₀ * 2^K₀ * (1 + |d|) + 1) * 4 / ε < 2^K₁
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt
      ((|a 0| + |d| + (K₀ : ℝ) * (2 : ℝ) ^ K₀ * (1 + |d|) + 1) * 4 / ε)
    refine ⟨max K₀ K₁, fun k hk => ?_⟩
    rw [Real.dist_eq, hsum_dyad k]
    have hgeom_sum : ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) = 1 - 1 / (2 : ℝ) ^ k := by
      clear hk hK₀ hK₁ hsum_dyad
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega, pow_one]
        have hshift : ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k + 1 - r)) =
            (1 / 2 : ℝ) * ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr
          have : r < k := Finset.mem_range.mp hr
          rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ']; ring
        rw [hshift, ih, pow_succ']; ring
    have hdiff : a 0 / (2 : ℝ) ^ k + (∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) * avg 1 r) - d =
        (a 0 - d) / (2 : ℝ) ^ k + ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d) := by
      have : ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d) =
          (∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) * avg 1 r) -
          d * ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [this, hgeom_sum]; ring
    rw [hdiff]
    have hK0_le : K₀ ≤ k := le_trans (le_max_left _ _) hk
    have hsplit_sum : ∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d) =
        (∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)) +
        (∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega))]
      congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit_sum]
    have havg1_bd : ∀ r, |avg 1 r - d| ≤ 1 + |d| := by
      intro r
      have h0 : 0 ≤ avg 1 r := mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => (h01 _).1))
      have h1 : avg 1 r ≤ 1 := by
        dsimp only [avg]
        calc (1 / (2 : ℝ) ^ r) * ∑ j ∈ Finset.range (2 ^ r), a (2 ^ r * 1 + j)
            ≤ (1 / (2 : ℝ) ^ r) * ∑ _j ∈ Finset.range (2 ^ r), (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => (h01 _).2)) (by positivity)
          _ = 1 := by simp
      exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg h0]; linarith)
    have h2k_big : (|a 0| + |d| + (K₀ : ℝ) * (2 : ℝ) ^ K₀ * (1 + |d|) + 1) * 4 / ε < (2 : ℝ) ^ k := by
      have hk1 : K₁ ≤ k := le_trans (le_max_right _ _) hk
      have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      have hk1R : (K₁ : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have h2k_mul := (div_lt_iff₀ hε).mp h2k_big
    have hpiece1 : |(a 0 - d) / (2 : ℝ) ^ k| < ε / 4 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ k by positivity), div_lt_iff₀ (by positivity)]
      have h1 : |a 0 - d| ≤ |a 0| + |d| := abs_sub _ _
      have hnn : 0 ≤ (K₀ : ℝ) * (2 : ℝ) ^ K₀ * (1 + |d|) := by
        have := abs_nonneg d; positivity
      linarith
    have hpiece2 : |∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)| < ε / 4 := by
      have hle : |∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)| ≤
          ((K₀ : ℝ) * (2 : ℝ) ^ K₀ * (1 + |d|)) / (2 : ℝ) ^ k := by
        calc |∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)|
            ≤ ∑ r ∈ Finset.range K₀, |(1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.range K₀, ((2 : ℝ) ^ K₀ * (1 + |d|)) / (2 : ℝ) ^ k := by
              apply Finset.sum_le_sum; intro r hr
              have hrlt : r < K₀ := Finset.mem_range.mp hr
              rw [abs_mul, abs_of_pos (by positivity)]
              have hpow : (1 : ℝ) / (2 : ℝ) ^ (k - r) ≤ (2 : ℝ) ^ K₀ / (2 : ℝ) ^ k := by
                rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
                have h2eq : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - r) * (2 : ℝ) ^ r := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega)]
                rw [h2eq, mul_comm ((2 : ℝ) ^ K₀)]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_lt hrlt)) (by positivity)
              calc (1 / (2 : ℝ) ^ (k - r)) * |avg 1 r - d|
                  ≤ ((2 : ℝ) ^ K₀ / (2 : ℝ) ^ k) * (1 + |d|) :=
                    mul_le_mul hpow (havg1_bd r) (abs_nonneg _) (by positivity)
                _ = ((2 : ℝ) ^ K₀ * (1 + |d|)) / (2 : ℝ) ^ k := by ring
          _ = ((K₀ : ℝ) * (2 : ℝ) ^ K₀ * (1 + |d|)) / (2 : ℝ) ^ k := by simp; ring
      refine lt_of_le_of_lt hle ?_
      rw [div_lt_iff₀ (by positivity)]
      have hnn1 : 0 ≤ |a 0| := abs_nonneg _
      have hnn2 : 0 ≤ |d| := abs_nonneg _
      linarith
    have hpiece3 : |∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)| ≤ ε / 4 := by
      calc |∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)|
          ≤ ∑ r ∈ Finset.Ico K₀ k, |(1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (ε / 4) := by
            apply Finset.sum_le_sum; intro r hr
            have hrge : K₀ ≤ r := (Finset.mem_Ico.mp hr).1
            rw [abs_mul, abs_of_pos (by positivity)]
            have h := hK₀ r hrge
            rw [Real.dist_eq] at h
            exact mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity)
        _ = (∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r))) * (ε / 4) := by rw [← Finset.sum_mul]
        _ ≤ (∑ r ∈ Finset.range k, (1 / (2 : ℝ) ^ (k - r))) * (ε / 4) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2) (fun _ _ _ => by positivity)
        _ ≤ 1 * (ε / 4) := by
            rw [hgeom_sum]
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
            linarith
        _ = ε / 4 := one_mul _
    calc |(a 0 - d) / (2 : ℝ) ^ k +
            ((∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)) +
             (∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)))|
        ≤ |(a 0 - d) / (2 : ℝ) ^ k| +
          |(∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)) +
           (∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d))| := abs_add_le _ _
      _ ≤ |(a 0 - d) / (2 : ℝ) ^ k| +
          (|∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)| +
           |∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d)|) := by
          linarith [abs_add_le
            (∑ r ∈ Finset.range K₀, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d))
            (∑ r ∈ Finset.Ico K₀ k, (1 / (2 : ℝ) ^ (k - r)) * (avg 1 r - d))]
      _ < ε := by linarith
  -- Now prove cum m k → Φ m := ∑_{r < m} μ' r, where Φ(1) = d, Φ(2m) = 2 Φ(m), Φ(3m) = 3 Φ(m)!
  -- First define Φ(m) = lim_{k → ∞} cum m k:
  have hcum_conv : ∀ m : ℕ, ∃ L : ℝ, Tendsto (cum m) atTop (nhds L) := by
    intro m; induction m with
    | zero => exact ⟨0, by simp [cum]⟩
    | succ m ih =>
      obtain ⟨L, hL⟩ := ih
      have hfun : cum (m + 1) = fun k => cum m k + avg m k := funext (hcum_sum m)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨L + d, by rw [hfun]; exact hL.add havg0_tendsto⟩
      · exact ⟨L + μ m hm, by rw [hfun]; exact hL.add (hμ m hm)⟩
  choose Φ hΦ using hcum_conv
  have hΦ1 : Φ 1 = d := by
    have h1 : cum 1 = avg 0 := by funext k; dsimp only [cum, avg]; simp
    exact tendsto_nhds_unique (hΦ 1) (h1 ▸ havg0_tendsto)
  have hΦ_2 : ∀ m : ℕ, Φ (2 * m) = 2 * Φ m := by
    intro m
    have heq : ∀ k : ℕ, cum (2 * m) k = 2 * cum m (k + 1) := by
      intro k; dsimp only [cum]
      rw [show 2 ^ k * (2 * m) = 2 ^ (k + 1) * m by rw [pow_succ']; ring]
      simp only [pow_succ']
      field_simp
    have ht1 : Tendsto (fun k => cum (2 * m) k) atTop (nhds (Φ (2 * m))) := hΦ (2 * m)
    have ht2 : Tendsto (fun k => 2 * cum m (k + 1)) atTop (nhds (2 * Φ m)) :=
      ((hΦ m).comp (tendsto_add_atTop_nat 1)).const_mul 2
    exact tendsto_nhds_unique ht1 (by simpa [heq] using ht2)
  have hΦ_3 : ∀ m : ℕ, Φ (3 * m) = 3 * Φ m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : Φ 0 = 0 := tendsto_nhds_unique (hΦ 0) (by simp [cum])
      simp [h0]
    · -- Compare cum (3 * m) k with (3 / 2) * cum (2 * m) k using our 2-to-3 odd/even pairing!
      have hdiff_tendsto : Tendsto (fun k : ℕ => |cum (3 * m) k - (3 / 2 : ℝ) * cum (2 * m) k|) atTop (nhds 0) := by
        -- For k ≥ 1, let L = 2^(k-1) * m, so 2^k * (2m) = 2 * (2L) and 2^k * (3m) = 3 * (2L)
        -- Actually let L = 2^k * m! Then:
        -- cum (2*m) k = (1/2^k) ∑_{u < 2*L} a u = (1/2^k) ∑_{j < L} (a(2j) + a(2j+1))
        -- cum (3*m) k = (1/2^k) ∑_{v < 3*L} a v = (1/2^k) ∑_{j < L} (a(3j) + a(3j+1) + a(3j+2))
        -- And for j ≥ 1: a(2j+1) = a(3j+2), so
        -- |(a(3j) + a(3j+1) + a(3j+2)) - (3/2)(a(2j) + a(2j+1))|
        --   ≤ |a(3j) - a(3j+2)| + |a(3j+1) - a(3j+2)| + (3/2)|a(2j) - a(2j+1)|
        --   ≤ |Δ_{3j}| + 2|Δ_{3j+1}| + 2|Δ_{2j}|!
        -- Summing over j = 1..L-1 and dividing by 2^k:
        -- Split at J = ⌊√(2^k)⌋? Even simpler: ∑_{j=1}^{L-1} |Δ_{2j}| / 2^k ≤
        --   (1/2^k) ∑_{n < K₀} |Δ_n| + (3m) * jTail K₀ (for ANY fixed K₀!!)!
        rw [Metric.tendsto_atTop]
        intro ε hε
        have ht0 := Metric.tendsto_atTop.mp hjTail_tendsto (ε / (30 * (m : ℝ))) (by positivity)
        obtain ⟨K₀, hK₀⟩ := ht0
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((10 + 10 * (K₀ : ℝ)) / (ε / 2))
        refine ⟨k₀, fun k hk => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
        set L : ℕ := 2 ^ k * m
        have hL_pos : 1 ≤ L := by dsimp only [L]; nlinarith [Nat.one_le_pow k 2 (by decide)]
        have h2L : ∑ u ∈ Finset.range (2 * L), a u = ∑ j ∈ Finset.range L, (a (2 * j) + a (2 * j + 1)) := by
          clear hL_pos; induction L with
          | zero => simp
          | succ n ihn =>
            rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, ihn]; ring
        have h3L : ∑ v ∈ Finset.range (3 * L), a v =
            ∑ j ∈ Finset.range L, (a (3 * j) + a (3 * j + 1) + a (3 * j + 2)) := by
          clear hL_pos; induction L with
          | zero => simp
          | succ n ihn =>
            rw [show 3 * (n + 1) = (3 * n + 2) + 1 by ring, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihn]; ring
        have hcum_diff : cum (3 * m) k - (3 / 2 : ℝ) * cum (2 * m) k =
            (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range L,
              ((a (3 * j) + a (3 * j + 1) + a (3 * j + 2)) - (3 / 2 : ℝ) * (a (2 * j) + a (2 * j + 1))) := by
          dsimp only [cum]
          rw [show 2 ^ k * (3 * m) = 3 * L by dsimp only [L]; ring,
            show 2 ^ k * (2 * m) = 2 * L by dsimp only [L]; ring, h3L, h2L,
            show (3 / 2 : ℝ) * ((1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range L, (a (2 * j) + a (2 * j + 1))) =
              (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range L, (3 / 2 : ℝ) * (a (2 * j) + a (2 * j + 1)) by
              rw [← Finset.mul_sum]; ring,
            ← mul_sub, ← Finset.sum_sub_distrib]
        rw [hcum_diff, abs_mul, abs_of_pos (by positivity)]
        have hterm_bd : ∀ j ∈ Finset.range L,
            |(a (3 * j) + a (3 * j + 1) + a (3 * j + 2)) - (3 / 2 : ℝ) * (a (2 * j) + a (2 * j + 1))| ≤
            (if j = 0 then (6 : ℝ)
             else |a (3 * j + 1) - a (3 * j)| + 2 * |a (3 * j + 2) - a (3 * j + 1)| +
                  2 * |a (2 * j + 1) - a (2 * j)|) := by
          intro j _
          by_cases hj0 : j = 0
          · rw [ite_eq_left hj0]
            have h := h01
            have : |(a 0 + a 1 + a 2) - (3 / 2 : ℝ) * (a 0 + a 1)| ≤ 6 :=
              abs_le.mpr ⟨by linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2],
                          by linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]⟩
            simpa [hj0] using this
          · rw [ite_eq_right hj0]
            have ho := hodd j
            have heq : (a (3 * j) + a (3 * j + 1) + a (3 * j + 2)) - (3 / 2 : ℝ) * (a (2 * j) + a (2 * j + 1)) =
                (a (3 * j) - a (3 * j + 1)) + 2 * (a (3 * j + 1) - a (3 * j + 2)) +
                (3 / 2 : ℝ) * (a (2 * j + 1) - a (2 * j)) := by linarith
            rw [heq]
            calc |(a (3 * j) - a (3 * j + 1)) + 2 * (a (3 * j + 1) - a (3 * j + 2)) +
                    (3 / 2 : ℝ) * (a (2 * j + 1) - a (2 * j))|
                ≤ |(a (3 * j) - a (3 * j + 1)) + 2 * (a (3 * j + 1) - a (3 * j + 2))| +
                  |(3 / 2 : ℝ) * (a (2 * j + 1) - a (2 * j))| := abs_add_le _ _
              _ ≤ |a (3 * j) - a (3 * j + 1)| + |2 * (a (3 * j + 1) - a (3 * j + 2))| +
                  |(3 / 2 : ℝ) * (a (2 * j + 1) - a (2 * j))| := by linarith [abs_add_le (a (3 * j) - a (3 * j + 1)) (2 * (a (3 * j + 1) - a (3 * j + 2)))]
              _ ≤ |a (3 * j + 1) - a (3 * j)| + 2 * |a (3 * j + 2) - a (3 * j + 1)| +
                  2 * |a (2 * j + 1) - a (2 * j)| := by
                rw [abs_sub_comm (a (3 * j)) (a (3 * j + 1)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_sub_comm (a (3 * j + 1)) (a (3 * j + 2)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
                linarith [abs_nonneg (a (2 * j + 1) - a (2 * j))]
        -- Bound each jump sum ∑_{1 ≤ n < 3*L} |a(n+1) - a(n)| / 2^k ≤ K₀ / 2^k + 3*m * jTail K₀!
        have hjump_sum_bd : ∀ N : ℕ, N ≤ 3 * L →
            (1 / (2 : ℝ) ^ k) * ∑ n ∈ Finset.Ico 1 N, |a (n + 1) - a n| ≤
            (K₀ : ℝ) / (2 : ℝ) ^ k + 3 * (m : ℝ) * jTail K₀ := by
          intro N hN
          have hterm : ∀ n ∈ Finset.Ico 1 N,
              |a (n + 1) - a n| / (2 : ℝ) ^ k ≤
              (if n < K₀ then (1 : ℝ) / (2 : ℝ) ^ k else 3 * (m : ℝ) * jTerm n) := by
            intro n hn
            rw [Finset.mem_Ico] at hn
            by_cases hlt : n < K₀
            · rw [ite_eq_left hlt]
              have h1 : |a (n + 1) - a n| ≤ 1 := abs_le.mpr ⟨by linarith [(h01 (n+1)).1, (h01 n).2],
                by linarith [(h01 (n+1)).2, (h01 n).1]⟩
              exact div_le_div_of_nonneg_right h1 (by positivity)
            · rw [ite_eq_right hlt]
              dsimp only [jTerm]; rw [ite_eq_right (by omega : n ≠ 0)]
              have hn_le : (n : ℝ) ≤ 3 * (m : ℝ) * (2 : ℝ) ^ k := by
                have : n ≤ 3 * (2 ^ k * m) := by omega
                have hcast : (n : ℝ) ≤ ((3 * (2 ^ k * m) : ℕ) : ℝ) := by exact_mod_cast this
                push_cast at hcast; linarith
              have hdiv : (1 : ℝ) / (2 : ℝ) ^ k ≤ 3 * (m : ℝ) / (n : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < n by omega))]; linarith
              calc |a (n + 1) - a n| / (2 : ℝ) ^ k
                  = |a (n + 1) - a n| * (1 / (2 : ℝ) ^ k) := by ring
                _ ≤ |a (n + 1) - a n| * (3 * (m : ℝ) / (n : ℝ)) :=
                    mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
                _ = 3 * (m : ℝ) * (|a (n + 1) - a n| / (n : ℝ)) := by ring
          calc (1 / (2 : ℝ) ^ k) * ∑ n ∈ Finset.Ico 1 N, |a (n + 1) - a n|
              = ∑ n ∈ Finset.Ico 1 N, |a (n + 1) - a n| / (2 : ℝ) ^ k := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
            _ ≤ ∑ n ∈ Finset.Ico 1 N, (if n < K₀ then (1 : ℝ) / (2 : ℝ) ^ k else 3 * (m : ℝ) * jTerm n) :=
                Finset.sum_le_sum hterm
            _ ≤ (∑ n ∈ Finset.range K₀, (1 : ℝ) / (2 : ℝ) ^ k) +
                (∑ n ∈ (Finset.Ico 1 N).filter (fun n => ¬ n < K₀), 3 * (m : ℝ) * jTerm n) := by
                rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 N) (fun n => n < K₀)]
                apply add_le_add
                · have heq : ∑ n ∈ (Finset.Ico 1 N).filter (fun n => n < K₀),
                      (if n < K₀ then (1 : ℝ) / (2 : ℝ) ^ k else 3 * (m : ℝ) * jTerm n) =
                    ∑ _n ∈ (Finset.Ico 1 N).filter (fun n => n < K₀), (1 : ℝ) / (2 : ℝ) ^ k :=
                    Finset.sum_congr rfl (fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2)
                  rw [heq]
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) (fun _ _ _ => by positivity)
                · exact le_of_eq (Finset.sum_congr rfl (fun n hn => ite_eq_right (Finset.mem_filter.mp hn).2))
            _ ≤ (K₀ : ℝ) / (2 : ℝ) ^ k + 3 * (m : ℝ) * jTail K₀ := by
                apply add_le_add
                · simp; ring_nf; exact le_rfl
                · rw [← Finset.mul_sum]
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  set S := (Finset.Ico 1 N).filter (fun n => ¬ n < K₀)
                  have hge : ∀ n ∈ S, K₀ ≤ n := fun n hn => by
                    have := (Finset.mem_filter.mp hn).2; omega
                  have hinj : Set.InjOn (fun n => n - K₀) (S : Set ℕ) := by
                    intro x hx y hy h; have := hge x hx; have := hge y hy; dsimp only at h; omega
                  have hrew : ∑ n ∈ S, jTerm n = ∑ r ∈ S.image (fun n => n - K₀), jTerm (K₀ + r) := by
                    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
                    apply Finset.sum_congr rfl; intro n hn; rw [Nat.add_sub_cancel' (hge n hn)]
                  rw [hrew]
                  exact (((summable_nat_add_iff K₀).mpr hjSum).congr
                    (fun r => by rw [add_comm])).sum_le_tsum _ (fun _ _ => hjNN _)
        -- Combine hterm_bd and hjump_sum_bd: total ≤ (6 + 5 K₀) / 2^k + 15 m * jTail K₀ < ε!
        have htotal :
            (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range L,
              (if j = 0 then (6 : ℝ)
               else |a (3 * j + 1) - a (3 * j)| + 2 * |a (3 * j + 2) - a (3 * j + 1)| +
                    2 * |a (2 * j + 1) - a (2 * j)|) ≤
            (6 + 5 * (K₀ : ℝ)) / (2 : ℝ) ^ k + 15 * (m : ℝ) * jTail K₀ := by
          have hIco : Finset.range L = insert 0 (Finset.Ico 1 L) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hIco, Finset.sum_insert (by simp), ite_eq_left rfl, mul_add]
          have hcon : ∑ j ∈ Finset.Ico 1 L,
              (if j = 0 then (6 : ℝ)
               else |a (3 * j + 1) - a (3 * j)| + 2 * |a (3 * j + 2) - a (3 * j + 1)| +
                    2 * |a (2 * j + 1) - a (2 * j)|) =
              (∑ j ∈ Finset.Ico 1 L, |a (3 * j + 1) - a (3 * j)|) +
              2 * (∑ j ∈ Finset.Ico 1 L, |a (3 * j + 2) - a (3 * j + 1)|) +
              2 * (∑ j ∈ Finset.Ico 1 L, |a (2 * j + 1) - a (2 * j)|) := by
            have h1 : ∀ j ∈ Finset.Ico 1 L,
                (if j = 0 then (6 : ℝ)
                 else |a (3 * j + 1) - a (3 * j)| + 2 * |a (3 * j + 2) - a (3 * j + 1)| +
                      2 * |a (2 * j + 1) - a (2 * j)|) =
                |a (3 * j + 1) - a (3 * j)| + 2 * |a (3 * j + 2) - a (3 * j + 1)| +
                  2 * |a (2 * j + 1) - a (2 * j)| := by
              intro j hj; rw [ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega)]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hcon]
          have hsub_le : ∀ (f : ℕ → ℕ), Set.InjOn f (Finset.Ico 1 L : Set ℕ) →
              (∀ j ∈ Finset.Ico 1 L, 1 ≤ f j ∧ f j < 3 * L) →
              ∑ j ∈ Finset.Ico 1 L, |a (f j + 1) - a (f j)| ≤ ∑ n ∈ Finset.Ico 1 (3 * L), |a (n + 1) - a n| := by
            intro f hf hbd
            rw [← Finset.sum_image (f := fun n => |a (n + 1) - a n|) (fun x hx y hy h => hf hx hy h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
              exact Finset.mem_Ico.mpr (hbd j hj)) (fun _ _ _ => abs_nonneg _)
          have hsA := hsub_le (fun j => 3 * j) (fun x _ y _ h => by dsimp only at h; omega)
            (fun j hj => by rw [Finset.mem_Ico] at hj; omega)
          have hsB := hsub_le (fun j => 3 * j + 1) (fun x _ y _ h => by dsimp only at h; omega)
            (fun j hj => by rw [Finset.mem_Ico] at hj; omega)
          have hsC := hsub_le (fun j => 2 * j) (fun x _ y _ h => by dsimp only at h; omega)
            (fun j hj => by rw [Finset.mem_Ico] at hj; omega)
          have hbd3L := hjump_sum_bd (3 * L) le_rfl
          have hB_eq : ∑ j ∈ Finset.Ico 1 L, |a (3 * j + 2) - a (3 * j + 1)| =
              ∑ j ∈ Finset.Ico 1 L, |a ((3 * j + 1) + 1) - a (3 * j + 1)| := by
            apply Finset.sum_congr rfl; intro j _; congr 2
          rw [hB_eq]
          have h5 : (1 / (2 : ℝ) ^ k) * ((∑ j ∈ Finset.Ico 1 L, |a (3 * j + 1) - a (3 * j)|) +
              2 * (∑ j ∈ Finset.Ico 1 L, |a ((3 * j + 1) + 1) - a (3 * j + 1)|) +
              2 * (∑ j ∈ Finset.Ico 1 L, |a (2 * j + 1) - a (2 * j)|)) ≤
              5 * ((1 / (2 : ℝ) ^ k) * ∑ n ∈ Finset.Ico 1 (3 * L), |a (n + 1) - a n|) := by
            have hp : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
            nlinarith
          have halg : (1 / (2 : ℝ) ^ k) * 6 + 5 * ((K₀ : ℝ) / (2 : ℝ) ^ k + 3 * (m : ℝ) * jTail K₀) =
              (6 + 5 * (K₀ : ℝ)) / (2 : ℝ) ^ k + 15 * (m : ℝ) * jTail K₀ := by ring
          linarith
        have hstep1 := le_trans
          (mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_bd)) (by positivity))
          htotal
        have htail_small : 15 * (m : ℝ) * jTail K₀ < ε / 2 := by
          have h := hK₀ K₀ le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => hjNN _))] at h
          have hmR : (0 : ℝ) < m := by exact_mod_cast hm
          have hmul := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 30 * (m : ℝ) by positivity)
          rw [mul_div_cancel₀ _ (by positivity)] at hmul
          linarith
        have hhead_small : (6 + 5 * (K₀ : ℝ)) / (2 : ℝ) ^ k < ε / 2 := by
          have hk0R : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
          have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
          have h1 : (10 + 10 * (K₀ : ℝ)) / (ε / 2) < (2 : ℝ) ^ k := by linarith
          have h2 := (div_lt_iff₀ (show (0 : ℝ) < ε / 2 by linarith)).mp h1
          rw [div_lt_iff₀ (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) K₀]
        linarith
      have ht_diff : Tendsto (fun k => |cum (3 * m) k - (3 / 2 : ℝ) * cum (2 * m) k|) atTop
          (nhds |Φ (3 * m) - (3 / 2 : ℝ) * Φ (2 * m)|) :=
        ((hΦ (3 * m)).sub ((hΦ (2 * m)).const_mul (3 / 2 : ℝ))).abs
      have h0 : |Φ (3 * m) - (3 / 2 : ℝ) * Φ (2 * m)| = 0 :=
        tendsto_nhds_unique ht_diff hdiff_tendsto
      have h1 : Φ (3 * m) = (3 / 2 : ℝ) * Φ (2 * m) := sub_eq_zero.mp (abs_eq_zero.mp h0)
      rw [h1, hΦ_2 m]; ring
  -- Step 4: Φ is monotone and 1-Lipschitz on ℕ, with Φ(2^q) = 2^q d and Φ(3^p) = 3^p d;
  -- hence Φ(m) = d * m for EVERY m : ℕ (using density of {3^p / 2^q}!), hence μ m = d for ALL m ≥ 1!
  have hΦ_pow2 : ∀ q m : ℕ, Φ (2 ^ q * m) = (2 : ℝ) ^ q * Φ m := by
    intro q; induction q with
    | zero => intro m; simp
    | succ q ih =>
      intro m; rw [pow_succ', mul_assoc, hΦ_2, ih, pow_succ']; ring
  have hΦ_pow3 : ∀ p m : ℕ, Φ (3 ^ p * m) = (3 : ℝ) ^ p * Φ m := by
    intro p; induction p with
    | zero => intro m; simp
    | succ p ih =>
      intro m; rw [pow_succ', mul_assoc, hΦ_3, ih, pow_succ']; ring
  have hΦ_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → Φ m₁ ≤ Φ m₂ := by
    intro m₁ m₂ hle
    refine le_of_tendsto_of_tendsto (hΦ m₁) (hΦ m₂) (Eventually.of_forall (fun k => ?_))
    dsimp only [cum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.mul_le_mul_left _ hle)) (fun _ _ _ => (h01 _).1)
  have hΦ_eq_mul : ∀ m : ℕ, Φ m = (m : ℝ) * d := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : Φ 0 = 0 := tendsto_nhds_unique (hΦ 0) (by simp [cum])
      simp [h0]
    · apply le_antisymm
      · -- Show Φ m ≤ (m + ε) * d? Even simpler: for any ε > 0, pick 3^p / 2^q ∈ (m, m + ε)!
        refine le_of_forall_pos_le_add (fun ε hε => ?_)
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        have hd_nn : 0 ≤ d := ge_of_tendsto' hd_tendsto (fun k =>
          mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => (h01 _).1)))
        obtain ⟨p, q, hlt1, hlt2⟩ :=
          exists_three_pow_div_two_pow_between hmR
            (show (m : ℝ) < (m : ℝ) + ε / (d + 1) by linarith [div_pos hε (show (0 : ℝ) < d + 1 by linarith)])
        have hnat_le : 2 ^ q * m ≤ 3 ^ p := by
          have h1 : (m : ℝ) * (2 : ℝ) ^ q < (3 : ℝ) ^ p := (lt_div_iff₀ (by positivity)).mp hlt1
          have h2 : ((2 ^ q * m : ℕ) : ℝ) < ((3 ^ p : ℕ) : ℝ) := by push_cast; linarith
          exact le_of_lt (by exact_mod_cast h2)
        have hle := hΦ_mono (2 ^ q * m) (3 ^ p) hnat_le
        rw [hΦ_pow2 q m, show 3 ^ p = 3 ^ p * 1 by ring, hΦ_pow3 p 1, hΦ1] at hle
        have hdiv : Φ m ≤ ((3 : ℝ) ^ p / (2 : ℝ) ^ q) * d := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        have hmul : ((3 : ℝ) ^ p / (2 : ℝ) ^ q) * d ≤ ((m : ℝ) + ε / (d + 1)) * d :=
          mul_le_mul_of_nonneg_right (le_of_lt hlt2) hd_nn
        have herr : (ε / (d + 1)) * d ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
        linarith
      · refine le_of_forall_pos_le_add (fun ε hε => ?_)
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        have hd_nn : 0 ≤ d := ge_of_tendsto' hd_tendsto (fun k =>
          mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => (h01 _).1)))
        set δ : ℝ := min ((m : ℝ) / 2) (ε / (d + 1))
        have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
        obtain ⟨p, q, hlt1, hlt2⟩ :=
          exists_three_pow_div_two_pow_between (show 0 < (m : ℝ) - δ by linarith [min_le_left ((m : ℝ) / 2) (ε / (d + 1))])
            (show (m : ℝ) - δ < (m : ℝ) by linarith)
        have hnat_le : 3 ^ p ≤ 2 ^ q * m := by
          have h1 : (3 : ℝ) ^ p < (m : ℝ) * (2 : ℝ) ^ q := (div_lt_iff₀ (by positivity)).mp hlt2
          have h2 : ((3 ^ p : ℕ) : ℝ) < ((2 ^ q * m : ℕ) : ℝ) := by push_cast; linarith
          exact le_of_lt (by exact_mod_cast h2)
        have hle := hΦ_mono (3 ^ p) (2 ^ q * m) hnat_le
        rw [hΦ_pow2 q m, show 3 ^ p = 3 ^ p * 1 by ring, hΦ_pow3 p 1, hΦ1] at hle
        have hdiv : ((3 : ℝ) ^ p / (2 : ℝ) ^ q) * d ≤ Φ m := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
        have hmul : ((m : ℝ) - δ) * d ≤ ((3 : ℝ) ^ p / (2 : ℝ) ^ q) * d :=
          mul_le_mul_of_nonneg_right (le_of_lt hlt1) hd_nn
        have herr : δ * d ≤ ε := by
          have h1 : δ ≤ ε / (d + 1) := min_le_right _ _
          have h2 : (ε / (d + 1)) * d ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
          nlinarith
        linarith
  have hμ_eq_d : ∀ (m : ℕ) (hm : 1 ≤ m), μ m hm = d := by
    intro m hm
    have ht1 : Tendsto (fun k => cum (m + 1) k - cum m k) atTop (nhds (Φ (m + 1) - Φ m)) :=
      (hΦ (m + 1)).sub (hΦ m)
    have heq : (fun k => cum (m + 1) k - cum m k) = avg m := by
      funext k; rw [hcum_sum]; ring
    rw [heq] at ht1
    have hdiff := tendsto_nhds_unique (hμ m hm) ht1
    rw [hΦ_eq_mul (m + 1), hΦ_eq_mul m, Nat.cast_add, Nat.cast_one] at hdiff
    linarith
  -- Step 5: Compute lim_{k₁ → ∞} lim_{k₂ → ∞} L¹-distance = 2 * d * (1 - d) = 0!
  have hd_dich : 2 * d * (1 - d) = 0 := by
    have hle_zero : 2 * d * (1 - d) ≤ 0 := by
      -- For fixed k₁, compute lim_{k₂ → ∞} (1/2^k₂) ∑_{j < 2^k₂} |a(2^k₂ + j) - a(2^k₁ + j / 2^(k₂ - k₁))|
      have hfixed : ∀ k₁ : ℕ,
          (1 - dyadicDensity a k₁) * d + dyadicDensity a k₁ * (1 - d) ≤
            2 * jTail (2 ^ (k₁ + 1)) := by
        intro k₁
        -- For k₂ = k₁ + r, split j ∈ range (2^(k₁ + r)) into m = 2^k₁ + u (u < 2^k₁) and v < 2^r
        have hblock : ∀ r : ℕ,
            (1 / (2 : ℝ) ^ (k₁ + r)) * ∑ j ∈ Finset.range (2 ^ (k₁ + r)),
              |a (2 ^ (k₁ + r) + j) - a (2 ^ k₁ + j / 2 ^ r)| =
            (1 / (2 : ℝ) ^ k₁) * ∑ u ∈ Finset.range (2 ^ k₁),
              (if a (2 ^ k₁ + u) = 0 then avg (2 ^ k₁ + u) r else 1 - avg (2 ^ k₁ + u) r) := by
          intro r
          -- Reindex j = 2^r * u + v for u < 2^k₁, v < 2^r
          have hsplit2 : ∀ (f : ℕ → ℝ) (A B : ℕ),
              ∑ j ∈ Finset.range (A * B), f j =
              ∑ u ∈ Finset.range A, ∑ v ∈ Finset.range B, f (B * u + v) := by
            intro f A B
            induction A with
            | zero => simp
            | succ A ihA =>
              rw [show (A + 1) * B = A * B + B by ring, Finset.sum_range_add, Finset.sum_range_succ,
                ihA, mul_comm A B]
          simp only [pow_add]
          rw [hsplit2 _ (2 ^ k₁) (2 ^ r), ← one_div_mul_one_div, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          have hinner : ∀ v ∈ Finset.range (2 ^ r),
              |a (2 ^ k₁ * 2 ^ r + (2 ^ r * u + v)) - a (2 ^ k₁ + (2 ^ r * u + v) / 2 ^ r)| =
              if a (2 ^ k₁ + u) = 0 then a (2 ^ r * (2 ^ k₁ + u) + v)
              else 1 - a (2 ^ r * (2 ^ k₁ + u) + v) := by
            intro v hv
            have hvlt : v < 2 ^ r := Finset.mem_range.mp hv
            have hdiv : (2 ^ r * u + v) / 2 ^ r = u := by
              rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hvlt, add_zero]
            have hidx : 2 ^ k₁ * 2 ^ r + (2 ^ r * u + v) = 2 ^ r * (2 ^ k₁ + u) + v := by ring
            rw [hdiv, hidx]
            rcases hbin (2 ^ k₁ + u) with h0 | h1
            · rw [h0, ite_eq_left rfl, sub_zero, abs_of_nonneg (h01 _).1]
            · rw [h1, ite_eq_right (by norm_num), abs_sub_comm,
                abs_of_nonneg (by linarith [(h01 (2 ^ r * (2 ^ k₁ + u) + v)).2])]
          rw [Finset.sum_congr rfl hinner]
          by_cases h0 : a (2 ^ k₁ + u) = 0
          · simp only [h0, ↓reduceIte, avg]
          · simp only [h0, ↓reduceIte, avg, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, mul_one, mul_sub]
            push_cast
            have : (1 / (2 : ℝ) ^ r) * (2 : ℝ) ^ r = 1 := by field_simp
            rw [this]
        have ht_block : Tendsto (fun r : ℕ =>
            (1 / (2 : ℝ) ^ k₁) * ∑ u ∈ Finset.range (2 ^ k₁),
              (if a (2 ^ k₁ + u) = 0 then avg (2 ^ k₁ + u) r else 1 - avg (2 ^ k₁ + u) r))
            atTop (nhds ((1 - dyadicDensity a k₁) * d + dyadicDensity a k₁ * (1 - d))) := by
          have ht_sum : Tendsto (fun r : ℕ =>
              ∑ u ∈ Finset.range (2 ^ k₁),
                (if a (2 ^ k₁ + u) = 0 then avg (2 ^ k₁ + u) r else 1 - avg (2 ^ k₁ + u) r))
              atTop (nhds (∑ u ∈ Finset.range (2 ^ k₁),
                (if a (2 ^ k₁ + u) = 0 then d else 1 - d))) := by
            refine tendsto_finset_sum_37a _ _ _ (fun u _ => ?_)
            have hpos : 1 ≤ 2 ^ k₁ + u := by linarith [Nat.one_le_pow k₁ 2 (by decide)]
            have hmu := hμ (2 ^ k₁ + u) hpos
            rw [hμ_eq_d (2 ^ k₁ + u) hpos] at hmu
            by_cases h0 : a (2 ^ k₁ + u) = 0
            · simp only [h0, ↓reduceIte]; exact hmu
            · simp only [h0, ↓reduceIte]; exact tendsto_const_nhds.sub hmu
          have hval : (1 / (2 : ℝ) ^ k₁) * ∑ u ∈ Finset.range (2 ^ k₁),
              (if a (2 ^ k₁ + u) = 0 then d else 1 - d) =
              (1 - dyadicDensity a k₁) * d + dyadicDensity a k₁ * (1 - d) := by
            have hlin : ∀ u ∈ Finset.range (2 ^ k₁),
                (if a (2 ^ k₁ + u) = 0 then d else 1 - d) =
                (1 - a (2 ^ k₁ + u)) * d + a (2 ^ k₁ + u) * (1 - d) := by
              intro u _
              rcases hbin (2 ^ k₁ + u) with h0 | h1
              · rw [h0]; simp
              · rw [h1]; norm_num
            rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one, mul_add]
            dsimp only [dyadicDensity]
            have h2k : (2 : ℝ) ^ k₁ ≠ 0 := by positivity
            push_cast; field_simp
          rw [← hval]
          exact ht_sum.const_mul _
        refine le_of_tendsto ht_block (Eventually.of_forall (fun r => ?_))
        rw [← hblock r]
        have h := hl1_cauchy 1 le_rfl k₁ (k₁ + r) (by omega)
        simpa [Nat.add_sub_cancel_left] using h
      have ht_lhs : Tendsto (fun k₁ : ℕ =>
          (1 - dyadicDensity a k₁) * d + dyadicDensity a k₁ * (1 - d))
          atTop (nhds ((1 - d) * d + d * (1 - d))) :=
        ((tendsto_const_nhds.sub hd_tendsto).mul_const d).add (hd_tendsto.mul_const (1 - d))
      have ht_rhs : Tendsto (fun k₁ : ℕ => 2 * jTail (2 ^ (k₁ + 1))) atTop (nhds 0) := by
        have hpow_top : Tendsto (fun k₁ : ℕ => 2 ^ (k₁ + 1)) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun k hk => by
            have : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self; omega⟩)
        simpa using (hjTail_tendsto.comp hpow_top).const_mul 2
      have hle := le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hfixed)
      linarith
    have hd_nn : 0 ≤ d := ge_of_tendsto' hd_tendsto (fun k =>
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => (h01 _).1)))
    have hd_le1 : d ≤ 1 := le_of_tendsto' hd_tendsto (fun k => by
      dsimp only [dyadicDensity]
      calc (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j)
          ≤ (1 / (2 : ℝ) ^ k) * ∑ _j ∈ Finset.range (2 ^ k), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => (h01 _).2)) (by positivity)
        _ = 1 := by simp)
    have hge_zero : 0 ≤ 2 * d * (1 - d) := by nlinarith
    linarith
  have hd01 : d = 0 ∨ d = 1 := by
    rcases mul_eq_zero.mp hd_dich with h | h
    · left; linarith
    · right; linarith
  rcases hd01 with hd0 | hd1
  · exact Or.inl (by rwa [hd0] at hd_tendsto)
  · exact Or.inr (by rwa [hd1] at hd_tendsto)

/-- Explicit named hypothesis for the Moonshot #4 Theorem 2 local arc-energy lower bound:
finite local Bergman energy on an open arc `(α, β)` forces finite logarithmic jump energy. -/
def HasArcJumpLowerBound (a : ℕ → ℝ) (α β : ℝ) : Prop :=
  α < β →
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (a (n + 1) - a n) ^ 2 / (n : ℝ))

/-- Explicit named hypothesis for positive upper dyadic density of every nonempty `T`-invariant
subset of `ℕ_{>0}`. -/
def HasPositiveUpperDyadicDensity : Prop :=
  ∀ A : Set ℕ, (∃ n ∈ A, 0 < n) → (∀ n ≥ 1, n ∈ A ↔ T n ∈ A) →
    ¬ Tendsto (dyadicDensity (fun n => if n ∈ A then 1 else 0)) atTop (nhds 0)

/-- **Pillar 2.7 — Local Bergman Arc-Energy Rigidity**:
(a) Unconditionally, if a `T`-invariant set `A` has neither dyadic density `0` nor `1`, then BOTH
its logarithmic jump energy `jumpEnergy` AND its mirror-error energy `mirrorEnergy` are unbounded.
(b) Conditionally on `HasArcJumpLowerBound` (one nontrivial open arc `α < β`) and
`HasPositiveUpperDyadicDensity` (zero extra axioms), finite local Bergman energy of `F_E` on one
open arc implies **`Collatz.Conjecture`**! -/
theorem local_bergman_arc_energy_rigidity :
    (∀ a : ℕ → ℝ, (∀ n, a n = 0 ∨ a n = 1) → (∀ n ≥ 1, a n = a (T n)) →
      ¬ Tendsto (dyadicDensity a) atTop (nhds 0) →
      ¬ Tendsto (dyadicDensity a) atTop (nhds 1) →
      ¬ BddAbove (Set.range (jumpEnergy a)) ∧ ¬ BddAbove (Set.range (mirrorEnergy a))) ∧
    (HasPositiveUpperDyadicDensity →
      (∃ α β : ℝ, α < β ∧ HasArcJumpLowerBound (fun n => if basinComp n then 1 else 0) α β) →
      Collatz.Conjecture) := by
  constructor
  · intro a hbin hinv hnot0 hnot1
    have hnotJ : ¬ Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (a (n + 1) - a n) ^ 2 / (n : ℝ)) := by
      intro hJ
      rcases finite_jump_energy_forces_density_zero_or_one a hbin hinv hJ with h0 | h1
      · exact hnot0 h0
      · exact hnot1 h1
    have hnotBddJ : ¬ BddAbove (Set.range (jumpEnergy a)) := by
      rintro ⟨B, hB⟩
      apply hnotJ
      refine summable_of_sum_range_le (c := B) (fun n => by split_ifs <;> positivity) (fun N => ?_)
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
        have h0 := hB (Set.mem_range_self 0)
        simpa [jumpEnergy] using h0
      · have heq : ∑ n ∈ Finset.range N, (if n = 0 then (0 : ℝ) else (a (n + 1) - a n) ^ 2 / (n : ℝ)) =
            jumpEnergy a (N - 1) := by
          unfold jumpEnergy
          have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
          apply Finset.sum_congr rfl; intro n hn
          rw [ite_eq_right (by have := (Finset.mem_Icc.mp hn).1; omega)]
        rw [heq]; exact hB (Set.mem_range_self (N - 1))
    have hnotBddK : ¬ BddAbove (Set.range (mirrorEnergy a)) := by
      rintro ⟨B, hB⟩
      apply hnotBddJ
      refine ⟨3 * B, ?_⟩
      rintro _ ⟨X, rfl⟩
      have h1 := (mirror_error_jump_energy_equivalence a hbin hinv X).1
      have h2 := hB (Set.mem_range_self X)
      linarith
    exact ⟨hnotBddJ, hnotBddK⟩
  · intro hposDens ⟨α, β, hlt, harc⟩
    set a : ℕ → ℝ := fun n => if basinComp n then 1 else 0
    have hbin : ∀ n, a n = 0 ∨ a n = 1 := fun n => by dsimp only [a]; split_ifs <;> simp
    have hinv_comp : ∀ n ≥ 1, basinComp n ↔ basinComp (T n) := fun n hn => by
      have hT_pos : 0 < T n := by unfold T; split_ifs <;> omega
      unfold basinComp
      have h1 := basinOne_T_iff hn; unfold basinOne at h1; tauto
    have hinv : ∀ n ≥ 1, a n = a (T n) := fun n hn => by
      dsimp only [a]; simp only [hinv_comp n hn]
    have hJ : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (a (n + 1) - a n) ^ 2 / (n : ℝ)) :=
      harc hlt
    -- By the unconditional dichotomy, dyadicDensity a → 0 or 1.
    -- It cannot tend to 1 because dyadicDensity (Basin(1)) = 1 - dyadicDensity a and 1 ∈ Basin(1)!
    have hnot1 : ¬ Tendsto (dyadicDensity a) atTop (nhds 1) := by
      intro h1
      have hcomp_eq : dyadicDensity (fun n => if n ∈ { m | basinOne m } then 1 else 0) =
          fun k => 1 - dyadicDensity a k := by
        funext k; dsimp only [dyadicDensity, a]
        simp only [Set.mem_ofPred_eq]
        have hsum_add : ∑ j ∈ Finset.range (2 ^ k),
            ((if basinOne (2 ^ k + j) then (1 : ℝ) else 0) +
             (if basinComp (2 ^ k + j) then 1 else 0)) = (2 : ℝ) ^ k := by
          have h1s : ∀ j ∈ Finset.range (2 ^ k),
              (if basinOne (2 ^ k + j) then (1 : ℝ) else 0) +
              (if basinComp (2 ^ k + j) then 1 else 0) = 1 := by
            intro j _
            have hpos : 0 < 2 ^ k + j := by positivity
            by_cases h : ∃ t, Collatz.iter t (2 ^ k + j) = 1
            · have hb : basinOne (2 ^ k + j) := ⟨hpos, h⟩
              have hc : ¬ basinComp (2 ^ k + j) := fun hc => hc.2 h
              simp [hb, hc]
            · have hb : ¬ basinOne (2 ^ k + j) := fun hb => h hb.2
              have hc : basinComp (2 ^ k + j) := ⟨hpos, h⟩
              simp [hb, hc]
          rw [Finset.sum_congr rfl h1s]; simp
        rw [Finset.sum_add_distrib] at hsum_add
        have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
        linarith
      have h0 : Tendsto (dyadicDensity (fun n => if n ∈ { m | basinOne m } then 1 else 0)) atTop (nhds 0) := by
        rw [hcomp_eq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      exact hposDens { m | basinOne m } ⟨1, ⟨by decide, 0, rfl⟩, by decide⟩
        (fun n hn => basinOne_T_iff hn) h0
    have h0 : Tendsto (dyadicDensity a) atTop (nhds 0) :=
      (finite_jump_energy_forces_density_zero_or_one a hbin hinv hJ).resolve_right hnot1
    intro n hn
    by_contra hbad
    exact hposDens { m | basinComp m } ⟨n, ⟨hn, hbad⟩, hn⟩ hinv_comp h0

end Pillar2MahlerBergman

/-! ## Section 3: Pillar 3 — Exact `2`-Adic Cantor Target `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` &
Exact Pointwise Mod-9 Dual Recurrence `x_{h+1} = (c + P x_h)_+` -/

section Pillar3CantorAndMod9Dual

/-! ### 3.1 `2`-Adic Cantor set `K_{8/9} ⊂ ℤ_[2]` and exact equivalence with the `9/8` window -/

private theorem padic_nine_isUnit : IsUnit (9 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one _)
  by_contra hlt
  push Not at hlt
  have h1 : ‖((9 : ℤ) : ℤ_[2])‖ < 1 := by simpa using hlt
  have hdvd : (2 : ℤ) ∣ 9 := (PadicInt.norm_int_lt_one_iff_dvd 9).mp h1
  omega

/-- The `2`-adic unit `9 ∈ ℤ_[2]ˣ`. -/
noncomputable def padicNineUnit : ℤ_[2]ˣ := padic_nine_isUnit.unit

/-- The `2`-adic contraction ratio `8/9 ∈ ℤ_[2]`, with `‖8/9‖₂ = 1/8`. -/
noncomputable def padicEightNinths : ℤ_[2] :=
  (8 : ℤ_[2]) * (padicNineUnit⁻¹ : ℤ_[2]ˣ)

private theorem padic_nine_mul_eightNinths : (9 : ℤ_[2]) * padicEightNinths = 8 := by
  unfold padicEightNinths
  have h9 : (9 : ℤ_[2]) = (padicNineUnit : ℤ_[2]) := padic_nine_isUnit.unit_spec.symm
  rw [h9, mul_left_comm, Units.mul_inv, mul_one]

private theorem norm_padicEightNinths : ‖padicEightNinths‖ = (1 / 8 : ℝ) := by
  unfold padicEightNinths
  rw [norm_mul, PadicInt.norm_units, mul_one]
  have h8 : (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
  rw [h8, PadicInt.norm_p_pow]
  norm_num

private theorem cantorTerm_summable (b : ℕ → Bool) :
    Summable (fun k : ℕ => (if b k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1))
    (fun k => ?_)
  rw [norm_mul, norm_pow, norm_padicEightNinths]
  cases b k <;> simp

/-- The `2`-adic Cantor set `K_{8/9} = { ∑_{k ≥ 0} b_k (8/9)^k | b : ℕ → Bool } ⊂ ℤ_[2]`. -/
def cantorEightNinths : Set ℤ_[2] :=
  { x : ℤ_[2] | ∃ b : ℕ → Bool,
      x = ∑' k : ℕ, (if b k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k }

private theorem cantor_shift_eq (b : ℕ → Bool) :
    (∑' k : ℕ, (if b k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k) =
      (if b 0 then (1 : ℤ_[2]) else 0) +
      padicEightNinths *
        (∑' k : ℕ, (if b (k + 1) then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k) := by
  have hs := cantorTerm_summable b
  rw [hs.tsum_eq_zero_add, pow_zero, mul_one]
  congr 1
  have hs_shift : Summable (fun k : ℕ => (if b (k + 1) then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k) :=
    cantorTerm_summable (fun k => b (k + 1))
  have hmul := (hs_shift.hasSum.mul_left padicEightNinths).tsum_eq
  rw [← hmul]
  congr 1; funext k
  rw [pow_succ']; ring

private theorem padic_all_ones_eq_nine :
    (∑' k : ℕ, padicEightNinths ^ k) = (9 : ℤ_[2]) := by
  have hs : Summable (fun k : ℕ => padicEightNinths ^ k) := by
    simpa using cantorTerm_summable (fun _ => true)
  have h1 : (∑' k : ℕ, padicEightNinths ^ k) = 1 + padicEightNinths * (∑' k : ℕ, padicEightNinths ^ k) := by
    have h := cantor_shift_eq (fun _ => true)
    simpa using h
  have hmul := congrArg ((9 : ℤ_[2]) * ·) h1
  rw [mul_add, mul_one, ← mul_assoc, padic_nine_mul_eightNinths] at hmul
  have hsub : (9 : ℤ_[2]) * (∑' k : ℕ, padicEightNinths ^ k) -
      (8 : ℤ_[2]) * (∑' k : ℕ, padicEightNinths ^ k) = 9 := by
    rw [hmul]; ring
  calc (∑' k : ℕ, padicEightNinths ^ k)
      = (9 : ℤ_[2]) * (∑' k : ℕ, padicEightNinths ^ k) -
        (8 : ℤ_[2]) * (∑' k : ℕ, padicEightNinths ^ k) := by ring
    _ = 9 := hsub

private theorem cantor_complement_mem {x : ℤ_[2]} (hx : x ∈ cantorEightNinths) :
    (9 : ℤ_[2]) - x ∈ cantorEightNinths := by
  obtain ⟨b, rfl⟩ := hx
  refine ⟨fun k => !b k, ?_⟩
  have hs1 : Summable (fun k : ℕ => padicEightNinths ^ k) := by
    simpa using cantorTerm_summable (fun _ => true)
  have hs2 := cantorTerm_summable b
  rw [← padic_all_ones_eq_nine, ← hs1.tsum_sub hs2]
  congr 1; funext k
  cases hbk : b k <;> simp [hbk]

private theorem cantor_int_step {u : ℤ} {b : ℕ → Bool}
    (h : (u : ℤ_[2]) = ∑' k : ℕ, (if b k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k) :
    (8 : ℤ) ∣ u - (if b 0 then 1 else 0) ∧
    ∃ u' : ℤ, 8 * u' = 9 * (u - (if b 0 then 1 else 0)) ∧
      (u' : ℤ_[2]) = ∑' k : ℕ, (if b (k + 1) then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k := by
  set y : ℤ_[2] := ∑' k : ℕ, (if b (k + 1) then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k
  have hshift := cantor_shift_eq b
  rw [← h] at hshift
  set bit : ℤ := if b 0 then 1 else 0
  have hbit_coe : (bit : ℤ_[2]) = if b 0 then 1 else 0 := by
    dsimp only [bit]; cases b 0 <;> simp
  have hmul9 : ((9 * (u - bit) : ℤ) : ℤ_[2]) = (8 : ℤ_[2]) * y := by
    have h1 := congrArg ((9 : ℤ_[2]) * ·) hshift
    rw [mul_add, ← mul_assoc, padic_nine_mul_eightNinths, ← hbit_coe] at h1
    push_cast
    linear_combination h1
  have hnorm_le : ‖((9 * (u - bit) : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(3 : ℕ) : ℤ) := by
    rw [hmul9, norm_mul]
    have h8 : ‖(8 : ℤ_[2])‖ = (2 : ℝ) ^ (-(3 : ℕ) : ℤ) := by
      have : (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
      rw [this, PadicInt.norm_p_pow]; norm_num
    rw [h8]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
  have hdvd9 : (8 : ℤ) ∣ 9 * (u - bit) := by
    have h23 := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := 9 * (u - bit)) (n := 3)).mp hnorm_le
    simpa using h23
  have hdvd : (8 : ℤ) ∣ u - bit := by
    obtain ⟨q, hq⟩ := hdvd9
    refine ⟨q - (u - bit), by omega⟩
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨⟨k, hk⟩, 9 * k, by omega, ?_⟩
  have h8eq : (8 : ℤ_[2]) * ((9 * k : ℤ) : ℤ_[2]) = (8 : ℤ_[2]) * y := by
    rw [← hmul9]
    have hint : (8 : ℤ) * (9 * k) = 9 * (u - bit) := by omega
    exact_mod_cast hint
  have h8ne : (8 : ℤ_[2]) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    have h8 : (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
    rw [h8, PadicInt.norm_p_pow, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ h8ne h8eq

/-- **Pillar 3.1 — Unconditional `2`-adic Cantor bounded integer intersection**:
`K_{8/9} ∩ {0, 1, …, 9} = {0, 1, 8, 9}` in `ℤ_[2]`. -/
theorem cantor_eight_ninths_bounded_int_intersection :
    { z : ℤ | 0 ≤ z ∧ z ≤ 9 ∧ (z : ℤ_[2]) ∈ cantorEightNinths } = ({0, 1, 8, 9} : Set ℤ) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz0, hz9, ⟨b, hb⟩⟩
    have hdvd := (cantor_int_step hb).1
    cases h0 : b 0 <;> simp only [h0, ↓reduceIte] at hdvd <;> obtain ⟨k, hk⟩ := hdvd <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨by decide, by decide, fun _ => false, ?_⟩; simp
    · refine ⟨by decide, by decide, fun k => k == 0, ?_⟩
      have hs := cantorTerm_summable (fun k => k == 0)
      rw [hs.tsum_eq_zero_add]
      have hrest : (∑' k : ℕ, (if (k + 1 == 0) then (1 : ℤ_[2]) else 0) * padicEightNinths ^ (k + 1)) = 0 := by
        simp
      rw [hrest]; simp
    · refine ⟨by decide, by decide, fun k => !(k == 0), ?_⟩
      have h9 := padic_all_ones_eq_nine
      have hshift := cantor_shift_eq (fun k => !(k == 0))
      have htail : (∑' k : ℕ, (if !(k + 1 == 0) then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k) = 9 := by
        simpa using h9
      rw [hshift, htail]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [mul_comm, padic_nine_mul_eightNinths]; norm_num
    · exact ⟨by decide, by decide, fun _ => true, by simpa using padic_all_ones_eq_nine.symm⟩

/-- **Pillar 3.2 — Exact global equivalence for `K_{8/9} ∩ ℤ = {0, 1, 8, 9}`**:
the `2`-adic Cantor set `K_{8/9} ⊂ ℤ_[2]` contains no integers outside `{0, 1, 8, 9}` if and only
if there is no integer `9/8` orbit (`8 u_{n+1} = 9 u_n + b_n, u_n ≥ 3`), if and only if there is
no real `η > 0` keeping `η (9/8)^n` within `1/9` of `ℤ` for all `n` (via Wave 33A)! -/
theorem cantor_eight_ninths_int_intersection_iff_no_nine_eighths_orbit :
    ({ z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths } = ({0, 1, 8, 9} : Set ℤ) ↔
      ¬ ∃ u : ℕ → ℕ, ∃ b : ℕ → ℕ,
        (∀ n, b n ≤ 1) ∧ (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n)) ∧
    ({ z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths } = ({0, 1, 8, 9} : Set ℤ) ↔
      ¬ ∃ η : ℝ, 0 < η ∧
        ∀ n : ℕ, |η * (9 / 8 : ℝ) ^ n - (round (η * (9 / 8 : ℝ) ^ n) : ℝ)| ≤ 1 / 9) := by
  have hmain : { z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths } = ({0, 1, 8, 9} : Set ℤ) ↔
      ¬ ∃ u : ℕ → ℕ, ∃ b : ℕ → ℕ,
        (∀ n, b n ≤ 1) ∧ (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n) := by
    have h0189 : ({0, 1, 8, 9} : Set ℤ) ⊆ { z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths } := by
      intro z hz
      have hmem : z ∈ { z : ℤ | 0 ≤ z ∧ z ≤ 9 ∧ (z : ℤ_[2]) ∈ cantorEightNinths } := by
        rw [cantor_eight_ninths_bounded_int_intersection]; exact hz
      exact hmem.2.2
    constructor
    · -- Forward: any 9/8 orbit u_n ≥ 3 produces z = 9 * (u_0 + 1) ≥ 36 in K_{8/9} ∩ ℤ!
      intro hset ⟨u, b, hb, hu, hrec⟩
      let w : ℕ → ℤ := fun n => 9 * ((u n : ℤ) + 1)
      let bit : ℕ → Bool := fun n => b n == 0
      have hstep_w : ∀ n : ℕ,
          (w n : ℤ_[2]) = (if bit n then 1 else 0) + padicEightNinths * (w (n + 1) : ℤ_[2]) := by
        intro n
        have hb01 := hb n
        have hint : 9 * w n = 9 * (if bit n then (1 : ℤ) else 0) + 8 * w (n + 1) := by
          dsimp only [w, bit]
          have hr : 8 * (u (n + 1) : ℤ) = 9 * (u n : ℤ) + (b n : ℤ) := by exact_mod_cast hrec n
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb01 with h0 | h1
          · simp only [h0, beq_self_eq_true, ↓reduceIte]; push_cast [h0] at hr; omega
          · simp only [h1, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]
            push_cast [h1] at hr; omega
        have h9eq : (9 : ℤ_[2]) * (w n : ℤ_[2]) =
            (9 : ℤ_[2]) * ((if bit n then (1 : ℤ_[2]) else 0) + padicEightNinths * (w (n + 1) : ℤ_[2])) := by
          rw [mul_add, ← mul_assoc, padic_nine_mul_eightNinths]
          have hbit_c : ((if bit n then (1 : ℤ) else 0 : ℤ) : ℤ_[2]) = if bit n then 1 else 0 := by
            cases bit n <;> simp
          rw [← hbit_c]
          exact_mod_cast hint
        have h9ne : (9 : ℤ_[2]) ≠ 0 := padic_nine_isUnit.ne_zero
        exact mul_left_cancel₀ h9ne h9eq
      have hpart : ∀ N : ℕ,
          (w 0 : ℤ_[2]) - ∑ k ∈ Finset.range N, (if bit k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k =
          padicEightNinths ^ N * (w N : ℤ_[2]) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, hstep_w N, mul_add, pow_succ']
          ring
      have hmem : (w 0 : ℤ_[2]) ∈ cantorEightNinths := by
        refine ⟨bit, ?_⟩
        have ht1 : Tendsto (fun N : ℕ =>
            ∑ k ∈ Finset.range N, (if bit k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k)
            atTop (nhds (∑' k : ℕ, (if bit k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k)) :=
          (cantorTerm_summable bit).hasSum.tendsto_sum_nat
        have ht2 : Tendsto (fun N : ℕ =>
            ∑ k ∈ Finset.range N, (if bit k then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k)
            atTop (nhds (w 0 : ℤ_[2])) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hgeom : Tendsto (fun N : ℕ => (1 / 8 : ℝ) ^ N) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hgeom ε hε
          refine ⟨N₀, fun N hN => ?_⟩
          rw [dist_comm, dist_eq_norm, hpart N, norm_mul, norm_pow, norm_padicEightNinths]
          have hle : (1 / 8 : ℝ) ^ N * ‖(w N : ℤ_[2])‖ ≤ (1 / 8 : ℝ) ^ N :=
            mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
          have hlt := hN₀ N hN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          linarith
        exact tendsto_nhds_unique ht2 ht1
      have hw0_in : w 0 ∈ ({0, 1, 8, 9} : Set ℤ) := by rw [← hset]; exact hmem
      have hw0_ge : 36 ≤ w 0 := by have := hu 0; dsimp only [w]; omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0_in
      omega
    · -- Backward: if z ∈ K_{8/9} ∩ ℤ with z ∉ {0, 1, 8, 9}, use symmetry z ↦ 9 - z to get z ≥ 10,
      -- then iterate cantor_int_step to extract a 9/8 orbit V_n ≥ 3!
      intro hno
      apply Set.Subset.antisymm _ h0189
      intro z hz
      by_contra hnot
      -- First reduce to z ≥ 10 via x ↦ 9 - x symmetry on K_{8/9}
      obtain ⟨z₀, hz₀_ge10, hz₀_mem⟩ : ∃ z₀ : ℤ, 10 ≤ z₀ ∧ (z₀ : ℤ_[2]) ∈ cantorEightNinths := by
        by_cases h10 : 10 ≤ z
        · exact ⟨z, h10, hz⟩
        · by_cases h0 : 0 ≤ z
          · exfalso
            have : z ∈ ({0, 1, 8, 9} : Set ℤ) := by
              rw [← cantor_eight_ninths_bounded_int_intersection]
              exact ⟨h0, by omega, hz⟩
            exact hnot this
          · refine ⟨9 - z, by omega, ?_⟩
            have hc := cantor_complement_mem hz
            simpa using hc
      obtain ⟨b, hb⟩ := hz₀_mem
      -- Iteratively extract integer sequence u : ℕ → ℤ with 8 u_{n+1} = 9 (u_n - b_n)
      have hex_seq : ∀ n : ℕ, ∃ u : ℤ,
          (u : ℤ_[2]) = ∑' k : ℕ, (if b (n + k) then (1 : ℤ_[2]) else 0) * padicEightNinths ^ k := by
        intro n
        induction n with
        | zero => exact ⟨z₀, by simpa using hb⟩
        | succ n ih =>
          obtain ⟨u, hu⟩ := ih
          obtain ⟨-, u', _, hu'⟩ := cantor_int_step (b := fun k => b (n + k)) hu
          exact ⟨u', by simpa [Nat.add_assoc, Nat.add_comm 1] using hu'⟩
      choose u hu_eq using hex_seq
      have hu0 : u 0 = z₀ := by
        have h0 := hu_eq 0
        have hcoe : ((u 0 : ℤ) : ℤ_[2]) = (z₀ : ℤ_[2]) := by simpa [hb] using h0
        have hq : ((u 0 : ℤ) : ℚ_[2]) = (z₀ : ℚ_[2]) := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hcoe
        exact_mod_cast hq
      have hu_rec : ∀ n : ℕ, 8 * u (n + 1) = 9 * (u n - if b n then 1 else 0) := by
        intro n
        obtain ⟨-, u', hrec', hu'⟩ := cantor_int_step (b := fun k => b (n + k)) (hu_eq n)
        have hsame : (u (n + 1) : ℤ_[2]) = (u' : ℤ_[2]) := by
          rw [hu_eq (n + 1), hu']; congr 1; funext k; rw [show n + 1 + k = n + (k + 1) by omega]
        have heq : u (n + 1) = u' := by
          have hq : ((u (n + 1) : ℤ) : ℚ_[2]) = (u' : ℚ_[2]) :=
            congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hsame
          exact_mod_cast hq
        rw [heq]; simpa using hrec'
      -- Since 8 u_{n+1} = 9 (u_n - b_n), 9 ∣ u_{n+1} for all n! Set w_n = u_{n+1} / 9 and V_n = (w_n - 1).toNat!
      have h9dvd : ∀ n : ℕ, (9 : ℤ) ∣ u (n + 1) := by
        intro n
        have hr := hu_rec n
        exact ⟨u (n + 1) - (u n - if b n then 1 else 0), by omega⟩
      have hu1_ge : 18 ≤ u 1 := by
        have hr := hu_rec 0
        rw [hu0] at hr
        cases b 0 <;> simp at hr <;> omega
      have hu_ge18 : ∀ n : ℕ, 18 ≤ u (n + 1) := by
        intro n; induction n with
        | zero => exact hu1_ge
        | succ n ih =>
          have hr := hu_rec (n + 1)
          cases hbn : b (n + 1) <;> simp only [hbn, ↓reduceIte, Bool.false_eq_true] at hr <;> omega
      -- Moreover u 1 = 9 * w₀ with 8 ∣ 9 * (9 * w₀ - b₁), so w₀ ≡ b₁ (mod 8), and w₀ ≥ 2 forces w₀ ≥ 8!
      have hu1_ge72 : 72 ≤ u 1 := by
        obtain ⟨w0, hw0⟩ := h9dvd 0
        change u 1 = 9 * w0 at hw0
        have hr1 := hu_rec 1
        rw [hw0] at hr1 hu1_ge ⊢
        cases hb1 : b 1 <;> simp only [hb1, ↓reduceIte, Bool.false_eq_true] at hr1 <;> omega
      have hu_ge72 : ∀ n : ℕ, 72 ≤ u (n + 1) := by
        intro n; induction n with
        | zero => exact hu1_ge72
        | succ n ih =>
          have hr := hu_rec (n + 1)
          cases hbn : b (n + 1) <;> simp only [hbn, ↓reduceIte, Bool.false_eq_true] at hr <;> omega
      let V : ℕ → ℕ := fun n => (u (n + 1) / 9 - 1).toNat
      let c : ℕ → ℕ := fun n => if b (n + 1) then 0 else 1
      apply hno
      refine ⟨V, c, fun n => by dsimp only [c]; split_ifs <;> decide, fun n => ?_, fun n => ?_⟩
      · have h72 := hu_ge72 n
        obtain ⟨w, hw⟩ := h9dvd n
        dsimp only [V]; omega
      · obtain ⟨w1, hw1⟩ := h9dvd n
        obtain ⟨w2, hw2⟩ := h9dvd (n + 1)
        have hr := hu_rec (n + 1)
        have h72_1 := hu_ge72 n
        have h72_2 := hu_ge72 (n + 1)
        dsimp only [V, c]
        rw [hw1] at hr h72_1 ⊢
        rw [hw2] at hr h72_2 ⊢
        cases hbn : b (n + 1) <;> simp only [hbn, ↓reduceIte, Bool.false_eq_true] at hr ⊢ <;> omega
  exact ⟨hmain, hmain.trans (not_congr nine_eighths_orbit_iff_centered_window)⟩

/-! ### 3.2 Exact Pointwise Mod-9 Dual Recurrence `x_{h+1} = (c + P x_h)_+` & Syracuse Certificate -/

/-- Exact signed mod-9 charge `c(m)` matching `6 * modNineB f - modThreeM f = ∑ c(m) f(m)`. -/
def mod9Charge (m : ℕ) : ℚ :=
  if isModNineBad m then 5 / ((m + 1 : ℚ) ^ 2)
  else if isModThreeUnit m then -1 / ((m + 1 : ℚ) ^ 2)
  else 0

/-- Exact `Collatz.step` transfer operator `(P x)(n) = ∑_{m ≥ 2, step m = n} x(m)` on `ℕ_{≥ 2}`. -/
def transferP (x : ℕ → ℚ) (n : ℕ) : ℚ :=
  x (2 * n) + if n % 6 = 4 ∧ 10 ≤ n then x ((n - 1) / 3) else 0

/-- Finite-height pointwise dual recurrence `x_0 = 0`, `x_{h+1}(n) = (c(n) + (P x_h)(n))_+` (`n ≥ 2`). -/
def dualIter : ℕ → ℕ → ℚ
  | 0, _ => 0
  | h + 1, n => if n ≤ 1 then 0 else max 0 (mod9Charge n + transferP (dualIter h) n)

private theorem weighted_linear_eq_charge_sum {f : ℕ → ℕ} {B : ℕ}
    (hB : ∀ x : ℕ, B < x → f x = 0) :
    6 * modNineB f - modThreeM f = ∑ m ∈ Finset.range (B + 1), mod9Charge m * (f m : ℚ) := by
  have hsum_eq : ∀ (P : ℕ → Prop) [DecidablePred P],
      weightedSumOn P f = ∑ m ∈ Finset.range (B + 1), if P m then (f m : ℚ) / ((m + 1 : ℚ) ^ 2) else 0 := by
    intro P _
    have hex : ∃ B₀ : ℕ, ∀ x : ℕ, B₀ < x → f x = 0 := ⟨B, hB⟩
    unfold weightedSumOn
    rw [dite_eq_left hex]
    set K := @Nat.find _ (fun _ => Classical.propDecidable _) hex
    have hK : ∀ x : ℕ, K < x → f x = 0 := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex
    have hM : ∀ M : ℕ, max K B ≤ M →
        (∑ m ∈ (Finset.range (K + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) =
        (∑ m ∈ (Finset.range (M + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) ∧
        (∑ m ∈ (Finset.range (B + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) =
        (∑ m ∈ (Finset.range (M + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) := by
      intro M hMle
      constructor
      · apply Finset.sum_subset (fun m hm => by
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact ⟨by omega, hm.2⟩)
        intro m hm hnot
        simp only [Finset.mem_filter, Finset.mem_range] at hm hnot
        have hgt : K < m := by by_contra hle; exact hnot ⟨by omega, hm.2⟩
        simp [hK m hgt]
      · apply Finset.sum_subset (fun m hm => by
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact ⟨by omega, hm.2⟩)
        intro m hm hnot
        simp only [Finset.mem_filter, Finset.mem_range] at hm hnot
        have hgt : B < m := by by_contra hle; exact hnot ⟨by omega, hm.2⟩
        simp [hB m hgt]
    obtain ⟨h1, h2⟩ := hM (max K B) le_rfl
    rw [h1, ← h2, Finset.sum_filter]
  unfold modNineB modThreeM
  rw [hsum_eq isModNineBad, hsum_eq isModThreeUnit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro m _
  unfold mod9Charge
  by_cases hb : isModNineBad m
  · have hu : isModThreeUnit m := hb.1
    simp only [hb, hu, ↓reduceIte]; ring
  · by_cases hu : isModThreeUnit m
    · simp only [hb, hu, ↓reduceIte]; ring
    · simp only [hb, hu, ↓reduceIte]; ring

private theorem dualIter_nonneg_and_zero (h : ℕ) :
    (∀ n : ℕ, 0 ≤ dualIter h n) ∧ dualIter h 0 = 0 ∧ dualIter h 1 = 0 := by
  cases h with
  | zero => exact ⟨fun _ => le_rfl, rfl, rfl⟩
  | succ h =>
    refine ⟨fun n => ?_, by simp [dualIter], by simp [dualIter]⟩
    unfold dualIter; split_ifs
    · exact le_rfl
    · exact le_max_left 0 _

private theorem inv_sq_summable_real : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  exact ((summable_nat_add_iff 1).mpr h).congr (fun n => by push_cast; rfl)

private theorem dualIter_summable (h : ℕ) : Summable (fun n : ℕ => (dualIter h n : ℝ)) := by
  induction h with
  | zero => simp [dualIter, summable_zero]
  | succ h ih =>
    have hnn := (dualIter_nonneg_and_zero h).1
    have h2 : Summable (fun n : ℕ => (dualIter h (2 * n) : ℝ)) :=
      ih.comp_injective (fun x y hxy => by omega)
    have h3 : Summable (fun n : ℕ =>
        if n % 6 = 4 ∧ 10 ≤ n then (dualIter h ((n - 1) / 3) : ℝ) else 0) := by
      have hinj : Function.Injective (fun m : ℕ => 3 * m + 1) := fun x y hxy => by dsimp only at hxy; omega
      have hdom : Summable (fun n : ℕ => if n % 3 = 1 ∧ 1 ≤ n then (dualIter h ((n - 1) / 3) : ℝ) else 0) := by
        refine (hinj.summable_iff (f := fun n : ℕ =>
          if n % 3 = 1 ∧ 1 ≤ n then (dualIter h ((n - 1) / 3) : ℝ) else 0) ?_).mp ?_
        · intro n hn
          have hnot : ¬ (n % 3 = 1 ∧ 1 ≤ n) := by rintro ⟨h1, h2⟩; exact hn ⟨(n - 1) / 3, by dsimp only; omega⟩
          simp [hnot]
        · refine ih.congr (fun m => ?_)
          simp only [Function.comp]
          have hc : (3 * m + 1) % 3 = 1 ∧ 1 ≤ 3 * m + 1 := by omega
          rw [ite_eq_left hc, show (3 * m + 1 - 1) / 3 = m by omega]
      refine Summable.of_nonneg_of_le (fun n => by split_ifs; exact_mod_cast hnn _; exact le_rfl)
        (fun n => ?_) hdom
      by_cases h6 : n % 6 = 4 ∧ 10 ≤ n
      · have h31 : n % 3 = 1 ∧ 1 ≤ n := by omega
        rw [ite_eq_left h6, ite_eq_left h31]
      · rw [ite_eq_right h6]; split_ifs
        · exact_mod_cast hnn _
        · exact le_rfl
    have hc : Summable (fun n : ℕ => (5 : ℝ) * (1 / ((n + 1 : ℝ) ^ 2))) :=
      inv_sq_summable_real.mul_left 5
    refine Summable.of_nonneg_of_le (fun n => by exact_mod_cast (dualIter_nonneg_and_zero (h + 1)).1 n)
      (fun n => ?_) ((hc.add h2).add h3)
    have hdef : dualIter (h + 1) n =
        if n ≤ 1 then 0 else max 0 (mod9Charge n + transferP (dualIter h) n) := rfl
    rw [hdef]
    by_cases hn1 : n ≤ 1
    · rw [ite_eq_left hn1, Rat.cast_zero]
      have h1 : (0 : ℝ) ≤ 5 * (1 / ((n + 1 : ℝ) ^ 2)) := by positivity
      have h2' : (0 : ℝ) ≤ (dualIter h (2 * n) : ℝ) := by exact_mod_cast hnn (2 * n)
      have h3' : (0 : ℝ) ≤ if n % 6 = 4 ∧ 10 ≤ n then (dualIter h ((n - 1) / 3) : ℝ) else 0 := by
        split_ifs
        · exact_mod_cast hnn _
        · exact le_rfl
      linarith
    · rw [ite_eq_right hn1, Rat.cast_max, Rat.cast_zero, Rat.cast_add]
      refine max_le ?_ ?_
      · have h1 : (0 : ℝ) ≤ 5 * (1 / ((n + 1 : ℝ) ^ 2)) := by positivity
        have h2' : (0 : ℝ) ≤ (dualIter h (2 * n) : ℝ) := by exact_mod_cast hnn (2 * n)
        have h3' : (0 : ℝ) ≤ if n % 6 = 4 ∧ 10 ≤ n then (dualIter h ((n - 1) / 3) : ℝ) else 0 := by
          split_ifs
          · exact_mod_cast hnn _
          · exact le_rfl
        linarith
      · have hc_le : (mod9Charge n : ℝ) ≤ 5 * (1 / ((n + 1 : ℝ) ^ 2)) := by
          unfold mod9Charge
          split_ifs
          · push_cast; ring_nf; exact le_rfl
          · push_cast; rw [neg_div]
            have : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) ^ 2) := by positivity
            linarith
          · push_cast; positivity
        unfold transferP
        rw [Rat.cast_add]
        have htr : ((if n % 6 = 4 ∧ 10 ≤ n then dualIter h ((n - 1) / 3) else 0 : ℚ) : ℝ) =
            if n % 6 = 4 ∧ 10 ≤ n then (dualIter h ((n - 1) / 3) : ℝ) else 0 := by
          split_ifs <;> simp
        rw [htr]; linarith

/-- Preimage finset of `n ≥ 2` inside `ℕ_{≥ 2}` under `Collatz.step`. -/
def stepPreim (n : ℕ) : Finset ℕ :=
  if n % 6 = 4 ∧ 10 ≤ n then {2 * n, (n - 1) / 3} else {2 * n}

private theorem mem_stepPreim_iff {n m : ℕ} (hn : 2 ≤ n) :
    m ∈ stepPreim n ↔ 2 ≤ m ∧ Collatz.step m = n := by
  unfold stepPreim Collatz.step
  by_cases h6 : n % 6 = 4 ∧ 10 ≤ n
  · rw [ite_eq_left h6, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · have hodd : ((n - 1) / 3) % 2 ≠ 0 := by omega
        exact ⟨by omega, by rw [ite_eq_right hodd]; omega⟩
    · rintro ⟨hm2, hstep⟩
      by_cases hev : m % 2 = 0
      · rw [ite_eq_left hev] at hstep; left; omega
      · rw [ite_eq_right hev] at hstep; right; omega
  · rw [ite_eq_right h6, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by omega, by simp⟩
    · rintro ⟨hm2, hstep⟩
      by_cases hev : m % 2 = 0
      · rw [ite_eq_left hev] at hstep; omega
      · rw [ite_eq_right hev] at hstep; omega

private theorem sum_stepPreim_eq_transferP (x : ℕ → ℚ) {n : ℕ} (_hn : 2 ≤ n) :
    ∑ m ∈ stepPreim n, x m = transferP x n := by
  unfold stepPreim transferP
  by_cases h6 : n % 6 = 4 ∧ 10 ≤ n
  · rw [ite_eq_left h6, ite_eq_left h6, Finset.sum_pair (by omega)]
  · rw [ite_eq_right h6, ite_eq_right h6, Finset.sum_singleton, add_zero]

private def dualLayer (H : ℕ) (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S.filter (fun n => 0 < dualIter H n)
  | k + 1 => ((dualLayer H S k).biUnion stepPreim).filter (fun m => 0 < dualIter (H - 1 - k) m)

/-- **Pillar 3.3 — Exact Strong Duality for the Pointwise Mod-9 Dual Recurrence**:
for every finite height `H : ℕ`:
1. Every `f` with `Test H f` satisfies `6 B(f) - M(f) ≤ ∑'_n x_H(n)`.
2. For every finite set `S ⊆ ℕ_{≥ 2}`, there exists an explicit `f` with `Test H f` attaining
   `6 B(f) - M(f) = ∑_{n ∈ S} x_H(n)` with exact equality.
3. Hence `sup_{Test H f} (6 B(f) - M(f)) = ‖x_H‖_{ℓ¹}`! -/
theorem dualIter_sup_eq_norm_l1 (H : ℕ) :
    (∀ f : ℕ → ℕ, Test H f →
      ((6 * modNineB f - modThreeM f : ℚ) : ℝ) ≤ ∑' n : ℕ, (dualIter H n : ℝ)) ∧
    (∀ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) →
      ∃ f : ℕ → ℕ, Test H f ∧ (6 * modNineB f - modThreeM f : ℚ) = ∑ n ∈ S, dualIter H n) ∧
    sSup { y : ℝ | ∃ f : ℕ → ℕ, Test H f ∧ y = ((6 * modNineB f - modThreeM f : ℚ) : ℝ) } =
      ∑' n : ℕ, (dualIter H n : ℝ) := by
  -- Part 1: Weak duality by induction on h: ∑ c(m) f(m) ≤ ∑_{n ∈ supp≥2 f} dualIter h n
  have hweak_fin : ∀ h : ℕ, ∀ f : ℕ → ℕ, Test h f →
      ∀ B : ℕ, (∀ x, B < x → f x = 0) →
        6 * modNineB f - modThreeM f ≤
          ∑ n ∈ (Finset.range (B + 1)).filter (fun n => 2 ≤ n ∧ 1 ≤ f n), dualIter h n := by
    intro h
    induction h with
    | zero =>
      intro f ⟨_, _, hle0, _⟩ B hB
      rw [weighted_linear_eq_charge_sum hB]
      have hz : ∀ m, f m = 0 := fun m => Nat.eq_zero_of_le_zero (hle0 m)
      simp [hz, dualIter]
    | succ h ih =>
      intro f ⟨hf1, hsupp, hle, hstep⟩ B hB
      let g : ℕ → ℕ := fun m => f m - 1
      have hg_test : Test h g := by
        refine ⟨by simp [g, hf1], ⟨B, fun x hx => by simp [g, hB x hx]⟩,
          fun x => by have := hle x; dsimp only [g]; omega,
          fun x => by have := hstep x; dsimp only [g]; omega⟩
      have hg_B : ∀ x, B < x → g x = 0 := fun x hx => by simp [g, hB x hx]
      set S : Finset ℕ := (Finset.range (B + 1)).filter (fun n => 2 ≤ n ∧ 1 ≤ f n)
      set Tset : Finset ℕ := (Finset.range (B + 1)).filter (fun m => 2 ≤ m ∧ 1 ≤ g m)
      have hsplit : 6 * modNineB f - modThreeM f =
          (∑ n ∈ S, mod9Charge n) + (6 * modNineB g - modThreeM g) := by
        rw [weighted_linear_eq_charge_sum hB, weighted_linear_eq_charge_sum hg_B]
        have hS_sum : ∑ n ∈ S, mod9Charge n =
            ∑ m ∈ Finset.range (B + 1), if 2 ≤ m ∧ 1 ≤ f m then mod9Charge m else 0 := by
          dsimp only [S]; rw [Finset.sum_filter]
        rw [hS_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _
        by_cases h2 : 2 ≤ m
        · by_cases hf0 : 1 ≤ f m
          · rw [ite_eq_left ⟨h2, hf0⟩]
            have hcast : (f m : ℚ) = 1 + (g m : ℚ) := by
              dsimp only [g]; exact_mod_cast (show f m = 1 + (f m - 1) by omega)
            rw [hcast]; ring
          · have h0 : f m = 0 := by omega
            have hg0 : g m = 0 := by dsimp only [g]; omega
            rw [ite_eq_right (by omega), h0, hg0]; simp
        · have hc0 : mod9Charge m = 0 := by
            unfold mod9Charge
            rw [ite_eq_right (fun h => by have := h.1.1; omega),
              ite_eq_right (fun h => by have := h.1; omega)]
          rw [hc0]; split_ifs <;> ring
      have hih := ih g hg_test B hg_B
      -- Every m ∈ Tset has Collatz.step m ∈ S, hence Tset ⊆ S.biUnion stepPreim!
      have hsub : Tset ⊆ S.biUnion stepPreim := by
        intro m hm
        simp only [Tset, Finset.mem_filter, Finset.mem_range] at hm
        have hfm2 : 2 ≤ f m := by dsimp only [g] at hm; omega
        have hstep_ge1 : 1 ≤ f (Collatz.step m) := by have := hstep m; omega
        have hstep_ne1 : Collatz.step m ≠ 1 := fun h1 => by rw [h1, hf1] at hstep_ge1; omega
        have hstep_ne0 : Collatz.step m ≠ 0 := by
          unfold Collatz.step; split_ifs <;> omega
        have hstep_ge2 : 2 ≤ Collatz.step m := by omega
        have hstep_leB : Collatz.step m ≤ B := by
          by_contra hgt; have := hB (Collatz.step m) (by omega); omega
        rw [Finset.mem_biUnion]
        refine ⟨Collatz.step m, ?_, (mem_stepPreim_iff hstep_ge2).mpr ⟨hm.2.1, rfl⟩⟩
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hstep_ge2, hstep_ge1⟩
      have hdisj : Set.PairwiseDisjoint (S : Set ℕ) stepPreim := by
        intro n₁ hn₁ n₂ hn₂ hne
        change Disjoint (stepPreim n₁) (stepPreim n₂)
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h21 : 2 ≤ n₁ := (Finset.mem_filter.mp hn₁).2.1
        have h22 : 2 ≤ n₂ := (Finset.mem_filter.mp hn₂).2.1
        have hs1 := ((mem_stepPreim_iff h21).mp hm1).2
        have hs2 := ((mem_stepPreim_iff h22).mp hm2).2
        exact hne (hs1.symm.trans hs2)
      have hT_le : ∑ m ∈ Tset, dualIter h m ≤ ∑ n ∈ S, transferP (dualIter h) n := by
        calc ∑ m ∈ Tset, dualIter h m
            ≤ ∑ m ∈ S.biUnion stepPreim, dualIter h m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun m _ _ => (dualIter_nonneg_and_zero h).1 m)
          _ = ∑ n ∈ S, ∑ m ∈ stepPreim n, dualIter h m := Finset.sum_biUnion hdisj
          _ = ∑ n ∈ S, transferP (dualIter h) n :=
              Finset.sum_congr rfl (fun n hn => sum_stepPreim_eq_transferP _ (Finset.mem_filter.mp hn).2.1)
      calc 6 * modNineB f - modThreeM f
          = (∑ n ∈ S, mod9Charge n) + (6 * modNineB g - modThreeM g) := hsplit
        _ ≤ (∑ n ∈ S, mod9Charge n) + ∑ n ∈ S, transferP (dualIter h) n := by linarith
        _ = ∑ n ∈ S, (mod9Charge n + transferP (dualIter h) n) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ n ∈ S, dualIter (h + 1) n := by
            apply Finset.sum_le_sum; intro n hn
            have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2.1
            unfold dualIter; rw [ite_eq_right (by omega : ¬ n ≤ 1)]
            exact le_max_right 0 _
  have hweak : ∀ f : ℕ → ℕ, Test H f →
      ((6 * modNineB f - modThreeM f : ℚ) : ℝ) ≤ ∑' n : ℕ, (dualIter H n : ℝ) := by
    intro f hf
    obtain ⟨B, hB⟩ := hf.2.1
    have h1 := hweak_fin H f hf B hB
    have h1R : ((6 * modNineB f - modThreeM f : ℚ) : ℝ) ≤
        ∑ n ∈ (Finset.range (B + 1)).filter (fun n => 2 ≤ n ∧ 1 ≤ f n), (dualIter H n : ℝ) := by
      exact_mod_cast h1
    exact le_trans h1R ((dualIter_summable H).sum_le_tsum _ (fun n _ => by
      exact_mod_cast (dualIter_nonneg_and_zero H).1 n))
  -- Part 2: Exact finite-set attainment using A_0 = S_+, A_{j+1} = {m ∈ A_j.biUnion stepPreim | x_{H-1-j} m > 0}
  have hattain : ∀ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) →
      ∃ f : ℕ → ℕ, Test H f ∧ (6 * modNineB f - modThreeM f : ℚ) = ∑ n ∈ S, dualIter H n := by
    intro S hS
    rcases Nat.eq_zero_or_pos H with rfl | hHpos
    · refine ⟨fun _ => 0, ⟨rfl, ⟨0, fun _ _ => rfl⟩, fun _ => le_rfl, fun _ => Nat.zero_le _⟩, ?_⟩
      rw [weighted_linear_eq_charge_sum (B := 0) (fun _ _ => rfl)]
      simp [dualIter]
    · -- Use top-level dualLayer H S for clean decidable membership
      let A : ℕ → Finset ℕ := dualLayer H S
      have hA_ge2 : ∀ j : ℕ, ∀ n ∈ A j, 2 ≤ n := by
        intro j; induction j with
        | zero => intro n hn; exact hS n (Finset.mem_filter.mp hn).1
        | succ j ih =>
          intro m hm
          obtain ⟨n, hn, hpre⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm).1
          exact ((mem_stepPreim_iff (ih n hn)).mp hpre).1
      have hA_pos : ∀ j : ℕ, j < H → ∀ n ∈ A j, 0 < dualIter (H - j) n := by
        intro j hj
        cases j with
        | zero => intro n hn; simpa using (Finset.mem_filter.mp hn).2
        | succ j =>
          intro m hm
          have h := (Finset.mem_filter.mp hm).2
          simpa [show H - 1 - j = H - (j + 1) by omega] using h
      have hA_step : ∀ j : ℕ, ∀ m ∈ A (j + 1), Collatz.step m ∈ A j := by
        intro j m hm
        obtain ⟨n, hn, hpre⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm).1
        have hs := ((mem_stepPreim_iff (hA_ge2 j n hn)).mp hpre).2
        rwa [hs]
      let f : ℕ → ℕ := fun m => ∑ j ∈ Finset.range H, if m ∈ dualLayer H S j then 1 else 0
      have hf1 : f 1 = 0 := by
        dsimp only [f]
        apply Finset.sum_eq_zero; intro j _
        rw [ite_eq_right (fun h1 => by have := hA_ge2 j 1 h1; omega)]
      let U : Finset ℕ := (Finset.range H).biUnion A
      let B : ℕ := U.sup id
      have hf_supp : ∀ x : ℕ, B < x → f x = 0 := by
        intro x hx
        dsimp only [f]
        apply Finset.sum_eq_zero; intro j hj
        rw [ite_eq_right (fun hmem => by
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩
          have hxle : x ≤ B := Finset.le_sup (f := id) hxU
          omega)]
      have hf_le : ∀ x : ℕ, f x ≤ H := fun x => by
        dsimp only [f]
        calc ∑ j ∈ Finset.range H, (if x ∈ A j then 1 else 0)
            ≤ ∑ _j ∈ Finset.range H, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
          _ = H := by simp
      have hf_step : ∀ m : ℕ, f m ≤ f (Collatz.step m) + 1 := by
        intro m
        dsimp only [f]
        have hHsucc : H = (H - 1) + 1 := by omega
        calc ∑ j ∈ Finset.range H, (if m ∈ A j then 1 else 0)
            = ∑ j ∈ Finset.range ((H - 1) + 1), (if m ∈ A j then 1 else 0) := by rw [← hHsucc]
          _ = (∑ k ∈ Finset.range (H - 1), if m ∈ A (k + 1) then 1 else 0) +
                (if m ∈ A 0 then 1 else 0) := Finset.sum_range_succ' _ _
          _ ≤ (∑ k ∈ Finset.range (H - 1), if Collatz.step m ∈ A k then 1 else 0) + 1 := by
              apply Nat.add_le_add
              · apply Finset.sum_le_sum; intro k _
                by_cases hm : m ∈ A (k + 1)
                · rw [ite_eq_left hm, ite_eq_left (hA_step k m hm)]
                · rw [ite_eq_right hm]; omega
              · split_ifs <;> omega
          _ ≤ (∑ k ∈ Finset.range H, if Collatz.step m ∈ A k then 1 else 0) + 1 := by
              apply Nat.add_le_add_right
              exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      -- Exact telescoping identity: ∑_{n ∈ A j} dualIter (H - j) n =
      --   (∑_{n ∈ A j} mod9Charge n) + (if j + 1 < H then ∑_{m ∈ A (j + 1)} dualIter (H - (j + 1)) m else 0)
      have htele_step : ∀ j : ℕ, j < H →
          ∑ n ∈ A j, dualIter (H - j) n =
          (∑ n ∈ A j, mod9Charge n) +
            if j + 1 < H then ∑ m ∈ A (j + 1), dualIter (H - (j + 1)) m else 0 := by
        intro j hj
        have hpos_j := hA_pos j hj
        have hsub : H - j = (H - 1 - j) + 1 := by omega
        have h1 : ∑ n ∈ A j, dualIter (H - j) n =
            (∑ n ∈ A j, mod9Charge n) + ∑ n ∈ A j, transferP (dualIter (H - 1 - j)) n := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro n hn
          have hn2 : 2 ≤ n := hA_ge2 j n hn
          have hgt : 0 < dualIter (H - j) n := hpos_j n hn
          rw [hsub] at hgt ⊢
          have hdef : dualIter ((H - 1 - j) + 1) n =
              if n ≤ 1 then 0 else max 0 (mod9Charge n + transferP (dualIter (H - 1 - j)) n) := rfl
          rw [hdef, ite_eq_right (by omega : ¬ n ≤ 1)] at hgt ⊢
          exact max_eq_right (le_of_lt (lt_max_iff.mp hgt |>.resolve_left (lt_irrefl 0)))
        rw [h1]
        congr 1
        by_cases hlt : j + 1 < H
        · rw [ite_eq_left hlt, show H - (j + 1) = H - 1 - j by omega]
          set Aj : Finset ℕ := A j
          have hdisj : Set.PairwiseDisjoint (Aj : Set ℕ) stepPreim := by
            intro n₁ hn₁ n₂ hn₂ hne
            change Disjoint (stepPreim n₁) (stepPreim n₂)
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            have hs1 := ((mem_stepPreim_iff (hA_ge2 j n₁ hn₁)).mp hm1).2
            have hs2 := ((mem_stepPreim_iff (hA_ge2 j n₂ hn₂)).mp hm2).2
            exact hne (hs1.symm.trans hs2)
          calc ∑ n ∈ Aj, transferP (dualIter (H - 1 - j)) n
              = ∑ n ∈ Aj, ∑ m ∈ stepPreim n, dualIter (H - 1 - j) m :=
                Finset.sum_congr rfl (fun n hn => (sum_stepPreim_eq_transferP _ (hA_ge2 j n hn)).symm)
            _ = ∑ m ∈ Aj.biUnion stepPreim, dualIter (H - 1 - j) m := (Finset.sum_biUnion hdisj).symm
            _ = ∑ m ∈ A (j + 1), dualIter (H - 1 - j) m := by
                symm
                apply Finset.sum_subset (Finset.filter_subset _ _)
                intro m _ hnot
                have hnn := (dualIter_nonneg_and_zero (H - 1 - j)).1 m
                have hle0 : ¬ 0 < dualIter (H - 1 - j) m := fun hpos =>
                  hnot (Finset.mem_filter.mpr ⟨‹_›, hpos⟩)
                exact le_antisymm (not_lt.mp hle0) hnn
        · rw [ite_eq_right hlt]
          have hz : H - 1 - j = 0 := by omega
          rw [hz]
          apply Finset.sum_eq_zero; intro n _
          unfold transferP dualIter; simp
      have htele : ∀ k : ℕ, k ≤ H →
          ∑ n ∈ A 0, dualIter H n =
          (∑ j ∈ Finset.range k, ∑ n ∈ A j, mod9Charge n) +
            if k < H then ∑ n ∈ A k, dualIter (H - k) n else 0 := by
        intro k hk
        induction k with
        | zero => simp [hHpos]
        | succ k ih =>
          have hklt : k < H := by omega
          have hprev := ih (by omega)
          rw [ite_eq_left hklt] at hprev
          rw [Finset.sum_range_succ, hprev, htele_step k hklt]; ring
      have hA0_eq : ∑ n ∈ S, dualIter H n = ∑ n ∈ A 0, dualIter H n := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hnot
        have hnn := (dualIter_nonneg_and_zero H).1 n
        have hle0 : ¬ 0 < dualIter H n := fun hpos => hnot (Finset.mem_filter.mpr ⟨hn, hpos⟩)
        exact le_antisymm (not_lt.mp hle0) hnn
      have hobj : 6 * modNineB f - modThreeM f = ∑ j ∈ Finset.range H, ∑ n ∈ A j, mod9Charge n := by
        rw [weighted_linear_eq_charge_sum hf_supp]
        have hf_sum : ∀ m : ℕ, (f m : ℚ) = ∑ j ∈ Finset.range H, if m ∈ A j then (1 : ℚ) else 0 := by
          intro m; dsimp only [f]
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl; intro j _
          by_cases hm : m ∈ A j
          · simp [A, hm]
          · simp [A, hm]
        have hrew : ∑ m ∈ Finset.range (B + 1), mod9Charge m * (f m : ℚ) =
            ∑ m ∈ Finset.range (B + 1), ∑ j ∈ Finset.range H,
              if m ∈ A j then mod9Charge m else 0 := by
          apply Finset.sum_congr rfl; intro m _
          rw [hf_sum m, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          by_cases hm : m ∈ A j
          · simp [A, hm]
          · simp [A, hm]
        rw [hrew, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j hj
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext m; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · exact fun h => h.2
        · intro hm
          have hmU : m ∈ U := Finset.mem_biUnion.mpr ⟨j, hj, hm⟩
          have hmle : m ≤ B := Finset.le_sup (f := id) hmU
          exact ⟨by omega, hm⟩
      refine ⟨f, ⟨hf1, ⟨B, hf_supp⟩, hf_le, hf_step⟩, ?_⟩
      have hfull := htele H le_rfl
      rw [ite_eq_right (lt_irrefl H), add_zero] at hfull
      rw [hobj, ← hfull, ← hA0_eq]
  -- Part 3: sSup equality from weak duality + exact finite-subset attainment
  refine ⟨hweak, hattain, ?_⟩
  let E : Set ℝ := { y : ℝ | ∃ f : ℕ → ℕ, Test H f ∧ y = ((6 * modNineB f - modThreeM f : ℚ) : ℝ) }
  have hne : E.Nonempty := by
    refine ⟨0, fun _ => 0, ⟨rfl, ⟨0, fun _ _ => rfl⟩, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, ?_⟩
    rw [weighted_linear_eq_charge_sum (B := 0) (fun _ _ => rfl)]; simp
  have hbdd : BddAbove E := ⟨∑' n : ℕ, (dualIter H n : ℝ), by
    rintro y ⟨f, hf, rfl⟩; exact hweak f hf⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro y ⟨f, hf, rfl⟩; exact hweak f hf)
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have ht := (dualIter_summable H).hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    have hlt := hN N le_rfl
    rw [Real.dist_eq] at hlt
    let S : Finset ℕ := (Finset.range N).filter (fun n => 2 ≤ n)
    obtain ⟨f, hf, hval⟩ := hattain S (fun n hn => (Finset.mem_filter.mp hn).2)
    have hsum_eq : ∑ n ∈ Finset.range N, (dualIter H n : ℝ) = ∑ n ∈ S, (dualIter H n : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hnot
      have hn1 : n ≤ 1 := by
        by_contra h2; exact hnot (Finset.mem_filter.mpr ⟨hn, by omega⟩)
      have hz := dualIter_nonneg_and_zero H
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp [hz.2.1]
      · simp [hz.2.2]
    have hle_sup : (∑ n ∈ S, (dualIter H n : ℝ)) ≤ sSup E := by
      have hmem : ((6 * modNineB f - modThreeM f : ℚ) : ℝ) ∈ E := ⟨f, hf, rfl⟩
      have hcast : ((6 * modNineB f - modThreeM f : ℚ) : ℝ) = ∑ n ∈ S, (dualIter H n : ℝ) := by
        rw [hval]; push_cast; rfl
      rw [← hcast]; exact le_csSup hbdd hmem
    linarith [(abs_lt.mp hlt).1]

/-- **Pillar 3.4 — Exact Pointwise Mod-9 Dual Recurrence Equivalence (`Collatz.Conjecture ↔ ‖x_H‖₁ / H → 0`)**:
combines strong duality (`dualIter_sup_eq_norm_l1`) with Wave 33A's
`mod9_signed_sublinear_iff_conjecture`. -/
theorem mod9_pointwise_dual_recurrence_iff_conjecture :
    Collatz.Conjecture ↔
      Tendsto (fun H : ℕ => (∑' n : ℕ, (dualIter H n : ℝ)) / (H : ℝ)) atTop (nhds 0) := by
  rw [← mod9_signed_sublinear_iff_conjecture]
  constructor
  · intro hsub
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hq0, hqlt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
    have hqpos : (0 : ℚ) < q := by exact_mod_cast hq0
    obtain ⟨H₀, hH₀⟩ := hsub q hqpos
    refine ⟨max H₀ 1, fun H hH => ?_⟩
    have hH0 : H₀ ≤ H := le_trans (le_max_left _ _) hH
    have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
    have hHR : (0 : ℝ) < H := by exact_mod_cast hH1
    have hnn : 0 ≤ (∑' n : ℕ, (dualIter H n : ℝ)) / (H : ℝ) :=
      div_nonneg (tsum_nonneg (fun n => by exact_mod_cast (dualIter_nonneg_and_zero H).1 n)) (le_of_lt hHR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hHR]
    -- Show ∑' n, dualIter H n ≤ q * H via finite partial sums and exact attainment!
    have hle_qH : (∑' n : ℕ, (dualIter H n : ℝ)) ≤ (q : ℝ) * (H : ℝ) := by
      refine le_of_tendsto (dualIter_summable H).hasSum.tendsto_sum_nat (Eventually.of_forall (fun N => ?_))
      let S : Finset ℕ := (Finset.range N).filter (fun n => 2 ≤ n)
      obtain ⟨f, hf, hval⟩ := (dualIter_sup_eq_norm_l1 H).2.1 S (fun n hn => (Finset.mem_filter.mp hn).2)
      have hsum_eq : ∑ n ∈ Finset.range N, (dualIter H n : ℝ) = ∑ n ∈ S, (dualIter H n : ℝ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hnot
        have hn1 : n ≤ 1 := by by_contra h2; exact hnot (Finset.mem_filter.mpr ⟨hn, by omega⟩)
        have hz := dualIter_nonneg_and_zero H
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
        · simp [hz.2.1]
        · simp [hz.2.2]
      rw [hsum_eq]
      have hcast : ∑ n ∈ S, (dualIter H n : ℝ) = ((6 * modNineB f - modThreeM f : ℚ) : ℝ) := by
        rw [hval]; push_cast; rfl
      rw [hcast]
      exact_mod_cast hH₀ H hH0 f hf
    nlinarith
  · intro ht ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨H₀, hH₀⟩ := Metric.tendsto_atTop.mp ht (ε : ℝ) hεR
    refine ⟨max H₀ 1, fun H hH f hf => ?_⟩
    have hH0 : H₀ ≤ H := le_trans (le_max_left _ _) hH
    have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
    have hHR : (0 : ℝ) < H := by exact_mod_cast hH1
    have h1 := (dualIter_sup_eq_norm_l1 H).1 f hf
    have h2 := hH₀ H hH0
    have hnn : 0 ≤ (∑' n : ℕ, (dualIter H n : ℝ)) / (H : ℝ) :=
      div_nonneg (tsum_nonneg (fun n => by exact_mod_cast (dualIter_nonneg_and_zero H).1 n)) (le_of_lt hHR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hHR] at h2
    have hleR : ((6 * modNineB f - modThreeM f : ℚ) : ℝ) ≤ ((ε * (H : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_mul, Rat.cast_natCast]; linarith
    exact_mod_cast hleR

/-! ### 3.3 Exact Pointwise Syracuse Certificate (`c(m) ≥ D(m) - D(S(m)) + (5/169) w(m)`) &
Certified Control-Map Forward-Closed Cut Charges -/

/-- Strip all factors of `2` from a natural number (`stripTwo 0 = 0`, `stripTwo (2^a * m) = m` for odd `m`). -/
def stripTwo (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then stripTwo (n / 2)
  else n
termination_by n
decreasing_by omega

/-- Odd-to-odd Syracuse step `S(m) = (3m + 1) / 2^{v_2(3m + 1)}`. -/
def syrStep (m : ℕ) : ℕ := stripTwo (3 * m + 1)

private theorem stripTwo_le (n : ℕ) : stripTwo n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold stripTwo
    split_ifs with h0 hev
    · omega
    · exact le_trans (ih (n / 2) (by omega)) (by omega)
    · exact le_rfl

private theorem stripTwo_odd_eq {n : ℕ} (hodd : n % 2 = 1) : stripTwo n = n := by
  unfold stripTwo
  rw [dite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega)]

private theorem stripTwo_two_mul {n : ℕ} (hn : 0 < n) : stripTwo (2 * n) = stripTwo n := by
  conv_lhs => unfold stripTwo
  rw [dite_eq_right (by omega : 2 * n ≠ 0), ite_eq_left (by omega),
    show (2 * n) / 2 = n by omega]

/-- Explicit pointwise potential `D(m) = (if m ∈ B then 8 else 2) / (m + 1)^2`. -/
def syrDualPot (m : ℕ) : ℚ :=
  (if isModNineBad m then 8 else 2) / ((m + 1 : ℚ) ^ 2)

/-- **Pillar 3.5 — Exact Pointwise Syracuse Certificate**:
for EVERY `m ∈ isModThreeUnit` with `1 < syrStep m`,
`mod9Charge m ≥ syrDualPot m - syrDualPot (syrStep m) + (5 / 169) / (m + 1)^2`!
(Shows why the positive `mod9Charge` mass on `B` is strictly absorbed at every odd Syracuse step
away from `1`, while all three control maps violate the flow via positive forward-closed cuts.) -/
theorem mod9_pointwise_syracuse_certificate (m : ℕ) (hmU : isModThreeUnit m)
    (hS : 1 < syrStep m) :
    mod9Charge m ≥ syrDualPot m - syrDualPot (syrStep m) + (5 / 169 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
  obtain ⟨hm1, hmodd, hm3⟩ := hmU
  -- First observe m ≥ 7 (since m > 1, odd, 3 ∤ m gives m = 5 or m ≥ 7, and syrStep 5 = 1!)
  have hm7 : 7 ≤ m := by
    by_contra hlt
    have hm5 : m = 5 := by omega
    subst hm5
    have h5 : syrStep 5 = 1 := by
      unfold syrStep
      rw [show 3 * 5 + 1 = 2 * (2 * (2 * (2 * 1))) by rfl,
        stripTwo_two_mul (by omega), stripTwo_two_mul (by omega),
        stripTwo_two_mul (by omega), stripTwo_two_mul (by omega), stripTwo_odd_eq (by decide)]
    omega
  -- In both cases (m ∈ B and m ∈ U \ B), syrDualPot m - mod9Charge m = 3 / (m + 1)^2!
  have hdiff : syrDualPot m - mod9Charge m = 3 / ((m + 1 : ℚ) ^ 2) := by
    unfold syrDualPot mod9Charge
    by_cases hb : isModNineBad m
    · simp only [hb, ↓reduceIte]; ring
    · have hu : isModThreeUnit m := ⟨hm1, hmodd, hm3⟩
      simp only [hb, hu, ↓reduceIte]; ring
  -- Hence it suffices to prove syrDualPot (syrStep m) ≥ (512 / 169) / (m + 1)^2!
  suffices hgoal : (512 / 169 : ℚ) / ((m + 1 : ℚ) ^ 2) ≤ syrDualPot (syrStep m) by
    have halg : (3 : ℚ) / ((m + 1 : ℚ) ^ 2) + (5 / 169 : ℚ) / ((m + 1 : ℚ) ^ 2) =
        (512 / 169 : ℚ) / ((m + 1 : ℚ) ^ 2) := by ring
    linarith
  have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  by_cases h4 : m % 4 = 3
  · -- Subcase A: m % 4 = 3 → syrStep m = (3m + 1)/2 ∈ isModNineBad, so syrDualPot (S m) = 32/(9(m+1)^2)!
    have hS_eq : syrStep m = (3 * m + 1) / 2 := by
      unfold syrStep
      have h2eq : 3 * m + 1 = 2 * ((3 * m + 1) / 2) := by omega
      conv_lhs => rw [h2eq]
      rw [stripTwo_two_mul (by omega), stripTwo_odd_eq (by omega)]
    have hS_bad : isModNineBad (syrStep m) := by
      rw [hS_eq]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    unfold syrDualPot
    rw [ite_eq_left hS_bad, hS_eq]
    have hcast : (((3 * m + 1) / 2 : ℕ) : ℚ) + 1 = (3 / 2 : ℚ) * ((m : ℚ) + 1) := by
      have : 2 * ((3 * m + 1) / 2 + 1) = 3 * (m + 1) := by omega
      have hq : (2 : ℚ) * ((((3 * m + 1) / 2 : ℕ) : ℚ) + 1) = 3 * ((m : ℚ) + 1) := by exact_mod_cast this
      linarith
    rw [hcast]
    have hval : (8 : ℚ) / ((3 / 2 : ℚ) * ((m : ℚ) + 1)) ^ 2 = (32 / 9 : ℚ) / ((m : ℚ) + 1) ^ 2 := by
      field_simp; ring
    rw [hval]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · -- Subcase B: m % 4 = 1 → 4 ∣ 3m + 1 → syrStep m ≤ (3m + 1)/4 → 16*(S m + 1) ≤ 13*(m + 1)!
    have hS_le : syrStep m ≤ (3 * m + 1) / 4 := by
      unfold syrStep
      have h4eq : 3 * m + 1 = 2 * (2 * ((3 * m + 1) / 4)) := by omega
      conv_lhs => rw [h4eq]
      rw [stripTwo_two_mul (by omega), stripTwo_two_mul (by omega)]
      exact stripTwo_le _
    have hlin : (16 : ℚ) * ((syrStep m : ℚ) + 1) ≤ 13 * ((m : ℚ) + 1) := by
      have hnat : 16 * (syrStep m + 1) ≤ 13 * (m + 1) := by omega
      exact_mod_cast hnat
    have hS1_pos : (0 : ℚ) < (syrStep m : ℚ) + 1 := by positivity
    have hpot_ge : (2 : ℚ) / ((syrStep m : ℚ) + 1) ^ 2 ≤ syrDualPot (syrStep m) := by
      unfold syrDualPot; split_ifs
      · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · exact le_rfl
    refine le_trans ?_ hpot_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((16 : ℚ) * ((syrStep m : ℚ) + 1)) ^ 2 ≤ (13 * ((m : ℚ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    nlinarith

/-- **Pillar 3.6 — Exact certified control-map forward-closed cut charges** (exact positive rationals
witnessing failure of the mod-9 signed inequality on `3n - 1`, `5n + 1`, and `3n + 5`). -/
theorem mod9_control_map_cut_charges_certified :
    (∑ m ∈ ({17, 25, 37, 55, 41, 61, 91} : Finset ℕ), mod9Charge m) =
      94510182902747 / 7878327658883136 ∧
    (∑ m ∈ ({17, 43, 27} : Finset ℕ), mod9Charge m) = 2339 / 156816 ∧
    (∑ m ∈ ({11, 19, 31, 49} : Finset ℕ), mod9Charge m) = 177671 / 5760000 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true,
      mod9Charge, isModNineBad, isModThreeUnit]; norm_num)

end Pillar3CantorAndMod9Dual

/-! ## Section 4: Wave 37A Master Capstone & EOF Axiom Audit -/

/-- **Wave 37A Master Capstone** packaging all three pillars:
1. Exact global Gram–Hankel variational & determinant-ratio equivalence (`Δ_N → 0 ↔ Collatz.Conjecture`),
   universal finite-`N` strict positivity barrier across all four maps, and exact certified moments
   `m_0 = 5/12`, `m_1 = 8980853657 / 240279621120`.
2. Exact `(z^2, z^3)` Mahler / Berg–Meinardus functional equations for `Basin(1)` & `E`,
   unconditional `H^2` blowup, non-periodicity, `Basin(1)` approximate fixed points,
   mirror-error equivalence, jump-energy dichotomy, and local Bergman arc-energy rigidity.
3. Exact `2`-adic Cantor target `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` ↔ `9/8` centered-window conjecture,
   exact pointwise mod-9 dual recurrence strong duality & `Collatz.Conjecture` equivalence, and
   the pointwise Syracuse `(5/169)` certificate + certified control-map cut charges. -/
theorem wave37a_master :
    (Collatz.Conjecture ↔ Tendsto gramHankelRatio atTop (nhds 0)) ∧
    (Collatz.Conjecture ↔
      Tendsto (fun N : ℕ => (hankelMatrix N).det / (shiftedHankelMatrix N).det)
        atTop (nhds 0)) ∧
    (∀ N : ℕ, (hankelMatrixGen 3 2 (by decide) N).PosDef ∧ (hankelMatrixGen 3 1 (by decide) N).PosDef ∧
      (hankelMatrixGen 5 3 (by decide) N).PosDef ∧ (hankelMatrixGen 3 4 (by decide) N).PosDef) ∧
    (moment 0 = 5 / 12 ∧ moment 1 = 8980853657 / 240279621120) ∧
    (Collatz.Conjecture ↔ ∀ z : ℂ, ‖z‖ < 1 → basinCompSeries z = 0) ∧
    (HasPositiveUpperDyadicDensity →
      (∃ α β : ℝ, α < β ∧ HasArcJumpLowerBound (fun n => if basinComp n then 1 else 0) α β) →
      Collatz.Conjecture) ∧
    ({ z : ℤ | 0 ≤ z ∧ z ≤ 9 ∧ (z : ℤ_[2]) ∈ cantorEightNinths } = ({0, 1, 8, 9} : Set ℤ)) ∧
    ({ z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths } = ({0, 1, 8, 9} : Set ℤ) ↔
      ¬ ∃ η : ℝ, 0 < η ∧
        ∀ n : ℕ, |η * (9 / 8 : ℝ) ^ n - (round (η * (9 / 8 : ℝ) ^ n) : ℝ)| ≤ 1 / 9) ∧
    (Collatz.Conjecture ↔
      Tendsto (fun H : ℕ => (∑' n : ℕ, (dualIter H n : ℝ)) / (H : ℝ)) atTop (nhds 0)) := by
  have hm := exact_first_moments_certified
  exact ⟨collatz_conjecture_iff_gram_hankel_vanishes,
    collatz_conjecture_iff_det_ratio_vanishes,
    fun N => by
      have h := finite_hankel_strictly_positive_all_controls N
      exact ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1⟩,
    ⟨hm.1, hm.2.2.2.2.2.2⟩,
    basin_one_mahler_functional_eq.2.2.2,
    local_bergman_arc_energy_rigidity.2,
    cantor_eight_ninths_bounded_int_intersection,
    cantor_eight_ninths_int_intersection_iff_no_nine_eighths_orbit.2,
    mod9_pointwise_dual_recurrence_iff_conjecture⟩

end Collatz.Wave37.GramHankelPositivityAndMahlerBergman

/-! ### EOF Axiom Audit (every public theorem strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.gram_hankel_quadratic_form_eq
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.gram_hankel_tendsto_proj_ker
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.gram_hankel_exact_defect_formula
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.collatz_conjecture_iff_gram_hankel_vanishes
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.finite_hankel_strictly_positive_gen
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.finite_hankel_strictly_positive_all_controls
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.gram_hankel_ratio_eq_det_ratio
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.collatz_conjecture_iff_det_ratio_vanishes
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.exact_first_moments_certified
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.mahler_functional_eq_iff_invariant
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.basin_one_mahler_functional_eq
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.hardy_l2_blowup_and_nonperiodicity_unconditional
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.basin_one_approx_fixed_points_no_spectral_gap
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.mirror_error_jump_energy_equivalence
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.finite_jump_energy_forces_density_zero_or_one
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.local_bergman_arc_energy_rigidity
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.cantor_eight_ninths_bounded_int_intersection
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.cantor_eight_ninths_int_intersection_iff_no_nine_eighths_orbit
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.dualIter_sup_eq_norm_l1
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.mod9_pointwise_dual_recurrence_iff_conjecture
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.mod9_pointwise_syracuse_certificate
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.mod9_control_map_cut_charges_certified
#print axioms Collatz.Wave37.GramHankelPositivityAndMahlerBergman.wave37a_master
